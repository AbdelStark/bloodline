import Bloodline.Bits
import Bloodline.Disk

namespace Bloodline.Wal

open Bloodline.Bits
open Bloodline.Disk

/-- Size of a WAL record header in bytes (RFC-0005: crc u32, len u32, incarnation u32, seq u64). -/
def headerSize : Nat := 20

/-- Maximum payload length per WAL record in bytes (RFC-0005). -/
def maxPayloadLen : Nat := 65536

/-- Open write-ahead log handle state (RFC-0005). -/
structure Wal where
  file        : UInt8
  endOff      : Nat
  seq         : UInt64
  crc         : UInt32
  incarnation : UInt32
  deriving Repr, DecidableEq

/-- Result of scanning a WAL image from offset 0. -/
structure ScanResult where
  endOff          : Nat
  seq             : UInt64
  crc             : UInt32
  lastIncarnation : UInt32
  records         : List (List UInt8)
  deriving Repr, DecidableEq

/-- Result of `Wal.open`: initialized handle and recovered non-boot payloads. -/
structure Recovered where
  wal     : Wal
  records : List (List UInt8)
  deriving Repr, DecidableEq

/-- Disk operations emitted by WAL `open`, `stage`, and `commit` (with crash points before each). -/
inductive WalOp where
  | write (file : UInt8) (offset : Nat) (bytes : List UInt8)
  | fsync (file : UInt8)
  deriving Repr, DecidableEq

/-- Encode one WAL record chained from `prevCrc`, returning `(encodedBytes, newCrc)`. -/
def encodeRecord (prevCrc : UInt32) (incarnation : UInt32) (seq : UInt64)
    (payload : List UInt8) : List UInt8 × UInt32 :=
  let body :=
    encodeU32LE payload.length.toUInt32
      ++ encodeU32LE incarnation
      ++ encodeU64LE seq
      ++ payload
  let crc := crc32cContinue prevCrc body
  (encodeU32LE crc ++ body, crc)

/-- Encode a batch of payloads into a single contiguous buffer and advance `Wal` state. -/
def encodeBatch (w : Wal) (payloads : List (List UInt8)) : List UInt8 × Wal :=
  payloads.foldl
    (fun (acc, st) payload =>
      let (recBytes, nextCrc) := encodeRecord st.crc st.incarnation st.seq payload
      (acc ++ recBytes, { st with
        endOff := st.endOff + recBytes.length
        seq := st.seq + 1
        crc := nextCrc }))
    ([], w)

private def scanAux (bs : List UInt8) (off : Nat) (expectedSeq : UInt64)
    (prevCrc : UInt32) (prevInc : UInt32) (acc : List (List UInt8)) : ScanResult :=
  if _h : bs.length < headerSize then
    { endOff := off, seq := expectedSeq, crc := prevCrc, lastIncarnation := prevInc, records := acc.reverse }
  else
    let storedCrc := (decodeU32LE (bs.take 4)).getD 0
    let len       := (decodeU32LE ((bs.drop 4).take 4)).getD 0
    let inc       := (decodeU32LE ((bs.drop 8).take 4)).getD 0
    let seq       := (decodeU64LE ((bs.drop 12).take 8)).getD 0
    let totalLen  := headerSize + len.toNat
    if _h2 : len.toNat > maxPayloadLen || totalLen > bs.length || seq != expectedSeq || inc < prevInc then
      { endOff := off, seq := expectedSeq, crc := prevCrc, lastIncarnation := prevInc, records := acc.reverse }
    else
      let body := (bs.drop 4).take (16 + len.toNat)
      if crc32cContinue prevCrc body != storedCrc then
        { endOff := off, seq := expectedSeq, crc := prevCrc, lastIncarnation := prevInc, records := acc.reverse }
      else
        let payload := (bs.drop headerSize).take len.toNat
        let nextAcc := if payload.isEmpty then acc else payload :: acc
        scanAux (bs.drop totalLen) (off + totalLen) (expectedSeq + 1) storedCrc inc nextAcc
termination_by bs.length
decreasing_by
  simp_wf
  simp only [headerSize] at _h ⊢
  omega

/-- Scan a raw file image from offset 0, stopping at the first invalid record (RFC-0005). -/
def scan (img : Image) : ScanResult :=
  scanAux img 0 0 0 0 []

/-- Prepare `Wal.open` as an explicit sequence of disk operations (`write` boot record, `fsync`). -/
def prepareOpen (file : UInt8) (img : Image) : Recovered × List WalOp :=
  let sr := scan img
  let nextInc : UInt32 := if sr.lastIncarnation == 0 then 1 else sr.lastIncarnation + 1
  let (bootBytes, bootCrc) := encodeRecord sr.crc nextInc sr.seq []
  let wal : Wal := {
    file
    endOff := sr.endOff + bootBytes.length
    seq := sr.seq + 1
    crc := bootCrc
    incarnation := nextInc
  }
  ({ wal, records := sr.records }, [.write file sr.endOff bootBytes, .fsync file])

/-- Prepare `WalBatch.stage`: empty batch emits no operations; non-empty emits one `write`. -/
def prepareStage (w : Wal) (payloads : List (List UInt8)) : Wal × List WalOp :=
  if payloads.isEmpty then
    (w, [])
  else
    let (buf, w') := encodeBatch w payloads
    (w', [.write w.file w.endOff buf])

/-- Prepare `WalBatch.commit`: empty batch emits no operations; non-empty emits `write` then `fsync`. -/
def prepareCommit (w : Wal) (payloads : List (List UInt8)) : Wal × List WalOp :=
  if payloads.isEmpty then
    (w, [])
  else
    let (buf, w') := encodeBatch w payloads
    (w', [.write w.file w.endOff buf, .fsync w.file])

/-- Execute a list of `WalOp`s directly against a `Disk.File` (without crashes). -/
def applyWalOps (f : Disk.File) (ordinal : UInt64) (recordHistory : Bool)
    (ops : List WalOp) : Disk.File × UInt64 :=
  ops.foldl
    (fun (st, ord) op =>
      match op with
      | .write _ off bytes => st.write ord off bytes
      | .fsync _ => (st.fsync recordHistory, ord))
    (f, ordinal)

/-- Open a WAL on a `Disk.File`, writing and syncing the boot record. -/
def openOnFile (file : UInt8) (f : Disk.File) (ordinal : UInt64)
    (recordHistory : Bool := false) : Recovered × Disk.File × UInt64 :=
  let (rec, ops) := prepareOpen file f.volatile
  let (f', ord') := applyWalOps f ordinal recordHistory ops
  (rec, f', ord')

-- Empty batch performs no write or fsync
#guard (prepareCommit { file := 0, endOff := 20, seq := 1, crc := 0, incarnation := 1 } []).2 == []
#guard (prepareStage  { file := 0, endOff := 20, seq := 1, crc := 0, incarnation := 1 } []).2 == []

-- RFC-0005 A, B, C scenario:
-- A and B are pending at a crash; A is torn and B survives. Recovery stops at A.
-- The next incarnation writes C (shorter/same-size) over A; B remains intact after C on disk,
-- yet recovery after C rejects B (chained CRC mismatch AND lower incarnation).
#guard
  let f0 : Disk.File := {}
  let (r0, f1, o1) := openOnFile 0 f0 0
  -- Stage A (600 bytes, spans 2 sectors) then stage B (4 bytes) without fsync
  let payloadA := List.replicate 600 0x41
  let payloadB := [0x42, 0x42, 0x42, 0x42]
  let (wA, opsA) := prepareStage r0.wal [payloadA]
  let (f2, o2) := applyWalOps f1 o1 false opsA
  let (_, opsB) := prepareStage wA [payloadB]
  let (f3, o3) := applyWalOps f2 o2 false opsB
  -- Crash: tear the first fragment of A to 10 bytes, lose A's second fragment, keep B intact
  let fCrashed := f3.crash (fun idx =>
    if idx == 0 then .tear 10
    else if idx == 1 then .lose
    else .keep)
  -- Reopen stops before A (returns []) and syncs boot record for incarnation 2
  let (r1, f4, o4) := openOnFile 0 fCrashed o3
  -- Incarnation 2 commits C (580B payload = 600B record at [40..640)),
  -- landing right up to physically intact B at [640..664).
  let payloadC := List.replicate 580 0x43
  let (_, opsC) := prepareCommit r1.wal [payloadC]
  let (f5, _) := applyWalOps f4 o4 false opsC
  -- Re-scan: B is physically intact on disk (664 bytes), yet scan stops at 640 and rejects B
  let srFinal := scan f5.durable
  r1.records == []
    && r1.wal.incarnation == 2
    && f5.durable.length == 664
    && srFinal.endOff == 640
    && srFinal.records == [payloadC]

-- Exhaustive WAL-1 and WAL-2 check over all crash fates for logs of up to 2 records:
-- 1 committed record (R0) followed by up to 2 pending records (R1, R2) written across
-- distinct sectors; test every combination of (keep, lose, tear 1, tear 12) for each fragment.
private def isPrefixOf [BEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x == y && isPrefixOf xs ys

private def sampleFates : List Fate := [.keep, .lose, .tear 1, .tear 12]

private def checkWal12TwoRecords : Bool :=
  let r0 : List UInt8 := [0x10, 0x11, 0x12, 0x13]
  let r1 : List UInt8 := [0x20, 0x21, 0x22, 0x23]
  let r2 : List UInt8 := [0x30, 0x31, 0x32, 0x33]
  let f0 : Disk.File := {}
  let (rec0, f1, o1) := openOnFile 0 f0 0
  -- Commit R0
  let (w1, ops0) := prepareCommit rec0.wal [r0]
  let (f2, o2) := applyWalOps f1 o1 false ops0
  -- Stage R1 and R2 separately (2 pending fragments)
  let (w2, ops1) := prepareStage w1 [r1]
  let (f3, o3) := applyWalOps f2 o2 false ops1
  let (_, ops2) := prepareStage w2 [r2]
  let (f4, _) := applyWalOps f3 o3 false ops2
  let allWritten := [r0, r1, r2]
  let committed  := [r0]
  sampleFates.all (fun fa =>
    sampleFates.all (fun fb =>
      let crashed := f4.crash (fun idx => if idx == 0 then fa else fb)
      let recovered := (scan crashed.durable).records
      isPrefixOf recovered allWritten && isPrefixOf committed recovered))

#guard checkWal12TwoRecords

-- Also check WAL-1 and WAL-2 starting from 0 committed records and 2 pending records
private def checkWal12FromEmpty : Bool :=
  let r1 : List UInt8 := [0xA1, 0xA2]
  let r2 : List UInt8 := [0xB1, 0xB2]
  let f0 : Disk.File := {}
  let (rec0, f1, o1) := openOnFile 0 f0 0
  let (w1, ops1) := prepareStage rec0.wal [r1]
  let (f2, o2) := applyWalOps f1 o1 false ops1
  let (_, ops2) := prepareStage w1 [r2]
  let (f3, _) := applyWalOps f2 o2 false ops2
  let allWritten := [r1, r2]
  sampleFates.all (fun fa =>
    sampleFates.all (fun fb =>
      let crashed := f3.crash (fun idx => if idx == 0 then fa else fb)
      let recovered := (scan crashed.durable).records
      isPrefixOf recovered allWritten))

#guard checkWal12FromEmpty

end Bloodline.Wal
