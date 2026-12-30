import Bloodline.Random

namespace Bloodline.Disk

open Bloodline.Random

/-- Disk sector size in bytes (RFC-0004). -/
def sectorSize : Nat := 512

/-- Maximum file size in bytes (16 MiB, RFC-0004). -/
def fileMax : Nat := 16777216

/-- Number of files per node (0..3). -/
def maxFiles : Nat := 4

/-- Flat byte image of a file. -/
abbrev Image := List UInt8

/-- Read byte at index `i`, returning `0` beyond end of file. -/
def byteAt (img : Image) (i : Nat) : UInt8 :=
  img.getD i 0

/-- One unsynced sector-bounded write fragment (RFC-0004). -/
structure Fragment where
  ordinal : UInt64
  offset  : Nat
  bytes   : List UInt8
  deriving Repr, DecidableEq

/-- Predicate: fragment `f` writes to byte index `i`. -/
def Fragment.covers (f : Fragment) (i : Nat) : Prop :=
  f.offset ≤ i ∧ i < f.offset + f.bytes.length

/-- Crash fate of one pending fragment. -/
inductive Fate where
  | keep
  | lose
  | tear (prefixLen : Nat)
  deriving Repr, DecidableEq

/-- Apply a crash fate to a pending fragment. -/
def Fragment.resolve (f : Fragment) : Fate → Fragment
  | .keep   => f
  | .lose   => { f with bytes := [] }
  | .tear n => { f with bytes := f.bytes.take n }

/-- Apply one fragment to an image, zero-extending if past end of file. -/
def applyFragment (img : Image) (f : Fragment) : Image :=
  if f.bytes = [] then
    img
  else
    let base := img ++ List.replicate (f.offset + f.bytes.length - img.length) 0
    base.take f.offset ++ f.bytes ++ base.drop (f.offset + f.bytes.length)

/-- Split `bytes` at 512-byte sector boundaries starting at `offset`, assigning ascending ordinals. -/
def splitSectors (ordinal : UInt64) (offset : Nat) (bytes : List UInt8) :
    List Fragment × UInt64 :=
  match bytes with
  | [] => ([], ordinal)
  | b :: rest =>
      let all := b :: rest
      let remInSector := sectorSize - (offset % sectorSize)
      let chunkLen := min remInSector all.length
      let frag : Fragment := { ordinal, offset, bytes := all.take chunkLen }
      let (tail, nextOrd) := splitSectors (ordinal + 1) (offset + chunkLen) (all.drop chunkLen)
      (frag :: tail, nextOrd)
termination_by bytes.length
decreasing_by
  simp_wf
  have hmod : offset % sectorSize < sectorSize := Nat.mod_lt offset (by decide : 0 < sectorSize)
  omega

/-- Per-file disk state: durable image, pending unsynced fragments, and optional rollback history. -/
structure File where
  durable : Image := []
  pending : List Fragment := []
  history : List Image := []
  deriving Repr, DecidableEq

/-- Volatile image as seen by `read` and `size`: `durable` with all `pending` applied in issue order. -/
def File.volatile (s : File) : Image :=
  s.pending.foldl applyFragment s.durable

/-- Read up to `len` bytes starting at `offset` from the volatile image (short at EOF). -/
def File.read (s : File) (offset len : Nat) : List UInt8 :=
  (s.volatile.drop offset).take len

/-- Current volatile file size in bytes. -/
def File.size (s : File) : Nat :=
  s.volatile.length

/-- Append sector-split fragments for a write to `s.pending`, returning the next fragment ordinal. -/
def File.write (s : File) (ordinal : UInt64) (offset : Nat) (bytes : List UInt8) :
    File × UInt64 :=
  let (frags, nextOrd) := splitSectors ordinal offset bytes
  ({ s with pending := s.pending ++ frags }, nextOrd)

/-- Flush all pending fragments into `durable`, optionally recording the prior durable image for rollback. -/
def File.fsync (s : File) (recordHistory : Bool := false) : File :=
  let nextHistory :=
    if recordHistory then
      let h := s.history ++ [s.durable]
      if h.length > 4 then h.drop (h.length - 4) else h
    else
      s.history
  { durable := s.volatile, pending := [], history := nextHistory }

/-- Resolve all pending fragments under an arbitrary fate schedule `fate` (RFC-0004#lean-model-and-theorems). -/
def File.crash (s : File) (fate : Nat → Fate) : File :=
  { s with
    durable := (s.pending.zipIdx.map (fun p => p.1.resolve (fate p.2))).foldl applyFragment s.durable
    pending := [] }

/-- Recorded disk fault metadata emitted during crash resolution or rollback. -/
structure DiskFaultEvent where
  faultKind : UInt8
  id        : UInt64
  param     : UInt64
  deriving Repr, DecidableEq

/-- Decide the keyed fate of one pending fragment per RFC-0004#crash. -/
def keyedFate (seed : UInt64) (filter : FaultFilter) (node : UInt8)
    (losePpm tearPpm : UInt32) (f : Fragment) : Fate × Option DiskFaultEvent :=
  let loseId := makeId .sectorLose node 0 f.ordinal
  if fires seed filter loseId losePpm then
    (.lose, some { faultKind := Kind.sectorLose.toUInt8, id := loseId, param := f.ordinal })
  else if f.bytes.length ≥ 2 then
    let tearId := makeId .sectorTear node 0 f.ordinal
    if fires seed filter tearId tearPpm then
      let pref := 1 + (below (draw seed tearId 1) (f.bytes.length - 1).toUInt64).toNat
      (.tear pref, some { faultKind := Kind.sectorTear.toUInt8, id := tearId, param := pref.toUInt64 })
    else
      (.keep, none)
  else
    (.keep, none)

/-- Keyed fate function indexed by position in `s.pending`. -/
def keyedFateAt (s : File) (seed : UInt64) (filter : FaultFilter) (node : UInt8)
    (losePpm tearPpm : UInt32) (idx : Nat) : Fate :=
  match s.pending[idx]? with
  | some f => (keyedFate seed filter node losePpm tearPpm f).1
  | none   => .keep

/-- Executable crash resolution using RFC-0002 keyed fates; returns crashed file and fired faults. -/
def File.crashKeyed (s : File) (seed : UInt64) (filter : FaultFilter) (node : UInt8)
    (losePpm tearPpm : UInt32) : File × List DiskFaultEvent :=
  let faults := s.pending.filterMap (fun f => (keyedFate seed filter node losePpm tearPpm f).2)
  (s.crash (keyedFateAt s seed filter node losePpm tearPpm), faults)

/-- Optional snapshot rollback fault on file 0 (RFC-0004#rollback). -/
def File.rollback (s : File) (seed : UInt64) (filter : FaultFilter) (node : UInt8)
    (incarnation : UInt64) (rollbackPpm : UInt32) : File × Option DiskFaultEvent :=
  if rollbackPpm > 0 && !s.history.isEmpty then
    let rbId := makeId .rollback node 0 incarnation
    if fires seed filter rbId rollbackPpm then
      let depth := 1 + (below (draw seed rbId 1) 4).toNat
      let clamped := min depth s.history.length
      let img := s.history.getD (s.history.length - clamped) s.durable
      ({ durable := img, pending := [], history := [] },
        some { faultKind := Kind.rollback.toUInt8, id := rbId, param := depth.toUInt64 })
    else
      (s, none)
  else
    (s, none)

-- RFC-0004 testing guards
#guard
  let (frags, nextOrd) := splitSectors 0 500 (List.replicate 1300 0xAB)
  frags.map (fun f => f.bytes.length) == [12, 512, 512, 264]
    && frags.map (fun f => f.offset) == [500, 512, 1024, 1536]
    && frags.map (fun f => f.ordinal) == [0, 1, 2, 3]
    && nextOrd == 4

-- Empty write creates no fragment
#guard (splitSectors 7 100 []).1 == [] && (splitSectors 7 100 []).2 == 7

-- Hole reads as zeros when first extending fragment is lost and second survives
#guard
  let f0 : File := {}
  let (f1, o1) := f0.write 0 0 [1, 2, 3, 4]
  let (f2, _)  := f1.write o1 8 [9, 10]
  let crashed  := f2.crash (fun idx => if idx == 0 then .lose else .keep)
  crashed.size == 10 && crashed.read 0 10 == [0, 0, 0, 0, 0, 0, 0, 0, 9, 10]

-- Rollback history keeps at most 4 prior durable images and clamps depth
#guard
  let f0 : File := {}
  let f1 := ((f0.write 0 0 [1]).1).fsync true
  let f2 := ((f1.write 1 0 [2]).1).fsync true
  let f3 := ((f2.write 2 0 [3]).1).fsync true
  let f4 := ((f3.write 3 0 [4]).1).fsync true
  let f5 := ((f4.write 4 0 [5]).1).fsync true
  f5.history.length == 4 && f5.history == [[1], [2], [3], [4]]

end Bloodline.Disk
