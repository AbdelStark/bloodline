import Bloodline.Bits

namespace Bloodline.Config

open Bloodline.Bits

/-- Protocol selector (RFC-0006). -/
inductive Protocol where
  | raft
  | vein
  | echo
  deriving Repr, DecidableEq

/-- Wire numeric code for each protocol. -/
def Protocol.toUInt8 : Protocol → UInt8
  | .raft => 1
  | .vein => 2
  | .echo => 3

/-- Named chaos profiles (RFC-0006#named-profiles). -/
inductive Profile where
  | calm
  | default
  | storm
  deriving Repr, DecidableEq

/-- Typed configuration codec and validation error (RFC-0006). -/
inductive ConfigError where
  | length (got : Nat)
  | version (got : UInt8)
  | unknownProtocol (got : UInt8)
  | unknownBug (protocol : UInt8) (got : UInt8)
  | outOfRange (offset : UInt8) (value : UInt64)
  deriving Repr, DecidableEq

/-- Version 1 run configuration (80 bytes little-endian, RFC-0006). -/
structure Config where
  version          : UInt8
  protocol         : UInt8
  bug              : UInt8
  nodes            : UInt8
  maxEvents        : UInt32
  epochUs          : UInt32
  latencyMinUs     : UInt32
  latencyMaxUs     : UInt32
  dropPpm          : UInt32
  dupPpm           : UInt32
  reorderPpm       : UInt32
  reorderWindowUs  : UInt32
  partitionPpm     : UInt32
  partitionAsymPpm : UInt32
  crashPpm         : UInt32
  downtimeMaxUs    : UInt32
  clockDriftPpm    : UInt32
  clockJumpPpm     : UInt32
  clockJumpMaxUs   : UInt32
  diskLosePpm      : UInt32
  diskTearPpm      : UInt32
  rollbackPpm      : UInt32
  clientIntervalUs : UInt32
  deriving Repr, DecidableEq

/-- Construct a named profile for the given protocol (RFC-0006#named-profiles). -/
def profile (p : Profile) (proto : Protocol) : Config :=
  let defaultNodes : UInt8 := match proto with
    | .raft => 3
    | .vein => 1
    | .echo => 3
  let base : Config := {
    version          := 1
    protocol         := proto.toUInt8
    bug              := 0
    nodes            := defaultNodes
    maxEvents        := 20000
    epochUs          := 500000
    latencyMinUs     := 1000
    latencyMaxUs     := 10000
    dropPpm          := 0
    dupPpm           := 0
    reorderPpm       := 0
    reorderWindowUs  := 20000
    partitionPpm     := 0
    partitionAsymPpm := 0
    crashPpm         := 0
    downtimeMaxUs    := 300000
    clockDriftPpm    := 0
    clockJumpPpm     := 0
    clockJumpMaxUs   := 5000000
    diskLosePpm      := 0
    diskTearPpm      := 0
    rollbackPpm      := 0
    clientIntervalUs := 20000
  }
  match p with
  | .calm => base
  | .default =>
      { base with
        dropPpm          := 10000
        dupPpm           := 5000
        reorderPpm       := 20000
        reorderWindowUs  := 20000
        partitionPpm     := 100000
        partitionAsymPpm := 300000
        crashPpm         := 50000
        clockDriftPpm    := 200
        clockJumpPpm     := 10000
        clockJumpMaxUs   := 5000000
        diskLosePpm      := 300000
        diskTearPpm      := 100000
      }
  | .storm =>
      { base with
        dropPpm          := 100000
        dupPpm           := 50000
        reorderPpm       := 200000
        reorderWindowUs  := 50000
        partitionPpm     := 300000
        partitionAsymPpm := 300000
        crashPpm         := 200000
        clockDriftPpm    := 10000
        clockJumpPpm     := 100000
        clockJumpMaxUs   := 5000000
        diskLosePpm      := 500000
        diskTearPpm      := 300000
      }

private def checkRange (offset : UInt8) (v lo hi : UInt32) : Except ConfigError Unit :=
  if v < lo || v > hi then .error (.outOfRange offset v.toUInt64) else .ok ()

/-- Validate all bounds and cross-field constraints (RFC-0003#configuration-bounds, RFC-0006). -/
def validate (c : Config) : Except ConfigError Unit := do
  if c.version != 1 then
    throw (.version c.version)
  if c.protocol != 1 && c.protocol != 2 && c.protocol != 3 then
    throw (.unknownProtocol c.protocol)
  let maxBug : UInt8 := if c.protocol == 1 then 2 else if c.protocol == 2 then 1 else 0
  if c.bug > maxBug then
    throw (.unknownBug c.protocol c.bug)
  if c.protocol == 1 then
    if c.nodes != 3 && c.nodes != 5 then
      throw (.outOfRange 3 c.nodes.toUInt64)
  else
    if c.nodes < 1 || c.nodes > 8 then
      throw (.outOfRange 3 c.nodes.toUInt64)
  checkRange 4  c.maxEvents        1     10000000
  checkRange 8  c.epochUs          1000  60000000
  checkRange 12 c.latencyMinUs     1     10000000
  checkRange 16 c.latencyMaxUs     1     10000000
  if c.latencyMinUs > c.latencyMaxUs then
    throw (.outOfRange 16 c.latencyMaxUs.toUInt64)
  checkRange 20 c.dropPpm          0     1000000
  checkRange 24 c.dupPpm           0     1000000
  checkRange 28 c.reorderPpm       0     1000000
  checkRange 32 c.reorderWindowUs  1     60000000
  checkRange 36 c.partitionPpm     0     1000000
  checkRange 40 c.partitionAsymPpm 0     1000000
  checkRange 44 c.crashPpm         0     1000000
  checkRange 48 c.downtimeMaxUs    1     60000000
  checkRange 52 c.clockDriftPpm    0     100000
  checkRange 56 c.clockJumpPpm     0     1000000
  checkRange 60 c.clockJumpMaxUs   1     60000000
  checkRange 64 c.diskLosePpm      0     1000000
  checkRange 68 c.diskTearPpm      0     1000000
  checkRange 72 c.rollbackPpm      0     1000000
  if c.protocol == 1 && c.rollbackPpm != 0 then
    throw (.outOfRange 72 c.rollbackPpm.toUInt64)
  if c.clientIntervalUs != 0 && (c.clientIntervalUs < 100 || c.clientIntervalUs > 60000000) then
    throw (.outOfRange 76 c.clientIntervalUs.toUInt64)
  pure ()

/-- Encode a `Config` into its canonical 80-byte little-endian representation. -/
def encode (c : Config) : List UInt8 :=
  c.version :: c.protocol :: c.bug :: c.nodes
    :: (encodeU32LE c.maxEvents
    ++ (encodeU32LE c.epochUs
    ++ (encodeU32LE c.latencyMinUs
    ++ (encodeU32LE c.latencyMaxUs
    ++ (encodeU32LE c.dropPpm
    ++ (encodeU32LE c.dupPpm
    ++ (encodeU32LE c.reorderPpm
    ++ (encodeU32LE c.reorderWindowUs
    ++ (encodeU32LE c.partitionPpm
    ++ (encodeU32LE c.partitionAsymPpm
    ++ (encodeU32LE c.crashPpm
    ++ (encodeU32LE c.downtimeMaxUs
    ++ (encodeU32LE c.clockDriftPpm
    ++ (encodeU32LE c.clockJumpPpm
    ++ (encodeU32LE c.clockJumpMaxUs
    ++ (encodeU32LE c.diskLosePpm
    ++ (encodeU32LE c.diskTearPpm
    ++ (encodeU32LE c.rollbackPpm
    ++ encodeU32LE c.clientIntervalUs))))))))))))))))))

private def takeU32 : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
      match decodeU32LE [b0, b1, b2, b3] with
      | some v => some (v, rest)
      | none => none
  | _ => none

private theorem takeU32_encode (v : UInt32) (rest : List UInt8) :
    takeU32 (encodeU32LE v ++ rest) = some (v, rest) := by
  have h := decodeU32LE_encodeU32LE v
  simp only [encodeU32LE] at h ⊢
  simp only [List.cons_append, List.nil_append, takeU32, h]

private theorem takeU32_encode_end (v : UInt32) :
    takeU32 (encodeU32LE v) = some (v, []) := by
  simpa using takeU32_encode v []

private def decodeRaw : List UInt8 → Option Config
  | version :: protocol :: bug :: nodes :: r0 => do
      let (maxEvents,        r1) ← takeU32 r0
      let (epochUs,          r2) ← takeU32 r1
      let (latencyMinUs,     r3) ← takeU32 r2
      let (latencyMaxUs,     r4) ← takeU32 r3
      let (dropPpm,          r5) ← takeU32 r4
      let (dupPpm,           r6) ← takeU32 r5
      let (reorderPpm,       r7) ← takeU32 r6
      let (reorderWindowUs,  r8) ← takeU32 r7
      let (partitionPpm,     r9) ← takeU32 r8
      let (partitionAsymPpm, r10) ← takeU32 r9
      let (crashPpm,         r11) ← takeU32 r10
      let (downtimeMaxUs,    r12) ← takeU32 r11
      let (clockDriftPpm,    r13) ← takeU32 r12
      let (clockJumpPpm,     r14) ← takeU32 r13
      let (clockJumpMaxUs,   r15) ← takeU32 r14
      let (diskLosePpm,      r16) ← takeU32 r15
      let (diskTearPpm,      r17) ← takeU32 r16
      let (rollbackPpm,      r18) ← takeU32 r17
      let (clientIntervalUs, r19) ← takeU32 r18
      match r19 with
      | [] =>
          some {
            version, protocol, bug, nodes,
            maxEvents, epochUs, latencyMinUs, latencyMaxUs,
            dropPpm, dupPpm, reorderPpm, reorderWindowUs,
            partitionPpm, partitionAsymPpm, crashPpm, downtimeMaxUs,
            clockDriftPpm, clockJumpPpm, clockJumpMaxUs,
            diskLosePpm, diskTearPpm, rollbackPpm, clientIntervalUs
          }
      | _ :: _ => none
  | _ => none

/-- Decode and validate an 80-byte little-endian configuration (RFC-0006). -/
def decode (bs : List UInt8) : Except ConfigError Config :=
  if bs.length != 80 then
    .error (.length bs.length)
  else
    match decodeRaw bs with
    | none => .error (.length bs.length)
    | some c =>
        match validate c with
        | .ok () => .ok c
        | .error e => .error e

private theorem encodeU32LE_length (v : UInt32) : (encodeU32LE v).length = 4 := rfl

/-- `encode c` always has length 80. -/
theorem encode_length (c : Config) : (encode c).length = 80 := by
  simp only [encode, List.length_cons, List.length_append, encodeU32LE_length]

private theorem decodeRaw_encode (c : Config) : decodeRaw (encode c) = some c := by
  cases c
  simp only [encode, decodeRaw, bind, Option.bind, takeU32_encode, takeU32_encode_end]

/-- Round-trip theorem: decoding the encoding of any valid `Config` recovers `c`. -/
theorem decode_encode (c : Config) (hv : validate c = .ok ()) :
    decode (encode c) = .ok c := by
  unfold decode
  simp only [encode_length, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    decodeRaw_encode, hv]

private def b64UrlChar (idx : UInt32) : Char :=
  let n := idx.toNat
  if n < 26 then Char.ofNat ('A'.toNat + n)
  else if n < 52 then Char.ofNat ('a'.toNat + (n - 26))
  else if n < 62 then Char.ofNat ('0'.toNat + (n - 52))
  else if n == 62 then '-'
  else '_'

private def b64UrlVal (c : Char) : Option UInt32 :=
  let n := c.toNat
  if 'A'.toNat ≤ n && n ≤ 'Z'.toNat then some (n - 'A'.toNat).toUInt32
  else if 'a'.toNat ≤ n && n ≤ 'z'.toNat then some (n - 'a'.toNat + 26).toUInt32
  else if '0'.toNat ≤ n && n ≤ '9'.toNat then some (n - '0'.toNat + 52).toUInt32
  else if c == '-' then some 62
  else if c == '_' then some 63
  else none

private def base64urlEncodeAux : List UInt8 → List Char
  | [] => []
  | [b0] =>
      let v := b0.toUInt32
      [b64UrlChar (v >>> 2), b64UrlChar ((v &&& 0x3) <<< 4)]
  | [b0, b1] =>
      let v := (b0.toUInt32 <<< 8) ||| b1.toUInt32
      [b64UrlChar (v >>> 10), b64UrlChar ((v >>> 4) &&& 0x3F), b64UrlChar ((v &&& 0xF) <<< 2)]
  | b0 :: b1 :: b2 :: rest =>
      let v := (b0.toUInt32 <<< 16) ||| (b1.toUInt32 <<< 8) ||| b2.toUInt32
      b64UrlChar (v >>> 18)
        :: b64UrlChar ((v >>> 12) &&& 0x3F)
        :: b64UrlChar ((v >>> 6) &&& 0x3F)
        :: b64UrlChar (v &&& 0x3F)
        :: base64urlEncodeAux rest

/-- RFC 4648 section 5 unpadded base64url encoding. -/
def base64urlEncode (bs : List UInt8) : String :=
  String.ofList (base64urlEncodeAux bs)

private def base64urlDecodeAux : List Char → Option (List UInt8)
  | [] => some []
  | [_] => none
  | [c0, c1] => do
      let v0 ← b64UrlVal c0
      let v1 ← b64UrlVal c1
      if (v1 &&& 0xF) != 0 then none
      pure [((v0 <<< 2) ||| (v1 >>> 4)).toUInt8]
  | [c0, c1, c2] => do
      let v0 ← b64UrlVal c0
      let v1 ← b64UrlVal c1
      let v2 ← b64UrlVal c2
      if (v2 &&& 0x3) != 0 then none
      let v := (v0 <<< 12) ||| (v1 <<< 6) ||| v2
      pure [((v >>> 10) &&& 0xFF).toUInt8, ((v >>> 2) &&& 0xFF).toUInt8]
  | c0 :: c1 :: c2 :: c3 :: rest => do
      let v0 ← b64UrlVal c0
      let v1 ← b64UrlVal c1
      let v2 ← b64UrlVal c2
      let v3 ← b64UrlVal c3
      let v := (v0 <<< 18) ||| (v1 <<< 12) ||| (v2 <<< 6) ||| v3
      let tail ← base64urlDecodeAux rest
      pure (((v >>> 16) &&& 0xFF).toUInt8 :: ((v >>> 8) &&& 0xFF).toUInt8 :: (v &&& 0xFF).toUInt8 :: tail)

/-- Strict RFC 4648 section 5 unpadded base64url decoding (rejects padding and non-canonical trailing bits). -/
def base64urlDecode (s : String) : Option (List UInt8) :=
  base64urlDecodeAux s.toList

/-- Encode a `Config` to its 107-character unpadded base64url share-link string. -/
def encodeBase64url (c : Config) : String :=
  base64urlEncode (encode c)

/-- Decode a `Config` from an unpadded base64url string. -/
def decodeBase64url (s : String) : Except ConfigError Config :=
  match base64urlDecode s with
  | none => .error (.length s.length)
  | some bs => decode bs

private instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error e1, .error e2 => e1 == e2
    | _, _ => false

-- Profile validity and round-trip guards
#guard validate (profile .calm .raft) == .ok ()
#guard validate (profile .default .raft) == .ok ()
#guard validate (profile .storm .raft) == .ok ()
#guard validate (profile .calm .vein) == .ok ()
#guard validate (profile .default .vein) == .ok ()
#guard validate (profile .storm .vein) == .ok ()
#guard validate (profile .calm .echo) == .ok ()
#guard validate (profile .default .echo) == .ok ()
#guard validate (profile .storm .echo) == .ok ()
#guard (encode (profile .default .raft)).length == 80
#guard (encodeBase64url (profile .default .raft)).length == 107
#guard bytesToHex (encode (profile .default .raft)) ==
  "01010003204e000020a10700e8030000102700001027000088130000204e0000204e0000a0860100e093040050c30000e0930400c800000010270000404b4c00e0930400a086010000000000204e0000"
#guard encodeBase64url (profile .default .raft) ==
  "AQEAAyBOAAAgoQcA6AMAABAnAAAQJwAAiBMAACBOAAAgTgAAoIYBAOCTBABQwwAA4JMEAMgAAAAQJwAAQEtMAOCTBACghgEAAAAAACBOAAA"
#guard decodeBase64url (encodeBase64url (profile .default .raft)) == .ok (profile .default .raft)
#guard base64urlDecode "AQEAAyBOAAAgoQcA6AMAABAnAAAQJwAAiBMAACBOAAAgTgAAoIYBAOCTBABQwwAA4JMEAMgAAAAQJwAAQEtMAOCTBACghgEAAAAAACBOAAA=" == none

-- Length rejection: 79 and 81 bytes
#guard decode (List.replicate 79 0) == .error (.length 79)
#guard decode (List.replicate 81 0) == .error (.length 81)

-- Version, protocol, and bug errors
#guard validate { profile .default .raft with version := 2 } == .error (.version 2)
#guard validate { profile .default .raft with protocol := 4 } == .error (.unknownProtocol 4)
#guard validate { profile .default .raft with bug := 2 } == .ok ()
#guard validate { profile .default .raft with bug := 3 } == .error (.unknownBug 1 3)
#guard validate { profile .default .vein with bug := 1 } == .ok ()
#guard validate { profile .default .vein with bug := 2 } == .error (.unknownBug 2 2)
#guard validate { profile .default .echo with bug := 0 } == .ok ()
#guard validate { profile .default .echo with bug := 1 } == .error (.unknownBug 3 1)

-- Bounds at limit and one step outside
#guard validate { profile .default .raft with nodes := 3 } == .ok ()
#guard validate { profile .default .raft with nodes := 5 } == .ok ()
#guard validate { profile .default .raft with nodes := 4 } == .error (.outOfRange 3 4)
#guard validate { profile .default .echo with nodes := 1 } == .ok ()
#guard validate { profile .default .echo with nodes := 8 } == .ok ()
#guard validate { profile .default .echo with nodes := 0 } == .error (.outOfRange 3 0)
#guard validate { profile .default .echo with nodes := 9 } == .error (.outOfRange 3 9)

#guard validate { profile .default .raft with maxEvents := 1 } == .ok ()
#guard validate { profile .default .raft with maxEvents := 10000000 } == .ok ()
#guard validate { profile .default .raft with maxEvents := 0 } == .error (.outOfRange 4 0)
#guard validate { profile .default .raft with maxEvents := 10000001 } == .error (.outOfRange 4 10000001)

#guard validate { profile .default .raft with epochUs := 1000 } == .ok ()
#guard validate { profile .default .raft with epochUs := 60000000 } == .ok ()
#guard validate { profile .default .raft with epochUs := 999 } == .error (.outOfRange 8 999)
#guard validate { profile .default .raft with epochUs := 60000001 } == .error (.outOfRange 8 60000001)

#guard validate { profile .default .raft with latencyMinUs := 1, latencyMaxUs := 1 } == .ok ()
#guard validate { profile .default .raft with latencyMinUs := 10000000, latencyMaxUs := 10000000 } == .ok ()
#guard validate { profile .default .raft with latencyMinUs := 0 } == .error (.outOfRange 12 0)
#guard validate { profile .default .raft with latencyMinUs := 10000001 } == .error (.outOfRange 12 10000001)
#guard validate { profile .default .raft with latencyMaxUs := 0 } == .error (.outOfRange 16 0)
#guard validate { profile .default .raft with latencyMaxUs := 10000001 } == .error (.outOfRange 16 10000001)
#guard validate { profile .default .raft with latencyMinUs := 100, latencyMaxUs := 99 } == .error (.outOfRange 16 99)

#guard validate { profile .default .raft with dropPpm := 1000000 } == .ok ()
#guard validate { profile .default .raft with dropPpm := 1000001 } == .error (.outOfRange 20 1000001)
#guard validate { profile .default .raft with dupPpm := 1000000 } == .ok ()
#guard validate { profile .default .raft with dupPpm := 1000001 } == .error (.outOfRange 24 1000001)
#guard validate { profile .default .raft with reorderPpm := 1000000 } == .ok ()
#guard validate { profile .default .raft with reorderPpm := 1000001 } == .error (.outOfRange 28 1000001)

#guard validate { profile .default .raft with reorderWindowUs := 1 } == .ok ()
#guard validate { profile .default .raft with reorderWindowUs := 60000000 } == .ok ()
#guard validate { profile .default .raft with reorderWindowUs := 0 } == .error (.outOfRange 32 0)
#guard validate { profile .default .raft with reorderWindowUs := 60000001 } == .error (.outOfRange 32 60000001)

#guard validate { profile .default .raft with partitionPpm := 1000000 } == .ok ()
#guard validate { profile .default .raft with partitionPpm := 1000001 } == .error (.outOfRange 36 1000001)
#guard validate { profile .default .raft with partitionAsymPpm := 1000000 } == .ok ()
#guard validate { profile .default .raft with partitionAsymPpm := 1000001 } == .error (.outOfRange 40 1000001)
#guard validate { profile .default .raft with crashPpm := 1000000 } == .ok ()
#guard validate { profile .default .raft with crashPpm := 1000001 } == .error (.outOfRange 44 1000001)

#guard validate { profile .default .raft with downtimeMaxUs := 1 } == .ok ()
#guard validate { profile .default .raft with downtimeMaxUs := 60000000 } == .ok ()
#guard validate { profile .default .raft with downtimeMaxUs := 0 } == .error (.outOfRange 48 0)
#guard validate { profile .default .raft with downtimeMaxUs := 60000001 } == .error (.outOfRange 48 60000001)

#guard validate { profile .default .raft with clockDriftPpm := 100000 } == .ok ()
#guard validate { profile .default .raft with clockDriftPpm := 100001 } == .error (.outOfRange 52 100001)
#guard validate { profile .default .raft with clockJumpPpm := 1000000 } == .ok ()
#guard validate { profile .default .raft with clockJumpPpm := 1000001 } == .error (.outOfRange 56 1000001)

#guard validate { profile .default .raft with clockJumpMaxUs := 1 } == .ok ()
#guard validate { profile .default .raft with clockJumpMaxUs := 60000000 } == .ok ()
#guard validate { profile .default .raft with clockJumpMaxUs := 0 } == .error (.outOfRange 60 0)
#guard validate { profile .default .raft with clockJumpMaxUs := 60000001 } == .error (.outOfRange 60 60000001)

#guard validate { profile .default .raft with diskLosePpm := 1000000 } == .ok ()
#guard validate { profile .default .raft with diskLosePpm := 1000001 } == .error (.outOfRange 64 1000001)
#guard validate { profile .default .raft with diskTearPpm := 1000000 } == .ok ()
#guard validate { profile .default .raft with diskTearPpm := 1000001 } == .error (.outOfRange 68 1000001)

#guard validate { profile .default .vein with rollbackPpm := 1000000 } == .ok ()
#guard validate { profile .default .vein with rollbackPpm := 1000001 } == .error (.outOfRange 72 1000001)
#guard validate { profile .default .raft with rollbackPpm := 1 } == .error (.outOfRange 72 1)

#guard validate { profile .default .raft with clientIntervalUs := 0 } == .ok ()
#guard validate { profile .default .raft with clientIntervalUs := 100 } == .ok ()
#guard validate { profile .default .raft with clientIntervalUs := 60000000 } == .ok ()
#guard validate { profile .default .raft with clientIntervalUs := 99 } == .error (.outOfRange 76 99)
#guard validate { profile .default .raft with clientIntervalUs := 60000001 } == .error (.outOfRange 76 60000001)

end Bloodline.Config
