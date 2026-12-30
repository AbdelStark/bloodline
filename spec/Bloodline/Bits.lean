namespace Bloodline.Bits

/-- Encode a 16-bit unsigned integer in little-endian byte order. -/
def encodeU16LE (v : UInt16) : List UInt8 :=
  [ (v &&& 0xFF).toUInt8
  , ((v >>> 8) &&& 0xFF).toUInt8
  ]

/-- Encode a 32-bit unsigned integer in little-endian byte order. -/
def encodeU32LE (v : UInt32) : List UInt8 :=
  [ (v &&& 0xFF).toUInt8
  , ((v >>> 8) &&& 0xFF).toUInt8
  , ((v >>> 16) &&& 0xFF).toUInt8
  , ((v >>> 24) &&& 0xFF).toUInt8
  ]

/-- Encode a 64-bit unsigned integer in little-endian byte order. -/
def encodeU64LE (v : UInt64) : List UInt8 :=
  [ (v &&& 0xFF).toUInt8
  , ((v >>> 8) &&& 0xFF).toUInt8
  , ((v >>> 16) &&& 0xFF).toUInt8
  , ((v >>> 24) &&& 0xFF).toUInt8
  , ((v >>> 32) &&& 0xFF).toUInt8
  , ((v >>> 40) &&& 0xFF).toUInt8
  , ((v >>> 48) &&& 0xFF).toUInt8
  , ((v >>> 56) &&& 0xFF).toUInt8
  ]

/-- Decode a 16-bit little-endian unsigned integer from a 2-byte list. -/
def decodeU16LE : List UInt8 → Option UInt16
  | [b0, b1] => some (b0.toUInt16 ||| (b1.toUInt16 <<< 8))
  | _ => none

/-- Decode a 32-bit little-endian unsigned integer from a 4-byte list. -/
def decodeU32LE : List UInt8 → Option UInt32
  | [b0, b1, b2, b3] =>
      some (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24))
  | _ => none

/-- Decode a 64-bit little-endian unsigned integer from an 8-byte list. -/
def decodeU64LE : List UInt8 → Option UInt64
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
      some (b0.toUInt64
        ||| (b1.toUInt64 <<< 8)
        ||| (b2.toUInt64 <<< 16)
        ||| (b3.toUInt64 <<< 24)
        ||| (b4.toUInt64 <<< 32)
        ||| (b5.toUInt64 <<< 40)
        ||| (b6.toUInt64 <<< 48)
        ||| (b7.toUInt64 <<< 56))
  | _ => none

/-- Decode a 16-bit little-endian unsigned integer at `off` in `bs`. -/
def decodeU16LEAt (bs : ByteArray) (off : Nat) : Option UInt16 :=
  if off + 2 ≤ bs.size then
    decodeU16LE [bs.get! off, bs.get! (off + 1)]
  else
    none

/-- Decode a 32-bit little-endian unsigned integer at `off` in `bs`. -/
def decodeU32LEAt (bs : ByteArray) (off : Nat) : Option UInt32 :=
  if off + 4 ≤ bs.size then
    decodeU32LE [bs.get! off, bs.get! (off + 1), bs.get! (off + 2), bs.get! (off + 3)]
  else
    none

/-- Decode a 64-bit little-endian unsigned integer at `off` in `bs`. -/
def decodeU64LEAt (bs : ByteArray) (off : Nat) : Option UInt64 :=
  if off + 8 ≤ bs.size then
    decodeU64LE
      [ bs.get! off, bs.get! (off + 1), bs.get! (off + 2), bs.get! (off + 3)
      , bs.get! (off + 4), bs.get! (off + 5), bs.get! (off + 6), bs.get! (off + 7)
      ]
  else
    none

/-- FNV-1a 64-bit offset basis. -/
def fnv1aOffsetBasis : UInt64 := 14695981039346656037

/-- FNV-1a 64-bit prime. -/
def fnv1aPrime : UInt64 := 1099511628211

/-- Fold one byte into an FNV-1a 64-bit hash state. -/
def fnv1aStep (h : UInt64) (b : UInt8) : UInt64 :=
  (h ^^^ b.toUInt64) * fnv1aPrime

/-- Continue an FNV-1a 64-bit hash over a list of bytes. -/
def fnv1aUpdate (h : UInt64) (bs : List UInt8) : UInt64 :=
  bs.foldl fnv1aStep h

/-- Compute the 64-bit FNV-1a hash of a list of bytes. -/
def fnv1a (bs : List UInt8) : UInt64 :=
  fnv1aUpdate fnv1aOffsetBasis bs

/-- Compute the 64-bit FNV-1a hash of a `ByteArray`. -/
def fnv1aBytes (bs : ByteArray) : UInt64 :=
  bs.foldl fnv1aStep fnv1aOffsetBasis

/-- Reflected CRC-32C (Castagnoli) polynomial. -/
def crc32cPoly : UInt32 := 0x82F63B78

/-- Initial internal state for CRC-32C (pre-inverted). -/
def crc32cInit : UInt32 := 0xFFFFFFFF

private def crc32cBit (crc : UInt32) : UInt32 :=
  if (crc &&& 1) != 0 then (crc >>> 1) ^^^ crc32cPoly else crc >>> 1

/-- Fold one byte into an unfinalized CRC-32C state. -/
def crc32cStep (crc : UInt32) (b : UInt8) : UInt32 :=
  let c := crc ^^^ b.toUInt32
  crc32cBit (crc32cBit (crc32cBit (crc32cBit (crc32cBit (crc32cBit (crc32cBit (crc32cBit c)))))))

/-- Update an unfinalized CRC-32C state with a list of bytes. -/
def crc32cUpdate (state : UInt32) (bs : List UInt8) : UInt32 :=
  bs.foldl crc32cStep state

/-- Finalize a CRC-32C state into its checksum value. -/
def crc32cFinish (state : UInt32) : UInt32 :=
  state ^^^ 0xFFFFFFFF

/-- Compute the CRC-32C (Castagnoli) checksum of a list of bytes. -/
def crc32c (bs : List UInt8) : UInt32 :=
  crc32cFinish (crc32cUpdate crc32cInit bs)

/-- Continue an already-finalized CRC-32C checksum with additional bytes. -/
def crc32cContinue (prevCrc : UInt32) (bs : List UInt8) : UInt32 :=
  crc32cFinish (crc32cUpdate (prevCrc ^^^ 0xFFFFFFFF) bs)

/-- Format a 64-bit unsigned integer as 16 lowercase hexadecimal digits. -/
def hex64 (v : UInt64) : String :=
  let hexDigit (n : UInt64) : Char :=
    let d := (n &&& 0xF).toNat
    if d < 10 then Char.ofNat ('0'.toNat + d) else Char.ofNat ('a'.toNat + (d - 10))
  let shifts : List UInt64 := [60, 56, 52, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4, 0]
  String.ofList (shifts.map (fun s => hexDigit (v >>> s)))

/-- Format a list of bytes as lowercase hexadecimal digits. -/
def bytesToHex (bs : List UInt8) : String :=
  let nibble (n : UInt8) : Char :=
    let d := (n &&& 0xF).toNat
    if d < 10 then Char.ofNat ('0'.toNat + d) else Char.ofNat ('a'.toNat + (d - 10))
  String.ofList (bs.flatMap (fun (b : UInt8) => [nibble (b >>> 4), nibble b]))

/-- Round-trip theorem for little-endian `UInt32` encoding. -/
theorem decodeU32LE_encodeU32LE (v : UInt32) : decodeU32LE (encodeU32LE v) = some v := by
  simp only [decodeU32LE, encodeU32LE]
  congr 1
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt32.toBitVec_toUInt8, UInt32.toBitVec_and, UInt32.toBitVec_shiftRight,
    BitVec.getElem_or, BitVec.getElem_setWidth]
  have h255_8 : ∀ k (hk : k < 8), (BitVec.ofNat 8 255)[k]'(by omega) = true := by
    intro k hk; match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide +revert
  have h255_32 : ∀ k (hk : k < 8), (BitVec.ofNat 32 255)[k]'(by omega) = true := by
    intro k hk; match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide +revert
  have h8 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases h8 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hlt : i < 16 ∧ i < 24 := by omega
    simp [h, hlt, h255_8, BitVec.getLsbD_eq_getElem hi]
  · have hlt : ¬(i < 8) ∧ i < 16 ∧ i < 24 ∧ i - 8 < 8 := by omega
    have heq : 8 + (i - 8) = i := by omega
    simp [h1, hlt, h255_32, heq, BitVec.getLsbD_eq_getElem hi]
  · have hlt : ¬(i < 8) ∧ ¬(i < 16) ∧ ¬(i - 8 < 8) ∧ i < 24 ∧ i - 16 < 8 := by omega
    have heq : 16 + (i - 16) = i := by omega
    simp [hlt, h255_32, heq, BitVec.getLsbD_eq_getElem hi]
  · have hlt : ¬(i < 8) ∧ ¬(i < 16) ∧ ¬(i < 24) ∧ ¬(i - 8 < 8) ∧ ¬(i - 16 < 8) ∧ i - 24 < 8 := by omega
    have heq : 24 + (i - 24) = i := by omega
    simp [hlt, h255_32, heq, BitVec.getLsbD_eq_getElem hi]

#guard decodeU16LE (encodeU16LE 0x1234) == some 0x1234
#guard decodeU32LE (encodeU32LE 0x12345678) == some 0x12345678
#guard decodeU64LE (encodeU64LE 0x0123456789ABCDEF) == some 0x0123456789ABCDEF
#guard fnv1a ("123456789".toUTF8.toList) == 492395637191921148
#guard crc32c ("123456789".toUTF8.toList) == 3808858755
#guard crc32cContinue (crc32c ("1234".toUTF8.toList)) ("56789".toUTF8.toList) == 3808858755
#guard hex64 0x0123456789abcdef == "0123456789abcdef"

end Bloodline.Bits
