namespace Bloodline.Random

/-- SplitMix64 Weyl increment. -/
def gamma : UInt64 := 11400714819323198485

/-- SplitMix64 finalizer (RFC-0002). -/
def mix (z : UInt64) : UInt64 :=
  let a := (z ^^^ (z >>> 30)) * 13787848793156543929
  let b := (a ^^^ (a >>> 27)) * 10723151780598845931
  b ^^^ (b >>> 31)

/-- Pure keyed draw function (RFC-0002). -/
def draw (seed id lane : UInt64) : UInt64 :=
  let h0 := mix (seed + gamma)
  let h1 := mix ((h0 ^^^ id) + gamma)
  mix ((h1 ^^^ lane) + gamma)

/-- Map a 64-bit draw into `0..n` without a loop. Requires `1 ≤ n < 2^32`. -/
def below (x n : UInt64) : UInt64 :=
  ((x >>> 32) * n) >>> 32

/-- True with probability `ppm / 1_000_000`. -/
def chance (x : UInt64) (ppm : UInt32) : Bool :=
  below x 1000000 < ppm.toUInt64

/-- Fault and non-fault identifier kinds (RFC-0002#identifier-layout). -/
inductive Kind where
  | drop
  | duplicate
  | reorder
  | partition
  | crash
  | clockJump
  | sectorLose
  | sectorTear
  | rollback
  | drift
  | latency
  | nodeRng
  | requestArg
  deriving Repr, DecidableEq

/-- Wire numeric code for each identifier kind. -/
def Kind.toUInt8 : Kind → UInt8
  | .drop       => 1
  | .duplicate  => 2
  | .reorder    => 3
  | .partition  => 4
  | .crash      => 5
  | .clockJump  => 6
  | .sectorLose => 7
  | .sectorTear => 8
  | .rollback   => 9
  | .drift      => 10
  | .latency    => 32
  | .nodeRng    => 33
  | .requestArg => 34

/-- Construct a 64-bit decision identifier: `kind << 56 | x << 48 | y << 40 | n` (`n < 2^40`). -/
def makeId (kind : Kind) (x y : UInt8) (n : UInt64) : UInt64 :=
  (kind.toUInt8.toUInt64 <<< 56)
    ||| (x.toUInt64 <<< 48)
    ||| (y.toUInt64 <<< 40)
    ||| (n &&& 0xFFFFFFFFFF)

/-- Fault suppression filter used by the trace shrinker (RFC-0002#fault-filter). -/
inductive FaultFilter where
  | all
  | only (ids : List UInt64)
  deriving Repr, DecidableEq

/-- Whether `filter` permits fault `id` to fire. -/
def FaultFilter.allows (filter : FaultFilter) (id : UInt64) : Bool :=
  match filter with
  | .all => true
  | .only ids => ids.elem id

/-- Whether a fault with probability `ppm` fires under `seed` and `filter`. -/
def fires (seed : UInt64) (filter : FaultFilter) (id : UInt64) (ppm : UInt32) : Bool :=
  ppm > 0 && chance (draw seed id 0) ppm && filter.allows id

/-- Per-incarnation sequential SplitMix64 stream for protocol `Rng` calls. -/
structure NodeRng where
  state : UInt64
  deriving Repr, DecidableEq

/-- Seed a node's incarnation RNG stream from the keyed `NodeRng` identifier. -/
def NodeRng.init (seed : UInt64) (node : UInt8) (incarnation : UInt64) : NodeRng :=
  { state := draw seed (makeId .nodeRng node 0 incarnation) 0 }

/-- Advance the per-incarnation SplitMix64 stream by one 64-bit output. -/
def NodeRng.next (r : NodeRng) : UInt64 × NodeRng :=
  let s := r.state + gamma
  (mix s, { state := s })

/-- Draw a value in `0..n` from the per-incarnation stream (`1 ≤ n < 2^32`). -/
def NodeRng.below (r : NodeRng) (n : UInt64) : UInt64 × NodeRng :=
  let (v, r') := r.next
  (Bloodline.Random.below v n, r')

/-- `below x n` is strictly less than `n` whenever `1 ≤ n < 2^32`. -/
theorem below_lt (x n : UInt64) (h1 : 1 ≤ n.toNat) (h2 : n.toNat < 2 ^ 32) :
    (below x n).toNat < n.toNat := by
  unfold below
  have hx : x.toNat < 2 ^ 64 := x.toFin.isLt
  have hshift_x : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have hhi : (x >>> 32).toNat < 2 ^ 32 := by
    rw [hshift_x]
    omega
  have hprod_lt : (x >>> 32).toNat * n.toNat < 2 ^ 64 := by
    have h1' : (x >>> 32).toNat * n.toNat < 2 ^ 32 * 2 ^ 32 :=
      Nat.mul_lt_mul_of_lt_of_lt hhi h2
    exact Nat.lt_of_lt_of_le h1' (by decide)
  have hmul : ((x >>> 32) * n).toNat = (x >>> 32).toNat * n.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hprod_lt]
  have hshift_res : (((x >>> 32) * n) >>> 32).toNat = ((x >>> 32) * n).toNat / 2 ^ 32 := by
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rw [hshift_res, hmul]
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32)]
  have hstep : (x >>> 32).toNat * n.toNat < 2 ^ 32 * n.toNat :=
    Nat.mul_lt_mul_of_pos_right hhi (by omega)
  simpa [Nat.mul_comm] using hstep

-- RFC-0002 test vectors
#guard draw 0 0 0 == 2558736989570252433
#guard below (draw 0 0 0) 1000000 == 138709
#guard draw 1 0 0 == 12793040940332582595
#guard below (draw 1 0 0) 1000000 == 693512
#guard draw 42 72057594037927936 0 == 6371920132254204598
#guard below (draw 42 72057594037927936 0) 1000000 == 345422
#guard draw 42 72057594037927936 1 == 3146991534126517238
#guard below (draw 42 72057594037927936 1) 1000000 == 170598
#guard draw 18446744073709551615 18446744073709551615 7 == 12554134599734587948
#guard below (draw 18446744073709551615 18446744073709551615 7) 1000000 == 680561
#guard makeId .drop 0 0 0 == 72057594037927936

end Bloodline.Random
