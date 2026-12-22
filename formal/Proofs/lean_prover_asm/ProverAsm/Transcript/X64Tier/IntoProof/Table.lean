module

public import ProverAsm.Transcript.X64Tier.IntoProof.Slots

/-!
# `into_proof` as a table of cuts

`node j`, `fact j`: the cuts after the entry and their facts, `0` to `8`: `c1`, `c3`, `c3b`, `c6`,
`cr`, `c8`, `c10`, `c12`, `c12r`. `μ`: the measure that every step decreases. In the first loop it
is `8` times the bytes left to append plus the cursor, plus the cut's place in the loop's order; in
the second, `3` times the openings left to free, plus its place; every value of the first loop is
above the second's.
-/

namespace ProverAsm.Transcript.X64Tier.IntoProof

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The cuts after the entry. -/
def node : Nat → Cut2
  | 0 => c1 | 1 => c3 | 2 => c3b | 3 => c6 | 4 => cr | 5 => c8 | 6 => c10 | 7 => c12 | _ => c12r

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (proof : List UInt8)
  (O : List (List UInt8)) (h : PsHeap) (m0 : MachineData)

/-- Their facts. -/
def fact : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => F1 rt σ0 proof O h m0 | 1 => F3 rt σ0 proof O h m0 | 2 => F3b rt σ0 proof O h m0
  | 3 => F6 rt σ0 proof O h m0 | 4 => Fr rt σ0 proof O h m0 | 5 => F8 rt σ0 proof O h m0
  | 6 => F10 rt σ0 proof O h m0 | 7 => F12 rt σ0 proof O h m0 | _ => F12r rt σ0 proof O h m0

end

/-- The cursor: RBP's opening. -/
def cOf (h : PsHeap) (g : Nat → BitVec 64) : Nat := (g 21 - h.openings.ptr).toNat / 24

/-- The bytes of the cursor's opening appended: R14's offset in it. -/
def jOf (h : PsHeap) (g : Nat → BitVec 64) : Nat := (g 22 - slotPtr h (cOf h g)).toNat

/-- The bytes of the openings below `c`. -/
def sumTo (O : List (List UInt8)) (c : Nat) : Nat := ((O.take c).map List.length).sum

/-- **The measure.** -/
def μ (O : List (List UInt8)) (h : PsHeap) : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, g, _ => 3 * O.length + 4 +
      8 * (sumTo O (cOf h g) + (lenAt O (cOf h g) - jOf h g) + cOf h g) + 5
  | 1, g, _ => 3 * O.length + 4 + 8 * (sumTo O (cOf h g) + cOf h g) + 4
  | 2, g, _ => 3 * O.length + 4 + 8 * (sumTo O (cOf h g) + cOf h g) + 3
  | 3, g, _ => 3 * O.length + 4 +
      8 * (sumTo O (cOf h g) + (lenAt O (cOf h g) - jOf h g) + cOf h g) + 2
  | 4, g, _ => 3 * O.length + 4 +
      8 * (sumTo O (cOf h g) + (lenAt O (cOf h g) - jOf h g) + cOf h g) + 7
  | 5, g, _ => 3 * O.length + 4 +
      8 * (sumTo O (cOf h g) + (lenAt O (cOf h g) - jOf h g) + cOf h g) + 6
  | 6, _, _ => 3 * O.length + 3
  | 7, g, _ => 3 * (g 23).toNat + 2
  | _, g, _ => 3 * (g 23).toNat + 1

theorem sumTo_succ {O : List (List UInt8)} {c : Nat} (hc : c < O.length) :
    sumTo O (c + 1) = sumTo O c + lenAt O c := by
  unfold sumTo lenAt
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hc,
    getD_of_lt _ hc]
  simp

/-- The openings from `c` are opening `c`, after those from `c + 1`. -/
theorem pushed_succ {O : List (List UInt8)} {c : Nat} (hc : c < O.length) :
    pushed O c = pushed O (c + 1) ++ O.getD c [] := by
  unfold pushed
  have e : O.drop c = O[c] :: O.drop (c + 1) := List.drop_eq_getElem_cons hc
  rw [e, getD_of_lt _ hc, List.reverse_cons, List.flatten_append, List.flatten_singleton]

theorem take_lenAt (O : List (List UInt8)) (c : Nat) : (O.getD c []).take (lenAt O c) = O.getD c [] :=
  List.take_length

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {sponge : Sponge}
  {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap} {m0 : MachineData}
  (hc : Ctx rt S σ0 sponge proof O h m0)

include hc

/-- The openings' count fits the block: `24 N < 2 ^ 64`. -/
theorem Ctx.count_lt : 24 * O.length < 2 ^ 64 := by
  have hv := hc.psAt.2.2.1
  have hle := hv.2.2.2
  by_cases hN : O.length = 0
  · omega
  · have hcap : h.openings.cap ≠ 0 := cap_ne_of_lt (n := 0) (by omega)
    have hb : (h.openings.ptr, vecSize * h.openings.cap.toNat) ∈ h.blocks := by
      simp [PsHeap.blocks, block_eq hcap]
    have hnw := hc.blockNw hb
    have hnz := hc.nonNull _ hb
    unfold NoWrap at hnw
    simp only [vecSize] at hnw
    have : h.openings.ptr.toNat ≠ 0 := fun h0 => hnz (BitVec.eq_of_toNat_eq (by simpa using h0))
    omega

theorem Ctx.cOf_eq {g : Nat → BitVec 64} {c : Nat} (hcN : c ≤ O.length) (h21 : g 21 = hdrAt h c) :
    cOf h g = c := by
  have := hc.count_lt
  unfold cOf
  rw [h21, hdrAt, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem Ctx.jOf_eq {g : Nat → BitVec 64} {c j : Nat} (hcN : c ≤ O.length) (h21 : g 21 = hdrAt h c)
    (hj : j < 2 ^ 64) (h22 : g 22 = slotPtr h c + BitVec.ofNat 64 j) : jOf h g = j := by
  unfold jOf
  rw [hc.cOf_eq hcN h21, h22, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hj]

/-- The header `c ≤ N` is the openings' pointer only for `c = 0`. -/
theorem Ctx.hdr_eq_ptr {c : Nat} (hcN : c ≤ O.length) (h0 : hdrAt h c = h.openings.ptr) : c = 0 := by
  have hcnt := hc.count_lt
  have hlt : 24 * c < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 24 hcN) hcnt
  have e2 := congrArg BitVec.toNat h0
  unfold hdrAt at e2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at e2
  have hp := h.openings.ptr.isLt
  generalize (2 : Nat) ^ 64 = M at e2 hp hlt
  generalize h.openings.ptr.toNat = P at e2 hp
  rcases Nat.lt_or_ge (P + 24 * c) M with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at e2
    omega
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at e2
    omega

end

end

end ProverAsm.Transcript.X64Tier.IntoProof
