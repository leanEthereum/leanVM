/-
  Rv64mc.Proof.Layout.StackedBlocksBlocks

  The blocks `stacked_blocks` has pushed so far, held by its frame's vector at `top - 88` (`StackedBlocksT`'s header:
  capacity, pointer, length): `Blocks M top L`, the length word `|L|` and element `j` the word `L[j]` at
  `ptr + 8 j`. Each step of the function keeps it or extends it: a call that writes nothing below `NEXT`
  (`blocks_frame`), `reserve(1)` of the full vector by its new buffer's doublewords (`blocks_grown`, from
  `GrownWords.Grown.word`), the push (`blocks_push`), the first block (`blocks_init`) and the result's three stores
  at a slot the caller owns (`blocks_sret`). `stackedBlocksRust_succ` is the Model's filter one column on, and
  `skip_q`, `keep_q`, `skip_o`, `keep_o` read the column's test from its two callees' results.

  ## Main definitions

  * `keep`, `Blocks`

  ## Main results

  * `stackedBlocksRust_succ`, `succ_keep`, `succ_skip`, `blocks_keep`, `blocks_frame`, `blocks_grown`, `blocks_push`,
    `blocks_init`, `blocks_sret`
-/

import Rv64mc.Proof.Layout.StackedBlocksT
import Rv64mc.Proof.Runtime.GrownWords
import Rv64mc.Spec.Layout.Repr

namespace Rv64mc.Proof.Layout.StackedBlocksBlocks

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.StackedBlocksT (RV MemOk)

/-- The column test `stacked_blocks` filters by. -/
def keep (c : Nat) : Bool := (Model.qkeccakSlotRust c).isNone && !Model.isOutputLaneRust c

theorem stackedBlocksRust_succ (c : Nat) :
    Model.stackedBlocksRust (c + 1) = Model.stackedBlocksRust c ++ if keep c then [c] else [] := by
  unfold Model.stackedBlocksRust keep
  rw [List.range_succ, List.filter_append]
  cases h : ((Model.qkeccakSlotRust c).isNone && !Model.isOutputLaneRust c) <;> simp [h]

theorem succ_keep {c : Nat} (h : keep c = true) :
    Model.stackedBlocksRust (c + 1) = Model.stackedBlocksRust c ++ [c] := by
  rw [stackedBlocksRust_succ, h]; rfl

theorem succ_skip {c : Nat} (h : keep c = false) : Model.stackedBlocksRust (c + 1) = Model.stackedBlocksRust c := by
  rw [stackedBlocksRust_succ, h]; simp

theorem stackedBlocksRust_zero : Model.stackedBlocksRust 0 = [] := rfl

/-- `qkeccak_slot`'s result with tag `1`: the column has a slot. -/
theorem skip_q {r : Reg → Word} {o : Option Nat} (h : Spec.Layout.OptUsizeRet r o) (h1 : r .x10 = 1#64) :
    o.isNone = false := by
  cases o with
  | none => simp only [Spec.Layout.OptUsizeRet] at h; rw [h] at h1; exact absurd h1 (by decide)
  | some _ => rfl

/-- `qkeccak_slot`'s result with a tag other than `1`: the column has no slot. -/
theorem keep_q {r : Reg → Word} {o : Option Nat} (h : Spec.Layout.OptUsizeRet r o) (h1 : ¬ r .x10 = 1#64) :
    o.isNone = true := by
  cases o with
  | none => rfl
  | some _ => exact absurd h.1 h1

theorem skip_o {b : Bool} (h0 : ¬ Spec.Layout.ofBool b = 0#64) : b = true := by
  cases b
  · exact absurd rfl h0
  · rfl

theorem keep_o {b : Bool} (h0 : Spec.Layout.ofBool b = 0#64) : b = false := by
  cases b
  · rfl
  · exact absurd h0 (by decide)

/-- **The blocks `L`** in the vector at `top - 88`: its length word `|L|`, element `j` the word `L[j]`. -/
def Blocks (M : MachineState) (top : Word) (L : List Nat) : Prop :=
  (M.getMem (top + 18446744073709551544#64)).toNat = L.length ∧
    ∀ j (h : j < L.length),
      M.getMem (M.getMem (top + 18446744073709551536#64) + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 L[j]

theorem elem_toNat {P : Word} {j c : Nat} (hj : j < c) (hb : P.toNat + 8 * c < 2 ^ 64) :
    (P + BitVec.ofNat 64 (8 * j)).toNat = P.toNat + 8 * j :=
  toNat_add_ofNat (by omega)

/-- **`Blocks` kept** by a memory that agrees on the header and on every heap word below `NEXT`. -/
theorem blocks_keep {env : Env} {m M M' : MachineState} {top : Word} {L : List Nat} (hV : RV env m top M)
    (hB : Blocks M top L)
    (h2 : M'.getMem (top + 18446744073709551536#64) = M.getMem (top + 18446744073709551536#64))
    (h3 : M'.getMem (top + 18446744073709551544#64) = M.getMem (top + 18446744073709551544#64))
    (hk : ∀ a : Word, 0x10000000 ≤ a.toNat → a.toNat + 8 ≤ (env.next M).toNat → M'.getMem a = M.getMem a) :
    Blocks M' top L := by
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hV
  obtain ⟨b1, b2⟩ := hB
  have := env.layout
  refine ⟨by rw [h3]; exact b1, fun j hj => ?_⟩
  have hb : (M.getMem (top + 18446744073709551536#64)).toNat + 8 * (M.getMem (top + 18446744073709551528#64)).toNat
      < 2 ^ 64 := by have := (env.next M).isLt; omega
  have e := elem_toNat (j := j) (by omega) hb
  rw [h2, hk _ (by omega) (by omega)]
  exact b2 j hj

/-- **A call's frame keeps `Blocks`**: it writes nothing below `NEXT` but `out`, which misses the heap. -/
theorem blocks_frame {env : Env} {m M M' : MachineState} {top t : Word} {out : Word → Prop} {L : List Nat}
    (hV : RV env m top M) (hB : Blocks M top L) (hF : env.Frame t out M M')
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat) (hout : ∀ a : Word, out a → env.heapEnd.toNat ≤ a.toNat)
    (h2 : M'.getMem (top + 18446744073709551536#64) = M.getMem (top + 18446744073709551536#64))
    (h3 : M'.getMem (top + 18446744073709551544#64) = M.getMem (top + 18446744073709551544#64)) :
    Blocks M' top L := by
  have hlay := env.layout
  refine blocks_keep hV hB h2 h3 fun a ha1 ha2 => hF.2.2 a fun hw => ?_
  rcases hw with ⟨h1, -⟩ | ⟨h1, -⟩ | h1 | h1
  · omega
  · omega
  · rw [h1] at ha2; omega
  · have := hout a h1; omega

/-- **`reserve(1)` of the full vector keeps `Blocks`** in its new buffer, the length kept. -/
theorem blocks_grown {env : Env} {m M M' : MachineState} {top : Word} {L : List Nat} (hV : RV env m top M)
    (hB : Blocks M top L) (hfull : (M.getMem (top + 18446744073709551544#64)).toNat =
      (M.getMem (top + 18446744073709551528#64)).toNat)
    (hG : Grown env M M' (top + 18446744073709551528#64) ((M.getMem (top + 18446744073709551544#64)).toNat + 1) 8)
    (hV' : RV env m top M')
    (h3 : M'.getMem (top + 18446744073709551544#64) = M.getMem (top + 18446744073709551544#64)) :
    Blocks M' top L := by
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hV
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hV'
  obtain ⟨b1, b2⟩ := hB
  have := env.layout
  have hN := (env.next M).isLt
  have hN' := (env.next M').isLt
  have g1 := hG.1
  simp only [StackedBlocksT.cap_at] at g1
  refine ⟨by rw [h3]; exact b1, fun j hj => ?_⟩
  have hw := Runtime.GrownWords.Grown.word (o := 8 * j) hG (by rw [StackedBlocksT.ptr_at]; exact v6)
    (by rw [StackedBlocksT.ptr_at]; exact w6) (by omega) (by rw [StackedBlocksT.cap_at]; omega)
    (by rw [StackedBlocksT.ptr_at, StackedBlocksT.cap_at]; omega)
    (by rw [StackedBlocksT.ptr_at, StackedBlocksT.cap_at]; omega)
  rw [StackedBlocksT.ptr_at] at hw
  rw [hw]
  exact b2 j hj

/-- **The push**: the column `v` stored at the next element, the length counted. -/
theorem blocks_push {env : Env} {m M : MachineState} {top v : Word} {L : List Nat} {c : Nat}
    (hv : v = BitVec.ofNat 64 c) (hlim : env.stackLimit.toNat + 96 ≤ top.toNat)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hV : RV env m top M) (hB : Blocks M top L)
    (hroom : (M.getMem (top + 18446744073709551544#64)).toNat + 1 ≤ (M.getMem (top + 18446744073709551528#64)).toNat)
    (eA : (M.getMem (top + 18446744073709551536#64) + M.getMem (top + 18446744073709551544#64) <<< 3).toNat =
      (M.getMem (top + 18446744073709551536#64)).toNat + 8 * (M.getMem (top + 18446744073709551544#64)).toNat) :
    Blocks ((M.setMem (M.getMem (top + 18446744073709551536#64) +
        M.getMem (top + 18446744073709551544#64) <<< 3) v).setMem (top + 18446744073709551544#64)
        (M.getMem (top + 18446744073709551544#64) + 1#64)) top (L ++ [c]) := by
  subst hv
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hV
  obtain ⟨b1, b2⟩ := hB
  have hlay := env.layout
  have es : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 96 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
  have e80 := es 18446744073709551536#64 80 rfl (by omega)
  have e72 := es 18446744073709551544#64 72 rfl (by omega)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  have hb : (M.getMem (top + 18446744073709551536#64)).toNat + 8 * (M.getMem (top + 18446744073709551528#64)).toNat
      < 2 ^ 64 := by have := (env.next M).isLt; omega
  have g80 : ((M.setMem (M.getMem (top + 18446744073709551536#64) +
        M.getMem (top + 18446744073709551544#64) <<< 3) (BitVec.ofNat 64 c)).setMem (top + 18446744073709551544#64)
        (M.getMem (top + 18446744073709551544#64) + 1#64)).getMem (top + 18446744073709551536#64) =
      M.getMem (top + 18446744073709551536#64) := by
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega))]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [MachineState.getMem_setMem_eq, toNat_add_ofNat (by omega), List.length_append, b1]; rfl
  · rw [g80]
    have hj' : j < L.length + 1 := by simpa using hj
    have e := elem_toNat (j := j) (c := (M.getMem (top + 18446744073709551528#64)).toNat) (by omega) hb
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega))]
    by_cases hjl : j < L.length
    · rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), List.getElem_append_left hjl]
      exact b2 j hjl
    · have hje : j = L.length := by omega
      subst hje
      have ea : M.getMem (top + 18446744073709551536#64) + BitVec.ofNat 64 (8 * L.length) =
          M.getMem (top + 18446744073709551536#64) + M.getMem (top + 18446744073709551544#64) <<< 3 :=
        BitVec.eq_of_toNat_eq (by rw [e, eA, b1])
      rw [ea, MachineState.getMem_setMem_eq]
      simp

/-- **The first block**: `[c]` from the fresh block `P`, its header written. -/
theorem blocks_init {env : Env} {M : MachineState} {top P v : Word} {c : Nat} (hv : v = BitVec.ofNat 64 c)
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hP2 : P.toNat + 32 ≤ env.heapEnd.toNat) :
    Blocks ((((M.setMem P v).setMem (top + 18446744073709551528#64) 4#64).setMem
      (top + 18446744073709551536#64) P).setMem (top + 18446744073709551544#64) 1#64) top [c] := by
  subst hv
  have hlay := env.layout
  have es : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 96 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
  have e88 := es 18446744073709551528#64 88 rfl (by omega)
  have e80 := es 18446744073709551536#64 80 rfl (by omega)
  have e72 := es 18446744073709551544#64 72 rfl (by omega)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  refine ⟨by rw [MachineState.getMem_setMem_eq]; rfl, fun j hj => ?_⟩
  have hj0 : j = 0 := by simpa using hj
  subst hj0
  have r80 : ((((M.setMem P (BitVec.ofNat 64 c)).setMem (top + 18446744073709551528#64) 4#64).setMem
      (top + 18446744073709551536#64) P).setMem (top + 18446744073709551544#64) 1#64).getMem
      (top + 18446744073709551536#64) = P := by
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
  rw [r80, show P + BitVec.ofNat 64 (8 * 0) = P by simp, MachineState.getMem_setMem_ne (ne _ _ (by omega)),
    MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
    MachineState.getMem_setMem_eq]
  rfl

/-- **The result's three stores keep the elements**, at a slot the caller owns: the blocks as `UsizesAt` at the
    pointer. -/
theorem blocks_sret {env : Env} {m M : MachineState} {top s : Word} {L : List Nat} {v0 v1 v2 : Word}
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hV : RV env m top M) (hB : Blocks M top L) (hown : env.Owned m top s 24) :
    Spec.Layout.UsizesAt (((M.setMem s v0).setMem (s + 8#64) v1).setMem (s + 16#64) v2)
      (M.getMem (top + 18446744073709551536#64)) L := by
  obtain ⟨v1', v2', v3, v4, v5, v6⟩ := hV
  obtain ⟨b1, b2⟩ := hB
  have hlay := env.layout
  have hb : (M.getMem (top + 18446744073709551536#64)).toNat + 8 * (M.getMem (top + 18446744073709551528#64)).toNat
      < 2 ^ 64 := by have := (env.next M).isLt; omega
  have h24 := hown.2
  have e8 : (s + 8#64).toNat = s.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (s + 16#64).toNat = s.toNat + 16 := toNat_add_ofNat (by omega)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  refine ⟨by simp only [List.length_map]; omega, fun k hk => ?_⟩
  simp only [List.length_map] at hk
  have e := elem_toNat (j := k) (c := (M.getMem (top + 18446744073709551528#64)).toNat) (by omega) hb
  have hsep : ∀ d, d ≤ 16 → (M.getMem (top + 18446744073709551536#64) + BitVec.ofNat 64 (8 * k)).toNat ≠ s.toNat + d :=
    fun d hd => by rcases hown.1 with h | h <;> omega
  rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [e16]; exact hsep 16 (by omega))),
    MachineState.getMem_setMem_ne (ne _ _ (by rw [e8]; exact hsep 8 (by omega))),
    MachineState.getMem_setMem_ne (ne _ _ (by simpa using hsep 0 (by omega))), List.getElem_map]
  exact b2 k hk

end Rv64mc.Proof.Layout.StackedBlocksBlocks
