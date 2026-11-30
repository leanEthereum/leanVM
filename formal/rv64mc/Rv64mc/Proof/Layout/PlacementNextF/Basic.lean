/-
  Rv64mc.Proof.Layout.PlacementNextF.Basic

  The functional contract of `GenericShunt::next` over `build_layout`'s `kappas.iter().enumerate().map(placement)`
  (function 183), and the lemmas its proof (`PlacementNextF.totalF`) closes each path with. With the shunt at `it`
  (`a1`: the cursor `cur`, the slice's `end`, the count `n`, the closure's environment, the residual `r`) and the
  result's slot `s` (`a0`):

  * at the end (`cur = end`), tag `2` at `s`, the count and the word at `r` kept;
  * otherwise the count `n + 1`, and by `Model.placementRust offsets (kappa, n)`, `kappa = *cur`: the error (`none`)
    stores tag `2` at `s` and `28` at `r`; a placement or `None` (`some o`) is the `Option<Placement>` `o` at `s`
    (`OptPlacementAt`), whose layout is the one `next` writes (tag, then `variables`, then `index`), and the word at
    `r` kept.

  Besides `PreT`, the precondition (`ExtraF`) asks the vector `offsets` to hold the offsets (`VecAt` of 16-byte
  `Option<u64>`s, `StackF.OptU64At`, as `stack`'s post gives it), the slice to lie below `NEXT` (so apart from the
  stack, where `next` saves its registers), and `s` and `r` apart from the count and from each other, so that the
  last stores are the ones read back. Both of `build_layout`'s call sites satisfy the apartness by their frame offsets
  (the result at `sp + 0x188` or `sp + 0x1a0`, the shunt at `sp + 0x148` or `sp + 0xd8`, `r` at `sp + 0x138`).

  ## Main definitions

  * `ExtraF`, `PreF`, `ResF`, `FunF`, `PostF`

  ## Main results

  * `fin_end`, `fin_ok`, `fin_none`, `fin_err`: the post at each kind of exit
  * `stk_get`, `next_stk`, `heap1`, `heap2`, `stack1`, `stack2`: reads of the heap and of the caller's stack
    through the saves and the calls
  * `vec_len`, `vec_ptr`, `buf_bound`, `elem_get`, `shl4`: the offsets' elements
  * `pl_qk`, `pl_qk_err`, `pl_lane`, `pl_off`, `pl_off_err`: `Model.placementRust` on each path
-/

import Rv64mc.Proof.Layout.PlacementNextT
import Rv64mc.Proof.Layout.StackFVals
import Rv64mc.Spec.Layout.Repr

namespace Rv64mc.Proof.Layout.PlacementNextF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (BufT)
open Rv64mc.Proof.Layout.PlacementNextT (PreT PostT)
open Rv64mc.Proof.Layout.StackF (OptU64At)
open Rv64mc.Spec.Layout (ElemsAt OptPlacementAt)

/-- What the functional precondition adds to `PreT`, sealed: the result's slot `s` past the count, the residual `r`
    apart from the count and from `s`, the slice below `NEXT`, and the vector `offsets` holding `offs`. -/
@[irreducible] def ExtraF (env : Env) (offs : List (Option (BitVec 64))) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  (regs .x11).toNat + 24 ≤ (regs .x10).toNat ∧
    ((m.getMem (regs .x11 + 32#64)).toNat + 8 ≤ (regs .x11).toNat + 16 ∨
      (regs .x11).toNat + 24 ≤ (m.getMem (regs .x11 + 32#64)).toNat) ∧
    ((m.getMem (regs .x11 + 32#64)).toNat + 8 ≤ (regs .x10).toNat ∨
      (regs .x10).toNat + 24 ≤ (m.getMem (regs .x11 + 32#64)).toNat) ∧
    (m.getMem (regs .x11 + 8#64)).toNat ≤ (env.next m).toNat ∧
    ∃ q cap, VecAt (ElemsAt 16 OptU64At) m (m.getMem (m.getMem (regs .x11 + 24#64))) q cap offs

/-- **The functional precondition**: `PreT`, and `ExtraF`. -/
def PreF (offs : List (Option (BitVec 64))) (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ ExtraF env offs regs m

/-- The result of a step past the end's check, at `(kappa, n)`, sealed: `Model.placementRust`'s error as tag `2` at
    `s` and the error `28` at `r`, else its `Option<Placement>` at `s`. -/
@[irreducible] def ResF (offs : List (Option (BitVec 64))) (kappa n : Word) (m' : MachineState) (s r : Word) :
    Prop :=
  match Model.placementRust offs (kappa.toNat, n.toNat) with
  | none => m'.getMem s = 2#64 ∧ m'.getMem r = 28#64
  | some o => OptPlacementAt m' s o

/-- The functional part of the post, sealed: at the end, tag `2`, the count and the residual kept; else the count
    advanced, `ResF` at `kappa = *cur`, and the residual kept unless `Model.placementRust` gives the error. -/
@[irreducible] def FunF (offs : List (Option (BitVec 64))) (regs : Reg → Word) (m m' : MachineState) : Prop :=
  (m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64) → m'.getMem (regs .x10) = 2#64 ∧
      m'.getMem (regs .x11 + 16#64) = m.getMem (regs .x11 + 16#64) ∧
      m'.getMem (m.getMem (regs .x11 + 32#64)) = m.getMem (m.getMem (regs .x11 + 32#64))) ∧
    (m.getMem (regs .x11) ≠ m.getMem (regs .x11 + 8#64) →
      m'.getMem (regs .x11 + 16#64) = m.getMem (regs .x11 + 16#64) + 1#64 ∧
        ResF offs (m.getMem (m.getMem (regs .x11))) (m.getMem (regs .x11 + 16#64)) m' (regs .x10)
          (m.getMem (regs .x11 + 32#64)) ∧
        (Model.placementRust offs ((m.getMem (m.getMem (regs .x11))).toNat, (m.getMem (regs .x11 + 16#64)).toNat) ≠
            none →
          m'.getMem (m.getMem (regs .x11 + 32#64)) = m.getMem (m.getMem (regs .x11 + 32#64))))

/-- **The functional postcondition**: `PostT`, and `FunF`. -/
def PostF (offs : List (Option (BitVec 64))) (env : Env) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ FunF offs regs m m'

/-! ## Memory -/

/-- A store elsewhere, by the addresses' numbers. -/
theorem gne {s : MachineState} {a b v : Word} (h : b.toNat ≠ a.toNat) : (s.setMem a v).getMem b = s.getMem b :=
  MachineState.getMem_setMem_ne fun e => h (by rw [e])

theorem sub_toNat {top c : Word} {k : Nat} (hc : c.toNat + k = 2 ^ 64) (hk : k ≤ top.toNat) :
    (top + c).toNat = top.toNat - k := by
  rw [BitVec.toNat_add]; omega

/-- A read past `next`'s six saves, below them or at or above the stack top. -/
theorem stk_get {m : MachineState} {top ret v8 v9 v18 v19 v20 a : Word} (ht : 48 ≤ top.toNat)
    (ha : a.toNat + 48 < top.toNat ∨ top.toNat ≤ a.toNat) :
    ((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) v8).setMem
      (top + 18446744073709551592#64) v9).setMem (top + 18446744073709551584#64) v18).setMem
      (top + 18446744073709551576#64) v19).setMem (top + 18446744073709551568#64) v20).getMem a = m.getMem a := by
  have e8 := sub_toNat (top := top) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  have e16 := sub_toNat (top := top) (c := 18446744073709551600#64) (k := 16) rfl (by omega)
  have e24 := sub_toNat (top := top) (c := 18446744073709551592#64) (k := 24) rfl (by omega)
  have e32 := sub_toNat (top := top) (c := 18446744073709551584#64) (k := 32) rfl (by omega)
  have e40 := sub_toNat (top := top) (c := 18446744073709551576#64) (k := 40) rfl (by omega)
  have e48 := sub_toNat (top := top) (c := 18446744073709551568#64) (k := 48) rfl (by omega)
  rw [gne (by omega), gne (by omega), gne (by omega), gne (by omega), gne (by omega), gne (by omega)]

/-- `NEXT` past the saves and the cursor's store. -/
theorem next_stk {env : Env} {m : MachineState} {top ret v8 v9 v18 v19 v20 it v : Word}
    (hlim : env.stackLimit.toNat + 48 ≤ top.toNat) (hit : top.toNat ≤ it.toNat) :
    env.next (((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) v8).setMem
      (top + 18446744073709551592#64) v9).setMem (top + 18446744073709551584#64) v18).setMem
      (top + 18446744073709551576#64) v19).setMem (top + 18446744073709551568#64) v20).setMem it v) =
      env.next m := by
  have hl := env.layout
  unfold Env.next
  rw [gne (by omega), stk_get (by omega) (.inl (by omega))]

/-- **The heap below `NEXT` is kept** through the saves, the cursor's store and the first call. -/
theorem heap1 {env : Env} {m m1 : MachineState} {top ret v8 v9 v18 v19 v20 it v : Word}
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 48 ≤ top.toNat)
    (hit : top.toNat ≤ it.toNat)
    (keep : ∀ a : Word, a.toNat < (env.next (((((((m.setMem (top + 18446744073709551608#64) ret).setMem
      (top + 18446744073709551600#64) v8).setMem (top + 18446744073709551592#64) v9).setMem
      (top + 18446744073709551584#64) v18).setMem (top + 18446744073709551576#64) v19).setMem
      (top + 18446744073709551568#64) v20).setMem it v)).toNat ∨ (top + 18446744073709551568#64).toNat ≤ a.toNat →
      m1.getMem a = (((((((m.setMem (top + 18446744073709551608#64) ret).setMem
      (top + 18446744073709551600#64) v8).setMem (top + 18446744073709551592#64) v9).setMem
      (top + 18446744073709551584#64) v18).setMem (top + 18446744073709551576#64) v19).setMem
      (top + 18446744073709551568#64) v20).setMem it v).getMem a) :
    ∀ a : Word, a.toNat < (env.next m).toNat → m1.getMem a = m.getMem a := by
  intro a ha
  have hl := env.layout
  rw [keep a (.inl (by rw [next_stk hlim hit]; exact ha)), gne (by omega), stk_get (by omega) (.inl (by omega))]

/-- **The heap below `NEXT` is kept** through a second call. -/
theorem heap2 {env : Env} {m m1 m2 : MachineState} {P : Word → Prop}
    (h1 : ∀ a : Word, a.toNat < (env.next m).toNat → m1.getMem a = m.getMem a)
    (hn : (env.next m).toNat ≤ (env.next m1).toNat)
    (keep : ∀ a : Word, a.toNat < (env.next m1).toNat ∨ P a → m2.getMem a = m1.getMem a) :
    ∀ a : Word, a.toNat < (env.next m).toNat → m2.getMem a = m.getMem a := fun a ha => by
  rw [keep a (.inl (by omega)), h1 a ha]

/-- **The caller's stack at or above the stack top is kept** through the saves, the cursor's store (elsewhere) and
    the first call. -/
theorem stack1 {env : Env} {m m1 : MachineState} {top ret v8 v9 v18 v19 v20 it v : Word} (hlim : 48 ≤ top.toNat)
    (keep : ∀ a : Word, a.toNat < (env.next (((((((m.setMem (top + 18446744073709551608#64) ret).setMem
      (top + 18446744073709551600#64) v8).setMem (top + 18446744073709551592#64) v9).setMem
      (top + 18446744073709551584#64) v18).setMem (top + 18446744073709551576#64) v19).setMem
      (top + 18446744073709551568#64) v20).setMem it v)).toNat ∨ (top + 18446744073709551568#64).toNat ≤ a.toNat →
      m1.getMem a = (((((((m.setMem (top + 18446744073709551608#64) ret).setMem
      (top + 18446744073709551600#64) v8).setMem (top + 18446744073709551592#64) v9).setMem
      (top + 18446744073709551584#64) v18).setMem (top + 18446744073709551576#64) v19).setMem
      (top + 18446744073709551568#64) v20).setMem it v).getMem a) :
    ∀ a : Word, top.toNat ≤ a.toNat → a.toNat ≠ it.toNat → m1.getMem a = m.getMem a := by
  intro a ha hne
  have e48 := sub_toNat (top := top) (c := 18446744073709551568#64) (k := 48) rfl hlim
  rw [keep a (.inr (by omega)), gne hne, stk_get hlim (.inr ha)]

/-- **The caller's stack at or above the stack top is kept** through a second call. -/
theorem stack2 {m1 m2 : MachineState} {top : Word} {P : Word → Prop} (hlim : 48 ≤ top.toNat)
    (keep : ∀ a : Word, P a ∨ (top + 18446744073709551568#64).toNat ≤ a.toNat → m2.getMem a = m1.getMem a) :
    ∀ a : Word, top.toNat ≤ a.toNat → m2.getMem a = m1.getMem a := fun a ha => by
  have e48 := sub_toNat (top := top) (c := 18446744073709551568#64) (k := 48) rfl hlim
  exact keep a (.inr (by omega))

/-! ## The offsets -/

/-- The offsets' element `k` below their length lies below `NEXT`. -/
theorem buf_bound {env : Env} {m : MachineState} {hdr q : Word} {cap : Nat} {offs : List (Option (BitVec 64))}
    (hv : VecAt (ElemsAt 16 OptU64At) m hdr q cap offs)
    (hb : BufT env m (m.getMem (rvCapAt hdr)) (m.getMem (rvPtrAt hdr)) 16) {k : Nat} (hk : k < offs.length) :
    q.toNat + 16 * k + 16 ≤ (env.next m).toNat := by
  have hc := hv.cap_eq
  have hp := hv.ptr_eq
  have := hv.len_le
  have := hv.cap_lt
  rw [Runtime.VecHdrT.vecCap_eq] at hc
  rw [Runtime.VecHdrT.vecPtr_eq] at hp
  have e1 : rvCapAt hdr = hdr := BitVec.add_zero hdr
  have e2 : rvPtrAt hdr = hdr + 8#64 := rfl
  rw [e1, e2, hc, hp] at hb
  have hcn : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat]; omega
  rcases hb with h0 | ⟨-, hl, -⟩
  · omega
  · unfold Env.Live at hl; omega

/-- The offsets' length, as the header's length word. -/
theorem vec_len {m : MachineState} {hdr q : Word} {cap : Nat} {offs : List (Option (BitVec 64))}
    (hv : VecAt (ElemsAt 16 OptU64At) m hdr q cap offs) : (m.getMem (hdr + 16#64)).toNat = offs.length := by
  have hl := hv.len_eq
  have := hv.len_le
  have := hv.cap_lt
  rw [Runtime.VecHdrT.vecLen_eq] at hl
  rw [hl, BitVec.toNat_ofNat]; omega

/-- The offsets' buffer, as the header's pointer word. -/
theorem vec_ptr {m : MachineState} {hdr q : Word} {cap : Nat} {offs : List (Option (BitVec 64))}
    (hv : VecAt (ElemsAt 16 OptU64At) m hdr q cap offs) : m.getMem (hdr + 8#64) = q := hv.ptr_eq

/-- **The offsets' element `k`**, read in `M` where it is kept: tag `0` is `None`, any other tag `Some` of the word
    after it. -/
theorem elem_get {env : Env} {M m : MachineState} {q a b : Word} {offs : List (Option (BitVec 64))} {k : Nat}
    (h : ElemsAt 16 OptU64At m q offs) (hk : k < offs.length) (hbnd : q.toNat + 16 * k + 16 ≤ (env.next m).toNat)
    (hM : ∀ a : Word, a.toNat < (env.next m).toNat → M.getMem a = m.getMem a)
    (ha : a = q + BitVec.ofNat 64 (16 * k)) (hb : b = a + 8#64) :
    (M.getMem a = 0#64 → offs.getD k none = none) ∧ (M.getMem a ≠ 0#64 → offs.getD k none = some (M.getMem b)) := by
  have hn := (env.next m).isLt
  have ea : a.toNat = q.toNat + 16 * k := by rw [ha]; exact toNat_add_ofNat (by omega)
  have eb : b.toNat = q.toNat + 16 * k + 8 := by rw [hb, toNat_add_ofNat (by omega), ea]
  have he := h.2 k hk
  rw [← ha] at he
  rw [hM a (by omega), hM b (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  revert he
  cases offs[k] with
  | none => exact fun he => ⟨fun _ => rfl, fun hne => absurd he hne⟩
  | some v =>
    intro he
    refine ⟨fun h0 => absurd (he.1.symm.trans h0) (by decide), fun _ => ?_⟩
    rw [hb, he.2]

/-- `n <<< 4` is the element offset `16 n`. -/
theorem shl4 (q n : Word) : q + n <<< 4 = q + BitVec.ofNat 64 (16 * n.toNat) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

/-! ## `placementRust` on each path -/

theorem pl_qk {offs : List (Option (BitVec 64))} {K n v : Nat} {w : Word} (h1 : Model.qkeccakSlotRust n = some v)
    (h4 : offs.getD 4 none = some w) :
    Model.placementRust offs (K, n) = some (some ⟨K, w + BitVec.ofNat 64 v <<< (K % 64)⟩) := by
  simp only [Model.placementRust, h1, h4, Option.map_some]

theorem pl_qk_err {offs : List (Option (BitVec 64))} {K n v : Nat} (h1 : Model.qkeccakSlotRust n = some v)
    (h4 : offs.getD 4 none = none) : Model.placementRust offs (K, n) = none := by
  simp only [Model.placementRust, h1, h4, Option.map_none]

theorem pl_lane {offs : List (Option (BitVec 64))} {K n : Nat} (h1 : Model.qkeccakSlotRust n = none)
    (h2 : Model.isOutputLaneRust n = true) : Model.placementRust offs (K, n) = some none := by
  simp only [Model.placementRust, h1, h2, ite_true]

theorem pl_off {offs : List (Option (BitVec 64))} {K n : Nat} {w : Word} (h1 : Model.qkeccakSlotRust n = none)
    (h2 : Model.isOutputLaneRust n = false) (h3 : offs.getD n none = some w) :
    Model.placementRust offs (K, n) = some (some ⟨K, w⟩) := by
  simp only [Model.placementRust, h1, h2, h3, Bool.false_eq_true, ite_false, Option.map_some]

theorem pl_off_err {offs : List (Option (BitVec 64))} {K n : Nat} (h1 : Model.qkeccakSlotRust n = none)
    (h2 : Model.isOutputLaneRust n = false) (h3 : offs.getD n none = none) :
    Model.placementRust offs (K, n) = none := by
  simp only [Model.placementRust, h1, h2, h3, Bool.false_eq_true, ite_false, Option.map_none]

/-! ## The callees' results -/

theorem qk_some {r : Reg → Word} {o : Option Nat} (h : Spec.Layout.OptUsizeRet r o) (h1 : r .x10 = 1#64) :
    ∃ v, o = some v ∧ r .x11 = BitVec.ofNat 64 v := by
  cases o with
  | none => exact absurd (h1.symm.trans h) (by decide)
  | some v => exact ⟨v, rfl, h.2⟩

theorem qk_none {r : Reg → Word} {o : Option Nat} (h : Spec.Layout.OptUsizeRet r o) (h1 : ¬ r .x10 = 1#64) :
    o = none := by
  cases o with
  | none => rfl
  | some v => exact absurd h.1 h1

theorem ofBool_false {b : Bool} (h : Spec.Layout.ofBool b = 0#64) : b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

theorem ofBool_true {b : Bool} (h : ¬ Spec.Layout.ofBool b = 0#64) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

theorem and63 (x : Word) : (x &&& 63#64).toNat = x.toNat % 64 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 6

/-! ## The exits -/

section
variable {offs : List (Option (BitVec 64))} {regs : Reg → Word} {m : MachineState}

/-- **At the end**: tag `2`, the count and the residual kept. -/
theorem fin_end {S : MachineState} (hc : m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64))
    (hS : S.getMem (regs .x11 + 16#64) = m.getMem (regs .x11 + 16#64))
    (hR : S.getMem (m.getMem (regs .x11 + 32#64)) = m.getMem (m.getMem (regs .x11 + 32#64)))
    (hi : (regs .x11).toNat + 40 ≤ 3221225472) (hd : (regs .x11).toNat + 24 ≤ (regs .x10).toNat)
    (hr2 : (m.getMem (regs .x11 + 32#64)).toNat + 8 ≤ (regs .x10).toNat ∨
      (regs .x10).toNat + 24 ≤ (m.getMem (regs .x11 + 32#64)).toNat) :
    FunF offs regs m (S.setMem (regs .x10) 2#64) := by
  have e16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
  unfold FunF
  exact ⟨fun _ => ⟨MachineState.getMem_setMem_eq, by rw [gne (by omega), hS], by rw [gne (by omega), hR]⟩,
    fun h => absurd hc h⟩

/-- **A placement**: the count advanced, tag `1`, the placement's `variables` and `index`. -/
theorem fin_ok {M : MachineState} {K V : Word} {o : Model.PlacementRust}
    (hc : ¬ m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64))
    (hpl : Model.placementRust offs ((m.getMem (m.getMem (regs .x11))).toNat, (m.getMem (regs .x11 + 16#64)).toNat) =
      some (some o))
    (hK : K = BitVec.ofNat 64 o.variableCount) (hV : V = o.index)
    (hR : M.getMem (m.getMem (regs .x11 + 32#64)) = m.getMem (m.getMem (regs .x11 + 32#64)))
    (hi : (regs .x11).toNat + 40 ≤ 3221225472) (hd : (regs .x11).toNat + 24 ≤ (regs .x10).toNat)
    (hs : (regs .x10).toNat + 24 ≤ 3221225472)
    (hr1 : (m.getMem (regs .x11 + 32#64)).toNat + 8 ≤ (regs .x11).toNat + 16 ∨
      (regs .x11).toNat + 24 ≤ (m.getMem (regs .x11 + 32#64)).toNat)
    (hr2 : (m.getMem (regs .x11 + 32#64)).toNat + 8 ≤ (regs .x10).toNat ∨
      (regs .x10).toNat + 24 ≤ (m.getMem (regs .x11 + 32#64)).toNat) :
    FunF offs regs m ((((M.setMem (regs .x11 + 16#64) (m.getMem (regs .x11 + 16#64) + 1#64)).setMem (regs .x10)
      1#64).setMem (regs .x10 + 8#64) K).setMem (regs .x10 + 16#64) V) := by
  have e16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
  have s8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have s16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  unfold FunF ResF
  refine ⟨fun h => absurd h hc, fun _ => ⟨?_, ?_, fun _ => by
    rw [gne (by omega), gne (by omega), gne (by omega), gne (by omega), hR]⟩⟩
  · rw [gne (by omega), gne (by omega), gne (by omega), MachineState.getMem_setMem_eq]
  · rw [hpl]
    have a0 : regs .x10 + BitVec.ofNat 64 Layouts.OptionPlacement.tagOffset = regs .x10 := BitVec.add_zero _
    have a8 : regs .x10 + BitVec.ofNat 64 (Layouts.OptionPlacement.Some.f0 + Layouts.Placement.variables) =
      regs .x10 + 8#64 := rfl
    have a16 : regs .x10 + BitVec.ofNat 64 (Layouts.OptionPlacement.Some.f0 + Layouts.Placement.index) =
      regs .x10 + 16#64 := rfl
    show OptPlacementAt _ _ (some o)
    unfold OptPlacementAt
    rw [a0, a8, a16]
    refine ⟨?_, ?_, ?_⟩
    · rw [gne (by omega), gne (by omega), MachineState.getMem_setMem_eq]
    · rw [gne (by omega), MachineState.getMem_setMem_eq, hK]
    · rw [MachineState.getMem_setMem_eq, hV]

/-- **`None`** (an output lane): the count advanced, tag `0`. -/
theorem fin_none {M : MachineState} {K V : Word} (hc : ¬ m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64))
    (hpl : Model.placementRust offs ((m.getMem (m.getMem (regs .x11))).toNat, (m.getMem (regs .x11 + 16#64)).toNat) =
      some none)
    (hR : M.getMem (m.getMem (regs .x11 + 32#64)) = m.getMem (m.getMem (regs .x11 + 32#64)))
    (hi : (regs .x11).toNat + 40 ≤ 3221225472) (hd : (regs .x11).toNat + 24 ≤ (regs .x10).toNat)
    (hs : (regs .x10).toNat + 24 ≤ 3221225472)
    (hr1 : (m.getMem (regs .x11 + 32#64)).toNat + 8 ≤ (regs .x11).toNat + 16 ∨
      (regs .x11).toNat + 24 ≤ (m.getMem (regs .x11 + 32#64)).toNat)
    (hr2 : (m.getMem (regs .x11 + 32#64)).toNat + 8 ≤ (regs .x10).toNat ∨
      (regs .x10).toNat + 24 ≤ (m.getMem (regs .x11 + 32#64)).toNat) :
    FunF offs regs m ((((M.setMem (regs .x11 + 16#64) (m.getMem (regs .x11 + 16#64) + 1#64)).setMem (regs .x10)
      0#64).setMem (regs .x10 + 8#64) K).setMem (regs .x10 + 16#64) V) := by
  have e16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
  have s8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have s16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  unfold FunF ResF
  refine ⟨fun h => absurd h hc, fun _ => ⟨?_, ?_, fun _ => by
    rw [gne (by omega), gne (by omega), gne (by omega), gne (by omega), hR]⟩⟩
  · rw [gne (by omega), gne (by omega), gne (by omega), MachineState.getMem_setMem_eq]
  · rw [hpl]
    have a0 : regs .x10 + BitVec.ofNat 64 Layouts.OptionPlacement.tagOffset = regs .x10 := BitVec.add_zero _
    show OptPlacementAt _ _ none
    unfold OptPlacementAt
    rw [a0, gne (by omega), gne (by omega), MachineState.getMem_setMem_eq]

/-- **The error**: the count advanced, `28` at the residual, tag `2`. -/
theorem fin_err {M : MachineState} (hc : ¬ m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64))
    (hpl : Model.placementRust offs ((m.getMem (m.getMem (regs .x11))).toNat, (m.getMem (regs .x11 + 16#64)).toNat) =
      none)
    (hi : (regs .x11).toNat + 40 ≤ 3221225472) (hd : (regs .x11).toNat + 24 ≤ (regs .x10).toNat)
    (hr1 : (m.getMem (regs .x11 + 32#64)).toNat + 8 ≤ (regs .x11).toNat + 16 ∨
      (regs .x11).toNat + 24 ≤ (m.getMem (regs .x11 + 32#64)).toNat)
    (hr2 : (m.getMem (regs .x11 + 32#64)).toNat + 8 ≤ (regs .x10).toNat ∨
      (regs .x10).toNat + 24 ≤ (m.getMem (regs .x11 + 32#64)).toNat) :
    FunF offs regs m (((M.setMem (m.getMem (regs .x11 + 32#64)) 28#64).setMem (regs .x11 + 16#64)
      (m.getMem (regs .x11 + 16#64) + 1#64)).setMem (regs .x10) 2#64) := by
  have e16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
  unfold FunF ResF
  refine ⟨fun h => absurd h hc, fun _ => ⟨?_, ?_, fun h => absurd hpl h⟩⟩
  · rw [gne (by omega), MachineState.getMem_setMem_eq]
  · rw [hpl]
    exact ⟨MachineState.getMem_setMem_eq, by rw [gne (by omega), gne (by omega), MachineState.getMem_setMem_eq]⟩

end

end Rv64mc.Proof.Layout.PlacementNextF
