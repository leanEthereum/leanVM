/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.WCut

  **`table_sumcheck`'s weights loop: its Model and its cuts** (`campaign/faithful/maps/table_sumcheck.md`, labels 296
  to 1062 with the product). `tableWeightsRust` as the nested loop computes it: `wOut v` after `v` whole coordinates,
  `wIn v ws k` after the first `k` tables of coordinate `v`. The loop writes only its frame and the weights' buffer
  `[wp, wp + 16 T)`, so the cuts carry `FrW` (the memory kept since `M1` outside both) and the data it reads in `M1`
  (`Dw`), apart from the buffer.

  ## Main definitions

  * `factor`, `wIn`, `wOut`, `WtAt`, `OffW`, `RdW`, `FrW`, `Cw`, `CstW`, `Dw`, `KeptO`, `KeepW`, `WO`, `WI`, `WE`, `WX`

  ## Main results

  * `wIn_zero`, `wIn_succ`, `wIn_length`, `wOut_length`, `tableWeightsRust_wOut`, `limbs_factor`
  * `WtAt.setStk`, `FrW.of_frame`, `ofNat_ne`, `ofNat_succ_m1`, `ult_one`, `ult_zero`, `neg1_and`,
    `neg0_and`, `wa_m8`, `WtAt.modify`, `ofNat_lt_ofNat`, `ofNat_le_ofNat`, `toNat_off`, `toNat_off8`,
    `wa_succ`, `Rd.ne_stk`, `FrW.trans`, `FrW.rd`, `KeepW.refl`, `KeepW.at`, `KeepW.trans`, `CstW.keep`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Basic

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At Rd)
open LeanVM.Parameters

/-! ## The Model -/

/-- The factor of coordinate `v` for a table of height `h`: `equality` above, the challenge at or below. -/
def factor (eqp pt : List E) (v h : Nat) : E := if h > v then 1 + eqp.getD v 0 + pt.getD v 0 else pt.getD v 0

/-- The weights after the first `k` tables of coordinate `v`, from `ws`. -/
def wIn (eqp pt : List E) (heights : List Nat) (v : Nat) (ws : List E) (k : Nat) : List E :=
  (heights.zipIdx.take k).foldl (fun ws x => ws.modify x.2 (· * factor eqp pt v x.1)) ws

/-- The weights after `v` whole coordinates. -/
def wOut (T : Nat) (heights : List Nat) (eqp pt : List E) : Nat → List E
  | 0 => List.replicate T 1
  | v + 1 => wIn eqp pt heights v (wOut T heights eqp pt v) heights.length

theorem wIn_zero (eqp pt : List E) (heights : List Nat) (v : Nat) (ws : List E) : wIn eqp pt heights v ws 0 = ws :=
  rfl

theorem wIn_succ {eqp pt : List E} {heights : List Nat} {v k : Nat} {ws : List E} (hk : k < heights.length) :
    wIn eqp pt heights v ws (k + 1) =
      (wIn eqp pt heights v ws k).modify k (· * factor eqp pt v heights[k]) := by
  have hz : k < heights.zipIdx.length := by simpa using hk
  rw [wIn, List.take_succ_eq_append_getElem hz, List.foldl_append]
  simp [wIn]

theorem wIn_length (eqp pt : List E) (heights : List Nat) (v : Nat) (ws : List E) (k : Nat) :
    (wIn eqp pt heights v ws k).length = ws.length := by
  unfold wIn
  generalize heights.zipIdx.take k = l
  induction l generalizing ws with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih, List.length_modify]

theorem wOut_length (T : Nat) (heights : List Nat) (eqp pt : List E) (v : Nat) :
    (wOut T heights eqp pt v).length = T := by
  induction v with
  | zero => simp [wOut]
  | succ v ih => rw [wOut, wIn_length, ih]

theorem wIn_full (eqp pt : List E) (heights : List Nat) (v : Nat) (ws : List E) :
    wIn eqp pt heights v ws heights.length =
      heights.zipIdx.foldl (fun ws x => ws.modify x.2 (· * factor eqp pt v x.1)) ws := by
  rw [wIn, List.take_of_length_le (by simp)]

/-- **`tableWeightsRust` is the nested loop's value** after every coordinate. -/
theorem tableWeightsRust_wOut (T : Nat) (heights : List Nat) (eqp pt : List E) :
    Model.tableWeightsRust T heights eqp pt = wOut T heights eqp pt pt.length := by
  have key : ∀ v ≤ pt.length, (pt.zipIdx.take v).foldl (fun weights (x : E × Nat) =>
      heights.zipIdx.foldl (fun weights (y : Nat × Nat) =>
        weights.modify y.2 (· * if y.1 > x.2 then 1 + eqp.getD x.2 0 + x.1 else x.1)) weights)
      (List.replicate T 1) = wOut T heights eqp pt v := by
    intro v hv
    induction v with
    | zero => rfl
    | succ v ih =>
      have hz : v < pt.zipIdx.length := by simp; omega
      have hv' : v < pt.length := by omega
      have hf : (fun (weights : List E) (y : Nat × Nat) =>
          weights.modify y.2 (· * if y.1 > v then 1 + eqp.getD v 0 + pt[v] else pt[v])) =
          (fun (ws : List E) (x : Nat × Nat) => ws.modify x.2 (· * factor eqp pt v x.1)) := by
        funext ws y
        simp only [factor, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv', Option.getD_some]
      rw [List.take_succ_eq_append_getElem hz, List.foldl_append, ih (by omega), wOut, wIn_full]
      simp only [List.foldl_cons, List.foldl_nil, List.getElem_zipIdx, zero_add]
      rw [hf]
  rw [Model.tableWeightsRust, ← key pt.length le_rfl, List.take_of_length_le (by simp)]

/-- **The factor's limbs**: `equality`'s are the challenge's, `eqp[v]`'s and `1`'s summed. -/
theorem limbs_factor (eqp pt : List E) (v h : Nat) : Model.limbs (factor eqp pt v h) =
    if h > v then ((Model.limbs (pt.getD v 0)).1 ^^^ (Model.limbs (eqp.getD v 0)).1 ^^^ 1#64,
      (Model.limbs (eqp.getD v 0)).2 ^^^ (Model.limbs (pt.getD v 0)).2)
    else Model.limbs (pt.getD v 0) := by
  unfold factor
  split_ifs
  · rw [← Model.eAdd_eq, ← Model.eAdd_eq, Model.limbs_one]
    simp only [Model.eAdd, Model.eOne, BitVec.zero_xor]
    refine Prod.ext ?_ rfl
    simp only
    ac_rfl
  · rfl

/-! ## The cuts -/

/-- **The weights `ws` at `wp`**: element `j`'s limbs at `wp + 16 j` and `wp + 16 j + 8`. -/
def WtAt (M : MachineState) (wp : Word) (ws : List E) : Prop :=
  ∀ j (h : j < ws.length), M.getMem (wp + BitVec.ofNat 64 (16 * j)) = (Model.limbs ws[j]).1 ∧
    M.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs ws[j]).2

/-- Outside the weights' buffer `[wp, wp + 16 T)`. -/
def OffW (wp : Word) (T : Nat) (a : Word) : Prop := a.toNat < wp.toNat ∨ wp.toNat + 16 * T ≤ a.toNat

/-- **A word read through `FrW`**: read through `Fr`, outside the weights' buffer. -/
def RdW (env : EnvH) (top wp : Word) (T : Nat) (a : Word) : Prop := Rd env top a ∧ OffW wp T a

/-- **The memory kept since `M1`** outside the frame below the saves and the weights' buffer; the static data, the
code. -/
def FrW (env : EnvH) (top wp : Word) (T : Nat) (M1 M : MachineState) : Prop :=
  (∀ a, ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 104) → OffW wp T a → M.getMem a = M1.getMem a) ∧
    env.Static M ∧ M.code = M1.code

theorem FrW.trans {env : EnvH} {top wp : Word} {T : Nat} {M1 M M' : MachineState} (h : FrW env top wp T M1 M)
    (h' : FrW env top wp T M M') : FrW env top wp T M1 M' :=
  ⟨fun a ha hb => (h'.1 a ha hb).trans (h.1 a ha hb), h'.2.1, h'.2.2.trans h.2.2⟩

theorem FrW.rd {env : EnvH} {top wp : Word} {T : Nat} {M1 M : MachineState} (h : FrW env top wp T M1 M) {a : Word}
    (hr : RdW env top wp T a) : M.getMem a = M1.getMem a :=
  h.1 a hr.1.2.2 hr.2

/-- **A store to the frame below the saves keeps the weights.** -/
theorem WtAt.setStk {env : EnvH} {top wp a x : Word} {ws : List E} {M : MachineState} (h : WtAt M wp ws)
    (hrd : ∀ j, j < ws.length → Rd env top (wp + BitVec.ofNat 64 (16 * j)) ∧
      Rd env top (wp + BitVec.ofNat 64 (16 * j) + 8#64))
    (ha : env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 104) : WtAt (M.setMem a x) wp ws := by
  intro j hj
  have hn : ∀ b, Rd env top b → b ≠ a := fun b hb e => hb.2.2 (e ▸ ha)
  rw [MachineState.getMem_setMem_ne (hn _ (hrd j hj).1), MachineState.getMem_setMem_ne (hn _ (hrd j hj).2)]
  exact h j hj

/-- **`FrW` from a frame of the stack below the saves.** -/
theorem FrW.of_frame {env : EnvH} {top wp : Word} {T : Nat} {M M' : MachineState}
    (h : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 104) M M') (hs : env.Static M')
    (hc : M'.code = M.code) : FrW env top wp T M M' :=
  ⟨fun a ha _ => h a ha, hs, hc⟩

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h (by
  have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega)

theorem ofNat_succ_m1 (n : Nat) : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  bv_omega

theorem ult_one {a b : Word} (h : a < b) : BinOp.ult.eval a b = 1#64 := by
  simp only [BinOp.eval]; split <;> simp_all [BitVec.ult_iff_lt]

theorem ult_zero {a b : Word} (h : b ≤ a) : BinOp.ult.eval a b = 0#64 := by
  simp only [BinOp.eval]; split <;> simp_all [BitVec.ult_iff_lt]; exact absurd h (BitVec.not_le.2 ‹_›)

theorem neg1_and (x : Word) : (0#64 - 1#64) &&& x = x := by
  rw [show (0#64 - 1#64 : Word) = BitVec.allOnes 64 by decide, BitVec.allOnes_and]

theorem neg0_and (x : Word) : (0#64 - 0#64) &&& x = 0#64 := by
  rw [BitVec.sub_self, BitVec.zero_and]

/-- The weight's high limb's address less `8`. -/
theorem wa_m8 (q : Word) (k : Nat) :
    q + BitVec.ofNat 64 (16 * k) + 8#64 + 18446744073709551608#64 = q + BitVec.ofNat 64 (16 * k) := by
  rw [BitVec.add_assoc, BitVec.add_assoc, show (8#64 : Word) + 18446744073709551608#64 = 0#64 by decide,
    BitVec.add_zero]

/-- **The weights after a product**: element `k` replaced by `ws[k] * e`, the others kept. -/
theorem WtAt.modify {M M' : MachineState} {wp : Word} {ws : List E} {k : Nat} {e : E} (h : WtAt M wp ws)
    (hother : ∀ j, j < ws.length → j ≠ k →
      M'.getMem (wp + BitVec.ofNat 64 (16 * j)) = M.getMem (wp + BitVec.ofNat 64 (16 * j)) ∧
        M'.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) = M.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64))
    (hk : k < ws.length)
    (h0 : M'.getMem (wp + BitVec.ofNat 64 (16 * k)) = (Model.eMul (Model.limbs ws[k]) (Model.limbs e)).1)
    (h1 : M'.getMem (wp + BitVec.ofNat 64 (16 * k) + 8#64) = (Model.eMul (Model.limbs ws[k]) (Model.limbs e)).2) :
    WtAt M' wp (ws.modify k (· * e)) := by
  intro j hj
  rw [List.length_modify] at hj
  rw [List.getElem_modify]
  by_cases hjk : k = j
  · subst hjk; simp only [↓reduceIte]; rw [← Model.eMul_eq]; exact ⟨h0, h1⟩
  · simp only [hjk, ↓reduceIte]
    rw [(hother j hj (Ne.symm hjk)).1, (hother j hj (Ne.symm hjk)).2]; exact h j hj

theorem ofNat_lt_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a < BitVec.ofNat 64 b ↔ a < b := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ofNat_le_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b ↔ a ≤ b := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem toNat_off {q : Word} {n : Nat} (h : q.toNat + n < 2 ^ 64) : (q + BitVec.ofNat 64 n).toNat = q.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem toNat_off8 {q : Word} {n : Nat} (h : q.toNat + n + 8 < 2 ^ 64) :
    (q + BitVec.ofNat 64 n + 8#64).toNat = q.toNat + n + 8 := by
  rw [BitVec.toNat_add, toNat_off (by omega)]; simp only [BitVec.toNat_ofNat]; omega

/-- The next weight's high limb's address. -/
theorem wa_succ (q : Word) (k : Nat) :
    q + BitVec.ofNat 64 (16 * k) + 8#64 + 16#64 = q + BitVec.ofNat 64 (16 * (k + 1)) + 8#64 := by
  rw [show 16 * (k + 1) = 16 * k + 16 by omega, BitVec.ofNat_add, BitVec.add_assoc q, BitVec.add_assoc,
    BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm 8#64 16#64, BitVec.add_assoc]

theorem Rd.ne_stk {env : EnvH} {top a b : Word} (hr : Rd env top a)
    (hb : env.stackLimit.toNat ≤ b.toNat ∧ b.toNat < top.toNat - 104) : a ≠ b := fun e => hr.2.2 (e ▸ hb)

/-- The loop's pointers: the reversed point, `equality_point`, the heights, the weights. -/
structure Cw where
  pp : Word
  ep : Word
  hp : Word
  wp : Word

/-- **The loop's frame constants** (`sp = top - 0x240`): the point's end at `0x0a0`, the heights' count at `0x0a8`,
`equality_point`'s pointer at `0x090`, `T + 1` at `0x078`, `wp + 8` at `0x080`, the heights' pointer at `0x098` and
end at `0x0c8`, `equality_point`'s length at `top`, the masks. -/
def CstW (top : Word) (c : Cw) (n H T : Nat) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551200#64) = c.pp + BitVec.ofNat 64 (16 * n) ∧
  M.getMem (top + 18446744073709551208#64) = BitVec.ofNat 64 H ∧
  M.getMem (top + 18446744073709551184#64) = c.ep ∧
  M.getMem (top + 18446744073709551160#64) = BitVec.ofNat 64 (T + 1) ∧
  M.getMem (top + 18446744073709551168#64) = c.wp + 8#64 ∧
  M.getMem (top + 18446744073709551192#64) = c.hp ∧
  M.getMem (top + 18446744073709551240#64) = c.hp + BitVec.ofNat 64 (8 * H) ∧ Masks top M

/-- **The data the loop reads in `M1`**, outside its buffer, and the buffer's words. -/
structure Dw (env : EnvH) (top : Word) (M1 : MachineState) (c : Cw) (heights : List Nat) (eqp pt : List E) (T : Nat) :
    Prop where
  ptd : ∀ j (h : j < pt.length), RdW env top c.wp T (c.pp + BitVec.ofNat 64 (16 * j)) ∧
    RdW env top c.wp T (c.pp + BitVec.ofNat 64 (16 * j) + 8#64) ∧
    M1.getMem (c.pp + BitVec.ofNat 64 (16 * j)) = (Model.limbs pt[j]).1 ∧
    M1.getMem (c.pp + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs pt[j]).2
  eqd : ∀ j, j < pt.length → RdW env top c.wp T (c.ep + BitVec.ofNat 64 (16 * j)) ∧
    RdW env top c.wp T (c.ep + BitVec.ofNat 64 (16 * j) + 8#64) ∧
    M1.getMem (c.ep + BitVec.ofNat 64 (16 * j)) = (Model.limbs (eqp.getD j 0)).1 ∧
    M1.getMem (c.ep + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs (eqp.getD j 0)).2
  hs : ∀ j (_h : j < heights.length), RdW env top c.wp T (c.hp + BitVec.ofNat 64 (8 * j)) ∧
    M1.getMem (c.hp + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 heights[j]
  wrd : ∀ j, j < T → Rd env top (c.wp + BitVec.ofNat 64 (16 * j)) ∧ Rd env top (c.wp + BitVec.ofNat 64 (16 * j) + 8#64)
  wst : ∀ a : Word, c.wp.toNat ≤ a.toNat → a.toNat < c.wp.toNat + 16 * T →
    a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat
  wsz : c.wp.toNat + 16 * T < 2 ^ 64
  elen : RdW env top c.wp T top ∧ M1.getMem top = BitVec.ofNat 64 eqp.length
  hle : heights.length ≤ T
  hmax : ∀ h ∈ heights, h ≤ pt.length
  nle : pt.length ≤ eqp.length
  elt : eqp.length < 2 ^ 64
  nsmall : pt.length < 2 ^ 58
  hpos : 0 < pt.length → 0 < heights.length

/-- The frame slots the loop keeps: below `0x0b0`, `0x0c0`, `0x0c8`, and from `0x150` but `0x160`. -/
def KeptO (o : Word) : Prop :=
  (o.toNat < 0xb0 ∨ o.toNat = 0xc0 ∨ o.toNat = 0xc8 ∨ (0x150 ≤ o.toNat ∧ o.toNat ≠ 0x160)) ∧ o.toNat < 0x1d8

/-- **The kept frame slots** from `M` to `M'` (`sp = top - 0x240`). -/
def KeepW (top : Word) (M M' : MachineState) : Prop :=
  ∀ o, KeptO o → M'.getMem (top + 18446744073709551040#64 + o) = M.getMem (top + 18446744073709551040#64 + o)

theorem KeepW.refl (top : Word) (M : MachineState) : KeepW top M M := fun _ _ => rfl

theorem KeepW.at {top : Word} {M M' : MachineState} (h : KeepW top M M') (o : Word) {c : Word}
    (hc : 18446744073709551040#64 + o = c := by decide) (ho : KeptO o := by unfold KeptO; decide) :
    M'.getMem (top + c) = M.getMem (top + c) := by
  have := h o ho; rwa [BitVec.add_assoc, hc] at this

theorem KeepW.trans {top : Word} {M M' M'' : MachineState} (h : KeepW top M M') (h' : KeepW top M' M'') :
    KeepW top M M'' := fun o ho => (h' o ho).trans (h o ho)

/-- **`CstW` kept** through the kept frame slots. -/
theorem CstW.keep {top : Word} {c : Cw} {n H T : Nat} {M M' : MachineState} (h : KeepW top M M')
    (hc : CstW top c n H T M) : CstW top c n H T M' := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := hc
  exact ⟨(h.at 0xa0#64).trans c1, (h.at 0xa8#64).trans c2, (h.at 0x90#64).trans c3, (h.at 0x78#64).trans c4,
    (h.at 0x80#64).trans c5, (h.at 0x98#64).trans c6, (h.at 0xc8#64).trans c7, (h.at 0x190#64).trans m1,
    (h.at 0x178#64).trans m2, (h.at 0x180#64).trans m3, (h.at 0x158#64).trans m4, (h.at 0x188#64).trans m5,
    (h.at 0xc0#64).trans m6, (h.at 0x170#64).trans m7, (h.at 0x150#64).trans m8, (h.at 0x168#64).trans m9⟩

/-- **The coordinate head** (label 303): coordinate `v` next, `v` in `a3`, the heights' count in `s6`, the point's
cursor at `0x0b0`; the weights after `v` coordinates. -/
def WO (env : EnvH) (top : Word) (M1 M0 : MachineState) (c : Cw) (heights : List Nat) (eqp pt : List E) (T : Nat)
    (v : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551040#64 ∧ r .x13 = BitVec.ofNat 64 v ∧ r .x22 = BitVec.ofNat 64 heights.length ∧
    v < pt.length ∧ M.getMem (top + 18446744073709551216#64) = c.pp + BitVec.ofNat 64 (16 * v) ∧
    WtAt M c.wp (wOut T heights eqp pt v) ∧ FrW env top c.wp T M1 M ∧ KeepW top M0 M

/-- **The table head** (label 1053): coordinate `v`, table `k` next; `T + 1 - k` in `a1`, the height's address in
`a2`, `v` in `a3`, the weight's high limb's address in `a4`; the coordinate's words in the frame (the point's cursor,
the challenge's limbs, `equality`'s low limb, `eqp[v]`'s high limb, `v`); the weights after `k` tables. -/
def WI (env : EnvH) (top : Word) (M1 M0 : MachineState) (c : Cw) (heights : List Nat) (eqp pt : List E) (T : Nat)
    (v k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551040#64 ∧ r .x11 = BitVec.ofNat 64 (T + 1 - k) ∧
    r .x12 = c.hp + BitVec.ofNat 64 (8 * k) ∧ r .x13 = BitVec.ofNat 64 v ∧
    r .x14 = c.wp + BitVec.ofNat 64 (16 * k) + 8#64 ∧ v < pt.length ∧ k < heights.length ∧
    M.getMem (top + 18446744073709551216#64) = c.pp + BitVec.ofNat 64 (16 * v) ∧
    M.getMem (top + 18446744073709551264#64) = (Model.limbs (pt.getD v 0)).2 ∧
    M.getMem (top + 18446744073709551256#64) = (Model.limbs (eqp.getD v 0)).2 ∧
    M.getMem (top + 18446744073709551224#64) = (Model.limbs (pt.getD v 0)).1 ∧
    M.getMem (top + 18446744073709551248#64) =
      (Model.limbs (pt.getD v 0)).1 ^^^ (Model.limbs (eqp.getD v 0)).1 ^^^ 1#64 ∧
    M.getMem (top + 18446744073709551272#64) = BitVec.ofNat 64 v ∧
    WtAt M c.wp (wIn eqp pt heights v (wOut T heights eqp pt v) k) ∧ FrW env top c.wp T M1 M ∧ KeepW top M0 M

/-- **The coordinate's end** (label 296): coordinate `v` done, `v` in `a3`, the point's cursor at `0x0b0`. -/
def WE (env : EnvH) (top : Word) (M1 M0 : MachineState) (c : Cw) (heights : List Nat) (eqp pt : List E) (T : Nat)
    (v : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551040#64 ∧ r .x13 = BitVec.ofNat 64 v ∧ v < pt.length ∧
    M.getMem (top + 18446744073709551216#64) = c.pp + BitVec.ofNat 64 (16 * v) ∧
    WtAt M c.wp (wOut T heights eqp pt (v + 1)) ∧ FrW env top c.wp T M1 M ∧ KeepW top M0 M

/-- **The loop's exit** (label 1063): the weights after every coordinate. -/
def WX (env : EnvH) (top : Word) (M1 M0 : MachineState) (c : Cw) (heights : List Nat) (eqp pt : List E) (T : Nat)
    (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551040#64 ∧ r .x22 = BitVec.ofNat 64 heights.length ∧
    WtAt M c.wp (wOut T heights eqp pt pt.length) ∧ FrW env top c.wp T M1 M ∧ KeepW top M0 M

end Rv64mc.ProofF.Bus.TableSumcheck
