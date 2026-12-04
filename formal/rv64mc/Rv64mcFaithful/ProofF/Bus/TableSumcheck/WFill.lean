/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.WFill

  **`table_sumcheck`'s weights' fill** (labels 207 to 220, `vec![E::ONE; tables.len()]` after its allocation): `ONE`
  stored at each of the `T` weights, the last after the loop (labels 212 to 215); then the point's length tested, to
  the loop's constants (label 231) or for no coordinate to the rows (label 1063).

  ## Main definitions

  * `Ones`, `BK`

  ## Main results

  * `fl_step`, `fl_loop`, `fl_tail`, `wfill`, `wbuild`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.WSetup

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At Rd ptr_succ)
open LeanVM.Parameters
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {M1 : MachineState} {c : Cw} {heights : List Nat} {eqp pt : List E} {T : Nat}

/-- The first `j` weights `ONE`. -/
def Ones (M : MachineState) (wp : Word) (j : Nat) : Prop :=
  ∀ j' < j, M.getMem (wp + BitVec.ofNat 64 (16 * j')) = 1#64 ∧ M.getMem (wp + BitVec.ofNat 64 (16 * j') + 8#64) = 0#64

/-- **The memory kept since `M1`** by the fill: the frame below the saves and everything outside the buffer
`[wp, wp + 16 T)`; the static data, the code. -/
def BK (env : EnvH) (top wp : Word) (T : Nat) (M1 M : MachineState) : Prop :=
  (∀ a, (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 104) ∨ OffW wp T a → M.getMem a = M1.getMem a) ∧
    env.Static M ∧ M.code = M1.code

theorem BK.store {env : EnvH} {top wp : Word} {T : Nat} {M1 M : MachineState} (h : BK env top wp T M1 M)
    {q v : Word} (hr : Rd env top q) (hin : wp.toNat ≤ q.toNat ∧ q.toNat < wp.toNat + 16 * T)
    (hs : q.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ q.toNat) : BK env top wp T M1 (M.setMem q v) := by
  refine ⟨fun a ha => ?_, EnvH.static_setMem h.2.1 hs, by simp only [MachineState.code_setMem]; exact h.2.2⟩
  rw [MachineState.getMem_setMem_ne]
  · exact h.1 a ha
  · rintro rfl
    rcases ha with ha | ha
    · exact hr.2.2 ha
    · unfold OffW at ha; omega

set_option maxHeartbeats 25000 in -- one short executor stretch, two heap stores
set_option rv_sym.heap true in
/-- **One weight `ONE`** (label 212 to 215): the weight `j`, not the last two. -/
theorem fl_step (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1)
    (hD : Dw env top M1 c heights eqp pt T) {j : Nat} {r : Reg → Word} {M : MachineState}
    (h2 : r .x2 = top + 18446744073709551040#64) (h10 : r .x10 = 1#64)
    (h11 : r .x11 = c.wp + BitVec.ofNat 64 (16 * j)) (h12 : r .x12 = c.wp + BitVec.ofNat 64 (16 * (T - 1)))
    (hj : j + 1 < T) (hone : Ones M c.wp j) (hbk : BK env top c.wp T M1 M)
    (hnx : ∀ r' M', r' .x2 = r .x2 → r' .x8 = r .x8 → r' .x22 = r .x22 → r' .x10 = 1#64 →
      r' .x11 = c.wp + BitVec.ofNat 64 (16 * (j + 1)) → r' .x12 = r .x12 → j + 2 < T → Ones M' c.wp (j + 1) →
      BK env top c.wp T M1 M' → At p i Q ret top rest 424 r' M')
    (hex : ∀ r' M', r' .x2 = r .x2 → r' .x8 = r .x8 → r' .x22 = r .x22 → r' .x10 = 1#64 →
      r' .x11 = c.wp + BitVec.ofNat 64 (16 * (T - 1)) → Ones M' c.wp (T - 1) →
      BK env top c.wp T M1 M' → At p i Q ret top rest 432 r' M') :
    At p i Q ret top rest 424 r M := by
  have hWM : WindowsH env top M := hW.after hbk.2.2
  have hst := hbk.2.1
  have hT := hD.wsz
  have hjT : j < T := by omega
  have r0 := (hD.wrd j hjT).1
  have r8 := (hD.wrd j hjT).2
  have o0 : (c.wp + BitVec.ofNat 64 (16 * j)).toNat = c.wp.toNat + 16 * j := toNat_off (by omega)
  have o8 : (c.wp + BitVec.ofNat 64 (16 * j) + 8#64).toNat = c.wp.toNat + 16 * j + 8 := toNat_off8 (by omega)
  have s0 := hD.wst (c.wp + BitVec.ofNat 64 (16 * j)) (by omega) (by omega)
  have s8 := hD.wst (c.wp + BitVec.ofNat 64 (16 * j) + 8#64) (by omega) (by omega)
  have hR := And.intro h2 (And.intro h10 (And.intro h11 h12))
  unfold At
  rv_introT hR
  rv_symTH hp stop [424, 432]
  · exact r0.1
  · exact hWM.noCodeAt r0.1 (by decide)
  · exact r8.1
  · exact (hWM.after (by simp only [MachineState.code_setMem])).noCodeAt r8.1 (by decide)
  all_goals
    have hbk' := (hbk.store r0 ⟨by omega, by omega⟩ s0 (v := 1#64)).store r8 ⟨by omega, by omega⟩ s8 (v := 0#64)
    have hone' : Ones ((M.setMem (c.wp + BitVec.ofNat 64 (16 * j)) 1#64).setMem
        (c.wp + BitVec.ofNat 64 (16 * j) + 8#64) 0#64) c.wp (j + 1) := by
      intro j' hj'
      have oj : (c.wp + BitVec.ofNat 64 (16 * j')).toNat = c.wp.toNat + 16 * j' := toNat_off (by omega)
      have oj8 : (c.wp + BitVec.ofNat 64 (16 * j') + 8#64).toNat = c.wp.toNat + 16 * j' + 8 := toNat_off8 (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
      · have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b h e => h (e ▸ rfl)
        rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
          MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega))]
        exact hone j' h
      · refine ⟨?_, MachineState.getMem_setMem_eq ..⟩
        rw [MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
          MachineState.getMem_setMem_eq]
  · have hj2 : j + 2 < T := by
      rcases Nat.lt_or_ge (j + 2) T with h | h
      · exact h
      · exfalso; apply hc; rw [ptr_succ, show j + 1 = T - 1 by omega]
    exact hnx _ _ (by rw [Tactic.rf_get_x2, h2]) rfl rfl rfl (ptr_succ _ _ _) (by rw [Tactic.rf_get_x12, h12]) hj2
      hone' hbk'
  · have hj2 : j + 1 = T - 1 := by
      rw [ptr_succ] at hc
      have := congrArg BitVec.toNat ((BitVec.add_right_inj c.wp).1 hc)
      simp only [BitVec.toNat_ofNat] at this; omega
    refine hex _ _ (by rw [Tactic.rf_get_x2, h2]) rfl rfl rfl ?_ ?_ hbk'
    · rw [Tactic.rf_get_x11, ptr_succ, hj2]
    · rw [← hj2]; exact hone'

/-- **The fill's loop** (label 212): from weight `j`, every weight but the last `ONE`. -/
theorem fl_loop (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1) (hD : Dw env top M1 c heights eqp pt T)
    {a8 a22 : Word}
    (hex : ∀ r' M', r' .x2 = top + 18446744073709551040#64 → r' .x8 = a8 → r' .x22 = a22 → r' .x10 = 1#64 →
      r' .x11 = c.wp + BitVec.ofNat 64 (16 * (T - 1)) → Ones M' c.wp (T - 1) →
      BK env top c.wp T M1 M' → At p i Q ret top rest 432 r' M') :
    ∀ j r M, j + 1 < T → r .x2 = top + 18446744073709551040#64 → r .x8 = a8 → r .x22 = a22 → r .x10 = 1#64 →
      r .x11 = c.wp + BitVec.ofNat 64 (16 * j) → r .x12 = c.wp + BitVec.ofNat 64 (16 * (T - 1)) → Ones M c.wp j →
      BK env top c.wp T M1 M → At p i Q ret top rest 424 r M := by
  suffices h : ∀ d j r M, T - j = d → j + 1 < T → r .x2 = top + 18446744073709551040#64 → r .x8 = a8 →
      r .x22 = a22 → r .x10 = 1#64 → r .x11 = c.wp + BitVec.ofNat 64 (16 * j) →
      r .x12 = c.wp + BitVec.ofNat 64 (16 * (T - 1)) → Ones M c.wp j → BK env top c.wp T M1 M →
      At p i Q ret top rest 424 r M from fun j r M => h _ j r M rfl
  intro d
  induction d with
  | zero => intro j r M hd hj; omega
  | succ d ih =>
    intro j r M hd hj h2 h8 h22 h10 h11 h12 hone hbk
    refine fl_step hp hW hD h2 h10 h11 h12 hj hone hbk (fun r' M' e2 e8 e22 e10 e11 e12 hj2 hone' hbk' =>
      ih (j + 1) r' M' (by omega) (by omega) (e2.trans h2) (e8.trans h8) (e22.trans h22) e10 e11 (e12.trans h12)
        hone' hbk') (fun r' M' e2 e8 e22 e10 e11 hone' hbk' =>
      hex r' M' (e2.trans h2) (e8.trans h8) (e22.trans h22) e10 e11 hone' hbk')

/-- **`ONE` everywhere** is `wOut 0`. -/
theorem Ones.wtAt {M : MachineState} {wp : Word} {T : Nat} (h : Ones M wp T) (heights : List Nat) (eqp pt : List E) :
    WtAt M wp (wOut T heights eqp pt 0) := by
  intro j hj
  simp only [wOut, List.getElem_replicate, Model.limbs_one]
  exact h j (by simpa [wOut] using hj)

set_option maxHeartbeats 50000 in -- one short executor stretch, two heap stores
set_option rv_sym.heap true in
/-- **The last weight `ONE`, and the point's length tested** (label 216 to 220): to the loop's constants (label
231) or for no coordinate to the rows (label 1063). -/
theorem fl_tail (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hD : Dw env top M1 c heights eqp pt T) (hT1 : 0 < T) {n : Nat} (hn : n < 2 ^ 64)
    (m48 : M1.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 n) {r : Reg → Word} {M : MachineState}
    (h2 : r .x2 = top + 18446744073709551040#64) (h10 : r .x10 = 1#64)
    (h11 : r .x11 = c.wp + BitVec.ofNat 64 (16 * (T - 1))) (hone : Ones M c.wp (T - 1))
    (hbk : BK env top c.wp T M1 M)
    (hk : ∀ r' M', r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 → r' .x22 = r .x22 →
      WtAt M' c.wp (wOut T heights eqp pt 0) → BK env top c.wp T M1 M' →
      (n ≠ 0 → At p i Q ret top rest 462 r' M') ∧ (n = 0 → At p i Q ret top rest 2126 r' M')) :
    At p i Q ret top rest 432 r M := by
  have hWM : WindowsH env top M := hW.after hbk.2.2
  have hst := hbk.2.1
  have hT := hD.wsz
  have r0 := (hD.wrd (T - 1) (by omega)).1
  have r8 := (hD.wrd (T - 1) (by omega)).2
  have o0 : (c.wp + BitVec.ofNat 64 (16 * (T - 1))).toNat = c.wp.toNat + 16 * (T - 1) := toNat_off (by omega)
  have o8 : (c.wp + BitVec.ofNat 64 (16 * (T - 1)) + 8#64).toNat = c.wp.toNat + 16 * (T - 1) + 8 :=
    toNat_off8 (by omega)
  have s0 := hD.wst (c.wp + BitVec.ofNat 64 (16 * (T - 1))) (by omega) (by omega)
  have s8 := hD.wst (c.wp + BitVec.ofNat 64 (16 * (T - 1)) + 8#64) (by omega) (by omega)
  have hbk' := (hbk.store r0 ⟨by omega, by omega⟩ s0 (v := 1#64)).store r8 ⟨by omega, by omega⟩ s8 (v := 0#64)
  have hfr48 : M.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 n :=
    (hbk.1 _ (.inl (by rv_closeTH))).trans m48
  have hone' : Ones ((M.setMem (c.wp + BitVec.ofNat 64 (16 * (T - 1))) 1#64).setMem
      (c.wp + BitVec.ofNat 64 (16 * (T - 1)) + 8#64) 0#64) c.wp T := by
    intro j' hj'
    have oj : (c.wp + BitVec.ofNat 64 (16 * j')).toNat = c.wp.toNat + 16 * j' := toNat_off (by omega)
    have oj8 : (c.wp + BitVec.ofNat 64 (16 * j') + 8#64).toNat = c.wp.toNat + 16 * j' + 8 := toNat_off8 (by omega)
    rcases Nat.lt_or_ge j' (T - 1) with h | h
    · have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b h e => h (e ▸ rfl)
      rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega))]
      exact hone j' h
    · obtain rfl : j' = T - 1 := by omega
      refine ⟨?_, MachineState.getMem_setMem_eq ..⟩
      rw [MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
        MachineState.getMem_setMem_eq]
  have hR := And.intro h2 (And.intro h10 h11)
  unfold At
  rv_introT hR
  rv_symTH hp stop [462, 2126]
  · exact r0.1
  · exact hWM.noCodeAt r0.1 (by decide)
  · exact r8.1
  · exact (hWM.after (by simp only [MachineState.code_setMem])).noCodeAt r8.1 (by decide)
  all_goals rw [hfr48] at hc
  · refine (hk _ _ ?_ ?_ ?_ (hone'.wtAt heights eqp pt) hbk').1 ?_
    · rfl
    · rfl
    · rfl
    · exact fun h0 => hc (by rw [h0])
  · refine (hk _ _ ?_ ?_ ?_ (hone'.wtAt heights eqp pt) hbk').2 ?_
    · rfl
    · rfl
    · rfl
    · have := congrArg BitVec.toNat hc; simp only [BitVec.toNat_ofNat] at this; omega

theorem len_m16 (q : Word) {T : Nat} (h1 : 0 < T) (h2 : T < 2 ^ 60) :
    BitVec.ofNat 64 (16 * T) + q + 18446744073709551600#64 = q + BitVec.ofNat 64 (16 * (T - 1)) := by
  bv_omega

set_option maxHeartbeats 25000 in -- one short executor stretch
set_option rv_sym.heap true in
/-- **The weights' fill** (label 207 to 220): `ONE` at each of the `T` weights; to the loop's constants or the rows. -/
theorem wfill (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hD : Dw env top M1 c heights eqp pt T) (hT1 : 0 < T) {n : Nat} (hn : n < 2 ^ 64)
    (m48 : M1.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 n)
    (m40 : M1.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 T)
    (m38 : M1.getMem (top + 18446744073709551096#64) = c.wp) (hst : env.Static M1) {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64) (h10 : r .x10 = 1#64) (h11 : r .x11 = c.wp)
    (h18 : r .x18 = BitVec.ofNat 64 (16 * T))
    (hk : ∀ r' M', r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 → r' .x22 = r .x22 →
      WtAt M' c.wp (wOut T heights eqp pt 0) → BK env top c.wp T M1 M' →
      (n ≠ 0 → At p i Q ret top rest 462 r' M') ∧ (n = 0 → At p i Q ret top rest 2126 r' M')) :
    At p i Q ret top rest 414 r M1 := by
  have hWM : WindowsH env top M1 := hW
  have hT := hD.wsz
  have hbk : BK env top c.wp T M1 M1 := ⟨fun _ _ => rfl, hst, rfl⟩
  have hR := And.intro h2 (And.intro h10 (And.intro h11 h18))
  have htail : ∀ r' M', r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 → r' .x22 = r .x22 →
      r' .x10 = 1#64 → r' .x11 = c.wp + BitVec.ofNat 64 (16 * (T - 1)) → Ones M' c.wp (T - 1) →
      BK env top c.wp T M1 M' → At p i Q ret top rest 432 r' M' :=
    fun r' M' e2 e8 e22 e10 e11 hone hbk' => fl_tail hp hW hroom h16 hD hT1 hn m48 e2 e10 e11 hone hbk'
      fun r'' M'' f2 f8 f22 => hk r'' M'' f2 (f8.trans e8) (f22.trans e22)
  unfold At
  rv_introT hR
  rv_symTH hp stop [424, 432]
  all_goals rw [m40] at hc
  · have h1 : T = 1 := by
      have := congrArg BitVec.toNat hc; simp only [BitVec.toNat_ofNat] at this; omega
    refine htail _ _ rfl rfl rfl rfl ?_ ?_ hbk
    · rw [Tactic.rf_get_x11, h1]; simp
    · intro j hj; omega
  · have h2' : 1 < T := by
      rcases Nat.lt_or_ge 1 T with h | h
      · exact h
      · exfalso; apply hc; rw [show T = 1 by omega]
    refine fl_loop hp hW hD htail 0 _ _ (by omega) rfl rfl rfl rfl ?_ ?_ (fun j hj => by omega) hbk
    · rw [Tactic.rf_get_x11, m38]; simp
    · rw [Tactic.rf_get_x12, m38, len_m16 _ hT1 (by omega)]

/-- A frame slot below the saves is in the frame. -/
theorem slot_frame {env : EnvH} {top o : Word} (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (ho : o.toNat < 0x1d8) : env.stackLimit.toNat ≤ (top + 18446744073709551040#64 + o).toNat ∧
      (top + 18446744073709551040#64 + o).toNat < top.toNat - 104 := by
  have t : (top + 18446744073709551040#64).toNat = top.toNat - 576 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have t2 : (top + 18446744073709551040#64 + o).toNat = top.toNat - 576 + o.toNat := by
    rw [BitVec.toNat_add, t]; have := top.isLt; omega
  rw [t2]; omega

theorem BK.frW {env : EnvH} {top wp : Word} {T : Nat} {M1 M : MachineState} (h : BK env top wp T M1 M) :
    FrW env top wp T M1 M :=
  ⟨fun a _ hb => h.1 a (.inr hb), h.2.1, h.2.2⟩

/-- **The weights** (label 207 to 1063): the fill, then for some coordinate the loop with its constants; the weights
`tableWeightsRust`'s (`tableWeightsRust_wOut`), the frame's slots below `0x078` and from `0x088` to `0x0a0` kept. -/
theorem wbuild (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hdat : (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo, 0x8888888888888888#64) ∈ env.data)
    (hD : Dw env top M1 c heights eqp pt T) (hT1 : 0 < T)
    (m48 : M1.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 pt.length)
    (m40 : M1.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 T)
    (m38 : M1.getMem (top + 18446744073709551096#64) = c.wp)
    (m20 : M1.getMem (top + 18446744073709551072#64) = c.pp)
    (m98 : M1.getMem (top + 18446744073709551192#64) = c.hp)
    (m90 : M1.getMem (top + 18446744073709551184#64) = c.ep) (hst : env.Static M1) {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64) (h10 : r .x10 = 1#64) (h11 : r .x11 = c.wp)
    (h18 : r .x18 = BitVec.ofNat 64 (16 * T)) (h8 : r .x8 = BitVec.ofNat 64 (8 * heights.length))
    (h22 : r .x22 = BitVec.ofNat 64 heights.length)
    (hX : ∀ r' M', r' .x2 = top + 18446744073709551040#64 → r' .x22 = BitVec.ofNat 64 heights.length →
      WtAt M' c.wp (wOut T heights eqp pt pt.length) → FrW env top c.wp T M1 M' →
      (∀ o : Word, (o.toNat < 0x78 ∨ (0x88 ≤ o.toNat ∧ o.toNat < 0xa0)) →
        M'.getMem (top + 18446744073709551040#64 + o) = M1.getMem (top + 18446744073709551040#64 + o)) →
      At p i Q ret top rest 2126 r' M') :
    At p i Q ret top rest 414 r M1 := by
  have hns := hD.nsmall
  refine wfill hp hW hroom h16 hD hT1 (n := pt.length) (by omega) m48 m40 m38 hst h2 h10 h11 h18
    fun r' M' e2 e8 e22 hwt hbk => ⟨fun hn0 => ?_, fun hn0 => ?_⟩
  · have hfm : ∀ d, (∃ o : Word, o.toNat < 0x1d8 ∧ 18446744073709551040#64 + o = d) →
        M'.getMem (top + d) = M1.getMem (top + d) := by
      rintro d ⟨o, ho, rfl⟩
      rw [← BitVec.add_assoc]; exact hbk.1 _ (.inl (slot_frame hroom ho))
    refine weights hp hW hroom h16 hdat hD (by omega) e2 (e8.trans h8) (e22.trans h22)
      ((hfm _ ⟨72#64, by decide, by decide⟩).trans m48) ((hfm _ ⟨64#64, by decide, by decide⟩).trans m40)
      ((hfm _ ⟨32#64, by decide, by decide⟩).trans m20) ((hfm _ ⟨56#64, by decide, by decide⟩).trans m38)
      ((hfm _ ⟨152#64, by decide, by decide⟩).trans m98) ((hfm _ ⟨144#64, by decide, by decide⟩).trans m90)
      hwt hbk.frW fun M0 r'' M'' hX' hS => hX r'' M'' hX'.1 hX'.2.1 hX'.2.2.1 hX'.2.2.2.1 fun o ho => ?_
    rw [hS o ho]
    exact hbk.1 _ (.inl (slot_frame hroom (by omega)))
  · have hz : pt.length = 0 := hn0
    refine hX r' M' e2 (e22.trans h22) (by rw [hz]; exact hwt) hbk.frW fun o ho =>
      hbk.1 _ (.inl (slot_frame hroom (by omega)))

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.wbuild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.TableSumcheck.wbuild

end Rv64mc.ProofF.Bus.TableSumcheck
