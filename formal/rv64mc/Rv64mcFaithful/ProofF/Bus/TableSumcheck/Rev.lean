/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.Rev

  **`table_sumcheck`'s point** (labels 164 to 170): the challenges `ch` copied in reverse into the point's buffer
  `[pp, pp + 16 n)`, the point `pt = ch.reverse`, from the last challenge's high limb down.

  ## Main results

  * `rv_x10`, `rv_x11`, `rv_step`, `rv_loop`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.WFill

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At Rd ptr_succ)
open LeanVM.Parameters
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {M1 : MachineState}

/-- The previous challenge's high limb's address. -/
theorem rv_x10 (q : Word) {m : Nat} (h : 0 < m) :
    q + BitVec.ofNat 64 (16 * m) + 18446744073709551608#64 = q + BitVec.ofNat 64 (16 * (m - 1)) + 8#64 := by
  bv_omega

/-- The next coordinate's high limb's address. -/
theorem rv_x11 (q : Word) (k : Nat) :
    q + BitVec.ofNat 64 (16 * k) + 24#64 = q + BitVec.ofNat 64 (16 * (k + 1)) + 8#64 := by
  bv_omega

/-- **The source and the destination** of the reversal: the challenges `ch` at `src` (read through `BK`, outside
the point's buffer), the point's buffer at `pp` (written, outside the frame and the static data). -/
structure RvD (env : EnvH) (top : Word) (M1 : MachineState) (src pp : Word) (ch : List E) : Prop where
  srd : ∀ j, j < ch.length → Rd env top (src + BitVec.ofNat 64 (16 * j)) ∧
    Rd env top (src + BitVec.ofNat 64 (16 * j) + 8#64)
  sval : ∀ j (h : j < ch.length), M1.getMem (src + BitVec.ofNat 64 (16 * j)) = (Model.limbs ch[j]).1 ∧
    M1.getMem (src + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs ch[j]).2
  soff : ∀ j, j < ch.length → OffW pp ch.length (src + BitVec.ofNat 64 (16 * j)) ∧
    OffW pp ch.length (src + BitVec.ofNat 64 (16 * j) + 8#64)
  drd : ∀ j, j < ch.length → Rd env top (pp + BitVec.ofNat 64 (16 * j)) ∧
    Rd env top (pp + BitVec.ofNat 64 (16 * j) + 8#64)
  dst : ∀ a : Word, pp.toNat ≤ a.toNat → a.toNat < pp.toNat + 16 * ch.length →
    a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat
  dsz : pp.toNat + 16 * ch.length < 2 ^ 64

/-- The first `j` coordinates of `ch.reverse` at `pp`. -/
def RevAt (M : MachineState) (pp : Word) (ch : List E) (j : Nat) : Prop :=
  ∀ j' (h : j' < ch.length), j' < j →
    M.getMem (pp + BitVec.ofNat 64 (16 * j')) = (Model.limbs ch[ch.length - 1 - j']).1 ∧
    M.getMem (pp + BitVec.ofNat 64 (16 * j') + 8#64) = (Model.limbs ch[ch.length - 1 - j']).2

set_option maxHeartbeats 30000 in -- one short executor stretch, two heap stores
set_option rv_sym.heap true in
/-- **One coordinate** (label 164 to 170): `ch[n - 1 - j]` to coordinate `j`. -/
theorem rv_step (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1) {src pp : Word} {ch : List E}
    (hD : RvD env top M1 src pp ch) {j : Nat} {r : Reg → Word} {M : MachineState}
    (hj : j < ch.length)
    (h10 : r .x10 = src + BitVec.ofNat 64 (16 * (ch.length - 1 - j)) + 8#64)
    (h11 : r .x11 = pp + BitVec.ofNat 64 (16 * j) + 8#64)
    (h18 : r .x18 = pp + BitVec.ofNat 64 (16 * ch.length) + 8#64)
    (hrv : RevAt M pp ch j) (hbk : BK env top pp ch.length M1 M)
    (hnx : ∀ r' M', r' .x10 = src + BitVec.ofNat 64 (16 * (ch.length - 1 - (j + 1))) + 8#64 →
      r' .x11 = pp + BitVec.ofNat 64 (16 * (j + 1)) + 8#64 → r' .x18 = r .x18 → r' .x2 = r .x2 →
      r' .x19 = r .x19 → r' .x20 = r .x20 → r' .x8 = r .x8 → r' .x21 = r .x21 → r' .x22 = r .x22 →
      r' .x26 = r .x26 → r' .x9 = r .x9 → j + 1 < ch.length → RevAt M' pp ch (j + 1) →
      BK env top pp ch.length M1 M' → At p i Q ret top rest 328 r' M')
    (hex : ∀ r' M', r' .x2 = r .x2 → r' .x19 = r .x19 → r' .x20 = r .x20 → r' .x8 = r .x8 →
      r' .x21 = r .x21 → r' .x22 = r .x22 → r' .x26 = r .x26 → r' .x9 = r .x9 → RevAt M' pp ch ch.length →
      BK env top pp ch.length M1 M' → At p i Q ret top rest 342 r' M') :
    At p i Q ret top rest 328 r M := by
  have hWM : WindowsH env top M := hW.after hbk.2.2
  have hst := hbk.2.1
  have hT := hD.dsz
  have hk : ch.length - 1 - j < ch.length := by omega
  have s0 := hD.srd _ hk
  have sv := hD.sval _ hk
  have so := hD.soff _ hk
  have d0 := hD.drd j hj
  have o0 : (pp + BitVec.ofNat 64 (16 * j)).toNat = pp.toNat + 16 * j := toNat_off (by omega)
  have o8 : (pp + BitVec.ofNat 64 (16 * j) + 8#64).toNat = pp.toNat + 16 * j + 8 := toNat_off8 (by omega)
  have t0 := hD.dst (pp + BitVec.ofNat 64 (16 * j)) (by omega) (by omega)
  have t8 := hD.dst (pp + BitVec.ofNat 64 (16 * j) + 8#64) (by omega) (by omega)
  have v0 : M.getMem (src + BitVec.ofNat 64 (16 * (ch.length - 1 - j))) = (Model.limbs ch[ch.length - 1 - j]).1 :=
    (hbk.1 _ (.inr so.1)).trans sv.1
  have v8 : M.getMem (src + BitVec.ofNat 64 (16 * (ch.length - 1 - j)) + 8#64) =
      (Model.limbs ch[ch.length - 1 - j]).2 := (hbk.1 _ (.inr so.2)).trans sv.2
  have hR := And.intro h10 (And.intro h11 h18)
  unfold At
  rv_introT hR
  rv_symTH hp stop [328, 342]
  · exact s0.1.1
  · exact s0.2.1
  · exact d0.1.1
  · exact hWM.noCodeAt d0.1.1 (by decide)
  · exact d0.2.1
  · exact (hWM.after (by simp only [MachineState.code_setMem])).noCodeAt d0.2.1 (by decide)
  all_goals
    rw [rv_x11] at hc
    have hbk' := (hbk.store d0.1 ⟨by omega, by omega⟩ t0
      (v := M.getMem (src + BitVec.ofNat 64 (16 * (ch.length - 1 - j))))).store d0.2 ⟨by omega, by omega⟩ t8
      (v := M.getMem (src + BitVec.ofNat 64 (16 * (ch.length - 1 - j)) + 8#64))
    have hrv' : RevAt ((M.setMem (pp + BitVec.ofNat 64 (16 * j))
        (M.getMem (src + BitVec.ofNat 64 (16 * (ch.length - 1 - j))))).setMem (pp + BitVec.ofNat 64 (16 * j) + 8#64)
        (M.getMem (src + BitVec.ofNat 64 (16 * (ch.length - 1 - j)) + 8#64))) pp ch (j + 1) := by
      intro j' hj' hjj
      have oj : (pp + BitVec.ofNat 64 (16 * j')).toNat = pp.toNat + 16 * j' := toNat_off (by omega)
      have oj8 : (pp + BitVec.ofNat 64 (16 * j') + 8#64).toNat = pp.toNat + 16 * j' + 8 := toNat_off8 (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hjj with h | rfl
      · have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b h e => h (e ▸ rfl)
        rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
          MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega))]
        exact hrv j' hj' h
      · refine ⟨?_, ?_⟩
        · rw [MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
            MachineState.getMem_setMem_eq, v0]
        · rw [MachineState.getMem_setMem_eq, v8]
    have hinj : pp + BitVec.ofNat 64 (16 * (j + 1)) + 8#64 = pp + BitVec.ofNat 64 (16 * ch.length) + 8#64 →
        j + 1 = ch.length := fun h => by
      have := congrArg BitVec.toNat ((BitVec.add_left_inj 8#64).1 h)
      rw [toNat_off (by omega), toNat_off (by omega)] at this; omega
  · have hj2 : j + 1 < ch.length := by
      rcases Nat.lt_or_ge (j + 1) ch.length with h | h
      · exact h
      · exfalso; apply hc; rw [show j + 1 = ch.length by omega]
    refine hnx _ _ ?_ (rv_x11 _ _) (by rw [Tactic.rf_get_x18, h18]) rfl rfl rfl rfl rfl rfl rfl rfl hj2 hrv' hbk'
    rw [Tactic.rf_get_x10, rv_x10 _ (by omega), show ch.length - 1 - j - 1 = ch.length - 1 - (j + 1) by omega]
  · have e := hinj hc
    exact hex _ _ rfl rfl rfl rfl rfl rfl rfl rfl (fun j' h _ => hrv' j' h (by omega)) hbk'

/-- **The reversal** (label 164): from coordinate `j`, the point `ch.reverse` at `pp` to label 171. -/
theorem rv_loop (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1) {src pp : Word} {ch : List E}
    (hD : RvD env top M1 src pp ch) {a2 a8 a9 a19 a20 a21 a22 a26 : Word}
    (hex : ∀ r' M', r' .x2 = a2 → r' .x19 = a19 → r' .x20 = a20 → r' .x8 = a8 → r' .x21 = a21 → r' .x22 = a22 →
      r' .x26 = a26 → r' .x9 = a9 → (∀ j (h : j < ch.reverse.length), M'.getMem (pp + BitVec.ofNat 64 (16 * j)) =
        (Model.limbs ch.reverse[j]).1 ∧ M'.getMem (pp + BitVec.ofNat 64 (16 * j) + 8#64) =
          (Model.limbs ch.reverse[j]).2) →
      BK env top pp ch.length M1 M' → At p i Q ret top rest 342 r' M') :
    ∀ j r M, j < ch.length → r .x10 = src + BitVec.ofNat 64 (16 * (ch.length - 1 - j)) + 8#64 →
      r .x11 = pp + BitVec.ofNat 64 (16 * j) + 8#64 → r .x18 = pp + BitVec.ofNat 64 (16 * ch.length) + 8#64 →
      r .x2 = a2 → r .x19 = a19 → r .x20 = a20 → r .x8 = a8 → r .x21 = a21 → r .x22 = a22 → r .x26 = a26 →
      r .x9 = a9 → RevAt M pp ch j → BK env top pp ch.length M1 M → At p i Q ret top rest 328 r M := by
  have hex' : ∀ r' M', r' .x2 = a2 → r' .x19 = a19 → r' .x20 = a20 → r' .x8 = a8 → r' .x21 = a21 →
      r' .x22 = a22 → r' .x26 = a26 → r' .x9 = a9 → RevAt M' pp ch ch.length → BK env top pp ch.length M1 M' →
      At p i Q ret top rest 342 r' M' := fun r' M' e2 e19 e20 e8 e21 e22 e26 e9 hrv hbk =>
    hex r' M' e2 e19 e20 e8 e21 e22 e26 e9 (fun j h => by
      rw [List.getElem_reverse]; exact hrv j (by simpa using h) (by simpa using h)) hbk
  suffices h : ∀ d j r M, ch.length - j = d → j < ch.length →
      r .x10 = src + BitVec.ofNat 64 (16 * (ch.length - 1 - j)) + 8#64 →
      r .x11 = pp + BitVec.ofNat 64 (16 * j) + 8#64 → r .x18 = pp + BitVec.ofNat 64 (16 * ch.length) + 8#64 →
      r .x2 = a2 → r .x19 = a19 → r .x20 = a20 → r .x8 = a8 → r .x21 = a21 → r .x22 = a22 → r .x26 = a26 →
      r .x9 = a9 → RevAt M pp ch j → BK env top pp ch.length M1 M → At p i Q ret top rest 328 r M from
    fun j r M => h _ j r M rfl
  intro d
  induction d with
  | zero => intro j r M hd hj; omega
  | succ d ih =>
    intro j r M hd hj h10 h11 h18 h2 h19 h20 h8 h21 h22 h26 h9 hrv hbk
    exact rv_step hp hW hD hj h10 h11 h18 hrv hbk
      (fun r' M' e10 e11 e18 e2 e19 e20 e8 e21 e22 e26 e9 hj2 hrv' hbk' =>
        ih (j + 1) r' M' (by omega) hj2 e10 e11 (e18.trans h18) (e2.trans h2) (e19.trans h19) (e20.trans h20)
          (e8.trans h8) (e21.trans h21) (e22.trans h22) (e26.trans h26) (e9.trans h9) hrv' hbk')
      (fun r' M' e2 e19 e20 e8 e21 e22 e26 e9 hrv' hbk' =>
        hex' r' M' (e2.trans h2) (e19.trans h19) (e20.trans h20) (e8.trans h8) (e21.trans h21) (e22.trans h22)
          (e26.trans h26) (e9.trans h9) hrv' hbk')

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.rv_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.TableSumcheck.rv_loop

end Rv64mc.ProofF.Bus.TableSumcheck
