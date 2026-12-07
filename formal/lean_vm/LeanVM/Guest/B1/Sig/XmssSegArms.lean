/-
  LeanVM.Guest.B1.Sig.XmssSegArms

  The codeword of the leanXMSS check in `main_loop2` (`lean_ethereum.py`), sound: its
  sixteen dispatches each take one arm, and the arms' walks, products and encodings give the chains'
  tips, the target sum and the digest's first cell.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSegT
public import LeanVM.Guest.B1.Sig.WotsSound
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
public import LeanVM.Guest.B1.Sig.XmssGroups
public import LeanVM.Guest.B1.Sig.Codeword
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.NormNum

/-!
# The codeword's groups of four, sound

* `sSt`: group `p`'s running product, encoding and virtual base; `sGroupsT_sound`: each of the
  groups' dispatches takes an arm `k < 256` of `armT` (`SGroupOK`);
* `sGroups_vals`: the product and the encoding the dispatches fold;
* `sCodewordT_sound`: with group `p`'s arm `sK p`, each chain's tip (`sTip`) is its chain from its
  start (`sStart`) at digit `lxDigit sK i`, the digits sum to the target in the exponent, and the
  digest's first cell is their base-4 number.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop}

/-! ## The groups -/

/-- Group `p`'s running product and encoding cells and its virtual base, the groups from `vb0`. -/
def sSt (W : WotsT) (vb0 : Nat) : Nat → V × V × Nat
  | 0 => (.n (val% «main_loop2» "xi"), .n (val% «main_loop2» "xi"), vb0)
  | p + 1 =>
      let st := sSt W vb0 p
      (prodT W (4 * p) (p == 0) 4 st.2.2, encT W (4 * p) (p == 0) 4 st.2.2,
        (groupArmsT W (4 * p) 4 (p == 0) st.1 st.2.1 st.2.2).2 - 6)

/-- Group `p`'s arm `k`, from its base. -/
def sArm (W : WotsT) (vb0 p k : Nat) : List Stmt × Nat :=
  armT W (slotsT W (4 * p) (p == 0) (sSt W vb0 p).2.2) (4 * p) 4 (p == 0) (sSt W vb0 p).1
    (sSt W vb0 p).2.1 (prodT W (4 * p) (p == 0) 4 (sSt W vb0 p).2.2)
    (encT W (4 * p) (p == 0) 4 (sSt W vb0 p).2.2) k
    (armBase W (slotsT W (4 * p) (p == 0) (sSt W vb0 p).2.2) (4 * p) 4 (p == 0) (sSt W vb0 p).1
      (sSt W vb0 p).2.1 (prodT W (4 * p) (p == 0) 4 (sSt W vb0 p).2.2)
      (encT W (4 * p) (p == 0) 4 (sSt W vb0 p).2.2) 0 k ((sSt W vb0 p).2.2 + 6))

/-- What group `p`'s dispatch establishes: its digit word `g^k`, `k < 256`, and arm `k`'s atoms. -/
def SGroupOK (rd : Reader) (σ : Val) (W : WotsT) (dg vb0 p : Nat) : Prop :=
  ∃ k < 256, σ (.n (dg + p)) = ofK (addressOfIndex k) ∧ AtomsHold rd σ (sArm W vb0 p k).1

theorem sGroupsT_eq (W : WotsT) (dg vb0 : Nat) : ∀ (m p : Nat),
    (sGroupsT W dg m p (sSt W vb0 p).1 (sSt W vb0 p).2.1 (sSt W vb0 p).2.2).2 =
      ((sSt W vb0 (p + m)).2.2, (List.range m).flatMap (fun j => (List.range 4).map fun r =>
        V.n (slotsT W (4 * (p + j)) (p + j == 0) (sSt W vb0 (p + j)).2.2 r 2)),
        (sSt W vb0 (p + m)).1, (sSt W vb0 (p + m)).2.1)
  | 0, p => rfl
  | m + 1, p => by
      have ih := sGroupsT_eq W dg vb0 m (p + 1)
      have e : (sGroupsT W dg m (p + 1) (prodT W (4 * p) (p == 0) 4 (sSt W vb0 p).2.2)
          (encT W (4 * p) (p == 0) 4 (sSt W vb0 p).2.2)
          ((groupArmsT W (4 * p) 4 (p == 0) (sSt W vb0 p).1 (sSt W vb0 p).2.1 (sSt W vb0 p).2.2).2 - 6)).2 =
          ((sSt W vb0 (p + 1 + m)).2.2, (List.range m).flatMap (fun j => (List.range 4).map
            fun r => V.n (slotsT W (4 * (p + 1 + j)) (p + 1 + j == 0) (sSt W vb0 (p + 1 + j)).2.2 r 2)),
            (sSt W vb0 (p + 1 + m)).1, (sSt W vb0 (p + 1 + m)).2.1) := ih
      simp only [sGroupsT]
      rw [e, show p + 1 + m = p + (m + 1) by omega]
      simp only [Prod.mk.injEq, true_and, and_true]
      rw [List.range_succ_eq_map (n := m), List.flatMap_cons, List.flatMap_map]
      simp only [Nat.add_zero]
      refine congrArg (_ ++ ·) (List.flatMap_congr fun j _ => ?_)
      simp only [Nat.succ_eq_add_one, show p + 1 + j = p + (j + 1) by omega]

theorem sGroupsT_sound {W : WotsT} (hW : StepAtoms W) (dg vb0 : Nat) {rest : List Stmt} {next : Prop} :
    ∀ (m p : Nat),
    Stmt.HoldsList C rd σ ((sGroupsT W dg m p (sSt W vb0 p).1 (sSt W vb0 p).2.1
      (sSt W vb0 p).2.2).1 ++ rest) next kret →
      Stmt.HoldsList C rd σ rest next kret ∧ ∀ j < m, SGroupOK rd σ W dg vb0 (p + j)
  | 0, p, h => ⟨by simpa [sGroupsT] using h, fun j hj => absurd hj (by omega)⟩
  | m + 1, p, h => by
      simp only [sGroupsT, List.cons_append, Stmt.HoldsList] at h
      rw [holds_match_iff] at h
      obtain ⟨j, hj, hx, ha⟩ := h
      simp only [groupArmsT] at hj ha
      rw [armsT_length] at hj
      rw [armsT_getElem] at ha
      simp only [Nat.zero_add] at ha
      have ha' := (holdsList_noRet _ (noRetList_of_atomsOnly (armT_atoms hW _ _ _ _ _ _ _ _ _ _)) _ _).mp ha
      have ih := sGroupsT_sound hW dg vb0 m (p + 1) (by simpa only [sSt, groupArmsT] using ha'.2)
      refine ⟨ih.1, fun i hi => ?_⟩
      rcases i with _ | i
      · exact ⟨j, hj, hx, atomsHold_of_holdsList (armT_atoms hW _ _ _ _ _ _ _ _ _ _) ha'.1⟩
      · have := ih.2 i (by omega)
        rwa [show p + 1 + i = p + (i + 1) by omega] at this

/-! ## The codeword's values -/

/-- The arm group `p`'s dispatch takes: its digit word's exponent. -/
noncomputable def sK (σ : Val) (dg p : Nat) : Nat := logG (σ (.n (dg + p))) 256

theorem sK_lt (σ : Val) (dg p : Nat) : sK σ dg p < 256 := logG_lt _ (by norm_num)

/-- **Chain `i`'s tip**: the slot of its last step. -/
def sTip (W : WotsT) (vb0 i : Nat) : V :=
  .n (slotsT W (4 * (i / 4)) (i / 4 == 0) (sSt W vb0 (i / 4)).2.2 (i % 4) 2)

/-- **Chain `i`'s start**: the value its walk hints, in the arm its group's dispatch takes. -/
noncomputable def sStart (W : WotsT) (σ : Val) (dg vb0 i : Nat) : V :=
  armStart W (slotsT W (4 * (i / 4)) (i / 4 == 0) (sSt W vb0 (i / 4)).2.2) (4 * (i / 4)) (i / 4 == 0)
    (sK σ dg (i / 4))
    (armBase W (slotsT W (4 * (i / 4)) (i / 4 == 0) (sSt W vb0 (i / 4)).2.2) (4 * (i / 4)) 4
      (i / 4 == 0) (sSt W vb0 (i / 4)).1 (sSt W vb0 (i / 4)).2.1
      (prodT W (4 * (i / 4)) (i / 4 == 0) 4 (sSt W vb0 (i / 4)).2.2)
      (encT W (4 * (i / 4)) (i / 4 == 0) 4 (sSt W vb0 (i / 4)).2.2) 0 (sK σ dg (i / 4))
      ((sSt W vb0 (i / 4)).2.2 + 6)) (i % 4)

theorem sDigitChecks_atoms (dg : Nat) : atomsOnly (sDigitChecks dg) = true :=
  atomsOnly_flatMap _ (fun _ => rfl) _

/-- **The arms the dispatches take**: group `p`'s arm `sK σ dg p` holds what `armT` establishes. -/
theorem sGroups_arm {W : WotsT} {f : Nat → Nat → E → E} (hs : StepSound rd σ W f) {dg vb0 : Nat}
    (hg : ∀ p < 16, SGroupOK rd σ W dg vb0 p) {p : Nat} (hp : p < 16) :
    ArmOK W f σ (slotsT W (4 * p) (p == 0) (sSt W vb0 p).2.2) (4 * p) 4 (p == 0) (sSt W vb0 p).1
      (sSt W vb0 p).2.1 (prodT W (4 * p) (p == 0) 4 (sSt W vb0 p).2.2) (encT W (4 * p) (p == 0) 4 (sSt W vb0 p).2.2)
      (sK σ dg p)
      (armStart W (slotsT W (4 * p) (p == 0) (sSt W vb0 p).2.2) (4 * p) (p == 0) (sK σ dg p)
        (armBase W (slotsT W (4 * p) (p == 0) (sSt W vb0 p).2.2) (4 * p) 4 (p == 0) (sSt W vb0 p).1
          (sSt W vb0 p).2.1 (prodT W (4 * p) (p == 0) 4 (sSt W vb0 p).2.2)
          (encT W (4 * p) (p == 0) 4 (sSt W vb0 p).2.2) 0 (sK σ dg p) ((sSt W vb0 p).2.2 + 6))) := by
  obtain ⟨k, hk, hx, ha⟩ := hg p hp
  have e : sK σ dg p = k := logG_eq hk (by norm_num) hx
  rw [e]
  exact armT_sound hs ha

/-- **The product and the encoding the dispatches fold**, from the arms they take. -/
theorem sGroups_vals {W : WotsT} {f : Nat → Nat → E → E} (hs : StepSound rd σ W f)
    (hpow : ∀ s < 13, σ (W.power s) = gen ^ s) {dg vb0 : Nat} (hg : ∀ p < 16, SGroupOK rd σ W dg vb0 p)
    (hE : ∀ first n k, W.enc first n k = k * 4 ^ first := by intros; rfl) :
    σ (sSt W vb0 16).1 = gen ^ (∑ i ∈ Finset.range 64, lxDigit (sK σ dg) i) ∧
      σ (sSt W vb0 16).2.1 = lit (∑ i ∈ Finset.range 64, lxDigit (sK σ dg) i * 4 ^ i) := by
  have hK : ∀ p, sK σ dg p < 256 := sK_lt σ dg
  have harm := fun p (hp : p < 16) => sGroups_arm hs hg hp
  refine ⟨?_, ?_⟩
  · have hpr : ∀ p < 16, σ (sSt W vb0 (p + 1)).1 =
        gen ^ (∑ q ∈ Finset.range (p + 1), digitSum (sK σ dg q) 4) := by
      intro p hp
      have hle : ∀ q, digitSum (sK σ dg q) 4 < 13 := fun q => by
        have := lx_digitSum_le (sK σ dg q) 4; omega
      induction p with
      | zero =>
          have := (harm 0 (by omega)).prod
          simp only [sSt, beq_self_eq_true, ↓reduceIte, one_mul] at this ⊢
          rw [this, hpow _ (hle 0)]
          simp
      | succ p ih =>
          have := (harm (p + 1) (by omega)).prod
          simp only [Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte] at this
          show σ (prodT W (4 * (p + 1)) (p + 1 == 0) 4 (sSt W vb0 (p + 1)).2.2) = _
          rw [this, hpow _ (hle _), Finset.sum_range_succ (n := p + 1), pow_add, ← ih (by omega)]
    rw [hpr 15 (by omega), lx_digitSum_total]
  · have hen : ∀ p < 16, σ (sSt W vb0 (p + 1)).2.1 =
        lit (∑ q ∈ Finset.range (p + 1), lxEncTerm (sK σ dg) q) := by
      intro p hp
      induction p with
      | zero =>
          have := (harm 0 (by omega)).enc
          rw [hE] at this
          simp only [sSt, beq_self_eq_true, ↓reduceIte, zero_add] at this ⊢
          rw [this]
          simp [lxEncTerm]
      | succ p ih =>
          have := (harm (p + 1) (by omega)).enc
          rw [hE] at this
          simp only [Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte] at this
          show σ (encT W (4 * (p + 1)) (p + 1 == 0) 4 (sSt W vb0 (p + 1)).2.2) = _
          rw [this, ih (by omega), ← lx_enc_step hK hp]
          rfl
    rw [hen 15 (by omega), lx_enc_total hK]

/-- **The codeword of `main_loop2`, sound.** With the digits `lxDigit (sK σ dg)` its dispatches
choose, each chain's tip is its chain from its start, the digits sum to the target in the exponent,
and the digest's first cell is their base-4 number. -/
theorem sCodewordT_sound {W : WotsT} (hW : StepAtoms W) {f : Nat → Nat → E → E}
    (hs : StepSound rd σ W f) (hpow : ∀ s < 13, σ (W.power s) = gen ^ s) {target : E} {d0 : V}
    {dg : Nat} {rest : List Stmt} {next : Prop}
    (h : Stmt.HoldsList C rd σ ((sCodewordT W target d0 dg).1 ++ rest) next kret)
    (hE : ∀ first n k, W.enc first n k = k * 4 ^ first := by intros; rfl) :
    Stmt.HoldsList C rd σ rest next kret ∧
      (∀ i < 64, σ (sTip W (dg + 75) i) = chainT f i (3 - lxDigit (sK σ dg) i) (lxDigit (sK σ dg) i)
          (σ (sStart W σ dg (dg + 75) i))) ∧
      gen ^ (∑ i ∈ Finset.range 64, lxDigit (sK σ dg) i) = target ∧
      σ d0 = lit (∑ i ∈ Finset.range 64, lxDigit (sK σ dg) i * 4 ^ i) := by
  have hgs := sGroupsT_eq W dg (dg + 75) 16 0
  simp only [Nat.zero_add] at hgs
  have hgs' : (sGroupsT W dg 16 0 (.n (val% «main_loop2» "xi")) (.n (val% «main_loop2» "xi")) (dg + 75)).2 = _ := hgs
  simp only [sCodewordT, List.append_assoc] at h
  rw [hgs'] at h
  have h0 := holdsList_split_atoms (xs := [hintW "lx_digits" (runV dg 16)] ++ sDigitChecks dg ++
    [cst (dg + 80) closeLane]) (by
      rw [atomsOnly_append, atomsOnly_append, sDigitChecks_atoms]; rfl) (by
      simpa only [List.append_assoc] using h)
  obtain ⟨h1, hg⟩ := sGroupsT_sound (rd := rd) (σ := σ) (C := C) (kret := kret) hW dg (dg + 75) 16 0
    h0.2
  have hg' : ∀ p < 16, SGroupOK rd σ W dg (dg + 75) p := fun p hp => by simpa using hg p hp
  have hc := h1
  simp only [List.cons_append, List.nil_append, Stmt.HoldsList] at hc
  have e1 : σ d0 = σ (sSt W (dg + 75) 16).2.1 := hc.1
  have e2 := hc.2.1
  have e3 := hc.2.2.1
  simp only [Atom.Holds] at e2 e3
  have hprod : σ (sSt W (dg + 75) 16).1 = target := by
    rw [← e2]; exact (Value.e_add_eq_zero_iff).mp e3
  obtain ⟨hp, he⟩ := sGroups_vals hs hpow hg' hE
  refine ⟨hc.2.2.2, fun i hi => ?_, by rw [← hprod, hp], by rw [e1, he]⟩
  have := (sGroups_arm hs hg' (show i / 4 < 16 by omega)).tip (i % 4) (Nat.mod_lt _ (by norm_num))
  rw [show 4 * (i / 4) + i % 4 = i by omega] at this
  exact this

end
end LeanVM.Guest.B1.Sig
