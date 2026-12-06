/-
  LeanVM.Guest.B1.Sig.XmssSegLeafC

  leanXMSS's check inline in `main_loop2`, after its message digest, up to its one-time leaf,
  completes: the step addresses, the codeword at the digest's digits and the leaf's `KECCAK`.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSegCodeC
import LeanVM.Guest.B1.Sig.XmssSegSound
import LeanVM.Guest.B1.Sig.XmssCore
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
import LeanVM.Guest.B1.Sig.XmssStep
import LeanVM.Guest.B1.Sig.XmssAddr
import LeanVM.Guest.B1.Sig.CompleteKit
import LeanVM.Guest.B1.Sig.CodewordComplete

/-!
# The check up to its leaf, complete

* `sCodewordT_numBelow`: the codeword's values are numbered below its end;
* `sCw_eq`: the codeword with the clamped step;
* `sLeaf_complete`: the step addresses, the codeword (its digits the base-4 digits of the
  digest, the chains' starts loaded), the leaf's address and its `KECCAK` complete.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

variable {C : CallRel} {rd : Reader}

attribute [local irreducible] kMsg sCodewordT lxWindowT

theorem sCodewordT_numBelow {W : WotsT} {B : Nat} (hW : StepShape W B) {target : E} {d0 : V} {dg : Nat}
    (hB : B ≤ dg) (hpw : ∀ j, NBv B (W.power j)) (hd0 : NBv dg d0) :
    NumBelow (sCodewordT W target d0 dg).2.1 (Stmt.valsList (sCodewordT W target d0 dg).1) := by
  rw [sCodewordT_fst, sCodewordT_snd]
  have h16 : dg + 75 ≤ (sSt W (dg + 75) 16).2.2 := sSt_mono W (dg + 75) 0 16
  obtain ⟨hpi, hei⟩ := sSt_in W (dg + 75) 16
  have hg : NumBelow ((sSt W (dg + 75) 16).2.2 + 6)
      (Stmt.valsList ((List.range 16).map fun q => sgMatch W dg (dg + 75) q)) :=
    sGroups_numBelow hW (dg := dg) (v0 := dg + 75) (by omega) (by omega) hpw 16 0 (by omega)
  simp only [valsList_append]
  refine NumBelow.append ?_ (NumBelow.append ((digitChecks_numBelow (dg := dg) 16).mono (by omega))
    (NumBelow.append ?_ (NumBelow.append (hg.mono (by omega)) ?_)))
  · rw [valsList_hint]
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_runV.mp hv
    exact ⟨_, by omega, rfl⟩
  · intro v hv
    simp only [cst, valsList_cons, valsList_nil, Stmt.vals, Atom.vals, List.append_nil,
      List.mem_singleton] at hv
    exact ⟨_, by omega, hv⟩
  · obtain ⟨j, hj, rfl⟩ := hd0
    obtain ⟨j1, hj1, e1⟩ := hpi
    obtain ⟨j2, hj2, e2⟩ := hei
    rw [e1, e2]
    intro v hv
    simp only [copyS, cst, valsList_cons, valsList_nil, Stmt.vals, Atom.vals, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, by omega, rfl⟩

theorem sCw_eq (b : Nat) :
    sCw b = sCodewordT (sWc b) xTarget (sD0 b) (sA b + 6) :=
  sCodewordT_c b _ _ _

/-- Group `p`'s digits of `N`: its four base-4 digits from `4p`. -/
def lxK (N p : Nat) : Nat := N / 4 ^ (4 * p) % 4 ^ 4

theorem lxK_lt (N p : Nat) : lxK N p < 256 := Nat.mod_lt _ (by norm_num)

theorem lxDigit_lxK (N i : Nat) : lxDigit (lxK N) i = N / 4 ^ i % 4 := by
  have ht : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold lxDigit lxK
  rw [mod_pow_div_mod _ _ _ ht, Nat.div_div_eq_div_mul, ← pow_add, show 4 * (i / 4) + i % 4 = i by omega]

theorem sTip_nb (b : Nat) {i : Nat} (hi : i < 64) :
    NBv ((sCw b).2.1 - 1) (sTip (sW b) (sA b + 6 + 75) i) := by
  rw [sTip_c b _ hi, sCw_eq, sCodewordT_snd]
  unfold sTip
  have h1 := (sgTip_lt (sWc b) (sA b + 6 + 75) (q := i / 4) (Nat.mod_lt i (by norm_num))).2
  have h2 := sSt_mono (sWc b) (sA b + 6 + 75) (i / 4 + 1) (16 - (i / 4 + 1))
  rw [show i / 4 + 1 + (16 - (i / 4 + 1)) = 16 by omega] at h2
  exact ⟨_, by omega, rfl⟩

theorem sCw_snd_ge (b : Nat) : sA b + 6 + 82 ≤ (sCw b).2.1 := by
  rw [sCw_eq, sCodewordT_snd]
  have := sSt_mono (sWc b) (sA b + 6 + 75) 0 16
  exact le_trans (by simp only [sSt]; omega) (Nat.add_le_add_right (Nat.add_le_add_right this 6) 1)

theorem sgPos_nb (b N : Nat) {i : Nat} (hi : i < 64) :
    NBv (sCw b).2.1 (sgPos (sWc b) (sA b + 6 + 75) (lxK N) (i / 4) (i % 4)) := by
  obtain ⟨j, e, -, hj⟩ := sgPos_lt (W := sWc b) (v0 := sA b + 6 + 75) (K := lxK N) (q := i / 4)
    (lxK_lt N _) (Nat.mod_lt i (by norm_num))
  have h2 := sSt_mono (sWc b) (sA b + 6 + 75) (i / 4 + 1) (16 - (i / 4 + 1))
  rw [show i / 4 + 1 + (16 - (i / 4 + 1)) = 16 by omega] at h2
  rw [sCw_eq, sCodewordT_snd]
  exact ⟨j, by omega, e⟩

theorem sHis_nb {b : Nat} (hA : (val% «main_loop2» "digest[0]") ≤ sA b) : NBv (sA b) (sHis 0) := ⟨(val% «main_loop2» "his[0]"), by omega, rfl⟩

theorem sD0_nb (b : Nat) : NBv (sA b) (sD0 b) := ⟨b + 15, by simp only [sA]; omega, rfl⟩

/-- **The check after its digest, up to its leaf, completes**: the step addresses, the codeword at
the base-4 digits `N` of the digest (which sum to `133`), the chains' starts `vals` loaded, and the
leaf's `KECCAK`. Afterwards (on any valuation agreeing below the leaf's end) the digit words are the
groups' digits and the starts read off are `vals`. -/
theorem sLeaf_complete {b : Nat} (hA : (val% «main_loop2» "digest[0]") ≤ sA b) (hm : MemOK rd 256) (σ : Val)
    (hpad : PadOK σ sLxPad) (hpow : ∀ s < 13, σ (sPower s) = gen ^ s) {N : Nat}
    (hN : σ (sD0 b) = lit (∑ i ∈ Finset.range 64, N / 4 ^ i % 4 * 4 ^ i))
    (hs : ∑ i ∈ Finset.range 64, N / 4 ^ i % 4 = 133) (vals : Nat → E) :
    Completes C rd (sA b) (sLeafK b).2.1
      (xStepAddrs (sHis 0) (sA b) ++ ((sCw b).1 ++ (sLeafAddr b ++ (sLeafK b).1))) σ
      (fun σ' => ∀ σ'', AgreeBelow (sLeafK b).2.1 σ' σ'' →
        (∀ q < 16, σ'' (.n (sA b + 6 + q)) = ofK (addressOfIndex (lxK N q))) ∧
        ∀ i < 64, σ'' (sStart (sW b) σ'' (sA b + 6) (sA b + 6 + 75) i) = vals i) := by
  set dg := sA b + 6 with hdg
  have hidx := sHis_nb hA
  have hd0 := sD0_nb b
  have b1 := sCw_snd_ge b
  have htips : (sCw b).2.2 = (List.range 64).map (sTip (sW b) (dg + 75)) :=
    sCodewordT_tips _ _ _ _
  have hcells : ∀ c ∈ (sLeafCells b).map KC.cell, ∃ v, c = KC.cell v ∧
      (v = sLxPP ∨ v = .n ((sCw b).2.1 + 1) ∨ ∃ i < 64, v = sTip (sW b) (dg + 75) i) := by
    intro c hc
    simp only [sLeafCells, List.map_cons, List.mem_cons, htips, List.map_map, List.mem_map,
      List.mem_range, Function.comp_apply] at hc
    rcases hc with rfl | rfl | ⟨i, hi, rfl⟩
    · exact ⟨_, rfl, Or.inl rfl⟩
    · exact ⟨_, rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, rfl, Or.inr (Or.inr ⟨i, hi, rfl⟩)⟩
  have hcellNB : ∀ c ∈ (sLeafCells b).map KC.cell, KCb ((sCw b).2.1 + 2) c := by
    intro c hc
    obtain ⟨v, rfl, hv'⟩ := hcells c hc
    rcases hv' with rfl | rfl | ⟨i, hi, rfl⟩
    · exact ⟨(val% «main_loop2» "pp"), by omega, rfl⟩
    · exact ⟨_, by omega, rfl⟩
    · exact (sTip_nb b hi).mono' (by omega)
  have b2 : (sCw b).2.1 + 2 ≤ (sLeafK b).2.1 :=
    kMsg_le (show sLxPad + 5 ≤ (sCw b).2.1 + 2 by simp [sLxPad]; omega) hcellNB
  -- the step addresses
  refine Completes.seq (xStepAddrs_seq hidx) (by omega) (fun σ1 he1 hh1 => ?_)
  have hag1 : AgreeBelow (sA b) σ σ1 := he1.agree
  have hg1 : SGood σ1 := by
    refine ⟨hpad.congr (by simp [sLxPad]; omega) hag1, fun s hs => ?_⟩
    rw [show sPower s = V.n ((val% «main_loop2» "powers[0]") + s) from rfl, hag1.apply ⟨(val% «main_loop2» "powers[0]") + s, by omega, rfl⟩]; exact hpow s hs
  -- the codeword
  have hsum : gen ^ (∑ i ∈ Finset.range 64, lxDigit (lxK N) i) = xTarget := by
    rw [Finset.sum_congr rfl fun i _ => lxDigit_lxK N i, hs, xTarget_eq]
  have hd0v : σ1 (sD0 b) = lit (∑ i ∈ Finset.range 64, lxDigit (lxK N) i * 4 ^ i) := by
    rw [Finset.sum_congr rfl fun i _ => by rw [lxDigit_lxK N i], hag1.apply hd0, hN]
  have hcw := sCodewordT_complete (C := C) (rd := rd) (sWc_shape hA) (sGood_stable hA) (sWc_atoms b)
    (fun σ hg => sWc_sound hg) (fun σ hg => sWc_pow hg) (target := xTarget) (d0 := sD0 b) (dg := dg)
    le_rfl (sWc_pw b hA) hm (lxK N) (fun p _ => lxK_lt N p) vals (hd0.mono' (by omega)) σ1 hg1
    hsum hd0v
  rw [← sCw_eq] at hcw
  have hcwNB : NumBelow (sCw b).2.1 (Stmt.valsList (sCw b).1) := by
    rw [sCw_eq]
    exact sCodewordT_numBelow (sWc_shape hA) le_rfl (sWc_pw b hA) (hd0.mono' (by omega))
  refine Completes.append (m := (sCw b).2.1) (by omega) (by omega) hcwNB hcw (fun σ2 he2 hp2 => ?_)
  obtain ⟨hg2, hdg2, hkp2⟩ := hp2
  -- the leaf's address
  have hseq : SeqOK (sCw b).2.1 (sLeafAddr b) ((sCw b).2.1 + 2) :=
    ⟨rfl, ⟨rfl, hidx.mono' (by omega), ⟨_, by omega, rfl⟩⟩, rfl⟩
  refine Completes.seq hseq (by omega) (fun σ3 he3 _ => ?_)
  have hag3 : AgreeBelow (sCw b).2.1 σ2 σ3 := he3.agree
  have hpad3 : PadOK σ3 sLxPad := hg2.1.congr (b := (sCw b).2.1) (by simp [sLxPad]; omega) hag3
  obtain ⟨hk1, hk2, -⟩ := kMsg_complete (C := C) (rd := rd) (tailRun := false) (len := 1056) σ3 hpad3
    (by simp [sLxPad]; omega) hcellNB (fun h => by simp at h)
  have hQ3 : (∀ q < 16, σ3 (.n (dg + q)) = ofK (addressOfIndex (lxK N q))) ∧
      ∀ i < 64, σ3 (sgPos (sWc b) (dg + 75) (lxK N) (i / 4) (i % 4)) = vals i := by
    refine ⟨fun q hq => by rw [hag3.apply ⟨dg + q, by omega, rfl⟩]; exact hdg2 q hq, fun i hi => ?_⟩
    rw [hag3.apply ((sgPos_nb b N hi).mono' le_rfl), ← sStart_eq_sgPos (sWc b) σ2
      (fun p _ => lxK_lt N p) hdg2 hi]
    exact hkp2 i hi
  refine (hk1.keep (Q := fun σ => PadOK σ sLxPad ∧ (∀ q < 16, σ (.n (dg + q)) = ofK (addressOfIndex (lxK N q))) ∧
      ∀ i < 64, σ (sgPos (sWc b) (dg + 75) (lxK N) (i / 4) (i % 4)) = vals i)
    (Q' := fun σ => PadOK σ sLxPad ∧ (∀ q < 16, σ (.n (dg + q)) = ofK (addressOfIndex (lxK N q))) ∧
      ∀ i < 64, σ (sgPos (sWc b) (dg + 75) (lxK N) (i / 4) (i % 4)) = vals i) ⟨hpad3, hQ3⟩
    (fun σ' he' ⟨hp, hq⟩ => ⟨hp.congr (b := (sCw b).2.1 + 2) (by simp [sLxPad]; omega) he'.agree, fun q hq' => by rw [he'.apply (Or.inl (by omega))]; exact hq.1 q hq',
      fun i hi => by
        obtain ⟨j, hj, e⟩ := sgPos_nb b N hi
        rw [e, he'.apply (Or.inl (by omega)), ← e]; exact hq.2 i hi⟩)).mono le_rfl le_rfl
    (fun σ4 ⟨_, _, hq4⟩ σ'' hag => ⟨fun q hq => ?_, fun i hi => ?_⟩)
  · rw [hag.apply ⟨dg + q, by omega, rfl⟩]; exact hq4.1 q hq
  · have hx'' : ∀ q < 16, σ'' (.n (dg + q)) = ofK (addressOfIndex (lxK N q)) := fun q hq => by
      rw [hag.apply ⟨dg + q, by omega, rfl⟩]; exact hq4.1 q hq
    rw [sStart_c b σ'' _ _ hi, sStart_eq_sgPos (sWc b) σ'' (fun p _ => lxK_lt N p) hx'' hi]
    obtain ⟨j, hj, e⟩ := sgPos_nb b N hi
    rw [e, hag.apply ⟨j, by omega, rfl⟩, ← e]
    exact hq4.2 i hi

end
end LeanVM.Guest.B1.Sig
