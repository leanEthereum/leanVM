/-
  Rv64mcFaithful.ProofF.Layout.SpecExtend.SrcTerm

  **The source term a form's clone reads** (term `j` of source form `k`, at `fp + 40 j`): its monomial's length,
  pointer and words, and its coefficient's limbs, as the inner loop reads them at `M` (kept from the form's start
  `Mk`, the source's blocks being in use there), and where its terms' buffer lies.

  ## Main results

  * `src_term`
-/

import Rv64mcFaithful.ProofF.Layout.SpecExtend.Head

namespace Rv64mc.ProofF.Layout.SpecExtend

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend (Link tmpl)

/-- **Source term `j`** of source form `k` (its terms at `fp`), as read at `M`. -/
theorem src_term {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM needR : Nat} {top ret : Word}
    {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ res : Nat} {fs src : List Form}
    {ebsL : List (List Hole)} {sbs : List Hole}
    (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) {k Cp : Nat} {Pd : Word}
    {bufB : List Hole} {C : List (List Hole)} {g : LHeap} {lv : List Hole} {Mk : MachineState}
    (hO : OuMem env top ret m0 R0 live own τ res fs src ebsL sbs k Cp Pd bufB C g lv Mk) {f : Form}
    (hf : src[k]? = some f) {fp : Word} (hfp : Mk.getMem (R0 .x11 + BitVec.ofNat 64 (24 * k) + 8#64) = fp)
    {j : Nat} (hj : j < f.terms.length) {M : MachineState} (hfr : FrameW (Wf env top lv) Mk M) :
    fp.toNat % 8 = 0 ∧ env.alloc.bottom ≤ fp.toNat ∧ fp.toNat + 40 * f.terms.length ≤ env.alloc.top ∧
      M.getMem (fp + BitVec.ofNat 64 (40 * j) + 16#64) = BitVec.ofNat 64 f.terms[j].1.length ∧
      f.terms[j].1.length < 2 ^ 64 ∧
      Model.limbs f.terms[j].2 = (M.getMem (fp + BitVec.ofNat 64 (40 * j) + 24#64),
        M.getMem (fp + BitVec.ofNat 64 (40 * j) + 32#64)) ∧
      (0 < f.terms[j].1.length → (M.getMem (fp + BitVec.ofNat 64 (40 * j) + 8#64)).toNat % 8 = 0 ∧
        ∃ c ∈ lv, c.addr ≤ (M.getMem (fp + BitVec.ofNat 64 (40 * j) + 8#64)).toNat ∧
          (M.getMem (fp + BitVec.ofNat 64 (40 * j) + 8#64)).toNat + 8 * f.terms[j].1.length ≤ c.stop) ∧
      ∀ i (h : i < f.terms[j].1.length), f.terms[j].1[i] < 2 ^ 64 ∧
        M.getMem (M.getMem (fp + BitVec.ofNat 64 (40 * j) + 8#64) + BitVec.ofNat 64 (8 * i)) =
          BitVec.ofNat 64 f.terms[j].1[i] := by
  obtain ⟨hk, hfk⟩ := List.getElem?_eq_some_iff.1 hf
  subst hfk
  have hO' := hO
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsl, hA, hperm, -⟩ := hO'
  obtain ⟨cf, bf, ebf, -, -, -, -, -, -, hlecf, hcflt, hfpn, hbf, harrf, hbfs⟩ := src_form F hsl hk
  rw [hfp] at hfpn hbf harrf
  have hstk := F.stk
  have hsl' : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hnd := F.nodup
  have hlvS : ∀ b ∈ sbs, b ∈ lv := fun b hb =>
    hperm.mem_iff.2 (List.mem_append_right _ ((hnd.mem_sdiff_iff).2 ⟨(F.hsbs b hb).1, (F.hsbs b hb).2.1⟩))
  have hkeep := wf_keep_blocks hsl' hfr hA (Bs := lv) fun b hb => hb
  have hcan := hA.1.2.2.1
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  have hlay := env.layout
  have htl := env.staticLo.isLt
  -- the terms' buffer: one block of `sbs`
  obtain ⟨b0, rfl, hb0a, hb0s⟩ : ∃ b0, bf = [b0] ∧ b0.addr = fp.toNat ∧ b0.size = alignSize (40 * cf) := by
    rcases hbf with ⟨h0, -⟩ | ⟨-, b, h1, h2, h3⟩
    · omega
    · exact ⟨b, h1, h2, h3⟩
  have hb0 : b0 ∈ lv := hlvS b0 (hbfs b0 (by simp))
  obtain ⟨-, hb08, -, hb0b, hb0t⟩ := hcan.block b0 hb0
  have hal0 := le_alignSize' (40 * cf)
  have hfp8 : fp.toNat % 8 = 0 := by rw [← hb0a]; exact Nat.mod_eq_zero_of_dvd hb08
  have hlc : 40 * (src[k]).terms.length ≤ 40 * cf := Nat.mul_le_mul_left 40 hlecf
  have hj40 : 40 * j + 40 ≤ 40 * (src[k]).terms.length := by omega
  -- a word of the term's header is kept
  have hkh : ∀ o, o + 8 ≤ 40 → M.getMem (fp + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 o) =
      Mk.getMem (fp + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 o) := fun o ho => by
    have e : (fp + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 o).toNat = fp.toNat + 40 * j + o := by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    exact hkeep _ ⟨b0, hb0, by rw [e, hb0a]; omega, by simp only [Hole.stop]; rw [e, hb0a, hb0s]; omega⟩
  -- the term
  have hT := harrf.2 j hj (by rw [harrf.1]; exact hj)
  obtain ⟨hU, hE⟩ := hT
  unfold UsizeVecAtH PVecAtH at hU
  obtain ⟨cm, bm, ebm, hcm, hlm, hlem, hcmlt, hpmn, hbm, harrm, hbmE⟩ := VecAtH.arr hU
  simp only [Rv64mc.ProofF.Shared.usizeBytes, GenF.Layouts.RawVecInner.ptr, GenF.Layouts.VecUsizeE.f0,
    GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
    BitVec.add_zero] at hcm hlm hpmn hbm harrm
  simp only [EAtH, GenF.Layouts.VecUsizeE.f1, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero, addN] at hE
  have hp8 := hkh 8 (by omega)
  rw [← hp8] at hpmn hbm harrm
  have hmb : ∀ b ∈ bm, b ∈ lv := fun b hb => hlvS b (hbfs b (List.mem_append_right _ (List.mem_flatten.2
    ⟨_, List.getElem_mem _, by rw [hbmE]; exact List.mem_append_left _ hb⟩)))
  refine ⟨hfp8, by rw [← hb0a, ← e1]; exact hb0b, by rw [← e2, ← hb0a]; simp only [Hole.stop] at hb0t; omega,
    by rw [hkh 16 (by omega)]; exact hlm, by omega, ?_, fun hpos => ?_, fun i hi => ?_⟩
  · rw [hkh 24 (by omega), hkh 32 (by omega), addN, addN]
    rw [show 40 * j + 24 + 8 = 40 * j + 32 by omega] at hE
    exact Prod.ext hE.1.symm hE.2.symm
  · obtain ⟨b, rfl, hba, hbs⟩ : ∃ b, bm = [b] ∧
        b.addr = (M.getMem (fp + BitVec.ofNat 64 (40 * j) + 8#64)).toNat ∧
        b.size = alignSize (8 * cm) := by
      rcases hbm with ⟨h0, -⟩ | ⟨-, b, h1, h2, h3⟩
      · omega
      · exact ⟨b, h1, h2, h3⟩
    have hbl := hmb b (by simp)
    obtain ⟨-, hb8, -, -, -⟩ := hcan.block b hbl
    have := le_alignSize' (8 * cm)
    refine ⟨by rw [← hba]; exact Nat.mod_eq_zero_of_dvd hb8, b, hbl, by rw [hba], ?_⟩
    simp only [Hole.stop]; rw [hba, hbs]; omega
  · obtain ⟨⟨hlt, hw⟩, -⟩ := harrm.2 i hi (by rw [harrm.1]; exact hi)
    refine ⟨hlt, ?_⟩
    rw [hkeep _ ?_]
    · exact hw
    rcases hbm with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · omega
    · have := le_alignSize' (8 * cm)
      have e : (M.getMem (fp + BitVec.ofNat 64 (40 * j) + 8#64) + BitVec.ofNat 64 (8 * i)).toNat =
          (M.getMem (fp + BitVec.ofNat 64 (40 * j) + 8#64)).toNat + 8 * i := toNat_add_ofNat (by omega)
      exact ⟨b, hmb b (by simp), by rw [e, hba]; omega, by simp only [Hole.stop]; rw [e, hba, hbs]; omega⟩

end Rv64mc.ProofF.Layout.SpecExtend

/--
info: 'Rv64mc.ProofF.Layout.SpecExtend.src_term' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.SpecExtend.src_term
