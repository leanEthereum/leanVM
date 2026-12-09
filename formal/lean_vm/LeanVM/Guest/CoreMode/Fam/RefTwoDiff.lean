/-
  LeanVM.Guest.CoreMode.Fam.RefTwoDiff

  Where the reference and its shadow differ: at a token value's or a temporary's cell of the instance whose
  frame holds it, or in no frame (`diff_two`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefTwoImg
import LeanVM.Guest.Memory.GuestExtra
import LeanVM.Guest.Memory.GuestFresh
import LeanVM.Guest.B2C.KFacts
import LeanVM.Parameters.Generator
import LeanVM.Semantics.Lemmas
import LeanVM.Guest.Memory.DischargeX

/-!
# Where the two images differ

Each image holds at a written word the resolution's word (`twoRef_writes`), the two resolutions following one chain
of temporaries. Where they differ, the word is a temporary's cell, or the chain stops there and the fixed or
extension words there differ (`word_diff`): a frame cell of a token value (`C_tv`), or a `HeapBuf` word, the only
other places a word can differ, every other word (headers, frame runs, hint-only cells) being one on both
(`twoW_functional`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

section

open LeanVM.Guest.B2C

variable {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} {r0 : Ref}

variable (hTT : TokTyped coreProgram tk tr) (hU : KeccakUsesTyped coreProgram tk) (hA : ArmsTok tk)
  (hEx : ∀ f, ∀ p ∈ refExtra f, ¬ DV tk f ⟨[], 0, p.1⟩) (hr0 : RefOut r0) (hok : r0.T.TokHeapOk coreProgram tk)
  (h01 : (r0.T.retokOut coreProgram tk).H (addressOfIndex 0) = none ∧
    (r0.T.retokOut coreProgram tk).H (addressOfIndex 1) = none)

theorem fsz_retemp {ν : ℕ → FnId → Val → V → E} {pos : ℕ × ℕ} :
    ∀ t : Tree, (t.retemp coreProgram fs ν pos).fsz fs = t.fsz fs
  | .node .. => by rw [retemp_node]; rfl
  | .phantom .. => by rw [retemp_phantom]

include hTT hr0 hok h01 in
/-- A source's header words are the resolution's words. -/
theorem twoW_hdr (W : ℕ → E) {i : ℕ} (hi : i < 2) :
    twoW tk r0 W (addressOfIndex i) (if i = 0 then r0.hdr.1 else r0.hdr.2) := by
  obtain ⟨hd, -⟩ := refSrc_discharge (twoSrc_ok hTT hr0 hok h01 W)
  obtain ⟨I0, hI0, -, hfp, hh⟩ := root_inst (P := coreProgram) (fs := fs) (H := H) (hdr := r0.hdr)
    (T := twoSrc tk r0 W)
  refine Or.inl (Or.inl ⟨I0, hI0, (i, if i = 0 then r0.hdr.1 else r0.hdr.2), ?_, by rw [hfp, Nat.zero_add], rfl,
    ?_⟩)
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [Inst.cells, hh, ↓reduceIte]; exact List.mem_cons_self
    · simp only [Inst.cells, hh]; exact List.mem_cons_of_mem _ List.mem_cons_self
  · rintro ⟨f, σ, b, k, -, v, hv, he⟩
    have := (hd.cert_lt f v hv).1
    simp only at he
    omega

include hTT hU hr0 hok h01 in
/-- **A frame run's cell holds its value's word on both**: the resolution's word of either source. -/
theorem twoW_run (Wa Wb : ℕ → E) {K : Inst} (hK : K ∈ honestInsts coreProgram fs H r0.hdr (twoSrc tk r0 Wa))
    {g : FnId} {σK : Val} {bK : List ℕ} {kK : List Tree} (hKt : K.t = .node g σK bK kK) {pK r : V} {rs : List V}
    (he : Ev.atom (.frameAddr pK (r :: rs)) ∈ K.t.events coreProgram) {k : ℕ} (hk : k < (r :: rs).length) :
    twoW tk r0 Wa (addressOfIndex (K.fp + (cert g r + k))) (σK (r :: rs)[k]) ∧
      twoW tk r0 Wb (addressOfIndex (K.fp + (cert g r + k))) (σK (r :: rs)[k]) := by
  obtain ⟨hda, -⟩ := refSrc_discharge (twoSrc_ok hTT hr0 hok h01 Wa)
  obtain ⟨hdb, -⟩ := refSrc_discharge (twoSrc_ok hTT hr0 hok h01 Wb)
  have hrun := hda.run K hK g σK bK kK hKt pK r rs he k hk
  refine ⟨Or.inl (Or.inl ⟨K, hK, (cert g r + k, σK (r :: rs)[k]),
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrun.1), rfl, rfl, ?_⟩), ?_⟩
  · rintro ⟨f', σ', b', k', hKt', v, hv, hc⟩
    rw [hKt] at hKt'
    cases hKt'
    exact hrun.2 v hv hc
  obtain ⟨K2, hK2, hT⟩ := honestInsts_twin hTT (twoSrc_twin hTT hU hr0 hok Wa Wb) K hK
  obtain ⟨σK2, kK2, hK2t, hs⟩ := twin_inst_node hT hKt
  have he2 : Ev.atom (.frameAddr pK (r :: rs)) ∈ K2.t.events coreProgram := by
    rw [hK2t, events_tv hTT hs (bufs := bK) (ks := kK), ← hKt]; exact he
  have hrun2 := hdb.run K2 hK2 g σK2 bK kK2 hK2t pK r rs he2 k hk
  have hev : Ev.atom (.frameAddr pK (r :: rs)) ∈ (Memory.Tree.node g σK [] []).events coreProgram := by
    rw [show (Memory.Tree.node g σK [] []).events coreProgram = K.t.events coreProgram by rw [hKt]; rfl]
    exact he
  obtain ⟨D, hty⟩ := events_typed (tr := tr) (f := g) (σ := σK) (bufs := []) (kids := []) hTT _ hev
  have hv : (r :: rs)[k] ∈ atomUses (.frameAddr pK (r :: rs)) := by
    simp only [atomUses]; exact List.mem_cons_of_mem _ (List.getElem_mem _)
  have heq : σK2 (r :: rs)[k] = σK (r :: rs)[k] :=
    uses_agree hs hev _ (by simpa [Ev.uses] using hv) (hty _ (List.mem_append_left _ hv))
  rw [← heq]
  refine Or.inl (Or.inl ⟨K2, hK2, (cert g r + k, σK2 (r :: rs)[k]),
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrun2.1), by rw [hT.2.1], rfl, ?_⟩)
  rintro ⟨f', σ', b', k', hKt', v, hv, hc⟩
  rw [hK2t] at hKt'
  cases hKt'
  exact hrun2.2 v hv hc

/-- The kinded cell of a source instance, or no frame. -/
def DiffAt (tk : FnId → V → Bool) (Is : List Inst) (c : ℕ) : Prop :=
  (∃ I ∈ Is, I.Frame fs c ∧ ∃ v, DV tk I.t.name v ∧ c = I.fp + cert I.t.name v) ∨ ∀ I ∈ Is, ¬ I.Frame fs c

include hTT hU hEx hr0 hok h01 in
/-- **Where the resolutions' words differ at a word that ends its chain**: a kinded cell, or no frame. -/
theorem word_diff (hA : ArmsTok tk) (Wa Wb : ℕ → E) {c : ℕ} (hc : c < r0.T.total fs) {w1 w2 : E}
    (h1 : twoW tk r0 Wa (addressOfIndex c) w1) (h2 : twoW tk r0 Wb (addressOfIndex c) w2) (hne : w1 ≠ w2) :
    DiffAt tk (honestInsts coreProgram fs H r0.hdr (twoSrc tk r0 Wa)) c := by
  have hfun : ∀ w, twoW tk r0 Wb (addressOfIndex c) w → w = w2 := fun w h =>
    twoW_functional hTT hr0 hok h01 Wb _ _ _ h h2
  obtain ⟨hda, hha⟩ := refSrc_discharge (twoSrc_ok hTT hr0 hok h01 Wa)
  have hsz := hda.size
  have htot := twoSrc_total (tk := tk) (r0 := r0) Wa
  have hinj : ∀ {x : ℕ}, x < r0.T.total fs → addressOfIndex c = addressOfIndex x → c = x := fun hx he =>
    gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega) he
  have hT := twoSrc_twin hTT hU hr0 hok Wa Wb
  -- a run cell or a header word holds one word on both
  have hrunC : ∀ {K : Inst}, K ∈ honestInsts coreProgram fs H r0.hdr (twoSrc tk r0 Wa) →
      ∀ {g σK bK kK}, K.t = .node g σK bK kK → ∀ {pK r rs}, Ev.atom (.frameAddr pK (r :: rs)) ∈ K.t.events coreProgram →
      ∀ {k : ℕ} (hk : k < (r :: rs).length), addressOfIndex c = addressOfIndex (K.fp + (cert g r + k)) → False := by
    intro K hK g σK bK kK hKt pK r rs he k hk hx
    obtain ⟨ha, hb⟩ := twoW_run hTT hU hr0 hok h01 Wa Wb hK hKt he hk
    rw [← hx] at ha hb
    exact hne ((twoW_functional hTT hr0 hok h01 Wa _ _ _ h1 ha).trans (hfun _ hb))
  have hhdrC : ∀ {i : ℕ}, i < 2 → addressOfIndex c = addressOfIndex i → False := by
    intro i hi hx
    have ha := twoW_hdr hTT hr0 hok h01 Wa hi
    have hb := twoW_hdr hTT hr0 hok h01 Wb hi
    rw [← hx] at ha hb
    exact hne ((twoW_functional hTT hr0 hok h01 Wa _ _ _ h1 ha).trans (hfun _ hb))
  have hbufC : ∀ {K : Inst}, K ∈ honestInsts coreProgram fs H r0.hdr (twoSrc tk r0 Wa) → ∀ {i : ℕ}, K.Buf i →
      addressOfIndex c = addressOfIndex i → DiffAt tk (honestInsts coreProgram fs H r0.hdr (twoSrc tk r0 Wa)) c := by
    intro K hK i hb hx
    have hiw := honest_owns hK (Or.inr hb)
    obtain rfl := hinj (by omega) hx
    refine Or.inr fun I hI hF => ?_
    by_cases hIK : I = K
    · subst hIK
      exact (insts_placed (twoSrc tk r0 Wa) _ r0.hdr (Nat.zero_add _).le I hI).frame_buf hF hb
    · exact (insts_pairwise (twoSrc tk r0 Wa) _ r0.hdr (Nat.zero_add _).le).forall hI hK hIK c (Or.inl hF)
        (Or.inr hb)
  rcases h1 with (⟨I1, hI1, q, hq, hx, rfl, hto⟩ | ⟨I1, hI1, ⟨f, σ1, b, ks, ht⟩, a, ha, hta, hqa⟩) | hy
  · -- a frame cell
    obtain ⟨I2, hI2, hT2⟩ := honestInsts_twin hTT hT I1 hI1
    have hlt := (cellsOk_C (honestInsts coreProgram fs H r0.hdr (twoSrc tk r0 Wa))).cell_lt hI1 hq
    have hw := honest_within hI1 (by omega)
    obtain rfl := hinj (by omega) hx
    have hsame : ∀ q' ∈ I2.cells C, q'.1 = q.1 → q'.2 = q.2 → False := fun q' hq' h1 h2 =>
      hne (by
        rw [← h2]
        exact hfun q'.2 (Or.inl (Or.inl ⟨I2, hI2, q', hq', by rw [hT2.2.1, h1], rfl,
          by rw [h1, tmpOff_twin hT2]; exact hto⟩)))
    simp only [Inst.cells, List.mem_cons] at hq
    rcases hq with rfl | rfl | hq
    · exact (hsame _ List.mem_cons_self rfl (by rw [hT2.2.2.2.1])).elim
    · exact (hsame _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl (by rw [hT2.2.2.2.1])).elim
    · have hF : I1.Frame fs (I1.fp + q.1) := ⟨by omega, by omega⟩
      obtain ⟨f, σ1, σ2, ⟨bb, kk, hIt, -, hF2⟩ | ⟨hIt, -, hF2⟩⟩ := C_tv hTT hA hT2
      · obtain ⟨q', hq', he, hr⟩ := forall₂_mem hF2 q hq
        rcases hr with hr | ⟨v, hcv, -, -, ⟨htk, -⟩ | ⟨hvt, -⟩⟩
        · exact (hsame q' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq')) he hr).elim
        · exact Or.inl ⟨I1, hI1, hF, v, by rw [hIt]; exact Or.inl htk, by rw [hIt]; simp only [Tree.name]; rw [hcv]⟩
        · exact (hto ⟨f, σ1, bb, kk, hIt, v, hvt, hcv⟩).elim
      · obtain ⟨q', hq', he, hr⟩ := forall₂_mem hF2 q hq
        rcases hr with hr | ⟨v, hcv, -, -, ⟨htk, -⟩ | ⟨-, hf⟩⟩
        · exact (hsame q' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq')) he hr).elim
        · exact Or.inl ⟨I1, hI1, hF, v, by rw [hIt]; exact Or.inl htk, by rw [hIt]; simp only [Tree.name]; rw [hcv]⟩
        · exact hf.elim
  · -- an equation
    rw [ht] at hqa
    rcases hda.classify hI1 ht ha hta hqa with ⟨K, hK, i, hb, hqi⟩ | ⟨i, hR, hqi⟩ |
        ⟨K, hK, g, σK, bK, kK, hKt, pK, r, rs, hfa, k, hk, hqi, -⟩
    · exact hbufC hK hb hqi
    · exact (hhdrC hR hqi).elim
    · exact (hrunC hK hKt hfa hk hqi).elim
  · rcases List.mem_append.mp hy with hy | hy
    · -- a heap hint word
      obtain ⟨a, ha, he⟩ := List.mem_map.mp hy
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      obtain ⟨I, hI, haI⟩ := List.mem_flatMap.mp ha
      obtain ⟨i, hi, hd | hR⟩ := hints_insts _ _ _ r0.hdr hha I hI _ haI
      · rcases hda.data_cases hd with ⟨K, hK, hb⟩ | ⟨K, hK, g, σK, bK, kK, hKt, pK, r, rs, hfa, k, hk, rfl, -, -⟩
        · exact hbufC hK hb hi
        · exact (hrunC hK hKt hfa hk hi).elim
      · exact (hhdrC hR hi).elim
    · -- a hint-only cell
      exact (hne (hfun _ (Or.inr (List.mem_append_right _
        (extraWrites_twin hTT hEx hT hy))))).elim

include hTT hU hEx hr0 hok h01 in
/-- **Where the reference and its shadow differ**: a kinded cell of the instance whose frame holds it, or no
frame. -/
theorem diff_two (hA : ArmsTok tk) (W1 W2 : ℕ → E) (c : ℕ)
    (hne : (twoRef tk r0 W2).img.read (g ^ c) ≠ (twoRef tk r0 W1).img.read (g ^ c)) :
    DiffAt tk (honestInsts coreProgram fs H r0.hdr (twoRef tk r0 W1).T) c := by
  set T1 := (twoRef tk r0 W1).T with hT1
  set t1 := twoSrc tk r0 W1 with ht1
  have hT1e : T1 = t1.retemp coreProgram fs (tempNu coreProgram fs cert H C r0.hdr t1
      fun x w => (x, w) ∈ refX r0.hdr t1 (twoMem tk r0 W1)) (0, t1.block fs coreProgram.loop) := rfl
  have htotW : ∀ W, (twoRef tk r0 W).T.total fs = r0.T.total fs := fun W => by
    show ((twoSrc tk r0 W).retemp coreProgram fs _ _).total fs = _
    rw [total_retemp, twoSrc_total]
  have hsz := hr0.tsize
  have hinst : ∀ J ∈ honestInsts coreProgram fs H r0.hdr T1, ∃ I ∈ honestInsts coreProgram fs H r0.hdr t1,
      I.fp = J.fp ∧ I.t.fsz fs = J.t.fsz fs := fun J hJ => by
    rw [hT1e, honestInsts_retemp] at hJ
    obtain ⟨I, hI, hfp, -, hte⟩ := insts_retemp (H := H) t1 _ r0.hdr r0.hdr J hJ
    exact ⟨I, hI, hfp, by rw [hte, fsz_retemp]⟩
  have hconv : DiffAt tk (honestInsts coreProgram fs H r0.hdr t1) c →
      DiffAt tk (honestInsts coreProgram fs H r0.hdr T1) c := by
    rintro (⟨I, hI, hF, v, hv, he⟩ | hno)
    · obtain ⟨J, hJ, hfp, -, hte⟩ := insts_retemp_fwd (H := H) (H' := H) t1 (0, t1.block fs coreProgram.loop)
        r0.hdr r0.hdr I hI
      refine Or.inl ⟨J, by rw [hT1e, honestInsts_retemp]; exact hJ, ?_, v, ?_, ?_⟩
      · rw [Inst.Frame, hfp, hte, fsz_retemp]; exact hF
      · rw [hte, name_retemp]; exact hv
      · rw [hte, name_retemp, hfp]; exact he
    · exact Or.inr fun J hJ hF => by
        obtain ⟨I, hI, hfp, hsz'⟩ := hinst J hJ
        exact hno I hI ⟨by rw [hfp]; exact hF.1, by rw [hfp, hsz']; exact hF.2⟩
  by_cases hc : c < r0.T.total fs
  swap
  · refine Or.inr fun J hJ hF => hc ?_
    have h2 := (cellsOk_C (honestInsts coreProgram fs H r0.hdr T1)).two_le J hJ
    have := honest_within hJ (by omega)
    rw [htotW] at this
    exact lt_of_lt_of_le hF.2 this
  apply hconv
  -- the images at `g^c`
  have hc1 : ∀ W, Consistent (honestWrites coreProgram fs H C r0.hdr (twoRef tk r0 W).T ++ (twoRef tk r0 W).X) :=
    fun W => by
      obtain ⟨rd, -, hX⟩ := (twoRef_ok hTT hr0 hok h01 W).ok.honest
      exact hX.consistent
  have h64 : ∀ W, logMem ((twoRef tk r0 W).T.total fs) < 64 := fun W => by
    rw [htotW]; have := logMem_le_maxLogMem hsz; unfold maxLogMem at this; omega
  have hcin : ∀ W, c < 2 ^ logMem ((twoRef tk r0 W).T.total fs) := fun W => by
    rw [htotW]; exact lt_of_lt_of_le hc (le_two_pow_logMem _)
  have hcorr : ∀ Wa Wb, ∀ q1 ∈ honestWrites coreProgram fs H C r0.hdr (twoRef tk r0 Wa).T ++ (twoRef tk r0 Wa).X,
      ∃ q2 ∈ honestWrites coreProgram fs H C r0.hdr (twoRef tk r0 Wb).T ++ (twoRef tk r0 Wb).X, q2.1 = q1.1 := by
    intro Wa Wb q1 hq1
    rcases List.mem_append.mp hq1 with hq | hq
    · obtain ⟨q2, hq2, he⟩ := writes_addr hTT hA (twoRef_twin hTT hU hr0 hok Wa Wb) q1 hq
      exact ⟨q2, List.mem_append_left _ hq2, he⟩
    · obtain ⟨q2, hq2, he⟩ := twoX_addr hTT hU hEx hr0 hok Wa Wb q1 hq
      exact ⟨q2, List.mem_append_right _ hq2, he⟩
  have hread : ∀ W, ∀ q ∈ honestWrites coreProgram fs H C r0.hdr (twoRef tk r0 W).T ++ (twoRef tk r0 W).X,
      q.1 = g ^ c → (twoRef tk r0 W).img.read (g ^ c) = some (twoF tk r0 W (g ^ c)) := fun W q hq he => by
    rw [← he, twoRef_writes hTT hr0 hok h01 W q hq]
    exact image_read (h64 W) (hc1 W) hq ⟨⟨c, hcin W⟩, he⟩
  have hF : twoF tk r0 W1 (g ^ c) ≠ twoF tk r0 W2 (g ^ c) := by
    by_cases hw : ∃ q ∈ honestWrites coreProgram fs H C r0.hdr T1 ++ (twoRef tk r0 W1).X, q.1 = g ^ c
    · obtain ⟨q1, hq1, he1⟩ := hw
      obtain ⟨q2, hq2, he2⟩ := hcorr W1 W2 q1 hq1
      intro heq
      apply hne
      rw [hread W1 q1 hq1 he1, hread W2 q2 hq2 (he2.trans he1), heq]
    · exfalso
      apply hne
      have hw2 : ¬ ∃ q ∈ honestWrites coreProgram fs H C r0.hdr (twoRef tk r0 W2).T ++ (twoRef tk r0 W2).X,
          q.1 = g ^ c := fun ⟨q, hq, he⟩ => by
        obtain ⟨q1, hq1, he1⟩ := hcorr W2 W1 q hq
        exact hw ⟨q1, hq1, he1.trans he⟩
      show (honestX coreProgram fs H C r0.hdr (twoRef tk r0 W2).T (twoRef tk r0 W2).X).read (g ^ c) =
        (honestX coreProgram fs H C r0.hdr T1 (twoRef tk r0 W1).X).read (g ^ c)
      unfold honestX
      rw [show (g ^ c : K) = addressOfIndex (⟨c, hcin W2⟩ : Fin _) from rfl, MemoryImage.read_gpow (h64 W2),
        image_apply_none fun q hq he => hw2 ⟨q, hq, he⟩,
        show (addressOfIndex (⟨c, hcin W2⟩ : Fin _) : K) = addressOfIndex (⟨c, hcin W1⟩ : Fin _) from rfl,
        MemoryImage.read_gpow (h64 W1), image_apply_none fun q hq he => hw ⟨q, hq, he⟩]
  -- the chain from `g^c`
  by_cases ht : ∃ τ, TempsOn coreProgram fs H r0.hdr t1 τ ∧ tempCell cert τ = g ^ c
  · obtain ⟨⟨I, v, A⟩, ⟨hI, f, σ, b, ks, hIt, hr⟩, hcell⟩ := ht
    obtain ⟨hd1, -⟩ := refSrc_discharge (twoSrc_ok hTT hr0 hok h01 W1)
    have hvt := temps_of_rcRead hr
    have hcl := (hd1.cert_lt f v hvt)
    have hw := honest_within_node hI hIt (by rw [hIt]; simp only [Tree.fsz]; omega)
    rw [hIt] at hw
    simp only [Tree.name] at hw
    have htt : t1.total fs = r0.T.total fs := twoSrc_total W1
    simp only [tempCell] at hcell
    rw [hIt] at hcell
    simp only [Tree.name] at hcell
    have he : c = I.fp + cert f v :=
      gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega) hcell.symm
    refine Or.inl ⟨I, hI, ⟨by omega, by rw [hIt]; simp only [Tree.fsz]; omega⟩, v, ?_, ?_⟩
    · rw [hIt]; exact Or.inr hvt
    · rw [hIt]; exact he
  · have hn1 : nextR (TempsOn coreProgram fs H r0.hdr t1) (tempCell cert) (fun τ => τ.2.2) (g ^ c) = none := by
      unfold nextR; rw [dite_eq_right ht]
    have hn2 := (twoNext hTT hU hr0 hok h01 W1 W2 (g ^ c)).symm.trans hn1
    have e1 : twoF tk r0 W1 (g ^ c) = baseR (twoW tk r0 W1) (g ^ c) := resolveF_none hn1
    have e2 : twoF tk r0 W2 (g ^ c) = baseR (twoW tk r0 W2) (g ^ c) := resolveF_none hn2
    rw [e1, e2] at hF
    by_cases hx : ∃ w, twoW tk r0 W1 (g ^ c) w
    · obtain ⟨w2, hw2, -⟩ := twoW_rel hTT hU hEx hr0 hok h01 hA W1 W2 (Classical.choose_spec hx)
      have hx2 : ∃ w, twoW tk r0 W2 (g ^ c) w := ⟨w2, hw2⟩
      unfold baseR at hF
      rw [dite_eq_left hx, dite_eq_left hx2] at hF
      exact word_diff hTT hU hEx hr0 hok h01 hA W1 W2 hc (Classical.choose_spec hx) (Classical.choose_spec hx2) hF
    · have hx2 : ¬ ∃ w, twoW tk r0 W2 (g ^ c) w := fun ⟨w, hw⟩ => by
        obtain ⟨w1, hw1, -⟩ := twoW_rel hTT hU hEx hr0 hok h01 hA W2 W1 hw
        exact hx ⟨w1, hw1⟩
      unfold baseR at hF
      rw [dite_eq_right hx, dite_eq_right hx2] at hF
      exact (hF rfl).elim

end

end

end LeanVM.Guest.EndExec
