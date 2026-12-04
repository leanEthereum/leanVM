import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA16
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA10

/-!
# A16: the checked entry and the words' free (labels 1719 to 1730, 1787 to 1803)

`FNL` is C12 to C14's `FN` with its allocator's blocks in use named and the blocks `ex` of the loop's body;
`fnl_keepG` keeps it across a change off its slots. `a16_chk` runs from C12, checked, to C13 at check 0 or, with no
queries, to the words' free at 1787 (`W1787`); `a16_fr` runs from 1787 to C14.
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)

/-! ## `FN` with its blocks named -/

/-- **`FN` with the allocator's blocks in use `lv`**, the words' blocks `bWd` and the body's blocks `ex`. -/
def FNL (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (wo : Bool) (wp : Option Reg)
    (ex : List Hole) (δ : Nat) (t' : Model.TState) (r : Reg → Word) (M : MachineState) (lv bWd : List Hole) :
    Prop :=
  Model.SubspaceRust.new (X.logN - al.length) = some sub ∧ ℓ = cfg.folds.length - 1 ∧
    (∃ bRd bSub bFo bQ bV bS bR bF bA bG g, LvOk X cfg ℓ ∧ (∀ gc ∈ s.glued, GluedFits X cfg ℓ al gc) ∧
      VFr X cfg sc r M bV bS bR bF ∧ LcAt X M ℓ al s.glued s.currentRoot bA bG ∧ AllocAt X.env.alloc M g lv ∧
      lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo ++ bQ ++ (if wo then bWd else []) ++ ex) ++
        X.live) ∧
      (∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo ++ bQ ++ (if wo then bWd else []) ++ ex),
        b ∉ X.live) ∧
      g.list.hi ≤ X.τ + (δ + grownP al.length s.glued.length) ∧ Tr X M t' ∧
      RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧ FoAt X r M F.folded bFo ∧
      (∃ qc, r .x27 = BitVec.ofNat 64 qc ∧ BodyAtH 8 WEl M qc (r .x26) F.queries bQ) ∧
      (wo = false ∨ ∃ cap, M.getMem (X.at_ 0x1e8) = BitVec.ofNat 64 cap ∧
        BodyAtH GenF.Layouts.SliceE.byteSize (KSliceAtH X.bs) M cap
          (wp.elim (M.getMem (X.at_ 0x1c0)) r) F.words bWd)) ∧
    rs.length = foldOf cfg ℓ ∧ F.folded.length = 2 ^ ((X.logN - al.length) % 64) + foldOf cfg ℓ ∧ RF X cfg ℓ M ∧
    ESl X M 0x1d0 0x1c8 c ∧
    M.getMem (X.at_ 0x1e0) = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64)) ∧ RpAt X M ∧ JAt X M ∧
    LvlAt X M al (some (foldOf cfg ℓ)) (X.logN - al.length) ∧ al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧
    s.glued.length = 2 * ℓ ∧ F.queries.length = cfg.queries.getD ℓ 0 ∧ F.words.length = F.queries.length ∧
    ∀ w ∈ F.words, w.length = leafWordsOf ℓ (foldOf cfg ℓ)

section FNL

variable {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
  {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {wo : Bool} {wp : Option Reg}
  {δ : Nat} {t' : Model.TState} {r : Reg → Word} {M : MachineState}

theorem fnl_of (h : FN X cfg sc ℓ s c al rs sub F wo wp δ t' r M) :
    ∃ lv bWd, FNL X cfg sc ℓ s c al rs sub F wo wp [] δ t' r M lv bWd := by
  obtain ⟨h1, h2, ⟨bRd, bSub, bFo, bQ, bWd, ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hp, hf, hhi⟩,
    hT⟩, hRd, hSb, hFo, hQ, hW⟩, hmore⟩ := h
  exact ⟨lv, bWd, h1, h2, ⟨bRd, bSub, bFo, bQ, bV, bS, bR, bF, bA, bG, g, hOk, hG, hV, hLc, hAt,
    by simpa using hp, by simpa using hf, hhi, hT, hRd, hSb, hFo, hQ, hW⟩, hmore⟩

theorem fn_of_fnl {lv bWd : List Hole} (h : FNL X cfg sc ℓ s c al rs sub F wo wp [] δ t' r M lv bWd) :
    FN X cfg sc ℓ s c al rs sub F wo wp δ t' r M := by
  obtain ⟨h1, h2, ⟨bRd, bSub, bFo, bQ, bV, bS, bR, bF, bA, bG, g, hOk, hG, hV, hLc, hAt, hp, hf, hhi, hT, hRd,
    hSb, hFo, hQ, hW⟩, hmore⟩ := h
  exact ⟨h1, h2, ⟨bRd, bSub, bFo, bQ, bWd, ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt,
    by simpa using hp, by simpa using hf, hhi⟩, hT⟩, hRd, hSb, hFo, hQ, hW⟩, hmore⟩

/-- **The words given up**: owned, they become the body's last blocks. -/
theorem fnl_drop {ex lv bWd : List Hole} (h : FNL X cfg sc ℓ s c al rs sub F true wp ex δ t' r M lv bWd) :
    FNL X cfg sc ℓ s c al rs sub F false wp (ex ++ bWd) δ t' r M lv bWd := by
  obtain ⟨h1, h2, ⟨bRd, bSub, bFo, bQ, bV, bS, bR, bF, bA, bG, g, hOk, hG, hV, hLc, hAt, hp, hf, hhi, hT, hRd,
    hSb, hFo, hQ, -⟩, hmore⟩ := h
  refine ⟨h1, h2, ⟨bRd, bSub, bFo, bQ, bV, bS, bR, bF, bA, bG, g, hOk, hG, hV, hLc, hAt, hp.trans ?_,
    fun b hb => hf b ?_, hhi, hT, hRd, hSb, hFo, hQ, .inl rfl⟩, hmore⟩
  · simp only [List.perm_iff_count, List.count_append, ↓reduceIte, Bool.false_eq_true, List.count_nil]
    intro a; omega
  · simp only [List.mem_append, ↓reduceIte, Bool.false_eq_true, List.not_mem_nil] at hb ⊢
    tauto

end FNL

/-- **The frame slots `FN` reads** but the words' pointer `0x1c0`. -/
def fnSlots : List Nat :=
  lvSlots ++ [0x290, 0x298, 0x2a0, 0x220, 0x228, 0x230, 0x238, 0x240, 0x248, 0x128, 0x1e8, 0x78, 0x80, 0xc0, 0xa8,
    0xc8, 0x1d0, 0x1c8, 0x1e0, 0x178, 0x130, 0x138, 0x40, 0x170, 0x1d8, 0x160]

theorem mem_mono' {α : Type} {C D ex own : List α} {x : α} (h : x ∈ C ++ (D ++ ex)) :
    x ∈ C ++ (D ++ (ex ++ own)) := by
  simp only [List.mem_append] at h ⊢; tauto

theorem mem_swap {α : Type} {C D ex a b : List α} {x : α} (h : x ∈ C ++ (D ++ (ex ++ a))) (hn : x ∉ a) :
    x ∈ C ++ (D ++ (ex ++ b)) := by
  simp only [List.mem_append] at h ⊢; tauto

-- `FN`'s parts rebuilt one by one, with the slot list's membership tests.
set_option maxHeartbeats 700000 in
/-- **`FNL` kept** by a change inside a step's write set and the blocks `own` (the last in use), which leaves
`fnSlots` alone, the blocks in use those but `own` and the fresh `exn`. -/
theorem fnl_keepG {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {wo : Bool} {wp wp' : Option Reg}
    {ex own exn : List Hole} {δ δ' : Nat} {t' : Model.TState} {r r' : Reg → Word} {M M' : MachineState}
    {lv lv' bWd : List Hole} {g' : LHeap}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hN : FNL X cfg sc ℓ s c al rs sub F wo wp (ex ++ own) δ t' r M lv bWd)
    (hk : ∀ x, ¬ StepW X.env lv (X.regs .x2) x → (∀ b ∈ own, ¬ b.Mem x.toNat) → M'.getMem x = M.getMem x)
    (hsl : ∀ o ∈ fnSlots, M'.getMem (X.at_ o) = M.getMem (X.at_ o)) (hc : M'.code = M.code) (h2 : r' .x2 = X.sp)
    (e8 : r' .x8 = r .x8) (e24 : r' .x24 = r .x24) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27)
    (hwp : wo = true → wp'.elim (M'.getMem (X.at_ 0x1c0)) r' = wp.elim (M.getMem (X.at_ 0x1c0)) r)
    (hA' : AllocAt X.env.alloc M' g' lv') (hlv' : lv'.Perm (exn ++ lv.filter fun b => b ∉ own))
    (hex : ∀ b ∈ exn, b ∉ lv) (hhi' : g'.list.hi ≤ X.τ + (δ' + grownP al.length s.glued.length)) :
    FNL X cfg sc ℓ s c al rs sub F wo wp' (ex ++ exn) δ' t' r' M' lv' bWd := by
  obtain ⟨h1, hℓ, ⟨bRd, bSub, bFo, bQ, bV, bS, bR, bF, bA, bG, g, hOk, hG, hV, hLc, hAt, hp, hf, -, hT, hRd,
    hSb, ⟨hFo, hx8⟩, ⟨qc, r27, hQ⟩, hW⟩, hrl, hfl, ⟨⟨c1, c2, c3⟩, f1, f2⟩, ⟨e1, e2⟩, w1e0, hRp, ⟨j1, j2, j3⟩,
    ⟨l1, l2, l3, l4⟩, hmore⟩ := hN
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hnd := hp.nodup_iff.1 (canon_nodup hAt.1.2.2.1)
  have hsub : ∀ b, b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++
      (bRd ++ bSub ++ bFo ++ bQ ++ (if wo then bWd else []) ++ (ex ++ own)) ++ X.live → b ∈ lv :=
    fun b hb => hp.symm.subset hb
  have hown : ∀ b ∈ own, b ∈ lv := fun b hb => hsub b (by simp [hb])
  have hdis : ∀ b, b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++
      (bRd ++ bSub ++ bFo ++ bQ ++ (if wo then bWd else []) ++ ex) ++ X.live → b ∉ own := fun b hb hbo => by
    have hc' := List.nodup_iff_count_le_one.1 hnd b
    have h3 := List.count_pos_iff.2 hb
    have h4 := List.count_pos_iff.2 hbo
    simp only [List.count_append] at hc' h3
    omega
  have hmono : ∀ b, b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++
      (bRd ++ bSub ++ bFo ++ bQ ++ (if wo then bWd else []) ++ ex) → b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++
      (bRd ++ bSub ++ bFo ++ bQ ++ (if wo then bWd else []) ++ (ex ++ own)) := fun b hb => mem_mono' hb
  have ag : ∀ b, b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++
      (bRd ++ bSub ++ bFo ++ bQ ++ (if wo then bWd else []) ++ ex) ++ X.live →
      Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := fun b hb => by
    refine blk_agreeG hAt hlo' hown hk (hsub b ?_) (hdis b hb)
    rcases List.mem_append.1 hb with h | h
    · exact List.mem_append_left _ (hmono b h)
    · exact List.mem_append_right _ h
  have sl : ∀ o, o ∈ fnSlots → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := hsl
  have hd : ∀ o k, o + k ∈ fnSlots → M'.getMem (X.at_ o + BitVec.ofNat 64 k) = M.getMem (X.at_ o + BitVec.ofNat 64 k) :=
    fun o k h => by rw [X.at_add]; exact hsl _ h
  obtain ⟨hV', l1', hlG', hlGc', hD', hT'⟩ := lvParts_keepG (bV := bV) (bS := bS) (bR := bR) (bF := bF) (bA := bA)
    (bG := bG) (own := own) hlo hae hP hAt (fun b hb => hsub b (by simp only [List.mem_append] at hb ⊢; tauto))
    hown (fun b hb => hdis b (by simp only [List.mem_append] at hb ⊢; tauto)) hV hLc hT hk
    (fun o ho _ _ => hsl o (List.mem_append_left _ ho)) h2 hc
  have hLc' : LcAt X M' ℓ al s.glued s.currentRoot bA bG := by
    obtain ⟨-, hlA, hlAc, -, -, -⟩ := hLc
    exact ⟨l1', EVecAtH.agree hlA (hd _ _ (by decide)) (hd _ _ (by decide)) (hd _ _ (by decide))
      (fun b hb => ag b (by simp [hb])), (hd _ _ (by decide)).trans hlAc, hlG', hlGc', hD'⟩
  obtain ⟨sb1, sb2, hs1, hs2, hsb⟩ := hSb
  refine ⟨h1, hℓ, ⟨bRd, bSub, bFo, bQ, bV, bS, bR, bF, bA, bG, g', hOk, hG, hV', hLc', hA', ?_, ?_, hhi', hT', ?_,
    ⟨sb1, sb2, ?_, ?_, hsb⟩, ⟨?_, e8.trans hx8⟩, ⟨qc, e27.trans r27, ?_⟩, ?_⟩, hrl, hfl,
    ⟨⟨(sl _ (by decide)).trans c1, (sl _ (by decide)).trans c2, (sl _ (by decide)).trans c3⟩,
      (sl _ (by decide)).trans f1, (sl _ (by decide)).trans f2⟩,
    ⟨(sl _ (by decide)).trans e1, (sl _ (by decide)).trans e2⟩, (sl _ (by decide)).trans w1e0,
    (sl _ (by decide)).trans (hRp.trans (sl _ (by decide)).symm),
    ⟨(sl _ (by decide)).trans (j1.trans (sl _ (by decide)).symm),
      (sl _ (by decide)).trans (j2.trans (sl _ (by decide)).symm),
      (sl _ (by decide)).trans (j3.trans (by rw [sl _ (by decide)]))⟩,
    ⟨(sl _ (by decide)).trans l1, (sl _ (by decide)).trans l2, (sl _ (by decide)).trans l3,
      (sl _ (by decide)).trans l4⟩, hmore⟩
  · have hpf : (lv.filter fun b => b ∉ own).Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++
        (bRd ++ bSub ++ bFo ++ bQ ++ (if wo then bWd else []) ++ ex) ++ X.live) :=
      perm_filter_own (hp.trans (by simp only [List.perm_iff_count, List.count_append]; intro a; omega))
        (canon_nodup hAt.1.2.2.1)
    refine hlv'.trans (((List.Perm.refl exn).append hpf).trans ?_)
    simp only [List.perm_iff_count, List.count_append]
    intro a; omega
  · intro b hb
    by_cases he : b ∈ exn
    · exact fun hl => hex b he (hsub b (by simp only [List.mem_append, hl, or_true]))
    · exact hf b (mem_swap hb he)
  · exact RdAt.agree hRd (sl _ (by decide)) (sl _ (by decide)) (sl _ (by decide)) fun b hb =>
      ag b (by simp only [List.mem_append, hb, true_or, or_true])
  · refine kvec_agree hs1 ?_ ?_ ?_ fun b hb => ag b (by simp only [hsb, List.mem_append, hb, true_or, or_true]) <;>
      simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, GenF.Layouts.Subspace.roots,
        X.at_add] <;> exact sl _ (by decide)
  · refine kvec_agree hs2 ?_ ?_ ?_ fun b hb => ag b (by simp only [hsb, List.mem_append, hb, true_or, or_true]) <;>
      simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, GenF.Layouts.Subspace.inverses,
        X.at_add] <;> exact sl _ (by decide)
  · rw [sl _ (by decide), e24]
    exact BodyAtH.agree hFo (by decide) (fun b hb => ag b (by simp only [List.mem_append, hb, true_or, or_true]))
      fun p x h1 h2 he => eel_agree h1 h2 he
  · rw [e26]
    refine BodyAtH.agree hQ (by decide) (fun b hb => ag b (by simp only [List.mem_append, hb, true_or, or_true]))
      fun p x h1 h2 he => ?_
    simp only [WEl] at he ⊢
    have := agree_word h2 (k := 0) (by omega) (by omega) (by omega)
    simp only [BitVec.add_zero] at this
    exact this.trans he
  · rcases hW with hW | ⟨cap, hc1, hc2⟩
    · exact .inl hW
    · cases wo
      · exact .inl rfl
      have hbs : ∀ b ∈ X.bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size) :=
        fun b hb => ag b (by simp only [List.mem_append, hP.2.1 b hb, or_true])
      refine .inr ⟨cap, (sl _ (by decide)).trans hc1, ?_⟩
      rw [hwp rfl]
      exact BodyAtH.agree hc2 (by decide) (fun b hb => ag b (by simp [hb]))
        fun p x h1 h2 he => kslice_agree h1 h2 hbs he

/-! ## The Model: checked, the checks run -/

theorem wc_chk {t : Model.TState} {b : Model.TM Unit} (hck : t.checked = true) :
    (Model.TM.whenChecked b).run t = b.run t := by
  simp only [Model.TM.whenChecked, StateT.run_bind]
  rw [show Model.TM.checked.run t = some (t.checked, t) from rfl, hck]
  rfl

/-- One final check (`finalChecksRust`'s body). -/
def chkF (ℓ : Nat) (rs : List FoldRound) (F : FReads) (sub : Model.SubspaceRust)
    (qr : BitVec 64 × List (BitVec 64)) : Option Unit := do
  let value ← Model.foldRowRust (Model.lanesOfRust ℓ qr.2) (BF64.ofBitVec qr.1) rs
  let expected ← Model.novelEvalRust F.folded (sub.at (BF64.ofBitVec qr.1))
  if value = expected then pure () else none

/-- C13's rest at check `k`. -/
abbrev c13Rest (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (k : Nat) : Model.TM Unit := do
  Model.TM.ofOption (((F.queries.zip F.words).drop k).forM (chkF ℓ rs F sub))
  afterChecks cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded c

/-- C13's panic at check `k`. -/
abbrev c13Fail (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (s : Model.WhirLocals) (c : E)
    (al : List E) (ℓ : Nat) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (k : Nat) :
    Model.TState → Prop :=
  Then (Model.TM.ofOption (((F.queries.zip F.words).drop k).forM (chkF ℓ rs F sub)))
    (fun _ => checksFail sub (Model.lanesOfRust ℓ) rs F.folded ((F.queries.zip F.words).drop k))
    fun _ => afterChecksFail cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) c

section Model

variable {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
  {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {t' : Model.TState}

theorem rest_c13_0 (hR : Rest X (afterMerkleOf X cfg sc ℓ s c al rs sub F) t') (hck : t'.checked = true) :
    Rest X (c13Rest X cfg sc ℓ s c al rs sub F 0) t' := by
  unfold Rest at hR ⊢
  rw [hR]
  simp only [afterMerkleOf, afterMerkleF, StateT.run_bind]
  rw [wc_chk hck]
  rfl

theorem prest_c13_0 (hP : PRest X (afterMerkleFailOf X cfg sc ℓ s c al rs sub F) t') (hck : t'.checked = true) :
    PRest X (c13Fail X cfg sc s c al ℓ rs sub F 0) t' := by
  unfold PRest afterMerkleFailOf afterMerkleFFail Then at hP
  unfold PRest c13Fail Then
  rw [hP, wc_chk hck]
  simp only [hck, true_and]
  rfl

theorem rest_done {k : Nat} (hR : Rest X (c13Rest X cfg sc ℓ s c al rs sub F k) t')
    (hd : (F.queries.zip F.words).drop k = []) :
    Rest X (afterChecks cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded c) t' := by
  unfold Rest at hR ⊢
  rw [hR]
  simp only [c13Rest, hd]
  rfl

theorem prest_done {k : Nat} (hP : PRest X (c13Fail X cfg sc s c al ℓ rs sub F k) t')
    (hd : (F.queries.zip F.words).drop k = []) :
    PRest X (afterChecksFail cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) c) t' := by
  unfold PRest c13Fail Then at hP
  unfold PRest
  rw [hP, hd]
  constructor
  · rintro (h | ⟨a, t'', h1, h2⟩)
    · exact h.elim
    · cases h1
      exact h2
  · exact fun h => .inr ⟨(), t', rfl, h⟩

end Model

/-! ## The Model: one check -/

section Step

variable {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
  {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {t' : Model.TState} {k : Nat}
  {qr : BitVec 64 × List (BitVec 64)} {v e : E}

theorem forM_cons' (f : BitVec 64 × List (BitVec 64) → Option Unit) (l : List (BitVec 64 × List (BitVec 64))) :
    (qr :: l).forM f = f qr >>= fun _ => l.forM f := rfl

theorem chk_ok (hv : Model.foldRowRust (Model.lanesOfRust ℓ qr.2) (BF64.ofBitVec qr.1) rs = some v)
    (he : Model.novelEvalRust F.folded (sub.at (BF64.ofBitVec qr.1)) = some v) : chkF ℓ rs F sub qr = some () := by
  simp [chkF, hv, he]

theorem chk_mis (hv : Model.foldRowRust (Model.lanesOfRust ℓ qr.2) (BF64.ofBitVec qr.1) rs = some v)
    (he : Model.novelEvalRust F.folded (sub.at (BF64.ofBitVec qr.1)) = some e) (hne : v ≠ e) :
    chkF ℓ rs F sub qr = none := by
  simp [chkF, hv, he, hne]

theorem rest_step (hR : Rest X (c13Rest X cfg sc ℓ s c al rs sub F k) t')
    (hd : (F.queries.zip F.words).drop k = qr :: (F.queries.zip F.words).drop (k + 1))
    (hv : Model.foldRowRust (Model.lanesOfRust ℓ qr.2) (BF64.ofBitVec qr.1) rs = some v)
    (he : Model.novelEvalRust F.folded (sub.at (BF64.ofBitVec qr.1)) = some v) :
    Rest X (c13Rest X cfg sc ℓ s c al rs sub F (k + 1)) t' := by
  unfold Rest at hR ⊢
  rw [hR]
  simp only [c13Rest, hd, forM_cons', chk_ok hv he]
  rfl

theorem prest_step (hP : PRest X (c13Fail X cfg sc s c al ℓ rs sub F k) t')
    (hd : (F.queries.zip F.words).drop k = qr :: (F.queries.zip F.words).drop (k + 1))
    (hv : Model.foldRowRust (Model.lanesOfRust ℓ qr.2) (BF64.ofBitVec qr.1) rs = some v)
    (he : Model.novelEvalRust F.folded (sub.at (BF64.ofBitVec qr.1)) = some v) :
    PRest X (c13Fail X cfg sc s c al ℓ rs sub F (k + 1)) t' := by
  unfold PRest c13Fail Then at hP ⊢
  rw [hP, hd]
  simp only [checksFail, hv, he, true_and, forM_cons', chk_ok hv he]
  rfl

/-- **A mismatch**: the run returns none. -/
theorem rest_mis (hR : Rest X (c13Rest X cfg sc ℓ s c al rs sub F k) t')
    (hd : (F.queries.zip F.words).drop k = qr :: (F.queries.zip F.words).drop (k + 1))
    (hv : Model.foldRowRust (Model.lanesOfRust ℓ qr.2) (BF64.ofBitVec qr.1) rs = some v)
    (he : Model.novelEvalRust F.folded (sub.at (BF64.ofBitVec qr.1)) = some e) (hne : v ≠ e) :
    X.run = none := by
  unfold Rest at hR
  rw [hR]
  simp only [c13Rest, hd, forM_cons', chk_mis hv he hne]
  rfl

/-- **A mismatch**: no panic. -/
theorem prest_mis (hP : PRest X (c13Fail X cfg sc s c al ℓ rs sub F k) t')
    (hd : (F.queries.zip F.words).drop k = qr :: (F.queries.zip F.words).drop (k + 1))
    (hv : Model.foldRowRust (Model.lanesOfRust ℓ qr.2) (BF64.ofBitVec qr.1) rs = some v)
    (he : Model.novelEvalRust F.folded (sub.at (BF64.ofBitVec qr.1)) = some e) (hne : v ≠ e) :
    ¬ vsoFail X.t X.d X.cs X.regs := by
  unfold PRest c13Fail Then at hP
  rw [hP, hd]
  simp only [checksFail, hv, he, hne, false_and, false_or, forM_cons', chk_mis hv he hne]
  rintro ⟨a, t'', h1, -⟩
  cases h1

end Step

/-- **At label 1787, every check passed**: `FN` with the words owned (pointer in `0x1c0`) at the level's budget,
checked (`1` in `0x1b8`); the rest `afterChecks`. -/
def W1787 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  FN X cfg sc ℓ s c al rs sub F true none
      (freadsP X cfg ℓ al + (cfg.queries.getD ℓ 0) * queryFP (foldOf cfg ℓ) (X.logN - al.length)) t' r M ∧
    t'.checked = true ∧ M.getMem (X.at_ 0x1b8) = 1#64 ∧
    Rest X (afterChecks cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded c) t' ∧
    PRest X (afterChecksFail cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) c) t'

/-- **The `checked` byte loaded and widened**: `1` when checked. -/
theorem checked_one {X : Ctx} {M : MachineState} {t : Model.TState} (hT : Tr X M t) (hck : t.checked = true) :
    BitVec.zeroExtend 64 (M.getByte (X.regs .x10 + 352#64)) = 1#64 := by
  have h := hT.1.checked
  simp only [GenF.Layouts.Transcript.checked] at h
  rw [show (352#64 : Word) = BitVec.ofNat 64 352 from rfl, h, hck]
  decide

/-- The queries' and the words' counts are below `2^60`. -/
theorem fn_counts {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {wp : Option Reg} {ex : List Hole}
    {δ : Nat} {t' : Model.TState} {r : Reg → Word} {M : MachineState} {lv bWd : List Hole}
    (h : FNL X cfg sc ℓ s c al rs sub F true wp ex δ t' r M lv bWd) : F.queries.length < 2 ^ 60 := by
  obtain ⟨-, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hW⟩, hmore⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hwl, -⟩ := hmore
  rcases hW with hW | ⟨cap, -, hle, -, hend, -⟩
  · cases hW
  · simp only [GenF.Layouts.SliceE.byteSize] at hend
    omega

theorem fnSlots_ne : ∀ o ∈ fnSlots, o < 0x380 ∧ o ≠ 0x1b8 ∧ o ≠ 0x1c0 := by decide

theorem elim_ns {a b : Word} {r r' : Reg → Word} (h : a = r .x20) :
    (none : Option Reg).elim a r' = (some Reg.x20).elim b r := h

/-- **`FN` after the stores of labels 1721, 1722**: the words' pointer now in `0x1c0`. -/
theorem fn_st2 {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {δ δ' : Nat} {t' : Model.TState}
    {r r' : Reg → Word} {M : MachineState} {lv bWd : List Hole} {g : LHeap} {v : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hN : FNL X cfg sc ℓ s c al rs sub F true (some .x20) [] δ t' r M lv bWd) (hAt : AllocAt X.env.alloc M g lv)
    (hhi : g.list.hi ≤ X.τ + (δ' + grownP al.length s.glued.length)) (h2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8)
    (e24 : r' .x24 = r .x24) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) :
    FN X cfg sc ℓ s c al rs sub F true none δ' t' r'
      ((M.setMem (X.sp + BitVec.ofNat 64 0x1b8) v).setMem (X.sp + BitVec.ofNat 64 0x1c0) (r .x20)) := by
  have hfw : FrameW (StepW X.env lv (X.regs .x2)) M
      ((M.setMem (X.sp + BitVec.ofNat 64 0x1b8) v).setMem (X.sp + BitVec.ofNat 64 0x1c0) (r .x20)) :=
    fw_slot hlo (by decide) (fw_slot hlo (by decide) (FrameW.refl _ M))
  have hsl : ∀ o ∈ fnSlots, ((M.setMem (X.sp + BitVec.ofNat 64 0x1b8) v).setMem (X.sp + BitVec.ofNat 64 0x1c0)
      (r .x20)).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => by
    obtain ⟨h1, h2, h3⟩ := fnSlots_ne o ho
    rw [sm_slot h1 (by decide) h3, sm_slot h1 (by decide) h2]
  have hwp : ((M.setMem (X.sp + BitVec.ofNat 64 0x1b8) v).setMem (X.sp + BitVec.ofNat 64 0x1c0)
      (r .x20)).getMem (X.at_ 0x1c0) = r .x20 := MachineState.getMem_setMem_eq ..
  have hA' := allocAt_slot (v := r .x20) (o := 0x1c0) hlo hhi2 (by decide)
    (allocAt_slot (v := v) (o := 0x1b8) hlo hhi2 (by decide) hAt)
  have hc : ((M.setMem (X.sp + BitVec.ofNat 64 0x1b8) v).setMem (X.sp + BitVec.ofNat 64 0x1c0)
      (r .x20)).code = M.code := MachineState.code_setMem.trans MachineState.code_setMem
  have hN' : FNL X cfg sc ℓ s c al rs sub F true (some .x20) ([] ++ []) δ t' r M lv bWd := hN
  exact fn_of_fnl (fnl_keepG (exn := []) (wp' := none) (δ' := δ') hlo hae hP hN' (fun x hx _ => hfw x hx) hsl hc h2
    e8 e24 e26 e27 (fun _ => elim_ns hwp) hA' (by simp) (by simp) hhi)

/-- `1` in `0x1b8` after the stores of labels 1721, 1722. -/
theorem st2_1b8 {X : Ctx} {M : MachineState} {t : Model.TState} {w : Word} (hT : Tr X M t)
    (hck : t.checked = true) :
    ((M.setMem (X.sp + BitVec.ofNat 64 0x1b8) (BitVec.zeroExtend 64 (M.getByte (X.regs .x10 + 352#64)))).setMem
      (X.sp + BitVec.ofNat 64 0x1c0) w).getMem (X.at_ 0x1b8) = 1#64 := by
  rw [sm_slot (by decide) (by decide) (by decide)]
  exact (MachineState.getMem_setMem_eq ..).trans (checked_one hT hck)

/-- **`FNL` after a free of `bw`** (its only extra) and the store to `used`, and the frame's slots kept. -/
theorem fnl_free {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {wo : Bool} {wp wp' : Option Reg}
    {δ : Nat} {t' : Model.TState} {r r2 : Reg → Word} {M m1 : MachineState} {lv bWd : List Hole} {g' : LHeap}
    {bw : Hole} {a w : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hN : FNL X cfg sc ℓ s c al rs sub F wo wp [bw] δ t' r M lv bWd) (ha : a = BitVec.ofNat 64 X.env.alloc.heap)
    (hk : ∀ x, ¬ StepW X.env (lv.erase bw) X.sp x → m1.getMem x = M.getMem x)
    (hA2 : AllocAt X.env.alloc (m1.setMem a w) g' (lv.erase bw)) (hc : m1.code = M.code) (h2 : r2 .x2 = X.sp)
    (e8 : r2 .x8 = r .x8) (e24 : r2 .x24 = r .x24) (e26 : r2 .x26 = r .x26) (e27 : r2 .x27 = r .x27)
    (hwp : wo = true → wp'.elim ((m1.setMem a w).getMem (X.at_ 0x1c0)) r2 = wp.elim (M.getMem (X.at_ 0x1c0)) r) :
    FNL X cfg sc ℓ s c al rs sub F wo wp' [] δ t' r2 (m1.setMem a w) (lv.erase bw) bWd ∧
      ∀ o, o < 0x380 → (m1.setMem a w).getMem (X.at_ o) = M.getMem (X.at_ o) := by
  subst ha
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  have hsl0 := X.env.stackLimit.isLt
  have hs0 : 0 < X.env.alloc.statSize := by rw [hae]; decide
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hN' := hN
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, g, -, -, -, -, hA, hperm, -, hhi, -⟩, -⟩ := hN'
  have hnd := canon_nodup hA.1.2.2.1
  have hbw : bw ∈ lv := hperm.mem_iff.2 (by simp)
  have hheapW : StepW X.env lv (X.regs .x2) (BitVec.ofNat 64 X.env.alloc.heap) :=
    StepW.static (by rw [hAd]) (by rw [hAd]; omega)
  have hkM : ∀ x, ¬ StepW X.env lv (X.regs .x2) x → (∀ c ∈ [bw], ¬ c.Mem x.toNat) →
      (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w).getMem x = M.getMem x := fun x hx hb => by
    rw [MachineState.getMem_setMem_ne (fun e => hx (by rw [e]; exact hheapW))]
    exact hk x fun h => (stepW_erase h (by omega)).elim hx (hb bw (by simp))
  have hcs : ∀ o, o < 0x380 → (X.at_ o).toNat = (X.regs .x2).toNat - 0x380 + o := fun o ho => by
    have e := Ctx.at_toNat hlo hhi2 ho
    unfold Ctx.at_ at e ⊢; omega
  have hsl2 : ∀ o, o < 0x380 →
      (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => by
    rw [MachineState.getMem_setMem_ne (ne_tn' (by rw [hcs o ho, hAd]; omega))]
    exact hk _ (slot_nW hlo hhi2 ho)
  have hbt : X.env.alloc.bottom ≤ X.env.alloc.top := by rw [hae]; decide
  have hhi' : g'.list.hi ≤ g.list.hi := by
    have e1 := hA.1.1
    have e2 := hA.1.2.1
    have e3 := hA2.1.1
    have e4 := hA2.1.2.1
    have := GhostOk.bottom_le_hi hA.1 hbt
    have := hA.1.2.2.1.hi_le_top
    exact hA2.1.2.2.1.hi_le (by omega) (by omega) fun c hc => hA.1.2.2.1.stop_le_hi (List.mem_of_mem_erase hc)
  have hlv' : (lv.erase bw).Perm ([] ++ lv.filter fun b => b ∉ [bw]) := by
    rw [List.nil_append, hnd.erase_eq_filter]
    exact List.Perm.of_eq (List.filter_congr fun x _ => by by_cases h : x = bw <;> simp [h])
  have hc2 : (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w).code = M.code := by
    simp only [MachineState.code_setMem, hc]
  have hN2 : FNL X cfg sc ℓ s c al rs sub F wo wp ([] ++ [bw]) δ t' r M lv bWd := hN
  exact ⟨fnl_keepG (exn := []) (δ' := δ) hlo hae hP hN2 hkM (fun o ho => hsl2 o (fnSlots_ne o ho).1) hc2 h2 e8 e24
    e26 e27 hwp hA2 hlv' (by simp) (by omega), hsl2⟩

/-- **C14 from `FNL`** with the words given up, checked. -/
theorem c14_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {t' : Model.TState}
    {r : Reg → Word} {M : MachineState} {lv bWd : List Hole}
    (hN : FNL X cfg sc ℓ s c al rs sub F false (some .x20) []
      (freadsP X cfg ℓ al + (cfg.queries.getD ℓ 0) * queryFP (foldOf cfg ℓ) (X.logN - al.length)) t' r M lv bWd)
    (hck : t'.checked = true) (e19 : r .x19 = 1#64) (e20 : r .x20 = M.getMem (X.at_ 0x1c0))
    (e21 : r .x21 = (Model.limbs c).1) (e23 : r .x23 = BitVec.ofNat 64 X.env.alloc.heap)
    (e25 : r .x25 = X.regs .x10)
    (hR : Rest X (afterChecks cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded c) t')
    (hPR : PRest X (afterChecksFail cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) c) t') :
    C14At X cfg sc ℓ s c al rs sub F t' r M := by
  refine ⟨?_, ?_, .inr e20, e21, e23, e25, hR, hPR⟩
  · rw [hck]; exact fn_of_fnl hN
  · simp only [hck, ↓reduceIte]; exact e19

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
/-- **Labels 1719 to 1730, checked**: `1` and the words' pointer stored to `0x1b8`, `0x1c0`; to C13 at check 0, or
with no queries to 1787. -/
theorem a16_chk {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    (k13 : ∀ t' r M, C13At X cfg sc ℓ s c al rs sub F 0 t' r M → AtV p i Q ret top rest 3472 r M)
    (kW : ∀ t' r M, W1787 X cfg sc ℓ s c al rs sub F t' r M → AtV p i Q ret top rest 3574 r M)
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hC : C12At X cfg sc ℓ s c al rs sub F t' r M)
    (hck : t'.checked = true) :
    AtV p i Q ret top rest 3438 r M := by
  obtain ⟨hXe, Fx, hEn, -⟩ := hH
  subst hXe
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  have hwin : 0x10000000 ≤ X.env.alloc.bottom ∧ X.env.alloc.top ≤ 0x78000000 := by
    have := hwf; constructor <;> omega
  have hTw := trbyte_win hP hlo (by have := hwf; omega) hwin
  have hae := Fx.hae
  obtain ⟨hFN, r9, r22, -, r21, r23, r25, hR, hPR⟩ := hC
  obtain ⟨lv, bWd, hN⟩ := fnl_of hFN
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, g, -, -, hV, -, hAt, -, -, hhi, hTr, -⟩, -, -, -, -, -, -, -, -, -,
    -, hql, hwl, -⟩ := id hN
  have hq := fn_counts hN
  have h2 : r .x2 = X.sp := hV.1.1
  have h120 : M.getMem (X.at_ 0x120) = BitVec.ofNat 64 X.env.alloc.heap := hV.2.1.2.2
  have hcode : M.code = X.m.code := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have hp := Fx.hp
  have hL := Fx.hL
  have stash := Stash.mk (And.intro hN (And.intro hR (And.intro hPR (And.intro hTr (And.intro k13 kW)))))
  clear hFN hR hPR k13 kW hN hV
  have hR' := And.intro h2 (And.intro r9 (And.intro r22 (And.intro r25 r23)))
  unfold AtV
  rv_introT hR'
  rv_symTH hp stop [3472, 3574, 3608] with [hL] using []
  all_goals obtain ⟨hN, hR, hPR, hTr, k13, kW⟩ := stash.out
  · exact absurd ((checked_zero hTr).1 hc) (by simp [hck])
  · have hq0 : F.queries.length = 0 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have hd : (F.queries.zip F.words).drop 0 = [] := by simp [List.length_eq_zero_iff.1 hq0]
    refine kW t' _ _ ⟨fn_st2 hlo hhi2 hae hP hN hAt ?_ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..), hck, st2_1b8 hTr hck,
      rest_done (rest_c13_0 hR hck) hd, prest_done (prest_c13_0 hPR hck) hd⟩
    rw [← hql, hq0, Nat.zero_mul, Nat.add_zero]; exact hhi
  · refine k13 t' _ _ ⟨?_, hck, Nat.pos_of_ne_zero fun h => hc (by rw [h]), ?_, ?_, ?_, st2_1b8 hTr hck, ?_,
      ?_, rest_c13_0 hR hck, prest_c13_0 hPR hck⟩
    · exact fn_st2 hlo hhi2 hae hP hN hAt (by rw [Nat.zero_mul, Nat.add_zero]; exact hhi) (Tactic.rf_get_x2 ..)
        (Tactic.rf_get_x8 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
    · rw [Tactic.rf_get_x22, shl_ofNat 4 (by rw [hwl]; omega), hwl, Nat.sub_zero]; rfl
    · rw [Tactic.rf_get_x21, shl_ofNat 3 (by omega), Nat.sub_zero]; rfl
    · rw [Tactic.rf_get_x9, show X.sp + 288#64 = X.at_ 0x120 from rfl, h120, BitVec.ofNat_add_ofNat]
    · rw [Tactic.rf_get_x23, show X.at_ 0x1c0 = X.sp + 448#64 from rfl, MachineState.getMem_setMem_eq]
      simp
    · rw [Tactic.rf_get_x25, Tactic.rf_get_x26]
      simp

set_option rv_sym.heap true in
/-- **Labels 1787 to 1803**: the words (capacity in `0x1e8`, pointer in `0x1c0`) freed; to C14. -/
theorem a16_fr {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    (k14 : ∀ t' r M, C14At X cfg sc ℓ s c al rs sub F t' r M → AtV p i Q ret top rest 3608 r M)
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hC : W1787 X cfg sc ℓ s c al rs sub F t' r M) :
    AtV p i Q ret top rest 3574 r M := by
  obtain ⟨hXe, Fx, hEn, -⟩ := hH
  subst hXe
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  have hae := Fx.hae
  obtain ⟨hFN, hck, w1b8, hR, hPR⟩ := hC
  obtain ⟨lv, bWd, hN⟩ := fnl_of hFN
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, g, -, -, hV, -, hAt, hpm, -, hhi, -, -, -, -, -, hWd⟩, -, -, -, ⟨e1, -⟩,
    -⟩ := id hN
  have h2 : r .x2 = X.sp := hV.1.1
  have h120 : M.getMem (X.at_ 0x120) = BitVec.ofNat 64 X.env.alloc.heap := hV.2.1.2.2
  have h100 : M.getMem (X.at_ 0x100) = X.regs .x10 := hV.2.1.2.1
  have hcode : M.code = X.m.code := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have hp := Fx.hp
  have hL := Fx.hL
  rcases hWd with hWd | ⟨cap, hcap, hle, hlt, hend, hbuf, -⟩
  · cases hWd
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rcases hbuf with ⟨hc0, rfl⟩ | ⟨hc0, b, rfl, hba, hbs⟩
  · have stash := Stash.mk (And.intro hN (And.intro hR (And.intro hPR k14)))
    clear hFN hR hPR k14 hN hV
    have hR' := h2
    unfold AtV
    rv_introT hR'
    rv_symTH hp stop [3608] with [hL] using []
    all_goals obtain ⟨hN, hR, hPR, k14⟩ := stash.out
    · exact k14 t' _ _ (c14_of (fnl_keepG (ex := []) (own := []) (exn := []) hlo hae hP (fnl_drop hN)
        (fun _ _ _ => rfl) (fun _ _ => rfl) rfl (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x24 ..)
        (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (fun h => absurd h (by decide)) hAt (by simp) (by simp) hhi)
        hck w1b8 rfl e1 h120 h100 hR hPR)
    · refine absurd ?_ ‹¬M.getMem (X.sp + 488#64) = 0#64›
      simp only [GenF.Layouts.SliceE.byteSize] at hc0
      rw [show X.sp + 488#64 = X.at_ 488 from rfl, hcap, show cap = 0 by omega]
  · simp only [GenF.Layouts.SliceE.byteSize] at hc0 hend hbs
    have hcne : M.getMem (X.sp + 488#64) ≠ 0#64 := fun h => by
      rw [show X.sp + 488#64 = X.at_ 488 from rfl, hcap] at h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
      simp at this
      omega
    have h16 : (BitVec.ofNat 64 cap <<< 4).toNat = 16 * cap := by
      simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.reducePow]
      omega
    have hb : b ∈ lv := hpm.symm.subset (by simp)
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hAt.1.2.2.1 hb
    have hgD := Fx.hD.site hae (b := b) (lv := lv) hb rfl hd' hAd
    have hSt : X.env.Static M := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hs : X.env.stackLimit.toNat ≤ top.toNat := by omega
    have e288 : M.getMem (X.sp + 288#64) = BitVec.ofNat 64 X.env.alloc.heap := h120
    have stash := Stash.mk (And.intro hN (And.intro hR (And.intro hPR k14)))
    clear hFN hR hPR k14 hN hV
    have hR' := h2
    unfold AtV
    rv_introT hR'
    rv_symTH hp stop [3608] with [hL] using [hgD]
    all_goals obtain ⟨hN, hR, hPR, k14⟩ := stash.out
    all_goals try rw [e288]
    · exact absurd ‹M.getMem (X.sp + 488#64) = 0#64› hcne
    · exact ⟨hAt⟩
    · exact hba.symm
    · show alignSize (M.getMem (X.sp + 488#64) <<< 4).toNat = b.size
      rw [show X.sp + 488#64 = X.at_ 488 from rfl, hcap, h16, hbs]
    · obtain ⟨hA'⟩ := hret1_18
      obtain ⟨-, hsl2⟩ := fnl_free (wp' := some .x20) (r2 := r) hlo hhi2 hae hP (fnl_drop hN) rfl hret1_14 hA'
        hret1_19 h2 rfl rfl rfl rfl (fun h => absurd h (by decide))
      refine k14 t' _ _ (c14_of (fnl_free (wp' := some .x20) hlo hhi2 hae hP (fnl_drop hN) rfl hret1_14 hA' hret1_19
        ?_ ?_ ?_ ?_ ?_ (fun h => absurd h (by decide))).1 hck w1b8 (hsl2 0x1c0 (by decide)).symm e1 rfl h100 hR hPR)
      · exact Tactic.rf_get_x2 ..
      · exact Tactic.rf_get_x8 ..
      · exact Tactic.rf_get_x24 ..
      · exact Tactic.rf_get_x26 ..
      · exact Tactic.rf_get_x27 ..

/-- **A16's first conjunct**: from C12 to C13 at check 0 or C14. -/
theorem a16_c12 {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    (k13 : ∀ t' r M, C13At X cfg sc ℓ s c al rs sub F 0 t' r M → AtV p i Q ret top rest 3472 r M)
    (k14 : ∀ t' r M, C14At X cfg sc ℓ s c al rs sub F t' r M → AtV p i Q ret top rest 3608 r M)
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hC : C12At X cfg sc ℓ s c al rs sub F t' r M) :
    AtV p i Q ret top rest 3438 r M := by
  cases hck : t'.checked
  · exact a16_unc hH k14 hC hck
  · exact a16_chk hH k13 (fun _ _ _ h => a16_fr hH k14 h) hC hck

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a16_c12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a16_c12

end Rv64mc.ProofF.Whir.StackedOpening
