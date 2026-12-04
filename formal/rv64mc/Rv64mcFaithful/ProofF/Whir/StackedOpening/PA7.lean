/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA7

  **Part A7 of `verify_stacked_opening`** (labels 181 to 219, 594 to 619): from the rounds' exit C4, `μ = logN - |al|`,
  `Subspace::new(μ)` inlined (`subspace_roots(μ)`, the inverses' buffer of `8 (μ + 1)` bytes, the loop of `K::inv`
  over the roots), the subspace's headers and the level's words, and the branch on the final level to C5 or C11. The
  roots' stop goes to `Stops` through `a7_room`, the allocation's through `a7_stop` (`¬ Room` at `vsoP`). The part
  keeps C4's state `M0` (`B7`) and a step's frame from it (`W7`) and rebuilds the level's parts once, at the end
  (`sub_of`).

  ## Main results

  * `roots_len`: `subspace_roots(μ)` returns `μ + 1` roots.
  * `a7_le`: the budget after the subspace is within `vsoP`.
  * `rest_a7`, `prest_a7`: C4's rest and panic after `Subspace::new`, on either branch.
  * `a7_r1`, `a7_r2`, `a7_loop`, `a7_r3`: the roots, the inverses' buffer, the inverses' loop, the headers.
  * `a7_proof`: `A7Goal`.
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA3

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts keepA_out)
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)

/-! ## The Model -/

theorem rootsLoop_some : ∀ (n : Nat) (roots layer : List BF64), n ≤ layer.length →
    ∃ out, Model.subspaceRootsLoop n roots layer = some out ∧ out.length = roots.length + n
  | 0, roots, _, _ => ⟨roots, rfl, rfl⟩
  | n + 1, roots, layer, h => by
    simp only [Model.subspaceRootsLoop]
    split
    · next he => rw [List.map_eq_nil_iff] at he; subst he; simp at h
    · next first rest he =>
      have hl := congrArg List.length he
      simp only [List.length_map, List.length_cons] at hl
      obtain ⟨out, h1, h2⟩ := rootsLoop_some n (roots ++ [first]) rest (by omega)
      exact ⟨out, h1, by simp at h2; omega⟩

/-- **`subspace_roots(μ)` returns `μ + 1` roots.** -/
theorem roots_len (mu : Nat) : ∃ roots, Model.subspaceRootsRust mu = some roots ∧ roots.length = mu + 1 := by
  obtain ⟨out, h1, h2⟩ := rootsLoop_some mu [1] ((List.range' 1 mu).map Model.kShl) (by simp)
  exact ⟨out, h1, by simpa [Nat.add_comm] using h2⟩

theorem rootsLen_eq {mu : Nat} {roots : List BF64} (h : Model.subspaceRootsRust mu = some roots) :
    rootsLen mu = roots.length := by
  simp [rootsLen, h]

/-- **C4's rest after `Subspace::new`**: the non-final level's body or the final level's. -/
theorem rest_a7 {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t' : Model.TState}
    (hs : Model.SubspaceRust.new (X.logN - al.length) = some sub)
    (h : Rest X (afterRoundsOf X cfg sc ℓ s c al rs) t') :
    (ℓ ≠ cfg.folds.length - 1 → Rest X (nonFinalBody X.logN cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ)
      ((pairsOf cfg).drop (ℓ + 1)) s c al rs (X.logN - al.length) sub (blOf X.logN (rateOf cfg ℓ) al)
      (leafWordsOf ℓ (foldOf cfg ℓ))) t') ∧
    (ℓ = cfg.folds.length - 1 → Rest X (finalBody cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) s c al rs
      (X.logN - al.length) sub (blOf X.logN (rateOf cfg ℓ) al) (leafWordsOf ℓ (foldOf cfg ℓ))) t') := by
  unfold Rest afterRoundsOf afterRounds at h
  simp only [hs, Model.TM.ofOption, pure_bind] at h
  exact ⟨fun hl => by simp only [hl, ↓reduceIte] at h; exact h,
    fun hl => by subst hl; simp only [↓reduceIte] at h; exact h⟩

/-- **C4's panic after `Subspace::new`** (`BoolVerdict` only). -/
theorem prest_a7 {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t' : Model.TState}
    (hs : Model.SubspaceRust.new (X.logN - al.length) = some sub)
    (h : PRest X (afterRoundsFailOf X cfg sc ℓ s c al rs) t') :
    (ℓ ≠ cfg.folds.length - 1 → PRest X (nonFinalBodyFail (nextOf X cfg sc ℓ) cfg ℓ (foldOf cfg ℓ) s c al rs
      (X.logN - al.length) sub (blOf X.logN (rateOf cfg ℓ) al) (leafWordsOf ℓ (foldOf cfg ℓ))) t') ∧
    (ℓ = cfg.folds.length - 1 → PRest X (finalBodyFail cfg (basisRust X.cs sc) ℓ (foldOf cfg ℓ) s c al rs
      (X.logN - al.length) sub (blOf X.logN (rateOf cfg ℓ) al) (leafWordsOf ℓ (foldOf cfg ℓ))) t') := by
  unfold PRest afterRoundsFailOf afterRoundsFail at h
  simp only [hs] at h
  exact ⟨fun hl => by simp only [hl, ↓reduceIte] at h; exact h,
    fun hl => by subst hl; simp only [↓reduceIte] at h; exact h⟩

/-! ## The budget (`BoolVerdict` only) -/

/-- **The budget after the subspace is within `vsoP`**: `prefixP`, the level's common part at `μ = logN - |al|` and
the growth so far. -/
theorem a7_le {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ na ng : Nat} {al : List E} (hOk : LvOk X cfg ℓ)
    (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ) (hna : na ≤ cfg.folds.sum)
    (hng : ng ≤ 2 * (cfg.folds.length - 1)) :
    prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) (X.logN - al.length) + grownP na ng ≤
      vsoP X.logN X.rate X.cs := by
  have hgr := grownP_le hna hng
  obtain ⟨hd, hr, -, hl⟩ := hOk
  have hp := prefix_levels (logN := X.logN) (cs := X.cs) hr ℓ hl
  have hge : commonP (foldOf cfg ℓ) (X.logN - al.length) ≤
      levelsP X.logN cfg X.cs ((pairsOf cfg).drop ℓ) ℓ (aBefore cfg ℓ) (prevOf X.logN cfg ℓ) := by
    rw [drop_pairs hr hl, hal]
    simp only [levelsP]
    split_ifs
    · simp only [finalP]; omega
    · simp only [nonFinalP]; omega
  simp only [vsoP, prefixP, baseP, hd, pairsOf] at hp hge ⊢
  linarith

/-- **`roundP f` with the roots' and the inverses' charges is `prefixP` plus the common part.** -/
theorem a7_eq (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) {mu : Nat} {roots : List BF64}
    (h : Model.subspaceRootsRust mu = some roots) :
    roundP X cfg ℓ (foldOf cfg ℓ) + (48 * mu + 128) + allocP (8 * roots.length) =
      prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) mu := by
  simp only [roundP, commonP, subspaceP, rootsLen_eq h, GenF.Layouts.K.byteSize, Nat.zero_mul, Nat.add_zero]
  omega

/-- **The roots' or the inverses' allocation out of room: no room for `vsoP`** (the stop's disjunct). -/
theorem a7_room {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ na ng : Nat} {al : List E} {roots : List BF64}
    {d s : Nat} (hOk : LvOk X cfg ℓ) (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ) (hna : na ≤ cfg.folds.sum)
    (hng : ng ≤ 2 * (cfg.folds.length - 1)) (h : Model.subspaceRootsRust (X.logN - al.length) = some roots)
    (hds : d + s ≤ roundP X cfg ℓ (foldOf cfg ℓ) + (48 * (X.logN - al.length) + 128) + allocP (8 * roots.length))
    (hr : ¬ Room X.env.alloc (X.τ + (d + grownP na ng)) s) :
    ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  have hb := a7_le hOk hal hna hng
  rw [← a7_eq X cfg ℓ h] at hb
  unfold Room at hr ⊢
  omega

/-! ## The cuts inside the part -/

/-- The frame slots the part writes. -/
def a7Slots : List Nat := [0x1c8, 0x160, 0x40, 0x300, 0x308, 0x310, 0x2c0, 0x2c8, 0x2d0, 0x1d0, 0x130, 0x240,
  0x248, 0x220, 0x228, 0x230, 0x138, 0x238]

/-- **C4 at `M0`**, the state the part starts from: the level's parts with the blocks in use `lv`, the allocator, the
transcript, the rounds, the counts, the rest and the panic. -/
def B7 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E) (al : List E)
    (rs : List FoldRound) (t' : Model.TState) (M0 : MachineState) (lv bRd : List Hole) : Prop :=
  LvOk X cfg ℓ ∧ (∀ g ∈ s.glued, GluedFits X cfg ℓ al g) ∧
    (∃ r0 bV bS bR bF bA bG, VFr X cfg sc r0 M0 bV bS bR bF ∧ LcAt X M0 ℓ al s.glued s.currentRoot bA bG ∧
      lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ bRd ++ X.live) ∧
      (∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ bRd, b ∉ X.live)) ∧
    (∃ g, AllocAt X.env.alloc M0 g lv) ∧ Tr X M0 t' ∧ RdAt X M0 (foldOf cfg ℓ) rs bRd ∧
    rs.length = foldOf cfg ℓ ∧ RF X cfg ℓ M0 ∧ M0.getMem (X.at_ 0x170) = BitVec.ofNat 64 al.length ∧
    M0.getMem (X.at_ 0x1d8) = BitVec.ofNat 64 (foldOf cfg ℓ) ∧ RpAt X M0 ∧
    al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧ s.glued.length = 2 * ℓ ∧
    Rest X (afterRoundsOf X cfg sc ℓ s c al rs) t' ∧ PRest X (afterRoundsFailOf X cfg sc ℓ s c al rs) t'

/-- **What the part keeps of `M0`** at `M`: a step's frame from `M0` with `lv` in use, every aligned frame slot it
does not write, the code, and the claim's high limb in `0x1c8`. -/
def W7 (X : Ctx) (c : E) (M0 : MachineState) (lv : List Hole) (M : MachineState) : Prop :=
  FrameW (StepW X.env lv (X.regs .x2)) M0 M ∧
    (∀ o, o + 8 ≤ 0x380 → o % 8 = 0 → o ∉ a7Slots → M.getMem (X.at_ o) = M0.getMem (X.at_ o)) ∧
    M.code = X.m.code ∧ M.getMem (X.at_ 0x1c8) = (Model.limbs c).2

/-- **The heap at `M`**: the blocks in use `bs` added to `lv`, the top at most `τ + δ`. -/
def H7 (X : Ctx) (lv bs : List Hole) (δ : Nat) (M : MachineState) : Prop :=
  ∃ g lv', AllocAt X.env.alloc M g lv' ∧ lv'.Perm (bs ++ lv) ∧ (∀ b ∈ bs, b ∉ lv) ∧
    g.list.hi ≤ X.τ + δ

/-- **After the roots** (label 194): the roots' `Vec` at `0x300` owning `bRt`, `μ` in `x9` and `0x160`, the roots'
count `μ + 1` in `x20`, eight times it in `x19` and `0x40`. -/
def N194 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ M0 lv bRd roots bRt, B7 X cfg sc ℓ s c al rs t' M0 lv bRd ∧ W7 X c M0 lv M ∧
    Model.subspaceRootsRust (X.logN - al.length) = some roots ∧ roots.length = X.logN - al.length + 1 ∧
    H7 X lv bRt (roundP X cfg ℓ (foldOf cfg ℓ) + grownP al.length s.glued.length +
      (48 * (X.logN - al.length) + 128))
      M ∧
    KVecAtH M (X.at_ 0x300) (roots.map BF64.toBitVec) bRt ∧ r .x2 = X.sp ∧ Kp X r ∧ r .x22 = (Model.limbs c).1 ∧
    r .x9 = BitVec.ofNat 64 (X.logN - al.length) ∧ r .x20 = BitVec.ofNat 64 roots.length ∧
    r .x19 = BitVec.ofNat 64 roots.length <<< 3 ∧
    M.getMem (X.at_ 0x160) = BitVec.ofNat 64 (X.logN - al.length) ∧ M.getMem (X.at_ 0x40) = r .x19

/-! ## The roots -/

/-- **The alphas after the rounds are within `Σ folds`.** -/
theorem a7_na {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E} (hOk : LvOk X cfg ℓ)
    (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ) : al.length ≤ cfg.folds.sum := by
  have hl := hOk.2.2.2
  have h1 : aBefore cfg ℓ + foldOf cfg ℓ = (cfg.folds.take (ℓ + 1)).sum := by
    simp only [aBefore, foldOf, List.getD_eq_getElem?_getD, Option.getD_some, List.take_add_one, List.sum_append,
      List.getElem?_eq_getElem hl, Option.toList_some, List.sum_singleton]
  have h2 : (cfg.folds.take (ℓ + 1)).sum ≤ cfg.folds.sum :=
    (List.take_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _
  omega

/-- **`μ` as the code computes it** (labels 182 to 184): `log_n - |al|`. -/
theorem mu_word {X : Ctx} {M : MachineState} {al : List E} (hf8 : M.getMem (X.at_ 0xf8) = X.regs .x12)
    (h170 : M.getMem (X.at_ 0x170) = BitVec.ofNat 64 al.length) (hle : al.length ≤ X.logN) :
    M.getMem (X.sp + 248#64) - M.getMem (X.sp + 368#64) = BitVec.ofNat 64 (X.logN - al.length) := by
  rw [show X.sp + 248#64 = X.at_ 0xf8 from rfl, show X.sp + 368#64 = X.at_ 0x170 from rfl, hf8, h170]
  have h1 : (X.regs .x12).toNat < 2 ^ 64 := BitVec.isLt _
  have h2 : X.logN = (X.regs .x12).toNat := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := al.length) (by omega),
    Nat.mod_eq_of_lt (a := X.logN - al.length) (by omega)]
  omega

/-- **`subspace_roots`' write set from the frame** (its slot at `0x300`): a step's at the entry's top. -/
theorem rootsW {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M : MachineState} {a : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.sp + 768#64)
    (hw : HeapW X.env lv [] (SretOut GenF.Layouts.Vec.byteSize) regs M a) : StepW X.env lv (X.regs .x2) a := by
  have e := Ctx.at_toNat hlo hhi (o := 0x300) (by omega)
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  unfold HeapW MayWriteH at hw
  rw [h2] at hw
  rcases hw with h | h | h | h
  · exact .inl ⟨h.1, by omega⟩
  · unfold SretOut at h
    rw [h10, show X.sp + 768#64 = X.at_ 0x300 from rfl, e] at h
    simp only [GenF.Layouts.Vec.byteSize] at h
    exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **`subspace_roots(μ)`'s result**: the roots, `μ + 1` of them, at `0x300` owning fresh `bRt`. -/
theorem roots_post {X : Ctx} {lv live' : List Hole} {τ : Nat} {regs r1 : Reg → Word} {m m1 : MachineState}
    {mu : Nat} (hmu : mu ≤ 30) (h10 : regs .x10 = X.sp + 768#64) (h11 : regs .x11 = BitVec.ofNat 64 mu)
    (h : RootsPost lv [] τ regs m r1 m1 live') :
    ∃ roots bRt, Model.subspaceRootsRust mu = some roots ∧ roots.length = mu + 1 ∧
      KVecAtH m1 (X.at_ 0x300) (roots.map BF64.toBitVec) bRt ∧ FreshH lv live' bRt ∧
      m1.getMem (X.sp + 784#64) = BitVec.ofNat 64 (mu + 1) := by
  obtain ⟨roots, hr, hl⟩ := roots_len mu
  unfold RootsPost at h
  rw [h11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hr] at h
  obtain ⟨bRt, hk, hf⟩ := h
  rw [h10] at hk
  refine ⟨roots, bRt, hr, hl, hk, hf, ?_⟩
  obtain ⟨-, -, -, -, -, -, hlen, -⟩ := hk
  simp only [GenF.Layouts.Vec.len, add_add_ofNat, List.length_map, hl] at hlen
  exact hlen

theorem st_of {X : Ctx} {lv : List Hole} {M0 M : MachineState} (hS : X.env.Static M0)
    (hk : FrameW (StepW X.env lv (X.regs .x2)) M0 M) : X.env.Static M :=
  X.env.static_frameW hS hk fun _ ha => ha.static_apart

/-- **A `Vec<K>` kept** where its header and blocks agree. -/
theorem kvec_agree {M M' : MachineState} {a : Word} {ks : List Word} {bs : List Hole} (h : KVecAtH M a ks bs)
    (hc : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap))
    (hp : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
    (hl : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len))
    (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) : KVecAtH M' a ks bs :=
  PVecAtH.agree h (by decide) hc hp hl hb fun p _ _ h2 he => by
    simp only [GenF.Layouts.K.byteSize] at h2
    exact (h2 p (by omega) (by omega)).trans he

/-- **A `Vec<K>` in a frame slot kept by a step**: its header's slots kept, its blocks in use. -/
theorem kvec_keep {X : Ctx} {g : LHeap} {lv : List Hole} {M M' : MachineState} {o : Nat} {ks : List Word}
    {bs : List Hole} (hAt : AllocAt X.env.alloc M g lv) (hlo : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat)
    (hk : FrameW (StepW X.env lv (X.regs .x2)) M M') (hsub : ∀ b ∈ bs, b ∈ lv)
    (hs : ∀ k ∈ [0, 8, 16], M'.getMem (X.at_ (o + k)) = M.getMem (X.at_ (o + k)))
    (h : KVecAtH M (X.at_ o) ks bs) : KVecAtH M' (X.at_ o) ks bs := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  refine kvec_agree h ?_ ?_ ?_ fun b hb => blk_agree hAt hlo hk (hsub b hb) <;>
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, Ctx.at_add]
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2

/-- **`N194` from the state after the roots' call and the stores** of labels 189 to 192. -/
theorem n194_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {t' : Model.TState} {r1 r' regs : Reg → Word} {M m1 : MachineState}
    {lv bRd : List Hole} {g : LHeap} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000) (hB : B7 X cfg sc ℓ s c al rs t' M lv bRd)
    (hAt : AllocAt X.env.alloc M g lv)
    (hhi : g.list.hi ≤ X.τ + (roundP X cfg ℓ (foldOf cfg ℓ) + grownP al.length s.glued.length))
    (hw9 : M.getMem (X.sp + 248#64) - M.getMem (X.sp + 368#64) = BitVec.ofNat 64 (X.logN - al.length))
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.sp + 768#64)
    (h11 : regs .x11 = M.getMem (X.sp + 248#64) - M.getMem (X.sp + 368#64))
    (hk : ∀ a, ¬ HeapW X.env lv [] (SretOut GenF.Layouts.Vec.byteSize) regs
      (M.setMem (X.sp + 456#64) (Model.limbs c).2) a →
      m1.getMem a = (M.setMem (X.sp + 456#64) (Model.limbs c).2).getMem a)
    (hc : m1.code = (M.setMem (X.sp + 456#64) (Model.limbs c).2).code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + (roundP X cfg ℓ (foldOf cfg ℓ) + grownP al.length s.glued.length))
        (rootsP regs (M.setMem (X.sp + 456#64) (Model.limbs c).2)) live' ∧
      RootsPost lv [] (X.τ + (roundP X cfg ℓ (foldOf cfg ℓ) + grownP al.length s.glued.length)) regs
        (M.setMem (X.sp + 456#64) (Model.limbs c).2) r1 m1 live')
    (r2 : r' .x2 = X.sp) (rK : Kp X r') (r22 : r' .x22 = (Model.limbs c).1)
    (r9 : r' .x9 = M.getMem (X.sp + 248#64) - M.getMem (X.sp + 368#64))
    (r20 : r' .x20 = m1.getMem (X.sp + 784#64)) (r19 : r' .x19 = m1.getMem (X.sp + 784#64) <<< 3) :
    N194 X cfg sc ℓ s c al rs t' r' ((m1.setMem (X.sp + 352#64) (M.getMem (X.sp + 248#64) -
      M.getMem (X.sp + 368#64))).setMem (X.sp + 64#64) (m1.getMem (X.sp + 784#64) <<< 3)) := by
  have hB' := hB
  obtain ⟨hOk, -, ⟨r0, bV, bS, bR, bF, bA, bG, hV, -, -, -⟩, -, -, -, -, -, h170, -, -, hal, -, -⟩ := hB'
  have hFr := hV.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hle := (foldsSum_le hOk)
  have hna := a7_na hOk hal
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have e : ∀ k, k < 0x380 → (X.sp + BitVec.ofNat 64 k).toNat = X.sp.toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have hst : ∀ o, o < 0x380 → StepW X.env lv (X.regs .x2) (X.sp + BitVec.ofNat 64 o) := fun o ho =>
    StepW.stack (by rw [e o ho]; omega) (by rw [e o ho]; omega)
  obtain ⟨h', live', hA', hpr, hm⟩ := hpost
  have hmu : X.logN - al.length ≤ 30 := by omega
  obtain ⟨roots, bRt, hr, hrl, hkv, ⟨hperm', hfr'⟩, h784⟩ :=
    roots_post (X := X) hmu h10 (h11.trans hw9) hm
  have hkW : FrameW (StepW X.env lv (X.regs .x2)) (M.setMem (X.sp + 456#64) (Model.limbs c).2) m1 := fun a ha =>
    hk a fun hw => ha (rootsW hlo hhi2 h2 h10 hw)
  have hk1 : FrameW (StepW X.env lv (X.regs .x2)) M m1 :=
    ((FrameW.refl _ M).setMem (hst 456 (by omega))).trans hkW fun _ h => h
  have hk2 : FrameW (StepW X.env live' (X.regs .x2)) m1 ((m1.setMem (X.sp + 352#64) (M.getMem (X.sp + 248#64) -
      M.getMem (X.sp + 368#64))).setMem (X.sp + 64#64) (m1.getMem (X.sp + 784#64) <<< 3)) :=
    (((FrameW.refl _ m1).setMem (StepW.stack (by rw [e 352 (by omega)]; omega)
        (by rw [e 352 (by omega)]; omega))).setMem
      (StepW.stack (by rw [e 64 (by omega)]; omega) (by rw [e 64 (by omega)]; omega)))
  have hlv : ∀ b ∈ lv, b ∈ live' := fun b hb => hperm'.symm.subset (List.mem_append_right _ hb)
  have hm2 : ∀ o, o + 8 ≤ 0x380 → o ≠ 0x160 → o ≠ 0x40 →
      ((m1.setMem (X.sp + 352#64) (M.getMem (X.sp + 248#64) - M.getMem (X.sp + 368#64))).setMem (X.sp + 64#64)
        (m1.getMem (X.sp + 784#64) <<< 3)).getMem (X.at_ o) = m1.getMem (X.at_ o) := fun o ho h1 h2 => by
    simp only [Ctx.at_]
    rw [sm_off (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega)]
  have hm1 : ∀ o, o + 8 ≤ 0x380 → (o + 8 ≤ 0x300 ∨ 0x318 ≤ o) →
      m1.getMem (X.at_ o) = (M.setMem (X.sp + 456#64) (Model.limbs c).2).getMem (X.at_ o) := fun o ho hs => by
    refine slot_kept hlo hhi2 hk h2 (by omega) ?_
    have eo := Ctx.at_toNat hlo hhi2 (o := o) (by omega)
    have e3 := Ctx.at_toNat hlo hhi2 (o := 0x300) (by omega)
    unfold SretOut
    rw [h10, show X.sp + 768#64 = X.at_ 0x300 from rfl, e3, eo]
    simp only [GenF.Layouts.Vec.byteSize]
    omega
  refine ⟨M, lv, bRd, roots, bRt, hB, ⟨?_, fun o ho h8 hno => ?_, ?_, ?_⟩, hr, hrl,
    ⟨h', live', ?_, hperm', hfr', ?_⟩,
    ?_, r2, rK, r22, r9.trans hw9, r20.trans (by rw [h784, hrl]), by rw [r19, h784, hrl], ?_, ?_⟩
  · exact hk1.trans hk2 fun a ha => ha.mono hlv le_rfl
  · simp only [a7Slots, List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
    rw [hm2 o ho hno.2.1 hno.2.2.1, hm1 o ho (by omega)]
    simp only [Ctx.at_]
    rw [sm_off (by omega) (by omega) hno.1]
  · simp only [MachineState.code_setMem]; rw [hc]; simp only [MachineState.code_setMem]; exact hcode
  · rw [hm2 _ (by omega) (by omega) (by omega), hm1 _ (by omega) (by omega)]
    simp only [Ctx.at_]
    rw [MachineState.getMem_setMem_eq]
  · refine Auto.allocAt_setMem (Auto.allocAt_setMem hA' (keepA_out hA'.1 ?_)) (keepA_out hA'.1 ?_) <;>
      simp only [e 352 (by omega), e 64 (by omega)] <;> omega
  · have := hi_post hAt.1 hhi hA'.1 hpr hok.2.1
    simp only [rootsP, h11, hw9, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  · refine kvec_keep hA' hlo' hk2 (fun b hb => hperm'.symm.subset (List.mem_append_left _ hb)) ?_ hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hm2 _ (by omega) (by omega) (by omega), hm2 _ (by omega) (by omega) (by omega),
      hm2 _ (by omega) (by omega) (by omega)⟩
  · simp only [Ctx.at_]
    rw [sm_off (by omega) (by omega) (by omega), MachineState.getMem_setMem_eq, hw9]
  · simp only [Ctx.at_]
    rw [MachineState.getMem_setMem_eq, r19]

/-- **The roots' count is never zero** (label 193's branch to 594 is not taken). -/
theorem roots_ne {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E} {lv live' : List Hole} {τ : Nat}
    {regs r1 : Reg → Word} {m m1 : MachineState} (hOk : LvOk X cfg ℓ)
    (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ) (h10 : regs .x10 = X.sp + 768#64)
    (h11 : regs .x11 = BitVec.ofNat 64 (X.logN - al.length)) (h : RootsPost lv [] τ regs m r1 m1 live')
    (hz : m1.getMem (X.sp + 784#64) = 0#64) : False := by
  have hle := foldsSum_le hOk
  have hna := a7_na hOk hal
  obtain ⟨-, -, -, -, -, -, h784⟩ := roots_post (X := X) (by omega) h10 h11 h
  rw [hz] at h784
  have := congrArg BitVec.toNat h784
  simp only [BitVec.toNat_ofNat] at this
  omega

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

-- The symbolic run through `subspace_roots`' contract at the call.
set_option rv_sym.heap true in
/-- **`subspace_roots(μ)`** (labels 181 to 193): to `N194`; its stop to `Stops`. -/
theorem a7_r1 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs (hH : Hyp env p i L n need X Q ret top)
    (k194 : ∀ t' r M, N194 X cfg sc ℓ s c al rs t' r M → AtV p i Q ret top rest 388 r M) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) (hC : C4At X cfg sc ℓ s c al rs t' r M) :
    AtV p i Q ret top rest 362 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨⟨bRd, ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, hfr, hhi⟩, hTr⟩, hRd⟩,
    hrl, hRF,
    ⟨k23, k24, k25⟩, ⟨e22, e20⟩, h170, h1d8, -, hRp, hal, hgl, hRest⟩ := hC
  have hB : B7 X cfg sc ℓ s c al rs t' M lv bRd :=
    ⟨hOk, hG, ⟨r, bV, bS, bR, bF, bA, bG, hV, hLc, hperm, hfr⟩, ⟨g, hAt⟩, hTr, hRd, hrl, hRF, h170, h1d8, hRp,
      hal,
      hgl, hRest⟩
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env top M := hW.after hcode
  have hle := foldsSum_le hOk
  have hna := a7_na hOk hal
  have hw9 := mu_word hV.2.1.1.2.1 h170 (by omega)
  obtain ⟨roots, hr, hrl'⟩ := roots_len (X.logN - al.length)
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  have e456 : (X.sp + 456#64).toNat = X.sp.toNat + 456 := toNat_add_ofNat (by omega)
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e22 e20))))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [388, 1188] with [hL]
    using [F.hRoots lv [] (X.τ + (roundP X cfg ℓ (foldOf cfg ℓ) + grownP al.length s.glued.length))]
  · exact ⟨g, Auto.allocAt_setMem hAt (keepA_out hAt.1 ⟨by omega, by omega⟩), by simp, by simpa using hhi⟩
  · intro fr st r' m' ⟨h10, hs⟩ ha
    simp only [rootsP, updReg_apply, reduceCtorEq, ite_false, Tactic.rf, hw9, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show X.logN - al.length < 2 ^ 64 by omega)] at hs
    refine hS fr st r' m' ⟨h10, .inl (a7_room hOk hal (hal ▸ hna) (a3_ng hOk hgl) hr ?_ hs)⟩ ha
    rw [hrl']
    simp only [allocP]
    omega
  · exact absurd hc (fun hz => roots_ne hOk hal rfl
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact hw9)
    (hret1_16.choose_spec.choose_spec.2.2) hz)
  · exact k194 _ _ _ (n194_of hlo hhi2 hB hAt (by simpa using hhi) hw9 rfl rfl rfl hret1_14 hret1_17 hret1_16
      (Tactic.rf_get_x2 ..) ⟨Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..⟩
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x19 ..))

/-! ## The inverses -/

/-- **The heap with the inverses' block** `bQ` in use besides the roots' `bRt` and `lv`, the top at most
`τ + δ`. -/
def Q7 (X : Ctx) (lv bRt : List Hole) (bQ : Hole) (δ : Nat) (M : MachineState) : Prop :=
  ∃ g lv1, AllocAt X.env.alloc M g (bQ :: lv1) ∧ lv1.Perm (bRt ++ lv) ∧ bQ ∉ lv1 ∧
    (∀ b ∈ bRt, b ∉ lv) ∧
    g.list.hi ≤ X.τ + δ

/-- **The inverses' loop head** (label 211) with `k + 1` roots left: the inverses' buffer at `q` with the first `j`
written, the roots' pointer plus `8 j` in `x8`, its end in `x9`, `q + 8 j` in `x18`. -/
def I7 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (t' : Model.TState) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ j M0 lv bRd roots bRt q, j + k + 1 = roots.length ∧ B7 X cfg sc ℓ s c al rs t' M0 lv bRd ∧
    W7 X c M0 lv M ∧
    Model.subspaceRootsRust (X.logN - al.length) = some roots ∧ roots.length = X.logN - al.length + 1 ∧
    Q7 X lv bRt ⟨q, alignSize (8 * roots.length)⟩
      (roundP X cfg ℓ (foldOf cfg ℓ) + grownP al.length s.glued.length + (48 * (X.logN - al.length) + 128) +
        alignSize (8 * roots.length)) M ∧
    KVecAtH M (X.at_ 0x300) (roots.map BF64.toBitVec) bRt ∧
    X.env.alloc.bottom ≤ q ∧ q + alignSize (8 * roots.length) ≤ X.env.alloc.top ∧ q % 8 = 0 ∧
    (∀ i, i < j → M.getMem (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * i)) = Model.kInv (roots.getD i 0).toBitVec) ∧
    r .x2 = X.sp ∧ Kp X r ∧ r .x22 = (Model.limbs c).1 ∧ r .x20 = BitVec.ofNat 64 roots.length ∧
    r .x19 = BitVec.ofNat 64 roots.length <<< 3 ∧ r .x21 = BitVec.ofNat 64 q ∧
    r .x8 = M.getMem (X.at_ 0x308) + BitVec.ofNat 64 (8 * j) ∧
    r .x9 = M.getMem (X.at_ 0x308) + BitVec.ofNat 64 (8 * roots.length) ∧
    r .x18 = BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * j) ∧
    M.getMem (X.at_ 0x160) = BitVec.ofNat 64 (X.logN - al.length) ∧
    M.getMem (X.at_ 0x40) = BitVec.ofNat 64 roots.length <<< 3

/-- **The inverses' loop exit** (label 218): every inverse written. -/
def E7 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ M0 lv bRd roots bRt q, B7 X cfg sc ℓ s c al rs t' M0 lv bRd ∧ W7 X c M0 lv M ∧
    Model.subspaceRootsRust (X.logN - al.length) = some roots ∧ roots.length = X.logN - al.length + 1 ∧
    Q7 X lv bRt ⟨q, alignSize (8 * roots.length)⟩
      (roundP X cfg ℓ (foldOf cfg ℓ) + grownP al.length s.glued.length + (48 * (X.logN - al.length) + 128) +
        alignSize (8 * roots.length)) M ∧
    KVecAtH M (X.at_ 0x300) (roots.map BF64.toBitVec) bRt ∧
    X.env.alloc.bottom ≤ q ∧ q + alignSize (8 * roots.length) ≤ X.env.alloc.top ∧ q % 8 = 0 ∧
    (∀ i, i < roots.length →
      M.getMem (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * i)) = Model.kInv (roots.getD i 0).toBitVec) ∧
    r .x2 = X.sp ∧ Kp X r ∧ r .x22 = (Model.limbs c).1 ∧ r .x20 = BitVec.ofNat 64 roots.length ∧
    r .x21 = BitVec.ofNat 64 q ∧
    M.getMem (X.at_ 0x160) = BitVec.ofNat 64 (X.logN - al.length) ∧
    M.getMem (X.at_ 0x40) = BitVec.ofNat 64 roots.length <<< 3

theorem shl3 {n : Nat} (h : n < 2 ^ 60) : (BitVec.ofNat 64 n <<< 3).toNat = 8 * n := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
  omega

/-- **The inverses' allocation failed: no room for `vsoP`** (the stop's disjunct). -/
theorem a7_stop {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E} {gl : List Model.GluedClaimRust}
    {roots : List BF64} {g : LHeap} {lv : List Hole} (hOk : LvOk X cfg ℓ)
    (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ) (hgl : gl.length = 2 * ℓ)
    (hr : Model.subspaceRootsRust (X.logN - al.length) = some roots) (hg : GhostOk X.env.alloc g lv)
    (hhi : g.list.hi ≤ X.τ + (roundP X cfg ℓ (foldOf cfg ℓ) + grownP al.length gl.length +
      (48 * (X.logN - al.length) + 128)))
    (hn : galloc g (8 * roots.length) 8 = none) : ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  intro hR
  refine galloc_none_not_room hg hhi ⟨1, rfl⟩ hn ?_
  have hb := a7_le hOk hal (a7_na hOk hal) (a3_ng hOk hgl)
  rw [← a7_eq X cfg ℓ hr] at hb
  obtain ⟨r0, hr0, hl⟩ := roots_len (X.logN - al.length)
  rw [hr] at hr0
  cases hr0
  unfold Room at hR ⊢
  simp only [allocP] at hb
  split_ifs at hb <;> omega

/-- **What the inverses' allocation kept of the frame**: every slot but the result's three words. -/
theorem m1_slot7 {env : EnvH} {lv : List Hole} {sp : Word} {m1 Mp : MachineState}
    (hlim : env.stackLimit.toNat ≤ sp.toNat) (hs : sp.toNat + 0x380 < 2 ^ 64)
    (h1 : env.alloc.heap + env.alloc.statSize ≤ env.stackLimit.toNat) (h3 : env.alloc.top ≤ env.stackLimit.toNat)
    (h : ∀ a, ¬(StepW env lv sp a ∨ a = sp + 704#64 ∨ a = sp + 704#64 + 8 ∨ a = sp + 704#64 + 16) →
      m1.getMem a = Mp.getMem a)
    {o : Nat} (ho : o + 8 ≤ 0x380) (h704 : o ≠ 704) (h712 : o ≠ 712) (h720 : o ≠ 720) :
    m1.getMem (sp + BitVec.ofNat 64 o) = Mp.getMem (sp + BitVec.ofNat 64 o) := by
  have e : ∀ k, k < 0x380 → (sp + BitVec.ofNat 64 k).toNat = sp.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have eo := e o (by omega)
  have e5 := e 704 (by omega)
  refine h _ fun hw => ?_
  rcases hw with hw | hw | hw | hw
  · unfold StepW MayWriteH at hw
    rcases hw with h | h | h | ⟨h, h', -⟩ <;> omega
  · have := congrArg BitVec.toNat hw; omega
  · rw [BitVec.add_assoc, show (704#64 + 8 : Word) = BitVec.ofNat 64 712 by decide] at hw
    have := congrArg BitVec.toNat hw; rw [eo, e 712 (by omega)] at this; omega
  · rw [BitVec.add_assoc, show (704#64 + 16 : Word) = BitVec.ofNat 64 720 by decide] at hw
    have := congrArg BitVec.toNat hw; rw [eo, e 720 (by omega)] at this; omega

theorem shl3_eq {n : Nat} (h : n < 2 ^ 60) : BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) :=
  BitVec.eq_of_toNat_eq (by rw [shl3 h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])

/-- **The loop's head at the first root** from the state after the allocation and the `used` store. -/
theorem i7_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {t' : Model.TState} {r' : Reg → Word} {M M0 m1 : MachineState}
    {lv bRd bRt lv1 : List Hole} {roots : List BF64} {g1 g2 : LHeap} {q : Nat}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hB : B7 X cfg sc ℓ s c al rs t' M0 lv bRd) (hW7 : W7 X c M0 lv M)
    (hr : Model.subspaceRootsRust (X.logN - al.length) = some roots) (hrl : roots.length = X.logN - al.length + 1)
    (hAt : AllocAt X.env.alloc M g1 lv1) (hperm : lv1.Perm (bRt ++ lv)) (hfr : ∀ b ∈ bRt, b ∉ lv)
    (hkv : KVecAtH M (X.at_ 0x300) (roots.map BF64.toBitVec) bRt)
    (h160 : M.getMem (X.at_ 0x160) = BitVec.ofNat 64 (X.logN - al.length))
    (h40 : M.getMem (X.at_ 0x40) = BitVec.ofNat 64 roots.length <<< 3)
    (hk : ∀ a, ¬(StepW X.env lv1 X.sp a ∨ a = X.sp + 704#64 ∨ a = X.sp + 704#64 + 8 ∨
      a = X.sp + 704#64 + 16) →
      m1.getMem a = M.getMem a) (hc : m1.code = M.code)
    (hN : AllocNew X.env g1 lv1 (X.τ + (roundP X cfg ℓ (foldOf cfg ℓ) + grownP al.length s.glued.length +
      (48 * (X.logN - al.length) + 128))) (8 * roots.length) 8 q g2
      (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap)
        (m1.getMem (BitVec.ofNat 64 X.env.alloc.heap) + m1.getMem (X.sp + 720#64))))
    (hq : m1.getMem (X.sp + 704#64) = BitVec.ofNat 64 q)
    (r2 : r' .x2 = X.sp) (rK : Kp X r') (r22 : r' .x22 = (Model.limbs c).1)
    (r20 : r' .x20 = BitVec.ofNat 64 roots.length) (r19 : r' .x19 = BitVec.ofNat 64 roots.length <<< 3)
    (r21 : r' .x21 = m1.getMem (X.sp + 704#64)) (r8 : r' .x8 = M.getMem (X.sp + 776#64))
    (r9 : r' .x9 = M.getMem (X.sp + 776#64) + BitVec.ofNat 64 roots.length <<< 3)
    (r18 : r' .x18 = m1.getMem (X.sp + 704#64)) :
    I7 X cfg sc ℓ s c al rs t' (roots.length - 1) r' (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap)
      (m1.getMem (BitVec.ofNat 64 X.env.alloc.heap) + m1.getMem (X.sp + 720#64))) := by
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hle : X.logN ≤ 30 := (foldsSum_le hB.1).2.2
  have i2 := (imgFacts hae).2.1
  have hlv : ∀ b ∈ lv, b ∈ lv1 := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hA8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap :=
    BitVec.toNat_ofNat .. ▸ Nat.mod_eq_of_lt (by omega)
  have e : ∀ k, k < 0x380 → (X.sp + BitVec.ofNat 64 k).toNat = X.sp.toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have hst : ∀ o, o < 0x380 → StepW X.env lv1 (X.regs .x2) (X.sp + BitVec.ofNat 64 o) := fun o ho =>
    StepW.stack (by rw [e o ho]; omega) (by rw [e o ho]; omega)
  have hkM : FrameW (StepW X.env lv1 (X.regs .x2)) M (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap)
      (m1.getMem (BitVec.ofNat 64 X.env.alloc.heap) + m1.getMem (X.sp + 720#64))) := by
    refine (FrameW.trans (FrameW.refl _ M) hk fun a h => ?_).setMem
      (StepW.static (by rw [hA8]) (by rw [hA8]; omega))
    rcases h with h | rfl | rfl | rfl
    · exact h.mono (fun b hb => hb) (by omega)
    · exact hst 704 (by omega)
    · rw [BitVec.add_assoc]; exact hst 712 (by omega)
    · rw [BitVec.add_assoc]; exact hst 720 (by omega)
  have nA : ∀ o, o < 0x380 → X.sp + BitVec.ofNat 64 o ≠ BitVec.ofNat 64 X.env.alloc.heap := fun o ho h => by
    have := congrArg BitVec.toNat h; rw [e o ho, hA8] at this; omega
  have hm : ∀ o, o + 8 ≤ 0x380 → o ≠ 704 → o ≠ 712 → o ≠ 720 →
      (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) (m1.getMem (BitVec.ofNat 64 X.env.alloc.heap) +
        m1.getMem (X.sp + 720#64))).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho a b c => by
    simp only [Ctx.at_]
    rw [MachineState.getMem_setMem_ne (nA o (by omega))]
    exact m1_slot7 (by omega) (by omega) hss (by omega) hk ho a b c
  have hn60 : roots.length < 2 ^ 60 := by omega
  have e776 : M.getMem (X.sp + 776#64) = M.getMem (X.at_ 0x308) := rfl
  refine ⟨0, M0, lv, bRd, roots, bRt, q, by omega, hB, ⟨hW7.1.trans hkM fun a ha => ha.mono hlv le_rfl,
    fun o ho h8 hno => ?_, ?_, ?_⟩, hr, hrl, ⟨g2, lv1, hN.mem, hperm, hN.fresh, hfr, ?_⟩, ?_, hN.lo,
    by have := hN.hi; omega, hN.al8, fun i hi => absurd hi (by omega), r2, rK, r22, r20, r19, r21.trans hq, ?_, ?_,
    by rw [r18, hq]; simp, ?_, ?_⟩
  · simp only [a7Slots, List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
    rw [hm o ho (by omega) (by omega) (by omega)]
    exact hW7.2.1 o ho h8 (by simp [a7Slots]; omega)
  · simp only [MachineState.code_setMem]; rw [hc]; exact hW7.2.2.1
  · rw [hm _ (by omega) (by omega) (by omega) (by omega)]; exact hW7.2.2.2
  · have := hN.top; omega
  · refine kvec_keep hAt hlo' hkM (fun b hb => hperm.symm.subset (List.mem_append_left _ hb)) ?_ hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hm _ (by omega) (by omega) (by omega) (by omega), hm _ (by omega) (by omega) (by omega) (by omega),
      hm _ (by omega) (by omega) (by omega) (by omega)⟩
  · rw [r8, e776, hm _ (by omega) (by omega) (by omega) (by omega)]; simp
  · rw [r9, e776, hm _ (by omega) (by omega) (by omega) (by omega), shl3_eq hn60]
  · rw [hm _ (by omega) (by omega) (by omega) (by omega)]; exact h160
  · rw [hm _ (by omega) (by omega) (by omega) (by omega)]; exact h40

-- The symbolic run through the inverses' allocation.
set_option rv_sym.heap true in
/-- **The inverses' buffer** (labels 194 to 210): to the loop's head; the allocation's failure to `Stops`. -/
theorem a7_r2 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs (hH : Hyp env p i L n need X Q ret top)
    (k211 : ∀ t' k r M, I7 X cfg sc ℓ s c al rs t' k r M → AtV p i Q ret top rest 422 r M) (t' : Model.TState)
    (r : Reg → Word) (M : MachineState) (hN : N194 X cfg sc ℓ s c al rs t' r M) :
    AtV p i Q ret top rest 388 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨M0, lv, bRd, roots, bRt, hB, hW7, hr, hrl, ⟨g1, lv1, hAt, hperm, hfr, hhi⟩, hkv, h2,
    ⟨k23, k24, k25⟩, e22, e9, e20, e19, h160, h40⟩ := hN
  have hcode : M.code = X.m.code := hW7.2.2.1
  have hS0 : X.env.Static M0 := by
    obtain ⟨_, _, ⟨_, _, _, _, _, _, _, hV0, _⟩, _⟩ := hB
    exact hV0.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hOk := hB.1
  have hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ := hB.2.2.2.2.2.2.2.2.2.2.2.1
  have hgl : s.glued.length = 2 * ℓ := hB.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSt : X.env.Static M := st_of hS0 hW7.1
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have hA8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by rw [hae]; rfl
  have ha := F.hA.site hae (g := g1) (lv := lv1) hhi hA8
  have hH := F.hH
  have hAS := AllocAtS.intro hAt
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hWM
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e22 (And.intro e9
    (And.intro e20 e19))))))
  unfold AtV
  rv_introT hR
  have hle := foldsSum_le hOk
  have hn60 : roots.length < 2 ^ 60 := by omega
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have e : ∀ k, k < 0x380 → (X.sp + BitVec.ofNat 64 k).toNat = X.sp.toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have e712 : (X.sp + 712#64).toNat = (X.sp + 704#64).toNat + 8 := by rw [e 712 (by omega), e 704 (by omega)]
  have e720 : (X.sp + 720#64).toNat = (X.sp + 704#64).toNat + 16 := by rw [e 720 (by omega), e 704 (by omega)]
  rv_symTH hp stop [422] with [hL] using [ha, hH]
  · rw [shl3 hn60]; simp only [show (8#64 : Word).toNat = 8 from rfl]; omega
  · rw [shl3 hn60, show (8#64 : Word).toNat = 8 from rfl] at hret1_16
    obtain ⟨q, g', hA⟩ := AffNew.of_ne hret1_16 e712 hc
    have hD := hA.done (X.sp + 720#64) e720
    have hq64 : q < 2 ^ 64 := by have := hD.hi; have := le_alignSize (8 * roots.length); omega
    have hq : m1.getMem (X.sp + 704#64) = BitVec.ofNat 64 q :=
      BitVec.eq_of_toNat_eq (by rw [hA.ptr _ rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq64])
    exact k211 _ _ _ _ (i7_of hlo hhi2 hae hB hW7 hr hrl hAt hperm hfr hkv h160 (h40.trans e19) hret1_14 hret1_17 hD hq
      (Tactic.rf_get_x2 ..) ⟨Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..⟩
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..))
  · rw [shl3 hn60, show (8#64 : Word).toNat = 8 from rfl] at hret1_16
    intro fr st r' m' h10 ha'
    exact hS fr st r' m' ⟨h10, .inl (a7_stop hOk hal hgl hr hAt.1 hhi
      (AffErr.of_eq hret1_16 (w := X.sp + 712#64) e712 hc))⟩ ha'


/-- **A nonempty `Vec<K>`'s buffer**: its pointer 8-aligned in the heap, its elements read. -/
theorem kvec_elem {X : Ctx} {M : MachineState} {a : Word} {ks : List Word} {bs lv : List Hole} {g : LHeap}
    (hA : AllocAt X.env.alloc M g lv) (hsub : ∀ b ∈ bs, b ∈ lv) (hk : KVecAtH M a ks bs) (hne : 0 < ks.length) :
    (M.getMem (a + 8#64)).toNat % 8 = 0 ∧ X.env.alloc.bottom ≤ (M.getMem (a + 8#64)).toNat ∧
      (M.getMem (a + 8#64)).toNat + 8 * ks.length ≤ X.env.alloc.top ∧
      ∀ j (hj : j < ks.length), M.getMem (M.getMem (a + 8#64) + BitVec.ofNat 64 (8 * j)) = ks[j] := by
  obtain ⟨cap, ptr, buf, ebs, -, hptr, -, hle, -, -, hbuf, hebl, he, rfl⟩ := hk
  simp only [GenF.Layouts.Vec.ptr] at hptr
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hptr]
  simp only [GenF.Layouts.K.byteSize] at hbuf he
  refine ⟨?_, ?_, ?_, fun j hj => (he j hj (by rw [hebl]; exact hj)).1⟩ <;>
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, ha, hs⟩
  all_goals first
    | omega
    | have hm := hA.1.2.2.1.block b (hsub b (by simp))
      have e1 := hA.1.1
      have e2 := hA.1.2.1
      have := le_alignSize (8 * cap)
      simp only [Hole.stop] at hm
      omega

theorem fwd8 (q : Word) (j : Nat) : q + BitVec.ofNat 64 (8 * j) + 8#64 = q + BitVec.ofNat 64 (8 * (j + 1)) := by
  rw [show 8 * (j + 1) = 8 * j + 8 by omega, BitVec.ofNat_add, BitVec.add_assoc]

theorem fwd8_exit {q : Word} {j n : Nat} (hn : q.toNat + 8 * n < 2 ^ 64) (hj : j < n) :
    q + BitVec.ofNat 64 (8 * j) + 8#64 = q + BitVec.ofNat 64 (8 * n) ↔ j + 1 = n := by
  rw [fwd8, BitVec.add_right_inj, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- **One inverse's step on memory** (labels 211 to 215): `K::inv`'s stack, then the store at `q + 8 j`, keep the
part's frame, the heap, the roots and the inverses so far, and add the `j`-th. -/
theorem a7_stepM {X : Ctx} {c : E} {M0 M m1 : MachineState} {lv lv1 bRt : List Hole} {g : LHeap}
    {roots : List BF64} {q j : Nat} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000) (hW7 : W7 X c M0 lv M)
    (hAt : AllocAt X.env.alloc M g (⟨q, alignSize (8 * roots.length)⟩ :: lv1)) (hperm : lv1.Perm (bRt ++ lv))
    (hQ : (⟨q, alignSize (8 * roots.length)⟩ : Hole) ∉ lv1)
    (hkv : KVecAtH M (X.at_ 0x300) (roots.map BF64.toBitVec) bRt) (hqlo : X.env.alloc.bottom ≤ q)
    (hqhi : q + alignSize (8 * roots.length) ≤ X.env.alloc.top) (hq8 : q % 8 = 0) (hj : j < roots.length)
    (hinv : ∀ i, i < j → M.getMem (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * i)) =
      Model.kInv (roots.getD i 0).toBitVec)
    (hv : M.getMem (M.getMem (X.at_ 0x308) + BitVec.ofNat 64 (8 * j)) = (roots.map BF64.toBitVec)[j]'(by simpa))
    (hk : ∀ a, ¬ StackW X.env X.sp (fun _ => False) a → m1.getMem a = M.getMem a) (hc : m1.code = M.code) :
    W7 X c M0 lv (m1.setMem (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * j))
        (Model.kInv (M.getMem (M.getMem (X.at_ 0x308) + BitVec.ofNat 64 (8 * j))))) ∧
      AllocAt X.env.alloc (m1.setMem (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * j))
        (Model.kInv (M.getMem (M.getMem (X.at_ 0x308) + BitVec.ofNat 64 (8 * j)))))
        g (⟨q, alignSize (8 * roots.length)⟩ :: lv1) ∧
      KVecAtH (m1.setMem (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * j))
        (Model.kInv (M.getMem (M.getMem (X.at_ 0x308) + BitVec.ofNat 64 (8 * j)))))
        (X.at_ 0x300) (roots.map BF64.toBitVec) bRt ∧
      (∀ i, i < j + 1 → (m1.setMem (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * j))
        (Model.kInv (M.getMem (M.getMem (X.at_ 0x308) + BitVec.ofNat 64 (8 * j))))).getMem
        (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * i)) = Model.kInv (roots.getD i 0).toBitVec) ∧
      ∀ o, o + 8 ≤ 0x380 → (m1.setMem (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * j))
        (Model.kInv (M.getMem (M.getMem (X.at_ 0x308) + BitVec.ofNat 64 (8 * j))))).getMem (X.at_ o) =
        M.getMem (X.at_ o) := by
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hal8 := le_alignSize (8 * roots.length)
  have hqn : ∀ i, i < roots.length → (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * i)).toNat = q + 8 * i
      := fun i hi => by
    rw [toNat_add_ofNat] <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hqj := hqn j hj
  have hcan := hAt.1.2.2.1
  have hbQ : (⟨q, alignSize (8 * roots.length)⟩ : Hole).Mem (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * j)).toNat
      := by
    simp only [Hole.Mem, Hole.stop]; omega
  have hnot : ∀ b ∈ lv1, ¬ b.Mem (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * j)).toNat := fun b hb hm =>
    hQ (hcan.eq_of_mem (List.mem_append_right _ (List.mem_cons_self ..))
      (List.mem_append_right _ (List.mem_cons_of_mem _ hb)) hbQ hm ▸ hb)
  have hst : ∀ o, o < 0x380 → ¬ StackW X.env X.sp (fun _ => False) (X.at_ o) := fun o ho h => by
    have e := Ctx.at_toNat hlo hhi2 ho
    rcases h with ⟨-, h⟩ | h
    · omega
    · exact h
  have hne : ∀ o, o < 0x380 → X.at_ o ≠ BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * j) := fun o ho h => by
    have e := Ctx.at_toNat hlo hhi2 ho
    rw [h, hqj] at e
    omega
  have hs : ∀ o, o + 8 ≤ 0x380 → (m1.setMem (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * j))
      (Model.kInv (M.getMem (M.getMem (X.at_ 0x308) + BitVec.ofNat 64 (8 * j))))).getMem (X.at_ o) =
      M.getMem (X.at_ o) := fun o ho => by
    rw [MachineState.getMem_setMem_ne (hne o (by omega)), hk _ (hst o (by omega))]
  have hheap : ∀ x : Word, x.toNat < X.env.alloc.top → m1.getMem x = M.getMem x := fun x hx =>
    hk x fun h => by rcases h with ⟨h, -⟩ | h <;> [omega; exact h]
  have hkM : FrameW (fun a => StackW X.env X.sp (fun _ => False) a ∨ a = BitVec.ofNat 64 q +
      BitVec.ofNat 64 (8 * j)) M (m1.setMem (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * j))
      (Model.kInv (M.getMem (M.getMem (X.at_ 0x308) + BitVec.ofNat 64 (8 * j))))) :=
    ((FrameW.refl _ M).trans hk fun a h => .inl h).setMem (.inr rfl)
  refine ⟨⟨hW7.1.trans hkM fun a ha => ?_, fun o ho h8 hno => (hs o ho).trans (hW7.2.1 o ho h8 hno), ?_,
    (hs _ (by omega)).trans hW7.2.2.2⟩, Auto.allocAt_frame hAt hkM fun a ha => ?_, ?_, fun i hi => ?_, hs⟩
  · rcases ha with (⟨h1, h2⟩ | h) | rfl
    · exact StepW.stack h1 (by omega)
    · exact h.elim
    · exact StepW.free (by rw [hqj]; omega) (by rw [hqj]; omega) fun b hb =>
        hnot b (hperm.symm.subset (List.mem_append_right _ hb))
  · simp only [MachineState.code_setMem]; rw [hc]; exact hW7.2.2.1
  · rcases ha with (⟨h1, h2⟩ | h) | rfl
    · exact keepA_out hAt.1 ⟨by omega, by omega⟩
    · exact h.elim
    · exact Auto.keepA_live hAt.1 (by rw [hqj]; omega) (List.mem_cons_self ..) hbQ
  · refine kvec_agree hkv ?_ ?_ ?_ fun b hb x h1 h2 => ?_ <;>
      try (simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, Ctx.at_add]
           exact hs _ (by omega))
    have hb1 : b ∈ lv1 := hperm.symm.subset (List.mem_append_left _ hb)
    have hm := hcan.block b (List.mem_cons_of_mem _ hb1)
    have e1 := hAt.1.1
    have e2 := hAt.1.2.1
    simp only [Hole.stop] at hm
    rw [MachineState.getMem_setMem_ne fun h => hnot b hb1 (by subst h; simp only [Hole.Mem, Hole.stop]; omega)]
    exact hheap x (by omega)
  · by_cases hij : i = j
    · subst hij
      rw [MachineState.getMem_setMem_eq, hv, List.getElem_map, List.getD_eq_getElem _ _ hj]
    · have hi' : i < j := by omega
      rw [MachineState.getMem_setMem_ne fun h => by
          have := congrArg BitVec.toNat h; rw [hqn i (by omega), hqj] at this; omega,
        hheap _ (by rw [hqn i (by omega)]; omega), hinv i hi']

-- The symbolic run through one root's inverse.
set_option rv_sym.heap true in
/-- **The inverses' loop** (labels 211 to 217): every inverse written, to label 218. -/
theorem a7_loop (X : Ctx) Q ret top rest cfg sc ℓ s c al rs (hH : Hyp env p i L n need X Q ret top)
    (t' : Model.TState) (k218 : ∀ r M, E7 X cfg sc ℓ s c al rs t' r M → AtV p i Q ret top rest 436 r M) :
    ∀ k r M, I7 X cfg sc ℓ s c al rs t' k r M → AtV p i Q ret top rest 422 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  refine Total.loop (I := rvIsa) (I7 X cfg sc ℓ s c al rs t') fun k R M hI ih => ?_
  obtain ⟨j, M0, lv, bRd, roots, bRt, q, hjk, hB, hW7, hr, hrl, ⟨g, lv1, hAt, hperm, hQ, hfr, hhi⟩, hkv,
    hqlo, hqhi,
    hq8, hinv, h2, ⟨k23, k24, k25⟩, e22, e20, e19, e21, e8, e9, e18, h160, h40⟩ := hI
  have hcode : M.code = X.m.code := hW7.2.2.1
  have hS0 : X.env.Static M0 := by
    obtain ⟨_, _, ⟨_, _, _, _, _, _, _, hV0, _⟩, _⟩ := hB
    exact hV0.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSt : X.env.Static M := st_of hS0 hW7.1
  have hWM : WindowsH X.env top M := hW.after hcode
  have hsubR : ∀ b ∈ bRt, b ∈ ⟨q, alignSize (8 * roots.length)⟩ :: lv1 := fun b hb =>
    List.mem_cons_of_mem _ (hperm.symm.subset (List.mem_append_left _ hb))
  have hj : j < roots.length := by omega
  obtain ⟨p8, plo, phi, pel⟩ := kvec_elem hAt hsubR hkv (by simp; omega)
  simp only [List.length_map] at phi pel
  have e308 : X.at_ 0x300 + 8#64 = X.at_ 0x308 := X.at_add 0x300 8
  rw [e308] at p8 plo phi pel
  have hpj : (M.getMem (X.at_ 0x308) + BitVec.ofNat 64 (8 * j)).toNat = (M.getMem (X.at_ 0x308)).toNat + 8 * j :=
    toNat_add_ofNat (by omega)
  have hqj : (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * j)).toNat = q + 8 * j := by
    rw [toNat_add_ofNat] <;> rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := le_alignSize (8 * roots.length); omega)]
    have := le_alignSize (8 * roots.length); omega
  have hal8 := le_alignSize (8 * roots.length)
  have wl : inWindow (M.getMem (X.at_ 0x308) + BitVec.ofNat 64 (8 * j)) 8 = true :=
    hWM.heap (by rw [hpj]; omega) (by rw [hpj]; omega)
  have al : (M.getMem (X.at_ 0x308) + BitVec.ofNat 64 (8 * j)).toNat % 8 = 0 := by rw [hpj]; omega
  have ws : inWindow (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * j)) 8 = true :=
    hWM.heap (by rw [hqj]; omega) (by rw [hqj]; omega)
  have aq : (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * j)).toNat % 8 = 0 := by rw [hqj]; omega
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e22 (And.intro e20
    (And.intro e19 (And.intro e21 (And.intro e8 (And.intro e9 e18)))))))))
  rv_introT hR
  have hv : M.getMem (M.getMem (X.at_ 0x308) + BitVec.ofNat 64 (8 * j)) =
      (roots.map BF64.toBitVec)[j]'(by simpa) := pel j hj
  have hn64 : (M.getMem (X.at_ 0x308)).toNat + 8 * roots.length < 2 ^ 64 := by
    have := X.env.layout; have := X.env.alloc_ok; unfold AllocEnv.Ok at this; omega
  rv_symTH hp stop [436] with [hL] using [F.hInv]
  · exact ws
  · exact hW.noCodeAt_of_code (hret1_17.trans hcode) ws (by omega)
  · obtain ⟨w7, hA', kv', inv', hs'⟩ := a7_stepM hlo hhi2 hW7 hAt hperm hQ hkv hqlo hqhi hq8 hj hinv hv hret1_14
      hret1_17
    have hk1 : 1 ≤ k := by
      refine Nat.one_le_iff_ne_zero.2 fun hk0 => hc ((fwd8_exit hn64 hj).2 (by omega))
    refine ih (k - 1) _ _ (by omega) ⟨j + 1, M0, lv, bRd, roots, bRt, q, by omega, hB, w7, hr, hrl,
      ⟨g, lv1, hA', hperm, hQ, hfr, hhi⟩, kv', hqlo, hqhi, hq8, inv', rfl, ⟨rfl, rfl, rfl⟩,
      rfl, rfl, rfl, rfl, ?_,
      by rw [hs' _ (by omega)]; rfl, ?_, by rw [hs' _ (by omega)]; exact h160, by rw [hs' _ (by omega)]; exact h40⟩
    · rw [hs' _ (by omega)]; exact fwd8 _ _
    · exact fwd8 _ _
  · obtain ⟨w7, hA', kv', inv', hs'⟩ := a7_stepM hlo hhi2 hW7 hAt hperm hQ hkv hqlo hqhi hq8 hj hinv hv hret1_14
      hret1_17
    have hj1 := (fwd8_exit hn64 hj).1 hc
    refine k218 _ _ ⟨M0, lv, bRd, roots, bRt, q, hB, w7, hr, hrl, ⟨g, lv1, hA', hperm, hQ, hfr, hhi⟩, kv', hqlo,
      hqhi, hq8, fun i hi => inv' i (by omega), rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl,
      by rw [hs' _ (by omega)]; exact h160, by rw [hs' _ (by omega)]; exact h40⟩


/-! ## The subspace -/

theorem and63 (x : Word) : (x &&& 63#64).toNat = x.toNat % 64 := by
  rw [BitVec.toNat_and, show (63#64 : Word).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- **`block_length`** (labels 609 to 613). -/
theorem bl_word (mu rate : Nat) :
    1#64 <<< (BitVec.ofNat 64 mu + BitVec.ofNat 64 rate &&& 63#64).toNat = 1#64 <<< ((mu + rate) % 64) := by
  rw [and63, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide)]

/-- **`leaf_words`** (labels 602, 603, 611, 614, 615). -/
theorem lw_word {ℓ f : Nat} (hl : ℓ < 2 ^ 64) (hf : f ≤ 6) :
    (BinOp.ult.eval 0#64 (BitVec.ofNat 64 ℓ) + 1#64) <<< (BitVec.ofNat 64 f &&& 63#64).toNat =
      BitVec.ofNat 64 (leafWordsOf ℓ f) := by
  rw [and63, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e : BinOp.ult.eval 0#64 (BitVec.ofNat 64 ℓ) = if 0 < ℓ then 1#64 else 0#64 := by
    simp only [BinOp.eval, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
    simp
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := f) (by omega)]
  unfold leafWordsOf
  simp only [Nat.mod_eq_of_lt (show f < 64 by omega)]
  have h2 : 2 ^ f ≤ 64 := Nat.pow_le_pow_right (by omega) hf |>.trans (by decide)
  rcases Nat.eq_zero_or_pos ℓ with rfl | hp
  · simp only [lt_irrefl, ↓reduceIte]
    rw [show (0#64 + 1#64 : Word).toNat = 1 from rfl]
    simp only [Nat.mod_eq_of_lt (show 1 * 2 ^ f < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 2 ^ f < 2 ^ 64 by omega)]
    omega
  · simp only [hp, ↓reduceIte, show ℓ ≠ 0 by omega]
    rw [show (1#64 + 1#64 : Word).toNat = 2 from rfl]

theorem sub_new {mu : Nat} {roots : List BF64} (hr : Model.subspaceRootsRust mu = some roots) :
    Model.SubspaceRust.new mu = some ⟨roots, roots.map Model.kInvK⟩ := by
  simp [Model.SubspaceRust.new, hr]

/-- **A `Vec<K>`'s header moved** to another address in the same memory. -/
theorem kvec_hdr {M : MachineState} {a a' : Word} {ks : List Word} {bs : List Hole} (h : KVecAtH M a ks bs)
    (h0 : M.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap))
    (h8 : M.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
    (h16 : M.getMem (a' + BitVec.ofNat 64 GenF.Layouts.Vec.len) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len)) :
    KVecAtH M a' ks bs := by
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, hlen, rest⟩ := h
  exact ⟨cap, ptr, buf, ebs, h0.trans hcap, h8.trans hptr, h16.trans hlen, rest⟩

/-- **The inverses' `Vec<K>`** at `a`: capacity and length `n`, the buffer `q` owning `bQ`, the inverses written. -/
theorem inv_vec {M : MachineState} {a : Word} {roots : List BF64} {q : Nat}
    (hn : 0 < roots.length) (hq : q + 8 * roots.length < 2 ^ 64)
    (h0 : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 roots.length)
    (h8 : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = BitVec.ofNat 64 q)
    (h16 : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 roots.length)
    (hinv : ∀ i, i < roots.length →
      M.getMem (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * i)) = Model.kInv (roots.getD i 0).toBitVec) :
    KVecAtH M a ((roots.map Model.kInvK).map BF64.toBitVec) [⟨q, alignSize (8 * roots.length)⟩] := by
  refine ⟨roots.length, BitVec.ofNat 64 q, [⟨q, alignSize (8 * roots.length)⟩], List.replicate roots.length [],
    h0, h8, by simpa using h16, by simp, by omega, ?_, .inr ⟨by simp only [GenF.Layouts.K.byteSize]; omega,
      _, rfl, ?_,
      rfl⟩, by simp,
    fun k hk hk' => ⟨?_, by simp⟩, by simp⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp only [GenF.Layouts.K.byteSize]; omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · simp only [List.length_map] at hk
    simp only [GenF.Layouts.K.byteSize, List.getElem_map, Model.kInvK, BF64.toBitVec_ofBitVec]
    rw [hinv k hk, List.getD_eq_getElem _ _ hk]

/-- The frame slots labels 595 to 608 write. -/
def a7Stores : List Nat := [0x1d0, 0x130, 0x240, 0x248, 0x220, 0x228, 0x230, 0x138, 0x238]

/-- **`Sub` from the loop's exit and the stores** of labels 595 to 608. -/
theorem sub_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {t' : Model.TState} {r' : Reg → Word} {M M0 Mf : MachineState}
    {lv bRd bRt : List Hole} {roots : List BF64} {q : Nat}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hB : B7 X cfg sc ℓ s c al rs t' M0 lv bRd) (hW7 : W7 X c M0 lv M)
    (hr : Model.subspaceRootsRust (X.logN - al.length) = some roots) (hrl : roots.length = X.logN - al.length + 1)
    (hQ7 : Q7 X lv bRt ⟨q, alignSize (8 * roots.length)⟩
      (roundP X cfg ℓ (foldOf cfg ℓ) + grownP al.length s.glued.length + (48 * (X.logN - al.length) + 128) +
        alignSize (8 * roots.length)) M)
    (hkv : KVecAtH M (X.at_ 0x300) (roots.map BF64.toBitVec) bRt) (hqhi : q + alignSize (8 * roots.length) ≤
      X.env.alloc.top)
    (hinv : ∀ i, i < roots.length →
      M.getMem (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * i)) = Model.kInv (roots.getD i 0).toBitVec)
    (h160 : M.getMem (X.at_ 0x160) = BitVec.ofNat 64 (X.logN - al.length))
    (h40 : M.getMem (X.at_ 0x40) = BitVec.ofNat 64 roots.length <<< 3)
    (hk : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M Mf)
    (hsl : ∀ o, o + 8 ≤ 0x380 → o ∉ a7Stores → Mf.getMem (X.at_ o) = M.getMem (X.at_ o))
    (hc : Mf.code = M.code)
    (w1d0 : Mf.getMem (X.at_ 0x1d0) = (Model.limbs c).1) (w130 : Mf.getMem (X.at_ 0x130) = BitVec.ofNat 64 q)
    (w240 : Mf.getMem (X.at_ 0x240) = BitVec.ofNat 64 q)
    (w248 : Mf.getMem (X.at_ 0x248) = BitVec.ofNat 64 roots.length)
    (w220 : Mf.getMem (X.at_ 0x220) = M.getMem (X.at_ 0x300))
    (w228 : Mf.getMem (X.at_ 0x228) = M.getMem (X.at_ 0x308))
    (w230 : Mf.getMem (X.at_ 0x230) = M.getMem (X.at_ 0x310))
    (w138 : Mf.getMem (X.at_ 0x138) = BitVec.ofNat 64 roots.length)
    (w238 : Mf.getMem (X.at_ 0x238) = BitVec.ofNat 64 roots.length)
    (r2 : r' .x2 = X.sp) (rK : Kp X r') (r22 : r' .x22 = (Model.limbs c).1)
    (r9 : r' .x9 = BitVec.ofNat 64 (X.logN - al.length)) (r20 : r' .x20 = blOf X.logN (rateOf cfg ℓ) al)
    (r18 : r' .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ))) (r21 : r' .x21 = Mf.getMem (X.at_ 0x298)) :
    Sub X cfg sc ℓ s c al rs ⟨roots, roots.map Model.kInvK⟩ t' r' Mf := by
  obtain ⟨hOk, hG, ⟨r0, bV, bS, bR, bF, bA, bG, hV, hLc, hperm, hfr⟩, ⟨g0, hAt0⟩, hTr, hRd, hrl',
    hRF, h170, h1d8,
    hRp, hal, hgl, -⟩ := hB
  obtain ⟨g, lv1, hAt, hp1, hQ, hfrR, hhi⟩ := hQ7
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  have hle := foldsSum_le hOk
  have hna := a7_na hOk hal
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hsub : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ X.live, b ∈ lv := fun b hb => hperm.symm.subset (by
    rcases List.mem_append.1 hb with hb | hb
    · exact List.mem_append_left _ (List.mem_append_left _ hb)
    · exact List.mem_append_right _ hb)
  have hkS : FrameW (StepW X.env lv (X.regs .x2)) M0 Mf :=
    hW7.1.trans hk fun a ha => StepW.stack ha.1 ha.2
  have hm : ∀ o, o + 8 ≤ 0x380 → o % 8 = 0 → o ∉ a7Slots → Mf.getMem (X.at_ o) = M0.getMem (X.at_ o) :=
    fun o ho h8 hno => (hsl o ho (by intro h; simp [a7Stores] at h; simp [a7Slots] at hno; omega)).trans
      (hW7.2.1 o ho h8 hno)
  have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 ∧ o % 8 = 0 ∧ o ∉ a7Slots := by decide
  have hcode0 : M0.code = X.m.code := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hV', hLc', hTr'⟩ := lvParts_keep (r' := r') hlo hae hP hAt0 hsub hV hLc hTr hkS
    (fun o ho => hm o (hkey o ho).1 (hkey o ho).2.1 (hkey o ho).2.2) r2 ((hc.trans hW7.2.2.1).trans hcode0.symm)
  have hn60 : roots.length < 2 ^ 60 := by omega
  have hal8 := le_alignSize (8 * roots.length)
  have h40' : Mf.getMem (X.at_ 0x40) = BitVec.ofNat 64 (8 * (X.logN - al.length + 1)) := by
    rw [hsl _ (by omega) (by decide), h40, shl3_eq hn60, hrl]
  have h160' : Mf.getMem (X.at_ 0x160) = BitVec.ofNat 64 (X.logN - al.length) :=
    (hsl _ (by omega) (by decide)).trans h160
  have hkQ : FrameW (StepW X.env (⟨q, alignSize (8 * roots.length)⟩ :: lv1) (X.regs .x2)) M Mf :=
    hk.mono fun a ha => StepW.stack ha.1 ha.2
  have hkv' := kvec_keep hAt hlo' hkQ (fun b hb => List.mem_cons_of_mem _ (hp1.symm.subset
    (List.mem_append_left _ hb))) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hsl _ (by omega) (by decide), hsl _ (by omega) (by decide), hsl _ (by omega) (by decide)⟩) hkv
  refine ⟨sub_new hr, ⟨bRd, bRt ++ [⟨q, alignSize (8 * roots.length)⟩],
    lv_of ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV', hLc', g, _,
      Auto.allocAt_frame hAt hk fun a ha => keepA_out hAt.1 ⟨by omega, by omega⟩, ?_, ?_, ?_⟩ hTr', ?_,
      bRt, [⟨q, alignSize (8 * roots.length)⟩], ?_, ?_, rfl⟩, hrl', ?_, rK,
    ⟨w1d0, (hsl _ (by omega) (by decide)).trans hW7.2.2.2⟩, r22, r9, h160', h40', r20, r18, r21,
    rp_keep hRp (hm _ (by omega) (by decide) (by decide)) (hm _ (by omega) (by decide) (by decide)),
    ⟨w130.trans w240.symm, w138.trans w238.symm, ?_⟩,
    ⟨(hm _ (by omega) (by decide) (by decide)).trans h170, (hm _ (by omega) (by decide) (by decide)).trans h1d8,
      h40', h160'⟩, hal, hgl⟩
  · refine ((hp1.cons _).trans ((hperm.append_left bRt).cons _)).trans (List.perm_iff_count.2 fun a => ?_)
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  · intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact hfr b (List.mem_append_left _ hb)
    · rcases List.mem_append.1 hb with hb | hb
      · exact hfr b (List.mem_append_right _ hb)
      · rcases List.mem_append.1 hb with hb | hb
        · exact fun h => hfrR b hb (hlv b h)
        · rw [List.mem_singleton.1 hb]
          exact fun h => hQ (hp1.symm.subset (List.mem_append_right _ (hlv _ h)))
  · have he := a7_eq X cfg ℓ hr
    simp only [allocP, show 8 * roots.length ≠ 0 by omega, ↓reduceIte] at he
    omega
  · exact RdAt.agree hRd (hm _ (by omega) (by decide) (by decide)) (hm _ (by omega) (by decide) (by decide))
      (hm _ (by omega) (by decide) (by decide))
      fun b hb => blk_agree hAt0 hlo' hkS (hperm.symm.subset (by simp [hb]))
  · rw [show GenF.Layouts.Subspace.roots = 0 from rfl, Ctx.at_add]
    refine kvec_hdr hkv' ?_ ?_ ?_ <;>
      simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, Ctx.at_add]
    · rw [w220]; exact (hsl _ (by omega) (by decide)).symm
    · rw [w228]; exact (hsl _ (by omega) (by decide)).symm
    · rw [w230]; exact (hsl _ (by omega) (by decide)).symm
  · rw [show GenF.Layouts.Subspace.inverses = 24 from rfl, Ctx.at_add]
    refine inv_vec (by omega) (by omega) ?_ ?_ ?_ fun i hi => ?_ <;>
      try simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, Ctx.at_add]
    · exact w238
    · exact w240
    · exact w248
    · have e : (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * i)).toNat = q + 8 * i := by
        rw [toNat_add_ofNat] <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hk _ fun h => by simp only [e] at h; omega]
      exact hinv i hi
  · exact rf_keep hRF fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl <;> exact hm _ (by omega) (by decide) (by decide)
  · rw [h40', w138]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega


-- The symbolic run through the subspace's headers and the level's words.
set_option rv_sym.heap true in
/-- **The subspace and the level's words** (labels 218, 219, 595 to 619): to C5 or C11 by the final level's test. -/
theorem a7_r3 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs (hH : Hyp env p i L n need X Q ret top)
    (k5 : ∀ sub t' r M, C5At X cfg sc ℓ s c al rs sub t' r M → AtV p i Q ret top rest 1240 r M)
    (k11 : ∀ sub t' r M, C11At X cfg sc ℓ s c al rs sub t' r M → AtV p i Q ret top rest 2932 r M)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) (hE7 : E7 X cfg sc ℓ s c al rs t' r M) :
    AtV p i Q ret top rest 436 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨M0, lv, bRd, roots, bRt, q, hB, hW7, hr, hrl, hQ7, hkv, hqlo, hqhi, hq8, hinv, h2, ⟨k23, k24, k25⟩, e22,
    e20, e21, h160, h40⟩ := hE7
  have hcode : M.code = X.m.code := hW7.2.2.1
  have hS0 : X.env.Static M0 := by
    obtain ⟨_, _, ⟨_, _, _, _, _, _, _, hV0, _⟩, _⟩ := hB
    exact hV0.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSt : X.env.Static M := st_of hS0 hW7.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e22 (And.intro e20 e21)))))
  unfold AtV
  rv_introT hR
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hae := F.hae
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hB' := hB
  obtain ⟨hOk, -, ⟨r0, bV, bS, bR, bF, bA, bG, hV, hLc, -, -⟩, -, -, -, -, hRF, -, -, hRp, hal, -, hRest,
    hPRest⟩ := hB'
  have hle := foldsSum_le hOk
  have hna := a7_na hOk hal
  have hf := foldOf_mem hOk
  have hlL := hOk.2.2.2
  have sl := fun o (ho : o + 8 ≤ 0x380) (h8 : o % 8 = 0) (hno : o ∉ a7Slots) => hW7.2.1 o ho h8 hno
  have hb0 : M.getMem (X.at_ 0xb0) = BitVec.ofNat 64 cfg.folds.length := by
    obtain ⟨-, hcF, -⟩ := hV.2.2.2.2
    exact (sl _ (by omega) (by decide) (by decide)).trans hcF.choose_spec.2.1
  have hc0 : M.getMem (X.at_ 0xc0) = BitVec.ofNat 64 (ℓ + 1) :=
    (sl _ (by omega) (by decide) (by decide)).trans hRF.1.2.2
  have ha8 : M.getMem (X.at_ 0xa8) = BitVec.ofNat 64 (rateOf cfg ℓ) :=
    (sl _ (by omega) (by decide) (by decide)).trans hRF.2.1
  have hc8 : M.getMem (X.at_ 0xc8) = BitVec.ofNat 64 (foldOf cfg ℓ) :=
    (sl _ (by omega) (by decide) (by decide)).trans hRF.2.2
  have he8 : M.getMem (X.at_ 0xe8) = BitVec.ofNat 64 ℓ := (sl _ (by omega) (by decide) (by decide)).trans hLc.1
  have h178 : M.getMem (X.at_ 0x178) = M.getMem (X.at_ 0x298) := by
    rw [sl _ (by omega) (by decide) (by decide), sl 0x298 (by omega) (by decide) (by decide)]; exact hRp
  have hsp' : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have e : ∀ k, k < 0x380 → (X.sp + BitVec.ofNat 64 k).toNat = X.sp.toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have hst : ∀ k, k < 0x380 → X.env.stackLimit.toNat ≤ (X.sp + BitVec.ofNat 64 k).toNat ∧
      (X.sp + BitVec.ofNat 64 k).toNat < (X.regs .x2).toNat := fun k hk => by rw [e k hk]; omega
  have hr20 := bl_word (X.logN - al.length) (rateOf cfg ℓ)
  have hr18 := lw_word (ℓ := ℓ) (by omega) hf.2
  have hsub := sub_new hr
  have hRs := rest_a7 hsub hRest
  have hPRs := prest_a7 hsub hPRest
  rv_symTH hp stop [1240, 2932] with [hL]
  all_goals
    have hS7 := sub_of (Mf := ((((((((M.setMem (X.sp + 464#64) (Model.limbs c).1).setMem (X.sp + 304#64)
      (BitVec.ofNat 64 q)).setMem (X.sp + 576#64) (BitVec.ofNat 64 q)).setMem (X.sp + 584#64)
      (BitVec.ofNat 64 roots.length)).setMem (X.sp + 544#64) (M.getMem (X.sp + 768#64))).setMem (X.sp + 552#64)
      (M.getMem (X.sp + 776#64))).setMem (X.sp + 560#64) (M.getMem (X.sp + 784#64))).setMem (X.sp + 312#64)
      (BitVec.ofNat 64 roots.length)).setMem (X.sp + 568#64) (BitVec.ofNat 64 roots.length))
      (r' := Tactic.rf (r Reg.x0) (r Reg.x1) X.sp (r Reg.x3) (r Reg.x4) (r Reg.x5) (r Reg.x6) (r Reg.x7) (r Reg.x8)
          (M.getMem (X.sp + 352#64)) (M.getMem (X.sp + 176#64)) (M.getMem (X.sp + 192#64)) (M.getMem (X.sp + 200#64))
          (BinOp.ult.eval (0#64) (M.getMem (X.sp + 232#64)) + 1#64) (r Reg.x14) (r Reg.x15) (r Reg.x16) (r Reg.x17)
          ((BinOp.ult.eval (0#64) (M.getMem (X.sp + 232#64)) + 1#64) <<< (M.getMem (X.sp + 200#64) &&& 63#64).toNat)
          (r Reg.x19) (1#64 <<< (M.getMem (X.sp + 352#64) + M.getMem (X.sp + 168#64) &&& 63#64).toNat)
          (M.getMem (X.sp + 376#64)) (Model.limbs c).1 (BitVec.ofNat 64 X.env.alloc.heap) (18446744073709551615#64)
          (X.regs Reg.x10) (r Reg.x26) (r Reg.x27) (r Reg.x28) (r Reg.x29) (r Reg.x30) (r Reg.x31))
      hlo hae hP hB hW7 hr hrl hQ7 hkv hqhi hinv h160 h40
      ((((((((((FrameW.refl _ M).setMem (hst 464 (by omega))).setMem (hst 304 (by omega))).setMem
        (hst 576 (by omega))).setMem (hst 584 (by omega))).setMem (hst 544 (by omega))).setMem
        (hst 552 (by omega))).setMem (hst 560 (by omega))).setMem (hst 312 (by omega))).setMem (hst 568 (by omega)))
      (fun o ho hno => by
        simp only [a7Stores, List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
        simp only [Ctx.at_]
        simp (disch := omega) only [sm_off])
      (by simp only [MachineState.code_setMem])
      (by simp only [Ctx.at_]; simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq])
      (by simp only [Ctx.at_]; simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq])
      (by simp only [Ctx.at_]; simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq])
      (by simp only [Ctx.at_]; simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq])
      (by simp only [Ctx.at_]; simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq])
      (by simp only [Ctx.at_]; simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq])
      (by simp only [Ctx.at_]; simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq])
      (by simp only [Ctx.at_]; simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq])
      (by simp only [Ctx.at_, MachineState.getMem_setMem_eq])
      (Tactic.rf_get_x2 ..) ⟨Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..⟩
      (Tactic.rf_get_x22 ..) ((Tactic.rf_get_x9 ..).trans h160)
      (by rw [Tactic.rf_get_x20, show X.sp + 352#64 = X.at_ 0x160 from rfl,
        show X.sp + 168#64 = X.at_ 0xa8 from rfl, h160, ha8, hr20]; rfl)
      (by rw [Tactic.rf_get_x18, show X.sp + 232#64 = X.at_ 0xe8 from rfl,
        show X.sp + 200#64 = X.at_ 0xc8 from rfl, he8, hc8, hr18])
      (by rw [Tactic.rf_get_x21, show X.sp + 376#64 = X.at_ 0x178 from rfl, h178]
          simp only [Ctx.at_]; simp (disch := omega) only [sm_off])
  · have hl : ℓ = cfg.folds.length - 1 := by
      rw [show X.sp + 192#64 = X.at_ 0xc0 from rfl, show X.sp + 176#64 = X.at_ 0xb0 from rfl, hc0, hb0] at hc
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    exact k11 _ _ _ _ ⟨hS7, hl, (Tactic.rf_get_x12 ..).trans hc8, hRs.2 hl, hPRs.2 hl⟩
  · have hl : ℓ ≠ cfg.folds.length - 1 := fun hl => hc (by
      rw [show X.sp + 192#64 = X.at_ 0xc0 from rfl, show X.sp + 176#64 = X.at_ 0xb0 from rfl, hc0, hb0,
        show ℓ + 1 = cfg.folds.length by omega])
    exact k5 _ _ _ _ ⟨hS7, hl, hRs.1 hl, hPRs.1 hl⟩

/-- **A7**: from C4, `Subspace::new(μ)` inlined, to C5 or C11. -/
theorem a7_proof : A7Goal env p i L n need := by
  intro X Q ret top rest cfg sc ℓ s c al rs hH k5 k11 t' r M hC
  refine a7_r1 X Q ret top rest cfg sc ℓ s c al rs hH (fun t' r M hN => ?_) t' r M hC
  refine a7_r2 X Q ret top rest cfg sc ℓ s c al rs hH (fun t' k r M hI => ?_) t' r M hN
  exact a7_loop X Q ret top rest cfg sc ℓ s c al rs hH t'
    (fun r M h => a7_r3 X Q ret top rest cfg sc ℓ s c al rs hH k5 k11 t' r M h) k r M hI

end Rv64mc.ProofF.Whir.StackedOpening

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a7_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.StackedOpening.a7_proof
