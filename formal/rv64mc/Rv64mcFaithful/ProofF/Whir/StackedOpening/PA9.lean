/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA9

  **Part A9 of `verify_stacked_opening`**: from C6 to the batched loop's head at query 0 (C7), or with no queries to
  its exit (C8) (labels 734 to 744, 917, 918); and one query's body from C7 to C7a (labels 799 to 884): the query's
  row read, `what`'s novel evaluation, the row's lanes, its fold and the step's product added into the sum.

  ## Main results

  * `reads_level`: the budget after the reads and every query is the level's.
  * `nf_regs`: `NF` reads the registers only through `sp`.
  * `q_bound`, `qw_slot`: the queries' count is below `2^60`; the weights' length in `0x2f8`.
  * `nfl_keep`, `nfl_keepG`: `NF` kept by writes off its slots, and by a call that owns some blocks.
  * `red_spill`, `v_limbs`: the reduction of a carry-less product, and the limbs of the step's product.
  * `a9_c6`: C6 to C7 at query 0 or C8.
  * `a9_r1` to `a9_r5`: the query's body in five runs, each from its own intermediate state (`N819`, `N827`, `N851`,
    `N865`) to the next, the last to C7a.
  * `a9_proof`: the part's goal `A9Goal`.
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA4
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA5
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA7
import Rv64mcFaithful.ProofF.Field.Powers.Cut
import Rv64mcFaithful.ProofF.Shared.Lemmas.MultilinearArgs

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)
open Rv64mc.Spec.Field
open Rv64mc.ProofF.Shared.Contracts (ESliceH)

/-! ## The budget and the registers -/

/-- **The reads and every query make the level's budget.** -/
theorem reads_level {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E}
    (hℓ : ℓ ≠ cfg.folds.length - 1) (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ) :
    readsP X cfg ℓ al + cfg.queries.getD ℓ 0 * queryNFP (foldOf cfg ℓ) (X.logN - al.length) =
      prefixP X.logN cfg X.cs ℓ + levelP X.logN cfg X.cs ℓ := by
  simp only [readsP, levelP, hℓ, ite_false, nonFinalP, muOf, ← hal]
  omega

/-- **`NF` reads the registers only through `sp`.** -/
theorem nf_regs {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {ex : List Hole} {δ : Nat}
    {t' : Model.TState} {r r' : Reg → Word} {M : MachineState} (h : NF X cfg sc ℓ s c al rs sub R ex δ t' r M)
    (h2 : r' .x2 = X.sp) : NF X cfg sc ℓ s c al rs sub R ex δ t' r' M := by
  obtain ⟨h1, hl, ⟨bRd, bSub, bH, bHi, bO, bQ, bW, bWd, ⟨hOk, hG, bV, bS, bR, bF, bA, bG,
    ⟨⟨-, hFr⟩, hV⟩, hLc, hHp, hTr⟩, hRest⟩, hmore⟩ := h
  exact ⟨h1, hl, ⟨bRd, bSub, bH, bHi, bO, bQ, bW, bWd, ⟨hOk, hG, bV, bS, bR, bF, bA, bG, ⟨⟨h2, hFr⟩, hV⟩, hLc, hHp,
    hTr⟩, hRest⟩, hmore⟩

/-- A count in a word, shifted left by `k`. -/
theorem shl_ofNat {n : Nat} (k : Nat) (h : 2 ^ k * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (2 ^ k * n) := by
  have hn : n < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_left n (Nat.two_pow_pos k)) h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftLeft_eq,
    Nat.mul_comm n, Nat.mod_eq_of_lt h]

theorem qw_len (R : Reads) : R.qw.length = R.queries.length := by
  simp only [Reads.qw, List.length_map, Field.Powers.powersM_eq_pst, Field.Powers.pst_len]

/-- **The queries' count is small** (their weights' buffer's bound). -/
theorem q_bound {X : Ctx} {M : MachineState} {R : Reads} {bH bHi bO bQ bW bWd : List Hole}
    (h : ReadsAt X M R bH bHi bO bQ bW bWd) : R.queries.length < 2 ^ 60 := by
  obtain ⟨-, -, -, -, -, -, -, ⟨cap, ptr, buf, ebs, -, -, -, hl, -, hp, -⟩, -⟩ := h
  simp only [List.length_map, qw_len, GenF.Layouts.E.byteSize] at hl hp
  omega

/-- **The weights' length** in `0x2f8`. -/
theorem qw_slot {X : Ctx} {M : MachineState} {R : Reads} {bH bHi bO bQ bW bWd : List Hole}
    (h : ReadsAt X M R bH bHi bO bQ bW bWd) : M.getMem (X.at_ 0x2f8) = BitVec.ofNat 64 R.queries.length := by
  obtain ⟨-, -, -, -, -, -, -, ⟨cap, ptr, buf, ebs, -, -, hl, -⟩, -⟩ := h
  simp only [GenF.Layouts.Vec.len, X.at_add, List.length_map, qw_len] at hl
  exact hl

/-! ## `NF` with its allocator named -/

/-- **`NF` with the blocks in use `lv` and the ghost allocator named.** -/
def NFL (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (ex : List Hole) (δ : Nat)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) (lv : List Hole) : Prop :=
  Model.SubspaceRust.new (X.logN - al.length) = some sub ∧ ℓ ≠ cfg.folds.length - 1 ∧
    (∃ bRd bSub bH bHi bO bQ bW bWd bV bS bR bF bA bG g, LvOk X cfg ℓ ∧ (∀ gc ∈ s.glued, GluedFits X cfg ℓ al gc) ∧
      VFr X cfg sc r M bV bS bR bF ∧ LcAt X M ℓ al s.glued s.currentRoot bA bG ∧ AllocAt X.env.alloc M g lv ∧
      lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bH ++ bHi ++ bO ++ bQ ++ bW ++ bWd ++ ex) ++
        X.live) ∧
      (∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bH ++ bHi ++ bO ++ bQ ++ bW ++ bWd ++ ex),
        b ∉ X.live) ∧
      g.list.hi ≤ X.τ + (δ + grownP al.length s.glued.length) ∧ Tr X M t' ∧
      RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧ ReadsAt X M R bH bHi bO bQ bW bWd) ∧
    rs.length = foldOf cfg ℓ ∧ Cf1 X M cfg (ℓ + 1) ∧ ESl X M 0x1d0 0x1c8 c ∧ RpAt X M ∧ JAt X M ∧
    LvlAt X M al (some (foldOf cfg ℓ)) (X.logN - al.length) ∧ al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧
    s.glued.length = 2 * ℓ ∧ R.queries.length = cfg.queries.getD ℓ 0 ∧ R.high.length = foldOf cfg ℓ ∧
    R.oodPoint.length = X.logN - al.length ∧ R.words.length = R.queries.length ∧
    ∀ w ∈ R.words, w.length = leafWordsOf ℓ (foldOf cfg ℓ)

theorem nfl_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {ex : List Hole} {δ : Nat}
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} (h : NF X cfg sc ℓ s c al rs sub R ex δ t' r M) :
    ∃ lv, NFL X cfg sc ℓ s c al rs sub R ex δ t' r M lv := by
  obtain ⟨h1, h2, ⟨bRd, bSub, bH, bHi, bO, bQ, bW, bWd, ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc,
    ⟨g, lv, hAt, hp, hf, hhi⟩, hT⟩, hRd, hSb, hRA⟩, hmore⟩ := h
  exact ⟨lv, h1, h2, ⟨bRd, bSub, bH, bHi, bO, bQ, bW, bWd, bV, bS, bR, bF, bA, bG, g, hOk, hG, hV, hLc, hAt, hp, hf,
    hhi, hT, hRd, hSb, hRA⟩, hmore⟩

theorem nf_of_nfl {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {ex : List Hole} {δ : Nat}
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} {lv : List Hole}
    (h : NFL X cfg sc ℓ s c al rs sub R ex δ t' r M lv) : NF X cfg sc ℓ s c al rs sub R ex δ t' r M := by
  obtain ⟨h1, h2, ⟨bRd, bSub, bH, bHi, bO, bQ, bW, bWd, bV, bS, bR, bF, bA, bG, g, hOk, hG, hV, hLc, hAt, hp, hf,
    hhi, hT, hRd, hSb, hRA⟩, hmore⟩ := h
  exact ⟨h1, h2, ⟨bRd, bSub, bH, bHi, bO, bQ, bW, bWd, ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc,
    ⟨g, lv, hAt, hp, hf, hhi⟩, hT⟩, hRd, hSb, hRA⟩, hmore⟩

/-- **The frame slots `NF` reads**: `lvSlots`, `rounds`', the subspace's, the reads', `Cf1`'s, the claim's, `RpAt`'s,
`JAt`'s and `LvlAt`'s. -/
def nfSlots : List Nat :=
  lvSlots ++ [0x290, 0x298, 0x2a0, 0x220, 0x228, 0x230, 0x238, 0x240, 0x248, 0x128, 0x0, 0x48, 0x50, 0x58, 0x30, 0xa8,
    0x158, 0x150, 0x70, 0xc8, 0x68, 0x8, 0x28, 0x10, 0x18, 0x38, 0x148, 0x140, 0x2e8, 0x2f0, 0x2f8, 0x20, 0x118, 0x78,
    0x80, 0xc0, 0x1d0, 0x1c8, 0x178, 0x130, 0x138, 0x40, 0x170, 0x1d8, 0x160]

/-- A byte of an aligned frame slot reads the slot's word. -/
theorem slot_byte {X : Ctx} {M M' : MachineState} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) (h16 : (X.regs .x2).toNat % 16 = 0) {o : Nat} (ho : o + 8 ≤ 0x380)
    (h8 : o % 8 = 0) (hs : M'.getMem (X.at_ o) = M.getMem (X.at_ o)) {k : Nat} (hk : k < 8) :
    M'.getByte (X.at_ o + BitVec.ofNat 64 k) = M.getByte (X.at_ o + BitVec.ofNat 64 k) := by
  refine getByte_congr ?_
  have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
  have ha : alignToDword (X.at_ o + BitVec.ofNat 64 k) = X.at_ o := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_alignToDword, toNat_add_ofNat (by omega), e]
    omega
  rw [ha]; exact hs

/-- **Eight bytes in an aligned frame slot kept** where the slot's word is. -/
theorem slot_bytes {X : Ctx} {M M' : MachineState} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) (h16 : (X.regs .x2).toNat % 16 = 0) {o : Nat} (ho : o + 8 ≤ 0x380)
    (h8 : o % 8 = 0) (hs : M'.getMem (X.at_ o) = M.getMem (X.at_ o)) {bs : List (BitVec 8)} (hl : bs.length ≤ 8)
    (h : BytesAt M (X.at_ o) bs) : BytesAt M' (X.at_ o) bs :=
  BytesAt.keep h fun k hk => slot_byte hlo hhi h16 ho h8 hs (by omega)

/-- An `E` element kept where its 16 bytes agree. -/
theorem eel_agree {M M' : MachineState} {p : Word} {e : E} (h1 : p.toNat + 16 < 2 ^ 64)
    (h2 : Agree M M' (p.toNat / 8 * 8) (p.toNat + 16)) (he : EEl M p e) : EEl M' p e := by
  simp only [EEl, EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at he ⊢
  exact ⟨(h2 _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)).trans he.1,
    (h2 _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)).trans he.2⟩

/-- **A `&[K]` row kept** where its 16 bytes agree and every block of `bs` does. -/
theorem kslice_agree {bs : List Hole} {M M' : MachineState} {p : Word} {row : List Word} (h1 : p.toNat + 16 < 2 ^ 64)
    (h2 : Agree M M' (p.toNat / 8 * 8) (p.toNat + 16)) (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size))
    (he : KSliceAtH bs M p row) : KSliceAtH bs M' p row := by
  simp only [KSliceAtH, GenF.Layouts.SliceE.len, GenF.Layouts.SliceE.ptr, GenF.Layouts.K.byteSize] at he ⊢
  have w8 : M'.getMem (p + BitVec.ofNat 64 8) = M.getMem (p + BitVec.ofNat 64 8) :=
    h2 _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have w0 : M'.getMem (p + BitVec.ofNat 64 0) = M.getMem (p + BitVec.ofNat 64 0) :=
    h2 _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  rw [w8, w0]
  obtain ⟨hl, ⟨hw1, hw2⟩, hr⟩ := he
  refine ⟨hl, ⟨hw1, fun k hk => ?_⟩, hr⟩
  rcases hr with h0 | ⟨b, hb', hba, hbs⟩
  · simp [h0] at hk
  · refine ((hb b hb') _ ?_ ?_).trans (hw2 k hk) <;> rw [toNat_add_ofNat (by omega)] <;> omega

-- `NF`'s parts rebuilt one by one, with the slot list's membership tests.
set_option maxHeartbeats 310000 in
/-- **`NF` kept** by a change inside a step's write set at the entry's stack top with its blocks in use, which leaves
`NF`'s slots alone, the blocks in use grown by fresh `exn`. -/
theorem nfl_keep {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {ex exn : List Hole} {δ δ' : Nat}
    {t' : Model.TState} {r r' : Reg → Word} {M M' : MachineState} {lv lv' : List Hole} {g' : LHeap}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (h16 : (X.regs .x2).toNat % 16 = 0) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hN : NFL X cfg sc ℓ s c al rs sub R ex δ t' r M lv) (hk : FrameW (StepW X.env lv (X.regs .x2)) M M')
    (hsl : ∀ o ∈ nfSlots, M'.getMem (X.at_ o) = M.getMem (X.at_ o)) (hc : M'.code = M.code) (h2 : r' .x2 = X.sp)
    (hA' : AllocAt X.env.alloc M' g' lv') (hlv' : lv'.Perm (exn ++ lv)) (hex : ∀ b ∈ exn, b ∉ lv)
    (hhi' : g'.list.hi ≤ X.τ + (δ' + grownP al.length s.glued.length)) :
    NFL X cfg sc ℓ s c al rs sub R (ex ++ exn) δ' t' r' M' lv' := by
  obtain ⟨h1, hℓ, ⟨bRd, bSub, bH, bHi, bO, bQ, bW, bWd, bV, bS, bR, bF, bA, bG, g, hOk, hG, hV, hLc, hAt, hp, hf,
    -, hT, hRd, hSb, hRA⟩, hrl, ⟨c1, c2, c3⟩, ⟨e1, e2⟩, hRp, ⟨j1, j2, j3⟩, ⟨l1, l2, l3, l4⟩, hmore⟩ := hN
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hsub : ∀ b, b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++
      (bRd ++ bSub ++ bH ++ bHi ++ bO ++ bQ ++ bW ++ bWd ++ ex) ++ X.live → b ∈ lv := fun b hb => hp.symm.subset hb
  have ag : ∀ b, b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++
      (bRd ++ bSub ++ bH ++ bHi ++ bO ++ bQ ++ bW ++ bWd ++ ex) ++ X.live →
      Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := fun b hb => blk_agree hAt hlo' hk (hsub b hb)
  have sl : ∀ o, o ∈ nfSlots → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := hsl
  have hd : ∀ o k, o + k ∈ nfSlots → M'.getMem (X.at_ o + BitVec.ofNat 64 k) = M.getMem (X.at_ o + BitVec.ofNat 64 k) :=
    fun o k h => by rw [X.at_add]; exact hsl _ h
  obtain ⟨hV', hLc', hT'⟩ := lvParts_keep (bV := bV) (bS := bS) (bR := bR) (bF := bF) (bA := bA) (bG := bG) hlo hae
    hP hAt (fun b hb => hsub b (by simp only [List.mem_append] at hb ⊢; tauto)) hV hLc hT hk
    (fun o ho => hsl o (List.mem_append_left _ ho)) h2 hc
  obtain ⟨⟨hv, hvl, hH⟩, hRW, hHi, hO, ⟨o1, o2⟩, ⟨m1, m2⟩, hQ, hW, hWd⟩ := hRA
  obtain ⟨sb1, sb2, hs1, hs2, hsb⟩ := hSb
  have hE : ∀ (p : Word) (x : E), p.toNat + GenF.Layouts.E.byteSize < 2 ^ 64 →
      Agree M M' (p.toNat / 8 * 8) (p.toNat + GenF.Layouts.E.byteSize) → EEl M p x → EEl M' p x :=
    fun p x h1 h2 he => eel_agree h1 h2 he
  refine ⟨h1, hℓ, ⟨bRd, bSub, bH, bHi, bO, bQ, bW, bWd, bV, bS, bR, bF, bA, bG, g', hOk, hG, hV', hLc', hA',
    ?_, ?_, hhi', hT', ?_, ⟨sb1, sb2, ?_, ?_, hsb⟩, ⟨hv, hvl, ?_⟩, ?_, ?_, ?_, ⟨(sl _ (by decide)).trans o1,
    (sl _ (by decide)).trans o2⟩, ⟨(sl _ (by decide)).trans m1, (sl _ (by decide)).trans m2⟩, ?_, ?_, ?_⟩, hrl,
    ⟨(sl _ (by decide)).trans c1, (sl _ (by decide)).trans c2, (sl _ (by decide)).trans c3⟩,
    ⟨(sl _ (by decide)).trans e1, (sl _ (by decide)).trans e2⟩,
    (sl _ (by decide)).trans (hRp.trans (sl _ (by decide)).symm),
    ⟨(sl _ (by decide)).trans (j1.trans (sl _ (by decide)).symm),
      (sl _ (by decide)).trans (j2.trans (sl _ (by decide)).symm),
      (sl _ (by decide)).trans (j3.trans (by rw [sl _ (by decide)]))⟩,
    ⟨(sl _ (by decide)).trans l1, (sl _ (by decide)).trans l2, (sl _ (by decide)).trans l3,
      (sl _ (by decide)).trans l4⟩, hmore⟩
  · refine hlv'.trans ?_
    refine ((List.Perm.refl exn).append hp).trans ?_
    simp only [List.perm_iff_count, List.count_append]
    intro a; omega
  · intro b hb
    simp only [List.mem_append] at hb
    by_cases he : b ∈ exn
    · exact fun hl => hex b he (hsub b (by simp only [List.mem_append, hl, or_true]))
    · refine hf b ?_
      simp only [List.mem_append] at hb ⊢
      tauto
  · exact RdAt.agree hRd (sl _ (by decide)) (sl _ (by decide)) (sl _ (by decide)) fun b hb =>
      ag b (by simp only [List.mem_append, hb, true_or, or_true])
  · refine kvec_agree hs1 ?_ ?_ ?_ fun b hb => ag b (by simp only [hsb, List.mem_append, hb, true_or, or_true]) <;>
      simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, GenF.Layouts.Subspace.roots,
        X.at_add] <;> exact sl _ (by decide)
  · refine kvec_agree hs2 ?_ ?_ ?_ fun b hb => ag b (by simp only [hsb, List.mem_append, hb, true_or, or_true]) <;>
      simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, GenF.Layouts.Subspace.inverses,
        X.at_add] <;> exact sl _ (by decide)
  · exact SlotsVecH.agree hH (by decide) (sl _ (by decide)) (sl _ (by decide)) (fun o h => by cases h)
      (fun b hb => ag b (by simp only [List.mem_append, hb, true_or, or_true])) hE
  · obtain ⟨r1, r2, r3, r4, r5⟩ := hRW
    refine ⟨r1, slot_bytes hlo hhi2 h16 (by decide) (by decide) (sl _ (by decide)) (by simp) r2,
      slot_bytes hlo hhi2 h16 (by decide) (by decide) (sl _ (by decide)) (by simp) r3,
      slot_bytes hlo hhi2 h16 (by decide) (by decide) (sl _ (by decide)) (by simp) r4,
      slot_bytes hlo hhi2 h16 (by decide) (by decide) (sl _ (by decide)) ?_ r5⟩
    simp only [List.length_drop, r1, GenF.Layouts.Digest.byteSize]; omega
  · exact SlotsVecH.agree hHi (by decide) (sl _ (by decide)) (sl _ (by decide))
      (fun o h => by cases h; exact sl _ (by decide))
      (fun b hb => ag b (by simp only [List.mem_append, hb, true_or, or_true])) hE
  · exact SlotsVecH.agree hO (by decide) (sl _ (by decide)) (sl _ (by decide))
      (fun o h => by cases h; exact sl _ (by decide))
      (fun b hb => ag b (by simp only [List.mem_append, hb, true_or, or_true])) hE
  · exact SlotsVecH.agree hQ (by decide) (sl _ (by decide)) (sl _ (by decide))
      (fun o h => by cases h; exact sl _ (by decide))
      (fun b hb => ag b (by simp only [List.mem_append, hb, true_or, or_true]))
      fun p x h1 h2 he => (h2 _ (by omega) (by omega)).trans he
  · exact EVecAtH.agree hW (hd _ _ (by decide)) (hd _ _ (by decide)) (hd _ _ (by decide))
      (fun b hb => ag b (by simp only [List.mem_append, hb, true_or, or_true]))
  · have hbs : ∀ b ∈ X.bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size) :=
      fun b hb => ag b (by simp only [List.mem_append, hP.2.1 b hb, or_true])
    exact SlotsVecH.agree hWd (by decide) (sl _ (by decide)) (sl _ (by decide)) (fun o h => by cases h)
      (fun b hb => ag b (by simp only [List.mem_append, hb, true_or, or_true]))
      fun p x h1 h2 he => kslice_agree h1 h2 hbs he

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

/-! ## Helpers for the query's body -/

/-- **A row's words at `p`**, in one of the transcript's proof blocks unless empty. -/
def RowAt (X : Ctx) (M : MachineState) (p : Word) (row : List Word) : Prop :=
  WordsAt M p row ∧ (row = [] ∨ ∃ b ∈ X.bs, b.addr = p.toNat ∧ p.toNat + 8 * row.length ≤ b.addr + b.size)

theorem atLoop_len : ∀ (rs is : List BF64) (x : BF64), rs.length = is.length →
    (Model.subspaceAtLoop rs is x).length = rs.length
  | [], _, _, _ => by simp [Model.subspaceAtLoop]
  | _ :: _, [], _, h => by simp at h
  | _ :: rs, _ :: is, x, h => by
    simp only [Model.subspaceAtLoop, List.length_cons, atLoop_len rs is _ (by simpa using h)]

/-- **The subspace of `μ` variables**: `μ + 1` roots, and `at` gives `μ + 1` elements. -/
theorem sub_len {mu : Nat} {sub : Model.SubspaceRust} (h : Model.SubspaceRust.new mu = some sub) :
    sub.roots.length = mu + 1 ∧ rootsLen mu = mu + 1 ∧ ∀ x, (sub.at x).length = mu + 1 := by
  obtain ⟨roots, hr, hl⟩ := roots_len mu
  rw [sub_new hr, Option.some.injEq] at h
  subst h
  refine ⟨hl, by rw [rootsLen_eq hr, hl], fun x => ?_⟩
  simp only [Model.SubspaceRust.at]
  rw [atLoop_len _ _ _ (by simp), hl]

/-- **An element of a buffer in use**: the buffer 8-aligned in the heap, the element inside it. -/
theorem body_at {α : Type} {sz : Nat} {El : MachineState → Word → α → Prop} {X : Ctx} {M : MachineState}
    {cap : Nat} {ptr : Word} {xs : List α} {bs lv : List Hole} {g : LHeap} (h : BodyAtH sz El M cap ptr xs bs)
    (hA : AllocAt X.env.alloc M g lv) (hsub : ∀ b ∈ bs, b ∈ lv) {k : Nat} (hk : k < xs.length) (hsz : 0 < sz) :
    ptr.toNat % 8 = 0 ∧ X.env.alloc.bottom ≤ ptr.toNat ∧ ptr.toNat + sz * cap ≤ X.env.alloc.top ∧ k < cap ∧
      El M (ptr + BitVec.ofNat 64 (sz * k)) xs[k] := by
  obtain ⟨hle, -, -, hbuf, he⟩ := h
  refine ⟨?_, ?_, ?_, by omega, he k hk⟩ <;>
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, ha, hs⟩
  all_goals first
    | (have := Nat.mul_le_mul_left sz (show 1 ≤ cap by omega); omega)
    | have hm := hA.1.2.2.1.block b (hsub b (by simp))
      have e1 := hA.1.1
      have e2 := hA.1.2.1
      have := le_alignSize (sz * cap)
      simp only [Hole.stop] at hm
      omega

/-- A word below the stack is kept by a store into a frame slot. -/
theorem heap_sm {X : Ctx} {M : MachineState} {a v : Word} {o : Nat}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (ho : o < 0x380)
    (ha : a.toNat < X.env.stackLimit.toNat) : (M.setMem (X.sp + BitVec.ofNat 64 o) v).getMem a = M.getMem a := by
  refine MachineState.getMem_setMem_ne fun he => ?_
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat (by omega)] at this
  omega

/-- A store into a frame slot is a step's write. -/
theorem fw_slot {X : Ctx} {lv : List Hole} {M m : MachineState} {v : Word} {o : Nat}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (ho : o < 0x380)
    (h : FrameW (StepW X.env lv (X.regs .x2)) M m) :
    FrameW (StepW X.env lv (X.regs .x2)) M (m.setMem (X.sp + BitVec.ofNat 64 o) v) := by
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  refine h.setMem (StepW.stack ?_ ?_) <;> rw [toNat_add_ofNat (by omega)] <;> omega

/-- **A row kept** by a step's write with the caller's blocks in use. -/
theorem rowAt_keep {X : Ctx} {lv : List Hole} {g : LHeap} {M M' : MachineState} {p : Word} {row : List Word}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hA : AllocAt X.env.alloc M g lv)
    (hlo : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat) (hlv : ∀ b ∈ X.live, b ∈ lv)
    (hk : FrameW (StepW X.env lv (X.regs .x2)) M M') (h : RowAt X M p row) : RowAt X M' p row := by
  obtain ⟨⟨hw1, hw2⟩, hr⟩ := h
  refine ⟨⟨hw1, fun j hj => ?_⟩, hr⟩
  rcases hr with h0 | ⟨b, hb, hba, hbs⟩
  · simp [h0] at hj
  · refine ((blk_agree hA hlo hk (hlv b (hP.2.1 b hb))) _ ?_ ?_).trans (hw2 j hj) <;>
      rw [toNat_add_ofNat (by omega)] <;> omega

/-- **A row's slice gives the row** at its pointer, and its length. -/
theorem rowAt_of {X : Ctx} {M : MachineState} {a : Word} {row : List Word} (h : KSliceAtH X.bs M a row) :
    RowAt X M (M.getMem a) row ∧ M.getMem (a + 8#64) = BitVec.ofNat 64 row.length := by
  obtain ⟨hl, hw, hr⟩ := h
  simp only [GenF.Layouts.SliceE.ptr, GenF.Layouts.SliceE.len, BitVec.add_zero, GenF.Layouts.K.byteSize] at hl hw hr
  exact ⟨⟨hw, hr⟩, hl⟩

/-! ## The query's body -/

/-- Facts hidden from the executor's closers (their `omega` reads the whole context). -/
@[irreducible] def Stash9 (p : Prop) : Prop := p

theorem Stash9.mk {p : Prop} (h : p) : Stash9 p := by unfold Stash9; exact h

theorem Stash9.out {p : Prop} (h : Stash9 p) : p := by unfold Stash9 at h; exact h

/-- **Query `k`'s body** (labels 812 to 884): `NF` with the blocks in use `lv`, `b` in `0x1e0`, `0x1e8`, the counts
and cursors in their slots, `lambda^k` in `x20`, `x21`, the query in `x22`, its row's length and pointer in `x25`,
`x26`; the rest `batchedRest k b`. -/
def J9 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (k : Nat) (b : E) (ex : List Hole)
    (δ : Nat) (t' : Model.TState) (r : Reg → Word) (M : MachineState) (lv : List Hole) : Prop :=
  NFL X cfg sc ℓ s c al rs sub R ex δ t' r M lv ∧ k < R.queries.length ∧ ESl X M 0x1e0 0x1e8 b ∧
    M.getMem (X.at_ 0x1a8) = BitVec.ofNat 64 (16 * (R.queries.length - k)) ∧
    M.getMem (X.at_ 0x1b0) = M.getMem (X.at_ 0x1a8) ∧
    M.getMem (X.at_ 0x1b8) = BitVec.ofNat 64 (8 * (R.queries.length - k)) ∧
    CursAt X r M k (.sl 0x198) (.sl 0x1a0) (.sl 0x1c0) ∧ EReg r .x20 .x21 (R.qw.getD k 0) ∧
    r .x22 = R.queries.getD k 0 ∧ r .x25 = BitVec.ofNat 64 (R.words.getD k []).length ∧
    RowAt X M (r .x26) (R.words.getD k []) ∧
    Rest X (batchedRest X cfg sc ℓ s c al rs sub R k b) t' ∧ PRest X (batchedRestFail X cfg sc ℓ s c al rs sub R k b) t'

/-- `what = subspace.at(x)` of query `k`, as words. -/
def whatW (sub : Model.SubspaceRust) (R : Reads) (k : Nat) : List Word :=
  (sub.at (BF64.ofBitVec (R.queries.getD k 0))).map BF64.toBitVec

/-- **After `Subspace::at`** (label 819): `what` at `0x300` owning `bWh`, `μ` in `x9`. -/
def N819 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (k : Nat) (b : E)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ lv bWh, J9 X cfg sc ℓ s c al rs sub R k b bWh
      (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length) +
        allocP (8 * rootsLen (X.logN - al.length))) t' r M lv ∧
    KVecAtH M (X.at_ 0x300) (whatW sub R k) bWh ∧ r .x9 = BitVec.ofNat 64 (X.logN - al.length)

/-- `NF`'s slots lie outside a call's result slots at `0x300` and `0x2c0`. -/
theorem nfSlots_out : ∀ o ∈ nfSlots, o + 8 ≤ 0x2c0 ∨ (0x2d8 ≤ o ∧ o + 8 ≤ 0x300) ∨ (0x318 ≤ o ∧ o + 8 ≤ 0x380) := by
  decide

/-- The blocks in use of `NFL` hold the caller's. -/
theorem nfl_live {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {ex : List Hole} {δ : Nat}
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} {lv : List Hole}
    (h : NFL X cfg sc ℓ s c al rs sub R ex δ t' r M lv) : ∀ b ∈ X.live, b ∈ lv := by
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, hp, -⟩, -⟩ := h
  exact fun b hb => hp.symm.subset (List.mem_append_right _ hb)

/-- A store into a frame slot keeps the allocator. -/
theorem allocAt_slot {X : Ctx} {M : MachineState} {g : LHeap} {lv : List Hole} {v : Word} {o : Nat}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (ho : o < 0x380) (hA : AllocAt X.env.alloc M g lv) :
    AllocAt X.env.alloc (M.setMem (X.sp + BitVec.ofNat 64 o) v) g lv := by
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hss := X.env.stat_le_stack
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have e : (X.sp + BitVec.ofNat 64 o).toNat = X.sp.toNat + o := toNat_add_ofNat (by omega)
  exact Auto.allocAt_setMem hA (Auto.keepA_out hA.1 ⟨by omega, by omega⟩)

/-- A store into another frame slot keeps a slot. -/
theorem sm_slot {X : Ctx} {M : MachineState} {v : Word} {o d : Nat} (ho : o < 0x380) (hd : d < 0x380) (h : o ≠ d) :
    (M.setMem (X.sp + BitVec.ofNat 64 d) v).getMem (X.at_ o) = M.getMem (X.at_ o) :=
  sm_off (by omega) (by omega) h

/-- `NF`'s slots: in the frame, none of the query body's. -/
theorem nfSlots_ne : ∀ o ∈ nfSlots, o < 0x380 ∧ o ≠ 0x1a8 ∧ o ≠ 0x1b0 ∧ o ≠ 0x1b8 ∧ o ≠ 0x1e0 ∧ o ≠ 0x1e8 ∧
    o ≠ 0x1a0 ∧ o ≠ 0x198 ∧ o ≠ 0x1c0 ∧ o ≠ 0x190 ∧ o ≠ 0x188 ∧ o ≠ 0x180 ∧ o ≠ 0x168 := by
  decide

/-- **N819 from the state after `Subspace::at`'s return** and the stores of labels 801 to 812. -/
theorem n819_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {k : Nat} {b : E}
    {t' : Model.TState} {r r' regs r1 : Reg → Word} {M Ms m1 : MachineState} {lv : List Hole} {g : LHeap}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (h16 : (X.regs .x2).toNat % 16 = 0) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hN : NFL X cfg sc ℓ s c al rs sub R [] (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length))
      t' r M lv)
    (hk : k < R.queries.length) (hRs : Rest X (batchedRest X cfg sc ℓ s c al rs sub R k b) t')
    (hPRs : PRest X (batchedRestFail X cfg sc ℓ s c al rs sub R k b) t')
    (hAt : AllocAt X.env.alloc M g lv)
    (hhi : g.list.hi ≤ X.τ + (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length) +
      grownP al.length s.glued.length))
    (hfs : FrameW (StepW X.env lv (X.regs .x2)) M Ms) (hsS : ∀ o ∈ nfSlots, Ms.getMem (X.at_ o) = M.getMem (X.at_ o))
    (hcs : Ms.code = M.code) (hAS : AllocAt X.env.alloc Ms g lv)
    (s1a8 : Ms.getMem (X.at_ 0x1a8) = BitVec.ofNat 64 (16 * (R.queries.length - k)))
    (s1b0 : Ms.getMem (X.at_ 0x1b0) = Ms.getMem (X.at_ 0x1a8))
    (s1b8 : Ms.getMem (X.at_ 0x1b8) = BitVec.ofNat 64 (8 * (R.queries.length - k)))
    (s1e0 : Ms.getMem (X.at_ 0x1e0) = (Model.limbs b).1) (s1e8 : Ms.getMem (X.at_ 0x1e8) = (Model.limbs b).2)
    (s198 : Ms.getMem (X.at_ 0x198) = M.getMem (X.at_ 0x148) + BitVec.ofNat 64 (8 * k))
    (s1a0 : Ms.getMem (X.at_ 0x1a0) = M.getMem (X.at_ 0x118) + BitVec.ofNat 64 (16 * k))
    (s1c0 : Ms.getMem (X.at_ 0x1c0) = M.getMem (X.at_ 0x2f0) + BitVec.ofNat 64 (16 * k))
    (h2r : regs .x2 = X.sp) (h10 : regs .x10 = X.sp + 768#64) (h12 : regs .x12 = R.queries.getD k 0)
    (hk1 : ∀ a, ¬ HeapW X.env lv [] (SretOut GenF.Layouts.Vec.byteSize) regs Ms a → m1.getMem a = Ms.getMem a)
    (hc1 : m1.code = Ms.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length) +
        grownP al.length s.glued.length)) (atP sub regs Ms) live' ∧
      AtPost sub lv [] (X.τ + (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length) +
        grownP al.length s.glued.length)) regs Ms r1 m1 live')
    (r2 : r' .x2 = X.sp) (r9 : r' .x9 = BitVec.ofNat 64 (X.logN - al.length)) (r20 : EReg r' .x20 .x21 (R.qw.getD k 0))
    (r22 : r' .x22 = R.queries.getD k 0) (r25 : r' .x25 = BitVec.ofNat 64 (R.words.getD k []).length)
    (r26 : RowAt X M (r' .x26) (R.words.getD k [])) :
    N819 X cfg sc ℓ s c al rs sub R k b t' r' m1 := by
  obtain ⟨h', live', hA1, hpr, bufs, hkv, hfr1, hfr2⟩ := hpost
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hk1' : FrameW (StepW X.env lv (X.regs .x2)) Ms m1 := fun a ha => hk1 a fun hw => ha (rootsW hlo hhi2 h2r h10 hw)
  have hk2 := hfs.trans hk1' fun _ h => h
  have sk : ∀ o, o + 8 ≤ 0x380 → (o + 8 ≤ 0x300 ∨ 0x318 ≤ o) → m1.getMem (X.at_ o) = Ms.getMem (X.at_ o) :=
    fun o ho hs => by
      refine slot_kept hlo hhi2 hk1 h2r (by omega) ?_
      have eo := Ctx.at_toNat hlo hhi2 (o := o) (by omega)
      have e3 := Ctx.at_toNat hlo hhi2 (o := 0x300) (by omega)
      unfold SretOut
      rw [h10, show X.sp + 768#64 = X.at_ 0x300 from rfl, e3, eo]
      simp only [GenF.Layouts.Vec.byteSize]
      omega
  have hsl : ∀ o ∈ nfSlots, m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => by
    rw [sk o (by have := nfSlots_out o ho; omega) (by have := nfSlots_out o ho; omega), hsS o ho]
  obtain ⟨roots, hr, hrl⟩ := roots_len (X.logN - al.length)
  obtain ⟨hsr, hrL, hat⟩ := sub_len hN.1
  have hhi1 := hi_post hAS.1 hhi hA1.1 hpr hok.2.1
  have hN' := nfl_keep (exn := bufs) (δ' := readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length) +
    allocP (8 * rootsLen (X.logN - al.length))) hlo hhi2 h16 hae hP hN hk2 hsl (hc1.trans hcs) r2 hA1 hfr1 hfr2 (by
      simp only [atP, abuf, allocP, GenF.Layouts.K.byteSize, hsr, hrL] at hhi1 ⊢
      omega)
  rw [List.nil_append] at hN'
  refine ⟨live', bufs, ⟨hN', hk, ⟨(sk _ (by omega) (by omega)).trans s1e0, (sk _ (by omega) (by omega)).trans s1e8⟩,
    (sk _ (by omega) (by omega)).trans s1a8, (sk _ (by omega) (by omega)).trans
      (s1b0.trans (sk _ (by omega) (by omega)).symm), (sk _ (by omega) (by omega)).trans s1b8,
    ⟨?_, ?_, ?_⟩, r20, r22, r25, rowAt_keep hP hAt hlo' (nfl_live hN) hk2 r26, hRs, hPRs⟩, ?_, r9⟩
  · simp only [Pl.get]
    rw [sk _ (by omega) (by omega), s198, hsl _ (by decide)]
  · simp only [Pl.get]
    rw [sk _ (by omega) (by omega), s1a0, hsl _ (by decide)]
  · simp only [Pl.get]
    rw [sk _ (by omega) (by omega), s1c0, hsl _ (by decide)]
  · rw [h10, h12] at hkv
    exact hkv

/-- The frame after the stores of labels 801 to 812. -/
abbrev ch8 (X : Ctx) (M : MachineState) (v1 v2 v3 v4 v5 v6 v7 v8 : Word) : MachineState :=
  ((((((((M.setMem (X.sp + 424#64) v1).setMem (X.sp + 432#64) v2).setMem (X.sp + 440#64) v3).setMem
    (X.sp + 480#64) v4).setMem (X.sp + 488#64) v5).setMem (X.sp + 416#64) v6).setMem (X.sp + 408#64) v7).setMem
    (X.sp + 448#64) v8)

/-- **The stores of labels 801 to 812** are a step's write, keep `NF`'s slots, the code and the allocator. -/
theorem ch8_facts {X : Ctx} {M : MachineState} {g : LHeap} {lv : List Hole} {v1 v2 v3 v4 v5 v6 v7 v8 : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (hA : AllocAt X.env.alloc M g lv) :
    FrameW (StepW X.env lv (X.regs .x2)) M (ch8 X M v1 v2 v3 v4 v5 v6 v7 v8) ∧
    (∀ o ∈ nfSlots, (ch8 X M v1 v2 v3 v4 v5 v6 v7 v8).getMem (X.at_ o) = M.getMem (X.at_ o)) ∧
    (ch8 X M v1 v2 v3 v4 v5 v6 v7 v8).code = M.code ∧ AllocAt X.env.alloc (ch8 X M v1 v2 v3 v4 v5 v6 v7 v8) g lv ∧
    (ch8 X M v1 v2 v3 v4 v5 v6 v7 v8).getMem (X.at_ 0x1a8) = v1 ∧
    (ch8 X M v1 v2 v3 v4 v5 v6 v7 v8).getMem (X.at_ 0x1b0) = v2 ∧
    (ch8 X M v1 v2 v3 v4 v5 v6 v7 v8).getMem (X.at_ 0x1b8) = v3 ∧
    (ch8 X M v1 v2 v3 v4 v5 v6 v7 v8).getMem (X.at_ 0x1e0) = v4 ∧
    (ch8 X M v1 v2 v3 v4 v5 v6 v7 v8).getMem (X.at_ 0x1e8) = v5 ∧
    (ch8 X M v1 v2 v3 v4 v5 v6 v7 v8).getMem (X.at_ 0x1a0) = v6 ∧
    (ch8 X M v1 v2 v3 v4 v5 v6 v7 v8).getMem (X.at_ 0x198) = v7 ∧
    (ch8 X M v1 v2 v3 v4 v5 v6 v7 v8).getMem (X.at_ 0x1c0) = v8 := by
  have f (o : Nat) (ho : o < 0x380) {m m' : MachineState} {v : Word}
      (h : FrameW (StepW X.env lv (X.regs .x2)) m m') :
      FrameW (StepW X.env lv (X.regs .x2)) m (m'.setMem (X.sp + BitVec.ofNat 64 o) v) := fw_slot hlo ho h
  have a (o : Nat) (ho : o < 0x380) {m : MachineState} {v : Word} (h : AllocAt X.env.alloc m g lv) :
      AllocAt X.env.alloc (m.setMem (X.sp + BitVec.ofNat 64 o) v) g lv := allocAt_slot hlo hhi2 ho h
  have e (o : Nat) {m : MachineState} {v : Word} : (m.setMem (X.sp + BitVec.ofNat 64 o) v).getMem (X.at_ o) = v :=
    MachineState.getMem_setMem_eq
  have s (o d : Nat) (h : o < 0x380 ∧ d < 0x380 ∧ o ≠ d) {m : MachineState} {v : Word} :
      (m.setMem (X.sp + BitVec.ofNat 64 d) v).getMem (X.at_ o) = m.getMem (X.at_ o) := sm_slot h.1 h.2.1 h.2.2
  refine ⟨f _ (by decide) (f _ (by decide) (f _ (by decide) (f _ (by decide) (f _ (by decide) (f _ (by decide)
    (f _ (by decide) (f _ (by decide) (FrameW.refl _ _)))))))), fun o ho => ?_, rfl,
    a _ (by decide) (a _ (by decide) (a _ (by decide) (a _ (by decide) (a _ (by decide) (a _ (by decide)
    (a _ (by decide) (a _ (by decide) hA))))))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, e _⟩
  · obtain ⟨h0, n1, n2, n3, n4, n5, n6, n7, n8, -⟩ := nfSlots_ne o ho
    simp only [ch8]
    rw [sm_slot h0 (by decide) n8, sm_slot h0 (by decide) n7, sm_slot h0 (by decide) n6, sm_slot h0 (by decide) n5,
      sm_slot h0 (by decide) n4, sm_slot h0 (by decide) n3, sm_slot h0 (by decide) n2, sm_slot h0 (by decide) n1]
  · rw [s 424 448 (by decide), s 424 408 (by decide), s 424 416 (by decide), s 424 488 (by decide),
      s 424 480 (by decide), s 424 440 (by decide), s 424 432 (by decide)]
    exact e _
  · rw [s 432 448 (by decide), s 432 408 (by decide), s 432 416 (by decide), s 432 488 (by decide),
      s 432 480 (by decide), s 432 440 (by decide)]
    exact e _
  · rw [s 440 448 (by decide), s 440 408 (by decide), s 440 416 (by decide), s 440 488 (by decide),
      s 440 480 (by decide)]
    exact e _
  · rw [s 480 448 (by decide), s 480 408 (by decide), s 480 416 (by decide), s 480 488 (by decide)]
    exact e _
  · rw [s 488 448 (by decide), s 488 408 (by decide), s 488 416 (by decide)]
    exact e _
  · rw [s 416 448 (by decide), s 416 408 (by decide)]
    exact e _
  · rw [s 408 448 (by decide)]
    exact e _

/-- A load from the heap after the stores of labels 801 to 805. -/
theorem rd5 {X : Ctx} {M : MachineState} {a v1 v2 v3 v4 v5 : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (ha : a.toNat < X.env.stackLimit.toNat) :
    (((((M.setMem (X.sp + 424#64) v1).setMem (X.sp + 432#64) v2).setMem (X.sp + 440#64) v3).setMem
      (X.sp + 480#64) v4).setMem (X.sp + 488#64) v5).getMem a = M.getMem a := by
  rw [heap_sm (o := 488) hlo (by decide) ha, heap_sm (o := 480) hlo (by decide) ha,
    heap_sm (o := 440) hlo (by decide) ha, heap_sm (o := 432) hlo (by decide) ha, heap_sm (o := 424) hlo (by decide) ha]

/-- **`n` bytes of the frame from `sp + o` are readable** by a callee at `sp`. -/
theorem readOk9 {X : Ctx} {top : Word} {M : MachineState} (hW : WindowsH X.env top M)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (h16 : (X.regs .x2).toNat % 16 = 0) {o k : Nat} (h8 : o % 8 = 0) (hk8 : k % 8 = 0) (hk : o + k ≤ 0x380) :
    ReadOk X.env X.sp (X.sp + BitVec.ofNat 64 o) k := by
  have hsl := hW.stackLimit_ge
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have e : (X.sp + BitVec.ofNat 64 o).toNat = X.sp.toNat + o := toNat_add_ofNat (by omega)
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · exact .inl h0
  refine .inr ⟨(inWindow_iff (w := _)).2 (.inr ⟨?_, ?_⟩), .inr (by rw [e]; omega)⟩ <;>
    rw [e] <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] <;> omega

/-- `16 (q - k)` is no zero word for `k < q < 2^60`. -/
theorem cnt_ne {q k : Nat} (hk : k < q) (hq : q < 2 ^ 60) : BitVec.ofNat 64 (16 * (q - k)) ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  simp at this
  omega

/-- The frame after the stores of labels 801 to 805. -/
abbrev ch5 (X : Ctx) (M : MachineState) (v1 v2 v3 v4 v5 : Word) : MachineState :=
  ((((M.setMem (X.sp + 424#64) v1).setMem (X.sp + 432#64) v2).setMem (X.sp + 440#64) v3).setMem
    (X.sp + 480#64) v4).setMem (X.sp + 488#64) v5

/-- The frame after the stores of labels 801 to 806. -/
abbrev ch6 (X : Ctx) (M : MachineState) (v1 v2 v3 v4 v5 v6 : Word) : MachineState :=
  (ch5 X M v1 v2 v3 v4 v5).setMem (X.sp + 416#64) v6

/-- The frame after the stores of labels 801 to 807. -/
abbrev ch7 (X : Ctx) (M : MachineState) (v1 v2 v3 v4 v5 v6 v7 : Word) : MachineState :=
  (ch6 X M v1 v2 v3 v4 v5 v6).setMem (X.sp + 408#64) v7

theorem rd6 {X : Ctx} {M : MachineState} {a v1 v2 v3 v4 v5 v6 : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (ha : a.toNat < X.env.stackLimit.toNat) :
    (ch6 X M v1 v2 v3 v4 v5 v6).getMem a = M.getMem a := by
  rw [heap_sm (o := 416) hlo (by decide) ha]; exact rd5 hlo ha

theorem rd7 {X : Ctx} {M : MachineState} {a v1 v2 v3 v4 v5 v6 v7 : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (ha : a.toNat < X.env.stackLimit.toNat) :
    (ch7 X M v1 v2 v3 v4 v5 v6 v7).getMem a = M.getMem a := by
  rw [heap_sm (o := 408) hlo (by decide) ha]; exact rd6 hlo ha

theorem rd8 {X : Ctx} {M : MachineState} {a v1 v2 v3 v4 v5 v6 v7 v8 : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (ha : a.toNat < X.env.stackLimit.toNat) :
    (ch8 X M v1 v2 v3 v4 v5 v6 v7 v8).getMem a = M.getMem a := by
  rw [heap_sm (o := 448) hlo (by decide) ha]; exact rd7 hlo ha

/-- **`Subspace::at`'s preconditions after the stores of labels 801 to 812**: the subspace, the allocator. -/
theorem pre_ch8 {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {ex : List Hole} {δ : Nat}
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} {lv : List Hole} {v1 v2 v3 v4 v5 v6 v7 v8 : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (h16 : (X.regs .x2).toNat % 16 = 0) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hN : NFL X cfg sc ℓ s c al rs sub R ex δ t' r M lv) (h2 : r .x2 = X.sp) :
    (∃ bs, SubspaceAtH (ch8 X M v1 v2 v3 v4 v5 v6 v7 v8) (X.at_ 544) sub bs ∧ ∀ b ∈ bs, b ∈ lv) ∧
    ∃ h, AllocAt X.env.alloc (ch8 X M v1 v2 v3 v4 v5 v6 v7 v8) h lv ∧ (∀ b ∈ ([] : List Hole), b ∈ lv) ∧
      h.list.hi ≤ X.τ + (δ + grownP al.length s.glued.length) := by
  have hN0 := hN
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, g, -, -, -, -, hAt, -, -, hhi, -⟩, -⟩ := hN0
  obtain ⟨hfs, hsS, hcs, hAS, -⟩ := ch8_facts (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4) (v5 := v5) (v6 := v6)
    (v7 := v7) (v8 := v8) hlo hhi2 hAt
  have hN' := nfl_keep (exn := []) (δ' := δ) hlo hhi2 h16 hae hP hN hfs hsS hcs h2 hAS (List.Perm.refl _)
    (fun b hb => by cases hb) hhi
  obtain ⟨-, -, ⟨_, bSub, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, hp, -, -, -, -, hSb, -⟩, -⟩ := hN'
  exact ⟨⟨bSub, hSb, fun b hb => hp.symm.subset (by simp only [List.mem_append, hb, true_or, or_true])⟩, g, hAS,
    (fun b hb => by cases hb), hhi⟩

/-- **N819 from `Subspace::at`'s return** after the stores of labels 801 to 812, the loads of labels 813 to 818. -/
theorem n819_ch8 {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {k : Nat} {b : E}
    {t' : Model.TState} {r r' regs r1 : Reg → Word} {M m1 : MachineState} {lv : List Hole} {g : LHeap}
    {v1 v2 v3 v4 v5 p29 p30 p7 : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (h16 : (X.regs .x2).toNat % 16 = 0) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hN : NFL X cfg sc ℓ s c al rs sub R [] (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length))
      t' r M lv)
    (hk : k < R.queries.length) (hRs : Rest X (batchedRest X cfg sc ℓ s c al rs sub R k b) t')
    (hPRs : PRest X (batchedRestFail X cfg sc ℓ s c al rs sub R k b) t')
    (hAt : AllocAt X.env.alloc M g lv)
    (hhi : g.list.hi ≤ X.τ + (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length) +
      grownP al.length s.glued.length))
    (hv1 : v1 = BitVec.ofNat 64 (16 * (R.queries.length - k)))
    (hv2 : v2 = BitVec.ofNat 64 (16 * (R.queries.length - k)))
    (hv3 : v3 = BitVec.ofNat 64 (8 * (R.queries.length - k))) (hv4 : v4 = (Model.limbs b).1)
    (hv5 : v5 = (Model.limbs b).2)
    (hp29 : p29 = M.getMem (X.at_ 280) + BitVec.ofNat 64 (16 * k))
    (hp30 : p30 = M.getMem (X.at_ 328) + BitVec.ofNat 64 (8 * k))
    (hp7 : p7 = M.getMem (X.at_ 752) + BitVec.ofNat 64 (16 * k))
    (s29 : p29.toNat < X.env.stackLimit.toNat) (s29' : (p29 + 8#64).toNat < X.env.stackLimit.toNat)
    (s30 : p30.toNat < X.env.stackLimit.toNat) (s7 : p7.toNat < X.env.stackLimit.toNat)
    (s7' : (p7 + 8#64).toNat < X.env.stackLimit.toNat)
    (qv : M.getMem p30 = R.queries.getD k 0) (e1 : M.getMem p7 = (Model.limbs (R.qw.getD k 0)).1)
    (e2 : M.getMem (p7 + 8#64) = (Model.limbs (R.qw.getD k 0)).2)
    (wv : M.getMem (p29 + 8#64) = BitVec.ofNat 64 (R.words.getD k []).length)
    (wr : RowAt X M (M.getMem p29) (R.words.getD k []))
    (h2r : regs .x2 = X.sp) (h10 : regs .x10 = X.sp + 768#64)
    (h12 : regs .x12 = (ch7 X M v1 v2 v3 v4 v5 p29 p30).getMem p30)
    (hk1 : ∀ a, ¬ HeapW X.env lv [] (SretOut GenF.Layouts.Vec.byteSize) regs (ch8 X M v1 v2 v3 v4 v5 p29 p30 p7) a →
      m1.getMem a = (ch8 X M v1 v2 v3 v4 v5 p29 p30 p7).getMem a)
    (hc1 : m1.code = (ch8 X M v1 v2 v3 v4 v5 p29 p30 p7).code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length) +
        grownP al.length s.glued.length)) (atP sub regs (ch8 X M v1 v2 v3 v4 v5 p29 p30 p7)) live' ∧
      AtPost sub lv [] (X.τ + (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length) +
        grownP al.length s.glued.length)) regs (ch8 X M v1 v2 v3 v4 v5 p29 p30 p7) r1 m1 live')
    (r2 : r' .x2 = X.sp) (r9 : r' .x9 = BitVec.ofNat 64 (X.logN - al.length))
    (r20 : r' .x20 = (ch7 X M v1 v2 v3 v4 v5 p29 p30).getMem p7)
    (r21 : r' .x21 = (ch8 X M v1 v2 v3 v4 v5 p29 p30 p7).getMem (p7 + 8#64))
    (r22 : r' .x22 = (ch7 X M v1 v2 v3 v4 v5 p29 p30).getMem p30)
    (r25 : r' .x25 = (ch6 X M v1 v2 v3 v4 v5 p29).getMem (p29 + 8#64))
    (r26 : r' .x26 = (ch5 X M v1 v2 v3 v4 v5).getMem p29) :
    N819 X cfg sc ℓ s c al rs sub R k b t' r' m1 := by
  obtain ⟨hfs, hsS, hcs, hAS, f1, f2, f3, f4, f5, f6, f7, f8⟩ := ch8_facts (v1 := v1) (v2 := v2) (v3 := v3)
    (v4 := v4) (v5 := v5) (v6 := p29) (v7 := p30) (v8 := p7) hlo hhi2 hAt
  refine n819_of hlo hhi2 h16 hae hP hN hk hRs hPRs hAt hhi hfs hsS hcs hAS (f1.trans hv1)
    (f2.trans (hv2.trans (f1.trans hv1).symm)) (f3.trans hv3) (f4.trans hv4) (f5.trans hv5) (f7.trans hp30)
    (f6.trans hp29) (f8.trans hp7) h2r h10 (h12.trans ((rd7 hlo s30).trans qv)) hk1 hc1 hpost r2 r9
    ⟨r20.trans ((rd7 hlo s7).trans e1), r21.trans ((rd8 hlo s7').trans e2)⟩ (r22.trans ((rd7 hlo s30).trans qv))
    (r25.trans ((rd6 hlo s29').trans wv)) ?_
  rw [r26, rd5 hlo s29]
  exact wr

/-- **The budget after a non-final level's batched queries is within `vsoP`**, with the growth so far. -/
theorem a9_le {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ na ng : Nat} (hOk : LvOk X cfg ℓ)
    (hna : na ≤ cfg.folds.sum) (hng : ng ≤ 2 * (cfg.folds.length - 1)) :
    prefixP X.logN cfg X.cs ℓ + levelP X.logN cfg X.cs ℓ + grownP na ng ≤ vsoP X.logN X.rate X.cs := by
  have hgr := grownP_le hna hng
  obtain ⟨hd, hr, -, hl⟩ := hOk
  have hp := prefix_levels (logN := X.logN) (cs := X.cs) hr ℓ hl
  have hge : levelP X.logN cfg X.cs ℓ ≤
      levelsP X.logN cfg X.cs ((pairsOf cfg).drop ℓ) ℓ (aBefore cfg ℓ) (prevOf X.logN cfg ℓ) := by
    rw [drop_pairs hr hl]
    simp only [levelsP, levelP, muOf]
    split_ifs <;> omega
  simp only [vsoP, prefixP, baseP, hd, pairsOf] at hp hge ⊢
  linarith

/-- **An allocation inside query `k`'s body out of room: no room for `vsoP`** (the stop's disjunct). -/
theorem a9_room {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E} {ng d s k : Nat}
    (hOk : LvOk X cfg ℓ) (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ) (hne : ℓ ≠ cfg.folds.length - 1)
    (hng : ng = 2 * ℓ) (hk : k < cfg.queries.getD ℓ 0)
    (hds : d + s ≤ readsP X cfg ℓ al + (k + 1) * queryNFP (foldOf cfg ℓ) (X.logN - al.length))
    (h : ¬ Room X.env.alloc (X.τ + (d + grownP al.length ng)) s) :
    ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  have hb := a9_le hOk (a7_na hOk hal) (ng := ng) (by have := hOk.2.2.2; omega)
  have hl := reads_level (X := X) hne hal
  have hm : (k + 1) * queryNFP (foldOf cfg ℓ) (X.logN - al.length) ≤
      cfg.queries.getD ℓ 0 * queryNFP (foldOf cfg ℓ) (X.logN - al.length) := Nat.mul_le_mul_right _ hk
  unfold Room at h ⊢
  omega

/-- `Subspace::at`'s allocation is the first of query `k`'s. -/
theorem atP_le {μ f d k : Nat} {sub : Model.SubspaceRust} (h : Model.SubspaceRust.new μ = some sub)
    (regs : Reg → Word) (m : MachineState) :
    d + k * queryNFP f μ + atP sub regs m ≤ d + (k + 1) * queryNFP f μ := by
  obtain ⟨hsr, hrL, -⟩ := sub_len h
  have e : atP sub regs m = allocP (GenF.Layouts.K.byteSize * rootsLen μ) := by
    simp only [atP, hsr, hrL]; rfl
  have hq : allocP (GenF.Layouts.K.byteSize * rootsLen μ) ≤ queryNFP f μ := by unfold queryNFP; omega
  rw [Nat.succ_mul]
  omega

-- The executor's run over labels 799 to 818 and the call's goals.
set_option maxHeartbeats 600000 in
set_option rv_sym.heap true in
/-- **The loop's head to `Subspace::at`'s return** (labels 799 to 818). -/
theorem a9_r1 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R k b (hH : Hyp env p i L n need X Q ret top)
    (k819 : ∀ t' r M, N819 X cfg sc ℓ s c al rs sub R k b t' r M → AtV p i Q ret top rest 1638 r M)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) (hC : C7At X cfg sc ℓ s c al rs sub R k b t' r M) :
    AtV p i Q ret top rest 1598 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨hN, hk, ⟨e8, e27⟩, hk0, e9, e24, e28, e23, e10, e12, ⟨c30, c29, c7⟩, hRs, hPRs⟩ := hC
  obtain ⟨lv, hL9⟩ := nfl_of hN
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hL9' := hL9
  obtain ⟨hsub, hℓ, ⟨bRd, bSub, bH, bHi, bO, bQ, bW, bWd, bV, bS, bR, bF, bA, bG, g, hOk, hG, hV, hLc, hAt, hperm,
    hfr, hhi, hTr, hRd, hSb, hRA⟩, hmore⟩ := hL9'
  have hFr := hV.1
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h16 : (X.regs .x2).toNat % 16 = 0 := by rw [hx2]; exact F.al
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hlv := nfl_live hL9
  have hq := q_bound hRA
  obtain ⟨hql, hhl, hol, hwl, hwl'⟩ := hmore.2.2.2.2.2.2.2.2
  have hal := hmore.2.2.2.2.2.1
  have hmore' := hmore.2.2.2.2.2.2
  have smore := Stash9.mk hmore
  clear hmore
  -- the row's slice, the query and its weight
  obtain ⟨-, -, -, -, -, -, ⟨capQ, -, -, hbQ⟩, hEW, ⟨capW, -, -, hbW⟩⟩ := hRA
  have hown : ∀ l : List Hole, (∀ b ∈ l, b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++
      (bRd ++ bSub ++ bH ++ bHi ++ bO ++ bQ ++ bW ++ bWd ++ []) ++ X.live) → ∀ b ∈ l, b ∈ lv :=
    fun l hl b hb => hperm.symm.subset (hl b hb)
  obtain ⟨w8, wlo, whi, wkc, wel⟩ := body_at hbW hAt (hown _ fun b hb => by
    simp only [List.mem_append, hb, true_or, or_true]) (k := k) (by omega) (by decide)
  obtain ⟨q8, qlo, qhi, qkc, qel⟩ := body_at hbQ hAt (hown _ fun b hb => by
    simp only [List.mem_append, hb, true_or, or_true]) (k := k) hk (by decide)
  obtain ⟨capE, ptrE, bufE, ebsE, -, hpE, hlE, hleE, hltE, hwE, hbufE, hebE, helE, hbsE⟩ := hEW
  simp only [List.length_map, qw_len] at hlE hleE helE
  have hEb : BodyAtH 16 (fun M a e => EAtH M a e) M capE ptrE (R.qw.map Model.limbs) bufE :=
    ⟨by simp [qw_len]; omega, hltE, hwE, hbufE, fun j hj => (helE j (by simpa [qw_len] using hj)
      (by rw [hebE]; simpa [qw_len] using hj)).1⟩
  have hbWs : ∀ b ∈ bW, b ∈ lv := hown _ fun b hb => by simp only [List.mem_append, hb, true_or, or_true]
  have hbE : ∀ b ∈ bufE, b ∈ lv := fun b hb => hbWs b (hbsE ▸ List.mem_append_left _ hb)
  obtain ⟨e8', elo, ehi, ekc, eel⟩ := body_at hEb hAt hbE (k := k) (by simp [qw_len]; omega) (by decide)
  simp only [GenF.Layouts.Vec.ptr, X.at_add] at hpE
  have hae := F.hae
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hal' := hmore'.1
  have hgl := hmore'.2.1
  have c29' : r .x29 = M.getMem (X.at_ 280) + BitVec.ofNat 64 (16 * k) := c29
  have c30' : r .x30 = M.getMem (X.at_ 328) + BitVec.ofNat 64 (8 * k) := c30
  have c7' : r .x7 = M.getMem (X.at_ 752) + BitVec.ofNat 64 (16 * k) := c7
  have hp7 : M.getMem (X.at_ 752) = ptrE := hpE
  simp only [GenF.Layouts.SliceE.byteSize] at whi wel
  have hWe := hWM.heapEnd_le
  have t29 : (r .x29).toNat = (M.getMem (X.at_ 280)).toNat + 16 * k := by rw [c29']; exact toNat_add_ofNat (by omega)
  have t29' : (r .x29 + 8#64).toNat = (M.getMem (X.at_ 280)).toNat + 16 * k + 8 := by
    rw [toNat_add_ofNat (by omega), t29]
  have t30 : (r .x30).toNat = (M.getMem (X.at_ 328)).toNat + 8 * k := by rw [c30']; exact toNat_add_ofNat (by omega)
  have t7 : (r .x7).toNat = ptrE.toNat + 16 * k := by rw [c7', hp7]; exact toNat_add_ofNat (by omega)
  have t7' : (r .x7 + 8#64).toNat = ptrE.toNat + 16 * k + 8 := by rw [toNat_add_ofNat (by omega), t7]
  have w29 : inWindow (r .x29) 8 = true := hWM.heap (by omega) (by omega)
  have w29' : inWindow (r .x29 + 8#64) 8 = true := hWM.heap (by omega) (by omega)
  have w30 : inWindow (r .x30) 8 = true := hWM.heap (by omega) (by omega)
  have w7 : inWindow (r .x7) 8 = true := hWM.heap (by omega) (by omega)
  have w7' : inWindow (r .x7 + 8#64) 8 = true := hWM.heap (by omega) (by omega)
  have a29 : (r .x29).toNat % 8 = 0 := by omega
  have a29' : (r .x29 + 8#64).toNat % 8 = 0 := by omega
  have a30 : (r .x30).toNat % 8 = 0 := by omega
  have a7 : (r .x7).toNat % 8 = 0 := by omega
  have a7' : (r .x7 + 8#64).toNat % 8 = 0 := by omega
  have s29 : (r .x29).toNat < X.env.stackLimit.toNat := by omega
  have s29' : (r .x29 + 8#64).toNat < X.env.stackLimit.toNat := by omega
  have s30 : (r .x30).toNat < X.env.stackLimit.toNat := by omega
  have s7 : (r .x7).toNat < X.env.stackLimit.toNat := by omega
  have s7' : (r .x7 + 8#64).toNat < X.env.stackLimit.toNat := by omega
  have qv : M.getMem (r .x30) = R.queries.getD k 0 := by
    rw [c30', List.getD_eq_getElem _ _ hk]; exact qel
  have hkw : k < R.qw.length := by simp only [qw_len]; omega
  have e1 : M.getMem (r .x7) = (Model.limbs (R.qw.getD k 0)).1 := by
    have := eel.1
    rw [c7', hp7, List.getD_eq_getElem _ _ hkw]
    simpa [GenF.Layouts.E.c0] using this
  have e2 : M.getMem (r .x7 + 8#64) = (Model.limbs (R.qw.getD k 0)).2 := by
    have := eel.2
    rw [c7', hp7, List.getD_eq_getElem _ _ hkw]
    simpa [GenF.Layouts.E.c1] using this
  have wv : M.getMem (r .x29 + 8#64) = BitVec.ofNat 64 (R.words.getD k []).length := by
    rw [c29', List.getD_eq_getElem _ _ (by omega)]; exact (rowAt_of wel).2
  have wr : RowAt X M (M.getMem (r .x29)) (R.words.getD k []) := by
    rw [c29', List.getD_eq_getElem _ _ (by omega)]; exact (rowAt_of wel).1
  clear t29 t29' t30 t7 t7' wel qel eel
  have st2 := Stash9.mk (And.intro hae <| And.intro hP <| And.intro hal' <| And.intro hgl <| And.intro w29 <|
    And.intro w29' <| And.intro w30 <| And.intro w7 <| And.intro w7' <| And.intro a29 <| And.intro a29' <|
    And.intro a30 <| And.intro a7 <| And.intro a7' <| And.intro s29 <| And.intro s29' <| And.intro s30 <|
    And.intro s7 <| And.intro s7' <| And.intro qv <| And.intro e1 <| And.intro e2 <| And.intro wv <|
    And.intro wr <| And.intro c29' <| And.intro c30' c7')
  clear hae hP hal' hgl w29 w29' w30 w7 w7' a29 a29' a30 a7 a7' s29 s29' s30 s7 s7' qv e1 e2 wv wr c29' c30' c7'
    hmore' hp7 hWe hkw
  have hR := And.intro h2 (And.intro e8 (And.intro e27 (And.intro e9 (And.intro e24 (And.intro e28 (And.intro e23
    (And.intro e10 (And.intro e12 (And.intro c30 (And.intro c29 c7))))))))))
  have stash := Stash9.mk (And.intro hN <| And.intro hL9 <| And.intro hk <| And.intro hk0 <| And.intro hRs <|
    And.intro hPRs <| And.intro hOk <| And.intro hG <| And.intro hV <| And.intro hLc <| And.intro hAt <|
    And.intro hperm <| And.intro hfr <| And.intro hhi <| And.intro hTr <| And.intro hRd <| And.intro hSb <|
    And.intro hsub <| And.intro hℓ <| And.intro hE <| And.intro hS <|
    And.intro hFr <| hcode)
  clear hN hL9 hk0 hRs hPRs hOk hG hV hLc hAt hperm hfr hhi hTr hRd hSb hsub hℓ hE hS hFr hcode
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1638, 1838] with [hL]
    using [F.hAt sub lv [] (X.τ + (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length) +
      grownP al.length s.glued.length))]
  all_goals obtain ⟨hae, hP, hal', hgl, w29, w29', w30, w7, w7', a29, a29', a30, a7, a7', s29, s29', s30, s7, s7',
    qv, e1, e2, wv, wr, c29', c30', c7'⟩ := Stash9.out st2
  · exact absurd (hR_8.symm.trans hc) (cnt_ne hk hq)
  · exact absurd hc (cnt_ne hk hq)
  all_goals try assumption
  · exact readOk9 hWM hlo hhi2 h16 (o := 544) (by decide) (by decide) (by decide)
  · obtain ⟨-, hN, -⟩ := Stash9.out stash
    exact (pre_ch8 hlo hhi2 h16 hae hP hN (by assumption)).1
  · obtain ⟨-, hN, -⟩ := Stash9.out stash
    exact (pre_ch8 hlo hhi2 h16 hae hP hN (by assumption)).2
  · intro fr st r' m' ⟨h10, hs⟩ ha
    obtain ⟨-, -, -, -, -, -, hOk, -, -, -, -, -, -, -, -, -, -, hsub, hℓ, -, hS, -⟩ := Stash9.out stash
    exact hS fr st r' m' ⟨h10, .inl (a9_room hOk hal' hℓ hgl (by rw [← hql]; exact hk) (atP_le hsub _ _) hs)⟩ ha
  · obtain ⟨-, hN, -, -, hRs, hPRs, -, -, -, -, hAt, -, -, hhi, -⟩ := Stash9.out stash
    exact k819 _ _ _ (n819_ch8 hlo hhi2 h16 hae hP hN hk hRs hPRs hAt hhi rfl hR_8 rfl rfl rfl c29' c30' c7' s29
      s29' s30 s7 s7' qv e1 e2 wv wr rfl rfl rfl hret1_14 hret1_17 hret1_16 (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..))

/-- `novel_basis`'s growth depends on `what` only through its length. -/
theorem novelGrowP_len (count : Nat) : ∀ (xs ys : List Word) (len cap : Nat), xs.length = ys.length →
    novelGrowP count xs len cap = novelGrowP count ys len cap
  | [], [], _, _, _ => rfl
  | _ :: xs, _ :: ys, len, cap, h => by
    simp only [novelGrowP]
    rw [novelGrowP_len count xs ys _ _ (by simpa using h)]

/-- **A body in a block in use is a callee's readable, kept slice.** -/
theorem body_slice {α : Type} {sz : Nat} {El : MachineState → Word → α → Prop} {X : Ctx} {top : Word}
    {M : MachineState} {cap : Nat} {ptr sp : Word} {xs : List α} {bs lv : List Hole} {g : LHeap}
    (h : BodyAtH sz El M cap ptr xs bs) (hA : AllocAt X.env.alloc M g lv) (hsub : ∀ b ∈ bs, b ∈ lv)
    (hW : WindowsH X.env top M) (hsz : 0 < sz) :
    (xs = [] ∨ (ptr.toNat % 8 = 0 ∧ inWindow ptr (sz * xs.length) = true ∧
      (ptr.toNat + sz * xs.length ≤ X.env.stackLimit.toNat ∨ sp.toNat ≤ ptr.toNat))) ∧
    KeptH X.env lv [] sp ptr (sz * xs.length) := by
  rcases Nat.eq_zero_or_pos xs.length with h0 | h0
  · rw [h0, Nat.mul_zero]
    exact ⟨.inl (List.eq_nil_of_length_eq_zero h0), KeptH.zero⟩
  have hl := X.env.layout
  obtain ⟨p8, plo, phi, -, -⟩ := body_at h hA hsub h0 hsz
  obtain ⟨hle, -, -, hbuf, -⟩ := h
  have hm : sz * xs.length ≤ sz * cap := Nat.mul_le_mul_left _ hle
  rcases hbuf with ⟨h0', -⟩ | ⟨-, b, rfl, ha, hs⟩
  · have := Nat.mul_le_mul_left sz (show 1 ≤ cap by omega); omega
  have hb := hsub b (by simp)
  have hm' := hA.1.2.2.1.block b hb
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  have := le_alignSize (sz * cap)
  simp only [Hole.stop] at hm'
  refine ⟨.inr ⟨p8, hW.heap (by omega) (by omega), .inl (by omega)⟩, KeptH.of_block hb (by simp) (by omega)
    (by simp only [Hole.stop]; omega) (by omega) (by simp only [Hole.stop]; omega)⟩

/-- **`what` as `novel_eval`'s slice**: a `Vec<K>` in blocks in use. -/
theorem kvec_slice {X : Ctx} {top : Word} {M : MachineState} {o : Nat} {sp : Word} {ks : List Word}
    {bs lv : List Hole} {g : LHeap} (h : KVecAtH M (X.at_ o) ks bs) (hA : AllocAt X.env.alloc M g lv)
    (hsub : ∀ b ∈ bs, b ∈ lv) (hW : WindowsH X.env top M) :
    KSliceH X.env sp (M.getMem (X.at_ (o + 8))) (M.getMem (X.at_ (o + 16))) ks M ∧
    KeptH X.env lv [] sp (M.getMem (X.at_ (o + 8))) (GenF.Layouts.K.byteSize * ks.length) := by
  obtain ⟨cap, ptr, buf, ebs, -, hp, hl, hle, hc, hf, hbuf, hebl, he, rfl⟩ := h
  simp only [GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, X.at_add] at hp hl
  rw [hp, hl]
  have hB : BodyAtH GenF.Layouts.K.byteSize (fun M a k => M.getMem a = k) M cap ptr ks buf :=
    ⟨hle, hc, hf, hbuf, fun j hj => (he j hj (by omega)).1⟩
  obtain ⟨h1, h2⟩ := body_slice (sp := sp) hB hA (fun b hb => hsub b (List.mem_append_left _ hb)) hW (by decide)
  have hm : GenF.Layouts.K.byteSize * ks.length ≤ GenF.Layouts.K.byteSize * cap := Nat.mul_le_mul_left _ hle
  exact ⟨⟨rfl, ⟨by omega, fun j hj => (he j hj (by omega)).1⟩, h1⟩, h2⟩

/-- **`high` as `novel_eval`'s slice**: its slots' `Vec<E>` in blocks in use. -/
theorem sv_slice {X : Ctx} {top : Word} {M : MachineState} {sp : Word} {c p l : Nat} {xs : List E}
    {bs lv : List Hole} {g : LHeap} (h : SlotsVecH GenF.Layouts.E.byteSize EEl X M c p (some l) xs bs)
    (hA : AllocAt X.env.alloc M g lv) (hsub : ∀ b ∈ bs, b ∈ lv) (hW : WindowsH X.env top M) :
    ESliceH X.env sp (M.getMem (X.at_ p)) (M.getMem (X.at_ l)) xs M ∧
    KeptH X.env lv [] sp (M.getMem (X.at_ p)) (GenF.Layouts.E.byteSize * xs.length) := by
  obtain ⟨cap, -, hl, hB⟩ := h
  obtain ⟨h1, h2⟩ := body_slice (sp := sp) hB hA hsub hW (by decide)
  obtain ⟨hle, -, hf, -, he⟩ := hB
  have hm : GenF.Layouts.E.byteSize * xs.length ≤ GenF.Layouts.E.byteSize * cap := Nat.mul_le_mul_left _ hle
  refine ⟨⟨hl, ⟨by simp only [List.length_map]; omega, fun j hj => ?_⟩, h1⟩, h2⟩
  simp only [List.length_map] at hj
  simp only [List.getElem_map]
  exact he j hj

/-- `NFL`'s level facts. -/
theorem nfl_facts {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {ex : List Hole} {δ : Nat}
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} {lv : List Hole}
    (h : NFL X cfg sc ℓ s c al rs sub R ex δ t' r M lv) :
    LvOk X cfg ℓ ∧ al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧ ℓ ≠ cfg.folds.length - 1 ∧
      s.glued.length = 2 * ℓ ∧ R.queries.length = cfg.queries.getD ℓ 0 ∧ R.high.length = foldOf cfg ℓ ∧
      Model.SubspaceRust.new (X.logN - al.length) = some sub ∧ R.words.length = R.queries.length := by
  obtain ⟨hsub, hℓ, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hOk, -⟩, -, -, -, -, -, -, hal, hgl, hql, hhl, -,
    hwl, -⟩ := h
  exact ⟨hOk, hal, hℓ, hgl, hql, hhl, hsub, hwl⟩

/-- `what` as `BF64`s is `Subspace::at`'s value. -/
theorem whatW_map (sub : Model.SubspaceRust) (R : Reads) (k : Nat) :
    (whatW sub R k).map BF64.ofBitVec = sub.at (BF64.ofBitVec (R.queries.getD k 0)) := by
  simp only [whatW, List.map_map]
  exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)

/-- **A query's step that fails fails the rest** (`batchedRestFail`). -/
theorem step_fail {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {k : Nat} {b : E} {t' : Model.TState}
    (hk : k < R.queries.length) (hwl : R.words.length = R.queries.length)
    (h : ∀ w e, Model.batchedStep sub (X.logN - al.length) (Model.lanesOfRust ℓ) rs R.high b
      ((R.queries[k], w), e) = none) :
    batchedRestFail X cfg sc ℓ s c al rs sub R k b t' := by
  have hl : k < ((R.queries.zip R.words).zip R.qw).length := by simp [qw_len]; omega
  unfold batchedRestFail
  rw [List.drop_eq_getElem_cons hl, List.foldlM_cons]
  simp only [List.getElem_zip, h]
  trivial

/-- **`novel_eval`'s `none` fails the step.** -/
theorem step_novel {sub : Model.SubspaceRust} {R : Reads} {k μ : Nat} {lo : List Word → List E}
    {rs : List FoldRound} {b : E} (hk : k < R.queries.length)
    (h : Model.novelEvalRust R.high ((whatW sub R k).map BF64.ofBitVec) = none) (w : List Word) (e : E) :
    Model.batchedStep sub μ lo rs R.high b ((R.queries[k], w), e) = none := by
  rw [whatW_map, List.getD_eq_getElem _ _ hk] at h
  simp [Model.batchedStep, h]

/-- **`novel_eval`'s peak is the query budget's second part.** -/
theorem novel_le {μ f d k : Nat} {sub : Model.SubspaceRust} {high : List E} {R : Reads} {q : Nat}
    (h : Model.SubspaceRust.new μ = some sub) (hhl : high.length = f) :
    d + k * queryNFP f μ + allocP (8 * rootsLen μ) + novelP high.length (whatW sub R q) ≤
      d + (k + 1) * queryNFP f μ := by
  obtain ⟨-, hrL, hat⟩ := sub_len h
  have hn : novelP high.length (whatW sub R q) = novelP f (List.replicate (rootsLen μ) 0) := by
    unfold novelP
    rw [hhl, novelGrowP_len _ (whatW sub R q) (List.replicate (rootsLen μ) 0) 1 1 (by simp [whatW, hat, hrL])]
  have hq : queryNFP f μ = allocP (8 * rootsLen μ) + novelP f (List.replicate (rootsLen μ) 0) + lanesBP f := rfl
  rw [Nat.add_mul k 1 (queryNFP f μ), Nat.one_mul, hn]
  omega

/-- **A scoped call's write set from the frame** (no result slot): a step's at the entry's top. -/
theorem plainW {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M : MachineState} {a : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (h2 : regs .x2 = X.sp)
    (hw : HeapW X.env lv [] (fun _ _ _ => False) regs M a) : StepW X.env lv (X.regs .x2) a := by
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  unfold HeapW MayWriteH at hw
  rw [h2] at hw
  rcases hw with h | h | h | h
  · exact .inl ⟨h.1, by omega⟩
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- `J9`'s slots and `what`'s: `NF`'s, the query body's, `what`'s header. -/
def j9Slots : List Nat := nfSlots ++ [0x1a8, 0x1b0, 0x1b8, 0x1e0, 0x1e8, 0x198, 0x1a0, 0x1c0, 0x300, 0x308, 0x310]

/-- `J9`'s slots: in the frame, none of the correction's spills. -/
theorem j9Slots_lt : ∀ o ∈ j9Slots, o < 0x380 ∧ o ≠ 0x190 ∧ o ≠ 0x188 ∧ o ≠ 0x180 ∧ o ≠ 0x168 := by
  decide

/-- **`J9` and `what` kept by a scoped call** that keeps the frame, the blocks in use and the registers `J9`
reads. -/
theorem j9_keep {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {k : Nat} {b : E} {ex : List Hole}
    {δ : Nat} {t' : Model.TState} {r r' : Reg → Word} {M m1 : MachineState} {lv : List Hole} {h' : LHeap}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (h16 : (X.regs .x2).toNat % 16 = 0) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hJ : J9 X cfg sc ℓ s c al rs sub R k b ex δ t' r M lv) (hkv : KVecAtH M (X.at_ 0x300) (whatW sub R k) ex)
    (hk1 : FrameW (StepW X.env lv (X.regs .x2)) M m1)
    (hsl : ∀ o ∈ j9Slots, m1.getMem (X.at_ o) = M.getMem (X.at_ o))
    (hc : m1.code = M.code) (hA1 : AllocAt X.env.alloc m1 h' lv)
    (hhi1 : h'.list.hi ≤ X.τ + (δ + grownP al.length s.glued.length))
    (r2 : r' .x2 = X.sp) (r20 : r' .x20 = r .x20) (r21 : r' .x21 = r .x21) (r22 : r' .x22 = r .x22)
    (r25 : r' .x25 = r .x25) (r26 : r' .x26 = r .x26) :
    J9 X cfg sc ℓ s c al rs sub R k b ex δ t' r' m1 lv ∧ KVecAtH m1 (X.at_ 0x300) (whatW sub R k) ex := by
  obtain ⟨hN, hk, ⟨b1, b2⟩, s1, s2, s3, ⟨c1, c2, c3⟩, ⟨e20, e21⟩, e22, e25, e26, hRs, hPRs⟩ := hJ
  have hN0 := hN
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, g, -, -, -, -, hAt, hp, -⟩, -⟩ := hN0
  have hsub : ∀ b ∈ ex, b ∈ lv := fun b hb => hp.symm.subset (by simp only [List.mem_append, hb, true_or, or_true])
  have hN' := nfl_keep (exn := []) (δ' := δ) hlo hhi2 h16 hae hP hN hk1
    (fun o ho => hsl o (List.mem_append_left _ ho)) hc
    r2 hA1 (List.Perm.refl _) (fun b hb => by cases hb) hhi1
  rw [List.append_nil] at hN'
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  refine ⟨⟨hN', hk, ⟨(hsl _ (by decide)).trans b1, (hsl _ (by decide)).trans b2⟩, (hsl _ (by decide)).trans s1,
    (hsl _ (by decide)).trans (s2.trans (hsl _ (by decide)).symm), (hsl _ (by decide)).trans s3, ⟨?_, ?_, ?_⟩,
    ⟨r20.trans e20, r21.trans e21⟩, r22.trans e22, r25.trans e25, r26 ▸ rowAt_keep hP hAt hlo' (nfl_live hN) hk1 e26,
    hRs, hPRs⟩, kvec_keep hAt hlo' hk1 hsub (fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl <;> exact hsl _ (by decide)) hkv⟩
  · simp only [Pl.get] at c1 ⊢
    rw [hsl _ (by decide), c1, hsl _ (by decide)]
  · simp only [Pl.get] at c2 ⊢
    rw [hsl _ (by decide), c2, hsl _ (by decide)]
  · simp only [Pl.get] at c3 ⊢
    rw [hsl _ (by decide), c3, hsl _ (by decide)]

/-- **After `novel_eval`** (label 827): N819's state, `what`'s pointer and length in `x18`, `x24`, the
correction's novel value's limbs in `x10`, `x11`. -/
def N827 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (k : Nat) (b : E)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ lv bWh nv, J9 X cfg sc ℓ s c al rs sub R k b bWh
      (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length) +
        allocP (8 * rootsLen (X.logN - al.length))) t' r M lv ∧
    KVecAtH M (X.at_ 0x300) (whatW sub R k) bWh ∧ r .x9 = BitVec.ofNat 64 (X.logN - al.length) ∧
    r .x18 = M.getMem (X.at_ 0x308) ∧ r .x24 = M.getMem (X.at_ 0x310) ∧
    Model.novelEvalRust R.high ((whatW sub R k).map BF64.ofBitVec) = some nv ∧ EReg r .x10 .x11 nv

-- The executor's run over labels 819 to 826 and the call's goals.
set_option maxHeartbeats 710000 in
set_option rv_sym.heap true in
/-- **`novel_eval`** (labels 819 to 826). -/
theorem a9_r2 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R k b (hH : Hyp env p i L n need X Q ret top)
    (k827 : ∀ t' r M, N827 X cfg sc ℓ s c al rs sub R k b t' r M → AtV p i Q ret top rest 1654 r M)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) (hC : N819 X cfg sc ℓ s c al rs sub R k b t' r M) :
    AtV p i Q ret top rest 1638 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨lv, bWh, hJ, hkv, h9⟩ := hC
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
  have h16 : (X.regs .x2).toNat % 16 = 0 := by rw [hx2]; exact F.al
  have hN := hJ.1
  obtain ⟨-, -, ⟨_, _, _, bHi, _, _, _, _, bV, bS, bR, bF, bA, bG, g, -, -, hV, -, hAt, hperm, -, hhi, -, -, -, hRA⟩,
    -⟩ := hN
  have h2 : r .x2 = X.sp := hV.1.1
  have hcode : M.code = X.m.code := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env top M := hW.after hcode
  have hWs : WindowsH X.env X.sp M := { hWM with top_le := by omega }
  have hae := F.hae
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hsh := sv_slice (sp := X.sp) hRA.2.2.1 hAt (fun b hb => hperm.symm.subset
    (by simp only [List.mem_append, hb, true_or, or_true])) hWM
  have hsw := kvec_slice (sp := X.sp) hkv hAt (fun b hb => hperm.symm.subset
    (by simp only [List.mem_append, hb, true_or, or_true])) hWM
  have st2 := Stash9.mk (And.intro hsh hsw)
  have stash := Stash9.mk (And.intro hJ <| And.intro hkv <| And.intro h9 <| And.intro hE <| And.intro hS <|
    And.intro hV <| hcode)
  clear hJ hkv h9 hE hS hV hcode hsh hsw hperm hRA
  have hR := h2
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1654] with [hL]
    using [F.hNv R.high (whatW sub R k) lv [] (X.τ + (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ)
      (X.logN - al.length) + allocP (8 * rootsLen (X.logN - al.length)) + grownP al.length s.glued.length))]
  all_goals obtain ⟨hsh, hsw⟩ := Stash9.out st2
  · exact hsh.1.1
  · exact hsh.1.2.1.1
  · exact hsh.1.2.1.2
  · exact hsh.1.2.2
  · exact hsh.2
  · exact hsw.1.1
  · exact hsw.1.2.1.1
  · exact hsw.1.2.1.2
  · exact hsw.1.2.2
  · exact hsw.2
  · exact ⟨g, hAt, (fun b hb => by cases hb), hhi⟩
  · intro fr st r' m' ⟨h10, hs⟩ ha
    obtain ⟨hJ, -, -, -, hS, -⟩ := Stash9.out stash
    obtain ⟨hOk, hal, hℓ, hgl, hql, hhl, hsub, hwl⟩ := nfl_facts hJ.1
    have hk := hJ.2.1
    rcases hs with hs | hs
    · exact hS fr st r' m' ⟨h10, .inl (a9_room hOk hal hℓ hgl (by rw [← hql]; exact hk) (novel_le hsub hhl) hs)⟩ ha
    · exact hS fr st r' m' ⟨h10, .inr (hJ.2.2.2.2.2.2.2.2.2.2.2.2 |>.2 (step_fail hk hwl (step_novel hk hs)))⟩ ha
  · obtain ⟨hJ, hkv, h9, -, -, -, -⟩ := Stash9.out stash
    obtain ⟨h', live', hA1, hpr, hlv, nv, hnv, h10, h11⟩ := hret1_16
    rw [hlv] at hA1 hpr
    have hk1 : FrameW (StepW X.env lv (X.regs .x2)) M m1 := fun a ha => hret1_14 a fun hw => ha (plainW hlo rfl hw)
    have hsl : ∀ o, o < 0x380 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
      slot_kept hlo hhi2 hret1_14 rfl ho id
    obtain ⟨hJ', hkv'⟩ := j9_keep hlo hhi2 h16 hae hP hJ hkv hk1 (fun o ho => hsl o (j9Slots_lt o ho).1) hret1_17 hA1
      (by have hok := X.env.alloc_ok; unfold AllocEnv.Ok at hok; have := hi_post hAt.1 hhi hA1.1 hpr hok.2.1; omega)
      (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x26 ..)
    refine k827 _ _ _ ⟨lv, bWh, nv, hJ', hkv', (Tactic.rf_get_x9 ..).trans h9, ?_, ?_, hnv,
      (Tactic.rf_get_x10 ..).trans h10, (Tactic.rf_get_x11 ..).trans h11⟩
    · rw [Tactic.rf_get_x18, hsl _ (by omega)]; rfl
    · rw [Tactic.rf_get_x24, hsl _ (by omega)]; rfl

/-- `reduce`'s spill of a product's high word as the code computes it (labels 837 to 840, 852 to 855). -/
def spill (h : Word) : Word := ((h >>> 60) ^^^ (h >>> 61)) ^^^ h

/-- **After the correction's two products** (label 851): N827's state, the first product's low word and its spill's
shifts in `0x190`, `0x188`, `0x180`, `0x168`, its spill in `x8`, the second product's words in `x10`, `x11`. -/
def N851 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (k : Nat) (b : E)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ lv bWh nv, J9 X cfg sc ℓ s c al rs sub R k b bWh
      (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length) +
        allocP (8 * rootsLen (X.logN - al.length))) t' r M lv ∧
    KVecAtH M (X.at_ 0x300) (whatW sub R k) bWh ∧ r .x18 = M.getMem (X.at_ 0x308) ∧
    Model.novelEvalRust R.high ((whatW sub R k).map BF64.ofBitVec) = some nv ∧
    M.getMem (X.at_ 0x190) =
      lo128 (Model.clmul (Model.limbs nv).1 ((whatW sub R k).getD (X.logN - al.length) 0)) ∧
    r .x8 = spill (hi128 (Model.clmul (Model.limbs nv).1 ((whatW sub R k).getD (X.logN - al.length) 0))) ∧
    M.getMem (X.at_ 0x188) = r .x8 <<< 1 ∧ M.getMem (X.at_ 0x180) = r .x8 <<< 3 ∧
    M.getMem (X.at_ 0x168) = r .x8 <<< 4 ∧
    r .x10 = lo128 (Model.clmul (Model.limbs nv).2 ((whatW sub R k).getD (X.logN - al.length) 0)) ∧
    r .x11 = hi128 (Model.clmul (Model.limbs nv).2 ((whatW sub R k).getD (X.logN - al.length) 0)) ∧
    r .x9 = BitVec.ofNat 64 (X.logN - al.length)

/-- The four spills' stores of labels 836 to 846. -/
abbrev st4 (X : Ctx) (M : MachineState) (v1 v2 v3 v4 : Word) : MachineState :=
  (((M.setMem (X.sp + 400#64) v1).setMem (X.sp + 392#64) v2).setMem (X.sp + 384#64) v3).setMem (X.sp + 360#64) v4

/-- **A leaf callee's stack writes** (below the frame) are a step's. -/
theorem stk_step {X : Ctx} {lv : List Hole} {a : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (h : StackW X.env X.sp (fun _ => False) a) :
    StepW X.env lv (X.regs .x2) a := by
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  rcases h with h | h
  · exact .inl ⟨h.1, by omega⟩
  · exact h.elim

/-- **A leaf callee keeps the frame.** -/
theorem stk_slot {X : Ctx} {M m1 : MachineState} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hk : ∀ a, ¬ StackW X.env X.sp (fun _ => False) a → m1.getMem a = M.getMem a) {o : Nat} (ho : o < 0x380) :
    m1.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  refine hk _ fun h => ?_
  have e := Ctx.at_toNat hlo hhi ho
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  rcases h with h | h
  · omega
  · exact h

/-- **A leaf callee keeps the allocator.** -/
theorem stk_alloc {X : Ctx} {M m1 : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt X.env.alloc M g lv)
    (hk : ∀ a, ¬ StackW X.env X.sp (fun _ => False) a → m1.getMem a = M.getMem a) :
    AllocAt X.env.alloc m1 g lv := by
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hss := X.env.stat_le_stack
  refine Auto.allocAt_frame hA hk fun a h => Auto.keepA_out hA.1 ?_
  rcases h with h | h
  · exact ⟨by omega, by omega⟩
  · exact h.elim

/-- **N851 from the second product's return** after the first's, the spills' stores and the load of
`what[μ]`. -/
theorem n851_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {k : Nat} {b : E}
    {t' : Model.TState} {r r' : Reg → Word} {M m1 m2 : MachineState} {lv bWh : List Hole} {g : LHeap} {nv : E}
    {w v1 v2 v3 v4 : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (h16 : (X.regs .x2).toNat % 16 = 0) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hJ : J9 X cfg sc ℓ s c al rs sub R k b bWh
      (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length) +
        allocP (8 * rootsLen (X.logN - al.length))) t' r M lv)
    (hkv : KVecAtH M (X.at_ 0x300) (whatW sub R k) bWh) (h18 : r .x18 = M.getMem (X.at_ 0x308))
    (h9 : r .x9 = BitVec.ofNat 64 (X.logN - al.length))
    (hnv : Model.novelEvalRust R.high ((whatW sub R k).map BF64.ofBitVec) = some nv)
    (hAt : AllocAt X.env.alloc M g lv)
    (hhi : g.list.hi ≤ X.τ + (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length) +
      allocP (8 * rootsLen (X.logN - al.length)) + grownP al.length s.glued.length))
    (hw : w = (whatW sub R k).getD (X.logN - al.length) 0)
    (hk1 : ∀ a, ¬ StackW X.env X.sp (fun _ => False) a → m1.getMem a = M.getMem a) (hc1 : m1.code = M.code)
    (hk2 : ∀ a, ¬ StackW X.env X.sp (fun _ => False) a → m2.getMem a = (st4 X m1 v1 v2 v3 v4).getMem a)
    (hc2 : m2.code = (st4 X m1 v1 v2 v3 v4).code)
    (hv1 : v1 = lo128 (Model.clmul (Model.limbs nv).1 w)) (hv2 : v2 = r' .x8 <<< 1) (hv3 : v3 = r' .x8 <<< 3)
    (hv4 : v4 = r' .x8 <<< 4)
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = spill (hi128 (Model.clmul (Model.limbs nv).1 w))) (r9 : r' .x9 = r .x9)
    (r10 : r' .x10 = lo128 (Model.clmul (Model.limbs nv).2 w))
    (r11 : r' .x11 = hi128 (Model.clmul (Model.limbs nv).2 w)) (r18 : r' .x18 = r .x18)
    (r20 : r' .x20 = r .x20) (r21 : r' .x21 = r .x21) (r22 : r' .x22 = r .x22) (r25 : r' .x25 = r .x25)
    (r26 : r' .x26 = r .x26) :
    N851 X cfg sc ℓ s c al rs sub R k b t' r' m2 := by
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have s1 : ∀ o, o < 0x380 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => stk_slot hlo hhi2 hk1 ho
  have s2 : ∀ o, o < 0x380 → m2.getMem (X.at_ o) = (st4 X m1 v1 v2 v3 v4).getMem (X.at_ o) := fun o ho =>
    stk_slot hlo hhi2 hk2 ho
  have hS : ∀ o ∈ j9Slots, m2.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => by
    obtain ⟨h0, n1, n2, n3, n4⟩ := j9Slots_lt o ho
    rw [s2 o h0, sm_slot h0 (by decide) n4, sm_slot h0 (by decide) n3, sm_slot h0 (by decide) n2,
      sm_slot h0 (by decide) n1, s1 o h0]
  have f1 : FrameW (StepW X.env lv (X.regs .x2)) M m1 := fun a ha => hk1 a fun h => ha (stk_step hlo h)
  have f4 : FrameW (StepW X.env lv (X.regs .x2)) M (st4 X m1 v1 v2 v3 v4) :=
    fw_slot hlo (by decide) (fw_slot hlo (by decide) (fw_slot hlo (by decide) (fw_slot hlo (by decide) f1)))
  have f2 : FrameW (StepW X.env lv (X.regs .x2)) M m2 := fun a ha =>
    (hk2 a fun h => ha (stk_step hlo h)).trans (f4 a ha)
  have a4 : AllocAt X.env.alloc (st4 X m1 v1 v2 v3 v4) g lv :=
    allocAt_slot hlo hhi2 (by decide) (allocAt_slot hlo hhi2 (by decide) (allocAt_slot hlo hhi2 (by decide)
      (allocAt_slot hlo hhi2 (by decide) (stk_alloc hAt hk1))))
  obtain ⟨hJ', hkv'⟩ := j9_keep hlo hhi2 h16 hae hP hJ hkv f2 hS (hc2.trans hc1) (stk_alloc a4 hk2) hhi r2
    (r20) (r21) (r22) (r25) (r26)
  have e : ∀ o d (v : Word) (m : MachineState), o < 0x380 → d < 0x380 → o ≠ d →
      (m.setMem (X.sp + BitVec.ofNat 64 d) v).getMem (X.at_ o) = m.getMem (X.at_ o) := fun o d v m h1 h2 h3 =>
    sm_slot h1 h2 h3
  refine ⟨lv, bWh, nv, hJ', hkv', r18.trans (h18.trans (hS _ (by decide)).symm), hnv, ?_, hw ▸ r8, ?_, ?_, ?_,
    hw ▸ r10, hw ▸ r11, r9.trans h9⟩
  · rw [s2 _ (by decide), e _ _ _ _ (by decide) (by decide) (by decide), e _ _ _ _ (by decide) (by decide) (by decide),
      e _ _ _ _ (by decide) (by decide) (by decide)]
    exact (MachineState.getMem_setMem_eq).trans (hv1.trans (by rw [hw]))
  · rw [s2 _ (by decide), e _ _ _ _ (by decide) (by decide) (by decide), e _ _ _ _ (by decide) (by decide) (by decide)]
    exact MachineState.getMem_setMem_eq.trans hv2
  · rw [s2 _ (by decide), e _ _ _ _ (by decide) (by decide) (by decide)]
    exact MachineState.getMem_setMem_eq.trans hv3
  · rw [s2 _ (by decide)]
    exact MachineState.getMem_setMem_eq.trans hv4

set_option rv_sym.heap true in
/-- **The correction's two products** (labels 827 to 850). -/
theorem a9_r3 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R k b (hH : Hyp env p i L n need X Q ret top)
    (k851 : ∀ t' r M, N851 X cfg sc ℓ s c al rs sub R k b t' r M → AtV p i Q ret top rest 1702 r M)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) (hC : N827 X cfg sc ℓ s c al rs sub R k b t' r M) :
    AtV p i Q ret top rest 1654 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨lv, bWh, nv, hJ, hkv, h9, h18, h24, hnv, h10, h11⟩ := hC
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
  have h16 : (X.regs .x2).toNat % 16 = 0 := by rw [hx2]; exact F.al
  have hN := hJ.1
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, bV, bS, bR, bF, bA, bG, g, -, -, hV, -, hAt, hperm, -, hhi, -⟩, -⟩ := hN
  have h2 : r .x2 = X.sp := hV.1.1
  have hcode : M.code = X.m.code := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env top M := hW.after hcode
  have hae := F.hae
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨hOk, -, -, -, -, -, hsub, -⟩ := nfl_facts hJ.1
  have hfl := foldsSum_le hOk
  obtain ⟨-, -, hat⟩ := sub_len hsub
  have hwl : (whatW sub R k).length = X.logN - al.length + 1 := by simp [whatW, hat]
  have hsubW : ∀ b ∈ bWh, b ∈ lv := fun b hb => hperm.symm.subset
    (by simp only [List.mem_append, hb, true_or, or_true])
  obtain ⟨p8, plo, phi, pel⟩ := kvec_elem hAt hsubW hkv (by omega)
  have ep : M.getMem (X.at_ 768 + 8#64) = r .x18 := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, X.at_add]; exact h18.symm
  rw [ep] at p8 plo phi pel
  rw [hwl] at phi
  have hs9 : r .x9 <<< 3 = BitVec.ofNat 64 (8 * (X.logN - al.length)) := by
    rw [h9, shl_ofNat 3 (by simp only [Nat.reducePow]; omega)]; rfl
  have hWe := hWM.heapEnd_le
  have ta : (r .x18 + r .x9 <<< 3).toNat = (r .x18).toNat + 8 * (X.logN - al.length) := by
    rw [hs9]; exact toNat_add_ofNat (by omega)
  have wa : inWindow (r .x18 + r .x9 <<< 3) 8 = true := hWM.heap (by omega) (by omega)
  have aa : (r .x18 + r .x9 <<< 3).toNat % 8 = 0 := by omega
  have va : M.getMem (r .x18 + r .x9 <<< 3) = (whatW sub R k).getD (X.logN - al.length) 0 := by
    rw [hs9, List.getD_eq_getElem _ _ (by omega)]; exact pel _ (by omega)
  have hlen : M.getMem (X.at_ 0x310) = BitVec.ofNat 64 (X.logN - al.length + 1) := by
    obtain ⟨_, _, _, _, -, -, hl, -⟩ := hkv
    simp only [GenF.Layouts.Vec.len, X.at_add] at hl
    rw [hl, hwl]
  have st2 := Stash9.mk (And.intro va <| And.intro hlen <| And.intro hae hP)
  have stash := Stash9.mk (And.intro hJ <| And.intro hkv <| And.intro hE <| And.intro hS <| And.intro hV <|
    And.intro hcode <| And.intro hperm <| hnv)
  clear hJ hkv hE hS hV hcode hperm hnv va hlen hae hP p8 plo phi pel ep hs9 ta hwl hat hsubW hOk hsub
  have hR := h2
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1702, 4160] with [hL] using [F.hCl]
  all_goals obtain ⟨va, hlen, hae, hP⟩ := Stash9.out st2
  all_goals try exact wa
  · obtain ⟨hJ, hkv, -, -, -, -, -, hnv⟩ := Stash9.out stash
    exact k851 _ _ _ (n851_of hlo hhi2 h16 hae hP hJ hkv h18 h9 hnv hAt hhi va hret1_14 hret1_18 hret2_14 hret2_18
      (by rw [h10]) (by rw [Tactic.rf_get_x8]) (by rw [Tactic.rf_get_x8]) (by rw [Tactic.rf_get_x8])
      (Tactic.rf_get_x2 ..) (by rw [Tactic.rf_get_x8, h10]; rfl) (Tactic.rf_get_x9 ..)
      (by rw [Tactic.rf_get_x10, h11]) (by rw [Tactic.rf_get_x11, h11]) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x26 ..))
  · exfalso
    rw [h24, hlen, h9] at hc
    have h' := BitVec.le_def.1 hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show X.logN - al.length + 1 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show X.logN - al.length < 2 ^ 64 by omega)] at h'
    omega

/-- `δ` at `lanes_of`'s return: the query's `what` and its lanes. -/
abbrev d865 (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (al : List E) (k : Nat) : Nat :=
  readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length) +
    allocP (8 * rootsLen (X.logN - al.length)) + lanesBP (foldOf cfg ℓ)

/-- **After `lanes_of`** (label 865): N851's state with the row's lanes at `0x2c0` owning `bLn`, the second
product's low word in `x19`, its spill in `x24` and the spill's shifts in `x9`, `x27`, `x23`. -/
def N865 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (k : Nat) (b : E)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ lv bWh bLn nv, J9 X cfg sc ℓ s c al rs sub R k b (bWh ++ bLn) (d865 X cfg ℓ al k) t' r M lv ∧
    KVecAtH M (X.at_ 0x300) (whatW sub R k) bWh ∧
    EVecAtH M (X.at_ 0x2c0) ((Model.lanesOfRust ℓ (R.words.getD k [])).map Model.limbs) bLn ∧
    r .x18 = M.getMem (X.at_ 0x308) ∧
    Model.novelEvalRust R.high ((whatW sub R k).map BF64.ofBitVec) = some nv ∧
    M.getMem (X.at_ 0x190) =
      lo128 (Model.clmul (Model.limbs nv).1 ((whatW sub R k).getD (X.logN - al.length) 0)) ∧
    r .x8 = spill (hi128 (Model.clmul (Model.limbs nv).1 ((whatW sub R k).getD (X.logN - al.length) 0))) ∧
    M.getMem (X.at_ 0x188) = r .x8 <<< 1 ∧ M.getMem (X.at_ 0x180) = r .x8 <<< 3 ∧
    M.getMem (X.at_ 0x168) = r .x8 <<< 4 ∧
    r .x19 = lo128 (Model.clmul (Model.limbs nv).2 ((whatW sub R k).getD (X.logN - al.length) 0)) ∧
    r .x24 = spill (hi128 (Model.clmul (Model.limbs nv).2 ((whatW sub R k).getD (X.logN - al.length) 0))) ∧
    r .x9 = r .x24 <<< 1 ∧ r .x27 = r .x24 <<< 3 ∧ r .x23 = r .x24 <<< 4

/-- **`lanes_of`'s write set from the frame** (its slot at `0x2c0`): a step's at the entry's top. -/
theorem lanesW {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M : MachineState} {a : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.sp + 704#64)
    (hw : HeapW X.env lv [] (SretOut GenF.Layouts.Vec.byteSize) regs M a) : StepW X.env lv (X.regs .x2) a := by
  have e := Ctx.at_toNat hlo hhi (o := 0x2c0) (by omega)
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  unfold HeapW MayWriteH at hw
  rw [h2] at hw
  rcases hw with h | h | h | h
  · exact .inl ⟨h.1, by omega⟩
  · unfold SretOut at h
    rw [h10, show X.sp + 704#64 = X.at_ 0x2c0 from rfl, e] at h
    simp only [GenF.Layouts.Vec.byteSize] at h
    exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- A block in use lies in the heap. -/
theorem live_heap {env : EnvH} {m : MachineState} {g : LHeap} {live : List Hole}
    (hA : AllocAt env.alloc m g live) {b : Hole} (hb : b ∈ live) :
    8 ∣ b.addr ∧ env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top := by
  have hk := hA.1.2.2.1.block b hb
  rw [hA.1.1, hA.1.2.1] at hk
  exact ⟨hk.2.1, hk.2.2.2.1, hk.2.2.2.2⟩

/-- **A row in a proof block is safe for a callee** at `X.sp`, and apart from the slot at `0x2c0`. -/
theorem row_words {X : Ctx} {M : MachineState} {g : LHeap} {lv : List Hole} {p : Word} {row : List Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hA : AllocAt X.env.alloc M g lv) (hlv : ∀ b ∈ X.live, b ∈ lv) (h : RowAt X M p row) :
    row = [] ∨ WordsH X.env lv X.sp M p row ∧
      Rv64mc.Spec.Transcript.Apart (X.sp + 704#64) GenF.Layouts.Vec.byteSize p (8 * row.length) := by
  obtain ⟨⟨hw1, hw2⟩, hr⟩ := h
  rcases hr with h0 | ⟨b, hb, hba, hbs⟩
  · exact .inl h0
  have hbl := hlv b (hP.2.1 b hb)
  obtain ⟨h8, hb1, hb2⟩ := live_heap hA hbl
  have hl := X.env.layout
  have hb0 : X.env.alloc.bottom = 0x20000000 := by rw [hae]; rfl
  have ht0 : X.env.alloc.top = 0x78000000 := by rw [hae]; rfl
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have e := Ctx.at_toNat hlo hhi2 (o := 0x2c0) (by omega)
  rcases Nat.eq_zero_or_pos row.length with hz | hz
  · exact .inl (List.eq_nil_of_length_eq_zero hz)
  refine .inr ⟨⟨by omega, .inr ⟨(inWindow_iff (w := _)).2 (.inl ⟨?_, ?_⟩), .inl (by omega)⟩,
    ProtH.of_offFree (.inr (.inr ⟨b, hbl, by omega, by omega⟩)) (by omega)
      (fun c hc => by have := live_heap hA hc; omega) (.inl (by omega)), hw2⟩, .inr ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show X.sp + 704#64 = X.at_ 0x2c0 from rfl, e]; omega

theorem extRow_len : ∀ ws : List Word, (Model.extRowRust ws).length = ws.length / 2
  | a :: b :: rest => by
    rw [Model.extRowRust, List.length_cons, extRow_len rest]; simp; omega
  | [] => rfl
  | [_] => by simp [Model.extRowRust]

/-- **`lanes_of`'s allocation is the query budget's third part.** -/
theorem lanes_le {ℓ f : Nat} {row : List Word} {regs : Reg → Word} {m : MachineState} (hℓ : ℓ < 2 ^ 64)
    (h11 : regs .x11 = BitVec.ofNat 64 ℓ) (hrow : row.length = leafWordsOf ℓ f) :
    lanesP row regs m ≤ lanesBP f := by
  have hlen : (Model.lanesOfRust ℓ row).length = 2 ^ (f % 64) := by
    unfold Model.lanesOfRust
    unfold leafWordsOf at hrow
    split_ifs at hrow ⊢
    · simp [hrow]
    · rw [extRow_len, hrow]; omega
  refine le_of_eq ?_
  unfold lanesP lanesBP abuf allocP
  rw [h11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hℓ, hlen]

/-- **The query's budget up to `lanes_of`.** -/
theorem lanes_room {μ f d k s : Nat} (hs : s ≤ lanesBP f) :
    d + k * queryNFP f μ + allocP (8 * rootsLen μ) + s ≤ d + (k + 1) * queryNFP f μ := by
  have hq : queryNFP f μ = allocP (8 * rootsLen μ) + novelP f (List.replicate (rootsLen μ) 0) + lanesBP f := rfl
  rw [Nat.add_mul k 1 (queryNFP f μ), Nat.one_mul]
  omega

/-- `J9`'s slots lie outside `lanes_of`'s result slot at `0x2c0`. -/
theorem j9Slots_out : ∀ o ∈ j9Slots, o + 8 ≤ 0x380 ∧ (o + 8 ≤ 0x2c0 ∨ 0x2d8 ≤ o) := by
  decide

/-- **`J9` kept by a call** that keeps the frame and `J9`'s registers, the blocks in use grown by fresh `exn`. -/
theorem j9_grow {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {k : Nat} {b : E}
    {ex exn : List Hole} {δ δ' : Nat} {t' : Model.TState} {r r' : Reg → Word} {M m1 : MachineState}
    {lv lv' : List Hole} {h' : LHeap}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (h16 : (X.regs .x2).toNat % 16 = 0) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hJ : J9 X cfg sc ℓ s c al rs sub R k b ex δ t' r M lv) (hk1 : FrameW (StepW X.env lv (X.regs .x2)) M m1)
    (hsl : ∀ o ∈ j9Slots, m1.getMem (X.at_ o) = M.getMem (X.at_ o))
    (hc : m1.code = M.code) (hA1 : AllocAt X.env.alloc m1 h' lv') (hlv' : lv'.Perm (exn ++ lv))
    (hex : ∀ b ∈ exn, b ∉ lv) (hhi1 : h'.list.hi ≤ X.τ + (δ' + grownP al.length s.glued.length))
    (r2 : r' .x2 = X.sp) (r20 : r' .x20 = r .x20) (r21 : r' .x21 = r .x21) (r22 : r' .x22 = r .x22)
    (r25 : r' .x25 = r .x25) (r26 : r' .x26 = r .x26) :
    J9 X cfg sc ℓ s c al rs sub R k b (ex ++ exn) δ' t' r' m1 lv' := by
  obtain ⟨hN, hk, ⟨b1, b2⟩, s1, s2, s3, ⟨c1, c2, c3⟩, ⟨e20, e21⟩, e22, e25, e26, hRs, hPRs⟩ := hJ
  have hN0 := hN
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, g, -, -, -, -, hAt, -⟩, -⟩ := hN0
  have hN' := nfl_keep (exn := exn) (δ' := δ') hlo hhi2 h16 hae hP hN hk1
    (fun o ho => hsl o (List.mem_append_left _ ho)) hc r2 hA1 hlv' hex hhi1
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  refine ⟨hN', hk, ⟨(hsl _ (by decide)).trans b1, (hsl _ (by decide)).trans b2⟩, (hsl _ (by decide)).trans s1,
    (hsl _ (by decide)).trans (s2.trans (hsl _ (by decide)).symm), (hsl _ (by decide)).trans s3, ⟨?_, ?_, ?_⟩,
    ⟨r20.trans e20, r21.trans e21⟩, r22.trans e22, r25.trans e25, r26 ▸ rowAt_keep hP hAt hlo' (nfl_live hN) hk1 e26,
    hRs, hPRs⟩
  · simp only [Pl.get] at c1 ⊢
    rw [hsl _ (by decide), c1, hsl _ (by decide)]
  · simp only [Pl.get] at c2 ⊢
    rw [hsl _ (by decide), c2, hsl _ (by decide)]
  · simp only [Pl.get] at c3 ⊢
    rw [hsl _ (by decide), c3, hsl _ (by decide)]

/-- **N865 from `lanes_of`'s return.** -/
theorem n865_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {k : Nat} {b : E}
    {t' : Model.TState} {r r' regs r1 : Reg → Word} {M m1 : MachineState} {lv bWh : List Hole} {g : LHeap}
    {nv : E}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (h16 : (X.regs .x2).toNat % 16 = 0) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hJ : J9 X cfg sc ℓ s c al rs sub R k b bWh
      (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length) +
        allocP (8 * rootsLen (X.logN - al.length))) t' r M lv)
    (hkv : KVecAtH M (X.at_ 0x300) (whatW sub R k) bWh) (hAt : AllocAt X.env.alloc M g lv)
    (hhi : g.list.hi ≤ X.τ + (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length) +
      allocP (8 * rootsLen (X.logN - al.length)) + grownP al.length s.glued.length))
    (hℓe : M.getMem (X.at_ 0xe8) = BitVec.ofNat 64 ℓ) (hℓ : ℓ < 2 ^ 64)
    (hrow : (R.words.getD k []).length = leafWordsOf ℓ (foldOf cfg ℓ))
    (h18 : r .x18 = M.getMem (X.at_ 0x308))
    (hnv : Model.novelEvalRust R.high ((whatW sub R k).map BF64.ofBitVec) = some nv)
    (h190 : M.getMem (X.at_ 0x190) =
      lo128 (Model.clmul (Model.limbs nv).1 ((whatW sub R k).getD (X.logN - al.length) 0)))
    (h8 : r .x8 = spill (hi128 (Model.clmul (Model.limbs nv).1 ((whatW sub R k).getD (X.logN - al.length) 0))))
    (h188 : M.getMem (X.at_ 0x188) = r .x8 <<< 1) (h180 : M.getMem (X.at_ 0x180) = r .x8 <<< 3)
    (h168 : M.getMem (X.at_ 0x168) = r .x8 <<< 4)
    (h10 : r .x10 = lo128 (Model.clmul (Model.limbs nv).2 ((whatW sub R k).getD (X.logN - al.length) 0)))
    (h11 : r .x11 = hi128 (Model.clmul (Model.limbs nv).2 ((whatW sub R k).getD (X.logN - al.length) 0)))
    (hk1 : ∀ a, ¬ HeapW X.env lv [] (SretOut GenF.Layouts.Vec.byteSize) regs M a → m1.getMem a = M.getMem a)
    (hc1 : m1.code = M.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ) (X.logN - al.length) +
        allocP (8 * rootsLen (X.logN - al.length)) + grownP al.length s.glued.length))
        (lanesP (R.words.getD k []) regs M) live' ∧
      LanesPost (R.words.getD k []) lv [] (X.τ + (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ)
        (X.logN - al.length) + allocP (8 * rootsLen (X.logN - al.length)) + grownP al.length s.glued.length))
        regs M r1 m1 live')
    (h2r : regs .x2 = X.sp) (h10r : regs .x10 = X.sp + 704#64) (h11r : regs .x11 = M.getMem (X.sp + 232#64))
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = spill (r .x11) <<< 1) (r18 : r' .x18 = r .x18)
    (r19 : r' .x19 = r .x10) (r20 : r' .x20 = r .x20) (r21 : r' .x21 = r .x21) (r22 : r' .x22 = r .x22)
    (r23 : r' .x23 = spill (r .x11) <<< 4) (r24 : r' .x24 = spill (r .x11)) (r25 : r' .x25 = r .x25)
    (r26 : r' .x26 = r .x26) (r27 : r' .x27 = spill (r .x11) <<< 3) :
    N865 X cfg sc ℓ s c al rs sub R k b t' r' m1 := by
  obtain ⟨h', live', hA1, hpr, bufs, hev, hfr1, hfr2⟩ := hpost
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hk1' : FrameW (StepW X.env lv (X.regs .x2)) M m1 := fun a ha =>
    hk1 a fun hw => ha (lanesW hlo hhi2 h2r h10r hw)
  have sk : ∀ o, o + 8 ≤ 0x380 → (o + 8 ≤ 0x2c0 ∨ 0x2d8 ≤ o) → m1.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho hs => by
      refine slot_kept hlo hhi2 hk1 h2r (by omega) ?_
      have eo := Ctx.at_toNat hlo hhi2 (o := o) (by omega)
      have e3 := Ctx.at_toNat hlo hhi2 (o := 0x2c0) (by omega)
      unfold SretOut
      rw [h10r, show X.sp + 704#64 = X.at_ 0x2c0 from rfl, e3, eo]
      simp only [GenF.Layouts.Vec.byteSize]
      omega
  have hsl : ∀ o ∈ j9Slots, m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    sk o (j9Slots_out o ho).1 (j9Slots_out o ho).2
  have hhi1 := hi_post hAt.1 hhi hA1.1 hpr hok.2.1
  have hl := lanes_le (m := M) hℓ (h11r.trans hℓe) hrow
  have hJ' := j9_grow (exn := bufs) (δ' := d865 X cfg ℓ al k) hlo hhi2 h16 hae hP hJ hk1' hsl hc1 hA1 hfr1 hfr2
    (by unfold d865; omega) r2 r20 r21 r22 r25 r26
  have hN := hJ.1
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, hp, -⟩, -⟩ := hN
  have hsub : ∀ b ∈ bWh, b ∈ lv := fun b hb => hp.symm.subset
    (by simp only [List.mem_append, hb, true_or, or_true])
  rw [h10r, h11r, show X.sp + 232#64 = X.at_ 0xe8 from rfl, hℓe, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hℓ] at hev
  refine ⟨live', bWh, bufs, nv, hJ', kvec_keep hAt hlo' hk1' hsub (fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl <;> exact hsl _ (by decide)) hkv, hev, ?_, hnv,
    (sk 0x190 (by omega) (by omega)).trans h190, r8.trans h8, ?_, ?_, ?_, r19.trans h10, by rw [r24, h11],
    by rw [r9, r24], by rw [r27, r24], by rw [r23, r24]⟩
  · rw [r18, h18, hsl 0x308 (by decide)]
  · rw [sk 0x188 (by omega) (by omega), h188, r8]
  · rw [sk 0x180 (by omega) (by omega), h180, r8]
  · rw [sk 0x168 (by omega) (by omega), h168, r8]

set_option rv_sym.heap true in
/-- **`lanes_of`** (labels 851 to 864). -/
theorem a9_r4 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R k b (hH : Hyp env p i L n need X Q ret top)
    (k865 : ∀ t' r M, N865 X cfg sc ℓ s c al rs sub R k b t' r M → AtV p i Q ret top rest 1730 r M)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) (hC : N851 X cfg sc ℓ s c al rs sub R k b t' r M) :
    AtV p i Q ret top rest 1702 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨lv, bWh, nv, hJ, hkv, h18, hnv, h190, h8, h188, h180, h168, h10, h11, h9⟩ := hC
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
  have h16 : (X.regs .x2).toNat % 16 = 0 := by rw [hx2]; exact F.al
  have hN := hJ.1
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, bV, bS, bR, bF, bA, bG, g, -, -, hV, hLc, hAt, hperm, -, hhi, -⟩, -⟩ := hN
  have h2 : r .x2 = X.sp := hV.1.1
  have hcode : M.code = X.m.code := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env top M := hW.after hcode
  have hae := F.hae
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨hOk, hal, hℓ, hgl, hql, -, -, hwl⟩ := nfl_facts hJ.1
  have hfl := foldsSum_le hOk
  have hℓ64 : ℓ < 2 ^ 64 := by have := hOk.2.2.2; omega
  have hk := hJ.2.1
  have hrow : (R.words.getD k []).length = leafWordsOf ℓ (foldOf cfg ℓ) :=
    hJ.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  have hℓe : M.getMem (X.at_ 0xe8) = BitVec.ofNat 64 ℓ := hLc.1
  have e25 : r .x25 = BitVec.ofNat 64 (R.words.getD k []).length := hJ.2.2.2.2.2.2.2.2.2.1
  have hrw := row_words hlo hhi2 hae hP hAt (nfl_live hJ.1) hJ.2.2.2.2.2.2.2.2.2.2.1
  have st2 := Stash9.mk (And.intro hOk <| And.intro hal <| And.intro hℓ <| And.intro hgl <| And.intro hql <|
    And.intro hwl <| And.intro hℓ64 <| And.intro hk <| And.intro hrow <| And.intro hℓe <| And.intro e25 hrw)
  have stash := Stash9.mk (And.intro hJ <| And.intro hkv <| And.intro hE <| And.intro hS <| And.intro hV <|
    And.intro hcode <| And.intro hperm <| And.intro hnv <| And.intro h190 <| And.intro h8 <| And.intro h188 <|
    And.intro h180 <| And.intro h168 <| And.intro h10 <| And.intro h11 <| And.intro h9 <| And.intro h18 <|
    And.intro hae <| And.intro hP hLc)
  clear hJ hkv hE hS hV hcode hperm hnv h190 h8 h188 h180 h168 h10 h11 h9 h18 hae hP hLc hOk hal hℓ hgl hql hwl
    hℓ64 hk hrow hℓe e25 hrw hfl
  have hR := h2
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1730] with [hL]
    using [F.hLn (R.words.getD k []) lv [] (X.τ + (readsP X cfg ℓ al + k * queryNFP (foldOf cfg ℓ)
      (X.logN - al.length) + allocP (8 * rootsLen (X.logN - al.length)) + grownP al.length s.glued.length))]
  all_goals obtain ⟨hOk, hal, hℓ, hgl, hql, hwl, hℓ64, hk, hrow, hℓe, e25, hrw⟩ := Stash9.out st2
  · exact e25
  · exact hrw
  · exact ⟨g, hAt, (fun b hb => by cases hb), hhi⟩
  · intro fr st r' m' ⟨h10, hs⟩ ha
    obtain ⟨-, -, -, hS, -⟩ := Stash9.out stash
    exact hS fr st r' m' ⟨h10, .inl (a9_room hOk hal hℓ hgl (by rw [← hql]; exact hk)
      (lanes_room (lanes_le hℓ64 (by exact hℓe) hrow)) hs)⟩ ha
  · obtain ⟨hJ, hkv, -, -, -, -, -, hnv, h190, h8, h188, h180, h168, h10, h11, -, h18, hae, hP, -⟩ := Stash9.out stash
    exact k865 _ _ _ (n865_of hlo hhi2 h16 hae hP hJ hkv hAt hhi hℓe hℓ64 hrow h18 hnv h190 h8 h188 h180 h168 h10
      h11 hret1_14 hret1_17 hret1_16 rfl rfl rfl (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..))

/-- The blocks in use but `own`, where `lv` lists `A` then `own`. -/
theorem perm_filter_own {α : Type} [DecidableEq α] {lv A own : List α} (hp : lv.Perm (A ++ own))
    (hnd : lv.Nodup) : (lv.filter (fun b => b ∉ own)).Perm A := by
  have hnd' := hp.nodup_iff.1 hnd
  refine (hp.filter _).trans ?_
  rw [List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil]
  · intro a ha; simp [ha]
  · intro a ha
    have := (List.nodup_append.1 hnd').2.2 a ha
    simpa using fun h => this a h rfl

/-- **A block in use outside `own` agrees** across a change inside a step's write set and `own`'s blocks. -/
theorem blk_agreeG {X : Ctx} {g : LHeap} {lv own : List Hole} {M M' : MachineState}
    (hAt : AllocAt X.env.alloc M g lv) (hlo : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat)
    (hown : ∀ b ∈ own, b ∈ lv)
    (hk : ∀ x, ¬ StepW X.env lv (X.regs .x2) x → (∀ b ∈ own, ¬ b.Mem x.toNat) → M'.getMem x = M.getMem x)
    {b : Hole} (hb : b ∈ lv) (hbo : b ∉ own) : Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := by
  have h8 := (hAt.1.2.2.1.block b hb).2.1
  intro x h1 h2
  have hm : b.Mem x.toNat := by simp only [Hole.Mem, Hole.stop]; omega
  exact hk x (nW_of hAt hlo (.inr (.inl ⟨b, hb, hm⟩))) (not_own hAt hown hb hbo hm)

/-- **`NF` kept** by a change inside a step's write set and the blocks `own` (the last in use), which leaves `NF`'s
slots alone, the blocks in use those but `own`. -/
theorem nfl_keepG {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {ex own : List Hole} {δ δ' : Nat}
    {t' : Model.TState} {r r' : Reg → Word} {M M' : MachineState} {lv lv' : List Hole} {g' : LHeap}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (h16 : (X.regs .x2).toNat % 16 = 0) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hN : NFL X cfg sc ℓ s c al rs sub R (ex ++ own) δ t' r M lv)
    (hk : ∀ x, ¬ StepW X.env lv (X.regs .x2) x → (∀ b ∈ own, ¬ b.Mem x.toNat) → M'.getMem x = M.getMem x)
    (hsl : ∀ o ∈ nfSlots, M'.getMem (X.at_ o) = M.getMem (X.at_ o)) (hc : M'.code = M.code) (h2 : r' .x2 = X.sp)
    (hA' : AllocAt X.env.alloc M' g' lv') (hlv' : lv'.Perm (lv.filter fun b => b ∉ own))
    (hhi' : g'.list.hi ≤ X.τ + (δ' + grownP al.length s.glued.length)) :
    NFL X cfg sc ℓ s c al rs sub R ex δ' t' r' M' lv' := by
  obtain ⟨h1, hℓ, ⟨bRd, bSub, bH, bHi, bO, bQ, bW, bWd, bV, bS, bR, bF, bA, bG, g, hOk, hG, hV, hLc, hAt, hp, hf,
    -, hT, hRd, hSb, hRA⟩, hrl, ⟨c1, c2, c3⟩, ⟨e1, e2⟩, hRp, ⟨j1, j2, j3⟩, ⟨l1, l2, l3, l4⟩, hmore⟩ := hN
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hnd := hp.nodup_iff.1 (canon_nodup hAt.1.2.2.1)
  have hsub : ∀ b, b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++
      (bRd ++ bSub ++ bH ++ bHi ++ bO ++ bQ ++ bW ++ bWd ++ (ex ++ own)) ++ X.live → b ∈ lv :=
    fun b hb => hp.symm.subset hb
  have hown : ∀ b ∈ own, b ∈ lv := fun b hb => hsub b (by simp [hb])
  have hdis : ∀ b, b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++
      (bRd ++ bSub ++ bH ++ bHi ++ bO ++ bQ ++ bW ++ bWd ++ ex) ++ X.live → b ∉ own := fun b hb hbo => by
    have hc' := List.nodup_iff_count_le_one.1 hnd b
    have h3 := List.count_pos_iff.2 hb
    have h4 := List.count_pos_iff.2 hbo
    simp only [List.count_append] at hc' h3
    omega
  have hmono : ∀ b, b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++
      (bRd ++ bSub ++ bH ++ bHi ++ bO ++ bQ ++ bW ++ bWd ++ ex) → b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++
      (bRd ++ bSub ++ bH ++ bHi ++ bO ++ bQ ++ bW ++ bWd ++ (ex ++ own)) := fun b hb => by
    rcases List.mem_append.1 hb with h | h
    · exact List.mem_append_left _ h
    · refine List.mem_append_right _ ?_
      rw [← List.append_assoc]
      exact List.mem_append_left _ h
  have ag : ∀ b, b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++
      (bRd ++ bSub ++ bH ++ bHi ++ bO ++ bQ ++ bW ++ bWd ++ ex) ++ X.live →
      Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := fun b hb => by
    refine blk_agreeG hAt hlo' hown hk (hsub b ?_) (hdis b hb)
    rcases List.mem_append.1 hb with h | h
    · exact List.mem_append_left _ (hmono b h)
    · exact List.mem_append_right _ h
  have sl : ∀ o, o ∈ nfSlots → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := hsl
  have hd : ∀ o k, o + k ∈ nfSlots → M'.getMem (X.at_ o + BitVec.ofNat 64 k) = M.getMem (X.at_ o + BitVec.ofNat 64 k) :=
    fun o k h => by rw [X.at_add]; exact hsl _ h
  obtain ⟨hV', l1', hlG', hlGc', hD', hT'⟩ := lvParts_keepG (bV := bV) (bS := bS) (bR := bR) (bF := bF) (bA := bA)
    (bG := bG) (own := own) hlo hae hP hAt (fun b hb => hsub b (by simp only [List.mem_append] at hb ⊢; tauto))
    hown (fun b hb hbo => by
      have hc' := List.nodup_iff_count_le_one.1 hnd b
      have h3 := List.count_pos_iff.2 hb
      have h4 := List.count_pos_iff.2 hbo
      simp only [List.count_append] at hc' h3
      omega) hV hLc hT hk
    (fun o ho _ _ => hsl o (List.mem_append_left _ ho)) h2 hc
  have hLc' : LcAt X M' ℓ al s.glued s.currentRoot bA bG := by
    obtain ⟨-, hlA, hlAc, -, -, -⟩ := hLc
    exact ⟨l1', EVecAtH.agree hlA (hd _ _ (by decide)) (hd _ _ (by decide)) (hd _ _ (by decide))
      (fun b hb => ag b (by simp [hb])), (hd _ _ (by decide)).trans hlAc, hlG', hlGc', hD'⟩
  obtain ⟨⟨hv, hvl, hH⟩, hRW, hHi, hO, ⟨o1, o2⟩, ⟨m1, m2⟩, hQ, hW, hWd⟩ := hRA
  obtain ⟨sb1, sb2, hs1, hs2, hsb⟩ := hSb
  have hE : ∀ (p : Word) (x : E), p.toNat + GenF.Layouts.E.byteSize < 2 ^ 64 →
      Agree M M' (p.toNat / 8 * 8) (p.toNat + GenF.Layouts.E.byteSize) → EEl M p x → EEl M' p x :=
    fun p x h1 h2 he => eel_agree h1 h2 he
  refine ⟨h1, hℓ, ⟨bRd, bSub, bH, bHi, bO, bQ, bW, bWd, bV, bS, bR, bF, bA, bG, g', hOk, hG, hV', hLc', hA',
    ?_, ?_, hhi', hT', ?_, ⟨sb1, sb2, ?_, ?_, hsb⟩, ⟨hv, hvl, ?_⟩, ?_, ?_, ?_, ⟨(sl _ (by decide)).trans o1,
    (sl _ (by decide)).trans o2⟩, ⟨(sl _ (by decide)).trans m1, (sl _ (by decide)).trans m2⟩, ?_, ?_, ?_⟩, hrl,
    ⟨(sl _ (by decide)).trans c1, (sl _ (by decide)).trans c2, (sl _ (by decide)).trans c3⟩,
    ⟨(sl _ (by decide)).trans e1, (sl _ (by decide)).trans e2⟩,
    (sl _ (by decide)).trans (hRp.trans (sl _ (by decide)).symm),
    ⟨(sl _ (by decide)).trans (j1.trans (sl _ (by decide)).symm),
      (sl _ (by decide)).trans (j2.trans (sl _ (by decide)).symm),
      (sl _ (by decide)).trans (j3.trans (by rw [sl _ (by decide)]))⟩,
    ⟨(sl _ (by decide)).trans l1, (sl _ (by decide)).trans l2, (sl _ (by decide)).trans l3,
      (sl _ (by decide)).trans l4⟩, hmore⟩
  · refine hlv'.trans (perm_filter_own (hp.trans ?_) (canon_nodup hAt.1.2.2.1))
    simp only [List.perm_iff_count, List.count_append]
    intro a; omega
  · exact fun b hb => hf b (hmono b hb)
  · exact RdAt.agree hRd (sl _ (by decide)) (sl _ (by decide)) (sl _ (by decide)) fun b hb =>
      ag b (by simp only [List.mem_append, hb, true_or, or_true])
  · refine kvec_agree hs1 ?_ ?_ ?_ fun b hb => ag b (by simp only [hsb, List.mem_append, hb, true_or, or_true]) <;>
      simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, GenF.Layouts.Subspace.roots,
        X.at_add] <;> exact sl _ (by decide)
  · refine kvec_agree hs2 ?_ ?_ ?_ fun b hb => ag b (by simp only [hsb, List.mem_append, hb, true_or, or_true]) <;>
      simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, GenF.Layouts.Subspace.inverses,
        X.at_add] <;> exact sl _ (by decide)
  · exact SlotsVecH.agree hH (by decide) (sl _ (by decide)) (sl _ (by decide)) (fun o h => by cases h)
      (fun b hb => ag b (by simp only [List.mem_append, hb, true_or, or_true])) hE
  · obtain ⟨r1, r2, r3, r4, r5⟩ := hRW
    refine ⟨r1, slot_bytes hlo hhi2 h16 (by decide) (by decide) (sl _ (by decide)) (by simp) r2,
      slot_bytes hlo hhi2 h16 (by decide) (by decide) (sl _ (by decide)) (by simp) r3,
      slot_bytes hlo hhi2 h16 (by decide) (by decide) (sl _ (by decide)) (by simp) r4,
      slot_bytes hlo hhi2 h16 (by decide) (by decide) (sl _ (by decide)) ?_ r5⟩
    simp only [List.length_drop, r1, GenF.Layouts.Digest.byteSize]; omega
  · exact SlotsVecH.agree hHi (by decide) (sl _ (by decide)) (sl _ (by decide))
      (fun o h => by cases h; exact sl _ (by decide))
      (fun b hb => ag b (by simp only [List.mem_append, hb, true_or, or_true])) hE
  · exact SlotsVecH.agree hO (by decide) (sl _ (by decide)) (sl _ (by decide))
      (fun o h => by cases h; exact sl _ (by decide))
      (fun b hb => ag b (by simp only [List.mem_append, hb, true_or, or_true])) hE
  · exact SlotsVecH.agree hQ (by decide) (sl _ (by decide)) (sl _ (by decide))
      (fun o h => by cases h; exact sl _ (by decide))
      (fun b hb => ag b (by simp only [List.mem_append, hb, true_or, or_true]))
      fun p x h1 h2 he => (h2 _ (by omega) (by omega)).trans he
  · exact EVecAtH.agree hW (hd _ _ (by decide)) (hd _ _ (by decide)) (hd _ _ (by decide))
      (fun b hb => ag b (by simp only [List.mem_append, hb, true_or, or_true]))
  · have hbs : ∀ b ∈ X.bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size) :=
      fun b hb => ag b (by simp only [List.mem_append, hP.2.1 b hb, or_true])
    exact SlotsVecH.agree hWd (by decide) (sl _ (by decide)) (sl _ (by decide)) (fun o h => by cases h)
      (fun b hb => ag b (by simp only [List.mem_append, hb, true_or, or_true]))
      fun p x h1 h2 he => kslice_agree h1 h2 hbs he

/-- **`fold_row`'s rounds**: `rounds`' length in `0x1d8`, its pointer in `0x178`, the rounds there readable and safe
for a callee at `X.sp`, and apart from the blocks `own` (the last in use). -/
theorem fold_pre {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {ex own : List Hole} {δ : Nat}
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} {lv : List Hole}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hae : X.env.alloc = AllocEnv.image)
    (hN : NFL X cfg sc ℓ s c al rs sub R (ex ++ own) δ t' r M lv) :
    M.getMem (X.at_ 0x1d8) = BitVec.ofNat 64 rs.length ∧
      Rv64mc.Spec.Whir.FoldRow.RoundsAt M (M.getMem (X.at_ 0x178)) rs ∧
      ReadOk X.env X.sp (M.getMem (X.at_ 0x178)) (GenF.Layouts.FoldRound.byteSize * rs.length) ∧
      ProtH X.env lv X.sp (M.getMem (X.at_ 0x178)) (GenF.Layouts.FoldRound.byteSize * rs.length) ∧
      (rs = [] ∨ (M.getMem (X.at_ 0x178)).toNat % 8 = 0 ∧
        OffBlocksH own (M.getMem (X.at_ 0x178)) (GenF.Layouts.FoldRound.byteSize * rs.length)) := by
  obtain ⟨-, -, ⟨bRd, bSub, bH, bHi, bO, bQ, bW, bWd, bV, bS, bR, bF, bA, bG, g, -, -, -, -, hAt, hp, -, -, -, hRd,
    -, -⟩, hrl, -, -, hRp, -, ⟨-, l2, -, -⟩, -⟩ := hN
  have hnd := hp.nodup_iff.1 (canon_nodup hAt.1.2.2.1)
  obtain ⟨⟨cap, ptr, buf, ebs, -, hptr, -, hle, -, hfit, hbuf, hebl, hel, hbs⟩, -⟩ := hRd
  simp only [GenF.Layouts.Vec.ptr, X.at_add] at hptr
  have hp178 : M.getMem (X.at_ 0x178) = ptr := hRp.trans hptr
  rw [hp178]
  have hl := X.env.layout
  have hb0 : X.env.alloc.bottom = 0x20000000 := by rw [hae]; rfl
  have ht0 : X.env.alloc.top = 0x78000000 := by rw [hae]; rfl
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  simp only [GenF.Layouts.FoldRound.byteSize] at hfit hbuf hel ⊢
  have hRA : Rv64mc.Spec.Whir.FoldRow.RoundsAt M ptr rs := by
    unfold Rv64mc.Spec.Whir.FoldRow.RoundsAt
    simp only [Rv64mc.Layouts.FoldRound.byteSize]
    refine ⟨by omega, fun j hj => ?_⟩
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := (hel j hj (by omega)).1
    rw [add_add_ofNat ptr] at a1
    rw [add_add_ofNat ptr] at a2
    rw [add_add_ofNat ptr] at b1
    rw [add_add_ofNat ptr] at b2
    exact ⟨⟨a1, a2⟩, b1, b2⟩
  refine ⟨by rw [l2, hrl], hRA, ?_⟩
  rcases Nat.eq_zero_or_pos rs.length with hz | hz
  · have h0 : rs = [] := List.eq_nil_of_length_eq_zero hz
    refine ⟨.inl (by simp [hz]), ⟨by simp only [hz, Nat.mul_zero, Nat.add_zero]; omega, fun x h1 h2 => ?_⟩, .inl h0⟩
    simp only [hz, Nat.mul_zero, Nat.add_zero] at h2; omega
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbsz⟩
  · omega
  have hbl : b ∈ lv := hp.symm.subset (by simp [hbs])
  obtain ⟨h8, hb1, hb2⟩ := live_heap hAt hbl
  have hla := le_alignSize (32 * cap)
  have hownl : ∀ c ∈ own, c ∈ lv := fun c hc => hp.symm.subset (by simp [hc])
  have hbn : b ∉ own := fun hbo => by
    have hc' := List.nodup_iff_count_le_one.1 hnd b
    have h3 : 0 < List.count b bRd := List.count_pos_iff.2 (by simp [hbs])
    have h4 := List.count_pos_iff.2 hbo
    simp only [List.count_append] at hc'
    omega
  refine ⟨.inr ⟨(inWindow_iff (w := _)).2 (.inl ⟨?_, ?_⟩), .inl (by omega)⟩,
    ProtH.of_offFree (.inr (.inr ⟨b, hbl, by omega, by omega⟩)) (by omega)
      (fun c hc => by have := live_heap hAt hc; omega) (.inl (by omega)), .inr ⟨by omega, fun c hc => ?_⟩⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · have hcs := (hAt.1.2.2.1.block c (hownl c hc)).1
    simp only [minSize] at hcs
    simp only [Hole.stop]
    by_contra hcon
    rcases le_total ptr.toNat c.addr with h | h
    · exact not_own hAt hownl hbl hbn (x := c.addr) (by simp only [Hole.Mem, Hole.stop]; omega) c hc
        (by simp only [Hole.Mem, Hole.stop]; omega)
    · exact not_own hAt hownl hbl hbn (x := ptr.toNat) (by simp only [Hole.Mem, Hole.stop]; omega) c hc
        (by simp only [Hole.Mem, Hole.stop]; omega)

/-- **A failed fold fails the rest.** -/
theorem step_fold {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {k : Nat} {b : E} {t' : Model.TState}
    (hk : k < R.queries.length) (hwl : R.words.length = R.queries.length)
    (h : Model.foldRowRust (Model.lanesOfRust ℓ (R.words.getD k [])) (BF64.ofBitVec (R.queries.getD k 0)) rs = none) :
    batchedRestFail X cfg sc ℓ s c al rs sub R k b t' := by
  have hl : k < ((R.queries.zip R.words).zip R.qw).length := by simp [qw_len]; omega
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by omega)] at h
  unfold batchedRestFail
  rw [List.drop_eq_getElem_cons hl, List.foldlM_cons]
  simp [List.getElem_zip, Model.batchedStep, h]

/-- **A query's step**: `novel_eval`'s value times `what[μ]` plus the fold, weighted. -/
theorem step_some {sub : Model.SubspaceRust} {R : Reads} {k μ ℓ : Nat} {rs : List FoldRound} {b nv fv : E}
    (hnv : Model.novelEvalRust R.high ((whatW sub R k).map BF64.ofBitVec) = some nv)
    (hf : Model.foldRowRust (Model.lanesOfRust ℓ (R.words.getD k [])) (BF64.ofBitVec (R.queries.getD k 0)) rs =
      some fv) :
    Model.batchedStep sub μ (Model.lanesOfRust ℓ) rs R.high b ((R.queries.getD k 0, R.words.getD k []),
      R.qw.getD k 0) = some (b + R.qw.getD k 0 * (fv + Model.mulKE nv
        ((sub.at (BF64.ofBitVec (R.queries.getD k 0))).getD μ 0))) := by
  rw [whatW_map] at hnv
  simp only [Model.batchedStep, hnv, hf, Option.map]
  rfl

/-- **The rest from a query's step** is the rest from the next query. -/
theorem rest_succ {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {k : Nat} {b b' : E}
    (hk : k < R.queries.length) (hwl : R.words.length = R.queries.length)
    (h : Model.batchedStep sub (X.logN - al.length) (Model.lanesOfRust ℓ) rs R.high b
      ((R.queries.getD k 0, R.words.getD k []), R.qw.getD k 0) = some b') :
    batchedRest X cfg sc ℓ s c al rs sub R k b = batchedRest X cfg sc ℓ s c al rs sub R (k + 1) b' ∧
      batchedRestFail X cfg sc ℓ s c al rs sub R k b = batchedRestFail X cfg sc ℓ s c al rs sub R (k + 1) b' := by
  have hl : k < ((R.queries.zip R.words).zip R.qw).length := by simp [qw_len]; omega
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by omega),
    List.getD_eq_getElem _ _ (by simp only [qw_len]; omega)] at h
  unfold batchedRest batchedRestFail
  rw [List.drop_eq_getElem_cons hl, List.foldlM_cons]
  simp only [List.getElem_zip, h]
  exact ⟨rfl, rfl⟩

/-- `reduce` of a carry-less product as the code computes it, through the high word's spill. -/
theorem red_spill (a b : Word) : Model.baseMul a b = lo128 (Model.clmul a b) ^^^ spill (hi128 (Model.clmul a b)) ^^^
    (spill (hi128 (Model.clmul a b)) <<< 1) ^^^ ((spill (hi128 (Model.clmul a b)) <<< 3) ^^^
      (spill (hi128 (Model.clmul a b)) <<< 4)) := by
  have e : hi128 (Model.clmul a b) ^^^ (hi128 (Model.clmul a b) >>> 61 ^^^ hi128 (Model.clmul a b) >>> 60) =
      spill (hi128 (Model.clmul a b)) := by simp only [spill]; ac_rfl
  simp only [Model.baseMul, reduce_eq_reduce64, reduce64, hi128_clmul_shr63, BitVec.zero_xor, e]
  ac_rfl

/-- **The fold plus the correction**, limb by limb. -/
theorem v_limbs (fv nv : E) (w : BF64) :
    (Model.limbs (fv + Model.mulKE nv w)).1 = (Model.limbs fv).1 ^^^ Model.baseMul (Model.limbs nv).1 w.toBitVec ∧
      (Model.limbs (fv + Model.mulKE nv w)).2 = (Model.limbs fv).2 ^^^ Model.baseMul (Model.limbs nv).2 w.toBitVec := by
  rw [← Model.eAdd_eq, Model.mulKE, Model.limbs_ofLimbsW]
  exact ⟨rfl, rfl⟩

/-- **A `Vec<K>` of `xs`** as its capacity and a body at its pointer. -/
theorem kvec_body {M : MachineState} {a : Word} {xs : List BF64} {bs : List Hole}
    (h : KVecAtH M a (xs.map BF64.toBitVec) bs) :
    ∃ cw, M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 cw ∧
      BodyAtH 8 KEl M cw (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)) xs bs := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, -, hle, hcap, hfit, hbuf, hebl, hel, rfl⟩ := h
  simp only [List.length_map] at hle hebl hel
  have hfl : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    exact (hel j (by omega) hj).2
  rw [hfl, List.append_nil, hp]
  refine ⟨cap, hc, hle, hcap, hfit, hbuf, fun j hj => ?_⟩
  have := (hel j hj (by omega)).1
  simpa [KEl] using this

/-- **C7a from `fold_row`'s return** after N865, the sum of labels 871 to 884. -/
theorem c7a_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {k : Nat} {b : E}
    {t' : Model.TState} {r r' regs r1 : Reg → Word} {M m1 : MachineState} {lv bWh bLn : List Hole} {g : LHeap}
    {nv : E}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (h16 : (X.regs .x2).toNat % 16 = 0) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hJ : J9 X cfg sc ℓ s c al rs sub R k b (bWh ++ bLn) (d865 X cfg ℓ al k) t' r M lv)
    (hkv : KVecAtH M (X.at_ 0x300) (whatW sub R k) bWh) (hAt : AllocAt X.env.alloc M g lv)
    (hhi : g.list.hi ≤ X.τ + (d865 X cfg ℓ al k + grownP al.length s.glued.length))
    (h18 : r .x18 = M.getMem (X.at_ 0x308))
    (hnv : Model.novelEvalRust R.high ((whatW sub R k).map BF64.ofBitVec) = some nv)
    (h190 : M.getMem (X.at_ 0x190) =
      lo128 (Model.clmul (Model.limbs nv).1 ((whatW sub R k).getD (X.logN - al.length) 0)))
    (h8 : r .x8 = spill (hi128 (Model.clmul (Model.limbs nv).1 ((whatW sub R k).getD (X.logN - al.length) 0))))
    (h188 : M.getMem (X.at_ 0x188) = r .x8 <<< 1) (h180 : M.getMem (X.at_ 0x180) = r .x8 <<< 3)
    (h168 : M.getMem (X.at_ 0x168) = r .x8 <<< 4)
    (h19 : r .x19 = lo128 (Model.clmul (Model.limbs nv).2 ((whatW sub R k).getD (X.logN - al.length) 0)))
    (h24 : r .x24 = spill (hi128 (Model.clmul (Model.limbs nv).2 ((whatW sub R k).getD (X.logN - al.length) 0))))
    (h9 : r .x9 = r .x24 <<< 1) (h27 : r .x27 = r .x24 <<< 3) (h23 : r .x23 = r .x24 <<< 4)
    (hk1 : ∀ a, ¬ HeapW X.env lv bLn (fun _ _ _ => False) regs M a → m1.getMem a = M.getMem a)
    (hc1 : m1.code = M.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv bLn (X.τ + (d865 X cfg ℓ al k + grownP al.length s.glued.length)) 0 live' ∧
      FoldPost (Model.lanesOfRust ℓ (R.words.getD k [])) rs lv bLn
        (X.τ + (d865 X cfg ℓ al k + grownP al.length s.glued.length)) regs M r1 m1 live')
    (h2r : regs .x2 = X.sp) (h11r : regs .x11 = r .x22)
    (r2 : r' .x2 = X.sp) (r18 : r' .x18 = r .x18) (r20 : r' .x20 = r .x20) (r21 : r' .x21 = r .x21)
    (r9 : r' .x9 = r1 .x10 ^^^ m1.getMem (X.sp + 400#64) ^^^ m1.getMem (X.sp + 392#64) ^^^
      (m1.getMem (X.sp + 384#64) ^^^ m1.getMem (X.sp + 360#64)) ^^^ r .x8)
    (r24 : r' .x24 = r1 .x11 ^^^ r .x19 ^^^ r .x9 ^^^ (r .x27 ^^^ r .x23) ^^^ r .x24) :
    ∃ v, C7aAt X cfg sc ℓ s c al rs sub R k b v t' r' m1 := by
  obtain ⟨h', live', hA1, hpr, ⟨fv, hfv, hr10, hr11⟩, hlv'⟩ := hpost
  obtain ⟨hN, hk, ⟨b1, b2⟩, s1, s2, s3, ⟨c1, c2, c3⟩, ⟨e20, e21⟩, e22, -, -, hRs, hPRs⟩ := hJ
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hkG : ∀ x, ¬ StepW X.env lv (X.regs .x2) x → (∀ b ∈ bLn, ¬ b.Mem x.toNat) → m1.getMem x = M.getMem x :=
    fun x hx hb => hk1 x fun hw => by
      unfold HeapW MayWriteH at hw
      rw [h2r] at hw
      rcases hw with h | h | h | ⟨w1, w2, hpw⟩
      · exact hx (.inl ⟨h.1, by omega⟩)
      · exact h
      · exact hx (.inr (.inr (.inl h)))
      · exact hx (.inr (.inr (.inr ⟨w1, w2, fun ⟨c, hc, _, hm⟩ => hpw ⟨c, hc, fun hco => hb c hco hm, hm⟩⟩)))
  have hsl : ∀ o, o < 0x380 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => hk1 _ fun hw => by
    have e := Ctx.at_toNat hlo hhi2 (o := o) (by omega)
    have hl := X.env.layout
    have hss := X.env.stat_le_stack
    unfold HeapW MayWriteH at hw
    rw [h2r, e] at hw
    rcases hw with h | h | h | ⟨w1, w2, -⟩
    · omega
    · exact h
    · omega
    · omega
  have hhi1 := hi_post hAt.1 hhi hA1.1 hpr hok.2.1
  have hlr := lanes_room (μ := X.logN - al.length) (d := readsP X cfg ℓ al) (k := k)
    (le_refl (lanesBP (foldOf cfg ℓ)))
  have hN' := nfl_keepG (ex := bWh) (own := bLn) (δ' := readsP X cfg ℓ al + (k + 1) * queryNFP (foldOf cfg ℓ)
    (X.logN - al.length)) hlo hhi2 h16 hae hP hN hkG (fun o ho => hsl o (nfSlots_ne o ho).1) hc1 r2 hA1 hlv'
    (by unfold d865 at hhi1; omega)
  have hN0 := hN
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, hp, -⟩, -⟩ := hN0
  have hnd := hp.nodup_iff.1 (canon_nodup hAt.1.2.2.1)
  have hWl : ∀ b ∈ bWh, b ∈ lv := fun b hb => hp.symm.subset (by simp [hb])
  have hLl : ∀ b ∈ bLn, b ∈ lv := fun b hb => hp.symm.subset (by simp [hb])
  have hWn : ∀ b ∈ bWh, b ∉ bLn := fun b hb hbo => by
    have hc' := List.nodup_iff_count_le_one.1 hnd b
    have h3 := List.count_pos_iff.2 hb
    have h4 := List.count_pos_iff.2 hbo
    simp only [List.count_append] at hc'
    omega
  have hkv' : KVecAtH m1 (X.at_ 0x300) (whatW sub R k) bWh := kvec_agree hkv
    (by simp only [GenF.Layouts.Vec.cap, X.at_add]; exact hsl _ (by omega))
    (by simp only [GenF.Layouts.Vec.ptr, X.at_add]; exact hsl _ (by omega))
    (by simp only [GenF.Layouts.Vec.len, X.at_add]; exact hsl _ (by omega))
    fun b hb => blk_agreeG hAt hlo' hLl hkG (hWl b hb) (hWn b hb)
  obtain ⟨cw, hcw, hbody⟩ := kvec_body (xs := sub.at (BF64.ofBitVec (R.queries.getD k 0))) hkv'
  obtain ⟨-, -, -, -, -, -, hsub, hwl⟩ := nfl_facts hN
  obtain ⟨-, -, hat⟩ := sub_len hsub
  rw [h11r, e22] at hfv
  have hst := step_some (b := b) (μ := X.logN - al.length) hnv hfv
  have hμ : X.logN - al.length < (sub.at (BF64.ofBitVec (R.queries.getD k 0))).length := by rw [hat]; omega
  have hw : (whatW sub R k).getD (X.logN - al.length) 0 =
      ((sub.at (BF64.ofBitVec (R.queries.getD k 0))).getD (X.logN - al.length) 0).toBitVec := by
    rw [List.getD_eq_getElem _ _ hμ, List.getD_eq_getElem _ _ (by simpa [whatW] using hμ)]
    simp [whatW]
  obtain ⟨hR1, hR2⟩ := rest_succ hk hwl hst
  refine ⟨_, hk, ⟨bWh, nf_of_nfl hN', cw, ?_, ?_⟩, hst, ⟨?_, ?_⟩, ⟨r20.trans e20, r21.trans e21⟩,
    ⟨(hsl 0x1e0 (by omega)).trans b1, (hsl 0x1e8 (by omega)).trans b2⟩, (hsl 0x1a8 (by omega)).trans s1,
    (hsl 0x1b0 (by omega)).trans (s2.trans (hsl 0x1a8 (by omega)).symm), (hsl 0x1b8 (by omega)).trans s3,
    ⟨?_, ?_, ?_⟩, hR1 ▸ hRs, hR2 ▸ hPRs⟩
  · simpa [GenF.Layouts.Vec.cap] using hcw
  · rw [r18, h18, ← hsl 0x308 (by omega)]
    simpa [GenF.Layouts.Vec.ptr, X.at_add] using hbody
  · rw [r9, hr10, (v_limbs _ _ _).1, red_spill, show X.sp + 400#64 = X.at_ 0x190 from rfl,
      show X.sp + 392#64 = X.at_ 0x188 from rfl, show X.sp + 384#64 = X.at_ 0x180 from rfl,
      show X.sp + 360#64 = X.at_ 0x168 from rfl, hsl 0x190 (by omega), hsl 0x188 (by omega),
      hsl 0x180 (by omega), hsl 0x168 (by omega), h190, h188, h180, h168, h8, ← hw]
    ac_rfl
  · rw [r24, hr11, (v_limbs _ _ _).2, red_spill, h19, h9, h27, h23, h24, ← hw]
    ac_rfl
  · simp only [Pl.get] at c1 ⊢
    rw [hsl 0x198 (by omega), c1, hsl 0x148 (by omega)]
  · simp only [Pl.get] at c2 ⊢
    rw [hsl 0x1a0 (by omega), c2, hsl 0x118 (by omega)]
  · simp only [Pl.get] at c3 ⊢
    rw [hsl 0x1c0 (by omega), c3, hsl 0x2f0 (by omega)]

set_option rv_sym.heap true in
/-- **`fold_row` and the correction's sum** (labels 865 to 884). -/
theorem a9_r5 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R k b (hH : Hyp env p i L n need X Q ret top)
    (k7a : ∀ v t' r M, C7aAt X cfg sc ℓ s c al rs sub R k b v t' r M → AtV p i Q ret top rest 1770 r M)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) (hC : N865 X cfg sc ℓ s c al rs sub R k b t' r M) :
    AtV p i Q ret top rest 1730 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨lv, bWh, bLn, nv, hJ, hkv, hev, h18, hnv, h190, h8, h188, h180, h168, h19, h24, h9, h27, h23⟩ := hC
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
  have h16 : (X.regs .x2).toNat % 16 = 0 := by rw [hx2]; exact F.al
  have hN := hJ.1
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, bV, bS, bR, bF, bA, bG, g, -, -, hV, hLc, hAt, hperm, -, hhi, -⟩, -⟩ := hN
  have h2 : r .x2 = X.sp := hV.1.1
  have hcode : M.code = X.m.code := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env top M := hW.after hcode
  have hae := F.hae
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨hOk, hal, hℓ, hgl, hql, -, -, hwl⟩ := nfl_facts hJ.1
  have hk := hJ.2.1
  have e22 : r .x22 = R.queries.getD k 0 := hJ.2.2.2.2.2.2.2.2.1
  have hfp := fold_pre hlo hae hJ.1
  have hLl : ∀ b ∈ bLn, b ∈ lv := fun b hb => hperm.symm.subset (by simp [hb])
  have st2 := Stash9.mk (And.intro hOk <| And.intro hal <| And.intro hℓ <| And.intro hgl <| And.intro hql <|
    And.intro hwl <| And.intro hk <| And.intro e22 <| And.intro hfp hLl)
  have stash := Stash9.mk (And.intro hJ <| And.intro hkv <| And.intro hE <| And.intro hS <| And.intro hV <|
    And.intro hcode <| And.intro hperm <| And.intro hnv <| And.intro h190 <| And.intro h8 <| And.intro h188 <|
    And.intro h180 <| And.intro h168 <| And.intro h19 <| And.intro h24 <| And.intro h9 <| And.intro h18 <|
    And.intro h27 <| And.intro h23 <| And.intro hae <| And.intro hP <| And.intro hLc hev)
  clear hJ hkv hE hS hV hcode hperm hnv h190 h8 h188 h180 h168 h19 h24 h9 h18 h27 h23 hae hP hLc hev hOk hal hℓ hgl
    hql hwl hk e22 hfp hLl
  have hR := h2
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1770] with [hL]
    using [F.hFr (Model.lanesOfRust ℓ (R.words.getD k [])) rs lv bLn (X.τ + (d865 X cfg ℓ al k +
      grownP al.length s.glued.length))]
  all_goals obtain ⟨hOk, hal, hℓ, hgl, hql, hwl, hk, e22, hfp, hLl⟩ := Stash9.out st2
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hev⟩ := Stash9.out stash
    obtain ⟨cap, ptr, buf, ebs, e1, e2, e3, rest⟩ := hev
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, X.at_add] at e1 e2 e3
    exact ⟨cap, ptr, buf, ebs, e1, e2, e3, rest⟩
  · exact hfp.1
  · exact hfp.2.1.1
  · exact hfp.2.1.2
  · exact hfp.2.2.1
  · exact hfp.2.2.2.1.1
  · exact hfp.2.2.2.1.2
  · exact hfp.2.2.2.2
  · exact ⟨g, hAt, hLl, hhi⟩
  · intro fr st r' m' ⟨h10, hs⟩ ha
    obtain ⟨hJ, -, -, hS, -⟩ := Stash9.out stash
    rcases hs with hs | hs
    · have hlr := lanes_room (μ := X.logN - al.length) (f := foldOf cfg ℓ) (d := readsP X cfg ℓ al) (k := k)
        (le_refl _)
      exact hS fr st r' m' ⟨h10, .inl (a9_room hOk hal hℓ hgl (by rw [← hql]; exact hk)
        (d := d865 X cfg ℓ al k) (s := 0) (by unfold d865; omega) hs)⟩ ha
    · have hs' : Model.foldRowRust (Model.lanesOfRust ℓ (R.words.getD k [])) (BF64.ofBitVec (r .x22)) rs = none :=
        hs
      rw [e22] at hs'
      exact hS fr st r' m' ⟨h10, .inr (hJ.2.2.2.2.2.2.2.2.2.2.2.2 |>.2 (step_fold hk hwl hs'))⟩ ha
  · obtain ⟨hJ, hkv, -, -, -, -, -, hnv, h190, h8, h188, h180, h168, h19, h24, h9, h18, h27, h23, hae, hP, -, -⟩ :=
      Stash9.out stash
    obtain ⟨v, hv⟩ := c7a_of hlo hhi2 h16 hae hP hJ hkv hAt hhi h18 hnv h190 h8 h188 h180 h168 h19 h24 h9 h27 h23
      hret1_14 hret1_17 hret1_16 rfl rfl (Tactic.rf_get_x2 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x24 ..)
    exact k7a v _ _ _ hv

/-! ## From C6 -/

set_option rv_sym.heap true in
/-- **C6 to the loop's head at query 0, or with no queries to its exit** (labels 734 to 744, 917, 918). -/
theorem a9_c6 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R (hH : Hyp env p i L n need X Q ret top)
    (k7 : ∀ t' r M, C7At X cfg sc ℓ s c al rs sub R 0 0 t' r M → AtV p i Q ret top rest 1598 r M)
    (k8 : ∀ t' r M, C8At X cfg sc ℓ s c al rs sub R 0 t' r M → AtV p i Q ret top rest 1838 r M)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) (hC : C6At X cfg sc ℓ s c al rs sub R t' r M) :
    AtV p i Q ret top rest 1468 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨hN, k23, k24, k28, k19, k25, k9, hRs, hPRs⟩ := hC
  have hN' := hN
  obtain ⟨hsub, hℓ, ⟨bRd, bSub, bH, bHi, bO, bQ, bW, bWd, hLv, hRd, hSb, hRA⟩, hrl, hCf, hc, hRp, hJ, hLvl, hal, hgl,
    hql, hhl, hol, hwl, hwl'⟩ := hN
  have hV := hLv.2.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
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
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  have hR := And.intro h2 (And.intro k19 (And.intro k25 (And.intro k23 (And.intro k24 (And.intro k28 k9)))))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1598, 1838] with [hL]
  all_goals have hq := q_bound hRA
  · have hq0 : R.queries.length = 0 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have hnil : R.queries = [] := List.length_eq_zero_iff.1 hq0
    refine k8 t' _ _ ⟨?_, ⟨by rw [Tactic.rf_get_x8, Model.limbs_zero]; rfl,
      by rw [Tactic.rf_get_x27, Model.limbs_zero]; rfl⟩, Tactic.rf_get_x9 .., Tactic.rf_get_x24 ..,
      Tactic.rf_get_x28 .., ?_, ?_⟩
    · rw [← reads_level hℓ hal, ← hql, hq0, Nat.zero_mul, Nat.add_zero]
      exact nf_regs hN' (Tactic.rf_get_x2 ..)
    · unfold Rest at hRs ⊢
      rw [hRs]
      unfold afterReads
      rw [Model.batchedRust, hnil]
      rfl
    · refine hPRs.trans ?_
      unfold afterReadsFail
      rw [Model.batchedRust, hnil]
      exact Iff.rfl
  · have h2f8 := qw_slot hRA
    simp only [Ctx.at_] at h2f8
    have hq1 : 0 < R.queries.length := Nat.pos_of_ne_zero fun h => hc (by rw [h])
    refine k7 t' _ _ ⟨?_, hq1, ⟨by rw [Tactic.rf_get_x8, Model.limbs_zero]; rfl,
      by rw [Tactic.rf_get_x27, Model.limbs_zero]; rfl⟩, fun _ => rfl, Tactic.rf_get_x9 .., Tactic.rf_get_x24 ..,
      Tactic.rf_get_x28 .., ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, hRs, hPRs⟩
    · rw [Nat.zero_mul, Nat.add_zero]
      exact nf_regs hN' (Tactic.rf_get_x2 ..)
    · rw [Tactic.rf_get_x23, shl_ofNat 3 (by omega)]
      congr 1
    · rw [Tactic.rf_get_x10, h2f8, shl_ofNat 4 (by omega)]
      congr 1
    · rw [Tactic.rf_get_x10, Tactic.rf_get_x12, h2f8, hwl]
    all_goals simp only [Pl.get, Ctx.at_, Tactic.rf_get_x30, Tactic.rf_get_x29, Tactic.rf_get_x7, Nat.mul_zero]
    all_goals exact (BitVec.add_zero _).symm

/-- **A9**: from C6 to C7 at query 0 or C8, and from C7 at query `k` to C7a. -/
theorem a9_proof : A9Goal env p i L n need := by
  intro X Q ret top rest cfg sc ℓ s c al rs sub R hH
  refine ⟨a9_c6 X Q ret top rest cfg sc ℓ s c al rs sub R hH, fun k b k7a t' r M hC => ?_⟩
  refine a9_r1 X Q ret top rest cfg sc ℓ s c al rs sub R k b hH (fun t' r M h => ?_) t' r M hC
  refine a9_r2 X Q ret top rest cfg sc ℓ s c al rs sub R k b hH (fun t' r M h => ?_) t' r M h
  refine a9_r3 X Q ret top rest cfg sc ℓ s c al rs sub R k b hH (fun t' r M h => ?_) t' r M h
  refine a9_r4 X Q ret top rest cfg sc ℓ s c al rs sub R k b hH (fun t' r M h => ?_) t' r M h
  exact a9_r5 X Q ret top rest cfg sc ℓ s c al rs sub R k b hH k7a t' r M h

end Rv64mc.ProofF.Whir.StackedOpening

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a9_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.StackedOpening.a9_proof
