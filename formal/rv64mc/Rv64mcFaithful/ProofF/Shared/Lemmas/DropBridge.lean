/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.DropBridge

  **From the representations to the drops' block lists.** The representations (`Shared/Repr/Layout.lean`) name the
  blocks a value owns in `VecAtH`'s order (a buffer, then its elements'); the drops (`DropBBSpecT`,
  `DropLayoutSpecT`) name them by functions of memory in the order they free them (`formsB`, `bbB`, `layoutB`: the
  elements', then the buffer). The two lists are permutations of each other (`formsB_perm`, `bbB_perm`,
  `layoutB_perm`); an empty `Vec` owns no block on either side (`oldBlocks 0 = []`, `BufH` of 0 bytes). Hence the
  drop's distinctness and ownership conjuncts are the representation's list's, and its post's `live.diff` is the same
  for either list (`List.Perm.diff_left`, `dropPost_perm`). The length conjuncts of the drops' preconditions
  (`formsOk`, `bbOk`, `layoutOk`) follow from the representations too (`formsOk_of`, `bbOk_of`, `layoutOk_of`).
  The distinctness itself does not follow from a representation (two inner vectors may share a buffer): a caller
  gets it from elsewhere, for example from its live set.

  Every address is a `Nat` `c` naming the header's word `a` (`BitVec.ofNat 64 c = a`), so no lemma needs a bound
  against wrapping.

  Moved from `Layout/DropBridge.lean`; the names keep its namespace, `Rv64mc.ProofF.Layout.DropBridge`.

  ## Main results

  * `seqB_perm`, `vecB_perm`, `oldBlocks_eq`: the generic bridges
  * `formsB_perm`, `vvB_perm`, `bbB_perm`, `tableB_perm`, `layoutB_perm`
  * `formsOk_of`, `vvOk_of`, `bbOk_of`, `layoutOk_of`
  * `dropPost_perm`, `nodup_own_of_perm`, and `bbB_perm_of`, `layoutB_perm_of`, `formsB_perm_of` at `a.toNat`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueLayoutDefs
import Rv64mcFaithful.ProofF.Shared.Repr.Layout

namespace Rv64mc.ProofF.Layout.DropBridge

open RiscvZkvm.Rv64 Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Drop.VecVecForm
open Rv64mc.ProofF.Alloc.Hyps (oldBlocks)

theorem ofNat_add {c : Nat} {a : Word} (h : BitVec.ofNat 64 c = a) (k : Nat) :
    BitVec.ofNat 64 (c + k) = a + BitVec.ofNat 64 k := by
  subst h; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

theorem ofNat_toNat (a : Word) : BitVec.ofNat 64 a.toNat = a := BitVec.eq_of_toNat_eq (by simp)

/-! ## The generic bridges -/

/-- **The elements' blocks**: `seqB` lists `f` at each element's address in order, `ebs.flatten` the blocks each
element owns; pointwise permutations give a permutation. -/
theorem seqB_perm {f : Nat → List Hole} {sz : Nat} :
    ∀ (ebs : List (List Hole)) (c : Nat), (∀ k (h : k < ebs.length), (f (c + sz * k)).Perm ebs[k]) →
      (seqB f c sz ebs.length).Perm ebs.flatten
  | [], _, _ => by simp [seqB]
  | e :: es, c, h => by
    simp only [List.length_cons, seqB, List.flatten_cons]
    have h0 := h 0 (by simp)
    rw [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero] at h0
    refine List.Perm.append h0 (seqB_perm es (c + sz) fun k hk => ?_)
    have e : c + sz + sz * k = c + sz * (k + 1) := by rw [Nat.mul_succ]; omega
    have hk1 := h (k + 1) (by simp; omega)
    rw [List.getElem_cons_succ] at hk1
    rw [e]; exact hk1

section Generic

variable {α : Type} {sz : Nat} {E : MachineState → Word → α → List Hole → Prop} {M : MachineState} {a : Word}
  {xs : List α} {bs : List Hole} {c : Nat}

theorem hcap_eq (hc : BitVec.ofNat 64 c = a) :
    hcap M c = (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap)).toNat := by
  unfold hcap memNat; rw [hc]; simp

theorem hptr_eq (hc : BitVec.ofNat 64 c = a) :
    hptr M c = (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)).toNat := by
  unfold hptr memNat; rw [ofNat_add hc]

theorem hlen_eq (hc : BitVec.ofNat 64 c = a) :
    hlen M c = (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len)).toNat := by
  unfold hlen memNat; rw [ofNat_add hc]

/-- **A `Vec`'s header, read by the drops' accessors**: capacity, pointer, length and the elements' addresses. -/
theorem vec_header (hc : BitVec.ofNat 64 c = a) (h : VecAtH sz E M a xs bs) :
    ∃ (buf : List Hole) (ebs : List (List Hole)), hlen M c = xs.length ∧ xs.length ≤ hcap M c ∧
      BufH (BitVec.ofNat 64 (hptr M c)) (sz * hcap M c) buf ∧ ebs.length = xs.length ∧
      (∀ k (h : k < xs.length) (h' : k < ebs.length), E M (BitVec.ofNat 64 (hptr M c + sz * k)) xs[k] ebs[k]) ∧
      bs = buf ++ ebs.flatten := by
  obtain ⟨cap, ptr, buf, ebs, hcp, hpt, hln, hle, hlt, -, hbuf, hel, he, rfl⟩ := h
  have hC : hcap M c = cap := by rw [hcap_eq hc, hcp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hP : hptr M c = ptr.toNat := by rw [hptr_eq hc, hpt]
  have hL : hlen M c = xs.length := by rw [hlen_eq hc, hln, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨buf, ebs, hL, hC ▸ hle, by rw [hP, hC, ofNat_toNat]; exact hbuf, hel, fun k hk hk' => ?_, rfl⟩
  rw [hP, ofNat_add (ofNat_toNat ptr)]; exact he k hk hk'

/-- **A `Vec`'s blocks, in the drop's order**: a permutation of `VecAtH`'s, given the same for every element. -/
theorem vecB_perm {f : Nat → List Hole} (hsz : 0 < sz)
    (hE : ∀ c' p x eb, BitVec.ofNat 64 c' = p → E M p x eb → (f c').Perm eb)
    (hc : BitVec.ofNat 64 c = a) (h : VecAtH sz E M a xs bs) : (vecB sz f M c).Perm bs := by
  obtain ⟨buf, ebs, hL, -, hbuf, hel, he, rfl⟩ := vec_header hc h
  unfold vecB
  have hlt : hptr M c < 2 ^ 64 := by unfold hptr memNat; exact BitVec.isLt _
  rw [hL, ← hel, BufH.eq_oldBlocks hsz hbuf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact (List.Perm.append (seqB_perm ebs _ fun k hk => hE _ _ _ _ rfl (he k (hel ▸ hk) hk))
    (List.Perm.refl _)).trans List.perm_append_comm

/-- **A plain `Vec`'s blocks** are the drop's `oldBlocks` of its header. -/
theorem oldBlocks_eq {El : MachineState → Word → α → Prop} (hsz : 0 < sz) (hc : BitVec.ofNat 64 c = a)
    (h : PVecAtH sz El M a xs bs) : oldBlocks (hcap M c) (hptr M c) sz = bs := by
  obtain ⟨buf, hb, rfl⟩ := h.blocks
  rw [BufH.eq_oldBlocks hsz hb, hcap_eq hc, hptr_eq hc]

end Generic

/-! ## `Form`s, `Vec<Form>`s, `Vec<Vec<Form>>`s -/

variable {M : MachineState} {p : Word} {c : Nat} {bs : List Hole}

theorem usizeB_perm {ns : List Nat} (hc : BitVec.ofNat 64 c = p) (h : UsizeVecAtH M p ns bs) :
    (usizeB M c).Perm bs :=
  .of_eq (oldBlocks_eq (sz := usizeBytes) (by decide) hc h)

theorem formB_perm {f : Form} (hc : BitVec.ofNat 64 c = p) (h : FormAtH M p f bs) : (formB M c).Perm bs :=
  vecB_perm (by decide) (fun _ _ _ _ hc' ht => usizeB_perm (by rw [hc']; simp) ht.1) (by rw [hc]; simp) h

theorem formsB_perm {fs : List Form} (hc : BitVec.ofNat 64 c = p) (h : FormsAtH M p fs bs) :
    (formsB M c).Perm bs :=
  vecB_perm (by decide) (fun _ _ _ _ hc' hf => formB_perm hc' hf) hc h

theorem vvB_perm {fss : List (List Form)} (hc : BitVec.ofNat 64 c = p) (h : FormVecsAtH M p fss bs) :
    (vvB M c).Perm bs :=
  vecB_perm (by decide) (fun _ _ _ _ hc' hf => formsB_perm hc' hf) hc h

/-! ## `Vec<BusBlock>` and `Layout` -/

theorem bbB_perm {bbs : List BusBlock} (hc : BitVec.ofNat 64 c = p)
    (h : VecAtH GenF.Layouts.BusBlock.byteSize BusBlockAtH M p bbs bs) : (bbB M c).Perm bs :=
  vecB_perm (by decide) (fun _ _ _ _ hc' hb => formsB_perm (by rw [hc']; simp) hb.2.2.2.2.2.2) hc h

theorem tableB_perm {t : Model.TableRust} (hc : BitVec.ofNat 64 c = p) (h : TableAtH M p t bs) :
    (tableB M c).Perm bs := by
  obtain ⟨-, -, b1, b2, hp, ⟨u1, u2, hu1, hu2, rfl⟩, rfl⟩ := h
  unfold tableB
  rw [oldBlocks_eq (by decide) (by rw [hc]; simp) hp, List.append_assoc]
  refine List.Perm.append_left _ (List.Perm.append (vvB_perm ?_ hu1) (vvB_perm ?_ hu2))
  · rw [ofNat_add hc]; simp
  · rw [ofNat_add hc, BitVec.add_assoc]; rfl

theorem layoutB_perm {l : Model.LayoutRust} {bc : Word} (hc : BitVec.ofNat 64 c = p)
    (h : LayoutAtH M p l bc bs) : (layoutB M c).Perm bs := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, bt, bp, bl, bc', bpl, bh, ht, hp, hl, hct, hpl, hh, rfl⟩ := h
  unfold layoutB
  rw [oldBlocks_eq (by decide) (ofNat_add hc _) hpl,
    oldBlocks_eq (sz := usizeBytes) (by decide) (ofNat_add hc _) hh]
  refine (((((vecB_perm (by decide) (fun _ _ _ _ hc' ht' => tableB_perm hc' ht') (by rw [hc]; simp) ht).append
    (bbB_perm (ofNat_add hc _) hp)).append (bbB_perm (ofNat_add hc _) hl)).append
    (bbB_perm (ofNat_add hc _) hct)).append (List.Perm.refl _)).append (List.Perm.refl _)

/-! ## The drops' length conjuncts -/

theorem formOk_of {f : Form} (hc : BitVec.ofNat 64 c = p) (h : FormAtH M p f bs) : formOk M c := by
  obtain ⟨-, -, hL, h, -⟩ := vec_header (by rw [hc]; simp) h
  unfold formOk; omega

theorem formsOk_of {fs : List Form} (hc : BitVec.ofNat 64 c = p) (h : FormsAtH M p fs bs) : formsOk M c := by
  obtain ⟨-, ebs, hL, hle, -, hel, he, -⟩ := vec_header hc h
  exact ⟨hL ▸ hle, fun j hj => formOk_of rfl (he j (hL ▸ hj) (hel ▸ hL ▸ hj))⟩

theorem vvOk_of {fss : List (List Form)} (hc : BitVec.ofNat 64 c = p) (h : FormVecsAtH M p fss bs) : vvOk M c := by
  obtain ⟨-, ebs, hL, hle, -, hel, he, -⟩ := vec_header hc h
  exact ⟨hL ▸ hle, fun j hj => formsOk_of rfl (he j (hL ▸ hj) (hel ▸ hL ▸ hj))⟩

theorem bbOk_of {bbs : List BusBlock} (hc : BitVec.ofNat 64 c = p)
    (h : VecAtH GenF.Layouts.BusBlock.byteSize BusBlockAtH M p bbs bs) : bbOk M c := by
  obtain ⟨-, ebs, hL, hle, -, hel, he, -⟩ := vec_header hc h
  exact ⟨hL ▸ hle, fun j hj => formsOk_of (by simp) (he j (hL ▸ hj) (hel ▸ hL ▸ hj)).2.2.2.2.2.2⟩

theorem tableOk_of {t : Model.TableRust} (hc : BitVec.ofNat 64 c = p) (h : TableAtH M p t bs) : tableOk M c := by
  obtain ⟨-, -, b1, b2, -, ⟨u1, u2, hu1, hu2, -⟩, -⟩ := h
  exact ⟨vvOk_of (by rw [ofNat_add hc]; simp) hu1, vvOk_of (by rw [ofNat_add hc, BitVec.add_assoc]; rfl) hu2⟩

theorem layoutOk_of {l : Model.LayoutRust} {bc : Word} (hc : BitVec.ofNat 64 c = p) (h : LayoutAtH M p l bc bs) :
    layoutOk M c := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, bt, bp, bl, bc', bpl, bh, ht, hp, hl, hct, -, -, -⟩ := h
  obtain ⟨-, ebs, hL, hle, -, hel, he, -⟩ := vec_header (by rw [hc]; simp) ht
  exact ⟨hL ▸ hle, fun k hk => tableOk_of rfl (he k (hL ▸ hk) (hel ▸ hL ▸ hk)), bbOk_of (ofNat_add hc _) hp,
    bbOk_of (ofNat_add hc _) hl, bbOk_of (ofNat_add hc _) hct⟩

/-! ## The drops' posts -/

/-- **A drop's post does not see the order of its blocks.** -/
theorem dropPost_perm {live B B' live' : List Hole} (h : B.Perm B') :
    DropPost live B live' ↔ DropPost live B' live' := by
  unfold DropPost
  rw [List.Perm.diff_left live h]
  exact and_congr_right fun _ => ⟨fun hb b hm => hb b (h.mem_iff.2 hm), fun hb b hm => hb b (h.mem_iff.1 hm)⟩

/-- **`drop<Vec<BusBlock>>`'s blocks** at a `Vec<BusBlock>`'s header `a`: a permutation of the representation's. -/
theorem bbB_perm_of {bbs : List BusBlock} {a : Word}
    (h : VecAtH GenF.Layouts.BusBlock.byteSize BusBlockAtH M a bbs bs) : (bbB M a.toNat).Perm bs :=
  bbB_perm (ofNat_toNat a) h

/-- **`drop<Layout>`'s blocks** at a `Layout`'s header `a`: a permutation of the representation's. -/
theorem layoutB_perm_of {l : Model.LayoutRust} {bc a : Word} (h : LayoutAtH M a l bc bs) :
    (layoutB M a.toNat).Perm bs :=
  layoutB_perm (ofNat_toNat a) h

/-- **`drop<Vec<Vec<Form>>>`'s blocks** at a `Vec<Form>`'s header `a`: a permutation of the representation's. -/
theorem formsB_perm_of {fs : List Form} {a : Word} (h : FormsAtH M a fs bs) : (formsB M a.toNat).Perm bs :=
  formsB_perm (ofNat_toNat a) h

/-- **A drop's distinctness and ownership conjuncts** from the representation's list: the drop's list `B` is a
permutation of it. -/
theorem nodup_own_of_perm {B own : List Hole} (h : B.Perm bs) (hn : bs.Nodup) (ho : ∀ b ∈ bs, b ∈ own) :
    B.Nodup ∧ ∀ b ∈ B, b ∈ own :=
  ⟨h.nodup_iff.2 hn, fun b hb => ho b (h.mem_iff.1 hb)⟩

/--
info: 'Rv64mc.ProofF.Layout.DropBridge.bbB_perm_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bbB_perm_of

/--
info: 'Rv64mc.ProofF.Layout.DropBridge.layoutB_perm_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms layoutB_perm_of

/--
info: 'Rv64mc.ProofF.Layout.DropBridge.formsB_perm_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms formsB_perm_of

/--
info: 'Rv64mc.ProofF.Layout.DropBridge.dropPost_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dropPost_perm

/--
info: 'Rv64mc.ProofF.Layout.DropBridge.bbOk_of' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bbOk_of

/--
info: 'Rv64mc.ProofF.Layout.DropBridge.layoutOk_of' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms layoutOk_of

/--
info: 'Rv64mc.ProofF.Layout.DropBridge.nodup_own_of_perm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nodup_own_of_perm

end Rv64mc.ProofF.Layout.DropBridge
