/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.Lemmas

  **What `verify_stacked_opening`'s level cuts keep** (`Cuts.lean`'s `Lv`), for every part from C2 on. A change of
  memory inside a step's write set at the entry's stack top (`StepW` of the blocks in use: the stack below the entry's
  `sp`, which holds the whole frame, the allocator's static, the heap outside the blocks in use) that leaves `Lv`'s
  frame slots (`lvSlots`) alone keeps the frame, the arguments, `values`, `scales`, the config, the level's locals and
  the transcript (`lvParts_keep`): the caller's transcript, its `Proof` and the root lie on the caller's stack or in
  blocks in use (`VsoPre`), every buffer in a block in use. An allocation that returned adds its block to the
  function's own (`hp_alloc`).

  ## Main definitions

  * `lvSlots`

  ## Main results

  * `Ctx.at_add`, `Ctx.at_toNat`, `nW_of`, `BodyAtH.agree`, `SlotsVecH.agree`, `GluedClaimAtH.agree`
  * `lvParts_keep`, `hp_alloc`
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.Parts
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.Shared.Lemmas.Transcript

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Auto (AllocNew)
open Rv64mc.Spec.Transcript (Apart)
open Rv64mc.ProofF.Shared.Contracts (EListAtH)

/-- **The frame slots `Lv` reads**: `Fr`'s saves, `Args`, `values`' pointer, `scales` and closure 1's environment,
the config's slots, `ℓ`, `alphas`' and `glued`'s headers. -/
def lvSlots : List Nat :=
  [0x60, 0x88, 0x90, 0x98, 0xa0, 0xb0, 0xb8, 0xd0, 0xd8, 0xe0, 0xe8, 0xf0, 0xf8, 0x100, 0x108, 0x110, 0x120, 0x1f0,
    0x1f8, 0x200, 0x208, 0x210, 0x218, 0x258, 0x260, 0x268, 0x270, 0x278, 0x280, 0x288, 0x318, 0x320, 0x328, 0x330,
    0x338, 0x340, 0x348, 0x350, 0x358, 0x360, 0x368, 0x370, 0x378]

theorem Ctx.at_add (X : Ctx) (o k : Nat) : X.at_ o + BitVec.ofNat 64 k = X.at_ (o + k) := by
  unfold Ctx.at_
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.add_mod]

theorem Ctx.at_toNat {X : Ctx} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {o : Nat} (ho : o < 0x380) :
    (X.at_ o).toNat = (X.regs .x2).toNat - 0x380 + o := by
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  unfold Ctx.at_
  rw [toNat_add_ofNat (by omega), hsp]

/-- **A word a step at the entry's stack top does not write**: at or above that top, in a block in use, or below
the stack, outside the heap and the allocator's static. -/
theorem nW_of {X : Ctx} {g : LHeap} {lv : List Hole} {M : MachineState} (hAt : AllocAt X.env.alloc M g lv)
    (hlo : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat) {x : Word}
    (hx : (X.regs .x2).toNat ≤ x.toNat ∨ (∃ b ∈ lv, b.Mem x.toNat) ∨
      (x.toNat < X.env.stackLimit.toNat ∧ (x.toNat < X.env.alloc.bottom ∨ X.env.alloc.top ≤ x.toNat) ∧
        (x.toNat < X.env.alloc.heap ∨ X.env.alloc.heap + X.env.alloc.statSize ≤ x.toNat))) :
    ¬ StepW X.env lv (X.regs .x2) x := by
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  intro hw
  unfold StepW MayWriteH at hw
  rcases hx with hx | ⟨b, hb, hm⟩ | ⟨h1, h2, h3⟩
  · rcases hw with h | h | h | ⟨h, h', -⟩ <;> omega
  · have hk := hAt.1.2.2.1.block b hb
    have e1 := hAt.1.1
    have e2 := hAt.1.2.1
    simp only [Hole.Mem, Hole.stop] at hk hm
    rcases hw with h | h | h | ⟨-, -, h⟩
    · omega
    · exact h
    · omega
    · exact h ⟨b, hb, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
  · rcases hw with h | h | h | ⟨h, h', -⟩ <;> omega

/-- A block in use of the allocator in memory agrees, from its address, where no step at the stack top wrote. -/
theorem blk_agree {X : Ctx} {g : LHeap} {lv : List Hole} {M M' : MachineState} (hAt : AllocAt X.env.alloc M g lv)
    (hlo : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat) (hk : FrameW (StepW X.env lv (X.regs .x2)) M M') {b : Hole}
    (hb : b ∈ lv) :
    Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := by
  have h8 := (hAt.1.2.2.1.block b hb).2.1
  intro x h1 h2
  refine hk x (nW_of hAt hlo (.inr (.inl ⟨b, hb, ?_⟩)))
  simp only [Hole.Mem, Hole.stop]
  omega

/-- **A buffer kept** where its block agrees, each element read from its own `sz` bytes. -/
theorem BodyAtH.agree {α : Type} {sz : Nat} {El : MachineState → Word → α → Prop} {M M' : MachineState}
    {cap : Nat} {ptr : Word} {xs : List α} {bs : List Hole} (h : BodyAtH sz El M cap ptr xs bs) (hsz : 0 < sz)
    (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size))
    (hel : ∀ (p : Word) (x : α), p.toNat + sz < 2 ^ 64 → Agree M M' (p.toNat / 8 * 8) (p.toNat + sz) →
      El M p x → El M' p x) :
    BodyAtH sz El M' cap ptr xs bs := by
  obtain ⟨hle, hlt, hw, hbuf, he⟩ := h
  refine ⟨hle, hlt, hw, hbuf, fun k hk => ?_⟩
  have hkc : sz * k + sz ≤ sz * cap := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have hpk : (ptr + BitVec.ofNat 64 (sz * k)).toNat = ptr.toNat + sz * k := toNat_add_ofNat (by omega)
  refine hel _ _ (by omega) ?_ (he k hk)
  rcases hbuf with ⟨h0, -⟩ | ⟨-, bl, rfl, ha, hs⟩
  · exact absurd h0 (by have := Nat.mul_le_mul_left sz (show 1 ≤ cap by omega); omega)
  · have := le_alignSize (sz * cap)
    refine (hb bl (by simp)).mono ?_ ?_ <;> rw [hpk] <;> omega

/-- **A `Vec` with its header in frame slots kept** where the slots and its block agree. -/
theorem SlotsVecH.agree {α : Type} {sz : Nat} {El : MachineState → Word → α → Prop} {X : Ctx}
    {M M' : MachineState} {c q : Nat} {l : Option Nat} {xs : List α} {bs : List Hole}
    (h : SlotsVecH sz El X M c q l xs bs) (hsz : 0 < sz) (hc : M'.getMem (X.at_ c) = M.getMem (X.at_ c))
    (hq : M'.getMem (X.at_ q) = M.getMem (X.at_ q))
    (hl : ∀ o, l = some o → M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size))
    (hel : ∀ (p : Word) (x : α), p.toNat + sz < 2 ^ 64 → Agree M M' (p.toNat / 8 * 8) (p.toNat + sz) →
      El M p x → El M' p x) :
    SlotsVecH sz El X M' c q l xs bs := by
  obtain ⟨cap, h1, h2, h3⟩ := h
  refine ⟨cap, hc.trans h1, ?_, ?_⟩
  · cases l with
    | none => trivial
    | some o => exact (hl o rfl).trans h2
  · rw [hq]; exact BodyAtH.agree h3 hsz hb hel

/-- A word inside an agreeing range. -/
theorem agree_word {M M' : MachineState} {lo hi : Nat} (h : Agree M M' lo hi) {p : Word} {k : Nat}
    (hp : p.toNat + k + 8 < 2 ^ 64) (h1 : lo ≤ p.toNat + k) (h2 : p.toNat + k < hi) :
    M'.getMem (p + BitVec.ofNat 64 k) = M.getMem (p + BitVec.ofNat 64 k) :=
  h _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)

theorem add_add_ofNat (p : Word) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.add_mod]

/-- **A `GluedClaim` kept** where its 80 bytes and its blocks agree. -/
theorem GluedClaimAtH.agree {M M' : MachineState} {p : Word} {g : Model.GluedClaimRust} {eb : List Hole}
    (hp : p.toNat + GenF.Layouts.GluedClaim.byteSize < 2 ^ 64)
    (ha : Agree M M' (p.toNat / 8 * 8) (p.toNat + GenF.Layouts.GluedClaim.byteSize))
    (hb : ∀ b ∈ eb, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) (h : GluedClaimAtH M p g eb) :
    GluedClaimAtH M' p g eb := by
  simp only [GenF.Layouts.GluedClaim.byteSize] at hp ha
  have w : ∀ k, k + 8 ≤ 80 → M'.getMem (p + BitVec.ofNat 64 k) = M.getMem (p + BitVec.ofNat 64 k) := fun k hk =>
    agree_word ha (by omega) (by omega) (by omega)
  obtain ⟨hw, he, hf, hfs⟩ := h
  refine ⟨?_, ?_, hf, (w 72 (by decide)).trans hfs⟩
  · simp only [GenF.Layouts.GluedClaim.weight, BitVec.add_zero] at hw ⊢
    cases hgw : g.weight with
    | ood pt =>
      rw [hgw] at hw
      obtain ⟨ht, hv⟩ := hw
      refine ⟨(w 0 (by decide)).trans ht, ?_⟩
      simp only [GenF.Layouts.GluedWeight.Ood.f0] at hv ⊢
      refine EVecAtH.agree hv ?_ ?_ ?_ hb <;>
        simp only [add_add_ofNat, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len] <;>
        exact w _ (by decide)
    | queries ml qs qw =>
      rw [hgw] at hw
      obtain ⟨hml, bq, bw, rfl, hq, hv, hm⟩ := hw
      simp only [GenF.Layouts.GluedWeight.Queries.queries, GenF.Layouts.GluedWeight.Queries.query_weights,
        GenF.Layouts.GluedWeight.Queries.message_log, BitVec.add_zero] at hq hv hm ⊢
      refine ⟨hml, bq, bw, rfl, ?_, ?_, (w 48 (by decide)).trans hm⟩
      · unfold U64VecAtH at hq ⊢
        simp only [GenF.Layouts.GluedWeight.Queries.queries, BitVec.add_zero]
        refine PVecAtH.agree hq (by decide) ?_ ?_ ?_ (fun b hb' => hb b (List.mem_append_left _ hb'))
          fun q x h1 h2 he => ?_
        · exact w 0 (by decide)
        · exact w 8 (by decide)
        · exact w 16 (by decide)
        · have := agree_word h2 (p := q) (k := 0) (by simp only [GenF.Layouts.K.byteSize] at h1; omega) (by omega)
            (by simp only [GenF.Layouts.K.byteSize]; omega)
          rw [BitVec.add_zero] at this
          exact this.trans he
      · refine EVecAtH.agree hv ?_ ?_ ?_ (fun b hb' => hb b (List.mem_append_right _ hb')) <;>
          simp only [add_add_ofNat, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len] <;>
          exact w _ (by decide)
  · simp only [GenF.Layouts.GluedClaim.scalar, EAtH, add_add_ofNat, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at he ⊢
    exact ⟨(w _ (by decide)).trans he.1, (w _ (by decide)).trans he.2⟩

/-- **A region the caller placed with `DstOk` and `OffFree`** (8-aligned): on its stack or in a block in use, so
no step at the stack top writes it. -/
theorem region_nW {X : Ctx} {g : LHeap} {lv : List Hole} {M : MachineState} (hAt : AllocAt X.env.alloc M g lv)
    (hlo : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat) (hlv : ∀ b ∈ X.live, b ∈ lv) {a : Word} {k : Nat}
    (hk : 0 < k) (ha : a.toNat % 8 = 0) (hD : DstOk X.env (X.regs .x2) a k) (hO : OffFree X.env X.live a k)
    {x : Word} (h1 : a.toNat ≤ x.toNat) (h2 : x.toNat < a.toNat + k) : ¬ StepW X.env lv (X.regs .x2) x := by
  refine nW_of hAt hlo ?_
  unfold DstOk at hD
  unfold OffFree at hO
  rcases hD with h | ⟨hd1, -⟩ | ⟨hd1, hd2⟩
  · omega
  · exact .inl (by omega)
  · rcases hO with h | ⟨h3, -⟩ | ⟨b, hb, hb1, hb2⟩
    · omega
    · omega
    · exact .inr (.inl ⟨b, hlv b hb, by simp only [Hole.Mem, Hole.stop]; omega⟩)

/-- **The `Proof` the transcript reads** (`ReadOk`, `OffFree`), from its address rounded down: on the caller's
stack, in a block in use, or below the stack outside the heap and the allocator's static. -/
theorem proof_nW {X : Ctx} {g : LHeap} {lv : List Hole} {M : MachineState} (hAt : AllocAt X.env.alloc M g lv)
    (hlo : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat) (hlv : ∀ b ∈ X.live, b ∈ lv)
    (hae : X.env.alloc = AllocEnv.image) {a : Word} {k : Nat} (hk : 0 < k)
    (hR : ReadOk X.env (X.regs .x2) a k) (hO : OffFree X.env X.live a k)
    {x : Word} (h1 : a.toNat / 8 * 8 ≤ x.toNat) (h2 : x.toNat < a.toNat + k) : ¬ StepW X.env lv (X.regs .x2) x := by
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  refine nW_of hAt hlo ?_
  unfold ReadOk at hR
  unfold OffFree at hO
  rcases hR with h | ⟨-, hr | hr⟩
  · omega
  · rcases hO with h | ⟨h3, h4⟩ | ⟨b, hb, hb1, hb2⟩
    · omega
    · exact .inr (.inr ⟨by omega, by omega, by omega⟩)
    · have h8 := (hAt.1.2.2.1.block b (hlv b hb)).2.1
      exact .inr (.inl ⟨b, hlv b hb, by simp only [Hole.Mem, Hole.stop]; omega⟩)
  · exact .inl (by omega)

/-- **A slice of `E`s in one buffer kept** where the buffer's block agrees. -/
theorem elist_agree {M M' : MachineState} {ptr : Word} {es : List (Word × Word)} {bs : List Hole}
    (hbuf : BufH ptr (GenF.Layouts.E.byteSize * es.length) bs)
    (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) (h : EListAtH M ptr es) :
    EListAtH M' ptr es := by
  obtain ⟨hlt, he⟩ := h
  refine ⟨hlt, fun k hk => ?_⟩
  simp only [GenF.Layouts.E.byteSize] at hlt hbuf ⊢
  rcases hbuf with ⟨h0, -⟩ | ⟨-, bl, rfl, ha, hs⟩
  · omega
  · have := le_alignSize (16 * es.length)
    have hag := hb bl (by simp)
    have hp : (ptr + BitVec.ofNat 64 (16 * k)).toNat = ptr.toNat + 16 * k := toNat_add_ofNat (by omega)
    have e := he k hk
    simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at e ⊢
    exact ⟨(agree_word hag (k := 0) (by omega) (by omega) (by omega)).trans e.1,
      (agree_word hag (k := 8) (by omega) (by omega) (by omega)).trans e.2⟩

/-- **The level's frame, locals and transcript kept** (`Lv` but the heap) by a change inside a step's write set at
the entry's stack top, the blocks in use `lv` covering the function's and the caller's, that leaves `lvSlots`
alone. -/
theorem lvParts_keep {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {t' : Model.TState} {r r' : Reg → Word}
    {M M' : MachineState} {bV bS bR bF bA bG : List Hole} {g : LHeap} {lv : List Hole}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hAt : AllocAt X.env.alloc M g lv) (hsub : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ X.live, b ∈ lv)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al gl root bA bG) (hT : Tr X M t')
    (hk : FrameW (StepW X.env lv (X.regs .x2)) M M') (hsl : ∀ o ∈ lvSlots, M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (h2 : r' .x2 = X.sp) (hc : M'.code = M.code) :
    VFr X cfg sc r' M' bV bS bR bF ∧ LcAt X M' ℓ al gl root bA bG ∧ Tr X M' t' := by
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hsub b (by simp [hb])
  have ag : ∀ b, b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ X.live → Agree M M' (b.addr / 8 * 8) (b.addr + b.size) :=
    fun b hb => blk_agree hAt hlo' hk (hsub b hb)
  have sl : ∀ o, o ∈ lvSlots → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := hsl
  have hd : ∀ o k, o + k ∈ lvSlots → M'.getMem (X.at_ o + BitVec.ofNat 64 k) = M.getMem (X.at_ o + BitVec.ofNat 64 k) :=
    fun o k h => by rw [X.at_add]; exact hsl _ h
  obtain ⟨hTP, hbsl, hOT, hOP, -, h11a, -, hD11, hO11, -⟩ := hP
  obtain ⟨⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, hS, hC⟩, ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩,
    ⟨hvb, hvlt, hvel⟩, ⟨hsv, s1, s2, s3⟩, ⟨hcR, hcF, hcq, c1, c2, c3, c4⟩⟩ := hV
  obtain ⟨l1, hlA, hlG, hlD⟩ := hLc
  obtain ⟨hT1, hq⟩ := hT
  refine ⟨⟨⟨h2, (sl _ (by decide)).trans f1, (sl _ (by decide)).trans f2, (sl _ (by decide)).trans f3,
    (sl _ (by decide)).trans f4, (sl _ (by decide)).trans f5, (sl _ (by decide)).trans f6,
    (sl _ (by decide)).trans f7, (sl _ (by decide)).trans f8, (sl _ (by decide)).trans f9,
    (sl _ (by decide)).trans f10, (sl _ (by decide)).trans f11, (sl _ (by decide)).trans f12,
    (sl _ (by decide)).trans f13, ?_, ?_, hc.trans hC⟩,
    ⟨⟨(sl _ (by decide)).trans a1, (sl _ (by decide)).trans a2, (sl _ (by decide)).trans a3,
      (sl _ (by decide)).trans a4⟩, (sl _ (by decide)).trans a5, (sl _ (by decide)).trans a6⟩, ?_,
    ⟨EVecAtH.agree hsv (hd _ _ (by decide)) (hd _ _ (by decide)) (hd _ _ (by decide))
      (fun b hb => ag b (by simp [hb])), (sl _ (by decide)).trans s1, (sl _ (by decide)).trans s2,
      (sl _ (by decide)).trans s3⟩, ⟨?_, ?_, by rw [sl 0x98 (by decide)]; exact hcq, (sl _ (by decide)).trans c1,
      (sl _ (by decide)).trans c2,
      (sl _ (by decide)).trans c3, (sl _ (by decide)).trans c4⟩⟩,
    ⟨(sl _ (by decide)).trans l1, EVecAtH.agree hlA (hd _ _ (by decide)) (hd _ _ (by decide))
      (hd _ _ (by decide)) (fun b hb => ag b (by simp [hb])), ?_, ?_⟩, ?_⟩
  · refine hFW.trans hk fun a ha => ?_
    unfold StepW MayWriteH at ha
    unfold Ctx.Wr HeapW MayWriteH
    rcases ha with h | h | h | ⟨h1, h2, h3⟩
    · exact .inl h
    · exact h.elim
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 ⟨b, hlv b hb, List.not_mem_nil, hm⟩⟩))
  · refine X.env.static_frameW hS hk fun a ha => ?_
    unfold StepW MayWriteH at ha
    rcases ha with h | h | h | ⟨h1, h2, -⟩
    · omega
    · exact h.elim
    · omega
    · omega
  · unfold ValsAt
    rw [sl 0x108 (by decide)]
    refine ⟨hvb, hvlt, elist_agree (by simpa [Ctx.n] using hvb) (fun b hb => ag b (by simp [hb])) hvel⟩
  · refine SlotsVecH.agree hcR (by decide) (sl _ (by decide)) (sl _ (by decide)) (fun o h => by cases h)
      (fun b hb => ag b (by simp [hb])) fun p x h1 h2 he => ⟨he.1, ?_⟩
    exact (h2 p (by omega) (by omega)).trans he.2
  · refine SlotsVecH.agree hcF (by decide) (sl _ (by decide)) (sl _ (by decide))
      (fun o h => by cases h; exact sl _ (by decide)) (fun b hb => ag b (by simp [hb])) fun p x h1 h2 he => ⟨he.1, ?_⟩
    exact (h2 p (by omega) (by omega)).trans he.2
  · exact VecAtH.agree hlG (by decide) (hd _ _ (by decide)) (hd _ _ (by decide)) (hd _ _ (by decide))
      (fun b hb => ag b (by simp [hb])) fun p x eb h1 h2 h3 he => GluedClaimAtH.agree h1 h2 h3 he
  · -- the root, on the caller's stack or in a block in use
    refine ⟨hlD.1, BytesAt.keep hlD.2 fun k hk' => getByte_congr (hk _ (region_nW hAt hlo' hlv (k := 32)
      (by decide) h11a hD11 hO11 ?_ ?_))⟩ <;>
    · have hk32 : k < 32 := by simpa [hlD.1] using hk'
      have hn := hlD.2.1
      rw [hlD.1] at hn
      simp only [Layouts.Digest.byteSize] at hn
      rw [toNat_alignToDword, toNat_add_ofNat (by omega)]
      omega
  · -- the transcript, its `Proof` and the proof's blocks
    have hTa := hT1.aligned
    have hTn := hT1.nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at hTn
    have hTnW : ∀ x : Word, (X.regs .x10).toNat ≤ x.toNat →
        x.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize → ¬ StepW X.env lv (X.regs .x2) x :=
      fun x h1 h2 => region_nW hAt hlo' hlv (by decide) hTa hTP.2.1 hOT h1 h2
    have hpq : proofAddr M' (X.regs .x10) = proofAddr M (X.regs .x10) := by
      unfold proofAddr
      refine hk _ (hTnW _ ?_ ?_) <;> rw [toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)] <;>
        simp only [GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.byteSize] <;> omega
    refine ⟨TranscriptAtH.keep hT1 hk hTnW (fun x h1 h2 => ?_) (fun b hb x h1 h2 => ?_), hpq.trans hq⟩
    · rw [hq] at h1 h2
      exact proof_nW hAt hlo' hlv hae (by decide) hTP.2.2.1 hOP h1 h2
    · have hbl := hlv b (hbsl b hb)
      have h8 := (hAt.1.2.2.1.block b hbl).2.1
      exact nW_of hAt hlo' (.inr (.inl ⟨b, hbl, by simp only [Hole.Mem, Hole.stop]; omega⟩))

/-- **An allocation that returned adds its block to the function's own**, the top's bound raised by its size. -/
theorem hp_alloc {X : Ctx} {M' : MachineState} {own lv : List Hole} {δ s q : Nat} {g g' : LHeap}
    (hperm : lv.Perm (own ++ X.live)) (hfr : ∀ b ∈ own, b ∉ X.live)
    (hN : AllocNew X.env g lv (X.τ + δ) s 8 q g' M') : Hp X M' (own ++ [⟨q, alignSize s⟩]) (δ + alignSize s) := by
  refine ⟨g', _, hN.mem, ?_, fun b hb => ?_, by have := hN.top; omega⟩
  · exact (hperm.cons _).trans (by simpa using List.perm_middle.symm)
  · rcases List.mem_append.1 hb with hb | hb
    · exact hfr b hb
    · rw [List.mem_singleton.1 hb]
      exact fun hl => hN.fresh (hperm.symm.subset (List.mem_append_right _ hl))

end Rv64mc.ProofF.Whir.StackedOpening
