/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.Lemmas

  **What `verify_stacked_opening`'s level cuts keep** (`Cuts.lean`'s `Lv`), for every part from C2 on. A change of
  memory inside a step's write set at the entry's stack top (`StepW` of the blocks in use: the stack below the entry's
  `sp`, which holds the whole frame, the allocator's static, the heap outside the blocks in use) that leaves `Lv`'s
  frame slots (`lvSlots`) alone keeps the frame, the arguments, `values`, `scales`, the config, the level's locals and
  the transcript (`lvParts_keep`): the caller's transcript, its `Proof` and the root lie on the caller's stack or in
  blocks in use (`VsoPre`), every buffer in a block in use. An allocation that returned adds its block to the
  function's own (`hp_alloc`). A transcript method's call also writes the caller's transcript, which lies off the
function's blocks, the static data and the root (`lvParts_keepT`).

  ## Main definitions

  * `lvSlots`

  ## Main results

  * `Ctx.at_add`, `Ctx.at_toNat`, `nW_of`, `BodyAtH.agree`, `SlotsVecH.agree`, `GluedClaimAtH.agree`
  * `lvParts_keep`, `hp_alloc`
  * `mAt_of`: the `M` exit from the level's frame, locals and heap with `rounds` the function's last block
  * `nW_ofG`, `region_nWG`: `nW_of`, `region_nW` from the allocator's ghost alone
  * `GluedFits.mono`, `lvParts_keepT`, `own_agreeT`, `RdAt.agree`: what a transcript method's call keeps
  * `trPre_of`, `tslot_of`: a transcript method's arguments from the frame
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
  obtain ⟨l1, hlA, hlAc, hlG, hlGc, hlD⟩ := hLc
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
      (hd _ _ (by decide)) (fun b hb => ag b (by simp [hb])), (hd _ _ (by decide)).trans hlAc, ?_,
      (hd _ _ (by decide)).trans hlGc, ?_⟩, ?_⟩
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

/-! ## The M exit, a transcript method's frame, `GluedFits` -/

section Exits

open _root_.Rv64mc.ProofF.StackedOpening (Mid blkS blkA blkB blkG blocks elems elemBlocks vecBlocks HeapSt St)

/-- **A buffer of `n` bytes for `cap` elements is `vecBlocks`' block list**, the size word `bytes`. -/
theorem vecBlocks_of {cap n : Nat} {ptr bytes : Word} {bs : List Hole} (hcl : cap < 2 ^ 64)
    (hb : bytes.toNat = n) (h0 : cap = 0 ↔ n = 0) (hbuf : BufH ptr n bs) :
    vecBlocks (BitVec.ofNat 64 cap) ptr bytes = bs := by
  unfold vecBlocks
  by_cases hc : cap = 0
  · subst hc
    rcases hbuf with ⟨-, rfl⟩ | ⟨h, -⟩
    · rfl
    · omega
  · have hne : BitVec.ofNat 64 cap ≠ 0#64 := fun e => hc (by
      have := congrArg BitVec.toNat e; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl] at this)
    simp only [hne, ↓reduceIte]
    rcases hbuf with ⟨h, -⟩ | ⟨-, b, rfl, ha, hs⟩
    · omega
    · rw [hb, ← ha, ← hs]

/-- **A buffer of `cap` elements of `2^sh` bytes is `vecBlocks`' block list.** -/
theorem vecBlocks_buf {cap sh : Nat} {ptr : Word} {bs : List Hole} (hc : 2 ^ sh * cap < 2 ^ 64)
    (hbuf : BufH ptr (2 ^ sh * cap) bs) :
    vecBlocks (BitVec.ofNat 64 cap) ptr (BitVec.ofNat 64 cap <<< sh) = bs := by
  have hp : 0 < 2 ^ sh := Nat.two_pow_pos sh
  have hcl : cap < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_left cap hp) hc
  refine vecBlocks_of hcl ?_ ⟨fun h => by simp [h], fun h => by simpa [hp.ne'] using h⟩ hbuf
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; exact hc), Nat.mul_comm]

/-- **A `Vec` of plain `2^sh`-byte elements is `vecBlocks`' block list** of its header's words. -/
theorem pvec_blocks {α : Type} {sh : Nat} {El : MachineState → Word → α → Prop} {M : MachineState} {a : Word}
    {xs : List α} {bs : List Hole} (h : PVecAtH (2 ^ sh) El M a xs bs) :
    vecBlocks (M.getMem a) (M.getMem (a + 8#64)) (M.getMem a <<< sh) = bs := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, -, -, hlt, hpl, hbuf, hl, hel, rfl⟩ := h
  have hf : ebs.flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    intro l hl'
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
    exact (hel k (by omega) hk).2
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, BitVec.add_zero] at hc hp
  rw [hf, List.append_nil, hc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hp]
  exact vecBlocks_buf (by omega) hbuf


/-- The header's cap word of a `Vec` of plain elements is not `2^64 - 1` (its buffer fits below `2^64`). -/
theorem pvec_cap_ne {α : Type} {sz : Nat} {El : MachineState → Word → α → Prop} {M : MachineState} {a : Word}
    {xs : List α} {bs : List Hole} (h : PVecAtH sz El M a xs bs) (hsz : 2 ≤ sz) :
    M.getMem a ≠ 0xffffffffffffffff#64 := by
  obtain ⟨cap, ptr, -, -, hc, -, -, -, hlt, hpl, -⟩ := h
  simp only [GenF.Layouts.Vec.cap, BitVec.add_zero] at hc
  rw [hc]; intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  have : 2 * cap ≤ sz * cap := Nat.mul_le_mul_right _ hsz
  simp at *; omega

/-- **A glued claim's blocks are `elemBlocks`'** (the drop's order: `Ood`'s vector; `Queries`' two). -/
theorem elemBlocks_of {M : MachineState} {c : Word} {g : Model.GluedClaimRust} {eb : List Hole}
    (h : GluedClaimAtH M c g eb) : elemBlocks M c = eb := by
  obtain ⟨hw, -⟩ := h
  simp only [GenF.Layouts.GluedClaim.weight, BitVec.add_zero] at hw
  unfold elemBlocks
  cases hg : g.weight with
  | ood pt =>
    rw [hg] at hw
    obtain ⟨ht, hv⟩ := hw
    simp only [GenF.Layouts.GluedWeight.tagOffset, GenF.Layouts.GluedWeight.Ood.tag, BitVec.add_zero] at ht
    simp only [ht, ↓reduceIte]
    have := pvec_blocks (sh := 4) hv
    simp only [GenF.Layouts.GluedWeight.Ood.f0, add_add_ofNat] at this
    exact this
  | queries ml qs qw =>
    rw [hg] at hw
    obtain ⟨-, bq, bw, rfl, hq, hv, -⟩ := hw
    simp only [GenF.Layouts.GluedWeight.Queries.queries, GenF.Layouts.GluedWeight.Queries.query_weights,
      BitVec.add_zero] at hq hv
    unfold U64VecAtH at hq
    simp only [pvec_cap_ne hq (by decide), ↓reduceIte]
    have e1 := pvec_blocks (sh := 3) hq
    have e2 := pvec_blocks (sh := 4) hv
    simp only [add_add_ofNat] at e2
    rw [e1, e2]

/-- **The blocks of a `Vec<GluedClaim>`'s elements**, in the drop's order. -/
theorem elems_of {M : MachineState} :
    ∀ (c : Word) (gl : List Model.GluedClaimRust) (L : List (List Hole)), L.length = gl.length →
      (∀ k (h : k < gl.length) (h' : k < L.length), GluedClaimAtH M (c + BitVec.ofNat 64 (80 * k)) gl[k] L[k]) →
      elems M c gl.length = L.flatten
  | _, [], [], _, _ => rfl
  | c, g :: gl, e :: L, hl, h => by
    simp only [List.length_cons, elems, List.flatten_cons]
    have h0 := h 0 (by simp) (by simp)
    simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at h0
    rw [elemBlocks_of h0, elems_of (c + 80#64) gl L (by simpa using hl) fun k hk hk' => by
      have := h (k + 1) (by simp; omega) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rwa [show (80#64 : Word) = BitVec.ofNat 64 80 from rfl, add_add_ofNat, show 80 + 80 * k = 80 * (k + 1) by ring]]


theorem allocAt_perm {ae : AllocEnv} {m : MachineState} {h : LHeap} {live live' : List Hole}
    (hA : AllocAt ae m h live) (hp : live.Perm live') : AllocAt ae m h live' := by
  obtain ⟨⟨hb, ht, hc, hu⟩, rest⟩ := hA
  exact ⟨⟨hb, ht, hc.perm hp, by rw [hu]; exact (hp.map Hole.size).sum_eq⟩, rest⟩

theorem diff_append_self {α : Type} [BEq α] [LawfulBEq α] : ∀ (l r : List α), (l ++ r).diff l = r
  | [], r => by simp
  | a :: l, r => by
    rw [List.cons_append, List.diff_cons, List.erase_cons_head]
    exact diff_append_self l r

/-- **`Vec<GluedClaim>`'s blocks in the drop's order**: the elements', then the buffer. -/
theorem glued_blocks {X : Ctx} {M : MachineState} {gl : List Model.GluedClaimRust} {bG : List Hole}
    (h : VecAtH GenF.Layouts.GluedClaim.byteSize GluedClaimAtH M (X.at_ 0x278) gl bG) :
    (elems M (M.getMem (X.at_ 0x280)) (M.getMem (X.at_ 0x288)).toNat ++ blkB M X.sp (M.getMem (X.at_ 0x280))).Perm
      bG ∧ GlOk X M := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, hl, hle, hlt, hpl, hbuf, heb, hel, rfl⟩ := h
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, Ctx.at_add, BitVec.add_zero,
    GenF.Layouts.GluedClaim.byteSize] at hc hp hl hpl hbuf hel
  have h288 : (M.getMem (X.at_ 0x288)).toNat = gl.length := by
    rw [hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hB : blkB M X.sp ptr = buf := by
    unfold blkB
    rw [show X.sp + 0x278#64 = X.at_ 0x278 from rfl, hc]
    refine vecBlocks_of hlt ?_ (by omega) hbuf
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  refine ⟨?_, ?_⟩
  · rw [h288, hp, elems_of ptr gl ebs heb (fun k hk hk' => hel k hk hk'), hB]
    exact List.perm_append_comm
  · unfold GlOk
    rw [h288, hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact ⟨hle, by omega⟩


/-- **A `Vec` with its header in frame slots `c`, `q` is `blkS`' block list.** -/
theorem slots_blocks {α : Type} {sh : Nat} {El : MachineState → Word → α → Prop} {X : Ctx} {M : MachineState}
    {c q : Nat} {l : Option Nat} {xs : List α} {bs : List Hole} (h : SlotsVecH (2 ^ sh) El X M c q l xs bs) :
    blkS M X.sp c q sh = bs := by
  obtain ⟨cap, hc, -, -, -, hpl, hbuf, -⟩ := h
  unfold blkS
  rw [show X.sp + BitVec.ofNat 64 c = X.at_ c from rfl, show X.sp + BitVec.ofNat 64 q = X.at_ q from rfl, hc]
  exact vecBlocks_buf (by omega) hbuf

/-- **A `Vec` of plain `2^sh`-byte elements with its header at slot `c` is `blkS`' block list.** -/
theorem pvecSl_blocks {α : Type} {sh : Nat} {El : MachineState → Word → α → Prop} {X : Ctx} {M : MachineState}
    {c : Nat} {xs : List α} {bs : List Hole} (h : PVecAtH (2 ^ sh) El M (X.at_ c) xs bs) :
    blkS M X.sp c (c + 8) sh = bs := by
  have := pvec_blocks h
  rwa [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, Ctx.at_add] at this

/-- **`M` from a level's cut** with the rounds' block its only extra (`Lv` with `RdAt`): the drops' blocks are the
function's own blocks (`blocks`, in the drop's order), the result word `Res`. -/
theorem mAt_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {bV bS bR bF bA bG bRd lv : List Hole} {g : LHeap}
    {r : Reg → Word} {M : MachineState} {f : Nat} {rs : List LeanVM.Protocol.Verifier.FoldRound}
    (h15 : X.regs .x15 = BitVec.ofNat 64 X.n) (hV : VFr X cfg sc r M bV bS bR bF)
    (hLc : LcAt X M ℓ al gl root bA bG) (hAt : AllocAt X.env.alloc M g lv)
    (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ bRd ++ X.live))
    (hRd : RdAt X M f rs bRd) (h21 : r .x21 = M.getMem (X.at_ 0x298))
    (h23 : r .x23 = BitVec.ofNat 64 X.env.alloc.heap) (hR : Res X (r .x22) M) : MAt X r M := by
  obtain ⟨hF, ⟨⟨-, -, a110, af0⟩, -⟩, ⟨hvb, hvlt, -⟩, ⟨hsv, -⟩, ⟨hcR, hcF, -⟩⟩ := hV
  obtain ⟨-, hlA, -, hlG, -⟩ := hLc
  obtain ⟨hG, hGl⟩ := glued_blocks hlG
  have eA : blkA M X.sp (r .x21) = bRd := by
    rw [h21]
    have := pvec_blocks (sh := 5) hRd.1
    rwa [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, Ctx.at_add] at this
  have eAl : blkS M X.sp 0x260 0x268 4 = bA := pvecSl_blocks (sh := 4) hlA
  have eS : blkS M X.sp 0x1f0 0x1f8 4 = bS := pvecSl_blocks (sh := 4) hsv
  have eR : blkS M X.sp 0xa0 0xd8 3 = bR := slots_blocks (sh := 3) hcR
  have eF : blkS M X.sp 0xd0 0xb8 3 = bF := slots_blocks (sh := 3) hcF
  have eV : blkG M X.sp = bV := by
    unfold blkG
    rw [show X.sp + 0x110#64 = X.at_ 0x110 from rfl, show X.sp + 0x108#64 = X.at_ 0x108 from rfl,
      show X.sp + 0xf0#64 = X.at_ 0xf0 from rfl, a110, h15, af0]
    simp only [GenF.Layouts.E.byteSize] at hvb hvlt af0 ⊢
    refine vecBlocks_of (by omega) ?_ (by omega) hvb
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  set rem := blocks M X.sp (r .x21) (M.getMem (X.at_ 0x280)) with hrem
  have hp : rem.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ bRd) := by
    rw [hrem]
    unfold blocks
    rw [show X.sp + 0x288#64 = X.at_ 0x288 from rfl, eA, eAl, eR, eF, eS, eV]
    have h1 := (hG.append_right (bA ++ (bR ++ (bF ++ (bS ++ (bV ++ [])))))).append_left bRd
    rw [List.append_assoc] at h1
    refine h1.trans (List.perm_iff_count.2 fun a => ?_)
    simp only [List.count_append, List.append_nil]
    omega
  have hlv : lv.Perm (rem ++ X.live) := hperm.trans (hp.symm.append_right _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hSt, -⟩ := id hF
  exact ⟨r .x8, r .x9, ⟨hF, ⟨⟨hF.1, h23, FrameW.refl _ _, hSt, rfl⟩, rfl, rfl, rfl,
    ⟨rem ++ X.live, ⟨g, allocAt_perm hAt hlv⟩, (hlv.nodup_iff.1 (canon_nodup hAt.1.2.2.1)).of_append_left,
      fun b hb => List.mem_append_left _ hb,
      diff_append_self _ _⟩⟩, hR⟩, hGl⟩

end Exits

/-- **`GluedFits` survives more alphas.** -/
theorem GluedFits.mono {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al al' : List E}
    {g : Model.GluedClaimRust} (h : GluedFits X cfg ℓ al g) (hl : al.length ≤ al'.length) :
    GluedFits X cfg ℓ al' g :=
  ⟨le_trans h.1 hl, h.2⟩

/-- `nW_of` from the allocator's ghost alone. -/
theorem nW_ofG {X : Ctx} {g : LHeap} {lv : List Hole} (hg : GhostOk X.env.alloc g lv)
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
  · have hk := hg.2.2.1.block b hb
    have e1 := hg.1
    have e2 := hg.2.1
    simp only [Hole.Mem, Hole.stop] at hk hm
    rcases hw with h | h | h | ⟨-, -, h⟩
    · omega
    · exact h
    · omega
    · exact h ⟨b, hb, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
  · rcases hw with h | h | h | ⟨h, h', -⟩ <;> omega

/-- `region_nW` from the allocator's ghost alone. -/
theorem region_nWG {X : Ctx} {g : LHeap} {lv : List Hole} (hg : GhostOk X.env.alloc g lv)
    (hlo : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat) (hlv : ∀ b ∈ X.live, b ∈ lv) {a : Word} {k : Nat}
    (hk : 0 < k) (ha : a.toNat % 8 = 0) (hD : DstOk X.env (X.regs .x2) a k) (hO : OffFree X.env X.live a k)
    {x : Word} (h1 : a.toNat ≤ x.toNat) (h2 : x.toNat < a.toNat + k) : ¬ StepW X.env lv (X.regs .x2) x := by
  refine nW_ofG hg hlo ?_
  unfold DstOk at hD
  unfold OffFree at hO
  rcases hD with h | ⟨hd1, -⟩ | ⟨hd1, hd2⟩
  · omega
  · exact .inl (by omega)
  · rcases hO with h | ⟨h3, -⟩ | ⟨b, hb, hb1, hb2⟩
    · omega
    · omega
    · exact .inr (.inl ⟨b, hlv b hb, by simp only [Hole.Mem, Hole.stop]; omega⟩)

/-- **A region off the free heap misses a block of the function's own**: it lies outside the heap or in one of the
caller's blocks, which a block in use not the caller's does not meet. -/
theorem off_not_own {X : Ctx} {g : LHeap} {lv : List Hole} (hg : GhostOk X.env.alloc g lv)
    (hlv : ∀ b ∈ X.live, b ∈ lv) {a : Word} {k : Nat} (hO : OffFree X.env X.live a k) {b : Hole} (hb : b ∈ lv)
    (hbn : b ∉ X.live) {x : Nat} (h1 : a.toNat ≤ x) (h2 : x < a.toNat + k) (h3 : b.addr ≤ x)
    (h4 : x < b.addr + b.size) : False := by
  have hm := hg.2.2.1.mem (List.mem_append_right _ hb)
  have e1 := hg.1
  have e2 := hg.2.1
  simp only [Hole.stop] at hm
  rcases hO with h | ⟨h, -⟩ | ⟨b', hb', h5, h6⟩
  · omega
  · omega
  · have := hg.2.2.1.eq_of_mem (List.mem_append_right _ hb) (List.mem_append_right _ (hlv b' hb')) (x := x)
      (by simp only [Hole.Mem, Hole.stop]; omega) (by simp only [Hole.Mem, Hole.stop]; omega)
    exact hbn (this ▸ hb')

/-- **The level's frame and locals kept** (`lvParts_keep` but the transcript) by a change inside a step's write set
at the entry's stack top or the caller's transcript (a transcript method's call): the transcript lies off the function's
blocks, the static data and the root. -/
theorem lvParts_keepT {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {r r' : Reg → Word}
    {M M' : MachineState} {bV bS bR bF bA bG : List Hole} {g : LHeap} {lv : List Hole}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hg : GhostOk X.env.alloc g lv) (hsub : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ X.live, b ∈ lv)
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG, b ∉ X.live)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al gl root bA bG)
    (hk : FrameW (fun a => StepW X.env lv (X.regs .x2) a ∨ ((X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M M')
    (hsl : ∀ o ∈ lvSlots, M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (h2 : r' .x2 = X.sp) (hc : M'.code = M.code) :
    VFr X cfg sc r' M' bV bS bR bF ∧ LcAt X M' ℓ al gl root bA bG := by
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hsub b (by simp [hb])
  obtain ⟨hTP, hbsl, hOT, hOP, -, h11a, -, hD11, hO11, hAp, -⟩ := hP
  have ag : ∀ b, b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG → Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := by
    intro b hb x h1 h2
    have hbl := hsub b (List.mem_append_left _ hb)
    have h8 := (hg.2.2.1.block b hbl).2.1
    refine hk x ?_
    rintro (hw | ⟨t1, t2⟩)
    · exact nW_ofG hg hlo' (.inr (.inl ⟨b, hbl, by simp only [Hole.Mem, Hole.stop]; omega⟩)) hw
    · exact off_not_own hg hlv hOT hbl (hfr b hb) t1 t2 (by omega) h2
  have sl : ∀ o, o ∈ lvSlots → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := hsl
  have hd : ∀ o k, o + k ∈ lvSlots →
      M'.getMem (X.at_ o + BitVec.ofNat 64 k) = M.getMem (X.at_ o + BitVec.ofNat 64 k) :=
    fun o k h => by rw [X.at_add]; exact hsl _ h
  obtain ⟨⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, hS, hC⟩,
    ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩,
    ⟨hvb, hvlt, hvel⟩, ⟨hsv, s1, s2, s3⟩, ⟨hcR, hcF, hcq, c1, c2, c3, c4⟩⟩ := hV
  obtain ⟨l1, hlA, hlAc, hlG, hlGc, hlD⟩ := hLc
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
      (hd _ _ (by decide)) (fun b hb => ag b (by simp [hb])), (hd _ _ (by decide)).trans hlAc, ?_,
      (hd _ _ (by decide)).trans hlGc, ?_⟩⟩
  · refine hFW.trans hk fun a ha => ?_
    unfold Ctx.Wr HeapW MayWriteH
    rcases ha with ha | ha
    · unfold StepW MayWriteH at ha
      rcases ha with h | h | h | ⟨h1, h2, h3⟩
      · exact .inl h
      · exact h.elim
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 ⟨b, hlv b hb, List.not_mem_nil, hm⟩⟩))
    · exact .inr (.inl (.inl ha))
  · refine X.env.static_frameW hS hk fun a ha => ?_
    rcases ha with ha | ⟨t1, t2⟩
    · unfold StepW MayWriteH at ha
      rcases ha with h | h | h | ⟨h1, h2, -⟩
      · omega
      · exact h.elim
      · omega
      · omega
    · have hD := hTP.2.1
      unfold DstOk at hD
      simp only [GenF.Layouts.Transcript.byteSize] at hD t2
      rcases hD with h | h | h <;> omega
  · unfold ValsAt
    rw [sl 0x108 (by decide)]
    refine ⟨hvb, hvlt, elist_agree (by simpa [Ctx.n] using hvb) (fun b hb => ag b (by simp [hb])) hvel⟩
  · refine SlotsVecH.agree hcR (by decide) (sl _ (by decide)) (sl _ (by decide)) (fun o h => by cases h)
      (fun b hb => ag b (by simp [hb])) fun p x h1 h2 he => ⟨he.1, ?_⟩
    exact (h2 p (by omega) (by omega)).trans he.2
  · refine SlotsVecH.agree hcF (by decide) (sl _ (by decide)) (sl _ (by decide))
      (fun o h => by cases h; exact sl _ (by decide)) (fun b hb => ag b (by simp [hb]))
      fun p x h1 h2 he => ⟨he.1, ?_⟩
    exact (h2 p (by omega) (by omega)).trans he.2
  · exact VecAtH.agree hlG (by decide) (hd _ _ (by decide)) (hd _ _ (by decide)) (hd _ _ (by decide))
      (fun b hb => ag b (by simp [hb])) fun p x eb h1 h2 h3 he => GluedClaimAtH.agree h1 h2 h3 he
  · -- the root, on the caller's stack or in a block in use, apart from the transcript
    refine ⟨hlD.1, BytesAt.keep hlD.2 fun k hk' => getByte_congr (hk _ ?_)⟩
    have hk32 : k < 32 := by simpa [hlD.1] using hk'
    have hn := hlD.2.1
    rw [hlD.1] at hn
    simp only [Layouts.Digest.byteSize] at hn
    have e : (alignToDword (X.regs .x11 + BitVec.ofNat 64 k)).toNat = ((X.regs .x11).toNat + k) / 8 * 8 := by
      rw [toNat_alignToDword, toNat_add_ofNat (by omega)]; omega
    rintro (hw | ⟨t1, t2⟩)
    · refine region_nWG hg hlo' hlv (k := 32) (by decide) h11a hD11 hO11 ?_ ?_ hw <;> rw [e] <;> omega
    · unfold Apart at hAp
      simp only [GenF.Layouts.Digest.byteSize, GenF.Layouts.Transcript.byteSize] at hAp t2
      rw [e] at t1 t2
      omega


/-! ## A transcript method's call from the frame -/

/-- **The caller's transcript as a callee at `X.sp` takes it**, at `t` (`Tr`). -/
theorem trPre_of {X : Ctx} {M : MachineState} {t : Model.TState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hT : Tr X M t)
    (hsp : X.sp.toNat ≤ (X.regs .x2).toNat) : TranscPre X.env X.sp (X.regs .x10) t X.bs M := by
  have h := hP.1.callee hsp
  exact ⟨hT.1, h.2.1, by rw [hT.2]; exact h.2.2.1, h.2.2.2⟩

/-- **A transcript method's slot in the frame**: the caller's transcript at `t`, the slot `n` bytes at `o`. -/
theorem tslot_of {X : Ctx} {M : MachineState} {t : Model.TState} {lv : List Hole}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hT : Tr X M t)
    (hlv : ∀ b ∈ X.live, b ∈ lv) (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) (hal : (X.regs .x2).toNat % 16 = 0) {o n : Nat} (ho : o + n ≤ 0x380)
    (h8 : o % 8 = 0) (hn : 0 < n) : TranscSlotPre X.env lv X.bs X.sp (X.regs .x10) (X.at_ o) n t M := by
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hSL := X.env.staticLo.isLt
  obtain ⟨hTP, hbsl, hOT, hOP, -⟩ := id hP
  have hD := hTP.2.1
  have hR := hTP.2.2.1
  unfold DstOk at hD
  unfold ReadOk at hR
  simp only [GenF.Layouts.Transcript.byteSize] at hD
  simp only [GenF.Layouts.Proof.byteSize] at hR
  refine ⟨fun b hb => hlv b (hbsl b hb), trPre_of hP hT (by omega), hOT.mono hlv, by rw [hT.2]; exact hOP.mono hlv,
    .inr (.inl ⟨by omega, by omega⟩), by omega, .inr (.inl ⟨.inr (by omega), .inr (by omega)⟩), ?_, ?_,
    fun b hb => ?_⟩
  · unfold Apart
    simp only [GenF.Layouts.Transcript.byteSize]
    rcases hD with h | h | h <;> omega
  · unfold Apart
    rw [hT.2]
    simp only [GenF.Layouts.Proof.byteSize]
    rcases hR with h | ⟨-, h | h⟩ <;> omega
  · have := hT.1.proof.heap b hb
    unfold InHeapB at this
    unfold Apart
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

/-- **A block of the function's own agrees** under a step's write set or the caller's transcript. -/
theorem own_agreeT {X : Ctx} {g : LHeap} {lv : List Hole} {M M' : MachineState} (hg : GhostOk X.env.alloc g lv)
    (hlo : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat) (hlv : ∀ b ∈ X.live, b ∈ lv)
    (hOT : OffFree X.env X.live (X.regs .x10) GenF.Layouts.Transcript.byteSize)
    (hk : FrameW (fun a => StepW X.env lv (X.regs .x2) a ∨ ((X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M M') {b : Hole} (hb : b ∈ lv)
    (hbn : b ∉ X.live) : Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := by
  intro x h1 h2
  have h8 := (hg.2.2.1.block b hb).2.1
  refine hk x ?_
  rintro (hw | ⟨t1, t2⟩)
  · exact nW_ofG hg hlo (.inr (.inl ⟨b, hb, by simp only [Hole.Mem, Hole.stop]; omega⟩)) hw
  · exact off_not_own hg hlv hOT hb hbn t1 t2 (by omega) h2

/-- **`rounds` kept** where its header's slots and its block agree. -/
theorem RdAt.agree {X : Ctx} {M M' : MachineState} {f : Nat} {rs : List LeanVM.Protocol.Verifier.FoldRound}
    {bRd : List Hole}
    (h : RdAt X M f rs bRd) (h0 : M'.getMem (X.at_ 0x290) = M.getMem (X.at_ 0x290))
    (h1 : M'.getMem (X.at_ 0x298) = M.getMem (X.at_ 0x298)) (h2 : M'.getMem (X.at_ 0x2a0) = M.getMem (X.at_ 0x2a0))
    (hb : ∀ b ∈ bRd, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) : RdAt X M' f rs bRd := by
  refine ⟨PVecAtH.agree h.1 (by decide) (by simp only [GenF.Layouts.Vec.cap, X.at_add]; exact h0)
    (by simp only [GenF.Layouts.Vec.ptr, X.at_add]; exact h1) (by simp only [GenF.Layouts.Vec.len, X.at_add]; exact h2)
    hb fun p x hp ha he => ?_, h0.trans h.2⟩
  simp only [FoldRoundAtH, EAtH, GenF.Layouts.FoldRound.alpha, GenF.Layouts.FoldRound.beta, GenF.Layouts.E.c0,
    GenF.Layouts.E.c1, GenF.Layouts.FoldRound.byteSize, add_add_ofNat] at he hp ha ⊢
  have w : ∀ k, k + 8 ≤ 32 → M'.getMem (p + BitVec.ofNat 64 k) = M.getMem (p + BitVec.ofNat 64 k) := fun k hk =>
    agree_word ha (by omega) (by omega) (by omega)
  exact ⟨⟨(w _ (by decide)).trans he.1.1, (w _ (by decide)).trans he.1.2⟩,
    ⟨(w _ (by decide)).trans he.2.1, (w _ (by decide)).trans he.2.2⟩⟩

end Rv64mc.ProofF.Whir.StackedOpening
