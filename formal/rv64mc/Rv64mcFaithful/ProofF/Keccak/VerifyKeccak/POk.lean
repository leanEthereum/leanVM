/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.POk

  **Part K of `verify_keccak`, the `Ok` return** (labels 1096 to 1128, then `POkFree`'s frees): the bounds test
  (its panic arm infeasible on the layers' claim), the inputs' point `[low, claim.point[..pack_bits], slot].concat()`
  built into the result's slot (`concat`, label 1112), the slices and the outputs stored after it.

  The stop without room (`concat`'s, label 1112) is the named lemma `noRoom1112`.

  ## Main definitions

  * `W1101`, `st1101`: the slice table's stores; `W1113`, `st1113`: the result's slot's stores
  * `WK`: the head's write set

  ## Main results

  * `ok_proof`: `OkGoal`
  * `b1096`: labels 1096 to 1128, from `C1096` to `D1128`
  * `post1112`: `D1128` from `concat`'s frame and post
  * `tr_keepK`, `claimK`, `evecK`: the transcript, a claim and a `Vec<E>` in the frame kept by the head
  * `noRoom1112`: the stop's missing room
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.POkFree

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

/-! ## Labels 1096 to 1128: the inputs' point and the `Ok` written -/

/-- The slice table's words, `0x5c0` to `0x5f0`. -/
def W1101 (X : Ctx) (a : Word) : Prop := X.sp.toNat + 0x5c0 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x5f0

/-- **The memory after labels 1101 to 1107**: the table of `low`, `claim.point[..pack_bits]` and the inputs' slot
at `0x5c0`. -/
abbrev st1101 (X : Ctx) (M : MachineState) (a b : Word) : MachineState :=
  (((((M.setMem (X.sp + 1472#64) (M.getMem (X.sp + 128#64))).setMem (X.sp + 1480#64) a).setMem
    (X.sp + 1488#64) (M.getMem (X.sp + 328#64))).setMem (X.sp + 1496#64) (M.getMem (X.sp + 72#64))).setMem
    (X.sp + 1504#64) (M.getMem (X.sp + 136#64))).setMem (X.sp + 1512#64) b

theorem fw1101 {X : Ctx} (G : Geo X) (M : MachineState) (a b : Word) : FrameW (W1101 X) M (st1101 X M a b) := by
  have w : ∀ o, 0x5c0 ≤ o → o < 0x5f0 → W1101 X (X.sp + BitVec.ofNat 64 o) := fun o h1 h2 => by
    have := G.fr (o := o) (by omega); exact ⟨by omega, by omega⟩
  exact ((((((FrameW.refl _ M).setMem (w 1472 (by norm_num) (by norm_num))).setMem
    (w 1480 (by norm_num) (by norm_num))).setMem (w 1488 (by norm_num) (by norm_num))).setMem
    (w 1496 (by norm_num) (by norm_num))).setMem (w 1504 (by norm_num) (by norm_num))).setMem
    (w 1512 (by norm_num) (by norm_num))

theorem st1101_rd {X : Ctx} (G : Geo X) (M : MachineState) (a b : Word) :
    (st1101 X M a b).getMem (X.sp + 1472#64) = M.getMem (X.sp + 128#64) ∧
    (st1101 X M a b).getMem (X.sp + 1480#64) = a ∧
    (st1101 X M a b).getMem (X.sp + 1488#64) = M.getMem (X.sp + 328#64) ∧
    (st1101 X M a b).getMem (X.sp + 1496#64) = M.getMem (X.sp + 72#64) ∧
    (st1101 X M a b).getMem (X.sp + 1504#64) = M.getMem (X.sp + 136#64) ∧
    (st1101 X M a b).getMem (X.sp + 1512#64) = b := by
  have nf : ∀ o o', o < 0xa50 → o' < 0xa50 → o ≠ o' →
      X.sp + BitVec.ofNat 64 o ≠ X.sp + BitVec.ofNat 64 o' :=
    fun o o' h1 h2 h3 => ne_toNat (by rw [G.fr h1, G.fr h2]; omega)
  simp only [st1101]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals repeat (first
    | rw [MachineState.getMem_setMem_eq]
    | rw [MachineState.getMem_setMem_ne (nf _ _ (by norm_num) (by norm_num) (by norm_num))])

/-- **The head's write set**: the table, a step's, the result's slot. -/
def WK (X : Ctx) (lv : List Hole) (a : Word) : Prop :=
  W1101 X a ∨ StepW X.env lv X.sp a ∨ (X.res.toNat ≤ a.toNat ∧ a.toNat < X.res.toNat + 88)

theorem wk_dw {X : Ctx} (DG : Drops.Geo X) {lv : List Hole} {a : Word} (h : WK X lv a) :
    Drops.DW X lv a ∨ W1101 X a := by
  rcases h with h | h | ⟨h1, -⟩
  · exact .inr h
  · exact .inl (.inl h)
  · exact .inl (.inr (by have := DG.res; omega))

theorem notK_at {X : Ctx} (DG : Drops.Geo X) {lv : List Hole} {o : Nat} (ho : o < 0x5c0) :
    ¬ WK X lv (X.at_ o) := fun h =>
  (wk_dw DG h).elim (DG.notD_at (by omega)) fun ⟨h1, h2⟩ => by
    have := at_toNat DG.top (X := X) (o := o) (by omega); have := sp_toNat DG.top (X := X); omega

theorem notK_blk {X : Ctx} (DG : Drops.Geo X) {g : LHeap} {lv : List Hole} (hg : GhostOk X.env.alloc g lv)
    {c : Hole} (hc : c ∈ lv) (x : Word) (h1 : c.addr ≤ x.toNat) (h2 : x.toNat < c.addr + c.size) :
    ¬ WK X lv x := fun h =>
  (wk_dw DG h).elim (DG.notD_blk hg hc x h1 h2) fun ⟨h3, h4⟩ => by
    obtain ⟨hb0, ht, hcn, -⟩ := hg
    obtain ⟨-, -, -, -, hhi⟩ := hcn.block c hc
    rw [ht, DG.hae] at hhi
    simp only [AllocEnv.image, Hole.stop] at hhi
    have := DG.stk; have := DG.room; have := sp_toNat DG.top (X := X)
    omega

/-- **A `Vec<E>` in the frame kept by the head**, its blocks in use. -/
theorem evecK {X : Ctx} (DG : Drops.Geo X) {g : LHeap} {lv bv : List Hole} (hg : GhostOk X.env.alloc g lv)
    (hbv : ∀ c ∈ bv, c ∈ lv) {M M2 : MachineState} (hf : FrameW (WK X lv) M M2) {o : Nat} (ho : o + 24 ≤ 0x5c0)
    {es : List (Word × Word)} (h : EVecAtH M (X.at_ o) es bv) : EVecAtH M2 (X.at_ o) es bv :=
  EVecAtH.keep h hf (by
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, Drops.at_add]
    exact ⟨notK_at DG (by omega), notK_at DG (by omega), notK_at DG (by omega)⟩)
    fun c hc x h1 h2 => notK_blk DG hg (hbv c hc) x h1 h2

/-- **A claim in the frame kept by the head**, its blocks in use. -/
theorem claimK {X : Ctx} (DG : Drops.Geo X) {g : LHeap} {lv bv : List Hole} (hg : GhostOk X.env.alloc g lv)
    (hbv : ∀ c ∈ bv, c ∈ lv) {M M2 : MachineState} (hf : FrameW (WK X lv) M M2) {o : Nat} (ho : o + 88 ≤ 0x5c0)
    {c : KeccakClaim} (h : KeccakClaimAtH M (X.at_ o) c bv) : KeccakClaimAtH M2 (X.at_ o) c bv := by
  obtain ⟨bm, bp, bw, hv, hm, hpt, hw, rfl⟩ := h
  unfold KeccakClaimAtH
  simp only [EAtH, GenF.Layouts.KeccakClaim.value, GenF.Layouts.KeccakClaim.mu, GenF.Layouts.KeccakClaim.point,
    GenF.Layouts.KeccakClaim.weights, GenF.Layouts.E.c0, GenF.Layouts.E.c1, Drops.at_add] at hv hm hpt hw ⊢
  refine ⟨bm, bp, bw, ⟨(hf _ (notK_at DG (by omega))).trans hv.1, (hf _ (notK_at DG (by omega))).trans hv.2⟩,
    evecK DG hg (fun c hc => hbv c (List.mem_append_left _ (List.mem_append_left _ hc))) hf (by omega) hm,
    evecK DG hg (fun c hc => hbv c (List.mem_append_left _ (List.mem_append_right _ hc))) hf (by omega) hpt,
    evecK DG hg (fun c hc => hbv c (List.mem_append_right _ hc)) hf (by omega) hw, rfl⟩

/-- **The transcript kept by the head**: above the frame, off the free heap, apart from the result's slot. -/
theorem tr_keepK {X : Ctx} (G : Geo X) (DG : Drops.Geo X) {lv : List Hole} (hlv : ∀ b ∈ X.live, b ∈ lv)
    {t : Model.TState} {M M' : MachineState} (hT : Tr X t M) (hk : FrameW (WK X lv) M M') : Tr X t M' := by
  obtain ⟨-, -, ⟨hbl, ⟨-, -, hrq, -⟩, -, hoq, -, -, -, hat, haq, hab⟩, -⟩ := G.pre
  rw [G.x2] at hrq
  replace hrq : ReadOk X.env X.top (proofAddr X.m X.tr) GenF.Layouts.Proof.byteSize := hrq
  replace hoq : OffFree X.env X.live (proofAddr X.m X.tr) GenF.Layouts.Proof.byteSize := hoq
  replace hat : Apart X.res 88 X.tr GenF.Layouts.Transcript.byteSize := hat
  replace haq : Apart X.res 88 (proofAddr X.m X.tr) GenF.Layouts.Proof.byteSize := haq
  replace hab : ∀ b ∈ X.bs, Apart (BitVec.ofNat 64 b.addr) b.size X.res 88 := hab
  obtain ⟨hT, hq⟩ := hT
  have htr := tr_ge G
  have hres := DG.res
  have hstk := DG.stk
  have hroom := DG.room
  have hsp := sp_toNat DG.top (X := X)
  have hae := DG.hae
  have i1 : X.env.alloc.bottom = 0x20000000 := by rw [hae]; rfl
  have i2 : X.env.alloc.top = 0x78000000 := by rw [hae]; rfl
  have i3 : X.env.alloc.heap = 0xa0002008 := by rw [hae]; rfl
  have i4 : X.env.alloc.statSize = 48 := by rw [hae]; rfl
  have hhi : ∀ x : Word, X.top.toNat ≤ x.toNat → (x.toNat < X.res.toNat ∨ X.res.toNat + 88 ≤ x.toNat) →
      ¬ WK X lv x := by
    intro x h1 h2 h
    rcases h with ⟨h3, h4⟩ | h | ⟨h3, h4⟩
    · omega
    · rcases DG.stepW h with h | h | h <;> omega
    · omega
  have hpq : proofAddr M' X.tr = proofAddr M X.tr := by
    unfold proofAddr
    refine hk _ (hhi _ ?_ ?_) <;>
      rw [Rv64mc.toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)] <;>
      simp only [GenF.Layouts.Transcript.proof] <;> unfold Apart at hat <;>
      simp only [GenF.Layouts.Transcript.byteSize] at hat <;> omega
  refine ⟨trKeepT _ _ _ _ _ _ _ hT hk (fun x h1 h2 => hhi x (by omega) ?_) (fun x h1 h2 hx => ?_)
    (fun b hb x h1 h2 hx => ?_), hpq.trans hq⟩
  · unfold Apart at hat; simp only [GenF.Layouts.Transcript.byteSize] at hat h2; omega
  · have hal := hT.proof.aligned
    rw [hq] at h1 h2 hal
    unfold Apart at haq
    simp only [GenF.Layouts.Proof.byteSize] at h2 hoq hrq haq
    rcases hrq with h0 | ⟨-, h5 | h5⟩
    · simp at h0
    · rcases hx with ⟨h3, h4⟩ | h | ⟨h3, h4⟩
      · omega
      · rcases DG.stepW h with ⟨h6, h7⟩ | ⟨h6, h7⟩ | ⟨h6, h7, h8⟩
        · omega
        · rcases hoq with h0 | ⟨-, h3 | h3⟩ | ⟨b, hb, h3, h4⟩
          · simp at h0
          · omega
          · omega
          · have := G.live hb; omega
        · rcases hoq with h0 | ⟨h3 | h3, -⟩ | ⟨b, hb, h3, h4⟩
          · simp at h0
          · omega
          · omega
          · exact h8 b (hlv b hb) ⟨by omega, by simp only [Hole.stop]; omega⟩
      · omega
    · exact hhi x (by omega) (by omega) hx
  · have hh := hT.proof.heap b hb
    unfold InHeapB at hh
    have hab' := hab b hb
    unfold Apart at hab'
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hab'
    rcases hx with ⟨h3, h4⟩ | h | ⟨h3, h4⟩
    · omega
    · rcases DG.stepW h with ⟨h6, h7⟩ | ⟨h6, h7⟩ | ⟨h6, h7, h8⟩
      · omega
      · omega
      · exact h8 b (hlv b (hbl b hb)) ⟨by omega, by simp only [Hole.stop]; omega⟩
    · omega

/-- **A `Vec<E>`'s first `k` elements**, as a `Vec<E>` of length `k` on the same buffer. -/
theorem EVecW.take {M : MachineState} {cap ptr len : Word} {es : List E} {b : List Hole}
    (h : EVecW M cap ptr len es b) {k : Nat} (hk : k ≤ es.length) :
    EVecW M cap ptr (BitVec.ofNat 64 k) (es.take k) b := by
  obtain ⟨-, hle, hlt, hB, hb, he⟩ := h
  simp only [List.length_map, GenF.Layouts.E.byteSize] at hb he
  refine ⟨by simp [Nat.min_eq_left hk], by simp; omega, hlt, hB, by simp [GenF.Layouts.E.byteSize]; omega,
    fun j hj => ?_⟩
  have hj' : j < k ∧ j < es.length := by simp at hj; omega
  simpa [List.getElem_take] using he j (by omega)

/-- **A slice of the table**, from a `Vec<E>` whose buffer is a block in use: readable, apart from the result's
slot, off the free heap. -/
theorem slice_w {X : Ctx} (DG : Drops.Geo X) {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (hat : AllocAt X.env.alloc M g lv) {cap ptr len : Word} {es : List E} {b : List Hole}
    (h : EVecW M cap ptr len es b) (hb : ∀ c ∈ b, c ∈ lv) (hk : FrameW (W1101 X) M M') {a : Word}
    (h0 : M'.getMem a = ptr) (h1 : M'.getMem (a + 8#64) = len) :
    SliceEAt X.env X.sp M' a es ∧ (es = [] ∨ Apart (M'.getMem a) (eB * es.length) X.res vecB ∧
      OffFree X.env lv (M'.getMem a) (eB * es.length)) := by
  have hs := ESliceH.of_evecW (sp := X.sp) h DG.hae (fun c hc => block_heap hat (hb c hc))
  have hres := DG.res
  have hstk := DG.stk
  have hroom := DG.room
  have hsp := sp_toNat DG.top (X := X)
  have i2 : X.env.alloc.top = 0x78000000 := by rw [DG.hae]; rfl
  obtain ⟨hl, hle, hlt, hB, hES⟩ := h
  have hblk : es = [] ∨ ∃ c, c ∈ b ∧ c.addr = ptr.toNat ∧ 16 * es.length ≤ c.size := by
    rcases hB with ⟨h0', -⟩ | ⟨-, c, rfl, hca, hcs⟩
    · left; apply List.length_eq_zero_iff.1; omega
    · right; exact ⟨c, by simp, hca, by have := le_alignSize (16 * cap.toNat); omega⟩
  refine ⟨sliceAt_of h0 h1 ⟨hs.1, elist_frame hs.2.1 hk fun w hw1 hw2 hw => ?_, hs.2.2⟩, ?_⟩
  · simp only [List.length_map] at hw2
    rcases hblk with h0' | ⟨c, hc, hca, hcs⟩
    · rw [h0'] at hw2; simp at hw2; omega
    · have := block_heap hat (hb c hc); have := hw.1; omega
  · rcases hblk with h0' | ⟨c, hc, hca, hcs⟩
    · exact .inl h0'
    · right
      rw [h0]
      have := block_heap hat (hb c hc)
      refine ⟨.inl (by simp only [eB, GenF.Layouts.E.byteSize]; omega),
        .inr (.inr ⟨c, hb c hc, by omega, by simp only [eB, GenF.Layouts.E.byteSize]; omega⟩)⟩


/-- **The memory after labels 1113 to 1127**: the slices and the outputs stored into the result's slot. -/
abbrev st1113 (X : Ctx) (m : MachineState) (v : Word) : MachineState :=
  (((((((m.setMem (X.res + 24#64) v).setMem (X.res + 32#64) (m.getMem (X.sp + 32#64))).setMem
    (X.res + 40#64) (m.getMem (X.sp + 24#64))).setMem (X.res + 48#64) (m.getMem (X.sp + 80#64))).setMem
    (X.res + 56#64) (m.getMem (X.sp + 48#64))).setMem (X.res + 64#64) (m.getMem (X.sp + 40#64))).setMem
    (X.res + 72#64) (m.getMem (X.sp + 64#64))).setMem (X.res + 80#64) (m.getMem (X.sp + 56#64))

/-- The slot's words the stores of labels 1113 to 1127 may change. -/
def W1113 (X : Ctx) (a : Word) : Prop := X.res.toNat + 24 ≤ a.toNat ∧ a.toNat < X.res.toNat + 88

theorem fw1113 {X : Ctx} (DG : Drops.Geo X) (m : MachineState) (v : Word) : FrameW (W1113 X) m (st1113 X m v) := by
  have hres := DG.res
  have w : ∀ o, 24 ≤ o → o < 88 → W1113 X (X.res + BitVec.ofNat 64 o) := fun o h1 h2 => by
    unfold W1113; rw [Rv64mc.toNat_add_ofNat (by omega)]; omega
  exact ((((((((FrameW.refl _ m).setMem (w 24 (by norm_num) (by norm_num))).setMem
    (w 32 (by norm_num) (by norm_num))).setMem (w 40 (by norm_num) (by norm_num))).setMem
    (w 48 (by norm_num) (by norm_num))).setMem (w 56 (by norm_num) (by norm_num))).setMem
    (w 64 (by norm_num) (by norm_num))).setMem (w 72 (by norm_num) (by norm_num))).setMem
    (w 80 (by norm_num) (by norm_num))

theorem st1113_rd {X : Ctx} (DG : Drops.Geo X) (m : MachineState) (v : Word) :
    (st1113 X m v).getMem (X.res + 24#64) = v ∧
    (st1113 X m v).getMem (X.res + 32#64) = m.getMem (X.sp + 32#64) ∧
    (st1113 X m v).getMem (X.res + 40#64) = m.getMem (X.sp + 24#64) ∧
    (st1113 X m v).getMem (X.res + 48#64) = m.getMem (X.sp + 80#64) ∧
    (st1113 X m v).getMem (X.res + 56#64) = m.getMem (X.sp + 48#64) ∧
    (st1113 X m v).getMem (X.res + 64#64) = m.getMem (X.sp + 40#64) ∧
    (st1113 X m v).getMem (X.res + 72#64) = m.getMem (X.sp + 64#64) ∧
    (st1113 X m v).getMem (X.res + 80#64) = m.getMem (X.sp + 56#64) := by
  have hres := DG.res
  have nf : ∀ o o', o < 88 → o' < 88 → o ≠ o' →
      X.res + BitVec.ofNat 64 o ≠ X.res + BitVec.ofNat 64 o' :=
    fun o o' h1 h2 h3 => ne_toNat (by rw [Rv64mc.toNat_add_ofNat (by omega), Rv64mc.toNat_add_ofNat (by omega)]; omega)
  simp only [st1113]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals repeat (first
    | rw [MachineState.getMem_setMem_eq]
    | rw [MachineState.getMem_setMem_ne (nf _ _ (by norm_num) (by norm_num) (by norm_num))])

theorem res_add (X : Ctx) (j k : Nat) :
    X.res + BitVec.ofNat 64 j + BitVec.ofNat 64 k = X.res + BitVec.ofNat 64 (j + k) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

/-- **The heap after the head's call**: its new blocks first, the bound raised by its drift. -/
theorem heap_head {X : Ctx} (DG : Drops.Geo X) {bs bufs : List Hole} {δ D : Nat} {M M' : MachineState}
    {h' : LHeap} {live' : List Hole} (hH : Heap X bs δ M) (hA' : AllocAt X.env.alloc M' h' live')
    (hr : PostRel (bs ++ X.live) [] (X.τ + δ) D live') (hp : live'.Perm (bufs ++ (bs ++ X.live)))
    (hfr : ∀ b ∈ bufs, b ∉ bs ++ X.live) (hk : FrameW (WK X (bs ++ X.live)) M M') :
    Heap X (bufs ++ bs) (δ + D) M' := by
  obtain ⟨⟨g, hat, hhi⟩, hnd, hown, hlv⟩ := hH
  have hbt : X.env.alloc.bottom ≤ X.env.alloc.top := by have := X.env.alloc_ok; unfold AllocEnv.Ok at this; omega
  have hhi2 : h'.list.hi ≤ X.τ + δ + D := by
    by_cases hroom : X.τ + δ + D ≤ X.env.alloc.top
    · exact PostRel.hi_le hat.1 hhi hA'.1 hr hroom
        (le_trans (by have := GhostOk.bottom_le_hi hat.1 hbt; have := hat.1.1; omega) hhi)
    · have h1 := hA'.1.2.2.1.hi_le_top
      have h2 := hA'.1.2.1
      omega
  have hp' : live'.Perm (bufs ++ bs ++ X.live) := by simpa only [List.append_assoc] using hp
  have hnd' := hp'.nodup_iff.1 (canon_nodup hA'.1.2.2.1)
  refine ⟨⟨h', BytecodeNew.AllocAt.perm hA' hp', by omega⟩, (List.nodup_append.1 hnd').1, fun c hc => ?_,
    fun b hb a ha => ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · have hc' : c ∈ live' := hp.mem_iff.2 (List.mem_append_left _ hc)
      have hnl := hfr c hc
      exact ⟨fun h => hnl (List.mem_append_right _ h), by have := hr.2 c hc' hnl; omega,
        (block_heap hA' hc').2.2⟩
    · obtain ⟨h1, h2, h3⟩ := hown c hc
      exact ⟨h1, by omega, h3⟩
  · have hbl : b ∈ bs ++ X.live := List.mem_append_right _ hb
    unfold Hole.Mem at ha
    simp only [Hole.stop] at ha
    rw [hk a (notK_blk DG hat.1 hbl a ha.1 ha.2)]
    exact hlv b hb a (by unfold Hole.Mem; simp only [Hole.stop]; exact ha)

/-- The inputs' point's charge closes `vkP`. -/
theorem vkS1174_add (ls : Nat) : vkS1174 ls + allocP (16 * (4 + (ls - 4) + 6)) = vkP ls := by
  have h := vkS_succ 25 ls
  rw [show vkS 26 ls = vkP ls by rw [vkS, List.take_of_length_le (by simp [charges]), charges_sum]] at h
  rw [h]
  simp [charges]

/-- **No room for `concat`** (the stop at label 1112). -/
theorem noRoom1112 {X : Ctx} (G : Geo X) (h : ReqOk X)
    (hnr : ¬ Room X.env.alloc (X.τ + vkS1174 X.ls) (allocP (16 * (4 + (X.ls - 4) + 6)))) :
    ¬ Room X.env.alloc X.τ (vkPR X.regs X.m) := by
  intro hr
  apply hnr
  have := vkS1174_add X.ls
  unfold Room at hr ⊢
  rw [vkPR_eq G h] at hr
  omega

theorem range3_sum (f : Nat → Nat) : ((List.range 3).map f).sum = f 0 + f 1 + f 2 := by
  simp [List.range_succ]; omega

/-- The three slices' lengths read back from the table: `4`, `log_steps - 4`, `6`. -/
theorem sum1101 {X : Ctx} (G : Geo X) {M : MachineState} {a b : Word} (ha : a = BitVec.ofNat 64 4)
    (h72 : M.getMem (X.sp + 72#64) = BitVec.ofNat 64 (X.ls - 4)) (hb : b = BitVec.ofNat 64 6)
    (hls : X.ls ≤ 0x10000000) :
    (List.map (fun k => ((st1101 X M a b).getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * k + sliceLen))).toNat)
      (List.range 3)).sum = 4 + (X.ls - 4) + 6 := by
  have hsp := G.sp
  have hhi := G.hi
  have hrd := st1101_rd G M a b
  have t1472 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := G.fr (o := 1472) (by norm_num)
  have hsl : sliceB = 16 ∧ sliceLen = 8 := ⟨rfl, rfl⟩
  have e : ∀ k o, k < 3 → o = 1472 + 16 * k + 8 →
      X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * k + sliceLen) = X.sp + BitVec.ofNat 64 o := fun k o hk ho => by
    apply BitVec.eq_of_toNat_eq
    rw [Rv64mc.toNat_add_ofNat (by rw [t1472, hsl.1, hsl.2]; omega), t1472, G.fr (by omega), hsl.1, hsl.2]
    omega
  rw [range3_sum]
  show ((st1101 X M a b).getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 0 + sliceLen))).toNat +
    ((st1101 X M a b).getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 1 + sliceLen))).toNat +
    ((st1101 X M a b).getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 2 + sliceLen))).toNat = _
  rw [e 0 1480 (by norm_num) (by norm_num), e 1 1496 (by norm_num) (by norm_num),
    e 2 1512 (by norm_num) (by norm_num)]
  rw [show (BitVec.ofNat 64 1480 : Word) = 1480#64 from rfl, show (BitVec.ofNat 64 1496 : Word) = 1496#64 from rfl,
    show (BitVec.ofNat 64 1512 : Word) = 1512#64 from rfl, hrd.2.1, hrd.2.2.2.1, hrd.2.2.2.2.2, ha, hb, h72,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- **The three slices** for `concat`: `low`, `claim.point[..pack_bits]`, the inputs' slot, read through the table
the stores of labels 1101 to 1107 lay at `0x5c0`. -/
theorem sl1096 {X : Ctx} (G : Geo X) (DG : Drops.Geo X) {V : Vals} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hat : AllocAt X.env.alloc M g lv) {a b c0 c1 c2 l1 : Word} {b0 b1 b2 : List Hole}
    (h0 : EVecW M c0 (M.getMem (X.sp + 128#64)) a V.low b0) (hb0 : ∀ c ∈ b0, c ∈ lv)
    (h1 : EVecW M c1 (M.getMem (X.sp + 328#64)) l1 V.cl.point b1) (hb1 : ∀ c ∈ b1, c ∈ lv)
    (h2 : EVecW M c2 (M.getMem (X.sp + 136#64)) b V.is.1 b2) (hb2 : ∀ c ∈ b2, c ∈ lv)
    (h72 : M.getMem (X.sp + 72#64) = BitVec.ofNat 64 (X.ls - 4)) (hpl : X.ls - 4 ≤ V.cl.point.length)
    (k : Nat) (hk : k < [V.low, V.cl.point.take (X.ls - 4), V.is.1].length) :
    SliceEAt X.env X.sp (st1101 X M a b) (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * k))
        [V.low, V.cl.point.take (X.ls - 4), V.is.1][k] ∧
      ([V.low, V.cl.point.take (X.ls - 4), V.is.1][k] = [] ∨
        Apart ((st1101 X M a b).getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * k)))
          (eB * [V.low, V.cl.point.take (X.ls - 4), V.is.1][k].length) X.res vecB ∧
        OffFree X.env lv ((st1101 X M a b).getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * k)))
          (eB * [V.low, V.cl.point.take (X.ls - 4), V.is.1][k].length)) := by
  have hsp := G.sp
  have hhi := G.hi
  have hrd := st1101_rd G M a b
  have hfw := fw1101 G M a b
  have t1472 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := G.fr (o := 1472) (by norm_num)
  have e : ∀ k o, k < 3 → o = 1472 + 16 * k →
      X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * k) = X.sp + BitVec.ofNat 64 o := fun k o hk ho => by
    have hs : sliceB = 16 := rfl
    apply BitVec.eq_of_toNat_eq
    rw [Rv64mc.toNat_add_ofNat (by rw [t1472, hs]; omega), t1472, G.fr (by omega), hs]; omega
  simp only [List.length_cons, List.length_nil] at hk
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · rw [e 0 1472 (by norm_num) (by norm_num)]
    exact slice_w DG hat h0 hb0 hfw hrd.1 (by rw [BitVec.add_assoc]; exact hrd.2.1)
  · rw [e 1 1488 (by norm_num) (by norm_num)]
    exact slice_w DG hat (EVecW.take h1 hpl) hb1 hfw hrd.2.2.1 (by rw [BitVec.add_assoc]; exact hrd.2.2.2.1.trans h72)
  · rw [e 2 1504 (by norm_num) (by norm_num)]
    exact slice_w DG hat h2 hb2 hfw hrd.2.2.2.2.1 (by rw [BitVec.add_assoc]; exact hrd.2.2.2.2.2)

/-- **Label 1128, the `Ok` written**, from `concat`'s frame and post and the stores of labels 1113 to 1127. -/
theorem post1112 {X : Ctx} (G : Geo X) (DG : Drops.Geo X) {V : Vals} {t10 : Model.TState} {r r' : Reg → Word}
    {M m1 : MachineState} {bS bL bF bC bO bLow bIs bSl : List Hole} {h' : LHeap} {live' bP : List Hole}
    (hFr : Fr X r M) (hH : Heap X (bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS) (vkS1174 X.ls) M)
    (hRN : RunN X V t10) (hTr : Tr X t10 M)
    (hrun : (Model.verifyKeccakRust X.shape X.inst X.output).run X.t = some (V.opening X, t10))
    (hnf : ¬ vkFail X.shape X.inst X.output X.t) (hSB : SegB X M bS)
    (hLV : EVecAtH M (X.at_ 184) (V.lanes.map Model.limbs) bL) (hFC : KeccakClaimAtH M (X.at_ 208) (V.first X) bF)
    (h70 : M.getMem (X.at_ 112) = M.getMem (X.at_ 264)) (h100 : M.getMem (X.at_ 256) = 1600#64)
    (hCC : KeccakClaimAtH M (X.at_ 296) V.cl bC) (h27 : r .x27 = M.getMem (X.at_ 192))
    (hOut : EVecW M (M.getMem (X.at_ 80)) (M.getMem (X.at_ 48)) (M.getMem (X.at_ 40)) (X.inst ++ V.os.1) bO)
    (h40 : M.getMem (X.at_ 64) = (Model.limbs V.w).1) (h38 : M.getMem (X.at_ 56) = (Model.limbs V.w).2)
    (hLow : EVecW M (r .x18) (M.getMem (X.at_ 128)) (r .x21) V.low bLow)
    (hIs : EVecW M (r .x19) (M.getMem (X.at_ 136)) (r .x8) V.is.1 bIs)
    (hSl : EVecW M (r .x24) (M.getMem (X.at_ 32)) (M.getMem (X.at_ 24)) V.sl bSl)
    (h14 : ∀ a, ¬(StepW X.env (bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live) X.sp a ∨
      (X.res.toNat ≤ a.toNat ∧ a.toNat < X.res.toNat + 24)) → m1.getMem a = (st1101 X M (r .x21) (r .x8)).getMem a)
    (hc1 : m1.code = M.code) (hA' : AllocAt X.env.alloc m1 h' live')
    (hr : PostRel (bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live) [] (X.τ + vkS1174 X.ls)
      (allocP (16 * (4 + (X.ls - 4) + 6))) live')
    (hp : live'.Perm (bP ++ (bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live)))
    (hfr : ∀ b ∈ bP, b ∉ bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live)
    (hEV : EVecAtH m1 X.res ((V.low ++ (V.cl.point.take (X.ls - 4) ++ V.is.1)).map Model.limbs) bP)
    (h2 : r' .x2 = X.sp) (h9 : r' .x9 = M.getMem (X.at_ 136)) (h18 : r' .x18 = r .x18) (h19 : r' .x19 = r .x19)
    (h23 : r' .x23 = allocA) (h26 : r' .x26 = holesA) (h27' : r' .x27 = r .x27) :
    D1128 X V t10 r' (st1113 X m1 (r .x24)) := by
  have hsp := G.sp
  have hhi := G.hi
  have hres := DG.res
  have hstk := DG.stk
  have hroom := DG.room
  have hl := X.env.layout
  have hres8 : X.res.toNat % 8 = 0 := G.pre.2.1.1
  have i2 : X.env.alloc.top = 0x78000000 := by rw [DG.hae]; rfl
  have i3 : X.env.alloc.heap = 0xa0002008 := by rw [DG.hae]; rfl
  have i4 : X.env.alloc.statSize = 48 := by rw [DG.hae]; rfl
  have hk1 : FrameW (WK X (bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live)) M m1 := fun a ha =>
    (h14 a fun h => ha (h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr ⟨h.1, by omega⟩))).trans
      (fw1101 G M _ _ a fun h => ha (.inl h))
  have hk2 := fw1113 DG m1 (r .x24)
  have hk : FrameW (WK X (bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live)) M
      (st1113 X m1 (r .x24)) := fun a ha =>
    (hk2 a fun h => ha (.inr (.inr ⟨by have := h.1; omega, h.2⟩))).trans (hk1 a ha)
  have sl1 : ∀ o, o < 0x5c0 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => hk1 _ (notK_at DG ho)
  have sl : ∀ o, o < 0x5c0 → (st1113 X m1 (r .x24)).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    hk _ (notK_at DG ho)
  obtain ⟨⟨g, hat, -⟩, -, -, -⟩ := id hH
  have hg := hat.1
  have hlv : ∀ c ∈ X.live, c ∈ bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live :=
    fun c hc => List.mem_append_right _ hc
  have hbin : ∀ (bv : List Hole), (∀ c ∈ bv, c ∈ bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS) →
      ∀ c ∈ bv, c ∈ bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live :=
    fun bv h c hc => List.mem_append_left _ (h c hc)
  have mv : ∀ {cap ptr len : Word} {es : List E} {b : List Hole}, EVecW M cap ptr len es b →
      (∀ c ∈ b, c ∈ bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS) → EVecW (st1113 X m1 (r .x24)) cap ptr len es b :=
    fun h hb => evecW_move h fun c hc y h1 h2 => hk y (notK_blk DG hg (hbin _ hb c hc) y h1 (by
      simp only [Hole.stop] at h2; omega))
  have hrd := st1113_rd DG m1 (r .x24)
  have hq : ReqOk X := by
    obtain ⟨_, ⟨_, ⟨_, ⟨_, _, hRL, -⟩, -⟩, -⟩, -⟩ := hRN
    exact RunL.req G hRL
  have hA2 : AllocAt X.env.alloc (st1113 X m1 (r .x24)) h' live' :=
    allocAt_frame hA' hk2 fun a ha => keepA_out hA'.1 (by have := ha.1; omega)
  have hin : EVecAtH (st1113 X m1 (r .x24)) X.res
      ((V.low ++ (V.cl.point.take (X.ls - 4) ++ V.is.1)).map Model.limbs) bP :=
    EVecAtH.keep hEV hk2 (by
      simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, W1113]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
        have := h.1 <;>
        first | (rw [BitVec.add_zero] at this; omega) | (rw [Rv64mc.toNat_add_ofNat (by omega)] at this; omega))
      fun c hc x h1 h2 hx => by
        have := block_heap hA' (hp.mem_iff.2 (List.mem_append_left _ hc))
        have := hx.1; omega
  have hSl' := mv hSl (fun c hc => by simp [hc])
  have hOut' := mv hOut (fun c hc => by simp [hc])
  have e : ∀ j k, X.res + BitVec.ofNat 64 j + BitVec.ofNat 64 k = X.res + BitVec.ofNat 64 (j + k) := res_add X
  have hKO : KeccakOpeningsAtH (st1113 X m1 (r .x24)) X.res (V.opening X) (bP ++ bSl ++ bO) := by
    refine ⟨bP, bSl, bO, ?_, ?_, ?_, rfl⟩
    · simp only [GenF.Layouts.KeccakOpenings.inputs, BitVec.add_zero]
      show EVecAtH _ X.res ((V.low ++ V.cl.point.take (X.ls - 4) ++ V.is.1).map Model.limbs) bP
      rw [List.append_assoc]; exact hin
    · simp only [GenF.Layouts.KeccakOpenings.inputs, GenF.Layouts.Vec.byteSize]
      refine evec_of_w hSl' ?_ ?_ ?_ <;>
        simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, e]
      · exact hrd.1
      · exact hrd.2.1.trans (sl1 32 (by norm_num))
      · exact hrd.2.2.1.trans (sl1 24 (by norm_num))
    · show EVecAtH _ _ ((X.inst ++ V.os.1).map Model.limbs) bO ∧ EAtH _ _ (Model.limbs V.w)
      simp only [GenF.Layouts.KeccakOpenings.outputs, GenF.Layouts.Vec.byteSize]
      refine ⟨evec_of_w hOut' ?_ ?_ ?_, ?_, ?_⟩ <;>
        simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, GenF.Layouts.E.c0,
          GenF.Layouts.E.c1, e]
      · exact hrd.2.2.2.1.trans (sl1 80 (by norm_num))
      · exact hrd.2.2.2.2.1.trans (sl1 48 (by norm_num))
      · exact hrd.2.2.2.2.2.1.trans (sl1 40 (by norm_num))
      · exact hrd.2.2.2.2.2.2.1.trans ((sl1 64 (by norm_num)).trans h40)
      · exact hrd.2.2.2.2.2.2.2.trans ((sl1 56 (by norm_num)).trans h38)
  have hne : (st1113 X m1 (r .x24)).getMem X.res ≠ errTag := by
    have h0 := evecW_of hEV
    rw [hk2 X.res (fun h => by have := h.1; omega)]
    simp only [GenF.Layouts.Vec.cap, BitVec.add_zero] at h0
    intro heq
    rw [heq] at h0
    have := h0.2.2.1
    simp [errTag, GenF.Layouts.ResultKeccakOpenings.Err.tag] at this
    omega
  have hFr' : Fr X r' (st1113 X m1 (r .x24)) := by
    refine Fr.keep_gen G hFr hk (fun a h => ?_) (by rw [MachineState.code_setMem]; simpa using hc1) h2
    rcases h with ⟨h1, h2⟩ | h | ⟨h1, h2⟩
    · exact ⟨.inl ⟨by omega, show a.toNat < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega),
        .inr (by omega)⟩
    · exact stepW_fr G (h.mono hlv (le_refl _))
    · exact ⟨.inr (.inl (.inl ⟨h1, h2⟩)), .inr (by omega), .inr (by omega)⟩
  have hHf := heap_head DG hH hA2 hr hp hfr hk
  rw [vkS1174_add] at hHf
  refine ⟨bS, bL, bF, bC, bLow, bIs, bP ++ bSl ++ bO,
    ⟨hFr', h23, h26, hq, hrun, hnf, tr_keepK G DG hlv hTr hk, hKO, hne⟩,
    hHf.perm (List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega), ?_, ?_,
    ⟨V.cl, claimK DG hg (hbin _ fun c hc => by simp [hc]) hk (by norm_num) hCC⟩,
    ⟨⟨_, claimK DG hg (hbin _ fun c hc => by simp [hc]) hk (by norm_num) hFC⟩,
      by rw [sl 0x70 (by norm_num), sl 0x108 (by norm_num)]; exact h70, (sl 0x100 (by norm_num)).trans h100⟩,
    ⟨_, evecK DG hg (hbin _ fun c hc => by simp [hc]) hk (by norm_num) hLV⟩,
    h27'.trans (h27.trans (sl 192 (by norm_num)).symm),
    ⟨by rw [sl 0x68 (by norm_num)]; exact hSB.1, (sl 0x58 (by norm_num)).trans hSB.2.1,
      (sl 0x78 (by norm_num)).trans hSB.2.2⟩⟩
  · rw [h9, h19]; exact evecW_eb hIs
  · rw [sl 128 (by norm_num), h18]; exact evecW_eb hLow

set_option maxHeartbeats 512000 in -- one executor run: the bounds test, `concat` and the stores
set_option rv_sym.heap true in
/-- **Labels 1096 to 1128**: the bounds test, the inputs' point by `concat` into the result's slot, the slices and
the outputs stored after it. -/
theorem b1096 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals}
    {t10 : Model.TState} (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hst : Stops X p Q) {r : Reg → Word} {M : MachineState} (hC : C1096 X V t10 r M)
    (k : ∀ r' M', D1128 X V t10 r' M' → AtO p i Q ret X.top rest 2256 r' M') :
    AtO p i Q ret X.top rest 2192 r M := by
  obtain ⟨⟨bs, hIn⟩, hrun, hnf, h25, h26⟩ := hC
  have G := Geo.of he F hE
  obtain ⟨bS, bL, bF, bC, bO, bLow, bIs, bSl, hTl, rfl, hH, hRN, hTr, hOut, h40, h38, hLow, hIs, -, hSl,
    -⟩ := hIn
  obtain ⟨hFr, hSr, hSB, hLV, hFC, h70, h100, hCC, hSz, -, -, h23, h27⟩ := hTl
  have DG := Drops.Geo.of he F hFr.1
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  have hH0 := hH
  obtain ⟨⟨g, hat, hhi⟩, -, -, -⟩ := hH
  have hp := F.hp
  have hL := F.hL
  have hCc := F.hCc
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.1
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hWM
  have hsp := G.sp
  have hlo := G.lo
  have hroom : X.env.stackLimit.toNat + 0xa50 + n.concat ≤ X.top.toNat := F.room _ (by simp [Needs.all])
  have h2 : r .x2 = X.sp := hFr.2.1
  have hR := And.intro h2 (And.intro h25 (And.intro h26 h23))
  have hl := X.env.layout
  have hstl := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hal := F.al
  have hres := DG.res
  have hres8 : X.res.toNat % 8 = 0 := G.pre.2.1.1
  obtain ⟨_, hRI, -⟩ := id hRN
  obtain ⟨_, hRS, -⟩ := id hRI
  obtain ⟨_, hRO, -⟩ := id hRS
  obtain ⟨_, _, hRL, -⟩ := id hRO
  have hq : ReqOk X := RunL.req G hRL
  have hls := ls_le G hq
  have hlow4 : V.low.length = 4 := RunS.low_length hRS
  have his6 : V.is.1.length = 6 := (RunI.is_length (Ctx.depth12 hFr.1) hRI).1
  obtain ⟨bm, bp, bw, -, -, hEVP, -, rfl⟩ := id hCC
  have hpt := evecW_of hEVP
  simp only [GenF.Layouts.KeccakClaim.point, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
    Drops.at_add] at hpt
  have h336 : M.getMem (X.sp + 336#64) = BitVec.ofNat 64 (X.ls - 3) := hpt.1.trans (by rw [hSz.1])
  have h72 : M.getMem (X.sp + 72#64) = BitVec.ofNat 64 (X.ls - 4) := hSr.2
  have h21 : r .x21 = BitVec.ofNat 64 4 := hLow.1.trans (by rw [hlow4])
  have h8 : r .x8 = BitVec.ofNat 64 6 := hIs.1.trans (by rw [his6])
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hTr : True → Tr X t10 M := fun _ => hTr
  replace hH0 : True → Heap X (bSl ++ bIs ++ bLow ++ bO ++ (bm ++ bp ++ bw) ++ bF ++ bL ++ bS) (vkS1174 X.ls) M :=
    fun _ => hH0
  replace hE : True → Entry X need ret := fun _ => hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2256, 2444] with [hL] using [hCc [V.low, V.cl.point.take (X.ls - 4), V.is.1]
    (bSl ++ bIs ++ bLow ++ bO ++ (bm ++ bp ++ bw) ++ bF ++ bL ++ bS ++ X.live) [] (X.τ + vkS1174 X.ls)]
  · rw [h336, h72] at hc
    exfalso
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
    have := hq.2.2
    omega
  · simp
  · rfl
  · right
    have t0 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := (G trivial).fr (o := 1472) (by norm_num)
    simp only [sliceB, GenF.Layouts.SliceE.byteSize, List.length_cons, List.length_nil]
    rw [inWindow_iff, BitVec.toNat_ofNat, t0]
    omega
  · right; left
    have t0 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := (G trivial).fr (o := 1472) (by norm_num)
    simp only [sliceB, GenF.Layouts.SliceE.byteSize, List.length_cons, List.length_nil]
    rw [t0]
    omega
  · exact sl1096 (G trivial) DG hat hLow (fun c hc => by simp [hc]) hpt (fun c hc => by simp [hc]) hIs
      (fun c hc => by simp [hc]) h72 (by rw [hSz.1]; omega)
  · right; left
    simp only [vecB, GenF.Layouts.Vec.byteSize]
    omega
  · right
    have t0 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := (G trivial).fr (o := 1472) (by norm_num)
    simp only [sliceB, GenF.Layouts.SliceE.byteSize, List.length_cons, List.length_nil]
    rw [t0]
    omega
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, List.length_take, hlow4,
      his6, hSz.1, eB, GenF.Layouts.E.byteSize]
    omega
  · exact ⟨g, allocAt_frame hat (fw1101 (G trivial) M _ _) fun a h => keepA_out hat.1 (by
      have := h.1; have := h.2; omega), by simp, hhi⟩
  · intro fr st r' m' hs hacc
    refine hst fr st r' m' ⟨hs.1, .inl (noRoom1112 (G trivial) hq fun hr => hs.2 ?_)⟩ hacc
    convert hr using 3
    exact sum1101 (G trivial) h21 h72 h8 hls
  obtain ⟨h', live', hA', hr, ⟨bP, hperm, hfr, hEV⟩, -⟩ := hret1_16
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hEV
  refine k _ _ (post1112 (G trivial) DG (hFr trivial) (hH0 trivial) hRN (hTr trivial) hrun hnf hSB hLV hFC h70 h100
    hCC h27 hOut h40 h38 hLow hIs hSl (fun a ha => hret1_14 a fun hw => ha ?_)
    (by rw [hret1_17]; simp only [MachineState.code_setMem]) hA' ?_ hperm hfr hEV ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rcases hw with h | ⟨h1, h2⟩ | h
    · exact .inl (.inl h)
    · exact .inr ⟨h1, h2⟩
    · exact .inl (.inr (.inr h))
  · convert hr using 3
    exact (sum1101 (G trivial) h21 h72 h8 hls).symm
  all_goals dsimp only [Tactic.rf]
  rfl

/-! ## Part K -/

/-- **K**: labels 1096 to the return, the `Ok` side. -/
theorem ok_proof : OkGoal env p i L n need := fun _ _ _ _ _ _ _ _ he F hE hst hk hC =>
  b1096 he F hE hst hC fun _ _ h => k1128 he F hE hst hk h

end Rv64mc.ProofF.Keccak.VerifyKeccak

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.ok_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.ok_proof

