/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PL0Call

  **Part F of `verify_keccak`** (labels 488 to 540): the first claim stored, `verify_layer` at step 0, its `Ok` moved
  to the loop's head (564) or its `Err` to label 627; and the layer call's frame facts (parts F and G):
  `verify_layer`'s result slot `sp + 0x5c0` and the transcript as T's heap-using transcript methods ask them
  (`tslotK`), a claim moved by its eleven words (`claim_move`), and what a call writing the slot, the transcript, its
  stack and the heap keeps (`VW`, `vw_fr`, `vw_slot`, `vw_blk`).

  ## Main definitions

  * `VW`, `FW`: the layer call's write set, a frame range's
  * `P510`: label 510, the call returned

  ## Main results

  * `tslotK`, `claim_move`, `Heap.perm`, `vw_fr`, `vw_slot`, `vw_blk`, `heap_call`, `heap_call_none`
  * `b488`, `b510`: labels 488 to 509, 510 to 540
  * `layer0_proof`: `Layer0Goal`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PLayer0
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PL0Model
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PSkip
import Rv64mcFaithful.ProofF.Shared.Lemmas.Block

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- **The transcript's `TranscSlotPre`** for a transcript callee entered at `sp`, its slot at `sp + off`. -/
theorem tslotK {X : Ctx} (G : Geo X) {M : MachineState} {t : Model.TState} (hT : Tr X t M) {live : List Hole}
    (hlv : ∀ b ∈ X.live, b ∈ live) {off n : Nat} (ho : off + n ≤ 0x9e8) (h8 : off % 8 = 0) (hn : 0 < n) :
    TranscSlotPre X.env live X.bs X.sp X.tr (X.at_ off) n t M := by
  obtain ⟨-, -, ⟨hbl, ⟨-, hdT, hrq, hapB⟩, hoffT, hoffP, -⟩, ⟨h11, h11'⟩, -⟩ := G.pre
  rw [G.x2] at h11 hrq hdT
  obtain ⟨hT, hq⟩ := hT
  have hsp := G.sp
  have hlo := G.lo
  have hhi := G.hi
  have hal := G.al
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hst := X.env.stat_le_stack
  have t : (X.at_ off).toNat = X.sp.toNat + off := G.at (by omega)
  unfold ReadOk at hrq
  unfold Ctx.tr at hT hq ⊢
  simp only [GenF.Layouts.Proof.byteSize, GenF.Layouts.Transcript.byteSize] at hrq h11' hdT ⊢
  refine ⟨fun b hb => hlv b (hbl b hb), ⟨hT, ?_, ?_, hapB⟩, OffFree.mono hoffT hlv,
    by rw [hq]; exact OffFree.mono hoffP hlv, .inr (.inl ⟨by omega, by omega⟩), by omega,
    .inr (.inl ⟨.inr (by omega), .inr (by omega)⟩), .inl (by omega), ?_, fun b hb => ?_⟩
  · rcases hdT with h | ⟨h1, h2⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨by omega, h2⟩)
    · exact .inr (.inr h)
  · rw [hq]; unfold ReadOk
    rcases hrq with h0 | ⟨hw, h3 | h3⟩
    · exact .inl h0
    · exact .inr ⟨hw, .inl h3⟩
    · exact .inr ⟨hw, .inr (by omega)⟩
  · rw [hq]
    unfold Spec.Transcript.Apart
    simp only [GenF.Layouts.Proof.byteSize]
    rcases hrq with h0 | ⟨-, h3 | h3⟩
    · simp at h0
    · right; omega
    · left; omega
  · have := hT.proof.heap b hb
    unfold InHeapB at this
    unfold Spec.Transcript.Apart
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    left; omega

/-- **A claim moved**: its eleven words at `a'` in `M'` those at `a` in `M`, its blocks' words kept. -/
theorem claim_move {M M' : MachineState} {a a' : Word} {c : KeccakClaim} {bs : List Hole}
    (h : KeccakClaimAtH M a c bs) (ha : a.toNat + 88 ≤ 2 ^ 64) (ha' : a'.toNat + 88 ≤ 2 ^ 64)
    (hw : ∀ j, j < 11 → M'.getMem (a' + BitVec.ofNat 64 (8 * j)) = M.getMem (a + BitVec.ofNat 64 (8 * j)))
    (hb' : ∀ b ∈ bs, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → M'.getMem y = M.getMem y) :
    KeccakClaimAtH M' a' c bs := by
  have e : ∀ (x : Word) (j k : Nat), x.toNat + 88 ≤ 2 ^ 64 → j + k < 88 →
      x + BitVec.ofNat 64 j + BitVec.ofNat 64 k = x + BitVec.ofNat 64 (j + k) := fun x j k hx hjk => by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_lt (by rw [toNat_add_lt (by omega)]; omega), toNat_add_lt (by omega), toNat_add_lt (by omega)]
    omega
  have w : ∀ o q j, o + q < 88 → o + q = 8 * j → j < 11 →
      M'.getMem (a' + BitVec.ofNat 64 o + BitVec.ofNat 64 q) = M.getMem (a + BitVec.ofNat 64 o + BitVec.ofNat 64 q) :=
    fun o q j h1 h2 h3 => by rw [e a' o q ha' h1, e a o q ha h1, h2]; exact hw j h3
  have hv : ∀ o, o + 24 ≤ 88 → o % 8 = 0 →
      ∀ q ∈ [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len],
      M'.getMem (a' + BitVec.ofNat 64 o + BitVec.ofNat 64 q) = M.getMem (a + BitVec.ofNat 64 o + BitVec.ofNat 64 q) :=
    fun o ho h8 q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
        GenF.Layouts.Vec.len] at hq
      rcases hq with rfl | rfl | rfl
      · exact w o 0 (o / 8) (by omega) (by omega) (by omega)
      · exact w o 8 (o / 8 + 1) (by omega) (by omega) (by omega)
      · exact w o 16 (o / 8 + 2) (by omega) (by omega) (by omega)
  obtain ⟨bm, bp, bw, ⟨hv0, hv1⟩, hm, hp, hwt, rfl⟩ := h
  refine ⟨bm, bp, bw, ⟨?_, ?_⟩, EVecAtH.move hm (hv 0 (by decide) (by decide)) fun b hb => hb' b (by simp [hb]),
    EVecAtH.move hp (hv 24 (by decide) (by decide)) fun b hb => hb' b (by simp [hb]),
    EVecAtH.move hwt (hv 48 (by decide) (by decide)) fun b hb => hb' b (by simp [hb]), rfl⟩
  · rw [w 72 0 9 (by decide) (by decide) (by decide)]; exact hv0
  · rw [w 72 8 10 (by decide) (by decide) (by decide)]; exact hv1

/-- The heap's blocks permuted. -/
theorem Heap.perm {X : Ctx} {bs bs' : List Hole} {δ : Nat} {M : MachineState} (h : Heap X bs δ M)
    (hp : bs.Perm bs') : Heap X bs' δ M := by
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := h
  exact ⟨⟨g, BytecodeNew.AllocAt.perm hat (hp.append_right _), hhi⟩, hp.nodup_iff.1 hnd,
    fun b hb => hbs b (hp.mem_iff.2 hb), hlv⟩

/-! ## The layer call's write set -/

/-- **What a layer call entered at `sp` writes**: a step's (the blocks `lv` in use), its result's slot
`[sp + 0x5c0, sp + 0x618)`, the transcript. -/
def VW (X : Ctx) (lv : List Hole) (a : Word) : Prop :=
  StepW X.env lv X.sp a ∨ (X.sp.toNat + 0x5c0 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x618) ∨ TrOut X.tr a

/-- `verify_layer`'s write set at the call is `VW`. -/
theorem vw_of {X : Ctx} (G : Geo X) {lv : List Hole} {regs : Reg → Word} {m : MachineState} {a : Word}
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x5c0) (h11 : regs .x11 = X.tr)
    (h : HeapW X.env lv [] VerifyLayer.VlOut regs m a) : VW X lv a := by
  have t := G.at (o := 0x5c0) (by norm_num)
  rcases h with h | (⟨h1, h3⟩ | h) | h | h
  · exact .inl (.inl (by rw [h2] at h; exact h))
  · rw [h10, t] at h1 h3; exact .inr (.inl ⟨h1, by simp only [GenF.Layouts.ResultKeccakClaim.byteSize] at h3; omega⟩)
  · rw [h11] at h; exact .inr (.inr h)
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))

/-- **`Fr` kept** by a layer call. -/
theorem vw_fr {X : Ctx} (G : Geo X) {lv : List Hole} (hlv : ∀ b ∈ X.live, b ∈ lv) {r r' : Reg → Word}
    {M M' : MachineState} (hFr : Fr X r M) (hk : FrameW (VW X lv) M M') (hc : M'.code = M.code)
    (h2 : r' .x2 = X.sp) : Fr X r' M' := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have htr := tr_ge G
  refine Fr.keep_gen G hFr hk (fun a ha => ?_) hc h2
  rcases ha with h | ⟨h1, h3⟩ | ⟨h1, h3⟩
  · exact stepW_fr G (h.mono hlv (le_refl _))
  · exact ⟨.inl ⟨by omega, show a.toNat < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega),
      .inr (by omega)⟩
  · simp only [GenF.Layouts.Transcript.byteSize] at h3
    exact ⟨.inr (.inl (.inr ⟨h1, by simp only [GenF.Layouts.Transcript.byteSize]; exact h3⟩)), .inr (by omega),
      .inr (by omega)⟩

/-- A frame slot outside the result's slot is outside `VW`. -/
theorem vw_slot {X : Ctx} (G : Geo X) {lv : List Hole} {o : Nat} (ho : o < 0xa50) (h : o + 8 ≤ 0x5c0 ∨ 0x618 ≤ o) :
    ¬ VW X lv (X.at_ o) := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have htr := tr_ge G
  have t := G.at (o := o) ho
  rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · rcases h with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
    · omega
    · exact h.elim
    · omega
    · omega
  · omega
  · simp only [GenF.Layouts.Transcript.byteSize] at h2; omega

/-- The words of a block in use, of `lv`, in the heap, are outside `VW`. -/
theorem vw_blk {X : Ctx} (G : Geo X) {lv : List Hole} {c : Hole} (hc : c ∈ lv)
    (hb : X.env.alloc.bottom ≤ c.addr ∧ c.addr + c.size ≤ X.env.alloc.top) (x : Word) (h1 : c.addr ≤ x.toNat)
    (h2 : x.toNat < c.addr + c.size) : ¬ VW X lv x := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have htr := tr_ge G
  rintro (h | ⟨h3, h4⟩ | ⟨h3, h4⟩)
  · rcases h with ⟨h3, h4⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
    · omega
    · exact h.elim
    · omega
    · exact h5 ⟨c, hc, List.not_mem_nil, h1, by simp only [Hole.stop]; omega⟩
  · omega
  · simp only [GenF.Layouts.Transcript.byteSize] at h4; omega

/-- **The heap after a layer call returned a value**: its new blocks `bufs` before the cut's. -/
theorem heap_call {X : Ctx} (G : Geo X) {bs bufs : List Hole} {δ D : Nat} {M m1 : MachineState} {h' : LHeap}
    {live' : List Hole} (hH : Heap X bs δ M) (hA' : AllocAt X.env.alloc m1 h' live')
    (hr : PostRel (bs ++ X.live) [] (X.τ + δ) D live') (hp : live'.Perm (bufs ++ (bs ++ X.live)))
    (hfr : ∀ b ∈ bufs, b ∉ bs ++ X.live) (h8 : ∀ b ∈ bufs, b.addr % 8 = 0)
    (hk : FrameW (VW X (bs ++ X.live)) M m1) : Heap X (bufs ++ bs) (δ + D) m1 := by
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
      exact ⟨fun h => hnl (List.mem_append_right _ h), by have := hr.2 c hc' hnl; omega, h8 c hc⟩
    · obtain ⟨h1, h2, h3⟩ := hown c hc
      exact ⟨h1, by omega, h3⟩
  · have hbl : b ∈ bs ++ X.live := List.mem_append_right _ hb
    have hbh := block_heap hat hbl
    unfold Hole.Mem at ha
    simp only [Hole.stop] at ha
    rw [hk a (vw_blk G hbl ⟨hbh.1, hbh.2.1⟩ a ha.1 ha.2)]
    exact hlv b hb a (by unfold Hole.Mem; simp only [Hole.stop]; exact ha)

/-- **The heap after a layer call failed**: the cut's blocks, the bound raised by the call's drift. -/
theorem heap_call_none {X : Ctx} (G : Geo X) {bs : List Hole} {δ D : Nat} {M m1 : MachineState} {h' : LHeap}
    {live' : List Hole} (hH : Heap X bs δ M) (hA' : AllocAt X.env.alloc m1 h' live')
    (hr : PostRel (bs ++ X.live) [] (X.τ + δ) D live') (hp : live'.Perm (bs ++ X.live))
    (hk : FrameW (VW X (bs ++ X.live)) M m1) : Heap X bs (δ + D) m1 := by
  have h := heap_call (bufs := []) G hH hA' hr (by simpa using hp) (by simp) (by simp) hk
  simpa using h

/-! ## Stores to the frame -/

/-- **Frame slots `[lo, hi)`** (below the saved registers). -/
def FW (X : Ctx) (lo hi : Nat) (a : Word) : Prop := X.sp.toNat + lo ≤ a.toNat ∧ a.toNat < X.sp.toNat + hi

theorem fw_fr {X : Ctx} (G : Geo X) {lo hi : Nat} (hh : hi ≤ 0x9e8) {r r' : Reg → Word} {M M' : MachineState}
    (hFr : Fr X r M) (hk : FrameW (FW X lo hi) M M') (hc : M'.code = M.code) (h2 : r' .x2 = X.sp) : Fr X r' M' := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  refine Fr.keep_gen G hFr hk (fun a ⟨h1, h3⟩ => ?_) hc h2
  exact ⟨.inl ⟨by omega, show a.toNat < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega), .inr (by omega)⟩

theorem fw_slot {X : Ctx} (G : Geo X) {lo hi o : Nat} (ho : o < 0xa50) (h : o + 8 ≤ lo ∨ hi ≤ o) :
    ¬ FW X lo hi (X.at_ o) := by
  have t := G.at (o := o) ho
  unfold FW; omega

theorem fw_blk {X : Ctx} (G : Geo X) {lo hi : Nat} {c : Hole}
    (hb : X.env.alloc.bottom ≤ c.addr ∧ c.addr + c.size ≤ X.env.alloc.top) (x : Word) (h1 : c.addr ≤ x.toNat)
    (h2 : x.toNat < c.addr + c.size) : ¬ FW X lo hi x := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  unfold FW; omega

theorem fw_tr {X : Ctx} (G : Geo X) {lo hi : Nat} (hh : hi ≤ 0x9e8) {t : Model.TState} {M M' : MachineState}
    (hT : Tr X t M) (hk : FrameW (FW X lo hi) M M') : Tr X t M' := by
  have hsp := G.sp
  have hlo := G.lo
  exact tr_keep G hT hk fun a ⟨h1, h3⟩ => ⟨by omega, by omega⟩

theorem fw_heap {X : Ctx} (G : Geo X) {lo hi : Nat} (_hh : hi ≤ 0x9e8) {bs : List Hole} {δ : Nat}
    {M M' : MachineState} (hH : Heap X bs δ M) (hk : FrameW (FW X lo hi) M M') : Heap X bs δ M' := by
  obtain ⟨⟨g, hat, hhi⟩, hnd, hown, hlv⟩ := hH
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  refine ⟨⟨g, allocAt_frame hat hk fun a ⟨h1, h3⟩ => keepA_out hat.1 ⟨.inr (by omega), .inr (by omega)⟩, hhi⟩,
    hnd, hown, fun b hb a ha => ?_⟩
  have hbh := block_heap hat (List.mem_append_right _ hb)
  unfold Hole.Mem at ha
  simp only [Hole.stop] at ha
  rw [hk a (fw_blk G ⟨hbh.1, hbh.2.1⟩ a ha.1 ha.2)]
  exact hlv b hb a (by unfold Hole.Mem; simp only [Hole.stop]; exact ha)

theorem fw488' {X : Ctx} (G : Geo X) (M : MachineState) (v0 v1 : Word) :
    FrameW (FW X 0xe8 0x128) M (st488 X M v0 v1) := fun a ha => fw488 G M v0 v1 a fun h => ha h

/-! ## Part F: labels 488 to 509, the first claim and `verify_layer` at step 0 -/

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

/-- **Label 510, `verify_layer` at step 0 returned**: the first claim at `0xd0` (`bF`), what `Lp` keeps; where
the Model has a value, its claim in the result's slot `0x5c0` (`bC`, new), the transcript at its state; where it has
none, `Err`'s niche there, the Model's `none` without a panic. -/
def P510 (X : Ctx) (V : Vals) (t4 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF, Fr X r M ∧ Sh X M ∧ Sres X M ∧ Sin X M ∧ SegB X M bS ∧ InstH X M ∧
    M.getMem (X.at_ 0x80) = (Model.limbs V.c).1 ∧ r .x20 = (Model.limbs V.c).2 ∧
    EVecAtH M (X.at_ 0xb8) (V.lanes.map Model.limbs) bL ∧ KeccakClaimAtH M (X.at_ 0xd0) (V.first X) bF ∧
    M.getMem (X.at_ 0x70) = M.getMem (X.at_ 0x108) ∧ M.getMem (X.at_ 0x100) = 1600#64 ∧ Run4 X V t4 ∧
    Cont X (kBody X.shape X.inst (V.first X) V.c) (vkBodyFail X.shape (V.first X) V.c) t4 ∧
    r .x22 = X.tr ∧ r .x23 = allocA ∧ r .x24 = 12#64 ∧ r .x27 = M.getMem (X.at_ 0xc0) ∧
    match (Model.verifyLayerRust X.shape 0 (V.first X)).run t4 with
    | some (c', t') => ∃ bC, Heap X (bC ++ bF ++ bL ++ bS) (vkSL 1 X.ls) M ∧ Tr X t' M ∧
        M.getMem (X.at_ 0x5c0) ≠ errTag ∧ KeccakClaimAtH M (X.at_ 0x5c0) c' bC
    | none => Heap X (bF ++ bL ++ bS) (vkP X.ls) M ∧ M.getMem (X.at_ 0x5c0) = errTag ∧
        ¬ VerifyLayer.vlFail X.shape 0 (V.first X) t4

/-- The shapes' `require` and the first claim's shape, from the run to label 488. -/
theorem Run4.facts {X : Ctx} (G : Geo X) {V : Vals} {t4 : Model.TState} (h : Run4 X V t4) :
    ReqOk X ∧ Sized X.ls (V.first X) := by
  obtain ⟨t3, ⟨t2, hR2, -⟩, -⟩ := h
  have hq : ReqOk X := hR2.choose_spec.1.1
  exact ⟨hq, sized_vkFirst hq (seg_length (Ctx.depth12 ⟨G.x2, G.pre⟩) hR2)⟩

/-- **A claim kept** where its eleven words and its blocks' words are. -/
theorem claim_keep' {X : Ctx} (G : Geo X) {W : Word → Prop} {M M' : MachineState} {o : Nat} {c : KeccakClaim}
    {bs : List Hole} (h : KeccakClaimAtH M (X.at_ o) c bs) (ho : o + 88 ≤ 0xa50) (hf : FrameW W M M')
    (hw : ∀ j, j < 11 → ¬ W (X.at_ (o + 8 * j)))
    (hb : ∀ b ∈ bs, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.stop → ¬ W x) : KeccakClaimAtH M' (X.at_ o) c bs := by
  have hsp := G.sp
  have hhi := G.hi
  have t := G.at (o := o) (by omega)
  refine claim_move h (by omega) (by omega) (fun j hj => ?_) fun b hb' y h1 h2 => hf y (hb b hb' y h1 h2)
  have e : X.at_ o + BitVec.ofNat 64 (8 * j) = X.at_ (o + 8 * j) := Drops.at_add o (8 * j)
  rw [e]; exact hf _ (hw j hj)

/-- `verify_layer`'s budget at the first call: `vlP` at `log_steps` and the first point's length. -/
theorem vlPR488 {X : Ctx} (G : Geo X) {V : Vals} {M : MachineState} {bP : List Hole} {regs : Reg → Word}
    {v0 v1 : Word} (hsz : Sized X.ls (V.first X)) (h88 : M.getMem (X.at_ 0x88) = BitVec.ofNat 64 X.ls)
    (hEVP : EVecAtH M (X.at_ 0xa0) ((V.first X).point.map Model.limbs) bP)
    (h12 : regs .x12 = M.getMem (X.at_ 0x88)) (h15 : regs .x15 = X.at_ 0xd0) :
    VerifyLayer.vlPR regs (st488 X M v0 v1) = VerifyLayer.vlP X.ls (X.ls - 3) := by
  unfold VerifyLayer.vlPR
  have hlt : X.ls < 2 ^ 64 := (X.regs .x12).isLt
  have e1 : (regs .x12).toNat = X.ls := by rw [h12, h88, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have e2 : regs .x15 + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.point + GenF.Layouts.Vec.len) = X.at_ 0xf8 := by
    rw [h15]; exact Drops.at_add 0xd0 40
  have rd := (st488_rd G M v0 v1).2.2.1
  obtain ⟨cap, ptr, buf, ebs, -, -, hlen, -⟩ := hEVP
  have hlen' : M.getMem (X.at_ 0xb0) = BitVec.ofNat 64 (V.first X).point.length := by
    rw [← Drops.at_add 0xa0 16]; simpa only [GenF.Layouts.Vec.len, List.length_map] using hlen
  rw [e1, e2, rd, hlen', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hsz.1; omega), hsz.1]

/-- **Label 510 from `verify_layer`'s return**: label 488's state, the stores, the callee's frame, heap post and
Model post. -/
theorem post488 {X : Ctx} (G : Geo X) {V : Vals} {t4 : Model.TState} {r r' regs : Reg → Word}
    {M m1 : MachineState} {bS bP bL bW bMu : List Hole} {v0 v1 : Word} {h' : LHeap} {live' : List Hole}
    (hFr : Fr X r M) (hH : Heap X (bMu ++ bW ++ bL ++ bP ++ bS) (vkS488 X.ls) M) (hR4 : Run4 X V t4)
    (hTr : Tr X t4 M) (hK : Cont X (kBody X.shape X.inst (V.first X) V.c) (vkBodyFail X.shape (V.first X) V.c) t4)
    (hSh : Sh X M) (hSres : Sres X M) (hSin : Sin X M) (hSegB : SegB X M bS)
    (s80 : M.getMem (X.at_ 0x80) = (Model.limbs V.c).1)
    (hEVL : EVecAtH M (X.at_ 0xb8) (V.lanes.map Model.limbs) bL)
    (hcl : KeccakClaimAtH (st488 X M v0 v1) (X.at_ 0xd0) (V.first X) (bMu ++ bP ++ bW))
    (h27 : r .x27 = M.getMem (X.at_ 0xc0))
    (hk : FrameW (VW X (bMu ++ bW ++ bL ++ bP ++ bS ++ X.live)) (st488 X M v0 v1) m1)
    (hc : m1.code = (st488 X M v0 v1).code) (hA' : AllocAt X.env.alloc m1 h' live')
    (hr : PostRel (bMu ++ bW ++ bL ++ bP ++ bS ++ X.live) [] (X.τ + vkS488 X.ls) (VerifyLayer.vlP X.ls (X.ls - 3))
      live')
    (hm : VerifyLayer.VlPost X.env t4 X.bs X.shape 0 (V.first X) (bMu ++ bW ++ bL ++ bP ++ bS ++ X.live) []
      (X.τ + vkS488 X.ls) regs (st488 X M v0 v1) r' m1 live')
    (hx10 : regs .x10 = X.at_ 0x5c0) (hx11 : regs .x11 = X.tr)
    (h2 : r' .x2 = X.sp) (h20 : r' .x20 = (Model.limbs V.c).2) (h22 : r' .x22 = X.tr) (h23 : r' .x23 = allocA)
    (h24 : r' .x24 = 12#64) (h27' : r' .x27 = r .x27) : P510 X V t4 r' m1 := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hf1 := fw488' G M v0 v1
  have hH2 : Heap X (bMu ++ bW ++ bL ++ bP ++ bS) (vkS488 X.ls) (st488 X M v0 v1) :=
    fw_heap G (by norm_num) hH hf1
  obtain ⟨⟨g, hat, -⟩, -, -, -⟩ := hH
  have hc1 : (st488 X M v0 v1).code = M.code := by simp only [st488, MachineState.code_setMem]
  have hFr2 : Fr X r (st488 X M v0 v1) := fw_fr G (by norm_num) hFr hf1 hc1 hFr.2.1
  have hFr' : Fr X r' m1 := vw_fr G (fun b hb => List.mem_append_right _ hb) hFr2 hk hc h2
  have hbh : ∀ c ∈ bMu ++ bW ++ bL ++ bP ++ bS ++ X.live,
      X.env.alloc.bottom ≤ c.addr ∧ c.addr + c.size ≤ X.env.alloc.top := fun c hc =>
    ⟨(block_heap hat hc).1, (block_heap hat hc).2.1⟩
  -- the slots outside `[0xe8, 0x128)` and the result's slot
  have sk : ∀ o, o < 0xa50 → o + 8 ≤ 0xe8 ∨ (0x128 ≤ o ∧ o + 8 ≤ 0x5c0) →
      m1.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho h => by
      rw [hk _ (vw_slot G ho (by omega)), hf1 _ (fw_slot G ho (by omega))]
  have rd := st488_rd G M v0 v1
  have k108 : m1.getMem (X.at_ 0x108) = M.getMem (X.at_ 0x70) := by
    rw [hk _ (vw_slot G (by norm_num) (by omega))]; exact rd.2.2.2.2.1
  have k100 : m1.getMem (X.at_ 0x100) = 1600#64 := by
    rw [hk _ (vw_slot G (by norm_num) (by omega))]; exact rd.2.2.2.1
  -- the blocks of the cut, through the stores and the call
  have nB : ∀ c ∈ bMu ++ bW ++ bL ++ bP ++ bS ++ X.live, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.addr + c.size →
      m1.getMem x = M.getMem x :=
    fun c hc x h1 h2 => by rw [hk x (vw_blk G hc (hbh c hc) x h1 h2), hf1 x (fw_blk G (hbh c hc) x h1 h2)]
  have hEVL' : EVecAtH m1 (X.at_ 0xb8) (V.lanes.map Model.limbs) bL := by
    refine EVecAtH.move hEVL (fun o ho => ?_) fun c hc y h1 h2 => nB c (by simp [hc]) y h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
      GenF.Layouts.Vec.len] at ho
    rcases ho with rfl | rfl | rfl <;> rw [Drops.at_add] <;> exact sk _ (by norm_num) (by omega)
  have hsub : ∀ c ∈ bMu ++ bP ++ bW, c ∈ bMu ++ bW ++ bL ++ bP ++ bS ++ X.live := fun c hc => by
    simp only [List.mem_append] at hc ⊢
    rcases hc with (h | h) | h <;> simp only [h, true_or, or_true]
  have hcl' : KeccakClaimAtH m1 (X.at_ 0xd0) (V.first X) (bMu ++ bP ++ bW) :=
    claim_keep' G hcl (by norm_num) hk (fun j hj => vw_slot G (by omega) (by omega))
      fun c hc x h1 h2 => vw_blk G (hsub c hc) (hbh c (hsub c hc)) x h1 (by simpa only [Hole.stop] using h2)
  obtain ⟨sh0, sh1⟩ := hSh
  obtain ⟨s60, s48⟩ := hSres
  obtain ⟨s50, s88⟩ := hSin
  obtain ⟨hBS, s58, s78⟩ := hSegB
  have hTr2 : Tr X t4 (st488 X M v0 v1) := fw_tr G (by norm_num) hTr hf1
  have e1 : vkSL 1 X.ls = vkS488 X.ls + VerifyLayer.vlP X.ls (X.ls - 3) := vkSL_succ (s := 0) X.ls (by norm_num)
  have e2 := vkSL_le 1 X.ls
  refine ⟨bS, bL, bMu ++ bP ++ bW, hFr', ⟨(sk 0x90 (by norm_num) (by omega)).trans sh0,
    (sk 0x98 (by norm_num) (by omega)).trans sh1⟩, ⟨(sk 0x60 (by norm_num) (by omega)).trans s60,
    (sk 0x48 (by norm_num) (by omega)).trans s48⟩, ⟨(sk 0x50 (by norm_num) (by omega)).trans s50,
    (sk 0x88 (by norm_num) (by omega)).trans s88⟩, ⟨by rw [sk 0x68 (by norm_num) (by omega)]; exact hBS,
    (sk 0x58 (by norm_num) (by omega)).trans s58, (sk 0x78 (by norm_num) (by omega)).trans s78⟩,
    instH_of G hFr'.2.2.2.1, (sk 0x80 (by norm_num) (by omega)).trans s80, h20, hEVL', hcl',
    by rw [sk 0x70 (by norm_num) (by omega), k108], k100, hR4, hK, h22, h23, h24,
    by rw [h27', h27, sk 0xc0 (by norm_num) (by omega)], ?_⟩
  unfold VerifyLayer.VlPost at hm
  rw [hx10, hx11] at hm
  have hpm : ∀ bufs : List Hole,
      (bufs ++ (bMu ++ bW ++ bL ++ bP ++ bS)).Perm (bufs ++ (bMu ++ bP ++ bW) ++ bL ++ bS) :=
    fun bufs => List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega
  rcases hrun : (Model.verifyLayerRust X.shape 0 (V.first X)).run t4 with _ | ⟨c', t'⟩ <;> rw [hrun] at hm
  · obtain ⟨h0, hp, hnf⟩ := hm
    refine ⟨((heap_call_none G hH2 hA' hr hp hk).perm (by simpa using hpm [])).mono (by omega), h0, hnf⟩
  · obtain ⟨h0, ⟨bufs, hp, hfr, hcl2, h8⟩, hT', hq'⟩ := hm
    refine ⟨bufs, ?_, ⟨hT', hq'.trans hTr2.2⟩, h0, by
      simpa only [GenF.Layouts.ResultKeccakClaim.Ok.f0, BitVec.add_zero] using hcl2⟩
    rw [e1]; exact (heap_call G hH2 hA' hr hp hfr h8 hk).perm (hpm bufs)

/-- `log_steps` is `instance`'s length, a slice in a window. -/
theorem ls_le {X : Ctx} (G : Geo X) (hq : ReqOk X) : X.ls ≤ 0x10000000 := by
  obtain ⟨-, -, -, -, -, ⟨⟨-, -, hw⟩, -⟩, -⟩ := G.pre
  obtain ⟨hl, -, h4⟩ := hq
  rcases hw with h0 | ⟨-, hw, -⟩
  · rw [h0] at hl; simp at hl; omega
  · rw [inWindow_iff] at hw
    simp only [GenF.Layouts.E.byteSize, hl] at hw
    omega

/-- **`n` bytes of the frame from `sp + o` are readable** by a callee at `sp`. -/
theorem readOk_frame {X : Ctx} (G : Geo X) {o k : Nat} (h8 : o % 8 = 0) (hk8 : k % 8 = 0) (hk : o + k ≤ 0xa50)
    (hk0 : 0 < k)
    (hW : WindowsH X.env X.top X.m) : ReadOk X.env X.sp (X.at_ o) k := by
  have hsp := G.sp
  have hlo := G.lo
  have hhi := G.hi
  have hal := G.al
  have hsl := hW.stackLimit_ge
  have t := G.at (o := o) (by omega)
  refine .inr ⟨(inWindow_iff (w := _)).2 (.inr ⟨?_, ?_⟩), .inr (by omega)⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

set_option rv_sym.heap true in
/-- **Labels 488 to 509**: the first claim's header stored, `verify_layer` at step 0; to its return (`P510`). -/
theorem b488 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t4 : Model.TState}
    {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    (hC : C488 X V t4 r M) (k : ∀ r' M', P510 X V t4 r' M' → AtO p i Q ret X.top rest 1020 r' M') :
    AtO p i Q ret X.top rest 976 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨bS, bP, bL, bW, bMu, hFr, hH, hR4, hTr, hK, hSh, hSres, hSin, hSegB, hIn, s80, h20, hEVP, hEVL, hBW, hESW,
    hEVMu, ⟨h8, h9⟩, h22, h23, h24, h27⟩ := hC
  have hH0 := hH
  obtain ⟨⟨g, hat, hhi⟩, -, hown, -⟩ := hH
  have hp := F.hp
  have hL := F.hL
  have hV := F.hV
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hroom : X.env.stackLimit.toNat + 0xa50 + n.verifyLayer ≤ X.top.toNat := F.room _ (by simp [Needs.all])
  have h2 : r .x2 = X.sp := hFr.2.1
  have hl := X.env.layout
  have hal := F.al
  have h88 : M.getMem (X.at_ 0x88) = BitVec.ofNat 64 X.ls := hSin.2
  obtain ⟨hq, hsz⟩ := Run4.facts G hR4
  have hlsb := ls_le G hq
  have hd : X.shape = ⟨X.ls, 12⟩ := shape_eq (Ctx.depth12 ⟨G.x2, G.pre⟩)
  have hsub : ∀ c ∈ bMu ++ bP ++ bW, c ∈ bMu ++ bW ++ bL ++ bP ++ bS ++ X.live := fun c hc => by
    simp only [List.mem_append] at hc ⊢
    rcases hc with (h | h) | h <;> simp only [h, true_or, or_true]
  have hcl := fun (_ : True) => first_at G hat hsub hEVP hBW hESW hEVMu hsz.2.2
  have hf1 := fw488' G M (Model.limbs (V.first X).value).1 (Model.limbs (V.first X).value).2
  have hts : True → TranscSlotPre X.env (bMu ++ bW ++ bL ++ bP ++ bS ++ X.live) X.bs X.sp X.tr (X.sp + 1472#64) 88 t4
      (st488 X M (Model.limbs (V.first X).value).1 (Model.limbs (V.first X).value).2) := fun _ =>
    tslotK G (fw_tr G (by norm_num) hTr hf1)
    (live := bMu ++ bW ++ bL ++ bP ++ bS ++ X.live) (fun b hb => List.mem_append_right _ hb) (off := 0x5c0) (n := 88)
    (by norm_num) (by norm_num) (by norm_num)
  have hH2 := fun (_ : True) => fw_heap G (by norm_num) hH0 hf1
  have htsM : True → TranscSlotPre X.env (bMu ++ bW ++ bL ++ bP ++ bS ++ X.live) X.bs X.sp X.tr (X.sp + 1472#64) 88
      t4 M := fun _ => tslotK G hTr
    (live := bMu ++ bW ++ bL ++ bP ++ bS ++ X.live) (fun b hb => List.mem_append_right _ hb) (off := 0x5c0) (n := 88)
    (by norm_num) (by norm_num) (by norm_num)
  have hFr2 := fun (_ : True) => fw_fr G (by norm_num) hFr hf1 (by simp only [st488, MachineState.code_setMem])
    hFr.2.1
  have hro := fun (_ : True) => readOk_frame G (o := 0xd0) (k := 88) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hwin
  have hPR := fun (regs : Reg → Word) (h12 : regs .x12 = M.getMem (X.at_ 0x88)) (h15 : regs .x15 = X.at_ 0xd0) =>
    vlPR488 G (v0 := (Model.limbs (V.first X).value).1) (v1 := (Model.limbs (V.first X).value).2) hsz h88 hEVP h12 h15
  have htsA : True →
      (X.sp + 1472#64).toNat + GenF.Layouts.ResultKeccakClaim.byteSize ≤ (M.getMem (X.tr + 328#64)).toNat ∨
      (M.getMem (X.tr + 328#64)).toNat + GenF.Layouts.Proof.byteSize ≤ (X.sp + 1472#64).toNat := fun _ =>
    (htsM trivial).2.2.2.2.2.2.2.2.1
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h20 (And.intro h22 (And.intro h23
    (And.intro h24 h27))))))
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hTr : True → Tr X t4 M := fun _ => hTr
  replace hat : True → AllocAt X.env.alloc M g (bMu ++ bW ++ bL ++ bP ++ bS ++ X.live) := fun _ => hat
  replace hH0 : True → Heap X (bMu ++ bW ++ bL ++ bP ++ bS) (vkS488 X.ls) M := fun _ => hH0
  replace hIn : True → InstH X M := fun _ => hIn
  replace hEVP : True → EVecAtH M (X.at_ 0xa0) ((V.first X).point.map Model.limbs) bP := fun _ => hEVP
  replace hEVL : True → EVecAtH M (X.at_ 0xb8) (V.lanes.map Model.limbs) bL := fun _ => hEVL
  replace hEVMu : True → EVecAtH M (X.at_ 0xd0) ((V.first X).mu.map Model.limbs) bMu := fun _ => hEVMu
  replace hESW : True → ES M (M.getMem (X.at_ 0x70)) (V.first X).weights := fun _ => hESW
  replace hBW : True → BufH (M.getMem (X.at_ 0x70)) 25600 bW := fun _ => hBW
  replace hf1 := fun (_ : True) => hf1
  replace hown := fun (_ : True) => hown
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1020] with [hL] using [hV t4 X.bs X.shape 0 (V.first X) (bMu ++ bP ++ bW)
    (bMu ++ bW ++ bL ++ bP ++ bS ++ X.live) [] (X.τ + vkS488 X.ls)]
  rotate_right
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    rw [hPR _ (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)] at hr
    exact k _ _ (post488 (G trivial) (hFr trivial) (hH0 trivial) hR4 (hTr trivial) hK hSh hSres hSin hSegB s80
      (hEVL trivial) (hcl trivial) h27 (fun x hx => hret1_14 x fun hw => hx (vw_of (G trivial)
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]) hw))
      hret1_17 hA' hr hm (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) ((Tactic.rf_get_x27 ..).trans h27.symm))
  rotate_right
  · intro fr st r' m' hs hacc
    rw [hPR _ (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)] at hs
    exact hst fr st r' m' ⟨hs.1, stop_layer0 (G trivial) hq hK hs.2⟩ hacc
  · have h := (hFr2 trivial).2.2.2.2.1
    with_reducible exact h
  · have h := (htsM trivial).1
    with_reducible exact h
  · have h := (hts trivial).2.1.1
    with_reducible exact h
  · simpa only [ReadOk, proofAddr, GenF.Layouts.Transcript.proof] using (htsM trivial).2.1.2.2.1
  · have h := (htsM trivial).2.1.2.2.2
    with_reducible exact h
  · exact (htsM trivial).2.2.1
  · have h := (htsM trivial).2.2.2.1
    unfold proofAddr at h
    exact h
  · exact (htsM trivial).2.2.2.2.2.2.1
  · exact htsA trivial
  · have h := (htsM trivial).2.2.2.2.2.2.2.2.2
    with_reducible exact h
  · exact hro trivial
  · have t : (X.sp + 208#64).toNat = X.sp.toNat + 208 := (G trivial).at (by omega)
    have := (G trivial).hi
    have := (G trivial).sp
    simp only [GenF.Layouts.KeccakClaim.byteSize]
    exact .inl ⟨by omega, by omega⟩
  · have h := hcl trivial
    unfold KeccakClaimAtH Ctx.at_ at h
    with_reducible exact h
  · intro b hb
    exact ((hH0 trivial).2.2.1 b (by
      simp only [List.mem_append] at hb ⊢
      rcases hb with (h | h) | h <;> simp only [h, true_or, or_true])).2.2
  · intro b hb
    obtain ⟨h1, h2, -⟩ := allocAt_block (hat trivial) (hsub b hb)
    have hok := X.env.alloc_ok
    unfold AllocEnv.Ok at hok
    have hst := X.env.stat_le_stack
    have hl := X.env.layout
    have := tr_ge (G trivial)
    have := (G trivial).sp
    have := (G trivial).lo
    have := (G trivial).hi
    unfold Apart
    left
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [hd]
    exact h88
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [hd]
  · rw [hd]; exact (by decide : (12 : Nat) ≤ 24)
  · rw [hd]; exact (by decide : 0 < (12 : Nat))
  · rw [hd]; exact hq.2.2
  · have := hsz.1
    rw [hd]; dsimp only; omega
  · have := hsz.1
    have := hq.2.2
    rw [hd]; dsimp only; omega
  · exact hsz.2.2
  · obtain ⟨⟨h, ha, hh⟩, -⟩ := hH2 trivial
    refine ⟨h, ?_, fun b hb => absurd hb List.not_mem_nil, hh⟩
    with_reducible exact ha

/-! ## Part F: labels 510 to 540, the first layer's result -/

/-- `Err`'s niche as the code builds it. -/
theorem errTag_eq : errTag = 18446744073709551615#64 := by
  simp only [errTag, GenF.Layouts.ResultKeccakOpenings.Err.tag]

/-- **The memory after labels 523 to 534**: the result's eleven words copied from `0x5c0` to `0x128`. -/
abbrev st510a (X : Ctx) (M : MachineState) : MachineState :=
  ((((((((((M.setMem (X.sp + 360#64) (M.getMem (X.sp + 1536#64))).setMem (X.sp + 368#64)
    (M.getMem (X.sp + 1544#64))).setMem (X.sp + 376#64) (M.getMem (X.sp + 1552#64))).setMem (X.sp + 328#64)
    (M.getMem (X.sp + 1504#64))).setMem (X.sp + 336#64) (M.getMem (X.sp + 1512#64))).setMem (X.sp + 344#64)
    (M.getMem (X.sp + 1520#64))).setMem (X.sp + 352#64) (M.getMem (X.sp + 1528#64))).setMem (X.sp + 296#64)
    (M.getMem (X.sp + 1472#64))).setMem (X.sp + 304#64) (M.getMem (X.sp + 1480#64))).setMem (X.sp + 312#64)
    (M.getMem (X.sp + 1488#64))).setMem (X.sp + 320#64) (M.getMem (X.sp + 1496#64))

theorem fw510 {X : Ctx} (G : Geo X) (M : MachineState) : FrameW (FW X 0x128 0x180) M (st510a X M) := by
  intro a ha
  unfold FW at ha
  have n : ∀ o, 0x128 ≤ o → o < 0x180 → a ≠ X.sp + BitVec.ofNat 64 o := fun o h1 h2 =>
    ne_toNat (by rw [G.fr (by omega)]; omega)
  simp only [st510a]
  rw [MachineState.getMem_setMem_ne (n 320 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 312 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 304 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 296 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 352 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 344 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 336 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 328 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 376 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 368 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 360 (by norm_num) (by norm_num))]

theorem fw40 {X : Ctx} (G : Geo X) (M : MachineState) (v : Word) :
    FrameW (FW X 0x40 0x48) M (M.setMem (X.sp + 64#64) v) := by
  intro a ha
  unfold FW at ha
  exact MachineState.getMem_setMem_ne (ne_toNat (by rw [G.fr (o := 64) (by omega)]; omega))

theorem st510_rd {X : Ctx} (G : Geo X) (M : MachineState) (j : Nat) (hj : j < 11) :
    (st510a X M).getMem (X.at_ 0x128 + BitVec.ofNat 64 (8 * j)) = M.getMem (X.at_ 0x5c0 + BitVec.ofNat 64 (8 * j)) := by
  rw [Drops.at_add, Drops.at_add]
  simp only [st510a, Ctx.at_]
  interval_cases j <;> simp (disch := exact spne G (by norm_num) (by norm_num) (by decide)) only
    [Nat.reduceMul, Nat.reduceAdd, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]

/-- **Label 564 from label 510's `Ok`**: the result's claim moved to `0x128`, `x20` stored at `0x40`. -/
theorem post510 {X : Ctx} (G : Geo X) {V : Vals} {t4 t' : Model.TState} {c' : KeccakClaim} {r r' : Reg → Word}
    {M : MachineState} {bS bL bF bC : List Hole}
    (hFr : Fr X r M) (hSh : Sh X M) (hSres : Sres X M) (hSin : Sin X M) (hSegB : SegB X M bS)
    (s80 : M.getMem (X.at_ 0x80) = (Model.limbs V.c).1)
    (hEVL : EVecAtH M (X.at_ 0xb8) (V.lanes.map Model.limbs) bL)
    (hcF : KeccakClaimAtH M (X.at_ 0xd0) (V.first X) bF)
    (s70 : M.getMem (X.at_ 0x70) = M.getMem (X.at_ 0x108)) (s100 : M.getMem (X.at_ 0x100) = 1600#64)
    (hR4 : Run4 X V t4)
    (hK : Cont X (kBody X.shape X.inst (V.first X) V.c) (vkBodyFail X.shape (V.first X) V.c) t4)
    (h27 : r .x27 = M.getMem (X.at_ 0xc0))
    (hrun : (Model.verifyLayerRust X.shape 0 (V.first X)).run t4 = some (c', t'))
    (hH : Heap X (bC ++ bF ++ bL ++ bS) (vkSL 1 X.ls) M) (hT : Tr X t' M)
    (hcC : KeccakClaimAtH M (X.at_ 0x5c0) c' bC)
    (h2 : r' .x2 = X.sp) (h18 : r' .x18 = 1#64) (h8 : r' .x8 = M.getMem (X.sp + 1480#64))
    (h26 : r' .x26 = M.getMem (X.sp + 1472#64)) (h19 : r' .x19 = X.sp + 320#64) (h21 : r' .x21 = X.sp + 1496#64)
    (h22 : r' .x22 = X.tr) (h23 : r' .x23 = allocA) (h24 : r' .x24 = 12#64) (h27' : r' .x27 = r .x27) :
    C564 X { V with cl := c' } 1 t' r' ((st510a X M).setMem (X.sp + 64#64) (Model.limbs V.c).2) := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have f1 := fw510 G M
  have f2 := fw40 G (st510a X M) (Model.limbs V.c).2
  have hc1 : (st510a X M).code = M.code := by simp only [st510a, MachineState.code_setMem]
  have hc2 : ((st510a X M).setMem (X.sp + 64#64) (Model.limbs V.c).2).code = (st510a X M).code :=
    MachineState.code_setMem ..
  have hFr' := fw_fr G (by norm_num) (fw_fr G (by norm_num) hFr f1 hc1 hFr.2.1) f2 hc2 h2
  obtain ⟨⟨g, hat, -⟩, -, -, -⟩ := id hH
  have hH' := fw_heap G (by norm_num) (fw_heap G (by norm_num) hH f1) f2
  have hT' := fw_tr G (by norm_num) (fw_tr G (by norm_num) hT f1) f2
  have hbh : ∀ c ∈ bC ++ bF ++ bL ++ bS ++ X.live,
      X.env.alloc.bottom ≤ c.addr ∧ c.addr + c.size ≤ X.env.alloc.top := fun c hc =>
    ⟨(block_heap hat hc).1, (block_heap hat hc).2.1⟩
  have sk : ∀ o, o < 0xa50 → o + 8 ≤ 0x40 ∨ (0x48 ≤ o ∧ o + 8 ≤ 0x128) ∨ 0x180 ≤ o →
      ((st510a X M).setMem (X.sp + 64#64) (Model.limbs V.c).2).getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho h => by rw [f2 _ (fw_slot G ho (by omega)), f1 _ (fw_slot G ho (by omega))]
  have nB : ∀ c ∈ bC ++ bF ++ bL ++ bS ++ X.live, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.addr + c.size →
      ((st510a X M).setMem (X.sp + 64#64) (Model.limbs V.c).2).getMem x = M.getMem x :=
    fun c hc x h1 h2 => by rw [f2 x (fw_blk G (hbh c hc) x h1 h2), f1 x (fw_blk G (hbh c hc) x h1 h2)]
  have hEVL' : EVecAtH ((st510a X M).setMem (X.sp + 64#64) (Model.limbs V.c).2) (X.at_ 0xb8)
      (V.lanes.map Model.limbs) bL := by
    refine EVecAtH.move hEVL (fun o ho => ?_) fun c hc y h1 h2 => nB c (by simp [hc]) y h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
      GenF.Layouts.Vec.len] at ho
    rcases ho with rfl | rfl | rfl <;> rw [Drops.at_add] <;> exact sk _ (by norm_num) (by omega)
  have hcF' := claim_move (a' := X.at_ 0xd0) hcF (by have := G.at (o := 0xd0) (by omega); have := G.hi; omega)
    (by have := G.at (o := 0xd0) (by omega); have := G.hi; omega)
    (fun j hj => by rw [Drops.at_add, sk _ (by omega) (by omega)])
    fun c hc y h1 h2 => nB c (by simp [hc]) y h1 (by simpa only [Hole.stop] using h2)
  have hcC' := claim_move (a' := X.at_ 0x128) hcC (by have := G.at (o := 0x5c0) (by omega); have := G.hi; omega)
    (by have := G.at (o := 0x128) (by omega); have := G.hi; omega)
    (fun j hj => by
      rw [Drops.at_add 0x128, f2 _ (fw_slot G (by omega) (by omega)), ← Drops.at_add 0x128]
      exact st510_rd G M j hj)
    fun c hc y h1 h2 => nB c (by simp [hc]) y h1 (by simpa only [Hole.stop] using h2)
  have r128 : ((st510a X M).setMem (X.sp + 64#64) (Model.limbs V.c).2).getMem (X.at_ 0x128) =
      M.getMem (X.sp + 1472#64) := by
    rw [f2 _ (fw_slot G (by omega) (by omega))]
    have h := st510_rd G M 0 (by norm_num)
    rw [Drops.at_add, Drops.at_add] at h
    exact h
  have r130 : ((st510a X M).setMem (X.sp + 64#64) (Model.limbs V.c).2).getMem (X.at_ 0x130) =
      M.getMem (X.sp + 1480#64) := by
    rw [f2 _ (fw_slot G (by omega) (by omega))]
    have h := st510_rd G M 1 (by norm_num)
    rw [Drops.at_add, Drops.at_add] at h
    exact h
  have r40 : ((st510a X M).setMem (X.sp + 64#64) (Model.limbs V.c).2).getMem (X.at_ 0x40) = (Model.limbs V.c).2 :=
    MachineState.getMem_setMem_eq ..
  obtain ⟨hq, hsz⟩ := Run4.facts G hR4
  obtain ⟨sh0, sh1⟩ := hSh
  obtain ⟨s60, s48⟩ := hSres
  obtain ⟨s50, s88⟩ := hSin
  obtain ⟨hBS, s58, s78⟩ := hSegB
  refine ⟨bS, bL, bF, bC, ⟨hFr', ⟨(sk 0x90 (by norm_num) (by omega)).trans sh0,
    (sk 0x98 (by norm_num) (by omega)).trans sh1⟩, ⟨(sk 0x60 (by norm_num) (by omega)).trans s60,
    (sk 0x48 (by norm_num) (by omega)).trans s48⟩, ⟨(sk 0x50 (by norm_num) (by omega)).trans s50,
    (sk 0x88 (by norm_num) (by omega)).trans s88⟩, ⟨by rw [sk 0x68 (by norm_num) (by omega)]; exact hBS,
    (sk 0x58 (by norm_num) (by omega)).trans s58, (sk 0x78 (by norm_num) (by omega)).trans s78⟩,
    instH_of G hFr'.2.2.2.1, (sk 0x80 (by norm_num) (by omega)).trans s80, r40, hEVL', hcF',
    by rw [sk 0x70 (by norm_num) (by omega), sk 0x108 (by norm_num) (by omega)]; exact s70,
    (sk 0x100 (by norm_num) (by omega)).trans s100, sized_verifyLayer hsz hrun, h22, h23, h24,
    by rw [h27', h27, sk 0xc0 (by norm_num) (by omega)]⟩, hH', le_refl _, by norm_num, RunL.one hR4 hrun, hT',
    Cont.step564 hK hrun, hcC', h18, by rw [h8, r130], by rw [h26, r128], h19, h21⟩

set_option maxHeartbeats 432000 in -- one executor run over both arms of the niche test
set_option rv_sym.heap true in
/-- **Labels 510 to 540**: the first layer's `Ok` moved to the loop's head (564), its `Err` to label 627. -/
theorem b510 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t4 : Model.TState}
    {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hP : P510 X V t4 r M) (k1 : ∀ V' ts r' M', C564 X V' 1 ts r' M' → AtO p i Q ret X.top rest 1128 r' M')
    (k2 : ∀ r' M', E627 X r' M' → AtO p i Q ret X.top rest 1254 r' M') :
    AtO p i Q ret X.top rest 1020 r M := by
  have G := Geo.of he F hE
  subst he
  obtain ⟨bS, bL, bF, hFr, hSh, hSres, hSin, hSegB, hIn, s80, h20, hEVL, hcF, s70, s100, hR4, hK, h22, h23, h24,
    h27, hm⟩ := hP
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hFr.2.1
  have hR := And.intro h2 (And.intro h20 (And.intro h22 (And.intro h23 (And.intro h24 h27))))
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have hal := F.al
  rcases hrun : (Model.verifyLayerRust X.shape 0 (V.first X)).run t4 with _ | ⟨c', t'⟩ <;> rw [hrun] at hm
  · obtain ⟨hH, h0, hnf⟩ := hm
    have hc : M.getMem (X.sp + 1472#64) = 18446744073709551615#64 := errTag_eq ▸ h0
    have hMN := mnone_layer0 hK hrun hnf
    replace G : True → Geo X := fun _ => G
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1128, 1254] with [hL, hc]
    all_goals try exact absurd hc_1 hc_2
    exact k2 _ _ ⟨bS, bL, bF, ⟨⟨hFr.1, Tactic.rf_get_x2 .., hFr.2.2⟩, hMN, hSres.1, Tactic.rf_get_x23 ..⟩, hH,
      ⟨⟨_, hcF⟩, s70, s100⟩, ⟨_, hEVL⟩, hSegB, (Tactic.rf_get_x10 ..).trans errTag_eq.symm⟩
  · obtain ⟨bC, hH, hT, h0, hcC⟩ := hm
    have hnz : ¬ M.getMem (X.sp + 1472#64) = 18446744073709551615#64 := errTag_eq ▸ h0
    replace G : True → Geo X := fun _ => G
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1128, 1254] with [hL, hnz]
    all_goals try exact absurd hc hnz
    exact k1 _ _ _ _ (post510 (G trivial) hFr hSh hSres hSin hSegB s80 hEVL hcF s70 s100 hR4 hK h27 hrun hH hT hcC
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) ((Tactic.rf_get_x27 ..).trans h27.symm))

theorem layer0_proof : Layer0Goal env p i L n need :=
  fun _ _ _ _ _ _ _ _ he F hE hst hC k1 k2 =>
    b488 he F hE hst hC fun _ _ hP => b510 he F hE hP k1 k2

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.layer0_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.layer0_proof

end Rv64mc.ProofF.Keccak.VerifyKeccak
