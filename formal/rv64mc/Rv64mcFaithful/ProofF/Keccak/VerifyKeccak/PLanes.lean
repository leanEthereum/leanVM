/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PLanes

  **Part C of `verify_keccak`** (labels 252 to 294): the slots of label 252 and the fifth sample stored, `lanes =
  eq_kernel(&lane_point)` (`b252`, to `P264`), the samples' 80-byte buffer freed (`b264`, to `P273`), the weights'
  25,600-byte buffer allocated and the loop's registers set (`b273`, to `C294 0`), composed into `lanes_proof`.

  The stops without room (`eq_kernel`'s at label 263, the allocation's halt at 281) are the named lemmas `noRoom263`
  and `noRoom280`, the only places the budget `vkPR` is read.

  ## Main definitions

  * `st252`, `LnW`, `LnK`, `P264`, `P273`, `W273`

  ## Main results

  * `lanes_proof`: `LanesGoal`
  * `b252`, `b264`, `b273`: the three runs
  * `noRoom263`, `noRoom280`: the stops' missing room
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PPoint

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.ProofF.Keccak.VerifyLayer (LimbsIn)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

/-- The stores of labels 252 to 258: `instance`'s pointer at `0x50`, the result's at `0x60`, the segment samples'
buffer at `0x68`, its byte size at `0x58`, its length at `0x78`, the fifth sample's limbs at `w + 0x40`. -/
abbrev st252 (X : Ctx) (M : MachineState) (w s a b : Word) : MachineState :=
  ((((((M.setMem (X.sp + 80#64) X.ip).setMem (X.sp + 96#64) X.res).setMem (X.sp + 104#64) s).setMem
    (X.sp + 88#64) 16#64).setMem (X.sp + 120#64) 1#64).setMem (w + 64#64) a).setMem (w + 72#64) b

/-- **What parts C and D keep**: the Model's prefix and continuation, the transcript, the slots of label 252 on,
the segment's samples, the first point. -/
def LnK (X : Ctx) (V : Vals) (t3 : Model.TState) (bS bP : List Hole) (M : MachineState) : Prop :=
  Run3 X V t3 ∧ Tr X t3 M ∧
    Cont X (kLanes X.shape X.inst X.output V.seg V.lp) (kLanesFail X.shape X.inst X.output V.seg V.lp) t3 ∧
    Sh X M ∧ M.getMem (X.at_ 0x80) = X.op ∧ Sres X M ∧ Sin X M ∧ SegB X M bS ∧
    ES M (M.getMem (X.at_ 0x68)) V.seg ∧ EVecAtH M (X.at_ 0xa0) ((X.inst.drop 4 ++ V.seg).map Model.limbs) bP

/-- **Label 264, `lanes` made**: at `0xb8` (`bK`); the samples' buffer `bL` still at `x9`. -/
def P264 (X : Ctx) (V : Vals) (t3 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bP bL bK, Fr X r M ∧ Heap X (bK ++ bL ++ bP ++ bS) (vkS 4 X.ls) M ∧ LnK X V t3 bS bP M ∧
    EVecAtH M (X.at_ 0xb8) (V.lanes.map Model.limbs) bK ∧ BufH (r .x9) 80 bL ∧
    r .x21 = holesA ∧ r .x22 = X.tr ∧ r .x23 = allocA ∧ r .x24 = 12#64

/-- **Label 273, the samples' buffer freed.** -/
def P273 (X : Ctx) (V : Vals) (t3 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bP bK, Fr X r M ∧ Heap X (bK ++ bP ++ bS) (vkS 4 X.ls) M ∧ LnK X V t3 bS bP M ∧
    EVecAtH M (X.at_ 0xb8) (V.lanes.map Model.limbs) bK ∧
    r .x21 = holesA ∧ r .x22 = X.tr ∧ r .x23 = allocA ∧ r .x24 = 12#64

/-! ## The write sets of part C, and what they keep -/

/-- **Part C's writes past label 258**: a step's (the blocks `bs` and `live` in use), the weights' pointer's slot
`0x70`, the frame from `0xb8` (`lanes`' header, the allocation's slot) below the saved registers. -/
def LnW (X : Ctx) (bs : List Hole) (a : Word) : Prop :=
  StepW X.env (bs ++ X.live) X.sp a ∨ (X.sp.toNat + 0x70 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x78) ∨
    (X.sp.toNat + 0xb8 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x9e8)

theorem lnw_fr {X : Ctx} (G : Geo X) {bs : List Hole} {W : Word → Prop} {r r' : Reg → Word} {M M' : MachineState}
    (hFr : Fr X r M) (hk : FrameW W M M') (hW : ∀ a, W a → LnW X bs a) (hc : M'.code = M.code)
    (h2 : r' .x2 = X.sp) : Fr X r' M' := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  refine Fr.keep_gen G hFr hk (fun a ha => ?_) hc h2
  rcases hW a ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact stepW_fr G (h.mono (fun b hb => List.mem_append_right _ hb) (le_refl _))
  all_goals exact ⟨.inl ⟨by omega, show a.toNat < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega),
    .inr (by omega)⟩

theorem lnw_tr {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {bs : List Hole} {W : Word → Prop}
    {t : Model.TState} {M M' : MachineState} (hT : Tr X t M) (hk : FrameW W M M') (hW : ∀ a, W a → LnW X bs a) :
    Tr X t M' := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have htr := tr_ge G
  have hs := hT.1.sponge
  simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs
  have hs' : SpongeAt M' X.tr t.sponge := hs.keep (by simp only [Layouts.Sponge.byteSize]; omega) fun x hx => by
    have := hx.1
    refine hk x fun h => ?_
    rcases hW x h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases h with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
      · omega
      · exact h.elim
      · omega
      · omega
    · omega
    · omega
  exact tr_gen G hae hT hk (fun a h => by
    rcases hW a h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl (h.mono (fun b hb => List.mem_append_right _ hb) (by omega))
    · exact .inl (.inl ⟨by omega, by omega⟩)
    · exact .inl (.inl ⟨by omega, by omega⟩)) hs'

/-- A frame slot below `0xb8` but `0x70` is outside `LnW`. -/
theorem lnw_at {X : Ctx} (G : Geo X) {bs : List Hole} {o : Nat} (ho : o < 0xb8) (h70 : o < 0x70 ∨ 0x78 ≤ o) :
    ¬ LnW X bs (X.at_ o) := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have t := G.at (o := o) (by omega)
  rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · rcases h with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
    · omega
    · exact h.elim
    · omega
    · omega
  · omega
  · omega

/-- The words of a block in use, of `bs`, are outside `LnW`. -/
theorem lnw_blk {X : Ctx} (G : Geo X) {bs : List Hole} {c : Hole} (hc : c ∈ bs)
    (hb : X.env.alloc.bottom ≤ c.addr ∧ c.addr + c.size ≤ X.env.alloc.top) (x : Word) (h1 : c.addr ≤ x.toNat)
    (h2 : x.toNat < c.addr + c.size) : ¬ LnW X bs x := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  rintro (h | ⟨h3, h4⟩ | ⟨h3, h4⟩)
  · rcases h with ⟨h3, h4⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
    · omega
    · exact h.elim
    · omega
    · exact h5 ⟨c, List.mem_append_left _ hc, List.not_mem_nil, h1, by simp only [Hole.stop]; omega⟩
  · omega
  · omega

theorem ln_at_add {X : Ctx} (o k : Nat) : X.at_ o + BitVec.ofNat 64 k = X.at_ (o + k) := by
  unfold Ctx.at_; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

theorem slot_keep {X : Ctx} (G : Geo X) {bs : List Hole} {W : Word → Prop} {M M' : MachineState}
    (hk : FrameW W M M') (hW : ∀ a, W a → LnW X bs a) {o : Nat} (ho : o < 0xb8) (h70 : o < 0x70 ∨ 0x78 ≤ o) :
    M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
  hk _ fun h => lnw_at G ho h70 (hW _ h)

/-- **`LnK` kept by a change in `LnW`**, the segment's samples and the first point in `bs`. -/
theorem lnk_keep {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {V : Vals} {t3 : Model.TState}
    {bS bP bs : List Hole} {W : Word → Prop} {M M' : MachineState} (hK : LnK X V t3 bS bP M)
    (hsub : ∀ c ∈ bP ++ bS, c ∈ bs)
    (hb : ∀ c ∈ bP ++ bS, X.env.alloc.bottom ≤ c.addr ∧ c.addr + c.size ≤ X.env.alloc.top)
    (hk : FrameW W M M') (hW : ∀ a, W a → LnW X bs a) : LnK X V t3 bS bP M' := by
  obtain ⟨hR3, hT, hC, ⟨sh0, sh1⟩, s80, ⟨s60, s48⟩, ⟨s50, s88⟩, ⟨hB, s58, s78⟩, hES, hEV⟩ := hK
  have sk := fun o (ho : o < 0xb8) (h70 : o < 0x70 ∨ 0x78 ≤ o) => slot_keep G hk hW ho h70
  have nB : ∀ c ∈ bP ++ bS, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.addr + c.size → ¬ W x :=
    fun c hc x h1 h2 h => lnw_blk G (hsub c hc) (hb c hc) x h1 h2 (hW x h)
  refine ⟨hR3, lnw_tr G hae hT hk hW, hC, ⟨(sk 0x90 (by norm_num) (by norm_num)).trans sh0,
    (sk 0x98 (by norm_num) (by norm_num)).trans sh1⟩, (sk 0x80 (by norm_num) (by norm_num)).trans s80,
    ⟨(sk 0x60 (by norm_num) (by norm_num)).trans s60, (sk 0x48 (by norm_num) (by norm_num)).trans s48⟩,
    ⟨(sk 0x50 (by norm_num) (by norm_num)).trans s50, (sk 0x88 (by norm_num) (by norm_num)).trans s88⟩,
    ⟨by rw [sk 0x68 (by norm_num) (by norm_num)]; exact hB, (sk 0x58 (by norm_num) (by norm_num)).trans s58,
      (sk 0x78 (by norm_num) (by norm_num)).trans s78⟩, ?_, ?_⟩
  · rw [sk 0x68 (by norm_num) (by norm_num)]
    refine elist_frame hES hk fun x h1 h2 => ?_
    rcases hB with ⟨h0, -⟩ | ⟨-, c, rfl, hca, hcs⟩
    · omega
    rw [alignSize_16] at hcs
    have hseg : V.seg.length = 1 := seg_length (Ctx.depth12 ⟨G.x2, G.pre⟩) hR3.choose_spec.1
    simp only [List.length_map] at h2
    exact nB c (by simp) x (by omega) (by omega)
  · refine hEV.keep hk ⟨?_, ?_, ?_⟩ fun c hc => nB c (by simp [hc])
    all_goals
      rw [ln_at_add]
      exact fun h => lnw_at G (by norm_num [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len])
        (by norm_num [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]) (hW _ h)

/-! ## Labels 252 to 263: the stores, `eq_kernel` -/

/-- The words the stores of labels 252 to 258 change: the slots `0x50` to `0x78`, the samples' buffer from byte 64. -/
def W252 (X : Ctx) (w a : Word) : Prop :=
  (X.sp.toNat + 80 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 128) ∨ (w.toNat + 64 ≤ a.toNat ∧ a.toNat < w.toNat + 80)

theorem fw252 {X : Ctx} (G : Geo X) (M : MachineState) {w : Word} (s a b : Word) (hw : w.toNat + 80 < 2 ^ 64) :
    FrameW (W252 X w) M (st252 X M w s a b) := by
  have f : ∀ o, 80 ≤ o → o < 128 → W252 X w (X.sp + BitVec.ofNat 64 o) := fun o h1 h2 => by
    have := G.fr (o := o) (by omega); exact .inl ⟨by omega, by omega⟩
  have e : ∀ k, k < 80 → (w + BitVec.ofNat 64 k).toNat = w.toNat + k := fun k hk =>
    Rv64mc.toNat_add_ofNat (by omega)
  exact (((((((FrameW.refl _ M).setMem (f 80 (by norm_num) (by norm_num))).setMem
    (f 96 (by norm_num) (by norm_num))).setMem (f 104 (by norm_num) (by norm_num))).setMem
    (f 88 (by norm_num) (by norm_num))).setMem (f 120 (by norm_num) (by norm_num))).setMem
    (.inr ⟨by rw [e 64 (by norm_num)], by rw [e 64 (by norm_num)]; omega⟩)).setMem
    (.inr ⟨by rw [e 72 (by norm_num)]; omega, by rw [e 72 (by norm_num)]; omega⟩)

/-- The slots the stores of labels 252 to 256 write, read back. -/
theorem st252_rd {X : Ctx} (G : Geo X) (M : MachineState) {w : Word} (s a b : Word)
    (hw : w.toNat + 80 ≤ X.sp.toNat) :
    (st252 X M w s a b).getMem (X.at_ 0x50) = X.ip ∧ (st252 X M w s a b).getMem (X.at_ 0x60) = X.res ∧
    (st252 X M w s a b).getMem (X.at_ 0x68) = s ∧ (st252 X M w s a b).getMem (X.at_ 0x58) = 16#64 ∧
    (st252 X M w s a b).getMem (X.at_ 0x78) = 1#64 := by
  have nf : ∀ o o', o < 0xa50 → o' < 0xa50 → o ≠ o' →
      X.sp + BitVec.ofNat 64 o ≠ X.sp + BitVec.ofNat 64 o' :=
    fun o o' h1 h2 h3 => ne_toNat (by rw [G.fr h1, G.fr h2]; omega)
  have nw : ∀ o k, o < 0xa50 → k < 80 → X.sp + BitVec.ofNat 64 o ≠ w + BitVec.ofNat 64 k :=
    fun o k h1 h2 => ne_toNat (by rw [G.fr h1, Rv64mc.toNat_add_ofNat (by have := G.hi; omega)]; omega)
  simp only [st252, Ctx.at_]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals repeat (first
    | rw [MachineState.getMem_setMem_eq]
    | rw [MachineState.getMem_setMem_ne (nw _ 72 (by norm_num) (by norm_num))]
    | rw [MachineState.getMem_setMem_ne (nw _ 64 (by norm_num) (by norm_num))]
    | rw [MachineState.getMem_setMem_ne (nf _ _ (by norm_num) (by norm_num) (by norm_num))])

/-- A slot the stores of labels 252 to 258 miss. -/
theorem st252_other {X : Ctx} (G : Geo X) (M : MachineState) {w : Word} (s a b : Word)
    (hw : w.toNat + 80 ≤ X.sp.toNat) {o : Nat} (ho : o < 0xa50) (h : o < 80 ∨ 128 ≤ o) :
    (st252 X M w s a b).getMem (X.at_ o) = M.getMem (X.at_ o) :=
  fw252 G M s a b (by have := G.hi; omega) _ fun h' => by
    have := G.at ho
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem nw252 {X : Ctx} (G : Geo X) {w : Word} (hw : w.toNat + 80 ≤ X.sp.toNat) {o : Nat} (ho : o < 0xa50)
    (h : 128 ≤ o) : ¬ W252 X w (X.at_ o) := fun hx => by
  have := G.at ho
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem lp5 : ∀ l : List E, l.length = 5 → l = l.take 4 ++ [l.getD 4 0]
  | [_, _, _, _, _], _ => rfl

/-- **The five samples** at the buffer after the stores. -/
theorem el252 {X : Ctx} (G : Geo X) {M : MachineState} {w : Word} (s : Word) {lp : List E} {a b : Word}
    (hw : w.toNat + 80 ≤ X.sp.toNat) (hE : ES M w (lp.take 4)) (hl : LimbsIn a b (lp.getD 4 0))
    (hlen : lp.length = 5) : ES (st252 X M w s a b) w lp := by
  have hhi := G.hi
  have hsp := G.sp
  have e64 : (w + 64#64).toNat = w.toNat + 64 := Rv64mc.toNat_add_ofNat (by omega)
  have e72 : (w + 72#64).toNat = w.toNat + 72 := Rv64mc.toNat_add_ofNat (by omega)
  have h4 : (lp.take 4).length = 4 := by rw [List.length_take, hlen]; rfl
  rw [lp5 lp hlen]
  refine es_append (elist_frame hE (fw252 G M s a b (by omega)) fun x h1 h2 hx => ?_) (fun k hk => ?_)
    (by rw [h4]; simp only [List.length_singleton]; omega)
  · simp only [List.length_map, h4] at h2
    rcases hx with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · simp only [List.length_singleton] at hk
    obtain rfl : k = 0 := by omega
    rw [h4]
    have e0 : w + BitVec.ofNat 64 (16 * (4 + 0)) + BitVec.ofNat 64 GenF.Layouts.E.c0 = w + 64#64 :=
      BitVec.eq_of_toNat_eq (by simp only [GenF.Layouts.E.c0, BitVec.add_zero])
    have e1 : w + BitVec.ofNat 64 (16 * (4 + 0)) + BitVec.ofNat 64 GenF.Layouts.E.c1 = w + 72#64 :=
      BitVec.eq_of_toNat_eq (by
        simp only [GenF.Layouts.E.c1]
        rw [Rv64mc.toNat_add_ofNat (by rw [Rv64mc.toNat_add_ofNat (by omega)]; omega),
          Rv64mc.toNat_add_ofNat (by omega), e72])
    simp only [EAtH, List.getElem_singleton, e0, e1, st252]
    have n10 : w + 64#64 ≠ w + 72#64 := ne_toNat (by omega)
    exact ⟨by rw [MachineState.getMem_setMem_ne n10, MachineState.getMem_setMem_eq, hl.1],
      by rw [MachineState.getMem_setMem_eq, hl.2]⟩

/-- **No room for `eq_kernel`** (the stop at label 263). -/
theorem noRoom263 {X : Ctx} (G : Geo X) (h : ReqOk X)
    (hnr : ¬ Room X.env.alloc (X.τ + vkS252 X.ls) (eqKernelP 5)) : ¬ Room X.env.alloc X.τ (vkPR X.regs X.m) := by
  intro hr
  apply hnr
  have hP := vkS_le 4 X.ls
  rw [vkS_succ] at hP
  unfold Room at hr ⊢
  rw [vkPR_eq G h] at hr
  simp only [charges, List.getD_eq_getElem?_getD] at hP
  simp at hP
  have e1 : vkS252 X.ls = vkS 3 X.ls := rfl
  have e2 : ekP 5 = eqKernelP 5 := rfl
  omega

/-- **The allocator and the samples' buffer** after the stores of labels 252 to 258, as `eq_kernel` reads them. -/
theorem pre252 {X : Ctx} (G : Geo X) {M : MachineState} {g : LHeap} {bl : Hole} {lv : List Hole} {w : Word}
    (s a b : Word) (hat : AllocAt X.env.alloc M g lv) (hbm : bl ∈ lv) (hba : bl.addr = w.toNat)
    (hbs : bl.size = 80) :
    AllocAt X.env.alloc (st252 X M w s a b) g lv ∧
      ∀ x : Word, w.toNat ≤ x.toNat → x.toNat < w.toNat + 16 * 5 →
        ¬ MayWriteH X.env.stackLimit X.env.alloc lv [] X.sp (fun _ => False) x := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hbh := block_heap hat hbm
  refine ⟨allocAt_frame hat (fw252 G M s a b (by omega)) fun x h => ?_, fun x h1 h2 h => ?_⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact keepA_out hat.1 ⟨.inr (by omega), .inr (by omega)⟩
    · exact keepA_live hat.1 (by omega) hbm ⟨by omega, by simp only [Hole.stop]; omega⟩
  · rcases h with ⟨h3, h4⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
    · omega
    · exact h
    · omega
    · exact h5 ⟨bl, hbm, List.not_mem_nil, by omega, by simp only [Hole.stop]; omega⟩

/-- **Label 264, `lanes` made**, from label 252's state, the stores and `eq_kernel`'s frame and post. -/
theorem post252 {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {V : Vals} {t3 : Model.TState}
    {r r' : Reg → Word} {M m1 : MachineState} {bS bP bL : List Hole} {s a b : Word} {g h' : LHeap}
    {live' : List Hole} {Out : Word → Prop}
    (hFr : Fr X r M) (hH : Heap X (bL ++ bP ++ bS) (vkS252 X.ls) M)
    (hat : AllocAt X.env.alloc M g (bL ++ bP ++ bS ++ X.live)) (hhi : g.list.hi ≤ X.τ + vkS252 X.ls)
    (hR3 : Run3 X V t3) (hTr : Tr X t3 M)
    (hK : Cont X (kLanes X.shape X.inst X.output V.seg V.lp) (kLanesFail X.shape X.inst X.output V.seg V.lp) t3)
    (hSh : Sh X M) (s80 : M.getMem (X.at_ 0x80) = X.op) (s88 : M.getMem (X.at_ 0x88) = BitVec.ofNat 64 X.ls)
    (s48 : M.getMem (X.at_ 0x48) = BitVec.ofNat 64 (X.ls - 4))
    (hEV : EVecAtH M (X.at_ 0xa0) ((X.inst.drop 4 ++ V.seg).map Model.limbs) bP)
    (hBL : BufH (r .x9) 80 bL) (hB20 : BufH s 16 bS) (hES : ES M s V.seg)
    (hO : ∀ x, Out x → X.sp.toNat + 184 ≤ x.toNat ∧ x.toNat < X.sp.toNat + 208)
    (hk : ∀ x, ¬ MayWriteH X.env.stackLimit X.env.alloc (bL ++ bP ++ bS ++ X.live) [] X.sp Out x →
      m1.getMem x = (st252 X M (r .x9) s a b).getMem x)
    (hc1 : m1.code = (st252 X M (r .x9) s a b).code) (hA' : AllocAt X.env.alloc m1 h' live')
    (hr : PostRel (bL ++ bP ++ bS ++ X.live) [] (X.τ + vkS252 X.ls) (eqKernelD V.lp.length) live')
    (hm : ∃ bufs, FreshBufs (bL ++ bP ++ bS ++ X.live) [] bufs live' ∧
      EVecAtH m1 (X.at_ 0xb8) ((Model.eqKernelRust V.lp).map Model.limbs) bufs)
    (h2 : r' .x2 = X.sp) (h9 : r' .x9 = r .x9) (h21 : r' .x21 = holesA) (h22 : r' .x22 = X.tr)
    (h23 : r' .x23 = allocA) (h24 : r' .x24 = 12#64) : P264 X V t3 r' m1 := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have htr := tr_ge G
  obtain ⟨-, hnd, hown, -⟩ := hH
  rcases hBL with ⟨h0, -⟩ | ⟨-, bl, rfl, hba, hbs⟩
  · omega
  rw [align80] at hbs
  have hbm : bl ∈ [bl] ++ bP ++ bS ++ X.live := by simp
  have hbh := block_heap hat hbm
  have hbl : bl ∉ X.live := (hown bl (by simp)).1
  have hn1 : bl ∉ bP ++ bS := by
    have := hnd
    simp only [List.cons_append, List.append_assoc, List.nodup_cons] at this
    exact this.1
  have hdl : ∀ c ∈ bP ++ bS ++ X.live, bl.stop ≤ c.addr ∨ c.stop ≤ bl.addr := by
    intro c hc
    have hcm : c ∈ [bl] ++ bP ++ bS ++ X.live := by
      simp only [List.mem_append] at hc ⊢
      rcases hc with (h | h) | h
      · exact .inl (.inl (.inr h))
      · exact .inl (.inr h)
      · exact .inr h
    refine at_disj hat hbm hcm fun e => ?_
    rw [e] at hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hn1 hc
    · exact hbl hc
  have hhb : ∀ c ∈ [bl] ++ bP ++ bS ++ X.live,
      X.env.alloc.bottom ≤ c.addr ∧ c.addr + c.size ≤ X.env.alloc.top :=
    fun c hc => ⟨(block_heap hat hc).1, (block_heap hat hc).2.1⟩
  have hw : (r .x9).toNat + 80 ≤ X.sp.toNat := by omega
  have hf1 : FrameW (W252 X (r .x9)) M (st252 X M (r .x9) s a b) := fw252 G M s a b (by omega)
  have hf2 : FrameW (LnW X ([bl] ++ bP ++ bS)) (st252 X M (r .x9) s a b) m1 := fun x hx => hk x fun hmw => hx (by
    rcases hmw with h | h | h | ⟨h1, h2, h3⟩
    · exact .inl (.inl h)
    · have := hO x h; exact .inr (.inr ⟨by omega, by omega⟩)
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (StepW.free h1 h2 fun c hc hm => h3 ⟨c, hc, List.not_mem_nil, hm⟩))
  have hcM : (st252 X M (r .x9) s a b).code = M.code := by
    simp only [st252, MachineState.code_setMem]
  have nL : ∀ x : Word, (r .x9).toNat + 64 ≤ x.toNat → x.toNat < (r .x9).toNat + 80 → ∀ c ∈ X.live,
      ¬ c.Mem x.toNat := fun x h1 h2 c hc hm => by
    have := hdl c (by simp [hc])
    simp only [Hole.Mem, Hole.stop] at hm this
    omega
  have hFr1 : Fr X r (st252 X M (r .x9) s a b) := Fr.keep_gen G hFr hf1 (fun x hx => by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨.inl ⟨by omega, show x.toNat < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega),
        .inr (by omega)⟩
    · exact stepW_fr G (StepW.free (by omega) (by omega) (nL x h1 h2))) hcM hFr.2.1
  have hFr' : Fr X r' m1 := lnw_fr G hFr1 hf2 (fun _ h => h) hc1 h2
  have hs := hTr.1.sponge
  simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs
  have hs1 : SpongeAt (st252 X M (r .x9) s a b) X.tr t3.sponge :=
    hs.keep (by simp only [Layouts.Sponge.byteSize]; omega) fun x hx => by
    have := hx.1
    exact hf1 x fun h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hTr1 : Tr X t3 (st252 X M (r .x9) s a b) := tr_gen G hae hTr hf1 (fun x hx => by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl (.inl ⟨by omega, by omega⟩)
    · exact .inl (StepW.free (by omega) (by omega) (nL x h1 h2))) hs1
  have rd := st252_rd G M s a b hw
  have sk : ∀ o, o < 0xa50 → (o < 80 ∨ 128 ≤ o) →
      (st252 X M (r .x9) s a b).getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho h => st252_other G M s a b hw ho h
  have hseg : V.seg.length = 1 := seg_length (Ctx.depth12 ⟨G.x2, G.pre⟩) hR3.choose_spec.1
  have hES1 : ES (st252 X M (r .x9) s a b) s V.seg := by
    refine elist_frame hES hf1 fun x h1 h2 hx => ?_
    rcases hB20 with ⟨h0, -⟩ | ⟨-, c, rfl, hca, hcs⟩
    · omega
    rw [alignSize_16] at hcs
    simp only [List.length_map, hseg] at h2
    have hd := hdl c (by simp)
    have hb := hhb c (by simp)
    simp only [Hole.stop] at hd
    rcases hx with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  have hEV1 : EVecAtH (st252 X M (r .x9) s a b) (X.at_ 0xa0) ((X.inst.drop 4 ++ V.seg).map Model.limbs) bP := by
    refine hEV.keep hf1 ⟨?_, ?_, ?_⟩ fun c hc x h1 h2 hx => ?_
    rotate_right
    · have hd := hdl c (by simp [hc])
      have hb := hhb c (by simp [hc])
      simp only [Hole.stop] at hd
      rcases hx with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    all_goals
      rw [ln_at_add]
      exact nw252 G hw (by norm_num [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len])
        (by norm_num [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len])
  have hK1 : LnK X V t3 bS bP (st252 X M (r .x9) s a b) :=
    ⟨hR3, hTr1, hK, ⟨(sk 0x90 (by norm_num) (by norm_num)).trans hSh.1,
    (sk 0x98 (by norm_num) (by norm_num)).trans hSh.2⟩, (sk 0x80 (by norm_num) (by norm_num)).trans s80,
    ⟨rd.2.1, (sk 0x48 (by norm_num) (by norm_num)).trans s48⟩,
    ⟨rd.1, (sk 0x88 (by norm_num) (by norm_num)).trans s88⟩,
    ⟨by rw [rd.2.2.1]; exact hB20, rd.2.2.2.1, rd.2.2.2.2⟩, by rw [rd.2.2.1]; exact hES1, hEV1⟩
  have hs1 : ∀ c ∈ bP ++ bS, c ∈ [bl] ++ bP ++ bS := fun c hc => by
    rw [List.append_assoc]; exact List.mem_append_right _ hc
  have hK2 :=
    lnk_keep G hae hK1 hs1 (fun c hc => hhb c (List.mem_append_left _ (hs1 c hc))) hf2 (fun _ h => h)
  obtain ⟨bufs, ⟨hp, hfr⟩, hEVK⟩ := hm
  rw [List.diff_nil] at hp
  have hp' : live'.Perm (bufs ++ [bl] ++ bP ++ bS ++ X.live) := by simpa only [List.append_assoc] using hp
  have hat1 : AllocAt X.env.alloc (st252 X M (r .x9) s a b) g ([bl] ++ bP ++ bS ++ X.live) :=
    (pre252 G s a b hat hbm hba hbs).1
  have hbt : X.env.alloc.bottom ≤ X.env.alloc.top := by omega
  have hhi2 : h'.list.hi ≤ X.τ + vkS252 X.ls + eqKernelD V.lp.length := by
    by_cases hroom : X.τ + vkS252 X.ls + eqKernelD V.lp.length ≤ X.env.alloc.top
    · exact PostRel.hi_le hat1.1 hhi hA'.1 hr hroom
        (le_trans (by have := GhostOk.bottom_le_hi hat1.1 hbt; have := hat1.1.1; omega) hhi)
    · have h1 := hA'.1.2.2.1.hi_le_top
      have h2 := hA'.1.2.1
      omega
  have hlp : V.lp.length = 5 := lp_length hR3
  have e4 : vkS 4 X.ls = vkS252 X.ls + eqKernelP 5 := by
    rw [vkS_succ]; simp only [charges, List.getD_eq_getElem?_getD]; simp
  have hDle : eqKernelD 5 ≤ eqKernelP 5 := by unfold eqKernelP; omega
  rw [hlp] at hhi2 hr
  have hnd' := hp'.nodup_iff.1 (canon_nodup hA'.1.2.2.1)
  refine ⟨bS, bP, [bl], bufs, hFr', ⟨⟨h', BytecodeNew.AllocAt.perm hA' hp', by omega⟩,
    (List.nodup_append.1 hnd').1, fun c hc => ?_, live_keep G hFr'.2.2.2.1⟩, hK2, hEVK, ?_, h21, h22, h23, h24⟩
  · have hmem : c ∈ bufs ∨ c ∈ [bl] ++ bP ++ bS := by
      simp only [List.append_assoc, List.mem_append] at hc ⊢; exact hc
    rcases hmem with hc | hc
    · have hc' : c ∈ live' := hp.mem_iff.2 (List.mem_append_left _ hc)
      have hnl : c ∉ [bl] ++ bP ++ bS ++ X.live := by
        rcases hfr c hc with h | h
        · exact h
        · simp at h
      exact ⟨fun h => hnl (List.mem_append_right _ h), by have := hr.2 c hc' hnl; omega,
        (block_heap hA' hc').2.2⟩
    · obtain ⟨h1, h2, h3⟩ := hown c hc
      exact ⟨h1, by omega, h3⟩
  · rw [h9]; exact .inr ⟨by decide, bl, rfl, hba, by rw [hbs, align80]⟩

set_option rv_sym.heap true in
theorem b252 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t3 : Model.TState}
    {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    (hC : C252 X V t3 r M) (k : ∀ r' M', P264 X V t3 r' M' → AtO p i Q ret X.top rest 528 r' M') :
    AtO p i Q ret X.top rest 504 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨bS, bP, bL, hFr, hH, hR3, hTr, hK, hSh, s80, s88, s48, hIn, hOut, hEV, hBL, hE9, hL5, h18, h19, h20, hES,
    h21, h22, h23, h24, h25, h26⟩ := hC
  have hH0 := hH
  obtain ⟨⟨g, hat, hhi⟩, -, -, -⟩ := hH
  have hp := F.hp
  have hL := F.hL
  have hEK := F.hE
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
  have hroom : X.env.stackLimit.toNat + 0xa50 + n.eqKernel ≤ X.top.toNat := F.room _ (by simp [Needs.all])
  have h2 : r .x2 = X.sp := hFr.2.1
  have hR := And.intro h2 (And.intro h26 (And.intro h25 (And.intro h19 h18)))
  have hl := X.env.layout
  have hal := F.al
  have hb9 : X.env.alloc.bottom ≤ (r .x9).toNat ∧ (r .x9).toNat + 80 ≤ X.env.alloc.top ∧
      (r .x9).toNat % 8 = 0 := by
    rcases hBL with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · omega
    rw [align80] at hbs
    have := block_heap hat (b := b) (by simp)
    omega
  have hlp : V.lp.length = 5 := lp_length hR3
  have hq : ReqOk X := hR3.choose_spec.1.choose_spec.1.1
  have hw : (r .x9).toNat + 80 ≤ X.sp.toNat := by have := X.env.layout; omega
  have hel := fun (_ : True) => el252 G (r .x20) hw hE9 hL5 hlp
  obtain ⟨bl, hbl1, hba, hbs⟩ : ∃ bl, bL = [bl] ∧ bl.addr = (r .x9).toNat ∧ bl.size = 80 := by
    rcases hBL with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · exact absurd h0 (by decide)
    exact ⟨b, rfl, hba, by rw [hbs, align80]⟩
  have hpre := fun (_ : True) => pre252 G (r .x20) (r .x10) (r .x11) hat (by rw [hbl1]; simp) hba hbs
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hTr : True → Tr X t3 M := fun _ => hTr
  replace hat : True → AllocAt X.env.alloc M g (bL ++ bP ++ bS ++ X.live) := fun _ => hat
  replace hH0 : True → Heap X (bL ++ bP ++ bS) (vkS252 X.ls) M := fun _ => hH0
  replace hES : True → ES M (r .x20) V.seg := fun _ => hES
  replace hIn : True → InstH X M := fun _ => hIn
  replace hOut : True → OutH X M := fun _ => hOut
  replace hEV : True → EVecAtH M (X.at_ 0xa0) ((X.inst.drop 4 ++ V.seg).map Model.limbs) bP := fun _ => hEV
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [528] with [hL] using [hEK V.lp (bL ++ bP ++ bS ++ X.live) [] (X.τ + vkS252 X.ls)]
  · left
    rw [(G trivial).fr (o := 184) (by norm_num)]
    simp only [GenF.Layouts.Vec.byteSize]
    have := (G trivial).hi
    omega
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [hlp]
  · exact (hel trivial).1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    exact (hel trivial).2
  · right
    refine ⟨hb9.2.2, ?_, .inl ?_⟩
    · rw [inWindow_iff]; simp only [GenF.Layouts.E.byteSize, hlp]; omega
    · simp only [GenF.Layouts.E.byteSize, hlp]; omega
  · intro x h1 h2
    exact (hpre trivial).2 x h1 (by simp only [GenF.Layouts.E.byteSize, hlp] at h2; omega)
  · right; right
    rw [(G trivial).fr (o := 184) (by norm_num)]
    simp only [GenF.Layouts.E.byteSize, hlp]
    omega
  · exact ⟨g, (hpre trivial).1, by simp, hhi⟩
  · intro fr st r' m' hs hacc
    rw [hlp] at hs
    exact hst fr st r' m' ⟨hs.1, .inl (noRoom263 (G trivial) hq hs.2)⟩ hacc
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    simp only [EqKernelPost, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hm
    have t184 : (X.sp + 184#64).toNat = X.sp.toNat + 184 := (G trivial).fr (o := 184) (by norm_num)
    exact k _ _ (post252 (G trivial) hae (hFr trivial) (hH0 trivial) (hat trivial) hhi hR3 (hTr trivial) hK hSh
      s80 s88 s48 (hEV trivial) hBL h20 (hES trivial)
      (Out := fun x => (X.sp + 184#64).toNat ≤ x.toNat ∧
        x.toNat < (X.sp + 184#64).toNat + GenF.Layouts.Vec.byteSize)
      (fun x hx => by rw [t184] at hx; simp only [GenF.Layouts.Vec.byteSize] at hx; omega)
      (fun x hx => hret1_14 x fun hw => hx (by
        simp only [HeapW, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hw; exact hw))
      hret1_17 hA' hr hm.1 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x21 ..).trans h21)
      ((Tactic.rf_get_x22 ..).trans h22) ((Tactic.rf_get_x23 ..).trans h23) ((Tactic.rf_get_x24 ..).trans h24))

/-! ## Labels 264 to 272: the samples' buffer freed -/

/-- A frame slot is outside a step's write set at `sp`. -/
theorem stepw_at {X : Ctx} (G : Geo X) {lv : List Hole} {o : Nat} (ho : o < 0xa50) :
    ¬ StepW X.env lv X.sp (X.at_ o) := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have t := G.at ho
  rintro (⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩)
  · omega
  · exact h
  · omega
  · omega

/-- **Label 273, the samples' buffer freed**, from label 264's state, `deallocate`'s frame and post and the `used`
store. -/
theorem post264 {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {V : Vals} {t3 : Model.TState}
    {r r' : Reg → Word} {M m1 : MachineState} {bS bP bK : List Hole} {bl : Hole} {g : LHeap} {l' : HoleList}
    {used' : Nat} {v : Word}
    (hFr : Fr X r M) (hH : Heap X (bK ++ [bl] ++ bP ++ bS) (vkS 4 X.ls) M)
    (hat : AllocAt X.env.alloc M g (bl :: (bK ++ bP ++ bS ++ X.live))) (hhi : g.list.hi ≤ X.τ + vkS 4 X.ls)
    (hd : g.list.deallocate bl.addr bl.size = some l') (hK : LnK X V t3 bS bP M)
    (hEVK : EVecAtH M (X.at_ 0xb8) (V.lanes.map Model.limbs) bK)
    (hf : FrameW (StepW X.env (bK ++ bP ++ bS ++ X.live) X.sp) M m1) (hc : m1.code = M.code)
    (hA : AllocAtS X.env (m1.setMem allocA v) ⟨l', used'⟩ (bK ++ bP ++ bS ++ X.live))
    (h2 : r' .x2 = X.sp) (h21 : r' .x21 = holesA) (h22 : r' .x22 = X.tr) (h23 : r' .x23 = allocA)
    (h24 : r' .x24 = 12#64) : P273 X V t3 r' (m1.setMem allocA v) := by
  obtain ⟨-, hnd, hown, -⟩ := hH
  have hsA : StepW X.env (bK ++ bP ++ bS ++ X.live) X.sp allocA :=
    StepW.static (by rw [hae]; decide) (by rw [hae]; decide)
  have hf2 : FrameW (StepW X.env (bK ++ bP ++ bS ++ X.live) X.sp) M (m1.setMem allocA v) := hf.setMem hsA
  have hW : ∀ a, StepW X.env (bK ++ bP ++ bS ++ X.live) X.sp a → LnW X (bK ++ bP ++ bS) a := fun _ h => .inl h
  have hFr' : Fr X r' (m1.setMem allocA v) :=
    lnw_fr G hFr hf2 hW (by rw [MachineState.code_setMem, hc]) h2
  have hlv : ∀ c ∈ bK ++ bP ++ bS ++ X.live, c ∈ bl :: (bK ++ bP ++ bS ++ X.live) :=
    fun c hc => List.mem_cons_of_mem _ hc
  have hbb : ∀ c ∈ bK ++ bP ++ bS, X.env.alloc.bottom ≤ c.addr ∧ c.addr + c.size ≤ X.env.alloc.top :=
    fun c hc => let h := block_heap hat (hlv c (List.mem_append_left _ hc)); ⟨h.1, h.2.1⟩
  have hsub : ∀ c ∈ bP ++ bS, c ∈ bK ++ bP ++ bS := fun c hc => by
    rw [List.append_assoc]; exact List.mem_append_right _ hc
  have hK' := lnk_keep G hae hK hsub (fun c hc => hbb c (hsub c hc)) hf2 hW
  have hEVK' : EVecAtH (m1.setMem allocA v) (X.at_ 0xb8) (V.lanes.map Model.limbs) bK := by
    refine hEVK.keep hf2 ⟨?_, ?_, ?_⟩ fun c hc x h1 h2 hx => ?_
    rotate_right
    · have hb := hbb c (by simp [hc])
      rcases hx with ⟨h3, h4⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
      · have := X.env.layout; omega
      · exact h
      · have := X.env.stat_le_stack; have hok := X.env.alloc_ok; unfold AllocEnv.Ok at hok; omega
      · exact h5 ⟨c, by simp [hc], List.not_mem_nil, h1, by simp only [Hole.stop]; omega⟩
    all_goals
      rw [ln_at_add]
      exact stepw_at G (by norm_num [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len])
  have hnd' : (bK ++ bP ++ bS).Nodup := hnd.sublist (by
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
      (List.sublist_cons_self bl (bP ++ bS)).append_left bK)
  refine ⟨bS, bP, bK, hFr', ⟨⟨⟨l', used'⟩, hA.get, le_trans (free_hi hat.1 (List.mem_cons_self ..) hd) hhi⟩,
    hnd', fun c hc => hown c ?_, live_keep G hFr'.2.2.2.1⟩, hK', hEVK', h21, h22, h23, h24⟩
  simp only [List.mem_append, List.mem_singleton] at hc ⊢
  rcases hc with (h | h) | h
  · exact .inl (.inl (.inl h))
  · exact .inl (.inr h)
  · exact .inr h

set_option rv_sym.heap true in
theorem b264 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t3 : Model.TState}
    {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hC : P264 X V t3 r M) (k : ∀ r' M', P273 X V t3 r' M' → AtO p i Q ret X.top rest 546 r' M') :
    AtO p i Q ret X.top rest 528 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨bS, bP, bL, bK, hFr, hH, hK, hEVK, hBL, h21, h22, h23, h24⟩ := hC
  rcases hBL with ⟨h0, -⟩ | ⟨-, bl, rfl, hba, hbs⟩
  · exact absurd h0 (by decide)
  rw [align80] at hbs
  obtain ⟨⟨g, hat0, hhi⟩, -⟩ := id hH
  have hat : AllocAt X.env.alloc M g (bl :: (bK ++ bP ++ bS ++ X.live)) :=
    BytecodeNew.AllocAt.perm hat0 (by
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
      (List.perm_middle (a := bl) (l₁ := bK) (l₂ := bP ++ (bS ++ X.live))))
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := bl) (lv := bl :: (bK ++ bP ++ bS ++ X.live)) (List.mem_cons_self ..)
    (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (bl :: (bK ++ bP ++ bS ++ X.live)) := AllocAtS.intro hat
  have hp := F.hp
  have hL := F.hL
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.1
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have h2 : r .x2 = X.sp := hFr.2.1
  have hR := And.intro h2 (And.intro h21 h23)
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hH : True → Heap X (bK ++ [bl] ++ bP ++ bS) (vkS 4 X.ls) M := fun _ => hH
  replace hK : True → LnK X V t3 bS bP M := fun _ => hK
  replace hEVK : True → EVecAtH M (X.at_ 0xb8) (V.lanes.map Model.limbs) bK := fun _ => hEVK
  replace hat : True → AllocAt X.env.alloc M g (bl :: (bK ++ bP ++ bS ++ X.live)) := fun _ => hat
  clear hat0
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [546] with [hL] using [hgD]
  · rw [hae]; rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (hwin.after (hret1_19.trans hcode)).noCodeAt (by decide) (by decide)
  · exact k _ _ (post264 (G trivial) hae (hFr trivial) (hH trivial) (hat trivial) hhi hd' (hK trivial) (hEVK trivial)
      hret1_14 hret1_19 hret1_18 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x21 ..) ((Tactic.rf_get_x22 ..).trans h22)
      (Tactic.rf_get_x23 ..) ((Tactic.rf_get_x24 ..).trans h24))

/-! ## Labels 273 to 294: the weights' buffer allocated -/

theorem a25600 : alignSize 25600 = 25600 := by decide

theorem vkS5_eq (ls : Nat) : vkS 5 ls = vkS 4 ls + 25600 := by
  rw [vkS_succ]; simp only [charges, List.getD_eq_getElem?_getD]; simp [a25600]

/-- **No room for the weights** (the halt at label 281). -/
theorem noRoom280 {X : Ctx} (G : Geo X) (h : ReqOk X)
    (hnr : ¬ Room X.env.alloc (X.τ + vkS 4 X.ls) (alignSize 25600)) : ¬ Room X.env.alloc X.τ (vkPR X.regs X.m) := by
  intro hr
  apply hnr
  have hP := vkS_le 5 X.ls
  rw [vkS5_eq] at hP
  unfold Room at hr ⊢
  rw [vkPR_eq G h] at hr
  rw [a25600]
  omega

/-- **The writes of labels 273 to 293**: the allocation's (a step's and its result's slot at `0x5c0`), the weights'
pointer's slot `0x70`, the `used` store. -/
def W273 (X : Ctx) (lv : List Hole) (a : Word) : Prop :=
  StepW X.env lv X.sp a ∨ a = X.sp + 1472#64 ∨ a = X.sp + 1472#64 + 8 ∨ a = X.sp + 1472#64 + 16 ∨
    a = X.sp + 112#64 ∨ a = allocA

theorem nw273 {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {lv : List Hole} {x : Word}
    (hs : ¬ StepW X.env lv X.sp x)
    (hx : x.toNat < X.sp.toNat + 112 ∨ (X.sp.toNat + 120 ≤ x.toNat ∧ x.toNat < X.sp.toNat + 1472) ∨
      X.sp.toNat + 1496 ≤ x.toNat) (hA : x.toNat ≠ X.env.alloc.heap) : ¬ W273 X lv x := by
  obtain ⟨i1, -⟩ := imgFacts hae
  have eA : allocA.toNat = X.env.alloc.heap := by rw [i1]; rfl
  have t0 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := G.fr (o := 1472) (by norm_num)
  have t7 : (X.sp + 112#64).toNat = X.sp.toNat + 112 := G.fr (o := 112) (by norm_num)
  have hsp := G.sp
  have hlo := G.lo
  have af4 := X.env.layout
  rintro (h | h | h | h | h | h)
  · exact hs h
  all_goals have := congrArg BitVec.toNat h
  · rw [t0] at this; omega
  · rw [BitVec.toNat_add, t0] at this; have : (8 : Word).toNat = 8 := rfl; omega
  · rw [BitVec.toNat_add, t0] at this; have : (16 : Word).toNat = 16 := rfl; omega
  · rw [t7] at this; omega
  · rw [eA] at this; omega

/-- **Label 294 at `j = 0`**, from label 273's state, the allocation's frame and post and the stores of labels 282
to 293. -/
theorem mid273 {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {V : Vals} {t3 : Model.TState}
    {r r' : Reg → Word} {M m1 : MachineState} {bS bP bK : List Hole} {g g' : LHeap} {q : Nat} {w v : Word}
    (hFr : Fr X r M) (hH : Heap X (bK ++ bP ++ bS) (vkS 4 X.ls) M) (hK : LnK X V t3 bS bP M)
    (hEVK : EVecAtH M (X.at_ 0xb8) (V.lanes.map Model.limbs) bK)
    (h14 : ∀ a, ¬(StepW X.env (bK ++ bP ++ bS ++ X.live) X.sp a ∨ a = X.sp + 1472#64 ∨ a = X.sp + 1472#64 + 8 ∨
      a = X.sp + 1472#64 + 16) → m1.getMem a = M.getMem a) (hc1 : m1.code = M.code)
    (hN : AllocNew X.env g (bK ++ bP ++ bS ++ X.live) (X.τ + vkS 4 X.ls) 25600 8 q g'
      ((m1.setMem (X.sp + 112#64) w).setMem allocA v)) (hw : w.toNat = q)
    (h2 : r' .x2 = X.sp) (h9 : r' .x9 = m1.getMem (X.sp + 200#64)) (h11 : r' .x11 = 0#64)
    (h20 : r' .x20 = w + 8#64) (h21 : r' .x21 = 1#64) (h22 : r' .x22 = X.tr) (h23 : r' .x23 = allocA)
    (h24 : r' .x24 = 12#64) (h25 : r' .x25 = 1600#64) (h27 : r' .x27 = m1.getMem (X.sp + 192#64)) :
    C294 X V t3 0 r' ((m1.setMem (X.sp + 112#64) w).setMem allocA v) := by
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  have eA : allocA.toNat = X.env.alloc.heap := by rw [i1]; rfl
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have t0 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := G.fr (o := 1472) (by norm_num)
  have t7 : (X.sp + 112#64).toNat = X.sp.toNat + 112 := G.fr (o := 112) (by norm_num)
  set lv := bK ++ bP ++ bS ++ X.live with hlv
  have hsA : StepW X.env lv X.sp allocA := StepW.static (by rw [hae]; decide) (by rw [hae]; decide)
  have hk0 : FrameW (W273 X lv) M ((m1.setMem (X.sp + 112#64) w).setMem allocA v) :=
    ((FrameW.mono (fun a ha => h14 a ha) fun a h => by
      rcases h with h | h | h | h
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h)))]).setMem
      (.inr (.inr (.inr (.inr (.inl rfl)))))).setMem (.inr (.inr (.inr (.inr (.inr rfl)))))
  have hW : ∀ a, W273 X lv a → LnW X (bK ++ bP ++ bS) a := fun a h => by
    rcases h with h | h | h | h | h | h
    · exact .inl h
    all_goals have := congrArg BitVec.toNat h
    · rw [t0] at this; exact .inr (.inr ⟨by omega, by omega⟩)
    · rw [BitVec.toNat_add, t0] at this; have : (8 : Word).toNat = 8 := rfl
      exact .inr (.inr ⟨by omega, by omega⟩)
    · rw [BitVec.toNat_add, t0] at this; have : (16 : Word).toNat = 16 := rfl
      exact .inr (.inr ⟨by omega, by omega⟩)
    · rw [t7] at this; exact .inr (.inl ⟨by omega, by omega⟩)
    · rw [h]; exact .inl hsA
  have hc : ((m1.setMem (X.sp + 112#64) w).setMem allocA v).code = M.code := by
    simp only [MachineState.code_setMem]; exact hc1
  have hFr' := lnw_fr G hFr hk0 hW hc h2
  obtain ⟨⟨g0, hat, hhi⟩, hnd, hown, -⟩ := hH
  have hbb : ∀ c ∈ bK ++ bP ++ bS, X.env.alloc.bottom ≤ c.addr ∧ c.addr + c.size ≤ X.env.alloc.top :=
    fun c hc => let h := block_heap hat (List.mem_append_left _ hc); ⟨h.1, h.2.1⟩
  have hsub : ∀ c ∈ bP ++ bS, c ∈ bK ++ bP ++ bS := fun c hc => by
    rw [List.append_assoc]; exact List.mem_append_right _ hc
  have hK' := lnk_keep G hae hK hsub (fun c hc => hbb c (hsub c hc)) hk0 hW
  have hEVK' : EVecAtH ((m1.setMem (X.sp + 112#64) w).setMem allocA v) (X.at_ 0xb8)
      (V.lanes.map Model.limbs) bK := by
    refine hEVK.keep hk0 ⟨?_, ?_, ?_⟩ fun c hc x h1 h2 => ?_
    rotate_right
    · have hb := hbb c (by simp [hc])
      refine nw273 G hae (fun hx => ?_) (.inl (by omega)) (by omega)
      rcases hx with ⟨h3, h4⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
      · omega
      · exact h
      · omega
      · exact h5 ⟨c, by simp [hlv, hc], List.not_mem_nil, h1, by simp only [Hole.stop]; omega⟩
    all_goals
      rw [ln_at_add]
      refine nw273 G hae (stepw_at G (by norm_num [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
        GenF.Layouts.Vec.len])) ?_ ?_ <;>
      rw [G.at (by norm_num [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len])] <;>
      simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len] <;> omega
  have nA7 : allocA ≠ X.sp + 112#64 := ne_toNat (by rw [eA, t7]; omega)
  have r70 : ((m1.setMem (X.sp + 112#64) w).setMem allocA v).getMem (X.at_ 0x70) = w := by
    show ((m1.setMem (X.sp + 112#64) w).setMem allocA v).getMem (X.sp + 112#64) = w
    rw [MachineState.getMem_setMem_ne nA7.symm, MachineState.getMem_setMem_eq]
  have rd : ∀ o, o = 192 ∨ o = 200 →
      ((m1.setMem (X.sp + 112#64) w).setMem allocA v).getMem (X.sp + BitVec.ofNat 64 o) =
        m1.getMem (X.sp + BitVec.ofNat 64 o) := fun o ho => by
    have t := G.fr (o := o) (by omega)
    rw [MachineState.getMem_setMem_ne (ne_toNat (by rw [t, eA]; omega)),
      MachineState.getMem_setMem_ne (ne_toNat (by rw [t, t7]; omega))]
  have hmem := hN.mem
  rw [a25600, hlv] at hmem
  have hfr := hN.fresh
  rw [a25600, hlv] at hfr
  have hqs := hmem.1.2.2.1.stop_le_hi (List.mem_cons_self ..)
  have htop := hN.top
  rw [a25600] at htop
  have e5 := vkS5_eq X.ls
  have e5' : vkS294 X.ls = vkS 5 X.ls := rfl
  obtain ⟨hR3, hT, hC, hSh, s80, hSr, hSi, hSB, hES, hEV⟩ := hK'
  refine ⟨⟨bS, bP, bK, [⟨q, 25600⟩], hFr', ⟨⟨g', by
    simpa only [List.singleton_append, List.append_assoc, List.cons_append, List.nil_append] using hmem,
    by omega⟩, ?_, fun b hb => ?_, live_keep G hFr'.2.2.2.1⟩, hR3, hT, hC, hSh, s80, hSr, hSi, hSB, hES,
    instH_of G hFr'.2.2.2.1, outH_of G hFr'.2.2.2.1, hEV, hEVK', ?_, ?_, h22, h23, h24, ?_, ?_⟩,
    by norm_num, h11, ?_, h21, h25⟩
  · simp only [List.cons_append, List.nodup_cons]
    exact ⟨fun h => hfr (List.mem_append_left _ h), hnd⟩
  · rcases List.mem_cons.1 (by simpa only [List.singleton_append, List.cons_append] using hb) with rfl | hb
    · exact ⟨fun h => hfr (List.mem_append_right _ h), by simp only [Hole.stop] at hqs ⊢; omega, hN.al8⟩
    · obtain ⟨h1, h2, h3⟩ := hown b (by simpa [List.append_assoc] using hb)
      exact ⟨h1, by omega, h3⟩
  · rw [r70]; exact .inr ⟨by decide, _, rfl, hw.symm, a25600.symm⟩
  · rw [r70]
    exact ⟨by have := hN.hi; rw [a25600] at this; simp; omega, fun k hk => absurd hk (by simp)⟩
  · rw [h27]; exact (rd 192 (.inl rfl)).symm
  · rw [h9]; exact (rd 200 (.inr rfl)).symm
  · rw [h20, r70]

set_option rv_sym.heap true in
theorem b273 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t3 : Model.TState}
    {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    (hC : P273 X V t3 r M) (k : ∀ r' M', C294 X V t3 0 r' M' → AtO p i Q ret X.top rest 588 r' M') :
    AtO p i Q ret X.top rest 546 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨bS, bP, bK, hFr, hH, hK, hEVK, h21, h22, h23, h24⟩ := hC
  have hH0 := hH
  obtain ⟨⟨g, hat, hhi⟩, -, -, -⟩ := hH
  have hgo := hat.1
  have hp := F.hp
  have hL := F.hL
  have hAff := F.hA
  have hHl := F.hH
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.1
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  have eA : allocA.toNat = X.env.alloc.heap := by rw [i1]; rfl
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hWM
  have ha := hAff.site hae (lv := bK ++ bP ++ bS ++ X.live) hhi eA
  have hsp := G.sp
  have hlo := G.lo
  have h2 : r .x2 = X.sp := hFr.2.1
  have hq : ReqOk X := hK.1.choose_spec.1.choose_spec.1.1
  have hR := And.intro h2 (And.intro h23 (And.intro h22 h24))
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hH0 : True → Heap X (bK ++ bP ++ bS) (vkS 4 X.ls) M := fun _ => hH0
  replace hK : True → LnK X V t3 bS bP M := fun _ => hK
  replace hEVK : True → EVecAtH M (X.at_ 0xb8) (V.lanes.map Model.limbs) bK := fun _ => hEVK
  have hE' : True → Entry X need ret := fun _ => hE
  have hAS : AllocAtS X.env M g (bK ++ bP ++ bS ++ X.live) := ⟨hat⟩
  clear hE hat
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [564] with [hL] using [ha, hHl]
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [h21, hae]; rfl
  · intro fr st r' m' h2' hacc
    have t0 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := (G trivial).fr (o := 1472) (by norm_num)
    have hn := AffErr.of_eq hret1_16 (w := X.sp + 1480#64)
      (by rw [(G trivial).fr (o := 1480) (by norm_num), t0]) hc
    exact hst fr st r' m' ⟨h2', .inl (noRoom280 (G trivial) hq
      (galloc_none_not_room hgo hhi ⟨1, rfl⟩ hn))⟩ hacc
  · have t0 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := (G trivial).fr (o := 1472) (by norm_num)
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := X.sp + 1480#64)
      (by rw [(G trivial).fr (o := 1480) (by norm_num), t0]) hc
    have hqp := hN.ptr (X.sp + 1472#64) rfl
    have hD := hN.done (X.sp + 1488#64) (by rw [(G trivial).fr (o := 1488) (by norm_num), t0])
    have t7 : (X.sp + 112#64).toNat = X.sp.toNat + 112 := (G trivial).fr (o := 112) (by norm_num)
    have hl := X.env.layout
    have hD' := hD.under (s' := X.sp + 112#64) (w := m1.getMem (X.sp + 1472#64)) (by omega) (by omega)
    rv_symTH hp stop [588] with [hL]
    exact k _ _ (mid273 (G trivial) hae (hFr trivial) (hH0 trivial) (hK trivial) (hEVK trivial) hret1_14 hret1_17
      hD' hqp (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..))

/-- **Part C**: label 252 to label 294 at `j = 0`, or the halts of 263 and 281. -/
theorem lanes_proof : LanesGoal env p i L n need := by
  intro X Q ret rest V t3 r M he F hE hst hC k
  exact b252 he F hE hst hC fun _ _ h264 => b264 he F hE h264 fun _ _ h273 =>
    b273 he F hE hst h273 fun _ _ h294 => k _ _ _ _ h294

end Rv64mc.ProofF.Keccak.VerifyKeccak

/--
info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.lanes_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.lanes_proof
