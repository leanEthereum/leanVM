/-
  Rv64mcFaithful.ProofF.Keccak.Open.PEntry

  **`keccak::open`'s prologue and the equalities' allocation** (`EntryGoal`, labels 0 to 64). Labels 0 to 40 save
  the registers, spill the result's address, `first` and `count`, and compute `slot_bits` by four comparisons of
  `depth` (`slotBits_cases`: the Model's `log2_ceil (25 segments)` for `depth ≤ 24`), meeting at label 41 (`A41`).
  Labels 41 to 64 allocate the equalities' `24 slot_bits` bytes (the inlined `allocate_first_fit`, A0's
  `AffSpecT.site`), add them to `used` and enter the fill loop (`FillAt X 0`); where the allocation fails, `halt`
  stops without `Room` for `openP`. The stores into the frame's own words (the allocation's slot, the allocator's
  spills) keep `Fr` by `Fr.keep_slots`, which excludes only `Fr`'s sixteen slots; the transcript is kept through the
  allocator's step by `tr_top`.

  ## Main definitions

  * `A41`, `proMem`, `EW`

  ## Main results

  * `slotBits_cases`, `a41_mk`, `a41_pro`, `entryA`
  * `Fr.keep_slots`, `tr_top`, `ew_fr`, `ew_step`, `ew_frame`, `fill0_mk`, `entryB`
  * `entry_proof`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.Keep
import Rv64mcFaithful.ProofF.Keccak.Open.ModelA
import Rv64mcFaithful.ProofF.Auto.Site
import Mathlib.Tactic.IntervalCases

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.ProofF.Keccak.VerifyLayer (TrKeepT)
open Rv64mc.GenF.Verifier.Keccak.Open (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {nS nE nC need : Nat}

/-- **`slot_bits` by `depth`'s comparisons**, as the prologue computes it, for `depth ≤ 24`. -/
theorem slotBits_cases (l d : Nat) (hd : d ≤ 24) : (⟨l, d⟩ : Model.KeccakShape).slotBits =
    if 12 < d then 5 else if 8 < d then 6 else if 4 < d then 7 else if 2 < d then 8 else if d = 2 then 9
    else 10 := by
  show (⟨0, d⟩ : Model.KeccakShape).slotBits = _
  interval_cases d <;> decide

/-- **Label 41**: the prologue done, `slot_bits` in `x26`, the transcript and the allocator as at the entry. -/
def A41 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Kept X r ∧ r .x26 = BitVec.ofNat 64 X.sb ∧ Tr0 X M ∧ Hp X M X.live 0

/-- A word `top + c`, `c` within the frame below zero, lies in the frame. -/
theorem inFrame {X : Ctx} (G : Geo X) (c : Word) (hc : 2 ^ 64 - 0x770 ≤ c.toNat) :
    X.sp.toNat ≤ (X.top + c).toNat ∧ (X.top + c).toNat < X.top.toNat := by
  have hlo := G.lo
  have hsp := G.sp
  have := toNat_neg (t := X.top) (c := c) (k := 2 ^ 64 - c.toNat) (by have := c.isLt; omega) (by omega)
  have := c.isLt
  omega

/-- **The prologue's memory**: the thirteen saved registers, `count`, `first` and the result's address stored. -/
def proMem (X : Ctx) : MachineState :=
  (((((((((((((((X.m.setMem
    (X.top + 18446744073709551608#64) (X.regs .x1)).setMem
    (X.top + 18446744073709551600#64) (X.regs .x8)).setMem
    (X.top + 18446744073709551592#64) (X.regs .x9)).setMem
    (X.top + 18446744073709551584#64) (X.regs .x18)).setMem
    (X.top + 18446744073709551576#64) (X.regs .x19)).setMem
    (X.top + 18446744073709551568#64) (X.regs .x20)).setMem
    (X.top + 18446744073709551560#64) (X.regs .x21)).setMem
    (X.top + 18446744073709551552#64) (X.regs .x22)).setMem
    (X.top + 18446744073709551544#64) (X.regs .x23)).setMem
    (X.top + 18446744073709551536#64) (X.regs .x24)).setMem
    (X.top + 18446744073709551528#64) (X.regs .x25)).setMem
    (X.top + 18446744073709551520#64) (X.regs .x26)).setMem
    (X.top + 18446744073709551512#64) (X.regs .x27)).setMem
    (X.top + 18446744073709549840#64) (X.regs .x16)).setMem
    (X.top + 18446744073709549832#64) (X.regs .x15)).setMem
    (X.top + 18446744073709549760#64) (X.regs .x10)

/-- **`A41` from the prologue's stores**: the frame changed only inside, the saved words where `Fr` reads them. -/
theorem a41_mk (hTK : TrKeepT) {X : Ctx} (G : Geo X) {r : Reg → Word} {M : MachineState}
    (hfr : FrameW (fun a => X.sp.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat) X.m M) (hc : M.code = X.m.code)
    (hS0 : X.env.Static X.m) (h2 : r .x2 = X.sp) (hK : Kept X r) (h26 : r .x26 = BitVec.ofNat 64 X.sb)
    (s1 : M.getMem (X.top + 18446744073709551608#64) = X.regs .x1)
    (s8 : M.getMem (X.top + 18446744073709551600#64) = X.regs .x8)
    (s9 : M.getMem (X.top + 18446744073709551592#64) = X.regs .x9)
    (s18 : M.getMem (X.top + 18446744073709551584#64) = X.regs .x18)
    (s19 : M.getMem (X.top + 18446744073709551576#64) = X.regs .x19)
    (s20 : M.getMem (X.top + 18446744073709551568#64) = X.regs .x20)
    (s21 : M.getMem (X.top + 18446744073709551560#64) = X.regs .x21)
    (s22 : M.getMem (X.top + 18446744073709551552#64) = X.regs .x22)
    (s23 : M.getMem (X.top + 18446744073709551544#64) = X.regs .x23)
    (s24 : M.getMem (X.top + 18446744073709551536#64) = X.regs .x24)
    (s25 : M.getMem (X.top + 18446744073709551528#64) = X.regs .x25)
    (s26 : M.getMem (X.top + 18446744073709551520#64) = X.regs .x26)
    (s27 : M.getMem (X.top + 18446744073709551512#64) = X.regs .x27)
    (s30 : M.getMem (X.top + 18446744073709549760#64) = X.regs .x10)
    (s78 : M.getMem (X.top + 18446744073709549832#64) = X.regs .x15)
    (s80 : M.getMem (X.top + 18446744073709549840#64) = X.regs .x16) :
    A41 X r M := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have k : ∀ o (c v : Word), X.top + 0xfffffffffffff890#64 + BitVec.ofNat 64 o = X.top + c →
      M.getMem (X.top + c) = v → M.getMem (X.at_ o) = v := fun o c v h hv => by
    unfold Ctx.at_ Ctx.sp; rw [h]; exact hv
  obtain ⟨-, ⟨-, -, -, -, -⟩, h10, h10', h11, h11', -, -, -, hRd, -⟩ := G.pre
  rw [G.x2] at h10 h11 hRd
  have hWins : Wins X := ⟨h10, h10', h11, h11', hRd⟩
  have hfr' : FrameW X.Wr X.m M := fun a ha => hfr a fun h => ha (.inl ⟨by omega, by rw [G.x2]; exact h.2⟩)
  have hS : X.env.Static M := X.env.static_frameW hS0 hfr fun a h => .inr (by omega)
  have hFr : Fr X r M := by
    refine ⟨h2, k _ _ _ ?_ s1, k _ _ _ ?_ s8, k _ _ _ ?_ s9, k _ _ _ ?_ s18, k _ _ _ ?_ s19, k _ _ _ ?_ s20,
      k _ _ _ ?_ s21, k _ _ _ ?_ s22, k _ _ _ ?_ s23, k _ _ _ ?_ s24, k _ _ _ ?_ s25, k _ _ _ ?_ s26,
      k _ _ _ ?_ s27, k _ _ _ ?_ s30, k _ _ _ ?_ s78, k _ _ _ ?_ s80, hfr', hS, hc, hWins⟩
    all_goals rw [BitVec.add_assoc]; rfl
  obtain ⟨g, hat, -, hhi⟩ := G.heap
  refine ⟨hFr, hK, h26, tr_keep G hTK ?_ rfl hfr, g, allocAt_frame hat hfr fun a ha => keepA_out hat.1 ?_, by omega⟩
  · exact G.pre.2.1.2.1.1
  · have hok := X.env.alloc_ok
    unfold AllocEnv.Ok at hok
    omega

theorem a41_pro (hTK : TrKeepT) {X : Ctx} (G : Geo X) (hS0 : X.env.Static X.m) {r : Reg → Word}
    (h2 : r .x2 = X.sp) (hK : Kept X r) (h26 : r .x26 = BitVec.ofNat 64 X.sb) : A41 X r (proMem X) := by
  refine a41_mk hTK G ?_ (by simp only [proMem, MachineState.code_setMem]) hS0 h2 hK h26 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold proMem
    repeat' refine FrameW.setMem ?_ (inFrame G _ (by decide))
    exact FrameW.refl _ _
  all_goals unfold proMem; rv_mem; rfl

set_option rv_sym.heap true in
theorem entryA (hTK : TrKeepT) {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
    (he : X.env = env) (F : Fx env p i L nS nE nC X.top X.m) (hE : Entry X need ret)
    (hk : ∀ r M, A41 X r M → AtO p i Q ret X.top rest 82 r M) : AtO p i Q ret X.top rest 0 X.regs X.m := by
  have G := Geo.of he F hE
  subst he
  have hp := F.hp
  have hL := F.hL
  have hd := hE.depth
  have hS0 : X.env.Static X.m := hE.1.2.2.1
  have hR : X.regs .x2 = X.top := hE.x2
  have hwin : WindowsH X.env X.top X.m := F.win
  replace G : True → Geo X := fun _ => G
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [82] with [hL]
  all_goals refine hk _ _ (a41_pro hTK (G trivial) hS0 rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_)
  all_goals show _ = BitVec.ofNat 64 (shapeOf X.regs).slotBits
  all_goals rw [shapeOf, slotBits_cases _ _ hd]
  · have h := BitVec.lt_def.1 hc
    rw [ite_eq_left (by simpa using h)]; rfl
  · have h := BitVec.lt_def.1 hc
    have h1 := BitVec.le_def.1 hc_1
    rw [ite_eq_right (by simp at h1; omega), ite_eq_left (by simpa using h)]; rfl
  · have h := BitVec.lt_def.1 hc
    have h1 := BitVec.le_def.1 hc_1
    have h2 := BitVec.le_def.1 hc_2
    rw [ite_eq_right (by simp at h1; omega), ite_eq_right (by simp at h2; omega), ite_eq_left (by simpa using h)]; rfl
  · have h := BitVec.lt_def.1 hc
    have h2 := BitVec.le_def.1 hc_2
    have h3 := BitVec.le_def.1 hc_3
    rw [ite_eq_right (by simp at h2; omega), ite_eq_right (by simp at h2; omega), ite_eq_right (by simp at h3; omega),
      ite_eq_left (by simpa using h)]; rfl
  · have h := BitVec.le_def.1 hc
    simp only [BitVec.toNat_ofNat] at h
    generalize X.regs .x13 = y at h ⊢
    have hy : y = 0#64 ∨ y = 1#64 ∨ y = 2#64 := by
      rcases (by omega : y.toNat = 0 ∨ y.toNat = 1 ∨ y.toNat = 2) with e | e | e
      · exact .inl (BitVec.eq_of_toNat_eq e)
      · exact .inr (.inl (BitVec.eq_of_toNat_eq e))
      · exact .inr (.inr (BitVec.eq_of_toNat_eq e))
    rcases hy with rfl | rfl | rfl <;> rfl

/-! ## The allocation (labels 41 to 64) -/

/-- **What labels 41 to 64 write**: the allocation's step (its stack, the allocator's static, the free heap), the
allocator's two frame slots `0x38`, `0x40`, the allocation's slot `0x6f0 .. 0x708`, and `used`. -/
def EW (X : Ctx) (a : Word) : Prop :=
  StepW X.env X.live X.sp a ∨ (X.sp.toNat + 0x38 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x48) ∨
    (X.sp.toNat + 0x6f0 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x708) ∨ a.toNat = X.env.alloc.heap

/-- **`Fr` kept** by a change in the call's write set off the static data that misses `Fr`'s sixteen slots (a store
into the frame's other words). -/
theorem Fr.keep_slots {X : Ctx} {W : Word → Prop} {r r' : Reg → Word} {M M' : MachineState}
    (hFr : Fr X r M) (hk : FrameW W M M') (hW : ∀ a, W a → X.Wr a ∧
      (a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat) ∧
      ∀ o, o < 0x770 → (o = 0x30 ∨ o = 0x78 ∨ o = 0x80 ∨ 0x708 ≤ o) → a ≠ X.at_ o)
    (hc : M'.code = M.code) (h2 : r' .x2 = X.sp) : Fr X r' M' := by
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, hFW, hS, hC, hWins⟩ := hFr
  have sl : ∀ o, o < 0x770 → (o = 0x30 ∨ o = 0x78 ∨ o = 0x80 ∨ 0x708 ≤ o) →
      M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho hs => hk _ fun h => (hW _ h).2.2 o ho hs rfl
  refine ⟨h2, (sl _ (by norm_num) (by norm_num)).trans f1, (sl _ (by norm_num) (by norm_num)).trans f2,
    (sl _ (by norm_num) (by norm_num)).trans f3, (sl _ (by norm_num) (by norm_num)).trans f4,
    (sl _ (by norm_num) (by norm_num)).trans f5, (sl _ (by norm_num) (by norm_num)).trans f6,
    (sl _ (by norm_num) (by norm_num)).trans f7, (sl _ (by norm_num) (by norm_num)).trans f8,
    (sl _ (by norm_num) (by norm_num)).trans f9, (sl _ (by norm_num) (by norm_num)).trans f10,
    (sl _ (by norm_num) (by norm_num)).trans f11, (sl _ (by norm_num) (by norm_num)).trans f12,
    (sl _ (by norm_num) (by norm_num)).trans f13, (sl _ (by norm_num) (by norm_num)).trans f14,
    (sl _ (by norm_num) (by norm_num)).trans f15, (sl _ (by norm_num) (by norm_num)).trans f16,
    fun a ha => ?_, ?_, hc.trans hC, hWins⟩
  · rw [hk a fun h => ha (hW a h).1]; exact hFW a ha
  · exact X.env.static_frame M M' (fun a h1 h2 => hk a fun h => by have := (hW a h).2.1; omega) hS

/-- **The transcript kept by a step** of the call's stack below `top`, the allocator's static and the heap outside
the blocks in use (`tr_stepO` with the frame's own words). -/
theorem tr_top (hTK : TrKeepT) {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {M M' : MachineState}
    {t : Model.TState} {lv : List Hole} (hT : TranscriptAtH X.env M (X.regs .x11) t X.bs)
    (hq : proofAddr M (X.regs .x11) = proofAddr X.m (X.regs .x11)) (hk : FrameW (StepW X.env lv X.top) M M')
    (hlv : ∀ c ∈ X.live, c ∈ lv) :
    TranscriptAtH X.env M' (X.regs .x11) t X.bs ∧ proofAddr M' (X.regs .x11) = proofAddr X.m (X.regs .x11) := by
  obtain ⟨-, ⟨hbl, ⟨-, -, hrq, -⟩, -, hoff, -⟩, -, -, h11, -⟩ := G.pre
  rw [G.x2] at h11 hrq
  have hlo := G.lo
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hst := X.env.stat_le_stack
  have hsw : ∀ x : Word, StepW X.env lv X.top x → x.toNat < X.top.toNat ∧
      (X.env.alloc.bottom ≤ x.toNat → x.toNat < X.env.alloc.top → ∀ c ∈ lv, ¬ c.Mem x.toNat) := by
    intro x hx
    rcases hx with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact ⟨h2, fun _ h => by omega⟩
    · exact h.elim
    · exact ⟨by omega, fun h _ => by omega⟩
    · exact ⟨by omega, fun _ _ c hc hm => h3 ⟨c, hc, by simp, hm⟩⟩
  have hpq : proofAddr M' (X.regs .x11) = proofAddr M (X.regs .x11) := by
    unfold proofAddr
    refine hk _ fun hx => ?_
    have := (hsw _ hx).1
    have hnw := hT.nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at hnw
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    simp only [GenF.Layouts.Transcript.proof] at this; omega
  refine ⟨hTK _ _ _ _ _ _ _ hT hk (fun x h1 h2 hx => ?_) (fun x h1 h2 hx => ?_) (fun b hb x h1 h2 hx => ?_),
    hpq.trans hq⟩
  · have := (hsw _ hx).1; omega
  · rw [hq] at h1 h2
    simp only [GenF.Layouts.Proof.byteSize] at h2 hoff hrq
    rcases hx with ⟨hs1, hs2⟩ | h | ⟨hs1, hs2⟩ | ⟨hs1, hs2, hs3⟩
    · rcases hrq with h0 | ⟨-, h5 | h5⟩
      · simp at h0
      · omega
      · omega
    · exact h.elim
    · rcases hoff with h0 | ⟨-, h3 | h3⟩ | ⟨b, hb, h3, h4⟩
      · simp at h0
      · rw [hae] at h3 hs1 hs2; simp only [AllocEnv.image] at h3 hs1 hs2; omega
      · rw [hae] at h3 hs1 hs2; simp only [AllocEnv.image] at h3 hs1 hs2; omega
      · have h8 := (block_heap (δ := 0) (by obtain ⟨g, hat, -, hhi⟩ := G.heap; exact ⟨g, hat, by omega⟩) hb)
        omega
    · rcases hoff with h0 | ⟨h3 | h3, -⟩ | ⟨b, hb, h3, h4⟩
      · simp at h0
      · omega
      · rw [hae] at h3 hs1 hs2; simp only [AllocEnv.image] at h3 hs1 hs2; omega
      · have h8 := (block_heap (δ := 0) (by obtain ⟨g, hat, -, hhi⟩ := G.heap; exact ⟨g, hat, by omega⟩) hb)
        exact hs3 ⟨b, hlv b hb, List.not_mem_nil, by omega, by simp only [Hole.stop]; omega⟩
  · have := hT.proof.heap b hb
    unfold InHeapB at this
    have h8 := (block_heap (δ := 0) (by obtain ⟨g, hat, -, hhi⟩ := G.heap; exact ⟨g, hat, by omega⟩)
      (hbl b hb))
    exact (hsw _ hx).2 (by omega) (by omega) b (hlv b (hbl b hb)) ⟨by omega, by simp only [Hole.stop]; omega⟩

/-- `EW` lies in the call's write set, off the static data, and misses `Fr`'s slots. -/
theorem ew_fr {X : Ctx} (G : Geo X) {a : Word} (h : EW X a) : X.Wr a ∧
    (a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat) ∧
    ∀ o, o < 0x770 → (o = 0x30 ∨ o = 0x78 ∨ o = 0x80 ∨ 0x708 ≤ o) → a ≠ X.at_ o := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hat : ∀ o, o < 0x770 → (X.at_ o).toNat = X.sp.toNat + o := fun o ho => G.at ho
  have f6 := (X.env.alloc_fields.2.2.1 X.env.alloc.usedOff (by simp)).2
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · obtain ⟨w1, w2, w3⟩ := stepW_fr G h
    exact ⟨w1, w3, fun o ho _ e => by rw [e, hat o ho] at w2; omega⟩
  · exact ⟨.inl ⟨by omega, by rw [G.x2]; omega⟩, .inr (by omega), fun o ho hs e => by
      rw [e, hat o ho] at h1 h2; omega⟩
  · exact ⟨.inl ⟨by omega, by rw [G.x2]; omega⟩, .inr (by omega), fun o ho hs e => by
      rw [e, hat o ho] at h1 h2; omega⟩
  · exact ⟨.inr (.inr (.inl ⟨by omega, by omega⟩)), by omega, fun o ho hs e => by
      rw [e, hat o ho] at h; omega⟩

/-- `EW` lies in the step's write set at the stack top. -/
theorem ew_step {X : Ctx} (G : Geo X) {a : Word} (h : EW X a) : StepW X.env X.live X.top a := by
  have hsp := G.sp
  have hlo := G.lo
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · exact h.mono (fun _ h => h) (by omega)
  · exact StepW.stack (by omega) (by omega)
  · exact StepW.stack (by omega) (by omega)
  · exact StepW.static (by omega) (by
      have := (X.env.alloc_fields.2.2.1 X.env.alloc.usedOff (by simp)).2; omega)

/-- **What labels 49 to 62 leave**: the frame changed only in `EW` (the allocation's site frame, the stores at
`0x40`, `0x38` and `used`). -/
theorem ew_frame {X : Ctx} (G : Geo X) {M m1 : MachineState} {A v56 vA v64 : Word} (hA : A.toNat = X.env.alloc.heap)
    (h14 : ∀ a, ¬(StepW X.env X.live X.sp a ∨ a = X.sp + 1776#64 ∨ a = X.sp + 1776#64 + 8 ∨
      a = X.sp + 1776#64 + 16) → m1.getMem a = (M.setMem (X.sp + 64#64) v64).getMem a) :
    FrameW (EW X) M ((m1.setMem (X.sp + 56#64) v56).setMem A vA) := by
  intro a ha
  have hsp := G.sp
  have hlo := G.lo
  have hhi := G.hi
  have t : ∀ o, o < 0x770 → (X.sp + BitVec.ofNat 64 o).toNat = X.sp.toNat + o := fun o ho => G.at ho
  have t8 : (X.sp + 1776#64 + 8).toNat = X.sp.toNat + 1784 := by
    rw [BitVec.toNat_add, t 1776 (by norm_num)]; have : (8 : Word).toNat = 8 := rfl; omega
  have t16 : (X.sp + 1776#64 + 16).toNat = X.sp.toNat + 1792 := by
    rw [BitVec.toNat_add, t 1776 (by norm_num)]; have : (16 : Word).toNat = 16 := rfl; omega
  have t0 := t 1776 (by norm_num)
  have t56 := t 56 (by norm_num)
  have t64 := t 64 (by norm_num)
  simp only [EW, not_or, not_and, not_lt] at ha
  obtain ⟨n1, n2, n3, n4⟩ := ha
  rw [MachineState.getMem_setMem_ne (ne_toNat (by rw [hA]; exact n4)),
    MachineState.getMem_setMem_ne (ne_toNat (by rw [t56]; have := n2; omega)),
    h14 a ?_, MachineState.getMem_setMem_ne (ne_toNat (by rw [t64]; have := n2; omega))]
  rintro (h | h | h | h)
  · exact n1 h
  · rw [h, t0] at n3; omega
  · rw [h, t8] at n3; omega
  · rw [h, t16] at n3; omega

/-- **The fill loop's entry** (label 65) from the allocation's facts: the equalities' block `q` allocated (`AllocNew`
at `24 slotBits` bytes), the frame changed only in `EW`, the allocator's slots and the registers the loop reads. -/
theorem fill0_mk (hTK : TrKeepT) {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {r r' : Reg → Word}
    {M M' : MachineState} {g g' : LHeap} {q : Nat} (hFr : Fr X r M) (hTr : Tr0 X M) (hsb5 : 5 ≤ X.sb)
    (hk : FrameW (EW X) M M') (hc : M'.code = M.code) (hN : AllocNew X.env g X.live X.τ (24 * X.sb) 8 q g' M')
    (s38 : M'.getMem (X.sp + 56#64) = 0xa0002008#64) (s40 : M'.getMem (X.sp + 64#64) = 0xa0002010#64)
    (h2 : r' .x2 = X.sp) (hK' : Kept X r') (h8 : r' .x8 = 0xa0002008#64) (h27 : (r' .x27).toNat = q)
    (h10 : r' .x10 = r' .x27) (h11 : r' .x11 = BitVec.ofNat 64 (24 * X.sb) + r' .x27 + 18446744073709551592#64)
    (h25 : r' .x25 = BitVec.ofNat 64 (24 * X.sb)) (h26 : r' .x26 = BitVec.ofNat 64 X.sb) : FillAt X 0 r' M' := by
  have hsb := slotBits_le (shapeOf X.regs)
  have hsz : 24 * X.sb ≤ X.a24 := le_alignSize _
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  obtain ⟨-, ⟨-, -, -, hoffP, -⟩, -, -, h11', -⟩ := G.pre
  rw [G.x2] at h11'
  have hNlo := hN.lo
  have hNhi := hN.hi
  refine ⟨Fr.keep_slots hFr hk (fun a h => ew_fr G h) hc h2, ⟨s38, s40⟩, hK', h8,
    tr_top hTK G hae hTr.1 hTr.2 (hk.mono fun a h => ew_step G h) (fun c hc => hc),
    ⟨⟨q, X.a24⟩, h27.symm, rfl, hN.fresh, ⟨g', hN.mem, by have := hN.top; unfold Ctx.a24; omega⟩,
      .inr (by simp only [Ctx.a24]; omega), ?_, h26, h25, by omega, by unfold Ctx.a24 at hsz; omega⟩,
    by omega, by rw [h10, Nat.mul_zero, BitVec.add_zero], ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · simp only [GenF.Layouts.Proof.byteSize] at hoffP
    unfold ApartB
    simp only [GenF.Layouts.Proof.byteSize]
    rcases hoffP with h0 | ⟨h1 | h1, -⟩ | ⟨b, hb, h1, h2⟩
    · simp at h0
    · exact .inl (by omega)
    · exact .inr (by unfold Ctx.a24; omega)
    · have hd := disj_head hN.mem.1.2.2.1 hb
      unfold Disj at hd
      simp only [Hole.stop] at hd
      unfold Ctx.a24
      omega
  · rw [h11, show 24 * X.sb = 24 * (X.sb - 1) + 24 by omega, ← BitVec.ofNat_add_ofNat]
    generalize r' .x27 = x
    generalize BitVec.ofNat 64 (24 * (X.sb - 1)) = y
    calc y + BitVec.ofNat 64 24 + x + 18446744073709551592#64
        = x + y + (BitVec.ofNat 64 24 + 18446744073709551592#64) := by ac_rfl
      _ = x + y := by rw [show (BitVec.ofNat 64 24 + 18446744073709551592#64 : Word) = 0#64 from rfl, BitVec.add_zero]

set_option rv_sym.heap true in
theorem entryB (hTK : TrKeepT) {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
    (he : X.env = env) (F : Fx env p i L nS nE nC X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    {r : Reg → Word} {M : MachineState} (hA : A41 X r M)
    (hk : ∀ r M, FillAt X 0 r M → AtO p i Q ret X.top rest 130 r M) : AtO p i Q ret X.top rest 82 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨hFr, hKp, h26, hTr, g, hat, hhi⟩ := hA
  have hp := F.hp
  have hL := F.hL
  have hAff := F.hA
  have hH := F.hH
  have hsb := slotBits_le (shapeOf X.regs)
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hA1 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans F.hDA
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = X.env.alloc.heap := by rw [hA1, i1]; rfl
  have hAS : AllocAtS X.env M g X.live := ⟨hat⟩
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hWM
  have hhi' : g.list.hi ≤ X.τ := by simpa using hhi
  have ha := hAff.site hae (lv := X.live) hhi' eA
  have hR := hFr.1
  have htop : 0x770 ≤ X.top.toNat := top_ge F
  have hroom := F.roomD
  have hal16 : X.top.toNat % 16 = 0 := F.al
  have hspn : X.sp.toNat = X.top.toNat - 0x770 := G.sp
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hWs : WindowsH X.env X.sp M := hWM.callee (by omega)
  have hsb' : X.sb ≤ 10 := hsb
  have hsb5 : 5 ≤ X.sb := by
    unfold Ctx.sb shapeOf; rw [slotBits_cases _ _ hE.depth]; split_ifs <;> omega
  have hx25 : r .x26 <<< 4 + r .x26 <<< 3 = BitVec.ofNat 64 (24 * X.sb) := by
    rw [h26]; apply BitVec.eq_of_toNat_eq
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, h64]
    have : X.sb ≤ 10 := hsb
    omega
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hTr : True → Tr0 X M := fun _ => hTr
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [130] with [hL] using [ha, hH]
  · exact X.env.static_setMem_stack (hFr trivial).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by rw [fr_toNat htop (by norm_num)]; omega)
  · rw [hx25, BitVec.toNat_ofNat, show (8#64 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  · -- the allocation returned
    have e24 : (BitVec.ofNat 64 (24 * X.sb)).toNat = 24 * X.sb := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hx25, e24, show (8#64 : Word).toNat = 8 from rfl] at hret1_16
    have t0 : (X.sp + 1776#64).toNat = X.top.toNat - 0x770 + 1776 := fr_toNat htop (by norm_num)
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := X.sp + 1784#64)
      (by rw [fr_toNat htop (by norm_num), t0]) hc
    have hq := hN.ptr (X.sp + 1776#64) rfl
    have hD := hN.done (X.sp + 1792#64) (by rw [fr_toNat htop (by norm_num), t0])
    have hD' := hD.under (s' := X.sp + 56#64) (w := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (by rw [fr_toNat htop (by norm_num)]; omega) (by rw [fr_toNat htop (by norm_num)]; omega)
    have nA : X.sp + 56#64 ≠ L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo :=
      ne_toNat (by rw [fr_toNat htop (by norm_num), eA]; omega)
    have nA' : X.sp + 64#64 ≠ L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo :=
      ne_toNat (by rw [fr_toNat htop (by norm_num), eA]; omega)
    have n56 : X.sp + 64#64 ≠ X.sp + 56#64 :=
      ne_toNat (by rw [fr_toNat htop (by norm_num), fr_toNat htop (by norm_num)]; omega)
    refine hk _ _ (fill0_mk hTK (G trivial) hae (hFr trivial) (hTr trivial) hsb5 (ew_frame (G trivial) eA hret1_14)
      (by simp only [MachineState.code_setMem]; rw [hret1_17]; simp only [MachineState.code_setMem]) hD' ?_ ?_ rfl
      ⟨hKp.1, hKp.2.1, hKp.2.2.1, hKp.2.2.2.1, hKp.2.2.2.2⟩ hA1 hq rfl (by rw [hx25]; rfl) (by rw [hx25]; rfl) h26)
    · rw [MachineState.getMem_setMem_ne nA, MachineState.getMem_setMem_eq, hA1]
    · rw [MachineState.getMem_setMem_ne nA', MachineState.getMem_setMem_ne n56, hret1_14 _ ?_,
        MachineState.getMem_setMem_eq, hA1]
      · rfl
      · rintro (h | h | h | h)
        · have := (stepW_fr (G trivial) h).2.1
          rw [fr_toNat htop (by norm_num)] at this; omega
        all_goals have := congrArg BitVec.toNat h; rw [fr_toNat htop (by norm_num)] at this
        · rw [t0] at this; omega
        · rw [BitVec.toNat_add, t0] at this; have : (8 : Word).toNat = 8 := rfl; omega
        · rw [BitVec.toNat_add, t0] at this; have : (16 : Word).toNat = 16 := rfl; omega
  · -- the allocation failed: `halt`
    intro fr st r' m' h2' hacc
    have e24 : (BitVec.ofNat 64 (24 * X.sb)).toNat = 24 * X.sb := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hx25, e24, show (8#64 : Word).toNat = 8 from rfl] at hret1_16
    have t0 : (X.sp + 1776#64).toNat = X.top.toNat - 0x770 + 1776 := fr_toNat htop (by norm_num)
    have hn := AffErr.of_eq hret1_16 (w := X.sp + 1784#64) (by rw [fr_toNat htop (by norm_num), t0]) hc
    have hnr := galloc_none_not_room hat.1 hhi' ⟨1, rfl⟩ hn
    refine hst fr st r' m' ⟨h2', .inl fun hr => hnr ?_⟩ hacc
    unfold Room at hr ⊢
    unfold openP at hr
    exact le_trans (by unfold Ctx.sb at *; omega) hr

/-- **`EntryGoal`**: the prologue to label 41, then the allocation to the fill loop's head (or `halt`). -/
theorem entry_proof (hTK : TrKeepT) : EntryGoal env p i L nS nE nC need :=
  fun _ _ _ _ he F hE hst hk => entryA hTK he F hE fun _ _ hA => entryB hTK he F hE hst hA hk

end Rv64mc.ProofF.Keccak.Open

/-- info: 'Rv64mc.ProofF.Keccak.Open.entry_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.Open.entry_proof
