/-
  Rv64mcFaithful.ProofF.RingSwitch2.F

  **Part F of `ring_switch`** (labels 300 to 411, `Defs.lean`'s map): sample 15 (`duplex`, its lanes into the
  challenges' buffer, the tag left as `duplex` leaves it), the coefficients' buffer (`allocate_first_fit` at 312,
  the halt at 2479 where it fails, `used` raised, the `Vec`'s words), the powers' buffer (`allocate_first_fit` at
  334, the halt where it fails, the masks, `used` raised), `g` copied into it (`memcpy` at 393), the masks into the
  frame, to `CoefAt 0` at label 412. Three steps: `f_dup` to `S16` at 307, `f_kb` to `K328` at 328, `f_pw` to
  `CoefAt 0`.

  ## Main definitions

  * `S16`, `K328`, `pwMem`, `coefMem`

  ## Main results

  * `samp_last`, `fresh_of'`, `blk_notW`, `blk_disj`, `get_ne`, `kb_post`, `pw_post`
  * `f_dup`, `f_kb`, `f_pw`
  * `partF`
-/

import Rv64mcFaithful.ProofF.RingSwitch2.D
import Rv64mcFaithful.ProofF.Shared.Lemmas.Store

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr AllocNew allocFacts allocAt_frame keepA_out keepA_live)
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)

/-- **The sixteen samples taken** (label 307): `SampAt 16` but for its bound, `x8 = cb + 0x80`. -/
def S16 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Inp X M ∧ Args X r ∧ r .x9 = 0xa0002008#64 ∧ r .x19 = 0xa0002010#64 ∧
    ∃ chs t' cb, Ch X M 16 chs t' cb ∧ r .x26 = BitVec.ofNat 64 cb.addr ∧ r .x8 = r .x26 + 0x80#64 ∧
      Hp X M (cb :: X.live) (alignSize 256)

section

variable {X : Ctx} {need : Nat}

/-- **Sample 15 stored**: its limbs at `cb + 240` and `cb + 248`, the transcript at the sample (no tag store: `duplex`
leaves none); this is `S16`. -/
theorem samp_last (hX : X.Ok need) {r R : Reg → Word} {M Mt : MachineState} (hF : Fr X r M) (hI : Inp X M)
    (hin : ∀ b ∈ X.live, InHeapB X.env b) (hf : FrameW (LowW X) M Mt) (hc : Mt.code = M.code)
    {chs : List LeanVM.Parameters.E} {tk : Model.TState} {cb : Hole}
    (hpre : pre X 15 = some (chs, tk)) (hlen : chs.length = 15)
    (hT : Tr X { tk with sponge := tk.sponge.sample.2 } Mt) (hFr : Fresh X cb 256)
    (hE : EListAtH Mt (BitVec.ofNat 64 cb.addr) (chs.map Model.limbs))
    (hH : Hp X Mt (cb :: X.live) (alignSize 256)) {a0 a1 : Word}
    (ha0 : a0.toNat = cb.addr + 240) (ha1 : a1.toNat = cb.addr + 248)
    (hR : R .x2 = X.sp ∧ R .x18 = X.regs .x10 ∧ R .x20 = X.regs .x11 ∧ R .x21 = X.regs .x13 ∧
      R .x22 = X.regs .x14 ∧ R .x23 = X.regs .x12 ∧ R .x9 = 0xa0002008#64 ∧ R .x19 = 0xa0002010#64 ∧
      R .x26 = BitVec.ofNat 64 cb.addr ∧ R .x8 = R .x26 + 0x80#64) :
    S16 X R ((Mt.setMem a0 (Model.limbs tk.sponge.sample.1).1).setMem a1 (Model.limbs tk.sponge.sample.1).2) := by
  obtain ⟨-, hsz, -, hlo, hhi, -, hAT, -⟩ := id hFr
  have h256 : alignSize 256 = 256 := alignSize_eq ⟨32, rfl⟩ (by decide)
  rw [h256] at hsz
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hcb : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨g, hA, hgh⟩ := hH
  have hW : ∀ a : Word, (a = a0 ∨ a = a1) → cb.addr ≤ a.toNat ∧ a.toNat < cb.addr + cb.size := by
    rintro a (h | h) <;> subst h <;> omega
  set x := Model.limbs tk.sponge.sample.1 with hx
  have hf1 : FrameW (fun a => a = a0 ∨ a = a1) Mt ((Mt.setMem a0 x.1).setMem a1 x.2) :=
    ((FrameW.refl _ Mt).setMem (.inl rfl)).setMem (.inr rfl)
  have hTr := Tr.keep hX hF.1 hF.2.1 hin hT hf1 fun a ha => cb_stepW hA (hW a ha).1 (hW a ha).2
  have hE1 := elist_snoc (x := x) hE (by rw [hcb, List.length_map, hlen]; omega)
    (by rw [ha0, hcb, List.length_map, hlen]) (by rw [ha1, hcb, List.length_map, hlen])
  have hf2 : FrameW (LowW X) M ((Mt.setMem a0 x.1).setMem a1 x.2) :=
    (hf.setMem (.inl (cb_stepW hA (hW a0 (.inl rfl)).1 (hW a0 (.inl rfl)).2))).setMem
      (.inl (cb_stepW hA (hW a1 (.inr rfl)).1 (hW a1 (.inr rfl)).2))
  have hc2 : ((Mt.setMem a0 x.1).setMem a1 x.2).code = M.code := by
    simp only [MachineState.code_setMem]; exact hc
  have hH2 : Hp X ((Mt.setMem a0 x.1).setMem a1 x.2) (cb :: X.live) (alignSize 256) :=
    Hp.keepL (Fr.keepL hX hF hF.2.2.1 hf hc) ⟨g, hA, hgh⟩ (fun b hb => List.mem_cons_of_mem _ hb) hf1
      fun a ha => .inr (.inr ⟨cb, List.mem_cons_self .., hW _ ha⟩)
  obtain ⟨h2, h18, h20, h21, h22, h23, h9, h19, h26, h8⟩ := hR
  refine ⟨Fr.keepL hX hF h2 hf2 hc2, Inp.keepL hX hF hI hin hf2, ⟨h18, h20, h21, h22, h23⟩, h9, h19,
    chs ++ [tk.sponge.sample.1], { tk with sponge := tk.sponge.sample.2 }, cb,
    ⟨pre_succ hpre, hTr, hFr, by rw [List.map_append, List.map_singleton]; exact hE1⟩, h26, h8, hH2⟩

end

set_option rv_sym.heap true in
/-- **Sample 15** (label 300): `duplex`, its lanes into `cb`, to `S16` at label 307. -/
theorem f_dup {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hk : ∀ r M, S16 X r M → At X p i Q rest 614 r M) {R : Reg → Word} {M : MachineState}
    (hS : SampAt X 15 R M) : At X p i Q rest 600 R M := by
  obtain ⟨hF, hI, ⟨h18, h20, h21, h22, h23⟩, -, -, h9, h19, chs, t', cb, ⟨hpre, hT, hFr, hE⟩, h26, h8, hH⟩ := hS
  have hR := And.intro hF.2.2.1 (And.intro h9 (And.intro h19 (And.intro h18 (And.intro h20 (And.intro h21
    (And.intro h22 (And.intro h23 h26)))))))
  obtain ⟨g, hAg, -⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ hb
  have hg : t'.sponge.ground = none := pre_ground (j := 14) hpre
  have hlen := pre_length hpre
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hs : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env X.top M := hW.after hcM
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts X.env hW
  obtain ⟨ta8, taw, tast⟩ := tr_win hF
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  obtain ⟨-, hsz, c8, clo, chi, -⟩ := id hFr
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hab : X.env.alloc.bottom = 0x20000000 := by rw [hX.alloc]; rfl
  have hcb : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by rw [BitVec.toNat_ofNat]; omega
  have e0 : (BitVec.ofNat 64 cb.addr + 240#64).toNat = cb.addr + 240 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e1 : (BitVec.ofNat 64 cb.addr + 248#64).toNat = cb.addr + 248 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have hS0 := TranscriptStep.sponge0 hT.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [614] with [hL, hn] using [hDup t'.sponge]
  all_goals try first
    | (exact hWM.heap (by simp only [e0, e1]; omega) (by simp only [e0, e1]; omega))
    | (simp only [e0, e1]; omega)
    | (refine WindowsH.noCodeAt (hW.after ?_) (hWM.heap (by simp only [e0, e1]; omega)
          (by simp only [e0, e1]; omega)) (by decide)
       try simp only [MachineState.code_setMem]
       exact hret1_17.trans hcM)
  obtain ⟨h24, h32, hT3, hf3⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
  rw [h24, h32]
  refine hk _ _ (samp_last hX hF hI hin hf3 hret1_17 hpre hlen hT3 hFr
    (elist_dup hX hFr hE (by simp only [List.length_map, hlen]; omega) hret1_14)
    (Hp.keepL hF hH (fun b hb => List.mem_cons_of_mem _ hb) hret1_14 fun a ha => ?_) (by rw [e0]) (by rw [e1]) ?_)
  · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, by omega⟩
    · simp only [GenF.Layouts.Sponge.byteSize] at h2
      exact .inr (.inl ⟨h1, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    show R .x8 = BitVec.ofNat 64 cb.addr + 0x80#64
    rw [h8 (by omega), h26]

/-- **The coefficients' buffer allocated** (label 328): `S16`'s state, the buffer `kb` (1024 bytes) fresh and in use,
`used` raised, the `Vec`'s words (capacity 64, `kb`, length 0) and `g`'s address, `s` and `|s|` in the frame. -/
def K328 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Inp X M ∧ Args X r ∧ r .x9 = 0xa0002008#64 ∧ r .x19 = 0xa0002010#64 ∧
    ∃ chs t' cb kb, Ch X M 16 chs t' cb ∧ r .x26 = BitVec.ofNat 64 cb.addr ∧ r .x8 = r .x26 + 0x80#64 ∧
      Fresh X kb 1024 ∧ cb ≠ kb ∧ Hp X M (kb :: cb :: X.live) (alignSize 256 + alignSize 1024) ∧
      kb.addr + kb.size ≤ X.τ + ringSwitchD ∧
      M.getMem (X.at_ 0x188) = BitVec.ofNat 64 cb.addr + 0x80#64 ∧ M.getMem (X.at_ 0x20) = X.regs .x12 ∧
      M.getMem (X.at_ 0x48) = X.regs .x13 ∧ M.getMem (X.at_ 0x1f8) = 64#64 ∧
      M.getMem (X.at_ 0x200) = BitVec.ofNat 64 kb.addr ∧ M.getMem (X.at_ 0x208) = 0#64

section

variable {X : Ctx} {need : Nat}

/-- **A block the call allocated is `Fresh`**, `fresh_of` with more blocks in use than the entry's. -/
theorem fresh_of' {r : Reg → Word} {M : MachineState} (hF : Fr X r M) {g g' : LHeap} {lv : List Hole}
    (hl : ∀ b ∈ X.live, b ∈ lv) {τ s al q : Nat} {m : MachineState} (hN : AllocNew X.env g lv τ s al q g' m)
    {n : Nat} (hn : alignSize s = alignSize n) (hns : n ≤ alignSize s) : Fresh X ⟨q, alignSize s⟩ n := by
  obtain ⟨⟨-, -, -, ⟨-, -, hot, hoq, -, -, hos, -⟩, -⟩, -⟩ := hF
  have hc := hN.mem.1.2.2.1
  have hlo := hN.lo
  have hhi := hN.hi
  have hs := X.env.alloc_ok.2.2.1
  have hq : (BitVec.ofNat 64 q).toNat = q := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := X.env.layout; have := X.env.staticLo.isLt; omega)]
  have ap : ∀ {x : Word} {k : Nat}, 0 < k → OffFree X.env X.live x k → Apart (BitVec.ofNat 64 q) (alignSize s) x k :=
      fun {x k} hk ho => by
    unfold Apart
    rw [hq]
    rcases ho with h0 | ⟨h3, -⟩ | ⟨b, hb, hb1, hb2⟩
    · omega
    · omega
    · have hd := (List.pairwise_cons.1 (List.pairwise_append.1 hc.disj).2.1).1 b (hl b hb)
      unfold Disj Hole.stop at hd
      simp only at hd
      omega
  exact ⟨fun h => hN.fresh (hl _ h), hn, hN.al8, hlo, show q + n ≤ _ by omega, ap (by decide) hos, ap (by decide) hot,
    ap (by decide) hoq⟩

/-- **A word of a block in use is in no step's write set** of a live set holding it. -/
theorem blk_notW {M : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt X.env.alloc M g lv) {b : Hole}
    (hb : b ∈ lv) {sp a : Word} (h1 : b.addr ≤ a.toNat) (h2 : a.toNat < b.addr + b.size) :
    ¬ StepW X.env lv sp a := fun h => by
  have hc := (hA.1.2.2.1.block b hb)
  rw [hA.1.1, hA.1.2.1] at hc
  simp only [Hole.stop] at hc
  have hl := X.env.layout
  have hs := X.env.stat_le_stack
  have ho := X.env.alloc_ok.2.2.1
  rcases h with h | h | h | ⟨-, -, hp⟩
  · omega
  · exact h
  · omega
  · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- Two blocks in use, different, are apart. -/
theorem blk_disj {M : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt X.env.alloc M g lv) {b c : Hole}
    (hb : b ∈ lv) (hc : c ∈ lv) (hne : b ≠ c) : b.addr + b.size ≤ c.addr ∨ c.addr + c.size ≤ b.addr := by
  have hb' := hA.1.2.2.1.block b hb
  have hc' := hA.1.2.2.1.block c hc
  have hm : minSize = 16 := rfl
  by_contra h
  refine hne (hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hb) (List.mem_append_right _ hc)
    (x := max b.addr c.addr) ?_ ?_) <;> simp only [Hole.Mem, Hole.stop] at * <;> omega

/-- A store's word read past other stores. -/
theorem get_ne {M : MachineState} {a b v : Word} (h : a.toNat ≠ b.toNat) : (M.setMem b v).getMem a = M.getMem a :=
  MachineState.getMem_setMem_ne (Tactic.ne_of_toNat h)

/-- **The coefficients' buffer allocated** (labels 313 to 327): `allocate_first_fit` returned `Ok`, the three
stores to the frame, `used` raised, the `Vec`'s words; `K328`. -/
theorem kb_post (hX : X.Ok need) {r R' : Reg → Word} {M m1 : MachineState} (hF : Fr X r M) (hI : Inp X M)
    (hin : ∀ b ∈ X.live, InHeapB X.env b) {chs : List LeanVM.Parameters.E} {t' : Model.TState} {cb : Hole}
    (hC : Ch X M 16 chs t' cb) {g : LHeap} (hAg : AllocAt X.env.alloc M g (cb :: X.live))
    (h14 : ∀ a : Word, ¬(StepW X.env (cb :: X.live) X.sp a ∨ a = X.sp + 528#64 ∨ a = X.sp + 528#64 + 8 ∨
      a = X.sp + 528#64 + 16) → m1.getMem a = M.getMem a)
    (h16 : (∃ q g', AffNew X.env g (cb :: X.live) (X.τ + alignSize 256) (1024#64).toNat (8#64).toNat q g'
      (X.sp + 528#64).toNat (0xa0002008#64) m1) ∨
      AffErr g (1024#64).toNat (8#64).toNat (X.sp + 528#64).toNat m1)
    (h17 : m1.code = M.code) (hc : ¬ m1.getMem (X.sp + 536#64) = 0#64) {v8 : Word}
    (hv8 : v8 = BitVec.ofNat 64 cb.addr + 128#64)
    (hR : R' .x2 = X.sp ∧ R' .x18 = X.regs .x10 ∧ R' .x20 = X.regs .x11 ∧ R' .x21 = X.regs .x13 ∧
      R' .x22 = X.regs .x14 ∧ R' .x23 = X.regs .x12 ∧ R' .x9 = 0xa0002008#64 ∧ R' .x19 = 0xa0002010#64 ∧
      R' .x26 = BitVec.ofNat 64 cb.addr ∧ R' .x8 = R' .x26 + 0x80#64) :
    K328 X R' (((((((m1.setMem (X.sp + 392#64) v8).setMem (X.sp + 32#64) (X.regs .x12)).setMem
      (X.sp + 72#64) (X.regs .x13)).setMem (0xa0002008#64)
      (m1.getMem 0xa0002008#64 + m1.getMem (X.sp + 544#64))).setMem (X.sp + 504#64) 64#64).setMem
      (X.sp + 512#64) (m1.getMem (X.sp + 528#64))).setMem (X.sp + 520#64) 0#64) := by
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hr := hX.room
  have hn := hX.need_ge
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have ht := hX.win.top_le
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok.2.2.1
  have hheap : X.env.alloc.heap = 0xa0002008 := by rw [hX.alloc]; rfl
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hu8 := X.env.alloc_fields.2.2.1 X.env.alloc.usedOff (by simp)
  have e228 := at_toNat hX (o := 0x228) (by omega)
  have eo : ∀ o : Nat, o < 0x228 → (X.sp + BitVec.ofNat 64 o).toNat = X.sp.toNat + o := fun o ho => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have eA : (0xa0002008#64 : Word).toNat = X.env.alloc.heap := by rw [hheap]; rfl
  have e536 : (X.sp + 536#64).toNat = (X.sp + 528#64).toNat + 8 := by rw [eo 536 (by omega), eo 528 (by omega)]
  have e544 : (X.sp + 544#64).toNat = (X.sp + 528#64).toNat + 16 := by rw [eo 544 (by omega), eo 528 (by omega)]
  obtain ⟨q, g', hN⟩ := AffNew.of_ne h16 e536 hc
  have hq := hN.ptr _ rfl
  have hD := hN.done _ e544
  have stk : ∀ o : Nat, o < 0x228 → (X.sp + BitVec.ofNat 64 o).toNat < X.env.alloc.heap ∨
      X.env.alloc.heap + X.env.alloc.statSize ≤ (X.sp + BitVec.ofNat 64 o).toNat := fun o ho => by
    rw [eo o ho]; omega
  have stk' : ∀ o : Nat, o < 0x228 → (X.sp + BitVec.ofNat 64 o).toNat < X.env.alloc.bottom ∨
      X.env.alloc.top ≤ (X.sp + BitVec.ofNat 64 o).toNat := fun o ho => by
    rw [eo o ho]; omega
  have hD3 := ((hD.under (s' := X.sp + 392#64) (w := v8) (stk 392 (by omega)) (stk' 392 (by omega))).under
    (s' := X.sp + 32#64) (w := X.regs .x12) (stk 32 (by omega)) (stk' 32 (by omega))).under
    (s' := X.sp + 72#64) (w := X.regs .x13) (stk 72 (by omega)) (stk' 72 (by omega))
  set M3 := (((m1.setMem (X.sp + 392#64) v8).setMem (X.sp + 32#64) (X.regs .x12)).setMem
      (X.sp + 72#64) (X.regs .x13)).setMem (0xa0002008#64) (m1.getMem 0xa0002008#64 + m1.getMem (X.sp + 544#64))
    with hM3
  set Mf := ((M3.setMem (X.sp + 504#64) 64#64).setMem (X.sp + 512#64) (m1.getMem (X.sp + 528#64))).setMem
      (X.sp + 520#64) 0#64 with hMf
  have h1024 : alignSize 1024 = 1024 := alignSize_eq ⟨128, rfl⟩ (by decide)
  have h256 : alignSize 256 = 256 := alignSize_eq ⟨32, rfl⟩ (by decide)
  set kb : Hole := ⟨q, alignSize (1024#64 : Word).toNat⟩ with hkb
  -- the writes: the allocator's, the frame's and `used`
  have hW2 : ∀ a, (StepW X.env (cb :: X.live) X.sp a ∨ a = X.sp + 528#64 ∨ a = X.sp + 528#64 + 8 ∨
      a = X.sp + 528#64 + 16) → StepW X.env (cb :: X.live) (X.at_ 0x228) a := by
    rintro a (h | h | h | h)
    · exact h.mono (fun b hb => hb) (by rw [e228]; omega)
    · subst h; exact StepW.stack (by rw [eo 528 (by omega)]; omega) (by rw [eo 528 (by omega), e228]; omega)
    · subst h; exact StepW.stack (by rw [BitVec.toNat_add, eo 528 (by omega)]; simp; omega)
        (by rw [BitVec.toNat_add, eo 528 (by omega), e228]; simp; omega)
    · subst h; exact StepW.stack (by rw [BitVec.toNat_add, eo 528 (by omega)]; simp; omega)
        (by rw [BitVec.toNat_add, eo 528 (by omega), e228]; simp; omega)
  have sW : ∀ o : Nat, o < 0x228 → StepW X.env (cb :: X.live) (X.at_ 0x228) (X.sp + BitVec.ofNat 64 o) :=
    fun o ho => StepW.stack (by rw [eo o ho]; omega) (by rw [eo o ho, e228]; omega)
  have hfW : FrameW (StepW X.env (cb :: X.live) (X.at_ 0x228)) M Mf :=
    ((((((((show FrameW _ M m1 from h14).mono hW2).setMem (sW 392 (by omega))).setMem (sW 32 (by omega))).setMem
      (sW 72 (by omega))).setMem (StepW.static (by rw [eA]) (by rw [eA]; omega))).setMem
      (sW 504 (by omega))).setMem (sW 512 (by omega))).setMem (sW 520 (by omega))
  have hfL : FrameW (LowW X) M Mf := hfW.mono fun a h => .inl (h.mono (fun b hb => List.mem_cons_of_mem _ hb)
    (le_refl _))
  have hcf : Mf.code = M.code := by simp only [hMf, hM3, MachineState.code_setMem]; exact h17
  obtain ⟨hpre, hT, hFr, hE⟩ := hC
  have hT' : Tr X t' Mf := Tr.keep hX hF.1 hF.2.1 hin hT hfW fun a h =>
    h.mono (fun b hb => List.mem_cons_of_mem _ hb) (by rw [e228]; omega)
  have hE' := elistAtH_keep hE hfW fun a h1 h2 => by
    have hsz := hFr.2.1
    rw [h256] at hsz
    have hcb : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by have := hFr.2.2.2.2.1; rw [BitVec.toNat_ofNat]; omega
    rw [hcb] at h1 h2
    simp only [List.length_map, pre_length hpre] at h2
    exact blk_notW hAg (List.mem_cons_self ..) h1 (by omega)
  -- the new allocator
  have hHf : Hp X Mf (kb :: cb :: X.live) (alignSize 256 + alignSize 1024) := by
    refine ⟨g', allocAt_keep' hD3.mem
      (((((FrameW.refl _ M3).setMem (W := fun a => a = X.sp + 504#64 ∨ a = X.sp + 512#64 ∨ a = X.sp + 520#64)
        (.inl rfl)).setMem (.inr (.inl rfl))).setMem (.inr (.inr rfl)))) fun a ha => ?_, ?_⟩
    · have hg := hD3.mem
      rcases ha with rfl | rfl | rfl <;> refine ⟨by rw [eo _ (by omega)]; omega, fun g0 hg0 hm => ?_⟩ <;>
        have := hole_free hg.1 hg0 hm <;> rw [eo _ (by omega)] at this <;> omega
    · have := hD3.top; show g'.list.hi ≤ _; simp only [show (1024#64 : Word).toNat = 1024 from rfl] at this; omega
  have hkbt : kb.addr + kb.size ≤ X.τ + ringSwitchD := by
    have h1 := hD3.mem.1.2.2.1.stop_le_hi (List.mem_cons_self ..)
    have h2 := hD3.top
    simp only [Hole.stop] at h1
    unfold ringSwitchD
    simp only [hkb, show (1024#64 : Word).toNat = 1024 from rfl, GenF.Layouts.E.byteSize, Nat.reduceMul, h256,
      h1024] at h1 h2 ⊢
    omega
  obtain ⟨h2, h18, h20, h21, h22, h23, h9, h19, h26, h8⟩ := hR
  refine ⟨Fr.keepL hX hF h2 hfL hcf, Inp.keepL hX hF hI hin hfL, ⟨h18, h20, h21, h22, h23⟩, h9, h19, chs, t', cb, kb,
    ⟨hpre, hT', hFr, hE'⟩, h26, h8, fresh_of' hF (fun b hb => List.mem_cons_of_mem _ hb) hD rfl (le_alignSize _),
    fun h => hD.fresh (h ▸ List.mem_cons_self ..), hHf, hkbt, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Ctx.at_, hMf, hM3] <;>
    simp (disch := first | (rw [eo _ (by omega), eo _ (by omega)]; omega) | (rw [eo _ (by omega), eA]; omega))
      only [get_ne, MachineState.getMem_setMem_eq]
  · exact hv8
  · exact BitVec.eq_of_toNat_eq (by rw [hq]; simp only [hkb, BitVec.toNat_ofNat]; have := hN.done _ e544 |>.hi
                                    rw [hat] at this; omega)

end

-- One executor run through `allocate_first_fit`'s call, both arms, then `K328` from the allocator's post.
set_option maxHeartbeats 440000 in
set_option rv_sym.heap true in
/-- **The coefficients' buffer** (label 307): `allocate_first_fit` for 1024 bytes, to `K328` at label 328, or the
halt with `a0 = 2` where it finds no room. -/
theorem f_kb {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hAff : Alloc.AllocateFirstFit.AffSpecT X.env p L.allocateFirstFit.idx)
    (hHalt : HaltH X.env p L.halt.idx)
    (hstop : Stp X p Q) (hk : ∀ r M, K328 X r M → At X p i Q rest 656 r M) {R : Reg → Word} {M : MachineState}
    (hS : S16 X R M) : At X p i Q rest 614 R M := by
  obtain ⟨hF, hI, ⟨h18, h20, h21, h22, h23⟩, h9, h19, chs, t', cb, hC, h26, h8, hH⟩ := hS
  have hR := And.intro hF.2.2.1 (And.intro h9 (And.intro h19 (And.intro h18 (And.intro h20 (And.intro h21
    (And.intro h22 (And.intro h23 (And.intro h26 h8))))))))
  obtain ⟨g, hAg, hhi⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ hb
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env X.top M := hW.after hcM
  have hae := hX.alloc
  have hheap : X.env.alloc.heap = 0xa0002008 := by rw [hae]; rfl
  have hAd : (0xa0002008#64 : Word).toNat = X.env.alloc.heap := by rw [hheap]; rfl
  have hAS : AllocAtS X.env M g (cb :: X.live) := ⟨hAg⟩
  have hstM : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs := hAff.site hae (g := g) (lv := cb :: X.live) (τ := X.τ + alignSize 256) hhi hAd
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts X.env hW
  obtain ⟨ta8, taw, tast⟩ := tr_win hF
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  unfold At
  rv_introT hR
  rv_symTH hp stop [656, 630] with [hL, hn] using [hs]
  · exact hk _ _ (kb_post hX hF hI hin hC hAg hret1_14 hret1_16 hret1_17 hc (by rw [h26])
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by show R .x26 + 128#64 = _ + 128#64; rw [h26]; rfl⟩)
  · have e528 : (X.sp + 528#64).toNat = X.sp.toNat + 528 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e536 : (X.sp + 536#64).toNat = (X.sp + 528#64).toNat + 8 := by
      rw [e528, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hnr : ¬ Room X.env.alloc X.τ (ringSwitchP (X.regs .x13).toNat) := fun hr =>
      galloc_none_not_room hAg.1 hhi ⟨1, rfl⟩ (AffErr.of_eq hret1_16 e536 hc) (by
        unfold Room at hr ⊢
        have : alignSize 256 + alignSize (1024#64 : Word).toNat ≤ ringSwitchP (X.regs .x13).toNat := by
          show alignSize 256 + alignSize 1024 ≤ _
          unfold ringSwitchP; simp only [GenF.Layouts.E.byteSize, Nat.reduceMul]; omega
        omega)
    rv_symTH hp stop [] with [hL, hn] using [hHalt]
    intro fr st r' m' h2
    exact hstop fr st r' m' ⟨h2, .inl hnr⟩

/-- The memory at `memcpy`'s call (label 393): after the powers' allocation, the header, the slot, the mask
`0xaaaa..` (`va`), `0x00ff..`, `pw + 8`, `ALLOCATOR`, and `used` raised. -/
def pwMem (X : Ctx) (m1 : MachineState) (va : Word) : MachineState :=
  ((((((m1.setMem X.sp (X.regs .x11)).setMem (X.sp + 8#64) (X.regs .x10)).setMem (X.sp + 96#64) va).setMem
    (X.sp + 40#64) 0x00ff00ff00ff00ff#64).setMem (X.sp + 48#64) (m1.getMem (X.sp + 528#64) + 8#64)).setMem
    (X.sp + 16#64) 0xa0002008#64).setMem 0xa0002008#64 (m1.getMem 0xa0002008#64 + m1.getMem (X.sp + 544#64))

/-- The memory at label 412: the frame's words stored after `memcpy`. -/
def coefMem (X : Ctx) (m2 : MachineState) (cb : Hole) (v8 pw : Word) : MachineState :=
  ((((((((m2.setMem (X.sp + 64#64) (BitVec.ofNat 64 cb.addr)).setMem (X.sp + 384#64) 0xff000000#64).setMem
    (X.sp + 392#64) 0xff00#64).setMem (X.sp + 296#64) 0x5555555555555555#64).setMem (X.sp + 424#64) v8).setMem
    (X.sp + 416#64) 0x4444444444444444#64).setMem (X.sp + 400#64) 0x2222222222222222#64).setMem
    (X.sp + 408#64) 0x1111111111111111#64).setMem (X.sp + 56#64) pw

set_option hygiene false in
/-- The side conditions of reads through the frame's stores: offsets, and addresses apart (`eo`, `eA`). -/
local macro "fdisch" : tactic => `(tactic| first
  | omega
  | (rw [eo _ (by omega), eo _ (by omega)]; omega)
  | (rw [eo _ (by omega), eA]; omega)
  | (rw [eo _ (by omega)]; omega))

section

variable {X : Ctx} {need : Nat}

-- The allocator after six stores and `used`, the copy read back, twenty-one frame words through three stores' chains.
set_option maxHeartbeats 410000 in
/-- **The powers' buffer allocated and `g` copied into it** (labels 335 to 411): `CoefAt 0`. -/
theorem pw_post (hX : X.Ok need) {r R' : Reg → Word} {M m1 m2 : MachineState} (hF : Fr X r M) (hI : Inp X M)
    (hin : ∀ b ∈ X.live, InHeapB X.env b) {chs : List LeanVM.Parameters.E} {t' : Model.TState} {cb kb : Hole}
    (hC : Ch X M 16 chs t' cb) (hkF : Fresh X kb 1024) (hckb : cb ≠ kb) {g : LHeap}
    (hAg : AllocAt X.env.alloc M g (kb :: cb :: X.live)) (hkbt : kb.addr + kb.size ≤ X.τ + ringSwitchD)
    (s188 : M.getMem (X.at_ 0x188) = BitVec.ofNat 64 cb.addr + 0x80#64) (s20 : M.getMem (X.at_ 0x20) = X.regs .x12)
    (s48 : M.getMem (X.at_ 0x48) = X.regs .x13) (s1f8 : M.getMem (X.at_ 0x1f8) = 64#64)
    (s200 : M.getMem (X.at_ 0x200) = BitVec.ofNat 64 kb.addr) (s208 : M.getMem (X.at_ 0x208) = 0#64)
    (h14 : ∀ a : Word, ¬(StepW X.env (kb :: cb :: X.live) X.sp a ∨ a = X.sp + 528#64 ∨ a = X.sp + 528#64 + 8 ∨
      a = X.sp + 528#64 + 16) → m1.getMem a = (M.setMem (X.sp + 24#64) 0xa0002010#64).getMem a)
    (h16 : (∃ q g', AffNew X.env g (kb :: cb :: X.live) (X.τ + alignSize 256 + alignSize 1024) (128#64).toNat
      (8#64).toNat q g' (X.sp + 528#64).toNat (0xa0002008#64) m1) ∨
      AffErr g (128#64).toNat (8#64).toNat (X.sp + 528#64).toNat m1)
    (h17 : m1.code = (M.setMem (X.sp + 24#64) 0xa0002010#64).code) (hc : ¬ m1.getMem (X.sp + 536#64) = 0#64)
    {va v8 : Word} (hva : va = 0xaaaaaaaaaaaaaaaa#64) (hv8 : v8 = 0x8888888888888888#64)
    (h2_14 : ∀ a : Word, ¬StackW X.env X.sp (fun a => (m1.getMem (X.sp + 528#64)).toNat / 8 * 8 ≤ a.toNat ∧
      a.toNat < (m1.getMem (X.sp + 528#64)).toNat + (128#64).toNat) a → m2.getMem a = (pwMem X m1 va).getMem a)
    (h2_16 : ∀ k < (128#64).toNat, m2.getByte (m1.getMem (X.sp + 528#64) + BitVec.ofNat 64 k) =
      (pwMem X m1 va).getByte (m1.getMem (X.sp + 392#64) + BitVec.ofNat 64 k))
    (h2_18 : m2.code = (pwMem X m1 va).code)
    (hR : R' .x2 = X.sp ∧ R' .x8 = v8 ∧ R' .x9 = 0x5555555555555555#64 ∧ R' .x18 = 0x3333333333333333#64 ∧
      R' .x19 = 0x0f0f0f0f0f0f0f0f#64 ∧ R' .x22 = 0x2222222222222222#64 ∧ R' .x23 = 0x1111111111111111#64 ∧
      R' .x24 = 0x0000ffff0000ffff#64 ∧ R' .x25 = 0x00000000ffffffff#64 ∧ R' .x27 = 0x4444444444444444#64 ∧
      R' .x26 = BitVec.ofNat 64 cb.addr ∧ R' .x12 = 0#64 ∧ R' .x30 = 0#64 ∧ R' .x6 = 0xff000000#64 ∧
      R' .x13 = 0xff00#64) :
    CoefAt X 0 R' (coefMem X m2 cb v8 (m1.getMem (X.sp + 528#64))) := by
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hr := hX.room
  have hn := hX.need_ge
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have ht := hX.win.top_le
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok.2.2.1
  have hheap : X.env.alloc.heap = 0xa0002008 := by rw [hX.alloc]; rfl
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hu8 := X.env.alloc_fields.2.2.1 X.env.alloc.usedOff (by simp)
  have e228 := at_toNat hX (o := 0x228) (by omega)
  have eo : ∀ o : Nat, o < 0x228 → (X.sp + BitVec.ofNat 64 o).toNat = X.sp.toNat + o := fun o ho => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have eA : (0xa0002008#64 : Word).toNat = X.env.alloc.heap := by rw [hheap]; rfl
  have e536 : (X.sp + 536#64).toNat = (X.sp + 528#64).toNat + 8 := by rw [eo 536 (by omega), eo 528 (by omega)]
  have e544 : (X.sp + 544#64).toNat = (X.sp + 528#64).toNat + 16 := by rw [eo 544 (by omega), eo 528 (by omega)]
  obtain ⟨q, g', hN⟩ := AffNew.of_ne h16 e536 hc
  have hq := hN.ptr _ rfl
  have hD := hN.done _ e544
  have stk : ∀ o : Nat, o < 0x228 → (X.sp + BitVec.ofNat 64 o).toNat < X.env.alloc.heap ∨
      X.env.alloc.heap + X.env.alloc.statSize ≤ (X.sp + BitVec.ofNat 64 o).toNat := fun o ho => by
    rw [eo o ho]; omega
  have stk' : ∀ o : Nat, o < 0x228 → (X.sp + BitVec.ofNat 64 o).toNat < X.env.alloc.bottom ∨
      X.env.alloc.top ≤ (X.sp + BitVec.ofNat 64 o).toNat := fun o ho => by
    rw [eo o ho]; omega
  have hD6 : AllocNew X.env g (kb :: cb :: X.live) (X.τ + alignSize 256 + alignSize 1024) (128#64).toNat
      (8#64).toNat q g' (pwMem X m1 va) :=
    (((((hD.under (s' := X.sp) (w := X.regs .x11) (by omega) (by omega)).under (s' := X.sp + 8#64)
      (w := X.regs .x10) (stk 8 (by omega)) (stk' 8 (by omega))).under (s' := X.sp + 96#64) (w := va)
      (stk 96 (by omega)) (stk' 96 (by omega))).under (s' := X.sp + 40#64) (w := 0x00ff00ff00ff00ff#64)
      (stk 40 (by omega)) (stk' 40 (by omega))).under (s' := X.sp + 48#64) (w := m1.getMem (X.sp + 528#64) + 8#64)
      (stk 48 (by omega)) (stk' 48 (by omega))).under (s' := X.sp + 16#64) (w := 0xa0002008#64)
      (stk 16 (by omega)) (stk' 16 (by omega))
  have h128 : alignSize (128#64 : Word).toNat = 128 := alignSize_eq ⟨16, rfl⟩ (by decide)
  have h256 : alignSize 256 = 256 := alignSize_eq ⟨32, rfl⟩ (by decide)
  have hplo := hD.lo
  have hphi := hD.hi
  have hp8 := hD.al8
  rw [h128] at hphi
  set pw : Hole := ⟨q, alignSize (128#64 : Word).toNat⟩ with hpw
  have hpa : pw.addr = q := rfl
  have h8n : (128#64 : Word).toNat = 128 := rfl
  have hpwM : ∀ a : Word, (m1.getMem (X.sp + 528#64)).toNat / 8 * 8 ≤ a.toNat →
      a.toNat < (m1.getMem (X.sp + 528#64)).toNat + (128#64).toNat → pw.Mem a.toNat := fun a h1 h2 => by
    simp only [hpw, Hole.Mem, Hole.stop, h128]; rw [hq] at h1 h2; simp at h2; omega
  -- the writes
  have sW : ∀ o : Nat, o < 0x228 → StepW X.env (kb :: cb :: X.live) (X.at_ 0x228) (X.sp + BitVec.ofNat 64 o) :=
    fun o ho => StepW.stack (by rw [eo o ho]; omega) (by rw [eo o ho, e228]; omega)
  have sW0 : StepW X.env (kb :: cb :: X.live) (X.at_ 0x228) X.sp := StepW.stack (by omega) (by rw [e228]; omega)
  have hW2 : ∀ a, (StepW X.env (kb :: cb :: X.live) X.sp a ∨ a = X.sp + 528#64 ∨ a = X.sp + 528#64 + 8 ∨
      a = X.sp + 528#64 + 16) → StepW X.env (kb :: cb :: X.live) (X.at_ 0x228) a := by
    rintro a (h | h | h | h)
    · exact h.mono (fun b hb => hb) (by rw [e228]; omega)
    · subst h; exact sW 528 (by omega)
    · subst h; exact StepW.stack (by rw [BitVec.toNat_add, eo 528 (by omega)]; simp; omega)
        (by rw [BitVec.toNat_add, eo 528 (by omega), e228]; simp; omega)
    · subst h; exact StepW.stack (by rw [BitVec.toNat_add, eo 528 (by omega)]; simp; omega)
        (by rw [BitVec.toNat_add, eo 528 (by omega), e228]; simp; omega)
  have hfp : FrameW (StepW X.env (kb :: cb :: X.live) (X.at_ 0x228)) M (pwMem X m1 va) := by
    unfold pwMem
    exact (((((((((FrameW.refl _ M).setMem (sW 24 (by omega))).trans ((show FrameW _ _ m1 from h14).mono hW2)
      fun a h => h).setMem sW0).setMem (sW 8 (by omega))).setMem (sW 96 (by omega))).setMem
      (sW 40 (by omega))).setMem (sW 48 (by omega))).setMem (sW 16 (by omega))).setMem
      (StepW.static (by rw [eA]) (by rw [eA]; omega))
  have h2W : ∀ a, StackW X.env X.sp (fun a => (m1.getMem (X.sp + 528#64)).toNat / 8 * 8 ≤ a.toNat ∧
      a.toNat < (m1.getMem (X.sp + 528#64)).toNat + (128#64).toNat) a →
      StepW X.env (kb :: cb :: X.live) (X.at_ 0x228) a := by
    rintro a (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact StepW.stack h1 (by rw [e228]; omega)
    · exact hD.stepW (hpwM a h1 h2)
  have hfm : FrameW (StepW X.env (kb :: cb :: X.live) (X.at_ 0x228)) M m2 :=
    hfp.trans ((show FrameW _ _ m2 from h2_14).mono h2W) fun a h => h
  have hfW : FrameW (StepW X.env (kb :: cb :: X.live) (X.at_ 0x228)) M
      (coefMem X m2 cb v8 (m1.getMem (X.sp + 528#64))) := by
    unfold coefMem
    exact ((((((((hfm.setMem (sW 64 (by omega))).setMem (sW 384 (by omega))).setMem (sW 392 (by omega))).setMem
      (sW 296 (by omega))).setMem (sW 424 (by omega))).setMem (sW 416 (by omega))).setMem
      (sW 400 (by omega))).setMem (sW 408 (by omega))).setMem (sW 56 (by omega))
  have hlv : ∀ b ∈ X.live, b ∈ kb :: cb :: X.live := fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
  have hfL : FrameW (LowW X) M (coefMem X m2 cb v8 (m1.getMem (X.sp + 528#64))) :=
    hfW.mono fun a h => .inl (h.mono hlv (le_refl _))
  have hcf : (coefMem X m2 cb v8 (m1.getMem (X.sp + 528#64))).code = M.code := by
    simp only [coefMem, MachineState.code_setMem, h2_18, pwMem, h17]
  obtain ⟨hpre, hT, hFr, hE⟩ := hC
  have hlen := pre_length hpre
  obtain ⟨-, hcsz, hc8, hclo, hchi, -⟩ := id hFr
  rw [h256] at hcsz
  have hcbv : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by rw [BitVec.toNat_ofNat]; omega
  have hcb : (BitVec.ofNat 64 cb.addr + 0x80#64).toNat = cb.addr + 128 := by
    rw [BitVec.toNat_add, hcbv, BitVec.toNat_ofNat]; omega
  have hT' : Tr X t' (coefMem X m2 cb v8 (m1.getMem (X.sp + 528#64))) :=
    Tr.keep hX hF.1 hF.2.1 hin hT hfW fun a h => h.mono hlv (by rw [e228]; omega)
  have hcbn : ∀ N : MachineState, FrameW (StepW X.env (kb :: cb :: X.live) (X.at_ 0x228)) M N →
      EListAtH N (BitVec.ofNat 64 cb.addr) (chs.map Model.limbs) := fun N hf =>
    elistAtH_keep hE hf fun a h1 h2 => by
      rw [hcbv] at h1 h2
      simp only [List.length_map, hlen] at h2
      exact blk_notW hAg (List.mem_cons_of_mem _ (List.mem_cons_self ..)) h1 (by omega)
  -- reads through the stores
  have r1 : ∀ o : Nat, o < 528 → m1.getMem (X.sp + BitVec.ofNat 64 o) =
      (M.setMem (X.sp + 24#64) 0xa0002010#64).getMem (X.sp + BitVec.ofNat 64 o) := fun o ho => by
    refine h14 _ ?_
    rintro (h | h | h | h)
    · exact not_stepW_hi (by rw [eo o (by omega)]; omega) (by rw [eo o (by omega)]; omega) h
    · have := congrArg BitVec.toNat h; rw [eo o (by omega), eo 528 (by omega)] at this; omega
    · have := congrArg BitVec.toNat h
      rw [eo o (by omega), BitVec.toNat_add, eo 528 (by omega)] at this; simp at this; omega
    · have := congrArg BitVec.toNat h
      rw [eo o (by omega), BitVec.toNat_add, eo 528 (by omega)] at this; simp at this; omega
  have r2 : ∀ o : Nat, o < 0x228 → m2.getMem (X.sp + BitVec.ofNat 64 o) =
      (pwMem X m1 va).getMem (X.sp + BitVec.ofNat 64 o) := fun o ho => by
    refine h2_14 _ ?_
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [eo o ho] at h2; omega
    · rw [eo o ho, hq, h8n] at h2; omega
  have h392 : m1.getMem (X.sp + 392#64) = BitVec.ofNat 64 cb.addr + 0x80#64 := by
    rw [r1 392 (by omega), get_ne (by rw [eo 392 (by omega), eo 24 (by omega)]; omega)]; exact s188
  have hq' : m1.getMem (X.sp + 528#64) = BitVec.ofNat 64 pw.addr :=
    BitVec.eq_of_toNat_eq (by rw [hq, BitVec.toNat_ofNat]; omega)
  -- the copy
  have hl8 : ((chs.drop 8).map Model.limbs).length = 8 := by simp [hlen]
  have hcp : EListAtH m2 (BitVec.ofNat 64 pw.addr) ((chs.drop 8).map Model.limbs) := by
    rw [← hq']
    refine ⟨by rw [hl8, hq]; simp only [GenF.Layouts.E.byteSize]; omega, fun k hk => ?_⟩
    have hcp := copy_pairs (mS := pwMem X m1 va) (mD := m2) (d := m1.getMem (X.sp + 528#64))
      (s := m1.getMem (X.sp + 392#64)) (es := (chs.drop 8).map Model.limbs) (by rw [hq]; exact hp8)
      (by rw [h392, hcb]; omega) (by rw [hl8, hq]; omega) (by rw [hl8, h392, hcb]; omega)
      (fun j hj => h2_16 j (by rw [hl8] at hj; simpa using hj)) (fun k hk => ?_) k hk
    · simpa only [GenF.Layouts.E.byteSize] using hcp
    · rw [hl8] at hk
      have hEp := hcbn _ hfp
      obtain ⟨e0, e1⟩ := hEp.2 (8 + k) (by simp [hlen]; omega)
      have ea : m1.getMem (X.sp + 392#64) + BitVec.ofNat 64 (16 * k) =
          BitVec.ofNat 64 cb.addr + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * (8 + k)) := by
        apply BitVec.eq_of_toNat_eq
        rw [h392, BitVec.toNat_add, hcb, BitVec.toNat_add, hcbv]
        simp only [GenF.Layouts.E.byteSize, BitVec.toNat_ofNat]; omega
      rw [ea]
      simp only [List.getElem_map, List.getElem_drop] at e0 e1 ⊢
      exact ⟨e0, e1⟩
  have sS : ∀ o : Nat, o < 0x228 → X.env.stackLimit.toNat ≤ (X.sp + BitVec.ofNat 64 o).toNat ∧
      (X.sp + BitVec.ofNat 64 o).toNat < X.top.toNat := fun o ho => by rw [eo o ho]; omega
  have hfc : FrameW (fun a : Word => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat) m2
      (coefMem X m2 cb v8 (m1.getMem (X.sp + 528#64))) := by
    unfold coefMem
    exact ((((((((((FrameW.refl _ m2).setMem (sS 64 (by omega))).setMem (sS 384 (by omega))).setMem
      (sS 392 (by omega))).setMem (sS 296 (by omega))).setMem (sS 424 (by omega))).setMem
      (sS 416 (by omega))).setMem (sS 400 (by omega))).setMem (sS 408 (by omega))).setMem (sS 56 (by omega)))
  have hpwf := elistAtH_keep hcp hfc fun a h1 h2 h => by
    have e : (BitVec.ofNat 64 pw.addr).toNat = q := by rw [BitVec.toNat_ofNat]; omega
    rw [e] at h1 h2; rw [hl8] at h2; omega
  -- the allocator
  have hHp : Hp X (coefMem X m2 cb v8 (m1.getMem (X.sp + 528#64))) (pw :: kb :: cb :: X.live) (ringSwitchP 0) := by
    have hA6 := hD6.mem
    have hf3 : FrameW (fun a : Word => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat) ∨
        pw.Mem a.toNat) (pwMem X m1 va) (coefMem X m2 cb v8 (m1.getMem (X.sp + 528#64))) :=
      ((show FrameW _ _ m2 from h2_14).mono fun a h => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨h1, by omega⟩
        · exact .inr (hpwM a h1 h2)).trans (hfc.mono fun a h => .inl h) fun a h => h
    refine ⟨g', allocAt_frame hA6 hf3 fun a ha => ?_, ?_⟩
    · rcases ha with ⟨h1, h2⟩ | hm
      · exact keepA_out hA6.1 ⟨by omega, by omega⟩
      · simp only [hpw, Hole.Mem, Hole.stop, h128] at hm
        exact keepA_live hA6.1 (by omega) (List.mem_cons_self ..) (by simp only [Hole.Mem, Hole.stop]; omega)
    · have := hD6.top
      unfold ringSwitchP allocP
      have h1024 : alignSize 1024 = 1024 := alignSize_eq ⟨128, rfl⟩ (by decide)
      have h128' : alignSize 128 = 128 := alignSize_eq ⟨16, rfl⟩ (by decide)
      simp only [h128, GenF.Layouts.E.byteSize, Nat.reduceMul, h256, h1024, h128', ↓reduceIte] at this ⊢
      omega
  obtain ⟨r2', r8, r9, r18, r19, r22, r23, r24, r25, r27, r26, r12, r30, r6, r13⟩ := hR
  have hpwF : Fresh X pw 128 := fresh_of' hF hlv hD rfl (le_alignSize _)
  have hcpw : cb ≠ pw := fun h => hD.fresh (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hkpw : kb ≠ pw := fun h => hD.fresh (h ▸ List.mem_cons_self ..)
  have hc0 : coefAcc (chs.take 8) (chs.drop 8) 0 = ([], chs.drop 8) := by simp [coefAcc]
  have h30 : m1.getMem (X.sp + 528#64) + 8#64 = BitVec.ofNat 64 (pw.addr + 8) := by
    rw [hq']; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [BitVec.toNat_ofNat]; omega
  have h0 : X.sp + BitVec.ofNat 64 0 = X.sp := BitVec.add_zero _
  have hr0 : m2.getMem X.sp = X.regs .x11 := by
    have := r2 0 (by omega)
    rw [h0] at this
    rw [this]
    unfold pwMem
    simp (disch := fdisch) only [get_ne, MachineState.getMem_setMem_eq]
  refine ⟨Fr.keepL hX hF r2' hfL hcf, Inp.keepL hX hF hI hin hfL, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, r8.trans hv8,
    r9, r18, r19, r22, r23, r24, r25, r27⟩, by decide, chs, t', cb, kb, pw, ⟨⟨hpre, hT', hFr, hcbn _ hfW⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hkF, hpwF, hckb, hcpw, hkpw, hHp, hkbt, ?_, ?_, ?_, ?_⟩, r26, r12, r30, r6, r13, ?_,
    ?_, ?_⟩
  rotate_right 2
  · rw [hc0]
    exact ⟨by simp only [List.map_nil, List.length_nil]; have := hkF.2.2.2.2.1; rw [BitVec.toNat_ofNat]; omega,
      fun k hk => absurd hk (by simp)⟩
  · rw [hc0]; exact hpwf
  all_goals simp only [Ctx.at_, coefMem, h0]
  all_goals simp (disch := fdisch) only [get_ne, MachineState.getMem_setMem_eq, r2, r1, pwMem]
  exacts [hva, hv8, hr0, s20, s48, s1f8, s200, hq', h30, s208]

end

-- One executor run: 84 instructions, `allocate_first_fit` and `memcpy` and the halt, then `memcpy`'s arguments.
set_option maxHeartbeats 1450000 in
set_option rv_sym.heap true in
/-- **The powers' buffer and the masks** (label 328): `allocate_first_fit` for 128 bytes, `memcpy` of `g` into it,
the masks, to `CoefAt 0` at label 412, or the halt with `a0 = 2` where it finds no room. -/
theorem f_pw {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hLk : LinkOk L) (hX : X.Ok need)
    (hAff : Alloc.AllocateFirstFit.AffSpecT X.env p L.allocateFirstFit.idx)
    (hMc : MemcpyGH X.env p L.memcpy.idx GenF.Needs.CompilerBuiltins.Mem.Memcpy)
    (hHalt : HaltH X.env p L.halt.idx)
    (hstop : Stp X p Q) (hk : ∀ r M, CoefAt X 0 r M → At X p i Q rest 824 r M) {R : Reg → Word} {M : MachineState}
    (hS : K328 X R M) : At X p i Q rest 656 R M := by
  obtain ⟨hF, hI, ⟨h18, h20, h21, h22, h23⟩, h9, h19, chs, t', cb, kb, hC, h26, h8, hkF, hckb, hH, hkbt, s188, s20,
    s48, s1f8, s200, s208⟩ := hS
  have hR := And.intro hF.2.2.1 (And.intro h9 (And.intro h19 (And.intro h18 (And.intro h20 (And.intro h21
    (And.intro h22 (And.intro h23 (And.intro h26 h8))))))))
  obtain ⟨g, hAg, hhi⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env X.top M := hW.after hcM
  have hae := hX.alloc
  have hheap : X.env.alloc.heap = 0xa0002008 := by rw [hae]; rfl
  have hAd : (0xa0002008#64 : Word).toNat = X.env.alloc.heap := by rw [hheap]; rfl
  have hAS : AllocAtS X.env M g (kb :: cb :: X.live) := ⟨hAg⟩
  have hstM : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs := hAff.site hae (g := g) (lv := kb :: cb :: X.live) (τ := X.τ + alignSize 256 + alignSize 1024) hhi hAd
  have hda : (L.d_c8_6893a08c.hi + L.d_c8_6893a08c.lo, 0xaaaaaaaaaaaaaaaa#64) ∈ X.env.data := by
    rw [hL.d_c8_6893a08c, hLk.2.2]; exact hX.daaaa
  have hd8 : (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo, 0x8888888888888888#64) ∈ X.env.data := by
    rw [hL.d_c8_d07a1b83, hLk.2.1]; exact hX.d8888
  have hdaw := (hW.data_ok _ hda).1
  have hd8w := (hW.data_ok _ hd8).1
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts X.env hW
  obtain ⟨ta8, taw, tast⟩ := tr_win hF
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  unfold At
  rv_introT hR
  rv_symTH hp stop [824, 674] with [hL, hn] using [hs, hMc]
  all_goals
    have e528 : (X.sp + 528#64).toNat = X.sp.toNat + 528 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  all_goals
    have e536 : (X.sp + 536#64).toNat = (X.sp + 528#64).toNat + 8 := by
      rw [e528, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  all_goals
    have e544 : (X.sp + 544#64).toNat = (X.sp + 528#64).toNat + 16 := by
      rw [e528, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rotate_left 4
  · -- `Err`: the halt (label 2479)
    have hnr : ¬ Room X.env.alloc X.τ (ringSwitchP (X.regs .x13).toNat) := fun hr =>
      galloc_none_not_room hAg.1 hhi ⟨1, rfl⟩ (AffErr.of_eq hret1_16 e536 hc) (by
        unfold Room at hr ⊢
        have : alignSize 256 + alignSize 1024 + alignSize (128#64 : Word).toNat ≤
            ringSwitchP (X.regs .x13).toNat := by
          show alignSize 256 + alignSize 1024 + alignSize 128 ≤ _
          unfold ringSwitchP; simp only [GenF.Layouts.E.byteSize, Nat.reduceMul]; omega
        omega)
    rv_symTH hp stop [] with [hL, hn] using [hHalt]
    intro fr st r' m' h2
    exact hstop fr st r' m' ⟨h2, .inl hnr⟩
  all_goals obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e536 hc
  all_goals have hq := hN.ptr _ rfl
  all_goals have hD := hN.done _ e544
  all_goals
    have e392 : (X.sp + 392#64).toNat = X.sp.toNat + 392 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  all_goals
    have h392 : m1.getMem (X.sp + 392#64) = BitVec.ofNat 64 cb.addr + 0x80#64 := by
      rw [hret1_14 _ ?_]
      · rw [get_ne (by rw [e392, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]; exact s188
      · rintro (h | h | h | h)
        · exact not_stepW_hi (by omega) (by omega) h
        · have := congrArg BitVec.toNat h; rw [e392, e528] at this; omega
        · have := congrArg BitVec.toNat h; rw [e392, BitVec.toNat_add, e528] at this; simp at this; omega
        · have := congrArg BitVec.toNat h; rw [e392, BitVec.toNat_add, e528] at this; simp at this; omega
  all_goals obtain ⟨-, hcsz, hc8, hclo, hchi, -⟩ := id hC.2.2.1
  all_goals have hat : X.env.alloc.top = 0x78000000 := by rw [hae]; rfl
  all_goals
    have hcb : (BitVec.ofNat 64 cb.addr + 0x80#64).toNat = cb.addr + 128 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  all_goals have h256 : alignSize 256 = 256 := alignSize_eq ⟨32, rfl⟩ (by decide)
  all_goals have h128 : alignSize (128#64 : Word).toNat = 128 := alignSize_eq ⟨16, rfl⟩ (by decide)
  all_goals have hplo := hD.lo
  all_goals have hphi := hD.hi
  all_goals have hp8 := hD.al8
  all_goals
    have hdj := blk_disj hD.mem (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))) (fun h => hD.fresh (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  all_goals simp only [h128] at hphi hdj
  · rw [h392, hcb]; right
    have e1 : (BitVec.ofNat 64 ((cb.addr + 128) / 8 * 8)).toNat = cb.addr + 128 := by
      rw [BitVec.toNat_ofNat]; omega
    exact ⟨inWindow_iff.2 (.inl ⟨by rw [e1]; omega, by rw [e1]; simp; omega⟩), .inl (by simp; omega)⟩
  · rw [hq]; right; right; exact ⟨by omega, by simp; omega⟩
  · rw [hq, h392, hcb]; simp; rw [h256] at hcsz; omega
  · have hsx : X.sp.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ X.sp.toNat := by
      have := X.env.layout; omega
    exact hk _ _ (pw_post hX hF hI hin hC hkF hckb hAg hkbt s188 s20 s48 s1f8 s200 s208 hret1_14 hret1_16 hret1_17
      hc (X.env.static_data _ (X.env.static_setMem hret1_15 hsx) _ hda) (X.env.static_data _ hret1_15 _ hd8)
      hret2_14 hret2_16 hret2_18 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- **Part F**: from `SampAt 15` at label 300 to `CoefAt 0` at label 412, or the halt with `a0 = 2` where an
allocation finds no room. -/
theorem partF {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hLk : LinkOk L) (hX : X.Ok need)
    (hAff : Alloc.AllocateFirstFit.AffSpecT X.env p L.allocateFirstFit.idx)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hMc : MemcpyGH X.env p L.memcpy.idx GenF.Needs.CompilerBuiltins.Mem.Memcpy)
    (hHalt : HaltH X.env p L.halt.idx) (hstop : Stp X p Q) (hk : ∀ r M, CoefAt X 0 r M → At X p i Q rest 824 r M)
    {R : Reg → Word} {M : MachineState} (hS : SampAt X 15 R M) : At X p i Q rest 600 R M :=
  f_dup hp hL hX hDup (fun _ _ h => f_kb hp hL hX hAff hHalt hstop
    (fun _ _ h' => f_pw hp hL hLk hX hAff hMc hHalt hstop hk h') h) hS

end Rv64mc.ProofF.RingSwitch2
