/-
  Rv64mcFaithful.ProofF.Whir.NovelEval.Slots

  **A pass's scratch slots**: the products' loop stores only into the frame's slots `[0xb0, 0xe8)` and
  `[0xf8, 0x100)` (the cursors, `b`'s classes, `z_0`, `z_1`), which keeps the passes' frame `LF`, the pass' slots `PS`
  and the ghost allocator.

  ## Main definitions

  * `Stash`, `Scr`, `TW`

  ## Main results

  * `tw_at`, `tw_range`, `tw_wr`, `tw_slot`, `tw_low`, `lf_tw`, `ps_tw`, `hp_tw`, `kbuf_below`
  * `tw_frame`: stores into the scratch slots as a frame
-/

import Rv64mcFaithful.ProofF.Whir.NovelEval.Lemmas

namespace Rv64mc.ProofF.Whir.NovelEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Auto Rv64mc.ProofF.Heap

variable {X : Ctx} {need : Nat} {ret top : Word}

/-- A fact kept out of `omega`'s sight during a run. -/
def Stash (p : Prop) : Prop := p

theorem Stash.mk {p : Prop} (h : p) : Stash p := h

theorem Stash.out {p : Prop} (h : Stash p) : p := h

/-- The scratch slots of a pass. -/
def Scr (o : Nat) : Prop := (0xb0 ≤ o ∧ o < 0xe8) ∨ (0xf8 ≤ o ∧ o < 0x100)

/-- **Stores into the scratch slots.** -/
def TW (X : Ctx) (a : Word) : Prop := ∃ o, Scr o ∧ a = X.at_ o

theorem tw_at {o : Nat} (h : Scr o) : TW X (X.at_ o) := ⟨o, h, rfl⟩

theorem tw_range (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat) {a : Word} (h : TW X a) :
    X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat := by
  obtain ⟨o, ho, rfl⟩ := h
  have h' : o < 0x1c0 := by unfold Scr at ho; omega
  have e := fr_toNat (X := X) (by omega) h'
  simp only [Ctx.at_]
  omega

theorem tw_wr (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat) {a : Word} (h : TW X a) : X.Wr a :=
  .inl (tw_range hsl h)

/-- A slot outside the scratch slots is kept. -/
theorem tw_slot (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat) {M M' : MachineState}
    (hf : FrameW (TW X) M M') {o : Nat} (ho : o < 0x1c0) (hn : ¬ Scr o) :
    M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
  hf _ fun ⟨o', h1, he⟩ => by
    have h' : o' < 0x1c0 := by unfold Scr at h1; omega
    have e := congrArg BitVec.toNat he
    simp only [Ctx.at_] at e
    rw [fr_toNat (by omega) ho, fr_toNat (by omega) h'] at e
    exact hn (by rw [show o = o' by omega]; exact h1)

/-- A word below the stack is kept. -/
theorem tw_low (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat) {M M' : MachineState}
    (hf : FrameW (TW X) M M') {a : Word} (ha : a.toNat < X.env.stackLimit.toNat) : M'.getMem a = M.getMem a :=
  hf _ fun h => by have := tw_range hsl h; omega

/-- **The ghost allocator kept** by stores into the scratch slots. -/
theorem hp_tw (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat) {M M' : MachineState} {own : List Hole}
    {δ : Nat} (h : Hp X M own δ) (hf : FrameW (TW X) M M') : Hp X M' own δ := by
  obtain ⟨g, lv, hA, hp, hf', hhi⟩ := h
  have := X.env.stat_le_stack
  have := X.env.layout
  exact ⟨g, lv, allocAt_frame hA hf fun a ha => by
    have := tw_range hsl ha; exact keepA_out hA.1 ⟨by omega, by omega⟩, hp, hf', hhi⟩

/-- **A buffer owned by `Hp`'s own blocks lies below the stack.** -/
theorem kbuf_below {M M0 : MachineState} {own : List Hole} {δ : Nat} {ptr : Word} {cap t : Nat} {ks : List Word}
    {bs : List Hole} (hH : Hp X M own δ) (hs : ∀ b ∈ bs, b ∈ own) (h : KBuf M0 ptr cap ks t bs) (hc : 0 < cap) :
    ptr.toNat + 8 * cap ≤ X.env.stackLimit.toNat := by
  obtain ⟨g, lv, hA, hsub, -⟩ := hH.own
  have := (kbuf_heap h hA (fun b hb => hsub b (hs b hb)) hc).2.1
  have := X.env.layout
  omega

/-- **The passes' frame kept** by stores into the scratch slots, the basis' blocks among `Hp`'s own. -/
theorem lf_tw (hE : Entry X need ret top) (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat)
    {k : Nat} {bB own : List Hole} {δ : Nat} {r r' : Reg → Word} {M M' : MachineState} (h : LF X k bB r M)
    (hH : Hp X M own δ) (hs : ∀ b ∈ bB, b ∈ own) (hf : FrameW (TW X) M M') (hc : M'.code = M.code)
    (h2 : r' .x2 = X.sp) : LF X k bB r' M' := by
  obtain ⟨hFr, hAr, hSl, hMk, hP, hk, hB⟩ := h
  have hW : FrameW X.Wr M M' := hf.mono fun a h => tw_wr hsl h
  have sl : ∀ o, o < 0x1c0 → ¬ Scr o → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho hn =>
    tw_slot hsl hf ho hn
  have hS : X.env.Static M' := EnvH.static_frameW hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hf fun a ha => by
    have := tw_range hsl ha; have := X.env.layout; omega
  have hpk := pow_le_capK k
  have := Nat.one_le_two_pow (n := k)
  refine ⟨fr_keep hFr hW (fun o h1 h2 => sl o h2 (by unfold Scr; omega)) hS hc h2, ar_keep hE hAr hW, ?_, ?_, hP,
    hk, ?_⟩
  · obtain ⟨s8, s20, s28⟩ := hSl
    exact ⟨(sl _ (by omega) (by unfold Scr; omega)).trans s8, (sl _ (by omega) (by unfold Scr; omega)).trans s20,
      (sl _ (by omega) (by unfold Scr; omega)).trans s28⟩
  · obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11⟩ := hMk
    exact ⟨(sl _ (by omega) (by unfold Scr; omega)).trans m1, (sl _ (by omega) (by unfold Scr; omega)).trans m2,
      (sl _ (by omega) (by unfold Scr; omega)).trans m3, (sl _ (by omega) (by unfold Scr; omega)).trans m4,
      (sl _ (by omega) (by unfold Scr; omega)).trans m5, (sl _ (by omega) (by unfold Scr; omega)).trans m6,
      (sl _ (by omega) (by unfold Scr; omega)).trans m7, (sl _ (by omega) (by unfold Scr; omega)).trans m8,
      (sl _ (by omega) (by unfold Scr; omega)).trans m9, (sl _ (by omega) (by unfold Scr; omega)).trans m10,
      (sl _ (by omega) (by unfold Scr; omega)).trans m11⟩
  · obtain ⟨b1, b2, b3⟩ := hB
    refine ⟨(sl _ (by omega) (by unfold Scr; omega)).trans b1, (sl _ (by omega) (by unfold Scr; omega)).trans b2, ?_⟩
    rw [sl _ (by omega) (by unfold Scr; omega)]
    exact kbuf_keep b3 fun a _ ha => tw_low hsl hf (by have := kbuf_below hH hs b3 (by omega); omega)

/-- **A pass' slots kept** by stores into the scratch slots, the products' blocks among `Hp`'s own. -/
theorem ps_tw (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat) {k t : Nat} {bD own : List Hole}
    {δ : Nat} {M M' : MachineState} (h : PS X k t bD M) (hH : Hp X M own δ) (hs : ∀ b ∈ bD, b ∈ own)
    (hf : FrameW (TW X) M M') : PS X k t bD M' := by
  obtain ⟨hc, hK, p40, p48, p50, p58, p60, p68, p70, p78, p80, p88, p100, p108, p110⟩ := h
  have sl : ∀ o, o < 0x1c0 → ¬ Scr o → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho hn =>
    tw_slot hsl hf ho hn
  have := Nat.one_le_two_pow (n := k)
  refine ⟨hc, ?_, (sl _ (by omega) (by unfold Scr; omega)).trans p40,
    (sl _ (by omega) (by unfold Scr; omega)).trans p48, (sl _ (by omega) (by unfold Scr; omega)).trans p50, ?_,
    (sl _ (by omega) (by unfold Scr; omega)).trans p60,
    (sl _ (by omega) (by unfold Scr; omega)).trans p68, (sl _ (by omega) (by unfold Scr; omega)).trans p70,
    (sl _ (by omega) (by unfold Scr; omega)).trans p78, (sl _ (by omega) (by unfold Scr; omega)).trans p80,
    (sl _ (by omega) (by unfold Scr; omega)).trans p88, (sl _ (by omega) (by unfold Scr; omega)).trans p100,
    (sl _ (by omega) (by unfold Scr; omega)).trans p108, (sl _ (by omega) (by unfold Scr; omega)).trans p110⟩
  · rw [sl _ (by omega) (by unfold Scr; omega)]
    exact kbuf_keep hK fun a _ ha => tw_low hsl hf (by have := kbuf_below hH hs hK (by omega); omega)
  · rw [sl _ (by omega) (by unfold Scr; omega), sl _ (by omega) (by unfold Scr; omega)]; exact p58

/-- **Stores into the scratch slots** frame the memory. -/
macro "tw_frame" : tactic => `(tactic| (
  repeat (first
    | exact FrameW.refl _ _
    | refine FrameW.setMem ?_ (tw_at (by unfold Scr; omega)))))

end Rv64mc.ProofF.Whir.NovelEval
