/-
  Rv64mcFaithful.ProofF.Whir.NovelEval.Lemmas

  **What `novel_eval`'s parts share**: the entry's facts, the frame's offsets as numbers and a frame access's side
  goals (`fr_side`), the cuts' pieces carried through a store to the frame or a frame of the call's write set
  (`fr_keep`, `ar_keep`, `kbuf_keep`, `hp_setMem`), the bounds the cuts imply (`count_lt`, `kbuf_heap`, `bas_heap`).

  ## Main results

  * `Entry.x1`, `Entry.x2`, `Entry.pre`, `Entry.win`, `sp_add_frame`, `sp_toNat`, `fr_toNat`, `top_ge`, `fr_side`
  * `count_lt`, `x11_eq`, `what_lt`, `x13_eq`, `add_toNat`, `kb8`, `eb16`, `ofNat_ne`, `shl3`
  * `fr_keep`, `ar_keep`, `kbuf_keep`, `block_heap`, `kbuf_heap`, `hp_setMem`, `Hp.own`, `bas_heap`, `allocAt_perm`
  * `sm_off`, `wr_at`, `fr_setMem`, `ar_setMem`, `kbuf_out`: a store to the frame or outside a buffer
  * `basW_length`, `dblW_length`, `dotK_zero`
  * `not_step_at`, `callee_at`, `step_wr`: a callee's frame
-/

import Rv64mcFaithful.ProofF.Whir.NovelEval.Parts
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Whir.NovelEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Auto Rv64mc.ProofF.Heap

variable {X : Ctx} {need : Nat} {ret top : Word}

/-! ## The entry -/

theorem Entry.x1 (hE : Entry X need ret top) : X.regs .x1 = ret := hE.1.1.1

theorem Entry.x2 (hE : Entry X need ret top) : X.regs .x2 = top := hE.1.1.2

theorem Entry.pre (hE : Entry X need ret top) : NovelEvalPre X.env X.cs X.what X.live X.τ X.regs X.m :=
  hE.1.2.2.2.1.1.2

theorem Entry.win (hE : Entry X need ret top) : WindowsH X.env top X.m := hE.2

/-- The coefficients' count is small: their limbs end below `2^64`. -/
theorem count_lt (hE : Entry X need ret top) : (X.regs .x10).toNat + 16 * X.count < 2 ^ 64 := by
  have := hE.pre.1.2.1.1
  simpa [Ctx.count, GenF.Layouts.E.byteSize] using this

theorem x11_eq (hE : Entry X need ret top) : X.regs .x11 = BitVec.ofNat 64 X.count := hE.pre.1.1

/-- `what`'s words end below `2^64`. -/
theorem what_lt (hE : Entry X need ret top) : (X.regs .x12).toNat + 8 * X.what.length < 2 ^ 64 :=
  hE.pre.2.2.1.2.1.1

theorem x13_eq (hE : Entry X need ret top) : X.regs .x13 = BitVec.ofNat 64 X.what.length := hE.pre.2.2.1.1

/-! ## The frame -/

/-- The frame's top: `sp + 0x1c0`. -/
theorem sp_add_frame : X.sp + 448#64 = X.regs .x2 := by
  rw [Ctx.sp, BitVec.add_assoc, show (0xfffffffffffffe40#64 + 448#64 : Word) = 0#64 from rfl, BitVec.add_zero]

theorem sp_toNat (h : 0x1c0 ≤ (X.regs .x2).toNat) : X.sp.toNat = (X.regs .x2).toNat - 0x1c0 :=
  Rv64mc.ProofF.Heap.toNat_neg rfl h

theorem fr_toNat {o : Nat} (h : 0x1c0 ≤ (X.regs .x2).toNat) (ho : o < 0x1c0) :
    (X.sp + BitVec.ofNat 64 o).toNat = (X.regs .x2).toNat - 0x1c0 + o := by
  have := (X.regs .x2).isLt
  rw [BitVec.toNat_add, sp_toNat h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.NovelEval.Link} {n : Nat}
  {m : MachineState}

/-- The frame's room: `0x1c0 ≤ top`. -/
theorem top_ge (F : Fx env p i L n top m) : 0x1c0 ≤ top.toNat := by
  have := F.room; omega

/-- A frame access's side goals: its window, its alignment, no code at a store. -/
macro "fr_side" htop:term:max hwin:term:max hcode:term:max : tactic => `(tactic| first
  | (rw [inWindow_iff, fr_toNat $htop] <;> omega)
  | (rw [fr_toNat $htop] <;> omega)
  | (refine (WindowsH.after $hwin ?_).noCodeAt ?_ (by decide)
     · first | (simp only [MachineState.code_setMem]; exact $hcode) | exact $hcode
     · rw [inWindow_iff, fr_toNat $htop] <;> omega))

/-! ## Pieces of the cuts kept -/

theorem add_toNat {a : Word} {k : Nat} (h : a.toNat + k < 2 ^ 64) : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

theorem kb8 : GenF.Layouts.K.byteSize = 8 := rfl

theorem eb16 : GenF.Layouts.E.byteSize = 16 := rfl

/-- **The arguments kept** by a frame of the call's write set (`KeptH`: the slices lie outside it). -/
theorem ar_keep (hE : Entry X need ret top) {M M' : MachineState} (h : Ar X M) (hf : FrameW X.Wr M M') :
    Ar X M' := by
  unfold Ar EListAtH KListAtH at *
  obtain ⟨⟨hc, hcs⟩, hw, hws⟩ := h
  have kc := hE.pre.2.1
  have kw := hE.pre.2.2.2
  simp only [eb16, kb8, List.length_map] at hc hcs kc kw hw hws ⊢
  refine ⟨⟨hc, fun k hk => ?_⟩, hw, fun k hk => ?_⟩
  · obtain ⟨e0, e1⟩ := hcs k hk
    simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at e0 e1 ⊢
    have a0 : ((X.regs .x10 + BitVec.ofNat 64 (16 * k)) + BitVec.ofNat 64 0).toNat = (X.regs .x10).toNat + 16 * k := by
      rw [add_toNat (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), Nat.add_zero]
    have a1 : ((X.regs .x10 + BitVec.ofNat 64 (16 * k)) + BitVec.ofNat 64 8).toNat =
        (X.regs .x10).toNat + 16 * k + 8 := by
      rw [add_toNat (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]
    exact ⟨(hf _ (kc _ (by omega) (by omega))).trans e0, (hf _ (kc _ (by omega) (by omega))).trans e1⟩
  · have a0 : (X.regs .x12 + BitVec.ofNat 64 (8 * k)).toNat = (X.regs .x12).toNat + 8 * k := add_toNat (by omega)
    exact (hf _ (kw _ (by omega) (by omega))).trans (hws k hk)

/-- **The frame kept** by a frame of the call's write set missing the saves, the static data and the code kept. -/
theorem fr_keep {r r' : Reg → Word} {M M' : MachineState} (h : Fr X r M) (hf : FrameW X.Wr M M')
    (hs : ∀ o, 0x158 ≤ o → o < 0x1c0 → M'.getMem (X.at_ o) = M.getMem (X.at_ o)) (hS : X.env.Static M')
    (hc : M'.code = M.code) (h2 : r' .x2 = X.sp) : Fr X r' M' := by
  obtain ⟨-, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hF, -, hcode⟩ := h
  refine ⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hF.trans hf fun _ h => h, hS, hc.trans hcode⟩
  · rw [hs _ (by omega) (by omega)]; exact s1
  · rw [hs _ (by omega) (by omega)]; exact s2
  · rw [hs _ (by omega) (by omega)]; exact s3
  · rw [hs _ (by omega) (by omega)]; exact s4
  · rw [hs _ (by omega) (by omega)]; exact s5
  · rw [hs _ (by omega) (by omega)]; exact s6
  · rw [hs _ (by omega) (by omega)]; exact s7
  · rw [hs _ (by omega) (by omega)]; exact s8
  · rw [hs _ (by omega) (by omega)]; exact s9
  · rw [hs _ (by omega) (by omega)]; exact s10
  · rw [hs _ (by omega) (by omega)]; exact s11
  · rw [hs _ (by omega) (by omega)]; exact s12
  · rw [hs _ (by omega) (by omega)]; exact s13

/-- **A buffer kept** where its words are. -/
theorem kbuf_keep {M M' : MachineState} {ptr : Word} {cap t : Nat} {ks : List Word} {bs : List Hole}
    (h : KBuf M ptr cap ks t bs)
    (hk : ∀ a : Word, ptr.toNat ≤ a.toNat → a.toNat < ptr.toNat + 8 * cap → M'.getMem a = M.getMem a) :
    KBuf M' ptr cap ks t bs := by
  unfold KBuf at *
  obtain ⟨hb, hlt, hl, hw⟩ := h
  simp only [kb8] at hlt hw ⊢
  refine ⟨hb, hlt, hl, fun j hj ht => ?_⟩
  have a0 : (ptr + BitVec.ofNat 64 (8 * j)).toNat = ptr.toNat + 8 * j := add_toNat (by omega)
  exact (hk _ (by omega) (by omega)).trans (hw j hj ht)

/-- A block in use lies in the heap. -/
theorem block_heap {ae : AllocEnv} {M : MachineState} {g : LHeap} {lv : List Hole} {b : Hole}
    (hA : AllocAt ae M g lv) (hb : b ∈ lv) : ae.bottom ≤ b.addr ∧ b.stop ≤ ae.top ∧ 8 ∣ b.addr := by
  obtain ⟨⟨hbot, htop, hc, -⟩, -⟩ := hA
  have := hc.block b hb
  exact ⟨hbot ▸ this.2.2.2.1, htop ▸ this.2.2.2.2, this.2.1⟩

/-- **A buffer owning blocks in use lies in the heap.** -/
theorem kbuf_heap {ae : AllocEnv} {M M0 : MachineState} {g : LHeap} {lv : List Hole} {ptr : Word} {cap t : Nat}
    {ks : List Word} {bs : List Hole} (h : KBuf M0 ptr cap ks t bs) (hA : AllocAt ae M g lv) (hb : ∀ b ∈ bs, b ∈ lv)
    (hc : 0 < cap) : ae.bottom ≤ ptr.toNat ∧ ptr.toNat + 8 * cap ≤ ae.top ∧ 8 ∣ ptr.toNat := by
  obtain ⟨hB, -⟩ := h
  rcases hB with ⟨h0, -⟩ | ⟨-, b, rfl, ha, hs⟩
  · simp only [GenF.Layouts.K.byteSize] at h0; omega
  · obtain ⟨h1, h2, h3⟩ := block_heap hA (hb b (by simp))
    have := le_alignSize (GenF.Layouts.K.byteSize * cap)
    simp only [Hole.stop, kb8] at h2 this hs
    rw [hs] at h2
    omega

/-- **The ghost allocator kept** by a store to the stack. -/
theorem hp_setMem {M : MachineState} {own : List Hole} {δ : Nat} {a v : Word} (h : Hp X M own δ)
    (ha : X.env.stackLimit.toNat ≤ a.toNat) : Hp X (M.setMem a v) own δ := by
  obtain ⟨g, lv, hA, hp, hf', hhi⟩ := h
  have := X.env.stat_le_stack
  have := X.env.layout
  exact ⟨g, lv, allocAt_setMem hA (keepA_out hA.1 ⟨by omega, by omega⟩), hp, hf', hhi⟩

/-! ## A store to the frame -/

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h (by
  have := congrArg BitVec.toNat e
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)

/-- Another slot of a frame, kept by a store. -/
theorem sm_off {M : MachineState} {t v : Word} {c d : Nat} (hc : c < 2 ^ 64) (hd : d < 2 ^ 64) (h : c ≠ d) :
    (M.setMem (t + BitVec.ofNat 64 d) v).getMem (t + BitVec.ofNat 64 c) = M.getMem (t + BitVec.ofNat 64 c) :=
  MachineState.getMem_setMem_ne fun he => ofNat_ne hc hd h ((BitVec.add_right_inj t).1 he)

/-- A frame slot is in the call's write set. -/
theorem wr_at (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat) {o : Nat} (ho : o < 0x1c0) :
    X.Wr (X.sp + BitVec.ofNat 64 o) :=
  .inl ⟨by rw [fr_toNat (by omega) ho]; omega, by rw [fr_toNat (by omega) ho]; omega⟩

/-- **The frame kept** by a store to a slot below the saves. -/
theorem fr_setMem {r : Reg → Word} {M : MachineState} {v : Word} (h : Fr X r M)
    (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat) {o : Nat} (ho : o + 8 ≤ 0x158) :
    Fr X r (M.setMem (X.sp + BitVec.ofNat 64 o) v) := by
  refine fr_keep h ((FrameW.refl _ M).setMem (wr_at hsl (by omega))) (fun o' h1 h2 => sm_off (by omega) (by omega)
    (by omega)) (EnvH.static_setMem_stack h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_) (MachineState.code_setMem ..) h.1
  rw [fr_toNat (by omega) (by omega)]; omega

/-- **The arguments kept** by a store to the frame. -/
theorem ar_setMem (hE : Entry X need ret top) {M : MachineState} {v : Word} (h : Ar X M)
    (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat) {o : Nat} (ho : o < 0x1c0) :
    Ar X (M.setMem (X.sp + BitVec.ofNat 64 o) v) :=
  ar_keep hE h ((FrameW.refl _ M).setMem (wr_at hsl ho))

/-- **A buffer kept** by a store outside its bytes. -/
theorem kbuf_out {M : MachineState} {ptr a v : Word} {cap t : Nat} {ks : List Word} {bs : List Hole}
    (h : KBuf M ptr cap ks t bs) (ha : a.toNat < ptr.toNat ∨ ptr.toNat + 8 * cap ≤ a.toNat) :
    KBuf (M.setMem a v) ptr cap ks t bs :=
  kbuf_keep h fun b h1 h2 => MachineState.getMem_setMem_ne fun e => by subst e; omega

/-! ## Words and the Model -/

theorem basW_length (X : Ctx) (k : Nat) : (basW X k).length = 2 ^ k := by
  simp only [basW, List.length_map, basK_length]

theorem dblW_length (X : Ctx) (k : Nat) : (dblW X k).length = 2 ^ k := by
  simp only [dblW, List.length_map, basK_length]

theorem shl3 (c : Nat) : BitVec.ofNat 64 c <<< 3 = BitVec.ofNat 64 (8 * c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mul_mod,
    Nat.mul_comm]

theorem dotK_zero (X : Ctx) (k : Nat) : dotK X k 0 = 0 := by
  simp [dotK, Model.sumRust_eq, LeanVM.Protocol.Verifier.sumE]

/-- The own blocks of `Hp` are in use. -/
theorem Hp.own {M : MachineState} {own : List Hole} {δ : Nat} (h : Hp X M own δ) :
    ∃ g lv, AllocAt X.env.alloc M g lv ∧ (∀ b ∈ own, b ∈ lv) ∧ g.list.hi ≤ X.τ + δ := by
  obtain ⟨g, lv, hA, hp, -, hhi⟩ := h
  exact ⟨g, lv, hA, fun b hb => hp.mem_iff.2 (List.mem_append_left _ hb), hhi⟩

/-- **The basis lies in the heap**, so its capacity is small. -/
theorem bas_heap {M : MachineState} {k : Nat} {bB : List Hole} {δ : Nat} (hB : BasAt X M k bB) (hH : Hp X M bB δ) :
    X.env.alloc.bottom ≤ (M.getMem (X.at_ 0x130)).toNat ∧
      (M.getMem (X.at_ 0x130)).toNat + 8 * capK k ≤ X.env.alloc.top ∧ 8 ∣ (M.getMem (X.at_ 0x130)).toNat ∧
      2 ^ k ≤ capK k := by
  obtain ⟨g, lv, hA, hsub, -⟩ := hH.own
  have := pow_le_capK k
  have := Nat.one_le_two_pow (n := k)
  exact ⟨(kbuf_heap hB.2.2 hA hsub (by omega)).1, (kbuf_heap hB.2.2 hA hsub (by omega)).2.1,
    (kbuf_heap hB.2.2 hA hsub (by omega)).2.2, pow_le_capK k⟩

/-! ## A callee's frame -/

/-- A slot of the frame is outside a callee's write set (its stack below `sp`, the allocator's static, the heap). -/
theorem not_step_at (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat) {lv : List Hole} {o : Nat}
    (ho : o < 0x1c0) : ¬ StepW X.env lv X.sp (X.sp + BitVec.ofNat 64 o) := by
  have e := fr_toNat (X := X) (by omega) ho
  have e0 := sp_toNat (X := X) (by omega)
  have := X.env.stat_le_stack
  have := X.env.layout
  rintro (h | h | h | h)
  · omega
  · exact h
  · omega
  · omega

/-- **A callee keeps the frame.** -/
theorem callee_at (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat) {lv : List Hole}
    {M m1 : MachineState} (hf : ∀ a, ¬ StepW X.env lv X.sp a → m1.getMem a = M.getMem a) {o : Nat}
    (ho : o < 0x1c0) : m1.getMem (X.sp + BitVec.ofNat 64 o) = M.getMem (X.sp + BitVec.ofNat 64 o) :=
  hf _ (not_step_at hsl ho)

/-- **A callee's write set within the call's**, for a live set without the function's own blocks `own`. -/
theorem step_wr (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat) {lv own : List Hole}
    (hp : lv.Perm (own ++ X.live)) {a : Word} (h : StepW X.env lv X.sp a) : X.Wr a := by
  have e0 := sp_toNat (X := X) (by omega)
  rcases h with h | h | h | ⟨h1, h2, h3⟩
  · exact .inl ⟨h.1, by omega⟩
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr ⟨h1, h2, fun ⟨c, hc, _, hm⟩ => h3 ⟨c, hp.mem_iff.2 (List.mem_append_right _ hc),
      List.not_mem_nil, hm⟩⟩))

theorem allocAt_perm {ae : AllocEnv} {m : MachineState} {h : LHeap} {live live' : List Hole}
    (hA : AllocAt ae m h live) (hp : live.Perm live') : AllocAt ae m h live' := by
  obtain ⟨⟨hb, ht, hc, hu⟩, rest⟩ := hA
  exact ⟨⟨hb, ht, hc.perm hp, by rw [hu]; exact (hp.map Hole.size).sum_eq⟩, rest⟩

end Rv64mc.ProofF.Whir.NovelEval
