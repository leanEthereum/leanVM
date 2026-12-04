/-
  Rv64mcFaithful.ProofF.Whir.Closure1.P3

  **B3** (labels 149 to 186) of `verify_stacked_opening`'s closure 1: from CT (pc 298) `dot(&scales, &weights)`
  (`b3_dot`, to `B3At156`; its stop is the closure's by `basis_of_wsOf`), the weights' buffer freed where `n > 0`
  (`b3_free`: `deallocate` through `DeallocSpecTC.site`, then `used -= size`, to `B3At172` with the entry's blocks in
  use; with no claim the branch at 156 skips to 172), and the epilogue (`b3_epi`) to the return through `Rets`.

  ## Main definitions

  * `B3At156`, `B3At172`: the states after `dot` and before the epilogue

  ## Main results

  * `b3_dot`, `b3_free`, `b3_epi`: the three runs
  * `b3_proof`: `B3Goal`
-/

import Rv64mcFaithful.ProofF.Whir.Closure1.Lemmas
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.Shared.Lemmas.Block
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Whir.Closure1

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Heap

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.VerifyStackedOpening.Closure1.Link}
  {n need : Nat}

/-! ## The frame -/

theorem b3_sp_toNat {X : Ctx} (h : 0xc0 ≤ (X.regs .x2).toNat) : X.sp.toNat = (X.regs .x2).toNat - 0xc0 :=
  toNat_neg rfl h

theorem b3_at_toNat {X : Ctx} (h : 0xc0 ≤ (X.regs .x2).toNat) {o : Nat} (ho : o < 0xc0) :
    (X.at_ o).toNat = (X.regs .x2).toNat - 0xc0 + o := by
  have := (X.regs .x2).isLt
  rw [Ctx.at_, BitVec.toNat_add, b3_sp_toNat h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- **The frame kept** by a frame inside the call's write set missing the saves, the static data and the code
kept. -/
theorem b3_fr_keep {X : Ctx} {r r' : Reg → Word} {M M' : MachineState} (h : Fr X r M) {W : Word → Prop}
    (hf : FrameW W M M') (hW : ∀ a, W a → X.Wr a)
    (hs : ∀ o, 0x58 ≤ o → o < 0xc0 → M'.getMem (X.at_ o) = M.getMem (X.at_ o)) (hS : X.env.Static M')
    (hc : M'.code = M.code) (h2 : r' .x2 = X.sp) : Fr X r' M' := by
  obtain ⟨-, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hF, -, hcode⟩ := h
  refine ⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hF.trans hf hW, hS, hc.trans hcode⟩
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

/-- The callee's stack below the frame is in the call's write set. -/
theorem b3_stack_wr {X : Ctx} (hsp : X.sp.toNat ≤ (X.regs .x2).toNat) {a : Word}
    (h : StackW X.env X.sp (fun _ => False) a) : X.Wr a := by
  rcases h with h | h
  · exact .inl ⟨h.1, by omega⟩
  · exact h.elim

/-- A word of a readable 24 bytes from an 8-aligned address: in a window, aligned. -/
theorem b3_win {env : EnvH} {sp a : Word} (h8 : a.toNat % 8 = 0) (hR : ReadOk env sp a 24) {o : Nat}
    (ho : o + 8 ≤ 24) (ho8 : o % 8 = 0) :
    inWindow (a + BitVec.ofNat 64 o) 8 = true ∧ (a + BitVec.ofNat 64 o).toNat % 8 = 0 := by
  rcases hR with h | ⟨hw, -⟩
  · omega
  have ha := a.isLt
  rw [inWindow_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw
  have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [inWindow_iff, e]; constructor <;> omega

/-- Facts a run does not read, hidden from the executor's closers. -/
@[irreducible] def B3Stash (p : Prop) : Prop := p

theorem B3Stash.mk {p : Prop} (h : p) : B3Stash p := by unfold B3Stash; exact h

theorem B3Stash.out {p : Prop} (h : B3Stash p) : p := by unfold B3Stash at h; exact h

/-! ## The states -/

/-- **At label 156** (`dot` returned): the frame, `16 n` at `0x20`, the buffer at `wp` (in `x19`), `n` in `x8`, the
allocator static in `x18`, the allocator, the value in `a0`, `a1`. -/
def B3At156 (X : Ctx) (wp : Word) (bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ M.getMem (X.at_ 0x20) = BitVec.ofNat 64 (GenF.Layouts.E.byteSize * X.cs.length) ∧
    BufH wp (GenF.Layouts.E.byteSize * X.cs.length) bW ∧
    r .x8 = BitVec.ofNat 64 X.cs.length ∧ r .x18 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x19 = wp ∧
    Hp X M bW (wδ X.cs.length) ∧
    ∃ v, basisRust X.cs X.scales X.pt = some v ∧ r .x10 = (Model.limbs v).1 ∧ r .x11 = (Model.limbs v).2

/-- **At label 172**: the frame, the blocks in use the entry's, the value in `a0`, `a1`. -/
def B3At172 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ (∃ g, AllocAt X.env.alloc M g X.live) ∧
    ∃ v, basisRust X.cs X.scales X.pt = some v ∧ r .x10 = (Model.limbs v).1 ∧ r .x11 = (Model.limbs v).2

/-! ## `dot` (labels 149 to 155) -/

/-- **The weights' slice** at `(wp, n)`. -/
theorem b3_wslice {X : Ctx} {M : MachineState} {wp sp : Word} {ws : List E} {bW : List Hole} {δ : Nat}
    (hW : Wb X M wp ws bW) (hH : Hp X M bW δ) (hl : ws.length = X.cs.length)
    (hwin : 0x10000000 ≤ X.env.alloc.bottom ∧ X.env.alloc.top ≤ 0x78000000)
    (htop : X.env.alloc.top ≤ X.env.stackLimit.toNat) :
    ESliceH X.env sp wp (BitVec.ofNat 64 X.cs.length) ws M := by
  obtain ⟨hB, -, hel⟩ := hW
  obtain ⟨g, lv, hA, hpm, -, -⟩ := hH
  refine ⟨by rw [hl], hel, ?_⟩
  rcases hB with ⟨h0, -⟩ | ⟨hpos, b, rfl, hba, hbs⟩
  · left; apply List.eq_nil_of_length_eq_zero; simp only [GenF.Layouts.E.byteSize] at h0; omega
  · right
    obtain ⟨h1, h2, h3⟩ := allocAt_block hA (hpm.symm.subset (by simp) : b ∈ lv)
    have := le_alignSize (GenF.Layouts.E.byteSize * X.cs.length)
    rw [hl, ← hba]
    simp only [GenF.Layouts.E.byteSize] at this hbs ⊢
    refine ⟨h3, inWindow_iff.2 (.inl ⟨by omega, by omega⟩), .inl (by omega)⟩

/-- **`scales`' slice**, from the entry's and the words kept. -/
theorem b3_sslice {X : Ctx} {M : MachineState} (hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m)
    (hK : Kp X M) (hsp : X.sp.toNat ≤ (X.regs .x2).toNat) :
    ESliceH X.env X.sp (M.getMem (M.getMem (X.regs .x10 + 16#64) + 8#64))
      (M.getMem (M.getMem (X.regs .x10 + 16#64) + 16#64)) X.scales M := by
  obtain ⟨-, -, k16, -, k8, k16', hE, -⟩ := hK
  obtain ⟨-, -, -, -, -, -, -, -, ⟨hl, -, h3⟩, -⟩ := hP
  rw [k16, k8, k16']
  refine ⟨hl, hE, ?_⟩
  rcases h3 with h | ⟨a, b, c | c⟩
  · exact .inl h
  · exact .inr ⟨a, b, .inl c⟩
  · exact .inr ⟨a, b, .inr (hsp.trans c)⟩

/-- **`dot`'s return** to `B3At156`: its frame (its stack below `sp`) keeps the frame's slots, the allocator. -/
theorem b3_d156 {X : Ctx} {wp : Word} {bW : List Hole} {r r' : Reg → Word} {M m1 : MachineState}
    (htop : 0xc0 ≤ (X.regs .x2).toNat) (hFr : Fr X r M)
    (w20 : M.getMem (X.at_ 0x20) = BitVec.ofNat 64 (GenF.Layouts.E.byteSize * X.cs.length))
    (hB : BufH wp (GenF.Layouts.E.byteSize * X.cs.length) bW) (hH : Hp X M bW (wδ X.cs.length))
    (hf : FrameW (StackW X.env X.sp fun _ => False) M m1) (hS : X.env.Static m1) (hc : m1.code = M.code)
    (e2 : r' .x2 = X.sp) (e8 : r' .x8 = BitVec.ofNat 64 X.cs.length)
    (e18 : r' .x18 = BitVec.ofNat 64 X.env.alloc.heap) (e19 : r' .x19 = wp)
    (hv : ∃ v, basisRust X.cs X.scales X.pt = some v ∧ r' .x10 = (Model.limbs v).1 ∧
      r' .x11 = (Model.limbs v).2) : B3At156 X wp bW r' m1 := by
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hsp := b3_sp_toNat htop
  have hsl : ∀ o, o < 0xc0 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => hf _ fun hw => by
    have := b3_at_toNat htop ho
    rcases hw with hw | hw <;> [omega; exact hw]
  obtain ⟨g, lv, hA, hpm, hfr, hhi⟩ := hH
  refine ⟨b3_fr_keep hFr hf (fun a h => b3_stack_wr (by omega) h) (fun o _ h2 => hsl o h2) hS hc e2,
    (hsl 0x20 (by norm_num)).trans w20, hB, e8, e18, e19, ⟨g, lv, allocAt_keep hA hf fun a h => ?_, hpm, hfr, hhi⟩,
    hv⟩
  rcases h with h | h
  · omega
  · exact h.elim

set_option rv_sym.heap true in
/-- **Labels 149 to 155**: `dot(&scales, &weights)`, to `B3At156` or `dot`'s stop. -/
theorem b3_dot {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {wp : Word} {ws : List E} {bW : List Hole} {r : Reg → Word}
    {M : MachineState} (k : ∀ r M, B3At156 X wp bW r M → AtV p i Q ret top rest 312 r M)
    (hC : CTAt X wp ws bW r M) : AtV p i Q ret top rest 298 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨hFr, hK, w20, hws, hWb, r8, r10, r18, r19, hHp⟩ := hC
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hal := F.al
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hP := hE.1.2.2.2.1.1.2
  have h2 := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htop : 0xc0 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hsp : X.sp.toNat = top.toNat - 0xc0 := by rw [b3_sp_toNat htop, hx2]
  have hWM : WindowsH X.env top M := hW.after hcode
  have hl := wsOf_length le_rfl hws
  have hG1 := b3_sslice hP hK (by rw [hsp, hx2]; omega)
  have hG2 := b3_wslice (sp := X.sp) hWb hHp hl ⟨hwf.2.2.2.2.1, hwf.2.2.2.2.2.2.1⟩
    (by have := X.env.layout; omega)
  have hb := basis_of_wsOf (scales := X.scales) hws
  have hDot := F.hDot X.scales ws
  have hp := F.hp
  have hL := F.hL
  obtain ⟨a8, aR, -, -, -, s8, sR, -⟩ := hP
  have k16 : M.getMem (X.regs .x10 + 16#64) = X.sh := hK.2.2.1
  have hw1 := b3_win (o := 16) a8 aR (by norm_num) (by norm_num)
  have hw2 : inWindow (M.getMem (X.regs .x10 + 16#64) + 8#64) 8 = true ∧
      (M.getMem (X.regs .x10 + 16#64) + 8#64).toNat % 8 = 0 := by
    rw [k16]; exact b3_win (o := 8) s8 sR (by norm_num) (by norm_num)
  have hw3 : inWindow (M.getMem (X.regs .x10 + 16#64) + 16#64) 8 = true ∧
      (M.getMem (X.regs .x10 + 16#64) + 16#64).toNat % 8 = 0 := by
    rw [k16]; exact b3_win (o := 16) s8 sR (by norm_num) (by norm_num)
  obtain ⟨hw1a, hw1b⟩ := hw1
  obtain ⟨hw2a, hw2b⟩ := hw2
  obtain ⟨hw3a, hw3b⟩ := hw3
  have hfin := fun (r' : Reg → Word) (m1 : MachineState) => b3_d156 (r' := r') (m1 := m1) htop hFr w20 hWb.1 hHp
  have stash := B3Stash.mk (And.intro hfin <| And.intro hb <| And.intro hS <| k)
  clear hfin hb hS k hFr hK w20 hws hWb hHp hE hl a8 aR s8 sR k16
  have hR := And.intro h2 (And.intro r8 (And.intro r10 (And.intro r18 r19)))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [312] with [hL] using [hDot]
  all_goals obtain ⟨hfin, hb, hS, k⟩ := stash.out
  · exact hw1a
  · exact hw2a
  · exact hw3a
  · exact hG1.2.1.2
  · exact hG1.2.2
  · exact hG2.2.1.2
  · exact hG2.2.2
  · intro fr st r' m' ⟨h10, hn⟩ ha
    exact hS fr st r' m' ⟨h10, .inr (hb.trans hn)⟩ ha
  · obtain ⟨v, hd, h10, h11⟩ := hret1_16
    exact k _ _ (hfin _ m1 hret1_14 hret1_15 hret1_17 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..)
      ⟨v, hb.trans hd, (Tactic.rf_get_x10 ..).trans h10, (Tactic.rf_get_x11 ..).trans h11⟩)

/-! ## The buffer's free -/

theorem b3_allocAt_perm {ae : AllocEnv} {m : MachineState} {h : LHeap} {live live' : List Hole}
    (hA : AllocAt ae m h live) (hp : live.Perm live') : AllocAt ae m h live' := by
  obtain ⟨⟨hb, ht, hc, hu⟩, rest⟩ := hA
  exact ⟨⟨hb, ht, hc.perm hp, by rw [hu]; exact (hp.map Hole.size).sum_eq⟩, rest⟩

/-- **With no claim**, `B3At156` is `B3At172`: no buffer, the blocks in use the entry's. -/
theorem b3_e172_zero {X : Ctx} {wp : Word} {r r' : Reg → Word} {M : MachineState} (hD : B3At156 X wp [] r M)
    (e2 : r' .x2 = X.sp) (e10 : r' .x10 = r .x10) (e11 : r' .x11 = r .x11) : B3At172 X r' M := by
  obtain ⟨hFr, -, -, -, -, -, ⟨g, lv, hA, hpm, -, -⟩, v, hv, h10, h11⟩ := hD
  exact ⟨b3_fr_keep hFr (FrameW.refl (fun _ => False) M) (fun _ h => h.elim) (fun _ _ _ => rfl)
    hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl e2, ⟨g, b3_allocAt_perm hA hpm⟩, v, hv, e10.trans h10, e11.trans h11⟩

/-- **After the buffer's free** of its block `b` (`deallocate`'s post: the frame of the blocks still in use, the
allocator without `b` after `used -= size`): B3At172. -/
theorem b3_e172_free {X : Ctx} {b : Hole} {g' : LHeap} {lv : List Hole} {r r' : Reg → Word}
    {M m1 : MachineState} {w : Word} (hae : X.env.alloc = AllocEnv.image) (htop : 0xc0 ≤ (X.regs .x2).toNat)
    (hlo : X.env.stackLimit.toNat + 0xc0 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hFr : Fr X r M) (hpm : lv.Perm ([b] ++ X.live)) (hfr : ∀ c ∈ [b], c ∉ X.live)
    (hk : ∀ a, ¬ StepW X.env (lv.erase b) X.sp a → m1.getMem a = M.getMem a) (hS1 : X.env.Static m1)
    (hc1 : m1.code = M.code)
    (hA2 : AllocAt X.env.alloc (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) g' (lv.erase b))
    (e2 : r' .x2 = X.sp)
    (hv : ∃ v, basisRust X.cs X.scales X.pt = some v ∧ r' .x10 = (Model.limbs v).1 ∧
      r' .x11 = (Model.limbs v).2) :
    B3At172 X r' (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) := by
  have hsp := b3_sp_toNat htop
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  have hsl0 := X.env.stackLimit.isLt
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hbX : b ∉ X.live := hfr b (by simp)
  have hpe : (lv.erase b).Perm X.live := by
    have := hpm.erase b
    rwa [List.singleton_append, List.erase_cons_head] at this
  have hlvE : ∀ c ∈ X.live, c ∈ lv.erase b := fun c hc => hpe.symm.subset hc
  have hs0 : 0 < X.env.alloc.statSize := by rw [hae]; decide
  refine ⟨b3_fr_keep hFr (W := fun a => StepW X.env (lv.erase b) X.sp a ∨ a = BitVec.ofNat 64 X.env.alloc.heap)
    (fun a ha => ?_) (fun a ha => ?_) (fun o h1 h2 => ?_) ?_ (by rw [MachineState.code_setMem, hc1]) e2,
    ⟨g', b3_allocAt_perm hA2 hpe⟩, hv⟩
  · rw [MachineState.getMem_setMem_ne fun e => ha (.inr e)]
    exact hk a fun h => ha (.inl h)
  · rcases ha with h | rfl
    · exact StepW.heapW h (fun c hc _ => hlvE c hc) (by omega)
    · exact .inr (.inr (.inl ⟨by rw [hAd], by rw [hAd]; omega⟩))
  · have e := b3_at_toNat htop h2
    rw [MachineState.getMem_setMem_ne fun e' => by rw [e', hAd] at e; omega]
    refine hk _ fun h => ?_
    rcases h with h | h | h | ⟨h1, h3, -⟩ <;> [omega; exact h; omega; omega]
  · refine EnvH.static_setMem hS1 ?_
    rw [hAd]; omega

set_option rv_sym.heap true in
/-- **Labels 156 to 171**: with no claim, to label 172; else the buffer's free (`deallocate`, `used -= size`). -/
theorem b3_free {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {wp : Word} {bW : List Hole} {r : Reg → Word} {M : MachineState}
    (k : ∀ r M, B3At172 X r M → AtV p i Q ret top rest 344 r M) (hD : B3At156 X wp bW r M) :
    AtV p i Q ret top rest 312 r M := by
  obtain ⟨hXe, F, hE, -⟩ := hH
  subst hXe
  obtain ⟨hFr, w20, hB, r8, r18, r19, hHp, hv⟩ := id hD
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hal := F.al
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have h2 := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have htop : 0xc0 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hlo : X.env.stackLimit.toNat + 0xc0 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hsp : X.sp.toNat = top.toNat - 0xc0 := by rw [b3_sp_toNat htop, hx2]
  have hWM : WindowsH X.env top M := hW.after hcode
  have hp := F.hp
  have hL := F.hL
  rcases hB with ⟨h0, rfl⟩ | ⟨hpos, b, rfl, hba, hbs⟩
  · have hn : X.cs.length = 0 := by simp only [GenF.Layouts.E.byteSize] at h0; omega
    have r8' : r .x8 = 0#64 := by rw [r8, hn]
    have hfin := fun (r' : Reg → Word) => b3_e172_zero (r' := r') hD
    have stash := B3Stash.mk (And.intro hfin k)
    clear hfin k hD hFr w20 r8 r18 r19 hHp hv hE hn h0
    have hR := And.intro h2 r8'
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [344] with [hL]
    obtain ⟨hfin, k⟩ := B3Stash.out stash
    exact k _ _ (hfin _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..))
  · obtain ⟨g, lv, hA, hpm, hfr, -⟩ := hHp
    have hbm : b ∈ lv := hpm.symm.subset (by simp)
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hbm
    have hss := X.env.stat_le_stack
    have hsl0 := X.env.stackLimit.isLt
    have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hgD := F.hD.site hae (b := b) (lv := lv) hbm rfl hd' hAd
    have hfin := fun (m1 : MachineState) (w : Word) (g' : LHeap) (r' : Reg → Word) =>
      b3_e172_free (m1 := m1) (w := w) (g' := g') (r' := r') hae htop hlo hhi hFr hpm hfr
    obtain ⟨v, hv0, h10, h11⟩ := hv
    obtain ⟨-, hbt, -⟩ := allocAt_block hA hbm
    have hle := le_alignSize (GenF.Layouts.E.byteSize * X.cs.length)
    have h16 : GenF.Layouts.E.byteSize * X.cs.length < 2 ^ 64 := by omega
    have hn64 : X.cs.length < 2 ^ 64 := by simp only [GenF.Layouts.E.byteSize] at h16; omega
    have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have stash := B3Stash.mk (And.intro hfin <| And.intro hv0 <| And.intro k <| And.intro hA <| And.intro hSt <|
      And.intro w20 <| And.intro hbs <| And.intro hba <| And.intro h16 <| And.intro hn64 hpos)
    clear hfin hv0 k hA hSt w20 hbs hba h16 hn64 hpos hD hFr hpm hfr hbm hd' hE hle hbt
    have hR := And.intro h2 (And.intro r8 (And.intro r18 (And.intro r19 (And.intro h10 h11))))
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [344] with [hL] using [hgD]
    all_goals obtain ⟨hfin, hv0, k, hA, hSt, w20, hbs, hba, h16, hn64, hpos⟩ := B3Stash.out stash
    · have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at this
      have h0 : X.cs.length = 0 := this
      simp only [GenF.Layouts.E.byteSize] at hpos
      omega
    · exact hSt
    · exact ⟨hA⟩
    · exact hba.symm
    · have e : alignSize (M.getMem (X.at_ 0x20)).toNat = b.size := by
        rw [w20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16, hbs]
      exact e
    · exact k _ _ (hfin m1 _ _ _ hret1_14 hret1_15 hret1_19 hret1_18.get (Tactic.rf_get_x2 ..)
        ⟨v, hv0, Tactic.rf_get_x10 .., Tactic.rf_get_x11 ..⟩)

/-! ## The epilogue and B3 -/

set_option rv_sym.heap true in
/-- **Labels 172 to 186**: the epilogue, from `B3At172` to the return (`Rets`). -/
theorem b3_epi {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) (hk : Rets X p Q ret top rest)
    {r : Reg → Word} {M : MachineState} (hX : B3At172 X r M) : AtV p i Q ret top rest 344 r M := by
  obtain ⟨hFr, ⟨g, hA⟩, v, hv, h10, h11⟩ := hX
  have hp := F.hp
  have hL := F.hL
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hcM : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hroom := F.room
  have hal := F.al
  have hW := F.win
  have htl := hW.top_le
  have hsl := hW.stackLimit_ge
  have hspn : X.sp.toNat = top.toNat - 0xc0 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 0xc0) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcM
  have hR := And.intro hFr.1 (And.intro h10 h11)
  obtain ⟨-, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, hFM, hstM, -⟩ := hFr
  unfold AtV
  rv_introT hR
  rv_symT hp stop [] with [hL]
  · rw [Tactic.rf_get_x1]
    exact s1.trans hE.1.1.1
  refine hk _ _ ⟨⟨?_, hFM, hstM, ?_⟩, hcM⟩
  · simp only [AbiRegs, Tactic.rf]
    exact ⟨by simp only [Ctx.sp, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, hx2], s8, s9, s18, s19, s20,
      s21, s22, s23, s24, s25, s26, s27⟩
  exact ⟨g, X.live, hA, PostRel.refl _ _ _ _, rfl, v, hv, Tactic.rf_get_x10 .., Tactic.rf_get_x11 ..⟩

/-- **B3** (labels 149 to 186): `dot`, the buffer's free where `n > 0`, the epilogue, to the return. -/
theorem b3_proof : B3Goal env p i L n need := by
  intro X Q ret top rest hH hk wp ws bW r M hC
  obtain ⟨hXe, F, hE, -⟩ := id hH
  subst hXe
  exact b3_dot hH (fun r M h => b3_free hH (fun r M h' => b3_epi F hE hk h') h) hC

end Rv64mc.ProofF.Whir.Closure1

/-- info: 'Rv64mc.ProofF.Whir.Closure1.b3_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.Closure1.b3_proof
