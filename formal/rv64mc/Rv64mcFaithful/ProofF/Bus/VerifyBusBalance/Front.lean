/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Front

  **Part B1 of `verify_bus_balance`** (wave B2), labels 0 to 64: from the entry (`Vx`), the prologue, the three
  `bus_layout` calls (push and pull over the framework's sizes `[0, log_memory, log_bytecode]` at `sp + 0x200`, count
  over none), then the push depth's checks: to `Bits` (label 98), or `ErrOut` (label 186) where the depth is 64 or
  more. A callee's stop is the function's (`stop_room`, within `layoutsP`, `vbbP`'s first terms). `front_grd`
  composes it with part B3 (`bits_grind`): from the entry to `Grd` (label 71) or `ErrOut`.

  Each segment is a part theorem in `Common.lean`'s shape over its own cut (`Pro`, `Lay1`, `Lay2`, `Lay3`).

  ## Main definitions

  * `FwAt`, `Pro`, `Lay1`, `Lay2`, `Lay3`

  ## Main results

  * `pro_run`, `call1`, `call2`, `call3`, `lay_tail`: the segments
  * `front`: part B1, from the entry to `Bits` or `ErrOut`
  * `front_grd`: parts B1 and B3, from the entry to `Grd` or `ErrOut`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Bits

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.BusLayout (BusLayoutC busLayoutP)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **The framework's sizes** `[0, log_memory, log_bytecode]` at `sp + 0x200` (labels 21 to 23). -/
def FwAt (l : Model.LayoutRust) (sp : Word) (M : MachineState) : Prop :=
  M.getMem (sp + 0x200#64) = 0#64 ∧ M.getMem (sp + 0x208#64) = BitVec.ofNat 64 l.logMemory ∧
    M.getMem (sp + 0x210#64) = BitVec.ofNat 64 l.logBytecode

/-- **`Pro`, label 29**: after the prologue, the saves and the layout's words; the push layout's arguments in `a0`
to `a4`, nothing owned yet. -/
structure Pro (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (τ0 : Nat)
    (R0 : Reg → Word) (m0 : MachineState) (regs : Reg → Word) (m : MachineState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  ta : regs .x9 = R0 .x12
  res : regs .x25 = R0 .x10
  la : regs .x27 = R0 .x11
  lm : regs .x23 = BitVec.ofNat 64 l.logMemory
  lb : regs .x8 = BitVec.ofNat 64 l.logBytecode
  pushPtr : regs .x21 = blocksPtr R0 m0 GenF.Layouts.Layout.push
  pushLen : regs .x19 = BitVec.ofNat 64 l.push.length
  a10 : regs .x10 = spOf R0 + 0x218#64
  a11 : regs .x11 = spOf R0 + 0x200#64
  a12 : regs .x12 = 3#64
  a13 : regs .x13 = blocksPtr R0 m0 GenF.Layouts.Layout.push
  a14 : regs .x14 = BitVec.ofNat 64 l.push.length
  fw : FwAt l (spOf R0) m
  heap : HeapAt env live0 τ0 live0 m [] 0
  transcript : TranscriptAtH env m (R0 .x12) t bs

/-- The layout's `log_memory` at the entry. -/
theorem lay_lm (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) :
    m0.getMem (R0 .x11 + 152#64) = BitVec.ofNat 64 l.logMemory := V.pre.2.2.1.2.2.2.2.2.1

/-- The layout's `log_bytecode` at the entry. -/
theorem lay_lb (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) :
    m0.getMem (R0 .x11 + 160#64) = BitVec.ofNat 64 l.logBytecode := V.pre.2.2.1.2.2.2.2.2.2.1

/-- The push blocks' length word at the entry. -/
theorem lay_push (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) :
    m0.getMem (R0 .x11 + 40#64) = BitVec.ofNat 64 l.push.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, -, -, -, -, -, h, -⟩, -⟩ := V.pre.2.2.1
  rw [add_fold (e := 40#64) rfl] at h
  exact h

/-- The pull blocks' length word at the entry. -/
theorem lay_pull (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) :
    m0.getMem (R0 .x11 + 64#64) = BitVec.ofNat 64 l.pull.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, -, -, -, -, -, h, -⟩, -⟩ := V.pre.2.2.1
  rw [add_fold (e := 64#64) rfl] at h
  exact h

/-- The count blocks' length word at the entry. -/
theorem lay_count (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) :
    m0.getMem (R0 .x11 + 88#64) = BitVec.ofNat 64 l.count.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, -, -, -, -, -, h, -⟩, -⟩ := V.pre.2.2.1
  rw [add_fold (e := 88#64) rfl] at h
  exact h

/-- Two offsets from one word differ where the offsets do. -/
theorem top_ne {t a b : Word} (h : a ≠ b) : t + a ≠ t + b := fun e => h (by
  have := congrArg (· - t) e
  simpa [BitVec.add_comm t] using this)

set_option maxHeartbeats 1000000 in
/-- **Labels 0 to 28**: the prologue to `Pro`. -/
theorem pro_run (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hk : ∀ regs' m', Pro env l t bs live0 τ0 R0 m0 regs' m' → Run p i Q ret top rest m0 58 regs' m') :
    Run p i Q ret top rest m0 0 R0 m0 := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m0 := V.win
  have hlim := V.lim
  have hsp := V.sp_toNat
  have h16 := V.al
  have hR : R0 .x2 = top := V.x2
  have hlm := lay_lm V
  have hlb := lay_lb V
  have hpl := lay_push V
  have e10 : top + 18446744073709550664#64 = spOf R0 + 0x218#64 := by
    rw [V.sp_eq, BitVec.add_assoc]; simp only [BitVec.reduceAdd]
  have e11 : top + 18446744073709550640#64 = spOf R0 + 0x200#64 := by
    rw [V.sp_eq, BitVec.add_assoc]; simp only [BitVec.reduceAdd]
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [58] with [hL]
  all_goals subst hP
  all_goals try exact (V.lay_win (by decide) (by decide)).1
  all_goals try exact (V.lay_win (by decide) (by decide)).2
  refine hk _ _ ⟨V.fr_entry ?f1 ?s (Tactic.rf_get_x2 .. |>.trans V.sp_eq.symm), Tactic.rf_get_x9 ..,
    Tactic.rf_get_x25 .., Tactic.rf_get_x27 .., (Tactic.rf_get_x23 ..).trans ((V.lay_word (V.own_vw ?f2) (c := 152)
    (by decide)).trans hlm), (Tactic.rf_get_x8 ..).trans ((V.lay_word (V.own_vw ?f3) (c := 160) (by decide)).trans hlb),
    (Tactic.rf_get_x21 ..).trans (V.lay_word (V.own_vw ?f4) (c := 32) (by decide)),
    (Tactic.rf_get_x19 ..).trans ((V.lay_word (V.own_vw ?f5) (c := 40) (by decide)).trans hpl),
    (Tactic.rf_get_x10 ..).trans e10, (Tactic.rf_get_x11 ..).trans e11, Tactic.rf_get_x12 ..,
    (Tactic.rf_get_x13 ..).trans (V.lay_word (V.own_vw ?f6) (c := 32) (by decide)),
    (Tactic.rf_get_x14 ..).trans ((V.lay_word (V.own_vw ?f7) (c := 40) (by decide)).trans hpl), ?fw,
    V.heap_entry ?f8, V.tr_entry ?f9⟩ (by simp only [MachineState.code_setMem])
  case fw =>
    rw [V.sp_eq]
    simp only [FwAt, BitVec.add_assoc, BitVec.reduceAdd]
    simp (disch := (apply top_ne; decide)) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]
    refine ⟨trivial, (V.lay_word (V.own_vw ?_) (c := 152) (by decide)).trans hlm,
      (V.lay_word (V.own_vw ?_) (c := 160) (by decide)).trans hlb⟩
    all_goals repeat (first | refine FrameW.setMem ?_ (V.own_word (by decide)) | exact FrameW.refl _ _)
  case s =>
    rw [V.sp_eq]
    simp only [Saved, BitVec.add_assoc, BitVec.reduceAdd]
    simp (disch := (apply top_ne; decide)) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial⟩
  all_goals
    repeat (first | refine FrameW.setMem ?_ (V.own_word (by decide)) | exact FrameW.refl _ _)

/-- **`Lay1`, label 31**: the push layout at `sp + 0x218`, owning `b0`. -/
structure Lay1 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (τ0 : Nat)
    (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (b0 : List Hole) : Prop where
  fr : Fr env live0 R0 m0 regs m
  ta : regs .x9 = R0 .x12
  res : regs .x25 = R0 .x10
  la : regs .x27 = R0 .x11
  lm : regs .x23 = BitVec.ofNat 64 l.logMemory
  lb : regs .x8 = BitVec.ofNat 64 l.logBytecode
  pushPtr : regs .x21 = blocksPtr R0 m0 GenF.Layouts.Layout.push
  pushLen : regs .x19 = BitVec.ofNat 64 l.push.length
  fw : FwAt l (spOf R0) m
  push : BusLayoutAtH m (spOf R0 + 0x218#64) [0, l.logMemory, l.logBytecode] l.push b0
  heap : HeapAt env live0 τ0 live m b0 (busLayoutP (3 + l.push.length) 3)
  transcript : TranscriptAtH env m (R0 .x12) t bs

/-- Two literal offsets folded. -/
theorem fold_add (a : Word) {c d e : Nat} (h : c + d = e) :
    a + BitVec.ofNat 64 c + BitVec.ofNat 64 d = a + BitVec.ofNat 64 e := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

set_option maxHeartbeats 1000000 in
/-- **Labels 29 and 30**: the push layout's `bus_layout`, `Pro` to `Lay1`; its stop the function's. -/
theorem call1 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nB : Nat}
    (hB : BusLayoutC env p L.busLayout.idx nB) (hnB : 0x5d0 + nB ≤ need)
    (h : Pro env l t bs live0 τ0 R0 m0 regs m)
    (hk : ∀ regs' m' live' b0, Lay1 env l t bs live0 τ0 R0 m0 live' regs' m' b0 →
      Run p i Q ret top rest m0 62 regs' m') :
    Run p i Q ret top rest m0 58 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have hsp := V.sp_toNat
  have h16 := V.al
  have hstk := V.stk
  have htl := hw.top_le
  have hge := hw.alloc_ge
  have hst := env.stat_le_stack
  have hlay := env.layout
  obtain ⟨τ, hpre, hτ⟩ := h.heap.budget
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, bt0, bp, bl1, bc1, bp1, bh1, -, hpush, hrest⟩ := V.pre.2.2.1
  have hbl : ∀ b ∈ bp, b ∈ bl := fun b hb => by rw [hrest.2.2.2.2]; simp [hb]
  have hblk := V.blocks_pre (sp' := top + 18446744073709550128#64) hpush hbl h.fr.frame (fun b hb => hb)
  rw [fold_add _ rfl] at hblk
  have hlm : l.logMemory < 2 ^ 64 := V.pre.2.2.1.1
  have hlb : l.logBytecode < 2 ^ 64 := V.pre.2.2.1.2.1
  have hlv : busLayoutP (3 + l.push.length) 3 ≤ vbbP l bc := by
    have := vbbPSplit l bc; dsimp only [gkrTop, layoutsP] at this; omega
  have e10 : top + 18446744073709550664#64 = spOf R0 + 0x218#64 := by
    rw [V.sp_eq, BitVec.add_assoc]; simp only [BitVec.reduceAdd]
  have e11 : top + 18446744073709550640#64 = spOf R0 + 0x200#64 := by
    rw [V.sp_eq, BitVec.add_assoc]; simp only [BitVec.reduceAdd]
  have t200 := V.frame_toNat (c := 0x200) (by decide)
  have t218 := V.frame_toNat (c := 0x218) (by decide)
  have t208 := V.frame_toNat (c := 0x208) (by decide)
  have t210 := V.frame_toNat (c := 0x210) (by decide)
  have hspc : (top + 18446744073709550128#64).toNat = (spOf R0).toNat := by rw [V.sp_eq]
  obtain ⟨f0, f1, f2⟩ := h.fw
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x10 = spOf R0 + 0x218#64 ∧
      regs .x11 = spOf R0 + 0x200#64 ∧ regs .x12 = 3#64 ∧ regs .x13 = blocksPtr R0 m0 GenF.Layouts.Layout.push ∧
      regs .x14 = BitVec.ofNat 64 l.push.length :=
    ⟨h.fr.sp.trans V.sp_eq, h.a10, h.a11, h.a12, h.a13, h.a14⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  have hu : usizeBytes = 8 := rfl
  have hlv' : 0 + busLayoutP ([0, l.logMemory, l.logBytecode].length + l.push.length)
      [0, l.logMemory, l.logBytecode].length ≤ vbbP l bc := by rw [Nat.zero_add]; exact hlv
  rv_symTH hp stop [62] with [hL, hnB] using [hB [0, l.logMemory, l.logBytecode] l.push live0 [] τ]
  all_goals subst hP
  · exact V.static h.fr.frame
  · rfl
  · rw [t200, hu]; simp only [List.length_cons, List.length_nil]; omega
  · intro k hk
    have hk3 : k < 3 := hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact ⟨by simp, by rw [fold_add _ rfl]; exact f0⟩
    · exact ⟨hlm, by rw [fold_add _ rfl]; exact f1⟩
    · exact ⟨hlb, by rw [fold_add _ rfl]; exact f2⟩
  · refine .inr ⟨by rw [t200]; omega, inWindow_iff.2 (.inr ⟨by rw [t200]; omega, ?_⟩), .inr (by rw [hspc, t200]; omega)⟩
    rw [t200, hu]; simp only [List.length_cons, List.length_nil]; omega
  · exact KeptH.of_stack (by rw [hspc]; omega) (by rw [hspc, t200]; omega)
  · exact hblk.1.1
  · exact hblk.1.2.1
  · exact hblk.1.2.2
  · exact hblk.2.1
  · exact hblk.2.2.1
  · exact hblk.2.2.2.1
  · exact hpre
  · intro fr st r' m' hs hacc
    exact V.hstop fr st r' m' ⟨hs.1, .inl (stop_room hs.2 hτ hlv')⟩ hacc
  · obtain ⟨g', live', hA', hr, bf, bt, rfl, -, hpf, hpt, hd, hdw, hc1, hc2⟩ := hret1_16
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10] at hpf hpt hdw hc1 hc2
    have hf : FrameW (fun x => StepW env live0 (top + 18446744073709550128#64) x ∨
        ((spOf R0).toNat + 0x218 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x250)) m m1 :=
      fun a ha => hret1_14 a fun hx => ha (by
        rcases heapW_split hx with hs | ho
        · left; simpa only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2] using hs
        · right
          simp only [BusLayout.BusLayoutOut, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, t218,
            GenF.Layouts.BusLayout.byteSize] at ho
          omega)
    obtain ⟨g, hA, -, hhi⟩ := hpre
    have hkf : ∀ a : Word, (spOf R0).toNat ≤ a.toNat → a.toNat < (spOf R0).toNat + 0x218 →
        m1.getMem a = m.getMem a := fun a h1 h2 => hf a fun hx => by
      rcases hx with hs | ⟨h3, -⟩
      · exact notStep_frame (by omega) (by rw [hspc]) h1 hs
      · omega
    have hh := HeapAt.call h.heap ⟨g, hA, by simp, hhi⟩ hτ hA' hr (new := bf ++ bt) rfl
    rw [List.nil_append, Nat.zero_add] at hh
    refine hk _ _ _ (bf ++ bt) ⟨V.fr_keep h.fr hf
      (fun x hx => hx.elim .inl fun ⟨h1, h2⟩ => .inr (.inl ⟨by omega, by omega⟩))
      (fun b hb => hb) (by rw [hspc]) (Tactic.rf_get_x2 .. |>.trans V.sp_eq.symm), (Tactic.rf_get_x9 ..).trans h.ta,
      (Tactic.rf_get_x25 ..).trans h.res, (Tactic.rf_get_x27 ..).trans h.la, (Tactic.rf_get_x23 ..).trans h.lm,
      (Tactic.rf_get_x8 ..).trans h.lb, (Tactic.rf_get_x21 ..).trans h.pushPtr, (Tactic.rf_get_x19 ..).trans h.pushLen,
      ⟨(hkf _ (by omega) (by omega)).trans f0, by rw [hkf _ (by omega) (by omega)]; exact f1,
        by rw [hkf _ (by omega) (by omega)]; exact f2⟩,
      ⟨bf, bt, rfl, hpf, hpt, hd, hdw, hc1, hc2⟩, hh,
      V.tr_keep h.transcript h.fr.proof hA hf (fun x hx => hx.elim .inl fun ⟨h1, h2⟩ => .inr ⟨by omega, by omega⟩)
        (fun b hb => hb) (by rw [hspc])⟩ (hret1_17.trans hcd)

/-- **`Lay2`, label 40**: the push and pull layouts, owning `b0` and `b1`. -/
structure Lay2 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (τ0 : Nat)
    (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (b0 b1 : List Hole) : Prop where
  fr : Fr env live0 R0 m0 regs m
  ta : regs .x9 = R0 .x12
  res : regs .x25 = R0 .x10
  la : regs .x27 = R0 .x11
  lm : regs .x23 = BitVec.ofNat 64 l.logMemory
  lb : regs .x8 = BitVec.ofNat 64 l.logBytecode
  pushPtr : regs .x21 = blocksPtr R0 m0 GenF.Layouts.Layout.push
  pushLen : regs .x19 = BitVec.ofNat 64 l.push.length
  pullPtr : regs .x20 = blocksPtr R0 m0 GenF.Layouts.Layout.pull
  pullLen : regs .x18 = BitVec.ofNat 64 l.pull.length
  push : BusLayoutAtH m (spOf R0 + 0x218#64) [0, l.logMemory, l.logBytecode] l.push b0
  pull : BusLayoutAtH m (spOf R0 + 0x250#64) [0, l.logMemory, l.logBytecode] l.pull b1
  heap : HeapAt env live0 τ0 live m (b0 ++ b1)
    (busLayoutP (3 + l.push.length) 3 + busLayoutP (3 + l.pull.length) 3)
  transcript : TranscriptAtH env m (R0 .x12) t bs

set_option maxHeartbeats 1000000 in
/-- **Labels 31 to 39**: the pull layout's `bus_layout`, `Lay1` to `Lay2`. -/
theorem call2 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nB : Nat}
    (hB : BusLayoutC env p L.busLayout.idx nB) (hnB : 0x5d0 + nB ≤ need) {b0 : List Hole}
    (h : Lay1 env l t bs live0 τ0 R0 m0 live regs m b0)
    (hk : ∀ regs' m' live' b1, Lay2 env l t bs live0 τ0 R0 m0 live' regs' m' b0 b1 →
      Run p i Q ret top rest m0 80 regs' m') :
    Run p i Q ret top rest m0 62 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have hsp := V.sp_toNat
  have h16 := V.al
  have hstk := V.stk
  have htl := hw.top_le
  have hge := hw.alloc_ge
  have hst := env.stat_le_stack
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  obtain ⟨τ, hpre, hτ⟩ := h.heap.budget
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, bt0, bp, bl1, bc1, bp1, bh1, -, -, hpull, hrest⟩ := V.pre.2.2.1
  have hbl : ∀ b ∈ bl1, b ∈ bl := fun b hb => by rw [hrest.2.2.2]; simp [hb]
  have hblk := V.blocks_pre (sp' := top + 18446744073709550128#64) hpull hbl h.fr.frame hl0
  rw [fold_add _ rfl] at hblk
  have hlm : l.logMemory < 2 ^ 64 := V.pre.2.2.1.1
  have hlb : l.logBytecode < 2 ^ 64 := V.pre.2.2.1.2.1
  have hlvA : busLayoutP (3 + l.push.length) 3 + busLayoutP (3 + l.pull.length) 3 ≤ vbbP l bc := by
    have := vbbPSplit l bc; dsimp only [gkrTop, layoutsP] at this; omega
  have hlv : busLayoutP (3 + l.push.length) 3 + busLayoutP ([0, l.logMemory, l.logBytecode].length + l.pull.length)
      [0, l.logMemory, l.logBytecode].length ≤ vbbP l bc := hlvA
  have t200 := V.frame_toNat (c := 0x200) (by decide)
  have t208 := V.frame_toNat (c := 0x208) (by decide)
  have t210 := V.frame_toNat (c := 0x210) (by decide)
  have t218 := V.frame_toNat (c := 0x218) (by decide)
  have t250 := V.frame_toNat (c := 0x250) (by decide)
  have e250 : top + 18446744073709550720#64 = spOf R0 + 0x250#64 := by
    rw [V.sp_eq, BitVec.add_assoc]; simp only [BitVec.reduceAdd]
  have e200 : top + 18446744073709550640#64 = spOf R0 + 0x200#64 := by
    rw [V.sp_eq, BitVec.add_assoc]; simp only [BitVec.reduceAdd]
  have hspc : (top + 18446744073709550128#64).toNat = (spOf R0).toNat := by rw [V.sp_eq]
  have w56 := V.lay_win (c := 56) (by decide) (by decide)
  have w64 := V.lay_win (c := 64) (by decide) (by decide)
  have r56 := V.lay_word h.fr.frame (c := 56) (by decide)
  have r64 := (V.lay_word h.fr.frame (c := 64) (by decide)).trans (lay_pull V)
  obtain ⟨f0, f1, f2⟩ := h.fw
  have hu : usizeBytes = 8 := rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x27 = R0 .x11 := ⟨h.fr.sp.trans V.sp_eq, h.la⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  have t200' : (top + 18446744073709550640#64).toNat = (spOf R0).toNat + 0x200 := by rw [e200]; exact t200
  rv_symTH hp stop [80] with [hL, hnB] using [hB [0, l.logMemory, l.logBytecode] l.pull live [] τ]
  all_goals subst hP
  · exact w56.1
  · exact w64.1
  · exact V.static h.fr.frame
  · rfl
  · rw [t200', hu]; simp only [List.length_cons, List.length_nil]; omega
  · intro k hk
    have hk3 : k < 3 := hk
    rw [e200]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact ⟨by simp, by rw [fold_add _ rfl]; exact f0⟩
    · exact ⟨hlm, by rw [fold_add _ rfl]; exact f1⟩
    · exact ⟨hlb, by rw [fold_add _ rfl]; exact f2⟩
  · refine .inr ⟨by rw [t200']; omega, inWindow_iff.2 (.inr ⟨by rw [t200']; omega, ?_⟩),
      .inr (by rw [hspc, t200']; omega)⟩
    rw [t200', hu]; simp only [List.length_cons, List.length_nil]; omega
  · exact KeptH.of_stack (by rw [hspc]; omega) (by rw [hspc, t200']; omega)
  · rw [r56]; exact hblk.1.1
  · rw [r56]; exact hblk.1.2.1
  · rw [r56]; exact hblk.1.2.2
  · rw [r56]; exact hblk.2.1
  · rw [r56]; exact hblk.2.2.1
  · exact hblk.2.2.2.1
  · exact hpre
  · intro fr st r' m' hs hacc
    exact V.hstop fr st r' m' ⟨hs.1, .inl (stop_room hs.2 hτ (by omega))⟩ hacc
  · obtain ⟨g', live', hA', hr, bf, bt, rfl, -, hpf, hpt, hd, hdw, hc1, hc2⟩ := hret1_16
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, e250] at hpf hpt hdw hc1 hc2
    have hf : FrameW (fun x => StepW env live (top + 18446744073709550128#64) x ∨
        ((spOf R0).toNat + 0x250 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x288)) m m1 :=
      fun a ha => hret1_14 a fun hx => ha (by
        rcases heapW_split hx with hs | ho
        · left; simpa only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2] using hs
        · right
          simp only [BusLayout.BusLayoutOut, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, e250, t250,
            GenF.Layouts.BusLayout.byteSize] at ho
          omega)
    obtain ⟨g, hA, -, hhi⟩ := hpre
    have hh := HeapAt.call h.heap ⟨g, hA, by simp, hhi⟩ hτ hA' hr (new := bf ++ bt) rfl
    have hpush : BusLayoutAtH m1 (spOf R0 + 0x218#64) [0, l.logMemory, l.logBytecode] l.push b0 := by
      refine busLayout_keep h.push (by rw [t218]; omega) fun x hx => hf x fun hw' => ?_
      rcases hx with ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
      · rw [t218] at h1 h2
        rcases hw' with hs | ⟨h3, h4⟩
        · exact notStep_frame (sp := spOf R0) (by omega) (by rw [hspc]) (by omega) hs
        · omega
      · have hbl' : b ∈ live := h.heap.perm.symm.subset (List.mem_append_left _ hb)
        obtain ⟨c1, c2, -⟩ := allocAt_block hA hbl'
        rcases hw' with hs | ⟨h3, h4⟩
        · exact notStep_block hA hbl' h1 h2 hs
        · omega
    refine hk _ _ _ (bf ++ bt) ⟨V.fr_keep h.fr hf
      (fun x hx => hx.elim .inl fun ⟨h1, h2⟩ => .inr (.inl ⟨by omega, by omega⟩))
      hl0 (by rw [hspc]) (Tactic.rf_get_x2 .. |>.trans V.sp_eq.symm), (Tactic.rf_get_x9 ..).trans h.ta,
      (Tactic.rf_get_x25 ..).trans h.res, Tactic.rf_get_x27 .., (Tactic.rf_get_x23 ..).trans h.lm,
      (Tactic.rf_get_x8 ..).trans h.lb, (Tactic.rf_get_x21 ..).trans h.pushPtr, (Tactic.rf_get_x19 ..).trans h.pushLen,
      (Tactic.rf_get_x20 ..).trans r56, (Tactic.rf_get_x18 ..).trans r64, hpush,
      ⟨bf, bt, rfl, hpf, hpt, hd, hdw, hc1, hc2⟩, hh,
      V.tr_keep h.transcript h.fr.proof hA hf (fun x hx => hx.elim .inl fun ⟨h1, h2⟩ => .inr ⟨by omega, by omega⟩)
        hl0 (by rw [hspc])⟩ (hret1_17.trans hcd)

/-- **`Lay3`, label 49**: the three layouts owning `bL`, the layout's six words in registers. -/
structure Lay3 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (τ0 : Nat)
    (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL : List Hole) :
    Prop where
  fr : Fr env live0 R0 m0 regs m
  ta : regs .x9 = R0 .x12
  res : regs .x25 = R0 .x10
  la : regs .x27 = R0 .x11
  lm : regs .x23 = BitVec.ofNat 64 l.logMemory
  lb : regs .x8 = BitVec.ofNat 64 l.logBytecode
  words : LayoutRegs l R0 m0 regs
  layouts : LayoutsAt l (spOf R0) m bL
  heap : HeapAt env live0 τ0 live m bL (layoutsP l)
  transcript : TranscriptAtH env m (R0 .x12) t bs

set_option maxHeartbeats 1000000 in
/-- **Labels 40 to 48**: the count layout's `bus_layout`, `Lay2` to `Lay3`. -/
theorem call3 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nB : Nat}
    (hB : BusLayoutC env p L.busLayout.idx nB) (hnB : 0x5d0 + nB ≤ need) {b0 b1 : List Hole}
    (h : Lay2 env l t bs live0 τ0 R0 m0 live regs m b0 b1)
    (hk : ∀ regs' m' live' bL, Lay3 env l t bs live0 τ0 R0 m0 live' regs' m' bL →
      Run p i Q ret top rest m0 98 regs' m') :
    Run p i Q ret top rest m0 80 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have hsp := V.sp_toNat
  have h16 := V.al
  have hstk := V.stk
  have htl := hw.top_le
  have hge := hw.alloc_ge
  have hst := env.stat_le_stack
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  obtain ⟨τ, hpre, hτ⟩ := h.heap.budget
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, bt0, bp, bl1, bc1, bp1, bh1, -, -, -, hcount, hrest⟩ := V.pre.2.2.1
  have hbl : ∀ b ∈ bc1, b ∈ bl := fun b hb => by rw [hrest.2.2]; simp [hb]
  have hblk := V.blocks_pre (sp' := top + 18446744073709550128#64) hcount hbl h.fr.frame hl0
  rw [fold_add _ rfl] at hblk
  have hlvA : busLayoutP (3 + l.push.length) 3 + busLayoutP (3 + l.pull.length) 3 +
      busLayoutP l.count.length 0 ≤ vbbP l bc := by
    have := vbbPSplit l bc; dsimp only [gkrTop, layoutsP] at this; omega
  have hlv : busLayoutP (3 + l.push.length) 3 + busLayoutP (3 + l.pull.length) 3 +
      busLayoutP (([] : List Nat).length + l.count.length) ([] : List Nat).length ≤ vbbP l bc := by
    simp only [List.length_nil, Nat.zero_add]; exact hlvA
  have t218 := V.frame_toNat (c := 0x218) (by decide)
  have t250 := V.frame_toNat (c := 0x250) (by decide)
  have t288 := V.frame_toNat (c := 0x288) (by decide)
  have e288 : top + 18446744073709550776#64 = spOf R0 + 0x288#64 := by
    rw [V.sp_eq, BitVec.add_assoc]; simp only [BitVec.reduceAdd]
  have hspc : (top + 18446744073709550128#64).toNat = (spOf R0).toNat := by rw [V.sp_eq]
  have w80 := V.lay_win (c := 80) (by decide) (by decide)
  have w88 := V.lay_win (c := 88) (by decide) (by decide)
  have r80 := V.lay_word h.fr.frame (c := 80) (by decide)
  have r88 := (V.lay_word h.fr.frame (c := 88) (by decide)).trans (lay_count V)
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x27 = R0 .x11 := ⟨h.fr.sp.trans V.sp_eq, h.la⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [98] with [hL, hnB] using [hB [] l.count live [] τ]
  all_goals subst hP
  · exact w80.1
  · exact w88.1
  · exact V.static h.fr.frame
  · rfl
  · intro k hk; exact absurd hk (by simp)
  · exact .inl rfl
  · exact KeptH.zero
  · rw [r80]; exact hblk.1.1
  · rw [r80]; exact hblk.1.2.1
  · rw [r80]; exact hblk.1.2.2
  · rw [r80]; exact hblk.2.1
  · rw [r80]; exact hblk.2.2.1
  · have := hblk.2.2.2.1; simp only [List.length_nil, GenF.Layouts.Placement.byteSize] at this ⊢; omega
  · exact hpre
  · intro fr st r' m' hs hacc
    exact V.hstop fr st r' m' ⟨hs.1, .inl (stop_room hs.2 hτ hlv)⟩ hacc
  · obtain ⟨g', live', hA', hr, bf, bt, rfl, -, hpf, hpt, hd, hdw, hc1, hc2⟩ := hret1_16
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, e288] at hpf hpt hdw hc1 hc2
    have hf : FrameW (fun x => StepW env live (top + 18446744073709550128#64) x ∨
        ((spOf R0).toNat + 0x288 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x2c0)) m m1 :=
      fun a ha => hret1_14 a fun hx => ha (by
        rcases heapW_split hx with hs | ho
        · left; simpa only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2] using hs
        · right
          simp only [BusLayout.BusLayoutOut, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, e288, t288,
            GenF.Layouts.BusLayout.byteSize] at ho
          omega)
    obtain ⟨g, hA, -, hhi⟩ := hpre
    have hh := HeapAt.call h.heap ⟨g, hA, by simp, hhi⟩ hτ hA' hr (new := bf ++ bt) rfl
    simp only [List.length_nil, Nat.zero_add] at hh
    have hkeep : ∀ {a : Word} {fl : List Nat} {xs : List BusBlock} {bb : List Hole}, (spOf R0).toNat ≤ a.toNat →
        a.toNat + 56 ≤ (spOf R0).toNat + 0x288 → (∀ b ∈ bb, b ∈ b0 ++ b1) → BusLayoutAtH m a fl xs bb →
        BusLayoutAtH m1 a fl xs bb := fun ha1 ha2 hbb hla => by
      refine busLayout_keep hla (by omega) fun x hx => hf x fun hw' => ?_
      rcases hx with ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
      · rcases hw' with hs | ⟨h3, h4⟩
        · exact notStep_frame (sp := spOf R0) (by omega) (by rw [hspc]) (by omega) hs
        · omega
      · have hbl' : b ∈ live := h.heap.perm.symm.subset (List.mem_append_left _ (hbb b hb))
        obtain ⟨c1, c2, -⟩ := allocAt_block hA hbl'
        rcases hw' with hs | ⟨h3, h4⟩
        · exact notStep_block hA hbl' h1 h2 hs
        · omega
    refine hk _ _ _ (b0 ++ b1 ++ (bf ++ bt)) ⟨V.fr_keep h.fr hf
      (fun x hx => hx.elim .inl fun ⟨h1, h2⟩ => .inr (.inl ⟨by omega, by omega⟩))
      hl0 (by rw [hspc]) (Tactic.rf_get_x2 .. |>.trans V.sp_eq.symm), (Tactic.rf_get_x9 ..).trans h.ta,
      (Tactic.rf_get_x25 ..).trans h.res, Tactic.rf_get_x27 .., (Tactic.rf_get_x23 ..).trans h.lm,
      (Tactic.rf_get_x8 ..).trans h.lb,
      ⟨(Tactic.rf_get_x21 ..).trans h.pushPtr, (Tactic.rf_get_x19 ..).trans h.pushLen,
        (Tactic.rf_get_x20 ..).trans h.pullPtr, (Tactic.rf_get_x18 ..).trans h.pullLen,
        (Tactic.rf_get_x24 ..).trans r80, (Tactic.rf_get_x22 ..).trans r88⟩,
      ⟨b0, b1, bf ++ bt, rfl,
        hkeep (by rw [t218]; omega) (by rw [t218]; omega) (fun b hb => List.mem_append_left _ hb) h.push,
        hkeep (by rw [t250]; omega) (by rw [t250]) (fun b hb => List.mem_append_right _ hb) h.pull,
        ⟨bf, bt, rfl, hpf, hpt, hd, hdw, hc1, hc2⟩⟩, hh,
      V.tr_keep h.transcript h.fr.proof hA hf (fun x hx => hx.elim .inl fun ⟨h1, h2⟩ => .inr ⟨by omega, by omega⟩)
        hl0 (by rw [hspc])⟩ (hret1_17.trans hcd)

/-- `HeapAt` within a larger budget. -/
theorem HeapAt.mono {own : List Hole} {s s' : Nat} (h : HeapAt env live0 τ0 live m own s) (hs : s ≤ s') :
    HeapAt env live0 τ0 live m own s' := by
  obtain ⟨τ, hτa, hτ⟩ := h.budget
  exact ⟨h.perm, h.allocator, ⟨τ, hτa, by omega⟩⟩

/-- A failing `require` fails whatever follows. -/
theorem req_none {α : Type} {P : Prop} [Decidable P] {k : Unit → Model.TM α} {t : Model.TState} (hp : ¬ P) :
    (Model.TM.require P >>= k).run t = none := by
  have e : (Model.TM.require P).run t = if P then some ((), t) else none := rfl
  rw [StateT.run_bind, e, ite_eq_right hp]; rfl

set_option maxHeartbeats 400000 in
/-- **Labels 49 to 64**: the push depth checked, `Lay3` to `Bits` (`0 < d < 64`) or `ErrOut` (`d ≥ 64`, the
Model's `require`); `d = 0` (the precondition's positive depth) and `x15 ≥ 0` (`d < 64`) refuted. -/
theorem lay_tail (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {bL : List Hole}
    (h : Lay3 env l t bs live0 τ0 R0 m0 live regs m bL)
    (hk98 : ∀ regs' m', Bits env l t bs live0 τ0 R0 m0 live regs' m' bL → Run p i Q ret top rest m0 196 regs' m')
    (hk186 : ∀ regs' m', (proofAddr m' (R0 .x12) = proofAddr m0 (R0 .x12) →
      ErrOut env l t live0 R0 m0 τ0 live regs' m' bc bL) → Run p i Q ret top rest m0 372 regs' m') :
    Run p i Q ret top rest m0 98 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  obtain ⟨i1, -⟩ := imgFacts V.hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans V.hD
  have hpos : 0 < busDepth l := V.pre.2.2.2.2.2.2.2.2.2.1
  have hlv : layoutsP l ≤ vbbP l bc := by have := vbbPSplit l bc; dsimp only [gkrTop] at this; omega
  obtain ⟨b0, b1, b2, -, ⟨bf, bt, -, -, -, hdl, hdm, -⟩, -, -⟩ := h.layouts
  have hdl' : busDepth l < 2 ^ 64 := hdl
  rw [add_fold (c := 536#64) (d := BitVec.ofNat 64 GenF.Layouts.BusLayout.depth) (e := 584#64) rfl, V.sp_eq,
    add_fold (e := 18446744073709550712#64) rfl] at hdm
  have hdm' : m.getMem (top + 18446744073709550712#64) = BitVec.ofNat 64 (busDepth l) := hdm
  clear hdm hdl
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [196, 372] with [hL]
  all_goals subst hP
  all_goals rw [hdm'] at hc
  -- `d ≥ 64`: `Err` to `ErrOut`
  · have hge : ¬ busDepth l < 64 := by simp only [BitVec.le_def, BitVec.toNat_ofNat] at hc; omega
    exact hk186 _ _ (fun _ => ⟨⟨{ h.fr with sp := (Tactic.rf_get_x2 ..).trans V.sp_eq.symm },
      ⟨req_none (P := busDepth l < 64) hge, fun hF => hge hF.1⟩, (Tactic.rf_get_x26 ..).trans (hA8.trans hAW.symm),
      h.layouts⟩, (Tactic.rf_get_x25 ..).trans h.res, Tactic.rf_get_x11 .., by rw [Tactic.rf_get_x10]; decide,
      h.heap.mono hlv⟩) hcd
  -- `d = 0`: dead
  · have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    omega
  -- `0 < d < 64`: to `Bits`
  · have ea : spOf R0 + BitVec.ofNat 64 0x158 = top + 18446744073709550472#64 := by
      rw [V.sp_eq]; exact add_fold rfl
    have hlt : busDepth l < 64 := by rw [hdm'] at hc_1; simp only [BitVec.lt_def, BitVec.toNat_ofNat] at hc_1; omega
    have hpa := h.fr.proof
    refine hk98 _ _ ⟨by rw [← ea]; exact V.fr_store (by omega) _ h.fr ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm),
      (Tactic.rf_get_x9 ..).trans h.ta, (Tactic.rf_get_x25 ..).trans h.res,
      (Tactic.rf_get_x27 ..).trans h.la, (Tactic.rf_get_x23 ..).trans h.lm, (Tactic.rf_get_x8 ..).trans h.lb,
      (Tactic.rf_get_x26 ..).trans (hA8.trans hAW.symm),
      ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
        (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
        (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩,
      by rw [← ea, MachineState.getMem_setMem_eq, hdm'], hpos, hlt, (Tactic.rf_get_x12 ..).trans hdm',
      (Tactic.rf_get_x10 ..), ?_, (Tactic.rf_get_x15 ..).trans (by rw [hdm']),
      by rw [← ea]; exact V.layouts_store (.inl (by omega)) _ h.heap (fun _ hb => hb) h.layouts,
      by rw [← ea]; exact V.heap_store (by omega) _ h.heap,
      by rw [← ea]; exact V.tr_store (by omega) _ h.heap h.transcript hpa⟩ (MachineState.code_setMem.trans hcd)
    rw [Tactic.rf_get_x14, hdm']
    clear hc hc_1 hc_2 hdm'
    generalize busDepth l = d at hlt hpos ⊢
    revert hpos
    revert hlt
    revert d
    decide +kernel
  -- `x15 ≥ 0`: dead
  all_goals
    exfalso
    rw [hdm'] at hc_3
    have hlt : busDepth l < 64 := by rw [hdm'] at hc_1; simp only [BitVec.lt_def, BitVec.toNat_ofNat] at hc_1; omega
    clear hc hc_1 hc_2 hdm' hdl'
    generalize busDepth l = d at hlt hpos hc_3
    revert hc_3
    revert hpos
    revert hlt
    revert d
    decide +kernel

/-- **Part B1** (labels 0 to 64): from the entry to `Bits` or `ErrOut`, given `bus_layout`'s contract. -/
theorem front (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nB : Nat}
    (hB : BusLayoutC env p L.busLayout.idx nB) (hnB : 0x5d0 + nB ≤ need)
    (hk98 : ∀ regs' m' live' bL, Bits env l t bs live0 τ0 R0 m0 live' regs' m' bL →
      Run p i Q ret top rest m0 196 regs' m')
    (hk186 : ∀ regs' m' live' bL, (proofAddr m' (R0 .x12) = proofAddr m0 (R0 .x12) →
      ErrOut env l t live0 R0 m0 τ0 live' regs' m' bc bL) → Run p i Q ret top rest m0 372 regs' m') :
    Run p i Q ret top rest m0 0 R0 m0 :=
  pro_run V fun _ _ h => call1 V hB hnB h fun _ _ _ _ h => call2 V hB hnB h fun _ _ _ _ h =>
    call3 V hB hnB h fun _ _ lv bL h => lay_tail V h (hk98 · · lv bL) (hk186 · · lv bL)

/-- **Parts B1 and B3** (labels 0 to 185): from the entry to `Grd` or `ErrOut`, given `bus_layout`'s and
`grind_check`'s contracts. -/
theorem front_grd (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nB nG : Nat}
    (hB : BusLayoutC env p L.busLayout.idx nB) (hnB : 0x5d0 + nB ≤ need)
    (hG : GrindCheckC env p L.grindCheck.idx nG) (hnG : 0x5d0 + nG ≤ need)
    (hk71 : ∀ regs' m' live' bL tg, Grd env l t bs live0 R0 m0 τ0 live' regs' m' bL tg →
      Run p i Q ret top rest m0 142 regs' m')
    (hk186 : ∀ regs' m' live' bL, (proofAddr m' (R0 .x12) = proofAddr m0 (R0 .x12) →
      ErrOut env l t live0 R0 m0 τ0 live' regs' m' bc bL) → Run p i Q ret top rest m0 372 regs' m') :
    Run p i Q ret top rest m0 0 R0 m0 :=
  front V hB hnB (fun _ _ lv bL h => bits_grind V hG hnG h (hk71 · · lv bL) (hk186 · · lv bL)) hk186

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.front_grd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.front_grd
