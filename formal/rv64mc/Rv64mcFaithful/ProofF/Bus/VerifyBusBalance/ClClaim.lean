/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ClClaim

  **Part B25 of `verify_bus_balance`, its third run** (wave B2), labels 2233 to 2241: from `Tm2`, `memory_final`'s
  high limb spilled to `sp + 0x1e8` and `claim(2, memory_low, memory_final)` (closure 0, `ClaimC`) into
  `sp + 0x3c0`; to `Tm3` at 2242. Closure 0 stops only without room for the point's copy, within the ninth part of
  `spentTo`.

  ## Main definitions

  * `ms33`: `Gf`'s frame memory after the spill at 2238
  * `Tm3`: the state at label 2242

  ## Main results

  * `Vx.gf_lo`: the ghost across a store into the frame below `sp + 0x308`, its frame memory stored alike
  * `Vx.gf_slice`: the memory point's first `log_memory` elements, a `SliceAt` of its buffer
  * `b25c`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ClFrom
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideKeep
import Rv64mcFaithful.ProofF.Bus.Claim.Defs

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.Claim (SliceAt ClaimC ClaimOut claimP)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- `Gf`'s frame memory from label 2239: `ms25` with `memory_final`'s high limb at `sp + 0x1e8`. -/
abbrev ms33 (R0 : Reg → Word) (regsV : Reg → Word) (mV : MachineState) : MachineState :=
  (ms25 R0 regsV mV).setMem (spOf R0 + 0x1e8#64) (regsV .x8)

/-- **`Tm3`, label 2242**: `Tm2` with `claim(2, memory_low, memory_final)` at `sp + 0x3c0` (owning `b2`, new). -/
structure Tm3 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm : List Hole) (M : Mid) (tf : Model.TState) (liveV : List Hole)
    (regsV : Reg → Word) (mV : MachineState) (b0 b1 : List Hole) (bf : Hole) (b2 : List Hole) : Prop where
  gf : Gf env l t bs live0 R0 m0 τ0 bc bL wb bp bm M tf liveV regsV mV (ms33 R0 regsV mV) m
  fr : Fr env live0 R0 m0 regs m
  x8 : regs .x8 = BitVec.ofNat 64 l.logMemory
  x9 : regs .x9 = regsV .x8
  x18 : regs .x18 = mV.getMem (spOf R0 + 0x2e0#64)
  rk : regs .x21 = regsV .x21 ∧ regs .x22 = regsV .x22 ∧ regs .x23 = regsV .x23 ∧ regs .x25 = regsV .x25 ∧
    regs .x26 = regsV .x26 ∧ regs .x27 = regsV .x27
  cap : m.getMem (spOf R0 + 0x308#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 2#64
  claims : ColumnClaimsAtH m (spOf R0 + 0x308#64)
    [⟨0, M.pt.take l.logMemory, M.mem.getD 0 0⟩, ⟨1, M.pt.take l.logMemory, M.mem.getD 1 0⟩] (bf :: (b0 ++ b1))
  c2 : ColumnClaimAtH m (spOf R0 + 0x3c0#64) ⟨2, M.pt.take l.logMemory, M.mf⟩ b2
  heap : HeapAt env live0 τ0 live m (finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ [bf] ++ b2)
    (spentTo l bc 7 + allocP (GenF.Layouts.E.byteSize * l.logMemory))
  transcript : TranscriptAtH env m (R0 .x12) tf bs
  mem_len : 1 < M.mem.length

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **The ghost across a store into the frame below `sp + 0x308`**, its frame memory stored alike. -/
theorem gf_lo {bL wb bp bm : List Hole} {M : Mid} {tf : Model.TState} {liveV : List Hole} {regsV : Reg → Word}
    {mV Ms M1 : MachineState} (h : Gf env l t bs live0 R0 m0 τ0 bc bL wb bp bm M tf liveV regsV mV Ms M1) {c : Nat}
    (hc : c < 0x308) (v : Word) :
    Gf env l t bs live0 R0 m0 τ0 bc bL wb bp bm M tf liveV regsV mV
      (Ms.setMem (spOf R0 + BitVec.ofNat 64 c) v) (M1.setMem (spOf R0 + BitVec.ofNat 64 c) v) := by
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.fin.heap.budget
  refine ⟨h.fin, fun x h1 h2 => ?_, fun e he y h1 h2 => ?_⟩
  · by_cases hx : x = spOf R0 + BitVec.ofNat 64 c
    · rw [hx, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne hx, MachineState.getMem_setMem_ne hx]
      exact h.kf x h1 h2
  · obtain ⟨-, c2, -⟩ := allocAt_block hA (h.fin.heap.perm.symm.subset (List.mem_append_left _ he))
    rw [V.fw_heap (by omega) _ (by omega)]; exact h.kb e he y h1 h2

/-- **The memory point's first `log_memory` elements** are a `SliceAt` of its buffer, under the ghost of `Fin`
with the spill at 2238. -/
theorem gf_slice {bL wb bp bm : List Hole} {M : Mid} {tf : Model.TState} {liveV : List Hole} {regsV : Reg → Word}
    {mV M1 : MachineState} (h : Gf env l t bs live0 R0 m0 τ0 bc bL wb bp bm M tf liveV regsV mV (ms33 R0 regsV mV) M1)
    {g : Rv64mc.Heap.Llff.LHeap} {lv : List Hole} (hA : AllocAt env.alloc M1 g lv) (hbp : ∀ b ∈ bp, b ∈ lv) :
    SliceAt lv (M.pt.take l.logMemory) (mV.getMem (spOf R0 + 0x2e0#64)) l.logMemory M1 := by
  have hs := V.sp_toNat
  have hw : ∀ d, 0x2d8 ≤ d → d < 0x2f0 →
      M1.getMem (spOf R0 + BitVec.ofNat 64 d) = mV.getMem (spOf R0 + BitVec.ofNat 64 d) := by
    intro d h1 h2
    rw [h.kf _ (by rw [V.frame_toNat (by omega)]; omega) (by rw [V.frame_toNat (by omega)]; omega)]
    simp only [ms33, ms25]
    rw [show (0x1e8#64 : Word) = BitVec.ofNat 64 0x1e8 from rfl, show (0x38#64 : Word) = BitVec.ofNat 64 0x38 from rfl,
      show (0x98#64 : Word) = BitVec.ofNat 64 0x98 from rfl, show (0x90#64 : Word) = BitVec.ofNat 64 0x90 from rfl,
      show (0xc0#64 : Word) = BitVec.ofNat 64 0xc0 from rfl, show (0x1f8#64 : Word) = BitVec.ofNat 64 0x1f8 from rfl,
      show (0x1f0#64 : Word) = BitVec.ofNat 64 0x1f0 from rfl,
      V.fw_ne (by decide) (by omega) (by omega), V.fw_ne (by decide) (by omega) (by omega),
      V.fw_ne (by decide) (by omega) (by omega), V.fw_ne (by decide) (by omega) (by omega),
      V.fw_ne (by decide) (by omega) (by omega), V.fw_ne (by decide) (by omega) (by omega),
      V.fw_ne (by decide) (by omega) (by omega)]
  have hpt : EVecAtH M1 (spOf R0 + 0x2d8#64) (M.pt.map Model.limbs) bp := by
    refine evec_keep h.fin.kept.point.1 (fun o ho => ?_) (fun b hb y h1 h2 => h.kb b (by simp [hb]) y h1 h2)
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons, List.not_mem_nil,
      or_false] at ho
    rw [show (0x2d8#64 : Word) = BitVec.ofNat 64 0x2d8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hw _ (by omega) (by omega)
  have := slice_evec hA hpt hbp (n := l.logMemory) (by have := h.fin.pt_mem; omega)
  rwa [show spOf R0 + 0x2d8#64 + 8#64 = spOf R0 + BitVec.ofNat 64 0x2e0 by rw [BitVec.add_assoc]; rfl,
    hw 0x2e0 (by decide) (by decide)] at this

end Vx

set_option maxRecDepth 4000 in
/-- **Labels 2233 to 2241**: the spill to `sp + 0x1e8`, `claim(2, memory_low, memory_final)` into `sp + 0x3c0`; to
`Tm3` at 2242. -/
theorem b25c (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nC : Nat}
    (hC : ClaimC env p L.closure0.idx nC) (hnC : 0x5d0 + nC ≤ need)
    {bL wb bp bm : List Hole} {M : Mid} {tf : Model.TState} {liveV : List Hole} {regsV : Reg → Word}
    {mV : MachineState} {b0 b1 : List Hole} {bf : Hole}
    (h : Tm2 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm M tf liveV regsV mV b0 b1 bf)
    (hk : ∀ live' regs' m' b2,
      Tm3 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm M tf liveV regsV mV b0 b1 bf b2 →
      Run p i Q ret top rest m0 4484 regs' m') :
    Run p i Q ret top rest m0 4466 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hx2 := V.x2
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := hw.top_le
  have e1e8 : top + 18446744073709550616#64 = spOf R0 + 0x1e8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 0x3c0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have t3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  have t1e8 := V.frame_toNat (R0 := R0) (c := 0x1e8) (by decide)
  have g1e8 := hdr_win V (nD := 0) (c := 0x1e8) V.need hw (by decide) (by decide)
  have hspc : (top + 18446744073709550128#64).toNat = (spOf R0).toNat := by rw [V.sp_eq]
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hown : ∀ b ∈ finOwn bL wb bp bm R0 regsV mV, b ∈ live := fun b hb =>
    h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb)))
  have hlm : l.logMemory ≤ busDepth l := V.pre.2.2.2.2.2.2.1
  obtain ⟨tm0, hm0⟩ := fin_memRun h.gf.fin.model
  obtain ⟨-, hd64⟩ := mem_ptlen hm0
  have elm : (regs .x8).toNat = l.logMemory := by
    rw [h.x8, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  -- the spill
  have hW1 : FrameW (fun x => x = spOf R0 + 0x1e8#64) m (m.setMem (spOf R0 + 0x1e8#64) (regs .x9)) :=
    (FrameW.refl _ m).setMem rfl
  have hA1 : AllocAt env.alloc (m.setMem (spOf R0 + 0x1e8#64) (regs .x9)) g live := allocAt_frameW hA hW1
    fun x hx => notStep_frame (sp := spOf R0) (by omega) (Nat.le_refl _) (by rw [hx, t1e8]; omega)
  have F1 := V.fr_keep h.fr hW1 (fun x hx => .inr (.inl ⟨by rw [hx, t1e8]; omega, by rw [hx, t1e8]; omega⟩)) hl0
    (Nat.le_refl _) h.fr.sp
  have G1 : Gf env l t bs live0 R0 m0 τ0 bc bL wb bp bm M tf liveV regsV mV (ms33 R0 regsV mV)
      (m.setMem (spOf R0 + 0x1e8#64) (regs .x9)) := by
    have := V.gf_lo h.gf (c := 0x1e8) (by decide) (regsV .x8)
    rwa [h.x9]
  have hSl : SliceAt live (M.pt.take l.logMemory) (regs .x18) (regs .x8).toNat
      (m.setMem (spOf R0 + 0x1e8#64) (regs .x9)) := by
    rw [h.x18, elm]; exact V.gf_slice G1 hA1 fun b hb => hown b (by simp [hb])
  obtain ⟨hSl1, hSl2, hSl3⟩ := hSl
  have hv : Model.limbs M.mf = (regs .x23, regs .x9) := by
    rw [h.rk.2.2.1, h.x9]; exact G1.fin.mf.symm
  have hDv : ∀ r : Reg → Word, r .x13 = regs .x8 → ∀ M' : MachineState,
      claimP r M' = allocP (GenF.Layouts.E.byteSize * l.logMemory) := fun r hr M' => by
    simp only [claimP, allocP, hr, elm, GenF.Layouts.E.byteSize]
    by_cases hz : l.logMemory = 0 <;> simp [hz]
  have h79 : spentTo l bc 7 + allocP (GenF.Layouts.E.byteSize * l.logMemory) ≤ vbbP l bc := by
    refine le_trans ?_ (spentTo_le l bc (k := 9) (by decide))
    simp only [spentTo, vbbParts, List.take, List.sum_cons, List.sum_nil]
    omega
  have hB : ∀ r : Reg → Word, r .x13 = regs .x8 → ∀ M' : MachineState,
      spentTo l bc 7 + claimP r M' ≤ vbbP l bc := fun r hr M' => by rw [hDv r hr M']; exact h79
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4484] with [hL, hnC] using [hC (M.pt.take l.logMemory) M.mf live [] τ]
  all_goals subst hP
  all_goals simp only [e1e8, e3c0] at *
  all_goals try first
    | exact V.static F1.frame
    | (rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.stk; omega)
    | with_reducible exact hSl3
    | with_reducible exact ⟨g, hA1, by simp, hτg⟩
    | (intro fr st r' m' hs hacc
       exact V.hstop fr st r' m' ⟨hs.1, .inl (stop_room hs.2 hτ (hB _ rfl _))⟩ hacc)
  obtain ⟨g', lv', hA', hPR, b2, hlv, -, hc2⟩ := hret1_16
  simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, Tactic.rf_get_x11,
    show (2#64 : Word).toNat = 2 from rfl] at hc2
  have hf : FrameW (fun x => StepW env live (spOf R0) x ∨
      ((spOf R0).toNat + 0x3c0 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x3f0))
      (m.setMem (spOf R0 + 0x1e8#64) (regs .x9)) m1 :=
    fun a ha => hret1_14 a fun hx => ha (by
      rcases heapW_split hx with h1 | h1
      · left; simpa only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2, ← V.sp_eq] using h1
      · right
        simp only [ClaimOut, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, t3c0] at h1
        omega)
  have hf' : FrameW (fun x => StepW env live (spOf R0) x ∨ x = spOf R0 + 0x1e8#64 ∨
      ((spOf R0).toNat + 0x3c0 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x3f0)) m m1 :=
    fun a ha => (hf a fun h => ha (h.elim .inl fun h => .inr (.inr h))).trans (hW1 a fun h => ha (.inr (.inl h)))
  have hfr : ∀ x : Word, (spOf R0).toNat + 0x1f0 ≤ x.toNat → x.toNat < (spOf R0).toNat + 0x3c0 →
      m1.getMem x = m.getMem x := fun x h1 h2 => hf' x (by
    rintro (h | h | ⟨h3, h4⟩)
    · exact notStep_frame (sp := spOf R0) (by omega) (Nat.le_refl _) (by omega) h
    · subst h; rw [t1e8] at h1; omega
    · omega)
  have hmem : ∀ b ∈ bf :: (b0 ++ b1), b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_left _ (by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact List.mem_append_right _ (List.mem_singleton_self _)
    · exact List.mem_append_left _ (List.mem_append_right _ (by
        simp only [List.mem_append] at hb ⊢; exact hb.symm))))
  have hh : HK m m1 (spOf R0 + 0x308#64) := by
    intro o ho
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons, List.not_mem_nil,
      or_false] at ho
    rw [show (0x308#64 : Word) = BitVec.ofNat 64 0x308 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfr _ (by rw [V.frame_toNat (by omega)]; omega) (by rw [V.frame_toNat (by omega)]; omega)
  have hbk : BKs m m1 (bf :: (b0 ++ b1)) := fun b hb y h1 h2 => hf' y (by
    have hb' := hmem b hb
    have h2' : y.toNat < b.addr + b.size := h2
    obtain ⟨-, c2, -⟩ := allocAt_block hA hb'
    rintro (h | h | ⟨h3, h4⟩)
    · exact notStep_block hA hb' h1 h2' h
    · subst h; rw [t1e8] at h1 h2'; omega
    · omega)
  have hH := HeapAt.call h.heap ⟨g, hA, by simp, hτg⟩ hτ hA' hPR (new := b2) hlv
  have hDa : (if l.logMemory = 0 then 0 else alignSize (16 * l.logMemory)) =
      allocP (GenF.Layouts.E.byteSize * l.logMemory) := by
    simp only [allocP, GenF.Layouts.E.byteSize]
    by_cases hz : l.logMemory = 0 <;> simp [hz]
  simp only [claimP, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x13, elm, hDa] at hH
  have G2 := Vx.gf_keep G1 hf fun x hx => by
    rcases hx with h1 | ⟨h1, h2⟩
    · refine ⟨?_, fun e he ⟨k1, k2⟩ => notStep_block hA (hown e he) k1 k2 h1⟩
      by_contra hc
      exact notStep_frame (by omega) (Nat.le_refl _) (by omega) h1
    · refine ⟨.inr (by omega), fun e he ⟨k1, k2⟩ => ?_⟩
      obtain ⟨-, c2, -⟩ := allocAt_block hA (hown e he)
      omega
  have W1 : ∀ x, (StepW env live (spOf R0) x ∨ x = spOf R0 + 0x1e8#64 ∨
      ((spOf R0).toNat + 0x3c0 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x3f0)) →
      StepW env live (spOf R0) x ∨ ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568) := by
    rintro x (h1 | h1 | ⟨h1, h2⟩)
    · exact .inl h1
    · subst h1; exact .inr ⟨by rw [t1e8]; omega, by rw [t1e8]; omega⟩
    · exact .inr ⟨by omega, by omega⟩
  have T2 := V.tr_keep h.transcript h.fr.proof hA hf' W1 hl0 (Nat.le_refl _)
  have F2 : ∀ x, (StepW env live (spOf R0) x ∨ x = spOf R0 + 0x1e8#64 ∨
      ((spOf R0).toNat + 0x3c0 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x3f0)) →
      StepW env live (spOf R0) x ∨ ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568) ∨
        x = R0 .x12 := fun x hx => (W1 x hx).elim .inl fun h => .inr (.inl h)
  simp only [MachineState.code_setMem] at hret1_17
  exact hk lv' _ _ b2 ⟨G2, V.fr_keep h.fr hf' F2 hl0 (Nat.le_refl _) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm),
    (Tactic.rf_get_x8 ..).trans h.x8, (Tactic.rf_get_x9 ..).trans h.x9, (Tactic.rf_get_x18 ..).trans h.x18,
    ⟨(Tactic.rf_get_x21 ..).trans h.rk.1, (Tactic.rf_get_x22 ..).trans h.rk.2.1,
      (Tactic.rf_get_x23 ..).trans h.rk.2.2.1, (Tactic.rf_get_x25 ..).trans h.rk.2.2.2.1,
      (Tactic.rf_get_x26 ..).trans h.rk.2.2.2.2.1, (Tactic.rf_get_x27 ..).trans h.rk.2.2.2.2.2⟩,
    (hh _ (by simp)).trans h.cap, claims_keep h.claims hh hbk, hc2,
    hH, T2, h.mem_len⟩ (hret1_17.trans hcd)

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.b25c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.b25c
