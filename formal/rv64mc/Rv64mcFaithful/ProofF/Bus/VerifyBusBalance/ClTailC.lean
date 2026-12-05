/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ClTailC

  **Part B25 of `verify_bus_balance`, its sixth run** (wave B2), labels 2265 to 2273: from `G65`,
  `claim(3, bytecode_low, bytecode_final)` (closure 0, `ClaimC`) into `sp + 0x3c0`; to `Tm4` at 2274. Closure 0 stops
  only without room for the point's copy, within the tenth part of `spentTo`.

  ## Main definitions

  * `Tm4`: the state at label 2274

  ## Main results

  * `spentTo_ten`: the tenth part, the bytecode point's copy
  * `Vx.gf_sliceN`: the point's first `n` elements, a `SliceAt` of its buffer
  * `b25f`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ClTailP

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.Claim (SliceAt ClaimC ClaimOut claimP)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **The tenth part of `spentTo`** is the bytecode point's copy. -/
theorem spentTo_ten (l : Model.LayoutRust) (bc : Model.BytecodeRust) :
    spentTo l bc 10 = spentTo l bc 9 + allocP (GenF.Layouts.E.byteSize * l.logBytecode) := by
  simp only [spentTo, vbbParts, List.take, List.sum_cons, List.sum_nil]
  omega

/-- **`Tm4`, label 2274**: `G65` with `claim(3, bytecode_low, bytecode_final)` at `sp + 0x3c0` (owning `b3`, new),
`log_bytecode` in `x24`. -/
structure Tm4 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm : List Hole) (M : Mid) (tf : Model.TState) (liveV : List Hole)
    (regsV : Reg → Word) (mV : MachineState) (b0 b1 : List Hole) (bf : Hole) (b2 b3 : List Hole) : Prop where
  gf : Gf env l t bs live0 R0 m0 τ0 bc bL wb bp bm M tf liveV regsV mV (ms33 R0 regsV mV) m
  fr : Fr env live0 R0 m0 regs m
  x8 : regs .x8 = mV.getMem (spOf R0 + 0x2e0#64)
  x9 : regs .x9 = 2#64
  x18 : regs .x18 = m.getMem (spOf R0 + 0x310#64)
  x19 : regs .x19 = 4#64
  x20 : regs .x20 = 3#64
  x24 : regs .x24 = BitVec.ofNat 64 l.logBytecode
  rk : regs .x21 = regsV .x21 ∧ regs .x22 = regsV .x22 ∧ regs .x23 = regsV .x23 ∧ regs .x25 = regsV .x25 ∧
    regs .x26 = regsV .x26 ∧ regs .x27 = regsV .x27
  cap : m.getMem (spOf R0 + 0x308#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 4#64
  claims : ColumnClaimsAtH m (spOf R0 + 0x308#64)
    [⟨0, M.pt.take l.logMemory, M.mem.getD 0 0⟩, ⟨1, M.pt.take l.logMemory, M.mem.getD 1 0⟩,
      ⟨2, M.pt.take l.logMemory, M.mf⟩] (bf :: (b0 ++ b1 ++ b2))
  c3 : ColumnClaimAtH m (spOf R0 + 0x3c0#64) ⟨3, M.pt.take l.logBytecode, M.bf⟩ b3
  heap : HeapAt env live0 τ0 live m (finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ [bf] ++ b2 ++ b3)
    (spentTo l bc 10)
  transcript : TranscriptAtH env m (R0 .x12) tf bs
  mem_len : 1 < M.mem.length

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **The point's first `n` elements** are a `SliceAt` of its buffer, under the ghost of `Fin` with the spill at
2238. -/
theorem gf_sliceN {bL wb bp bm : List Hole} {M : Mid} {tf : Model.TState} {liveV : List Hole}
    {regsV : Reg → Word} {mV M1 : MachineState}
    (h : Gf env l t bs live0 R0 m0 τ0 bc bL wb bp bm M tf liveV regsV mV (ms33 R0 regsV mV) M1)
    {g : Rv64mc.Heap.Llff.LHeap} {lv : List Hole} (hA : AllocAt env.alloc M1 g lv) (hbp : ∀ b ∈ bp, b ∈ lv)
    {n : Nat} (hn : n ≤ M.pt.length) :
    SliceAt lv (M.pt.take n) (mV.getMem (spOf R0 + 0x2e0#64)) n M1 := by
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
  have := slice_evec hA hpt hbp (n := n) (by simpa using hn)
  rwa [show spOf R0 + 0x2d8#64 + 8#64 = spOf R0 + BitVec.ofNat 64 0x2e0 by rw [BitVec.add_assoc]; rfl,
    hw 0x2e0 (by decide) (by decide)] at this

end Vx

set_option maxRecDepth 4000 in
/-- **Labels 2265 to 2273**: `claim(3, bytecode_low, bytecode_final)` into `sp + 0x3c0`; to `Tm4` at 2274. -/
theorem b25f (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nC : Nat}
    (hC : ClaimC env p L.closure0.idx nC) (hnC : 0x5d0 + nC ≤ need)
    {bL wb bp bm : List Hole} {M : Mid} {tf : Model.TState} {liveV : List Hole} {regsV : Reg → Word}
    {mV : MachineState} {b0 b1 : List Hole} {bf : Hole} {b2 : List Hole}
    (h : G65 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm M tf liveV regsV mV b0 b1 bf b2)
    (hk : ∀ live' regs' m' b3,
      Tm4 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm M tf liveV regsV mV b0 b1 bf b2 b3 →
      Run p i Q ret top rest m0 4548 regs' m') :
    Run p i Q ret top rest m0 4530 regs m := by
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
  have e128 : top + 18446744073709550424#64 = spOf R0 + 0x128#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e1f0 : top + 18446744073709550624#64 = spOf R0 + 0x1f0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e1f8 : top + 18446744073709550632#64 = spOf R0 + 0x1f8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 0x3c0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have t3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  have fne : ∀ c d : Nat, c < 0x5d0 → d < 0x5d0 → c ≠ d →
      spOf R0 + BitVec.ofNat 64 c ≠ spOf R0 + BitVec.ofNat 64 d := fun c d hc hd hcd =>
    Tactic.ne_of_toNat (by rw [V.frame_toNat hc, V.frame_toNat hd]; omega)
  have hlo : ∀ c : Nat, c < 0x308 → m.getMem (spOf R0 + BitVec.ofNat 64 c) =
      (ms33 R0 regsV mV).getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc =>
    h.gf.kf _ (by rw [V.frame_toNat (by omega)]; omega) (by rw [V.frame_toNat (by omega)]; omega)
  have hlb : m.getMem (spOf R0 + 0x128#64) = BitVec.ofNat 64 l.logBytecode := by
    rw [hlo 0x128 (by decide), ← h.gf.fin.hd.lb]
    simp (disch := (apply fne <;> omega)) only [ms33, ms25,
      MachineState.getMem_setMem_ne]
  have hb0 : m.getMem (spOf R0 + 0x1f0#64) = regsV .x12 := by
    rw [hlo 0x1f0 (by decide)]
    simp only [ms33, ms25]
    rw [show (0x1e8#64 : Word) = BitVec.ofNat 64 0x1e8 from rfl, show (0x38#64 : Word) = BitVec.ofNat 64 0x38 from rfl,
      show (0x98#64 : Word) = BitVec.ofNat 64 0x98 from rfl, show (0x90#64 : Word) = BitVec.ofNat 64 0x90 from rfl,
      show (0xc0#64 : Word) = BitVec.ofNat 64 0xc0 from rfl, show (0x1f8#64 : Word) = BitVec.ofNat 64 0x1f8 from rfl,
      show (0x1f0#64 : Word) = BitVec.ofNat 64 0x1f0 from rfl,
      V.fw_ne (by decide) (by decide) (by decide), V.fw_ne (by decide) (by decide) (by decide),
      V.fw_ne (by decide) (by decide) (by decide), V.fw_ne (by decide) (by decide) (by decide),
      V.fw_ne (by decide) (by decide) (by decide), V.fw_ne (by decide) (by decide) (by decide),
      MachineState.getMem_setMem_eq]
  have hb1 : m.getMem (spOf R0 + 0x1f8#64) = regsV .x11 := by
    rw [hlo 0x1f8 (by decide)]
    simp only [ms33, ms25]
    rw [show (0x1e8#64 : Word) = BitVec.ofNat 64 0x1e8 from rfl, show (0x38#64 : Word) = BitVec.ofNat 64 0x38 from rfl,
      show (0x98#64 : Word) = BitVec.ofNat 64 0x98 from rfl, show (0x90#64 : Word) = BitVec.ofNat 64 0x90 from rfl,
      show (0xc0#64 : Word) = BitVec.ofNat 64 0xc0 from rfl, show (0x1f8#64 : Word) = BitVec.ofNat 64 0x1f8 from rfl,
      show (0x1f0#64 : Word) = BitVec.ofNat 64 0x1f0 from rfl,
      V.fw_ne (by decide) (by decide) (by decide), V.fw_ne (by decide) (by decide) (by decide),
      V.fw_ne (by decide) (by decide) (by decide), V.fw_ne (by decide) (by decide) (by decide),
      V.fw_ne (by decide) (by decide) (by decide),
      MachineState.getMem_setMem_eq]
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hown : ∀ b ∈ finOwn bL wb bp bm R0 regsV mV, b ∈ live := fun b hb =>
    h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hb))))
  obtain ⟨tm0, hm0⟩ := fin_memRun h.gf.fin.model
  obtain ⟨hpl, hd64⟩ := mem_ptlen hm0
  have hlbn : l.logBytecode ≤ M.pt.length := Nat.le_of_not_lt h.gf.fin.pt_bc
  have elb : (BitVec.ofNat 64 l.logBytecode).toNat = l.logBytecode := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hSl := V.gf_sliceN h.gf hA (fun b hb => hown b (by simp [hb])) hlbn
  rw [← h.x8] at hSl
  obtain ⟨hSl1, hSl2, hSl3⟩ := hSl
  have hv : Model.limbs M.bf = (m.getMem (spOf R0 + 0x1f0#64), m.getMem (spOf R0 + 0x1f8#64)) := by
    rw [hb0, hb1]; exact h.gf.fin.bf.symm
  have hDv : ∀ r : Reg → Word, r .x13 = BitVec.ofNat 64 l.logBytecode → ∀ M' : MachineState,
      claimP r M' = allocP (GenF.Layouts.E.byteSize * l.logBytecode) := fun r hr M' => by
    simp only [claimP, allocP, hr, elb, GenF.Layouts.E.byteSize]
    by_cases hz : l.logBytecode = 0 <;> simp [hz]
  have h910 : spentTo l bc 9 + allocP (GenF.Layouts.E.byteSize * l.logBytecode) ≤ vbbP l bc := by
    rw [← spentTo_ten]; exact spentTo_le l bc (by decide)
  have hB : ∀ r : Reg → Word, r .x13 = BitVec.ofNat 64 l.logBytecode → ∀ M' : MachineState,
      spentTo l bc 9 + claimP r M' ≤ vbbP l bc := fun r hr M' => by rw [hDv r hr M']; exact h910
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4548] with [hL, hnC] using [hC (M.pt.take l.logBytecode) M.bf live [] τ]
  all_goals subst hP
  all_goals simp only [e128, e1f0, e1f8, e3c0, hlb] at *
  all_goals try first
    | exact V.static h.fr.frame
    | (rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.stk; omega)
    | (rw [elb]; exact hSl1)
    | (rw [elb]; exact hSl2)
    | exact hv
    | with_reducible exact ⟨g, hA, by simp, hτg⟩
    | (intro fr st r' m' hs hacc
       exact V.hstop fr st r' m' ⟨hs.1, .inl (stop_room hs.2 hτ (hB _ rfl _))⟩ hacc)
  obtain ⟨g', lv', hA', hPR, b3, hlv, -, hc3⟩ := hret1_16
  simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, Tactic.rf_get_x11,
    show (3#64 : Word).toNat = 3 from rfl] at hc3
  have hf : FrameW (fun x => StepW env live (spOf R0) x ∨
      ((spOf R0).toNat + 0x3c0 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x3f0)) m m1 :=
    fun a ha => hret1_14 a fun hx => ha (by
      rcases heapW_split hx with h1 | h1
      · left; simpa only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2, ← V.sp_eq] using h1
      · right
        simp only [ClaimOut, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, t3c0] at h1
        omega)
  have hfr : ∀ x : Word, (spOf R0).toNat + 0x1f0 ≤ x.toNat → x.toNat < (spOf R0).toNat + 0x3c0 →
      m1.getMem x = m.getMem x := fun x h1 h2 => hf x (by
    rintro (h | ⟨h3, h4⟩)
    · exact notStep_frame (sp := spOf R0) (by omega) (Nat.le_refl _) (by omega) h
    · omega)
  have hmem : ∀ b ∈ bf :: (b0 ++ b1 ++ b2), b ∈ live := fun b hb => h.heap.perm.symm.subset
    (List.mem_append_left _ (by
      simp only [List.mem_cons, List.mem_append] at hb ⊢
      rcases hb with rfl | (hb | hb) | hb
      · exact .inl (.inr (.inl rfl))
      · exact .inl (.inl (.inr (.inr hb)))
      · exact .inl (.inl (.inr (.inl hb)))
      · exact .inr hb))
  have hh : HK m m1 (spOf R0 + 0x308#64) := by
    intro o ho
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons, List.not_mem_nil,
      or_false] at ho
    rw [show (0x308#64 : Word) = BitVec.ofNat 64 0x308 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfr _ (by rw [V.frame_toNat (by omega)]; omega) (by rw [V.frame_toNat (by omega)]; omega)
  have hbk : BKs m m1 (bf :: (b0 ++ b1 ++ b2)) := fun b hb y h1 h2 => hf y (by
    have hb' := hmem b hb
    have h2' : y.toNat < b.addr + b.size := h2
    obtain ⟨-, c2, -⟩ := allocAt_block hA hb'
    rintro (h | ⟨h3, h4⟩)
    · exact notStep_block hA hb' h1 h2' h
    · omega)
  have hH := HeapAt.call h.heap ⟨g, hA, by simp, hτg⟩ hτ hA' hPR (new := b3) hlv
  have hDa : (if l.logBytecode = 0 then 0 else alignSize (16 * l.logBytecode)) =
      allocP (GenF.Layouts.E.byteSize * l.logBytecode) := by
    simp only [allocP, GenF.Layouts.E.byteSize]
    by_cases hz : l.logBytecode = 0 <;> simp [hz]
  simp only [claimP, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x13, elb, hDa, ← spentTo_ten] at hH
  have G2 := Vx.gf_keep h.gf hf fun x hx => by
    rcases hx with h1 | ⟨h1, h2⟩
    · refine ⟨?_, fun e he ⟨k1, k2⟩ => notStep_block hA (hown e he) k1 k2 h1⟩
      by_contra hc
      exact notStep_frame (by omega) (Nat.le_refl _) (by omega) h1
    · refine ⟨.inr (by omega), fun e he ⟨k1, k2⟩ => ?_⟩
      obtain ⟨-, c2, -⟩ := allocAt_block hA (hown e he)
      omega
  have W1 : ∀ x, (StepW env live (spOf R0) x ∨
      ((spOf R0).toNat + 0x3c0 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x3f0)) →
      StepW env live (spOf R0) x ∨ ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568) := by
    rintro x (h1 | ⟨h1, h2⟩)
    · exact .inl h1
    · exact .inr ⟨by omega, by omega⟩
  have T2 := V.tr_keep h.transcript h.fr.proof hA hf W1 hl0 (Nat.le_refl _)
  have F2 : ∀ x, (StepW env live (spOf R0) x ∨
      ((spOf R0).toNat + 0x3c0 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x3f0)) →
      StepW env live (spOf R0) x ∨ ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568) ∨
        x = R0 .x12 := fun x hx => (W1 x hx).elim .inl fun h => .inr (.inl h)
  have t310 := V.frame_toNat (R0 := R0) (c := 0x310) (by decide)
  exact hk lv' _ _ b3 ⟨G2, V.fr_keep h.fr hf F2 hl0 (Nat.le_refl _) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm),
    (Tactic.rf_get_x8 ..).trans h.x8, (Tactic.rf_get_x9 ..).trans h.x9,
    (Tactic.rf_get_x18 ..).trans (h.x18.trans (hfr _ (by omega) (by omega)).symm),
    (Tactic.rf_get_x19 ..).trans h.x19, (Tactic.rf_get_x20 ..).trans h.x20, Tactic.rf_get_x24 ..,
    ⟨(Tactic.rf_get_x21 ..).trans h.rk.1, (Tactic.rf_get_x22 ..).trans h.rk.2.1,
      (Tactic.rf_get_x23 ..).trans h.rk.2.2.1, (Tactic.rf_get_x25 ..).trans h.rk.2.2.2.1,
      (Tactic.rf_get_x26 ..).trans h.rk.2.2.2.2.1, (Tactic.rf_get_x27 ..).trans h.rk.2.2.2.2.2⟩,
    (hh _ (by simp)).trans h.cap, claims_keep h.claims hh hbk, hc3,
    hH, T2, h.mem_len⟩ (hret1_17.trans hcd)

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.b25f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.b25f
