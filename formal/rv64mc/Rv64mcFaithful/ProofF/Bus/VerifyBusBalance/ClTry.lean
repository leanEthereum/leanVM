/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ClTry

  **Part B25 of `verify_bus_balance`, its first run** (wave B2), labels 2208 to 2228: from `Fin`, the blocks'
  registers and `bytecode_final` spilled, `try_map`'s captures written, and `[0, 1].try_map(closure 1)` into
  `sp + 0x3c0`; to `Tm1` at 2229. `try_map` stops only without room or where a column is past `memory`'s length,
  which `memory = next_scalars(2)` refutes.

  ## Main definitions

  * `finOwn`: the blocks `Fin` owns
  * `ms25`: `Fin`'s memory after the spills at 2208 to 2213
  * `Gf`: the ghost of `Fin`, the frame below `sp + 0x308` and `Fin`'s blocks kept
  * `Tm1`: the state at label 2229

  ## Main results

  * `Vx.gf_init`, `Vx.gf_keep`, `Vx.gf_hi`: the ghost from `Fin`, across writes and across a store above it
  * `slice_evec`: a prefix of a `Vec<E>` in use is a `SliceAt`
  * `b25a`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FinNext

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.Claim (SliceAt)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- `Fin`'s blocks: the layouts, the weights, the point, the tree values, `memory`. -/
abbrev finOwn (bL wb bp bm : List Hole) (R0 : Reg → Word) (regsV : Reg → Word) (mV : MachineState) : List Hole :=
  bL ++ wb ++ bp ++ eBuf (mV.getMem (spOf R0 + 0x140#64)) (regsV .x18).toNat ++ bm

/-- `Fin`'s memory after labels 2208 to 2213: `bytecode_final`, the tree values' capacity and three blocks' words
spilled. -/
abbrev ms25 (R0 : Reg → Word) (regsV : Reg → Word) (mV : MachineState) : MachineState :=
  (((((mV.setMem (spOf R0 + 0x1f0#64) (regsV .x12)).setMem (spOf R0 + 0x1f8#64) (regsV .x11)).setMem
    (spOf R0 + 0xc0#64) (regsV .x18)).setMem (spOf R0 + 0x90#64) (regsV .x24)).setMem (spOf R0 + 0x98#64)
    (regsV .x20)).setMem (spOf R0 + 0x38#64) (regsV .x19)

/-- **The ghost of `Fin`**: `Fin` at `liveV`, `regsV`, `mV`; the frame below `sp + 0x308` that of `Ms`, `Fin`'s
blocks those of `mV`. -/
structure Gf (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (bc : Model.BytecodeRust) (bL wb bp bm : List Hole) (M : Mid)
    (tf : Model.TState) (liveV : List Hole) (regsV : Reg → Word) (mV Ms m : MachineState) : Prop where
  fin : Fin env l t bs live0 R0 m0 τ0 liveV regsV mV bc bL wb bp bm M tf
  kf : ∀ x : Word, (spOf R0).toNat ≤ x.toNat → x.toNat < (spOf R0).toNat + 0x308 → m.getMem x = Ms.getMem x
  kb : ∀ e ∈ finOwn bL wb bp bm R0 regsV mV, ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size →
    m.getMem y = mV.getMem y

/-- **A prefix of a `Vec<E>` in use** (`n` of its `xs`) is a `SliceAt` of its buffer. -/
theorem slice_evec {M : MachineState} {a : Word} {xs : List E} {bs lv : List Hole} {g : Rv64mc.Heap.Llff.LHeap}
    (hA : AllocAt env.alloc M g lv) (h : EVecAtH M a (xs.map Model.limbs) bs) (hb : ∀ b ∈ bs, b ∈ lv) {n : Nat}
    (hn : n ≤ xs.length) : SliceAt lv (xs.take n) (M.getMem (a + 8#64)) n M := by
  obtain ⟨cap, ptr, buf, ebs, h0, h1, -, hl, hc, hp, hB, he, hE, rfl⟩ := h
  simp only [GenF.Layouts.Vec.ptr] at h1
  simp only [List.length_map] at hl
  rw [h1]
  refine ⟨by simp [hn], ?_, fun k hk => ?_⟩
  · rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact .inl h0
    refine .inr ?_
    rcases hB with ⟨h0', -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · simp only [GenF.Layouts.E.byteSize] at h0'; omega
    have hbl := hb b (by simp)
    obtain ⟨-, -, c3⟩ := allocAt_block hA hbl
    have := le_alignSize (GenF.Layouts.E.byteSize * cap)
    simp only [GenF.Layouts.E.byteSize] at this hbs
    refine ⟨by omega, b, hbl, by omega, by omega⟩
  · have hk' : k < xs.length := by simp at hk; omega
    have := (hE k (by simpa using hk') (by simp at he; omega)).1
    simpa [GenF.Layouts.E.byteSize] using this

/-- **`Tm1`, label 2229**: `try_map` returned the claims for columns 0 and 1 at `sp + 0x3c0` and `sp + 0x3f0`
(owning `b0`, `b1`); the memory point's pointer in `x18`, `log_memory` in `x8`, `memory_final`'s high limb in `x9`;
`Gf` the ghost. -/
structure Tm1 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm : List Hole) (M : Mid) (tf : Model.TState) (liveV : List Hole)
    (regsV : Reg → Word) (mV : MachineState) (b0 b1 : List Hole) : Prop where
  gf : Gf env l t bs live0 R0 m0 τ0 bc bL wb bp bm M tf liveV regsV mV (ms25 R0 regsV mV) m
  fr : Fr env live0 R0 m0 regs m
  x8 : regs .x8 = BitVec.ofNat 64 l.logMemory
  x9 : regs .x9 = regsV .x8
  x18 : regs .x18 = mV.getMem (spOf R0 + 0x2e0#64)
  rk : regs .x21 = regsV .x21 ∧ regs .x22 = regsV .x22 ∧ regs .x23 = regsV .x23 ∧ regs .x25 = regsV .x25 ∧
    regs .x26 = regsV .x26 ∧ regs .x27 = regsV .x27
  c0 : ColumnClaimAtH m (spOf R0 + 0x3c0#64) ⟨0, M.pt.take l.logMemory, M.mem.getD 0 0⟩ b0
  c1 : ColumnClaimAtH m (spOf R0 + 0x3c0#64 + 48#64) ⟨1, M.pt.take l.logMemory, M.mem.getD 1 0⟩ b1
  heap : HeapAt env live0 τ0 live m (finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0)) (spentTo l bc 6)
  transcript : TranscriptAtH env m (R0 .x12) tf bs
  mem_len : 1 < M.mem.length

/-- **`memory` has two elements**, as `next_scalars(2)` returns. -/
theorem fin_mem_len {M : Mid} {tf : Model.TState} (h : (finRun l).run t = some (M, tf)) : M.mem.length = 2 := by
  unfold finRun at h
  obtain ⟨⟨w, b, ct, pt, tv⟩, t1, -, h⟩ := bind_some_inv h
  obtain ⟨mem, t2, h2, h⟩ := bind_some_inv h
  obtain ⟨mf, t3, -, h⟩ := bind_some_inv h
  obtain ⟨bf, t4, -, h⟩ := bind_some_inv h
  simp only [StateT.run_pure] at h
  obtain ⟨rfl, -⟩ := h
  exact Model.Returns.nextScalars 2 _ _ _ h2

/-- **`finRun`'s first step** is `memRun`. -/
theorem fin_memRun {M : Mid} {tf : Model.TState} (h : (finRun l).run t = some (M, tf)) :
    ∃ tm, (memRun l).run t = some ((M.w, M.b, M.ct, M.pt, M.tv), tm) := by
  unfold finRun at h
  obtain ⟨⟨w, b, ct, pt, tv⟩, t1, h1, h⟩ := bind_some_inv h
  obtain ⟨mem, t2, -, h⟩ := bind_some_inv h
  obtain ⟨mf, t3, -, h⟩ := bind_some_inv h
  obtain ⟨bf, t4, -, h⟩ := bind_some_inv h
  simp only [StateT.run_pure] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨t1, h1⟩

/-- `spentTo`'s sixth part: `try_map`'s two copies of the memory point. -/
theorem spentTo_six (l : Model.LayoutRust) (bc : Model.BytecodeRust) :
    spentTo l bc 6 = spentTo l bc 5 + 2 * allocP (GenF.Layouts.E.byteSize * l.logMemory) := by
  simp only [spentTo, vbbParts, List.take, List.sum_cons, List.sum_nil]
  omega

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **The ghost at the spills of labels 2208 to 2213.** -/
theorem gf_init {bL wb bp bm : List Hole} {M : Mid} {tf : Model.TState}
    (h : Fin env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm M tf) :
    Gf env l t bs live0 R0 m0 τ0 bc bL wb bp bm M tf live regs m (ms25 R0 regs m) (ms25 R0 regs m) := by
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  refine ⟨h, fun _ _ _ => rfl, fun e he y h1 h2 => ?_⟩
  obtain ⟨-, c2, -⟩ := allocAt_block hA (h.heap.perm.symm.subset (List.mem_append_left _ he))
  simp only [ms25]
  rw [show (0x38#64 : Word) = BitVec.ofNat 64 0x38 from rfl, show (0x98#64 : Word) = BitVec.ofNat 64 0x98 from rfl,
    show (0x90#64 : Word) = BitVec.ofNat 64 0x90 from rfl, show (0xc0#64 : Word) = BitVec.ofNat 64 0xc0 from rfl,
    show (0x1f8#64 : Word) = BitVec.ofNat 64 0x1f8 from rfl, show (0x1f0#64 : Word) = BitVec.ofNat 64 0x1f0 from rfl,
    V.fw_heap (by decide) _ (by omega), V.fw_heap (by decide) _ (by omega), V.fw_heap (by decide) _ (by omega),
    V.fw_heap (by decide) _ (by omega), V.fw_heap (by decide) _ (by omega), V.fw_heap (by decide) _ (by omega)]

omit V in
/-- **The ghost across writes** below the function's `sp` or at or above `sp + 0x308`, off `Fin`'s blocks. -/
theorem gf_keep {bL wb bp bm : List Hole} {M : Mid} {tf : Model.TState} {liveV : List Hole} {regsV : Reg → Word}
    {mV Ms M1 M2 : MachineState} {W : Word → Prop}
    (h : Gf env l t bs live0 R0 m0 τ0 bc bL wb bp bm M tf liveV regsV mV Ms M1) (hf : FrameW W M1 M2)
    (hW : ∀ x, W x → (x.toNat < (spOf R0).toNat ∨ (spOf R0).toNat + 0x308 ≤ x.toNat) ∧
      ∀ e ∈ finOwn bL wb bp bm R0 regsV mV, ¬ (e.addr ≤ x.toNat ∧ x.toNat < e.addr + e.size)) :
    Gf env l t bs live0 R0 m0 τ0 bc bL wb bp bm M tf liveV regsV mV Ms M2 :=
  ⟨h.fin, fun x h1 h2 => (hf x fun hw => by have := (hW x hw).1; omega).trans (h.kf x h1 h2),
    fun e he y h1 h2 => (hf y fun hw => (hW y hw).2 e he ⟨h1, h2⟩).trans (h.kb e he y h1 h2)⟩

/-- **The ghost across a store at or above `sp + 0x308`.** -/
theorem gf_hi {bL wb bp bm : List Hole} {M : Mid} {tf : Model.TState} {liveV : List Hole} {regsV : Reg → Word}
    {mV Ms M1 : MachineState} (h : Gf env l t bs live0 R0 m0 τ0 bc bL wb bp bm M tf liveV regsV mV Ms M1) {c : Nat}
    (hc1 : 0x308 ≤ c) (hc2 : c < 0x5d0) (v : Word) :
    Gf env l t bs live0 R0 m0 τ0 bc bL wb bp bm M tf liveV regsV mV Ms
      (M1.setMem (spOf R0 + BitVec.ofNat 64 c) v) := by
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.fin.heap.budget
  have hc := V.frame_toNat (R0 := R0) hc2
  refine ⟨h.fin, fun x h1 h2 => ?_, fun e he y h1 h2 => ?_⟩
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]; exact h.kf x h1 h2
  · obtain ⟨-, c2, -⟩ := allocAt_block hA (h.fin.heap.perm.symm.subset (List.mem_append_left _ he))
    rw [V.fw_heap hc2 _ (by omega)]; exact h.kb e he y h1 h2

end Vx

open Rv64mc.ProofF.Bus.TryMap (TryMapC) in
set_option maxHeartbeats 390000 in -- one executor run: the spills, the captures and the `try_map` call
/-- **Labels 2208 to 2228**: from `Fin`, the spills and `try_map`'s captures, `[0, 1].try_map(closure 1)`; to `Tm1`
at 2229. -/
theorem b25a (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nT : Nat}
    (hT : TryMapC env p L.tryMapNeverShortCircuitCH2be087e3.idx nT) (hnT : 0x5d0 + nT ≤ need)
    {bL wb bp bm : List Hole} {M : Mid} {tf : Model.TState}
    (h : Fin env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm M tf)
    (hk : ∀ live' regs' m' b0 b1,
      Tm1 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm M tf live regs m b0 b1 →
      Run p i Q ret top rest m0 4458 regs' m') :
    Run p i Q ret top rest m0 4416 regs m := by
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
  have e1f0 : top + 18446744073709550624#64 = spOf R0 + 0x1f0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e1f8 : top + 18446744073709550632#64 = spOf R0 + 0x1f8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ec0 : top + 18446744073709550320#64 = spOf R0 + 0xc0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e90 : top + 18446744073709550272#64 = spOf R0 + 0x90#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e98 : top + 18446744073709550280#64 = spOf R0 + 0x98#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e38 : top + 18446744073709550184#64 = spOf R0 + 0x38#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e520 : top + 18446744073709551440#64 = spOf R0 + 0x520#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e528 : top + 18446744073709551448#64 = spOf R0 + 0x528#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e530 : top + 18446744073709551456#64 = spOf R0 + 0x530#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e538 : top + 18446744073709551464#64 = spOf R0 + 0x538#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 0x3c0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e2f0 : top + 18446744073709550880#64 = spOf R0 + 0x2f0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e567 : top + 18446744073709551511#64 = spOf R0 + 0x567#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e120 : top + 18446744073709550416#64 = spOf R0 + 0x120#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e130 : top + 18446744073709550432#64 = spOf R0 + 0x130#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hown : ∀ b ∈ finOwn bL wb bp bm R0 regs m, b ∈ live := fun b hb =>
    h.heap.perm.symm.subset (List.mem_append_left _ hb)
  have hM := h.model
  have hml := fin_mem_len hM
  obtain ⟨tm0, hm0⟩ := fin_memRun hM
  obtain ⟨hpl, hd64⟩ := mem_ptlen hm0
  have hlm : l.logMemory ≤ busDepth l := V.pre.2.2.2.2.2.2.1
  -- the spills and the captures
  obtain ⟨M1, hM1⟩ : ∃ M1 : MachineState, M1 = (((((((((((m.setMem (spOf R0 + 0x1f0#64) (regs .x12)).setMem
      (spOf R0 + 0x1f8#64) (regs .x11)).setMem (spOf R0 + 0xc0#64) (regs .x18)).setMem (spOf R0 + 0x90#64)
      (regs .x24)).setMem (spOf R0 + 0x98#64) (regs .x20)).setMem (spOf R0 + 0x38#64) (regs .x19)).setMem
      (spOf R0 + 0x520#64) (spOf R0 + 0x567#64)).setMem (spOf R0 + 0x528#64) (m.getMem (spOf R0 + 0x120#64))).setMem
      (spOf R0 + 0x530#64) (m.getMem (spOf R0 + 0x130#64))).setMem (spOf R0 + 0x538#64) (spOf R0 + 0x2f0#64))) :=
    ⟨_, rfl⟩
  have hW1 : FrameW (fun x => ∃ c ∈ [0x1f0, 0x1f8, 0xc0, 0x90, 0x98, 0x38, 0x520, 0x528, 0x530, 0x538],
      x.toNat = (spOf R0).toNat + c) m M1 := by
    rw [hM1]
    refine (((((((((((FrameW.refl _ m).setMem ?_).setMem ?_).setMem ?_).setMem ?_).setMem ?_).setMem ?_).setMem
      ?_).setMem ?_).setMem ?_).setMem ?_) <;>
      exact ⟨_, by simp, V.frame_toNat (by decide)⟩
  have nW : ∀ x : Word, (∃ c ∈ [0x1f0, 0x1f8, 0xc0, 0x90, 0x98, 0x38, 0x520, 0x528, 0x530, 0x538],
      x.toNat = (spOf R0).toNat + c) → (spOf R0).toNat + 0x38 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x540 ∧
      (x.toNat < (spOf R0).toNat + 0x200 ∨ (spOf R0).toNat + 0x520 ≤ x.toNat) := by
    rintro x ⟨c, hc, e⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have F1 : Fr env live0 R0 m0 regs M1 := V.fr_keep h.fr hW1 (fun x hx => by
    have := nW x hx; exact .inr (.inl ⟨by omega, by omega⟩)) hl0 (Nat.le_refl _) h.fr.sp
  have nS : ∀ x, (∃ c ∈ [0x1f0, 0x1f8, 0xc0, 0x90, 0x98, 0x38, 0x520, 0x528, 0x530, 0x538],
      x.toNat = (spOf R0).toNat + c) → ¬ StepW env live (spOf R0) x := fun x hx =>
    notStep_frame (by omega) (Nat.le_refl _) (by have := nW x hx; omega)
  have hA1 : AllocAt env.alloc M1 g live := allocAt_frameW hA hW1 nS
  have nB : ∀ b ∈ live, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size →
      ¬ ∃ c ∈ [0x1f0, 0x1f8, 0xc0, 0x90, 0x98, 0x38, 0x520, 0x528, 0x530, 0x538],
        x.toNat = (spOf R0).toNat + c := fun b hb x h1 h2 hx => by
    obtain ⟨-, c2, -⟩ := allocAt_block hA hb
    have := nW x hx; omega
  have r528 : M1.getMem (spOf R0 + 0x528#64) = m.getMem (spOf R0 + 0x120#64) := by
    rw [hM1, V.fw_ne (by decide) (by decide) (by decide), V.fw_ne (by decide) (by decide) (by decide),
      MachineState.getMem_setMem_eq]
  have r530 : M1.getMem (spOf R0 + 0x530#64) = BitVec.ofNat 64 l.logMemory := by
    rw [hM1, V.fw_ne (by decide) (by decide) (by decide), MachineState.getMem_setMem_eq, h.hd.lm]
  have r538 : M1.getMem (spOf R0 + 0x538#64) = spOf R0 + 0x2f0#64 := by
    rw [hM1, MachineState.getMem_setMem_eq]
  have hnw : ∀ d, d < 0x5d0 → d ∉ [0x1f0, 0x1f8, 0xc0, 0x90, 0x98, 0x38, 0x520, 0x528, 0x530, 0x538] →
      ¬ ∃ c ∈ [0x1f0, 0x1f8, 0xc0, 0x90, 0x98, 0x38, 0x520, 0x528, 0x530, 0x538],
        (spOf R0 + BitVec.ofNat 64 d).toNat = (spOf R0).toNat + c := by
    rintro d hd hn ⟨c, hc, e⟩
    rw [V.frame_toNat hd] at e
    exact hn (by rw [show d = c by omega]; exact hc)
  have hhdr : ∀ c, c + 16 < 0x5d0 → c ∉ [0x1f0, 0x1f8, 0xc0, 0x90, 0x98, 0x38, 0x520, 0x528, 0x530, 0x538] →
      c + 8 ∉ [0x1f0, 0x1f8, 0xc0, 0x90, 0x98, 0x38, 0x520, 0x528, 0x530, 0x538] →
      c + 16 ∉ [0x1f0, 0x1f8, 0xc0, 0x90, 0x98, 0x38, 0x520, 0x528, 0x530, 0x538] →
      ¬ (∃ c' ∈ [0x1f0, 0x1f8, 0xc0, 0x90, 0x98, 0x38, 0x520, 0x528, 0x530, 0x538],
        (spOf R0 + BitVec.ofNat 64 c + BitVec.ofNat 64 GenF.Layouts.Vec.cap).toNat = (spOf R0).toNat + c') ∧
      ¬ (∃ c' ∈ [0x1f0, 0x1f8, 0xc0, 0x90, 0x98, 0x38, 0x520, 0x528, 0x530, 0x538],
        (spOf R0 + BitVec.ofNat 64 c + BitVec.ofNat 64 GenF.Layouts.Vec.ptr).toNat = (spOf R0).toNat + c') ∧
      ¬ (∃ c' ∈ [0x1f0, 0x1f8, 0xc0, 0x90, 0x98, 0x38, 0x520, 0x528, 0x530, 0x538],
        (spOf R0 + BitVec.ofNat 64 c + BitVec.ofNat 64 GenF.Layouts.Vec.len).toNat = (spOf R0).toNat + c') := by
    intro c hc h0 h8 h16
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    exact ⟨by simpa using hnw c (by omega) h0, hnw (c + 8) (by omega) h8, hnw (c + 16) (by omega) h16⟩
  have hMem1 : MemAt R0 M1 M.mem bm :=
    ⟨EVecAtH.keep h.memory.1 hW1 (hhdr 0x2f0 (by decide) (by decide) (by decide) (by decide))
      (fun b hb => nB b (hown b (by simp [hb]))), (hW1 _ (hnw 0x2f0 (by decide) (by decide))).trans h.memory.2⟩
  have hpt1 : EVecAtH M1 (spOf R0 + 0x2d8#64) (M.pt.map Model.limbs) bp :=
    EVecAtH.keep h.kept.point.1 hW1 (hhdr 0x2d8 (by decide) (by decide) (by decide) (by decide))
      (fun b hb => nB b (hown b (by simp [hb])))
  have hSl : SliceAt live (M.pt.take l.logMemory) (m.getMem (spOf R0 + 0x120#64)) l.logMemory M1 := by
    have := slice_evec hA1 hpt1 (fun b hb => hown b (by simp [hb])) (n := l.logMemory) (by have := h.pt_mem; omega)
    rwa [show spOf R0 + 0x2d8#64 + 8#64 = spOf R0 + BitVec.ofNat 64 0x2e0 by rw [BitVec.add_assoc]; rfl,
      hW1 _ (hnw 0x2e0 (by decide) (by decide)), ← h.point_ptr] at this
  have elm : (BitVec.ofNat 64 l.logMemory).toNat = l.logMemory := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4458] with [hL, hnT] using [hT (M.pt.take l.logMemory) M.mem bm live [] τ]
  all_goals subst hP
  all_goals simp only [e1f0, e1f8, ec0, e90, e98, e38, e520, e528, e530, e538, e3c0, e2f0, e567, e120, e130,
    BitVec.add_assoc, BitVec.reduceAdd] at *
  all_goals (try rw [← hM1])
  all_goals (try simp only [TryMap.lowLen, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x13,
    BitVec.add_assoc, BitVec.reduceAdd, r528, r530, r538])
  · rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.stk; omega
  · exact V.static F1.frame
  · rw [elm]; exact hSl.1
  · rw [elm]; exact hSl.2.1
  · exact hSl.2.2
  · rw [← V.sp_eq, V.frame_toNat (by decide)]; omega
  · rw [V.frame_toNat (by decide)]; omega
  · rw [V.frame_toNat (by decide)]; omega
  · rw [V.frame_toNat (by decide), V.frame_toNat (by decide)]; omega
  · simpa only [EVecAtH, PVecAtH, VecAtH, BitVec.add_assoc] using hMem1.1
  · exact fun b hb => hown b (by simp [hb])
  · exact ⟨g, hA1, by simp, hτg⟩
  · intro fr st r' m' ⟨h2, hS⟩ hacc
    refine V.hstop fr st r' m' ⟨h2, .inl ?_⟩ hacc
    rcases hS with hr | hF
    · refine stop_room hr hτ ?_
      have h6 := spentTo_le l bc (k := 6) (by decide)
      rw [spentTo_six] at h6
      simp only [TryMap.tryMapP, TryMap.lowLen, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x13,
        BitVec.add_assoc, BitVec.reduceAdd, r530, elm, allocP, GenF.Layouts.E.byteSize] at h6 ⊢
      split <;> split at h6 <;> omega
    · simp only [TryMap.TryMapFail, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x11, Tactic.rf_get_x12,
        hml] at hF
      exact (hF ⟨by decide, by decide⟩).elim
  · rw [← hM1] at hret1_14 hret1_16
    simp only [MachineState.code_setMem] at hret1_17
    obtain ⟨g', lv', hA', hPR, hpost⟩ := hret1_16
    obtain ⟨-, -, b0, b1, hlv, -, hc0, hc1⟩ := hpost
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
      show (0#64 : Word).toNat = 0 from rfl, show (1#64 : Word).toNat = 1 from rfl] at hc0 hc1
    have hD : TryMap.tryMapP (updReg (Tactic.rf (regs Reg.x0) L.s64.hi (top + 18446744073709550128#64) (regs Reg.x3)
        (regs Reg.x4) (regs Reg.x5) (regs Reg.x6) (regs Reg.x7) (m.getMem (spOf R0 + 304#64)) (regs Reg.x8)
        (spOf R0 + 960#64) (0#64) (1#64) (spOf R0 + 1312#64) (regs Reg.x14) (regs Reg.x15) (regs Reg.x16)
        (regs Reg.x17) (m.getMem (spOf R0 + 288#64)) (regs Reg.x19) (regs Reg.x20) (regs Reg.x21) (regs Reg.x22)
        (regs Reg.x23) (regs Reg.x24) (regs Reg.x25) (regs Reg.x26) (regs Reg.x27) (regs Reg.x28) (regs Reg.x29)
        (regs Reg.x30) (regs Reg.x31)) Reg.x1 (L.base + 8916#64)) M1 =
        2 * allocP (GenF.Layouts.E.byteSize * l.logMemory) := by
      simp only [TryMap.tryMapP, TryMap.lowLen, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x13,
        BitVec.add_assoc, BitVec.reduceAdd, r530, elm, allocP, GenF.Layouts.E.byteSize]
      split <;> split <;> omega
    rw [hD] at hPR
    have hW : ∀ x, HeapW env live [] TryMap.TryMapOut (updReg (Tactic.rf (regs Reg.x0) L.s64.hi
        (top + 18446744073709550128#64) (regs Reg.x3) (regs Reg.x4) (regs Reg.x5) (regs Reg.x6) (regs Reg.x7)
        (m.getMem (spOf R0 + 304#64)) (regs Reg.x8) (spOf R0 + 960#64) (0#64) (1#64) (spOf R0 + 1312#64)
        (regs Reg.x14) (regs Reg.x15) (regs Reg.x16) (regs Reg.x17) (m.getMem (spOf R0 + 288#64)) (regs Reg.x19)
        (regs Reg.x20) (regs Reg.x21) (regs Reg.x22) (regs Reg.x23) (regs Reg.x24) (regs Reg.x25) (regs Reg.x26)
        (regs Reg.x27) (regs Reg.x28) (regs Reg.x29) (regs Reg.x30) (regs Reg.x31)) Reg.x1 (L.base + 8916#64)) M1 x →
        StepW env live (spOf R0) x ∨ ((spOf R0).toNat + 0x3c0 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x420) := by
      intro x hx
      rcases heapW_split hx with h1 | ⟨h1, h2⟩
      · left
        simpa only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2, ← V.sp_eq] using h1
      · right
        simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10] at h1 h2
        rw [V.frame_toNat (by decide)] at h1 h2
        omega
    have hf := FrameW.mono (W' := fun x => StepW env live (spOf R0) x ∨
      ((spOf R0).toNat + 0x3c0 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x420)) hret1_14 hW
    have H1 : HeapAt env live0 τ0 live M1 (finOwn bL wb bp bm R0 regs m) (spentTo l bc 5) :=
      ⟨h.heap.perm, ⟨τ, g, hA1, by simp, hτg⟩, ⟨τ, ⟨g, hA1, by simp, hτg⟩, hτ⟩⟩
    have hH := HeapAt.call H1 ⟨g, hA1, by simp, hτg⟩ hτ hA' hPR hlv
    rw [← spentTo_six] at hH
    have G1 : Gf env l t bs live0 R0 m0 τ0 bc bL wb bp bm M tf live regs m (ms25 R0 regs m) M1 := by
      rw [hM1]
      exact V.gf_hi (V.gf_hi (V.gf_hi (V.gf_hi (V.gf_init h) (c := 0x520) (by decide) (by decide) _)
        (c := 0x528) (by decide) (by decide) _) (c := 0x530) (by decide) (by decide) _) (c := 0x538) (by decide)
        (by decide) _
    have G2 := Vx.gf_keep G1 hf fun x hx => by
      rcases hx with h1 | ⟨h1, h2⟩
      · refine ⟨?_, fun e he ⟨k1, k2⟩ => notStep_block hA1 (hown e he) k1 k2 h1⟩
        by_contra hc
        exact notStep_frame (by omega) (Nat.le_refl _) (by omega) h1
      · refine ⟨.inr (by omega), fun e he ⟨k1, k2⟩ => ?_⟩
        obtain ⟨-, c2, -⟩ := allocAt_block hA1 (hown e he)
        omega
    have F2 : Fr env live0 R0 m0 (Tactic.rf (r1 Reg.x0) (r1 Reg.x1) (top + 18446744073709550128#64) (r1 Reg.x3)
        (r1 Reg.x4) (r1 Reg.x5) (r1 Reg.x6) (r1 Reg.x7) (m.getMem (spOf R0 + 304#64)) (regs Reg.x8) (r1 Reg.x10)
        (r1 Reg.x11) (r1 Reg.x12) (r1 Reg.x13) (r1 Reg.x14) (r1 Reg.x15) (r1 Reg.x16) (r1 Reg.x17)
        (m.getMem (spOf R0 + 288#64)) (regs Reg.x19) (regs Reg.x20) (regs Reg.x21) (regs Reg.x22) (regs Reg.x23)
        (regs Reg.x24) (regs Reg.x25) (regs Reg.x26) (regs Reg.x27) (r1 Reg.x28) (r1 Reg.x29) (r1 Reg.x30)
        (r1 Reg.x31)) m1 :=
      V.fr_keep F1 hf (fun x hx => by
        rcases hx with h1 | ⟨h1, h2⟩
        · exact .inl h1
        · exact .inr (.inl ⟨by omega, by omega⟩)) hl0 (Nat.le_refl _) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
    have T2 := V.tr_keep (V.tr_keep h.transcript h.fr.proof hA hW1 (fun x hx => by
      have := nW x hx; exact .inr ⟨by omega, by omega⟩) hl0 (Nat.le_refl _)) F1.proof hA1 hf (fun x hx => by
        rcases hx with h1 | ⟨h1, h2⟩
        · exact .inl h1
        · exact .inr ⟨by omega, by omega⟩) hl0 (Nat.le_refl _)
    exact hk lv' _ _ b0 b1 ⟨G2, F2, (Tactic.rf_get_x8 ..).trans h.hd.lm, Tactic.rf_get_x9 ..,
      (Tactic.rf_get_x18 ..).trans h.point_ptr, ⟨Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x23 ..,
        Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩, hc0, hc1, hH, T2, by omega⟩
      (hret1_17.trans hcd)

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.b25a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.b25a
