/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ClTailQ

  **Part B25 of `verify_bus_balance`, its seventh run** (wave B2), labels 2274 to 2292: from `Tm4`, the second
  `push` without growth (length three, capacity four, so the edge to 2477 is dead), the bytecode claim's six words
  from the slot at `sp + 0x3c0` into the claims' buffer at index three, the length four; to `Tm5` at 2293.

  ## Main definitions

  * `Tm5`: the state at label 2293, the four claims pushed

  ## Main results

  * `Vx.tm5_mk`: `Tm5` from `Tm4` across the stores
  * `b25g`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ClTailC

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`Tm5`, label 2293**: the four claims `M.claims l` in the `Vec` at `sp + 0x308` (owning `bf`, `b0` to `b3`),
under the ghost of `Fin`; the point's pointer in `x8`, `log_bytecode` in `x24`. -/
structure Tm5 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm : List Hole) (M : Mid) (tf : Model.TState) (liveV : List Hole)
    (regsV : Reg → Word) (mV : MachineState) (b0 b1 : List Hole) (bf : Hole) (b2 b3 : List Hole) : Prop where
  gf : Gf env l t bs live0 R0 m0 τ0 bc bL wb bp bm M tf liveV regsV mV (ms33 R0 regsV mV) m
  fr : Fr env live0 R0 m0 regs m
  x8 : regs .x8 = mV.getMem (spOf R0 + 0x2e0#64)
  x24 : regs .x24 = BitVec.ofNat 64 l.logBytecode
  rk : regs .x21 = regsV .x21 ∧ regs .x22 = regsV .x22 ∧ regs .x23 = regsV .x23 ∧ regs .x25 = regsV .x25 ∧
    regs .x26 = regsV .x26 ∧ regs .x27 = regsV .x27
  cap : m.getMem (spOf R0 + 0x308#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 4#64
  claims : ColumnClaimsAtH m (spOf R0 + 0x308#64) (M.claims l) (bf :: (b0 ++ b1 ++ b2 ++ b3))
  heap : HeapAt env live0 τ0 live m (finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ [bf] ++ b2 ++ b3)
    (spentTo l bc 10)
  transcript : TranscriptAtH env m (R0 .x12) tf bs
  mem_len : 1 < M.mem.length

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **`Tm5` from `Tm4` across the second push's stores**: the slot's six words at index three of the buffer `D`,
the length four at `sp + 0x318`, nothing else written. -/
theorem tm5_mk {bL wb bp bm : List Hole} {M : Mid} {tf : Model.TState} {liveV : List Hole} {regsV : Reg → Word}
    {mV : MachineState} {b0 b1 : List Hole} {bf : Hole} {b2 b3 : List Hole} {m' : MachineState} {R1 : Reg → Word}
    (h : Tm4 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm M tf liveV regsV mV b0 b1 bf b2 b3)
    (hf : FrameW (fun x => ((m.getMem (spOf R0 + 784#64)).toNat + 144 ≤ x.toNat ∧
      x.toNat < (m.getMem (spOf R0 + 784#64)).toNat + 192) ∨ x = spOf R0 + 792#64) m m')
    (v0 : m'.getMem (m.getMem (spOf R0 + 784#64) + 144#64) = m.getMem (spOf R0 + 960#64))
    (v1 : m'.getMem (m.getMem (spOf R0 + 784#64) + 152#64) = m.getMem (spOf R0 + 968#64))
    (v2 : m'.getMem (m.getMem (spOf R0 + 784#64) + 160#64) = m.getMem (spOf R0 + 976#64))
    (v3 : m'.getMem (m.getMem (spOf R0 + 784#64) + 168#64) = m.getMem (spOf R0 + 984#64))
    (v4 : m'.getMem (m.getMem (spOf R0 + 784#64) + 176#64) = m.getMem (spOf R0 + 992#64))
    (v5 : m'.getMem (m.getMem (spOf R0 + 784#64) + 184#64) = m.getMem (spOf R0 + 1000#64))
    (vl : m'.getMem (spOf R0 + 792#64) = 4#64) (r2 : R1 .x2 = spOf R0) (r8 : R1 .x8 = regs .x8)
    (r24 : R1 .x24 = regs .x24)
    (rk : R1 .x21 = regs .x21 ∧ R1 .x22 = regs .x22 ∧ R1 .x23 = regs .x23 ∧ R1 .x25 = regs .x25 ∧
      R1 .x26 = regs .x26 ∧ R1 .x27 = regs .x27) :
    Tm5 env l t bs live0 R0 m0 τ0 live R1 m' bc bL wb bp bm M tf liveV regsV mV b0 b1 bf b2 b3 := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := V.win.top_le
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have e0 : spOf R0 + 0x308#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = spOf R0 + 776#64 := by
    rw [BitVec.add_assoc]; rfl
  have e8 : spOf R0 + 0x308#64 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = spOf R0 + 784#64 := by
    rw [BitVec.add_assoc]; rfl
  have e16 : spOf R0 + 0x308#64 + BitVec.ofNat 64 GenF.Layouts.Vec.len = spOf R0 + 792#64 := by
    rw [BitVec.add_assoc]; rfl
  have hc4 : m.getMem (spOf R0 + 0x308#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 4 := h.cap
  obtain ⟨hbfe, -⟩ := claims_bf h.claims hc4 (by decide) (by decide)
  rw [e8] at hbfe
  set own := finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ [bf] ++ b2 ++ b3 with hown
  have hperm : live.Perm (own ++ live0) := h.heap.perm
  have eo : own = (finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0)) ++ bf :: (b2 ++ b3) := by simp [hown]
  have hnd := hperm.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hne : ∀ e ∈ finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ (b2 ++ b3), e ≠ bf := by
    rw [eo] at hnd
    have h2 := List.nodup_middle.1 (hnd.sublist (List.sublist_append_left _ _))
    intro e he hb
    subst hb
    exact (List.nodup_cons.1 h2).1 he
  have hml : ∀ e ∈ finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ (b2 ++ b3), e ∈ live := fun e he =>
    hperm.symm.subset (List.mem_append_left _
      (eo ▸ (List.Sublist.append_left (List.sublist_cons_self bf (b2 ++ b3)) _).subset he))
  have hbf : bf ∈ own := by rw [eo]; simp
  have hbfl : bf ∈ live := hperm.symm.subset (List.mem_append_left _ hbf)
  have hDb : env.alloc.bottom ≤ (m.getMem (spOf R0 + 784#64)).toNat ∧
      (m.getMem (spOf R0 + 784#64)).toNat + 192 ≤ env.alloc.top ∧ (m.getMem (spOf R0 + 784#64)).toNat % 8 = 0 := by
    obtain ⟨c1, c2, c3⟩ := allocAt_block hA hbfl
    rw [hbfe] at c1 c2 c3
    simp only at c1 c2 c3
    have := le_alignSize (48 * 4)
    omega
  have hspA : env.alloc.top ≤ (spOf R0).toNat := by omega
  have hal := le_alignSize (48 * 4)
  have t792 : (spOf R0 + 792#64).toNat = (spOf R0).toNat + 0x318 := V.frame_toNat (c := 0x318) (by decide)
  have hinD : ∀ x : Word, (m.getMem (spOf R0 + 784#64)).toNat + 144 ≤ x.toNat →
      x.toNat < (m.getMem (spOf R0 + 784#64)).toNat + 192 → bf.addr ≤ x.toNat ∧ x.toNat < bf.addr + bf.size :=
    fun x h1 h2 => by rw [hbfe]; simp only; omega
  have hW1 : ∀ x, (((m.getMem (spOf R0 + 784#64)).toNat + 144 ≤ x.toNat ∧
      x.toNat < (m.getMem (spOf R0 + 784#64)).toNat + 192) ∨ x = spOf R0 + 792#64) →
      ¬ StepW env live (spOf R0) x := by
    rintro x (⟨h1, h2⟩ | rfl)
    · exact notStep_block hA hbfl (hinD x h1 h2).1 (hinD x h1 h2).2
    · exact notStep_frame (by omega) (Nat.le_refl _) (by omega)
  have hW2 : ∀ x, (((m.getMem (spOf R0 + 784#64)).toNat + 144 ≤ x.toNat ∧
      x.toNat < (m.getMem (spOf R0 + 784#64)).toNat + 192) ∨ x = spOf R0 + 792#64) →
      StepW env live0 (spOf R0) x ∨ ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568) := by
    rintro x (⟨h1, h2⟩ | rfl)
    · exact .inl (own_step hA hperm hbf (hinD x h1 h2).1 (hinD x h1 h2).2)
    · exact .inr (by omega)
  have hkB : ∀ e ∈ finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ (b2 ++ b3), ∀ y : Word, e.addr ≤ y.toNat →
      y.toNat < e.addr + e.size → m'.getMem y = m.getMem y := fun e he y h1 h2 => hf y (by
    rintro (⟨k1, k2⟩ | rfl)
    · exact blk_apart hA (hml e he) hbfl (hne e he) h1 h2 (hinD y k1 k2)
    · obtain ⟨-, d2, -⟩ := allocAt_block hA (hml e he); omega)
  have hkF : ∀ y : Word, (spOf R0).toNat ≤ y.toNat → y ≠ spOf R0 + 792#64 → m'.getMem y = m.getMem y :=
    fun y h1 h2 => hf y (by rintro (⟨k1, k2⟩ | k) <;> [omega; exact h2 k])
  have mF : ∀ e ∈ finOwn bL wb bp bm R0 regsV mV,
      e ∈ finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ (b2 ++ b3) :=
    fun e he => List.mem_append_left _ (List.mem_append_left _ he)
  have m3 : ∀ e ∈ b3, e ∈ finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ (b2 ++ b3) := fun e he =>
    List.mem_append_right _ (List.mem_append_right _ he)
  have m012 : ∀ e ∈ b0 ++ b1 ++ b2, e ∈ finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ (b2 ++ b3) :=
    fun e he => by
      simp only [List.mem_append] at he ⊢
      rcases he with (he | he) | he
      · exact .inl (.inr (.inr he))
      · exact .inl (.inr (.inl he))
      · exact .inr (.inl he)
  have G1 := Vx.gf_keep h.gf hf fun x hx => by
    refine ⟨?_, fun e he ⟨k1, k2⟩ => ?_⟩
    · rcases hx with ⟨h1, h2⟩ | rfl
      · exact .inl (by omega)
      · exact .inr (by omega)
    · rcases hx with ⟨h1, h2⟩ | rfl
      · exact blk_apart hA (hml e (mF e he)) hbfl (hne e (mF e he)) k1 k2 (hinD x h1 h2)
      · obtain ⟨-, d2, -⟩ := allocAt_block hA (hml e (mF e he)); omega
  have F1 := V.fr_keep h.fr hf (fun x hx => (hW2 x hx).elim .inl fun h => .inr (.inl h)) (fun _ h => h)
    (Nat.le_refl _) r2
  have T1 := V.tr_keep' h.transcript h.fr.proof hA hf hW2
    (fun b hb => hperm.symm.subset (List.mem_append_right _ hb)) (Nat.le_refl _)
  have t776 : (spOf R0 + 776#64).toNat = (spOf R0).toNat + 0x308 := V.frame_toNat (c := 0x308) (by decide)
  have t784 : (spOf R0 + 784#64).toNat = (spOf R0).toNat + 0x310 := V.frame_toNat (c := 0x310) (by decide)
  have k776 : m'.getMem (spOf R0 + 776#64) = m.getMem (spOf R0 + 776#64) := hkF _ (by omega) (fun e => by
    have := congrArg BitVec.toNat e; omega)
  have k784 : m'.getMem (spOf R0 + 784#64) = m.getMem (spOf R0 + 784#64) := hkF _ (by omega) (fun e => by
    have := congrArg BitVec.toNat e; omega)
  have hcl := claims_push (c := ⟨3, M.pt.take l.logBytecode, M.bf⟩) (eb := b3) h.claims hc4 (by decide)
    (by simp) (by rw [e0]; exact k776) (by rw [e8]; exact k784) (by rw [e16]; exact vl) (fun y k1 k2 => hf y (by
      rw [e8] at k1 k2
      simp only [List.length_cons, List.length_nil] at k2
      rintro (⟨k3, -⟩ | rfl) <;> omega))
    (fun y ⟨e, he, k1, k2⟩ => hkB e (m012 e he) y k1 k2) ?_
  · refine ⟨G1, F1, r8.trans h.x8, r24.trans h.x24,
      ⟨rk.1.trans h.rk.1, rk.2.1.trans h.rk.2.1, rk.2.2.1.trans h.rk.2.2.1, rk.2.2.2.1.trans h.rk.2.2.2.1,
        rk.2.2.2.2.1.trans h.rk.2.2.2.2.1, rk.2.2.2.2.2.trans h.rk.2.2.2.2.2⟩,
      by rw [e0, k776, ← e0]; exact h.cap, ?_,
      h.heap.frameW hf hW1, T1, h.mem_len⟩
    simpa only [Mid.claims, List.map_cons, List.map_nil, List.cons_append, List.singleton_append,
      List.append_assoc, List.nil_append] using hcl
  · rw [e8]
    refine ColumnClaimAtH.move h.c3 (by rw [V.frame_toNat (c := 0x3c0) (by decide)]; omega)
      (by simp only [List.length_cons, List.length_nil]; rw [toNat_add_ofNat (by omega)]; omega) (fun j hj => ?_)
      fun e he y k1 k2 => hkB e (m3 e he) y k1 k2
    simp only [addK_addK, List.length_cons, List.length_nil]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact v0
    · exact v1
    · exact v2
    · exact v3
    · exact v4
    · exact v5

end Vx

set_option maxRecDepth 4000 in
set_option maxHeartbeats 380000 in -- one executor run over the second push's stores
set_option rv_sym.heap true in
/-- **Labels 2274 to 2292**: the second push, without growth; the bytecode claim's words into the claims' buffer at
index three, the length four; to `Tm5` at 2293. -/
theorem b25g (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm : List Hole} {M : Mid} {tf : Model.TState} {liveV : List Hole} {regsV : Reg → Word}
    {mV : MachineState} {b0 b1 : List Hole} {bf : Hole} {b2 b3 : List Hole}
    (h : Tm4 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm M tf liveV regsV mV b0 b1 bf b2 b3)
    (hk : ∀ regs' m',
      Tm5 env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm M tf liveV regsV mV b0 b1 bf b2 b3 →
      Run p i Q ret top rest m0 4586 regs' m') :
    Run p i Q ret top rest m0 4548 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have hs := V.sp_toNat
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := hw.top_le
  have hh1 := hw.heap_ge
  have hh2 := hw.heapEnd_le
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have e8 : spOf R0 + 0x308#64 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = spOf R0 + 784#64 := by
    rw [BitVec.add_assoc]; rfl
  obtain ⟨hbfe, -⟩ := claims_bf h.claims h.cap (by decide) (by decide)
  rw [e8] at hbfe
  have hbfl : bf ∈ live := h.heap.perm.symm.subset (by simp)
  have hDb : env.alloc.bottom ≤ (m.getMem (spOf R0 + 784#64)).toNat ∧
      (m.getMem (spOf R0 + 784#64)).toNat + 192 ≤ env.alloc.top ∧ (m.getMem (spOf R0 + 784#64)).toNat % 8 = 0 := by
    obtain ⟨c1, c2, c3⟩ := allocAt_block hA hbfl
    rw [hbfe] at c1 c2 c3
    simp only at c1 c2 c3
    have := le_alignSize (48 * 4)
    omega
  have tD : ∀ c : Nat, c < 192 → (m.getMem (spOf R0 + 784#64) + BitVec.ofNat 64 c).toNat =
      (m.getMem (spOf R0 + 784#64)).toNat + c := fun c hc => toNat_add_ofNat (by omega)
  have hnD : ∀ c c' : Nat, c < 192 → c' < 192 → c ≠ c' →
      m.getMem (spOf R0 + 784#64) + BitVec.ofNat 64 c ≠ m.getMem (spOf R0 + 784#64) + BitVec.ofNat 64 c' :=
    fun c c' hc hc' hn e => hn (by have := congrArg BitVec.toNat e; rw [tD c hc, tD c' hc'] at this; omega)
  have hnSD : ∀ c c' : Nat, c < 0x5d0 → c' < 192 →
      spOf R0 + BitVec.ofNat 64 c ≠ m.getMem (spOf R0 + 784#64) + BitVec.ofNat 64 c' := fun c c' hc hc' e => by
    have := congrArg BitVec.toNat e; rw [V.frame_toNat hc, tD c' hc'] at this; omega
  have hnDS : ∀ c c' : Nat, c < 192 → c' < 0x5d0 →
      m.getMem (spOf R0 + 784#64) + BitVec.ofNat 64 c ≠ spOf R0 + BitVec.ofNat 64 c' :=
    fun c c' hc hc' e => hnSD c' c hc' hc e.symm
  have hin : ∀ c : Nat, 144 ≤ c → c < 192 → (m.getMem (spOf R0 + 784#64)).toNat + 144 ≤
      (m.getMem (spOf R0 + 784#64) + BitVec.ofNat 64 c).toNat ∧
      (m.getMem (spOf R0 + 784#64) + BitVec.ofNat 64 c).toNat < (m.getMem (spOf R0 + 784#64)).toNat + 192 :=
    fun c h1 h2 => by rw [tD c (by omega)]; omega
  have hnd : 0x5d0 + 0 ≤ need := V.need
  have gS : ∀ c : Nat, c + 8 ≤ 0x5d0 → c % 8 = 0 → (spOf R0 + BitVec.ofNat 64 c).toNat % 8 = 0 := fun c h1 h2 =>
    (hdr_win V hnd hw h1 h2).2
  have e310 : top + 18446744073709550912#64 = spOf R0 + 784#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e318 : top + 18446744073709550920#64 = spOf R0 + 792#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 960#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c8 : top + 18446744073709551096#64 = spOf R0 + 968#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3d0 : top + 18446744073709551104#64 = spOf R0 + 976#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3d8 : top + 18446744073709551112#64 = spOf R0 + 984#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3e0 : top + 18446744073709551120#64 = spOf R0 + 992#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3e8 : top + 18446744073709551128#64 = spOf R0 + 1000#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = 2#64 ∧ regs .x19 = 4#64 ∧ regs .x20 = 3#64 ∧
      regs .x18 = m.getMem (top + 18446744073709550912#64) :=
    ⟨h.fr.sp.trans V.sp_eq, h.x9, h.x19, h.x20, h.x18.trans (congrArg m.getMem e310.symm)⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4586] with [hL]
  rv_symTH hp stop [4586] with [hL]
  all_goals subst hP
  all_goals simp only [e310, e318, e3c0, e3c8, e3d0, e3d8, e3e0, e3e8] at *
  all_goals try exact gS _ (by decide) (by decide)
  refine hk _ _ (V.tm5_mk h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
    (Tactic.rf_get_x8 ..) (Tactic.rf_get_x24 ..) ⟨Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x23 ..,
      Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩)
    (by simp only [MachineState.code_setMem]; exact hcd)
  · repeat' refine FrameW.setMem ?_ ?_
    · exact FrameW.refl _ _
    all_goals first
      | exact .inr rfl
      | exact .inl (hin _ (by decide) (by decide))
  all_goals simp (disch := first
      | exact hnD _ _ (by decide) (by decide) (by decide)
      | exact hnSD _ _ (by decide) (by decide)
      | exact hnDS _ _ (by decide) (by decide)) only
    [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.b25g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.b25g
