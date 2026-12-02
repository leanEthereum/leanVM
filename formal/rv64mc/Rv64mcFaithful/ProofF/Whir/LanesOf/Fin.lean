/-
  Rv64mcFaithful.ProofF.Whir.LanesOf.Fin

  `lanes_of`' exit (label 79, program counter 158): the header's three words stored into the slot, the epilogue, the
  return, which gives the contract's postcondition (`fin_post`: the slot lies above the heap and the allocator's
  static, so the allocator and the lanes are kept by its stores).

  ## Main results

  * `fin_post`, `fin`
-/

import Rv64mcFaithful.ProofF.Whir.LanesOf.Defs

namespace Rv64mc.ProofF.Whir.LanesOf

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.GenF.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0 (Link tmpl)

/-- **The header stored into the slot gives the postcondition**: the allocator in memory with the buffer's blocks in
use besides the entry's, new and ending below `τ` plus the peak, and the `Vec<E>` of the lanes at the slot. -/
theorem fin_post {env : EnvH} {row : List Word} {live : List Hole} {τ : Nat} {top : Word} {regs r' : Reg → Word}
    {m M : MachineState} {cap : Nat} {bufs : List Hole} {h' : LHeap} {ptr : Word}
    (hslot : top.toNat ≤ (regs .x10).toNat) (hs24 : (regs .x10).toNat + 24 ≤ 0xc0000000)
    (htop : env.stackLimit.toNat + 80 ≤ top.toNat) (hw : WindowsH env top m)
    (hle : (lanes row regs).length ≤ cap) (hpc : ptr.toNat + 16 * cap < 2 ^ 64) (hb : BufH ptr (16 * cap) bufs)
    (he : ∀ k (h : k < (lanes row regs).length), EAtH M (ptr + BitVec.ofNat 64 (16 * k)) (lanes row regs)[k])
    (hA : AllocAt env.alloc M h' (bufs ++ live)) (hbs : ∀ b ∈ bufs, b ∉ live ∧ b.stop ≤ τ + lanesP row regs m) :
    HeapPost env.alloc live [] τ (lanesP row regs m) (LanesPost row live [] τ regs m r'
      (((M.setMem (regs .x10) (BitVec.ofNat 64 cap)).setMem (regs .x10 + 8#64) ptr).setMem (regs .x10 + 16#64)
        (BitVec.ofNat 64 (lanes row regs).length)))
      (((M.setMem (regs .x10) (BitVec.ofNat 64 cap)).setMem (regs .x10 + 8#64) ptr).setMem (regs .x10 + 16#64)
        (BitVec.ofNat 64 (lanes row regs).length)) := by
  have hst := env.stat_le_stack
  have hsl := hw.stackLimit_ge
  have hhe := hw.heapEnd_le
  have hag := hw.alloc_ge
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hF : FrameW (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24) M
      (((M.setMem (regs .x10) (BitVec.ofNat 64 cap)).setMem (regs .x10 + 8#64) ptr).setMem (regs .x10 + 16#64)
        (BitVec.ofNat 64 (lanes row regs).length)) :=
    (((FrameW.refl _ _).setMem ⟨le_refl _, by omega⟩).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩
  have hA3 := allocAt_keep hA hF fun a ha => ⟨by omega, by omega⟩
  refine ⟨h', bufs ++ live, hA3, ⟨fun b hb _ => List.mem_append_right _ hb, fun b hb hbl => ?_⟩, bufs, ?_,
    List.Perm.refl _, fun b hb => (hbs b hb).1⟩
  · rcases List.mem_append.1 hb with hb | hb
    · exact (hbs b hb).2
    · exact absurd hb hbl
  -- the buffer lies in the heap where it holds a lane
  have hin : ∀ k, k < (lanes row regs).length → env.alloc.bottom ≤ ptr.toNat + 16 * k ∧
      ptr.toNat + 16 * k + 16 ≤ env.alloc.top := by
    intro k hk
    rcases hb with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs'⟩
    · omega
    · have hk' := hA.1.2.2.1.block b (by simp)
      have hbot := hA.1.1
      have htp := hA.1.2.1
      have hal : 16 * cap ≤ alignSize (16 * cap) := by
        unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
      simp only [Hole.stop] at hk'
      omega
  have hk3 : ∀ a : Word, env.alloc.bottom ≤ a.toNat → a.toNat < env.alloc.top →
      MachineState.getMem (((M.setMem (regs .x10) (BitVec.ofNat 64 cap)).setMem (regs .x10 + 8#64) ptr).setMem
        (regs .x10 + 16#64) (BitVec.ofNat 64 (lanes row regs).length)) a = M.getMem a :=
    fun a h1 h2 => hF a fun h => by omega
  refine ⟨cap, ptr, bufs, List.replicate (lanes row regs).length [], ?_, ?_, ?_, hle, by omega, hpc, hb,
    by simp [lanes],
    fun k hk _ => ⟨?_, by simp⟩, by simp⟩
  · simp only [Rv64mc.Layouts.Vec.cap, BitVec.add_zero]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · have e8' : (regs .x10 + BitVec.ofNat 64 8).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    simp only [Rv64mc.Layouts.Vec.ptr]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · simp only [Rv64mc.Layouts.Vec.len]
    rw [MachineState.getMem_setMem_eq]; rfl
  · have hk' := hin k hk
    have ep : (ptr + BitVec.ofNat 64 (16 * k)).toNat = ptr.toNat + 16 * k := toNat_add_ofNat (by omega)
    obtain ⟨he0, he1⟩ := he k hk
    simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at he0 he1 ⊢
    have f0 : (ptr + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 0).toNat = ptr.toNat + 16 * k := by
      rw [toNat_add_ofNat (by rw [ep]; omega), ep]; rfl
    have f8 : (ptr + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8).toNat = ptr.toNat + 16 * k + 8 := by
      rw [toNat_add_ofNat (by rw [ep]; omega), ep]
    exact ⟨by rw [hk3 _ (by omega) (by omega)]; exact he0, by rw [hk3 _ (by omega) (by omega)]; exact he1⟩

set_option rv_sym.heap true in
/-- **The exit** (label 79): the header into the slot, the epilogue, the return. -/
theorem fin {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {row : List Word} {live : List Hole}
    {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (E : Ent env p i L row live τ Q ret top rest regs m) :
    ∀ R M, FinS env row live τ top ret regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 158, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hF
  have hp := E.hp
  have hL := E.hL
  have hw := E.win
  have hsp := E.sp
  have hpre := E.pre
  obtain ⟨-, ⟨hs8, hs1, hs2⟩, -⟩ := hpre
  rw [hsp] at hs1
  simp only [GenF.Layouts.Vec.byteSize] at hs2
  obtain ⟨h2, h8, ⟨c21, c22, c23, c24, c25, c26, c27⟩, ⟨hsv, hfr, hst, hcd⟩, cap, bufs, h', h9, h11, hle, hpc,
    hb, he, hA, hbs⟩ := hF
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h11 (And.intro c21 (And.intro c22 (And.intro c23
    (And.intro c24 (And.intro c25 (And.intro c26 c27)))))))))
  have hX : True → _ := fun _ => fin_post (r' := R) hs1 hs2 E.stk hw hle hpc hb he hA hbs
  clear he hA hbs
  rv_introT hR
  rv_symTH hp with [hL]
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hsv
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hO : ∀ o : Word, (regs .x10).toNat ≤ o.toNat → o.toNat < (regs .x10).toNat + 24 →
      HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m o := fun o h1 h2 => HeapW.out ⟨h1, h2⟩
  refine E.hk _ _ ⟨⟨⟨rfl, s2, s3, s4, s5, s6, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ((hfr.setMem (hO _ (le_refl _) (by omega))).setMem (hO _ (by omega) (by omega))).setMem
      (hO _ (by omega) (by omega)), ?_, hX trivial⟩, ?_⟩
  · have hstk := E.stk
    have hsl := hw.stackLimit_ge
    have hlay := env.layout
    have wf := hw.winFacts
    unfold WinFacts at wf
    exact EnvH.static_setMem (EnvH.static_setMem (EnvH.static_setMem hst (.inr (by omega))) (.inr (by omega)))
      (.inr (by omega))
  · simp only [MachineState.code_setMem, hcd]

end Rv64mc.ProofF.Whir.LanesOf
