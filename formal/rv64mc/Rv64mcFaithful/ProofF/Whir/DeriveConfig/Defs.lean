/-
  Rv64mcFaithful.ProofF.Whir.DeriveConfig.Defs

  What the parts of `derive_config`'s proof (`Rv64mc.GenF.Verifier.Whir.DeriveConfig`, 205 instructions, contract
  `DeriveConfigC`) share. The frame is `0xd0` bytes below the entry `sp` (`top`): thirteen saved registers at its
  top (`Sv`), the query slice's pointer at `sp`, `folds`' header at `sp + 8` and `log_inv_rates`' at `sp + 0x20`
  (`cap`, `ptr`, `len`), the allocator's result at `sp + 0x38`. A state at label `k` is at program counter `2 k`.

  * `Ent`: the entry's facts: the template and its callees, the static data, the contract's precondition (`own = []`),
    its stop and its continuation.
  * `W0`: the contract's write set at the entry; `Kp`: what every part keeps (the saves, the frame over `W0`, the
    static data, the code).
  * `HS`: the heap with the vectors' blocks `bufs` in use besides `live`, each new, ending at most `τ + B`.
  * `Rates`, `Folds`: the words of the two vectors, `r + 3 k` and `6, 4, 4, …`.
  * `FinS`: label 26, the epilogue's entry, with the contract's heap postcondition in hand.

  ## Main definitions

  * `Ent`, `Sv`, `W0`, `Kp`, `HS`, `Rates`, `Folds`, `FinS`, `qw`
-/

import Rv64mcFaithful.ProofF.Whir.DeriveConfig.Table
import Rv64mcFaithful.ProofF.Whir.Contracts
import Rv64mcFaithful.ProofF.Heap.Calls
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mc.TacticH.SymTH
import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm

namespace Rv64mc.ProofF.Whir.DeriveConfig

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Hyps (GrowOneSpecT)
open Rv64mc.GenF.Verifier.Whir.DeriveConfig (Link tmpl)
open Rv64mc.ProofF.Drop.VecVecForm (allocAt_above)

/-- **The entry's facts**: the template and its callees (`grow_one` at `needG` bytes of stack), the image's allocator,
the static data (`data` in `env.data`, the slices inside `[staticLo, staticHi)`), the contract's precondition, its
stopping hypothesis and its continuation. -/
structure Ent (env : EnvH) (p : Lprog (Op Reg) Reg) (i needG : Nat) (L : Link) (live : List Hole) (τ : Nat)
    (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState) :
    Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  hD : L.d_ALLOCATOR.addr = 0xa0002008#64
  hT : L.d_c960_dba1010e.addr = 0xa0001928#64
  hdata : ∀ q ∈ data, q ∈ env.data
  hlo : env.staticLo.toNat ≤ 0xa0000bb8
  hhi : 0xa0001928 ≤ env.staticHi.toNat
  haff : AffSpecT env p L.allocateFirstFit.idx
  hgrow : GrowOneSpecT env 8 8 p L.growOne.idx needG
  hhalt : HaltH env p L.halt.idx
  ra : regs .x1 = ret
  sp : regs .x2 = top
  stk : env.stackLimit.toNat + 208 + needG ≤ top.toNat
  st : env.Static m
  pre : ConfigPre live [] τ regs m
  heap : HeapPre env.alloc live [] τ m
  al : top.toNat % 16 = 0
  win : WindowsH env top m
  hstop : ∀ fr st r' m', HeapStop env.alloc τ (configP regs m) regs m r' m' →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩
  hk : ∀ r' m', HoldsTH.post env
    (fun regs m r' m' => HeapPost env.alloc live [] τ (configP regs m) (ConfigPost env live [] τ regs m r' m') m')
    (HeapW env live [] (SretOut GenF.Layouts.ResultWhirConfig.byteSize)) ret top regs m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The thirteen words the prologue saves. -/
def Sv (top ret : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 0xfffffffffffffff8#64) = ret ∧ M.getMem (top + 0xfffffffffffffff0#64) = regs .x8 ∧
    M.getMem (top + 0xffffffffffffffe8#64) = regs .x9 ∧ M.getMem (top + 0xffffffffffffffe0#64) = regs .x18 ∧
    M.getMem (top + 0xffffffffffffffd8#64) = regs .x19 ∧ M.getMem (top + 0xffffffffffffffd0#64) = regs .x20 ∧
    M.getMem (top + 0xffffffffffffffc8#64) = regs .x21 ∧ M.getMem (top + 0xffffffffffffffc0#64) = regs .x22 ∧
    M.getMem (top + 0xffffffffffffffb8#64) = regs .x23 ∧ M.getMem (top + 0xffffffffffffffb0#64) = regs .x24 ∧
    M.getMem (top + 0xffffffffffffffa8#64) = regs .x25 ∧ M.getMem (top + 0xffffffffffffffa0#64) = regs .x26 ∧
    M.getMem (top + 0xffffffffffffff98#64) = regs .x27

/-- The contract's write set at the entry. -/
abbrev W0 (env : EnvH) (live : List Hole) (regs : Reg → Word) (m : MachineState) : Word → Prop :=
  HeapW env live [] (SretOut GenF.Layouts.ResultWhirConfig.byteSize) regs m

/-- **What every part keeps**: the saves, the frame over `W0`, the static data, the code. -/
def Kp (env : EnvH) (live : List Hole) (top ret : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Sv top ret regs M ∧ FrameW (W0 env live regs m) m M ∧ env.Static M ∧ M.code = m.code

/-- **The heap**: the allocator in memory with the blocks `bufs` in use besides `live`, each new and ending at most
`τ + B`, the allocator's top at most `τ + B`. -/
def HS (env : EnvH) (live : List Hole) (τ B : Nat) (M : MachineState) (bufs : List Hole) : Prop :=
  ∃ g lv, AllocAt env.alloc M g lv ∧ lv.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live ∧ b.stop ≤ τ + B) ∧
    g.list.hi ≤ τ + B

/-- `log_inv_rates`' first `n` words at `p`: `r + 3 k`. -/
def Rates (M : MachineState) (p : Word) (r n : Nat) : Prop :=
  ∀ k < n, M.getMem (p + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (r + 3 * k)

/-- `folds`' first `n` words at `p`: `6`, then fours. -/
def Folds (M : MachineState) (p : Word) (n : Nat) : Prop :=
  ∀ k < n, M.getMem (p + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (if k = 0 then 6 else 4)

/-- The table's word `j`. -/
noncomputable abbrev qw (j : Nat) : Word := tableW.getD j 0

/-- **The epilogue's entry** (label 26, program counter 52): the frame's `sp`, what every part keeps, and the
contract's heap postcondition of the memory. -/
def FinS (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffff30#64 ∧ Kp env live top ret regs m M ∧
    HeapPost env.alloc live [] τ (configP regs m) (ConfigPost env live [] τ regs m R M) M

/-! ## Stores in the frame -/

section Store

variable {env : EnvH} {live : List Hole} {top ret : Word} {regs : Reg → Word} {m M : MachineState} {a v : Word}

/-- **A store in the write set, at or above `stackLimit` and off the saves, keeps what every part keeps.** -/
theorem Kp.store (hK : Kp env live top ret regs m M) (hW : W0 env live regs m a) (htop : 104 ≤ top.toNat)
    (hsl : env.stackLimit.toNat ≤ a.toNat) (hsv : a.toNat + 104 < top.toNat ∨ top.toNat ≤ a.toNat) :
    Kp env live top ret regs m (M.setMem a v) := by
  obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩, hfr, hst, hcd⟩ := hK
  have hlay := env.layout
  refine ⟨?_, hfr.setMem hW, EnvH.static_setMem hst (.inr (by omega)), by rw [MachineState.code_setMem, hcd]⟩
  have ne : ∀ {c : Word} (k : Nat), c.toNat + k = 2 ^ 64 → 1 ≤ k → k ≤ 104 → top + c ≠ a := fun k hc h1 h2 =>
    Tactic.ne_of_toNat (by rw [toNat_neg hc (by omega)]; omega)
  exact ⟨by rw [MachineState.getMem_setMem_ne (ne 8 rfl (by omega) (by omega))]; exact s1,
    by rw [MachineState.getMem_setMem_ne (ne 16 rfl (by omega) (by omega))]; exact s2,
    by rw [MachineState.getMem_setMem_ne (ne 24 rfl (by omega) (by omega))]; exact s3,
    by rw [MachineState.getMem_setMem_ne (ne 32 rfl (by omega) (by omega))]; exact s4,
    by rw [MachineState.getMem_setMem_ne (ne 40 rfl (by omega) (by omega))]; exact s5,
    by rw [MachineState.getMem_setMem_ne (ne 48 rfl (by omega) (by omega))]; exact s6,
    by rw [MachineState.getMem_setMem_ne (ne 56 rfl (by omega) (by omega))]; exact s7,
    by rw [MachineState.getMem_setMem_ne (ne 64 rfl (by omega) (by omega))]; exact s8,
    by rw [MachineState.getMem_setMem_ne (ne 72 rfl (by omega) (by omega))]; exact s9,
    by rw [MachineState.getMem_setMem_ne (ne 80 rfl (by omega) (by omega))]; exact s10,
    by rw [MachineState.getMem_setMem_ne (ne 88 rfl (by omega) (by omega))]; exact s11,
    by rw [MachineState.getMem_setMem_ne (ne 96 rfl (by omega) (by omega))]; exact s12,
    by rw [MachineState.getMem_setMem_ne (ne 104 rfl (by omega) (by omega))]; exact s13⟩

/-- **A store at or above `stackLimit` keeps the allocator in memory.** -/
theorem allocAt_store {g : LHeap} {lv : List Hole} (hA : AllocAt env.alloc M g lv)
    (hsl : env.stackLimit.toNat ≤ a.toNat) : AllocAt env.alloc (M.setMem a v) g lv :=
  allocAt_above hA fun x hx => MachineState.getMem_setMem_ne fun e => by rw [e] at hx; omega

/-- A word of the slot is in the write set. -/
theorem W0.slot (hx : (regs .x10).toNat ≤ a.toNat) (hx' : a.toNat < (regs .x10).toNat + 64) :
    W0 env live regs m a :=
  HeapW.out ⟨hx, hx'⟩

/-- A word of the frame is in the write set. -/
theorem W0.frame (hsp : regs .x2 = top) (hx : env.stackLimit.toNat ≤ a.toNat) (hx' : a.toNat < top.toNat) :
    W0 env live regs m a :=
  HeapW.stack hx (hsp ▸ hx')

end Store

/-! ## A part's write set -/

/-- **What a part writes**: the frame below the saves, the slot, the allocator's static, and the heap outside the
blocks in use at the entry. -/
def Wp (env : EnvH) (live : List Hole) (top sret : Word) (a : Word) : Prop :=
  (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨ (sret.toNat ≤ a.toNat ∧ a.toNat < sret.toNat + 64) ∨
    (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∨
    (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ b ∈ live, ¬ b.Mem a.toNat)

section Wp

variable {env : EnvH} {live : List Hole} {top ret sret : Word} {regs : Reg → Word} {m M M' : MachineState}
  {a : Word}

/-- **A part keeps what every part keeps**: its frame within `Wp`, the code kept. -/
theorem Kp.step (hK : Kp env live top ret regs m M) (hF : FrameW (Wp env live top (regs .x10)) M M')
    (hc : M'.code = M.code) (hsp : regs .x2 = top) (hstk : env.stackLimit.toNat + 208 ≤ top.toNat)
    (hs1 : top.toNat ≤ (regs .x10).toNat) : Kp env live top ret regs m M' := by
  obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩, hfr, hst, hcd⟩ := hK
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hsep := env.alloc_ok.2.2.1
  have hsto := env.alloc_ok.2.2.2.2
  have nW : ∀ {c : Word} (k : Nat), c.toNat + k = 2 ^ 64 → 1 ≤ k → k ≤ 104 →
      ¬ Wp env live top (regs .x10) (top + c) := fun k hc h1 h2 hW => by
    have e := toNat_neg hc (by omega : k ≤ top.toNat)
    rcases hW with h | h | h | h <;> rw [e] at h <;> omega
  refine ⟨⟨
    by rw [hF _ (nW 8 rfl (by omega) (by omega))]; exact s1,
    by rw [hF _ (nW 16 rfl (by omega) (by omega))]; exact s2,
    by rw [hF _ (nW 24 rfl (by omega) (by omega))]; exact s3,
    by rw [hF _ (nW 32 rfl (by omega) (by omega))]; exact s4,
    by rw [hF _ (nW 40 rfl (by omega) (by omega))]; exact s5,
    by rw [hF _ (nW 48 rfl (by omega) (by omega))]; exact s6,
    by rw [hF _ (nW 56 rfl (by omega) (by omega))]; exact s7,
    by rw [hF _ (nW 64 rfl (by omega) (by omega))]; exact s8,
    by rw [hF _ (nW 72 rfl (by omega) (by omega))]; exact s9,
    by rw [hF _ (nW 80 rfl (by omega) (by omega))]; exact s10,
    by rw [hF _ (nW 88 rfl (by omega) (by omega))]; exact s11,
    by rw [hF _ (nW 96 rfl (by omega) (by omega))]; exact s12,
    by rw [hF _ (nW 104 rfl (by omega) (by omega))]; exact s13⟩, hfr.trans hF fun a hW => ?_,
    env.static_frame M M' (fun a h1 h2 => hF a fun hW => by rcases hW with h | h | h | h <;> omega) hst,
    hc.trans hcd⟩
  rcases hW with h | h | h | ⟨h1, h2, h3⟩
  · exact HeapW.stack h.1 (by rw [hsp]; omega)
  · exact HeapW.out h
  · exact HeapW.static h.1 h.2
  · exact HeapW.free h1 h2 h3

theorem Wp.stk (hlo : env.stackLimit.toNat ≤ a.toNat) (hhi : a.toNat + 104 < top.toNat) : Wp env live top sret a :=
  .inl ⟨hlo, hhi⟩

theorem Wp.slot (hlo : sret.toNat ≤ a.toNat) (hhi : a.toNat < sret.toNat + 64) : Wp env live top sret a :=
  .inr (.inl ⟨hlo, hhi⟩)

/-- A callee's step (an inlined allocation) writes within `Wp`, its stack below the saves. -/
theorem Wp.of_step {lv : List Hole} {sp : Word} (h : StepW env lv sp a) (hl : ∀ b ∈ live, b ∈ lv)
    (hsp : sp.toNat + 104 ≤ top.toNat) : Wp env live top sret a := by
  rcases h with h | h | h | ⟨h1, h2, hp⟩
  · exact .inl ⟨h.1, by omega⟩
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h2, fun b hb hm => hp ⟨b, hl b hb, by simp, hm⟩⟩))

/-- A callee's heap contract (a grow) writes within `Wp`: its stack below the saves, `Out` there too, the heap
outside the blocks in use it does not own. -/
theorem Wp.of_heapW {lv own : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop} {r : Reg → Word}
    {X : MachineState} (h : HeapW env lv own Out r X a) (hl : ∀ b ∈ live, b ∈ lv ∧ b ∉ own)
    (hsp : (r .x2).toNat + 104 ≤ top.toNat)
    (hO : Out r X a → env.stackLimit.toNat ≤ a.toNat ∧ a.toNat + 104 < top.toNat) : Wp env live top sret a := by
  rcases h with h | h | h | ⟨h1, h2, hp⟩
  · exact .inl ⟨h.1, by omega⟩
  · exact .inl (hO h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h2, fun b hb hm => hp ⟨b, (hl b hb).1, (hl b hb).2, hm⟩⟩))

/-- **A word of a new block** (in use, not one of the entry's) is in `Wp`. -/
theorem Wp.blk {g : LHeap} {lv : List Hole} {bf : Hole} (hA : AllocAt env.alloc M g lv) (hbf : bf ∈ lv)
    (hnot : bf ∉ live) (hl : ∀ b ∈ live, b ∈ lv) (hx : bf.Mem a.toNat) : Wp env live top sret a := by
  have hc := hA.1.2.2.1
  have hk := hc.block bf hbf
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  simp only [Hole.Mem, Hole.stop] at hx hk
  refine .inr (.inr (.inr ⟨by omega, by omega, fun b hb hbm => hnot ?_⟩))
  have := hc.eq_of_mem (List.mem_append_right _ (hl b hb)) (List.mem_append_right _ hbf) hbm
    (by simp only [Hole.Mem, Hole.stop]; omega)
  exact this ▸ hb

end Wp

/-- **A store into a block in use keeps the allocator in memory.** -/
theorem allocAt_blk {env : EnvH} {M : MachineState} {g : LHeap} {lv : List Hole} {bf : Hole} {a v : Word}
    (hA : AllocAt env.alloc M g lv) (hbf : bf ∈ lv) (hx : bf.Mem a.toNat) : AllocAt env.alloc (M.setMem a v) g lv := by
  have hc := hA.1.2.2.1
  have hk := hc.block bf hbf
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  have hsep := env.alloc_ok.2.2.1
  refine allocAt_keep' hA ((FrameW.refl (· = a) M).setMem rfl) fun x hx' => ?_
  subst hx'
  simp only [Hole.Mem, Hole.stop] at hx hk
  exact ⟨by omega, fun h hh hm => (hc.hole_live hh hbf).not_mem hm (by simp only [Hole.Mem, Hole.stop]; omega)⟩

/-- Two stores in either order read alike off the first's address. -/
theorem get_swap {M : MachineState} {a b u v x : Word} (hx : x ≠ b) :
    ((M.setMem b u).setMem a v).getMem x = (M.setMem a v).getMem x := by
  by_cases h : x = a
  · subst h; simp only [MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne h, MachineState.getMem_setMem_ne h, MachineState.getMem_setMem_ne hx]

/-- **A word of a block in use is kept by a step** (an inlined allocation). -/
theorem step_keep {env : EnvH} {lv : List Hole} {sp : Word} {M M' : MachineState} {g : LHeap} {b : Hole} {x : Word}
    (hA : AllocAt env.alloc M g lv) (hF : FrameW (StepW env lv sp) M M') (hb : b ∈ lv) (hx : b.Mem x.toNat) :
    M'.getMem x = M.getMem x := by
  have hk := hA.1.2.2.1.block b hb
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hsep := env.alloc_ok.2.2.1
  simp only [Hole.Mem, Hole.stop] at hx hk
  refine hF x fun hw => ?_
  rcases hw with h | h | h | ⟨-, -, hp⟩
  · omega
  · exact h
  · omega
  · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **A word of a block in use and not owned is kept by a heap contract's call** (a grow). -/
theorem heapW_keep {env : EnvH} {lv own : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop}
    {r : Reg → Word} {M M' : MachineState} {g : LHeap} {b : Hole} {x : Word} (hA : AllocAt env.alloc M g lv)
    (hF : FrameW (HeapW env lv own Out r M) M M') (hb : b ∈ lv) (hbo : b ∉ own) (hx : b.Mem x.toNat)
    (hO : ¬ Out r M x) : M'.getMem x = M.getMem x := by
  have hk := hA.1.2.2.1.block b hb
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hsep := env.alloc_ok.2.2.1
  simp only [Hole.Mem, Hole.stop] at hx hk
  refine hF x fun hw => ?_
  rcases hw with h | h | h | ⟨-, -, hp⟩
  · omega
  · exact hO h
  · omega
  · exact hp ⟨b, hb, hbo, by simp only [Hole.Mem, Hole.stop]; omega⟩

end Rv64mc.ProofF.Whir.DeriveConfig
