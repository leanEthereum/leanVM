/-
  Rv64mcFaithful.ProofF.Bus.TryMap.Cut

  **`try_map` with closure 1: the saves, the allocation's arguments and the registers at the cut points** (wave B1b).
  The run is cut at labels 27 and 78 (pc 54, 156: after the loads, a nonempty or an empty `memory_low`), at label 51
  (pc 102: after the first copy) and at label 76 (pc 152: after the second). `mptr`, `mref` name `memory`'s buffer
  and header; `R1` is the register file at pc 54 and 156, `R2` the one at pc 102, `R3` the one at pc 152, over a
  callee's register file `r`.

  ## Main definitions

  * `mem1`, `mref`, `mptr`, `R1`, `R2`, `R3`, `affR1`

  ## Main results

  * `mem1_frame`, `mem1_get`, `not_room_mono`, `evec_facts`, `notHeapW_live`, `notHeapW_above`, `shl4_ofNat`
-/

import Rv64mcFaithful.ProofF.Bus.TryMap.Defs
import Rv64mcFaithful.ProofF.Bus.Claim
import Rv64mcFaithful.ProofF.Shared.Lemmas.Store
import Rv64mc.GenF.Tmpl.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3

namespace Rv64mc.ProofF.Bus.TryMap

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3 (Link tmpl)

/-- The memory after the thirteen saves. -/
def mem1 (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  ((((((((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
    (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
    (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64)
    (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)).setMem (top + 18446744073709551552#64)
    (regs .x22)).setMem (top + 18446744073709551544#64) (regs .x23)).setMem (top + 18446744073709551536#64)
    (regs .x24)).setMem (top + 18446744073709551528#64) (regs .x25)).setMem (top + 18446744073709551520#64)
    (regs .x26)).setMem (top + 18446744073709551512#64) (regs .x27)

/-- `memory`'s header, read from the captures. -/
abbrev mref (regs : Reg → Word) (m : MachineState) : Word := m.getMem (regs .x13 + 24#64)

/-- `memory`'s buffer. -/
abbrev mptr (regs : Reg → Word) (m : MachineState) : Word := m.getMem (mref regs m + 8#64)

/-- The registers after the loads (labels 27 and 78). -/
def R1 (regs : Reg → Word) (m : MachineState) (top ret : Word) : Reg → Word :=
  Tactic.rf (regs .x0) ret (top + 18446744073709551472#64) (regs .x3) (regs .x4) (regs .x5) (regs .x6) (regs .x7)
    (regs .x11) (regs .x12) (mptr regs m) (mptr regs m + regs .x11 <<< 4)
    ((mem1 m top ret regs).getMem (mptr regs m + regs .x11 <<< 4)) (regs .x13) (m.getMem (mref regs m + 16#64))
    (regs .x15) (regs .x16) (regs .x17) (regs .x10) (regs .x19) (regs .x20) (regs .x21) (regs .x22)
    (m.getMem (regs .x13 + 16#64)) (mref regs m) ((mem1 m top ret regs).getMem (mptr regs m + regs .x11 <<< 4 + 8#64))
    (regs .x26) (regs .x27) (regs .x28) (regs .x29) (regs .x30) (regs .x31)

/-- **The saves write the stack's last 104 bytes below `top`.** -/
theorem mem1_frame {env : EnvH} {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (h : env.stackLimit.toNat + 104 ≤ top.toNat) :
    FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m (mem1 m top ret regs) := by
  have e : ∀ k, 8 ≤ k → k ≤ 104 → ∀ c : Word, c.toNat + k = 2 ^ 64 →
      env.stackLimit.toNat ≤ (top + c).toNat ∧ (top + c).toNat < top.toNat := fun k h1 h2 c hc => by
    rw [toNat_neg hc (by omega)]; omega
  unfold mem1
  exact ((((((((((((((FrameW.refl _ m).setMem (e 8 (by omega) (by omega) _ rfl)).setMem
    (e 16 (by omega) (by omega) _ rfl)).setMem (e 24 (by omega) (by omega) _ rfl)).setMem
    (e 32 (by omega) (by omega) _ rfl)).setMem (e 40 (by omega) (by omega) _ rfl)).setMem
    (e 48 (by omega) (by omega) _ rfl)).setMem (e 56 (by omega) (by omega) _ rfl)).setMem
    (e 64 (by omega) (by omega) _ rfl)).setMem (e 72 (by omega) (by omega) _ rfl)).setMem
    (e 80 (by omega) (by omega) _ rfl)).setMem (e 88 (by omega) (by omega) _ rfl)).setMem
    (e 96 (by omega) (by omega) _ rfl)).setMem (e 104 (by omega) (by omega) _ rfl))

/-- `allocate_first_fit`'s arguments at either call: the result at `sp + 16`, `16 n` bytes. -/
def affR1 (L : Link) (top nW : Word) : Reg → Word
  | .x10 => top + 18446744073709551488#64
  | .x11 => L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64
  | .x12 => 8#64
  | .x13 => nW <<< 4
  | _ => 0

/-- `Room` at a peak no lower. -/
theorem not_room_mono {ae : AllocEnv} {τ P P' : Nat} (h : ¬ Room ae τ P) (hP : P ≤ P') : ¬ Room ae τ P' :=
  fun hr => h (by unfold Room at hr ⊢; omega)


/-- The registers at label 51 (pc 102), after the first copy: `r` a callee's file, the first copy's block at `q`. -/
def R2 (L : Link) (r : Reg → Word) (regs : Reg → Word) (m : MachineState) (top q : Word) : Reg → Word :=
  Tactic.rf (r .x0) (r .x1) (top + 18446744073709551472#64) (r .x3) (r .x4) (r .x5) (r .x6) (r .x7)
    (regs .x11) (regs .x12) (r .x10) (r .x11) (r .x12) (r .x13) (r .x14) (r .x15) (r .x16) (r .x17) (regs .x10)
    (m.getMem (regs .x13 + 8#64)) (m.getMem (regs .x13 + 16#64) <<< 4) q (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64)
    (m.getMem (regs .x13 + 16#64)) (mref regs m) (m.getMem (mptr regs m + regs .x11 <<< 4 + 8#64)) (r .x26)
    (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (r .x28) (r .x29) (r .x30) (r .x31)

/-- The registers at label 76 (pc 152), after the second copy: `r` a callee's file, the copies at `q0`, `q1`, the
second column's limbs `w0`, `w1` and the first column's high limb `v1`. -/
def R3 (L : Link) (r : Reg → Word) (regs : Reg → Word) (m : MachineState) (top q0 q1 w0 w1 v1 : Word) :
    Reg → Word :=
  Tactic.rf (r .x0) (r .x1) (top + 18446744073709551472#64) (r .x3) (r .x4) (r .x5) (r .x6) (r .x7)
    (regs .x11) (regs .x12) (r .x10) (r .x11) (r .x12) (r .x13) (r .x14) (r .x15) (r .x16) (r .x17) (regs .x10)
    (m.getMem (regs .x13 + 8#64)) (m.getMem (regs .x13 + 16#64) <<< 4) q0 q1 (m.getMem (regs .x13 + 16#64)) w1 v1 w0
    (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (r .x28) (r .x29) (r .x30) (r .x31)

/-- **A `Vec<E>`'s length word, buffer and elements.** -/
theorem evec_facts {M : MachineState} {a : Word} {es : List (Word × Word)} {bs : List Hole}
    (h : EVecAtH M a es bs) :
    (M.getMem (a + 16#64)).toNat = es.length ∧ (M.getMem (a + 8#64)).toNat + 16 * es.length < 2 ^ 64 ∧
      (es.length = 0 ∨ ∃ b ∈ bs, b.addr = (M.getMem (a + 8#64)).toNat ∧ 16 * es.length ≤ b.size) ∧
      ∀ k (hk : k < es.length), EAtH M (M.getMem (a + 8#64) + BitVec.ofNat 64 (16 * k)) es[k] := by
  obtain ⟨cap, ptr, buf, ebs, -, hptr, hlen, hle, hlt, hpl, hbuf, hel, hE, rfl⟩ := h
  simp only [GenF.Layouts.E.byteSize] at hpl hE hbuf
  refine ⟨?_, ?_, ?_, fun k hk => ?_⟩
  · show (M.getMem (a + BitVec.ofNat 64 16)).toNat = _
    rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · show (M.getMem (a + BitVec.ofNat 64 8)).toNat + _ < _
    rw [hptr]
    have : 16 * es.length ≤ 16 * cap := Nat.mul_le_mul_left _ hle
    omega
  · rcases Nat.eq_zero_or_pos es.length with h0 | h0
    · exact .inl h0
    rcases hbuf with ⟨h1, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · omega
    · refine .inr ⟨b, by simp, ?_, ?_⟩
      · show _ = (M.getMem (a + BitVec.ofNat 64 8)).toNat; rw [hptr, hba]
      · rw [hbs]; exact (Nat.mul_le_mul_left _ hle).trans (le_alignSize _)
  · show EAtH M (M.getMem (a + BitVec.ofNat 64 8) + _) _
    rw [hptr]
    exact (hE k hk (by omega)).1

/-- **A word of a block in use, or of the caller's stack above `top` outside `Out`, is outside a contract's write
set.** -/
theorem notHeapW_live {env : EnvH} {live : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop}
    {regs : Reg → Word} {m : MachineState} {y : Word} {b : Hole} (hb : b ∈ live) (hy : b.Mem y.toNat)
    (hbt : b.addr + b.size ≤ env.alloc.top) (ho : ¬ Out regs m y) (hlo : env.alloc.bottom ≤ b.addr) :
    ¬ HeapW env live [] Out regs m y := by
  have hst := env.stat_le_stack
  have hly := env.layout
  have hao := env.alloc_ok.2.2.1
  simp only [Hole.Mem, Hole.stop] at hy
  rintro (⟨h1, -⟩ | h | ⟨h1, h2⟩ | ⟨-, -, h⟩)
  · omega
  · exact ho h
  · omega
  · exact h ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

theorem notHeapW_above {env : EnvH} {live : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop}
    {regs : Reg → Word} {m : MachineState} {y : Word} (hsp : env.stackLimit.toNat ≤ (regs .x2).toNat)
    (h1 : (regs .x2).toNat ≤ y.toNat) (ho : ¬ Out regs m y) : ¬ HeapW env live [] Out regs m y := by
  have hst := env.stat_le_stack
  have hly := env.layout
  have hsl := env.stackLimit.isLt
  have hheap := env.alloc_ok
  rintro (⟨-, h⟩ | h | ⟨-, h2⟩ | ⟨-, h2, -⟩)
  · omega
  · exact ho h
  · omega
  · omega

/-- `x <<< 4` as `16 x`, below `2^60`. -/
theorem shl4_ofNat {x : Word} (h : x.toNat < 2 ^ 60) : x <<< 4 = BitVec.ofNat 64 (16 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq; rw [shl4 h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **The two claims' twelve stores**, as the code writes them (offsets from `a`), are `claimStores` twice. -/
theorem two_claims (M : MachineState) (a n q0 c0 v0 v1 q1 c1 w0 w1 : Word) :
    (((((((((((M.setMem a n).setMem (a + 8#64) q0).setMem (a + 16#64) n).setMem (a + 24#64) c0).setMem (a + 32#64)
      v0).setMem (a + 40#64) v1).setMem (a + 48#64) n).setMem (a + 56#64) q1).setMem (a + 64#64) n).setMem
      (a + 72#64) c1).setMem (a + 80#64) w0).setMem (a + 88#64) w1 =
    claimStores (claimStores M a n q0 c0 v0 v1) (a + 48#64) n q1 c1 w0 w1 := by
  unfold claimStores; simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-- **The saves read back**, each at its slot below `top`. -/
theorem mem1_get (m : MachineState) (top ret : Word) (regs : Reg → Word) :
    (mem1 m top ret regs).getMem (top + 18446744073709551608#64) = ret ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551600#64) = regs .x8 ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551592#64) = regs .x9 ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551584#64) = regs .x18 ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551576#64) = regs .x19 ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551568#64) = regs .x20 ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551560#64) = regs .x21 ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551552#64) = regs .x22 ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551544#64) = regs .x23 ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551536#64) = regs .x24 ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551528#64) = regs .x25 ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551520#64) = regs .x26 ∧
    (mem1 m top ret regs).getMem (top + 18446744073709551512#64) = regs .x27 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [mem1]

end Rv64mc.ProofF.Bus.TryMap
