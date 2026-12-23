module

public import ProverAsm.Bus.X64.LayoutTables.Clmul.Facts
public import ProverAsm.Bus.X64.LayoutTables.Clmul.Rev
public import ProverAsm.Bus.X64.LayoutTables.Clmul.Fuse
public import Elf.X64.Sym.LinSpec
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Clmul.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FieldClmul

/-!
# `clmul`: from the entry to the reversal

The walk from the entry (`wEntry`) ends at `rev` (directive 86), with the low word's two parts in
RDI and R13 and the reversed operands in XMM1. The edge names them ghosts 31 to 34 (`σRev`):
the parts make `clmulLow a b` (`low_check`, by `Lin.check`), and the lanes are the executor's
reversal `revL`, `b` and `a` reversed (`eval_revL`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clmul

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Verifier.FieldClmul

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- The low word's class-3 product, unmasked, at the reversal. -/
def rdiT : Sym := (wEntry.S0.reg .rdi).getD (.lit 0)

/-- The low word's classes 0 to 2, masked, at the reversal. -/
def r13T : Sym := (wEntry.S0.reg .r13).getD (.lit 0)

/-- The class-3 mask. -/
def m3 : Nat := 0x8888888888888888

/-- **The low word's parts make `clmul_low(a, b)`.** -/
theorem low_check :
    Lin.check 64 (.bin .or .W64 (.bin .and .W64 rdiT (.lit m3)) r13T) (Lin.clmulLowS (.var 5) (.var 4)) =
      true := by
  decide +kernel

/-- The ghosts at the reversal: RDI's and R13's values, the reversed lanes. -/
def σRev : List (Nat × Sym) :=
  [(31, rdiT), (32, r13T), (33, vlaneAt (revL (.var 4) (.var 5)) 0), (34, vlaneAt (revL (.var 4) (.var 5)) 1)]

/-- The edge's check. -/
theorem rev_edge : edgeOk2 σRev entry rev 14 wEntry.S0 [(0, 0, 48)] = true := by decide +kernel

/-- The frame's writes are `rev`'s dirty range. -/
theorem rev_covered : ([(0, 0, 48)] : List (Nat × Nat × Nat)).all (covered σRev [] entry rev) = true := by
  decide +kernel

section
variable [Host] {k S : Nat} {m0 : MachineData}

/-- At the reversal: the direction flag kept, memory changed only on the scratch stack; ghosts 31
and 32 the low word's parts, 33 and 34 the operands `b` and `a` reversed. -/
def PRev (S : Nat) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  d.df = m0.df ∧ SameOutside m0.dmem d.dmem (scratch m0 S) ∧ (g 31 &&& 0x8888888888888888#64 ||| g 32) = NativeRustcVm.Field.clmulLow (g 5) (g 4) ∧
    g 33 = (g 4).reverse ∧ g 34 = (g 5).reverse

/-- **From the entry to the reversal.** -/
theorem entry_step (hp : Placed code k) (hpre : ClmulPre S m0) (hS : 48 ≤ S) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 NoOut NoH rev (PRev S m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hA := At2.entry2b (k := k) (Out := NoOut) (H := NoH) (P := fun _ d => d.df = m0.df)
    (entry_wf hpre hS) (entry_words hpre) (fun _ _ _ _ _ _ h => h) (entry_bounds hpre) rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := entry.envAt k (g0 m0) m0
  have hrev := eval_revL (env := env) (.var 4) (.var 5)
  refine .done _ ⟨_, hA.next (B := rev) hm hpc (σ := σRev) (p := 14) (lim := [(0, 0, 48)]) rev_edge
    (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) rev_covered (h.elim id False.elim)))
    ⟨hm.df.trans hA.p, ?_, ?_, hrev.1, hrev.2⟩⟩
  · have h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
      show (some (g0 m0 17, 56)) = _
      rw [g0, entryG_low (by decide)]
      rfl
    exact (hm.sameOutside_within (entry_wf hpre hS) (lim := [(0, 0, 48)]) (by decide +kernel)).mono
      fun a h => frame_scratch hpre hS h0 h
  show (rdiT.eval env &&& 0x8888888888888888#64 ||| r13T.eval env) = _
  refine Eq.trans ?_ (low_of_check (env := env) low_check)
  show _ = BinOp.apply .or .W64 (BinOp.apply .and .W64 (rdiT.eval env) (BitVec.ofNat 64 m3)) (r13T.eval env)
  rw [Lin.or_apply, Lin.and_apply]
  rfl

end

end

end ProverAsm.Bus.X64.LayoutTables.Clmul
