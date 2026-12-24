module

public import Elf.X64.Sym.Operand

open Kraken.X64 (Operation)

/-!
# Bit-test instructions are sound

`BT` and `BTS` use Kraken's modulo-width bit index, preserve ZF and retain only CF from the
new flags. Every choice of the undefined OF, SF, AF and PF is admitted. Eight-bit forms fail.
-/

namespace NativeRustcX64.Sym

public section

variable [Kraken.Labels] {env : Env} {w : Width}

theorem flagsOk_bit {f : SFlags} {st : StatusFlags} (hf : FlagsOk env f st)
    (a b : Sym) (status : StatusFlags) :
    FlagsOk env ⟨some (mkCmp .bit w a b), f.zf, none, none⟩
      { status with
        cf := (low w (a.eval env)).getLsbD ((low w (b.eval env)).toNat % w.bits)
        zf := st.zf } := by
  refine ⟨?_, hf.2.1, nofun, nofun⟩
  intro c h
  cases h
  rw [eval_mkCmp]
  rfl

theorem ok_bt (base : Reg w) (offset : Operand w) : OpOk env (.bt (.reg base) offset) := by
  intro S S' x m p _ hm h _
  change Step.bt base offset S = some (S', x) at h
  by_cases hw : (w == .W8) = true
  · rw [Step.bt, ite_pos hw] at h
    cases h
  · rw [Step.bt, ite_neg hw] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    dsimp only [Operation.interp, MachineData.bitTest]
    refine hm.bitOffset hb p fun i hi => ?_
    intro status
    rw [hm.getR ha, hi]
    exact done_fall (hm.setFlags _ (flagsOk_bit hm.flags a b status))

theorem ok_bts (base : Reg w) (offset : Operand w) : OpOk env (.bts (.reg base) offset) := by
  intro S S' x m p _ hm h _
  change Step.bts base offset S = some (S', x) at h
  by_cases hw : (w == .W8) = true
  · rw [Step.bts, ite_pos hw] at h
    cases h
  · rw [Step.bts, ite_neg hw] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S₁, hS, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    dsimp only [Operation.interp, MachineData.bitTest]
    refine hm.bitOffset hb p fun i hi => ?_
    intro status
    rw [hm.getR ha, hi]
    refine done_fall ((hm.setFlags _ (flagsOk_bit hm.flags a b status)).setR hS ?_)
    rw [eval_mkBin]
    rfl

end

end NativeRustcX64.Sym
