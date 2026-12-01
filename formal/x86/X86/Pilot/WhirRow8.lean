module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Sym.Gf2
public import X86.Code.F.Whir_lanes_row_47b037e3
public import X86.Pilot.WhirRow
public meta import X86.Code.F.Whir_lanes_row_47b037e3
public meta import X86.Sym

/-!
# Pilot: `whir_lanes::row::<F64>`, a row of a lane matrix

`row(v, n, l) = v.get(l * n..(l + 1) * n).unwrap_or_default()` (`crates/stable_prover/pcs/src/whir_lanes.rs`), the
products wrapping: the `n` 8-byte elements from `l * n`, or the empty slice (pointer 8, length 0) when the range is
reversed or past `v`'s end. Branch-free: one walk, the two tests' flags set in CL and R8B.
-/

namespace X86.Pilot.WhirRow8

open X86.Sym X86.Code.F.Whir_lanes_row_47b037e3

@[expose] public section

def R0 : SState := init [8] [(.rsp, .ptr 0 0)]

sym_walk rA := run code jumps [] 0 R0

def sS : Sym := .bin .mul .W64 (.reg .rcx) (.reg .rdx)
def eS : Sym := .bin .mul .W64 (.bin .add .W64 (.reg .rcx) (.lit 1)) (.reg .rdx)
/-- The range reversed. -/
def c1 : SBool := .cmp .ult .W64 eS sS
/-- The range past `v`'s end. -/
def c2 : SBool := (SBool.cmp .ult .W64 eS (.reg .rsi)).not.and (SBool.cmp .eq .W64 eS (.reg .rsi)).not
def clS : Sym := .bin .merge .W8 eS (.ite c2 (.lit 1) (.lit 0))
def r8S : Sym := .bin .merge .W8 (.reg .r8) (.ite c1 (.lit 1) (.lit 0))
/-- `ORB %r8b, %cl` zero: the range is good. -/
def okS : SBool := .cmp .eq .W8 (.bin .or .W8 clS r8S) (.lit 0)

theorem rA_ok : (rA.S0.reg .rax == some (.ite okS (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 sS (.lit 8))) (.lit 8)) &&
    rA.S0.reg .rdx == some (.ite okS.not (.lit 0) (.reg .rdx)) && rA.S0.reg .rsp == some (.ptr 0 8) && csOk rA.S0 &&
    rA.S0.mem == []) = true := by decide +kernel

def bad (m : MachineData) : Bool :=
  ((m.regs.get64 .rcx + 1) * m.regs.get64 .rdx).ult (m.regs.get64 .rcx * m.regs.get64 .rdx) ||
    (m.regs.get64 .rsi).ult ((m.regs.get64 .rcx + 1) * m.regs.get64 .rdx)

def Pre (m : MachineData) : Prop := Mapped m.dmem (rspOf m) 8 ∧ NoWrap (rspOf m) 8

def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax =
      (if bad m then (8 : BitVec 64) else m.regs.get64 .rdi + m.regs.get64 .rcx * m.regs.get64 .rdx * 8) ∧
    m'.regs.get64 .rdx = (if bad m then (0 : BitVec 64) else m.regs.get64 .rdx) ∧ m'.dmem = m.dmem ∧ Saved m m'

section
variable [Labels]

theorem okS_eval (E : Env) : okS.eval E = !(c2.eval E || c1.eval E) := by
  show (low .W8 (BinOp.apply .or .W8 (clS.eval E) (r8S.eval E)) == low .W8 (BitVec.ofNat 64 0)) = _
  simp only [r8S, clS, Sym.eval, BinOp.apply, low_ext, X86.Sym.Gf2.low8_replaceLow]
  cases c1.eval E <;> cases c2.eval E <;> rfl

end

section
variable [XHostV]

theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m ⟨hmap, hnw⟩
  let E := Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E R0 m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hok := rA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hax, hdx⟩, hsp⟩, hcs⟩, hmem⟩ := hok
  have hbad : okS.eval E = !bad m := by
    rw [okS_eval]
    show (!((!(BitVec.ult (eS.eval E) (E.regs .rsi)) && !(eS.eval E == E.regs .rsi)) ||
      BitVec.ult (eS.eval E) (sS.eval E))) = _
    rw [X86.Pilot.WhirRow.gt_iff]
    unfold bad
    show _ = !(BitVec.ult (eS.eval E) (sS.eval E) || BitVec.ult (E.regs .rsi) (eS.eval E))
    rw [Bool.or_comm]
  refine walk_then hp rA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hmem
  obtain ⟨hpcR, hspR⟩ := hm'.ret_frame (r := 0) (sz := 8) rfl hmap (by decide) rfl hsp hpc'
  refine ⟨hpcR, hspR, ?_, ?_, hd, hm'.calleeSaved hcs, hd ▸ Kept.refl _, hm'.df⟩
  · rw [hm'.regs .rax _ hax]
    show (if okS.eval E then BinOp.apply .add .W64 (E.regs .rdi) (BinOp.apply .mul .W64 (sS.eval E) (BitVec.ofNat 64 8))
      else BitVec.ofNat 64 8) = _
    rw [hbad]
    cases bad m
    · simp only [Bool.not_false, ↓reduceIte, BinOp.apply, low_W64, ext_W64]
      rfl
    · rfl
  · rw [hm'.regs .rdx _ hdx]
    show (if (SBool.not okS).eval E then BitVec.ofNat 64 0 else E.regs .rdx) = _
    rw [show (SBool.not okS).eval E = !okS.eval E from rfl, hbad]
    cases bad m <;> rfl

end

end

end X86.Pilot.WhirRow8
