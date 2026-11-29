module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Sym.Gf2
public import X86.Code.F.Whir_lanes_row
public meta import X86.Code.F.Whir_lanes_row
public meta import X86.Sym

/-!
# Pilot: `whir_lanes::row::<F128>`, a row of a lane matrix

`row(v, n, l) = v.get(l * n..(l + 1) * n).unwrap_or_default()` (`crates/stable_prover/pcs/src/whir_lanes.rs`), the
products wrapping: the `n` 16-byte elements from `l * n`, or the empty slice (pointer 8, length 0) when the range is
reversed or past `v`'s end. Branch-free: one walk, the two tests' flags set in CL and AL.
-/

namespace X86.Pilot.WhirRow

open X86.Sym X86.Code.F.Whir_lanes_row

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
def orS : Sym := .bin .merge .W8 clS (.bin .or .W8 clS (.bin .merge .W8 (.reg .rax) (.ite c1 (.lit 1) (.lit 0))))
def okS : SBool := .cmp .eq .W8 (.bin .and .W8 orS orS) (.lit 0)

theorem rA_ok : (rA.S0.reg .rax == some (.ite okS (.bin .add .W64 (.reg .rdi) (.bin .shl .W64 sS (.lit 4))) (.lit 8)) &&
    rA.S0.reg .rdx == some (.ite okS.not (.lit 0) (.reg .rdx)) && rA.S0.reg .rsp == some (.ptr 0 8) && csOk rA.S0 &&
    rA.S0.mem == []) = true := by decide +kernel

/-- The range `l * n .. (l + 1) * n` reversed or past `v`'s end. -/
def bad (m : MachineData) : Bool :=
  ((m.regs.get64 .rcx + 1) * m.regs.get64 .rdx).ult (m.regs.get64 .rcx * m.regs.get64 .rdx) ||
    (m.regs.get64 .rsi).ult ((m.regs.get64 .rcx + 1) * m.regs.get64 .rdx)

def Pre (m : MachineData) : Prop := Mapped m.dmem (rspOf m) 8 ∧ NoWrap (rspOf m) 8

/-- The postcondition: the slice's pointer and length, or the empty slice; memory and the callee-saved registers
kept. -/
def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax =
      (if bad m then (8 : BitVec 64) else m.regs.get64 .rdi + (m.regs.get64 .rcx * m.regs.get64 .rdx) <<< 4) ∧
    m'.regs.get64 .rdx = (if bad m then (0 : BitVec 64) else m.regs.get64 .rdx) ∧ m'.dmem = m.dmem ∧ Saved m m'

theorem gt_iff (e r : BitVec 64) : (!(BitVec.ult e r) && !(e == r)) = BitVec.ult r e := by
  unfold BitVec.ult
  by_cases h1 : e.toNat < r.toNat
  · have : ¬r.toNat < e.toNat := by omega
    simp [h1, this]
  · by_cases h2 : e = r
    · subst h2
      simp
    · have h3 : e.toNat ≠ r.toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
      have : r.toNat < e.toNat := by omega
      simp [h1, h2, this]

section
variable [Labels]

omit [Labels] in
theorem low_flag (x : BitVec 64) (c : Bool) :
    low .W8 (BinOp.apply .merge .W8 x (if c then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) =
      if c then 1#8 else 0#8 := by
  simp only [BinOp.apply, Gf2.low8_replaceLow]
  cases c <;> rfl

/-- The tests' flags: the range is good when neither is set. -/
theorem okS_eval (E : Env) : okS.eval E = !(c2.eval E || c1.eval E) := by
  show (low .W8 (BinOp.apply .and .W8 (orS.eval E) (orS.eval E)) == low .W8 (BitVec.ofNat 64 0)) = _
  simp only [orS, clS, Sym.eval, BinOp.apply, low_ext, Gf2.low8_replaceLow, BitVec.and_self]
  cases c1.eval E <;> cases c2.eval E <;> rfl

end

section
variable [Host]

/-- **The contract**: placed anywhere, `row` returns the row's slice, or the empty slice. -/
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
    rw [gt_iff]
    unfold bad
    show _ = !(BitVec.ult (eS.eval E) (sS.eval E) || BitVec.ult (E.regs .rsi) (eS.eval E))
    rw [Bool.or_comm]
  refine walk_then hp rA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hmem
  refine ⟨?_, ?_, ?_, ?_, hd, hm'.calleeSaved hcs, hd ▸ Kept.refl _, hm'.df⟩
  · rw [hpc', show (Sym.load 0 0 8).eval E = E.load 0 0 8 from rfl, load_eq (r := 0) rfl hmap (by decide),
      BitVec.add_zero]
    rfl
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp,
      show (Sym.ptr 0 8).eval E = rspOf m + BitVec.ofNat 64 8 from eval_ptr rfl 8]
  · rw [hm'.regs .rax _ hax]
    show (if okS.eval E then BinOp.apply .add .W64 (E.regs .rdi) (BinOp.apply .shl .W64 (sS.eval E) (BitVec.ofNat 64 4))
      else BitVec.ofNat 64 8) = _
    rw [hbad]
    cases bad m
    · simp only [Bool.not_false, ↓reduceIte, BinOp.apply, low_W64, ext_W64,
        show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
      rfl
    · rfl
  · rw [hm'.regs .rdx _ hdx]
    show (if (SBool.not okS).eval E then BitVec.ofNat 64 0 else E.regs .rdx) = _
    rw [show (SBool.not okS).eval E = !okS.eval E from rfl, hbad]
    cases bad m <;> rfl

end

end

end X86.Pilot.WhirRow
