module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Code.F.Multilinear_partial_2
public meta import X86.Code.F.Multilinear_partial_2
public meta import X86.Sym

/-!
# Pilot: `multilinear::partial::<F128>`, the last vector of a pass

`partial(values, i, n, zero)` (`crates/stable_prover/primitives/src/multilinear.rs`): the `n < 8` values from
`values[i]`, then zeros, through a stack frame whose zero slot and staging area are 16-byte aligned. One walk per `n`, the loop unrolled, decided together; a walk's leaves
are the return and one bounds check's trap per value, which the precondition excludes (`walk_cases`).
-/

namespace X86.Pilot.Partial16

open X86.Sym X86.Code.F.Multilinear_partial_2

@[expose] public section

/-- The values' address, `RSI + 16 RCX`. -/
def valS : Sym := .bin .add .W64 (.reg .rsi) (.bin .shl .W64 (.reg .rcx) (.lit 4))

/-- At the entry, `n` values: the output (region 0), the stack from 152 below RSP to the return address (region 1,
16-byte aligned), the values (region 2). -/
def P (n : Nat) : SState :=
  ((init [128, 160, 16 * n] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 152), (.r8, .lit n)]).withAlign 1 4).withAlias valS 2 0

def pW (n : Nat) : Option (List Leaf) := run code jumps [] 0 (P n)

/-- The bounds check of value `j` failing. -/
def trapS (j : Nat) : SBool :=
  (SBool.cmp .ult .W64 (if j = 0 then .reg .rcx else .bin .add .W64 (.reg .rcx) (.lit j)) (.reg .rdx)).not

/-- A lane of the zeroed XMM0 (`VXORPS`), the zero slot's word. -/
def zS (k : Nat) : Sym := .vlane (.un .low .W128 (.bin .xor .W128 (.reg .mm0) (.reg .mm0))) k

/-- A return leaf: the `n` values, then zeros. -/
def retOk (n : Nat) (lf : Leaf) : Bool :=
  lf.stop == .ret (.load 1 152 8) &&
    ((List.range 16).all fun q => loadSym lf.S.mem 0 (8 * q) 8 == if q < 2 * n then .load 2 (8 * q) 8 else zS (q % 2)) &&
    lf.S.reg .rsp == some (.ptr 1 160) && csOk lf.S && writesWithin lf.S [(0, 0, 128), (1, 0, 152)] &&
    lf.S.regions == [128, 160, 16 * n]

/-- Each leaf of `n`'s walk returns or traps at a bounds check. -/
def pOk (n : Nat) : Bool :=
  match pW n with
  | some lv => lv.all fun lf => retOk n lf || (lf.stop == .stuck 41 && (List.range n).any fun j => lf.conds.contains (trapS j, true))
  | none => false

theorem p_ok : ∀ n < 8, pOk n = true := by decide +kernel

def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def nOf (m : MachineData) : Nat := (m.regs.get64 .r8).toNat
def iOf (m : MachineData) : Nat := (m.regs.get64 .rcx).toNat
def lenOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
def valOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi + m.regs.get64 .rcx <<< 4
def zoneOf (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 152

/-- The precondition: `n < 8` values from `i` within the slice; the output, the stack frame and the values data memory,
apart, not wrapping; the stack aligned as the ABI has it. -/
structure Pre (m : MachineData) : Prop where
  n8 : nOf m < 8
  il : iOf m + nOf m ≤ lenOf m
  sp : 152 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  oMap : Mapped m.dmem (outOf m) 128
  oNw : NoWrap (outOf m) 128
  zMap : Mapped m.dmem (zoneOf m) 160
  zNw : NoWrap (zoneOf m) 160
  vMap : Mapped m.dmem (valOf m) (16 * nOf m)
  vNw : NoWrap (valOf m) (16 * nOf m)
  oz : Apart (outOf m) 128 (zoneOf m) 160
  ov : Apart (outOf m) 128 (valOf m) (16 * nOf m)
  zv : Apart (zoneOf m) 160 (valOf m) (16 * nOf m)

/-- The postcondition: the output's sixteen words, the values' then zeros; every other byte as it was but the stack
frame; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ q < 16, word m'.dmem (outOf m + BitVec.ofNat 64 (8 * q)) =
      if q < 2 * nOf m then word m.dmem (valOf m + BitVec.ofNat 64 (8 * q)) else 0) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 128 q ∨ InRange (zoneOf m) 152 q) ∧ Saved m m'

theorem zS_eval [Labels] (E : Env) (k : Nat) : (zS k).eval E = 0 := by
  simp only [zS, Sym.eval, VSym.eval, VBin.apply, VUn.apply, BitVec.xor_self, vext, vlow]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.take]

section
variable [Host]

theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hn8 := hpre.n8
  have hil := hpre.il
  have hsp := hpre.sp
  have o0 := hpre.oNw
  have z0 := hpre.zNw
  have aoz := hpre.oz
  unfold NoWrap at o0 z0
  unfold Apart at aoz
  have hl64 : lenOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hz : zoneOf m + BitVec.ofNat 64 152 = rspOf m := by unfold zoneOf; rw [BitVec.sub_add_cancel]
  have hzal : (zoneOf m).toNat % 2 ^ 4 = 0 := by
    have := hpre.al
    unfold zoneOf
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
    omega
  have h := p_ok (nOf m) hn8
  unfold pOk at h
  split at h
  next lv hlv =>
    let E := Env.ofMachine m [(outOf m, 128), (zoneOf m, 160), (valOf m, 16 * nOf m)] (fun _ => 0) 0
    have hwf : E.WF := Env.wf_of ⟨⟨hpre.oMap, hpre.oNw⟩, ⟨hpre.zMap, hpre.zNw⟩, ⟨hpre.vMap, hpre.vNw⟩, trivial⟩
      (by simp [E, hpre.oz, hpre.ov, hpre.zv])
    have hm : Match E (P (nOf m)) m := by
      have h0 : Match E (init [128, 160, 16 * nOf m] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 152), (.r8, .lit (nOf m))]) m :=
        match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
          hz.symm.trans (eval_ptr rfl 152).symm,
          BitVec.eq_of_toNat_eq (by
            show (m.regs.get64 .r8).toNat = (BitVec.ofNat 64 (nOf m)).toNat
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold nOf at hn8 ⊢; omega)]
            rfl), trivial⟩ trivial trivial trivial
      refine (h0.withAlign (r := 1) (k := 4) hzal).withAlias ?_
      show BinOp.apply .add .W64 (m.regs.get64 .rsi) (BinOp.apply .shl .W64 (m.regs.get64 .rcx) (BitVec.ofNat 64 4)) =
        E.base 2 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := valOf m) (n := 16 * nOf m) rfl]
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
      exact (BitVec.add_zero _).symm
    have hall := List.all_eq_true.mp h
    refine walk_cases hp hlv hwf (fun lf hlf => ?_) rfl hm fun lf hlf st' ⟨hm', hc, hpc'⟩ => ?_
    · have h1 := hall lf hlf
      simp only [retOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨⟨⟨⟨⟨h, -⟩, -⟩, -⟩, -⟩, -⟩ | ⟨h, -⟩ <;> rw [h] <;> trivial
    · have h1 := hall lf hlf
      simp only [retOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
        List.any_eq_true, List.contains_iff_mem] at h1
      rcases h1 with ⟨⟨⟨⟨⟨hstop, hw⟩, hsp'⟩, hcs⟩, hww⟩, hreg⟩ | ⟨-, j, hj, hmem⟩
      · -- The return.
        rw [hstop] at hpc'
        have hk : Kept m.dmem st'.data.dmem := hm'.kept hwf
        have hf := hm'.sameOutside_within hwf hww
        have hframe : SameOutside m.dmem st'.data.dmem fun q => InRange (outOf m) 128 q ∨ InRange (zoneOf m) 152 q :=
          hf.mono fun q ⟨p, hp', b, sz, hbq, h1, h2⟩ => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
            rcases hp' with rfl | rfl
            · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
              obtain ⟨rfl, rfl⟩ := hbq
              exact .inl ((inRange_iff (by omega)).mpr ⟨by dsimp only at h1; omega, by dsimp only at h2; omega⟩)
            · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                Prod.mk.injEq] at hbq
              obtain ⟨rfl, rfl⟩ := hbq
              exact .inr ((inRange_iff (by omega)).mpr ⟨by dsimp only at h1; omega, by dsimp only at h2; omega⟩)
        have hret : word st'.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
          rw [← hz, hframe.word fun j hj h => by rcases h with h | h <;> revert h <;> range_omega]
        have hpcR : st'.pc = retOf m := by
          rw [show st'.pc = _ from hpc', show (Sym.load 1 152 8).eval E = E.load 1 152 8 from rfl,
            load_eq (r := 1) rfl hpre.zMap (by decide), hz]
          rfl
        refine .done _ ⟨hpcR, ?_, fun p hp => ?_, hframe, hm'.calleeSaved hcs, hk, hm'.df⟩
        · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp',
            show (Sym.ptr 1 160).eval E = zoneOf m + BitVec.ofNat 64 160 from eval_ptr rfl 160]
          unfold zoneOf
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        · rw [hm'.word hwf (r := 0) (o := 8 * p) (sz := 128) (by rw [hreg]; rfl) rfl (by omega), hw p hp]
          split
          · rename_i hpn
            exact load_eq (r := 2) rfl hpre.vMap (by omega)
          · exact zS_eval E _
      · -- A bounds check's trap: excluded.
        have h2 := CondsOk.of_mem hc hmem
        have hjn : j < nOf m := hj
        unfold trapS at h2
        split at h2
        · simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not] at h2
          rw [show (Sym.reg .rcx).eval E = m.regs.get64 .rcx from rfl,
            show (Sym.reg .rdx).eval E = m.regs.get64 .rdx from rfl] at h2
          unfold iOf lenOf at hil
          omega
        · simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not,
            Sym.eval, BinOp.apply, ext_W64] at h2
          rw [show E.regs .rcx = m.regs.get64 .rcx from rfl, show E.regs .rdx = m.regs.get64 .rdx from rfl,
            BitVec.toNat_add, BitVec.toNat_ofNat] at h2
          unfold iOf lenOf at hil
          simp only [Width.bits] at h2
          omega
  next => exact absurd h Bool.false_ne_true

end

end

end X86.Pilot.Partial16
