module

public import X86.Pilot.PolyEval
public import X86.Spec.CallFrame

/-!
# `multilinear::poly_eval` with its frame

`PolyEval`'s contract with what a caller needs besides the result: memory unchanged and `Saved` (`PostS`). The same
blocks and lemmas, the invariants carrying the callee-saved registers and DF.
-/

namespace X86.Pilot.PolyEvalFrame

open X86.Sym X86.Model X86.Code.F.Multilinear_poly_eval
open X86.Pilot.PolyEval

@[expose] public section

section
variable [Host]

/-- The postcondition: `PolyEval.Post`, memory unchanged, the callee-saved registers kept. -/
def PostS (m m' : MachineData) : Prop := PolyEval.Post m m' ∧ m'.dmem = m.dmem ∧ Saved m m'

def InvS (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop :=
  Inv k m j st ∧ (∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r) ∧ st.data.df = m.df

omit [Host] in
/-- The callee-saved registers, from each of the six kept by a step. -/
theorem cs_of {d d' m : MachineData}
    (h : d'.regs.get64 .rbx = d.regs.get64 .rbx ∧ d'.regs.get64 .rbp = d.regs.get64 .rbp ∧
      d'.regs.get64 .r12 = d.regs.get64 .r12 ∧ d'.regs.get64 .r13 = d.regs.get64 .r13 ∧
      d'.regs.get64 .r14 = d.regs.get64 .r14 ∧ d'.regs.get64 .r15 = d.regs.get64 .r15)
    (hcs : ∀ r, calleeSaved r = true → d.regs.get64 r = m.regs.get64 r) :
    ∀ r, calleeSaved r = true → d'.regs.get64 r = m.regs.get64 r := by
  intro r hr
  have hm := calleeSaved_mem hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1.trans (hcs _ hr)
  · exact h2.trans (hcs _ hr)
  · exact h3.trans (hcs _ hr)
  · exact h4.trans (hcs _ hr)
  · exact h5.trans (hcs _ hr)
  · exact h6.trans (hcs _ hr)

def AtRetS (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  AtRet k m st ∧ (∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r) ∧ st.data.df = m.df

theorem loop_stepS {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (j : Nat) (st : MachineState)
    (hI : InvS k m j st) :
    Eventually (step1 Host.exe) (fun st' => AtRetS k m st' ∨ ∃ j' < j, InvS k m j' st') st := by
  obtain ⟨⟨hpc, hj1, hjn, hrsi, hrdi, hrsp, hmem, hrax, hrdx, hx0, hx1, hs, hg⟩, hcs, hdf⟩ := hI
  obtain ⟨d, pc⟩ := st
  simp only at hpc hrsi hrdi hrsp hmem hrax hrdx hx0 hx1 hs hg hcs hdf
  subst hpc
  have hn : 16 * (reg m .rsi).toNat < 2 ^ 64 := hpre.2.1
  have hnw : (reg m .rdi).toNat + 16 * (reg m .rsi).toNat ≤ 2 ^ 64 := hpre.2.2.2.1
  let B := reg m .rdi + BitVec.ofNat 64 (16 * (j - 1))
  obtain ⟨hmapB, hnwB⟩ := coeff_mapped hpre hj1 hjn
  have hmapB' : Mapped d.dmem B 16 := hmem ▸ hmapB
  let R : List (BitVec 64 × Nat) := [(B, 16)]
  have hwf : (Env.ofMachine d R).WF := Env.wf_of ⟨⟨hmapB', hnwB⟩, trivial⟩ (by simp [R])
  have hm : Match (Env.ofMachine d R) SL d := by
    refine match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    show d.regs.get64 .rdi + d.regs.get64 .rsi = B + BitVec.ofInt 64 16
    rw [show d.regs.get64 .rdi = reg m .rdi from hrdi, show d.regs.get64 .rsi = _ from hrsi,
      show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 by decide]
    apply BitVec.eq_of_toNat_eq
    simp only [B, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    omega
  have hk := hp.block b1_in_code (List.cons_ne_nil _ _)
  refine exec_then hk body hwf (fun l h => by cases h) hm fun st' hm' hpc' => .done _ ?_
  have hlen : k + b1Offset + b1.length = k + b2Offset := by rw [Nat.add_assoc, b1_end]
  have hlab : Labels.label ".LMultilinear_poly_eval_1" = Host.addrOf (k + b1Offset) := hp.label l_1_at
  have hdmem : st'.data.dmem = m.dmem := (Match.dmem_eq hm' hwf rfl).trans hmem
  have hcoef0 : (Env.ofMachine d R).load 0 0 8 = (word128 m.dmem B).extractLsb' 0 64 := by
    rw [load_eq rfl hmapB' (by decide), BitVec.add_zero, hmem]
    unfold word128
    rw [BitVec.extractLsb'_append64_lo]
  have hcoef8 : (Env.ofMachine d R).load 0 8 8 = (word128 m.dmem B).extractLsb' 64 64 := by
    rw [load_eq rfl hmapB' (by decide), hmem]
    unfold word128
    rw [BitVec.extractLsb'_append64_hi]
  have hacc := acc_pred m hj1 hjn
  have hax : reg st'.data .rax = (acc m (j - 1)).extractLsb' 0 64 := by
    rw [hacc, BitVec.extractLsb'_xor, ← hcoef0]
    exact (hm'.regs .rax _ rfl).trans
      (body_rax (env := Env.ofMachine d R) (word128 m.dmem tableAddr) (acc m j) (point m) hrax hrdx hx0 hx1 hs hg body
        rfl)
  have hdx : reg st'.data .rdx = (acc m (j - 1)).extractLsb' 64 64 := by
    rw [hacc, BitVec.extractLsb'_xor, ← hcoef8]
    exact (hm'.regs .rdx _ rfl).trans
      (body_rdx (env := Env.ofMachine d R) (word128 m.dmem tableAddr) (acc m j) (point m) hrax hrdx hx0 hx1 hs hg body
        rfl)
  have hsp : rspOf st'.data = rspOf m := (hm'.regs .rsp _ rfl).trans hrsp
  have hdi : reg st'.data .rdi = reg m .rdi := (hm'.regs .rdi _ rfl).trans hrdi
  have hsi : reg st'.data .rsi = BitVec.ofNat 64 (16 * (j - 1)) := by
    refine (hm'.regs .rsi _ rfl).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show d.regs.get64 .rsi = _ from hrsi]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    omega
  have hv0 : st'.data.zmms.get512 .mm0 = d.zmms.get512 .mm0 := hm'.vregs .mm0 _ rfl
  have hv1 : st'.data.zmms.get512 .mm1 = d.zmms.get512 .mm1 := hm'.vregs .mm1 _ rfl
  have hv2 : st'.data.zmms.get512 .mm2 = d.zmms.get512 .mm2 := hm'.vregs .mm2 _ rfl
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at hpc'
  rw [show d.regs.get64 .rsi = _ from hrsi, hlab, hlen] at hpc'
  have hcs' : ∀ r, calleeSaved r = true → st'.data.regs.get64 r = m.regs.get64 r :=
    cs_of ⟨hm'.regs .rbx _ rfl, hm'.regs .rbp _ rfl, hm'.regs .r12 _ rfl,
      hm'.regs .r13 _ rfl, hm'.regs .r14 _ rfl, hm'.regs .r15 _ rfl⟩ hcs
  have hdf' : st'.data.df = m.df := hm'.df.trans hdf
  by_cases h1 : j = 1
  · subst h1
    left
    have hz : (BitVec.ofNat 64 18446744073709551600 + BitVec.ofNat 64 (16 * 1) == BitVec.ofNat 64 0) = true := by
      decide
    rw [hz] at hpc'
    exact ⟨⟨hpc', hsp, hdmem, hax, hdx⟩, hcs', hdf'⟩
  · right
    have hz : (BitVec.ofNat 64 18446744073709551600 + BitVec.ofNat 64 (16 * j) == BitVec.ofNat 64 0) = false := by
      rw [beq_eq_false_iff_ne]
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    rw [hz] at hpc'
    refine ⟨j - 1, by omega, ⟨hpc', by omega, by omega, hsi, hdi, hsp, hdmem, hax, hdx, ?_, ?_, ?_, ?_⟩, hcs', hdf'⟩
    · exact (congrArg (BitVec.extractLsb' 0 64) hv0).trans hx0
    · exact (congrArg (BitVec.extractLsb' 64 64) hv0).trans hx1
    · exact (congrArg (BitVec.extractLsb' 0 64) hv1).trans hs
    · exact (congrArg (vlow .W128) hv2).trans hg

theorem entry_stepS {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => InvS k m (reg m .rsi).toNat st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨h1, hn, -, -, hmapT, hnwT, halT, -⟩ := hpre
  let R : List (BitVec 64 × Nat) := [(tableAddr, 16)]
  have hwf : (Env.ofMachine m R).WF := Env.wf_of ⟨⟨hmapT, hnwT⟩, trivial⟩ (by simp [R])
  have hm0 : Match (Env.ofMachine m R) (init [16] [] [(".LCPI319_0", 0)]) m :=
    match_ofMachine (by exact ⟨rfl, trivial⟩) trivial (by exact ⟨rfl, trivial⟩) trivial trivial
  have hm : Match (Env.ofMachine m R) S0 m := hm0.withAlign (r := 0) halT
  have hk := hp.block b0_in_code (List.cons_ne_nil _ _)
  refine exec_then hk entry hwf (fun l h => by cases h) hm fun st hm' hpc => .done _ ?_
  simp only [PcOk] at hpc
  have hT0 : (Env.ofMachine m R).load 0 0 8 = word m.dmem tableAddr := by
    rw [load_eq rfl hmapT (by decide), BitVec.add_zero]
  have hT8 : (Env.ofMachine m R).load 0 8 8 = word m.dmem (tableAddr + BitVec.ofNat 64 8) :=
    load_eq rfl hmapT (by decide)
  have hdrop : (coeffs m).drop (reg m .rsi).toNat = [] := List.drop_eq_nil_of_le (by simp [coeffs])
  have hacc : acc m (reg m .rsi).toNat = 0 := by simp only [acc, hdrop, polyEval, List.foldr_nil]
  refine ⟨⟨?_, h1, Nat.le_refl _, ?_, (hm'.regs .rdi _ rfl), (hm'.regs .rsp _ rfl), Match.dmem_eq hm' hwf rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩,
    cs_of (d := m) ⟨hm'.regs .rbx _ rfl, hm'.regs .rbp _ rfl, hm'.regs .r12 _ rfl,
      hm'.regs .r13 _ rfl, hm'.regs .r14 _ rfl, hm'.regs .r15 _ rfl⟩ fun _ _ => rfl,
    hm'.df⟩
  · rw [hpc, ← b0_end, b0Offset, Nat.zero_add]
  · refine (hm'.regs .rsi _ rfl).trans ?_
    simp only [Sym.eval, BinOp.apply, Env.ofMachine_regs, shiftCount, low, ext]
    apply BitVec.eq_of_toNat_eq
    simp [Width.bits, shiftMask, Nat.shiftLeft_eq, reg]
    omega
  · rw [hacc]; exact (hm'.regs .rax _ rfl).trans (by simp [Sym.eval])
  · rw [hacc]; exact (hm'.regs .rdx _ rfl).trans (by simp [Sym.eval])
  · rw [hm'.vregs .mm0 _ rfl]
    simp only [VSym.eval, VBin.apply, Sym.eval, BitVec.zeroExtend_eq_setWidth, point]
    lane_simp
    rfl
  · rw [hm'.vregs .mm0 _ rfl]
    simp only [VSym.eval, VBin.apply, Sym.eval, BitVec.zeroExtend_eq_setWidth, point]
    lane_simp
    rfl
  · rw [hm'.vregs .mm1 _ rfl]
    simp only [VSym.eval, VBin.apply, Sym.eval, BitVec.zeroExtend_eq_setWidth, point]
    lane_simp
    rfl
  · rw [hm'.vregs .mm2 _ rfl]
    apply BitVec.eq_of_lanes128
    all_goals simp only [VSym.eval, Sym.eval, BitVec.zeroExtend_eq_setWidth, word128]
    all_goals lane_simp
    · exact hT0
    · exact hT8

theorem exit_stepS {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hA : AtRetS k m st) :
    Eventually (step1 Host.exe)
      (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ PostS m st'.data) st := by
  obtain ⟨⟨hpc, hsp, hmem, hax, hdx⟩, hcs, hdf⟩ := hA
  obtain ⟨d, pc⟩ := st
  simp only at hpc hsp hmem hax hdx hcs hdf
  subst hpc
  have hmapS : Mapped d.dmem (rspOf d) 8 := hsp ▸ hmem ▸ hpre.2.2.2.2.2.2.2.1
  have hnwS : NoWrap (rspOf d) 8 := hsp ▸ hpre.2.2.2.2.2.2.2.2
  let R : List (BitVec 64 × Nat) := [(rspOf d, 8)]
  have hwf : (Env.ofMachine d R).WF := Env.wf_of ⟨⟨hmapS, hnwS⟩, trivial⟩ (by simp [R])
  have hm : Match (Env.ofMachine d R) SR d :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨(BitVec.add_zero _).symm.trans rfl, trivial⟩ trivial trivial trivial
  have hk := hp.block b2_in_code (List.cons_ne_nil _ _)
  refine exec_then hk exit hwf (fun l h => by cases h) hm fun st' hm' hpc' => .done _ ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [PcOk, Sym.eval] at hpc'
    rw [hpc', load_eq (r := 0) rfl hmapS (by decide), BitVec.add_zero, hmem, hsp]
    rfl
  · exact (hm'.regs .rsp _ rfl).trans (by show rspOf d + BitVec.ofInt 64 8 = _; rw [hsp]; rfl)
  · exact (hm'.regs .rax _ rfl).trans hax
  · exact (hm'.regs .rdx _ rfl).trans hdx
  · exact (Match.dmem_eq hm' hwf rfl).trans hmem
  · refine ⟨cs_of
      ⟨hm'.regs .rbx _ rfl, hm'.regs .rbp _ rfl, hm'.regs .r12 _ rfl,
      hm'.regs .r13 _ rfl, hm'.regs .r14 _ rfl, hm'.regs .r15 _ rfl⟩ hcs, ?_, hm'.df.trans hdf⟩
    have hd : st'.data.dmem = m.dmem := (Match.dmem_eq hm' hwf rfl).trans hmem
    rw [hd]
    exact Kept.refl _

/-- **The contract**: `poly_eval` with its frame. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre PostS := by
  intro m hpre
  refine Eventually.bind (entry_stepS hp hpre) fun st hI => ?_
  refine Eventually.bind (Sym.loop (InvS k m) (fun j st h => loop_stepS hp hpre j st h) hI) fun st hA => ?_
  exact exit_stepS hp hpre st hA

end

end

end X86.Pilot.PolyEvalFrame
