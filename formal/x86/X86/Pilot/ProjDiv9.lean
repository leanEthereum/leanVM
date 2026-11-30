module

public import X86.Pilot.ProjLoop
public import X86.Pilot.ProjDiv
public meta import X86.Code.F.Project
public meta import X86.Sym

/-!
# `Terms::project`: the loop's division

`DIV` by R9 with RDX zero at 105 (`task / n_ranges`): the quotient in RAX, the remainder in RDX, every other register
and the memory kept (`div105`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Project
open X86.Pilot.ProjWalks (keeps)

@[expose] public section

/-- After the division by R9. -/
def SD9 : SState := (divState .W64 .r9 SD).getD SD

/-- The registers the division keeps. -/
def kd9 : List Reg64 := [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

theorem dD9 : ((divState .W64 .r9 SD).isSome && SD9.reg .rax == some (.bin .udiv .W64 (.reg .rax) (.reg .r9)) &&
    SD9.reg .rdx == some (.bin .umod .W64 (.reg .rax) (.reg .r9)) && keeps SD9 kd9 &&
    SD9.reg .rsp == some (.ptr 0 8) && SD9.mem == [] && SD9.regions == [168]) = true := by
  decide +kernel

theorem dp105 : (divD .W64 .r9 :: b14.drop 3).IsInfixAt b14 2 := ⟨[], by rfl⟩

variable [XHost]

/-- **The division at 105.** -/
theorem div105 {k : Nat} (hp : Placed code k) {Bf : BitVec 64} {st : MachineState}
    (hmap : Mapped st.data.dmem Bf 168) (hnw : NoWrap Bf 168) (hpc : st.pc = Host.addrOf (k + 105))
    (hsp : st.data.regs.get64 .rsp = Bf + BitVec.ofNat 64 8) {a b : Nat}
    (hax : st.data.regs.get64 .rax = BitVec.ofNat 64 a) (hdx : st.data.regs.get64 .rdx = 0)
    (h9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb0 : 0 < b) (hb : b < 2 ^ 64) :
    Eventually stepX (fun st2 => st2.pc = Host.addrOf (k + 106) ∧
      st2.data.regs.get64 .rax = BitVec.ofNat 64 (a / b) ∧ st2.data.regs.get64 .rdx = BitVec.ofNat 64 (a % b) ∧
      (∀ r ∈ kd9, st2.data.regs.get64 r = st.data.regs.get64 r) ∧ st2.data.regs.get64 .rsp = Bf + BitVec.ofNat 64 8 ∧
      st2.data.dmem = st.data.dmem ∧ st2.data.df = st.data.df) st := by
  let E := Env.ofMachine st.data [(Bf, 168)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SD st.data := by match_with using [SD] [hsp] []
  ok_split dD9 with hd hax' hdx' hkp hsp' hmem hrg
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp hd
  have eS : SD9 = S' := by unfold SD9; rw [hS', Option.getD_some]
  rw [eS] at hax' hdx' hkp hsp' hmem hrg
  have hpc' : st = ⟨st.data, Host.addrOf (k + 105)⟩ := by rw [← hpc]
  rw [hpc']
  have hdp : (divD .W64 .r9 :: b14.drop 3).IsInfixAt Host.prog (k + 105) :=
    List.IsInfixAt.trans (List.IsInfixAt.trans dp105 b14_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
  refine Eventually.bind (div_ok rfl hdp hwf hm hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => .done _ ?_
  · rw [get_low, low_W64, hdx]; rfl
  · rw [get_low, low_W64, h9, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show b < 2 ^ Width.W64.bits by simp only [Width.bits]; exact hb)]
    exact Nat.pos_iff_ne_zero.mp hb0
  refine ⟨hpc2, ?_, ?_, fun r hr => reg_all hm2 hkp hr, (reg_of hm2 hsp').trans (eval_ptr rfl 8),
    Match.dmem_eq hm2 hwf hmem, hm2.df⟩
  · rw [reg_of hm2 hax']
    show BinOp.apply .udiv .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .r9) = _
    rw [hax, h9, udivN ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  · rw [reg_of hm2 hdx']
    show BinOp.apply .umod .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .r9) = _
    rw [hax, h9, umodN ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

end

end X86.Pilot.Proj
