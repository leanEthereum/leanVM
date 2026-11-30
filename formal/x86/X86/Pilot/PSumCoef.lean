module

public import X86.Pilot.PSumStep
public import X86.Pilot.RoundKit
public meta import X86.Code.F.Sumcheck_product_sumcheck
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: the coefficients (142 to 154)

`mul(scale, zero)` (`w142`, then `field::mul`) and `mul(scale, infinity)` (`w147`, then `field::mul`): each walk
writes only the return slot, `field::mul` no byte, so `Rd` and `Tr` carry over (`Rd.keep`); the products are `mulX`
(`PSumStep.prod_eq`).
-/

namespace X86.Pilot.PSumCoef

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumChunk X86.Pilot.PSumStep X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck

@[expose] public section

variable [AllocModel] [XHost]

/-- `field::mul`'s precondition after a walk from a cut that writes `Scr` only, RSP 8 below `B`; the table. -/
theorem mulPre {m : MachineData} (hpre : Pre m) {st : MachineState} (bd : Body m st) {d : MachineData}
    (hf : SameOutside st.data.dmem d.dmem (Scr m)) (hk : Kept st.data.dmem d.dmem)
    (hsp : rspOf d = r0 m + BitVec.ofNat 64 8) :
    FieldMul.Pre d ∧ word128 d.dmem FieldMul.tableAddr = EqTableSerial.gSpill := by
  have hfr : SameOutside m.dmem d.dmem (Wr m) :=
    (bd.fr.trans hf).mono fun q h => h.elim id fun h => .inl ⟨Stack m, by simp [wrL], scr_stack hpre h⟩
  have hko : KeptOut m.dmem d.dmem (Blk0 m) := bd.ko.trans hk
  exact ⟨fmPre hpre hfr hko hsp ((stack_ok hpre bd).1.of_kept hk), (tbl_at hpre hfr hko).2⟩

/-- **Back from `field::mul`**: `Rd` and `Tr` as at the cut. -/
theorem afterMul {m : MachineData} (hpre : Pre m) {g : G} {st st2 st3 : MachineState} (h : Rd m g st)
    {rest : Mv (List P × List P × List P)} {sl : Nat} (ht : Tr m st.data.dmem rest sl)
    (hf : SameOutside st.data.dmem st2.data.dmem (Scr m)) (hk : Kept st.data.dmem st2.data.dmem)
    (hsp : rspOf st2.data = r0 m + BitVec.ofNat 64 8) (hdf : st2.data.df = st.data.df)
    (h14 : reg st2.data .r14 = reg st.data .r14) (hsp3 : rspOf st3.data = rspOf st2.data + 8#64)
    (hq : FieldMul.Post st2.data st3.data) : Rd m g st3 ∧ Tr m st3.data.dmem rest sl := by
  obtain ⟨-, -, hd, hcs, -, hdf3⟩ := hq
  refine h.keep hpre (inStk_scr hpre) ht (by rw [hd]; exact hf) (by rw [hd]; exact hk) ?_
    (hdf3.trans (hdf.trans h.bd.df)) ((hcs .r14 rfl).trans (h14.trans h.r14))
  rw [hsp3, hsp, b_r0, BitVec.add_assoc]
  rfl

/-- **`mul(scale, zero)`** (142 to 147). -/
theorem mul1Ok {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label Round.mulL) FieldMul.Pre FieldMul.Post) :
    Mul1Ok k := by
  intro m g st hpre hA
  have bd := hA.rd.bd
  have hwf := e0_wf hpre bd (Host.addrOf (k + 147)).toBitVec
  have hm := e0_sb hpre bd (Host.addrOf (k + 147)).toBitVec
  ok_split w142_ok with hk hdi hsp h15 hsi hw8 hww hr
  simp only [PSumWalks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨hax, hbx, hcx, hdx, hbp, h8, h9, h10, h11, h12, h13, h14⟩ := hk
  refine walk_then hp w142 hwf (by walk_ret) hA.pc hm ⟨fun st2 ⟨hm2, _, hpc2⟩ => ?_, trivial⟩
  have hf2 := walk_scr hpre bd hm2 hww (.inl ⟨by decide, by decide⟩)
  have hk2 : Kept st.data.dmem st2.data.dmem := hm2.kept hwf
  have r : ∀ q, w142.S0.reg q = some (.reg q) → reg st2.data q = reg st.data q := fun q h => hm2.regs q _ h
  have hsp2 : rspOf st2.data = r0 m + BitVec.ofNat 64 8 := (hm2.regs .rsp _ hsp).trans (eval_ptr rfl 8)
  have hs0 : reg st2.data .rdi = sc0 m :=
    (reg_of hm2 hdi).trans (load0 hpre bd _ (o := 80) (by simp [svWs, rWs]) (by decide))
  have hs1 : reg st2.data .rsi = sc1 m :=
    (reg_of hm2 hsi).trans (load0 hpre bd _ (o := 208) (by simp [svWs, rWs]) (by decide))
  have h15v : reg st2.data .r15 = sc0 m :=
    (reg_of hm2 h15).trans (load0 hpre bd _ (o := 80) (by simp [svWs, rWs]) (by decide))
  obtain ⟨hP, htb⟩ := mulPre hpre bd hf2 hk2 hsp2
  obtain ⟨a1, a2, a3, a4⟩ := hA.acc
  obtain ⟨p0, p1⟩ := prod_eq (x := scaleOf m) (y := (sm m g).1) htb hs0 hs1 ((r _ hdx).trans a1) ((r _ hcx).trans a2)
  refine call_leaf hpc2 hmul hP fun st3 hpc3 hsp3 hq => .done _ ?_
  obtain ⟨hrd, htr⟩ := afterMul hpre hA.rd hA.tr hf2 hk2 hsp2 hm2.df (r _ h14) hsp3 hq
  have hcs := hq.2.2.2.1
  exact ⟨hpc3, hrd, htr, hq.1.trans p0, hq.2.1.trans p1, (hcs .r12 rfl).trans ((r _ h12).trans a3),
    (hcs .rbx rfl).trans ((r _ hbx).trans a4), (hcs .r15 rfl).trans h15v⟩

/-- **`mul(scale, infinity)`** (147 to 154). -/
theorem mul2Ok {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label Round.mulL) FieldMul.Pre FieldMul.Post) :
    Mul2Ok k := by
  intro m g st hpre hA
  have bd := hA.rd.bd
  have hwf := e0_wf hpre bd (Host.addrOf (k + 154)).toBitVec
  have hm := e0_sb hpre bd (Host.addrOf (k + 154)).toBitVec
  ok_split w147_ok with hk hdi hbp h13 hsi hdx hcx hsp hw8 hww hr
  simp only [PSumWalks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨hax, hbx, h8, h9, h10, h11, h12, h14, h15⟩ := hk
  refine walk_then hp w147 hwf (by walk_ret) hA.pc hm ⟨fun st2 ⟨hm2, _, hpc2⟩ => ?_, trivial⟩
  have hf2 := walk_scr hpre bd hm2 hww (.inl ⟨by decide, by decide⟩)
  have hk2 : Kept st.data.dmem st2.data.dmem := hm2.kept hwf
  have r : ∀ q, w147.S0.reg q = some (.reg q) → reg st2.data q = reg st.data q := fun q h => hm2.regs q _ h
  have hsp2 : rspOf st2.data = r0 m + BitVec.ofNat 64 8 := (hm2.regs .rsp _ hsp).trans (eval_ptr rfl 8)
  have hs0 : reg st2.data .rdi = sc0 m := (reg_of hm2 hdi).trans hA.r15
  have hs1 : reg st2.data .rsi = sc1 m :=
    (reg_of hm2 hsi).trans (load0 hpre bd _ (o := 208) (by simp [svWs, rWs]) (by decide))
  obtain ⟨hP, htb⟩ := mulPre hpre bd hf2 hk2 hsp2
  obtain ⟨p0, p1⟩ := prod_eq (x := scaleOf m) (y := (sm m g).2) htb hs0 hs1 ((reg_of hm2 hdx).trans hA.r12)
    ((reg_of hm2 hcx).trans hA.rbx)
  refine call_leaf hpc2 hmul hP fun st3 hpc3 hsp3 hq => .done _ ?_
  obtain ⟨hrd, htr⟩ := afterMul hpre hA.rd hA.tr hf2 hk2 hsp2 hm2.df (r _ h14) hsp3 hq
  have hcs := hq.2.2.2.1
  exact ⟨hpc3, hrd, htr, (hcs .rbp rfl).trans ((reg_of hm2 hbp).trans hA.rax),
    (hcs .r13 rfl).trans ((reg_of hm2 h13).trans hA.rdx), hq.1.trans p0, hq.2.1.trans p1⟩

end

end X86.Pilot.PSumCoef
