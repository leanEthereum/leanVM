module

public import X86.Pilot.NC36Call

/-!
# The claim blocks task: the forward scan

`w29` loads `gamma`'s pointer and length (nonzero, so its empty case is refuted) and enters the forward scan at entry
0; a turn of `w37` reads entry `t`: nonzero, the backward scan starts with `first = t`; zero and not the last, the
next turn; zero and the last, the backward scan starts with `first = 0`.
-/

namespace X86.Pilot.NC36Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.New_call_260288c3 X86.Pilot.NC36Walks
open X86.Pilot.EqTableSerial (El eqT TblAt ofNatTo)
open X86.Pilot.FromSums (none_of_kept)

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- `Cur` across a step that changes no memory and keeps the callee-saved registers and RSP. -/
theorem Cur.same {m : MachineData} {i : Nat} {p : BitVec 64} {c : Nat} {d d' : MachineData} (h : Cur m i p c d)
    (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df)
    (hcs : ∀ r, calleeSaved r = true → d'.regs.get64 r = d.regs.get64 r) (hsp : rspOf d' = rspOf d) :
    Cur m i p c d' := by
  obtain ⟨si, ie, rg, ⟨cf, done, fr, lv⟩, w8, w16, w24, cl, c63, blk, tbl, ap⟩ := h
  refine ⟨si, ie, ⟨hsp.trans rg.rsp, (hcs .rbx rfl).trans rg.rbx, (hcs .rbp rfl).trans rg.rbp,
    (hcs .r12 rfl).trans rg.r12, (hcs .r13 rfl).trans rg.r13, (hcs .r14 rfl).trans rg.r14,
    (hcs .r15 rfl).trans rg.r15⟩, ⟨⟨by rw [hd]; exact cf.words, hdf.trans cf.df, by rw [hd]; exact cf.kept⟩,
    by rw [hd]; exact done, by rw [hd]; exact fr, by rw [hd]; exact lv⟩, by rw [hd]; exact w8,
    by rw [hd]; exact w16, by rw [hd]; exact w24, cl, c63, by rw [hd]; exact blk, by rw [hd]; exact tbl,
    by rw [hd]; exact ap⟩

/-- **Into the forward scan**: from `eq_part`'s return to entry 0. -/
theorem toScan {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64} {c : Nat}
    (st : MachineState) (hpc : st.pc = Host.addrOf (k + 29)) (hC : Cur m i p c st.data) :
    Eventually (stepX) (F37 k m i p c 0) st := by
  have hk := hC.bs.cf.kept
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  have hG := G_pos m
  have hGl := G_le hpre
  let E := Env.ofMachine st.data [(R 80 m, 88)] (fun _ => 0) (Host.addrOf (k + 37)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S29 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hC.rg.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hl24 : E.load 0 24 8 = BitVec.ofNat 64 (G m) := (load_eq (r := 0) rfl hFm (by decide)).trans hC.w24
  have hl16 : E.load 0 16 8 = p := (load_eq (r := 0) rfl hFm (by decide)).trans hC.w16
  refine walk_then hp w29 hwf ?_ hpc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  ok_split w29_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20
  refine ⟨fun st1 hl => ?_, fun st1 hl => ?_⟩
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.load 0 24 8) (E.load 0 24 8)) (BitVec.ofNat 64 0) =
      true := hl.2.1.1
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, hl24] at h
    rw [BasisEq.eqNat (by omega_only [hGl]) (by decide), decide_eq_true_eq] at h
    omega
  have hm1 : Match E w29.S1 st1.data := hl.1
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf o19
  have hshl : BinOp.apply .shl .W64 (BitVec.ofNat 64 (G m)) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * G m) := by
    rw [EqTableSerial.shlB _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hGl])]
    congr 1
    omega
  refine .done _ ⟨hl.2.2, hC.same hd hm1.df (hm1.calleeSaved o11) ((hm1.regs .rsp _ o18).trans
      ((eval_ptr rfl 8).trans hC.rg.rsp.symm)), hG, ?_, hm1.regs .rcx _ o14, ?_, ?_, ?_,
    fun j hj => absurd hj (by omega)⟩
  · refine (hm1.regs .rdi _ o17).trans ?_
    show E.load 0 16 8 = _
    rw [hl16, Nat.mul_zero, BitVec.add_zero]
  · refine (hm1.regs .rdx _ o15).trans ?_
    show BinOp.apply .add .W64 (E.load 0 16 8) (BinOp.apply .shl .W64 (E.load 0 24 8) (BitVec.ofNat 64 4)) = _
    rw [hl16, hl24, hshl]
    simp only [BinOp.apply, low_W64, ext_W64]
  · refine (hm1.regs .rax _ o13).trans ?_
    show BinOp.apply .shl .W64 (E.load 0 24 8) (BitVec.ofNat 64 4) = _
    rw [hl24, hshl]
  · exact (hm1.regs .rsi _ o16).trans hl24

end

end

end X86.Pilot.NC36Model
