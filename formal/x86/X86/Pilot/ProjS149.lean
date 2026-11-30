module

public import X86.Pilot.ProjFreeKit
public meta import X86.Code.F.Project
public meta import X86.Sym

/-!
# `Terms::project`: after a part's `free`

`A149`: part `b` handled, the frees' state before `b + 1`. `w149`: the next part's head, or after the last part the
last free (`step149`). Also the frees' state carried over a part without a buffer (`fs_skip`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Project X86.Pilot.ProjWalks

@[expose] public section

theorem add24 (x : BitVec 64) (y : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 24) (x + BitVec.ofNat 64 y) = x + BitVec.ofNat 64 (y + 24) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [AllocModel] [XHost]

/-- **After part `b`'s `free`** (149). -/
structure A149 (D k : Nat) (X : PIx) (m : MachineData) (p c q : BitVec 64) (d0 : DataMem) (b : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 149)
  fs : FS D X m p c q d0 (b + 1) st.data
  lt : b < tot m
  rbx : st.data.regs.get64 .rbx = p + BitVec.ofNat 64 (24 * b + 8)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (tot m - b)
  r15 : st.data.regs.get64 .r15 = p

omit [XHost] in
/-- The frees' state over a walk writing nothing. -/
theorem fs_mem {D : Nat} {X : PIx} {m : MachineData} {p c q : BitVec 64} {d0 : DataMem} {b : Nat}
    {d d' : MachineData} (hfs : FS D X m p c q d0 b d) (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df)
    (hsp : rspOf d' = B m + BitVec.ofNat 64 8) : FS D X m p c q d0 b d' :=
  ⟨hsp, ⟨by rw [hd]; exact hfs.cf.words, hdf.trans hfs.cf.df, by rw [hd]; exact hfs.cf.kept⟩,
    by rw [hd]; exact hfs.same, fun a ha hn => by rw [hd]; exact hfs.kept a ha hn,
    fun a ha => by rw [hd]; exact hfs.lv a ha, by rw [hd]; exact hfs.rows, by rw [hd]; exact hfs.w0,
    by rw [hd]; exact hfs.w8, by rw [hd]; exact hfs.w16⟩

omit [XHost] in
/-- A part without a buffer: nothing more freed. -/
theorem fs_skip {D : Nat} {X : PIx} {m : MachineData} {p c q : BitVec 64} {d0 : DataMem} {b : Nat}
    {d d' : MachineData} (hfs : FS D X m p c q d0 b d) (hc : pcap d0 p b = 0) (hd : d'.dmem = d.dmem)
    (hdf : d'.df = d.df) (hsp : rspOf d' = B m + BitVec.ofNat 64 8) : FS D X m p c q d0 (b + 1) d' := by
  have h0 := fs_mem hfs hd hdf hsp
  have hsame : SameOutside d0 d'.dmem (fun a => InRange q (16 * (nSeq m * row m)) a ∨ InRange (resP m) 24 a ∨
      InRange (K D X m) (Z D X) a ∨ InRange base size a ∨ Freed d0 p (b + 1) a) := h0.same.mono fun a ha => by
    rcases ha with ha | ha | ha | ha | ha
    · exact .inl ha
    · exact .inr (.inl ha)
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr (.inl ha)))
    · exact .inr (.inr (.inr (.inr ((freed_succ0 hc).mpr ha))))
  have hkept : ∀ a, (d0.get? a).isSome → ¬Freed d0 p (b + 1) a → (d'.dmem.get? a).isSome := fun a ha hn =>
    h0.kept a ha fun h' => hn ((freed_succ0 hc).mpr h')
  exact ⟨hsp, h0.cf, hsame, hkept, fun a ha => h0.lv a fun b' hb' => ha b' (by omega), h0.rows, h0.w0, h0.w8,
    h0.w16⟩

/-- The next part's head or the last free, from the frees' state before `b + 1`. -/
theorem to_next {D k : Nat} {X : PIx} {m : MachineData} {p c q : BitVec 64} {d0 : DataMem} {b : Nat}
    {st1 : MachineState} (hfs : FS D X m p c q d0 (b + 1) st1.data)
    (hbx : st1.data.regs.get64 .rbx = p + BitVec.ofNat 64 (24 * (b + 1) + 8))
    (h14 : st1.data.regs.get64 .r14 = BitVec.ofNat 64 (tot m - (b + 1))) (h15 : st1.data.regs.get64 .r15 = p)
    (hpc : st1.pc = Host.addrOf (k + 144) ∧ b + 1 < tot m ∨ st1.pc = Host.addrOf (k + 160) ∧ b + 1 = tot m) :
    F144 D k X m p c q d0 (b + 1) st1 ∨ C160 D k X m p c q d0 st1 := by
  rcases hpc with ⟨hpc, hlt⟩ | ⟨hpc, he⟩
  · exact .inl ⟨hpc, hfs, hlt, hbx, h14, h15⟩
  · rw [he] at hfs
    exact .inr ⟨hpc, hfs, h15⟩

/-- **After a part's `free`.** -/
theorem step149 {D k : Nat} {X : PIx} (hp : Placed code k) {m : MachineData} (h : Pre D X m) {p c q : BitVec 64}
    {d0 : DataMem} {b : Nat} {st : MachineState} (hA : A149 D k X m p c q d0 b st) :
    Eventually stepX (fun st' => F144 D k X m p c q d0 (b + 1) st' ∨ C160 D k X m p c q d0 st') st := by
  obtain ⟨b0m, b0n, -, -, -⟩ := reg0 h
  have b0m' := b0m.of_kept hA.fs.cf.kept
  let E := Env.ofMachine st.data [(B m, 168)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨b0m', b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 8 := hA.fs.rsp
  have hm : Match E S149 st.data := by match_with using [S149] [hrsp] []
  have hb := hA.lt
  have tC := h.totC
  have hdec : BinOp.apply .sub .W64 (E.regs .r14) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (tot m - (b + 1)) := by
    rw [show E.regs .r14 = _ from hA.r14, subN (by omega) (by omega_only [tC]),
      show tot m - b - 1 = tot m - (b + 1) by omega]
  ok_split w149_ok with a_k a_bx a_sp a_14 a_mem a_rg
  refine walk_then hp w149 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  all_goals
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hc1
    rw [hdec, eqV (by omega_only [tC]) (by decide)] at hc1
    have hfs := fs_mem hA.fs (Match.dmem_eq hm1 hwf a_mem) hm1.df ((reg_of hm1 a_sp).trans (eval_ptr rfl 8))
    have hbx : st1.data.regs.get64 .rbx = p + BitVec.ofNat 64 (24 * (b + 1) + 8) := (reg_of hm1 a_bx).trans (by
      simp only [Sym.eval]
      rw [show E.regs .rbx = _ from hA.rbx, add24, show 24 * b + 8 + 24 = 24 * (b + 1) + 8 by omega])
    have h14 : st1.data.regs.get64 .r14 = BitVec.ofNat 64 (tot m - (b + 1)) :=
      (reg_of hm1 a_14).trans (by simp only [Sym.eval]; exact hdec)
    have h15 : st1.data.regs.get64 .r15 = p := (reg_all hm1 a_k (by simp)).trans hA.r15
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc1
    exact .done _ (to_next hfs hbx h14 h15 (.inl ⟨hpc1, by omega⟩))
  · simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1
    exact .done _ (to_next hfs hbx h14 h15 (.inr ⟨hpc1, by omega⟩))

end

end

end X86.Pilot.Proj
