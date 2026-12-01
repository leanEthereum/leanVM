module

public import X86.Pilot.FvPOwn2

/-!
# `leanvm_fv_prove`: the points of its tail

A point (`TP`) of the drops' sequence: the pc, `Body`, the pending drops, frame words. A walk from a point has region
0 the stack from 16 below the frame to the return address's end (`E`, RSP at 16). `leafDrop`: a walk's leaf at the
call to the first pending drop's callee, writing only the call slot, returns at a point with the rest pending.
`leafAt`: a walk's leaf at a cut, writing nothing, is a point with the same drops.
-/

namespace X86.Pilot.FvPOwn

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees X86.Pilot.DropKit
open X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **A point of the tail** at directive `j`: `Body`, the pending drops `ps`, the frame's words `ws`. -/
structure TP (k K : Nat) (m : MachineData) (j : Nat) (ps : List Pd) (ws : List (Nat × BitVec 64))
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  bd : Body K m st
  own : Own K m st.data ps
  ws : WordsAt st.data.dmem (G m) ws

/-- A walk's environment from a point: region 0 the stack from 16 below the frame (19680 bytes). -/
def E (m d : MachineData) (ret : BitVec 64) : Sym.Env := Sym.Env.ofMachine d [(G m - 16#64, 19680)] (fun _ => 0) ret

/-- The walk's initial state: RSP at 16. -/
def S0 : SState := init [19680] [(.rsp, .ptr 0 16)]

theorem reg0 {K Kn : Nat} {M : Ms} {m : MachineData} (hpre : Pre K Kn M m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (G m - 16#64) 19680 ∧ NoWrap (G m - 16#64) 19680 := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have h : (G m - 16#64).toNat = (rspOf m).toNat - 19672 := by
    rw [toNat_below (by rw [n5]; omega), n5]; omega
  exact part_ok hpre.stk.wMap hpre.stk.wNw hk (by rw [h, n4]; omega) (by rw [h, n4]; omega)

theorem E_wf {K Kn : Nat} {M : Ms} {m : MachineData} (hpre : Pre K Kn M m) {d : MachineData}
    (hk : Kept m.dmem d.dmem) (ret : BitVec 64) : (E m d ret).WF :=
  Env.wf_of ⟨reg0 hpre hk, trivial⟩ (List.pairwise_singleton _ _)

omit [AllocModel] in
theorem E_base (m d : MachineData) (ret : BitVec 64) (o : Nat) :
    (Sym.ptr 0 o).eval (E m d ret) = G m - 16#64 + BitVec.ofNat 64 o := eval_ptr rfl o

omit [AllocModel] in
theorem E_match {m : MachineData} {st : MachineState} (hsp : rspOf st.data = G m) (ret : BitVec 64) :
    Match (E m st.data ret) S0 st.data :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (by
    show G m = (Sym.ptr 0 16).eval (E m st.data ret)
    exact (BitVec.sub_add_cancel _ _).symm.trans (E_base m st.data ret 16).symm), trivial⟩ trivial trivial trivial

/-- A frame word as the walk loads it. -/
theorem E_load {K Kn : Nat} {M : Ms} {m : MachineData} (hpre : Pre K Kn M m) {d : MachineData}
    (hk : Kept m.dmem d.dmem) (ret : BitVec 64) {o : Nat} (ho : o + 24 ≤ 19680) :
    (Sym.load 0 (o + 16) 8).eval (E m d ret) = word d.dmem (fa m o) := by
  show (E m d ret).load 0 (o + 16) 8 = _
  unfold E
  rw [load_eq rfl (reg0 hpre hk).1 (by omega)]
  unfold fa
  congr 1
  bv_omega

/-- **A drop leaf**: a walk's leaf at the call to the first pending drop's callee, RSP at 8, writing only the call
slot, its arguments the drop's, returns at a point with the rest pending. -/
theorem leafDrop {k i j : Nat} {l : Label} {K Kn : Nat} {M : Ms} {m : MachineData} (hpre : Pre K Kn M m) {p : Pd}
    {ps : List Pd} {ws : List (Nat × BitVec 64)} {st st1 : MachineState} (hT : TP k K m j (p :: ps) ws st)
    {lf : Leaf} (hh : lf.Holds (E m st.data (Host.addrOf (k + i)).toBitVec) k st1) (hst : lf.stop = .call l i)
    (hsp : lf.S.reg .rsp = some (.ptr 0 8)) (hww : writesWithin lf.S [(0, 8, 16)] = true)
    (hva : reg st1.data .rdi = p.a) (hvb : .rsi ∈ p.C.args → reg st1.data .rsi = p.b)
    (hws : ∀ w ∈ ws, (w.1 + 8 ≤ 32 ∨ 40 ≤ w.1) ∧ w.1 + 8 ≤ frame)
    (hspec : Spec (Labels.label l) p.C.Q (CPost p.C.K p.C.blk)) {R : MachineState → Prop}
    (cont : ∀ st', TP k K m i ps ws st' → (∀ r, calleeSaved r = true → reg st'.data r = reg st1.data r) →
      SameOutside st.data.dmem st'.data.dmem (fun q => InRange (G m - 8#64) 8 q ∨ Cal K m q) →
      Eventually stepX R st') :
    Eventually stepX R st1 := by
  obtain ⟨hm1, -, hpc1⟩ := hh
  rw [hst] at hpc1
  have hk0 := hT.bd.kept
  have hwf := E_wf hpre hk0 (Host.addrOf (k + i)).toBitVec
  have hsp1 : rspOf st1.data = G m - 8#64 := (hm1.regs .rsp _ hsp).trans ((E_base _ _ _ 8).trans (by bv_omega))
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m - 8#64) 8) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 19680) (lo := 8) (hi := 16) rfl
      ((reg0 hpre hk0).2.mono (by decide)) (by decide)
    rw [show G m - 16#64 + BitVec.ofNat 64 8 = G m - 8#64 by bv_omega] at h
    exact h
  have hin : ∀ q, InRange (G m - 8#64) 8 q → InRange (W K m) (stack + K - frame) q := fun q hq => by
    have := win_in hpre (c := 0) (by have := (hT.own.ok p (List.mem_cons_self ..)).kd; omega) (q := q)
    obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
    have h8 : (G m - 8#64).toNat = (rspOf m).toNat - 19664 := by
      rw [BitVec.toNat_sub, n5]; simp only [BitVec.toNat_ofNat]; omega
    rw [inRange_iff (by rw [h8]; omega), h8] at hq
    rw [inRange_iff (by rw [n4]; omega), n4]
    unfold frame
    omega
  have hk1 : Kept m.dmem st1.data.dmem := hk0.trans (hm1.kept hwf)
  have hdf1 : st1.data.df = st.data.df := hm1.df
  have hO1 := hT.own.walk hpre (hs1.mono fun q hq => .inl (hin q hq)) hk1 hdf1
  refine dropCall hpre hO1 hsp1 (fun r hr => ?_) hk1 hpc1 hspec fun st' hpc' hsp' hO' hk' hdf' hcal hcs => ?_
  · rcases (hO1.ok p (List.mem_cons_self ..)).args r hr with rfl | rfl
    · rw [vm_rdi, hva]
    · rw [vm_rsi, hvb hr]
  · have hch : SameOutside st.data.dmem st'.data.dmem (Chg K m) :=
      (hs1.trans hcal).mono fun q hq => hq.elim (fun h => .inl (.inl (hin q h))) cal_chg
    refine cont st' ⟨hpc', ?_, hO', ?_⟩ hcs (hs1.trans hcal)
    · have hB := Body.step hpre hT.bd st'.pc hsp' (hdf'.trans (hdf1.trans hT.bd.df)) hch hk'
      exact hB
    · refine hT.ws.keep hch fun w hw x hx => ?_
      have := hws w hw
      rw [← add_ofNat_add]
      exact frame_notChg hpre (by omega) (by omega)

/-- **A cut leaf**: a walk's leaf at a cut, RSP at 16, writing nothing, is a point with the same drops and memory. -/
theorem leafAt {k j j' : Nat} {K Kn : Nat} {M : Ms} {m : MachineData} (hpre : Pre K Kn M m) {ps : List Pd}
    {ws : List (Nat × BitVec 64)} {st st1 : MachineState} {ret : BitVec 64} (hT : TP k K m j ps ws st) {lf : Leaf}
    (hh : lf.Holds (E m st.data ret) k st1) (hst : lf.stop = .at j') (hsp : lf.S.reg .rsp = some (.ptr 0 16))
    (hmem : lf.S.mem = []) : TP k K m j' ps ws st1 ∧ st1.data.dmem = st.data.dmem := by
  obtain ⟨hm1, -, hpc1⟩ := hh
  rw [hst] at hpc1
  have hwf := E_wf hpre hT.bd.kept ret
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem
  have hdf : st1.data.df = st.data.df := hm1.df
  have hsp1 : rspOf st1.data = G m := (hm1.regs .rsp _ hsp).trans ((E_base _ _ _ 16).trans (by bv_omega))
  refine ⟨⟨hpc1, ⟨hsp1, hd ▸ hT.bd.saves, hdf.trans hT.bd.df, hd ▸ hT.bd.fr, hd ▸ hT.bd.kept⟩, ?_, hd ▸ hT.ws⟩, hd⟩
  exact hT.own.stable hpre (fun _ _ _ _ _ _ => by rw [hd]) (fun _ _ _ _ => by rw [hd]) (hd ▸ hT.bd.kept) hdf

/-- The callee-saved registers. -/
def csL : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- A state keeping the callee-saved registers. -/
def csKeep (S : SState) : Bool := csL.all fun r => S.reg r == some (.reg r)

omit [AllocModel] in
theorem cs_keep {m d d1 : MachineData} {ret : BitVec 64} {S : SState} (h : csKeep S = true)
    (hm : Match (E m d ret) S d1) : ∀ r, calleeSaved r = true → reg d1 r = reg d r := by
  intro r hr
  have hmem : r ∈ csL := by cases r <;> simp_all [calleeSaved, csL]
  have h1 := List.all_eq_true.mp h r hmem
  rw [beq_iff_eq] at h1
  exact hm.regs r _ h1

omit [AllocModel] in
/-- A register's test against zero. -/
theorem regZ (env : Sym.Env) (r : Reg64) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.reg r) (.reg r)) (.lit 0)).eval env = (env.regs r == 0) := by
  simp [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply]

omit [AllocModel] in
/-- A word's test against zero. -/
theorem loadZ (env : Sym.Env) (o : Nat) :
    (SBool.cmp .eq .W64 (.load 0 o 8) (.lit 0)).eval env = (env.load 0 o 8 == 0) := by
  simp [SBool.eval, CmpOp.apply, Sym.eval]

end

end

end X86.Pilot.FvPOwn
