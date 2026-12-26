module

public import ProverAsm.Heavy
public import ProverAsm.Runtime.LibcWitness.OneWorker
public import ProverAsm.Runtime.LibcWitness.SiteOpen
public import ProverAsm.Runtime.LibcWitness.SiteWait
public import ProverAsm.Runtime.Hole

open Kraken.X64 (Operation)

/-!
# `drain` meets its contract on the pool's machine

`drain_spec`: on the witness's host, `drain` meets `DrainSpecMachine` for every job that is safe on the machine, with every
number of workers, blocks of thread-local storage, scratch lines, end and invariant that the contract quantifies over.

With the counter `c` at or above the task count `n`, `drain` returns at once, having made no claim: the machine's end
holds of the entry's memory (`machine_none`). Below it, `drain` loads the job's environment, its vtable and the trampoline
(the vtable's `call` slot), takes 8 bytes of stack and calls the trampoline (`call_rax`, stepped by Kraken's semantics:
the target is no label) on the range `[c, n)` as worker `0`. The machine with that one claim runs on the host
(`machine_run`), so the call returns in a memory that meets the job's end, or stops. `drain`'s return address is a byte
that no claim may write, so `drain` returns to its caller.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

section
variable [Host] {k : Nat}

/-- A call site of a contract that may stop, as `Spec.apply`. -/
theorem SpecOrStop.apply {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : SpecOrStop entry P Q) {s : MachineState}
    (hpc : s.pc = entry) (hP : P s.data) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf s.data ∧
      rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) ∨ AtStop st) s := by
  obtain ⟨m, pc⟩ := s
  subst hpc
  exact h m hP

/-- `callq *%rax`, one step of Kraken's semantics: to the address in RAX, the return address pushed. -/
theorem call_rax {j : Nat} (hk : drt.IsInfixAt Host.prog j) (s : MachineData) (hm : Mapped s.dmem (rspOf s - 8#64) 8)
    {post : MachineState → Prop}
    (h : ∀ m0 : MachineData, rspOf m0 = rspOf s - 8#64 → (∀ r, r ≠ .rsp → reg m0 r = reg s r) → m0.df = s.df →
      Fr (InRange (rspOf s - 8#64) 8) s.dmem m0.dmem → retOf m0 = Host.addrOf (j + 1) →
      post ⟨m0, Int64.ofBitVec (s.regs.get64 .rax)⟩) :
    Eventually (step1 Host.exe) post ⟨s, Host.addrOf j⟩ := by
  apply Host.eventually_of_interp (p := []) hk
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp, Kraken.Effects.All]
  rw [get_low, low_W64]
  unfold MachineData.store
  rw [Kraken.Effects.All_require_write_access]
  have hb : (Width.W64.bytesv : BitVec 64) = 8#64 := by decide
  have h8 : Width.W64.bytes = 8 := rfl
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (loadInt_isSome_of_get? s.dmem (rspOf s - 8#64) 8 hm)
  rw [hb, h8]
  dsimp only
  rw [show Mem.loadInt s.dmem (s.regs.get64 .rsp - 8#64) 8 = some i from hi]
  refine h _ ?_ (fun r hr => ?_) rfl ⟨fun p hp => ?_, fun p hp => isSome_storeInt _ _ (by decide) hp⟩ ?_
  · show (s.regs.set64 .rsp (s.regs.get64 .rsp - 8#64)).get64 .rsp = _
    exact get64_set64_self _ _ _
  · exact get64_set64_ne _ _ (Ne.symm hr)
  · exact get?_storeInt_out _ (by decide) (Nat.le_of_not_lt hp)
  · let x : BitVec 64 := (Host.addrOf (j + 1)).toBitVec
    refine (retOf_of_loadInt (x := x) ?_).trans (Int64.ofBitVec_toBitVec _)
    refine (congrArg (fun a => Mem.loadInt (Mem.storeInt s.dmem (rspOf s - 8#64) 8 x.toInt) a 8)
      (by
        show (s.regs.set64 .rsp (s.regs.get64 .rsp - 8#64)).get64 .rsp = _
        exact get64_set64_self _ _ _)).trans ?_
    refine (loadInt_of_get? _ _ 8 (fun i => byteOf x (0 + i)) fun i hi => ?_).trans ?_
    · have e : (rspOf s - 8#64 + BitVec.ofNat 64 i - (rspOf s - 8#64)).toNat = i := by bv_omega
      have h1 := get?_storeInt s.dmem (rspOf s - 8#64) (rspOf s - 8#64 + BitVec.ofNat 64 i) 8 x.toInt (Nat.le_refl _)
      rw [e, ite_eq_left hi] at h1
      have h2 := toBytes_setWidth x 8 i hi
      rw [show x.setWidth (8 * 8) = x from BitVec.setWidth_eq _] at h2
      rw [Nat.zero_add, ← h2, ← h1]
      rfl
    · rw [ofBytes_byteOf]
      have := x.isLt
      congr 2
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      omega

/-- **`drain`'s run up to its claim**: with no task left, at its `retq`; else at its call of the trampoline, 8 bytes below the
entry's stack pointer, the trampoline's arguments in place and memory as at the entry. -/
theorem drain_head (hp : NativeRustcX64.Placed libc k) (hdf : DfKept) {S T : Nat} {job : Job} {cell : BitVec 64} {c w0 : Nat} {m : MachineData}
    (hpre : DrainPre S T job cell c w0 m) :
    Eventually (step1 Host.exe) (fun st => st.data.df = false ∧ st.data.dmem = m.dmem ∧ Saved m st.data ∧
      ((st.pc = Host.addrOf (k + off 55) ∧ reg st.data .rsp = rspOf m ∧ job.tasks ≤ c) ∨
      (st.pc = Host.addrOf (k + off 65) ∧ reg st.data .rsp = rspOf m - 8#64 ∧ c < job.tasks ∧
        reg st.data .rax = job.entry.toBitVec ∧ reg st.data .rdi = job.data ∧
        (reg st.data .rsi).toNat = c ∧ (reg st.data .rdx).toNat = job.tasks)))
      ⟨m, Kraken.label! drainLabel⟩ := by
  obtain ⟨-, -, -, hnwP, hc, ⟨-, hjd, hjv, hjt, hje, hnwV⟩, -, -, hdf0⟩ := hpre
  have hP : (reg m .rdi).toNat + 640 ≤ 2 ^ 64 := hnwP
  have hV : job.vtable.toNat + 48 ≤ 2 ^ 64 := hnwV
  have hcl : c < 2 ^ 64 := by rw [← hc.2]; exact wordOf_lt _ _
  have htl : job.tasks < 2 ^ 64 := by rw [← hjt.2]; exact wordOf_lt _ _
  rw [show Kraken.label! drainLabel = Host.addrOf (k + off 51) from lbl hp rfl]
  suffices hpre' : Eventually (step1 Host.exe) (fun st => st.data.dmem = m.dmem ∧ Saved m st.data ∧
      ((st.pc = Host.addrOf (k + off 55) ∧ reg st.data .rsp = rspOf m ∧ job.tasks ≤ c) ∨
      (st.pc = Host.addrOf (k + off 65) ∧ reg st.data .rsp = rspOf m - 8#64 ∧ c < job.tasks ∧
        reg st.data .rax = job.entry.toBitVec ∧ reg st.data .rdi = job.data ∧
        (reg st.data .rsi).toNat = c ∧ (reg st.data .rdx).toNat = job.tasks))) ⟨m, Host.addrOf (k + off 51)⟩ from
    (hpre'.dfKept hdf).mono fun _ ⟨h, hd⟩ => ⟨hd.trans hdf0, h⟩
  -- `dr0`: the counter and the task count.
  have hp128 : (reg m .rdi + 128#64).toNat = (reg m .rdi).toNat + 128 := toNat_add_ofNat _ _ (by omega)
  have hp512 : (reg m .rdi + 512#64).toNat = (reg m .rdi).toNat + 512 := toNat_add_ofNat _ _ (by omega)
  have hjob : Mapped m.dmem (reg m .rdi + 512#64) 24 := fun i hi => by
    rw [addr_add]
    by_cases h8 : i < 8
    · have := hjd.1 i h8
      rwa [show BitVec.ofNat 64 poolJob = 512#64 from rfl, addr_add] at this
    by_cases h16 : i < 16
    · have := hjv.1 (i - 8) (by omega)
      rwa [show BitVec.ofNat 64 (poolJob + 8) = 520#64 from rfl, addr_add,
        show 520 + (i - 8) = 512 + i by omega] at this
    · have := hjt.1 (i - 16) (by omega)
      rwa [show BitVec.ofNat 64 (poolJob + 16) = 528#64 from rfl, addr_add,
        show 528 + (i - 16) = 512 + i by omega] at this
  let env0 := Env.ofMachine m [(reg m .rdi + 128#64, 8), (reg m .rdi + 512#64, 24)]
  have hwf0 : env0.WF := by
    refine Env.wf_of ⟨⟨hc.1, ?_⟩, ⟨hjob, ?_⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
    · show (reg m .rdi + 128#64).toNat + 8 ≤ 2 ^ 64
      rw [hp128]; omega
    · show (reg m .rdi + 512#64).toNat + 24 ≤ 2 ^ 64
      rw [hp512]; omega
    · show (reg m .rdi + 128#64).toNat + 8 ≤ (reg m .rdi + 512#64).toNat ∨ _
      rw [hp128, hp512]; omega
  have hm0 : Match env0 sDr0 m := match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial
    ⟨by simp [Sym.eval, BinOp.apply, Env.base_ofMachine_eq],
     by simp [Sym.eval, BinOp.apply, Env.base_ofMachine_eq, BitVec.add_assoc], trivial⟩
  refine exec_then (blk hp rfl (by simp [dr0])) e_dr0 hwf0 (fun _ h => nomatch h) hm0
    fun st1 hm1 hpc1 => ?_
  have hlc : env0.load 0 0 8 = BitVec.ofNat 64 c := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero]
    exact hc)
  have hlt : env0.load 1 16 8 = BitVec.ofNat 64 job.tasks := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, addr_add]
    exact hjt)
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq hwf0 rfl
  have hs1 : Saved m st1.data := Match.saved hm0 hm1 hwf0 rfl (by decide)
  have hsp1 : reg st1.data .rsp = rspOf m := Match.reg_eq hm0 hm1 rfl rfl
  have hdi1 : reg st1.data .rdi = reg m .rdi := Match.reg_eq hm0 hm1 rfl rfl
  have hsi1 : (reg st1.data .rsi).toNat = c := by
    show (st1.data.regs.get64 .rsi).toNat = _
    rw [hm1.regs .rsi _ rfl]
    show (env0.load 0 0 8).toNat = _
    rw [hlc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl]
  have hdx1 : (reg st1.data .rdx).toNat = job.tasks := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [hm1.regs .rdx _ rfl]
    show (env0.load 1 16 8).toNat = _
    rw [hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl]
  have hpc1 := pc_cond (P := job.tasks ≤ c) hpc1 (by
    simp [SBool.eval, Sym.eval, CmpOp.apply, BitVec.ult, hlc, hlt, Nat.mod_eq_of_lt hcl,
      Nat.mod_eq_of_lt htl]
    rw [Bool.eq_iff_iff]
    simp)
  by_cases hge : job.tasks ≤ c
  · rw [ite_eq_left hge, lbl hp (i := 55) rfl] at hpc1
    exact .done _ ⟨hd1, hs1, .inl ⟨hpc1, hsp1, hge⟩⟩
  rw [ite_eq_right hge, nxt (i := 51) rfl] at hpc1
  have hlt' : c < job.tasks := by omega
  -- `dr1`: the environment and the vtable.
  let env1 := Env.ofMachine st1.data [(reg m .rdi + 512#64, 24)]
  have hwf1 : env1.WF := Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hd1]; exact hjob,
    by show (reg m .rdi + 512#64).toNat + 24 ≤ 2 ^ 64; rw [hp512]; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm1' : Match env1 sDr1 st1.data := match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial
    ⟨by simp [Sym.eval, BinOp.apply, Env.base_ofMachine_eq, hdi1, BitVec.add_assoc],
     by simp [Sym.eval, BinOp.apply, Env.base_ofMachine_eq, hdi1], trivial⟩
  refine exec_at (blk hp rfl (by simp [dr1])) e_dr1 hwf1 (fun _ h => nomatch h) hpc1 hm1'
    fun st2 hm2 hpc2 => ?_
  simp only [PcOk] at hpc2
  rw [nxt (i := 52) rfl] at hpc2
  have hd2 : st2.data.dmem = m.dmem := (hm2.dmem_eq hwf1 rfl).trans hd1
  have hs2 : Saved m st2.data := hs1.trans (Match.saved hm1' hm2 hwf1 rfl (by decide))
  have hsp2 : reg st2.data .rsp = rspOf m := (Match.reg_eq hm1' hm2 rfl rfl).trans hsp1
  have hsi2 : (reg st2.data .rsi).toNat = c := by
    show (st2.data.regs.get64 .rsi).toNat = _
    rw [Match.reg_eq (r := .rsi) hm1' hm2 rfl rfl]; exact hsi1
  have hdx2 : (reg st2.data .rdx).toNat = job.tasks := by
    show (st2.data.regs.get64 .rdx).toNat = _
    rw [Match.reg_eq (r := .rdx) hm1' hm2 rfl rfl]; exact hdx1
  have hdi2 : reg st2.data .rdi = job.data := by
    show st2.data.regs.get64 .rdi = _
    rw [hm2.regs .rdi _ rfl]
    show env1.load 0 0 8 = _
    rw [load_of_wordAt (by
      rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero, hd1]
      exact hjd), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hax2 : reg st2.data .rax = job.vtable := by
    show st2.data.regs.get64 .rax = _
    rw [hm2.regs .rax _ rfl]
    show env1.load 0 8 8 = _
    rw [load_of_wordAt (by
      rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, addr_add, hd1]
      exact hjv), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- `dr2`: the trampoline.
  let env2 := Env.ofMachine st2.data [(job.vtable + 40#64, 8)]
  have hwf2 : env2.WF := Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hd2]; exact hje.1,
    by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm2' : Match env2 sDr2 st2.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨by
      simp [Sym.eval, Env.base_ofMachine_eq]
      rw [show st2.data.regs.get64 .rax = job.vtable from hax2]
      bv_omega, trivial⟩
    trivial trivial trivial
  refine exec_at (blk hp rfl (by simp [dr2])) e_dr2 hwf2 (fun _ h => nomatch h) hpc2 hm2'
    fun st3 hm3 hpc3 => ?_
  simp only [PcOk] at hpc3
  rw [nxt (i := 53) rfl] at hpc3
  have hax3 : reg st3.data .rax = job.entry.toBitVec := by
    show st3.data.regs.get64 .rax = _
    rw [hm3.regs .rax _ rfl]
    show env2.load 0 0 8 = _
    rw [load_of_wordAt (by
      rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero, hd2]
      exact hje), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hd3 : st3.data.dmem = m.dmem := (hm3.dmem_eq hwf2 rfl).trans hd2
  have hs3 : Saved m st3.data := hs2.trans (Match.saved hm2' hm3 hwf2 rfl (by decide))
  -- `drj` and `drc`: `drain`'s frame.
  refine run0 hp (i := 54) rfl (by simp [drj]) e_drj (fun _ h => nomatch h) hpc3 fun st4 hm4 hpc4 => ?_
  simp only [PcOk] at hpc4
  rw [lbl hp (i := 64) rfl] at hpc4
  refine run0 hp (i := 64) rfl (by simp [drc]) e_drc (fun _ h => nomatch h) hpc4 fun st5 hm5 hpc5 => ?_
  simp only [PcOk] at hpc5
  refine .done _ ⟨(hm5.dmem_eq (Env.wf_nil _) rfl).trans ((hm4.dmem_eq (Env.wf_nil _) rfl).trans hd3),
    hs3.trans ((Match.saved (match_nil _) hm4 (Env.wf_nil _) rfl (by decide)).trans
      (Match.saved (match_nil _) hm5 (Env.wf_nil _) rfl (by decide))), .inr ⟨hpc5, ?_, hlt', ?_, ?_, ?_, ?_⟩⟩
  · show st5.data.regs.get64 .rsp = _
    rw [hm5.regs .rsp _ rfl]
    have : st4.data.regs.get64 .rsp = rspOf m := (Match.reg_eq (r := .rsp) (match_nil _) hm4 rfl rfl).trans
      ((Match.reg_eq hm2' hm3 rfl rfl).trans hsp2)
    simp [Sym.eval, BinOp.apply, this]
  · exact (Match.reg_eq (match_nil _) hm5 rfl rfl).trans ((Match.reg_eq (match_nil _) hm4 rfl rfl).trans hax3)
  · exact (Match.reg_eq (match_nil _) hm5 rfl rfl).trans ((Match.reg_eq (match_nil _) hm4 rfl rfl).trans
      ((Match.reg_eq hm2' hm3 rfl rfl).trans hdi2))
  · rw [show reg st5.data .rsi = reg st2.data .rsi from (Match.reg_eq (match_nil _) hm5 rfl rfl).trans
      ((Match.reg_eq (match_nil _) hm4 rfl rfl).trans (Match.reg_eq hm2' hm3 rfl rfl))]
    exact hsi2
  · rw [show reg st5.data .rdx = reg st2.data .rdx from (Match.reg_eq (match_nil _) hm5 rfl rfl).trans
      ((Match.reg_eq (match_nil _) hm4 rfl rfl).trans (Match.reg_eq hm2' hm3 rfl rfl))]
    exact hdx2

omit [Host] in
/-- The return address of `drain`'s call is on `drain`'s scratch stack. -/
theorem slot_scratch {S : Nat} {m : MachineData} {q : BitVec 64}
    (hq : InRange (rspOf m - 16#64) 8 q) : scratch m (S + drainFrame) q := by
  unfold scratch InRange drainFrame at *
  bv_omega

omit [Host] in
/-- The callee's stack below `drain`'s frame is on `drain`'s scratch stack. -/
theorem callee_scratch {S : Nat} {m m0 : MachineData} (hr : rspOf m0 = rspOf m - 16#64) {q : BitVec 64} (hq : scratchRet m0 S q) : scratch m (S + drainFrame) q := by
  unfold scratchRet scratch InRange drainFrame at *
  rw [hr] at hq
  bv_omega

omit [Host] in
/-- `drain`'s return address is off its scratch stack. -/
theorem ret_off_scratch {n : Nat} {m : MachineData} (h1 : n ≤ (rspOf m).toNat)
    (h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64) {q : BitVec 64} (hq : InRange (rspOf m) 8 q) : ¬ scratch m n q := by
  have e : (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  unfold scratch
  rw [inRange_iff (by rw [e]; omega), e]
  rw [inRange_iff h2] at hq
  omega

/-- **`drain`'s call of the trampoline**, from `drain`'s entry `m` to the trampoline's `m0`. -/
structure Called (k : Nat) (job : Job) (c : Nat) (m m0 : MachineData) : Prop where
  rsp : rspOf m0 = rspOf m - 16#64
  rdi : reg m0 .rdi = job.data
  rsi : (reg m0 .rsi).toNat = c
  rdx : (reg m0 .rdx).toNat = job.tasks
  df : m0.df = false
  saved : ∀ g, calleeSaved g = true → m0.regs.get64 g = m.regs.get64 g
  same : SameOutside m.dmem m0.dmem (InRange (rspOf m - 16#64) 8)
  kept : Kept m.dmem m0.dmem
  ret : retOf m0 = Host.addrOf (k + off 65 + 1)

/-- **`drain` around its one claim**: the claim's run from the trampoline's entry to its return, in a memory that meets `E`
and has `drain`'s return address, or to a state of `Stp`, gives `drain`'s run to its own return, or to `Stp`. -/
theorem drain_call (hp : NativeRustcX64.Placed libc k) (hdf : DfKept) {S T : Nat} {job : Job} {cell : BitVec 64} {c w0 : Nat}
    {m : MachineData} (hpre : DrainPre S T job cell c w0 m) (hlt : c < job.tasks) {E : DataMem → Prop}
    {Stp : MachineState → Prop}
    (h : ∀ m0, Called k job c m m0 → Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧
      rspOf st.data = rspOf m0 + 8#64 ∧ (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧
      st.data.df = false ∧ E st.data.dmem ∧
      ∀ q, InRange (rspOf m) 8 q → st.data.dmem.get? q = m.dmem.get? q) ∨ Stp st) ⟨m0, job.entry⟩) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ E st.data.dmem ∧
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g) ∧ st.data.df = false) ∨ Stp st)
      ⟨m, Kraken.label! drainLabel⟩ := by
  have hstk := hpre.1
  have hstk1 := hstk.1
  refine (drain_head hp hdf hpre).bind fun st ⟨hdf1, hd1, hsv1, hst⟩ => ?_
  rcases hst with ⟨-, -, hge⟩ | ⟨hpc, hsp, -, hax, hdi, hsi, hdx⟩
  · omega
  obtain ⟨d, pc⟩ := st
  dsimp only at hdf1 hd1 hsv1 hpc hsp hax hdi hsi hdx
  subst hpc
  have hsp' : rspOf d - 8#64 = rspOf m - 16#64 := by
    rw [show rspOf d = rspOf m - 8#64 from hsp]
    bv_omega
  refine (call_rax (blk hp (i := 65) rfl (by simp [drt])) d (fun i hi => ?_)
    (post := fun st ↦ ∃ m0, st = ⟨m0, job.entry⟩ ∧ Called k job c m m0) fun m0 h1 h2 h3 h4 h5 =>
      ⟨m0, ?_, h1.trans hsp', (h2 .rdi (by decide)).trans hdi, by rw [h2 .rsi (by decide)]; exact hsi,
        by rw [h2 .rdx (by decide)]; exact hdx, h3.trans hdf1, fun g hg => ?_, by rw [← hsp', ← hd1]; exact h4.1,
        by rw [← hd1]; exact h4.2, h5⟩).bind ?_
  · rw [hd1, hsp']
    exact mapped_of_scratchRet hstk (scratch_scratchRet (slot_scratch (inRange_ofNat hi (by decide))))
  · rw [show d.regs.get64 .rax = job.entry.toBitVec from hax, Int64.ofBitVec_toBitVec]
  · exact (h2 g (by rintro rfl; cases hg)).trans (hsv1.1 g hg)
  rintro st ⟨m0, rfl, hc⟩
  refine (h m0 hc).bind fun st he => ?_
  rcases he with ⟨e1, e2, e3, e4, e5, e6⟩ | he
  rotate_left
  · exact .done _ (.inr he)
  have hpc1 : st.pc = Host.addrOf (k + off 66) := by
    rw [e1, hc.ret]
    exact nxt (i := 65) (b := drt) rfl
  refine Eventually.mono (Eventually.dfKept hdf (Q := fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
    st'.data.dmem = st.data.dmem ∧ Saved st.data st'.data) ?_) fun st' ⟨⟨g1, g2, g3, g5⟩, g6⟩ =>
      .inl ⟨g1, g2, by rw [g3]; exact e5, fun g hg => (g5.1 g hg).trans ((e3 g hg).trans (hc.saved g hg)), g6.trans e4⟩
  refine run0 hp (i := 66) rfl (by simp [dra]) e_dra (fun _ h => nomatch h) hpc1 fun st2 hm2 hpc2 => ?_
  simp only [PcOk] at hpc2
  have hd2 := hm2.dmem_eq (Env.wf_nil _) rfl
  refine (ret1 hp (i := 67) rfl (by simp [drr]) e_drr rfl rfl rfl (by decide) hpc2 (stackOk_zero hstk) ?_ fun i hi => ?_).mono
    fun st' ⟨g1, g2, g3, _, g5⟩ => ⟨g1, g2, g3.trans hd2,
      (Match.saved (match_nil _) hm2 (Env.wf_nil _) rfl (by decide)).trans g5⟩
  · show st2.data.regs.get64 .rsp = _
    rw [hm2.regs .rsp _ rfl]
    have : st.data.regs.get64 .rsp = rspOf m - 8#64 := e2.trans (by rw [hc.rsp]; bv_omega)
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, this]
    exact (BitVec.add_comm _ _).trans (BitVec.sub_add_cancel _ _)
  · rw [hd2]
    exact e6 _ (inRange_ofNat hi (by decide))

omit [Host] in
/-- A block a worker holds is one of its scratch's. -/
theorem inScratch_of_lineTok {cell : BitVec 64} {line : BitVec 64 × Nat} {q : BitVec 64} (h : InWords (lineTok line) q) :
    InScratch cell line q := by
  obtain ⟨b, hb, hq⟩ := h
  unfold lineTok at hb
  split at hb
  · obtain rfl := List.mem_singleton.mp hb
    exact .inr hq
  · cases hb

/-- **What each worker has for itself is mapped and is not the runtime's**, by the premises of `DrainSpecMachine`, when all claims run on
the running thread's own stack: `drain`'s stack and return address, the workers' numbers, the counter, the parker words, the site's slots and the
pool's counts; and what a claim keeps is off `drain`'s stack and off what a worker's start writes. -/
theorem entry_local {D : Disp} (hT : 0 < D.T) (hstk : StackOk D.m (D.S + drainFrame))
    (P : PoolThere D.S D.T D.tbs D.off D.cell D.σ D.lines D.job D.wp D.m)
    (hown : ∀ w q, D.Stk w q → scratch D.m (D.S + drainFrame) q) {c w0 : Nat}
    (hc : WordAt D.m.dmem (reg D.m .rdi + BitVec.ofNat 64 poolCounter) 8 c) (hcell : WordAt D.m.dmem D.cell 8 w0)
    (hoff : ∀ p, scratchRet D.m (D.S + drainFrame) p → OffRt D.σ D.T D.tbs D.off D.lines p)
    (hidA : ∀ w, D.idAt w = D.tbs w + addrOf workerIdDtpoffLabel)
    (hsl : D.SlotsOk) (hco : ∀ q, Counts (reg D.m .rdi) q → (D.m.dmem.get? q).isSome) :
    (∀ q, D.Local q ∨ Kp D q → (D.m.dmem.get? q).isSome ∧ ¬ D.σ.own q ∧ ¬ InWords (lineTok (D.lines 0)) q) ∧
      ∀ q, Kp D q → ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ StartMem D.σ D.T D.tbs q := by
  have hoffT : ∀ q, OffRt D.σ D.T D.tbs D.off D.lines q → ¬ D.σ.own q ∧ ¬ InWords (lineTok (D.lines 0)) q := fun q hq =>
    ⟨hq.1, fun h => hq.2.2 0 hT (inScratch_of_lineTok h)⟩
  have hst : ∀ q, scratchRet D.m (D.S + drainFrame) q →
      (D.m.dmem.get? q).isSome ∧ ¬ D.σ.own q ∧ ¬ InWords (lineTok (D.lines 0)) q :=
    fun q hq => ⟨mapped_of_scratchRet hstk hq, hoffT q (hoff q hq)⟩
  have hpool : ∀ q, InRange (reg D.m .rdi) poolBytes q → PoolMem (reg D.m .rdi) D.wp D.T D.m.dmem q := fun q h => ⟨P.two, .inl h⟩
  have hlate := P.late P.two
  have hid : ∀ q, D.Id q →
      ((D.m.dmem.get? q).isSome ∧ ¬ D.σ.own q ∧ ¬ InWords (lineTok (D.lines 0)) q) ∧ ¬ scratchRet D.m (D.S + drainFrame) q ∧
        ¬ StartMem D.σ D.T D.tbs q := by
    rintro q (hq | ⟨-, w, hw, hq⟩)
    · have hs : DispatchStatics D.cell q := .inr (.inr hq)
      obtain ⟨h1, h2⟩ := P.far q (.inr (.inl hs))
      exact ⟨⟨hcell.1.isSome_of_inRange hq, hoffT q h1⟩, h2, fun h => (hlate q (.inl h)).2.2.1 hs⟩
    · rw [hidA] at hq
      obtain ⟨h1, h2, h3, -⟩ := P.ids w hw q hq
      exact ⟨⟨h2, hoffT q h1⟩, h3, fun h => (P.start P.two).2.1.1 q h w hw hq⟩
  have hcnt : ∀ q, Counts (reg D.m .rdi) q → OffRt D.σ D.T D.tbs D.off D.lines q ∧ ¬ scratchRet D.m (D.S + drainFrame) q := fun q h =>
    P.far q (.inl (hpool q (counts_pool h)))
  refine ⟨?_, ?_⟩
  · rintro q (((⟨w, -, hq⟩ | hq) | hq | hq | ⟨i, h0, hi, hw, hq⟩) | (hq | hq | hq | hq))
    · exact hst q (scratch_scratchRet (hown w q hq))
    · exact hst q (scratch_scratchRet hq)
    · exact (hid q hq).1
    · exact ⟨hc.1.isSome_of_inRange hq, hoffT q (P.far q (.inl (hpool q (ctr_pool hq)))).1⟩
    · have hs : StartMem D.σ D.T D.tbs q := .inl ⟨i, h0, hi, .inl ((P.live.2.2.2 i h0 hi).2.2 hw ▸ prk_rec hq)⟩
      exact ⟨(P.start P.two).1 q (.inl hs), hoffT q (P.far q (.inr (.inr (.inr (.inl (.inl hs)))))).1⟩
    · exact (hid q hq).1
    · obtain ⟨i, hi, rfl⟩ := InRange.offset hq
      exact hst _ (slot_scratchRet hstk hi)
    · obtain ⟨h1, -, -, -, h2, -⟩ := hsl q (.inl hq)
      exact ⟨h1, hoffT q h2⟩
    · exact ⟨hco q hq, hoffT q (hcnt q hq).1⟩
  · rintro q (hq | hq | hq | hq)
    · exact ⟨fun hs => (hid q hq).2.1 (scratch_scratchRet hs), (hid q hq).2.2⟩
    · refine ⟨ret_off_scratch hstk.1 hstk.2.1 hq, fun hs => ?_⟩
      obtain ⟨i, hi, rfl⟩ := InRange.offset hq
      exact (P.far _ (.inr (.inr (.inr (.inl (.inl hs)))))).2 (slot_scratchRet hstk hi)
    · obtain ⟨-, h1, -, h2, -⟩ := hsl q (.inl hq)
      exact ⟨fun hs => h1 (scratch_scratchRet hs), fun hs => h2 (.inr (.inr (.inr (.inr ⟨P.two, hs⟩))))⟩
    · exact ⟨fun hs => (hcnt q hq).2 (scratch_scratchRet hs), fun hs => (hlate q (.inl hs)).1 (counts_pool hq)⟩

omit [Host] in
/-- **The running thread's own stack is a legal place for every claim** (`Placed`). -/
theorem placed_own {S T : Nat} {σ : RtState} {m : MachineData} (hstk : StackOk m (S + drainFrame))
    (ha : (rspOf m).toNat % 16 = 8) : Placed S T (fun _ ↦ rspOf m - 16#64) σ m m.dmem ∧
      ∀ q, InRange (rspOf m - 16#64 - BitVec.ofNat 64 S) (S + 8) q → scratch m (S + drainFrame) q := by
  have h1 : ∀ q, InRange (rspOf m - 16#64 - BitVec.ofNat 64 S) (S + 8) q → scratch m (S + drainFrame) q := by
    intro q hq
    have hs := hstk.1
    have := hstk.2.1
    unfold scratch
    unfold InRange drainFrame at *
    have := (rspOf m).isLt
    bv_omega
  have h2 := hstk.1
  have h3 := hstk.2.1
  unfold drainFrame at h2
  refine ⟨⟨fun w _ => ⟨?_, ?_, ?_⟩, fun w _ q hq => ⟨mapped_of_scratchRet hstk (scratch_scratchRet (h1 q hq)), .inl (h1 q hq)⟩,
    fun _ _ => rfl⟩, h1⟩ <;> bv_omega

/-- `drain`'s entry in another memory: the same bytes off `R`, and `drain`'s inputs off `R`. -/
theorem DrainPre.congr {S T : Nat} {job : Job} {cell : BitVec 64} {c w0 : Nat} {m x : MachineData} (h : DrainPre S T job cell c w0 m)
    (hr : rspOf x = rspOf m) (hdi : reg x .rdi = reg m .rdi) (hdf : x.df = false) (hk : Kept m.dmem x.dmem)
    (he : ∀ q, InRange (reg m .rdi) poolBytes q ∨ DispatchStatics cell q ∨ InRange (job.vtable + BitVec.ofNat 64 vtableCall) 8 q →
      x.dmem.get? q = m.dmem.get? q) : DrainPre S T job cell c w0 x := by
  obtain ⟨h1, h2, ⟨a, b, t1, t2, t3, t4⟩, h4, h5, ⟨j1, j2, j3, j4, j5, j6⟩, h7, h8, -⟩ := h
  have hp : ∀ {k v : Nat}, k + 8 ≤ poolBytes → WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 k) 8 v →
      WordAt x.dmem (reg m .rdi + BitVec.ofNat 64 k) 8 v := fun hk hw => hw.of_agree fun i hi => he _ (.inl (by
    rw [addr_two]; exact inRange_ofNat (by omega) (by decide)))
  have ht : ∀ {k n v : Nat}, k + n ≤ topoBytes → WordAt m.dmem (addrOf topologyLabel + BitVec.ofNat 64 k) n v →
      WordAt x.dmem (addrOf topologyLabel + BitVec.ofNat 64 k) n v := fun hk hw => hw.of_agree fun i hi => he _ (.inr (.inl (.inl (by
    rw [addr_two]; exact inRange_ofNat (by omega) (by decide)))))
  refine ⟨⟨by rw [hr]; exact h1.1, by rw [hr]; exact h1.2.1, fun i hi => by rw [hr]; exact hk _ (h1.2.2 i hi)⟩, by rw [hr]; exact h2,
    ⟨a, b, ?_, ht (k := 8) (by decide) t2, ht (k := 16) (by decide) t3, t4⟩, by rw [hdi]; exact h4, by rw [hdi]; exact hp (by decide) h5,
    ⟨j1, by rw [hdi]; exact hp (by decide) j2, by rw [hdi]; exact hp (by decide) j3, by rw [hdi]; exact hp (by decide) j4,
      j5.of_agree fun i hi => he _ (.inr (.inr (inRange_ofNat hi (by decide)))), j6⟩,
    h7.of_agree fun i hi => he _ (.inr (.inl (.inr (.inr (inRange_ofNat hi (by decide)))))), h8, hdf⟩
  have := ht (k := 0) (n := 8) (v := a) (by decide) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact t1)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- **`drain` meets its contract on the pool's machine**, for every job that is safe on it. The site runs from the opening to the call
(`open_run`). With no task left `drain` returns; else it makes one claim of all the tasks on its own stack. Then the site's wait ends, as no worker joined. -/
theorem drain_spec (hp : NativeRustcX64.Placed libc k) {B S : Nat} {cell : BitVec 64} {dtpoff : Nat}
    {Op : MachineData → MachineData → Prop} (L : LibOk (wrt B) (BitVec.ofNat 64 tlsBase) Op) : DrainSpecMachine (wrt B) S cell dtpoff := by
  rintro T job c σ tbs lines Post slot out priv J I stop μ wp o m hpre hce hrt htls - hoff P - hen hex hqo hq - hsafe
  obtain rfl : BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp := by
    rw [P.array.1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  generalize hwp : BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp at *
  obtain ⟨hstk, halign, -, -, hc, -, hcell, -, -⟩ := id hpre
  have hT : 0 < T := by have := P.two; omega
  have hstk1 := hstk.1
  -- The runtime's memory names the dispatcher's block.
  have htb : tbs 0 = BitVec.ofNat 64 tlsBase := by
    obtain ⟨h, hi⟩ := hrt.1
    rw [← (htls 0 hT).2.2.2.2.1, hi.tls0]
  obtain ⟨hpl, hown⟩ := placed_own (T := T) (σ := σ) hstk halign
  obtain ⟨hsl, X, Inv, fp, hs⟩ := hsafe _ _ hpl
  have hcm : ∀ q, Counts (reg m .rdi) q → (m.dmem.get? q).isSome := fun q h =>
    h.elim hen.1.isSome_of_inRange hex.1.isSome_of_inRange
  have hDwp : Disp.wp ⟨wrt B, S, T, tbs, dtpoff, job, cell, σ, lines, c, m, fun _ ↦ rspOf m - 16#64, m.dmem, fun w ↦ tbs w + addrOf workerIdDtpoffLabel,
      WorkerIdsOk S T tbs dtpoff cell σ lines m, slot, priv, stop⟩ = wp := hwp
  obtain ⟨hloc, hkps⟩ := entry_local (D := ⟨wrt B, S, T, tbs, dtpoff, job, cell, σ, lines, c, m, _, _, _, _, slot, priv, stop⟩) hT hstk
    (by rw [hDwp]; exact P) (fun _ => hown) hc hcell hoff (fun _ => rfl) hsl hcm
  have hpv : ∀ q, priv q → ¬ InRange (reg m .rdi) poolBytes q ∧ ¬ InRange wp (workerBytes * T) q := fun q h => by
    have hb := (hsl q (.inr h)).2.2.2.1
    exact ⟨fun h' => hb (.inl h'), fun h' => hb (.inr (.inl (by rw [hDwp]; exact ⟨P.two, .inr (.inl h')⟩)))⟩
  refine (open_run L.prog L.futexWake hstk hrt P hpv hqo).bind fun st0 hop => ?_
  have hdf0 := (hqo.last st0 hop.j hop.pc hop.rsp hop.rdi).1
  have hret0 : ∀ q, InRange (rspOf m) 8 q → st0.data.dmem.get? q = m.dmem.get? q := fun q h =>
    (hqo.last st0 hop.j hop.pc hop.rsp hop.rdi).2 q (.inr (.inl h))
  have hE : ∀ q, ¬ scratch m (S + drainFrame) q → ¬ StartMem σ T tbs q → st0.data.dmem.get? q = m.dmem.get? q := fun q h1 h2 =>
    hop.eq hqo hen hstk h1 fun h => h2 (prk_start P hqo.woken h)
  have hK0 : Kept m.dmem st0.data.dmem := fun q h => hop.kept q (hqo.mapped q h)
  have hJ0 := hop.j
  have hpc0 := hop.pc
  have hr0 : rspOf st0.data = rspOf m := hop.rsp
  have hdi0 : reg st0.data .rdi = reg m .rdi := hop.rdi
  -- A parker word of a worker that had started is one that each worker has for itself.
  have hLoc : ∀ q, ¬ Disp.Local ⟨wrt B, S, T, tbs, dtpoff, job, cell, σ, lines, c, m, fun _ ↦ rspOf m - 16#64, m.dmem, fun w ↦ tbs w + addrOf workerIdDtpoffLabel,
      WorkerIdsOk S T tbs dtpoff cell σ lines m, slot, priv, stop⟩ q → st0.data.dmem.get? q = m.dmem.get? q := fun q hn =>
    hop.eq hqo hen hstk (fun h => hn (.inl (.inr h))) fun ⟨i, h0, hi, hw, h⟩ => hn (.inr (.inr (.inr ⟨i, h0, hi, by
      obtain ⟨harr, -⟩ := site_off hrt P hpv hqo.woken
      obtain ⟨e1, e2⟩ := started_congr (d := o.data.dmem) (d' := m.dmem)
        (Nat.le_of_lt (Nat.lt_of_lt_of_le (hrt.2.1.2.2 _ P.live.2.1).2.2.2.1 (by decide)))
        (fun q hq => hqo.same q (fun h => (harr q hq).1 (.inl h)) (fun h => (harr q hq).1 (.inr (.inl h))) (fun h => (harr q hq).1 (.inr (.inr (.inl h))))
          (harr q hq).2 fun i h0 hi hw h => (harr q hq).1 (.inr (.inr (.inr ⟨i, h0, hi, hw, h⟩)))) hi
      rw [hDwp, e2]
      exact ⟨e1 hw, h⟩⟩)))
  obtain ⟨x, pc⟩ := st0
  dsimp only at hdf0 hret0 hE hK0 hpc0 hr0 hdi0 hLoc
  subst hpc0
  have hfarS : ∀ q, StartMem σ T tbs q → OffRt σ T tbs dtpoff lines q ∧ ¬ scratchRet m (S + drainFrame) q := fun q h =>
    P.far q (.inr (.inr (.inr (.inl (.inl h)))))
  have hprex : DrainPre S T job cell c 0 x := DrainPre.congr hpre hr0 hdi0 hdf0 hK0 fun q hq => by
    rcases hq with hq | hq | hq
    · exact hE q (fun h => (P.far q (.inl ⟨P.two, .inl hq⟩)).2 (scratch_scratchRet h)) fun h => (P.late P.two q (.inl h)).1 hq
    · exact hE q (fun h => (P.far q (.inr (.inl hq))).2 (scratch_scratchRet h)) fun h => (P.late P.two q (.inl h)).2.2.1 hq
    · obtain ⟨-, -, v1, -, v2⟩ := P.vtable q hq
      exact hE q (fun h => v1 (scratch_scratchRet h)) fun h => v2 (.inl h)
  have hstkx := hprex.1
  have hretx : retOf x = retOf m := retOf_congr hr0 hret0
  have hKpx : ∀ q, Kp ⟨wrt B, S, T, tbs, dtpoff, job, cell, σ, lines, c, m, fun _ ↦ rspOf m - 16#64, m.dmem, fun w ↦ tbs w + addrOf workerIdDtpoffLabel,
      WorkerIdsOk S T tbs dtpoff cell σ lines m, slot, priv, stop⟩ q → x.dmem.get? q = m.dmem.get? q := fun q hq => hE q (hkps q hq).1 (hkps q hq).2
  -- From `drain`'s return, with the end's memory, the site's wait.
  have site : ∀ st : MachineState, st.pc = retOf m → rspOf st.data = rspOf m + 8#64 →
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = x.regs.get64 g) → st.data.df = false →
      (∃ γ : Ghost, (∀ j < entryClosed, ∀ d, EndMem S T (fun _ ↦ rspOf m - 16#64) m j st.data.dmem d →
        ∀ σ' d', Late (wrt B) T wp tbs γ.rt d σ' d' → Post { γ with rt := σ' } d') ∧ RtAt (wrt B) γ.rt st.data.dmem ∧
          ∀ q, Counts (reg m .rdi) q → ¬ γ.rt.own q) →
      (∀ q, slot q ∨ Counts (reg m .rdi) q → st.data.dmem.get? q = m.dmem.get? q) →
      (∀ q, scratch m (S + drainFrame) q → (st.data.dmem.get? q).isSome) →
      Eventually (step1 Host.exe) (fun st ↦ stop st ∨
        st.pc = out ∧ I st ∧ (∃ j < entryClosed, Waited (reg m .rdi) j st.data.dmem) ∧ ∃ γ, Post γ st.data.dmem) st := by
    rintro st h1 h2 h3 h4 ⟨γ, hP, hR, hO⟩ hk hmp
    have h0c : 0 < entryClosed := by unfold entryClosed; decide
    have he0 : WordAt st.data.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0 := hen.of_agree fun i hi =>
      hk _ (.inr (.inl (inRange_ofNat hi (by decide))))
    have hx0 : WordAt st.data.dmem (reg m .rdi + BitVec.ofNat 64 poolExited) 8 0 := hex.of_agree fun i hi =>
      hk _ (.inr (.inr (inRange_ofNat hi (by decide))))
    have hI := hq.enter _ st hJ0 rfl hr0 hdi0 h1 h2 h3 h4 (fun q h => hk q (.inl h)) (fun q h => by rw [hk q (.inr h)]; exact hcm q h)
      ⟨0, h0c, he0⟩
    refine (site_run L.prog hq hI he0 hx0).mono fun st' ⟨g1, g2, g3, g4⟩ => .inr ⟨g1, g2, ⟨0, h0c, g3⟩, γ, ?_⟩
    have hnE : ∀ q, ¬ Counts (reg m .rdi) q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q h => g4 q fun h' => h (.inl h')
    have hR' : RtAt (wrt B) γ.rt st'.data.dmem := rtAt_congr hR (fun q ho => hnE q fun h => hO q h ho) (fun b hb q hq' => by
        by_cases hc : InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q
        · exact g3.1.1.isSome_of_inRange hc
        · rw [g4 q hc]; exact live_mapped hR hb hq') fun l hl i hi => hnE _ fun h =>
      (P.far _ (.inl ⟨P.two, .inl (counts_pool h)⟩)).1.2.1 l hl i hi (by unfold InRange; rw [BitVec.sub_self]; decide)
    refine hP 0 h0c _ ⟨?_, g3, ?_⟩ γ.rt _ (Late.refl hR')
    · rintro q ⟨w, -, hw⟩
      have hsc := hown q hw
      rw [g4 q fun h => (P.far q (.inl ⟨P.two, .inl (entry_pool h)⟩)).2 (scratch_scratchRet hsc), hmp q hsc,
        mapped_of_scratchRet hstk (scratch_scratchRet hsc)]
    · exact fun q _ hnc => hnE q hnc
  by_cases hge : job.tasks ≤ c
  · -- No task left.
    refine (drain_head hp L.df hprex).bind fun st ⟨hdf1, hd1, hsv1, hst⟩ => ?_
    obtain ⟨hpc, hsp, -⟩ := hst.resolve_right fun h => by have := h.2.2.1; omega
    refine ((ret0 hp (i := 55) rfl (by simp [dr4]) e_dr4 rfl rfl rfl (by decide) hpc (stackOk_zero hstkx) hsp hd1).dfKept
      L.df).bind fun st' ⟨⟨g1, g2, g3, _, g5⟩, g6⟩ => site st' (g1.trans hretx) (by rw [g2, hr0]) (fun g hg => (hsv1.trans g5).1 g hg) (g6.trans hdf1) ?_
        (fun q h => by rw [g3]; exact hKpx q (.inr (.inr h))) fun q h => by rw [g3]; exact hK0 q (mapped_of_scratchRet hstk (scratch_scratchRet h))
    rw [g3]
    obtain ⟨γ, hγ, hP⟩ := machine_none hs hge (M := x.dmem) (fun q => ⟨hLoc q, fun h => hK0 q (hloc q (.inl h)).1⟩) fun q h => hKpx q (.inl h)
    refine ⟨γ, hP, ?_, fun q h => by rw [hγ]; exact (hloc q (.inr (.inr (.inr (.inr h))))).2.1⟩
    rw [hγ]
    exact rtAt_congr hrt (fun q ho => hE q (fun h => (hoff q (scratch_scratchRet h)).1 ho) fun h => (hfarS q h).1.1 ho)
      (fun b hb q hq' => hK0 q (live_mapped hrt hb hq')) fun l hl i hi => hE _
        (fun h => (hoff _ (scratch_scratchRet h)).2.1 l hl i hi (by unfold InRange; rw [BitVec.sub_self]; decide))
        fun h => (hfarS _ h).1.2.1 l hl i hi (by unfold InRange; rw [BitVec.sub_self]; decide)
  · -- One claim, on the stack below `drain`'s frame.
    refine (drain_call hp L.df hprex (by omega) (E := fun d ↦ (∃ γ : Ghost, (∀ j < entryClosed, ∀ d', EndMem S T (fun _ ↦ rspOf m - 16#64) m j d d' →
        ∀ σ' d'', Late (wrt B) T wp tbs γ.rt d' σ' d'' → Post { γ with rt := σ' } d'') ∧ RtAt (wrt B) γ.rt d ∧ ∀ q, Counts (reg m .rdi) q → ¬ γ.rt.own q) ∧
      (∀ q, slot q ∨ Counts (reg m .rdi) q → d.get? q = m.dmem.get? q) ∧ ∀ q, scratch m (S + drainFrame) q → (d.get? q).isSome)
      (Stp := stop) fun m0 h0 => ?_).bind fun st h => ?_
    rotate_left
    · rcases h with ⟨g1, g2, ⟨g3, g4, g5⟩, g6, g7⟩ | h
      · exact site st (g1.trans hretx) (by rw [g2, hr0]) g6 g7 g3 g4 g5
      · exact .done _ (.inl h)
    have hrsp0 : rspOf m0 = rspOf m - 16#64 := by rw [h0.rsp, hr0]
    have hsame : SameOutside x.dmem m0.dmem (scratch m (S + drainFrame)) := SameOutside.mono h0.same fun q hq => slot_scratch (by rwa [hr0] at hq)
    have hkp := fun q hq => (hsame q (hkps q hq).1).trans (hKpx q hq)
    have hcell0 : WordAt m0.dmem cell 8 0 := hcell.of_agree fun i hi => hkp _ (.inl (.inl (inRange_ofNat hi (by decide))))
    have hid0 : WordAt m0.dmem (tbs 0 + addrOf workerIdDtpoffLabel) 8 0 := by rw [← hce]; exact hcell0
    have hsub0 : ∀ q, scratchRet m0 S q → scratch m (S + drainFrame) q := fun q => callee_scratch hrsp0
    have hstk0 : StackOk m0 S ∧ (rspOf m0).toNat % 16 = 8 := by
      have h1 := hstk1
      unfold drainFrame at h1
      have h2 := hstk.2.1
      have e : (rspOf m0).toNat = (rspOf m).toNat - 16 := by rw [hrsp0]; bv_omega
      exact ⟨⟨by omega, by omega, fun i hi => h0.kept _ (hK0 _ (mapped_of_scratchRet hstk (scratch_scratchRet
        (hsub0 _ (inRange_ofNat hi (by omega))))))⟩, by omega⟩
    have hcp : ClaimPre S job cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) ⟨c, job.tasks, 0⟩ m0 :=
      ⟨h0.rdi, h0.rsi, h0.rdx, hstk0.1, hstk0.2, fun _ _ h => h, hcell0, trivial, trivial, h0.df⟩
    exact (machine_run (tb := BitVec.ofNat 64 tlsBase) L hT htb hs (by dsimp only; omega) hcp hrsp0 (fun _ => hid0) hloc
      (fun q hn => (hsame q fun h => hn (.inl (.inr h))).trans (hLoc q hn)) (fun q h => h0.kept q (hK0 q h)) hkp).mono fun st h => h.imp_left fun he =>
        ⟨he.pc, he.rsp, he.saved, he.df,
          ⟨he.post.imp fun γ ⟨a, b, d⟩ => ⟨a, b, fun q hq => d q (.inr (.inr (.inr hq)))⟩, fun q hq => he.keep q (.inr (.inr hq)),
            fun q hq => he.loc q (.inl (.inr hq))⟩,
          fun q hq => (he.keep q (.inr (.inl (by rwa [hr0] at hq)))).trans (hret0 q (by rwa [hr0] at hq)).symm⟩

end

end

#guard_axioms drain_spec

end ProverAsm.Runtime.LibcWitness
