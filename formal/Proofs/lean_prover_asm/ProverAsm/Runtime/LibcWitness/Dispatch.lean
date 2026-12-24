module

public import ProverAsm.Heavy
public import ProverAsm.Runtime.LibcWitness.Pool

open Kraken.X64 (Operation)

/-!
# `drain` meets its contract

`drain_run`: with the counter `c` at or above the task count `n`, `drain` returns at once, having
made no claim; below it, it loads the job's environment, its vtable and the trampoline (the
vtable's `call` slot) and jumps to the trampoline (`jmp_rax`, stepped by Kraken's semantics: the
target is no label), with RDI, RSI and RDX the environment and the range `[c, n)`, the stack and
memory as `drain` found them. The trampoline's contract (`JobSpec`) on the one claim `⟨c, n, w0⟩`,
`w0` the running worker, then returns to `drain`'s caller with the claim's effect. The tiling is
that one claim (or none), which every order keeps (`Reorder.refl`, `List.Perm.refl`); the runtime's
state after it (`DrainRt`) is the trampoline's, or unchanged when there is no claim. `drain_run`
takes the trampoline's contract with a further precondition `E` (which `drain`'s entry gives) and a
further postcondition `X` on the claims run (which no claim gives for `[]`): for a job whose claims
keep the live blocks (`KeepsLiveJob`), the one claim's contract keeps them and its scratch lines,
so each block live after `drain` that was not before or was a scratch line is a scratch line
(`NewLiveIn`); for a job whose claims allocate and keep blocks (`AllocJobSpec`), the one claim's
blocks `bs` give the run exactly (`AllocRun`, with `gs := fun _ ↦ bs`): its effect with them, the
blocks in place, apart and handed out (`NewBlock`).
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

section
variable [Host] {k : Nat}

/-- `jmpq *%rax`, one step of Kraken's semantics: to the address in RAX. -/
theorem jmp_rax {j : Nat} (hk : dr3.IsInfixAt Host.prog j) (s : MachineData)
    {post : MachineState → Prop} (h : post ⟨s, Int64.ofBitVec (s.regs.get64 .rax)⟩) :
    Eventually (step1 Host.exe) post ⟨s, Host.addrOf j⟩ := by
  apply Host.eventually_of_interp (p := []) hk
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp, Kraken.Effects.All]
  rw [get_low, low_W64]
  exact h

/-- A call site of a contract that may stop, as `Spec.apply`. -/
theorem SpecOrStop.apply {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : SpecOrStop entry P Q) {s : MachineState}
    (hpc : s.pc = entry) (hP : P s.data) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf s.data ∧
      rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) ∨ AtStop st) s := by
  obtain ⟨m, pc⟩ := s
  subst hpc
  exact h m hP

/-- The return and the claims of `drain` from `m`: the claims `cs` tile `[c, n)` among `T` workers,
and memory is their effects up to `Same` but for the scratch stack, the counter and the runtime's
memory outside the blocks handed out and kept, the runtime going to `σ'` and `lines'` with the
job's heap `H` in place and the further postcondition `X cs` of the claims run, the hole left alone
(`HoleKept`). -/
def DrainDone [Kraken.Labels] (S T : Nat) (job : Job) (c : Nat) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (rt : Runtime) (tbs : Nat → BitVec 64) (dtpoff : Nat)
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (H : DataMem → List (BitVec 64 × Nat))
    (X : List Claim → RtState → (Nat → BitVec 64 × Nat) → DataMem → MachineData → Prop)
    (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
    (∃ cs : List Claim, Tiles T c job.tasks cs ∧ ∃ d σ' lines', Same d (runClaims eff cs m.dmem) ∧
      SameOutside d st.data.dmem (fun q ↦ scratch m (S + drainFrame) q ∨
        InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨
        (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q)) ∧
      RtStep rt T tbs dtpoff σ lines σ' lines' m st.data ∧
      JobHeap σ' T tbs dtpoff lines' H st.data.dmem ∧ X cs σ' lines' m.dmem st.data) ∧
    Saved m st.data ∧ st.data.df = false ∧ HoleKept m st.data

omit [Host] in
theorem scratch_mono {m : MachineData} {S S' : Nat} (hs : StackOk m S') (hle : S ≤ S') {p : BitVec 64}
    (h : scratchRet m S p) : scratchRet m S' p := by
  obtain ⟨h1, h2, -⟩ := hs
  unfold scratchRet InRange at h ⊢
  have e : p - (rspOf m - BitVec.ofNat 64 S') =
      (p - (rspOf m - BitVec.ofNat 64 S)) + BitVec.ofNat 64 (S' - S) := by
    bv_omega
  rw [e, toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] in
theorem scratch_mono' {m : MachineData} {S S' : Nat} (hs : StackOk m S') (hle : S ≤ S') {p : BitVec 64}
    (h : scratch m S p) : scratch m S' p := by
  obtain ⟨h1, h2, -⟩ := hs
  unfold scratch InRange at h ⊢
  have e : p - (rspOf m - BitVec.ofNat 64 S') =
      (p - (rspOf m - BitVec.ofNat 64 S)) + BitVec.ofNat 64 (S' - S) := by
    bv_omega
  rw [e, toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] in
theorem StackOk.down {m : MachineData} {S S' : Nat} (hs : StackOk m S') (hle : S ≤ S') :
    StackOk m S := by
  obtain ⟨h1, h2, h3⟩ := hs
  refine ⟨by omega, h2, fun i hi => ?_⟩
  have := h3 (S' - S + i) (by omega)
  rwa [show rspOf m - BitVec.ofNat 64 S' + BitVec.ofNat 64 (S' - S + i) =
    rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 i by bv_omega] at this

omit [Host] in
/-- The job's heap at `drain`'s entry `m` is the job's heap at a state `d` with `m`'s memory whose
scratch stack and return address lie in `m`'s. -/
theorem heapPre_down [Kraken.Labels] {S S' T : Nat} {σ : RtState} {tbs : Nat → BitVec 64}
    {dtpoff : Nat} {lines : Nat → BitVec 64 × Nat} {H : DataMem → List (BitVec 64 × Nat)}
    {m d : MachineData} (h : HeapPre S' σ T tbs dtpoff lines H m) (hd : d.dmem = m.dmem)
    (hs : ∀ q, scratchRet d S q → scratchRet m S' q) : HeapPre S σ T tbs dtpoff lines H d :=
  ⟨by rw [hd]; exact h.1, fun b hb q hq hq' => h.2 b (by rwa [hd] at hb) q hq (hs q hq')⟩

/-- The trampoline's contract on claims from runtime states that hand out only `Fresh`
(`JobSpecIn`), in `drain_run`'s form (the further precondition that `RtMem` is in `Fresh`), with
the further postcondition `NewLiveIn` when `Keep` holds: `KeepsLiveJob` gives it, `JobSpecIn`
otherwise. -/
theorem jobSpec_keep {S T : Nat} {job : Job} {cell : BitVec 64} {eff : Claim → DataMem → DataMem}
    {Same : DataMem → DataMem → Prop} {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    {Ready : Claim → DataMem → Prop} {rt : Runtime} {tbs : Nat → BitVec 64} {dtpoff : Nat}
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {H : DataMem → List (BitVec 64 × Nat)}
    {Keep : Prop} {Fresh : BitVec 64 → Prop}
    (hJob : JobSpecIn rt S T tbs dtpoff job cell Inv J Ready eff Same H Fresh)
    (hKeep : Keep → KeepsLiveJob rt S T tbs dtpoff job cell Inv J Ready eff Same H) :
    ∀ cl, ClaimOf T job.tasks cl → SpecOrStop job.entry
      (fun mc ↦ (ClaimPre S job cell Inv J Ready cl mc ∧ HeapPre S σ T tbs dtpoff lines H mc ∧
        RtAt rt σ mc.dmem ∧ TlsScratch σ T tbs dtpoff lines mc.dmem ∧
        ∀ p, J p ∨ scratchRet mc S p → OffRt σ T tbs dtpoff lines p) ∧
        ∀ p, RtMem σ T lines mc.dmem p → Fresh p)
      (fun mc m' ↦ ∃ σ' lines', ClaimPost S eff Same σ σ' T lines lines' cl mc m' ∧
        RtStep rt T tbs dtpoff σ lines σ' lines' mc m' ∧ JobHeap σ' T tbs dtpoff lines' H m'.dmem ∧
        (Keep → NewLiveIn σ σ' T lines lines' [])) := by
  by_cases hK : Keep
  · exact fun cl hc mc hm => (hKeep hK cl hc σ lines mc hm.1).mono fun _ h =>
      h.imp_left fun ⟨g1, g2, σ', lines', g3, g4, g5, g6⟩ =>
        ⟨g1, g2, σ', lines', g3, g4, g5, fun _ => g6.2⟩
  · exact fun cl hc mc hm => (hJob cl hc σ lines mc hm).mono fun _ h =>
      h.imp_left fun ⟨g1, g2, σ', lines', g3, g4, g5⟩ =>
        ⟨g1, g2, σ', lines', g3, g4, g5, fun h => absurd h hK⟩

/-- **`drain`'s run**, on the pool's and the vtable's words that do not wrap around, from the
trampoline's contract with a further precondition `E`, which every state with `drain`'s memory and
a stack in `drain`'s meets (`hE`), and a further postcondition `X` of the claims run, which no claim
meets with memory unchanged (`hX0`). -/
theorem drain_run (hp : Placed libc k) (hdf : DfKept) {S T : Nat} {job : Job} {cell : BitVec 64}
    {c w0 : Nat} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop}
    {rt : Runtime} {tbs : Nat → BitVec 64} {dtpoff : Nat} {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {H : DataMem → List (BitVec 64 × Nat)}
    {E : MachineData → Prop}
    {X : List Claim → RtState → (Nat → BitVec 64 × Nat) → DataMem → MachineData → Prop}
    (hrefl : ∀ d, Same d d)
    (hJob : ∀ cl, ClaimOf T job.tasks cl → SpecOrStop job.entry
      (fun mc ↦ (ClaimPre S job cell Inv J Ready cl mc ∧ HeapPre S σ T tbs dtpoff lines H mc ∧
        RtAt rt σ mc.dmem ∧ TlsScratch σ T tbs dtpoff lines mc.dmem ∧
        ∀ p, J p ∨ scratchRet mc S p → OffRt σ T tbs dtpoff lines p) ∧ E mc)
      (fun mc m' ↦ ∃ σ' lines', ClaimPost S eff Same σ σ' T lines lines' cl mc m' ∧
        RtStep rt T tbs dtpoff σ lines σ' lines' mc m' ∧ JobHeap σ' T tbs dtpoff lines' H m'.dmem ∧
        X [cl] σ' lines' mc.dmem m'))
    {m : MachineData}
    (hE : ∀ d : MachineData, d.dmem = m.dmem → rspOf d = rspOf m →
      (∀ q, scratchRet d S q → scratchRet m (S + drainFrame) q) → E d)
    (hX0 : ∀ d : MachineData, d.dmem = m.dmem → X [] σ lines m.dmem d)
    (hpre : DrainPre S T job cell c w0 m) (hinv : Inv m.dmem)
    (hready : AllReady T job c Ready m.dmem)
    (hheap : HeapPre (S + drainFrame) σ T tbs dtpoff lines H m) (hrt : RtAt rt σ m.dmem)
    (htls : TlsScratch σ T tbs dtpoff lines m.dmem)
    (hoff : ∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs dtpoff lines p)
    (hJ : ∀ p, scratchRet m (S + drainFrame) p → ¬ J p) :
    Eventually (step1 Host.exe)
      (fun st => DrainDone S T job c eff Same rt tbs dtpoff σ lines H X m st ∨ AtStop st)
      ⟨m, Kraken.label! drainLabel⟩ := by
  obtain ⟨hstk, halign, -, hnwP, hc, ⟨-, hjd, hjv, hjt, hje, hnwV⟩, hcell, hw0, hdf0⟩ := hpre
  have hP : (reg m .rdi).toNat + 640 ≤ 2 ^ 64 := hnwP
  have hV : job.vtable.toNat + 48 ≤ 2 ^ 64 := hnwV
  have hstk0 := stackOk_zero hstk
  have hcl : c < 2 ^ 64 := by rw [← hc.2]; exact wordOf_lt _ _
  have htl : job.tasks < 2 ^ 64 := by rw [← hjt.2]; exact wordOf_lt _ _
  rw [show Kraken.label! drainLabel = Host.addrOf (k + off 51) from lbl hp rfl]
  suffices hpre' : Eventually (step1 Host.exe) (fun st =>
      (st.pc = Host.addrOf (k + off 55) ∧ st.data.dmem = m.dmem ∧ reg st.data .rsp = rspOf m ∧
        Saved m st.data ∧ job.tasks ≤ c) ∨
      (st.pc = job.entry ∧ st.data.dmem = m.dmem ∧ reg st.data .rsp = rspOf m ∧
        Saved m st.data ∧ c < job.tasks ∧ reg st.data .rdi = job.data ∧
        (reg st.data .rsi).toNat = c ∧ (reg st.data .rdx).toNat = job.tasks))
      ⟨m, Host.addrOf (k + off 51)⟩ by
    refine Eventually.bind (hpre'.dfKept hdf) fun st ⟨h, hd⟩ => ?_
    rcases h with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    · refine Eventually.mono ((ret0 hp (i := 55) rfl (by simp [dr4]) e_dr4 rfl rfl rfl (by decide)
        h1 hstk0 h3 h2).dfKept hdf) fun st' ⟨⟨g1, g2, g3, _, g5⟩, g6⟩ =>
        Or.inl ⟨g1, g2, ⟨[], h5, m.dmem, σ, lines, hrefl _, fun _ _ => by rw [g3],
          ⟨by rw [g3]; exact hrt, by rw [g3]; exact htls,
            fun i hi _ hp => Or.inr (Or.inr ⟨i, hi, hp⟩), fun b hb _ => hb, fun _ h => .inl h, fun _ hb hn => absurd hb hn⟩,
          by rw [g3]; exact hheap.1, hX0 _ g3⟩, h4.trans g5,
          g6.trans (hd.trans hdf0), fun _ _ hn => by rw [g3]; exact hn⟩
    · let cl : Claim := ⟨c, job.tasks, w0⟩
      have hr : rspOf st.data = rspOf m := h3
      have hsr : ∀ q, scratchRet st.data S q → scratchRet m (S + drainFrame) q := fun q hq =>
        scratch_mono hstk (Nat.le_add_right _ _) (by unfold scratchRet at hq ⊢; rwa [hr] at hq)
      have hcp : ClaimPre S job cell Inv J Ready cl st.data := by
        refine ⟨h6, h7, h8, ?_, by rw [hr]; exact halign, fun q hq => hJ q (hsr q hq),
          by rw [h2]; exact hcell, by rw [h2]; exact hinv,
          by rw [h2]; exact hready cl ⟨h5, Nat.le_refl _, hw0⟩ (Nat.le_refl _), hd.trans hdf0⟩
        · obtain ⟨a1, a2, a3⟩ := StackOk.down (S := S) hstk (Nat.le_add_right _ _)
          exact ⟨by rw [hr]; exact a1, by rw [hr]; exact a2, by rw [hr, h2]; exact a3⟩
      refine Eventually.mono (SpecOrStop.apply (hJob cl ⟨h5, Nat.le_refl _, hw0⟩) h1
          ⟨⟨hcp, heapPre_down hheap h2 hsr, by rw [h2]; exact hrt, by rw [h2]; exact htls,
            fun q hq => hoff q (hq.imp_right (hsr q))⟩, hE _ h2 hr hsr⟩)
        fun st' h => h.imp_left fun ⟨g1, g2, σ', lines', ⟨⟨d, hd1, hd2⟩, g4, g5, g6⟩, gr, gh, gk⟩ =>
          ⟨?_, by rw [g2, hr],
          ⟨[cl], ?_, d, σ', lines', ?_, fun q hq => hd2 q fun hs => by
            rcases hs with hs | hs
            · exact hq (.inl (scratch_mono' hstk (Nat.le_add_right _ _)
                (by unfold scratch at hs ⊢; rwa [hr] at hs)))
            · exact hq (.inr (.inr (by rwa [h2] at hs))),
          by unfold RtStep at gr ⊢; rwa [h2] at gr, gh,
          by rw [h2] at gk; exact gk⟩, h4.trans g4, g5, fun q hq hn => g6 q hq (by rwa [h2])⟩
      · rw [g1]
        exact retOf_eq hr fun i _ => by rw [h2]
      · exact ⟨rfl, h5, Nat.le_refl _, hw0, Nat.le_refl _⟩
      · rw [h2] at hd1
        exact hd1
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
    exact .done _ (.inl ⟨hpc1, hd1, hsp1, hs1, hge⟩)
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
  obtain ⟨d3, pc3⟩ := st3
  simp only at hpc3
  subst hpc3
  refine jmp_rax (blk hp rfl (by simp [dr3])) d3 (.inr ⟨?_, (hm3.dmem_eq hwf2 rfl).trans hd2,
    (Match.reg_eq hm2' hm3 rfl rfl).trans hsp2, hs2.trans (Match.saved hm2' hm3 hwf2 rfl (by decide)),
    hlt', (Match.reg_eq hm2' hm3 rfl rfl).trans hdi2,
    by show (d3.regs.get64 .rsi).toNat = _; rw [Match.reg_eq (r := .rsi) hm2' hm3 rfl rfl]; exact hsi2,
    by show (d3.regs.get64 .rdx).toNat = _; rw [Match.reg_eq (r := .rdx) hm2' hm3 rfl rfl]; exact hdx2⟩)
  show Int64.ofBitVec (reg d3 .rax) = _
  rw [hax3, Int64.ofBitVec_toBitVec]

omit [Host] in
/-- `drain`'s claims in `DrainDone` meet a contract's form: the one claim (or none) in its own
order, memory outside the scratch stack, the counter and the runtime's memory, so outside `Free`
too. -/
theorem drainDone_post [Kraken.Labels] {S T : Nat} {job : Job} {c : Nat}
    {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop} {rt : Runtime}
    {tbs : Nat → BitVec 64} {dtpoff : Nat} {σ : RtState} {lines : Nat → BitVec 64 × Nat}
    {H : DataMem → List (BitVec 64 × Nat)}
    {X : List Claim → RtState → (Nat → BitVec 64 × Nat) → DataMem → MachineData → Prop}
    {m : MachineData} {st : MachineState}
    (h : DrainDone S T job c eff Same rt tbs dtpoff σ lines H X m st)
    (Free : BitVec 64 → Prop) {O : List Claim → List Claim → Prop}
    (hO : ∀ cs, O cs cs) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ((∃ cs π d σ' lines', Tiles T c job.tasks cs ∧ O cs π ∧ Same d (runClaims eff π m.dmem) ∧
        SameOutside d st.data.dmem (fun q ↦ scratch m (S + drainFrame) q ∨
          InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Free q ∨
          (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q)) ∧
        RtStep rt T tbs dtpoff σ lines σ' lines' m st.data ∧
        JobHeap σ' T tbs dtpoff lines' H st.data.dmem ∧ X π σ' lines' m.dmem st.data ∧
        HoleKept m st.data) ∧
      Saved m st.data ∧ st.data.df = false) :=
  let ⟨g1, g2, ⟨cs, ht, d, σ', lines', hs, hso, hst, hh, hk⟩, g4, g5, g6⟩ := h
  ⟨g1, g2, ⟨cs, cs, d, σ', lines', ht, hO cs, hs, fun q hq => hso q fun h' =>
    hq (h'.elim .inl fun h' => .inr (h'.elim .inl (.inr ∘ .inr))), hst, hh, hk, g6⟩, g4, g5⟩

/-- The allocating route's run of the claims `cs` from `drain`'s entry `m`, each with its blocks
`gs c`: memory is their effects with those blocks outside the scratch stack, the counter and the
runtime's memory outside the blocks handed out and kept, and the blocks are in place, apart and
handed out. -/
abbrev AllocRun [Kraken.Labels] (S T : Nat) (eff : Claim → List (BitVec 64 × Nat) → DataMem → DataMem)
    (tbs : Nat → BitVec 64) (dtpoff : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (m : MachineData) (cs : List Claim)
    (gs : Claim → List (BitVec 64 × Nat)) (m' : MachineData) : Prop :=
  SameOutside (runClaims (fun c ↦ eff c (gs c)) cs m.dmem) m'.dmem
      (fun q ↦ scratch m (S + drainFrame) q ∨
        InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨
        (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q)) ∧
    JobHeap σ' T tbs dtpoff lines' (fun _ ↦ cs.flatMap gs) m'.dmem ∧
    (cs.flatMap gs).Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) ∧
    ∀ b ∈ cs.flatMap gs, NewBlock σ σ' T lines lines' b

omit [Host] in
/-- The one claim's run: its contract's blocks `bs`, its effect with them outside its frame, which
lies in `drain`'s (the same RSP, the same memory at its entry). -/
theorem allocRun_one [Kraken.Labels] {S T : Nat}
    {eff : Claim → List (BitVec 64 × Nat) → DataMem → DataMem} {tbs : Nat → BitVec 64}
    {dtpoff : Nat} {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat}
    {m mc m' : MachineData} {cl : Claim} {bs : List (BitVec 64 × Nat)} {d : DataMem}
    (hstk : StackOk m (S + drainFrame)) (hmd : mc.dmem = m.dmem) (hrs : rspOf mc = rspOf m)
    (hd : d = eff cl bs mc.dmem)
    (hso : SameOutside d m'.dmem (RtFrame S σ σ' T lines lines' mc))
    (p4 : JobHeap σ' T tbs dtpoff lines' (fun _ ↦ bs) m'.dmem)
    (p5 : bs.Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2))
    (p6 : ∀ b ∈ bs, NewBlock σ σ' T lines lines' b) :
    ∃ gs, AllocRun S T eff tbs dtpoff σ lines σ' lines' m [cl] gs m' := by
  have e : [cl].flatMap (fun _ ↦ bs) = bs := by simp
  refine ⟨fun _ ↦ bs, fun q hq => ?_, by rw [e]; exact p4, by rw [e]; exact p5, by rw [e]; exact p6⟩
  show m'.dmem.get? q = (eff cl bs m.dmem).get? q
  rw [← hmd, ← hd]
  refine hso q fun hf => hq ?_
  rcases (show scratch mc S q ∨ (RtMem σ T lines mc.dmem q ∧ ¬ NewLive σ σ' T lines lines' q)
    from hf) with hs | ⟨hrm, hnl⟩
  · exact .inl (scratch_mono' hstk (Nat.le_add_right _ _)
      (by unfold scratch at hs ⊢; rwa [hrs] at hs))
  · exact .inr (.inr ⟨by rwa [hmd] at hrm, hnl⟩)

/-- **`drain` meets its contract**, the three routes: its one claim (or none) is a tiling in every
order (`Reorder.refl`, `List.Perm.refl`), and the trampoline's contract keeps the runtime's
state; for a job whose claims keep the live blocks, that claim's contract (`KeepsLiveJob`) keeps
them and its scratch lines (`NewLiveIn`); for a job whose claims allocate and keep blocks, that
claim's contract (`AllocJobSpec`) gives the blocks `bs` it was handed, and the run is its effect
with them (`AllocRun`, `gs := fun _ ↦ bs`). -/
theorem drain_spec (hp : Placed libc k) (hdf : DfKept) {rt : Runtime} {S : Nat} {cell : BitVec 64}
    {dtpoff : Nat} : DrainSpec rt S cell dtpoff :=
  ⟨fun T job _ _ eff Same _ _ _ _ _ Inv J Ready _ σ tbs lines H _ hU hJob _ _ _ _ _ _ _ _ _ _ _
      ⟨hpre, hinv, hready, hheap, hrt, htls, hoff, hJ, hF⟩ =>
    Eventually.mono (drain_run hp hdf hU.refl
        (X := fun _ σ' lines' _ _ ↦ KeepsLiveJob rt S T tbs dtpoff job cell Inv J Ready eff Same H →
          NewLiveIn σ σ' T lines lines' [])
        (jobSpec_keep hJob id) (fun _ hd _ _ p hp => hF p (by rwa [hd] at hp))
        (fun _ _ _ _ hb h => .inr (h.resolve_left (· hb))) hpre hinv hready hheap hrt htls hoff hJ)
      fun _ h => h.imp_left (drainDone_post · _ Reorder.refl),
   fun T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ _ lines _ Fresh hU hJob _ _ _ _ _ _ _ _ _ _ _
      ⟨hpre, _, hinv, hready, hheap, hrt, htls, hoff, hJ, _, _, hF⟩ =>
    Eventually.mono (drain_run hp hdf hU.refl
        (E := fun mc ↦ ∀ p, RtMem σ T lines mc.dmem p → Fresh p) (X := fun _ _ _ _ _ ↦ True)
        (fun cl hc mc hm => (hJob cl hc σ lines mc hm).mono fun _ h =>
          h.imp_left fun ⟨g1, g2, σ', lines', g3, g4, g5⟩ => ⟨g1, g2, σ', lines', g3, g4, g5, trivial⟩)
        (fun _ hd _ _ p hp => hF p (by rwa [hd] at hp)) (fun _ _ => trivial)
        hpre hinv hready hheap hrt htls hoff hJ)
      fun _ h => h.imp_left fun h' =>
        let ⟨g1, g2, ⟨cs, π, d, σ', lines', ht, hπ, hs, hso, hst, hh, _, hk⟩, g4, g5⟩ :=
          drainDone_post h' _ (O := fun cs π => π.Perm cs) List.Perm.refl
        ⟨g1, g2, ⟨cs, π, d, σ', lines', ht, hπ, hs, hso, hst, hh, hk⟩, g4, g5⟩,
   fun T _ _ _ eff _ _ _ _ _ _ Free σ tbs lines _ hJob _ _ _ _ _ _ _ _ m
      ⟨hpre, hinv, hready, hheap, hrt, htls, hoff, hJ⟩ =>
    Eventually.mono (drain_run hp hdf (eff := fun _ d ↦ d) (Same := fun _ _ ↦ True)
        (fun _ ↦ trivial)
        (E := fun mc ↦ mc.dmem = m.dmem ∧ rspOf mc = rspOf m)
        (X := fun cs σ' lines' _ m' ↦ ∃ gs, AllocRun S T eff tbs dtpoff σ lines σ' lines' m cs gs m')
        (fun cl hc mc ⟨⟨g1, g2, g3, g4, g5⟩, hmd, hrs⟩ =>
          (hJob cl hc σ lines mc ⟨g1, g2, g3, g4, g5⟩).mono fun _ h =>
            h.imp_left fun ⟨r1, r2, σ', lines', bs, ⟨⟨d, hd, hso⟩, hsv, hdf', hhk⟩, p2, p3, p4, p5, p6⟩ =>
              ⟨r1, r2, σ', lines', ⟨⟨d, trivial, hso⟩, hsv, hdf', hhk⟩, p2, p3,
                allocRun_one (by obtain ⟨h, -⟩ := hpre; exact h) hmd hrs hd hso p4 p5 p6⟩)
        (fun _ hd hr _ => ⟨hd, hr⟩)
        (fun d hd => ⟨fun _ ↦ [], fun q _ => by show d.dmem.get? q = m.dmem.get? q; rw [hd],
          fun _ hb => by simp at hb, List.Pairwise.nil, fun _ hb => by simp at hb⟩)
        hpre hinv hready hheap hrt htls hoff hJ)
      fun _ h => h.imp_left fun h' => (by
        obtain ⟨g1, g2, ⟨cs, π, _, σ', lines', ht, hπ, -, -, hst, hh, hX, -⟩, g4, g5⟩ :=
          drainDone_post h' Free Reorder.refl
        obtain ⟨gs, hrun, hk, hpw, hnb⟩ := hX
        refine ⟨g1, g2, ⟨cs, π, gs, σ', lines', ht, hπ, fun q hq => hrun q fun hf => hq ?_, hst, hh,
          hk, hpw, hnb⟩, g4, g5⟩
        rcases hf with hf | hf | hf
        · exact .inl hf
        · exact .inr (.inl hf)
        · exact .inr (.inr (.inr hf)))⟩

end

end

#guard_axioms drain_spec

end ProverAsm.Runtime.LibcWitness
