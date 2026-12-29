module

public import ProverAsm.Runtime.Hole
public import ProverX64V3Clmul.Pool.Fixups.Claim
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Runtime.Hole

/-!
# The fixups trampoline (x86-64)

`fixupsTrampoline_spec`: the trampoline of `finish`'s fixups dispatch meets the job's contract
(`JobSpec`): on every claim, from a state with the fixups' invariant (`FixupsInv`) and `S ≥ 208`
bytes of stack apart from the job's bytes, it runs the claim's tasks (`fixupsTask`: each segment of
its chunk adds its fixups' deltas to their counts) and returns, or it panics.

The run: the entry (`wEntry`: the pushes, then the first task's head, `LoopAt` and `Ctx`), the
tasks (`task_loop`: `task_head`, then `segs_loop`), the `ret` (`ret_post`).
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02
open ProverAsm.Runtime (EnvIn walk_thenIn WordAt AtStop FixupsLayout FixupsInv fixupsTask regionsEff Claim scratch
  scratchRet chunkLo chunkHi finishFixupsJob finishFixupsTrampoline)

public section

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-- **The claim's tasks from `t` on**: the `ret` (`RetPost`), or a panic. -/
theorem task_loop (hp : Placed code k) {m : MachineData} {F : FixupsLayout}
    {fx : Nat → List (BitVec 64 × Nat)} {S : Nat} {De : DataMem} (hC : Ctx m F fx S De)
    {c : Claim} (hCI : ClaimIn Rd Wr m F fx c) (hstop : c.stop ≤ nTasks F) :
    ∀ n t (st : MachineState), c.stop - t = n + 1 → c.start ≤ t →
      st.pc = Host.addrOf (k + 19) → LoopAt m F fx De (tasksTo fx F c t m.dmem) st.data →
      reg st.data .rcx = BitVec.ofNat 64 c.stop → reg st.data .rsi = BitVec.ofNat 64 t →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ AtStop st' ∨ RetPost m F fx S c st') st
  | n, t, st, hn, hcs, hpc, h, hrcx, hrsi => by
    have ht : t < nTasks F := by omega
    have hR : ∀ a, (a = F.e + 8#64 ∨ a = F.v ∨ a = F.v + 8#64 ∨ a = F.v + 16#64) → ∀ i < 8,
        (a + BitVec.ofNat 64 i).toNat + 1 < 2 ^ 64 ∧ ¬ InFrame m (a + BitVec.ofNat 64 i) :=
      fun a ha i hi ↦ by
        have hr := inRange_self_add (a := a) hi (by decide)
        exact ⟨h.inv.low _ (.inl ⟨a, .inr ha, hr⟩), hC.apart _ (.inl (.inl ⟨a, .inr ha, hr⟩))⟩
    refine Eventually.bindR (task_head hp hpc h.rsp h.frame hC.nf hCI.frame
      (fun a ha i hi ↦ hCI.rd _ (.inl ⟨a, .inr ha, inRange_self_add hi (by decide)⟩)) h.inv.env hR h.inv.outLow h.r12
      hrsi ht) fun st1 h1 ↦ ?_
    rcases h1 with h1 | ⟨hpc1, hH⟩
    · exact .done _ (.inl h1)
    obtain ⟨hlo, -⟩ := chunk_bounds (F := F) ht
    have hL1 : LoopAt m F fx De (segsTo fx F t (chunkLo F.w t) (tasksTo fx F c t m.dmem))
        st1.data := by
      rw [show segsTo fx F t (chunkLo F.w t) (tasksTo fx F c t m.dmem) =
        tasksTo fx F c t m.dmem by simp [segsTo]]
      exact h.of_same hH.mem (hH.rsp.trans h.rsp) hH.df (hH.regs .rbx (by simp))
        (hH.regs .r12 (by simp))
    refine Eventually.bindR (segs_loop hp hC hCI hcs (by omega) hstop
      (chunkHi F.w F.L t - chunkLo F.w t - 1) (chunkLo F.w t) st1 (by omega) le_rfl hpc1 hL1
      hH.r13 hH.rax ((hH.regs .rcx (by simp)).trans hrcx) ((hH.regs .rsi (by simp)).trans hrsi))
      fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2 | ⟨hpc2, hlt, hL2, hrcx2, hrsi2⟩
    · exact .done _ (.inl h2)
    · exact .done _ (.inr h2)
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      exact task_loop hp hC hCI hstop n' (t + 1) st2 (by omega) (by omega) hpc2 hL2 hrcx2 hrsi2

omit [Host] in
theorem ofNat_of_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The trampoline on a claim**: from its entry with the fixups' invariant and `S ≥ 208` bytes of
stack apart from the job's bytes, the `ret` with the claim's tasks run (`RetPost`), or a panic. -/
theorem trampoline_run (hp : Placed code k) {S : Nat} (hS : 208 ≤ S) {F : FixupsLayout}
    {fx : Nat → List (BitVec 64 × Nat)} {c : Claim} (hc : c.start < c.stop)
    (hcn : c.stop ≤ nTasks F) {m : MachineData} (hrdi : reg m .rdi = F.data)
    (hrsi : (reg m .rsi).toNat = c.start) (hrdx : (reg m .rdx).toNat = c.stop)
    (hst : StackOk m S) (hJ : ∀ p, scratchRet m S p → ¬ F.J fx p)
    (hinv : FixupsInv fx F m.dmem) (hCI : ClaimIn Rd Wr m F fx c) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ AtStop st ∨ RetPost m F fx S c st)
      ⟨m, Kraken.label! finishFixupsTrampoline⟩ := by
  have hentry : Kraken.label! finishFixupsTrampoline = Host.addrOf (k + 0) :=
    hp.label (j := 0) (by rfl)
  have hfo := frameOk_of hS hst hJ
  have hapart : ∀ p, F.J fx p → ¬ InFrame m p := fun p hj hf ↦ hfo.apart p hf hj
  have hreg := region_of (d := m.dmem) hfo.noWrap (a := F.data) (n := 8) (by decide)
    hinv.env.data.1 fun i hi ↦ by
      have hr := inRange_self_add (a := F.data) hi (by decide)
      exact ⟨hinv.low _ (.inl ⟨F.data, .inl rfl, hr⟩), hapart _ (.inl (.inl ⟨F.data, .inl rfl, hr⟩))⟩
  let env := fenv m m [(F.data, 8)] [1]
  have hwf : env.WFRo := fenv_wf hfo.mapped hfo.noWrap (by simpa using hreg) (.inl (by simp))
  have hin : EnvIn Rd Wr env := fenv_in1 hCI.frame fun i hi ↦
    hCI.rd _ (.inl ⟨F.data, .inl rfl, inRange_self_add hi (by decide)⟩)
  have hb1 : env.base 1 = F.data := fenv_base (r := 0) rfl
  have hm : Match env entryS m :=
    match_ofMachine_ro (ro := [1]) ⟨rfl, rfl, trivial⟩
      ⟨by
        show rspOf m = stackBelow m 208 + BitVec.ofInt 64 208
        rw [stackBelow, show BitVec.ofInt 64 208 = BitVec.ofNat 64 208 from rfl,
          BitVec.sub_add_cancel],
        fenv_ptr (r := 0) rfl (by
          show reg m .rdi = _
          rw [hrdi]; exact (BitVec.add_zero _).symm), trivial⟩ trivial trivial trivial
  have hrsi' : reg m .rsi = BitVec.ofNat 64 c.start := ofNat_of_toNat hrsi
  have hrdx' : reg m .rdx = BitVec.ofNat 64 c.stop := ofNat_of_toNat hrdx
  have hcDone : cDone.eval env = false := by
    simp only [cDone, SBool.eval, Sym.eval]
    change (!CmpOp.apply .ult .W64 (reg m .rsi) (reg m .rdx)) = false
    rw [hrsi', hrdx', ProverX64V3Clmul.Pool.GPowers.ult_ofNat (by omega) (by omega)]
    simp [hc]
  rw [hentry]
  refine walk_thenIn hp wEntry_eq hwf hin (by simp [AllOf, Stop.RetOk]) rfl hm
    ⟨fun _ ⟨_, hc0, _⟩ ↦ absurd (hc0.1.symm.trans hcDone) (by decide),
      fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  obtain ⟨hrsp1, hrbx1, hrcx1, hr121, hk1, hmem1⟩ := wEntry_S1
  have hmemIn : memIn wEntry.S1 160 208 = true := by rw [memIn, hmem1]; decide
  obtain ⟨hout1, hfr1⟩ := frame_keep hwf hm1 hfo.noWrap (by decide) hmemIn
  have h0 : env.regions[0]? = some (stackBelow m 208, 216) := rfl
  -- The run's facts: the pushes in the frame.
  have hC : Ctx m F fx S st1.data.dmem := by
    refine ⟨hfo.noWrap, hapart, fun j hj ↦ ?_, fun x hx ↦ ?_, hS, hst, hJ⟩
    · rw [← ProverX64V3Clmul.Calib.frame_add (m0 := m) 208 j]
      exact hfr1 _ (by omega) (.inr (by omega))
    · simp only [savedAt, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact wordAt_of_write hm1 h0 (by decide) (fun i hi ↦ by
            rw [hmem1]; interval_cases i <;> rfl)
          (by simp only [Sym.eval]; exact (ofNat_of_toNat rfl)) (BitVec.isLt _) (by decide)
  have hL : LoopAt m F fx st1.data.dmem (tasksTo fx F c c.start m.dmem) st1.data := by
    rw [show tasksTo fx F c c.start m.dmem = m.dmem by simp [tasksTo]]
    have hkept : Kept m.dmem st1.data.dmem := hm1.kept_ro hwf
    refine ⟨leaf_rsp hm1 hrsp1, leaf_frame hm1 hwf hfo.mapped, fun _ _ _ ↦ rfl, hout1,
      hinv.of_reads hkept fun p hp ↦ hout1 p (hapart p (.inl hp)), hkept, hm1.df,
      (hm1.regs .rbx _ hrbx1).trans rfl, (hm1.regs .r12 _ hr121).trans ?_⟩
    show (Sym.load 1 0 8).eval env = F.e
    rw [load0_eval (by rw [hb1]; exact hinv.env.data), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact task_loop hp hC hCI hcn (c.stop - c.start - 1) c.start st1 (by omega) le_rfl hpc1 hL
    ((hm1.regs .rcx _ hrcx1).trans hrdx')
    ((reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hk1 (by simp)).trans hrsi')

/-- **The fixups trampoline meets the job's contract**: placed at `k`, with a stack of `S ≥ 208`
bytes (its six pushes and its 152-byte frame), on every claim of the fixups' job its effect is the
claim's tasks (`fixupsTask`), or it panics. It needs no readiness of the claims and keeps no heap.
It writes only the segments' counts and its stack, off the runtime's state (`OffRt`), so the
runtime's state and the workers' scratches stay as they were. -/
theorem fixupsTrampoline_spec (hp : Placed code k) (rt : ProverAsm.Runtime.Runtime) {S T : Nat}
    (tbs : Nat → BitVec 64) (off : Nat) (hS : 208 ≤ S) (F : FixupsLayout) (vt : BitVec 64)
    (fx : Nat → List (BitVec 64 × Nat)) (cell : BitVec 64) :
    ProverAsm.Runtime.JobSpec rt S T tbs off (finishFixupsJob F.data vt F.w F.L) cell
      (FixupsInv fx F) (F.J fx) (fun _ _ ↦ True)
      (regionsEff (fixupsTask fx F.w F.L) ((F.L + F.w - 1) / F.w)) Eq (fun _ ↦ []) := by
  intro _ c ⟨hc, hcn, _⟩ σ lines m ⟨⟨hrdi, hrsi, hrdx, hst, _, hJ, _, hinv, _, hdf⟩, _, hrt, htls, hoff⟩
  refine (trampoline_run (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) hp hS hc hcn hrdi hrsi hrdx hst hJ hinv
    ⟨fun _ _ ↦ ⟨trivial, trivial⟩, fun _ _ ↦ trivial, fun _ _ _ _ _ _ _ _ ↦ ⟨trivial, trivial⟩⟩).step1.mono fun st h ↦ ?_
  rcases h with h | ⟨hpc, hrsp, hso, hsv, hdf'⟩
  · exact .inr h
  refine .inl ⟨hpc, hrsp, σ, lines, ⟨⟨_, rfl, fun p hp ↦ hso p fun h ↦ hp (Or.inl h)⟩, ⟨hsv.1, fun p _ h ↦ hsv.2 p h⟩,
    hdf'.trans hdf, ?_⟩, ?_⟩
  · -- The hole: the claim writes only the segments' counts, data memory, and its stack.
    refine ProverAsm.Runtime.HoleKept.of_sameOutside
      (R := fun p ↦ scratch m S p ∨ ∃ e < F.L, ProverAsm.Runtime.segReg fx e p) (fun p hp ↦ ?_) fun p hp ↦
        hp.elim (hst.isSome_of_scratch le_rfl) fun ⟨e, he, x, hx, hin⟩ ↦ (hinv.mapped e he x hx).isSome_of_inRange hin
    rw [hso p fun h ↦ hp (.inl h)]
    exact tasks_same fx F _ m.dmem p fun ⟨e, he, hr⟩ ↦ hp (.inr ⟨e, he, hr⟩)
  -- Memory changed only in the job's bytes and the stack.
  have hW : SameOutside m.dmem st.data.dmem
      (fun p ↦ F.J fx p ∨ ProverAsm.Runtime.scratchRet m S p) := fun p hp ↦ by
    rw [hso p fun h ↦ hp (Or.inr (by
      simp only [scratch, ProverAsm.Runtime.scratchRet, InRange] at h ⊢; omega))]
    exact tasks_same fx F _ m.dmem p fun ⟨e, he, hr⟩ ↦ hp (.inl (.inr ⟨e, he, hr⟩))
  exact ⟨ProverX64V3Clmul.Runtime.rtStep_of_offRt hrt htls hsv.2 hW hoff, fun _ h ↦ (nomatch h)⟩

end

end ProverX64V3Clmul.Pool.Fixups
