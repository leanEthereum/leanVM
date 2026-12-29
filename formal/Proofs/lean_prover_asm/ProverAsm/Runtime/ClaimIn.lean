module

public import ProverAsm.Runtime.BarFix
public import ProverAsm.Runtime.Placed
public import ProverX64V3Clmul.Runtime.Common

/-!
# A dispatch whose claims are confined walks that leave the runtime alone

- `ClaimRunIn`: the walk of such a job's claim, from the pool's `ClaimPre` alone: each step reads only the bytes `R c`, the claim's bytes
  `W c` and its stack with the return address, and writes only `W c` and its stack; at the return memory is the claim's effect `eff c`
  off its stack; or the claim stops at `stop`. A step may be a call of `memcpy`, `memmove`, `memset` or `bcmp` (`RunStepIn`).
- `DispatchAt`: what a site shows of its call of `drain`: the pool's contract's own premises, the site's wait included (`QuietWait`), and the
  pool's bytes (`BarFix`). `JobOk`: the job's bytes are off all of these.
- `ClaimRunIn.dispatch`: from them, the pool's one contract `DrainSpecMachine` takes the machine from the opening of the dispatch to the end of the
  site's wait, `out`, in a state of the site's own invariant `I`, where memory is as `DrainPost` says of the sequential view of the call,
  but for what the pool's threads may write (`LateFree`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The byte `q` is in the GOT slot of one of the C library's functions that a claim calls inside a segment (`MemCallIn`). -/
def CallGot [Kraken.Labels] (q : BitVec 64) : Prop :=
  ∃ l ∈ ["memcpy", "memmove", "memset", "bcmp"], InRange (gotAddr l) 8 q

/-- **The runtime's GOT slots as a claim finds them at its entry**: each holds its function, off the claim's stack. -/
def GotSeen [Kraken.Labels] (m : MachineData) (S : Nat) : Prop :=
  (∀ l ∈ runtimeSyms, WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8) ∧
    ∀ q, scratchRet m S q → GotApart q 1

/-- **The confined walk of a claim that leaves the runtime alone** (see the module's docstring). -/
def ClaimRunIn [Host] (rt : Runtime) (S T : Nat) (job : Job) (cell : BitVec 64) (Inv : DataMem → Prop)
    (J : BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (W R : Claim → BitVec 64 → Prop) (stop : MachineState → Prop) : Prop :=
  ∀ c, ClaimOf T job.tasks c → ∀ m, ClaimPre S job cell Inv J (fun _ _ ↦ True) c m → GotSeen m S →
    Eventually (RunStepIn Host.exe rt (fun q ↦ R c q ∨ W c q ∨ scratchRet m S q) (fun q ↦ W c q ∨ scratchRet m S q))
      (fun st ↦ RetOf (fun m m' ↦ SameOutside (eff c m.dmem) m'.dmem (scratch m S) ∧ Saved m m' ∧ m'.df = false) m st ∨
        stop st) ⟨m, job.entry⟩

/-- **The job's bytes at the call of `drain`**: `J` mapped and off `drain`'s stack, the workers' numbers, the pool's bytes and
the runtime's state; a claim reads `J` and the GOT slots of `CallGot`, and writes bytes of `J` that the pool's code does not read. -/
structure JobOk [Kraken.Labels] (D : Disp) (J : BitVec 64 → Prop) (R W : Claim → BitVec 64 → Prop) : Prop where
  mapped : ∀ q, J q → (D.m.dmem.get? q).isSome
  off : ∀ q, J q → ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧ ¬ D.Barred q ∧ OffRt D.σ D.T D.tbs D.off D.lines q
  reads : ∀ c q, ClaimOf D.T D.job.tasks c → R c q → J q ∨ CallGot q
  writes : ∀ c q, ClaimOf D.T D.job.tasks c → W c q → J q ∧ ¬ D.Fixed q

/-- The boundaries of such a claim: its entry, with its bytes as at the dispatch's start, and its return. -/
structure InB (D : Disp) (R W : Claim → BitVec 64 → Prop) (c : Claim) (m0 : MachineData) (i : Nat) (tk : List (BitVec 64 × Nat))
    (st : MachineState) : Prop where
  line : ∃ line, ScratchAt st.data.dmem (scratchCell (D.tbs c.worker) D.off) line ∧ tk = lineTok line
  entry : i = 0 → st.pc = D.job.entry ∧ (∃ d, st.data = { m0 with dmem := d }) ∧
    ClaimPre D.S D.job D.cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) c m0 ∧
    (∀ q, D.Local q → st.data.dmem.get? q = m0.dmem.get? q) ∧ ∀ q, R c q ∨ W c q → st.data.dmem.get? q = D.mem.get? q
  ret : 0 < i → st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧ st.data.df = false

/-- **What a dispatch leaves whose claims keep no block**, from the call `m` of `drain` to `m'`, with the runtime at `σ'` and the scratches' lines at `lines'`: `DrainPost`'s
clauses for these (`DrainEnd.post`), with the state `σ'` named. -/
structure DrainEnd [Kraken.Labels] (S T : Nat) (job : Job) (c : Nat) (eff : Claim → DataMem → DataMem) (Free : BitVec 64 → Prop) (rt : Runtime)
    (σ : RtState) (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat) (m m' : MachineData) (σ' : RtState)
    (lines' : Nat → BitVec 64 × Nat) : Prop where
  run : ∃ cs, Tiles T c job.tasks cs ∧ SameOutside (runClaims eff cs m.dmem) m'.dmem (fun q ↦ scratch m (S + drainFrame) q ∨
    (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts (reg m .rdi) q) ∨ Free q ∨
      (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q))
  step : RtStep rt T tbs off σ lines σ' lines' m m'
  heap : JobHeap σ' T tbs off lines' (fun _ ↦ []) m'.dmem
  new : NewLiveIn σ σ' T lines lines' []
  hole : HoleKept m m'
  saved : SavedOff (RtMem σ T lines m.dmem) m m'
  df : m'.df = false

/-- **A dispatch**: what the pool's one contract asks of the site and of the pool besides the claims' code (`DrainSpecMachine`), with the machine at `o`,
which opens the dispatch, `m` the sequential view of the call of `drain`, `J` the site's states before the call (`QuietOpen`), and `I` those after it
(`QuietWait`), to the instruction `out`. -/
structure DispatchAt [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job) (cell : BitVec 64) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (wp : BitVec 64) (o : MachineState) (m : MachineData) (slot priv : BitVec 64 → Prop) (out : Int64)
    (J I stop : MachineState → Prop) : Prop where
  pre : DrainPre S T job cell 0 0 m
  cellEq : cell = tbs 0 + addrOf workerIdDtpoffLabel
  rtAt : RtAt rt σ m.dmem
  tls : TlsScratch σ T tbs off lines m.dmem
  cells : CellsGot T tbs off
  loc : ∀ p, scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p
  there : PoolThere S T tbs off cell σ lines job wp m
  room : CounterRoom T job.tasks 0
  entry0 : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0
  exited0 : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolExited) 8 0
  opened : ∃ μ, QuietOpen Host.exe rt S T wp σ slot priv o m J μ
  quiet : QuietWait Host.exe (reg m .rdi) slot m J out I
  stops : StopsOk stop
  slots : ∀ stk mem, (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem).SlotsOk
  pool : ∀ stk mem, BarFix (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem)

end

public section

/-- Those slots are the runtime's GOT slots. -/
theorem CallGot.not_apart [Kraken.Labels] {q : BitVec 64} (h : CallGot q) : ¬ GotApart q 1 := by
  obtain ⟨l, hl, h⟩ := h
  refine fun ha ↦ ha l ?_ (q - gotAddr l).toNat h ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> simp [runtimeSyms]
  · rw [BarFix.at_off]
    exact BarFix.self q

/-- They are mapped where the slots hold their functions. -/
theorem CallGot.mapped [Kraken.Labels] {q : BitVec 64} (h : CallGot q) {σ : RtState} {d : DataMem} (hg : GotSlots σ d) :
    (d.get? q).isSome := by
  obtain ⟨l, hl, h⟩ := h
  refine BarFix.mapped (hg.1 l ?_).1.1 h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> simp [runtimeSyms]

theorem CallGot.free [Kraken.Labels] {D : Disp} (hB : BarFix D) {q : BitVec 64} (h : CallGot q) : ¬ D.Barred q := by
  obtain ⟨l, hl, h⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> exact hB.got _ (by simp [runtimeSyms]) (by decide) q h

theorem DrainEnd.post [Kraken.Labels] {S T : Nat} {job : Job} {c : Nat} {eff : Claim → DataMem → DataMem} {Free : BitVec 64 → Prop} {rt : Runtime}
    {σ σ' : RtState} {tbs : Nat → BitVec 64} {off : Nat} {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData} {Keep : Prop}
    (h : DrainEnd S T job c eff Free rt σ tbs off lines m m' σ' lines') :
    DrainPost S T job c eff Eq Free rt σ tbs off lines (fun _ ↦ []) Keep m m' :=
  let ⟨cs, h1, h2⟩ := h.run
  ⟨⟨cs, cs, _, σ', lines', h1, .refl _, rfl, h2, h.step, h.heap, fun _ ↦ h.new, h.hole⟩, h.saved, h.df⟩

theorem inRange_ofNat {a : BitVec 64} {n i : Nat} (hi : i < n) (hn : n ≤ 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt
  omega

/-- A run under `RunStepIn` within `Rd` and `Wr` is one within any larger sets. -/
theorem runStepIn_mono [Kraken.Labels] {rt : Runtime} {Rd Wr Rd' Wr' : BitVec 64 → Prop} (hRd : ∀ q, Rd q → Rd' q)
    (hWr : ∀ q, Wr q → Wr' q) {exe : Executable} {st : MachineState} {post : MachineState → Prop}
    (h : RunStepIn exe rt Rd Wr st post) : RunStepIn exe rt Rd' Wr' st post := by
  rcases h with h | ⟨S, h0, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, h0, h1, h2, h4, h5, h6, h7⟩ |
    ⟨S, h0, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, h0, h1, h2, h4, h5, h6, h7⟩
  · exact .inl (allIn_mono hRd hWr (fun _ h ↦ h) _ h)
  · exact .inr (.inl ⟨S, h0, h1, h2, h3, h4, fun q hq ↦ hRd q (h5 q hq), fun q hq ↦ hWr q (h6 q hq), h7⟩)
  · exact .inr (.inr (.inl ⟨S, h0, h1, h2, h4, fun q hq ↦ hRd q (h5 q hq), fun q hq ↦ hWr q (h6 q hq), h7⟩))
  · exact .inr (.inr (.inr (.inl
      ⟨S, h0, h1, h2, h3, h4, fun q hq ↦ hRd q (h5 q hq), fun q hq ↦ hWr q (h6 q hq), h7⟩)))
  · exact .inr (.inr (.inr (.inr ⟨S, h0, h1, h2, h4, fun q hq ↦ hRd q (h5 q hq), fun q hq ↦ hWr q (h6 q hq), h7⟩)))

section
variable [Host] {D : Disp} {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
  {W R : Claim → BitVec 64 → Prop}

/-- A byte of the job in the machine's memory. -/
theorem JobOk.job (E : EntryAt D) (P : Placed D.S D.T D.stk D.σ D.m D.mem) (h : JobOk D J R W) {q : BitVec 64} (hq : J q) :
    ¬ D.Local q ∧ D.mem.get? q = D.m.dmem.get? q ∧ (D.mem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.mem q := by
  have hm := h.mapped q hq
  obtain ⟨h1, h3, hb, h5, -, h7⟩ := h.off q hq
  have h2 := E.not_ctr hb
  have hs := P.off hm h1
  refine ⟨?_, P.eq hs, P.mapped hm, fun hr ↦ ?_⟩
  · exact fun hl ↦ (show D.Stacks q ∨ D.Id q ∨ D.Ctr q from hl).elim
      (fun h ↦ (show (∃ w < D.T, D.Stk w q) ∨ scratch D.m (D.S + drainFrame) q from h).elim hs h1) fun h ↦ h.elim h3 h2
  · rcases P.rtMem hr with h | h | ⟨w, hw, h⟩
    · exact h5 h
    · exact not_isSome h hm
    · exact h7 w hw (.inr h)

/-- A byte that a claim uses in the machine's memory. -/
theorem JobOk.use (E : EntryAt D) (hB : BarFix D) (P : Placed D.S D.T D.stk D.σ D.m D.mem) (h : JobOk D J R W) {c : Claim}
    (hc : ClaimOf D.T D.job.tasks c) {q : BitVec 64} (hq : R c q ∨ W c q) :
    ¬ D.Local q ∧ D.mem.get? q = D.m.dmem.get? q ∧ (D.mem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧
      ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q := by
  rcases hq.elim (h.reads c q hc) (fun hq ↦ .inl (h.writes c q hc hq).1) with hq | hq
  · obtain ⟨h1, h2, h3, h4⟩ := h.job E P hq
    obtain ⟨-, -, h5, h6⟩ := h.off q hq
    exact ⟨h1, h2, h3, h4, h5, fun w hw hc ↦ h6.2.2 w hw (.inl hc)⟩
  · have O := E.ok P
    have hn := hq.not_apart
    obtain ⟨h1, h2, h3⟩ := E.fix q (.inr (.inr (.inr (.inr (.inr (.inl hn))))))
    have hm := hq.mapped E.rt.2.2
    exact ⟨fun hl ↦ hn (O.loc q hl).1.2.1, P.eq (P.off hm h1), P.mapped hm, fun hr ↦ h2 (P.rtMem hr), hq.free hB, h3⟩

/-- **A job of such claims is a `LocalJob`** of one segment; each claim's bytes hold what `eff` writes from `drain`'s entry memory. -/
theorem ClaimRunIn.localJob (E : EntryAt D) (hB : BarFix D) (P : Placed D.S D.T D.stk D.σ D.m D.mem)
    (hrun : ClaimRunIn D.rt D.S D.T D.job D.cell Inv J eff W R D.stop) (hc : Confined eff W R D.cell)
    (hap : ∀ c c', ClaimOf D.T D.job.tasks c → ClaimOf D.T D.job.tasks c' → RangesApart c c' → ∀ q, W c q →
      ¬ W c' q ∧ ¬ R c' q) (hJ : JobOk D J R W)
    (hInv : ∀ c d, ClaimOf D.T D.job.tasks c → (∀ q, R c q ∨ W c q → d.get? q = D.m.dmem.get? q) →
      (∀ q, J q → (d.get? q).isSome) → Inv d) :
    LocalJob D False True R W (fun c bs M ↦ bs = [] ∧ ∀ q, W c q → M.get? q = (eff c D.m.dmem).get? q) (fun _ ↦ 1) (InB D R W) where
  pos _ := Nat.zero_lt_one
  apart := hap
  bytes c q hco hq := by
    obtain ⟨h1, -, h2, h3, h4, h5⟩ := hJ.use E hB P hco hq
    exact ⟨h1, h2, h3, h4, h5⟩
  fixed c q hco hq := (hJ.writes c q hco hq).2
  frame _ _ _ _ _ h hag := ⟨h.1, fun q hq ↦ (hag q (.inr (.inl hq))).trans (h.2 q hq)⟩
  start c m0 tk hco hcp _ _ hag _ hline :=
    ⟨hline, fun _ ↦ ⟨rfl, ⟨_, rfl⟩, hcp, fun _ _ ↦ rfl, hag⟩, fun h ↦ absurd h (Nat.lt_irrefl 0)⟩
  stable c m0 i tk st M' hco hb hmt _ hag := by
    obtain ⟨line, hl, ht⟩ := hb.line
    refine ⟨⟨line, LocalJob.scratchAt_congr hl (fun q hq ↦ hag q (.inr (.inr (.inr (.inl hq))))) ?_, ht⟩, fun hi ↦ ?_, hb.ret⟩
    · exact LocalJob.mapped_line (γ := ⟨D.σ, fun _ ↦ tk, fun _ ↦ False⟩) (w := 0) ht hmt
    · obtain ⟨hpc, ⟨d, hd⟩, hcp, hloc, hagD⟩ := hb.entry hi
      refine ⟨hpc, ⟨M', ?_⟩, hcp, fun q hq ↦ (hag q (.inl hq)).trans (hloc q hq),
        fun q hq ↦ (hag q (.inr (hq.imp id .inl))).trans (hagD q hq)⟩
      show { st.data with dmem := M' } = _
      rw [hd]
  walk c m0 i γ st hco hi hb hg hstk hpl _ _ _ htok _ := by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    obtain ⟨line, hline, htk⟩ := hb.line
    obtain ⟨hpc, ⟨d, hd⟩, hcp, hloc, hagD⟩ := hb.entry rfl
    obtain ⟨m, pc⟩ := st
    simp only at hpc hd hloc hagD hline hg hpl
    cases hpc
    cases hd
    have O := E.ok P
    obtain ⟨p1, p2, p3, p4, p5, -, p7, -, -, p10⟩ := hcp
    have hroom : D.S + 8 ≤ 2 ^ 64 := by have := p4.1; have := p4.2.1; omega
    have hstl : ∀ q, scratchRet m0 D.S q → D.Local q := fun q h ↦ LocalJob.scratch_local hstk hco h
    have hstk' : ∀ q, scratchRet m0 D.S q → D.Stacks q := fun q h ↦ .inl ⟨_, hco.2.2, LocalJob.scratch_stk hstk h⟩
    have plL := fun q (h : D.Local q) ↦ hpl q (O.loc q h).2 fun h' ↦ O.loc_src h (src_iff.2 h')
    have plJ := fun q (h : J q) ↦ hpl q (hJ.job E P h).2.2.1 (hJ.job E P h).2.2.2
    have hWJ : ∀ q, W c q → J q := fun q h ↦ (hJ.writes c q hco h).1
    have hagE : ∀ q, R c q ∨ W c q → d.get? q = D.m.dmem.get? q := fun q hq ↦ (hagD q hq).trans (hJ.use E hB P hco hq).2.1
    have hcellW : ∀ i < 8, d.get? (D.cell + BitVec.ofNat 64 i) = m0.dmem.get? (D.cell + BitVec.ofNat 64 i) := fun i hi ↦
      hloc _ (.inr (.inl (.inl (inRange_ofNat hi (by decide)))))
    have hrunC := hrun c hco { m0 with dmem := d } ⟨p1, p2, p3, ⟨p4.1, p4.2.1, fun i hi ↦ (plL _ (hstl _ (inRange_ofNat hi hroom))).1⟩, p5,
      fun p h1 h2 ↦ (hJ.job E P h2).1 (hstl p h1), LocalJob.wordAt_congr p7 hcellW, hInv c d hco hagE fun q hq ↦ (plJ q hq).1, trivial, p10⟩
      ⟨fun l hl ↦ ⟨(hg.1.2.2.1 l hl).1, (hg.1.2.2.1 l hl).2.1⟩, fun q hq ↦ (O.loc q (hstl q hq)).1.2.1⟩
    refine Eventually.monoR (Eventually.of_imp (fun s Q h ↦ runStepIn_mono
      (Rd' := jRd D False R W c m0 γ) (Wr' := jWr D False W c m0 γ) (fun q h ↦ ?_) (fun q h ↦ h.imp_right .inl) h) hrunC) fun st' h ↦ ?_
    · rcases h with h | h | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
    rcases h with ⟨hpc', hsp', heff, ⟨hr', hk⟩, hdf'⟩ | h
    rotate_left
    · exact .inl h
    refine .inr (.inl ?_)
    have hso : ∀ q, ¬ (W c q ∨ scratchRet m0 D.S q) → st'.data.dmem.get? q = d.get? q := fun q hq ↦
      (heff q fun h ↦ hq (.inr (BarFix.toRet h))).trans (hc.1 c _ q fun h ↦ hq (.inl h))
    have touch : ∀ q, (d.get? q).isSome = false ∨ γ.rt.own q → st'.data.dmem.get? q = d.get? q := by
      refine fun q hq ↦ hso q fun h ↦ ?_
      obtain ⟨a1, a2, -⟩ := h.elim (fun h ↦ plJ q (hWJ q h)) fun h ↦ plL q (hstl q h)
      exact hq.elim (fun h ↦ by rw [show (d.get? q).isSome = true from a1] at h; cases h) a2
    have hg' : GhostOk D.rt D.T γ st'.data.dmem := by
      refine LocalJob.ghostOk_congr hg (fun q hq ↦ touch q (.inr hq)) hk fun l hl i hi ↦ hso _ ?_
      rintro (h | h)
      · exact (hJ.off _ (hWJ _ h)).2.2.2.2.1 l hl i hi (by simp [InRange])
      · exact (O.loc _ (hstl _ h)).1.2.1 l hl i hi (by simp [InRange])
    have hline' : ∃ line, ScratchAt st'.data.dmem (scratchCell (D.tbs c.worker) D.off) line ∧ γ.tok c.worker = lineTok line := by
      refine ⟨line, LocalJob.scratchAt_congr hline (fun q hq ↦ hso q ?_) ?_, htk⟩
      · rintro (h | h)
        · exact (hJ.off q (hWJ q h)).2.2.2.2.2 _ hco.2.2 (.inl hq)
        · exact O.cell_loc hco.2.2 hq (hstl q h)
      · exact LocalJob.mapped_line (γ := γ) htk fun b hb ↦ (hg'.1.2.1.2.2 b (hg'.2.1 _ hco.2.2 b hb)).1
    have hret : retOf { m0 with dmem := d } = retOf m0 := ProverX64V3Clmul.Runtime.retOf_congr rfl fun i hi ↦ hloc _ (hstl _ (by
      have := inRange_ofNat (a := rspOf m0 - BitVec.ofNat 64 D.S) (i := D.S + i) (n := D.S + 8) (by omega) hroom
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this))
    refine ⟨γ, [], ⟨hline', fun h ↦ absurd h (Nat.succ_ne_zero 0), fun _ ↦ ⟨hpc'.trans hret, hsp', hr', hdf'⟩⟩, hg',
      ⟨fun q _ h ↦ hk q h, fun _ _ ↦ rfl, fun b hb ↦ .inl hb, fun q hq ↦ .inl hq, fun b hb hn ↦ absurd hb hn,
        fun b hb ↦ .inl hb, fun q hq ↦ .inl hq, rfl, rfl⟩, fun _ h ↦ h.elim, htok, fun _ ↦ hk, fun q hq ↦ .inl hq,
      fun b hb h ↦ .inr (h.resolve_left fun h ↦ h hb), fun b hb ↦ absurd hb List.not_mem_nil, fun p _ hn ↦ ?_,
      fun q hq ↦ hso q fun h ↦ hq (.inl ⟨h.imp_right .inl, fun hid ↦ ?_⟩), ?_⟩
    · rw [touch p (.inl (by rw [← Option.not_isSome] at hn; simpa using hn))]; exact hn
    · exact h.elim (fun h ↦ (hJ.off q (hWJ q h)).2.1 hid) fun h ↦ O.cell q hid (hstk' q h)
    · refine ⟨rfl, fun q hq ↦ ?_⟩
      have h1 : ¬ scratch m0 D.S q := fun h ↦ (hJ.job E P (hWJ q hq)).1 (hstl q (BarFix.toRet h))
      exact (heff q h1).trans (hc.2.1 c d D.m.dmem (fun p hp ↦ hagE p hp) q hq)
  done _ _ _ _ _ hb := ⟨(hb.ret Nat.zero_lt_one).1, (hb.ret Nat.zero_lt_one).2.1, (hb.ret Nat.zero_lt_one).2.2.1,
    (hb.ret Nat.zero_lt_one).2.2.2, hb.line⟩

omit [Host] in
/-- **What a dispatch of such claims leaves** from the real memory at the end of the wait, with the runtime at `γ.rt`: the claims do not use their
workers' scratches, so the `SCRATCH` cells stay as they were, and only what the pool's threads may write at a late start or while they wait (`LateFree`) is
left unstated. -/
theorem drainEnd_late [Kraken.Labels] {γ : Ghost} {m' : MachineData} (hc : Confined eff W R D.cell)
    (hap : ∀ c c', ClaimOf D.T D.job.tasks c → ClaimOf D.T D.job.tasks c' → RangesApart c c' → ∀ q, W c q →
      ¬ W c' q ∧ ¬ R c' q)
    (h : LocalReal D False W (fun c bs M ↦ bs = [] ∧ ∀ q, W c q → M.get? q = (eff c D.m.dmem).get? q) γ m'.dmem)
    (hregs : ∀ r, calleeSaved r = true → m'.regs.get64 r = D.m.regs.get64 r) (hdf : m'.df = false) :
    ∃ lines', DrainEnd D.S D.T D.job D.first eff (LateFree D.σ D.wp D.T D.tbs) D.rt D.σ D.tbs D.off D.lines D.m m' γ.rt lines' := by
  obtain ⟨⟨cs, gs, lines', h1, h2, -, hU, h3, h4, h5, h6, -, h7⟩, -⟩ := h
  have hgs : cs.flatMap gs = [] := by
    rw [List.flatMap_eq_nil_iff]
    exact fun c hc ↦ (h2 c hc).1.1
  rw [hgs] at h4
  obtain ⟨r1, r2⟩ := runClaims_local hc hap D.m.dmem cs h1.claimOf h1.pairwise D.m.dmem fun _ _ _ _ ↦ rfl
  refine ⟨lines', ⟨cs, h1, fun q hq ↦ ?_⟩, h3, fun _ h ↦ (nomatch h), h4, h5, ⟨hregs, h6⟩, hdf⟩
  simp only [not_or, not_and, Classical.not_not] at hq
  obtain ⟨n1, ⟨n2, n3⟩, nl, n4⟩ := hq
  have hrt : ¬ RtMem D.σ D.T D.lines D.m.dmem q := by
    intro h
    obtain ⟨b, hb, hb', hn, -⟩ := n4 h
    rcases h4 b hb hb' with h | ⟨i, hi, e⟩
    · cases h
    · exact hn i hi e
  by_cases hw : ∃ c ∈ cs, W c q
  · obtain ⟨c, hcs, hw⟩ := hw
    rw [r2 c hcs q hw]
    exact (h2 c hcs).1.2 q hw
  · rw [r1 q fun c hcs h ↦ hw ⟨c, hcs, h⟩]
    by_cases hs : ∃ w < D.T, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
    · obtain ⟨w, hwT, hs⟩ := hs
      exact (hU id).2 w hwT q hs
    refine h7 q ?_
    rintro ((h | h | h | h) | h | h | h)
    · exact n1 h
    · exact n2 h
    · exact n3 h
    · exact nl h
    · exact hrt h
    · exact hs h
    · exact hw h

end

section
variable [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}

omit [Host] in
/-- The workers' array is where the `Pool` says. -/
theorem there_wp [Kraken.Labels] (h : PoolThere S T tbs off cell σ lines job wp m) :
    BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp := by
  rw [h.array.1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `drain`'s entry in the machine's terms. -/
theorem DispatchAt.entry (h : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop) (stk : Nat → BitVec 64) (mem : DataMem) :
    EntryAt (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) := by
  have hB := h.pool stk mem
  have hth := h.there
  obtain ⟨hst, -, -, -, hcw, -, hww, -, -⟩ := h.pre
  have hnum : ∀ q, InRange cell 8 q → OffRt σ T tbs off lines q ∧ ¬ scratchRet m (S + drainFrame) q := fun q hq ↦
    hth.far q (.inr (.inl (.inr (.inr hq))))
  have hctr : ∀ q, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q → OffRt σ T tbs off lines q := fun q hq ↦
    (hth.far q (.inl ⟨hth.two, .inl (BarFix.sub hq (by decide) (by decide))⟩)).1
  refine ⟨hth.ids, fun _ ↦ rfl, h.rtAt, h.tls, ?_, ?_, hB.bar, hB.fix, ?_⟩
  · rintro q (hq | (hq | ⟨hid, w, hw, hq⟩) | hq)
    · exact ⟨h.loc q (BarFix.toRet hq), BarFix.mapped hst.2.2 (BarFix.toRet hq)⟩
    · exact ⟨(hnum q hq).1, BarFix.mapped hww.1 hq⟩
    · exact ⟨(hid w hw q hq).1, (hid w hw q hq).2.1⟩
    · exact ⟨hctr q hq, BarFix.mapped hcw.1 hq⟩
  · rintro q (hq | ⟨hid, w, hw, hq⟩) hs
    · exact (hnum q hq).2 (BarFix.toRet hs)
    · exact (hid w hw q hq).2.2.1 (BarFix.toRet hs)
  · have e := there_wp hth
    subst e
    exact hth

/-- **A dispatch of such claims from the pool's one contract, from the opening of the dispatch to the end of the site's wait**: a claim stops, or the
site is at `out` in a state of `I`, the wait over, memory is as `DrainEnd` says of the sequential view `m`, but for what the pool's threads may write
(`LateFree`), and the entries of the workers' array are as `Woken` says. -/
theorem ClaimRunIn.dispatch (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop}
    (hrun : ClaimRunIn rt S T job cell Inv J eff W R stop) (hc : Confined eff W R cell)
    (hap : ∀ c c', ClaimOf T job.tasks c → ClaimOf T job.tasks c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R W)
    (hInv : ∀ c d, ClaimOf T job.tasks c → (∀ q, R c q ∨ W c q → d.get? q = m.dmem.get? q) → (∀ q, J q → (d.get? q).isSome) → Inv d) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := st.data.dmem } σ' lines') ∧
        Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have e := there_wp hA.there
  subst e
  obtain ⟨μ, hopen⟩ := hA.opened
  refine (hd T job 0 σ tbs lines (fun γ d ↦ LocalReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) False W
    (fun c bs M ↦ bs = [] ∧ ∀ q, W c q → M.get? q = (eff c m.dmem).get? q) γ d) slot out priv J₀ I stop μ _ o m hA.pre hA.cellEq hA.rtAt hA.tls hA.cells
    hA.loc hA.there hA.room hA.entry0 hA.exited0 hopen hA.quiet hA.stops fun stk mem P ↦ ⟨hA.slots stk mem, ?_⟩).mono fun st h ↦ h.imp_right ?_
  · have E := hA.entry stk mem
    exact LocalJob.dispatch E P (ClaimRunIn.localJob (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) E
      (hA.pool stk mem) P hrun hc hap (hJ stk mem) hInv)
  · rintro ⟨hpc, hi, ⟨j, -, hw⟩, γ, hγ⟩
    exact ⟨hpc, hi, ⟨j, hw⟩, ⟨γ.rt, drainEnd_late (m' := { m with dmem := st.data.dmem }) (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) hc hap hγ
      (fun _ _ ↦ rfl) hA.pre.2.2.2.2.2.2.2.2⟩, hγ.2⟩

#guard_axioms ClaimRunIn.localJob
#guard_axioms ClaimRunIn.dispatch

end

end

end ProverAsm.Runtime
