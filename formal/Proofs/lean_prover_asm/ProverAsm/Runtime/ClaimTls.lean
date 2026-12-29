module

public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Runtime.RtCuts
public import ProverAsm.Runtime.Order

/-!
# A dispatch whose claims fold into their worker's slot, with calls of `__tls_get_addr`

The job of `drain_into_slots` (`crates/prover/parallel`): a claim asks `__tls_get_addr` for its thread's `WORKER_ID`, and folds its tasks
into the slot of this worker. It writes nothing else, and the slot holds no heap block.

- `ClaimRunTls`: the confined walk of such a claim, from the pool's `ClaimPre` alone. While a call of `__tls_get_addr` runs, other
  claims run too: after it the walk goes on from every memory that agrees on the claim's own bytes (`TlsGo`), so a job states no
  invariant for the time between.
- `ClaimRunTls.slotJob`: a job of such claims is a `SlotJob`, each call one more segment; worker `w`'s slot `V w` holds the effect of
  `w`'s claims, in their order, on the memory of `drain`'s entry.
- `ClaimRunTls.dispatch`: as `ClaimRunIn.dispatch`, with the same result: memory is the effect of the claims one after the other.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The word that holds the number of the claim's worker, in the block `tb` that `__tls_get_addr` gives it. -/
def Num [Kraken.Labels] (tb q : BitVec 64) : Prop := InRange (tb + addrOf workerIdDtpoffLabel) 8 q

/-- What a claim finds at its entry of its own thread's number: the number `w`, off its stack and the job's bytes. -/
structure NumSeen [Kraken.Labels] (S : Nat) (J : BitVec 64 → Prop) (tb : BitVec 64) (w : Nat) (m : MachineData) : Prop where
  word : WordAt m.dmem (tb + addrOf workerIdDtpoffLabel) 8 w
  noWrap : NoWrap (tb + addrOf workerIdDtpoffLabel) 8
  stack : ∀ q, Num tb q → ¬ scratchRet m S q
  job : ∀ q, Num tb q → ¬ J q

/-- The bytes a claim may read: its own `R` and `W`, its stack with the return address, and its worker's number.
No other claim changes one of them, and the runtime owns none. -/
def Mine [Kraken.Labels] (S : Nat) (tb : BitVec 64) (R W : BitVec 64 → Prop) (m : MachineData) (q : BitVec 64) : Prop :=
  R q ∨ W q ∨ scratchRet m S q ∨ Num tb q

/-- A stretch of a claim entered at `m`, from memory `d` to `d'`: it wrote only `W` and the claim's stack. -/
def Stretch (S : Nat) (W : BitVec 64 → Prop) (m : MachineData) (d d' : DataMem) : Prop :=
  SameOutside d d' (fun q ↦ W q ∨ scratchRet m S q) ∧ Kept d d'

/-- **The claim calls `__tls_get_addr`** at `st`, with `S'` bytes of its stack for the callee: the `tls_index` at RDI is
among the bytes `R`. The runtime's part of the callee's precondition is not the claim's to prove. -/
structure TlsAt [Kraken.Labels] (rt : Runtime) (S S' : Nat) (R : BitVec 64 → Prop) (m : MachineData) (st : MachineState) :
    Prop where
  budget : rt.budget ≤ S'
  pc : st.pc = Kraken.label! "__tls_get_addr@PLT"
  stack : StackOk st.data S'
  sub : ∀ q, scratchRet st.data S' q → scratchRet m S q
  idx : ∀ q, InRange (reg st.data .rdi) 16 q → R q
  mapped : Mapped st.data.dmem (reg st.data .rdi) 16
  noWrap : NoWrap (reg st.data .rdi) 16
  df : st.data.df = false

/-- **What the claim knows when the call at `st` has returned** to `st'`: RAX is the address of the thread's variable, and
its own bytes are as they were, off the callee's stack. -/
structure TlsBack [Kraken.Labels] (S S' : Nat) (tb : BitVec 64) (R W : BitVec 64 → Prop) (m : MachineData)
    (st st' : MachineState) : Prop where
  pc : st'.pc = retOf st.data
  rsp : rspOf st'.data = rspOf st.data + 8#64
  regs : ∀ g, calleeSaved g = true → st'.data.regs.get64 g = st.data.regs.get64 g
  rax : reg st'.data .rax = tb + BitVec.ofNat 64 (wordOf st.data.dmem (reg st.data .rdi + 8#64) 8)
  df : st'.data.df = false
  mem : ∀ q, Mine S tb R W m q → ¬ scratch st.data S' q → st'.data.dmem.get? q = st.data.dmem.get? q
  mapped : ∀ q, Mine S tb R W m q → (st.data.dmem.get? q).isSome → (st'.data.dmem.get? q).isSome

/-- **The walk of a claim entered at `m` that has `k` more calls of `__tls_get_addr` to make**, from `st`, to `End`. After each call it
goes on from every memory `d'` that agrees on the claim's own bytes, with the job's bytes `J` mapped. -/
def TlsGo [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (R W J : BitVec 64 → Prop) (m : MachineData)
    (stop End : MachineState → Prop) : Nat → MachineState → Prop
  | 0, st => Eventually (RunStepIn Host.exe rt (Mine S tb R W m) (fun q ↦ W q ∨ scratchRet m S q))
      (fun st1 ↦ stop st1 ∨ Stretch S W m st.data.dmem st1.data.dmem ∧ End st1) st
  | k + 1, st => Eventually (RunStepIn Host.exe rt (Mine S tb R W m) (fun q ↦ W q ∨ scratchRet m S q))
      (fun st1 ↦ stop st1 ∨ Stretch S W m st.data.dmem st1.data.dmem ∧ ∃ S', TlsAt rt S S' R m st1 ∧
        ∀ st' d', TlsBack S S' tb R W m st1 st' →
          (∀ q, Mine S tb R W m q → d'.get? q = st'.data.dmem.get? q) → (∀ q, J q → (d'.get? q).isSome) →
          TlsGo rt S tb R W J m stop End k ⟨{ st'.data with dmem := d' }, st'.pc⟩) st

/-- The return of claim `c`, entered at `m`: its bytes hold its effect. -/
def ClaimEnd [Kraken.Labels] (eff : Claim → DataMem → DataMem) (W : Claim → BitVec 64 → Prop) (c : Claim) (m : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
    (∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g) ∧ st.data.df = false ∧
    ∀ q, W c q → st.data.dmem.get? q = (eff c m.dmem).get? q

/-- **The confined walk of a claim that calls `__tls_get_addr` `N c` times** and no other function that uses the runtime's memory; or
the claim stops at `stop`. -/
def ClaimRunTls [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (job : Job) (cell : BitVec 64)
    (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (W R : Claim → BitVec 64 → Prop)
    (N : Claim → Nat) (stop : MachineState → Prop) : Prop :=
  ∀ c, ClaimOf T job.tasks c → ∀ m, ClaimPre S job cell Inv J (fun _ _ ↦ True) c m → GotSeen m S →
    NumSeen S J (tbs c.worker) c.worker m →
    TlsGo rt S (tbs c.worker) (R c) (W c) J m stop (ClaimEnd eff W c m) (N c) ⟨m, job.entry⟩

/-- What claim `c` writes: its worker's slot. -/
abbrev slotW (V : Nat → BitVec 64 → Prop) (c : Claim) : BitVec 64 → Prop := V c.worker

/-- The slots `V` without heap blocks: worker `w`'s holds the effect of `w`'s claims, in their order, on the memory `e`. -/
def effSlots (V : Nat → BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (e : DataMem) : Slots :=
  ⟨V, fun _ _ ↦ [], fun w ks d ↦ ∀ q, V w q → d.get? q = (runClaims eff ks e).get? q⟩

/-- **A reduction into the slots `V`**: the slots are apart from each other and from what the claims read, and the claims' invariant `Inv` needs
only what the claim touches, and that the job's bytes are mapped. -/
structure Folds (T n : Nat) (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (eff : Claim → DataMem → DataMem)
    (V : Nat → BitVec 64 → Prop) (R : Claim → BitVec 64 → Prop) : Prop where
  conf : Confined eff (slotW V) R cell
  apart : ∀ w w' q, V w q → V w' q → w = w'
  reads : ∀ c w q, ClaimOf T n c → R c q → ¬ V w q
  slots : ∀ w < T, ∀ q, V w q → J q
  good : ∀ c d, Inv d → Inv (eff c d)
  inv : ∀ d0, Inv d0 → ∀ c d, ClaimOf T n c → (∀ q, R c q ∨ V c.worker q → d.get? q = d0.get? q) →
    (∀ q, J q → (d.get? q).isSome) → Inv d

/-- The boundaries of such a claim: its entry, with the pool's `ClaimPre` for `m0`; the return of each call, with the rest of the walk; and
its own return. -/
structure TlsB [Host] (D : Disp) (Inv : DataMem → Prop) (R : Claim → BitVec 64 → Prop) (V : Nat → BitVec 64 → Prop)
    (J : BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (N : Claim → Nat) (c : Claim) (m0 : MachineData) (i : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop where
  room : D.S + 8 ≤ 2 ^ 64
  stk : rspOf m0 = D.stk c.worker
  line : ∃ line, ScratchAt st.data.dmem (scratchCell (D.tbs c.worker) D.off) line ∧ tk = lineTok line
  inv : ∀ d, (∀ q, R c q ∨ V c.worker q → d.get? q = m0.dmem.get? q) → (∀ q, J q → (d.get? q).isSome) → Inv d
  reads : ∀ q, R c q → m0.dmem.get? q = D.m.dmem.get? q
  num : WordAt m0.dmem (D.tbs c.worker + addrOf workerIdDtpoffLabel) 8 c.worker
  entry : i = 0 → st.pc = D.job.entry ∧ (∃ d, st.data = { m0 with dmem := d }) ∧
    ClaimPre D.S D.job D.cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) c m0 ∧
    (∀ q, D.Local q → st.data.dmem.get? q = m0.dmem.get? q) ∧
    ∀ q, R c q ∨ V c.worker q → st.data.dmem.get? q = m0.dmem.get? q
  mid : 0 < i → i ≤ N c → ∃ d, (∀ q, D.Local q → d.get? q = m0.dmem.get? q) ∧
    (∀ q, R c q ∨ V c.worker q → d.get? q = m0.dmem.get? q) ∧
    ∀ d', (∀ q, Mine D.S (D.tbs c.worker) (R c) (V c.worker) m0 q → d'.get? q = st.data.dmem.get? q) →
      (∀ q, J q → (d'.get? q).isSome) →
      TlsGo D.rt D.S (D.tbs c.worker) (R c) (V c.worker) J { m0 with dmem := d } D.stop
        (ClaimEnd eff (slotW V) c { m0 with dmem := d }) (N c - i) ⟨{ st.data with dmem := d' }, st.pc⟩
  ret : N c < i → st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧ st.data.df = false

end

public section

/-- A byte that no claim of the list writes is as it was. -/
theorem runClaims_off {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop} {cell : BitVec 64} (hc : Confined eff W R cell)
    {q : BitVec 64} : ∀ (cs : List Claim) (d : DataMem), (∀ c ∈ cs, ¬ W c q) → (runClaims eff cs d).get? q = d.get? q
  | [], _, _ => rfl
  | c :: cs, d, h => (runClaims_off hc cs _ fun k hk ↦ h k (List.mem_cons_of_mem _ hk)).trans (hc.1 c d q (h c List.mem_cons_self))

section
variable {T n : Nat} {cell : BitVec 64} {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
  {V : Nat → BitVec 64 → Prop} {R : Claim → BitVec 64 → Prop}

theorem Folds.invs (F : Folds T n cell Inv J eff V R) : ∀ (ks : List Claim) (d : DataMem), Inv d → Inv (runClaims eff ks d)
  | [], _, h => h
  | c :: ks, _, h => F.invs ks _ (F.good c _ h)

/-- What a claim reads outside its slot, no claim changes. -/
theorem Folds.run_reads (F : Folds T n cell Inv J eff V R) {c : Claim} (hc : ClaimOf T n c) {q : BitVec 64} (hq : R c q) (ks : List Claim)
    (d : DataMem) : (runClaims eff ks d).get? q = d.get? q :=
  runClaims_off F.conf ks d fun k _ ↦ F.reads c k.worker q hc hq

/-- **A slot holds what its own worker's claims did**: the other workers' claims change nothing in it. -/
theorem Folds.run_own (F : Folds T n cell Inv J eff V R) (w : Nat) : ∀ (cs : List Claim), (∀ c ∈ cs, ClaimOf T n c) → ∀ d d' : DataMem,
    (∀ q, V w q ∨ (∃ c, ClaimOf T n c ∧ R c q) → d.get? q = d'.get? q) → ∀ q, V w q →
      (runClaims eff cs d).get? q = (runClaims eff (cs.filter (·.worker == w)) d').get? q
  | [], _, _, _, h, q, hq => h q (.inl hq)
  | k :: cs, hcs, d, d', h, q, hq => by
    have hk := hcs k List.mem_cons_self
    have rd : ∀ (e : DataMem) p, (∃ c, ClaimOf T n c ∧ R c p) → (eff k e).get? p = e.get? p := fun e p ⟨c, hc, hp⟩ ↦
      F.conf.1 k e p (F.reads c _ p hc hp)
    by_cases e : k.worker = w
    · rw [List.filter_cons_of_pos (by simp [e])]
      refine F.run_own w cs (fun c hc ↦ hcs c (List.mem_cons_of_mem _ hc)) _ _ (fun p hp ↦ ?_) q hq
      rcases hp with hp | hp
      · refine F.conf.2.1 k d d' (fun p hp ↦ h p ?_) p (by show V k.worker p; rw [e]; exact hp)
        exact hp.elim (fun hp ↦ .inr ⟨k, hk, hp⟩) fun hp ↦ .inl (e ▸ hp)
      · rw [rd d p hp, rd d' p hp]
        exact h p (.inr hp)
    · rw [List.filter_cons_of_neg (by simp [e])]
      refine F.run_own w cs (fun c hc ↦ hcs c (List.mem_cons_of_mem _ hc)) _ _ (fun p hp ↦ ?_) q hq
      rw [← h p hp]
      rcases hp with hp | hp
      · exact F.conf.1 k d p fun hk ↦ e (F.apart _ _ p hk hp)
      · exact rd d p hp

end

section
variable [Host] {D : Disp} {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
  {V : Nat → BitVec 64 → Prop} {R : Claim → BitVec 64 → Prop} {N : Claim → Nat}

omit [Host] in
/-- A worker's number is one of the numbers. -/
theorem EntryAt.num [Kraken.Labels] {D : Disp} (E : EntryAt D) {w : Nat} (hw : w < D.T) {q : BitVec 64} (h : Num (D.tbs w) q) : D.Id q :=
  .inr ⟨E.idsOk, w, hw, by rw [E.idAt]; exact h⟩

/-- **The walk from a boundary to the next**, each call one more segment, from the ghost state's own runtime state. -/
theorem ClaimRunTls.walkB (E : EntryAt D) (hB : BarFix D) (P : Placed D.S D.T D.stk D.σ D.m D.mem)
    (hrun : ClaimRunTls D.rt D.S D.T D.tbs D.job D.cell Inv J eff (slotW V) R N D.stop)
    (F : Folds D.T D.job.tasks D.cell Inv J eff V R) (hJ : JobOk D J R (slotW V))
    (hnw : ∀ w < D.T, NoWrap (D.tbs w + addrOf workerIdDtpoffLabel) 8) {c : Claim} {m0 : MachineData} {i : Nat} {γ : Ghost}
    {st : MachineState} (hco : ClaimOf D.T D.job.tasks c) (hi : i < N c + 1)
    (hb : TlsB D Inv R V J eff N c m0 i (γ.tok c.worker) st) (hg : GhostOk D.rt D.T γ st.data.dmem) (hstk : rspOf m0 = D.stk c.worker)
    (hpl : ∀ q, (D.mem.get? q).isSome → ¬ RtMem D.σ D.T D.lines D.mem q →
      (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q)
    (htok : ¬ False → ∀ b ∈ lineTok (D.lines c.worker), b ∈ γ.tok c.worker) :
    let K := effSlots V eff D.m.dmem
    let Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop := fun _ bs _ ↦ bs = []
    Eventually (RunStepIn Host.exe D.rt (jRd D False R (K.Wr (slotW V) m0) c m0 γ) (jWr D False (K.Wr (slotW V) m0) c m0 γ))
      (fun st₁ ↦ D.stop st₁ ∨
        SegPost D False False (K.Wr (slotW V) m0) (K.Done Q m0) (fun c ↦ N c + 1) (TlsB D Inv R V J eff N) c m0 i γ st (fun _ ↦ False) st₁ ∨
        FreeIn (D.rt.at γ.rt) (jRd D False R (K.Wr (slotW V) m0) c m0 γ) (jWr D False (K.Wr (slotW V) m0) c m0 γ) st₁
          (SegPost D False False (K.Wr (slotW V) m0) (K.Done Q m0) (fun c ↦ N c + 1) (TlsB D Inv R V J eff N) c m0 i γ st) ∨
        ReallocIn (D.rt.at γ.rt) (jRd D False R (K.Wr (slotW V) m0) c m0 γ) (jWr D False (K.Wr (slotW V) m0) c m0 γ) st₁
          (SegPost D False False (K.Wr (slotW V) m0) (K.Done Q m0) (fun c ↦ N c + 1) (TlsB D Inv R V J eff N) c m0 i γ st) ∨
        RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D False R (K.Wr (slotW V) m0) c m0 γ) (jWr D False (K.Wr (slotW V) m0) c m0 γ) st₁
          (SegPost D False False (K.Wr (slotW V) m0) (K.Done Q m0) (fun c ↦ N c + 1) (TlsB D Inv R V J eff N) c m0 i γ st
            fun _ ↦ False)) st := by
  intro K Q
  have O := E.ok P
  obtain ⟨line, hline, htk⟩ := hb.line
  have hiN : i ≤ N c := Nat.le_of_lt_succ hi
  have hstl : ∀ q, scratchRet m0 D.S q → D.Local q := fun q h ↦ LocalJob.scratch_local hstk hco h
  have hstk' : ∀ q, scratchRet m0 D.S q → D.Stacks q := fun q h ↦ .inl ⟨_, hco.2.2, LocalJob.scratch_stk hstk h⟩
  -- The bytes of `drain`'s own and of the job are mapped, not the runtime's and in no block.
  have plL := fun q (h : D.Local q) ↦ hpl q (O.loc q h).2 fun h' ↦ O.loc_src h (src_iff.2 h')
  have plJ := fun q (h : J q) ↦ hpl q (hJ.job E P h).2.2.1 (hJ.job E P h).2.2.2
  have hWJ : ∀ q, V c.worker q → J q := F.slots _ hco.2.2
  have numL : ∀ q, Num (D.tbs c.worker) q → D.Local q := fun q h ↦ .inr (.inl (E.num hco.2.2 h))
  have plM : ∀ q, Mine D.S (D.tbs c.worker) (R c) (V c.worker) m0 q →
      (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q := by
    rintro q (h | h | h | h)
    · exact hpl q (hJ.use E hB P hco (.inl h)).2.2.1 (hJ.use E hB P hco (.inl h)).2.2.2.1
    · exact plJ q (hWJ q h)
    · exact plL q (hstl q h)
    · exact plL q (numL q h)
  -- The walk from here.
  obtain ⟨d, hloc, hagD, hgo⟩ : ∃ d, (∀ q, D.Local q → d.get? q = m0.dmem.get? q) ∧
      (∀ q, R c q ∨ V c.worker q → d.get? q = m0.dmem.get? q) ∧
      TlsGo D.rt D.S (D.tbs c.worker) (R c) (V c.worker) J { m0 with dmem := d } D.stop
        (ClaimEnd eff (slotW V) c { m0 with dmem := d }) (N c - i) st := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · obtain ⟨hpc, ⟨d, hd⟩, hcp, hloc, hagD⟩ := hb.entry h0
      obtain ⟨m, pc⟩ := st
      simp only at hpc hd hloc hagD
      subst hpc hd
      obtain ⟨p1, p2, p3, p4, p5, -, p7, -, -, p10⟩ := hcp
      rw [h0, Nat.sub_zero]
      refine ⟨d, hloc, hagD, hrun c hco _ ⟨p1, p2, p3, ⟨p4.1, p4.2.1, fun i hi ↦ ?_⟩, p5,
        fun p h1 h2 ↦ (hJ.job E P h2).1 (hstl p h1), ?_, hb.inv _ hagD fun q hq ↦ (plJ q hq).1, trivial, p10⟩
        ⟨fun l hl ↦ ⟨(hg.1.2.2.1 l hl).1, (hg.1.2.2.1 l hl).2.1⟩, fun q hq ↦ (O.loc q (hstl q hq)).1.2.1⟩
        ⟨LocalJob.wordAt_congr hb.num fun i hi ↦ hloc _ (numL _ (inRange_ofNat hi (by decide))),
          hnw _ hco.2.2, fun q h1 h2 ↦ O.cell q (E.num hco.2.2 h1) (hstk' q h2),
          fun q h1 h2 ↦ (hJ.job E P h2).1 (numL q h1)⟩⟩
      · exact (plL _ (hstl _ (inRange_ofNat hi hb.room))).1
      · exact LocalJob.wordAt_congr p7 fun i hi ↦ hloc _ (.inr (.inl (.inl (inRange_ofNat hi (by decide)))))
    · obtain ⟨d, h1, h2, h3⟩ := hb.mid h0 hiN
      exact ⟨d, h1, h2, h3 _ (fun _ _ ↦ rfl) fun q hq ↦ (plJ q hq).1⟩
  have hRd : ∀ q, Mine D.S (D.tbs c.worker) (R c) (V c.worker) m0 q → jRd D False R (K.Wr (slotW V) m0) c m0 γ q := by
    rintro q (h | h | h | h)
    · exact .inl h
    · exact .inr (.inr (.inl (.inl h)))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inl ⟨E.idsOk, by rw [E.idAt]; exact h⟩)
  have hWr : ∀ q, V c.worker q ∨ scratchRet m0 D.S q → jWr D False (K.Wr (slotW V) m0) c m0 γ q := fun q h ↦
    h.elim (fun h ↦ .inl (.inl h)) fun h ↦ .inr (.inl h)
  have hWid : ∀ q, V c.worker q ∨ scratchRet m0 D.S q → ¬ D.Id q := fun q h hid ↦
    h.elim (fun h ↦ (hJ.off q (hWJ q h)).2.1 hid) fun h ↦ O.cell q hid (hstk' q h)
  -- What a stretch leaves alone.
  have str : ∀ {d' : DataMem}, Stretch D.S (V c.worker) m0 st.data.dmem d' →
      (∀ q, (st.data.dmem.get? q).isSome = false ∨ γ.rt.own q → d'.get? q = st.data.dmem.get? q) ∧
      GhostOk D.rt D.T γ d' ∧ ∃ line, ScratchAt d' (scratchCell (D.tbs c.worker) D.off) line ∧
        γ.tok c.worker = lineTok line := by
    intro d' ⟨hso, hk⟩
    have touch : ∀ q, (st.data.dmem.get? q).isSome = false ∨ γ.rt.own q → d'.get? q = st.data.dmem.get? q := by
      refine fun q hq ↦ hso q fun h ↦ ?_
      obtain ⟨a1, a2, -⟩ := plM q (.inr (h.imp_right .inl))
      exact hq.elim (fun h ↦ by rw [a1] at h; cases h) a2
    have hg' : GhostOk D.rt D.T γ d' := by
      refine LocalJob.ghostOk_congr hg (fun q hq ↦ touch q (.inr hq)) hk fun l hl i hi ↦ hso _ ?_
      rintro (h | h)
      · exact (hJ.off _ (hWJ _ h)).2.2.2.2.1 l hl i hi (by simp [InRange])
      · exact (O.loc _ (hstl _ h)).1.2.1 l hl i hi (by simp [InRange])
    refine ⟨touch, hg', line, LocalJob.scratchAt_congr hline (fun q hq ↦ hso q ?_) ?_, htk⟩
    · rintro (h | h)
      · exact (hJ.off q (hWJ q h)).2.2.2.2.2 _ hco.2.2 (.inl hq)
      · exact O.cell_loc hco.2.2 hq (hstl q h)
    · exact LocalJob.mapped_line (γ := γ) htk fun b hb ↦ (hg'.1.2.1.2.2 b (hg'.2.1 _ hco.2.2 b hb)).1
  cases hk : N c - i with
  | zero =>
    rw [hk, TlsGo] at hgo
    refine Eventually.monoR (Eventually.of_imp (fun s P h ↦ runStepIn_mono hRd hWr h) hgo) fun st' h ↦
      h.imp_right fun ⟨hst, hpc', hsp', hr', hdf', heff⟩ ↦ .inl ?_
    obtain ⟨touch, hg', hline'⟩ := str hst
    have hret : retOf { m0 with dmem := d } = retOf m0 := ProverX64V3Clmul.Runtime.retOf_congr rfl fun i hi ↦ hloc _ (hstl _ (by
      have := inRange_ofNat (a := rspOf m0 - BitVec.ofNat 64 D.S) (i := D.S + i) (n := D.S + 8) (by omega) hb.room
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this))
    refine ⟨γ, [], ⟨hb.room, hstk, hline', hb.inv, hb.reads, hb.num, fun h ↦ absurd h (Nat.succ_ne_zero i), fun _ h ↦ absurd h (by omega),
        fun _ ↦ ⟨hpc'.trans hret, hsp', hr', hdf'⟩⟩, hg',
      ⟨fun q _ h ↦ hst.2 q h, fun _ _ ↦ rfl, fun b hb ↦ .inl hb, fun q hq ↦ .inl hq, fun b hb hn ↦ absurd hb hn,
        fun b hb ↦ .inl hb, fun q hq ↦ .inl hq, rfl, rfl⟩, fun _ h ↦ h.elim, htok, fun _ ↦ hst.2, fun q hq ↦ .inl hq,
      fun b hb h ↦ .inr (h.resolve_left fun h ↦ h hb), fun b hb ↦ absurd hb List.not_mem_nil, fun p _ hn ↦ ?_,
      fun q hq ↦ hst.1 q fun h ↦ hq (.inl ⟨hWr q h, hWid q h⟩), ?_⟩
    · rw [touch p (.inl (by rw [← Option.not_isSome] at hn; simpa using hn))]; exact hn
    · split
      · refine ⟨rfl, fun b hb ↦ absurd hb List.not_mem_nil, fun ks hks q hq ↦ ?_⟩
        show st'.data.dmem.get? q = (runClaims eff (ks ++ [c]) D.m.dmem).get? q
        rw [runClaims_append]
        show _ = (eff c (runClaims eff ks D.m.dmem)).get? q
        refine (heff q hq).trans (F.conf.2.1 c _ _ (fun p hp ↦ (hagD p hp).trans ?_) q hq)
        rcases hp with hp | hp
        · exact (hb.reads p hp).trans (F.run_reads hco hp ks _).symm
        · exact hks p hp
      · rename_i h
        exact absurd (show i + 1 = N c + 1 by omega) h
  | succ k =>
    rw [hk, TlsGo] at hgo
    refine Eventually.monoR (Eventually.of_imp (fun s P h ↦ runStepIn_mono hRd hWr h) hgo) fun st1 h ↦
      h.imp_right fun ⟨hst, S', hat, hnext⟩ ↦ .inr (.inr (.inr (.inl
        ⟨S', γ.rt, ⟨hat.budget, rfl⟩, hat.pc, ?_, hat.mapped, hat.noWrap, hat.df, ?_, ?_, fun st' hret ↦ ?_⟩)))
    · obtain ⟨-, hg1, -⟩ := str hst
      exact ⟨hat.stack, hg1.1.1, hg1.1.2.1, fun q hq ↦ (plL q (hstl q (hat.sub q hq))).2.1, hg1.1.2.2,
        fun l hl i hi h ↦ (O.loc _ (hstl _ (hat.sub _ h))).1.2.1 l hl i hi (by simp [InRange])⟩
    · exact fun q hq ↦ hq.elim (fun h ↦ hRd q (.inr (.inr (.inl (hat.sub q h))))) fun h ↦ hRd q (.inl (hat.idx q h))
    · exact fun q hq ↦ hWr q (.inr (hat.sub q hq))
    obtain ⟨touch, -, -⟩ := str hst
    obtain ⟨hpc', hsp', ⟨σ', ⟨⟨hr', hkp⟩, hinv', hla', hso', hown', hgot', hthr⟩, hlive, hax, hhole⟩, hdf'⟩ := hret
    have cut := RtCuts.quiet_core (w := c.worker) hg hst.2 hst.1 (fun q hq ↦ .inr (hat.sub q (BarFix.toRet hq)))
      (fun q ho ↦ hkp q fun h ↦ h.elim ho False.elim) ⟨hinv', hla', hgot'⟩ hso' hown' hthr hlive
    have off : ∀ q, (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q → ¬ scratch st1.data S' q →
        st'.data.dmem.get? q = st1.data.dmem.get? q := by
      refine fun q hq hs ↦ hso' q ?_
      rintro (h | h | h | h)
      · exact hq.2 h
      · exact hs h
      · exact h
      · rw [← Option.not_isSome, hst.2 q hq.1] at h; cases h
    refine cut.segPost (fun q hq ↦ ⟨hWr q hq, hWid q hq⟩) ⟨hb.room, hstk, ⟨line, ?_, htk⟩, hb.inv, hb.reads, hb.num,
      fun h ↦ absurd h (Nat.succ_ne_zero i), fun _ _ ↦ ⟨d, hloc, hagD, fun d' hd' hJd ↦ ?_⟩, fun h ↦ absurd h (by omega)⟩
      htok False.elim (fun p hp hn ↦ hhole p hp ?_) (by show i + 1 ≠ N c + 1; omega)
    · obtain ⟨hso1, -⟩ := hst
      refine LocalJob.scratchAt_congr hline (fun q hq ↦ ?_) ?_
      · have hpc := hpl q (O.cell_mapped hco.2.2 hq) fun h ↦ O.cell_src hco.2.2 hq (src_iff.2 h)
        have hns : ¬ scratchRet m0 D.S q := fun h ↦ O.cell_loc hco.2.2 hq (hstl q h)
        rw [off q ⟨hpc.1, hpc.2.1⟩ fun h ↦ hns (hat.sub q (BarFix.toRet h)), hso1 q]
        rintro (h | h)
        · exact (hJ.off q (hWJ q h)).2.2.2.2.2 _ hco.2.2 (.inl hq)
        · exact hns h
      · exact LocalJob.mapped_line (γ := γ) htk fun b hb ↦
          (cut.ghost.1.2.1.2.2 b (cut.ghost.2.1 _ hco.2.2 b hb)).1
    · rw [show N c - (i + 1) = k by omega]
      exact hnext st' d' ⟨hpc', hsp', hr', hax, hdf', fun q hq hs ↦ off q ⟨(plM q hq).1, (plM q hq).2.1⟩ hs,
        fun q hq ↦ hkp q fun h ↦ h.elim (plM q hq).2.1 False.elim⟩ hd' hJd
    · rw [touch p (.inl (by rw [← Option.not_isSome] at hn; simpa using hn))]; exact hn

/-- **A job of such claims is a `SlotJob`** of `N c + 1` segments. -/
theorem ClaimRunTls.slotJob (E : EntryAt D) (hB : BarFix D) (P : Placed D.S D.T D.stk D.σ D.m D.mem)
    (hrun : ClaimRunTls D.rt D.S D.T D.tbs D.job D.cell Inv J eff (slotW V) R N D.stop)
    (F : Folds D.T D.job.tasks D.cell Inv J eff V R) (hJ : JobOk D J R (slotW V))
    (hnw : ∀ w < D.T, NoWrap (D.tbs w + addrOf workerIdDtpoffLabel) 8) (h0 : Inv D.m.dmem) :
    SlotJob D False False (effSlots V eff D.m.dmem) R (slotW V) (fun _ bs _ ↦ bs = []) (fun c ↦ N c + 1) (TlsB D Inv R V J eff N) where
  pos _ := Nat.succ_pos _
  apart c c' _ hc _ q hw h := by
    rcases h with h | h
    · exact ⟨F.apart _ _ q hw h, hw⟩
    · exact absurd hw (F.reads c' _ q hc h)
  mine _ _ q _ _ h h' := F.apart _ _ q h h'
  bytes c q hc hq := by
    obtain ⟨h1, -, h2, h3, h4, h5⟩ := hJ.use E hB P hc hq
    exact ⟨h1, h2, h3, h4, h5⟩
  slot w q hw hq := by
    have h := F.slots w hw q hq
    obtain ⟨h1, -, h2, h3⟩ := hJ.job E P h
    obtain ⟨-, -, h4, h5⟩ := hJ.off q h
    exact ⟨h1, h2, h3, h4, fun v hv hc ↦ h5.2.2 v hv (.inl hc)⟩
  fixed c q hc hq := (hJ.writes c q hc hq).2
  frame _ _ _ _ _ h _ := h
  blocks _ _ _ _ := rfl
  keep _ _ _ _ h hag q hq := (hag q (.inl hq)).trans (h q hq)
  init w hw := ⟨rfl, fun q hq ↦ (hJ.job E P (F.slots w hw q hq)).2.1⟩
  start c m0 tk hc hcp hsp hid hag _ hline hs := by
    obtain ⟨ks, hks⟩ := hs
    have hrd : ∀ q, R c q → m0.dmem.get? q = D.m.dmem.get? q := fun q hq ↦
      (hag q ⟨.inl hq, F.reads c _ q hc hq⟩).trans (hJ.use E hB P hc (.inl hq)).2.1
    refine ⟨by have := hcp.2.2.2.1.1; have := hcp.2.2.2.1.2.1; omega, hsp, hline, fun d hd hm ↦ ?_, hrd, ?_,
      fun _ ↦ ⟨rfl, ⟨_, rfl⟩, hcp, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, fun h ↦ absurd h (Nat.lt_irrefl 0), fun h ↦ absurd h (Nat.not_lt_zero _)⟩
    · refine F.inv _ (F.invs ks _ h0) c d hc (fun q hq ↦ (hd q hq).trans ?_) hm
      rcases hq with hq | hq
      · exact (hrd q hq).trans (F.run_reads hc hq ks _).symm
      · exact hks q hq
    · rw [← E.idAt]
      exact hid E.idsOk
  hold _ _ _ _ _ _ _ := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ _ h ↦ absurd h List.not_mem_nil⟩
  stable c m0 i tk st M' hc hb hmt _ hag := by
    obtain ⟨line, hl, ht⟩ := hb.line
    have hag' : ∀ q, R c q ∨ V c.worker q → M'.get? q = st.data.dmem.get? q := fun q hq ↦
      hag q (hq.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl (.inl h))))
    refine ⟨hb.room, hb.stk, ⟨line, LocalJob.scratchAt_congr hl (fun q hq ↦ hag q (.inr (.inr (.inr (.inl hq))))) ?_, ht⟩, hb.inv, hb.reads,
      hb.num, fun hi ↦ ?_, fun h0 hi ↦ ?_, hb.ret⟩
    · exact LocalJob.mapped_line (γ := ⟨D.σ, fun _ ↦ tk, fun _ ↦ False⟩) (w := 0) ht fun b hb ↦ hmt b (.inl hb)
    · obtain ⟨hpc, ⟨d, hd⟩, hcp, hloc, hagD⟩ := hb.entry hi
      refine ⟨hpc, ⟨M', ?_⟩, hcp, fun q hq ↦ (hag q (.inl hq)).trans (hloc q hq), fun q hq ↦ (hag' q hq).trans (hagD q hq)⟩
      show { st.data with dmem := M' } = _
      rw [hd]
    · obtain ⟨d, h1, h2, h3⟩ := hb.mid h0 hi
      refine ⟨d, h1, h2, fun d' hd' hJ' ↦ h3 d' (fun q hq ↦ (hd' q hq).trans ?_) hJ'⟩
      rcases hq with hq | hq | hq | hq
      · exact hag' q (.inl hq)
      · exact hag' q (.inr hq)
      · exact hag q (.inl (LocalJob.scratch_local hb.stk hc hq))
      · exact hag q (.inl (.inr (.inl (E.num hc.2.2 hq))))
  walk _ _ _ _ _ hc hi hb hg hstk hpl _ _ _ htok _ _ := hrun.walkB E hB P F hJ hnw hc hi hb hg hstk hpl htok
  done _ _ _ _ _ hb :=
    have h := hb.ret (Nat.lt_succ_self _)
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hb.line⟩

omit [Host] in
/-- **What a dispatch of such claims leaves** from the real memory at the end of the wait (`DrainEnd`): the slots hold what the claims leave
one after the other. -/
theorem slotEnd_late [Kraken.Labels] {γ : Ghost} {m' : MachineData} (F : Folds D.T D.job.tasks D.cell Inv J eff V R)
    (h : SlotReal D False False (effSlots V eff D.m.dmem) (slotW V) (fun _ bs _ ↦ bs = []) γ m'.dmem)
    (hregs : ∀ r, calleeSaved r = true → m'.regs.get64 r = D.m.regs.get64 r) (hdf : m'.df = false) :
    ∃ lines', DrainEnd D.S D.T D.job D.first eff (LateFree D.σ D.wp D.T D.tbs) D.rt D.σ D.tbs D.off D.lines D.m m' γ.rt lines' := by
  obtain ⟨cs, gs, h1, -, hsl, ⟨ks, gs', lines', k1, h2, -, hU, h3, h4, h5, h6, -, h7⟩, -⟩ := h.out
  have hgs : ks.flatMap gs' = [] := by
    rw [List.flatMap_eq_nil_iff]
    exact fun c hc ↦ (h2 c hc).1
  rw [hgs] at h4
  refine ⟨lines', ⟨cs, h1, fun q hq ↦ ?_⟩, h3, fun _ h ↦ (nomatch h), h4, h5, ⟨hregs, h6⟩, hdf⟩
  simp only [not_or, not_and, Classical.not_not] at hq
  obtain ⟨n1, ⟨n2, n3⟩, nl, n4⟩ := hq
  have hrt : ¬ RtMem D.σ D.T D.lines D.m.dmem q := by
    intro h
    obtain ⟨b, hb, hb', hn, -⟩ := n4 h
    rcases h4 b hb hb' with h | ⟨i, hi, e⟩
    · cases h
    · exact hn i hi e
  by_cases hw : ∃ w < D.T, V w q
  · obtain ⟨w, hwT, hw⟩ := hw
    exact ((hsl w hwT).1 q hw).trans (F.run_own w cs h1.claimOf _ _ (fun _ _ ↦ rfl) q hw).symm
  · have off : ∀ l : List Claim, (∀ c ∈ l, ClaimOf D.T D.job.tasks c) → ∀ c ∈ l, ¬ V c.worker q := fun l hl c hc h ↦
      hw ⟨_, (hl c hc).2.2, h⟩
    rw [runClaims_off F.conf cs _ (off cs h1.claimOf)]
    by_cases hs : ∃ w < D.T, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
    · obtain ⟨w, hwT, hs⟩ := hs
      exact (hU id).2 w hwT q hs
    refine h7 q ?_
    rintro ((h | h | h | h) | h | h | ⟨c, hc, h⟩)
    · exact n1 h
    · exact n2 h
    · exact n3 h
    · exact nl h
    · exact hrt h
    · exact hs h
    · exact off ks k1.claimOf c hc h

end

section
variable [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}

/-- **A dispatch of such claims from the pool's one contract, from the opening of the dispatch to the end of the site's wait**, with the result
of `ClaimRunIn.dispatch`: a claim stops, or the site is at `out` in a state of `I`, the wait over, and memory is as `DrainEnd` says of the
sequential view `m`. -/
theorem ClaimRunTls.dispatch (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {V : Nat → BitVec 64 → Prop}
    {R : Claim → BitVec 64 → Prop} {N : Claim → Nat}
    (hrun : ClaimRunTls rt S T tbs job cell Inv J eff (slotW V) R N stop) (F : Folds T job.tasks cell Inv J eff V R)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R (slotW V))
    (hnw : ∀ w < T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) (h0 : Inv m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := st.data.dmem } σ' lines') ∧
        Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have e := there_wp hA.there
  subst e
  obtain ⟨μ, hopen⟩ := hA.opened
  refine (hd T job 0 σ tbs lines (fun γ d ↦ SlotReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) False False
    (effSlots V eff m.dmem) (slotW V) (fun _ bs _ ↦ bs = []) γ d) slot out priv J₀ I stop μ _ o m hA.pre hA.cellEq hA.rtAt hA.tls hA.cells
    hA.loc hA.there hA.room hA.entry0 hA.exited0 hopen hA.quiet hA.stops fun stk mem P ↦ ⟨hA.slots stk mem, ?_⟩).mono fun st h ↦ h.imp_right ?_
  · have E := hA.entry stk mem
    exact SlotJob.dispatch E P (ClaimRunTls.slotJob (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) E
      (hA.pool stk mem) P hrun F (hJ stk mem) hnw h0)
  · rintro ⟨hpc, hi, ⟨j, -, hw⟩, γ, hγ⟩
    obtain ⟨-, -, -, -, -, -, hwk⟩ := SlotReal.out hγ
    exact ⟨hpc, hi, ⟨j, hw⟩, ⟨γ.rt, slotEnd_late (m' := { m with dmem := st.data.dmem })
      (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) F hγ
      (fun _ _ ↦ rfl) hA.pre.2.2.2.2.2.2.2.2⟩, hwk⟩

#guard_axioms ClaimRunTls.slotJob
#guard_axioms ClaimRunTls.dispatch

end

end

end ProverAsm.Runtime
