module

public import ProverAsm.Commit.X64.Keep.Shape
public import ProverAsm.Commit.X64.Keep.PlanArith
public meta import ProverAsm.Commit.X64.Keep.Walks

/-!
# `commit_keeping`'s plan (`cQ` to `cR`, `cD`, `cP`)

From `cQ` the inlined `encode_lane_major` checks the message's shape (panics) and decides what to keep: keeping
before the deep pass it goes to `cP` with the by-halves flag `0` (`wQ`); keeping nothing it computes `Plan::new`'s
deep pass (`cR`, ghosts 35 to 37: `log_n - 6`, the deep layers `deepOf`, `N`; the divisions at 3361 and 3370, the
second by `row_words` in memory, `step_divRM`), its parallel log from `TOPOLOGY` from `2^12` rows on (`cD`, ghost
45: `planParLog`), and `rebuilds_from_lanes` (`cP`, ghost 38: `1` only if `RebuildsFromLanes`; the division at
3422). `PP` is what `malloc`'s size and the windows need: `transform` takes a window of half the domain only if
the plan rebuilds from the lanes (`TransformPre`). Ghost 44 is RBP, `2^61 - 1`, the bound of `handle_error`'s
check.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters
open ProverX64V3Clmul.Prove.CpuProveExecution
open ProverAsm.Commit.X64.Absorb (low32_ne)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- `log_n - 6`, the log of the message's rows. -/
def logRowsOf (m0 : MachineData) : Nat := proveCommitLoc.logN m0 - 6

/-- `row_words`. -/
def rwOf (m0 : MachineData) : Nat := rowWordsOf (nLanesOf m0)

/-- The deep pass's layers: all the rows' layers if the `2^18` budget holds them, else the `2^17` budget's
(`planDeepStart`'s `deep`). -/
def deepOf (m0 : MachineData) : Nat :=
  if logRowsOf m0 ≤ planFit (2 ^ 18) (rwOf m0) then planFit (2 ^ 18) (rwOf m0) else planFit (2 ^ 17) (rwOf m0)

/-- The facts at `cR`: `PQ`'s, `log_n - 6` (35), the deep layers (36), the codeword's log `N` (37). -/
def PR (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PQ rt σ0 T pool wp cell sc lanes m0 g d ∧ g 35 = BitVec.ofNat 64 (logRowsOf m0) ∧ g 36 = BitVec.ofNat 64 (deepOf m0) ∧
    g 37 = BitVec.ofNat 64 (codeLogOf m0)

/-- The facts at `cD`: `PR`'s and `planParLog` (45). -/
def PD (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PR rt σ0 T pool wp cell sc lanes m0 g d ∧ g 45 = BitVec.ofNat 64 (planParLog T (codeLogOf m0))

/-- The by-halves flag (ghost 38): `0`, or `1` when the plan rebuilds from the lanes. -/
abbrev FlagOk (T : Nat) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 38 = 0#64 ∨ g 38 = 1#64 ∧ RebuildsFromLanes T (codeLogOf m0) (rwOf m0) (proveCommitLoc.rate m0)

/-- **The facts at `cP`**: `PQ`'s, RBP `2^61 - 1` (44), and the by-halves flag (38). -/
def PP (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PQ rt σ0 T pool wp cell sc lanes m0 g d ∧ g 44 = BitVec.ofNat 64 2305843009213693951 ∧ FlagOk T m0 g

theorem PQ.of_low {rt : Runtime} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {lanes : Nat} {m0 : MachineData}
    {g g' : Nat → BitVec 64} {d : MachineData} (h : PQ rt σ0 T pool wp cell sc lanes m0 g d) (he : ∀ j, j < 35 → g' j = g j) :
    PQ rt σ0 T pool wp cell sc lanes m0 g' d :=
  ⟨h.1.of_low fun j hj => he j (by omega), (he 34 (by omega)).trans h.2⟩

theorem PR.of_low {rt : Runtime} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {lanes : Nat} {m0 : MachineData}
    {g g' : Nat → BitVec 64} {d : MachineData} (h : PR rt σ0 T pool wp cell sc lanes m0 g d) (he : ∀ j, j < 38 → g' j = g j) :
    PR rt σ0 T pool wp cell sc lanes m0 g' d :=
  ⟨h.1.of_low fun j hj => he j (by omega), (he 35 (by omega)).trans h.2.1, (he 36 (by omega)).trans h.2.2.1,
    (he 37 (by omega)).trans h.2.2.2⟩

theorem PD.of_low {rt : Runtime} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {lanes : Nat} {m0 : MachineData}
    {g g' : Nat → BitVec 64} {d : MachineData} (h : PD rt σ0 T pool wp cell sc lanes m0 g d)
    (he : ∀ j, (j < 38 ∨ j = 45) → g' j = g j) : PD rt σ0 T pool wp cell sc lanes m0 g' d :=
  ⟨h.1.of_low fun j hj => he j (.inl hj), (he 45 (.inr rfl)).trans h.2⟩

end

/-- What the function may have unmapped at a cut, widened. -/
theorem At2.widen [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {R Rel : BitVec 64 → Prop}
    (hA : At2 k m0 fsz Out H c P g st (rtRel R)) (hR : ∀ a, R a → Rel a) : At2 k m0 fsz Out H c P g st (rtRel Rel) :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept.mono_rt hR, hA.frame, hA.outer, hA.born, hA.p⟩

/-- A cut's facts weakened. -/
theorem At2.weaken [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 fsz Out H c P g st rel) (hP : P g st.data → P' g st.data) : At2 k m0 fsz Out H c P' g st rel :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hP hA.p⟩

/-- No key of `σ` is `j`. -/
theorem lookup_none {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, j < q.1) : σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨a, b⟩ := q
    have h1 : (j == a) = false := by
      have := h (a, b) List.mem_cons_self
      simp only [beq_eq_false_iff_ne, ne_eq]
      omega
    simp only [List.lookup, h1]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- A ghost below every key of `σ` keeps its value. -/
theorem gOf_lt [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : ∀ q ∈ σ, j < q.1) :
    gOf σ env j = env.vars j := by
  unfold gOf sv
  rw [lookup_none h]
  rfl

/-- A directive of the code at `k + i`. -/
theorem dir_at [Host] {code : List Directive} {k i : Nat} (hp : Placed code k) {d : Directive}
    (h : code[i]? = some d) : [d].IsInfixAt Host.prog (k + i) :=
  List.IsInfixAt.trans (List.isInfixAt_iff_getElem?.mpr fun j hj => by
    obtain rfl : j = 0 := by simpa using hj
    simpa using h) hp.1 (List.cons_ne_nil _ _)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat}

/-- **The plan's numbers** at the start: `log_n - 6` and `log_inv_rate` add to `N ≤ 57`, `row_words` a multiple of
`8` from `8` to `64`, and `N`'s ghost 22 and `row_words`' ghost 33 their values. -/
theorem plan_vals (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    logRowsOf m0 + proveCommitLoc.rate m0 = codeLogOf m0 ∧ codeLogOf m0 ≤ 57 ∧
      1 ≤ proveCommitLoc.rate m0 ∧ 8 ≤ rwOf m0 ∧ rwOf m0 ≤ 64 ∧ rwOf m0 % 8 = 0 ∧
      startG m0 22 = BitVec.ofNat 64 (proveCommitLoc.rate m0) := by
  obtain ⟨h22, -, -, -, -, hnl1, hnl64⟩ := start_vals h
  have h57 : proveCommitLoc.logN m0 - 6 + proveCommitLoc.rate m0 ≤ 57 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρ : 1 ≤ proveCommitLoc.rate m0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨rfl, h57, hρ, ?_, ?_, ?_, ?_⟩
  · unfold rwOf rowWordsOf; omega
  · unfold rwOf rowWordsOf; omega
  · unfold rwOf rowWordsOf; omega
  · apply BitVec.eq_of_toNat_eq
    rw [h22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **`TOPOLOGY`'s words at a cut up to `cM`**: the start's, the frame and the cuts' dirty ranges apart from
them. -/
theorem topo_load (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) A P g st (rtRel σ0.own)) (hrs : A.rs = rsF)
    (hl : A.labels = labsF) (hd : A.dirty.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 2888 + 8)) = true)
    {o v : Nat} (ho : o + 8 ≤ 20) (hw : WordAt m0.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) 8 v) :
    (A.envAt k g st.data).load 1 o 8 = BitVec.ofNat 64 v := by
  have hF := h.2.2.1
  have hb1 : (A.envAt k g st.data).base 1 = addrOf topologyLabel :=
    hA.m.labels topologyLabel 1 (by show A.labels.lookup topologyLabel = some 1; rw [hl]; rfl)
  have hnw : NoWrap (addrOf topologyLabel) 20 := hF.sharedApart.2.1
  -- the bytes are the start's
  have hsame : ∀ i < 8, st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (o + i)) =
      m0.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (o + i)) := by
    intro i hi
    have hin : InRange (addrOf topologyLabel) 20 (addrOf topologyLabel + BitVec.ofNat 64 (o + i)) :=
      Runtime.inRange_add (by omega)
    have hkr : InRegions (keepRegions m0) (addrOf topologyLabel + BitVec.ofNat 64 (o + i)) :=
      ⟨(addrOf topologyLabel, 20), List.mem_cons_of_mem _ List.mem_cons_self, hin⟩
    refine hA.frame _ fun hw' => ?_
    rcases hw' with hw' | hw' | hw' | hw'
    · have hf := Fragment.inFrag_of_inLim (Fragment.region0 (size := 2888) hA (by rw [hrs]; rfl) st.data)
        hF.noWrap hd hw'
      exact (hF.reads (.inr (.inl hin))).2.2.2
        ⟨_, List.mem_append_right _ List.mem_cons_self, hf⟩
    · exact hw'
    · exact hw'.2 hkr
    · have := (keep_off h hS hkr).2.1
      unfold Unm at hw'
      rw [Option.isNone_iff_eq_none.mp hw'] at this
      cases this
  have hmap := hw.1
  have hget : ∀ i < 8, m0.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      some ((m0.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).getD 0) :=
    fun i hi => by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap i hi)
      rw [hy]
      rfl
  have hword : word m0.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) = BitVec.ofInt 64 (Int.ofBytes
      ((List.range 8).map fun i =>
        (m0.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).getD 0)) := by
    unfold word
    rw [loadInt_of_get? _ _ 8 _ hget]
    rfl
  have hv : word m0.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) = BitVec.ofNat 64 v := by
    apply BitVec.eq_of_toNat_eq
    rw [(word_wordAt hmap).2.symm.trans hw.2, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (hw.2 ▸ (word_wordAt hmap).2 ▸ (word m0.dmem _).isLt)]
  rw [← hv, hword]
  unfold Env.load
  rw [hb1]
  congr 2
  refine List.map_congr_left fun i hi => ?_
  have hi8 := List.mem_range.mp hi
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have hs := hsame i hi8
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hs
  show (st.data.dmem.get? _).getD 0 = _
  rw [hs]

/-- The cut's outcome from `cQ`: `cR` with `PR`, `cP` with `PP`, or a stop. -/
abbrev OutQ (rt : Runtime) (S : Nat) (σ0 : RtState) (pool wp cell : BitVec 64) (T : Nat) (sc : Scratches)
    (lanes k : Nat) (m0 : MachineData) (s : MachineState) : Prop :=
  (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cR (PR rt σ0 T pool wp cell sc lanes m0) g' s
      (rtRel σ0.own)) ∨
    (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cP (PP rt σ0 T pool wp cell sc lanes m0) g' s
      (rtRel σ0.own)) ∨
    AtStop s

/-- **From `cQ`**: the shape's panics; `cP` keeping before the deep pass (the flag `0`); or the deep pass's layers,
through the divisions of `2^18` and `2^17` by `row_words`, to `cR`. -/
theorem cQ_step (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hS : 8 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cQ (PQ rt σ0 T pool wp cell sc lanes m0) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (OutQ rt S σ0 pool wp cell T sc lanes k m0) st := by
  obtain ⟨hLρ, h57, hρ1, hrw8, hrw64, -, h22⟩ := plan_vals h
  have hG := hA.p.1.2.1
  have v33 : g 33 = BitVec.ofNat 64 (rwOf m0) := hG.2.2.2
  have v34 : g 34 = BitVec.ofNat 64 (2 ^ logRowsOf m0) := hA.p.2
  have v22 : g 22 = BitVec.ofNat 64 (proveCommitLoc.rate m0) := (hG.1 22 (by omega) (by omega)).trans h22
  generalize hrw : rwOf m0 = rw at v33 hrw8 hrw64
  -- the quotients and remainders of `2^18` and `2^17` by `row_words`, ghosts 40 to 43
  obtain ⟨f40, f41, f42, f43, -⟩ := plan_free
  have hA1 := At2.update (j := 43) (x := BitVec.ofNat 64 (131072 % rw))
    (At2.update (j := 42) (x := BitVec.ofNat 64 (131072 / rw))
      (At2.update (j := 41) (x := BitVec.ofNat 64 (262144 % rw))
        (At2.update (j := 40) (x := BitVec.ofNat 64 (262144 / rw)) hA (by decide) (by decide) f40
          (fun _ => Iff.rfl) (hA.p.of_low fun j hj => setG_ne (by omega)))
        (by decide) (by decide) f41 (fun _ => Iff.rfl)
        (hA.p.of_low fun j hj => by rw [setG_ne (by omega), setG_ne (by omega)]))
      (by decide) (by decide) f42 (fun _ => Iff.rfl)
      (hA.p.of_low fun j hj => by rw [setG_ne (by omega), setG_ne (by omega), setG_ne (by omega)]))
    (by decide) (by decide) f43 (fun _ => Iff.rfl)
    (hA.p.of_low fun j hj => by
      rw [setG_ne (by omega), setG_ne (by omega), setG_ne (by omega), setG_ne (by omega)])
  generalize hg1 : setG (setG (setG (setG g 40 (BitVec.ofNat 64 (262144 / rw))) 41
    (BitVec.ofNat 64 (262144 % rw))) 42 (BitVec.ofNat 64 (131072 / rw))) 43
    (BitVec.ofNat 64 (131072 % rw)) = g1 at hA1
  have elow : ∀ j, j < 40 → g1 j = g j := fun j hj => by
    rw [← hg1, setG_ne (by omega), setG_ne (by omega), setG_ne (by omega), setG_ne (by omega)]
  have e40 : g1 40 = BitVec.ofNat 64 (262144 / rw) := by
    rw [← hg1, setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_eq]
  have e41 : g1 41 = BitVec.ofNat 64 (262144 % rw) := by
    rw [← hg1, setG_ne (by decide), setG_ne (by decide), setG_eq]
  have e42 : g1 42 = BitVec.ofNat 64 (131072 / rw) := by rw [← hg1, setG_ne (by decide), setG_eq]
  have e43 : g1 43 = BitVec.ofNat 64 (131072 % rw) := by rw [← hg1, setG_eq]
  have hrs : cQ.rs[0]? = some (17, 2888 + 8) := rfl
  have hL : logRowsOf m0 < 64 := by omega
  have e34 : g1 34 = BitVec.ofNat 64 (2 ^ logRowsOf m0) := (elow 34 (by omega)).trans v34
  have e33 : g1 33 = BitVec.ofNat 64 rw := (elow 33 (by omega)).trans v33
  obtain ⟨r0, r1, rax3, rdx3, rdi3, rax1, rdx1, rm1⟩ := wQ_regs
  obtain ⟨okP, covP, ok18, cov18, ok17, cov17⟩ := wQ_ok
  -- `PS` and ghost 34 at a leaf of the walks from `cQ`, whose writes are `limQ`
  have hPQ : ∀ {σ : List (Nat × Sym)} {Sy : SState} {s : MachineState},
      Match (cQ.envAt k g1 st.data) Sy s.data → writesWithin Sy limQ = true → (∀ q ∈ σ, 34 < q.1) →
      PQ rt σ0 T pool wp cell sc lanes m0 (gOf σ (cQ.envAt k g1 st.data)) s.data := by
    intro σ Sy s hm hw hσ
    have look : ∀ j, j < 35 → gOf σ (cQ.envAt k g1 st.data) j = g j := fun j hj => by
      rw [gOf_lt fun q hq => Nat.lt_of_lt_of_le hj (hσ q hq)]
      exact elow j (by omega)
    exact ⟨PS.walk h hS (At2.weaken hA1 fun hp => hp.1) hrs hm (by decide) hw (by decide) (by decide) (by decide)
      (hG.of_low fun j hj => look j (by omega)), (look 34 (by omega)).trans v34⟩
  -- the edge to `cR`, the deep layers `s36`
  have hR : ∀ {s36 : Sym} {Sy : SState} {s : MachineState},
      Match (cQ.envAt k g1 st.data) Sy s.data → s.pc = Host.addrOf (k + cR.i) →
      edgeOk2 (σR s36) cQ cR 5 Sy limQ = true → (cQ.dirty ++ limQ).all (covered (σR s36) [] cQ cR) = true →
      writesWithin Sy limQ = true → s36.eval (cQ.envAt k g1 st.data) = BitVec.ofNat 64 (deepOf m0) →
      Eventually (step1 Host.exe) (OutQ rt S σ0 pool wp cell T sc lanes k m0) s := by
    intro s36 Sy s hm hpc hok hcov hw h36
    refine .done _ (.inl ⟨_, At2.next hA1 hm hpc hok (fresh2_none (by decide)) (fun q hq => by simp [cR] at hq)
      (fun q hq => by simp [cR] at hq)
      (fun a ha => ha.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) fun h => h.elim)
      ⟨hPQ hm hw (by simp [σR]), ?_, h36, ?_⟩⟩)
    · exact logRows_eval e34 hL
    · show codeLogS.eval _ = _
      rw [codeLog_eval e34 ((elow 22 (by omega)).trans v22) hL, hLρ]
  refine At2.walk (cuts := cuts) (jt := jt) hp hA1 wQ ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s hs => (stop_leaf hp hA1 rfl hs.1 r0 (by decide) hs.2.2).mono fun _ h => .inr (.inr h),
      fun s hs => (stop_leaf hp hA1 rfl hs.1 r1 (by decide) hs.2.2).mono fun _ h => .inr (.inr h),
      fun s ⟨hm, _, hpc⟩ => ?_, fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- keeping before the deep pass: `cP`, the flag `0`
    have hpc : s.pc = Host.addrOf (k + cP.i) := hpc
    have hw : writesWithin wQ.S2 limQ = true := by
      simp only [edgeOk2, Bool.and_eq_true] at okP
      exact okP.1.1.2
    refine .done _ (.inr (.inl ⟨_, At2.next hA1 hm hpc okP (fresh2_none (by decide))
      (fun q hq => by simp [cP] at hq) (fun q hq => by simp [cP] at hq)
      (fun a ha => ha.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) covP h)) fun h => h.elim)
      ⟨hPQ hm hw (by simp [σP0]), ?_, .inl rfl⟩⟩))
    show g1 Reg64.rbp.idx = _
    rw [elow _ (by decide), hA.fixed.regs .rbp]
    exact h.2.2.2.2.2.1.1
  · -- the division of `2^18` by `row_words` (3361)
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 3361) at hpc
    subst hpc
    have hrax := hm.regs .rax _ rax3
    have hrdx := hm.regs .rdx _ rdx3
    have hrdi := hm.regs .rdi _ rdi3
    change _ = BitVec.ofNat 64 262144 at hrax
    change _ = g1 33 at hrdi
    rw [e33] at hrdi
    obtain ⟨hq, hr⟩ := udiv32_nat (n := 262144) (w := rw) (by decide) (by omega)
    refine Eventually.bind (step_div (Or.inl rfl) (r := .rdi) (i := 40) (j := 41) (placed_infix hp code_divP.1) hm
      (by rw [hrdx]; rfl) (by rw [hrdi]; exact low32_ne (by omega) (by omega))
      (by rw [hrax, hrdi, hq]; exact e40) (by rw [hrax, hrdi, hr]; exact e41)) fun s' ⟨hps, hms⟩ => ?_
    refine walk_then hp wQ3d hA1.wf ⟨trivial, trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun s'' ⟨hm', hc', hpc'⟩ => hR hm' hpc' ok18 cov18 ?_ ?_, fun s'' ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
    · simp only [edgeOk2, Bool.and_eq_true] at ok18
      exact ok18.1.1.2
    · -- the `2^18` budget holds the rows' layers
      have hc : fits18B.eval (cQ.envAt k g1 st.data) = true := hc'.1
      rw [fits18_eval e34 e40 hL (by omega) (by omega), decide_eq_true_iff] at hc
      rw [deep18_eval e40 (by omega) (by omega)]
      simp only [deepOf, hrw, hc, ite_true]
    · -- the division of `2^17` by `row_words` in memory (3370)
      have hc : fits18B.eval (cQ.envAt k g1 st.data) = false := hc'.1
      rw [fits18_eval e34 e40 hL (by omega) (by omega), decide_eq_false_iff_not] at hc
      obtain ⟨d2, pc2⟩ := s''
      change pc2 = Host.addrOf (k + 3370) at hpc'
      subst hpc'
      have hrax2 := hm'.regs .rax _ rax1
      have hrdx2 := hm'.regs .rdx _ rdx1
      change _ = BitVec.ofNat 64 131072 at hrax2
      have hdv : (Sym.un (.bytes 0 4) .W64 (.var 33)).eval (cQ.envAt k g1 st.data) = BitVec.ofNat 64 rw := by
        show bytesOf (g1 33) 0 4 = _
        rw [e33]
        exact bytesOf_eq_of_lt (by rw [BitVec.toNat_ofNat]; omega)
      obtain ⟨hq2, hr2⟩ := udiv32_nat (n := 131072) (w := rw) (by decide) (by omega)
      refine Eventually.bind (step_divRM (Or.inl rfl) (o := divMem) (i := 42) (j := 43) (dir_at hp code_divP.2.2)
        hm' hA1.wf rm1 (by rw [hrdx2]; rfl) (by rw [hdv]; exact low32_ne (by omega) (by omega))
        (by rw [hrax2, hdv, hq2]; exact e42) (by rw [hrax2, hdv, hr2]; exact e43)) fun s3 ⟨hps3, hms3⟩ => ?_
      refine walk_then hp wQ3d1d hA1.wf ⟨trivial, trivial⟩ (by rw [hps3]) hms3
        ⟨fun s4 ⟨hm4, _, hpc4⟩ => hR hm4 hpc4 ok17 cov17 ?_ ?_, trivial⟩
      · simp only [edgeOk2, Bool.and_eq_true] at ok17
        exact ok17.1.1.2
      · rw [deep17_eval e42 (by omega) (by omega)]
        simp only [deepOf, hrw, hc, ite_false]

/-- The cut's outcome from `cR`: `cD` with `PD`, `cP` with `PP`, or a stop. -/
abbrev OutR (rt : Runtime) (S : Nat) (σ0 : RtState) (pool wp cell : BitVec 64) (T : Nat) (sc : Scratches)
    (lanes k : Nat) (m0 : MachineData) (s : MachineState) : Prop :=
  (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cD (PD rt σ0 T pool wp cell sc lanes m0) g' s
      (rtRel σ0.own)) ∨
    (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cP (PP rt σ0 T pool wp cell sc lanes m0) g' s
      (rtRel σ0.own)) ∨
    AtStop s

/-- **From `cR`**: from `2^12` rows on, `TOPOLOGY`'s thread count rounded up to a power of two (a panic past
`2^63`) and `planParLog` to `cD`; below, the parallel log `0` and `rebuilds_from_lanes` to `cP`. -/
theorem cR_step (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hS : 8 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cR (PR rt σ0 T pool wp cell sc lanes m0) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (OutR rt S σ0 pool wp cell T sc lanes k m0) st := by
  obtain ⟨hLρ, h57, hρ1, hrw8, hrw64, hrw0, h22⟩ := plan_vals h
  have hG := hA.p.1.1.2.1
  have v33 : g 33 = BitVec.ofNat 64 (rwOf m0) := hG.2.2.2
  have v22 : g 22 = BitVec.ofNat 64 (proveCommitLoc.rate m0) := (hG.1 22 (by omega) (by omega)).trans h22
  have v35 := hA.p.2.1
  have v36 := hA.p.2.2.1
  have v37 := hA.p.2.2.2
  have hd : deepOf m0 < 19 := by
    unfold deepOf; split <;> exact planFit_lt (by decide)
  generalize hrw : rwOf m0 = rw at v33 hrw8 hrw64 hrw0
  obtain ⟨-, -, -, -, f40, f41, -, -⟩ := plan_free
  have hA1 := At2.update (j := 41) (x := BitVec.ofNat 64 (131072 % rw))
    (At2.update (j := 40) (x := BitVec.ofNat 64 (131072 / rw)) hA (by decide) (by decide) f40
      (fun _ => Iff.rfl) (hA.p.of_low fun j hj => setG_ne (by omega)))
    (by decide) (by decide) f41 (fun _ => Iff.rfl)
    (hA.p.of_low fun j hj => by rw [setG_ne (by omega), setG_ne (by omega)])
  generalize hg1 : setG (setG g 40 (BitVec.ofNat 64 (131072 / rw))) 41 (BitVec.ofNat 64 (131072 % rw)) = g1
    at hA1
  have elow : ∀ j, j < 40 → g1 j = g j := fun j hj => by rw [← hg1, setG_ne (by omega), setG_ne (by omega)]
  have e40 : g1 40 = BitVec.ofNat 64 (131072 / rw) := by rw [← hg1, setG_ne (by decide), setG_eq]
  have e41 : g1 41 = BitVec.ofNat 64 (131072 % rw) := by rw [← hg1, setG_eq]
  have e33 : g1 33 = BitVec.ofNat 64 rw := (elow 33 (by omega)).trans v33
  have e37 : g1 37 = BitVec.ofNat 64 (codeLogOf m0) := (elow 37 (by omega)).trans v37
  have hrs : cR.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨r3, rax2, rdx2, rdi2, -, -, -⟩ := wR_regs
  obtain ⟨ok0, cov0, ok1, cov1, okd, covd, okD, covD⟩ := wR_ok
  -- `PS` and ghost 34 at a leaf of the walks from `cR`, whose writes are `limR`
  have hPQ : ∀ {σ : List (Nat × Sym)} {Sy : SState} {s : MachineState},
      Match (cR.envAt k g1 st.data) Sy s.data → writesWithin Sy limR = true → (∀ q ∈ σ, 37 < q.1) →
      PR rt σ0 T pool wp cell sc lanes m0 (gOf σ (cR.envAt k g1 st.data)) s.data := by
    intro σ Sy s hm hw hσ
    have look : ∀ j, j < 38 → gOf σ (cR.envAt k g1 st.data) j = g j := fun j hj => by
      rw [gOf_lt fun q hq => Nat.lt_of_lt_of_le hj (hσ q hq)]
      exact elow j (by omega)
    exact ⟨⟨PS.walk h hS (At2.weaken hA1 fun hp => hp.1.1) hrs hm (by decide) hw (by decide) (by decide)
      (by decide) (hG.of_low fun j hj => look j (by omega)), (look 34 (by omega)).trans hA.p.1.2⟩,
      (look 35 (by omega)).trans v35, (look 36 (by omega)).trans v36, (look 37 (by omega)).trans v37⟩
  -- an edge to `cP`
  have hP : ∀ {σ : List (Nat × Sym)} {Sy : SState} {s : MachineState},
      Match (cR.envAt k g1 st.data) Sy s.data → s.pc = Host.addrOf (k + cP.i) →
      edgeOk2 σ cR cP 5 Sy limR = true → (cR.dirty ++ limR).all (covered σ [] cR cP) = true →
      writesWithin Sy limR = true → (∀ q ∈ σ, 37 < q.1) →
      gOf σ (cR.envAt k g1 st.data) 44 = BitVec.ofNat 64 2305843009213693951 →
      (gOf σ (cR.envAt k g1 st.data) 38 = 0#64 ∨ gOf σ (cR.envAt k g1 st.data) 38 = 1#64 ∧
        RebuildsFromLanes T (codeLogOf m0) (rwOf m0) (proveCommitLoc.rate m0)) →
      Eventually (step1 Host.exe) (OutR rt S σ0 pool wp cell T sc lanes k m0) s := by
    intro σ Sy s hm hpc hok hcov hw hσ h44 h38
    exact .done _ (.inr (.inl ⟨_, At2.next hA1 hm hpc hok (fresh2_none (by decide))
      (fun q hq => by simp [cP] at hq) (fun q hq => by simp [cP] at hq)
      (fun a ha => ha.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) fun h => h.elim)
      ⟨(hPQ hm hw hσ).1, h44, h38⟩⟩))
  have wr : ∀ {S' : SState}, edgeOk2 (σPlit (xS (.lit 0))) cR cP 5 S' limR = true → writesWithin S' limR = true :=
    fun hok => by simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.2
  refine At2.walk (cuts := cuts) (jt := jt) hp hA1 wR ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => hP hm hpc ok0 cov0 (wr ok0) (by simp [σPlit]) rfl (.inl rfl),
      fun s ⟨hm, _, hpc⟩ => hP hm hpc ok1 cov1 (by simp only [edgeOk2, Bool.and_eq_true] at ok1; exact ok1.1.1.2)
        (by simp [σPlit]) rfl (.inl rfl),
      fun s ⟨hm, hc, hpc⟩ => ?_,
      fun s hs => (stop_leaf hp hA1 rfl hs.1 r3 (by decide) hs.2.2).mono fun _ h => .inr (.inr h),
      fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- below `2^12` rows: the division of `2^17` by `row_words` (3422) and the flag
    have hx : (noGatherB (.lit 0)).eval (cR.envAt k g1 st.data) = false := hc.1
    have h12 : CmpOp.apply .ult .W64 (g1 37) (BitVec.ofNat 64 12) = true := hc.2.2.1
    rw [e37, ult_nat (lt64 (by omega)) (by decide), decide_eq_true_iff] at h12
    rw [noGather_eval (p := 0) rfl (by decide) e37 ((elow 36 (by omega)).trans v36)
      ((elow 22 (by omega)).trans v22) (by omega) (by omega) (by omega), decide_eq_false_iff_not] at hx
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 3422) at hpc
    subst hpc
    have hrax := hm.regs .rax _ rax2
    have hrdx := hm.regs .rdx _ rdx2
    have hrdi := hm.regs .rdi _ rdi2
    change _ = BitVec.ofNat 64 131072 at hrax
    change _ = g1 33 at hrdi
    rw [e33] at hrdi
    obtain ⟨hq, hr⟩ := udiv32_nat (n := 131072) (w := rw) (by decide) (by omega)
    refine Eventually.bind (step_div (Or.inl rfl) (r := .rdi) (i := 40) (j := 41) (placed_infix hp code_divP.2.1) hm
      (by rw [hrdx]; rfl) (by rw [hrdi]; exact low32_ne (by omega) (by omega))
      (by rw [hrax, hrdi, hq]; exact e40) (by rw [hrax, hrdi, hr]; exact e41)) fun s' ⟨hps, hms⟩ => ?_
    refine walk_then hp wRd hA1.wf ⟨trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun s'' ⟨hm', _, hpc'⟩ => hP hm' hpc' okd covd
        (by simp only [edgeOk2, Bool.and_eq_true] at okd; exact okd.1.1.2) (by simp [σPr]) rfl ?_, trivial⟩
    refine flag_cases (p := 0) (deep := deepOf m0) (L := logRowsOf m0) hLρ.symm (by simp only [deepOf])
      (by simp only [planParLog]; split <;> omega) (by omega) (by rw [hrw]; exact hrw0) ?_
    rw [hrw]
    exact r15_eval (p := 0) rfl (by omega) e37 ((elow 36 (by omega)).trans v36)
      ((elow 22 (by omega)).trans v22) ((elow 35 (by omega)).trans v35) e40 hLρ.symm (by omega) (by omega)
      (by omega) (by omega) (by omega)
  · -- from `2^12` rows: `TOPOLOGY`'s thread count and `planParLog` to `cD`
    have hnz : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (npoS.eval (cR.envAt k g1 st.data))
        (npoS.eval (cR.envAt k g1 st.data))) (BitVec.ofNat 64 0) = false := hc.1
    have h12 : CmpOp.apply .ult .W64 (g1 37) (BitVec.ofNat 64 12) = false := hc.2.1
    rw [e37, ult_nat (lt64 (by omega)) (by decide), decide_eq_false_iff_not] at h12
    rw [ProverAsm.Commit.X64.Absorb.and_self_apply, ProverAsm.Commit.X64.Absorb.eq_apply,
      decide_eq_false_iff_not] at hnz
    have hnz' : npoS.eval (cR.envAt k g1 st.data) ≠ 0#64 := fun h0 => hnz (by rw [h0])
    obtain ⟨perf, eff, hw0, hw8, -, hTpe, hT1⟩ := h.2.2.2.2.1.1.1
    have hTlt : T < 2 ^ 64 := by
      by_cases h2 : T < 2
      · omega
      have hnw := (h.2.2.2.2.1.1.2.1 (by omega)).pool.2.2.2.2.2.2.2.2.2.2.1
      unfold NoWrap workerBytes at hnw
      omega
    have h0 := topo_load h hS hA1 rfl rfl (by decide) (o := 0) (by decide)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hw0)
    have h8 := topo_load h hS hA1 rfl rfl (by decide) (o := 8) (by decide) hw8
    have hpar := par_eval h0 h8 (by omega) (by omega) e37 (by omega) (by omega) hnz'
    rw [← hTpe] at hpar
    have hpc : s.pc = Host.addrOf (k + cD.i) := hpc
    refine .done _ (.inl ⟨_, At2.next hA1 hm hpc okD (fresh2_none (by decide))
      (fun q hq => by simp [cD] at hq) (fun q hq => by simp [cD] at hq)
      (fun a ha => ha.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) covD h)) fun h => h.elim)
      ⟨hPQ hm (by simp only [edgeOk2, Bool.and_eq_true] at okD; exact okD.1.1.2) (by simp), hpar⟩⟩)

/-- **From `cD`**: `rebuilds_from_lanes` with the parallel log `planParLog`, to `cP`. -/
theorem cD_step (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hS : 8 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cD (PD rt σ0 T pool wp cell sc lanes m0) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun s => (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cP
      (PP rt σ0 T pool wp cell sc lanes m0) g' s (rtRel σ0.own)) ∨ AtStop s) st := by
  obtain ⟨hLρ, h57, hρ1, hrw8, hrw64, hrw0, h22⟩ := plan_vals h
  have hG := hA.p.1.1.1.2.1
  have v33 : g 33 = BitVec.ofNat 64 (rwOf m0) := hG.2.2.2
  have v22 : g 22 = BitVec.ofNat 64 (proveCommitLoc.rate m0) := (hG.1 22 (by omega) (by omega)).trans h22
  have v35 := hA.p.1.2.1
  have v36 := hA.p.1.2.2.1
  have v37 := hA.p.1.2.2.2
  have v45 := hA.p.2
  have hd : deepOf m0 < 19 := by
    unfold deepOf; split <;> exact planFit_lt (by decide)
  have hpN : planParLog T (codeLogOf m0) ≤ codeLogOf m0 := by
    simp only [planParLog]; split <;> omega
  generalize hrw : rwOf m0 = rw at v33 hrw8 hrw64 hrw0
  obtain ⟨-, -, -, -, -, -, f40, f41⟩ := plan_free
  have hA1 := At2.update (j := 41) (x := BitVec.ofNat 64 (131072 % rw))
    (At2.update (j := 40) (x := BitVec.ofNat 64 (131072 / rw)) hA (by decide) (by decide) f40
      (fun _ => Iff.rfl) (hA.p.of_low fun j hj => setG_ne (by omega)))
    (by decide) (by decide) f41 (fun _ => Iff.rfl)
    (hA.p.of_low fun j hj => by rw [setG_ne (by omega), setG_ne (by omega)])
  generalize hg1 : setG (setG g 40 (BitVec.ofNat 64 (131072 / rw))) 41 (BitVec.ofNat 64 (131072 % rw)) = g1
    at hA1
  have elow : ∀ j, (j < 40 ∨ j = 45) → g1 j = g j := fun j hj => by
    rw [← hg1, setG_ne (by omega), setG_ne (by omega)]
  have e40 : g1 40 = BitVec.ofNat 64 (131072 / rw) := by rw [← hg1, setG_ne (by decide), setG_eq]
  have e41 : g1 41 = BitVec.ofNat 64 (131072 % rw) := by rw [← hg1, setG_eq]
  have e33 : g1 33 = BitVec.ofNat 64 rw := (elow 33 (by omega)).trans v33
  have e37 : g1 37 = BitVec.ofNat 64 (codeLogOf m0) := (elow 37 (by omega)).trans v37
  have hrs : cD.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨-, -, -, -, rax2, rdx2, rdi2⟩ := wR_regs
  obtain ⟨ok0, cov0, ok1, cov1, okd, covd⟩ := wD_ok
  have hP : ∀ {σ : List (Nat × Sym)} {Sy : SState} {s : MachineState},
      Match (cD.envAt k g1 st.data) Sy s.data → s.pc = Host.addrOf (k + cP.i) →
      edgeOk2 σ cD cP 5 Sy [] = true → (cD.dirty ++ []).all (covered σ [] cD cP) = true →
      writesWithin Sy [] = true → (∀ q ∈ σ, 37 < q.1) →
      gOf σ (cD.envAt k g1 st.data) 44 = BitVec.ofNat 64 2305843009213693951 →
      (gOf σ (cD.envAt k g1 st.data) 38 = 0#64 ∨ gOf σ (cD.envAt k g1 st.data) 38 = 1#64 ∧
        RebuildsFromLanes T (codeLogOf m0) (rwOf m0) (proveCommitLoc.rate m0)) →
      Eventually (step1 Host.exe) (fun s => (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cP
        (PP rt σ0 T pool wp cell sc lanes m0) g' s (rtRel σ0.own)) ∨ AtStop s) s := by
    intro σ Sy s hm hpc hok hcov hw hσ h44 h38
    have look : ∀ j, j < 35 → gOf σ (cD.envAt k g1 st.data) j = g j := fun j hj => by
      rw [gOf_lt fun q hq => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hj (by omega)) (Nat.le_of_lt (hσ q hq))]
      exact elow j (.inl (by omega))
    exact .done _ (.inl ⟨_, At2.next hA1 hm hpc hok (fresh2_none (by decide))
      (fun q hq => by simp [cP] at hq) (fun q hq => by simp [cP] at hq)
      (fun a ha => ha.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) fun h => h.elim)
      ⟨⟨PS.walk h hS (At2.weaken hA1 fun hp => hp.1.1.1) hrs hm (by decide) hw (by decide) (by decide) (by decide)
        (hG.of_low fun j hj => look j (by omega)), (look 34 (by omega)).trans hA.p.1.1.2⟩, h44, h38⟩⟩)
  refine At2.walk (cuts := cuts) (jt := jt) hp hA1 wD ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => hP hm hpc ok0 cov0 (by simp only [edgeOk2, Bool.and_eq_true] at ok0; exact ok0.1.1.2)
        (by simp [σPlit]) rfl (.inl rfl),
      fun s ⟨hm, _, hpc⟩ => hP hm hpc ok1 cov1 (by simp only [edgeOk2, Bool.and_eq_true] at ok1; exact ok1.1.1.2)
        (by simp [σPlit]) rfl (.inl rfl),
      fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have e45 : g1 45 = BitVec.ofNat 64 (planParLog T (codeLogOf m0)) := (elow 45 (.inr rfl)).trans v45
  have hx : (noGatherB (.var 45)).eval (cD.envAt k g1 st.data) = false := hc.1
  rw [noGather_eval (env := cD.envAt k g1 st.data) (a := .var 45) (p := planParLog T (codeLogOf m0)) e45
    (by omega) e37 ((elow 36 (by omega)).trans v36)
    ((elow 22 (by omega)).trans v22) (by omega) (by omega) (by omega), decide_eq_false_iff_not] at hx
  obtain ⟨d, pc⟩ := s
  change pc = Host.addrOf (k + 3422) at hpc
  subst hpc
  have hrax := hm.regs .rax _ rax2
  have hrdx := hm.regs .rdx _ rdx2
  have hrdi := hm.regs .rdi _ rdi2
  change _ = BitVec.ofNat 64 131072 at hrax
  change _ = g1 33 at hrdi
  rw [e33] at hrdi
  obtain ⟨hq, hr⟩ := udiv32_nat (n := 131072) (w := rw) (by decide) (by omega)
  refine Eventually.bind (step_div (Or.inl rfl) (r := .rdi) (i := 40) (j := 41) (placed_infix hp code_divP.2.1) hm
    (by rw [hrdx]; rfl) (by rw [hrdi]; exact low32_ne (by omega) (by omega))
    (by rw [hrax, hrdi, hq]; exact e40) (by rw [hrax, hrdi, hr]; exact e41)) fun s' ⟨hps, hms⟩ => ?_
  refine walk_then hp wDd hA1.wf ⟨trivial, trivial⟩ (by rw [hps]) hms
    ⟨fun s'' ⟨hm', _, hpc'⟩ => hP hm' hpc' okd covd
      (by simp only [edgeOk2, Bool.and_eq_true] at okd; exact okd.1.1.2) (by simp [σPr]) rfl ?_, trivial⟩
  refine flag_cases (deep := deepOf m0) (L := logRowsOf m0) hLρ.symm (by simp only [deepOf]) rfl
    (by omega) (by rw [hrw]; exact hrw0) ?_
  rw [hrw]
  exact r15_eval (env := cD.envAt k g1 st.data) (a := .var 45) e45 hpN e37 ((elow 36 (by omega)).trans v36)
    ((elow 22 (by omega)).trans v22)
    ((elow 35 (by omega)).trans v35) e40 hLρ.symm (by omega) (by omega) (by omega) (by omega) (by omega)

end

end

end ProverAsm.Commit.X64.Keep
