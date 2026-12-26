module

public import ProverAsm.Transcript.X64Tier.Grind.ClaimSafe
public import ProverAsm.Runtime.ClaimIn

/-!
# A window's dispatch under the pool's one contract

`grind_dispatch`: a site that meets `DispatchAt` with the grind job published, from the store that opens the dispatch to the end of the
site's wait (`DrainSpecMachine`), the job by `grind_safe`. What it leaves is a `DrainEnd` with the effect `grindEff` of one claim of all
tasks: `best` holds the window's first hit.
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Keccak LeanVM.Semantics LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Transcript

public section

variable [Host] {data : BitVec 64} {e : GrindEnv} {tmpl : KeccakState} {pos bits w : Nat}

omit [Host] in
/-- A tiling whose claims each take all tasks is one claim. -/
theorem tiles_one {T : Nat} : ∀ {cs : List Claim}, Tiles T 0 512 cs → (∀ c ∈ cs, c.start = 0 ∧ c.stop = 512) →
    ∃ c, cs = [c] ∧ c.start = 0 ∧ c.stop = 512
  | [], h, _ => absurd (show 512 ≤ 0 from h) (by decide)
  | [c], _, h => ⟨c, rfl, h c List.mem_cons_self⟩
  | c :: c' :: _, ⟨_, _, _, _, h', _⟩, h => by
    have h1 := h c List.mem_cons_self
    have h2 := h c' (List.mem_cons_of_mem _ List.mem_cons_self)
    omega

/-- **What the window's dispatch leaves**, from the job's end in the real memory. -/
theorem grindEnd {D : Disp} {γ : Ghost} {d : DataMem} (hjob : D.job.tasks = 512) (h0 : D.first = 0)
    (hbest : WordAt D.m.dmem e.best 8 usizeMax) (hdf : D.m.df = false)
    (h : LocalReal D False (fun _ ↦ InRange e.best 8) (GQ (windowPred tmpl pos bits w) e.best) γ d) :
    ∃ lines', DrainEnd D.S D.T D.job D.first (grindEff (windowPred tmpl pos bits w) e.best) (LateFree D.σ D.wp D.T D.tbs) D.rt D.σ D.tbs
      D.off D.lines D.m { D.m with dmem := d } γ.rt lines' := by
  obtain ⟨⟨cs, gs, lines', h1, h2, -, hU, h3, h4, h5, h6, -, h7⟩, -⟩ := h
  have hgs : cs.flatMap gs = [] := by
    rw [List.flatMap_eq_nil_iff]
    exact fun c hc ↦ (h2 c hc).1.1
  rw [hgs] at h4
  refine ⟨lines', ⟨cs, h1, fun q hq ↦ ?_⟩, h3, fun _ h ↦ (nomatch h), h4, h5, ⟨fun _ _ ↦ rfl, h6⟩, hdf⟩
  rw [h0, hjob] at h1
  obtain ⟨c, rfl, -⟩ := tiles_one h1 fun c hc ↦ (h2 c hc).1.2.1
  have hw := (h2 c List.mem_cons_self).1.2.2
  show d.get? q = (grindEff _ e.best c D.m.dmem).get? q
  simp only [not_or, not_and, Classical.not_not] at hq
  obtain ⟨n1, ⟨n2, n3⟩, nl, n4⟩ := hq
  by_cases hb : InRange e.best 8 q
  · obtain ⟨i, hi, rfl⟩ : ∃ i < 8, q = e.best + BitVec.ofNat 64 i := ⟨_, hb, (ProverX64V3Clmul.Runtime.addr_of_sub' _ _).symm⟩
    have hw' := wordAt_grindEff (windowPred tmpl pos bits w) e.best c D.m.dmem
    rw [hbest.2] at hw'
    rw [hw.byte hi, hw'.byte hi]
  rw [get?_grindEff_out _ _ _ _ hb]
  have hrt : ¬ RtMem D.σ D.T D.lines D.m.dmem q := by
    intro h
    obtain ⟨b, hb, hb', hn, -⟩ := n4 h
    rcases h4 b hb hb' with h | ⟨i, hi, e⟩
    · cases h
    · exact hn i hi e
  by_cases hs : ∃ v < D.T, InRange (scratchCell (D.tbs v) D.off) scratchCellBytes q
  · obtain ⟨v, hv, hs⟩ := hs
    exact (hU id).2 v hv q hs
  refine h7 q ?_
  rintro ((h | h | h | h) | h | h | ⟨_, _, h⟩)
  · exact n1 h
  · exact n2 h
  · exact n3 h
  · exact nl h
  · exact hrt h
  · exact hs h
  · exact hb h

/-- **A window's dispatch**, the closure and `first_nonce` placed: from the store that opens it, the machine reaches the end of the site's wait,
no worker left, and `best` holds what one claim of all tasks leaves in it from nothing found. -/
theorem grind_dispatch {rt : Runtime} {S T off kc kf : Nat} {tbs : Nat → BitVec 64} {cell wp : BitVec 64} {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I : MachineState → Prop}
    (hc : Placed FiatShamirProverFiatShamirStateClosure0.code kc) (hf : Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code kf)
    (hd : DrainSpecMachine rt S cell off) (hS : grindClaimStack ≤ S)
    (hA : DispatchAt rt S T tbs off (grindJob data) cell σ lines wp o m slot priv out J₀ I fun _ ↦ False)
    (hinv : GrindInv data e tmpl pos bits w m.dmem) (hbest : WordAt m.dmem e.best 8 usizeMax) (hal : e.best.toNat % 8 = 0)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off (grindJob data) cell σ lines 0 m slot priv (fun _ ↦ False) stk mem) (GrindJ e data)
      (fun _ ↦ GRd e data) fun _ ↦ InRange e.best 8) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T (grindJob data) 0 (grindEff (windowPred tmpl pos bits w) e.best) (LateFree σ wp T tbs) rt σ tbs off lines m
        { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have e' := there_wp hA.there
  subst e'
  have hT : 0 < T := Nat.lt_of_lt_of_le (by decide) hA.there.two
  obtain ⟨μ, hopen⟩ := hA.opened
  refine (hd T (grindJob data) 0 σ tbs lines (fun γ d ↦ LocalReal (dispOf rt S T tbs off (grindJob data) cell σ lines 0 m slot priv (fun _ ↦ False) (fun _ ↦ 0) m.dmem)
    False (fun _ ↦ InRange e.best 8) (GQ (windowPred tmpl pos bits w) e.best) γ d) slot out priv J₀ I (fun _ ↦ False) μ _ o m hA.pre hA.cellEq hA.rtAt hA.tls hA.cells
    hA.loc hA.there hA.room hA.entry0 hA.exited0 hopen hA.quiet hA.stops fun stk mem P ↦ ⟨hA.slots stk mem, ?_⟩).mono fun st h ↦ ?_
  · have E := hA.entry stk mem
    have hJ := hJ stk mem
    have use : ∀ q, GrindJ e data q → _ := fun q hq ↦ hJ.use E (hA.pool stk mem) P (c := ⟨0, 512, 0⟩) ⟨by decide, Nat.le_refl _, hT⟩ (q := q) (by
      obtain ⟨r, hr, hq⟩ := hq
      exact (List.mem_cons.mp hr).elim (fun h ↦ .inr (by rw [h] at hq; exact hq)) fun h ↦ .inl ⟨r, h, hq⟩)
    have same : ∀ q, GrindJ e data q → mem.get? q = m.dmem.get? q := fun q hq ↦ (use q hq).2.1
    have G : GJob (dispOf rt S T tbs off (grindJob data) cell σ lines 0 m slot priv (fun _ ↦ False) stk mem) data e tmpl pos bits w := {
      ent := E.ok P
      job := rfl
      first := rfl
      room := hS
      inv := grindInv_of_agree hinv (fun q hq ↦ P.mapped (D := dispOf rt S T tbs off (grindJob data) cell σ lines 0 m slot priv (fun _ ↦ False) stk mem) hq)
        fun r hr i hi ↦ same _ ⟨r, List.mem_cons_of_mem _ hr, NativeRustcX64.Sym.Cfg.inRange_base_add hi⟩
      best := hbest.of_agree fun i hi ↦ same _ (bestJ (NativeRustcX64.Sym.Cfg.inRange_base_add hi))
      al := hal
      bytes := fun q hq ↦ ⟨(use q hq).1, (use q hq).2.2.1, (use q hq).2.2.2.1, (use q hq).2.2.2.2.1, (use q hq).2.2.2.2.2⟩
      fixed := fun q hq ↦ (hJ.writes ⟨0, 512, 0⟩ q ⟨by decide, Nat.le_refl _, hT⟩ hq).2
      pos := hT }
    refine ⟨_, _, _, (grind_safe G hc hf).post_mono fun γ M h' j _ d hd σ' d' hl ↦ ?_⟩
    have hb := fun (c : Claim) (q : BitVec 64) (_ : ClaimOf T (grindJob data).tasks c) (hq : GRd e data q ∨ InRange e.best 8 q) ↦
      G.bytes q (hq.elim GRd.job bestJ)
    have hfr : ∀ (c : Claim) (bs : List (BitVec 64 × Nat)) (d d' : DataMem), ClaimOf T (grindJob data).tasks c → GQ (windowPred tmpl pos bits w) e.best c bs d →
        (∀ q, GRd e data q ∨ InRange e.best 8 q ∨ InWords bs q → d'.get? q = d.get? q) → GQ (windowPred tmpl pos bits w) e.best c bs d' :=
      fun _ _ _ _ _ h hag ↦ ⟨h.1, h.2.1, h.2.2.of_agree fun i hi ↦ hag _ (.inr (.inl (NativeRustcX64.Sym.Cfg.inRange_base_add hi)))⟩
    -- The post does not read the places of the stacks.
    have hr : LocalReal (dispOf rt S T tbs off (grindJob data) cell σ lines 0 m slot priv (fun _ ↦ False) stk mem) False
        (fun _ ↦ InRange e.best 8) (GQ (windowPred tmpl pos bits w) e.best) { γ with rt := σ' } d' :=
      (LocalEnd.real (R := fun _ ↦ GRd e data) E P hb hfr h' hd).late (R := fun _ ↦ GRd e data) E P hb hfr hl
    exact hr
  · rcases h with h | ⟨hpc, hi, ⟨j, -, hw⟩, γ, hγ⟩
    · exact h.elim
    · exact ⟨hpc, hi, ⟨j, hw⟩, ⟨γ.rt, grindEnd rfl rfl hbest hA.pre.2.2.2.2.2.2.2.2 hγ⟩, hγ.2⟩

end

end ProverAsm.Transcript.X64Tier.Grind
