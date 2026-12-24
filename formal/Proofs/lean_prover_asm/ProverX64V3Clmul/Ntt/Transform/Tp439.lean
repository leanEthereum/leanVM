module

public import ProverX64V3Clmul.Ntt.Transform.Tp430
public import ProverX64V3Clmul.Ntt.Transform.Walks3
public import ProverX64V3Clmul.Ntt.Transform.SegGa

/-!
# The gathered passes' loop: into it (`c439` to `c461`) and from a pass's end (`c457`)

`Call.s439`: from the passes' dispatch's `__tls_get_addr` (`c439`) to the first pass's head (`c461`): the layer
`start` (ghost `80`), `IN_TASK`'s address (ghost `81`), the source's tag the first pass's (ghost `82`).
`Call.s457`: from a pass's end (`c457`), to the passes' end (`c816`) when the pass ends at `deep_start`, else to
the next pass's head (`c461`), its layer past the pass's (the loop's measure). The pass's setup (`c461` to `c602`)
is `Call.s461` (`Tp461`), its dispatch `Segments.gathered`. The walks write the frame only; the phase-memory part is
`PMLoop`'s.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform
open ProverAsm.Model.Ntt (Plan)

set_option Elab.async false

@[expose] public section

/-- **A cut laid out as `baseT`'s but for its bounds**: its regions, its dirty range and the stack argument's
alias (`c461`'s bounds add a fact, not an alias). -/
structure StkLike (A : Cut2) : Prop where
  rs : A.rs = entry.rs ++ [stkR]
  dirty : A.dirty = [(0, 0, 624)]
  stkAlias : A.S.aliases.lookup (.ptr 0 632) = some (6, 0)

theorem BaseLike.stk {A : Cut2} (h : BaseLike A) : StkLike A :=
  ⟨h.rs, h.dirty, by unfold Cut2.S; rw [h.aliases, h.bounds]; rfl⟩

theorem StkLike.plain {A : Cut2} (h : StkLike A) : Plain A :=
  ⟨by rw [h.rs]; rfl, by rw [h.rs]; rfl, fun q hq => by rw [h.dirty] at hq; exact List.mem_singleton.mp hq⟩

section
variable [Host] {k : Nat} {c : Call} {PM : PMem}

/-- **A leaf at a cut of the loop**: `Call.stepG` to a cut `B` laid out as `baseT`'s but for its bounds, the
phase-memory part given along the edge. -/
theorem Call.stepL {A B : Cut2} (hAl : StkLike A) (hBr : B.rs = entry.rs ++ [stkR])
    (hBd : B.dirty = [(0, 0, 624)]) (hBa : B.aliases = stkA) {i j : Nat}
    {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}
    (hA : At2 k c.m0 fsz c.Out (c.heap i) A (fact c PM i) g st)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B 7 S lim = true) (hlim : LimOk lim) (h3 : 291 < i ∨ (3, 0, 32) ∈ lim → 291 < j)
    (hσ : σ.all (fun q => decide (20 ≤ q.1)) = true)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hB : baseF c j (gOf σ (A.envAt k g st.data)) st'.data)
    (hP : (∀ n < 20, gOf σ (A.envAt k g st.data) n = g n) → SameOutside st.data.dmem st'.data.dmem (WalkW g) →
      Kept st.data.dmem st'.data.dmem → PM j (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 fsz c.Out (c.heap j) B (fact c PM j) (gOf σ (A.envAt k g st.data)) st' := by
  let E := A.envAt k g st.data
  have hp : Plain A := hAl.plain
  have hBp : Plain B := ⟨by rw [hBr]; rfl, by rw [hBr]; rfl, fun q hq => by rw [hBd] at hq; exact List.mem_singleton.mp hq⟩
  have hl : ∀ n < 20, gOf σ E n = g n := fun n hn => gOf_low hσ E hn
  have hw : writesWithin S lim = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  refine Call.next hA hp hBp hBd hm hpc hok hlim h3 (fresh2_none (by rw [hBr]; decide)) (fun q hq => ?_) hbd
    ⟨hB, hP hl ((hm.sameOutside_within hA.wf hw).mono fun a h => walkW_of_lim hA hp hlim h) (hm.kept_ro hA.wf)⟩
  rw [hBa] at hq
  simp only [stkA, List.mem_singleton] at hq
  subst hq
  have hal := hA.m.aliases (.ptr 0 632) 6 0 hAl.stkAlias
  have e0 : ∀ (B : Cut2) (g' : Nat → BitVec 64) (d : MachineData), B.rs = entry.rs ++ [stkR] →
      (B.envAt k g' d).base 0 = g' 17 ∧ (B.envAt k g' d).base 6 = g' 19 := fun B g' d h => by
    refine ⟨Env.base_eq (n := fsz + 8) ?_, Env.base_eq (n := 8) ?_⟩ <;>
      · show (B.regions g')[_]? = _
        rw [Cut.regions_get, h]
        rfl
  obtain ⟨a0, a6⟩ := e0 A g st.data hAl.rs
  obtain ⟨b0, b6⟩ := e0 B (gOf σ E) st'.data hBr
  show (B.envAt k (gOf σ E) st'.data).base 0 + BitVec.ofInt 64 632 = _
  rw [b0, b6, hl 17 (by decide), hl 19 (by decide)]
  have : E.base 0 + BitVec.ofInt 64 632 = E.base 6 + BitVec.ofInt 64 0 := hal
  rwa [a0, a6] at this

/-- **The base part at a segment's cut** (`segCuts`), from one at a cut past `c180` whose ghosts below `30` are the
same: the plan's numbers carry over; `SegAt` and `SrcF` given. -/
theorem baseF_seg {i j : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (hi : 180 ≤ i) (hj : j ∈ segCuts)
    (h : BaseAt c i g d) (he : ∀ n, n < 30 → g' n = g n) (hdf : d'.df = false) (hseg : SegAt c j g')
    (hsrc : SrcF c j g' d') : baseF c j g' d' := by
  have hj' : j = 461 ∨ j = 602 ∨ j = 457 := by simpa [segCuts] using hj
  refine ⟨by omega, ⟨⟨hdf, ?_, ?_⟩, fun _ => ?_, fun _ => ?_, fun h' => absurd h' (by omega), fun _ => ?_,
    fun _ => ?_, fun _ => ?_, fun h' => absurd h' (by omega), fun h' => absurd h' (by omega),
    fun h' => absurd h' (by omega), fun h' => absurd h' (by omega), fun h' => absurd h' (by omega),
    fun h' => absurd h' (by omega), fun h' => absurd h' (by omega), fun _ h' => absurd h' (by omega),
    fun h' => absurd h' (by omega), fun h' => absurd h' (by omega), hseg, hsrc⟩⟩
  · rw [he 21 (by decide)]; exact h.b0.logd
  · rw [he 29 (by decide)]; exact h.b0.num
  · rw [he 22 (by decide)]; exact h.g22 (by omega)
  · rw [he 23 (by decide)]; exact h.g23 (by omega)
  · rw [he 25 (by decide)]; exact h.g25 (by omega)
  · rw [he 26 (by decide)]; exact h.g26 (by omega)
  · rw [he 27 (by decide)]; exact h.g27 (by omega)

/-- The frame's base `8` modulo `16` at every cut (the entry's RSP `8` modulo `16`, less `624`). -/
theorem Pre.fbase16 (hp : Pre c) {A : Cut2} {i : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out (c.heap i) A P g st) :
    (g 17).toNat % 16 = 8 := by
  rw [← BitVec.add_sub_cancel (g 17) (BitVec.ofNat 64 fsz), hA.fixed.base]
  exact fbase_mod hp.pre.2.1

/-- **From the passes' dispatch's `__tls_get_addr` (`c439`)**: to the first pass's head (`c461`), at the layer
`start`, `IN_TASK`'s address at `(%rsp)`, the source's tag the first pass's. -/
theorem Call.s439 (hk : Placed code k) (hp : Pre c) (hL : PMLoop c PM) :
    c.From k PM c439 (c.Lands k PM c461) := by
  intro g st hA
  change At2 k c.m0 fsz c.Out (c.heap 439) c439 (fact c PM 439) g st at hA
  have hb := hA.p.1.2
  obtain ⟨hlt, h30⟩ := hb.s439 rfl
  have h32 := hb.t32 (.inr rfl)
  have hAl : BaseLike c439 := baseT_like
  have e2 : (g 2).toNat = c.a.start := g_start hp hA
  have h25 := hb.g25 (by decide)
  have hds : c.plan.deepStart =
      max (max (c.a.N - deepFit c.a.N c.a.numNtts c.a.start) (ProverAsm.Model.Ntt.parLog c.T c.a.N)) c.a.start :=
    deepStart_eq c.T c.a.N c.a.numNtts c.a.start
  have h16 := hp.fbase16 hA
  refine At2.walk (cuts := gCuts) (jt := jt) hk hA w439 ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ (.inr ⟨gOf σ461 (c439.envAt k g st.data), ?_⟩), trivial⟩
  let E := c439.envAt k g st.data
  have e80 : gOf σ461 E 80 = g 2 := rfl
  have e81 : gOf σ461 E 81 = c.sc.tbs 0 + addrOf inTaskDtpoffLabel := by
    show BinOp.apply .add .W64 (g 30) (Kraken.Labels.label! inTaskDtpoffLabel).toBitVec = _
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [h30]
    rfl
  have e82 : gOf σ461 E 82 = g 32 := rfl
  have hw : writesWithin w439.S0 limF = true := by
    have := w439_0
    simp only [edgeOk2, Bool.and_eq_true] at this
    exact this.1.1.2
  refine Call.stepL (A := c439) (B := c461) hAl.stk rfl rfl rfl hA hm hpc w439_0
    (fun q hq => .inl (List.mem_singleton.mp hq)) (by decide) rfl
    (fun q hq => c461_bounds (by rw [gOf_low rfl E (by decide : 17 < 20)]; exact h16) q hq)
    (baseF_seg (by decide) (by decide) hb (gOf_lt30 rfl E) (hm.df.trans hb.b0.df)
      ⟨fun _ => ⟨?_, ?_, e81, ?_⟩, fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ ?_)
    (fun hl hs hk => hL.e439 g _ st.data s.data hl (by rw [e80]; exact e2) hs hk hA.p.2)
  · -- the layer `start`, one the loop reaches
    rw [e80, e2]
    exact ⟨Nat.le_refl _, Plan.start_le_deepStart _ _ _ _, .inl rfl⟩
  · rw [e80, e2, hds]
    omega
  · -- the source's tag the first pass's
    rw [e82, e80, e2]
    unfold Call.gsrc
    rw [ite_eq_left rfl]
    rcases h32 with ⟨h, hr⟩ | ⟨h, hr⟩ <;> simp only [h, hr, ↓reduceIte] <;> rfl
  · -- the source's words from `8` with the tag `3`
    rintro (⟨h | h, -⟩ | ⟨-, h⟩)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rw [e82] at h
      exact (hb.src (.inl ⟨.inr rfl, h⟩)).walk hp hA hAl.stk.plain hm (fun q hq => .inl (List.mem_singleton.mp hq))
        (by decide) hw

/-- **From a pass's end (`c457`)**: to the passes' end (`c816`) when the pass ends at `deep_start`, else to the
next pass's head (`c461`), at a layer past the pass's. -/
theorem Call.s457 (hk : Placed code k) (hp : Pre c) (hL : PMLoop c PM) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (c.heap 457) c457 (fact c PM 457) g st) :
    Eventually (step1 Host.exe) (fun s => AtStop s ∨ c.Lands k PM c816 s ∨
      ∃ g', c.AtF k PM c461 g' s ∧ (g 80).toNat < (g' 80).toNat) st := by
  have hb := hA.p.1.2
  obtain ⟨hmem, h81⟩ := hb.seg.2.2.1 rfl
  obtain ⟨hsL, hG1, hLG⟩ := Plan.gatheredFrom_cover c.plan (Plan.one_le_fit _ _)
    (c.plan.deepStart - c.plan.start) c.plan.start (Nat.le_refl _) _ hmem
  simp only at hsL hG1 hLG
  replace hsL : c.a.start ≤ (g 80).toNat := hsL
  obtain ⟨-, -, -, -, -, -, -, hsN, hN63, -⟩ := hp.args
  have hds : c.plan.deepStart ≤ c.a.N := Plan.deepStart_le c.T c.a.N c.a.numNtts c.a.start hsN
  have h26 := hb.g26 (by decide)
  have h16 := hp.fbase16 hA
  have hAl : BaseLike c457 := baseT_like
  let E := c457.envAt k g st.data
  have eadd : (BinOp.apply .add .W64 (g 80) (g 83)).toNat = (g 80).toNat + (g 83).toNat := by
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (lt_of_le_of_lt (show (g 80).toNat + (g 83).toNat ≤ 63 by omega)
      (by decide))]
  have hcond : SBool.eval E (.not (.cmp .ult .W64 (.bin .add .W64 (.var 80) (.var 83)) (.var 26))) =
      !decide ((g 80).toNat + (g 83).toNat < c.plan.deepStart) := by
    show (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 80) (g 83)) (g 26)) = _
    rw [cmp_ult, eadd, h26]
  refine At2.walk (cuts := gCuts) (jt := jt) hk hA w457 ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the pass ends at `deep_start`: the passes' end
    obtain ⟨h0, -⟩ := hc
    rw [hcond, Bool.not_eq_true', decide_eq_false_iff_not] at h0
    have heq : (g 80).toNat + (g 83).toNat = c.plan.deepStart := by omega
    have e33 : gOf [(33, .lit 0)] E 33 = 0#64 := rfl
    refine .done _ (.inr (.inl ⟨_, Call.stepL (A := c457) (B := c816) hAl.stk rfl rfl rfl hA hm hpc w457_0
      (fun q hq => .inl (List.mem_singleton.mp hq)) (by decide) rfl
      (fun q (hq : q ∈ c816.bounds) => absurd hq List.not_mem_nil)
      (baseF_carry (by decide) (by decide) (by decide) (by decide) (by decide) hb (gOf_lt30 rfl _)
        (hm.df.trans hb.b0.df) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun _ => ⟨e33, by show c.a.start < c.plan.deepStart; omega⟩) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (by decide))
      (fun hl hs hk => hL.e816 g _ st.data s.data hl heq hs hk hA.p.2)⟩))
  · -- the next pass
    obtain ⟨h0, -⟩ := hc
    rw [hcond, Bool.not_eq_false', decide_eq_true_eq] at h0
    have e80 : (gOf σ457 E 80).toNat = (g 80).toNat + (g 83).toNat := eadd
    have e81 : gOf σ457 E 81 = g 81 := rfl
    have e82 : gOf σ457 E 82 = 0#64 := rfl
    refine .done _ (.inr (.inr ⟨_, Call.stepL (A := c457) (B := c461) hAl.stk rfl rfl rfl hA hm hpc w457_1
      (fun q hq => .inl (List.mem_singleton.mp hq)) (by decide) rfl
      (fun q hq => c461_bounds (by rw [gOf_low rfl E (by decide : 17 < 20)]; exact h16) q hq)
      (baseF_seg (by decide) (by decide) hb (gOf_lt30 rfl E) (hm.df.trans hb.b0.df)
        ⟨fun _ => ⟨?_, by rw [e80]; exact h0, by rw [e81]; exact h81, ?_⟩, fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ ?_)
      (fun hl hs hk => hL.e457 g _ st.data s.data hl e80 hs hk hA.p.2), by rw [e80]; omega⟩))
    · -- the next pass's layer, one the loop reaches
      rw [e80]
      exact ⟨by omega, by omega, .inr ⟨_, hmem, rfl⟩⟩
    · -- the source's tag `0`: the window's replicas
      rw [e82, e80]
      unfold Call.gsrc
      rw [ite_eq_right (by show ¬ _ = c.a.start; omega)]
      rfl
    · rintro (⟨h | h, -⟩ | ⟨-, h⟩)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · rw [e82] at h
        exact absurd h (by decide)

end

end

end ProverX64V3Clmul.Ntt.Transform
