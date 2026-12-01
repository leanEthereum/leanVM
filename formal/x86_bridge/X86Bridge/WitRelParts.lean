module

public import X86Bridge.WitRelAux

/-!
# `run` from its parts

The converse of `run_hints`: a trace of values with the checks `run` makes, and a proof `prove` returns on the stream
`allHints` of them, make `run` return the result with those values. With `run_hints` this says `run` returns exactly
where such a trace exists.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 X86.Model LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest.Prover
open X86.Pilot.ADCallees (Strm hPush)
open X86.Pilot.NodeAggModel (Fns In Out Region Defer ChildV cSums cClaims cPis vars Guest run item leafOf)

/-- **`run`'s checks that `RunTrace` leaves out**: the scheme lists are not both empty without a root, and the raw
orders index the elements. -/
structure RunGuards (I : In) (rx rs : Region) (pick : ℕ) : Prop where
  publishes : ¬(rx.signers.isEmpty = true ∧ rs.signers.isEmpty = true ∧
    (I.children.getD pick ⟨[], [], none, []⟩).da.isNone = true)
  rawX : ∀ j ∈ rx.rawOrder, j < I.xmssEl.length
  rawS : ∀ j ∈ rs.rawOrder, j < I.sphincsEl.length

/-- **`run` returns on a trace**: the values, the checks, and `prove`'s proof on `allHints`. -/
theorem run_of_parts {F : Fns} {G : Guest} {I : In} {rx rs : Region} {csums : List (List V)}
    {carried : List Defer} {pis : List (List V)} {ws : List (List V × List Strm)} {das : List (List UInt8)}
    {bh : List Strm} {pick : ℕ} {defer : Defer} {pi : List V} {proof : X86.Pilot.NodeAggModel.ProofV}
    (ht : RunTrace F I rx rs csums carried pis ws das bh pick defer pi) (hg : RunGuards I rx rs pick)
    (hp : F.prove G (allHints F I rx rs ((ws.drop I.children.length).map (·.2)) carried das
        ((ws.take I.children.length).map (·.2)) bh pick) pi I.rate = some proof) :
    run F G I = some ⟨rx.signers, rs.signers, (I.children.getD pick ⟨[], [], none, []⟩).da, defer.1, proof⟩ := by
  unfold run
  simp only [guard, bind_iff, pure_bind, guard_some, unit_ex]
  have hpt : (I.children.all fun c => decide (c.point.length = vars I)) = true :=
    List.all_eq_true.mpr fun c hc => by simpa using ht.points c hc
  have hso : (I.children.all fun c => X86.Pilot.NodeAggModel.sorted c.xmss &&
      X86.Pilot.NodeAggModel.sorted c.sphincs) = true :=
    List.all_eq_true.mpr fun c hc => by simp [(ht.sortedCh c hc).1, (ht.sortedCh c hc).2]
  have hraw : ((rx.rawOrder.all fun j => decide (j < I.xmssEl.length)) &&
      (rs.rawOrder.all fun j => decide (j < I.sphincsEl.length))) = true := by
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨hg.rawX, hg.rawS⟩
  have hpk := ht.pickEq
  subst hpk
  by_cases hn : I.children.length = 0
  · have hn' : I.children = [] := List.length_eq_zero_iff.mp hn
    refine ⟨ht.rate, ht.nChildren, hpt, hso, rx, ht.planX, rs, ht.planS, hg.publishes, hraw, csums, ht.csumsEq,
      carried, ht.carriedEq, pis, ht.pisEq, ws, ht.wsEq, das, ht.dasEq, [], by simp [hn], [], by simp [hn], ?_⟩
    obtain ⟨hd0, hb0⟩ := ht.leaf hn'
    subst hd0
    subst hb0
    rw [ite_pos' _ _ hn]
    simp only [bind_iff, Option.pure_def, Option.some.injEq]
    exact ⟨pi, ht.digest, proof, by simpa only [allHints, hn, ↓reduceIte] using hp, rfl⟩
  · have hne : I.children ≠ [] := fun h => hn (by simp [h])
    obtain ⟨fsums, fresh, hfs, hfr, hb⟩ := ht.batch hne
    refine ⟨ht.rate, ht.nChildren, hpt, hso, rx, ht.planX, rs, ht.planS, hg.publishes, hraw, csums, ht.csumsEq,
      carried, ht.carriedEq, pis, ht.pisEq, ws, ht.wsEq, das, ht.dasEq, fsums, hfs, fresh, hfr, ?_⟩
    rw [ite_neg' _ _ hn]
    simp only [bind_iff, Option.pure_def, Option.some.injEq]
    exact ⟨⟨bh, defer⟩, hb, pi, ht.digest, proof, by simpa only [allHints, hn, ↓reduceIte] using hp, rfl⟩

/-- **`run_hints` with the guards**: a successful `run` has a trace, its guards, and applies `F.prove` to `allHints`
of the trace, giving the output's proof. -/
theorem run_hints' {F : Fns} {G : Guest} {I : In} {o : Out} (h : run F G I = some o) :
    ∃ rx rs csums carried pis ws das bh pick defer pi,
      RunTrace F I rx rs csums carried pis ws das bh pick defer pi ∧ RunGuards I rx rs pick ∧
      F.prove G (allHints F I rx rs ((ws.drop I.children.length).map (·.2)) carried das
        ((ws.take I.children.length).map (·.2)) bh pick) pi I.rate = some o.proof ∧
      o.xmss = rx.signers ∧ o.sphincs = rs.signers ∧
      o.da = (I.children.getD pick ⟨[], [], none, []⟩).da ∧ o.point = defer.1 := by
  unfold run at h
  simp only [guard, bind_iff, pure_bind, guard_some, unit_ex] at h
  obtain ⟨⟨hr1, hr2⟩, hc16, hpt, hsort, rx, hrx, rs, hrs, hne, hraw, cs, hcs, car, hcar, pis, hpis, ws, hws, das,
    hdas, fs, hfs, fr, hfr, hfin⟩ := h
  have hpt' : ∀ c ∈ I.children, c.point.length = vars I := fun c hc => by
    simpa using List.all_eq_true.mp hpt c hc
  have hso : ∀ c ∈ I.children, X86.Pilot.NodeAggModel.sorted c.xmss = true ∧
      X86.Pilot.NodeAggModel.sorted c.sphincs = true := fun c hc => by
    simpa using List.all_eq_true.mp hsort c hc
  have hraw' : (∀ j ∈ rx.rawOrder, j < I.xmssEl.length) ∧ ∀ j ∈ rs.rawOrder, j < I.sphincsEl.length := by
    simpa only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using hraw
  by_cases hn : I.children.length = 0
  · rw [ite_pos' _ _ hn] at hfin
    simp only [bind_iff, Option.pure_def, Option.some.injEq] at hfin
    obtain ⟨pi, hpi, proof, hpr, rfl⟩ := hfin
    refine ⟨rx, rs, cs, car, pis, ws, das, [], _, leafOf I, pi,
      ⟨⟨hr1, hr2⟩, hc16, hpt', hso, hrx, hrs, hcs, hcar, hpis, hws, hdas, rfl,
        fun h => absurd (List.length_eq_zero_iff.mp hn) h,
        fun _ => ⟨rfl, rfl⟩, hpi⟩, ⟨hne, hraw'.1, hraw'.2⟩, ?_, rfl, rfl, rfl, rfl⟩
    simpa only [allHints, hn, ↓reduceIte] using hpr
  · rw [ite_neg' _ _ hn] at hfin
    simp only [bind_iff, Option.pure_def, Option.some.injEq] at hfin
    obtain ⟨⟨bh, defer⟩, hb, pi, hpi, proof, hpr, rfl⟩ := hfin
    refine ⟨rx, rs, cs, car, pis, ws, das, bh, _, defer, pi,
      ⟨⟨hr1, hr2⟩, hc16, hpt', hso, hrx, hrs, hcs, hcar, hpis, hws, hdas, rfl,
        fun _ => ⟨fs, fr, hfs, hfr, hb⟩, fun h => absurd (by simp [h]) hn, hpi⟩,
        ⟨hne, hraw'.1, hraw'.2⟩, ?_, rfl, rfl, rfl, rfl⟩
    simpa only [allHints, hn, ↓reduceIte] using hpr

end X86Bridge.Wit

end
