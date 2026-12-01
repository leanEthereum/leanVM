module

public import X86Bridge.WitMatchOf
public import X86Bridge.WitAgg

/-!
# `run_hints`: `NodeAggModel.run` hands `prove` the stream `allHints`

If `run F G I = some o`, then the intermediate values `run` computes (the regions, the carried claims, the DA
digests, the pool's results, the batching's streams, the picked DA slot, the statement's digest) exist with the
checks `run` makes (`RunTrace`), and `F.prove` is applied to `allHints` of them and returns `o.proof`. So
`allHints_honest`'s stream is the one the node model proves with, not a restatement.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 X86.Model LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest.Prover
open X86.Pilot.ADCallees (Strm hPush)
open X86.Pilot.NodeAggModel (Fns In Out Region Defer ChildV Guest run item cSums cClaims cPis vars leafOf)

/-- **What a successful `run` computed**: each value with the call that gave it. -/
structure RunTrace (F : Fns) (I : In) (rx rs : Region) (csums : List (List V)) (carried : List Defer)
    (pis : List (List V)) (ws : List (List V × List Strm)) (das : List (List UInt8)) (bh : List Strm)
    (pick : ℕ) (defer : Defer) (pi : List V) : Prop where
  rate : 1 ≤ I.rate ∧ I.rate ≤ 4
  nChildren : I.children.length ≤ 16
  points : ∀ c ∈ I.children, c.point.length = vars I
  sortedCh : ∀ c ∈ I.children, X86.Pilot.NodeAggModel.sorted c.xmss = true ∧
    X86.Pilot.NodeAggModel.sorted c.sphincs = true
  planX : F.plan I.xmss (I.children.map (·.xmss)) = some rx
  planS : F.plan I.sphincs (I.children.map (·.sphincs)) = some rs
  csumsEq : cSums F I = some csums
  carriedEq : cClaims F I csums = some carried
  pisEq : cPis F I carried = some pis
  wsEq : (List.range (I.children.length + rx.rawOrder.length + rs.rawOrder.length)).mapM
    (item F I rx rs pis) = some ws
  dasEq : I.children.mapM (fun c => F.daDigest c.da) = some das
  pickEq : pick = (I.children.findIdx? (·.da.isSome)).getD I.children.length
  batch : I.children ≠ [] → ∃ (fsums : List (List V)) (fresh : List Defer),
    ((ws.take I.children.length).mapM fun w => F.sums I.table w.1) = some fsums ∧
    (((ws.take I.children.length).zip fsums).mapM fun (w, s) => (F.value w.1 s).map fun v => (w.1, v)) =
      some fresh ∧
    F.batch I.table pis ((fresh.zip carried).flatMap fun (f, c) => [f, c])
      ((fsums.zip csums).flatMap fun (f, c) => f ++ c) = some (bh, defer)
  leaf : I.children = [] → defer = leafOf I ∧ bh = []
  digest : F.digest I.iv rx.signers rs.signers
    ((I.children.getD pick ⟨[], [], none, []⟩).da) defer = some pi

theorem guard_iff {β : Type} {p : Prop} [Decidable p] {f : Unit → Option β} {b : β} :
    ((if p then pure () else failure : Option Unit) >>= f) = some b ↔ p ∧ f () = some b := by
  by_cases hp : p <;> simp [hp]

theorem guard_some {p : Prop} [Decidable p] {a : Unit} :
    (if p then pure () else failure : Option Unit) = some a ↔ p := by
  by_cases hp : p <;> simp [hp]

theorem unit_ex {P : Prop} (Q : Unit → Prop) : (∃ a : Unit, P ∧ Q a) ↔ P ∧ Q () :=
  ⟨fun ⟨a, hp, hq⟩ => ⟨hp, by cases a; exact hq⟩, fun ⟨hp, hq⟩ => ⟨(), hp, hq⟩⟩

theorem ite_pos' {α : Type} {c : Prop} [Decidable c] (a b : α) (h : c) : ite c a b = a := by simp [h]

theorem ite_neg' {α : Type} {c : Prop} [Decidable c] (a b : α) (h : ¬c) : ite c a b = b := by simp [h]

theorem bind_iff {α β : Type} {x : Option α} {f : α → Option β} {b : β} :
    (x >>= f) = some b ↔ ∃ a, x = some a ∧ f a = some b := Option.bind_eq_some_iff

/-- **`run` proves with `allHints`**: a successful `run` has a trace, and applies `F.prove` to the guest, `allHints`
of the trace's values, the statement's digest and the rate, giving the output's proof. -/
theorem run_hints {F : Fns} {G : Guest} {I : In} {o : Out} (h : run F G I = some o) :
    ∃ rx rs csums carried pis ws das bh pick defer pi,
      RunTrace F I rx rs csums carried pis ws das bh pick defer pi ∧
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
  by_cases hn : I.children.length = 0
  · rw [ite_pos' _ _ hn] at hfin
    simp only [bind_iff, Option.pure_def, Option.some.injEq] at hfin
    obtain ⟨pi, hpi, proof, hpr, rfl⟩ := hfin
    refine ⟨rx, rs, cs, car, pis, ws, das, [], _, leafOf I, pi,
      ⟨⟨hr1, hr2⟩, hc16, hpt', hso, hrx, hrs, hcs, hcar, hpis, hws, hdas, rfl,
        fun h => absurd (List.length_eq_zero_iff.mp hn) h,
        fun _ => ⟨rfl, rfl⟩, hpi⟩, ?_, rfl, rfl, rfl, rfl⟩
    simpa only [allHints, hn, ↓reduceIte] using hpr
  · rw [ite_neg' _ _ hn] at hfin
    simp only [bind_iff, Option.pure_def, Option.some.injEq] at hfin
    obtain ⟨⟨bh, defer⟩, hb, pi, hpi, proof, hpr, rfl⟩ := hfin
    refine ⟨rx, rs, cs, car, pis, ws, das, bh, _, defer, pi,
      ⟨⟨hr1, hr2⟩, hc16, hpt', hso, hrx, hrs, hcs, hcar, hpis, hws, hdas, rfl,
        fun _ => ⟨fs, fr, hfs, hfr, hb⟩, fun h => absurd (by simp [h]) hn, hpi⟩, ?_, rfl, rfl, rfl, rfl⟩
    simpa only [allHints, hn, ↓reduceIte] using hpr

/-- **A successful `run`'s hint stream is `guestStreams`**, where the pieces `allHints_honest` needs hold for the values
`run` computed: `run_hints`' stream, read as `E`, is `formal/`'s witness streams on the statement and witness the
`Match` names. The signers', the children's and the batching's streams are those of `sigPs`, `vps` and `bps`. -/
theorem run_honest {F : Fns} {G : Guest} {I : In} {o : Out} (h : run F G I = some o) :
    ∃ rx rs csums carried pis ws das bh pick defer pi,
      RunTrace F I rx rs csums carried pis ws das bh pick defer pi ∧
      ∃ hints, hints = allHints F I rx rs ((ws.drop I.children.length).map (·.2)) carried das
          ((ws.take I.children.length).map (·.2)) bh pick ∧
        F.prove G hints pi I.rate = some o.proof ∧
        ∀ (sigPs : List (List (String × Entry))) (vps : List (List (String × Entry))) (bps : List (String × Entry))
          (bytecode : List K) (seed : Digest) (s : NodeStatement) (w : NodeWitness),
          Match F I rx rs sigPs carried das vps bps pick bytecode seed s w →
          ((ws.drop I.children.length).map (·.2)).map strmE = sigPs.map pushStrm →
          (∀ i, strmE (((ws.take I.children.length).map (·.2)).getD i []) = pushStrm (vps.getD i [])) →
          strmE bh = pushStrm bps →
          strmE hints = (LeanVM.Guest.guestStreams bytecode seed s w).map
            fun p => (X86.Pilot.NewCall0XModel.nm p.1, p.2) := by
  obtain ⟨rx, rs, csums, carried, pis, ws, das, bh, pick, defer, pi, ht, hp, -⟩ := run_hints h
  exact ⟨rx, rs, csums, carried, pis, ws, das, bh, pick, defer, pi, ht, _, rfl, hp,
    fun sigPs vps bps bytecode seed s w hm hs hv hb => allHints_honest hm hs hv hb⟩

end X86Bridge.Wit

end
