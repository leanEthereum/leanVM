/-
  LeanVM.Guest.B1.Place.ArmPlain

  The arm's callees placed loading from the words their frames read.
-/

module

public import LeanVM.Guest.B1.Place.ArmKids
public import LeanVM.Guest.Memory.PlacedIn
import LeanVM.Guest.B1.Whir.HelperAll

/-!
# The arm's callees' regions

`CompleteAtDTBR.placedIn`, `OsCompleteAtPBT.placedAt`: a callee's tree also placed loading from its words
(`Tree.PlacedIn`), on a memory holding them; a level's `level_positions` placed at its frame `p`, its claimed runs its
data. `OsLvKOkOT.region`: a level's callees so; `OsLvKOkOT.monoS`: weakening its positions' predicate. `lp_val`: a
`level_positions` tree's first values are its arguments.

`Arm.OsLpAt`, `Arm.OsQIn`: what the arm's predicates keep of level `l`'s `level_positions` (placed from `p` on a memory
holding its window pointers there, its decoders' runs its data, its records' and window table's pointers its
arguments `2` and `3`) and of its calls after it (placed loading from the callees' words, the window pointers and the
decoders' runs at such a `p`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ}

/-- **A callee's tree also placed loading from its words**, on a memory holding them. -/
theorem CompleteAtDTBR.placedIn {f : FnId} {L : Layout} {args : List E} {Out : List E → Layout → Prop}
    {T : Reader → Tree → Prop} {B : ℕ} (h : CompleteAtDTBR fs cert κ f L args Out T B) :
    CompleteAtDTBR fs cert κ f L args Out
      (fun rd t ↦ T rd t ∧ MemL rd L ∧ t.PlacedIn coreProgram fs cert (RegionL L)) B := fun fp ↦
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm ↦
    let ⟨t, ht, hT⟩ := hr rd hl hm
    ⟨t, ht, hT, (Main.memL_append.mp hm).2, _, rd, args, rets, hl.free_eq, ht.2.1, ht.2.2.1, ht.2.2.2.1,
      ht.2.2.2.2.2.1⟩⟩

/-- **A positions' tree also placed at its frame `p`**, on a memory holding its words there, named, valid, its
claimed words its data. -/
theorem OsCompleteAtPBT.placedAt {f : FnId} {Lin : ℕ → Layout} {args rets : List E} {Lout : ℕ → Layout}
    {T : Reader → Tree → Prop} {B : ℕ} (h : OsCompleteAtPBT fs cert κ f Lin args rets Lout T B) :
    OsCompleteAtPBT fs cert κ f Lin args rets Lout (fun rd t ↦ T rd t ∧ ∃ p, MemL rd (Lin p) ∧ t.name = f ∧
      t.Valid coreProgram rd args rets ∧ t.Placed coreProgram fs cert (p, p + t.block fs coreProgram.loop) ∧
      ∀ i, RegionL (Lout p) i → t.Data coreProgram fs cert (p, p + t.block fs coreProgram.loop) i ∧
        i < p + t.total fs) B := fun fp ↦
  let ⟨n, Lown, hW, hD, hn, hr⟩ := h fp
  ⟨n, Lown, hW, hD, hn, fun rd hl hm ↦
    let ⟨t, ht, hT⟩ := hr rd hl hm
    ⟨t, ht, hT, fp, (Main.memL_append.mp hm).2, ht.1, ht.2.1, ht.2.2.2.1, fun i hi ↦
      ⟨ht.2.2.2.2.2.2 i hi, by
        obtain ⟨q, hq, -, h2⟩ := hi
        have := hW q (List.mem_append_left _ hq)
        rw [ht.2.2.2.2.1]
        omega⟩⟩⟩

/-- **A level's callees placed loading from their words**: its calls before its positions from the callees' words,
its positions at their frame `p` on a memory holding their words there, its calls after them from the words at such a
`p`. -/
theorem OsLvKOkOT.region {σ : Val} {Lk : Layout} {W S : ℕ → Layout} {Bd : Option (FnId → ℕ)}
    {TA TS TB : Reader → Tree → Prop} {k : OsLvK} (h : OsLvKOkOT fs cert κ σ Lk W S Bd TA TS TB k) :
    OsLvKOkOT fs cert κ σ Lk W S Bd (fun rd t ↦ TA rd t ∧ t.PlacedIn coreProgram fs cert (RegionL Lk))
      (fun rd t ↦ TS rd t ∧ ∃ p, MemL rd (Lk ++ W p) ∧ t.name = k.sq.f ∧
        t.Valid coreProgram rd (k.sq.args.map σ) (k.sq.rets.map σ) ∧
        t.Placed coreProgram fs cert (p, p + t.block fs coreProgram.loop) ∧
        ∀ i, RegionL (S p) i → t.Data coreProgram fs cert (p, p + t.block fs coreProgram.loop) i ∧ i < p + t.total fs)
      (fun rd t ↦ TB rd t ∧ ∃ p, MemL rd (Lk ++ W p ++ S p) ∧
        t.PlacedIn coreProgram fs cert (RegionL (Lk ++ W p ++ S p))) k where
  toOsLvKOkO := h.toOsLvKOkO
  AT Bk hBk c hc ht := (h.AT Bk hBk c hc ht).placedIn.mono le_rfl fun _ _ h' ↦ ⟨h'.1, h'.2.2⟩
  sqT Bk hBk := (h.sqT Bk hBk).placedAt
  BT Bk hBk p c hc ht := (h.BT Bk hBk p c hc ht).placedIn.mono le_rfl fun _ _ h' ↦ ⟨h'.1, p, h'.2⟩

/-- **`OsLvKOkOT` at a weaker positions' predicate.** -/
theorem OsLvKOkOT.monoS {σ : Val} {Lk : Layout} {W S : ℕ → Layout} {Bd : Option (FnId → ℕ)}
    {TA TS TS' TB : Reader → Tree → Prop} {k : OsLvK} (h : OsLvKOkOT fs cert κ σ Lk W S Bd TA TS TB k)
    (hS : ∀ rd t, TS rd t → TS' rd t) : OsLvKOkOT fs cert κ σ Lk W S Bd TA TS' TB k :=
  { h with sqT := fun Bk hBk ↦ (h.sqT Bk hBk).mono le_rfl hS }

/-- **A valid tree of a `level_positions` specialization**: its first five values are its arguments. -/
theorem lp_val {e : FnId × FnId × ℕ × ℕ} (he : e ∈ Whir.lpTable) {rd : Reader} {t : Tree} {args rets : List E}
    (hv : t.Valid coreProgram rd args rets) (hn : t.name = e.1) {i : ℕ} (hi : i < 5) :
    t.val (.n i) = args.getD i 0 := by
  obtain ⟨⟨fn0, hf0, hp0, -⟩, -⟩ := Whir.lpTable_ok e he
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids =>
    simp only [Tree.name] at hn
    subst hn
    obtain ⟨fn, hf, hpar, -⟩ := hv
    rw [hf0, Option.some.injEq] at hf
    subst hf
    rw [hp0] at hpar
    subst hpar
    interval_cases i <;> rfl

end

namespace Arm

open LeanVM.Guest.B1.Whir
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E} {pt pt1 : List E}

/-- **Level `l`'s `level_positions`, placed from `p`**, on a memory holding the callees' words `osLkA c b0 H.own Lin`
and its window pointers there: its decoders' runs its data, below `p` past its words, its records' and window table's
pointers its arguments `2` and `3`. -/
def OsLpAt (fs : FnId → ℕ) (cert : FnId → V → ℕ) (H : OsHonestA c args cur tabs xs tgt inn res pt pt1)
    (Lin : Layout) (b0 l : ℕ) (rd : Reader) (t : Tree) : Prop :=
  t.name = osPositionsName (osLvA c l) ∧ ∃ p, MemL rd (osLkA c b0 H.own Lin ++ winW fs cert c b0 l p) ∧
    t.Placed coreProgram fs cert (p, p + t.block fs coreProgram.loop) ∧
    (∀ i, RegionL (runsS fs cert c H.D l p) i →
      t.Data coreProgram fs cert (p, p + t.block fs coreProgram.loop) i ∧ i < p + t.total fs) ∧
    t.val (.n 2) = osPtrA c b0 osIxQposA * gen ^ (osLvA c l).posOff ∧ t.val (.n 3) = tabs

/-- **Level `l`'s calls after its positions placed loading from their words**, the positions at `p`: the callees'
words, the window pointers and the decoders' runs, on a memory holding them. -/
def OsQIn (fs : FnId → ℕ) (cert : FnId → V → ℕ) (H : OsHonestA c args cur tabs xs tgt inn res pt pt1)
    (Lin : Layout) (b0 l : ℕ) (rd : Reader) (t : Tree) : Prop :=
  ∃ p, MemL rd (osLkA c b0 H.own Lin ++ winW fs cert c b0 l p ++ runsS fs cert c H.D l p) ∧
    t.PlacedIn coreProgram fs cert (RegionL (osLkA c b0 H.own Lin ++ winW fs cert c b0 l p ++ runsS fs cert c H.D l p))

end
end Arm
end LeanVM.Guest.B1
