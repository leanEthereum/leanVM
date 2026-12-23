module

public import ProverAsm.Layout.TableFill.Win
public import Elf.X64.Sym.Cfg.Rt

/-!
# The windows' checks, by a checker

A fill's windows' checks (`WinSite`): after window `j`'s test (`1 ≤ j < n`), the cut `cw j ne` (`ne` for a nonempty
window); after the last, `cJ`. Each cut's walk ends at the next window's cuts, at the checks' end, or at a stop call
(the `assert_eq!`'s, `stops`). `WinSite.leafOk` checks a leaf: a stop call with RSP 8 into the frame, or an edge to the
next cut with the ghosts `σW` (window `j`'s tag and address, the next window's length), its frame covered, the leaf's
conditions saying what the next cut's test is. `WinSite.chain`: from `cw 1 ne` the run reaches a stop or `cJ` with every
window tested, when each walk's leaves pass `leafOk` (`WinSite.Walks`).
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout

@[expose] public section

/-- **A fill's windows' checks**: its frame (`O`), its windows' count, their ghosts, the cut after window `j`'s test
(`cw j ne`), the checks' end (`cJ`), the ghosts an empty window `j` leaves (`σE j`, its address's), the stop calls. -/
structure WinSite where
  O : Offs
  n : Nat
  G : Gh
  cw : Nat → Bool → Cut2
  cJ : Cut2
  σE : Nat → List (Nat × Sym)
  stops : List Nat

namespace WinSite

variable (W : WinSite)

/-- The edge's ghosts from window `j`'s cut: the next window's length (`nx` some), window `j`'s tag and address. -/
def σW (j : Nat) (ne : Bool) (nx : Option Bool) : List (Nat × Sym) :=
  (if nx.isSome then [(W.G.l + (j + 1), .load 2 (16 * (j + 1) + 8) 8)] else []) ++
    [(W.G.t + j, .lit (if ne then 1 else 0))] ++ (if ne then [(W.G.a + j, .load 2 (16 * j) 8)] else W.σE j)

/-- The cut at directive `i` after window `j`'s: the next window's (with its test) or the checks' end. -/
def target (j i : Nat) : Option (Cut2 × Option Bool) :=
  if j + 1 = W.n then (if i == W.cJ.i then some (W.cJ, none) else none)
  else if i == (W.cw (j + 1) true).i then some (W.cw (j + 1) true, some true)
  else if i == (W.cw (j + 1) false).i then some (W.cw (j + 1) false, some false) else none

/-- The leaf's conditions say `b` is `v`. -/
def condOk (cs : List (SBool × Bool)) (b : SBool) (v : Bool) : Bool :=
  cs.contains (b, v) || cs.contains (.not b, !v)

/-- **A leaf of window `j`'s walk**: a stop call, RSP 8 into the frame; or an edge to the next cut. -/
def leafOk (j : Nat) (ne : Bool) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i => if W.stops.contains i then lf.S.reg .rsp == some (.ptr 0 8) else
    match W.target j i with
    | some (B, nx) =>
      let σ := W.σW j ne nx
      edgeOk2 σ (W.cw j ne) B 11 lf.S [(0, 0, W.O.fsz)] &&
        ((W.cw j ne).dirty ++ [(0, 0, W.O.fsz)]).all (covered σ [] (W.cw j ne) B) &&
        (!ne || condOk lf.conds (cmpH W.G j) true) &&
        (match nx with
          | some ne' => condOk lf.conds (cmpZ (j + 1)) !ne'
          | none => true)
    | none => false
  | _ => false

/-- A cut of the windows' checks: the head's regions and aliases, the frame dirty, no bounds. -/
def shapeOk (B : Cut2) : Bool :=
  B.rs == rsH W.O && B.aliases == aliasH W.O && B.dirty == [(0, 0, W.O.fsz)] && B.bounds == []

/-- **The site's static checks**: the cuts' shapes, the empty windows' ghosts. -/
def Ok : Bool :=
  decide (0 < W.O.fsz) && (List.range' 1 (W.n - 1)).all (fun j => W.shapeOk (W.cw j true) && W.shapeOk (W.cw j false)) &&
    W.shapeOk W.cJ && (List.range W.n).all fun j => (W.σE j).all (·.1 == W.G.a + j)

/-- **The site's walks**: from each window's cut, a walk whose leaves pass `leafOk`. -/
def Walks (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) : Prop :=
  ∀ j, 1 ≤ j → j < W.n → ∀ ne, (match run code jt cuts (W.cw j ne).i (W.cw j ne).S with
    | some lv => lv.all (W.leafOk j ne)
    | none => false) = true

end WinSite

theorem allOf_mem {α : Type} {P : α → Prop} : ∀ {l : List α} {a : α}, AllOf P l → a ∈ l → P a
  | _ :: _, _, h, .head _ => h.1
  | _ :: _, _, h, .tail _ hm => allOf_mem h.2 hm

theorem condOk_eval [Kraken.Labels] {env : Env} {cs : List (SBool × Bool)} (hc : CondsOk env cs) {b : SBool} {v : Bool}
    (h : WinSite.condOk cs b v = true) : b.eval env = v := by
  simp only [WinSite.condOk, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact allOf_mem (P := fun p : SBool × Bool => p.1.eval env = p.2) hc h
  · have := allOf_mem (P := fun p : SBool × Bool => p.1.eval env = p.2) hc h
    simp only [SBool.eval] at this
    cases v <;> simpa using this

/-- Facts that only the windows' ghosts change. -/
def XStable (G : Gh) (n : Nat) (X : (Nat → BitVec 64) → Prop) : Prop :=
  ∀ g g', (∀ i, (∀ j ≤ n, i ≠ G.t + j ∧ i ≠ G.a + j ∧ i ≠ G.l + j) → g' i = g i) → X g → X g'

section
variable [Host] {k : Nat} {c : Call} (he : Entry c) {W : WinSite} (hS : W.O.fsz ≤ c.S)
include he hS

omit he hS in
/-- **A leaf at a stop call** of a fill's cut whose first region is the frame: the run is at a stop. -/
theorem fill_stop {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 W.O.fsz (Out W.O c) (fun _ _ => False) A P g st)
    (hA0 : A.rs[0]? = some (17, W.O.fsz + 8)) (hf0 : 0 < W.O.fsz) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {d : Nat}
    (hs : ∀ st : MachineState, st.pc = Host.addrOf (k + d) → 8 ≤ (rspOf st.data).toNat →
      Mapped st.data.dmem (rspOf st.data - 8#64) 8 → Eventually (step1 Host.exe) AtStop st)
    (hpc : st'.pc = Host.addrOf (k + d)) : Eventually (step1 Host.exe) AtStop st' := by
  have h0 : (A.envAt k g st.data).regions[0]? = some (g 17, W.O.fsz + 8) := by
    change (A.regions g)[0]? = _
    rw [Cut.regions_get, hA0]
    rfl
  exact hA.stop_leaf h0 (by omega) hm hrsp hs hpc

/-- **A step of the windows' checks**: from window `j`'s cut, the run reaches a stop, the next window's cut or, after
the last, the checks' end, every window up to the next tested. -/
theorem WinSite.step (hW : W.Ok = true) (hn : W.n = c.n) (hG : W.G.Ok c.n) {code : List Directive}
    {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k) (hws : W.Walks code jt cuts)
    (hs : ∀ d ∈ W.stops, ∀ st : MachineState, st.pc = Host.addrOf (k + d) → 8 ≤ (rspOf st.data).toNat →
      Mapped st.data.dmem (rspOf st.data - 8#64) 8 → Eventually (step1 Host.exe) AtStop st)
    {X : (Nat → BitVec 64) → Prop} (hX : XStable W.G c.n X) {j : Nat} {ne : Bool} (hj1 : 1 ≤ j) (hjn : j < W.n)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 W.O.fsz (Out W.O c) (fun _ _ => False) (W.cw j ne) (fun g _ => WinsP W.G c j (some ne) g ∧ X g)
      g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      (∃ ne' g', j + 1 < W.n ∧ At2 k c.m0 W.O.fsz (Out W.O c) (fun _ _ => False) (W.cw (j + 1) ne')
        (fun g _ => WinsP W.G c (j + 1) (some ne') g ∧ X g) g' st') ∨
      (j + 1 = W.n ∧ ∃ g', At2 k c.m0 W.O.fsz (Out W.O c) (fun _ _ => False) W.cJ
        (fun g _ => WinsP W.G c W.n none g ∧ X g) g' st')) st := by
  have hok := hws j hj1 hjn ne
  simp only [WinSite.Ok, Bool.and_eq_true, List.all_eq_true, List.mem_range', List.mem_range] at hW
  obtain ⟨⟨⟨hf0, hcw⟩, hcJ⟩, hσE⟩ := hW
  rw [decide_eq_true_eq] at hf0
  have shape : ∀ {B : Cut2}, W.shapeOk B = true →
      B.rs = rsH W.O ∧ B.aliases = aliasH W.O ∧ B.dirty = [(0, 0, W.O.fsz)] ∧ B.bounds = [] := fun h => by
    simp only [WinSite.shapeOk, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hAs : W.shapeOk (W.cw j ne) = true := by
    have := hcw j ⟨j - 1, by omega, by omega⟩
    cases ne
    · exact this.2
    · exact this.1
  obtain ⟨hAr, hAa, hAd, -⟩ := shape hAs
  split at hok
  · rename_i lv hr
    refine hA.walk hp hr (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st' hh => ?_)
    · have h := List.all_eq_true.mp hok lf hlf
      unfold WinSite.leafOk at h
      rcases lf with ⟨cs, S, stop⟩
      cases stop <;> simp_all [Stop.RetOk]
    · obtain ⟨hm, hcs, hpc⟩ := hh
      have h := List.all_eq_true.mp hok lf hlf
      rcases lf with ⟨cs, S, stop⟩
      unfold WinSite.leafOk at h
      cases stop with
      | «at» i =>
        dsimp only at h hpc
        split at h
        · rename_i hst
          exact (fill_stop hA (by rw [hAr]; rfl) hf0 hm (by simpa using h) (hs i (by simpa using hst)) hpc).mono
            fun _ h => .inl h
        · split at h
          · rename_i B nx htg
            simp only [Bool.and_eq_true] at h
            obtain ⟨⟨⟨hed, hcov⟩, hcH⟩, hcZ⟩ := h
            -- the target and its test
            have hB : B.i = i ∧ W.shapeOk B = true ∧ ((j + 1 < W.n ∧ ∃ ne', nx = some ne' ∧ B = W.cw (j + 1) ne') ∨
                (j + 1 = W.n ∧ nx = none ∧ B = W.cJ)) := by
              unfold WinSite.target at htg
              split at htg
              · split at htg
                · rename_i h1 h2
                  cases htg
                  exact ⟨(beq_iff_eq.mp h2).symm, hcJ, .inr ⟨h1, rfl, rfl⟩⟩
                · cases htg
              · rename_i h1
                have hlt : j + 1 < W.n := by omega
                split at htg
                · rename_i h2; cases htg
                  exact ⟨(beq_iff_eq.mp h2).symm, (hcw (j + 1) ⟨j, by omega, by omega⟩).1,
                    .inl ⟨hlt, true, rfl, rfl⟩⟩
                · split at htg
                  · rename_i h3; cases htg
                    exact ⟨(beq_iff_eq.mp h3).symm, (hcw (j + 1) ⟨j, by omega, by omega⟩).2,
                      .inl ⟨hlt, false, rfl, rfl⟩⟩
                  · cases htg
            obtain ⟨hBi, hBs, hBt⟩ := hB
            obtain ⟨hBr, hBa, -, hBb⟩ := shape hBs
            have hσ : ∀ q ∈ W.σW j ne nx, q.1 = W.G.t + j ∨ q.1 = W.G.a + j ∨ q.1 = W.G.l + (j + 1) := by
              intro q hq
              simp only [WinSite.σW, List.mem_append, List.mem_singleton] at hq
              rcases hq with (hq | rfl) | hq
              · split at hq
                · rw [List.mem_singleton] at hq; subst hq; exact .inr (.inr rfl)
                · cases hq
              · exact .inl rfl
              · split at hq
                · rw [List.mem_singleton] at hq; subst hq; exact .inr (.inl rfl)
                · exact .inr (.inl (beq_iff_eq.mp (hσE j hjn q hq)))
            have hlook : ∀ (l : List (Nat × Sym)) (x : Nat × Sym) (r : List (Nat × Sym)), (∀ q ∈ l, q.1 ≠ x.1) →
                (l ++ x :: r).lookup x.1 = some x.2 := fun l x r hl => by
              induction l with
              | nil => simp [List.lookup]
              | cons q l ih =>
                have h1 := hl q List.mem_cons_self
                simp only [List.cons_append, List.lookup, show (x.1 == q.1) = false from by simpa using h1.symm]
                exact ih fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')
            have hd := hG.2.2.2.2
            have ht : (W.σW j ne nx).lookup (W.G.t + j) = some (.lit (if ne then 1 else 0)) := by
              have := hlook (if nx.isSome then [(W.G.l + (j + 1), .load 2 (16 * (j + 1) + 8) 8)] else [])
                (W.G.t + j, .lit (if ne then 1 else 0)) (if ne then [(W.G.a + j, .load 2 (16 * j) 8)] else W.σE j)
                (fun q hq => by
                  split at hq
                  · rw [List.mem_singleton] at hq; subst hq
                    have := (hd j (by omega) (j + 1) (by omega)).2.1; exact fun e => this e.symm
                  · cases hq)
              simpa [WinSite.σW] using this
            have ha : ne = true → (W.σW j ne nx).lookup (W.G.a + j) = some (.load 2 (16 * j) 8) := by
              intro hne; subst hne
              have := hlook ((if nx.isSome then [(W.G.l + (j + 1), .load 2 (16 * (j + 1) + 8) 8)] else []) ++
                [(W.G.t + j, .lit 1)]) (W.G.a + j, .load 2 (16 * j) 8) []
                (fun q hq => by
                  simp only [List.mem_append, List.mem_singleton] at hq
                  rcases hq with hq | rfl
                  · split at hq
                    · rw [List.mem_singleton] at hq; subst hq
                      exact fun e => (hd j (by omega) (j + 1) (by omega)).2.2.1 e.symm
                    · cases hq
                  · exact fun e => (hd j (by omega) j (by omega)).1 e)
              simpa [WinSite.σW] using this
            have hl : ∀ ne', nx = some ne' →
                (W.σW j ne nx).lookup (W.G.l + (j + 1)) = some (.load 2 (16 * (j + 1) + 8) 8) := by
              intro ne' hn; subst hn
              simp [WinSite.σW]
            have hcz : ∀ ne', nx = some ne' → (cmpZ (j + 1)).eval (W.cw j ne |>.envAt k g st.data) = !ne' := by
              intro ne' hn; subst hn
              exact condOk_eval hcs hcZ
            have hc : ne = true → (cmpH W.G j).eval (W.cw j ne |>.envAt k g st.data) = true := by
              intro hne; subst hne
              exact condOk_eval hcs (by simpa using hcH)
            have hX' : ∀ g' : Nat → BitVec 64, (∀ i, (∀ q ∈ W.σW j ne nx, q.1 ≠ i) → g' i = g i) → X g' :=
              fun g' h' => hX g g' (fun i hi => h' i fun q hq e => by
                obtain ⟨a1, a2, a3⟩ := hi j (by omega)
                have b3 := (hi (j + 1) (by omega)).2.2
                rcases hσ q hq with h | h | h <;> omega) hA.p.2
            have hpc' : st'.pc = Host.addrOf (k + B.i) := by rw [hBi]; exact hpc
            rcases hBt with ⟨hlt, ne', rfl, rfl⟩ | ⟨heq, rfl, rfl⟩
            · exact .done _ (.inr (.inl ⟨ne', _, hlt, win_edge he hS hG (by omega)
                (fun _ _ => by rw [← hn]; exact hlt) hA hAr hAa hAd hBr hBa hBb hm hpc' hσ hed hcov ht ha hl hc
                hcz hX'⟩))
            · refine .done _ (.inr (.inr ⟨heq, gOf (W.σW j ne none) ((W.cw j ne).envAt k g st.data), ?_⟩))
              rw [← heq]
              exact (win_edge he hS hG (by omega)
                (fun _ h => by cases h) hA hAr hAa hAd hBr hBa hBb hm hpc' hσ hed hcov ht ha hl hc hcz hX')
          · cases h
      | _ => cases h
  · cases hok

/-- **The windows' checks**: from window `j`'s cut, the run reaches a stop or the checks' end, every window tested. -/
theorem WinSite.chain (hW : W.Ok = true) (hn : W.n = c.n) (hG : W.G.Ok c.n) {code : List Directive}
    {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k) (hws : W.Walks code jt cuts)
    (hs : ∀ d ∈ W.stops, ∀ st : MachineState, st.pc = Host.addrOf (k + d) → 8 ≤ (rspOf st.data).toNat →
      Mapped st.data.dmem (rspOf st.data - 8#64) 8 → Eventually (step1 Host.exe) AtStop st)
    {X : (Nat → BitVec 64) → Prop} (hX : XStable W.G c.n X) :
    ∀ d j ne g st, W.n = j + d → 1 ≤ j → j < W.n →
      At2 k c.m0 W.O.fsz (Out W.O c) (fun _ _ => False) (W.cw j ne) (fun g _ => WinsP W.G c j (some ne) g ∧ X g)
        g st →
      Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k c.m0 W.O.fsz (Out W.O c) (fun _ _ => False)
        W.cJ (fun g _ => WinsP W.G c W.n none g ∧ X g) g' st') st
  | d, j, ne, g, st, hd, hj1, hjn, hA => by
    refine Eventually.bind (W.step he hS hW hn hG hp hws hs hX hj1 hjn hA) fun st' h => ?_
    rcases h with h | ⟨ne', g', hlt, h⟩ | ⟨-, g', h⟩
    · exact .done _ (.inl h)
    · exact WinSite.chain hW hn hG hp hws hs hX (d - 1) (j + 1) ne' g' st' (by omega) (by omega) hlt h
    · exact .done _ (.inr ⟨g', h⟩)
  termination_by d => d

end

end

end ProverAsm.Layout.TableFill
