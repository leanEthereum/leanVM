/-
  LeanVM.Guest.Compiled.Obl.Walk

  The obligations of the functions on the walk's way (`opening_queries`' specializations and loop
  helpers, `opening_first`): their walks dispatch on path windows, bounded by the records' windows
  (`QWins`) they assume of their `queries` and `n_last`.
-/

module

public import LeanVM.Guest.Compiled.Obl.GuestU
public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.B1.Digest.Range

/-!
# The windowed Merkle walk

A walk (`walk_path`, inline in `opening_first` and in `opening_queries`' loop helpers) opens the
query a hinted slot names, `query = queries·slot`, `slot` range checked against `n_last`, loads the
record's window pointer `wins = query[g^qWins]` and dispatches on its path windows `wins[g^c]`,
`c < pwN pd`. A function of `XSpec.qw pd q n` assumes `QWins` on its arguments `q` (`queries`) and
`n` (`n_last`), so a pointer so loaded names path windows below `64` (`qwFacts`, facts at the
statement after the load, found in the core IR: no template):

* `recIn`: the statements before the load make the record the product of `queries` and a slot
  range checked against `n_last` (`rcIn`, B1's `rc_sound`: the slot `g^e`, `n_last` `g^(e + e')`);
* `qwFacts_holds`: such a pointer's path windows, if read, are `g^c`, `c < 64`.

Its calls of functions of the walk (`qwSiteOk`, its `ext` sites) hand on `queries` and `n_last` as
the callee's `q` and `n`. `qwOk` decides a function, `qw_obl` gives `OblFn`. A function with an
`ext` call in a branch (`opening_queries` at level 0, whose odd first query is `opening_first`'s)
is analysed in pieces, the statements before the branch, its two arms and the rest, each from the
function's precondition (`qwIOk`, `qwI_obl`).
-/

namespace LeanVM.Guest.Compiled.Obl

open LeanVM.Compiler LeanVM.Compiler.Obl LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Records -/

/-- The statements `pre` range check the value `s` against the value `nv`. -/
def rcIn (pre : List Stmt) (s nv : V) : Bool :=
  pre.any fun
    | .atom (.rangeCheck x _ _ _ k) => veq x s && veq k nv
    | _ => false

/-- The statements `pre` make the value `r` the product of `qv` and a slot range checked against
`nv`. -/
def recIn (pre : List Stmt) (qv nv r : V) : Bool :=
  pre.any fun
    | .atom (.mul d a b) => veq d r && ((veq a qv && rcIn pre b nv) || (veq b qv && rcIn pre a nv))
    | _ => false

section Records

variable {rd : Reader} {σ : Val} {pre : List Stmt}

theorem rcIn_spec (hm : B1.Digest.MemOk rd) (hA : ∀ a, Stmt.atom a ∈ pre → a.Holds rd σ) {s nv : V}
    (h : rcIn pre s nv = true) :
    ∃ e e', e < 2 ^ 32 ∧ e' < 2 ^ 32 ∧ σ s = gen ^ e ∧ σ nv = gen ^ (e + e') := by
  obtain ⟨st, hst, hk⟩ := List.any_eq_true.mp h
  split at hk
  · rename_i x y t1 t2 k
    simp only [Bool.and_eq_true] at hk
    obtain ⟨hx, hk⟩ := hk
    obtain rfl := eq_of_veq hx
    obtain rfl := eq_of_veq hk
    exact B1.Digest.rc_sound hm (hA _ hst)
  · exact absurd hk (by simp)

theorem recIn_spec (hm : B1.Digest.MemOk rd) (hA : ∀ a, Stmt.atom a ∈ pre → a.Holds rd σ) {qv nv r : V}
    (h : recIn pre qv nv r = true) :
    ∃ e e', e < 2 ^ 32 ∧ e' < 2 ^ 32 ∧ σ r = σ qv * gen ^ e ∧ σ nv = gen ^ (e + e') := by
  obtain ⟨st, hst, hk⟩ := List.any_eq_true.mp h
  split at hk
  · rename_i d a b
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hk
    obtain ⟨hd, hab⟩ := hk
    obtain rfl := eq_of_veq hd
    have hmul : σ d = σ a * σ b := hA _ hst
    rcases hab with ⟨ha, hr⟩ | ⟨hb, hr⟩
    · obtain rfl := eq_of_veq ha
      obtain ⟨e, e', he, he', hs, hn⟩ := rcIn_spec hm hA hr
      exact ⟨e, e', he, he', by rw [hmul, hs], hn⟩
    · obtain rfl := eq_of_veq hb
      obtain ⟨e, e', he, he', hs, hn⟩ := rcIn_spec hm hA hr
      exact ⟨e, e', he, he', by rw [hmul, hs, mul_comm], hn⟩
  · exact absurd hk (by simp)

end Records

/-! ## The windows' facts -/

/-- The facts that the path windows at `w` are below `64`, at statement `i`. -/
def winFacts (pd i : ℕ) (w : V) : List (ℕ × Hyp) :=
  (List.range (pwN pd)).map fun c => (i, .mem w c 64)

/-- The facts of statements `i, i + 1, …` (`body.drop i`): after each load of a record's window
pointer, the record `recIn` the statements before it, its path windows. -/
def qwFactsGo (body : List Stmt) (pd : ℕ) (qv nv : V) : ℕ → List Stmt → List (ℕ × Hyp)
  | _, [] => []
  | i, s :: ss =>
    (match s with
      | .atom (.load w r off) =>
        if Nat.beq off qWins && Stmt.noRetList (body.take (i + 1)) && recIn (body.take i) qv nv r
        then winFacts pd (i + 1) w else []
      | _ => []) ++ qwFactsGo body pd qv nv (i + 1) ss

/-- **The walk's facts** of a body, `queries` the value `qv` and `n_last` the value `nv`. -/
def qwFacts (body : List Stmt) (pd : ℕ) (qv nv : V) : List (ℕ × Hyp) := qwFactsGo body pd qv nv 0 body

theorem qwFactsGo_spec {body : List Stmt} {pd : ℕ} {qv nv : V} :
    ∀ (ss : List Stmt) (i : ℕ), body.drop i = ss → ∀ p ∈ qwFactsGo body pd qv nv i ss,
      ∃ k w r c, c < pwN pd ∧ p = (k + 1, .mem w c 64) ∧
        Stmt.atom (.load w r qWins) ∈ body.take (k + 1) ∧ Stmt.noRetList (body.take (k + 1)) = true ∧
        recIn (body.take k) qv nv r = true
  | [], _, _, _, hp => absurd hp List.not_mem_nil
  | s :: ss, i, hd, p, hp => by
    simp only [qwFactsGo, List.mem_append] at hp
    rcases hp with hp | hp
    · split at hp
      · rename_i w r off
        split at hp
        · rename_i hc
          simp only [Bool.and_eq_true, Nat.beq_eq] at hc
          obtain ⟨⟨rfl, hnr⟩, hrec⟩ := hc
          simp only [winFacts, List.mem_map, List.mem_range] at hp
          obtain ⟨c, hc, rfl⟩ := hp
          refine ⟨i, w, r, c, hc, rfl, ?_, hnr, hrec⟩
          rw [take_succ_of_drop hd]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        · exact absurd hp List.not_mem_nil
      · exact absurd hp List.not_mem_nil
    · exact qwFactsGo_spec ss (i + 1) (by rw [← List.drop_drop, hd]; rfl) p hp

/-- **The walk's facts hold**, the records below `n_last` at `queries` holding pointers to path
windows. -/
theorem qwFacts_holds {κ : ℕ} {L : MemoryImage κ} (h1 : 1 ≤ κ) (hκ : κ ≤ 32) {C : CallRel}
    {σ : Val} {body : List Stmt} {pd : ℕ} {qv nv : V} (hQ : QWins L.read pd (σ qv) (σ nv))
    {p : ℕ × Hyp} (hp : p ∈ qwFacts body pd qv nv)
    (hl : Stmt.HoldsList C L.read σ (body.take p.1) True (fun _ => True)) :
    p.2.Holds guestRel L.read σ := by
  obtain ⟨k, w, r, c, hc, rfl, hld, hnr, hrec⟩ := qwFactsGo_spec body 0 rfl p hp
  have hA : ∀ a, Stmt.atom a ∈ body.take k → a.Holds L.read σ := fun a ha =>
    atom_of_mem hnr hl (List.take_subset_take_left _ (Nat.le_succ k) ha)
  obtain ⟨e, e', he, he', hr, hn⟩ := recIn_spec ⟨κ, h1, hκ, L, rfl⟩ hA hrec
  have hw : LoadHolds L.read (σ r) qWins (σ w) := atom_of_mem hnr hl hld
  rw [hr, loadHolds_mul_gen_pow, Nat.add_comm] at hw
  have hW : WinsP L.read pd (σ w) := hQ (e + e') e hn (by omega) (by omega) _ hw
  intro v hv
  obtain ⟨x, hx, rfl⟩ := hW c hc v hv
  exact ⟨x, hx, rfl⟩

/-- The statement a body's suffix starts with. -/
theorem getD_of_drop {body ss : List Stmt} {i : ℕ} {s : Stmt} (h : body.drop i = s :: ss) :
    body.getD i (.ret []) = s := by
  rw [List.getD_eq_getElem?_getD, ← List.head?_drop, h]
  rfl

/-! ## The walk's calls -/

/-- A call of `f` on `args` hands on `queries` (`qv`) and `n_last` (`nv`) as the arguments of
`f`'s records' windows at path depth `pd`. -/
def calleeQw (pd : ℕ) (qv nv : V) (f : FnId) (args : List V) : Bool :=
  match xSpecOf f with
  | some (.qw pd' q n) => Nat.beq pd' pd && Nat.blt q args.length && Nat.blt n args.length &&
      veq (args.getD q default) qv && veq (args.getD n default) nv
  | _ => false

/-- **A site of the walk**: a call, conditional call or dispatch whose callees are all
`calleeQw`. -/
def qwSiteOk (pd : ℕ) (qv nv : V) : Stmt → Bool
  | .call f args _ => calleeQw pd qv nv f args
  | .callIf _ f args => calleeQw pd qv nv f args
  | .dispatch _ fs args _ => fs.all (calleeQw pd qv nv · args)
  | _ => false

theorem calleeQw_spec {rd : Reader} {σ : Val} {pd : ℕ} {qv nv : V} {f : FnId} {args : List V}
    (h : calleeQw pd qv nv f args = true) (hQ : QWins rd pd (σ qv) (σ nv)) :
    guestX rd f (args.map σ) := by
  intro s hs
  unfold calleeQw at h
  rw [hs] at h
  match s, h with
  | .qw pd' q n, h =>
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨rfl, hq⟩, hn⟩, hqv⟩, hnv⟩ := h
    simp only [XSpec.Holds]
    rw [getD_map_lt hq, getD_map_lt hn, eq_of_veq hqv, eq_of_veq hnv]
    exact hQ

theorem qwSiteOk_spec {rd : Reader} {σ : Val} {pd : ℕ} {qv nv : V} {s : Stmt}
    (h : qwSiteOk pd qv nv s = true) (hQ : QWins rd pd (σ qv) (σ nv)) :
    XSite guestX guestTab rd σ s := by
  match s, h with
  | .call f args rets, h => exact fun _ => calleeQw_spec h hQ
  | .callIf c f args, h => exact fun _ _ => calleeQw_spec h hQ
  | .dispatch x fs args rets, h =>
    intro j hj _ _
    exact calleeQw_spec (List.all_eq_true.mp h _ (List.getElem_mem hj)) hQ

/-! ## The functions -/

/-- A function's own records' windows: its `XSpec.qw pd q n`, `q` and `n` its parameters. -/
def ownQw (g : Fn) : Option (ℕ × V × V) :=
  match xSpecOf g.id with
  | some (.qw pd q n) =>
    if (guestTab.sig g.id).ext && Nat.blt q g.params.length && Nat.blt n g.params.length then
      some (pd, g.params.getD q default, g.params.getD n default)
    else none
  | _ => none

theorem ownQw_spec {g : Fn} {pd : ℕ} {qv nv : V} (h : ownQw g = some (pd, qv, nv)) {rd : Reader}
    {σ : Val} (hpre : guestU rd g.id (g.params.map σ)) : QWins rd pd (σ qv) (σ nv) := by
  unfold ownQw at h
  split at h
  · rename_i pd' q n hx
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      obtain ⟨⟨he, hq⟩, hn⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have := own_spec hpre he hx
      simp only [XSpec.Holds] at this
      rwa [getD_map_lt hq, getD_map_lt hn] at this
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- **A function of the walk's decided check**: its records' windows its own, each site `i` a
`qwSiteOk`, and the analysis accepts it with the walk's facts and the sites. -/
def qwOkF (g : Fn) (sites : List ℕ) : Bool :=
  match ownQw g with
  | some (pd, qv, nv) =>
    sites.all (fun i => qwSiteOk pd qv nv (g.body.getD i (.ret []))) &&
      chkFnX guestTab (qwFacts g.body pd qv nv) sites g
  | none => false

/-- `qwOkF` of function `j`. -/
noncomputable def qwOk (j : ℕ) (sites : List ℕ) : Bool := qwOkF (coreProgram.getD j default) sites

theorem one_le_of_min {κ : ℕ} (h : minLogMem ≤ κ) : 1 ≤ κ := by
  unfold minLogMem at h
  omega

/-- **A function of the walk's obligations**, from its decided check. -/
theorem qw_obl {j : ℕ} {sites : List ℕ} (hok : qwOk j sites = true) :
    OblFn (coreProgram.getD j default) := by
  unfold qwOk qwOkF at hok
  split at hok
  · rename_i pd qv nv hown
    simp only [Bool.and_eq_true, List.all_eq_true] at hok
    obtain ⟨hs, hc⟩ := hok
    apply oblFn_of_chkX hc
    · intro κ L h1 h2 C σ _ hpre p hp hl
      exact qwFacts_holds (one_le_of_min h1) (h2.trans maxLogMem_le) (ownQw_spec hown hpre) hp hl
    · intro κ L _ _ C σ _ hpre i hi s ss hd _
      have := hs i hi
      rw [getD_of_drop hd] at this
      exact qwSiteOk_spec this (ownQw_spec hown hpre)
  · exact absurd hok (by simp)

/-! ## A function in pieces -/

/-- The obligations of `A ++ B` are `A`'s, then `B`'s. -/
theorem oblList_append {C : CallRel} {U : FnId → List E → Prop} {rd : Reader} {σ : Val} :
    ∀ (A B : List Stmt) (N : Prop),
      OblList C U rd σ (A ++ B) N = OblList C U rd σ A (OblList C U rd σ B N)
  | [], _, _ => rfl
  | s :: A, B, N => by
      show Obl C U rd σ s (OblList C U rd σ (A ++ B) N) = Obl C U rd σ s (OblList C U rd σ A _)
      rw [oblList_append A B N]

/-- A piece of a function's body, analysed from its precondition with its sites. -/
def pieceOk (g : Fn) (pd : ℕ) (qv nv : V) (xs : List ℕ) (ss : List Stmt) : Bool :=
  xs.all (fun i => qwSiteOk pd qv nv (ss.getD i (.ret []))) &&
    chkTX guestTab ⟨g.params, (guestTab.sig g.id).post⟩ [] xs 0 (entry g.params (guestTab.sig g.id)) ss

/-- **A piece's obligations**, from its decided check, then any `N` that holds. -/
theorem piece_obl {κ : ℕ} {L : MemoryImage κ} (hκ : κ ≤ maxLogMem) {C : CallRel} {σ : Val}
    (hC : CallsOk L.read C) {g : Fn} (hpre : guestU L.read g.id (g.params.map σ)) {pd : ℕ}
    {qv nv : V} (hQ : QWins L.read pd (σ qv) (σ nv)) {xs : List ℕ} {ss : List Stmt}
    (h : pieceOk g pd qv nv xs ss = true) {N : Prop} (hN : N) :
    OblList C (guestU L.read) L.read σ ss N := by
  simp only [pieceOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hs, hc⟩ := h
  refine oblTX_of_chk guestTab_pows (hκ.trans maxLogMem_le) (fun f a r hc => (hC f a r hc).2.2) _ []
    xs ss (fun _ h => absurd h List.not_mem_nil) ?_ ss 0 _ N rfl trivial (entry_holds hpre.1) hc hN
  intro i hi s rest hd _
  have := hs i hi
  rw [getD_of_drop hd] at this
  exact qwSiteOk_spec this hQ

/-- **A function of the walk with sites in a branch, decided**: its body the statements `A`
before statement `k`, a branch `.ite c z nz` and the statements `B` after it, each piece accepted
with its sites (`xs = (sA, sZ, sN, sB)`). -/
def qwIOkF (g : Fn) (k : ℕ) (xs : List ℕ × List ℕ × List ℕ × List ℕ) : Bool :=
  match ownQw g, g.body.drop k with
  | some (pd, qv, nv), .ite _ z nz :: B =>
    pieceOk g pd qv nv xs.1 (g.body.take k) && pieceOk g pd qv nv xs.2.1 z &&
      pieceOk g pd qv nv xs.2.2.1 nz && pieceOk g pd qv nv xs.2.2.2 B
  | _, _ => false

/-- `qwIOkF` of function `j`. -/
noncomputable def qwIOk (j : ℕ) (k : ℕ) (xs : List ℕ × List ℕ × List ℕ × List ℕ) : Bool :=
  qwIOkF (coreProgram.getD j default) k xs

/-- **A function of the walk with sites in a branch: its obligations**, from its decided check. -/
theorem qwI_obl {j k : ℕ} {xs : List ℕ × List ℕ × List ℕ × List ℕ} (hok : qwIOk j k xs = true) :
    OblFn (coreProgram.getD j default) := by
  unfold qwIOk qwIOkF at hok
  split at hok
  · rename_i pd qv nv c z nz B hown hd
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hA, hZ⟩, hN⟩, hB⟩ := hok
    intro κ L _ h2 C σ hC hpre
    have hQ := ownQw_spec hown hpre
    rw [← List.take_append_drop k (coreProgram.getD j default).body, hd, oblList_append]
    have hBo := piece_obl h2 hC hpre hQ hB trivial
    exact piece_obl h2 hC hpre hQ hA (N := Obl _ _ _ _ (.ite c z nz) _)
      (fun _ => ⟨fun _ => piece_obl h2 hC hpre hQ hZ hBo, fun _ => piece_obl h2 hC hpre hQ hN hBo⟩)
  · exact absurd hok (by simp)

end
end LeanVM.Guest.Compiled.Obl
