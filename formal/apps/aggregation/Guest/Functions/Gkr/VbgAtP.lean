/-
  Guest.Functions.Gkr.VbgAtP

  `verify_bus_gkr` complete, placed, within `vbgMax` words, the sponge as a pointer to a state's run.
-/

module

public import Guest.Functions.Gkr.InterfaceP
public import Guest.Functions.Gkr.VbgBound
public import Guest.Functions.Gkr.VbgWords
public import Guest.Functions.FiatShamir.Templates
public import Guest.CompletenessBounds.BoundedWalk
public import Guest.CompletenessBounds.Kids
public import Guest.Functions.Common.Sponge
public import Guest.Functions.Gkr.GlsLsAtD
public import Guest.Functions.Gkr.VbgKids
public import Guest.Functions.Gkr.VbgPlaced
public import Guest.Functions.Common.DemandsO
public import Guest.GuestConst
import Guest.Data.Consts
import Guest.Memory.GuestWf
import Guest.Memory.LowDef
import Guest.Functions.Tables.Basic
import Guest.Value.Bits
import Mathlib.Data.List.GetD

/-!
# `verify_bus_gkr`, placed, on the pointer sponge

The caller holds the run of the input state at `g^p0` (`cellsList`), the stream's words at `g^ec`
and the run's point at `g^ez`. `verify_bus_gkr` returns the pointer to the last layer's state run,
the cursor past the words and its buffer of the leaves' values, both runs its own (`VbgOutP`).

Its callees: `gkr_layers__L{o}` (`vbgGlsKid`), whose first layer reads the root-most layer's state
run in `verify_bus_gkr`'s frame (`vbgRoot`) and whose layers' demands are the round records and the
slots of `verify_bus_gkr`'s buffers, and the point's copy (`vbgLoopKid`). Its buffers' words are
chosen after them (`vbgOwn`: the slots' pointers the layers' returned runs, `vbgTl`; the round
records their demands, `vbgRw`); it returns the leaves' buffer (`vbgLb`).

* `vbgHonest`: the node's honest shape, for the budget;
* `vbg_res`: what it returns (`VbgOutP`);
* `vbg_linsOk`: its callees' words, each in memory within its words, frame runs or buffers;
* `vbg_obl`: the body's other obligations (`completeAt_walkDemO`'s `hσ`): the callees' words, the
  valuation `vbgW_complete` gives and its path's buffers, runs, calls and loads;
* `verify_bus_gkr_completeAtP`: complete within `vbgMax`.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions (CompleteAtDTB retEvs)
open LeanVM.Guest.Functions.VerifySub (cellsList_length)
open LeanVM.Guest.Budget (NodeHonest)
open Common.Parameters
open Common

@[expose] public section

/-- **`verify_bus_gkr`'s honest shape** at `depth`. -/
def vbgHonest (d : ℕ) : Tree → Prop :=
  NodeHonest coreProgram fn_idx% «verify_bus_gkr» (fun _ => True)
    (fun σ ↦ calls (retEvs (fn% «verify_bus_gkr») σ)) (fun _ ↦ vbgSizes d) [fun _ => True, fun _ => True]

/-- **What `verify_bus_gkr` returns**: the pointer to the run of a state with the capacity of `S`
(the last layer's), the cursor `cur` and the pointer to the leaves' values `vals`, both runs in
`Lout`. -/
def VbgOutP (S : KeccakState) (cur : E) (vals rets : List E) (Lout : Main.Layout) : Prop :=
  ∃ q b S', capOf S' = capOf S ∧ rets = [ofK (addressOfIndex q), cur, ofK (addressOfIndex b)] ∧
    (q, cellsList S') ∈ Lout ∧ (b, vals) ∈ Lout

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- The root-most layer's state run's first cell: the radix-four root at an even depth, the binary
root at an odd one. -/
def vbgRootV (d : ℕ) : V := if d % 2 = 0 then vbgAddrZ.2 else vbgAddrN.2

/-- The root-most layer's state run at `fp`: the walk's state before slot `1 - sh`. -/
noncomputable def vbgRoot (cert : FnId → V → ℕ) (d : ℕ) (S : KeccakState) (xs : List E) (fp : ℕ) :
    ℕ × List E :=
  (fp + cert fn_idx% «verify_bus_gkr» (vbgRootV d), cellsList (gkSl S xs (d % 2) (1 - d % 2)).1.state)

/-- `verify_bus_gkr`'s buffers' base at `fp`. -/
def vbgBase (fs : FnId → ℕ) (fp : ℕ) : ℕ := fp + fs fn_idx% «verify_bus_gkr»

/-- `gkr_layers__L{o}` as a callee: the layers `0 .. J - 1` from the root-most state run, their
records and slots in `verify_bus_gkr`'s buffers, the words `xs` at `ec`. -/
noncomputable def vbgGlsKid (fs : FnId → ℕ) (cert : FnId → V → ℕ) (d : ℕ) (S : KeccakState) (xs : List E)
    (ec : ℕ) (tabs stream : E) (fp : ℕ) : KidO where
  f := glcLsN (d % 2)
  taken := true
  args := fun _ => [ofK (addressOfIndex (vbgBase fs fp)), ofK (addressOfIndex (vbgER d (vbgBase fs fp))),
    ofK (addressOfIndex (vbgEP d (vbgBase fs fp))), gen ^ ((d - 1) / 8), gen ^ ((d - 1) / 2 % 4),
    gen ^ (2 - d % 2), gen ^ d, tabs, stream]
  Lin := fun _ _ _ => gkLinR S xs (d % 2) (vbgBase fs fp) (vbgEP d (vbgBase fs fp)) ec (vbgRoot cert d S xs fp).1 0
    ((d - 1) / 2)
  Out := fun _ rets Lout Ldem => rets = [0] ∧
    GOut S xs (d % 2) 0 ((d - 1) / 2) (vbgBase fs fp) (vbgER d (vbgBase fs fp)) ec Lout Ldem

/-- The last point row's position. -/
def vbgRowE (d b : ℕ) : ℕ := vbgEP d b + guest_const% MU_CAP * ((d - 1) / 2 + 1)

/-- The point's copy as a callee: the point at the last row and at `ez`. -/
noncomputable def vbgLoopKid (fs : FnId → ℕ) (d : ℕ) (pt : List E) (ez : ℕ) (fp : ℕ) : KidO where
  f := vbgLoopName
  taken := true
  args := fun _ => [1, gen ^ d, ofK (addressOfIndex ez), ofK (addressOfIndex (vbgRowE d (vbgBase fs fp)))]
  Lin := fun _ _ _ => [(vbgRowE d (vbgBase fs fp), pt), (ez, pt)]
  Out := fun _ rets Lout Ldem => Returns [] rets Lout ∧ Ldem = []

/-- Every other element. -/
def evens {α : Type} : List α → List α
  | a :: _ :: l => a :: evens l
  | l => l

/-- The slots' pointers: the root-most slot's the root-most state run, slot `2j + 2 - sh` (`j ≥ 1`)
the run layer `j - 1` returned (in `Lg`). -/
noncomputable def vbgTl (d t0 : ℕ) (Lg : Main.Layout) (ℓ : ℕ) : E :=
  if ℓ ≤ 2 - d % 2 then ofK (addressOfIndex t0)
  else ofK (addressOfIndex (Lg.getD ((ℓ - (2 - d % 2)) / 2 - 1) (0, [])).1)

/-- The round records' words: one unused, then the layers' records in their demand `Dg` (its
records and slots alternate). -/
def vbgRw (d : ℕ) (Dg : Main.Layout) : List E :=
  (List.replicate (guest_const% ROUND_SLOTS) 0 ++ (evens Dg).flatMap Prod.snd).take
    (guest_const% ROUND_SLOTS * gkRecCount d)

/-- **`verify_bus_gkr`'s buffers' words**, after its callees' results `outs` and demands `dems`. -/
noncomputable def vbgOwn (cert : FnId → V → ℕ) (d : ℕ) (S : KeccakState) (xs : List E) (ec fp : ℕ)
    (outs : List (List E × Main.Layout)) (dems : List Main.Layout) : List (List E) :=
  vbgOwnW d S xs (ofK (addressOfIndex ec)) (vbgTl d (vbgRoot cert d S xs fp).1 (outs.getD 0 ([], [])).2)
    (vbgRw d (dems.getD 0 []))

/-- The buffers it keeps: all but the leaves'. -/
noncomputable def vbgLk (fs : FnId → ℕ) (cert : FnId → V → ℕ) (d : ℕ) (S : KeccakState) (xs : List E) (ec fp : ℕ)
    (outs : List (List E × Main.Layout)) (dems : List Main.Layout) : Main.Layout :=
  (bufL (vbgBase fs fp) (vbgSizes d) (vbgOwn cert d S xs ec fp outs dems)).take 7

/-- The buffer it returns: the leaves'. -/
noncomputable def vbgLb (fs : FnId → ℕ) (cert : FnId → V → ℕ) (d : ℕ) (S : KeccakState) (xs : List E) (ec fp : ℕ)
    (outs : List (List E × Main.Layout)) (dems : List Main.Layout) : Main.Layout :=
  (bufL (vbgBase fs fp) (vbgSizes d) (vbgOwn cert d S xs ec fp outs dems)).drop 7

/-- `verify_bus_gkr`'s frame runs: the root-most state run, returned when no radix-four layer
follows (`J = 0`). -/
noncomputable def vbgLret (cert : FnId → V → ℕ) (d : ℕ) (S : KeccakState) (xs : List E) (fp : ℕ) : Main.Layout :=
  if (d - 1) / 2 = 0 then [vbgRoot cert d S xs fp] else []

noncomputable def vbgLfr (cert : FnId → V → ℕ) (d : ℕ) (S : KeccakState) (xs : List E) (fp : ℕ) : Main.Layout :=
  if (d - 1) / 2 = 0 then [] else [vbgRoot cert d S xs fp]

/-- What it returns: the last slot's pointer, the cursor past `xs`, the leaves' buffer. -/
noncomputable def vbgRetsP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (d : ℕ) (S : KeccakState) (xs : List E) (ec fp : ℕ)
    (outs : List (List E × Main.Layout)) : List E :=
  [vbgTl d (vbgRoot cert d S xs fp).1 (outs.getD 0 ([], [])).2 d, ofK (addressOfIndex ec) * gen ^ xs.length,
    ofK (addressOfIndex (vbgEV d (vbgBase fs fp)))]

/-- A frame run of 13 cells from the cell `v`. -/
def vbgRunAt (v : V) : Atom → Bool
  | .frameAddr _ (r :: rs) => decide (r = v ∧ rs.length = 12)
  | _ => false

theorem vbg_rootRun : ∀ d < 2, (Lift.blockAtoms (fn% «verify_bus_gkr»).body).any (vbgRunAt (vbgRootV d)) = true := by
  decide +kernel

/-- The root-most state run fits `verify_bus_gkr`'s frame. -/
theorem vbg_rootFit (hfit : Lift.RunsFit fs cert) (d : ℕ) :
    cert fn_idx% «verify_bus_gkr» (vbgRootV d) + 13 ≤ fs fn_idx% «verify_bus_gkr» := by
  have e : vbgRootV d = vbgRootV (d % 2) := by simp [vbgRootV]
  obtain ⟨a, ha, h⟩ := List.any_eq_true.mp (vbg_rootRun (d % 2) (Nat.mod_lt _ (by omega)))
  rw [← e] at h
  match a, h with
  | .frameAddr p (r :: rs), h =>
    simp only [vbgRunAt, decide_eq_true_eq] at h
    obtain ⟨rfl, hl⟩ := h
    have := hfit _ _ vbg_find p _ rs ha
    rw [hl] at this
    exact this

/-- **What `verify_bus_gkr` returns** (`VbgOutP`): the last slot's pointer names the root-most
state run when no radix-four layer follows, else the last layer's returned run, both of the walk's
last state; the leaves' buffer it returns holds the run's values. -/
theorem vbg_res {depth : ℕ} (hd1 : 1 ≤ depth) {S : KeccakState} {xs : List E}
    {r : E × List E × List E} {sF : Fs} (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs r sF)
    (ec ez : ℕ) (tabs stream : E) (fp : ℕ) (fps : List ℕ) (outs : List (List E × Main.Layout))
    (dems : List Main.Layout) (hl1 : fps.length = 2) (hl2 : outs.length = 2) (hl3 : dems.length = 2)
    (hok : OutsOk (atAllO [] [] [] [vbgGlsKid fs cert depth S xs ec tabs stream fp,
      vbgLoopKid fs depth r.2.1 ez fp] fps outs dems) outs) :
    VbgOutP sF.state (ofK (addressOfIndex ec) * gen ^ xs.length) r.2.2 (vbgRetsP fs cert depth S xs ec fp outs)
      (vbgLret cert depth S xs fp ++ vbgLb fs cert depth S xs ec fp outs dems ++
        takenOuts (atAllO [] [] [] [vbgGlsKid fs cert depth S xs ec tabs stream fp,
          vbgLoopKid fs depth r.2.1 ez fp] fps outs dems) outs) := by
  match fps, outs, dems, hl1, hl2, hl3 with
  | [p1, p2], [o1, o2], [d1, d2], _, _, _ =>
  obtain ⟨-, -, -, -, -, hsim, hr, -⟩ := gk_walk hrun
  simp only [atAllO, KidO.at, vbgGlsKid, vbgLoopKid, OutsOk, List.nil_append, List.cons_append] at hok
  obtain ⟨-, hG⟩ := hok.1 trivial
  have hTO : takenOuts (atAllO [] [] [] [vbgGlsKid fs cert depth S xs ec tabs stream fp,
      vbgLoopKid fs depth r.2.1 ez fp] [p1, p2] [o1, o2] [d1, d2]) [o1, o2] = o1.2 ++ o2.2 := by
    simp [atAllO, KidO.at, vbgGlsKid, vbgLoopKid, takenOuts]
  have hLb : vbgLb fs cert depth S xs ec fp [o1, o2] [d1, d2] =
      [(vbgEV depth (vbgBase fs fp), (gkSl S xs (depth % 2) (depth / 2)).2.1.values)] := rfl
  rw [hTO, hLb]
  have hv : (vbgEV depth (vbgBase fs fp), r.2.2) ∈ vbgLret cert depth S xs fp ++
      [(vbgEV depth (vbgBase fs fp), (gkSl S xs (depth % 2) (depth / 2)).2.1.values)] ++ (o1.2 ++ o2.2) := by
    rw [hr]; simp
  by_cases hJ : (depth - 1) / 2 = 0
  · refine ⟨(vbgRoot cert depth S xs fp).1, _, (gkSl S xs (depth % 2) (1 - depth % 2)).1.state, ?_, ?_, ?_, hv⟩
    · rw [show 1 - depth % 2 = depth / 2 by omega]; exact hsim.1
    · simp only [vbgRetsP, vbgTl, show depth ≤ 2 - depth % 2 by omega, ↓reduceIte]
    · simp [vbgLret, hJ, vbgRoot]
  · obtain ⟨ts, wss, -, hL, -⟩ := hG
    refine ⟨ts ((depth - 1) / 2 - 1), _, (gkSl S xs (depth % 2) (depth / 2)).1.state, hsim.1, ?_, ?_, hv⟩
    · simp only [vbgRetsP, vbgTl, List.getD_cons_zero, show ¬ depth ≤ 2 - depth % 2 by omega, ↓reduceIte,
        show (depth - (2 - depth % 2)) / 2 - 1 = (depth - 1) / 2 - 1 by omega, hL]
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp
    · refine List.mem_append_right _ (List.mem_append_left _ ?_)
      rw [hL]
      refine List.mem_map.mpr ⟨(depth - 1) / 2 - 1, List.mem_range.mpr (by omega), ?_⟩
      rw [gkNext, show 0 + ((depth - 1) / 2 - 1) + 2 - depth % 2 = depth / 2 by omega]

/-! ## Entries of the callees' words -/

/-- An entry the memory holds, within the region `R`. -/
def EntryOk (rd : Reader) (R : ℕ → Prop) (q : ℕ × List E) : Prop :=
  ReadsAt rd (ofK (addressOfIndex q.1)) q.2 ∧ ∀ i, q.1 ≤ i → i < q.1 + q.2.length → R i

/-- An entry within a layout's entry `(a, W)`. -/
theorem entryOk_of {rd : Reader} {L : Main.Layout} {R : ℕ → Prop} (hR : ∀ i, Main.RegionL L i → R i)
    {a e : ℕ} {W ws : List E} (hq : (a, W) ∈ L) (hrd : ReadsAt rd (ofK (addressOfIndex e)) ws) (he : a ≤ e)
    (hle : e + ws.length ≤ a + W.length) : EntryOk rd R (e, ws) :=
  ⟨hrd, fun i h1 h2 => hR i ⟨(a, W), hq, by dsimp only at h1 ⊢; omega, by dsimp only at h2 ⊢; omega⟩⟩

/-- An entry past `k` words of a layout's entry `(a, W)` the memory holds. -/
theorem entryOk_sub {rd : Reader} {L : Main.Layout} {R : ℕ → Prop} (hR : ∀ i, Main.RegionL L i → R i)
    (hm : Main.MemL rd L) {a k e : ℕ} {W ws rest : List E} (hq : (a, W) ∈ L) (h : W.drop k = ws ++ rest)
    (he : e = a + k) : EntryOk rd R (e, ws) := by
  subst he
  have hl := congrArg List.length h
  simp only [List.length_drop, List.length_append] at hl
  have h1 : ReadsAt rd (ofK (addressOfIndex a)) W := hm (a, W) hq
  have h2 := readsAt_drop h1 h
  rw [ofK_addr_mul_gen_pow] at h2
  exact ⟨h2, fun i i1 i2 => hR i ⟨(a, W), hq, by dsimp only at i1 ⊢; omega, by dsimp only at i2 ⊢; omega⟩⟩

/-- The words of the first `c` blocks. -/
def blkSum (f : ℕ → List E) (c : ℕ) : ℕ := ((List.range c).map fun i => (f i).length).sum

theorem blkSum_succ (f : ℕ → List E) (c : ℕ) : blkSum f (c + 1) = blkSum f c + (f c).length := by
  simp [blkSum, List.range_succ]

theorem length_flatMap_range (f : ℕ → List E) : ∀ n, ((List.range n).flatMap f).length = blkSum f n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_range f n, blkSum_succ]
    simp

/-- **Block `c` of a run of blocks**, past the first `c`. -/
theorem drop_flatMap_range (f : ℕ → List E) : ∀ {n c : ℕ}, c < n →
    ∃ rest, ((List.range n).flatMap f).drop (blkSum f c) = f c ++ rest
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, c, h => by
    rw [List.range_succ, List.flatMap_append, List.drop_append, length_flatMap_range]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · obtain ⟨rest, hr⟩ := drop_flatMap_range f h
      exact ⟨rest ++ ([n].flatMap f).drop (blkSum f c - blkSum f n), by rw [hr, List.append_assoc]⟩
    · subst h
      have e : ((List.range c).flatMap f).drop (blkSum f c) = [] :=
        List.drop_eq_nil_of_le (by rw [length_flatMap_range])
      exact ⟨[], by rw [e, Nat.sub_self, List.drop_zero]; simp⟩

/-- The records' words before record `p`, at `3 (p / 4 + 1)` words each. -/
theorem blkSum_recs {wss : ℕ → List E} : ∀ {p : ℕ}, (∀ i < p, (wss i).length = 3 * (i / 4 + 1)) →
    blkSum wss p = 3 * gkCnt p
  | 0, _ => rfl
  | p + 1, h => by
    rw [blkSum_succ, gkCnt_succ, blkSum_recs (fun i hi => h i (by omega)), h p (by omega)]
    omega

theorem gkCnt_mono {a b : ℕ} (h : a ≤ b) : gkCnt a ≤ gkCnt b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [gkCnt_succ]; omega

/-- Words past `k` of a list's first `N`, when they lie before `N`. -/
theorem drop_take_of {l ws rest : List E} {k N : ℕ} (h : l.drop k = ws ++ rest) (hN : k + ws.length ≤ N) :
    ∃ rest', (l.take N).drop k = ws ++ rest' :=
  ⟨rest.take (N - k - ws.length), by
    rw [List.drop_take, h, List.take_append, List.take_of_length_le (by omega)]⟩

theorem drop_replicate_append {n k : ℕ} {l : List E} : (List.replicate n 0 ++ l).drop (n + k) = l.drop k := by
  simp [List.drop_append]

/-- The words of every other entry of a run of pairs of entries. -/
theorem evens_flatMap_pair {α : Type} (a : α → ℕ) (ws : α → List E) (g : α → ℕ × List E) :
    ∀ l : List α, (evens (l.flatMap fun x => [(a x, ws x), g x])).flatMap Prod.snd = l.flatMap ws
  | [] => rfl
  | x :: l => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, evens, evens_flatMap_pair a ws g l]

theorem ite_rep {o : ℕ} (ho : o < 2) : (if o = 1 then [(0 : E)] else []) = List.replicate o 0 := by
  rcases (by omega : o = 0 ∨ o = 1) with rfl | rfl <;> rfl

theorem gkLin_drop2 (S : KeccakState) (xs : List E) (o j eL eP ec : ℕ) :
    (gkLin S xs o j eL eP ec 0).drop 2 =
      [(eP + 40 * (j + 1), (gkSl S xs o (j + 1 - o)).2.1.point),
        (eP + 40 * (j + 2), ((gkD S xs o (j + 1 - o)).st' (gkSl S xs o (j + 1 - o)).1
          (gkSl S xs o (j + 1 - o)).2.1 2).point ++ if o = 1 then [0] else []),
        (ec + (gkSl S xs o (j + 1 - o)).2.2, (gkD S xs o (j + 1 - o)).xs)] := rfl

theorem mem_gkLinS {S : KeccakState} {xs : List E} {o eL eP ec : ℕ} :
    ∀ {j0 r : ℕ} {q : ℕ × List E}, q ∈ gkLinS S xs o eL eP ec j0 r →
      ∃ j, j0 ≤ j ∧ j < j0 + r ∧ q ∈ (gkLin S xs o j eL eP ec 0).drop 2
  | _, 0, _, h => by simp [gkLinS] at h
  | j0, r + 1, q, h => by
    rw [gkLinS, List.mem_append] at h
    rcases h with h | h
    · exact ⟨j0, le_rfl, by omega, h⟩
    · obtain ⟨j, h1, h2, h⟩ := mem_gkLinS h
      exact ⟨j, by omega, by omega, h⟩

theorem mem_gkLinR {S : KeccakState} {xs : List E} {o eL eP ec et j0 r : ℕ} {q : ℕ × List E}
    (h : q ∈ gkLinR S xs o eL eP ec et j0 r) :
    (0 < r ∧ q ∈ gkLin S xs o j0 eL eP ec et) ∨
      ∃ j, j0 ≤ j ∧ j < j0 + r ∧ q ∈ (gkLin S xs o j eL eP ec 0).drop 2 := by
  cases r with
  | zero => simp [gkLinR] at h
  | succ r =>
    rw [gkLinR, List.mem_append] at h
    rcases h with h | h
    · exact Or.inl ⟨by omega, h⟩
    · obtain ⟨j, h1, h2, h⟩ := mem_gkLinS h
      exact Or.inr ⟨j, by omega, by omega, h⟩

/-- The walk's offsets grow by at least twelve words a step. -/
theorem gkSl_off_ge (S : KeccakState) (xs : List E) (sh : ℕ) :
    ∀ j, (gkSl S xs sh 0).2.2 + 12 * j ≤ (gkSl S xs sh j).2.2
  | 0 => le_rfl
  | j + 1 => by
    have := gkSl_off_ge S xs sh j
    rw [gkSl_succ]
    dsimp only
    omega

theorem vbgRootV_eq (d : ℕ) : vbgRootV d = (vbgAddr d).2 := by
  unfold vbgRootV vbgAddr
  split <;> rfl

/-- **The callees' words in `verify_bus_gkr`'s memory and regions**: the radix-four layers' (their
first slot, its run of the root-most state, their rows and words, their demand's round records and
slots) and the point's copy's, in the caller's words `Lin`, its frame runs `Fr` and its buffers. -/
theorem vbg_linsOk {depth : ℕ} (hd1 : 1 ≤ depth) (hd : depth ≤ 32) {S : KeccakState} {xs : List E}
    {r : E × List E × List E} {sF : Fs} (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs r sF) {ec ez b t0 : ℕ}
    {Lg d1 Lin Fr : Main.Layout} {rd : Reader} {R : ℕ → Prop}
    (hG : GOut S xs (depth % 2) 0 ((depth - 1) / 2) b (vbgER depth b) ec Lg d1)
    (mX : (ec, xs) ∈ Lin) (mZ : (ez, r.2.1) ∈ Lin) (hLin : Main.MemL rd Lin)
    (rL : ∀ i, Main.RegionL Lin i → R i)
    (mF : (t0, cellsList (gkSl S xs (depth % 2) (1 - depth % 2)).1.state) ∈ Fr) (hFr : Main.MemL rd Fr)
    (rF : ∀ i, Main.RegionL Fr i → R i)
    (hBf : Main.MemL rd (bufL b (vbgSizes depth) (vbgOwnW depth S xs (ofK (addressOfIndex ec)) (vbgTl depth t0 Lg)
      (vbgRw depth d1))))
    (rB : ∀ i, Main.RegionL (bufL b (vbgSizes depth) (vbgOwnW depth S xs (ofK (addressOfIndex ec))
      (vbgTl depth t0 Lg) (vbgRw depth d1))) i → R i) :
    EntryOk rd R (gkSlotE S xs (depth % 2) 0 b ec t0) ∧
      (∀ q ∈ gkLinR S xs (depth % 2) b (vbgEP depth b) ec t0 0 ((depth - 1) / 2) ++ d1, EntryOk rd R q) ∧
      ∀ q ∈ [(vbgRowE depth b, r.2.1), (ez, r.2.1)], EntryOk rd R q := by
  obtain ⟨ts, wss, hwl, hLo, hDo⟩ := hG
  obtain ⟨-, -, -, hsteps, -, -, hr, -⟩ := gk_walk hrun
  have ho2 : depth % 2 < 2 := Nat.mod_lt _ (by omega)
  have hpt := gkSl_point_len (gkSl0_point_len S xs (depth % 2) ho2) (fun i hi => (hsteps i hi).1)
  have hm := vbg_memLay hd1 hd hrun hBf
  have eBf : bufL b (vbgSizes depth) (vbgOwnW depth S xs (ofK (addressOfIndex ec)) (vbgTl depth t0 Lg)
      (vbgRw depth d1)) =
      [(b, vbgLayersW depth S xs (ofK (addressOfIndex ec)) (vbgTl depth t0 Lg)), (vbgES depth b, vbgSizesW),
        (vbgER depth b, vbgRw depth d1), (vbgEP depth b, vbgPtsW depth S xs),
        (vbgEO depth b, (List.range 33).map fun k ↦ gen ^ (k % 2)),
        (vbgEB depth b, (List.range 33).map fun k ↦ gen ^ ((k - 1) / 8)),
        (vbgEM depth b, (List.range 33).map fun k ↦ gen ^ ((k - 1) / 2 % 4)),
        (vbgEV depth b, (gkSl S xs (depth % 2) (depth / 2)).2.1.values)] := rfl
  have mL : (b, vbgLayersW depth S xs (ofK (addressOfIndex ec)) (vbgTl depth t0 Lg)) ∈
      bufL b (vbgSizes depth) (vbgOwnW depth S xs (ofK (addressOfIndex ec)) (vbgTl depth t0 Lg) (vbgRw depth d1)) := by
    rw [eBf]; exact .head _
  have mR : (vbgER depth b, vbgRw depth d1) ∈
      bufL b (vbgSizes depth) (vbgOwnW depth S xs (ofK (addressOfIndex ec)) (vbgTl depth t0 Lg) (vbgRw depth d1)) := by
    rw [eBf]; exact .tail _ (.tail _ (.head _))
  have mP : (vbgEP depth b, vbgPtsW depth S xs) ∈
      bufL b (vbgSizes depth) (vbgOwnW depth S xs (ofK (addressOfIndex ec)) (vbgTl depth t0 Lg) (vbgRw depth d1)) := by
    rw [eBf]; exact .tail _ (.tail _ (.tail _ (.head _)))
  -- the slots
  have sSlot : ∀ j et, j ≤ (depth - 1) / 2 → vbgTl depth t0 Lg (2 * j + 2 - depth % 2) = ofK (addressOfIndex et) →
      EntryOk rd R (gkSlotE S xs (depth % 2) j b ec et) := by
    intro j et hj htl
    have h := vbgLay_slot hm (k := j + 1 - depth % 2) (by omega) (by omega)
    unfold vbgSlotW at h
    rw [show 2 * (j + 1 - depth % 2) + depth % 2 = 2 * j + 2 - depth % 2 by omega, htl, ofK_addr_mul_gen_pow,
      ofK_addr_mul_gen_pow] at h
    refine entryOk_of rB mL h (by omega) ?_
    rw [vbgLayersW_length]
    simp only [List.length_append, List.length_cons, List.length_nil, (gkSl_inv S xs _ _).1]
    omega
  have hTl0 : vbgTl depth t0 Lg (2 * 0 + 2 - depth % 2) = ofK (addressOfIndex t0) := by
    simp [vbgTl]
  -- the rows
  have sRowF : ∀ k, 1 ≤ k + depth % 2 → k ≤ depth / 2 →
      EntryOk rd R (vbgEP depth b + 40 * (k + depth % 2),
        (gkSl S xs (depth % 2) k).2.1.point ++ List.replicate (depth % 2) 0) := by
    intro k hk1 hk
    have h := vbgLay_row hm hk1 hk
    rw [ofK_addr_mul_gen_pow] at h
    refine entryOk_of rB mP h (by omega) ?_
    rw [List.length_append, hpt k hk, List.length_replicate, vbgPtsW_length]
    omega
  have sRowP : ∀ k, 1 ≤ k + depth % 2 → k ≤ depth / 2 →
      EntryOk rd R (vbgEP depth b + 40 * (k + depth % 2), (gkSl S xs (depth % 2) k).2.1.point) := by
    intro k hk1 hk
    obtain ⟨h1, h2⟩ := sRowF k hk1 hk
    refine ⟨(tbReadsAt_append.mp h1).1, fun i hi1 hi2 => h2 i hi1 ?_⟩
    dsimp only at hi2 ⊢
    rw [List.length_append]
    omega
  -- the layers' rows and words
  have sT : ∀ j < (depth - 1) / 2, ∀ q ∈ (gkLin S xs (depth % 2) j b (vbgEP depth b) ec 0).drop 2,
      EntryOk rd R q := by
    intro j hj q hq
    rw [gkLin_drop2] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · have := sRowP (j + 1 - depth % 2) (by omega) (by omega)
      rwa [show j + 1 - depth % 2 + depth % 2 = j + 1 by omega] at this
    · have := sRowF (j + 2 - depth % 2) (by omega) (by omega)
      rwa [show j + 2 - depth % 2 + depth % 2 = j + 2 by omega, (gkSl_next ho2 j).2.1, ← ite_rep ho2] at this
    · exact entryOk_sub rL hLin mX (hsteps _ (by omega)).2 rfl
  -- the demand
  have hd1' : d1 = (List.range ((depth - 1) / 2)).flatMap fun p =>
      [(vbgER depth b + 3 * gkPos (depth % 2) (p + 1 - depth % 2), wss p),
        gkSlotE S xs (depth % 2) (p + 1) b ec (ts p)] := by
    rw [hDo]
    congr 1
    funext p
    rw [Nat.zero_add, gkDem_split]
  have hw' : ∀ i < (depth - 1) / 2, (wss i).length = 3 * (i / 4 + 1) := fun i hi => by
    rw [hwl i hi, Nat.zero_add]
  have sRec : ∀ p < (depth - 1) / 2,
      EntryOk rd R (vbgER depth b + 3 * gkPos (depth % 2) (p + 1 - depth % 2), wss p) := by
    intro p hp
    obtain ⟨rest, hr0⟩ := drop_flatMap_range wss hp
    rw [blkSum_recs (fun i hi => hw' i (by omega))] at hr0
    have hcnt := gkCnt_mono (show p + 1 ≤ (depth - 1) / 2 by omega)
    rw [gkCnt_succ] at hcnt
    have hfit := vbg_recs_fit depth hd
    obtain ⟨rest', h⟩ := drop_take_of (N := 3 * gkRecCount depth) (show (List.replicate 3 0 ++
        (evens d1).flatMap Prod.snd).drop (3 + 3 * gkCnt p) = wss p ++ rest by
      rw [hd1', evens_flatMap_pair, drop_replicate_append]
      exact hr0) (by rw [hw' p hp]; omega)
    exact entryOk_sub rB hBf mR h (by rw [gkPos_eq ho2 p]; omega)
  have hTl : ∀ p < (depth - 1) / 2, vbgTl depth t0 Lg (2 * (p + 1) + 2 - depth % 2) = ofK (addressOfIndex (ts p)) := by
    intro p hp
    rw [vbgTl, ite_eq_right (show ¬ 2 * (p + 1) + 2 - depth % 2 ≤ 2 - depth % 2 by omega), show (2 * (p + 1) + 2 - depth % 2 - (2 - depth % 2)) / 2 - 1 = p by omega, hLo,
      List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  have sSlot0 := sSlot 0 t0 (Nat.zero_le _) hTl0
  refine ⟨sSlot0, fun q hq => ?_, fun q hq => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · rcases mem_gkLinR hq with ⟨hJ0, hq⟩ | ⟨j, -, hj, hq⟩
      · rw [gkLin_split] at hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact sSlot0
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [Nat.zero_add]
          exact entryOk_of rF mF (hFr _ mF) le_rfl le_rfl
        · exact sT 0 hJ0 _ hq
      · exact sT j (by omega) _ hq
    · rw [hd1'] at hq
      obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
      rw [List.mem_range] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact sRec p hp
      · exact sSlot (p + 1) (ts p) (by omega) (hTl p hp)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have hp : r.2.1 = (gkSl S xs (depth % 2) (depth / 2)).2.1.point := by rw [hr]
      rw [hp, show vbgRowE depth b = vbgEP depth b + 40 * (depth / 2 + depth % 2) by unfold vbgRowE; omega]
      exact sRowP _ (by omega) le_rfl
    · exact entryOk_of rL mZ (hLin _ mZ) le_rfl le_rfl

/-- A straight run's loads, each through a pointer of `ps` within its bounds, lie where `G` says. -/
theorem vbg_loadsIn {σ : Val} {ss : List Stmt} {ps : List (V × ℕ × ℕ)} {G : ℕ → Prop}
    (hs : ss.all Stmt.straight = true) (hall : (ss.filterMap Stmt.loadS).all (vbgLoadOk ps) = true)
    (hps : ∀ p lo hi, (p, lo, hi) ∈ ps → ∃ a, σ p = ofK (addressOfIndex a) ∧ ∀ k, lo ≤ k → k < hi → G (a + k)) :
    ∀ A ∈ loadAddrs σ (ss.flatMap (slEvs σ)), ∃ i, A = addressOfIndex i ∧ G i := by
  intro A hA
  rw [Functions.loadAddrs_straight σ ss hs] at hA
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hA
  have h := List.all_eq_true.mp hall q hq
  simp only [vbgLoadOk, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨p, lo, hi⟩, he, ⟨h1, h2⟩, h3⟩ := h
  obtain ⟨a, ha, hG⟩ := hps p lo hi he
  dsimp only at h1 h2 h3
  refine ⟨a + q.2, ?_, hG _ h2 h3⟩
  rw [h1, ha]
  exact gl_ptr_limb a q.2

theorem vbg_regionL {L : Main.Layout} {a : ℕ} {W : List E} (hq : (a, W) ∈ L) {k : ℕ} (hk : k < W.length) :
    Main.RegionL L (a + k) :=
  ⟨(a, W), hq, Nat.le_add_right _ _, by dsimp only; omega⟩

/-- `verify_bus_gkr`'s path's events hold where its body does. -/
theorem vbg_evs_ok {C : CallRel} {rd : Reader} {σ : Val} {next : Prop} {kret : List E → Prop} {es : List Ev}
    {vs : List V} (hw : walk σ (fn% «verify_bus_gkr»).body = .ret es vs)
    (h : Stmt.HoldsList C rd σ (fn% «verify_bus_gkr»).body next kret) : ∀ e ∈ es, e.Ok C rd σ := by
  have hmem : fn% «verify_bus_gkr» ∈ coreProgram := List.mem_of_find?_eq_some vbg_find
  generalize fn% «verify_bus_gkr» = F at hmem hw h
  have hsat := walk_sat (P := coreProgram) _ (coreProgram_wf _ hmem) h
  rw [hw] at hsat
  exact hsat.1

/-- **`verify_bus_gkr`'s path**, at a valuation of its body holding its parameters and the honest
pins (`vbgPinsAt`), the root-most slot's first word the state run's pointer (`hslot`): its buffers,
its state run's pointer and cells, its calls and its loads. -/
theorem vbg_path {depth : ℕ} (hd1 : 1 ≤ depth) (hd : depth ≤ 32) {S : KeccakState} {xs : List E}
    {r : E × List E × List E} {sF : Fs} (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs r sF)
    (p0 ec ez : ℕ) (tabs stream : E) (fp p1 p2 : ℕ) (o1 o2 : List E × Main.Layout) (d1 : Main.Layout)
    (hR1 : o1.1 = [0]) (hR2 : o2.1 = []) {rd : Reader} {σ : Val}
    (hpar : (fn% «verify_bus_gkr»).params.map σ =
      [ofK (addressOfIndex p0), ofK (addressOfIndex ec), gen ^ depth, ofK (addressOfIndex ez), tabs, stream])
    (hpin : vbgPinVs.map σ = (vbgPinsAt depth (vbgBase fs fp) (vbgER depth (vbgBase fs fp))
      (vbgEP depth (vbgBase fs fp)) (vbgEO depth (vbgBase fs fp)) (vbgEB depth (vbgBase fs fp))
      (vbgEM depth (vbgBase fs fp)) (vbgEV depth (vbgBase fs fp)) (vbgES depth (vbgBase fs fp))).vals)
    (hH : Stmt.HoldsList (fun _ _ _ => True) rd σ (fn% «verify_bus_gkr»).body False
      (fun rs => rs = vbgRetsP fs cert depth S xs ec fp [o1, o2]))
    (hslot : LoadHolds rd (ofK (addressOfIndex (vbgBase fs fp + 6 * (2 - depth % 2)))) 0
      (ofK (addressOfIndex (fp + cert fn_idx% «verify_bus_gkr» (vbgRootV depth))))) :
    ∀ es vs, walk σ (fn% «verify_bus_gkr»).body = .ret es vs →
      allocs σ es = vbgSizes depth ∧
      (allocDsts es).map σ = (bases (vbgBase fs fp) (vbgSizes depth)).map (fun b => ofK (addressOfIndex b)) ∧
      (∀ q ∈ addrs es, σ q.1 = ofK (addressOfIndex (fp + cert fn_idx% «verify_bus_gkr» q.2))) ∧
      (∀ i, Main.RegionL (vbgLret cert depth S xs fp ++ vbgLfr cert depth S xs fp) i →
        ∃ q ∈ runs es, fp + cert fn_idx% «verify_bus_gkr» q.1 ≤ i ∧
          i < fp + cert fn_idx% «verify_bus_gkr» q.1 + q.2) ∧
      CallsMatch σ (calls es) (atAllO [] [] [] [vbgGlsKid fs cert depth S xs ec tabs stream fp,
        vbgLoopKid fs depth r.2.1 ez fp] [p1, p2] [o1, o2] [d1, []]) [o1, o2] ∧
      ∀ A ∈ loadAddrs σ es, ∃ i, A = addressOfIndex i ∧
        (Main.RegionL [(p0, cellsList S), (ec, xs), (ez, r.2.1)] i ∨ Main.RegionL [] i ∨
          Main.RegionL (vbgLret cert depth S xs fp ++ vbgLfr cert depth S xs fp) i ∨
          Main.RegionL (bufL (vbgBase fs fp) (vbgSizes depth) (vbgOwn cert depth S xs ec fp [o1, o2] [d1, []])) i ∨
          outRegion (atAllO [] [] [] [vbgGlsKid fs cert depth S xs ec tabs stream fp,
            vbgLoopKid fs depth r.2.1 ez fp] [p1, p2] [o1, o2] [d1, []]) [o1, o2] i) := by
  intro es vs hwk
  -- the pinned values
  have hbig : ∀ e, e ≤ 10000 → e < 2 ^ 64 - 1 := fun e he => lt_of_le_of_lt he (by decide)
  have hpl6 : (fn% «verify_bus_gkr»).params.length = 6 := by simpa using congrArg List.length hpar
  have V := vpv_val hpin
  have P := vprm_val hpar
  have P0 : σ (vprm 0) = ofK (addressOfIndex p0) := P 0 (by omega)
  have P1 : σ (vprm 1) = ofK (addressOfIndex ec) := P 1 (by omega)
  have P2 : σ (vprm 2) = gen ^ depth := P 2 (by omega)
  have P3 : σ (vprm 3) = ofK (addressOfIndex ez) := P 3 (by omega)
  have P4 : σ (vprm 4) = tabs := P 4 (by omega)
  have P5 : σ (vprm 5) = stream := P 5 (by omega)
  have V0 : σ (vpv 0) = gen ^ (6 * (depth + 2)) := V 0 (by omega)
  have V1 : σ (vpv 1) = ofK (addressOfIndex (vbgBase fs fp)) := V 1 (by omega)
  have V2 : σ (vpv 2) = ofK (addressOfIndex (vbgES depth (vbgBase fs fp))) := V 2 (by omega)
  have V3 : σ (vpv 3) = ofK (addressOfIndex (vbgES depth (vbgBase fs fp))) * gen ^ depth := V 3 (by omega)
  have V4 := V 4 (by omega)
  simp only [VbgPins.vals, vbgPinsAt, List.getD_cons_succ, List.getD_cons_zero] at V4
  have V5 : σ (vpv 5) = ofK (addressOfIndex (vbgER depth (vbgBase fs fp))) := V 5 (by omega)
  have V6 : σ (vpv 6) = ofK (addressOfIndex (vbgES depth (vbgBase fs fp))) * gen ^ depth := V 6 (by omega)
  have V7 := V 7 (by omega)
  simp only [VbgPins.vals, vbgPinsAt, List.getD_cons_succ, List.getD_cons_zero] at V7
  have V8 : σ (vpv 8) = ofK (addressOfIndex (vbgEP depth (vbgBase fs fp))) := V 8 (by omega)
  have V9 : σ (vpv 9) = ofK (addressOfIndex (vbgEO depth (vbgBase fs fp))) := V 9 (by omega)
  have V10 : σ (vpv 10) = ofK (addressOfIndex (vbgEB depth (vbgBase fs fp))) := V 10 (by omega)
  have V11 : σ (vpv 11) = ofK (addressOfIndex (vbgEM depth (vbgBase fs fp))) := V 11 (by omega)
  have V12 : σ (vpv 12) = ofK (addressOfIndex (vbgEO depth (vbgBase fs fp))) * gen ^ depth := V 12 (by omega)
  have V14 : σ (vpv 14) = gen ^ (2 - depth % 2) := V 14 (by omega)
  have V15 : σ (vpv 15) = ofK (addressOfIndex (vbgBase fs fp)) * gen ^ (6 * (2 - depth % 2)) := V 15 (by omega)
  have V17 : σ (vpv 17) = ofK (addressOfIndex (vbgEB depth (vbgBase fs fp))) * gen ^ depth := V 17 (by omega)
  have V18 : σ (vpv 18) = gen ^ ((depth - 1) / 8) := V 18 (by omega)
  have V19 : σ (vpv 19) = ofK (addressOfIndex (vbgEM depth (vbgBase fs fp))) * gen ^ depth := V 19 (by omega)
  have V20 : σ (vpv 20) = gen ^ ((depth - 1) / 2 % 4) := V 20 (by omega)
  have V21 : σ (vpv 21) = 0 := V 21 (by omega)
  have V22 : σ (vpv 22) = ofK (addressOfIndex (vbgBase fs fp)) * gen ^ (6 * depth) := V 22 (by omega)
  have V23 : σ (vpv 23) = ofK (addressOfIndex (vbgRowE depth (vbgBase fs fp))) := by
    rw [V 23 (by omega)]
    exact ofK_addr_mul_gen_pow _ _
  have V24 : σ (vpv 24) = 1 + gen ^ depth := V 24 (by omega)
  have V25 : σ (vpv 25) = 1 := V 25 (by omega)
  have V26 : σ (vpv 26) = ofK (addressOfIndex (vbgEV depth (vbgBase fs fp))) := V 26 (by omega)
  rw [vbgSizesW_lo (d := depth) (by omega)] at V4
  rw [vbgSizesW_hi (d := depth) (by omega)] at V7
  rw [ofK_addr_mul_gen_pow] at V3 V6 V12 V15 V17 V19 V22
  -- the path
  have harm := vbg_arm depth
  have hsel : σ (vpv 13) = ofK (addressOfIndex (depth % 2)) := by
    rw [V 13 (by omega)]
    exact gen_pow_eq_ofK _
  have hcw : (σ (vpv 16) = 0 ∧ vbgArm depth = vbgZ) ∨ (σ (vpv 16) ≠ 0 ∧ vbgArm depth = vbgN) := by
    have V16 : σ (vpv 16) = gen ^ (depth % 2) + 1 := V 16 (by omega)
    rw [V16]
    rcases Nat.mod_two_eq_zero_or_one depth with h | h
    · left
      rw [h, pow_zero]
      exact ⟨e_add_self 1, by simp [vbgArm, h]⟩
    · right
      rw [h]
      refine ⟨?_, by simp [vbgArm, h]⟩
      rw [add_comm]
      exact (one_add_gen_pow_ne_zero (n := 1) (by decide)).mpr (by decide)
  have hw0 := walk_vbgShape σ vbg_straight.1 harm.1 vbg_straight.2.2.2.1 vbg_straight.2.2.2.2 hcw
    [fn_idx% «gkr_layers__L0», fn_idx% «gkr_layers__L1»] vbgDArgs [vpv 21] vbgRets (i := depth % 2)
    (by simp only [List.length_cons, List.length_nil]; omega) (by decide) hsel
  rw [← vbg_shape] at hw0
  have hw1 : walk σ (fn% «verify_bus_gkr»).body = _ := hw0
  have hok1 := vbg_evs_ok hwk hH
  rw [hw1] at hwk
  injection hwk with hes
  subst hes
  obtain ⟨a1, a2, a3, a4⟩ := straight_parts σ vbgA vbg_straight.1
  obtain ⟨w1, w2, w3, w4⟩ := straight_parts σ (vbgArm depth) harm.1
  obtain ⟨b1, b2, b3, b4⟩ := straight_parts σ vbgB vbg_straight.2.2.2.1
  obtain ⟨c1, c2, c3, c4⟩ := straight_parts σ vbgC vbg_straight.2.2.2.2
  rw [vbg_allocs.1] at a1 a2
  rw [harm.2.1] at w1 w2
  rw [vbg_allocs.2.2.2.1] at b1 b2
  rw [vbg_allocs.2.2.2.2] at c1 c2
  rw [vbg_addrs.1] at a3
  rw [harm.2.2.1] at w3
  rw [vbg_addrs.2.2.2.1] at b3
  rw [vbg_addrs.2.2.2.2] at c3
  rw [vbg_calls.1] at a4
  rw [harm.2.2.2.1] at w4
  rw [vbg_calls.2.2.2.1] at b4
  rw [vbg_calls.2.2.2.2] at c4
  -- the buffers
  have eBf : bufL (vbgBase fs fp) (vbgSizes depth) (vbgOwn cert depth S xs ec fp [o1, o2] [d1, []]) =
      [(vbgBase fs fp, vbgLayersW depth S xs (ofK (addressOfIndex ec))
          (vbgTl depth (vbgRoot cert depth S xs fp).1 o1.2)),
        (vbgES depth (vbgBase fs fp), vbgSizesW), (vbgER depth (vbgBase fs fp), vbgRw depth d1),
        (vbgEP depth (vbgBase fs fp), vbgPtsW depth S xs),
        (vbgEO depth (vbgBase fs fp), (List.range 33).map fun k ↦ gen ^ (k % 2)),
        (vbgEB depth (vbgBase fs fp), (List.range 33).map fun k ↦ gen ^ ((k - 1) / 8)),
        (vbgEM depth (vbgBase fs fp), (List.range 33).map fun k ↦ gen ^ ((k - 1) / 2 % 4)),
        (vbgEV depth (vbgBase fs fp), (gkSl S xs (depth % 2) (depth / 2)).2.1.values)] := rfl
  have mL : (vbgBase fs fp, vbgLayersW depth S xs (ofK (addressOfIndex ec))
      (vbgTl depth (vbgRoot cert depth S xs fp).1 o1.2)) ∈
      bufL (vbgBase fs fp) (vbgSizes depth) (vbgOwn cert depth S xs ec fp [o1, o2] [d1, []]) := by
    rw [eBf]; simp
  have mS : (vbgES depth (vbgBase fs fp), vbgSizesW) ∈
      bufL (vbgBase fs fp) (vbgSizes depth) (vbgOwn cert depth S xs ec fp [o1, o2] [d1, []]) := by
    rw [eBf]; simp
  have mP : (vbgEP depth (vbgBase fs fp), vbgPtsW depth S xs) ∈
      bufL (vbgBase fs fp) (vbgSizes depth) (vbgOwn cert depth S xs ec fp [o1, o2] [d1, []]) := by
    rw [eBf]; simp
  have mO : (vbgEO depth (vbgBase fs fp), (List.range 33).map fun k ↦ gen ^ (k % 2)) ∈
      bufL (vbgBase fs fp) (vbgSizes depth) (vbgOwn cert depth S xs ec fp [o1, o2] [d1, []]) := by
    rw [eBf]; simp
  have mB : (vbgEB depth (vbgBase fs fp), (List.range 33).map fun k ↦ gen ^ ((k - 1) / 8)) ∈
      bufL (vbgBase fs fp) (vbgSizes depth) (vbgOwn cert depth S xs ec fp [o1, o2] [d1, []]) := by
    rw [eBf]; simp
  have mM : (vbgEM depth (vbgBase fs fp), (List.range 33).map fun k ↦ gen ^ ((k - 1) / 2 % 4)) ∈
      bufL (vbgBase fs fp) (vbgSizes depth) (vbgOwn cert depth S xs ec fp [o1, o2] [d1, []]) := by
    rw [eBf]; simp
  have mV : (vbgEV depth (vbgBase fs fp), (gkSl S xs (depth % 2) (depth / 2)).2.1.values) ∈
      bufL (vbgBase fs fp) (vbgSizes depth) (vbgOwn cert depth S xs ec fp [o1, o2] [d1, []]) := by
    rw [eBf]; simp
  have hlS : vbgSizesW.length = 66 := by simp [vbgSizesW]
  have hlL := vbgLayersW_length depth S xs (ofK (addressOfIndex ec)) (vbgTl depth (vbgRoot cert depth S xs fp).1 o1.2)
  have hlP := vbgPtsW_length depth S xs
  have hlV := (gkSl_inv S xs (depth % 2) (depth / 2)).1
  have hxs : 8 ≤ xs.length ∧ (depth % 2 = 0 → 14 ≤ xs.length) := by
    have h1 := gkSl_off_ge S xs (depth % 2) (depth / 2)
    rw [gkSl0_off, gkSl_off_end hd1 hrun] at h1
    refine ⟨?_, fun h => ?_⟩ <;> split_ifs at h1 <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the buffers' sizes
    rw [allocs_append', vbg_allocs_inK, allocs_append', allocs_append', vbg_allocs_call, a2, w2, b2, c2]
    simp only [List.map_cons, List.map_nil, Sum.elim_inl, Sum.elim_inr, id_eq, List.nil_append,
      List.cons_append]
    rw [V0, V4, V7, logG_gen_pow (e := 6 * (depth + 2)) (hbig _ (by omega)),
      logG_gen_pow (e := 3 * gkRecCount depth) (hbig _ (by have := gkRecCount_le depth hd; omega)),
      logG_gen_pow (e := (depth / 2 + 2) * 40) (hbig _ (by omega))]
    rfl
  · -- the buffers' pointers
    rw [allocDsts_append', vbg_allocDsts_inK, allocDsts_append', allocDsts_append', vbg_allocDsts_call, a1, w1,
      b1, c1, vbg_bases]
    simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append]
    rw [V1, V2, V5, V8, V9, V10, V11, V26]
  · -- the state run's pointer, loaded from the root-most slot
    intro q hq
    rw [addrs_append', vbg_addrs_inK, addrs_append', addrs_append', vbg_addrs_call, a3, w3, b3, c3] at hq
    simp only [List.nil_append, List.append_nil, List.mem_singleton] at hq
    subst hq
    have hld := (hok1 _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (atom_mem_slEvs (vbg_ldS_mem harm.2.2.2.2.1)))))).1
    change LoadHolds rd (σ (vpv 15)) 0 (σ (vbgAddr depth).1) at hld
    rw [V15] at hld
    rw [loadHolds_unique hld hslot, vbgRootV_eq]
  · -- the state run's cells
    intro i ⟨q, hq, h1, h2⟩
    have hq' : q = vbgRoot cert depth S xs fp := by
      unfold vbgLret vbgLfr at hq
      by_cases hJ : (depth - 1) / 2 = 0 <;> simpa [hJ] using hq
    subst hq'
    obtain ⟨pr, rs, hmem, hrs⟩ := vbg_runS_mem harm.2.2.2.2.2
    refine ⟨((vbgAddr depth).2, 13), List.mem_filterMap.mpr ⟨_, List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_left _ (atom_mem_slEvs hmem))), by simp [Ev.run?, hrs]⟩, ?_, ?_⟩
    · dsimp only
      rw [← vbgRootV_eq]
      exact h1
    · dsimp only
      rw [← vbgRootV_eq]
      simpa [vbgRoot, cellsList_length] using h2
  · -- the calls
    rw [calls_append', vbg_calls_inK, calls_append', calls_append', vbg_calls_call, a4, w4, b4, c4]
    simp only [List.map_nil, List.map_cons, List.nil_append, mkCall]
    refine ⟨?_, rfl, fun _ => ⟨?_, ?_⟩, rfl, ?_, fun _ => ⟨?_, ?_⟩, trivial⟩
    · show [fn_idx% «gkr_layers__L0», fn_idx% «gkr_layers__L1»][depth % 2]! = glcLsN (depth % 2)
      rcases Nat.mod_two_eq_zero_or_one depth with h | h <;> rw [h] <;> rfl
    · show vbgDArgs.map σ = [ofK (addressOfIndex (vbgBase fs fp)), ofK (addressOfIndex (vbgER depth (vbgBase fs fp))),
        ofK (addressOfIndex (vbgEP depth (vbgBase fs fp))), gen ^ ((depth - 1) / 8), gen ^ ((depth - 1) / 2 % 4),
        gen ^ (2 - depth % 2), gen ^ depth, tabs, stream]
      simp only [vbgDArgs, List.map_cons, List.map_nil]
      rw [V1, V5, V8, V18, V20, V14, P2, P4, P5]
    · rw [hR1]
      simp only [List.map_cons, List.map_nil, V21]
    · rw [V24]
      exact decide_eq_true ((one_add_gen_pow_ne_zero (hbig _ (by omega))).mpr (by omega))
    · show [vpv 25, vprm 2, vprm 3, vpv 23].map σ =
        [1, gen ^ depth, ofK (addressOfIndex ez), ofK (addressOfIndex (vbgRowE depth (vbgBase fs fp)))]
      simp only [List.map_cons, List.map_nil]
      rw [V25, P2, P3, V23]
    · simp [hR2]
  · -- the loads
    intro A hA
    rw [loadAddrs_append', vbg_loadAddrs_inK, loadAddrs_append', loadAddrs_append', vbg_loadAddrs_call] at hA
    simp only [List.mem_append] at hA
    rcases hA with hA | hA | hA | hA
    · refine vbg_loadsIn vbg_straight.1 vbg_loads.1 ?_ A hA
      intro p lo hi he
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨_, V2, fun k _ hk => Or.inr (Or.inr (Or.inr (Or.inl (vbg_regionL mS (by omega)))))⟩
      · exact ⟨_, P0, fun k _ hk => Or.inl (vbg_regionL (.head _) (by rw [cellsList_length]; omega))⟩
      · exact ⟨_, P1, fun k _ hk => Or.inl (vbg_regionL (.tail _ (.head _)) (by omega))⟩
      · exact ⟨_, V3, fun k _ hk => Or.inr (Or.inr (Or.inr (Or.inl
          (by rw [Nat.add_assoc]; exact vbg_regionL mS (by omega)))))⟩
      · exact ⟨_, V6, fun k _ hk => Or.inr (Or.inr (Or.inr (Or.inl
          (by rw [Nat.add_assoc]; exact vbg_regionL mS (by omega)))))⟩
      · exact ⟨_, V9, fun k _ hk => Or.inr (Or.inr (Or.inr (Or.inl (vbg_regionL mO (by simp; omega)))))⟩
      · exact ⟨_, V10, fun k _ hk => Or.inr (Or.inr (Or.inr (Or.inl (vbg_regionL mB (by simp; omega)))))⟩
      · exact ⟨_, V11, fun k _ hk => Or.inr (Or.inr (Or.inr (Or.inl (vbg_regionL mM (by simp; omega)))))⟩
      · exact ⟨_, V12, fun k _ hk => Or.inr (Or.inr (Or.inr (Or.inl
          (by rw [Nat.add_assoc]; exact vbg_regionL mO (by simp; omega)))))⟩
    · have hps : ∀ lim, lim ≤ xs.length → ∀ p lo hi,
          (p, lo, hi) ∈ [(vprm 1, 2, lim), (vpv 8, 40, 42), (vpv 15, 0, 6)] → ∃ a, σ p = ofK (addressOfIndex a) ∧
            ∀ k, lo ≤ k → k < hi →
              (Main.RegionL [(p0, cellsList S), (ec, xs), (ez, r.2.1)] (a + k) ∨ Main.RegionL [] (a + k) ∨
                Main.RegionL (vbgLret cert depth S xs fp ++ vbgLfr cert depth S xs fp) (a + k) ∨
                Main.RegionL (bufL (vbgBase fs fp) (vbgSizes depth)
                  (vbgOwn cert depth S xs ec fp [o1, o2] [d1, []])) (a + k) ∨
                outRegion (atAllO [] [] [] [vbgGlsKid fs cert depth S xs ec tabs stream fp,
                  vbgLoopKid fs depth r.2.1 ez fp] [p1, p2] [o1, o2] [d1, []]) [o1, o2] (a + k)) := by
        intro lim hlim p lo hi he
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨_, P1, fun k _ hk => Or.inl (vbg_regionL (.tail _ (.head _)) (by omega))⟩
        · exact ⟨_, V8, fun k _ hk => Or.inr (Or.inr (Or.inr (Or.inl (vbg_regionL mP (by omega)))))⟩
        · exact ⟨_, V15, fun k _ hk => Or.inr (Or.inr (Or.inr (Or.inl
            (by rw [Nat.add_assoc]; exact vbg_regionL mL (by omega)))))⟩
      rcases Nat.mod_two_eq_zero_or_one depth with ho | ho
      · rw [show vbgArm depth = vbgZ by simp [vbgArm, ho]] at hA
        exact vbg_loadsIn vbg_straight.2.1 vbg_loads.2.1 (hps 14 (hxs.2 ho)) A hA
      · rw [show vbgArm depth = vbgN by simp [vbgArm, ho]] at hA
        exact vbg_loadsIn vbg_straight.2.2.1 vbg_loads.2.2.1 (hps 8 hxs.1) A hA
    · refine vbg_loadsIn vbg_straight.2.2.2.1 vbg_loads.2.2.2.1 ?_ A hA
      intro p lo hi he
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨_, V17, fun k _ hk => Or.inr (Or.inr (Or.inr (Or.inl
          (by rw [Nat.add_assoc]; exact vbg_regionL mB (by simp; omega)))))⟩
      · exact ⟨_, V19, fun k _ hk => Or.inr (Or.inr (Or.inr (Or.inl
          (by rw [Nat.add_assoc]; exact vbg_regionL mM (by simp; omega)))))⟩
    · refine vbg_loadsIn vbg_straight.2.2.2.2 vbg_loads.2.2.2.2 ?_ A hA
      intro p lo hi he
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨_, V22, fun k _ hk => Or.inr (Or.inr (Or.inr (Or.inl
          (by rw [Nat.add_assoc]; exact vbg_regionL mL (by omega)))))⟩
      · exact ⟨_, V26, fun k _ hk => Or.inr (Or.inr (Or.inr (Or.inl (vbg_regionL mV (by omega)))))⟩

/-- **`verify_bus_gkr`'s body's obligations** (`completeAt_walkDemO`'s `hσ`): it demands nothing of
its caller; its layers' demands (round records, slots) are cells of its own buffers, whose words
(`vbgOwn`) it chooses from them. -/
theorem vbg_obl {κ depth : ℕ} (hd1 : 1 ≤ depth) (hd : depth ≤ 32) (hκ : 6 ≤ κ) {S : KeccakState}
    {xs : List E} {r : E × List E × List E} {sF : Fs} (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs r sF)
    (p0 ec ez : ℕ) (tabs stream : E) (fp : ℕ) (fps : List ℕ) (outs : List (List E × Main.Layout))
    (dems : List Main.Layout) (hl1 : fps.length = 2) (hl2 : outs.length = 2) (hl3 : dems.length = 2)
    (hok : OutsOk (atAllO [] [] [] [vbgGlsKid fs cert depth S xs ec tabs stream fp,
      vbgLoopKid fs depth r.2.1 ez fp] fps outs dems) outs) :
    ∀ rd, LowDef κ rd → Main.MemL rd (vbgLret cert depth S xs fp ++ vbgLfr cert depth S xs fp) →
      Main.MemL rd (bufL (vbgBase fs fp) (vbgSizes depth) (vbgOwn cert depth S xs ec fp outs dems)) →
      Main.MemL rd [(p0, cellsList S), (ec, xs), (ez, r.2.1)] → Main.MemL rd [] →
      Main.MemL rd (takenOuts (atAllO [] [] [] [vbgGlsKid fs cert depth S xs ec tabs stream fp,
        vbgLoopKid fs depth r.2.1 ez fp] fps outs dems) outs) →
      Main.MemL rd (Kid.lins (atAllO [] [] [] [vbgGlsKid fs cert depth S xs ec tabs stream fp,
        vbgLoopKid fs depth r.2.1 ez fp] fps outs dems)) ∧
      RegionsOk (fun i => Main.RegionL [(p0, cellsList S), (ec, xs), (ez, r.2.1)] i ∨
          Main.RegionL [] i ∨
          Main.RegionL (vbgLret cert depth S xs fp ++ vbgLfr cert depth S xs fp) i ∨
          Main.RegionL (bufL (vbgBase fs fp) (vbgSizes depth) (vbgOwn cert depth S xs ec fp outs dems)) i)
        (fun _ => False) (atAllO [] [] [] [vbgGlsKid fs cert depth S xs ec tabs stream fp,
          vbgLoopKid fs depth r.2.1 ez fp] fps outs dems) outs ∧
      ∃ (σ : Val) (C : CallRel), (fn% «verify_bus_gkr»).params.map σ =
          [ofK (addressOfIndex p0), ofK (addressOfIndex ec), gen ^ depth, ofK (addressOfIndex ez), tabs, stream] ∧
        Stmt.HoldsList C rd σ (fn% «verify_bus_gkr»).body False
          (fun rs => rs = vbgRetsP fs cert depth S xs ec fp outs) ∧
        (∀ es vs, walk σ (fn% «verify_bus_gkr»).body = .ret es vs →
          allocs σ es = vbgSizes depth ∧
          (allocDsts es).map σ = (bases (vbgBase fs fp) (vbgSizes depth)).map (fun b => ofK (addressOfIndex b)) ∧
          (∀ q ∈ addrs es, σ q.1 = ofK (addressOfIndex (fp + cert fn_idx% «verify_bus_gkr» q.2))) ∧
          (∀ i, Main.RegionL (vbgLret cert depth S xs fp ++ vbgLfr cert depth S xs fp) i →
            ∃ q ∈ runs es, fp + cert fn_idx% «verify_bus_gkr» q.1 ≤ i ∧
              i < fp + cert fn_idx% «verify_bus_gkr» q.1 + q.2) ∧
          CallsMatch σ (calls es) (atAllO [] [] [] [vbgGlsKid fs cert depth S xs ec tabs stream fp,
            vbgLoopKid fs depth r.2.1 ez fp] fps outs dems) outs ∧
          ∀ A ∈ loadAddrs σ es, ∃ i, A = addressOfIndex i ∧
            (Main.RegionL [(p0, cellsList S), (ec, xs), (ez, r.2.1)] i ∨ Main.RegionL [] i ∨
              Main.RegionL (vbgLret cert depth S xs fp ++ vbgLfr cert depth S xs fp) i ∨
              Main.RegionL (bufL (vbgBase fs fp) (vbgSizes depth) (vbgOwn cert depth S xs ec fp outs dems)) i ∨
              outRegion (atAllO [] [] [] [vbgGlsKid fs cert depth S xs ec tabs stream fp,
                vbgLoopKid fs depth r.2.1 ez fp] fps outs dems) outs i)) ∧
        True := by
  match fps, outs, dems, hl1, hl2, hl3 with
  | [p1, p2], [o1, o2], [d1, d2], _, _, _ =>
  have hok' := hok
  simp only [atAllO, KidO.at, vbgGlsKid, vbgLoopKid, OutsOk, List.nil_append, List.cons_append] at hok'
  obtain ⟨hR1, hG⟩ := hok'.1 trivial
  obtain ⟨⟨hR2, -⟩, rfl⟩ := hok'.2.1 trivial
  intro rd hlow hFr hBf hLin _ _
  have mFr : vbgRoot cert depth S xs fp ∈ vbgLret cert depth S xs fp ++ vbgLfr cert depth S xs fp := by
    unfold vbgLret vbgLfr
    by_cases hJ : (depth - 1) / 2 = 0 <;> simp [hJ]
  obtain ⟨sSlot0, sK1, sK2⟩ := vbg_linsOk (R := fun i => Main.RegionL [(p0, cellsList S), (ec, xs), (ez, r.2.1)] i ∨
      Main.RegionL [] i ∨ Main.RegionL (vbgLret cert depth S xs fp ++ vbgLfr cert depth S xs fp) i ∨
      Main.RegionL (bufL (vbgBase fs fp) (vbgSizes depth) (vbgOwn cert depth S xs ec fp [o1, o2] [d1, []])) i)
    (Lin := [(p0, cellsList S), (ec, xs), (ez, r.2.1)]) hd1 hd hrun hG (.tail _ (.head _))
    (.tail _ (.tail _ (.head _))) hLin (fun _ h => Or.inl h) mFr hFr
    (fun _ h => Or.inr (Or.inr (Or.inl h))) hBf (fun _ h => Or.inr (Or.inr (Or.inr h)))
  refine ⟨?_, ⟨fun _ i ⟨q, hq, h1, h2⟩ => Or.inl ((sK1 q hq).2 i h1 h2),
    fun _ i ⟨q, hq, h1, h2⟩ => Or.inl ((sK2 q (by simpa [KidO.at, vbgLoopKid] using hq)).2 i h1 h2), trivial⟩, ?_⟩
  · -- the callees' words in memory
    intro q hq
    obtain ⟨k, hk, hq⟩ := List.mem_flatMap.mp hq
    simp only [atAllO, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact (sK1 q hq).1
    · exact (sK2 q (by simpa [KidO.at, vbgLoopKid] using hq)).1
  -- the valuation
  have hTl0 : vbgTl depth (vbgRoot cert depth S xs fp).1 o1.2 (2 - depth % 2) =
      ofK (addressOfIndex (vbgRoot cert depth S xs fp).1) := by
    simp [vbgTl]
  have hfs := gl_ptrAt_cells (hLin _ (.head _))
  have hx : ReadsAt rd (ofK (addressOfIndex ec)) xs := hLin _ (.tail _ (.head _))
  have hm := vbg_memLay (cur := ofK (addressOfIndex ec)) (tl := vbgTl depth (vbgRoot cert depth S xs fp).1 o1.2)
    (rw := vbgRw depth d1) (b := vbgBase fs fp) hd1 hd hrun hBf
  have hroot : StateAt rd (vbgTl depth (vbgRoot cert depth S xs fp).1 o1.2 (2 - depth % 2))
      (gkSl S xs (depth % 2) (1 - depth % 2)).1.state := by
    rw [hTl0]
    exact gl_stateAt_cells (hFr _ mFr)
  have hk6 : 64 ≤ 2 ^ κ := Nat.pow_le_pow_right (n := 2) (by decide) hκ
  have hr1 : ∃ w, LoadHolds rd (gen ^ depth) 0 w :=
    ⟨_, by rw [gen_pow_eq_ofK]; exact loadHolds_low hlow (by omega)⟩
  have hr2 : ∃ w, LoadHolds rd (gen ^ (32 - depth)) 0 w :=
    ⟨_, by rw [gen_pow_eq_ofK]; exact loadHolds_low hlow (by omega)⟩
  have hW := vbgW_complete (Cl := fun _ _ _ => True) (zeta := ofK (addressOfIndex ez)) (tabs := tabs)
    (stream := stream) (eR := vbgER depth (vbgBase fs fp)) hd1 hd hrun hfs hx hm hroot trivial trivial hr1 hr2
  obtain ⟨σ, hpar, hpin, hH⟩ := vbgW_val ((vbgW_iff _ _ _ _ _ _ _ _ _ _).mpr hW)
  exact ⟨σ, fun _ _ _ => True, hpar, hH, vbg_path hd1 hd hrun p0 ec ez tabs stream fp p1 p2 o1 o2 d1 hR1 hR2
    hpar hpin hH (sSlot0.1 0 (by simp [gkSlotE])), trivial⟩

/-- **`verify_bus_gkr` is complete, placed, by a node of honest shape, within `vbgMax`**: at
`1 ≤ depth ≤ 32`, on a memory defined below `2^κ` (`6 ≤ κ`: the range check of `g^depth`) holding
the run of the state `S` at `g^p0`, the words `xs` at `g^ec` and the run's point at `g^ez`, an
accepting run of `gkrPhase depth` from `⟨S, []⟩` reading `xs`; it returns the last layer's state
run, the cursor past `xs` and its buffer of the leaves' values (`VbgOutP`). -/
theorem verify_bus_gkr_completeAtP (hfit : Lift.RunsFit fs cert)
    (hinj : ∀ f fn, coreProgram.find? f = some fn → ∀ p r rs p' r' rs', Atom.frameAddr p (r :: rs) ∈ Lift.blockAtoms fn.body → Atom.frameAddr p' (r' :: rs') ∈ Lift.blockAtoms fn.body → ∀ (k : ℕ) (hk : k < (r :: rs).length) (k' : ℕ) (hk' : k' < (r' :: rs').length), cert f r + k = cert f r' + k' → (r :: rs)[k] = (r' :: rs')[k'])
    {κ depth : ℕ} (hd1 : 1 ≤ depth) (hd : depth ≤ 32) (hκ : 6 ≤ κ) {S : KeccakState} {xs : List E}
    {r : E × List E × List E} {sF : Fs} (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs r sF)
    (p0 ec ez : ℕ) (tabs stream : E) (W : VbgWords fs) :
    CompleteAtDTB fs cert κ fn_idx% «verify_bus_gkr» [(p0, cellsList S), (ec, xs), (ez, r.2.1)]
      [ofK (addressOfIndex p0), ofK (addressOfIndex ec), gen ^ depth, ofK (addressOfIndex ez), tabs,
        stream]
      (VbgOutP sF.state (ofK (addressOfIndex ec) * gen ^ xs.length) r.2.2) (vbgHonest depth)
      (vbgMax fs W) := by
  have hpt : r.2.1.length = depth := by
    obtain ⟨-, -, -, -, -, -, hr, hpl⟩ := gk_walk hrun
    rw [hr]; exact hpl
  have hroot := vbg_rootFit hfit depth
  have h := completeAt_walkDemO (fs := fs) (cert := cert) vbg_find vbg_not_loop κ
    (fun _ => [(p0, cellsList S), (ec, xs), (ez, r.2.1)])
    [ofK (addressOfIndex p0), ofK (addressOfIndex ec), gen ^ depth, ofK (addressOfIndex ez), tabs, stream]
    (vbgSizes depth) (fun fp _ => vbgLret cert depth S xs fp) (fun fp _ => vbgLfr cert depth S xs fp)
    (fun fp _ => ?_) (fun fp _ => ?_)
    (fun fp => [vbgGlsKid fs cert depth S xs ec tabs stream fp, vbgLoopKid fs depth r.2.1 ez fp])
    [glsPB fs (depth % 2) ((depth - 1) / 8) ((depth - 1) / 2 % 4), depth * W.K8 + fs vbgLoopName]
    (W.KL + (depth * W.K8 + fs vbgLoopName)) (fun _ _ => True)
    (fun fp => ⟨fun _ _ _ _ => gls_completeAtDem hfit hinj κ hd hrun _ _ _ ec _ (gen ^ depth) tabs stream,
      fun _ _ _ _ => vbgLoop_completeAtDem (by omega) (by omega) hpt _ ez W.h8 κ, trivial⟩)
    (fun fp => ?_)
    (fun fp _ outs dems => vbgOwn cert depth S xs ec fp outs dems)
    (fun fp _ outs dems => vbgOwnW_fit S xs _ _ ?_)
    (fun fp _ outs dems => vbgLk fs cert depth S xs ec fp outs dems)
    (fun fp _ outs dems => vbgLb fs cert depth S xs ec fp outs dems)
    (fun fp _ outs dems => by rw [vbgLk, vbgLb, List.take_append_drop]; rfl)
    (fun fp _ outs _ => vbgRetsP fs cert depth S xs ec fp outs) (fun _ _ _ _ => [])
    (fun _ rets Lout Ldem => VbgOutP sF.state (ofK (addressOfIndex ec) * gen ^ xs.length) r.2.2 rets Lout ∧
      Ldem = [])
    (fun _ _ _ _ => True)
    (fun fp fps outs dems hl1 hl2 hl3 _ hok _ => ⟨⟨vbg_res hd1 hrun ec ez tabs stream fp fps outs dems hl1 hl2
      hl3 hok, rfl⟩, vbg_obl hd1 hd hκ hrun p0 ec ez tabs stream fp fps outs dems hl1 hl2 hl3 hok⟩)
  · have hB : fs fn_idx% «verify_bus_gkr» + (vbgSizes depth).sum + (W.KL + (depth * W.K8 + fs vbgLoopName)) ≤
        vbgMax fs W := vbgBound_le_vbgMax W (d := depth) (by omega)
    have h2 := (CompleteAtDem.toFBT h).mono_bound hB
    intro fp
    obtain ⟨n, Lown, rets, Lout, hn, ho, hw, hdj, hr⟩ := h2 fp
    exact ⟨n, Lown, rets, Lout, hn, ho, hw, hdj, fun rd hl hm => by
      obtain ⟨t, ht, fp', fps', hT⟩ := hr rd hl hm
      exact ⟨t, ht, hT⟩⟩
  · -- the root-most state run fits the frame
    have hw : Within [vbgRoot cert depth S xs fp] fp (fs fn_idx% «verify_bus_gkr») := by
      intro q hq
      rw [List.mem_singleton] at hq
      subst hq
      simp only [vbgRoot, cellsList_length]
      omega
    unfold vbgLret vbgLfr
    split <;> simpa using hw
  · unfold vbgLret vbgLfr
    split <;> simp [DisjL]
  · simp only [kidsOBound, vbgGlsKid, vbgLoopKid, ↓reduceIte, List.headD_cons, List.tail_cons]
    have := W.hP (depth % 2) (Nat.mod_lt _ (by omega)) ((depth - 1) / 8) (by omega) ((depth - 1) / 2 % 4)
      (Nat.mod_lt _ (by omega))
    omega
  · simp [vbgRw]

end
end LeanVM.Guest.Functions.Tables
