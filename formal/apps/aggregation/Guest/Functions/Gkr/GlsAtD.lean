/-
  Guest.Functions.Gkr.GlsAtD

  The radix-four layers on the walk, placed with demands: a layer as a callee, a run of layers'
  results and demands, and the words a run of layers reads.
-/

module

public import Guest.Functions.Gkr.GlAtD
public import Guest.Functions.Common.DemandsO
public import Guest.Functions.Gkr.VbgLay
public import Guest.Functions.Gkr.GlsWords
import Guest.Memory.LowDef

/-!
# Radix-four layers on the walk, placed

Layer `j` on the walk of `S` and the words `xs` at the parity `o` is the walk's step
`k = j + 1 - o`: `gkLin` its words in its caller's memory (`glLin`, the cursor `ec` past the step's
offset), its sponge's run at `et`; `gkOut` its results (`GlOutD`).

* `gkKid`: layer `j` as a callee (`KidO`), the sponge's run the previous callee's returned run
  (`prevT`), else `et0`;
* `GOut`: the layers `j0 .. j0 + r - 1`'s results: their returned runs in order, their demands the
  round records and the next slots; `gOut_nil`, `gOut_one`, `gOut_append`;
* `gkSlot_eq`: layer `j`'s next slot and run are layer `j + 1`'s slot and sponge run.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.Parameters
open Common

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

section Walk
variable (S : KeccakState) (xs : List E) (o : ℕ)

/-- Layer `j`'s words in its caller's memory on the walk, its sponge's run at `et`. -/
noncomputable def gkLin (j eL eP ec et : ℕ) : Main.Layout :=
  glLin o j (gkSl S xs o (j + 1 - o)).1 (gkSl S xs o (j + 1 - o)).2.1 (gkD S xs o (j + 1 - o))
    (gkPos o (j + 1 - o)) eL eP (ec + (gkSl S xs o (j + 1 - o)).2.2) et

/-- Layer `j`'s results on the walk. -/
def gkOut (j eL eR ec : ℕ) : List E → Main.Layout → Main.Layout → Prop :=
  GlOutD o j (gkSl S xs o (j + 1 - o)).1 (gkSl S xs o (j + 1 - o)).2.1 (gkD S xs o (j + 1 - o))
    (gkPos o (j + 1 - o)) eL eR (ec + (gkSl S xs o (j + 1 - o)).2.2)

/-- The state after layer `j`. -/
noncomputable def gkNext (j : ℕ) : KeccakState := (gkSl S xs o (j + 2 - o)).1.state

/-- Layer `j`'s demand, its next slot's pointer `g^t` and its round records `ws`. -/
noncomputable def gkDem (j eL eR ec t : ℕ) (ws : List E) : Main.Layout :=
  [(eR + 3 * gkPos o (j + 1 - o), ws),
    (eL + 6 * (2 * j + 4 - o), [ofK (addressOfIndex t), ofK (addressOfIndex (ec + (gkSl S xs o (j + 2 - o)).2.2))] ++
      (gkSl S xs o (j + 2 - o)).2.1.values ++ [gen ^ (3 * gkPos o (j + 2 - o))])]

/-- **Layers `j0 .. j0 + r - 1`'s results**: their returned runs `ts p` of the states after them,
in order, their demands their round records `wss p` and next slots. -/
def GOut (j0 r eL eR ec : ℕ) (Lout Ldem : Main.Layout) : Prop :=
  ∃ (ts : ℕ → ℕ) (wss : ℕ → List E), (∀ p < r, (wss p).length = 3 * ((j0 + p) / 4 + 1)) ∧
    Lout = (List.range r).map (fun p => (ts p, cellsList (gkNext S xs o (j0 + p)))) ∧
    Ldem = (List.range r).flatMap (fun p => gkDem S xs o (j0 + p) eL eR ec (ts p) (wss p))

/-- The returned run of the last callee among the results `po`, if any and it returned one,
else `et0`. -/
def prevT (et0 : ℕ) (po : List (List E × Main.Layout)) : ℕ :=
  match po.getLast? with
  | some q => (q.2.getLast?.map Prod.fst).getD et0
  | none => et0

/-- **Layer `j` as a callee**: its sponge's run the previous callee's returned run, else `et0`. -/
noncomputable def gkKid (j eL eR eP ec et0 : ℕ) (gmu tabs stream : E) : KidO where
  f := glLayerName (j % 4) o
  taken := true
  args := fun _ => [ofK (addressOfIndex eL), ofK (addressOfIndex eR), ofK (addressOfIndex eP), gen ^ (j / 4),
    gen ^ j, gen ^ (2 - o), gmu, tabs, stream]
  Lin := fun _ po _ => gkLin S xs o j eL eP ec (prevT et0 po)
  Out := fun _ => gkOut S xs o j eL eR ec

/-- Layer `j`'s slot, its pointer `g^et`. -/
noncomputable def gkSlotE (j eL ec et : ℕ) : ℕ × List E :=
  (eL + 6 * (2 * j + 2 - o), [ofK (addressOfIndex et), ofK (addressOfIndex (ec + (gkSl S xs o (j + 1 - o)).2.2))] ++
    (gkSl S xs o (j + 1 - o)).2.1.values ++ [gen ^ (3 * gkPos o (j + 1 - o))])

/-- Layers `j0 .. j0 + r - 1` as callees. -/
noncomputable def gkKids (eL eR eP ec et0 : ℕ) (gmu tabs stream : E) : ℕ → ℕ → List KidO
  | _, 0 => []
  | j0, r + 1 => gkKid S xs o j0 eL eR eP ec et0 gmu tabs stream ::
      gkKids eL eR eP ec et0 gmu tabs stream (j0 + 1) r

/-- Layer `j`'s point rows and words. -/
noncomputable def gkLinT (j eL eP ec : ℕ) : Main.Layout := (gkLin S xs o j eL eP ec 0).drop 2

/-- The point rows and words layers `j0 .. j0 + r - 1` read. -/
noncomputable def gkLinS (eL eP ec : ℕ) : ℕ → ℕ → Main.Layout
  | _, 0 => []
  | j0, r + 1 => gkLinT S xs o j0 eL eP ec ++ gkLinS eL eP ec (j0 + 1) r

/-- **What layers `j0 .. j0 + r - 1` read in their caller's memory**: the first's words, its
sponge's run at `et`, the others' rows and words. -/
noncomputable def gkLinR (eL eP ec et : ℕ) (j0 : ℕ) : ℕ → Main.Layout
  | 0 => []
  | r + 1 => gkLin S xs o j0 eL eP ec et ++ gkLinS S xs o eL eP ec (j0 + 1) r

end Walk

/-! ## Runs of layers -/

section Runs
variable {S : KeccakState} {xs : List E} {o : ℕ}

theorem gkSl_two (ho : o < 2) (j : ℕ) : gkSl S xs o (j + 2 - o) = gkSl S xs o (j + 1 - o + 1) := by
  rw [show j + 2 - o = j + 1 - o + 1 by omega]

/-- The walk past layer `j`: its offset, its state and its first record. -/
theorem gkSl_next (ho : o < 2) (j : ℕ) :
    (gkSl S xs o (j + 2 - o)).1 = (gkD S xs o (j + 1 - o)).s' (gkSl S xs o (j + 1 - o)).1
        (gkSl S xs o (j + 1 - o)).2.1 2 ∧
      (gkSl S xs o (j + 2 - o)).2.1 = (gkD S xs o (j + 1 - o)).st' (gkSl S xs o (j + 1 - o)).1
        (gkSl S xs o (j + 1 - o)).2.1 2 ∧
      (gkSl S xs o (j + 2 - o)).2.2 = (gkSl S xs o (j + 1 - o)).2.2 + (4 * (2 * j + 2 - o) + 12) ∧
      gkPos o (j + 2 - o) = gkPos o (j + 1 - o) + j / 4 + 1 := by
  rw [gkSl_two ho, gkSl_succ]
  refine ⟨rfl, rfl, by dsimp only; omega, ?_⟩
  rw [show j + 2 - o = j + 1 - o + 1 by omega]
  show gkPos o (j + 1 - o) + (j + 1 - o + o - 1) / 4 + 1 = _
  rw [show j + 1 - o + o - 1 = j by omega]

/-- Layer `j`'s results are a run of one layer's. -/
theorem gOut_one (ho : o < 2) {j eL eR ec : ℕ} {rets : List E} {Lout Ldem : Main.Layout}
    (h : gkOut S xs o j eL eR ec rets Lout Ldem) : rets = [] ∧ GOut S xs o j 1 eL eR ec Lout Ldem := by
  obtain ⟨hr, tN, ws, hL, hD, hw⟩ := h
  obtain ⟨e0, e1, e2, e3⟩ := gkSl_next (S := S) (xs := xs) ho j
  refine ⟨hr, fun _ => tN, fun _ => ws, fun p hp => by rw [hw]; congr 2; omega, ?_, ?_⟩
  · rw [hL]
    simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, gkNext, e0]
  · rw [hD]
    simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_zero, gkDem,
      e1, e2, e3, ← Nat.add_assoc, ← ofK_addr_mul_gen_pow]
    rw [mul_assoc, ← pow_add]; simp only [Nat.add_assoc]

theorem gOut_nil (j0 eL eR ec : ℕ) : GOut S xs o j0 0 eL eR ec [] [] :=
  ⟨fun _ => 0, fun _ => [], fun _ h => absurd h (Nat.not_lt_zero _), by simp, by simp⟩

/-- **Two runs of layers, one after the other.** -/
theorem gOut_append {j0 r1 r2 eL eR ec : ℕ} {L1 D1 L2 D2 : Main.Layout}
    (h1 : GOut S xs o j0 r1 eL eR ec L1 D1) (h2 : GOut S xs o (j0 + r1) r2 eL eR ec L2 D2) :
    GOut S xs o j0 (r1 + r2) eL eR ec (L1 ++ L2) (D1 ++ D2) := by
  obtain ⟨ts1, ws1, hw1, rfl, rfl⟩ := h1
  obtain ⟨ts2, ws2, hw2, rfl, rfl⟩ := h2
  refine ⟨fun p => if p < r1 then ts1 p else ts2 (p - r1), fun p => if p < r1 then ws1 p else ws2 (p - r1),
    fun p hp => ?_, ?_, ?_⟩
  · by_cases hp1 : p < r1
    · simp only [hp1, ↓reduceIte]; exact hw1 p hp1
    · simp only [hp1, ↓reduceIte]; rw [hw2 (p - r1) (by omega)]; congr 2; omega
  · rw [List.range_add, List.map_append, List.map_map]
    congr 1
    · refine List.map_congr_left fun p hp => ?_
      rw [List.mem_range] at hp
      simp [hp]
    · refine List.map_congr_left fun p _ => ?_
      simp [Nat.add_assoc, show ¬ r1 + p < r1 by omega]
  · rw [List.range_add, List.flatMap_append, List.flatMap_map]
    congr 1
    · refine List.flatMap_congr fun p hp => ?_
      rw [List.mem_range] at hp
      simp [hp]
    · refine List.flatMap_congr fun p _ => ?_
      simp [Nat.add_assoc, show ¬ r1 + p < r1 by omega]

theorem regionL_sub {L L' : Main.Layout} (h : ∀ q ∈ L, q ∈ L') {i : ℕ} (hi : Main.RegionL L i) :
    Main.RegionL L' i :=
  let ⟨q, hq, h'⟩ := hi
  ⟨q, h q hq, h'⟩

theorem gkLin_split (j eL eP ec et : ℕ) : gkLin S xs o j eL eP ec et =
    gkSlotE S xs o j eL ec et :: (et, cellsList (gkSl S xs o (j + 1 - o)).1.state) ::
      (gkLin S xs o j eL eP ec 0).drop 2 := rfl

theorem gkDem_split (j eL eR ec t : ℕ) (ws : List E) :
    gkDem S xs o j eL eR ec t ws = [(eR + 3 * gkPos o (j + 1 - o), ws), gkSlotE S xs o (j + 1) eL ec t] := by
  simp only [gkDem, gkSlotE]
  rw [show j + 2 - o = j + 1 + 1 - o by omega, show 2 * j + 4 - o = 2 * (j + 1) + 2 - o by omega]

theorem gkNext_eq (j : ℕ) : gkNext S xs o j = (gkSl S xs o (j + 1 + 1 - o)).1.state := by
  rw [gkNext, show j + 2 - o = j + 1 + 1 - o by omega]

theorem prevT_snoc (et0 : ℕ) (po : List (List E × Main.Layout)) (rs : List E) (t : ℕ) (w : List E) :
    prevT et0 (po ++ [(rs, [(t, w)])]) = t := by
  simp [prevT]

/-- **A run of layers as callees**: their results a run of layers' (`GOut`), its demands the
callees' in order; the words they read lie in the first's words, the others' rows and words, their
demands and their returned runs. -/
theorem gkKids_run (ho : o < 2) (eL eR eP ec et0 : ℕ) (gmu tabs stream : E) :
    ∀ (r j0 : ℕ) (pre : List ℕ) (po : List (List E × Main.Layout)) (pd : List Main.Layout) (fps : List ℕ)
      (outs : List (List E × Main.Layout)) (dems : List Main.Layout),
      fps.length = r → outs.length = r → dems.length = r →
      OutsOk (atAllO pre po pd (gkKids S xs o eL eR eP ec et0 gmu tabs stream j0 r) fps outs dems) outs →
      GOut S xs o j0 r eL eR ec
        (takenOuts (atAllO pre po pd (gkKids S xs o eL eR eP ec et0 gmu tabs stream j0 r) fps outs dems) outs)
        dems.flatten ∧
      (∀ q ∈ Kid.lins (atAllO pre po pd (gkKids S xs o eL eR eP ec et0 gmu tabs stream j0 r) fps outs dems),
        q ∈ gkLinR S xs o eL eP ec (prevT et0 po) j0 r ++ dems.flatten ++
          takenOuts (atAllO pre po pd (gkKids S xs o eL eR eP ec et0 gmu tabs stream j0 r) fps outs dems) outs) ∧
      ∀ (R Dacc : ℕ → Prop), (∀ i, Main.RegionL (gkLinR S xs o eL eP ec (prevT et0 po) j0 r ++ dems.flatten) i →
        R i ∨ Dacc i) →
        RegionsOk R Dacc (atAllO pre po pd (gkKids S xs o eL eR eP ec et0 gmu tabs stream j0 r) fps outs dems) outs
  | 0, j0, pre, po, pd, fps, outs, dems, h1, h2, h3, _ => by
    obtain rfl := List.length_eq_zero_iff.mp h1
    obtain rfl := List.length_eq_zero_iff.mp h2
    obtain rfl := List.length_eq_zero_iff.mp h3
    exact ⟨gOut_nil j0 eL eR ec, fun q hq => by simp [atAllO, gkKids, Kid.lins] at hq, fun _ _ _ => by
      simp [atAllO, gkKids, RegionsOk]⟩
  | r + 1, j0, pre, po, pd, p :: fps, o1 :: outs, d :: dems, h1, h2, h3, hok => by
    obtain ⟨hk, hok⟩ := hok
    obtain ⟨hr1, ts, wss, hw, hL, hD⟩ := gOut_one (S := S) (xs := xs) ho (hk rfl)
    simp only [List.range_one, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Nat.add_zero] at hL hD
    obtain ⟨rs, L1⟩ := o1
    simp only at hL hD hr1
    subst hL hD
    have hpt := prevT_snoc et0 po rs (ts 0) (cellsList (gkNext S xs o j0))
    obtain ⟨g1, m1, r1⟩ := gkKids_run ho eL eR eP ec et0 gmu tabs stream r (j0 + 1) (pre ++ [p])
      (po ++ [(rs, [(ts 0, cellsList (gkNext S xs o j0))])]) (pd ++ [gkDem S xs o j0 eL eR ec (ts 0) (wss 0)])
      fps outs dems (by simpa using h1) (by simpa using h2) (by simpa using h3) hok
    rw [hpt] at m1 r1
    have hto : takenOuts (atAllO pre po pd (gkKids S xs o eL eR eP ec et0 gmu tabs stream j0 (r + 1))
        (p :: fps) ((rs, [(ts 0, cellsList (gkNext S xs o j0))]) :: outs)
        (gkDem S xs o j0 eL eR ec (ts 0) (wss 0) :: dems)) ((rs, [(ts 0, cellsList (gkNext S xs o j0))]) :: outs) =
        [(ts 0, cellsList (gkNext S xs o j0))] ++ takenOuts (atAllO (pre ++ [p])
          (po ++ [(rs, [(ts 0, cellsList (gkNext S xs o j0))])]) (pd ++ [gkDem S xs o j0 eL eR ec (ts 0) (wss 0)])
          (gkKids S xs o eL eR eP ec et0 gmu tabs stream (j0 + 1) r) fps outs dems) outs := rfl
    -- the next layer's slot and run are this layer's demand and result
    have hnext : ∀ q ∈ gkLinR S xs o eL eP ec (ts 0) (j0 + 1) r, q ∈ gkLinS S xs o eL eP ec (j0 + 1) r ∨
        q ∈ gkDem S xs o j0 eL eR ec (ts 0) (wss 0) ∨ q ∈ [(ts 0, cellsList (gkNext S xs o j0))] := by
      intro q hq
      cases r with
      | zero => simp [gkLinR] at hq
      | succ r =>
        rw [gkLinR, gkLin_split] at hq
        simp only [gkLinS, gkDem_split, gkNext_eq, List.mem_append, List.mem_cons] at hq ⊢
        tauto
    refine ⟨?_, ?_, ?_⟩
    · rw [hto, show r + 1 = 1 + r by omega]
      exact gOut_append ⟨ts, wss, hw, by simp, by simp⟩ g1
    · intro q hq
      simp only [atAllO, gkKids, Kid.lins, List.flatMap_cons, KidO.at, gkKid, List.mem_append] at hq
      rw [hto]
      simp only [gkLinR, List.flatten_cons, List.mem_append]
      rcases hq with (hq | hq) | hq
      · exact Or.inl (Or.inl (Or.inl hq))
      · exact Or.inl (Or.inr (Or.inl hq))
      · rcases List.mem_append.mp (m1 q hq) with hq | hq
        · rcases List.mem_append.mp hq with hq | hq
          · rcases hnext q hq with h | h | h
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inl (Or.inr (Or.inl h))
            · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inr (Or.inr hq))
        · exact Or.inr (Or.inr hq)
    · intro R Dacc hR
      refine ⟨fun _ i hi => ?_, r1 R _ fun i hi => ?_⟩
      · refine hR i (regionL_sub (fun q hq => ?_) hi)
        simp only [KidO.at, gkKid, List.mem_append] at hq
        simp only [gkLinR, List.flatten_cons, List.mem_append]
        tauto
      · rw [regionL_append_eq] at hi
        rcases hi with hi | hi
        · obtain ⟨q, hq, hqi⟩ := hi
          rcases hnext q hq with h | h | h
          · exact (hR i ⟨q, by simp only [gkLinR, List.flatten_cons, List.mem_append]; cases r <;>
              simp_all [gkLinR], hqi⟩).imp_right Or.inl
          · exact (hR i ⟨q, by simp only [List.flatten_cons, List.mem_append]; tauto, hqi⟩).imp_right Or.inl
          · exact Or.inr (Or.inr ⟨rfl, ⟨q, h, hqi⟩⟩)
        · exact (hR i (regionL_sub (fun q hq => by simp only [List.flatten_cons, List.mem_append]; tauto)
            hi)).imp_right Or.inl
  | _ + 1, _, _, _, _, [], _, _, h1, _, _, _ => by simp at h1
  | _ + 1, _, _, _, _, _ :: _, [], _, _, h2, _, _ => by simp at h2
  | _ + 1, _, _, _, _, _ :: _, _ :: _, [], _, _, h3, _ => by simp at h3

end Runs

/-! ## Layers on an accepting run -/

section Run
variable {depth : ℕ} {S : KeccakState} {xs : List E} {rr : E × List E × List E} {sF : Fs}

/-- **Layer `j`'s step on an accepting run.** -/
theorem gk_layerOk (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs rr sF) {j : ℕ} (hj : j < (depth - 1) / 2) :
    (gkD S xs (depth % 2) (j + 1 - depth % 2)).Ok (gkSl S xs (depth % 2) (j + 1 - depth % 2)).1
        (gkSl S xs (depth % 2) (j + 1 - depth % 2)).2.1 2 ∧
      (gkSl S xs (depth % 2) (j + 1 - depth % 2)).1.pend = [] ∧
      (gkSl S xs (depth % 2) (j + 1 - depth % 2)).2.1.point.length = 2 * j + 2 - depth % 2 ∧
      (gkSl S xs (depth % 2) (j + 1 - depth % 2)).2.1.values.length = 3 := by
  obtain ⟨-, -, -, hsteps, -, -, -, -⟩ := gk_walk hrun
  have hk2 : j + 1 - depth % 2 < depth / 2 := by omega
  have hpl := gkSl_point_len (gkSl0_point_len S xs (depth % 2) (by omega))
    (fun i hi => (hsteps i hi).1) (j + 1 - depth % 2) hk2.le
  exact ⟨(hsteps _ hk2).1, (gkSl_inv S xs (depth % 2) _).2 (by omega), by rw [hpl]; omega,
    (gkSl_inv S xs (depth % 2) _).1⟩

/-- **Layers `j0 .. j0 + r - 1` complete with their demands** on an accepting run. -/
theorem gkKids_dem (hfit : Lift.RunsFit fs cert)
    (hinj : ∀ f fn, coreProgram.find? f = some fn → ∀ p r rs p' r' rs', Atom.frameAddr p (r :: rs) ∈ Lift.blockAtoms fn.body → Atom.frameAddr p' (r' :: rs') ∈ Lift.blockAtoms fn.body → ∀ (k : ℕ) (hk : k < (r :: rs).length) (k' : ℕ) (hk' : k' < (r' :: rs').length), cert f r + k = cert f r' + k' → (r :: rs)[k] = (r' :: rs')[k'])
    (κ : ℕ) (hd : depth ≤ 32)
    (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs rr sF) (eL eR eP ec et0 : ℕ) (gmu tabs stream : E) :
    ∀ r j0, j0 + r ≤ (depth - 1) / 2 → KidsDemO fs cert κ (fun _ _ => True)
      (gkKids S xs (depth % 2) eL eR eP ec et0 gmu tabs stream j0 r) (glHBs fs (depth % 2) j0 r)
  | 0, _, _ => trivial
  | r + 1, j0, h => by
    refine ⟨fun _ ps os ds => ?_, gkKids_dem hfit hinj κ hd hrun eL eR eP ec et0 gmu tabs stream r (j0 + 1) (by omega)⟩
    obtain ⟨hok, hpend, hplen, hvlen⟩ := gk_layerOk hrun (j := j0) (by omega)
    exact gkr_layer_completeAtDem hfit hinj κ (by omega) (by omega) hok hpend hplen hvlen _ eL eR eP _ _ gmu tabs stream

theorem kidsOBound_gkKids (eL eR eP ec et0 : ℕ) (gmu tabs stream : E) (o : ℕ) :
    ∀ r j0, kidsOBound fs (gkKids S xs o eL eR eP ec et0 gmu tabs stream j0 r) (glHBs fs o j0 r) =
      (glHBs fs o j0 r).sum
  | 0, _ => rfl
  | r + 1, j0 => by
    simp only [gkKids, glHBs, kidsOBound, gkKid, ↓reduceIte, List.headD_cons, List.tail_cons, List.sum_cons]
    rw [kidsOBound_gkKids eL eR eP ec et0 gmu tabs stream o r (j0 + 1)]

end Run

theorem length_gkKids {S : KeccakState} {xs : List E} {o : ℕ} (eL eR eP ec et0 : ℕ) (gmu tabs stream : E) :
    ∀ r j0, (gkKids S xs o eL eR eP ec et0 gmu tabs stream j0 r).length = r
  | 0, _ => rfl
  | r + 1, j0 => by rw [gkKids, List.length_cons, length_gkKids eL eR eP ec et0 gmu tabs stream r (j0 + 1)]

theorem prevT_cons (et0 : ℕ) (q : List E × Main.Layout) {po : List (List E × Main.Layout)} (h : po ≠ []) :
    prevT et0 (q :: po) = prevT et0 po := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h
  simp only [prevT, List.getLast?_cons_cons]

theorem gkLinS_add {S : KeccakState} {xs : List E} {o : ℕ} (eL eP ec : ℕ) :
    ∀ r s j0, gkLinS S xs o eL eP ec j0 (r + s) = gkLinS S xs o eL eP ec j0 r ++ gkLinS S xs o eL eP ec (j0 + r) s
  | 0, s, j0 => by simp [gkLinS]
  | r + 1, s, j0 => by
    rw [show r + 1 + s = (r + s) + 1 by omega, gkLinS, gkLinS, gkLinS_add eL eP ec r s (j0 + 1),
      List.append_assoc, show j0 + 1 + r = j0 + (r + 1) by omega]

theorem gkLinR_add {S : KeccakState} {xs : List E} {o : ℕ} (eL eP ec et : ℕ) (j0 r s : ℕ) :
    gkLinR S xs o eL eP ec et j0 (r + 1 + s) =
      gkLinR S xs o eL eP ec et j0 (r + 1) ++ gkLinS S xs o eL eP ec (j0 + (r + 1)) s := by
  rw [show r + 1 + s = (r + s) + 1 by omega, gkLinR, gkLinR, gkLinS_add, List.append_assoc,
    show j0 + 1 + r = j0 + (r + 1) by omega]

/-- **The last layer's run and next slot**: its returned run, and its demand the next slot naming it. -/
theorem gkKids_last {S : KeccakState} {xs : List E} {o : ℕ} (ho : o < 2) (eL eR eP ec et0 : ℕ)
    (gmu tabs stream : E) (x : ℕ) :
    ∀ (r j0 : ℕ) (pre : List ℕ) (po : List (List E × Main.Layout)) (pd : List Main.Layout) (fps : List ℕ)
      (outs : List (List E × Main.Layout)) (dems : List Main.Layout),
      OutsOk (atAllO pre po pd (gkKids S xs o eL eR eP ec et0 gmu tabs stream j0 (r + 1)) fps outs dems) outs →
      fps.length = r + 1 → outs.length = r + 1 → dems.length = r + 1 →
      (prevT x outs, cellsList (gkNext S xs o (j0 + r))) ∈
          takenOuts (atAllO pre po pd (gkKids S xs o eL eR eP ec et0 gmu tabs stream j0 (r + 1)) fps outs dems) outs ∧
        gkSlotE S xs o (j0 + r + 1) eL ec (prevT x outs) ∈ dems.flatten
  | r, j0, pre, po, pd, p :: fps, o1 :: outs, d :: dems, h, h1, h2, h3 => by
    obtain ⟨-, ts, wss, -, hL, hD⟩ := gOut_one (S := S) (xs := xs) ho (h.1 rfl)
    simp only [List.range_one, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Nat.add_zero] at hL hD
    obtain ⟨rs, L1⟩ := o1
    simp only at hL hD
    subst hL hD
    cases r with
    | zero =>
      obtain rfl : outs = [] := List.length_eq_zero_iff.mp (by simpa using h2)
      refine ⟨by simp [prevT, atAllO, takenOuts, gkKids, KidO.at, gkKid], ?_⟩
      simp only [prevT, List.getLast?_singleton, Option.map_some, Option.getD_some, List.flatten_cons,
        gkDem_split, Nat.add_zero]
      simp
    | succ r =>
      have hne : outs ≠ [] := by rintro rfl; simp at h2
      obtain ⟨ih1, ih2⟩ := gkKids_last ho eL eR eP ec et0 gmu tabs stream x r (j0 + 1) _ _ _ fps outs dems
        h.2 (by simpa using h1) (by simpa using h2) (by simpa using h3)
      rw [prevT_cons x _ hne]
      rw [show j0 + 1 + r = j0 + (r + 1) by omega] at ih1 ih2
      exact ⟨List.mem_append_right _ ih1, List.mem_append_right _ ih2⟩
  | _, _, _, _, _, [], _, _, _, h1, _, _ => by simp at h1
  | _, _, _, _, _, _ :: _, [], _, _, _, h2, _ => by simp at h2
  | _, _, _, _, _, _ :: _, _ :: _, [], _, _, _, h3 => by simp at h3

/-- **A run of layers' last run and next slot**: the last returned run, the next slot naming it in
the demand. -/
theorem gOut_last {S : KeccakState} {xs : List E} {o j0 r eL eR ec : ℕ} {L D : Main.Layout}
    (h : GOut S xs o j0 (r + 1) eL eR ec L D) :
    ∃ t, L.getLast? = some (t, cellsList (gkNext S xs o (j0 + r))) ∧ gkSlotE S xs o (j0 + r + 1) eL ec t ∈ D := by
  obtain ⟨ts, wss, -, rfl, rfl⟩ := h
  refine ⟨ts r, ?_, ?_⟩
  · rw [List.range_succ, List.map_append, List.getLast?_append]
    simp
  · refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr (by omega), ?_⟩
    rw [gkDem_split]
    simp

/-- **The layers' calls match them**: call `p` of layer `j0 + p` on its arguments, entered,
returning nothing. -/
theorem gkKids_calls {S : KeccakState} {xs : List E} {o : ℕ} {σ : Val} (eL eR eP ec et0 : ℕ) (gmu tabs stream : E) :
    ∀ (r j0 : ℕ) (g : ℕ → Call) (pre : List ℕ) (po : List (List E × Main.Layout)) (pd : List Main.Layout)
      (fps : List ℕ) (outs : List (List E × Main.Layout)) (dems : List Main.Layout),
      fps.length = r → outs.length = r → dems.length = r → (∀ x ∈ outs, x.1 = []) →
      (∀ p < r, (g p).f = glLayerName ((j0 + p) % 4) o ∧ (g p).taken = true ∧ (g p).rets = [] ∧
        (g p).args.map σ = [ofK (addressOfIndex eL), ofK (addressOfIndex eR), ofK (addressOfIndex eP),
          gen ^ ((j0 + p) / 4), gen ^ (j0 + p), gen ^ (2 - o), gmu, tabs, stream]) →
      CallsMatch σ ((List.range r).map g)
        (atAllO pre po pd (gkKids S xs o eL eR eP ec et0 gmu tabs stream j0 r) fps outs dems) outs
  | 0, _, _, _, _, _, fps, outs, dems, h1, h2, h3, _, _ => by
    obtain rfl := List.length_eq_zero_iff.mp h1
    obtain rfl := List.length_eq_zero_iff.mp h2
    obtain rfl := List.length_eq_zero_iff.mp h3
    trivial
  | r + 1, j0, g, pre, po, pd, p :: fps, o1 :: outs, d :: dems, h1, h2, h3, ho, hg => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    obtain ⟨gf, gt, gr, ga⟩ := hg 0 (by omega)
    refine ⟨gf, gt, fun _ => ⟨by simpa [KidO.at, gkKid] using ga, by rw [gr, ho o1 List.mem_cons_self]; rfl⟩, ?_⟩
    refine gkKids_calls eL eR eP ec et0 gmu tabs stream r (j0 + 1) (g ∘ Nat.succ) _ _ _ fps outs dems
      (by simpa using h1) (by simpa using h2) (by simpa using h3)
      (fun x hx => ho x (List.mem_cons_of_mem _ hx)) fun q hq => ?_
    have := hg (q + 1) (by omega)
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    rw [show j0 + 1 + q = j0 + (q + 1) by omega]
    exact this
  | _ + 1, _, _, _, _, _, [], _, _, h1, _, _, _, _ => by simp at h1
  | _ + 1, _, _, _, _, _, _ :: _, [], _, _, h2, _, _, _ => by simp at h2
  | _ + 1, _, _, _, _, _, _ :: _, _ :: _, [], _, _, h3, _, _ => by simp at h3

end
end LeanVM.Guest.Functions.Tables
