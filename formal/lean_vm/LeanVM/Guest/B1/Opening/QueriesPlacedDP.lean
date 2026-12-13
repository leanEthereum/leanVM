/-
  LeanVM.Guest.B1.Opening.QueriesPlacedDP

  `opening_queries` complete, placed, popping its positions' entries by a tree of exactly its
  words (`CompleteAtEP`), from the call's honest data in the caller's words.
-/

module

import LeanVM.Guest.B1.Opening.QueriesPlacedP3
import LeanVM.Guest.B1.Bits.QueryWindowsAt
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Opening.QueriesPlaced1
public import LeanVM.Guest.B1.Opening.QueriesPlacedD1
import LeanVM.Guest.B1.Opening.QueriesPlaced5
import LeanVM.Guest.B1.Opening.QueriesPlaced2
import LeanVM.Guest.B1.Main.CompleteP
import LeanVM.Guest.B1.Opening.WalkPath

/-!
# `opening_queries`, `CompleteAtEP`

The function's own words are its links and its paths' runs: `links[0] = 0`,
`links[j + 1]` the address of position `j`'s run, and at that address the run's cells (`runV`).
The runs lie in the frames that walk them: an iteration's of the loop, or `opening_first`'s.

* `oqOwnL`: that layout, from the links' base and the runs' addresses; `oqOwn_mem`: what a memory
  holding it holds; `oqOwn_within`, `oqOwn_disj`: it lies in the tree, its entries apart;
* `posOk_base`: position `j` at the honest data (`PosOk`), its link's cells `links[j]` and
  `links[j + 1]`, loading from the caller's words, the links and the run before it;
  `PosOk.shift`: the link `links·g^e`;
* `oqMain0_completeAtEP`, `oqMain1_completeAtEP`: the function deeper and at level 0.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

variable {rd : Reader}

theorem regionL_nil (i : ℕ) : ¬ RegionL [] i := by simp [RegionL]

/-! ## The function's own words -/

/-- A run's cells. -/
def oqL (s : Oq) : ℕ := 4 * s.pd + oqNpw s + 4

/-- Path `j`'s mark deeper, `odd = 0`: `g^j`. -/
theorem oqMark_zero (j : ℕ) : oqMark 0 j = gen ^ j := by
  rw [oqMark, ite_neg' (by omega), Nat.sub_zero]

/-- A level-0 iteration's first path's mark: `g^i·g^i`. -/
theorem oqMark_pair (odd i : ℕ) : oqMark odd (odd + 2 * i) = gen ^ i * gen ^ i := by
  rw [oqMark, ite_neg' (by omega), ← pow_add]
  congr 1
  omega

/-- A level-0 iteration's second path's mark: `g^i·g^i·g`. -/
theorem oqMark_pair1 (odd i : ℕ) : oqMark odd (odd + 2 * i + 1) = gen ^ i * gen ^ i * gen := by
  rw [oqMark, ite_neg' (by omega), ← pow_add, ← pow_succ]
  congr 1
  omega

/-- The links' words: `0`, then the address of each position's run. -/
def oqLinkVals (D : ℕ) (ra : ℕ → ℕ) : List E :=
  0 :: (List.range D).map fun j ↦ ofK (Parameters.addressOfIndex (ra j))

/-- A run's words, its fold the row's. -/
def oqRunVals (s : Oq) (cd : ℕ) (rounds : List FoldRound) (w : QW) : List E :=
  (List.range (oqL s)).map (runV s.pd cd w (qwFold s.base rounds w))

/-- **The function's own words**: the links at `lb`, and position `j`'s run at `ra j`. -/
def oqOwnL (s : Oq) (cd : ℕ) (rounds : List FoldRound) (lb D : ℕ) (ra : ℕ → ℕ) (W : ℕ → QW) :
    Main.Layout :=
  (lb, oqLinkVals D ra) :: (List.range D).map fun j ↦ (ra j, oqRunVals s cd rounds (W j))

variable {s : Oq} {cd lb D : ℕ} {rounds : List FoldRound} {ra : ℕ → ℕ} {W : ℕ → QW}

/-- **A memory holding the function's own words** holds the links and the runs. -/
theorem oqOwn_mem (h : MemL rd (oqOwnL s cd rounds lb D ra W)) :
    LoadHolds rd (ofK (Parameters.addressOfIndex lb)) 0 0 ∧
      (∀ j < D, LoadHolds rd (ofK (Parameters.addressOfIndex lb)) (j + 1)
        (ofK (Parameters.addressOfIndex (ra j)))) ∧
      ∀ j < D, RunAt rd (ofK (Parameters.addressOfIndex (ra j))) s.pd cd (W j)
        (qwFold s.base rounds (W j)) := by
  have hl := h (lb, oqLinkVals D ra) List.mem_cons_self
  refine ⟨hl 0 (by simp [oqLinkVals]), fun j hj ↦ ?_, fun j hj off ho ↦ ?_⟩
  · have := hl (j + 1) (by simp [oqLinkVals]; omega)
    simpa [oqLinkVals] using this
  · have hr := h (ra j, oqRunVals s cd rounds (W j))
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
    have ho' : off < oqL s := ho
    have := hr off (by simpa [oqRunVals] using ho')
    simpa [oqRunVals] using this

/-- The own words lie in the tree. -/
theorem oqOwn_within {fp n : ℕ} (hl : fp ≤ lb) (hle : lb + (D + 1) ≤ fp + n)
    (hr : ∀ j < D, fp ≤ ra j ∧ ra j + oqL s ≤ fp + n) :
    Within (oqOwnL s cd rounds lb D ra W) fp n := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · simp only [oqLinkVals, List.length_cons, List.length_map, List.length_range]
    omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    simp only [oqRunVals, List.length_map, List.length_range]
    exact hr j (List.mem_range.mp hj)

/-- The own words are apart: the links before every run, the runs apart. -/
theorem oqOwn_disj (hlr : ∀ j < D, lb + (D + 1) ≤ ra j)
    (hrr : ∀ j j', j < j' → j' < D → ra j + oqL s ≤ ra j' ∨ ra j' + oqL s ≤ ra j) :
    DisjL (oqOwnL s cd rounds lb D ra W) := by
  refine List.pairwise_cons.mpr ⟨fun q hq ↦ ?_, List.pairwise_map.mpr ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    refine Or.inl ?_
    simp only [oqLinkVals, List.length_cons, List.length_map, List.length_range]
    exact hlr j (List.mem_range.mp hj)
  · refine List.Pairwise.imp_of_mem (fun {j j'} hj hj' hlt ↦ ?_) List.pairwise_lt_range
    simp only [oqRunVals, List.length_map, List.length_range]
    exact hrr j j' hlt (List.mem_range.mp hj')

/-! ## A position at the call's data -/

section Pos

variable {R : ℕ → Prop} {n : ℕ} {queries tabs cap flags link : E} {lo : ℕ}
  {slot tie : ℕ} {mk : E} {w pw : QW} {rav prev bp : E}

/-- **A position whose link is `link·g^e`.** -/
theorem PosOk.shift {e : ℕ}
    (H : PosOk rd R s cd n queries tabs cap flags link (e + lo) rounds slot tie mk w pw rav prev
      bp) :
    PosOk rd R s cd n queries tabs cap flags (link * gen ^ e) lo rounds slot tie mk w pw rav prev
      bp :=
  { H with
    lprev := (loadHolds_mul_gen_pow rd link e lo prev).mpr H.lprev
    lra := (loadHolds_mul_gen_pow rd link e (lo + 1) rav).mpr H.lra
    rl := ⟨inR_mul_gen H.rl.1, inR_mul_gen H.rl.2⟩ }

/-- A position whose link's cell is `e + lo`. -/
theorem PosOk.shiftAt {e k : ℕ}
    (H : PosOk rd R s cd n queries tabs cap flags link k rounds slot tie mk w pw rav prev bp)
    (hk : k = e + lo) :
    PosOk rd R s cd n queries tabs cap flags (link * gen ^ e) lo rounds slot tie mk w pw rav prev
      bp := by
  subst hk; exact H.shift

end Pos

/-- **Position `j` at the call's data**: its record, marked `oqMark odd j`, its windows, its cap
leaf and flag in the caller's words; its link's cells `links[j]`, `links[j + 1]` and its run in
the function's own; its tie from the opening's facts. It loads from the caller's words, the links
and the run before it. -/
theorem posOk_base {Lin : Main.Layout} {n S odd : ℕ} {ecap eflags ecoefs equeries etabs : ℕ}
    {slot tie qs eb : ℕ → ℕ} {rows : ℕ → List K}
    {sibs : ℕ → List Digest256}
    (hst : OqStatic s cd n slot tie qs rows sibs D)
    (hreg : OqLinReg (RegionL Lin) s cd ecap eflags ecoefs equeries etabs slot tie qs eb D)
    (hm : OqLinMem rd s cd (ofK (Parameters.addressOfIndex ecap))
      (ofK (Parameters.addressOfIndex eflags)) (ofK (Parameters.addressOfIndex ecoefs))
      (ofK (Parameters.addressOfIndex equeries)) (ofK (Parameters.addressOfIndex etabs)) rounds
      slot tie qs rows sibs eb odd D)
    (hl0 : LoadHolds rd (ofK (Parameters.addressOfIndex lb)) 0 0)
    (hlj : ∀ j < D, LoadHolds rd (ofK (Parameters.addressOfIndex lb)) (j + 1)
      (ofK (Parameters.addressOfIndex (ra j))))
    (hrun : ∀ j < D, RunAt rd (ofK (Parameters.addressOfIndex (ra j))) s.pd cd
      (oqQW qs rows sibs j) (qwFold s.base rounds (oqQW qs rows sibs j)))
    (hDS : D + 1 ≤ S) {j : ℕ} (hj : j < D) :
    PosOk rd (fun i ↦ RegionL Lin i ∨ (lb ≤ i ∧ i < lb + S) ∨
        (1 ≤ j ∧ ra (j - 1) ≤ i ∧ i < ra (j - 1) + oqL s))
      s cd n (ofK (Parameters.addressOfIndex equeries)) (ofK (Parameters.addressOfIndex etabs))
      (ofK (Parameters.addressOfIndex ecap)) (ofK (Parameters.addressOfIndex eflags))
      (ofK (Parameters.addressOfIndex lb)) j rounds (slot j) (tie j) (oqMark odd j)
      (oqQW qs rows sibs j)
      (oqQW qs rows sibs (j - 1)) (ofK (Parameters.addressOfIndex (ra j)))
      (if j = 0 then 0 else ofK (Parameters.addressOfIndex (ra (j - 1))))
      (ofK (Parameters.addressOfIndex (eb j))) := by
  obtain ⟨hs1, ht0, hts⟩ := hst
  obtain ⟨hsl, hq, -, hsib⟩ := hs1 j hj
  obtain ⟨hR, hsplit, hrec⟩ := hm
  obtain ⟨mpos, mwp, mwins, mmark, mfold, mcap⟩ := hrec j hj
  obtain ⟨rco, rtab, rrec⟩ := hreg
  obtain ⟨r0, r1, r2, r3, rwin, rcap⟩ := rrec j hj
  have hwn : ∀ i, i ≤ oqNpw s → i < qwN (s.pd + cd) cd := fun i hi ↦ by
    rw [qwN, qwNp_add]
    exact Nat.lt_succ_of_le hi
  have inl : ∀ {i : ℕ}, RegionL Lin i → RegionL Lin i ∨ (lb ≤ i ∧ i < lb + S) ∨
      (1 ≤ j ∧ ra (j - 1) ≤ i ∧ i < ra (j - 1) + oqL s) := Or.inl
  refine
    { slot_lt := hsl, q_lt := hq, sibs_len := hsib, pos := mpos, wptr := mwp
      wins := fun i hi ↦ mwins i (hwn i hi), mark := mmark, fold := mfold
      lprev := ?_, lra := hlj j hj, run := hrun j hj, tied := ?_, split := hsplit
      rq := ?_, rw := fun i hi ↦ inR_ofK (inl (rwin i (hwn i hi)))
      rl := ⟨inR_ofK (Or.inr (Or.inl ⟨by omega, by omega⟩)),
        inR_ofK (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
      rc := fun ht ↦ ⟨inR_ofK (inl (rcap ht).1), inR_ofK (inl ((rcap ht).2 0 (by omega))),
        inR_ofK (inl ((rcap ht).2 1 (by omega)))⟩
      rp := ?_, rt := fun e he ↦ inR_ofK (inl (by rw [← Nat.add_assoc]; exact rtab e he)) }
  · rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [ite_pos' rfl]; exact hl0
    · rw [ite_neg' (by omega)]
      have := hlj (j - 1) (by omega)
      rwa [show j - 1 + 1 = j by omega] at this
  · rcases Nat.eq_zero_or_pos j with rfl | hpos
    · exact Or.inl ⟨ht0 hj, by rw [ite_pos' rfl], mcap (by rw [ht0 hj]; omega)⟩
    · have hpq := (hs1 (j - 1) (by omega)).2.1
      have hrp := hrun (j - 1) (by omega)
      rw [ite_neg' (by omega)]
      have ht := hts (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at ht
      rcases ht with ⟨h1, hlt⟩ | ⟨t, ht, h2, htd⟩ | ⟨h3, hw⟩
      · exact Or.inr (Or.inl ⟨h1, hlt, mcap (by omega), hrp, hpq⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨t, ht, h2, hrp, htd, hpq⟩))
      · rw [← hw] at hrp
        exact Or.inr (Or.inr (Or.inr ⟨h3, hw.symm, hrp⟩))
  · rintro off (rfl | rfl | rfl | rfl)
    · exact inR_ofK (inl r0)
    · exact inR_ofK (inl r1)
    · exact inR_ofK (inl r2)
    · exact inR_ofK (inl r3)
  · intro ht off ho
    have hpos : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · rw [ht0 hj] at ht; omega
      · exact hpos
    rw [ite_neg' (by omega)]
    exact inR_ofK (Or.inr (Or.inr ⟨hpos, by omega, by
      show ra (j - 1) + off < ra (j - 1) + (4 * s.pd + oqNpw s + 4); omega⟩))

/-! ## The function, deeper -/

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem mem_blockAtoms_of_mem {a : Atom} {ss : List Stmt} (h : Stmt.atom a ∈ ss) :
    a ∈ Lift.blockAtoms ss := qw_mem_blockAtoms h

/-- A position's run, `4·pd + npw + 3` cells a body allocates from its value `d`, fits the frame. -/
private theorem oqRun_fit (hfit : Lift.RunsFit fs cert) {f : FnId} {fn : Fn}
    (hf : coreProgram.find? f = some fn) {A d : ℕ}
    (h : Atom.frameAddr (.n A) (.n d :: (.n (d + 1) ::
      (List.range (4 * s.pd + oqNpw s + 2)).map fun k ↦ V.n (A + 1 + k))) ∈ Lift.blockAtoms fn.body) :
    cert f (.n d) + oqL s ≤ fs f := by
  have := hfit f fn hf _ _ _ h
  simp only [List.length_cons, List.length_map, List.length_range] at this
  show _ + (4 * s.pd + oqNpw s + 4) ≤ _
  omega

/-- The level-0 loop's first run. -/
private theorem oqLoop1_runA {loop : FnId} {fl : Fn} {rows : List FnId}
    (hbl : fl.body = oqLoop1T s rows loop) :
    Atom.frameAddr (.n oqAa) (.n 27 :: (.n 28 ::
      (List.range (4 * s.pd + oqNpw s + 2)).map fun k ↦ V.n (oqAa + 1 + k))) ∈
      Lift.blockAtoms fl.body := by
  refine mem_blockAtoms_of_mem ?_
  rw [hbl, oqLoop1T, oqLoop1A_eq]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
    List.mem_cons_self))

/-- The level-0 loop's second run. -/
private theorem oqLoop1_runB {loop : FnId} {fl : Fn} {rows : List FnId}
    (hbl : fl.body = oqLoop1T s rows loop) :
    Atom.frameAddr (.n (oqAb s)) (.n 29 :: (.n 30 ::
      (List.range (4 * s.pd + oqNpw s + 2)).map fun k ↦ V.n (oqAb s + 1 + k))) ∈
      Lift.blockAtoms fl.body := by
  refine mem_blockAtoms_of_mem ?_
  rw [hbl, oqLoop1T, oqLoop1A_eq]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))

/-- **`opening_queries` deeper is `CompleteAtEP`**: it pops its positions' entries in order, by a
tree of exactly its frame, its links and its loop's frames. -/
theorem oqMain0_completeAtEP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (hfit : Lift.RunsFit fs cert)
    (hs : s.RowShape) (hb0 : s.base = 0) (hpd : s.pd = 6 * oqNpw s) (hpd24 : s.pd ≤ 24)
    {name loop first : FnId} {fm fl : Fn} (hfm : coreProgram.find? name = some fm)
    (hpm : fm.params = oqMainParams) (hbm : fm.body = oqMainT s first loop)
    (hlm : coreProgram.loop name = false) (hfl : coreProgram.find? loop = some fl)
    (hpl : fl.params = oqLoopParams) (hbl : fl.body = oqLoop0T s loop)
    (hlp : coreProgram.loop loop = true) {κ : ℕ} {Lin : Main.Layout} {N n : ℕ}
    {ecap eflags ecoefs equeries etabs : ℕ} {oddG zeros : E} {rounds : List FoldRound}
    {slot tie qs eb : ℕ → ℕ} {rows : ℕ → List K} {sibs : ℕ → List Digest256} (hκ : 8 ≤ κ)
    (hn : n ≤ 2 ^ κ) (hcd : cd ≤ 8) (hN : 2 * N + 2 < ordG) (hrl : rounds.length = s.folds)
    (hst : OqStatic s cd n slot tie qs rows sibs N)
    (hreg : OqLinReg (RegionL Lin) s cd ecap eflags ecoefs equeries etabs slot tie qs eb N)
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin →
      OqLinMem rd s cd (ofK (Parameters.addressOfIndex ecap))
        (ofK (Parameters.addressOfIndex eflags)) (ofK (Parameters.addressOfIndex ecoefs))
        (ofK (Parameters.addressOfIndex equeries)) (ofK (Parameters.addressOfIndex etabs)) rounds
        slot tie qs rows sibs eb 0 N) :
    CompleteAtEP fs cert κ name Lin
      [ofK (Parameters.addressOfIndex ecap), ofK (Parameters.addressOfIndex eflags),
        ofK (Parameters.addressOfIndex ecoefs), ofK (Parameters.addressOfIndex equeries),
        ofK (Parameters.addressOfIndex etabs), gen ^ N, oddG, gen ^ (n - 1), zeros]
      (Returns []) (fs name + (N + 2) + (N * fs loop + fs (tailKey loop)))
      (fun _ => (List.range N).flatMap (oqPosE s slot tie (oqQW qs rows sibs))) := by
  refine CompleteAtEP.of_eq fun fp ↦ ?_
  set lb := fp + fs name with hlb
  set c0 := cert loop (.n (oqDig s oqB0 true)) with hc0
  set ra : ℕ → ℕ := fun j ↦ lb + (N + 2) + j * fs loop + c0 with hra
  set W := oqQW qs rows sibs with hW
  have hfitL : c0 + oqL s ≤ fs loop := oqRun_fit hfit hfl (A := oqA0 s) (by
    refine mem_blockAtoms_of_mem ?_
    rw [hbl, oqLoop0T, oqLoop0A_eq]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  have hmulj : ∀ j < N, (j + 1) * fs loop ≤ N * fs loop := fun j hj ↦
    Nat.mul_le_mul_right _ hj
  refine ⟨fs name + (N + 2) + (N * fs loop + fs (tailKey loop)), oqOwnL s cd rounds lb N ra W, [], [],
    ⟨rfl, rfl⟩, ?_, ?_, rfl, fun rd hl hL ↦ ?_⟩
  · rw [List.nil_append]
    refine oqOwn_within (by omega) (by omega) fun j hj ↦ ?_
    have := hmulj j hj
    rw [Nat.add_mul, Nat.one_mul] at this
    exact ⟨by simp only [hra]; omega, by simp only [hra]; omega⟩
  · rw [List.nil_append]
    refine oqOwn_disj (fun j _ ↦ by simp only [hra]; omega) fun j j' hlt _ ↦ Or.inl ?_
    have : (j + 1) * fs loop ≤ j' * fs loop := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at this
    simp only [hra]
    omega
  rw [List.nil_append, Main.memL_append] at hL
  obtain ⟨hOwn, hLin⟩ := hL
  obtain ⟨hl0, hlj, hrun⟩ := oqOwn_mem hOwn
  have hm := hmem rd hl hLin
  refine RelAtInP.dmono (D := fun _ ↦ False) ?_ (fun i hi ↦ absurd hi (regionL_nil i))
  have hbase := fun j (hj : j < N) ↦ posOk_base (S := N + 2) hst hreg hm hl0 hlj hrun (by omega) hj
  set Rj : ℕ → ℕ → Prop := fun j i ↦ RegionL Lin i ∨ (lb ≤ i ∧ i < lb + (N + 2)) ∨
    (1 ≤ j ∧ ra (j - 1) ≤ i ∧ i < ra (j - 1) + oqL s) with hRj
  have hloopN := fun hN0 : 0 < N ↦ oqLoop0_relAtInP (fs := fs) (cert := cert) (rd := rd)
    coreProgram_wf hs hb0 hpd hpd24 hfl hpl hbl hlp hl hκ hn hcd (Rj := Rj) (fp := lb + (N + 2))
    (N := N) (by omega) hN0 (links := ofK (Parameters.addressOfIndex lb)) (zeros := zeros) (slot := slot)
    (tie := tie) (W := W) (pw := fun j ↦ W (j - 1))
    (prev := fun j ↦ if j = 0 then 0 else ofK (Parameters.addressOfIndex (ra (j - 1))))
    (bp := fun j ↦ ofK (Parameters.addressOfIndex (eb j)))
    (fun j hj ↦ by
      have := (hbase j hj).shift (e := j) (lo := 0)
      rwa [oqMark_zero] at this)
    hrl (fun j hj ↦ (hst.1 j hj).2.2.1) hm.1
    (fun j _ l hl' ↦ inR_ofK (Or.inl (hreg.1 l hl')))
    (fun j i hi ↦ by
      rcases hi with hi | hi | ⟨-, h1, h2⟩
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr (Or.inl hi))
      · refine Or.inr ⟨?_, ?_⟩
        · simpa [hra, Nat.add_assoc] using h1
        · simpa [hra, oqL, Nat.add_assoc] using h2)
  refine oqMain0_relAtInP coreProgram_wf fs cert (by omega) hfm hpm hbm hlm (Rl := Rj 0)
    (by omega) hl0 ?_ ?_
  · rintro i (hi | hi | ⟨h1, -⟩)
    · exact Or.inl hi
    · exact Or.inr hi
    · omega
  by_cases hN0 : N ≠ 0
  swap
  · rw [ite_neg' hN0]
    have h0 : N = 0 := not_not.mp hN0
    subst h0
    exact ⟨by simp, rfl⟩
  rw [ite_pos' hN0]
  have hloop := hloopN (Nat.pos_of_ne_zero hN0)
  rw [pow_zero, Nat.mul_zero, Nat.add_zero] at hloop
  exact hloop

/-! ## The function, level 0 -/

/-- The cell a run's value `off` names. -/
theorem oqRun_get (s : Oq) (A d0 : ℕ) {off : ℕ} (h : off < 4 * s.pd + oqNpw s + 4) :
    (oqRun s A d0)[off]'(by rw [oqRun_length]; exact h) =
      if off = 0 then V.n d0 else if off = 1 then V.n (d0 + 1) else V.n (A + off - 1) :=
  oqRun_getElem s A d0 _

/-- **A level-0 iteration's two runs are apart**: a cell of the certificates' runs holds one value,
and the runs share no value. -/
theorem oqRuns_apart (hinj : RunsInj cert) {loop : FnId} {fl : Fn}
    (hfl : coreProgram.find? loop = some fl) {rows : List FnId}
    (hbl : fl.body = oqLoop1T s rows loop) :
    cert loop (.n 27) + oqL s ≤ cert loop (.n 29) ∨ cert loop (.n 29) + oqL s ≤ cert loop (.n 27) := by
  have hmemA := oqLoop1_runA hbl
  have hmemB := oqLoop1_runB hbl
  have hAb : oqAa + oqL s < oqAb s := by
    simp only [oqAb, oqEnd, oqTi, oqHo, oqBd, oqWp, oqIdx, oqW, oqL, oqWinLen]
    split <;> omega
  have hL : oqL s = 4 * s.pd + oqNpw s + 4 := rfl
  by_contra hno
  rw [not_or, Nat.not_le, Nat.not_le] at hno
  rcases Nat.le_total (cert loop (.n 27)) (cert loop (.n 29)) with hle | hle
  · have hk : cert loop (.n 29) - cert loop (.n 27) < 4 * s.pd + oqNpw s + 4 := by omega
    have h := hinj loop fl hfl _ _ _ _ _ _ hmemA hmemB (cert loop (.n 29) - cert loop (.n 27))
      (by simp only [List.length_cons, List.length_map, List.length_range]; omega) 0 (by simp)
      (by omega)
    have eA := oqRun_get s oqAa 27 hk
    have eB : (V.n 29 :: (.n 30 ::
        (List.range (4 * s.pd + oqNpw s + 2)).map fun k ↦ V.n (oqAb s + 1 + k)))[0] = .n 29 := rfl
    rw [eB] at h
    have h' : (oqRun s oqAa 27)[cert loop (.n 29) - cert loop (.n 27)]'(by
        rw [oqRun_length]; exact hk) = .n 29 := h
    rw [eA] at h'
    have e31 : oqAa = 31 := rfl
    have hi := congrArg V.idx h'
    split_ifs at hi <;> simp only at hi <;> omega
  · have hk : cert loop (.n 27) - cert loop (.n 29) < 4 * s.pd + oqNpw s + 4 := by omega
    have h := hinj loop fl hfl _ _ _ _ _ _ hmemA hmemB 0 (by simp)
      (cert loop (.n 27) - cert loop (.n 29))
      (by simp only [List.length_cons, List.length_map, List.length_range]; omega) (by omega)
    have eB := oqRun_get s (oqAb s) 29 hk
    have eA : (V.n 27 :: (.n 28 ::
        (List.range (4 * s.pd + oqNpw s + 2)).map fun k ↦ V.n (oqAa + 1 + k)))[0] = .n 27 := rfl
    rw [eA] at h
    have h' : V.n 27 = (oqRun s (oqAb s) 29)[cert loop (.n 27) - cert loop (.n 29)]'(by
        rw [oqRun_length]; exact hk) := h
    rw [eB] at h'
    have e31 : oqAa = 31 := rfl
    have hi := congrArg V.idx h'
    split_ifs at hi <;> simp only at hi <;> omega

/-- **`opening_queries` at level 0 is `CompleteAtEP`**: on rows of `z` leading zeros it pops its
positions' entries, by a tree of exactly its frame, its links, `opening_first`'s and its row's
frames when the count is odd, its loop's and its rows' frames. -/
theorem oqMain1_completeAtEP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (hfit : Lift.RunsFit fs cert)
    (hinj : RunsInj cert) (hb1 : s.base = 1) (hf6 : s.folds = 6)
    (hpd : s.pd = 6 * oqNpw s) (hpd24 : s.pd ≤ 24) {name loop first : FnId} {fm fl ff : Fn}
    (hfm : coreProgram.find? name = some fm) (hpm : fm.params = oqMainParams)
    (hbm : fm.body = oqMainT s first loop) (hlm : coreProgram.loop name = false)
    (hfl : coreProgram.find? loop = some fl) (hpl : fl.params = oqLoopParams)
    (hbl : fl.body = oqLoop1T s level0RowsFns loop) (hlp : coreProgram.loop loop = true)
    (hff : coreProgram.find? first = some ff) (hpf : ff.params = oqFirstParams)
    (hbf : ff.body = oqFirstT s level0RowFns) (hlf : coreProgram.loop first = false) {κ : ℕ}
    {Lin : Main.Layout} {N n odd z : ℕ} {ecap eflags ecoefs equeries etabs : ℕ}
    {rounds : List FoldRound} {slot tie qs eb : ℕ → ℕ} {rows : ℕ → List K}
    {sibs : ℕ → List Digest256} (hκ : 8 ≤ κ) (hn : n ≤ 2 ^ κ) (hcd : cd ≤ 8) (hodd : odd ≤ 1)
    (hN : 2 * N + 2 < ordG) (hrl : rounds.length = s.folds) (hz : z < l0Zeros)
    (hzr : ∀ k < odd + 2 * N, (rows k).take z = List.replicate z 0)
    (hst : OqStatic s cd n slot tie qs rows sibs (odd + 2 * N))
    (hreg : OqLinReg (RegionL Lin) s cd ecap eflags ecoefs equeries etabs slot tie qs eb
      (odd + 2 * N))
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin →
      OqLinMem rd s cd (ofK (Parameters.addressOfIndex ecap))
        (ofK (Parameters.addressOfIndex eflags)) (ofK (Parameters.addressOfIndex ecoefs))
        (ofK (Parameters.addressOfIndex equeries)) (ofK (Parameters.addressOfIndex etabs)) rounds
        slot tie qs rows sibs eb odd (odd + 2 * N)) :
    CompleteAtEP fs cert κ name Lin
      [ofK (Parameters.addressOfIndex ecap), ofK (Parameters.addressOfIndex eflags),
        ofK (Parameters.addressOfIndex ecoefs), ofK (Parameters.addressOfIndex equeries),
        ofK (Parameters.addressOfIndex etabs), gen ^ N, gen ^ odd, gen ^ (n - 1), gen ^ z]
      (Returns [])
      (fs name + (2 * N + 2) + (odd * (fs first + fs (level0RowFns.getD z 1)) +
        (N * fs loop + fs (tailKey loop) + N * fs (level0RowsFns.getD z 1))))
      (fun _ => oqPops s z slot tie (oqQW qs rows sibs) odd N) := by
  refine CompleteAtEP.of_eq fun fp ↦ ?_
  set lb := fp + fs name with hlb
  set kb := lb + (2 * N + 2) with hkb
  set nf := fs first + fs (level0RowFns.getD z 1) with hnf
  set fl0 := kb + odd * nf with hfl0
  set cF := cert first (.n 15) with hcF
  set cA := cert loop (.n 27) with hcA
  set cB := cert loop (.n 29) with hcB
  set ra : ℕ → ℕ := fun j ↦ if j < odd then kb + cF
    else fl0 + (j - odd) / 2 * fs loop + (if (j - odd) % 2 = 0 then cA else cB) with hra
  set W := oqQW qs rows sibs with hW
  have hL : oqL s = 4 * s.pd + oqNpw s + 4 := rfl
  -- the runs fit their frames and are apart
  have hfitF : cF + oqL s ≤ fs first := oqRun_fit hfit hff (A := oqAf) (by
    refine mem_blockAtoms_of_mem ?_
    rw [hbf, oqFirstT_eq, oqFirstA_eq]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
      List.mem_cons_self)))
  have hfitA : cA + oqL s ≤ fs loop := oqRun_fit hfit hfl (oqLoop1_runA hbl)
  have hfitB : cB + oqL s ≤ fs loop := oqRun_fit hfit hfl (oqLoop1_runB hbl)
  have hAB := oqRuns_apart (s := s) hinj hfl hbl
  have hraF : odd = 1 → ra 0 = kb + cF := fun h ↦ by simp only [hra]; rw [ite_pos' (by omega)]
  have hraA : ∀ i, ra (odd + 2 * i) = fl0 + i * fs loop + cA := fun i ↦ by
    simp only [hra]
    rw [ite_neg' (by omega), show (odd + 2 * i - odd) / 2 = i by omega,
      ite_pos' (by omega)]
  have hraB : ∀ i, ra (odd + 2 * i + 1) = fl0 + i * fs loop + cB := fun i ↦ by
    simp only [hra]
    rw [ite_neg' (by omega), show (odd + 2 * i + 1 - odd) / 2 = i by omega,
      ite_neg' (by omega)]
  have hsplit : ∀ j, odd ≤ j → ∃ i e, e < 2 ∧ j = odd + 2 * i + e := fun j hj ↦
    ⟨(j - odd) / 2, (j - odd) % 2, Nat.mod_lt _ (by norm_num), by omega⟩
  have hmulj : ∀ i < N, (i + 1) * fs loop ≤ N * fs loop := fun i hi ↦ Nat.mul_le_mul_right _ hi
  set Btot := fs name + (2 * N + 2) + (odd * nf +
    (N * fs loop + fs (tailKey loop) + N * fs (level0RowsFns.getD z 1))) with hBtot
  have hraLoop : ∀ i < N, ∀ c, c + oqL s ≤ fs loop →
      fp ≤ fl0 + i * fs loop + c ∧ fl0 + i * fs loop + c + oqL s ≤ fp + Btot ∧
        lb + (odd + 2 * N + 1) ≤ fl0 + i * fs loop + c := fun i hi c hc ↦ by
    have := hmulj i hi
    rw [Nat.add_mul, Nat.one_mul] at this
    refine ⟨by omega, by omega, by omega⟩
  have hnf1 : odd = 1 → odd * nf = nf := fun h ↦ by rw [h, Nat.one_mul]
  refine ⟨Btot, oqOwnL s cd rounds lb (odd + 2 * N) ra W, [], [], ⟨rfl, rfl⟩, ?_, ?_, rfl,
    fun rd hl hL' ↦ ?_⟩
  · rw [List.nil_append]
    refine oqOwn_within (by omega) (by omega) fun j hj ↦ ?_
    rcases Nat.lt_or_ge j odd with hjo | hjo
    · obtain rfl : j = 0 := by omega
      rw [hraF (by omega)]
      have := hnf1 (by omega)
      exact ⟨by omega, by omega⟩
    · obtain ⟨i, e, he, rfl⟩ := hsplit j hjo
      interval_cases e
      · rw [Nat.add_zero, hraA]
        exact ⟨(hraLoop i (by omega) cA hfitA).1, (hraLoop i (by omega) cA hfitA).2.1⟩
      · rw [hraB]
        exact ⟨(hraLoop i (by omega) cB hfitB).1, (hraLoop i (by omega) cB hfitB).2.1⟩
  · rw [List.nil_append]
    refine oqOwn_disj (fun j hj ↦ ?_) fun j j' hlt hj' ↦ ?_
    · rcases Nat.lt_or_ge j odd with hjo | hjo
      · obtain rfl : j = 0 := by omega
        rw [hraF (by omega)]
        omega
      · obtain ⟨i, e, he, rfl⟩ := hsplit j hjo
        interval_cases e
        · simp only [Nat.add_zero, hraA]; exact (hraLoop i (by omega) cA hfitA).2.2
        · rw [hraB]; exact (hraLoop i (by omega) cB hfitB).2.2
    · have hloopGe : ∀ i c, fl0 ≤ fl0 + i * fs loop + c := fun i c ↦ by omega
      rcases Nat.lt_or_ge j odd with hjo | hjo
      · -- `opening_first`'s run, before the loop's
        obtain rfl : j = 0 := by omega
        rw [hraF (by omega)]
        have := hnf1 (by omega)
        obtain ⟨i, e, he, rfl⟩ := hsplit j' (by omega)
        refine Or.inl ?_
        interval_cases e
        · rw [Nat.add_zero, hraA]; omega
        · rw [hraB]; omega
      · obtain ⟨i, e, he, rfl⟩ := hsplit j hjo
        obtain ⟨i', e', he', rfl⟩ := hsplit j' (by omega)
        rcases Nat.lt_or_ge i i' with hii | hii
        · -- an earlier iteration's run
          have hm : (i + 1) * fs loop ≤ i' * fs loop := Nat.mul_le_mul_right _ hii
          rw [Nat.add_mul, Nat.one_mul] at hm
          refine Or.inl ?_
          interval_cases e <;> interval_cases e' <;>
            simp only [Nat.add_zero, hraA, hraB] <;> omega
        · -- one iteration's two runs
          obtain rfl : i = i' := by omega
          obtain rfl : e = 0 := by omega
          obtain rfl : e' = 1 := by omega
          rw [Nat.add_zero, hraA, hraB]
          rcases hAB with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
  rw [List.nil_append, Main.memL_append] at hL'
  obtain ⟨hOwn, hLin⟩ := hL'
  obtain ⟨hl0, hlj, hrun⟩ := oqOwn_mem hOwn
  have hm := hmem rd hl hLin
  refine RelAtInP.dmono (D := fun _ ↦ False) ?_ (fun i hi ↦ absurd hi (regionL_nil i))
  have hbase := fun j (hj : j < odd + 2 * N) ↦
    posOk_base (S := 2 * N + 2) hst hreg hm hl0 hlj hrun (by omega) hj
  have h64 : rowLen s.base s.folds = 64 := by rw [rowLen, ite_pos' hb1, hf6]; rfl
  have hRc12 : ∀ l < 12, RegionL Lin (ecoefs + l) := fun l hl' ↦ hreg.1 l (by rw [hf6]; omega)
  set Links : ℕ → Prop := fun i ↦ lb ≤ i ∧ i < lb + (2 * N + 2) with hLinks
  set Df := runCells cert first kb (.n 15) (4 * s.pd + oqNpw s + 4) with hDf
  set lk := ofK (Parameters.addressOfIndex lb) with hlk
  set runA : ℕ → ℕ → Prop := fun i x ↦
    runCells cert loop (fl0 + i * fs loop) (.n 27) (4 * s.pd + oqNpw s + 4) x with hrunA
  set runB : ℕ → ℕ → Prop := fun i x ↦
    runCells cert loop (fl0 + i * fs loop) (.n 29) (4 * s.pd + oqNpw s + 4) x with hrunB
  set Rj : ℕ → ℕ → Prop := fun i x ↦ RegionL Lin x ∨ Links x ∨ (odd = 1 ∧ Df x) ∨
    (1 ≤ i ∧ (runA (i - 1) x ∨ runB (i - 1) x)) with hRj
  -- the positions of iteration `i`
  have HA : ∀ i < N, PosOk rd (Rj i) s cd n (ofK (Parameters.addressOfIndex equeries))
      (ofK (Parameters.addressOfIndex etabs)) (ofK (Parameters.addressOfIndex ecap))
      (ofK (Parameters.addressOfIndex eflags)) (lk * gen ^ odd * gen ^ i * gen ^ i) 0 rounds
      (slot (odd + 2 * i)) (tie (odd + 2 * i)) (gen ^ i * gen ^ i) (W (odd + 2 * i))
      (W (odd + 2 * i - 1))
      (ofK (Parameters.addressOfIndex (fl0 + i * fs loop + cA)))
      (if odd + 2 * i = 0 then 0 else ofK (Parameters.addressOfIndex (ra (odd + 2 * i - 1))))
      (ofK (Parameters.addressOfIndex (eb (odd + 2 * i)))) := fun i hi ↦ by
    have h := (hbase (odd + 2 * i) (by omega)).mono (R' := Rj i) (by
      rintro x (hx | hx | ⟨h1, h2, h3⟩)
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
      · rcases Nat.eq_zero_or_pos i with rfl | hpos
        · have ho : odd = 1 := by omega
          rw [show odd + 2 * 0 - 1 = 0 by omega, hraF ho] at h2 h3
          exact Or.inr (Or.inr (Or.inl ⟨ho, h2, h3⟩))
        · rw [show odd + 2 * i - 1 = odd + 2 * (i - 1) + 1 by omega, hraB] at h2 h3
          exact Or.inr (Or.inr (Or.inr ⟨hpos, Or.inr ⟨h2, h3⟩⟩)))
    rw [hraA, oqMark_pair] at h
    exact ((h.shiftAt (e := odd) (lo := i + (i + 0)) (by omega)).shift (e := i)).shift (e := i)
  have HB : ∀ i < N, PosOk rd (fun x ↦ Rj i x ∨ (runA i x ∨ runB i x)) s cd n
      (ofK (Parameters.addressOfIndex equeries)) (ofK (Parameters.addressOfIndex etabs))
      (ofK (Parameters.addressOfIndex ecap)) (ofK (Parameters.addressOfIndex eflags))
      (lk * gen ^ odd * gen ^ i * gen ^ i) 1 rounds (slot (odd + 2 * i + 1))
      (tie (odd + 2 * i + 1)) (gen ^ i * gen ^ i * gen) (W (odd + 2 * i + 1)) (W (odd + 2 * i))
      (ofK (Parameters.addressOfIndex (fl0 + i * fs loop + cB)))
      (ofK (Parameters.addressOfIndex (fl0 + i * fs loop + cA)))
      (ofK (Parameters.addressOfIndex (eb (odd + 2 * i + 1)))) := fun i hi ↦ by
    have h := (hbase (odd + 2 * i + 1) (by omega)).mono
      (R' := fun x ↦ Rj i x ∨ (runA i x ∨ runB i x)) (by
      rintro x (hx | hx | ⟨h1, h2, h3⟩)
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (Or.inl hx))
      · rw [show odd + 2 * i + 1 - 1 = odd + 2 * i by omega, hraA] at h2 h3
        exact Or.inr (Or.inl ⟨h2, h3⟩))
    rw [hraB, ite_neg' (by omega), show odd + 2 * i + 1 - 1 = odd + 2 * i by omega, hraA,
      oqMark_pair1] at h
    exact ((h.shiftAt (e := odd) (lo := i + (i + 1)) (by omega)).shift (e := i)).shift (e := i)
  have hloopN := fun hN0 : 0 < N ↦ oqLoop1_relAtInP (fs := fs) (cert := cert) (rd := rd)
    coreProgram_wf hb1 hf6 hpd hpd24 hfl hpl hbl hlp hl hκ hn hcd (Rj := Rj) (fp := fl0) (N := N)
    hz (by omega) hN0 (links := lk * gen ^ odd)
    (coefs := ofK (Parameters.addressOfIndex ecoefs)) HA HB hrl
    (fun i hi ↦ ⟨((hst.1 _ (by omega)).2.2.1).trans h64, ((hst.1 _ (by omega)).2.2.1).trans h64,
      hzr _ (by omega), hzr _ (by omega)⟩) hm.1
    (fun i _ l hl' ↦ inR_ofK (Or.inl (hRc12 l hl')))
    (fun i x hx ↦ by
      rcases hx with hx | hx | hx | ⟨-, hx⟩
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (Or.inl hx))
      · exact Or.inl (Or.inr (Or.inr (Or.inl hx)))
      · rw [Nat.add_sub_cancel] at hx
        exact Or.inr hx)
  -- `opening_first`
  have hfirst : odd = 1 → RelAtInP coreProgram fs cert rd (fun i ↦ RegionL Lin i ∨ Links i) Df kb
      nf first [ofK (Parameters.addressOfIndex ecap), ofK (Parameters.addressOfIndex eflags),
        ofK (Parameters.addressOfIndex ecoefs), ofK (Parameters.addressOfIndex equeries), lk,
        ofK (Parameters.addressOfIndex etabs), gen ^ (n - 1), gen ^ z] []
      ([("merkle_slots", [gen ^ slot 0, gen ^ tie 0])] ++ [l0RowPop z (W 0).2.1] ++
        oqSibsE s.pd (W 0).2.2) := fun ho ↦ by
    have h := (hbase 0 (by omega)).mono (R' := fun i ↦ RegionL Lin i ∨ Links i) (by
      rintro x (hx | hx | ⟨h1, -⟩)
      · exact Or.inl hx
      · exact Or.inr hx
      · omega)
    rw [hraF ho, show oqMark odd 0 = 0 by rw [ho]; rfl] at h
    exact oqFirst_relAtInP coreProgram_wf fs cert hb1 hf6 hpd hpd24 hff hpf hbf hlf hl hκ hn hcd
      hz h hrl (((hst.1 0 (by omega)).2.2.1).trans h64) (hzr 0 (by omega)) hm.1
      (fun l hl' ↦ inR_ofK (Or.inl (hRc12 l hl')))
  have hmain := oqMain1_relAtInP (rd := rd) coreProgram_wf fs cert hb1 hfm hpm hbm hlm
    (R := RegionL Lin) (Rl := Rj 0) (Df := Df) (fp := fp) (N := N) (nf := nf) (odd := odd)
    (nl := N * fs loop + fs (tailKey loop) + N * fs (level0RowsFns.getD z 1)) hodd hN
    (cap := ofK (Parameters.addressOfIndex ecap)) (flags := ofK (Parameters.addressOfIndex eflags))
    (coefs := ofK (Parameters.addressOfIndex ecoefs))
    (queries := ofK (Parameters.addressOfIndex equeries))
    (tabs := ofK (Parameters.addressOfIndex etabs)) (nLast := gen ^ (n - 1)) (zeros := gen ^ z)
    (kl := (List.range N).flatMap fun j ↦
      [("merkle_slots", [gen ^ slot (odd + 2 * j), gen ^ tie (odd + 2 * j)]),
        ("merkle_slots", [gen ^ slot (odd + 2 * j + 1), gen ^ tie (odd + 2 * j + 1)])] ++
      [l0RowPop z (W (odd + 2 * j)).2.1, l0RowPop z (W (odd + 2 * j + 1)).2.1] ++
      oqSibsE s.pd (W (odd + 2 * j)).2.2 ++ oqSibsE s.pd (W (odd + 2 * j + 1)).2.2)
    hl0 (fun i hi ↦ hi) hfirst
    (by
      rintro i (hi | hi | hi | ⟨h1, -⟩)
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
      · omega)
    (by
      by_cases hN0 : N ≠ 0
      · rw [ite_pos' hN0]
        have := hloopN (Nat.pos_of_ne_zero hN0)
        rw [pow_zero] at this
        exact this
      · rw [ite_neg' hN0]
        have h0 : N = 0 := not_not.mp hN0
        subst h0
        exact ⟨by simp, rfl⟩)
  have hpops : oqPops s z slot tie W odd N =
      (if odd = 1 then [("merkle_slots", [gen ^ slot 0, gen ^ tie 0])] ++
        [l0RowPop z (W 0).2.1] ++ oqSibsE s.pd (W 0).2.2 else []) ++
      (List.range N).flatMap fun j ↦
        [("merkle_slots", [gen ^ slot (odd + 2 * j), gen ^ tie (odd + 2 * j)]),
          ("merkle_slots", [gen ^ slot (odd + 2 * j + 1), gen ^ tie (odd + 2 * j + 1)])] ++
        [l0RowPop z (W (odd + 2 * j)).2.1, l0RowPop z (W (odd + 2 * j + 1)).2.1] ++
        oqSibsE s.pd (W (odd + 2 * j)).2.2 ++ oqSibsE s.pd (W (odd + 2 * j + 1)).2.2 := by
    rw [oqPops, ite_pos' hb1]
    rfl
  rw [hpops]
  exact hmain

end
end LeanVM.Guest.B1
