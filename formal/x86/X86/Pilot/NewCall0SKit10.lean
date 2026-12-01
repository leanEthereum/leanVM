module

public import X86.Pilot.NewCall0SKit9
public import X86.Pilot.NewCall0SLemmas

/-!
# `__aggregate_with`'s witness task (`New_call`): the layers' pushes' recurrences and counts

The layer tree's node lengths (`tcur_length`, `tkids_len`), the pushes' recurrences (`hsSib_succ`, `hsDig_succ`,
`hsCs_succ`) and the streams' counts through the layers (`fit_stL`): room for every push of a layer (`fit_sib`,
`fit_dig`, `fit_cs`).
-/

namespace X86.Pilot.NewCall0SKit10

open X86 X86.Sym X86.Pilot.ADCallees X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XPacked X86.Pilot.NewCall0SModel
  X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SLemmas X86.Pilot.NewCall0SKit9

@[expose] public section

theorem tcur_length (d : DataMem) (T : BitVec 64) (l : Nat) {lf : List UInt8} (h : lf.length = 16) (n : Nat) :
    (tcur d T l lf n).length = 16 := by
  cases n with
  | zero =>
    simp only [tcur, List.range_zero, List.foldl_nil]
    exact h
  | succ n =>
    rw [tcur, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact thB_len _

theorem tkids_len {d : DataMem} {T : BitVec 64} {l z : Nat} {cur : List UInt8} (h : cur.length = 16) :
    (tkids d T l cur z).1.length = 16 ∧ (tkids d T l cur z).2.length = 16 := by
  unfold tkids
  split <;> exact ⟨by simp [h, bytesOf], by simp [h, bytesOf]⟩

theorem hsSib_succ (d : DataMem) (T : BitVec 64) (l : Nat) (lf : List UInt8) (n : Nat) (hs : List Strm) :
    hsSib d T l lf (n + 1) hs = hPush (hsSib d T l lf n hs) (nm "siblings")
      [v16 (tkids d T l (tcur d T l lf n) n).1, v16 (tkids d T l (tcur d T l lf n) n).2] := by
  simp only [hsSib, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

section
variable [XHostV]

theorem hsDig_succ (d : DataMem) (T : BitVec 64) (l : Nat) (e : List UInt8) (g : Nat) (hs : List Strm) :
    hsDig d T l e (g + 1) hs = hPush (hsDig d T l e g hs) (nm "digits") [(digS d e).getD g 0] := by
  simp only [hsDig, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

omit [XHostV] in
theorem hsCs_succ (d : DataMem) (T : BitVec 64) (l c : Nat) (hs : List Strm) :
    hsCs d T l (c + 1) hs = hPush (hsCs d T l c hs) (nm "chain_starts") [word128 d (wA T l c)] := by
  simp only [hsCs, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem fit_hsDig (d : DataMem) (T : BitVec 64) (l : Nat) (e : List UInt8) {n g : Nat} {hs : List Strm}
    (h : Fit (n + g + 1) hs) : Fit n (hsDig d T l e g hs) :=
  fit_fold (fun _ => nm "digits") (fun g => [(digS d e).getD g 0]) g (fit_push h _ _)

omit [XHostV] in
theorem fit_hsCs (d : DataMem) (T : BitVec 64) (l : Nat) {n c : Nat} {hs : List Strm} (h : Fit (n + c) hs) :
    Fit n (hsCs d T l c hs) :=
  fit_fold (fun _ => nm "chain_starts") (fun c => [word128 d (wA T l c)]) c h

omit [XHostV] in
theorem fit_hsSib (d : DataMem) (T : BitVec 64) (l : Nat) (lf : List UInt8) {n k : Nat} {hs : List Strm}
    (h : Fit (n + k) hs) : Fit n (hsSib d T l lf k hs) :=
  fit_fold (fun _ => nm "siblings")
    (fun z => [v16 (tkids d T l (tcur d T l lf z) z).1, v16 (tkids d T l (tcur d T l lf z) z).2]) k h

theorem fit_hsLay (d : DataMem) (T : BitVec 64) (l : Nat) (e lf : List UInt8) {n : Nat} {hs : List Strm}
    (h : Fit (n + 97) hs) : Fit n (hsLay d T l e lf hs) := by
  have hl : hL l ≤ 10 := by unfold hL; split <;> omega
  exact fit_hsSib d T l lf (fit_hsCs d T l (n := n + hL l) (c := 64) (fit_hsDig d T l e (n := n + hL l + 64)
    (g := 22) (fit_mono h (by omega))))

theorem fit_stL (d : DataMem) (T : BitVec 64) : ∀ l, l ≤ 10 → Fit (2000 - 100 * l) ((stL d T l).getD ([], [])).2
  | 0, _ => by
    simp only [stL, List.range_zero, List.foldl_nil, Option.getD_some]
    exact fit_hsF d T 24 (fit_hsSec d T (by decide))
  | l + 1, hl => by
    have ih := fit_stL d T l (by omega)
    rw [stL_succ]
    cases h : stL d T l with
    | none => exact fit_nil (by omega)
    | some s =>
      obtain ⟨sg, hs⟩ := s
      rw [h] at ih
      simp only [Option.getD_some] at ih
      simp only [layS]
      split
      · exact fit_hsLay d T l _ _ (fit_mono ih (by omega))
      · exact fit_nil (by omega)

/-- Room for a sibling push. -/
theorem fit_sib (m : MachineData) (i : Nat) {l z : Nat} (hl : l < 3) (hz : z ≤ 10) :
    Fit 1 (hsT m i l (z - 1)) :=
  fit_hsSib _ _ _ _ (n := 1) (k := z - 1) (fit_hsCs _ _ _ (n := 1 + (z - 1)) (c := 64)
    (fit_hsDig _ _ _ _ (n := 1 + (z - 1) + 64) (g := 22) (fit_mono (fit_stL m.dmem (sT m i) l (by omega))
      (by omega))))

/-- Room for a digit push. -/
theorem fit_dig (m : MachineData) (i : Nat) {l g : Nat} (hl : l < 3) (hg : g < 22) :
    Fit 1 (hsDig m.dmem (sT m i) l (enL m i l) g (hsOf m i l)) :=
  fit_hsDig _ _ _ _ (fit_mono (fit_stL m.dmem (sT m i) l (by omega)) (by omega))

/-- Room for the counter's push. -/
theorem fit_ctr (m : MachineData) (i : Nat) {l : Nat} (hl : l < 3) : Fit 1 (hsOf m i l) :=
  fit_mono (fit_stL m.dmem (sT m i) l (by omega)) (by omega)

/-- Room for a chain value's push. -/
theorem fit_cs (m : MachineData) (i : Nat) {l c : Nat} (hl : l < 3) (hc : c < 64) : Fit 1 (hsC m i l c) :=
  fit_hsCs _ _ _ (n := 1) (c := c) (fit_hsDig _ _ _ _ (n := 1 + c) (g := 22)
    (fit_mono (fit_stL m.dmem (sT m i) l (by omega)) (by omega)))

end

end

end X86.Pilot.NewCall0SKit10
