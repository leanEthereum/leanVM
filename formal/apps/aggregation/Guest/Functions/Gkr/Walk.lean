/-
  Guest.Functions.Gkr.Walk

  The specification's GKR walk read back from an accepting run of `gkrPhase`: its slots, its
  steps' words and where they lie in the stream.
-/

module

public import Guest.Functions.Gkr.SpecInv
public import Guest.Functions.Gkr.Spec
public import Guest.Functions.Gkr.InterfaceP
import Guest.Functions.Gkr.Rounds
import Mathlib.Tactic.Ring

/-!
# The walk, read back

The walk is a function of the words the phase reads (`xs`) and the state it starts from (`S`): `gkRootS`, `gkRootSt` (the two roots waiting, the state `[root, root, count]`), the odd
step's words `gkOdd` (two children a tree), the slots `gkSl S xs sh j` (sponge, state, offset)
before step `j` of two levels and its words `gkD` (`gkStepAt`: `L = 2j + sh` rounds of four words,
then four children a tree).

`gk_walk`: an accepting run of `gkrPhase depth` from `⟨S, []⟩` reads the count root nonzero,
takes the odd step at an odd depth, takes every step of two levels (`GkStepD.Ok`), each reading its
words where the last left off, and ends at the last slot (its capacity and queue), every word read.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.Transcript
open Common Common.Parameters

@[expose] public section

/-! ## A step's words in the stream -/

/-- A step's words at offset `o` of the stream: `L` rounds of four words, then the three trees'
`c` children each. -/
def gkStepAt (zs : List E) (o L c : ℕ) : GkStepD :=
  ⟨(List.range L).map fun r ↦ (zs.drop (o + 4 * r)).take 4, (zs.drop (o + 4 * L)).take c,
    (zs.drop (o + 4 * L + c)).take c, (zs.drop (o + 4 * L + 2 * c)).take c⟩

theorem tb_flatten_chunk : ∀ (cs : List (List E)) (t : List E), (∀ c ∈ cs, c.length = 4) →
    ∀ r (hr : r < cs.length), ((cs.flatten ++ t).drop (4 * r)).take 4 = cs[r]
  | c :: cs, t, h4, 0, _ => by
    simp only [List.flatten_cons, List.append_assoc, Nat.mul_zero, List.drop_zero,
      List.getElem_cons_zero]
    exact List.take_left' (h4 c (by simp))
  | c :: cs, t, h4, r + 1, hr => by
    rw [List.flatten_cons, List.append_assoc, show 4 * (r + 1) = 4 + 4 * r by ring,
      ← List.drop_drop, List.drop_left' (h4 c (by simp)), List.getElem_cons_succ]
    exact tb_flatten_chunk cs t (fun c' hc' => h4 c' (by simp [hc'])) r (by simpa using hr)

/-- **A step's words, located**: the words starting the stream at `o` are `gkStepAt`'s. -/
theorem gkStepAt_eq {zs rest : List E} {o L c : ℕ} {D : GkStepD} (hd : zs.drop o = D.xs ++ rest)
    (hl : D.cs.length = L) (h4 : ∀ x ∈ D.cs, x.length = 4) (h0 : D.ch0.length = c)
    (h1 : D.ch1.length = c) (h2 : D.ch2.length = c) :
    D = gkStepAt zs o L c ∧ rest = zs.drop (o + 4 * L + 3 * c) := by
  have hfl : D.cs.flatten.length = 4 * L := by rw [flatten_length_four h4, hl]
  have hd' : ∀ k, zs.drop (o + k) = (D.xs ++ rest).drop k := fun k => by
    rw [← hd, List.drop_drop]
  have hch : zs.drop (o + 4 * L) = D.ch0 ++ (D.ch1 ++ (D.ch2 ++ rest)) := by
    rw [hd', GkStepD.xs, List.append_assoc, List.drop_left' hfl, List.append_assoc,
      List.append_assoc]
  have hch1 : zs.drop (o + 4 * L + c) = D.ch1 ++ (D.ch2 ++ rest) := by
    rw [← List.drop_drop, hch, List.drop_left' h0]
  have hch2 : zs.drop (o + 4 * L + 2 * c) = D.ch2 ++ rest := by
    rw [show o + 4 * L + 2 * c = o + 4 * L + c + c by ring, ← List.drop_drop, hch1,
      List.drop_left' h1]
  refine ⟨?_, ?_⟩
  · obtain ⟨cs, ch0, ch1, ch2⟩ := D
    simp only at hl h4 h0 h1 h2 hch hch1 hch2 hd'
    simp only [gkStepAt, GkStepD.mk.injEq]
    refine ⟨?_, by rw [hch, List.take_left' h0], by rw [hch1, List.take_left' h1],
      by rw [hch2, List.take_left' h2]⟩
    apply List.ext_getElem (by simp [hl])
    intro r h1' h2'
    simp only [List.getElem_map, List.getElem_range]
    rw [hd' (4 * r), GkStepD.xs, List.append_assoc]
    exact (tb_flatten_chunk cs _ h4 r h1').symm
  · rw [show o + 4 * L + 3 * c = o + 4 * L + 2 * c + c by ring, ← List.drop_drop, hch2,
      List.drop_left' h2]

/-! ## The walk's slots -/

/-- The root's sponge: the start state, the two roots waiting. -/
def gkRootS (S : KeccakState) (xs : List E) : Fs :=
  ⟨S, [(xs.getD 0 0, dsObserve), (xs.getD 1 0, dsObserve)]⟩

/-- The root's state: the values `[root, root, count]`, no point. -/
def gkRootSt (xs : List E) : GkrState := ⟨[xs.getD 0 0, xs.getD 0 0, xs.getD 1 0], []⟩

/-- The odd step's words: no rounds, two children a tree. -/
def gkOdd (xs : List E) : GkStepD := gkStepAt xs 2 0 2

/-- The slot before the steps of two levels: the root, or after the odd step at an odd depth. -/
def gkSl0 (S : KeccakState) (xs : List E) (sh : ℕ) : Fs × GkrState × ℕ :=
  if sh = 1 then
    ((gkOdd xs).s' (gkRootS S xs) (gkRootSt xs) 1, (gkOdd xs).st' (gkRootS S xs) (gkRootSt xs) 1, 8)
  else (gkRootS S xs, gkRootSt xs, 2)

/-- **The walk's slots**: the sponge, the state and the stream offset before step `j` of two
levels. -/
def gkSl (S : KeccakState) (xs : List E) (sh : ℕ) : ℕ → Fs × GkrState × ℕ
  | 0 => gkSl0 S xs sh
  | j + 1 =>
    ((gkStepAt xs (gkSl S xs sh j).2.2 (2 * j + sh) 4).s' (gkSl S xs sh j).1 (gkSl S xs sh j).2.1 2,
      (gkStepAt xs (gkSl S xs sh j).2.2 (2 * j + sh) 4).st' (gkSl S xs sh j).1
        (gkSl S xs sh j).2.1 2,
      (gkSl S xs sh j).2.2 + 4 * (2 * j + sh) + 12)

/-- Step `j`'s words. -/
def gkD (S : KeccakState) (xs : List E) (sh j : ℕ) : GkStepD :=
  gkStepAt xs (gkSl S xs sh j).2.2 (2 * j + sh) 4

theorem gkSl_succ (S : KeccakState) (xs : List E) (sh j : ℕ) :
    gkSl S xs sh (j + 1) =
      ((gkD S xs sh j).s' (gkSl S xs sh j).1 (gkSl S xs sh j).2.1 2,
        (gkD S xs sh j).st' (gkSl S xs sh j).1 (gkSl S xs sh j).2.1 2,
        (gkSl S xs sh j).2.2 + 4 * (2 * j + sh) + 12) := rfl

theorem tb_gkrRun_length : ∀ (cs : List (List E)) (es : List E) (claim : E) (s : Fs),
    cs.length = es.length → (gkrRun cs es claim s).1.length = es.length
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: cs, _ :: es, _, _, h => by
    simp only [gkrRun, List.length_cons]
    rw [tb_gkrRun_length cs es _ _ (by simpa using h)]

theorem tb_gkrRun_nil_es (cs : List (List E)) (claim : E) (s : Fs) :
    gkrRun cs [] claim s = ([], claim, s) := by
  cases cs <;> rfl

/-- A step's new point: its two coordinates, then its rounds' challenges. -/
theorem gkStepD_point_length {D : GkStepD} {s : Fs} {st : GkrState} (h : D.Ok s st 2) :
    (D.st' s st 2).point.length = st.point.length + 2 := by
  show (D.ys s st 2 ++ (D.run s st).1).length = _
  rw [List.length_append, show (D.ys s st 2).length = 2 from rfl, GkStepD.run,
    tb_gkrRun_length _ _ _ _ h.1]
  ring

/-- **The pairs, read back**: `k` steps of two levels from the slot before them. -/
theorem gkrPairs_invT (S : KeccakState) (xs : List E) (sh : ℕ)
    (hp0 : (gkSl S xs sh 0).2.1.point.length = sh) :
    ∀ (k : ℕ) (stF : GkrState) (X : TSt),
      runT (gkrPairs k (gkSl S xs sh 0).2.1)
        ⟨(gkSl S xs sh 0).1, none, xs.drop (gkSl S xs sh 0).2.2, [], []⟩ = some (stF, X) →
      (∀ j < k, (gkD S xs sh j).Ok (gkSl S xs sh j).1 (gkSl S xs sh j).2.1 2 ∧
        xs.drop (gkSl S xs sh j).2.2 = (gkD S xs sh j).xs ++ xs.drop (gkSl S xs sh (j + 1)).2.2) ∧
      stF = (gkSl S xs sh k).2.1 ∧
      X = ⟨(gkSl S xs sh k).1, none, xs.drop (gkSl S xs sh k).2.2, [], []⟩ ∧
      (gkSl S xs sh k).2.1.point.length = 2 * k + sh
  | 0, stF, X, h => by
    obtain ⟨e1, e2⟩ := runT_pure_some (a := (gkSl S xs sh 0).2.1) h
    exact ⟨fun j hj => absurd hj (by omega), e1, e2, by simpa using hp0⟩
  | k + 1, stF, X, h => by
    simp only [gkrPairs] at h
    obtain ⟨st1, X1, h1, h2⟩ := runT_bind_some h
    obtain ⟨hall, rfl, rfl, hpl⟩ := gkrPairs_invT S xs sh hp0 k _ _ h1
    obtain ⟨D, rest, hok, hd, rfl, rfl⟩ := gkrStep_invT le_rfl false h2 (Or.inl rfl)
    have hok' := hok
    obtain ⟨hl, h4, h0, h1', h2', -⟩ := hok'
    obtain ⟨rfl, rfl⟩ := gkStepAt_eq hd (hl.trans hpl) h4 h0 h1' h2'
    refine ⟨fun j hj => ?_, rfl, rfl, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hall j hj
      · exact ⟨hok, hd⟩
    · rw [gkSl_succ]
      exact (gkStepD_point_length hok).trans (by rw [hpl]; ring)

theorem tb_absorb_two (S : KeccakState) (x0 x1 : E) :
    ((⟨S, []⟩ : Fs).absorb x0 dsObserve).absorb x1 dsObserve =
      ⟨S, [(x0, dsObserve), (x1, dsObserve)]⟩ := by
  simp [Fs.absorb, rateScalars]

/-- **The GKR phase, read back**: from an accepting run of `gkrPhase depth` from `⟨S, []⟩`, the
count root is nonzero, the odd step (at an odd depth) and every step of two levels are taken on the
words where the last left off, every word is read, and the run ends at the last slot. -/
theorem gk_walk {depth : ℕ} {S : KeccakState} {xs : List E} {r : E × List E × List E} {sF : Fs}
    (h : RunsTo (gkrPhase depth) ⟨S, []⟩ xs r sF) :
    xs.getD 1 0 ≠ 0 ∧ 2 ≤ xs.length ∧
      (depth % 2 = 1 → (gkOdd xs).Ok (gkRootS S xs) (gkRootSt xs) 1 ∧
        xs.drop 2 = (gkOdd xs).xs ++ xs.drop 8) ∧
      (∀ j < depth / 2, (gkD S xs (depth % 2) j).Ok (gkSl S xs (depth % 2) j).1
          (gkSl S xs (depth % 2) j).2.1 2 ∧
        xs.drop (gkSl S xs (depth % 2) j).2.2 =
          (gkD S xs (depth % 2) j).xs ++ xs.drop (gkSl S xs (depth % 2) (j + 1)).2.2) ∧
      xs.drop (gkSl S xs (depth % 2) (depth / 2)).2.2 = [] ∧
      (gkSl S xs (depth % 2) (depth / 2)).1.Sim sF ∧
      r = (xs.getD 1 0, (gkSl S xs (depth % 2) (depth / 2)).2.1.point,
        (gkSl S xs (depth % 2) (depth / 2)).2.1.values) ∧
      (gkSl S xs (depth % 2) (depth / 2)).2.1.point.length = depth := by
  obtain ⟨s'', hsim, e⟩ := RunsTo.toT h []
  rw [List.append_nil] at e
  unfold gkrPhase at e
  obtain ⟨r1, st1, h1, h2⟩ := runT_bind_some e
  obtain ⟨u, st2, h3, h4⟩ := runT_bind_some h2
  obtain ⟨hne, rfl⟩ := runT_require_some h3
  obtain ⟨rfl, rfl⟩ := runT_pure_some h4
  unfold verifyGkrGrandProducts at h1
  obtain ⟨x0, st3, h5, h6⟩ := runT_bind_some h1
  obtain ⟨zs1, rfl, rfl⟩ := runT_readE_some h5
  obtain ⟨x1, st4, h7, h8⟩ := runT_bind_some h6
  obtain ⟨zs2, rfl, rfl⟩ := runT_readE_some h7
  obtain ⟨stF, st5, h9, h10⟩ := runT_bind_some h8
  obtain ⟨rfl, rfl⟩ := runT_pure_some h10
  rw [tb_absorb_two] at h9
  have hx1 : (x0 :: x1 :: zs2).getD 1 0 = x1 := rfl
  rcases Nat.mod_two_eq_zero_or_one depth with hsh | hsh
  · rw [show depth = 2 * (depth / 2) by omega, gkrLayers_pairs] at h9
    have h0 : gkSl S (x0 :: x1 :: zs2) (depth % 2) 0 =
        (gkRootS S (x0 :: x1 :: zs2), gkRootSt (x0 :: x1 :: zs2), 2) := by
      simp [gkSl, gkSl0, hsh]
    obtain ⟨hall, rfl, hX, hpl⟩ := gkrPairs_invT S (x0 :: x1 :: zs2) (depth % 2)
      (by rw [h0, hsh]; rfl) (depth / 2) stF _ (by rw [h0]; exact h9)
    have hrest := (congrArg TSt.stream hX).symm
    obtain rfl : s'' = _ := congrArg TSt.sponge hX
    refine ⟨by rw [hx1]; exact hne, by simp, fun h => by omega, hall, hrest, hsim, rfl,
      by rw [hpl]; omega⟩
  · rw [show depth = 2 * (depth / 2) + 1 by omega, gkrLayers_odd] at h9
    obtain ⟨st1, X1, h11, h12⟩ := runT_bind_some h9
    obtain ⟨D, rest1, hok, hd, rfl, rfl⟩ := gkrStep_invT (by norm_num) false h11 (Or.inr rfl)
    have hok' := hok
    obtain ⟨hl, h4, h0', h1', h2', -⟩ := hok'
    obtain ⟨rfl, rfl⟩ := gkStepAt_eq (zs := x0 :: x1 :: zs2) (o := 2) (L := 0) hd
      (by simpa [gkRootSt] using hl) h4 h0' h1' h2'
    have h0 : gkSl S (x0 :: x1 :: zs2) (depth % 2) 0 =
        ((gkOdd (x0 :: x1 :: zs2)).s' (gkRootS S (x0 :: x1 :: zs2)) (gkRootSt (x0 :: x1 :: zs2)) 1,
          (gkOdd (x0 :: x1 :: zs2)).st' (gkRootS S (x0 :: x1 :: zs2))
            (gkRootSt (x0 :: x1 :: zs2)) 1, 8) := by
      simp [gkSl, gkSl0, hsh]
    obtain ⟨hall, rfl, hX, hpl⟩ := gkrPairs_invT S (x0 :: x1 :: zs2) (depth % 2)
      (by rw [h0, hsh]; rfl) (depth / 2) stF _ (by rw [h0]; exact h12)
    have hrest := (congrArg TSt.stream hX).symm
    obtain rfl : s'' = _ := congrArg TSt.sponge hX
    refine ⟨by rw [hx1]; exact hne, by simp, fun _ => ⟨hok, hd⟩, hall, hrest, hsim, rfl,
      by rw [hpl]; omega⟩

/-! ## The slots' invariants -/

/-- **The slots' values and sponges**: three values, and nothing waiting past the root. -/
theorem gkSl_inv (S : KeccakState) (xs : List E) (sh : ℕ) :
    ∀ j, (gkSl S xs sh j).2.1.values.length = 3 ∧ (sh = 1 ∨ 0 < j → (gkSl S xs sh j).1.pend = [])
  | 0 => by
    unfold gkSl gkSl0
    split
    · exact ⟨by simp [GkStepD.st'], fun _ => rfl⟩
    · exact ⟨by simp [gkRootSt], fun h' => by omega⟩
  | j + 1 => ⟨by rw [gkSl_succ]; simp [GkStepD.st'], fun _ => rfl⟩

/-- **The slots' point lengths**: `2j + sh` while the steps are taken. -/
theorem gkSl_point_len {S : KeccakState} {xs : List E} {sh n : ℕ}
    (h0 : (gkSl S xs sh 0).2.1.point.length = sh)
    (hok : ∀ j < n, (gkD S xs sh j).Ok (gkSl S xs sh j).1 (gkSl S xs sh j).2.1 2) :
    ∀ j ≤ n, (gkSl S xs sh j).2.1.point.length = 2 * j + sh := by
  intro j hj
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    rw [gkSl_succ]
    exact (gkStepD_point_length (hok j (by omega))).trans (by rw [ih (by omega)]; ring)

theorem gkStepD_xs_length {D : GkStepD} {s : Fs} {st : GkrState} {n : ℕ} (h : D.Ok s st n) :
    D.xs.length = 4 * st.point.length + 3 * 2 ^ n := by
  obtain ⟨hl, h4, h0, h1, h2, -⟩ := h
  simp [GkStepD.xs, flatten_length_four h4, hl, h0, h1, h2]
  ring

/-- The slot before the steps of two levels: its point, `sh` coordinates. -/
theorem gkSl0_point_len (S : KeccakState) (xs : List E) (sh : ℕ) (hsh : sh < 2) :
    (gkSl S xs sh 0).2.1.point.length = sh := by
  unfold gkSl gkSl0
  split
  · rename_i h
    show ((gkOdd xs).ys _ _ 1 ++ ((gkOdd xs).run (gkRootS S xs) (gkRootSt xs)).1).length = sh
    rw [GkStepD.run, show (gkRootSt xs).point = [] from rfl, tb_gkrRun_nil_es, h]
    rfl
  · show (gkRootSt xs).point.length = sh
    simp [gkRootSt]; omega

/-- The offset of the slot before the steps of two levels. -/
theorem gkSl0_off (S : KeccakState) (xs : List E) (sh : ℕ) :
    (gkSl S xs sh 0).2.2 = if sh = 1 then 8 else 2 := by
  unfold gkSl gkSl0
  split <;> rfl

end
end LeanVM.Guest.Functions.Tables
