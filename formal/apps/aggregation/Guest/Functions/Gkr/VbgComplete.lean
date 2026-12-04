/-
  Guest.Functions.Gkr.VbgComplete

  `verify_bus_gkr` is complete: on the words an accepting run of the GKR phase reads, at the
  cursor, the point at `zeta`, and its buffers' honest words (as runs, at any bases), it returns
  the run's capacity, the cursor past the words and the three values.
-/

module

public import Guest.Functions.Gkr.VbgC
public import Guest.Functions.Gkr.SpecInv
public import Guest.Functions.Gkr.Rounds

/-!
# The walk, read back

The walk is a function of the words the phase reads (`xs`) and the carried capacity (`cap0`):
`gkRootS`, `gkRootSt` (the two roots waiting, the state `[root, root, count]`), the odd step's
words `gkOdd` (two children a tree), the slots `gkSl cap0 xs sh j` (sponge, state, offset) before
step `j` of two levels and its words `gkD` (`gkStepAt`: `L = 2j + sh` rounds of four words, then
four children a tree).

`gk_walk`: an accepting run of `gkrPhase depth` from a carried capacity reads the count root
nonzero, takes the odd step at an odd depth, takes every step of two levels (`GkStepD.Ok`), each
reading its words where the last left off, and ends at the last slot, every word read.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Transcript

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

/-- The root's sponge: the carried capacity, the two roots waiting. -/
def gkRootS (cap0 xs : List E) : Fs :=
  ⟨cap0, [(xs.getD 0 0, dsObserve), (xs.getD 1 0, dsObserve)]⟩

/-- The root's state: the values `[root, root, count]`, no point. -/
def gkRootSt (xs : List E) : GkrState := ⟨[xs.getD 0 0, xs.getD 0 0, xs.getD 1 0], []⟩

/-- The odd step's words: no rounds, two children a tree. -/
def gkOdd (xs : List E) : GkStepD := gkStepAt xs 2 0 2

/-- The slot before the steps of two levels: the root, or after the odd step at an odd depth. -/
def gkSl0 (cap0 xs : List E) (sh : ℕ) : Fs × GkrState × ℕ :=
  if sh = 1 then
    ((gkOdd xs).s' (gkRootS cap0 xs) (gkRootSt xs) 1, (gkOdd xs).st' (gkRootS cap0 xs) (gkRootSt xs) 1,
      8)
  else (gkRootS cap0 xs, gkRootSt xs, 2)

/-- **The walk's slots**: the sponge, the state and the stream offset before step `j` of two
levels. -/
def gkSl (cap0 xs : List E) (sh : ℕ) : ℕ → Fs × GkrState × ℕ
  | 0 => gkSl0 cap0 xs sh
  | j + 1 =>
    ((gkStepAt xs (gkSl cap0 xs sh j).2.2 (2 * j + sh) 4).s' (gkSl cap0 xs sh j).1
        (gkSl cap0 xs sh j).2.1 2,
      (gkStepAt xs (gkSl cap0 xs sh j).2.2 (2 * j + sh) 4).st' (gkSl cap0 xs sh j).1
        (gkSl cap0 xs sh j).2.1 2,
      (gkSl cap0 xs sh j).2.2 + 4 * (2 * j + sh) + 12)

/-- Step `j`'s words. -/
def gkD (cap0 xs : List E) (sh j : ℕ) : GkStepD :=
  gkStepAt xs (gkSl cap0 xs sh j).2.2 (2 * j + sh) 4

theorem gkSl_succ (cap0 xs : List E) (sh j : ℕ) :
    gkSl cap0 xs sh (j + 1) =
      ((gkD cap0 xs sh j).s' (gkSl cap0 xs sh j).1 (gkSl cap0 xs sh j).2.1 2,
        (gkD cap0 xs sh j).st' (gkSl cap0 xs sh j).1 (gkSl cap0 xs sh j).2.1 2,
        (gkSl cap0 xs sh j).2.2 + 4 * (2 * j + sh) + 12) := rfl

/-- A step's new point: its two coordinates, then its rounds' challenges. -/
theorem gkStepD_point_length {D : GkStepD} {s : Fs} {st : GkrState} (h : D.Ok s st 2) :
    (D.st' s st 2).point.length = st.point.length + 2 := by
  show (D.ys s st 2 ++ (D.run s st).1).length = _
  rw [List.length_append, show (D.ys s st 2).length = 2 from rfl, GkStepD.run,
    tb_gkrRun_length _ _ _ _ h.1, h.1]
  ring

/-- **The pairs, read back**: `k` steps of two levels from the slot before them. -/
theorem gkrPairs_invT (cap0 xs : List E) (sh : ℕ)
    (hp0 : (gkSl cap0 xs sh 0).2.1.point.length = sh) :
    ∀ (k : ℕ) (stF : GkrState) (X : TSt),
      runT (gkrPairs k (gkSl cap0 xs sh 0).2.1)
        ⟨(gkSl cap0 xs sh 0).1, none, xs.drop (gkSl cap0 xs sh 0).2.2, [], []⟩ = some (stF, X) →
      (∀ j < k, (gkD cap0 xs sh j).Ok (gkSl cap0 xs sh j).1 (gkSl cap0 xs sh j).2.1 2 ∧
        xs.drop (gkSl cap0 xs sh j).2.2 =
          (gkD cap0 xs sh j).xs ++ xs.drop (gkSl cap0 xs sh (j + 1)).2.2) ∧
      stF = (gkSl cap0 xs sh k).2.1 ∧
      X = ⟨(gkSl cap0 xs sh k).1, none, xs.drop (gkSl cap0 xs sh k).2.2, [], []⟩ ∧
      (gkSl cap0 xs sh k).2.1.point.length = 2 * k + sh
  | 0, stF, X, h => by
    obtain ⟨e1, e2⟩ := runT_pure_some (a := (gkSl cap0 xs sh 0).2.1) h
    exact ⟨fun j hj => absurd hj (by omega), e1, e2, by simpa using hp0⟩
  | k + 1, stF, X, h => by
    simp only [gkrPairs] at h
    obtain ⟨st1, X1, h1, h2⟩ := runT_bind_some h
    obtain ⟨hall, rfl, rfl, hpl⟩ := gkrPairs_invT cap0 xs sh hp0 k _ _ h1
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

theorem tb_absorb_two (cap0 : List E) (x0 x1 : E) :
    ((⟨cap0, []⟩ : Fs).absorb x0 dsObserve).absorb x1 dsObserve =
      ⟨cap0, [(x0, dsObserve), (x1, dsObserve)]⟩ := by
  simp [Fs.absorb, rateScalars]

/-- **The GKR phase, read back**: from an accepting run of `gkrPhase depth` from a carried
capacity, the count root is nonzero, the odd step (at an odd depth) and every step of two levels
are taken on the words where the last left off, every word is read, and the run ends at the last
slot. -/
theorem gk_walk {depth : ℕ} {cap0 xs : List E} {r : E × List E × List E} {sF : Fs}
    (h : RunsTo (gkrPhase depth) ⟨cap0, []⟩ xs r sF) (hc : ∃ sp, (⟨cap0, []⟩ : Fs).Carries sp) :
    xs.getD 1 0 ≠ 0 ∧ 2 ≤ xs.length ∧
      (depth % 2 = 1 → (gkOdd xs).Ok (gkRootS cap0 xs) (gkRootSt xs) 1 ∧
        xs.drop 2 = (gkOdd xs).xs ++ xs.drop 8) ∧
      (∀ j < depth / 2, (gkD cap0 xs (depth % 2) j).Ok (gkSl cap0 xs (depth % 2) j).1
          (gkSl cap0 xs (depth % 2) j).2.1 2 ∧
        xs.drop (gkSl cap0 xs (depth % 2) j).2.2 =
          (gkD cap0 xs (depth % 2) j).xs ++ xs.drop (gkSl cap0 xs (depth % 2) (j + 1)).2.2) ∧
      xs.drop (gkSl cap0 xs (depth % 2) (depth / 2)).2.2 = [] ∧
      sF = (gkSl cap0 xs (depth % 2) (depth / 2)).1 ∧
      r = (xs.getD 1 0, (gkSl cap0 xs (depth % 2) (depth / 2)).2.1.point,
        (gkSl cap0 xs (depth % 2) (depth / 2)).2.1.values) ∧
      (gkSl cap0 xs (depth % 2) (depth / 2)).2.1.point.length = depth := by
  obtain ⟨sp, hsp⟩ := hc
  have e := RunsTo.toT h hsp []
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
    have h0 : gkSl cap0 (x0 :: x1 :: zs2) (depth % 2) 0 =
        (gkRootS cap0 (x0 :: x1 :: zs2), gkRootSt (x0 :: x1 :: zs2), 2) := by
      simp [gkSl, gkSl0, hsh]
    obtain ⟨hall, rfl, hX, hpl⟩ := gkrPairs_invT cap0 (x0 :: x1 :: zs2) (depth % 2)
      (by rw [h0, hsh]; rfl) (depth / 2) stF _ (by rw [h0]; exact h9)
    have hrest := (congrArg TSt.stream hX).symm
    obtain rfl : sF = _ := congrArg TSt.sponge hX
    refine ⟨by rw [hx1]; exact hne, by simp, fun h => by omega, hall, hrest, rfl, rfl,
      by rw [hpl]; omega⟩
  · rw [show depth = 2 * (depth / 2) + 1 by omega, gkrLayers_odd] at h9
    obtain ⟨st1, X1, h11, h12⟩ := runT_bind_some h9
    obtain ⟨D, rest1, hok, hd, rfl, rfl⟩ := gkrStep_invT (by norm_num) false h11 (Or.inr rfl)
    have hok' := hok
    obtain ⟨hl, h4, h0', h1', h2', -⟩ := hok'
    obtain ⟨rfl, rfl⟩ := gkStepAt_eq (zs := x0 :: x1 :: zs2) (o := 2) (L := 0) hd
      (by simpa [gkRootSt] using hl) h4 h0' h1' h2'
    have h0 : gkSl cap0 (x0 :: x1 :: zs2) (depth % 2) 0 =
        ((gkOdd (x0 :: x1 :: zs2)).s' (gkRootS cap0 (x0 :: x1 :: zs2))
            (gkRootSt (x0 :: x1 :: zs2)) 1,
          (gkOdd (x0 :: x1 :: zs2)).st' (gkRootS cap0 (x0 :: x1 :: zs2))
            (gkRootSt (x0 :: x1 :: zs2)) 1, 8) := by
      simp [gkSl, gkSl0, hsh]
    obtain ⟨hall, rfl, hX, hpl⟩ := gkrPairs_invT cap0 (x0 :: x1 :: zs2) (depth % 2)
      (by rw [h0, hsh]; rfl) (depth / 2) stF _ (by rw [h0]; exact h12)
    have hrest := (congrArg TSt.stream hX).symm
    obtain rfl : sF = _ := congrArg TSt.sponge hX
    refine ⟨by rw [hx1]; exact hne, by simp, fun _ => ⟨hok, hd⟩, hall, hrest, rfl, rfl,
      by rw [hpl]; omega⟩

end
end LeanVM.Guest.Functions.Tables
/-!
# `verify_bus_gkr`, completely

The buffers' honest words (`vbgLay`), as functions of the walk read back from the run
(`gk_walk`: the slots `gkSl`, the steps' words `gkD`):

* `layers` (at `g^eL`): the slot after the root-most step and after every step of two levels
  (layer index `k`, `L = 2k + sh`, from `k = 1 - sh`), ten words each (`gkSlotWords`);
* the point rows (at `g^eP`): slot `k`'s point at `40·(k + sh)`, and a zero after it at an odd
  depth;
* the round records (at `g^eR`): the step from slot `k`'s `(k + sh - 1) / 4 + 1` records from record
  `gkPos sh k`, record `r` at `7r`, its field `f` `f` on (`gkRecW`: the capacity, the cursor and the
  claim after `gkRnd sh k y` rounds);
* the tables `depth_odd` (at `g^eO`), `four_bounds` (at `g^eB`) and `four_rem` (at `g^eM`), the last
  slot's values (at `g^eV`) and the buffers' sizes by depth (`gkr_sizes`, at `g^eS`).

`verify_bus_gkr_body`: at `1 ≤ depth ≤ 32`, an accepting run of `gkrPhase depth` from a
carried capacity, its words at the cursor, its point at `zeta`, the memory defined at `g^depth`
and `g^(32 - depth)` (the range check) and holding `vbgLay` give the relation, returning the
values' buffer.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters Common.Transcript

open LeanVM.Guest.Functions.ForwardEval

@[expose] public section

/-! ## Words at powers of `g` -/

theorem tb_ofK_gpow_mul (e k : ℕ) : ofK (addressOfIndex e) * gen ^ k = ofK (addressOfIndex (e +
    k)) := by
  rw [gen_pow_eq_ofK, ← ofK_mul, Common.Parameters.addressOfIndex, Common.Parameters.addressOfIndex,
      Common.Parameters.addressOfIndex, ← pow_add]

/-- A run's word at `g^(e + a)`, read from `g^e`. -/
theorem tb_reads_load {rd : Reader} {e a : ℕ} {ws : List E} (h : ReadsAt rd (ofK (addressOfIndex (e + a))) ws)
    {k : ℕ} (hk : k < ws.length) : LoadHolds rd (ofK (addressOfIndex e)) (a + k) (ws.getD k 0) := by
  rw [← loadHolds_mul_gen_pow, tb_ofK_gpow_mul, List.getD_eq_getElem _ _ hk]
  exact h k hk

/-! ## A slot's words -/

/-- **A slot's ten words**: the capacity, the cursor, the values, the position. -/
def gkSlotWords (s : Fs) (cur : E) (st : GkrState) (pos : E) : List E :=
  s.cap ++ [cur] ++ st.values ++ [pos]

/-- **A slot from its words.** -/
theorem gkSlot_of {rd : Reader} {eL L : ℕ} {s : Fs} {cur : E} {st : GkrState}
    {row pos : E} (hcl : s.cap.length = 5) (hpe : s.pend = [])
    (hvl : st.values.length = 3) (hpl : st.point.length = L) (hpt : ReadsAt rd row st.point)
    (hw : ReadsAt rd (ofK (addressOfIndex (eL + 10 * L))) (gkSlotWords s cur st pos)) :
    GkSlot rd (ofK (addressOfIndex eL)) L s cur st row pos := by
  obtain ⟨c0, c1, c2, c3, c4, hc⟩ := tb_list5_eq hcl
  obtain ⟨v0, v1, v2, hv⟩ := tb_list3_eq hvl
  have hwl : (gkSlotWords s cur st pos).length = 10 := by
    simp [gkSlotWords, hcl, hvl]
  have ld := fun k (hk : k < 10) => tb_reads_load hw (k := k) (by rw [hwl]; exact hk)
  simp only [gkSlotWords, hc, hv, List.cons_append, List.nil_append] at ld
  refine ⟨hcl, fun k hk => ?_, hpe, ld 5 (by omega), hvl, fun t ht => ?_, hpl, hpt,
    ld 9 (by omega)⟩
  · rw [hc]; interval_cases k <;> exact ld _ (by omega)
  · rw [hv, Nat.add_assoc]; interval_cases t <;> exact ld _ (by omega)

/-! ## The round records -/

theorem tb_gkrRun_cap_len : ∀ (cs : List (List E)) (es : List E) (claim : E) (s : Fs),
    s.cap.length = 5 → (gkrRun cs es claim s).2.2.cap.length = 5
  | [], _, _, _, h => by cases ‹List E› <;> exact h
  | c :: cs, [], _, _, h => h
  | c :: cs, e :: es, claim, s, _ => by
    simp only [gkrRun]
    exact tb_gkrRun_cap_len _ _ _ _ (by simp [Fs.squeeze, capOf])

/-- Step `k`'s first record's position: the root-most slot's is `1` (the slot of index `k = 1 - sh`),
and the step from slot `k` (radix-four layer `j = k + sh - 1`) has `j / 4 + 1` records. -/
def gkPos (sh : ℕ) : ℕ → ℕ
  | 0 => sh
  | k + 1 => gkPos sh k + (k + sh - 1) / 4 + 1

/-- Step `k`'s record `y`'s rounds: `2 (j % 4) + 8y` for the layer `j = k + sh - 1`. -/
def gkRnd (sh k y : ℕ) : ℕ := 2 * ((k + sh - 1) % 4) + 8 * y

/-- Step `k`'s first `r` rounds: challenges, claim, sponge. -/
def gkRunAt (cap0 xs : List E) (sh k r : ℕ) : List E × E × Fs :=
  gkrRun ((gkD cap0 xs sh k).cs.take r) ((gkSl cap0 xs sh k).2.1.point.take r)
    (polyEval (gkSl cap0 xs sh k).2.1.values (gkSl cap0 xs sh k).1.squeeze.1)
    (gkSl cap0 xs sh k).1.squeeze.2

/-- Field `f` of step `k`'s record `y`: the capacity cells, the cursor, the claim. -/
def gkRecW (cap0 xs : List E) (sh : ℕ) (cur : E) (k f y : ℕ) : E :=
  if f < 5 then (gkRunAt cap0 xs sh k (gkRnd sh k y)).2.2.cap.getD f 0
  else if f = 5 then cur * gen ^ ((gkSl cap0 xs sh k).2.2 + 4 * gkRnd sh k y)
  else (gkRunAt cap0 xs sh k (gkRnd sh k y)).2.1

/-- **Step `k`'s records**: its `(k + sh - 1) / 4 + 1` records from record `gkPos sh k`, record `r`
the seven words from `7r`. -/
def gkRecRuns (cap0 xs : List E) (sh : ℕ) (cur : E) (eR k : ℕ) : TLay :=
  (List.range ((k + sh - 1) / 4 + 1)).map fun y ↦
    (eR + 7 * (gkPos sh k + y), (List.range 7).map fun f ↦ gkRecW cap0 xs sh cur k f y)

/-- **A record from its runs.** -/
theorem recAt_of {rd : Reader} {cap0 xs : List E} {sh : ℕ} {cur : E} {eR k : ℕ}
    (hm : MemLay rd (gkRecRuns cap0 xs sh cur eR k)) {y : ℕ} (hy : y < (k + sh - 1) / 4 + 1) :
    RecAt rd (ofK (addressOfIndex eR) * gen ^ (7 * gkPos sh k) * gen ^ (7 * y))
      (cur * gen ^ (gkSl cap0 xs sh k).2.2) (gkD cap0 xs sh k).cs (gkSl cap0 xs sh k).2.1.point
      (polyEval (gkSl cap0 xs sh k).2.1.values (gkSl cap0 xs sh k).1.squeeze.1)
      (gkSl cap0 xs sh k).1.squeeze.2 (gkRnd sh k y) := by
  have F : ∀ f < 7, LoadHolds rd (ofK (addressOfIndex eR) * gen ^ (7 * gkPos sh k) * gen ^ (7 * y)) f
      (gkRecW cap0 xs sh cur k f y) := by
    intro f hf
    have hq := hm _ (List.mem_map.mpr ⟨y, List.mem_range.mpr hy, rfl⟩)
    simp only at hq
    have h := tb_reads_load hq (k := f) (by simp; omega)
    rw [loadHolds_mul_gen_pow, loadHolds_mul_gen_pow,
      show 7 * gkPos sh k + (7 * y + f) = 7 * (gkPos sh k + y) + f by ring]
    simpa [List.getD_eq_getElem?_getD, hf] using h
  have hcl : (gkRunAt cap0 xs sh k (gkRnd sh k y)).2.2.cap.length = 5 :=
    tb_gkrRun_cap_len _ _ _ _ (by simp [Fs.squeeze, capOf])
  refine ⟨⟨hcl, fun i hi => ?_⟩, ?_, ?_⟩
  · have hi5 : i < 5 := lt_of_lt_of_eq hi hcl
    have h := F i (by omega)
    simp only [gkRecW, hi5, ↓reduceIte] at h
    unfold gkRunAt at h
    rw [List.getD_eq_getElem _ _ hi] at h
    rw [Nat.zero_add, Nat.mul_one]
    exact h
  · have h := F 5 (by omega)
    simp only [gkRecW, show ¬ (5 < 5) by omega, ↓reduceIte, pow_add, ← mul_assoc] at h
    exact h
  · have h := F 6 (by omega)
    simp only [gkRecW, show ¬ (6 < 5) by omega, show (6 : ℕ) ≠ 5 by omega, ↓reduceIte] at h
    exact h

/-- **A step's records from their runs**: the step from slot `k`, layer `j = k + sh - 1`. -/
theorem glRecs_of {rd : Reader} {cap0 xs : List E} {sh : ℕ} {cur : E} {eR k : ℕ}
    (hm : MemLay rd (gkRecRuns cap0 xs sh cur eR k)) :
    ∀ y ≤ (k + sh - 1) / 4, RecAt rd (ofK (addressOfIndex eR) * gen ^ (7 * gkPos sh k) * gen ^ (7 * y))
      (cur * gen ^ (gkSl cap0 xs sh k).2.2) (gkD cap0 xs sh k).cs (gkSl cap0 xs sh k).2.1.point
      (polyEval (gkSl cap0 xs sh k).2.1.values (gkSl cap0 xs sh k).1.squeeze.1)
      (gkSl cap0 xs sh k).1.squeeze.2 (2 * ((k + sh - 1) % 4) + 8 * y) :=
  fun y hy ↦ recAt_of hm (by omega)

/-! ## The walk's slots -/

theorem tb_squeezeN_one (s : Fs) : s.squeezeN 1 = ([challengeOf s.perm], ⟨capOf s.perm, []⟩) :=
  rfl

theorem tb_s'_one (D : GkStepD) (s : Fs) (st : GkrState) :
    (D.s' s st 1).cap.length = 5 ∧ (D.s' s st 1).pend = [] := by
  rw [show D.s' s st 1 = ((D.sb s st).squeezeN 1).2 from rfl, tb_squeezeN_one]
  exact ⟨by simp [capOf], rfl⟩

theorem tb_s'_two (D : GkStepD) (s : Fs) (st : GkrState) :
    (D.s' s st 2).cap.length = 5 ∧ (D.s' s st 2).pend = [] := by
  rw [show D.s' s st 2 = ((D.sb s st).squeezeN 2).2 from rfl, tb_squeezeN_two]
  exact ⟨by simp [capOf], rfl⟩

/-- **The slots' sponges and values**: five capacity cells, three values, and nothing waiting past
the root. -/
theorem gkSl_inv {cap0 xs : List E} {sh : ℕ} (hcl : cap0.length = 5) :
    ∀ j, (gkSl cap0 xs sh j).1.cap.length = 5 ∧ (gkSl cap0 xs sh j).2.1.values.length = 3 ∧
      (sh = 1 ∨ 0 < j → (gkSl cap0 xs sh j).1.pend = [])
  | 0 => by
    unfold gkSl gkSl0
    split
    · obtain ⟨h1, h2⟩ := tb_s'_one (gkOdd xs) (gkRootS cap0 xs) (gkRootSt xs)
      exact ⟨h1, by simp [GkStepD.st'], fun _ => h2⟩
    · rename_i h
      exact ⟨hcl, by simp [gkRootSt], fun h' => by omega⟩
  | j + 1 => by
    rw [gkSl_succ]
    obtain ⟨h1, h2⟩ := tb_s'_two (gkD cap0 xs sh j) (gkSl cap0 xs sh j).1
      (gkSl cap0 xs sh j).2.1
    exact ⟨h1, by simp [GkStepD.st'], fun _ => h2⟩

/-- **The slots' point lengths**: `2j + sh` while the steps are taken. -/
theorem gkSl_point_len {cap0 xs : List E} {sh n : ℕ}
    (h0 : (gkSl cap0 xs sh 0).2.1.point.length = sh)
    (hok : ∀ j < n, (gkD cap0 xs sh j).Ok (gkSl cap0 xs sh j).1 (gkSl cap0 xs sh j).2.1 2) :
    ∀ j ≤ n, (gkSl cap0 xs sh j).2.1.point.length = 2 * j + sh := by
  intro j hj
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    rw [gkSl_succ]
    exact (gkStepD_point_length (hok j (by omega))).trans (by rw [ih (by omega)]; ring)

theorem tb_drop_le {xs ys : List E} {a b : ℕ} (h : xs.drop a = ys ++ xs.drop b)
    (hy : ys.length = b - a) (hab : a < b) : b ≤ xs.length := by
  have := congrArg List.length h
  simp only [List.length_drop, List.length_append] at this
  omega

theorem gkStepD_xs_length {D : GkStepD} {s : Fs} {st : GkrState} {n : ℕ} (h : D.Ok s st n) :
    D.xs.length = 4 * st.point.length + 3 * 2 ^ n := by
  obtain ⟨hl, h4, h0, h1, h2, -⟩ := h
  simp [GkStepD.xs, flatten_length_four h4, hl, h0, h1, h2]
  ring

theorem tb_gkrRun_nil_es (cs : List (List E)) (claim : E) (s : Fs) :
    gkrRun cs [] claim s = ([], claim, s) := by
  cases cs <;> rfl

/-- The slot before the steps of two levels: its point, `sh` coordinates. -/
theorem gkSl0_point_len (cap0 xs : List E) (sh : ℕ) (hsh : sh < 2) :
    (gkSl cap0 xs sh 0).2.1.point.length = sh := by
  unfold gkSl gkSl0
  split
  · rename_i h
    show ((gkOdd xs).ys _ _ 1 ++ ((gkOdd xs).run (gkRootS cap0 xs) (gkRootSt xs)).1).length = sh
    rw [GkStepD.run, show (gkRootSt xs).point = [] from rfl, tb_gkrRun_nil_es, h]
    rfl
  · show (gkRootSt xs).point.length = sh
    simp [gkRootSt]; omega

/-- The offset of the slot before the steps of two levels. -/
theorem gkSl0_off (cap0 xs : List E) (sh : ℕ) :
    (gkSl cap0 xs sh 0).2.2 = if sh = 1 then 8 else 2 := by
  unfold gkSl gkSl0
  split <;> rfl

/-! ## The buffers' honest words -/

/-- **`verify_bus_gkr`'s buffers' honest words** on the walk from the carried capacity `cap0`
over the words `xs` at the cursor `cur`: the slots of `layers` at `g^eL` (the slot of layer index
`k` past the root-most step, `L = 2k + sh`), the point rows at `g^eP` (row `k + sh` holds slot
`k`'s point and, at an odd depth, a zero after it), the loop's round records at `g^eR`,
`depth_odd` at `g^eO`, `four_bounds` at `g^eB`, `four_rem` at `g^eM`, the last slot's values at
`g^eV` and `gkr_sizes` at `g^eS`. -/
def vbgLay (depth : ℕ) (cap0 xs : List E) (cur : E) (eL eR eP eO eB eM eV eS : ℕ) : TLay :=
  (List.range (depth / 2 + depth % 2)).map (fun i ↦ (eL + 10 * (2 * (i + 1 - depth % 2) +
    depth % 2),
    gkSlotWords (gkSl cap0 xs (depth % 2) (i + 1 - depth % 2)).1
      (cur * gen ^ (gkSl cap0 xs (depth % 2) (i + 1 - depth % 2)).2.2)
      (gkSl cap0 xs (depth % 2) (i + 1 - depth % 2)).2.1
      (gen ^ (7 * gkPos (depth % 2) (i + 1 - depth % 2))))) ++
  (List.range (depth / 2 + depth % 2)).map (fun i ↦
    (eP + 40 * (i + 1 - depth % 2 + depth % 2),
      (gkSl cap0 xs (depth % 2) (i + 1 - depth % 2)).2.1.point ++
        List.replicate (depth % 2) 0)) ++
  ((List.range ((depth - 1) / 2)).map fun j ↦
    gkRecRuns cap0 xs (depth % 2) cur eR (j + 1 - depth % 2)).flatten ++
  [(eO, (List.range 33).map fun k ↦ gen ^ (k % 2)),
    (eB, (List.range 33).map fun k ↦ gen ^ ((k - 1) / 8)),
    (eM, (List.range 33).map fun k ↦ gen ^ (((k - 1) / 2) % 4)),
    (eV, (gkSl cap0 xs (depth % 2) (depth / 2)).2.1.values), (eS, vbgSizesW)]

/-- **`verify_bus_gkr`'s body holds of its honest valuation**: at
`1 ≤ depth ≤ 32`, an accepting run of `gkrPhase depth` from a carried capacity `cap0` reading
`xs`, the words `xs` at the cursor, the run's point at `zeta`, the memory defined at `g^depth` and
`g^(32 - depth)` (the range check) and holding the buffers' honest words (`vbgLay`, at any bases)
give the relation, returning the run's capacity, the cursor past `xs` and the values' buffer. -/
theorem verify_bus_gkr_body {rd : Reader} {depth : ℕ} (hd1 : 1 ≤ depth) (hd : depth ≤ 32)
    {cap0 xs : List E} {r : E × List E × List E} {cap' : List E}
    (hrun : RunsTo (gkrPhase depth) ⟨cap0, []⟩ xs r ⟨cap', []⟩)
    (hc : ∃ sp, (⟨cap0, []⟩ : Fs).Carries sp) {cur zeta tabs stream : E}
    (hx : ReadsAt rd cur xs) (hz : ReadsAt rd zeta r.2.1) {eL eR eP eO eB eM eV eS : ℕ}
    (hm : MemLay rd (vbgLay depth cap0 xs cur eL eR eP eO eB eM eV eS))
    (hrc : (rd (addressOfIndex depth)).isSome = true ∧ (rd (addressOfIndex (32 - depth))).isSome =
        true) :
    Stmt.HoldsList (coreProgram.Rel rd) rd
        (Functions.Val.ofArgs (ev rd (vbgW (ofK (addressOfIndex eL)) (ofK (addressOfIndex eS)) (ofK (addressOfIndex eR))
          (ofK (addressOfIndex eP)) (ofK (addressOfIndex eO))
          (ofK (addressOfIndex eB)) (ofK (addressOfIndex eM)) (ofK (addressOfIndex eV)))
          (cap0 ++ [cur, gen ^ depth, zeta, tabs, stream]) vbgEvL)) vbgPre True
        (fun rs => rs = cap' ++ [cur * gen ^ xs.length, ofK (addressOfIndex eV)]) ∧
      vbgRets.map (Functions.Val.ofArgs (ev rd (vbgW (ofK (addressOfIndex eL)) (ofK (addressOfIndex eS)) (ofK (addressOfIndex eR))
        (ofK (addressOfIndex eP)) (ofK (addressOfIndex eO))
        (ofK (addressOfIndex eB)) (ofK (addressOfIndex eM)) (ofK (addressOfIndex eV)))
        (cap0 ++ [cur, gen ^ depth, zeta, tabs, stream]) vbgEvL)) =
        cap' ++ [cur * gen ^ xs.length, ofK (addressOfIndex eV)] := by
  obtain ⟨hcnt, hx2, hodd, hsteps, hend, hsF, hr, hplm⟩ := gk_walk hrun hc
  obtain ⟨sp, hsp⟩ := hc
  have hsc : capOf sp.state = cap0 := hsp.1
  have hcl : cap0.length = 5 := by rw [← hsc]; simp [capOf]
  unfold vbgLay at hm
  rw [memLay_append, memLay_append, memLay_append] at hm
  obtain ⟨⟨⟨hmS, hmP⟩, hmC⟩, hmT⟩ := hm
  set sh := depth % 2 with hsh
  set M := depth / 2 with hM
  have hsh2 : sh < 2 := by omega
  have inv := gkSl_inv (xs := xs) (sh := sh) hcl
  have hpl : ∀ j ≤ M, (gkSl cap0 xs sh j).2.1.point.length = 2 * j + sh :=
    gkSl_point_len (gkSl0_point_len cap0 xs sh hsh2) fun j hj => (hsteps j hj).1
  -- the rows
  have ROW : ∀ k ≤ M, (sh = 1 ∨ 0 < k) →
      ReadsAt rd (ofK (addressOfIndex eP) * gen ^ (40 * (k + sh)))
        ((gkSl cap0 xs sh k).2.1.point ++ List.replicate sh 0) := by
    intro k hk hk0
    have hi : k + sh - 1 < M + sh := by omega
    have hik : k + sh - 1 + 1 - sh = k := by omega
    have hP := hmP _ (List.mem_map.mpr ⟨k + sh - 1, List.mem_range.mpr hi, rfl⟩)
    simp only [hik] at hP
    rw [tb_ofK_gpow_mul]; exact hP
  have PAD : ∀ k ≤ M, sh = 1 →
      LoadHolds rd (ofK (addressOfIndex eP) * gen ^ (40 * (k + sh))) (2 * k + sh) 0 := by
    intro k hk h1
    have h := (tbReadsAt_append.mp (ROW k hk (Or.inl h1))).2
    rw [hpl k hk, h1] at h
    have := h 0 (by simp)
    rw [loadHolds_mul_gen_pow] at this
    simpa [h1] using this
  -- the slots
  have SL : ∀ k ≤ M, (sh = 1 ∨ 0 < k) → GkSlot rd (ofK (addressOfIndex eL)) (2 * k + sh)
      (gkSl cap0 xs sh k).1 (cur * gen ^ (gkSl cap0 xs sh k).2.2) (gkSl cap0 xs sh k).2.1
      (ofK (addressOfIndex eP) * gen ^ (40 * (k + sh))) (gen ^ (7 * gkPos sh k)) := by
    intro k hk hk0
    have hi : k + sh - 1 < M + sh := by omega
    have hik : k + sh - 1 + 1 - sh = k := by omega
    have hS := hmS _ (List.mem_map.mpr ⟨k + sh - 1, List.mem_range.mpr hi, rfl⟩)
    simp only [hik] at hS
    exact gkSlot_of (inv k).1 ((inv k).2.2 hk0) (inv k).2.1 (hpl k hk)
      (tbReadsAt_append.mp (ROW k hk hk0)).1 hS
  -- the offsets
  have hOle : ∀ j ≤ M, (gkSl cap0 xs sh j).2.2 ≤ xs.length := by
    intro j hj
    rcases j with _ | j
    · rw [gkSl0_off]
      split
      · rename_i h1
        obtain ⟨hok, hdr⟩ := hodd h1
        have h6 : (gkOdd xs).xs.length = 6 := by
          rw [gkStepD_xs_length hok]; rfl
        exact tb_drop_le hdr (by rw [h6]) (by omega)
      · exact hx2
    · obtain ⟨hok, hdr⟩ := hsteps j (by omega)
      have hO : (gkSl cap0 xs sh (j + 1)).2.2 = (gkSl cap0 xs sh j).2.2 + 4 * (2 * j + sh) + 12 :=
        rfl
      have h12 : (3 : ℕ) * 2 ^ 2 = 12 := by norm_num
      refine tb_drop_le hdr ?_ (by rw [hO]; omega)
      rw [gkStepD_xs_length hok, hpl j (by omega), hO]
      omega
  have hOm : (gkSl cap0 xs sh M).2.2 = xs.length := by
    have := List.drop_eq_nil_iff.mp hend
    exact le_antisymm (hOle M le_rfl) this
  -- the words each step reads
  have hdrop : ∀ a ≤ xs.length, ReadsAt rd (cur * gen ^ a) (xs.drop a) := by
    intro a ha
    have h := hx
    rw [← List.take_append_drop a xs, tbReadsAt_append, List.length_take_of_le ha] at h
    exact h.2
  have hx0 : LoadHolds rd cur 0 (xs.getD 0 0) := by
    have := hx 0 (by omega); rwa [← List.getD_eq_getElem _ 0] at this
  have hx1 : LoadHolds rd cur 1 (xs.getD 1 0) := by
    have := hx 1 (by omega); rwa [← List.getD_eq_getElem _ 0] at this
  have hlast := SL M le_rfl (by omega)
  rw [hOm, show 2 * M + sh = depth by omega] at hlast
  rw [show M + sh = (depth - 1) / 2 + 1 by omega] at hlast
  have hrel := vbg_body_of (rd := rd) (tabs := tabs) (stream := stream)
    (layers := ofK (addressOfIndex eL)) (sizes := ofK (addressOfIndex eS))
    (rows := ofK (addressOfIndex eP)) (rounds := ofK (addressOfIndex eR))
    (odd := ofK (addressOfIndex eO)) (bnd := ofK (addressOfIndex eB))
    (rem := ofK (addressOfIndex eM))
    (vals := ofK (addressOfIndex eV)) hd1 hd hcl hrc hx0 hx1 hcnt (hmT (eS, vbgSizesW) (by simp))
    (hmT (eO, (List.range 33).map fun k ↦ gen ^ (k % 2)) List.mem_cons_self)
    (hmT (eB, (List.range 33).map fun k ↦ gen ^ ((k - 1) / 8)) (List.mem_cons_of_mem _ List.mem_cons_self))
    (hmT (eM, (List.range 33).map fun k ↦ gen ^ (((k - 1) / 2) % 4))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (fun h1 => ?_) (fun h1 => ?_) (fun h0 => ?_) (fun j hj => ?_) hlast
    (by rw [hr] at hz; exact hz) (hmT (eV, (gkSl cap0 xs sh M).2.1.values) (by simp))
  · obtain ⟨h1, h2⟩ := hrel
    rw [← hsF] at h1 h2
    exact ⟨h1, h2⟩
  · -- the binary root-most layer
    obtain ⟨hok, hdr⟩ := hodd h1
    have hs1 : sh = 1 := h1
    refine ⟨gkOdd xs, hok, ?_, ?_⟩
    · have h := hdrop 2 (by omega)
      rw [hdr, tbReadsAt_append] at h
      exact h.1
    · have h0 : gkSl cap0 xs sh 0 = ((gkOdd xs).s' (gkRootS cap0 xs) (gkRootSt xs) 1,
          (gkOdd xs).st' (gkRootS cap0 xs) (gkRootSt xs) 1, 8) := by
        unfold gkSl gkSl0; simp [hs1]
      have h := SL 0 (by omega) (Or.inl hs1)
      rw [h0] at h
      have h6 : (gkOdd xs).xs.length = 6 := by rw [gkStepD_xs_length hok]; rfl
      show GkSlot rd _ _ ((gkOdd xs).s' (gkRootS cap0 xs) (gkRootSt xs) 1) _
        ((gkOdd xs).st' (gkRootS cap0 xs) (gkRootSt xs) 1) _ _
      convert h using 1
      all_goals first
        | omega
        | (rw [h6, mul_assoc, ← pow_add])
        | (simp [gkPos, hs1])
  · -- the zero after the binary root's point
    have h := PAD 0 (by omega) h1
    rw [loadHolds_mul_gen_pow, show 40 * (0 + sh) + (2 * 0 + sh) = 41 by omega] at h
    exact h
  · -- the radix-four root-most layer
    have hs0 : sh = 0 := h0
    have hM0 : 0 < M := by omega
    obtain ⟨hok, hdr⟩ := hsteps 0 hM0
    have hg0 : gkSl cap0 xs sh 0 = (gkRootS cap0 xs, gkRootSt xs, 2) := by
      unfold gkSl gkSl0; simp [hs0]
    rw [hg0] at hok hdr
    refine ⟨gkD cap0 xs sh 0, hok, ?_, ?_⟩
    · have h := hdrop 2 (by omega)
      rw [hdr, tbReadsAt_append] at h
      exact h.1
    · have h := SL 1 (by omega) (Or.inr (by omega))
      have e1 : gkSl cap0 xs sh 1 = ((gkD cap0 xs sh 0).s' (gkRootS cap0 xs) (gkRootSt xs) 2,
          (gkD cap0 xs sh 0).st' (gkRootS cap0 xs) (gkRootSt xs) 2, 14) := by
        rw [gkSl_succ, hg0, hs0]
      rw [e1] at h
      have h12 : (gkD cap0 xs sh 0).xs.length = 12 := by
        rw [gkStepD_xs_length hok]; simp [gkRootSt]
      show GkSlot rd _ _ ((gkD cap0 xs sh 0).s' (gkRootS cap0 xs) (gkRootSt xs) 2) _
        ((gkD cap0 xs sh 0).st' (gkRootS cap0 xs) (gkRootSt xs) 2) _ _
      convert h using 1
      all_goals first
        | omega
        | (rw [h12, mul_assoc, ← pow_add])
        | (simp [gkPos, hs0])
  · -- the layers
    set k := j + 1 - sh with hk
    have hkM : k < M := by omega
    obtain ⟨hok, hdr⟩ := hsteps k hkM
    have hk0 : sh = 1 ∨ 0 < k := by omega
    have hxl : (gkD cap0 xs sh k).xs.length = 4 * (2 * k + sh) + 12 := by
      rw [gkStepD_xs_length hok, hpl k (by omega)]; norm_num
    have hLk : 2 * j + 2 - sh = 2 * k + sh := by omega
    have hj1 : j + 1 = k + sh := by omega
    have hjk : k + sh - 1 = j := by omega
    have hR := glRecs_of (fun q hq => hmC q (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨j,
        List.mem_range.mpr hj, rfl⟩, hq⟩))
    rw [hjk] at hR
    refine ⟨(gkSl cap0 xs sh k).1, cur * gen ^ (gkSl cap0 xs sh k).2.2, (gkSl cap0 xs sh k).2.1,
      gen ^ (7 * gkPos sh k), gkD cap0 xs sh k,
      by rw [hLk, hj1]; exact SL k (by omega) hk0, hok, ?_, hR, fun h1 => ?_, ?_⟩
    · have h := hdrop _ (hOle k (by omega))
      rw [hdr, tbReadsAt_append] at h
      exact h.1
    · have h := PAD (k + 1) (by omega) h1
      rw [loadHolds_mul_gen_pow] at h ⊢
      rw [show 40 * (j + 1) + (2 * j + 43) = 40 * (k + 1 + sh) + (2 * (k + 1) + sh) by omega]
      exact h
    · have h := SL (k + 1) (by omega) (Or.inr (by omega))
      rw [gkSl_succ] at h
      rw [hLk, show j + 2 = k + 1 + sh by omega]
      convert h using 1
      all_goals first
        | omega
        | (rw [hxl, mul_assoc, ← pow_add]; ring_nf)
        | (rw [← pow_add]; congr 1; simp only [gkPos]; ring_nf; omega)

end
end LeanVM.Guest.Functions.Tables
