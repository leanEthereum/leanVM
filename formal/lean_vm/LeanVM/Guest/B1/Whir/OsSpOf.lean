/-
  LeanVM.Guest.B1.Whir.OsSpOf

  A decoration of `open_stacked`'s node naming its sites' sponges (`OsSp`), and further token values' states.
-/

module

public import LeanVM.Guest.B1.Whir.OsKNode

/-!
# A decoration naming the sites' sponges

`osSpEntries c A0 D`: each site's token output with its permutation, each token from outside with its sponge's
state. `spOf L v`: the state of `v`'s first entry in `L`. The sites' token values do not depend on the states
(`osSites_keys`), and at every size and rate they are pairwise distinct and the first site's token from outside is
the parameter `1` (`osSpKeys_ok`, a kernel check), whose state is `A0` (`osSites_head`). So the entries followed by
further ones `E` on other values decorate the node naming its sites' sponges and give `E`'s values their states
(`osSpOf_spec`); `osSpKeys_nodup`: the sites' values alone are distinct.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-- A site's token values: its token output and whether its token comes from outside, with that token. -/
def OsSite.key (x : OsSite) : ℕ × Bool × ℕ := (x.out + 2, x.ext, x.tok)

/-- **The decoration's entries from the sites**: each site's token output with its permutation, a token from
outside with its sponge's state. -/
def osSpEntries (c : OsCfg) (A0 : KeccakState) (D : ℕ → OsLvSp) : List (V × KeccakState) :=
  (osSites c A0 D).flatMap fun x => (.n (x.out + 2), x.s.perm) :: if x.ext then [(.n x.tok, x.s.state)] else []

/-- The value indices the entries name, from the sites' keys. -/
def keysNat (ks : List (ℕ × Bool × ℕ)) : List ℕ :=
  ks.flatMap fun k => k.1 :: if k.2.1 then [k.2.2] else []

/-- The values the entries name, from the sites' keys. -/
def keysVals (ks : List (ℕ × Bool × ℕ)) : List V := (keysNat ks).map V.n

/-- The state of `v`'s first entry in `L`. -/
def spOf (L : List (V × KeccakState)) (v : V) : KeccakState := ((L.find? (·.1 == v)).map Prod.snd).getD zeroState

theorem osSpEntries_fst (c : OsCfg) (A0 : KeccakState) (D : ℕ → OsLvSp) :
    (osSpEntries c A0 D).map Prod.fst = keysVals ((osSites c A0 D).map OsSite.key) := by
  unfold osSpEntries keysVals keysNat
  rw [List.map_flatMap, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun x _ => ?_
  cases h : x.ext <;> simp [OsSite.key, h]

theorem osRoundsSites_keys (c : OsCfg) : ∀ (i n : ℕ) (s : OsSt) (ext : Bool) (A A' : KeccakState) (xs xs' : List E),
    (osRoundsSites c i n s ext A xs).map OsSite.key = (osRoundsSites c i n s ext A' xs').map OsSite.key
  | _, 0, _, _, _, _, _, _ => rfl
  | i, n + 1, s, ext, A, A', xs, xs' => by
    simp only [osRoundsSites, List.map_append]
    rw [osRoundsSites_keys c (i + 1) n _ false _ (roundState A' (xs'.take 5)) _ (xs'.drop 5)]
    simp only [osRoundSites, List.map_cons, List.map_nil, OsSite.key]

/-- **The sites' keys do not depend on the states.** -/
theorem osSites_keys (c : OsCfg) (A0 A0' : KeccakState) (D D' : ℕ → OsLvSp) :
    (osSites c A0 D).map OsSite.key = (osSites c A0' D').map OsSite.key := by
  suffices h : ∀ lvl lvs s ext A A', (osLevelsSites c D lvl lvs s ext A).map OsSite.key =
      (osLevelsSites c D' lvl lvs s ext A').map OsSite.key from h _ _ _ _ _ _
  intro lvl lvs
  induction lvs generalizing lvl with
  | nil => intro _ _ _ _; rfl
  | cons lv rest ih =>
    intro s ext A A'
    simp only [osLevelsSites, osLevelSites, List.map_append]
    rw [osRoundsSites_keys c _ _ _ _ A A' (D lvl).rw (D' lvl).rw, ih]
    congr 2
    split_ifs <;> rfl

/-- The first site of the template, from the state `A0`, comes from outside with the state `A0`. -/
theorem osSites_head (c : OsCfg) (A0 : KeccakState) (D : ℕ → OsLvSp) {lv : OsLv} {rest : List OsLv}
    (hl : c.levels = lv :: rest) {n : ℕ} (hn : lv.folds = n + 1) :
    ∃ x l, osSites c A0 D = x :: l ∧ x.ext = true ∧ x.s.state = A0 := by
  unfold osSites
  rw [hl]
  simp only [osLevelsSites, osLevelSites, hn, osRoundsSites, osRoundSites, List.cons_append]
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- The sites' keys at the size `m` and rate `ri`. -/
def osSpKeys (m ri : ℕ) : List (ℕ × Bool × ℕ) := (osSites (osCfgR m ri) default default).map OsSite.key

/-- **The sites' token values are distinct, the first site's from outside the parameter `1`**, the first level
folding, at every size and rate. -/
theorem osSpKeys_ok : (List.range 11).all (fun m => (List.range 4).all fun ri =>
    (keysNat (osSpKeys m ri)).Nodup && (osSpKeys m ri).head?.map (·.2) == some (true, 1) &&
      match (osCfgR m ri).levels with
      | lv :: _ => decide (0 < lv.folds)
      | [] => false) = true := by
  decide +kernel

/-- **The sites' token values are pairwise distinct**, at every size and rate. -/
theorem osSpKeys_nodup {m ri : ℕ} (hm : m < 11) (hri : ri < 4) : (keysVals (osSpKeys m ri)).Nodup := by
  have hok := List.all_eq_true.mp (List.all_eq_true.mp osSpKeys_ok m (List.mem_range.mpr hm)) ri
    (List.mem_range.mpr hri)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.1.1.map fun a b h => by cases h; rfl

theorem spOf_mem {L : List (V × KeccakState)} (h : (L.map Prod.fst).Nodup) {v : V} {s : KeccakState}
    (hm : (v, s) ∈ L) : spOf L v = s := by
  induction L with
  | nil => exact absurd hm List.not_mem_nil
  | cons q L ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [spOf]
    · have hne : q.1 ≠ v := fun e => h.1 (e ▸ List.mem_map_of_mem hm)
      have : (q.1 == v) = false := by simpa using hne
      simp only [spOf, List.find?_cons, this] at ih ⊢
      exact ih h.2 hm

/-- **A decoration naming the sites' sponges and giving further values their states**: the sites' entries followed
by entries `E` on values none of them names, each once. -/
theorem osSpOf_spec {m ri : ℕ} (hm : m < 11) (hri : ri < 4) (A0 : KeccakState) (D : ℕ → OsLvSp)
    (E : List (V × KeccakState)) (hE : (keysVals (osSpKeys m ri) ++ E.map Prod.fst).Nodup) :
    OsSp (spOf (osSpEntries (osCfgR m ri) A0 D ++ E)) (osCfgR m ri) A0 D ∧
      ∀ q ∈ E, spOf (osSpEntries (osCfgR m ri) A0 D ++ E) q.1 = q.2 := by
  have hok := List.all_eq_true.mp (List.all_eq_true.mp osSpKeys_ok m (List.mem_range.mpr hm)) ri
    (List.mem_range.mpr hri)
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨-, hhd⟩, hfold⟩ := hok
  have hk : (osSites (osCfgR m ri) A0 D).map OsSite.key = osSpKeys m ri := osSites_keys _ _ _ _ _
  have hnd : ((osSpEntries (osCfgR m ri) A0 D ++ E).map Prod.fst).Nodup := by
    rw [List.map_append, osSpEntries_fst, hk]
    exact hE
  have hin : ∀ q ∈ osSpEntries (osCfgR m ri) A0 D, spOf (osSpEntries (osCfgR m ri) A0 D ++ E) q.1 = q.2 :=
    fun q hq => spOf_mem hnd (List.mem_append_left _ hq)
  have hsite : ∀ x ∈ osSites (osCfgR m ri) A0 D,
      spOf (osSpEntries (osCfgR m ri) A0 D ++ E) (.n (x.out + 2)) = x.s.perm ∧
        (x.ext = true → spOf (osSpEntries (osCfgR m ri) A0 D ++ E) (.n x.tok) = x.s.state) := fun x hx =>
    ⟨hin (.n (x.out + 2), x.s.perm) (List.mem_flatMap.mpr ⟨x, hx, List.mem_cons_self⟩),
      fun he => hin (.n x.tok, x.s.state) (List.mem_flatMap.mpr ⟨x, hx, List.mem_cons_of_mem _ (by simp [he])⟩)⟩
  refine ⟨⟨?_, hsite⟩, fun q hq => spOf_mem hnd (List.mem_append_right _ hq)⟩
  obtain ⟨lv, rest, hl, hf⟩ : ∃ lv rest, (osCfgR m ri).levels = lv :: rest ∧ 0 < lv.folds := by
    revert hfold
    cases (osCfgR m ri).levels with
    | nil => intro h; cases h
    | cons lv rest => intro h; exact ⟨lv, rest, rfl, by simpa using h⟩
  obtain ⟨x, l, he, hext, hst⟩ := osSites_head (osCfgR m ri) A0 D hl (n := lv.folds - 1) (by omega)
  have ht : x.tok = 1 := by
    have := congrArg (fun l => (List.head? l).map (·.2)) hk
    simp only [he, List.map_cons, List.head?_cons, Option.map_some, OsSite.key] at this
    rw [← this] at hhd
    simp only [Option.some.injEq, Prod.mk.injEq] at hhd
    exact hhd.2
  have h1 := (hsite x (by rw [he]; exact List.mem_cons_self)).2 hext
  rw [ht, hst] at h1
  exact h1

end
end LeanVM.Guest.B1.Whir
