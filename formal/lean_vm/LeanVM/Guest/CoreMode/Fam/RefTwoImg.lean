/-
  LeanVM.Guest.CoreMode.Fam.RefTwoImg

  The reference and its shadow: a built reference's tree, its temporaries re-read, re-tokened by `W1` and by `W2`,
  each re-built (`refOf`), their memories related (`related_two`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefRetokSrc
public import LeanVM.Guest.CoreMode.Fam.RefTwinWrites
public import LeanVM.Guest.CoreMode.Fam.RefTyped
import LeanVM.Guest.Memory.GuestExtra
import LeanVM.Guest.Memory.GuestFresh
import LeanVM.Guest.Memory.HonestRead
import LeanVM.Semantics.Lemmas

/-!
# The reference and its shadow

From a built reference `r0` (`RefOut`), its tree with its temporaries re-read, re-tokened by `W` (`retokSrc`), on
its memory with the heap's token cells re-tokened (`retokImg`) is a source (`refSrc_retok`); `twoRef W` is the
reference built from it (`refOf`). For two token word maps `W1`, `W2`, the two re-tokened trees are twins
(`retemp_retok_twin`: the pass gives each the creators of `r0`'s tree, `retokOut_sameT`), and so are the built
references' trees (`twin_retemp_tv`). Each built memory holds at every written word the word the
temporaries' resolution (`resolveF` over the fixed words and the extension's) gives there
(`honestX_retempE_of`), the two resolutions are related word by word (`resolveF_rel`: the chains are the same,
`tempsOn_rel`; the fixed words related, `fixedW_rel`), and the two memories write at the same words
(`writes_addr`), so they hold one word or one token's two words at each (`related_two`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

section

open LeanVM.Guest.B2C

variable {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool}

/-- The source of `twoRef`: `r0`'s tree, its temporaries re-read, re-tokened by `W`. -/
noncomputable abbrev twoSrc (tk : FnId → V → Bool) (r0 : Ref) (W : ℕ → E) : Tree := retokSrc tk r0 W

/-- The memory of the source of `twoRef`. -/
noncomputable abbrev twoMem (tk : FnId → V → Bool) (r0 : Ref) (W : ℕ → E) :
    MemoryImage (logMem ((twoSrc tk r0 W).total fs)) :=
  retokImg W (r0.T.retokOut coreProgram tk).H r0.img (logMem ((twoSrc tk r0 W).total fs))

/-- **The reference re-tokened by `W`**: `r0`'s tree, its temporaries re-read, re-tokened, re-built on `r0`'s memory
with the heap's token cells re-tokened. -/
noncomputable def twoRef (tk : FnId → V → Bool) (r0 : Ref) (W : ℕ → E) : Ref :=
  refOf r0.iv r0.s r0.w (twoSrc tk r0 W) (twoMem tk r0 W)

/-- The words of the resolution of `twoRef`'s temporaries: the fixed words of its source and its extension's. -/
def twoW (tk : FnId → V → Bool) (r0 : Ref) (W : ℕ → E) (x : K) (w : E) : Prop :=
  FixedW coreProgram fs cert H C r0.hdr (twoSrc tk r0 W) x w ∨
    (x, w) ∈ refX r0.hdr (twoSrc tk r0 W) (twoMem tk r0 W)

/-- **The resolution of `twoRef`'s temporaries.** -/
noncomputable def twoF (tk : FnId → V → Bool) (r0 : Ref) (W : ℕ → E) : K → E :=
  resolveF (twoW tk r0 W) (TempsOn coreProgram fs H r0.hdr (twoSrc tk r0 W)) (tempCell cert) (fun τ => τ.2.2)

variable {r0 : Ref}

/-! ## Twins -/

/-- **Two valuations agreeing with a node's off the temporaries, re-tokened by its creators**, which are below `N`,
are twins. -/
theorem tv_tokVal (hTT : TokTyped coreProgram tk tr) {Wa Wb : ℕ → E} {N : ℕ} :
    ∀ (b : Bool) (f : FnId) (σ σ1 σ2 : Val) (ci : V → ℕ), (∀ v, v ∉ coreProgram.temps f → σ1 v = σ v) →
      (∀ v, v ∉ coreProgram.temps f → σ2 v = σ v) → (b = false → σ1 = σ ∧ σ2 = σ) →
      NamedB coreProgram tk N b f σ ci → TV tk Wa Wb N tT b f (tokVal tk Wa f σ1 ci) (tokVal tk Wb f σ2 ci) := by
  intro b f σ σ1 σ2 ci h1 h2 hp hQ
  refine ⟨fun v hv => ?_, ?_, fun _ _ _ => trivial⟩
  · have hk : tk f v = false := by
      cases h : tk f v
      · rfl
      · exact absurd (Or.inl h) hv
    have ht : v ∉ coreProgram.temps f := fun ht => hv (Or.inr ht)
    rw [tokVal_of_false hk, tokVal_of_false hk, h1 v ht, h2 v ht]
  · cases b with
    | false =>
      obtain ⟨rfl, rfl⟩ := hp rfl
      intro fn hf p hp htp
      exact ⟨ci p, hQ fn hf p hp htp, tokVal_of_true htp, tokVal_of_true htp⟩
    | true =>
      obtain ⟨fn, es, vs, hf, hw, hn⟩ := hQ
      refine ⟨fn, es, vs, hf, ?_, fun p htp hp => ⟨ci p, hn p htp hp, tokVal_of_true htp, tokVal_of_true htp⟩⟩
      rw [walk_congr_conds fn.body fun v hv => (tokVal_of_false (by
        rw [← Program.id_of_find? hf]; exact hTT.conds fn (List.mem_of_find?_eq_some hf) v hv)).trans
        (h1 v (not_temp_of_uses hf (condsList_sub_uses _ v hv)))]
      exact hw

/-- **A valid tree's re-chosen trees, re-tokened by any two token word maps, are twins**, its heap's accesses
agreeing. -/
theorem retemp_retok_twin (hTT : TokTyped coreProgram tk tr) (hU : KeccakUsesTyped coreProgram tk) {rd : Reader}
    {t : Tree} (hv : t.Valid coreProgram rd [] []) (hok : (t.retokOut coreProgram tk).ok)
    (νa νb : ℕ → FnId → Val → V → E) (pos : ℕ × ℕ) (Wa Wb : ℕ → E) :
    ((t.retemp coreProgram fs νa pos).retok coreProgram tk Wa).Twin (TV tk Wa Wb (t.retokOut coreProgram tk).n tT)
      ((t.retemp coreProgram fs νb pos).retok coreProgram tk Wb) :=
  twin_toTree_sameT (tv_tokVal hTT) _ _ _ (retokOut_sameT coreProgram_fresh hv pos)
    (retokOut_sameT coreProgram_fresh hv pos) (retokOut_named hTT hU hv hok).1

/-- **A valid tree re-tokened and its re-chosen tree re-tokened by the same words are twins.** -/
theorem retok_retemp_twin (hTT : TokTyped coreProgram tk tr) (hU : KeccakUsesTyped coreProgram tk) {rd : Reader}
    {t : Tree} (hv : t.Valid coreProgram rd [] []) (hok : (t.retokOut coreProgram tk).ok)
    (ν : ℕ → FnId → Val → V → E) (pos : ℕ × ℕ) (W : ℕ → E) :
    (t.retok coreProgram tk W).Twin (TV tk W W (t.retokOut coreProgram tk).n tT)
      ((t.retemp coreProgram fs ν pos).retok coreProgram tk W) := by
  have h := retemp_retok_twin hTT hU hv hok (fun _ _ σ v => σ v) ν pos W W
  rw [retemp_keep] at h
  exact h

section One

variable (hTT : TokTyped coreProgram tk tr) (hr0 : RefOut r0) (hok : r0.T.TokHeapOk coreProgram tk)
  (h01 : (r0.T.retokOut coreProgram tk).H (addressOfIndex 0) = none ∧
    (r0.T.retokOut coreProgram tk).H (addressOfIndex 1) = none) (W : ℕ → E)
include hTT hr0 hok h01

theorem twoSrc_ok : RefSrc r0.iv r0.s r0.w (twoSrc tk r0 W) (twoMem tk r0 W) := refSrc_retok hTT hr0 hok h01 W

theorem twoRef_ok : RefOut (twoRef tk r0 W) := refOf_spec (twoSrc_ok hTT hr0 hok h01 W)

/-- **`twoRef` holds the resolution's word at every word it writes.** -/
theorem twoRef_writes :
    ∀ q ∈ honestWrites coreProgram fs H C r0.hdr (twoRef tk r0 W).T ++ (twoRef tk r0 W).X,
      twoF tk r0 W q.1 = q.2 := by
  obtain ⟨hd, hh⟩ := refSrc_discharge (twoSrc_ok hTT hr0 hok h01 W)
  exact (honestX_retempE_of hd (extraFresh_guest _ _) hh).2.2.2.2

/-- **The resolution's words are one at each address.** -/
theorem twoW_functional : ∀ x w w', twoW tk r0 W x w → twoW tk r0 W x w' → w = w' := by
  obtain ⟨hd, hh⟩ := refSrc_discharge (twoSrc_ok hTT hr0 hok h01 W)
  obtain ⟨hc, hYF⟩ := honestX_words hd (extraFresh_guest _ _) hh
  intro x w w' h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hd.fixed_consistent h1 h2
  · exact hYF x w w' h1 h2
  · exact (hYF x w' w h2 h1).symm
  · exact hc _ h1 _ h2 rfl

/-- The source's heap hint words are words of the memory. -/
theorem twoSrc_hints {a : K} (ha : a ∈ hintWords coreProgram fs H r0.hdr (twoSrc tk r0 W)) :
    ∃ i : Fin (2 ^ logMem ((twoSrc tk r0 W).total fs)), a = addressOfIndex i := by
  obtain ⟨hd, hh⟩ := refSrc_discharge (twoSrc_ok hTT hr0 hok h01 W)
  obtain ⟨w, hw⟩ := (honestX_retempE_of hd (extraFresh_guest _ _) hh).2.2.2.1 a ha
  obtain ⟨i, hi, -⟩ := (MemoryImage.read_eq_some_iff hd.lt_64 _).mp hw
  exact ⟨i, hi⟩

end One

/-- The number of `KECCAK` atoms the pass over `r0`'s tree counts. -/
noncomputable abbrev twoN (tk : FnId → V → Bool) (r0 : Ref) : ℕ := (r0.T.retokOut coreProgram tk).n

section Two

variable (hTT : TokTyped coreProgram tk tr) (hU : KeccakUsesTyped coreProgram tk) (hA : ArmsTok tk)
  (hEx : ∀ f, ∀ p ∈ refExtra f, ¬ DV tk f ⟨[], 0, p.1⟩) (hr0 : RefOut r0) (hok : r0.T.TokHeapOk coreProgram tk)
  (h01 : (r0.T.retokOut coreProgram tk).H (addressOfIndex 0) = none ∧
    (r0.T.retokOut coreProgram tk).H (addressOfIndex 1) = none)

include hTT hU hr0 hok in
/-- **The two re-tokened sources are twins.** -/
theorem twoSrc_twin (Wa Wb : ℕ → E) :
    (twoSrc tk r0 Wa).Twin (TV tk Wa Wb (twoN tk r0) tT) (twoSrc tk r0 Wb) :=
  retemp_retok_twin hTT hU hr0.valid hok.1 (nuRead coreProgram (retokRd Wa (r0.T.retokOut coreProgram tk).H r0.rd0))
    (nuRead coreProgram (retokRd Wb (r0.T.retokOut coreProgram tk).H r0.rd0)) (0, r0.T.block fs coreProgram.loop) Wa Wb

include hTT hU hr0 hok in
/-- **`r0`'s tree re-tokened and the reference re-tokened by the same words are twins.** -/
theorem retok_twin_twoRef (W : ℕ → E) :
    (r0.T.retok coreProgram tk W).Twin (TV tk W W (twoN tk r0) tT) (twoRef tk r0 W).T := by
  have h := twin_retemp_tv (ν1 := fun _ _ σ v => σ v)
    (ν2 := tempNu coreProgram fs cert H C r0.hdr (twoSrc tk r0 W)
      fun x w => (x, w) ∈ refX r0.hdr (twoSrc tk r0 W) (twoMem tk r0 W))
    (0, (twoSrc tk r0 W).block fs coreProgram.loop) (retok_retemp_twin hTT hU hr0.valid hok.1
      (nuRead coreProgram (retokRd W (r0.T.retokOut coreProgram tk).H r0.rd0)) (0, r0.T.block fs coreProgram.loop) W)
  rw [retemp_keep] at h
  exact h

include hTT hU hr0 hok in
/-- **The two re-tokened references' trees are twins.** -/
theorem twoRef_twin (Wa Wb : ℕ → E) :
    (twoRef tk r0 Wa).T.Twin (TV tk Wa Wb (twoN tk r0) tT) (twoRef tk r0 Wb).T := by
  have ht := twoSrc_twin hTT hU hr0 hok Wa Wb
  have hb : (twoSrc tk r0 Wb).block fs coreProgram.loop = (twoSrc tk r0 Wa).block fs coreProgram.loop :=
    twin_block ht
  show ((twoSrc tk r0 Wa).retemp coreProgram fs _ (0, (twoSrc tk r0 Wa).block fs coreProgram.loop)).Twin _
    ((twoSrc tk r0 Wb).retemp coreProgram fs _ (0, (twoSrc tk r0 Wb).block fs coreProgram.loop))
  rw [hb]
  exact twin_retemp_tv _ ht

theorem twoSrc_total (W : ℕ → E) : (twoSrc tk r0 W).total fs = r0.T.total fs := retokSrc_total tk r0 W

include hTT hU hr0 hok h01 in
/-- The re-tokened memories at a heap hint word: one word, or one token's two words. -/
theorem twoMem_rel (Wa Wb : ℕ → E) {x : K} (hx : x ∈ hintWords coreProgram fs H r0.hdr (twoSrc tk r0 Wa)) :
    RW Wa Wb (twoN tk r0) (((twoMem tk r0 Wa).read x).getD 0) (((twoMem tk r0 Wb).read x).getD 0) := by
  obtain ⟨i, rfl⟩ := twoSrc_hints hTT hr0 hok h01 Wa hx
  have h64 : r0.κ < 64 := by
    show logMem (r0.T.total fs) < 64
    have := logMem_le_maxLogMem hr0.tsize; unfold maxLogMem at this; omega
  have hκa : logMem ((twoSrc tk r0 Wa).total fs) = r0.κ := by rw [twoSrc_total]
  have hκb : logMem ((twoSrc tk r0 Wb).total fs) = r0.κ := by rw [twoSrc_total]
  have ha := (retokImg_read (W := Wa) (Hc := (r0.T.retokOut coreProgram tk).H) (hκa ▸ h64) hκa r0.img
    ⟨i, rfl⟩).1
  have hb := (retokImg_read (W := Wb) (Hc := (r0.T.retokOut coreProgram tk).H) (hκb ▸ h64) hκb r0.img
    ⟨⟨i, by rw [hκb, ← hκa]; exact i.2⟩, rfl⟩).1
  rw [ha, hb]
  cases hc : (r0.T.retokOut coreProgram tk).H (addressOfIndex i) with
  | none => rw [retokRd_none hc, retokRd_none hc]; exact RW.refl _
  | some c =>
    rw [retokRd_some hc, retokRd_some hc]
    exact Or.inr ⟨c, (retokOut_named hTT hU hr0.valid hok.1).2 _ c hc, rfl, rfl⟩

include hTT hU hEx hr0 hok h01 in
/-- **The resolutions' words correspond**: each of one re-tokening has one of the other at its address. -/
theorem twoW_rel (hA : ArmsTok tk) (Wa Wb : ℕ → E) {x : K} {w : E} (hw : twoW tk r0 Wa x w) :
    ∃ w', twoW tk r0 Wb x w' ∧ RW Wa Wb (twoN tk r0) w w' := by
  have ht := twoSrc_twin hTT hU hr0 hok Wa Wb
  rcases hw with hw | hw
  · obtain ⟨w', h1, h2⟩ := fixedW_rel hTT hA ht hw
    exact ⟨w', Or.inl h1, h2⟩
  · rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨a, ha, he⟩ := List.mem_map.mp hw
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨((twoMem tk r0 Wb).read a).getD 0, Or.inr (List.mem_append_left _ (List.mem_map.mpr
        ⟨a, hintWords_twin hTT ht ha, rfl⟩)), twoMem_rel hTT hU hr0 hok h01 Wa Wb ha⟩
    · exact ⟨w, Or.inr (List.mem_append_right _ (extraWrites_twin hTT hEx ht hw)), RW.refl _⟩

include hTT hU hr0 hok h01 in
/-- **The two re-tokenings' temporaries follow one chain.** -/
theorem twoNext (Wa Wb : ℕ → E) (x : K) :
    nextR (TempsOn coreProgram fs H r0.hdr (twoSrc tk r0 Wa)) (tempCell cert) (fun τ => τ.2.2) x =
      nextR (TempsOn coreProgram fs H r0.hdr (twoSrc tk r0 Wb)) (tempCell cert) (fun τ => τ.2.2) x := by
  have ht := twoSrc_twin hTT hU hr0 hok Wa Wb
  obtain ⟨hd1, -⟩ := refSrc_discharge (twoSrc_ok hTT hr0 hok h01 Wa)
  exact nextR_congr (fun τ hτ => tempsOn_rel hTT ht hτ) (fun τ hτ => tempsOn_rel hTT (twin_symm hTT ht) hτ)
    (fun τ τ' h1 h2 he => hd1.temp_cell_inj h1 h2 he) x

include hTT hU hEx hr0 hok h01 in
/-- **The two resolutions are related word by word.** -/
theorem twoF_rel (hA : ArmsTok tk) (Wa Wb : ℕ → E) (x : K) :
    RW Wa Wb (twoN tk r0) (twoF tk r0 Wa x) (twoF tk r0 Wb x) := by
  have hex : ∀ y, (∃ w, twoW tk r0 Wa y w) ↔ ∃ w, twoW tk r0 Wb y w := fun y =>
    ⟨fun ⟨_, hw⟩ => (twoW_rel hTT hU hEx hr0 hok h01 hA Wa Wb hw).imp fun _ h => h.1,
      fun ⟨_, hw⟩ => (twoW_rel hTT hU hEx hr0 hok h01 hA Wb Wa hw).imp fun _ h => h.1⟩
  have hR : ∀ y w1 w2, twoW tk r0 Wa y w1 → twoW tk r0 Wb y w2 → RW Wa Wb (twoN tk r0) w1 w2 := by
    intro y w1 w2 h1 h2
    obtain ⟨w', hw', hr⟩ := twoW_rel hTT hU hEx hr0 hok h01 hA Wa Wb h1
    rw [twoW_functional hTT hr0 hok h01 Wb y w2 w' h2 hw']
    exact hr
  exact resolveF_rel (twoNext hTT hU hr0 hok h01 Wa Wb) hex hR (RW.refl 0) x

include hTT hU hEx hr0 hok in
/-- The extensions write at the same words. -/
theorem twoX_addr (Wa Wb : ℕ → E) :
    ∀ q ∈ (twoRef tk r0 Wa).X, ∃ q' ∈ (twoRef tk r0 Wb).X, q'.1 = q.1 := by
  have ht := twoSrc_twin hTT hU hr0 hok Wa Wb
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨a, hintWords_twin hTT ht ha, rfl⟩), rfl⟩
  · exact ⟨q, List.mem_append_right _ (extraWrites_twin hTT hEx ht hq), rfl⟩

include hTT hU hEx hr0 hok h01 in
/-- **The reference and its shadow are related** (`Related`): at each cell one word, or the two words of one
token below the count. -/
theorem related_two (hA : ArmsTok tk) (W1 : ℕ → E) :
    Related W1 (twoN tk r0) (twoRef tk r0 W1).img (twoRef tk r0 (fun j => W1 j + 1)).img := by
  set W2 : ℕ → E := fun j => W1 j + 1
  have hc : ∀ W, Consistent (honestWrites coreProgram fs H C r0.hdr (twoRef tk r0 W).T ++ (twoRef tk r0 W).X) :=
    fun W => by
      obtain ⟨rd, -, hX⟩ := (twoRef_ok hTT hr0 hok h01 W).ok.honest
      exact hX.consistent
  have htot : ∀ W, (twoRef tk r0 W).T.total fs = r0.T.total fs := fun W => by
    show ((twoSrc tk r0 W).retemp coreProgram fs _ _).total fs = _
    rw [total_retemp, twoSrc_total]
  have h64 : logMem ((twoRef tk r0 W1).T.total fs) < 64 := by
    rw [htot]; have := logMem_le_maxLogMem hr0.tsize; unfold maxLogMem at this; omega
  have hcorr : ∀ Wa Wb, ∀ q1 ∈ honestWrites coreProgram fs H C r0.hdr (twoRef tk r0 Wa).T ++ (twoRef tk r0 Wa).X,
      ∃ q2 ∈ honestWrites coreProgram fs H C r0.hdr (twoRef tk r0 Wb).T ++ (twoRef tk r0 Wb).X, q2.1 = q1.1 := by
    intro Wa Wb q1 hq1
    rcases List.mem_append.mp hq1 with hq | hq
    · obtain ⟨q2, hq2, he⟩ := writes_addr hTT hA (twoRef_twin hTT hU hr0 hok Wa Wb) q1 hq
      exact ⟨q2, List.mem_append_left _ hq2, he⟩
    · obtain ⟨q2, hq2, he⟩ := twoX_addr hTT hU hEx hr0 hok Wa Wb q1 hq
      exact ⟨q2, List.mem_append_right _ hq2, he⟩
  intro c
  have := image_rel2 (Rv := RW W1 W2 (twoN tk r0)) (κ1 := logMem ((twoRef tk r0 W1).T.total fs))
    (κ2 := logMem ((twoRef tk r0 W2).T.total fs)) (by rw [htot W1, htot W2]) h64 (RW.refl 0) (hc W1) (hc W2)
    (fun q1 hq1 => by
      obtain ⟨q2, hq2, he⟩ := hcorr W1 W2 q1 hq1
      refine ⟨q2, hq2, he, ?_⟩
      rw [← twoRef_writes hTT hr0 hok h01 W1 q1 hq1, ← twoRef_writes hTT hr0 hok h01 W2 q2 hq2, he]
      exact twoF_rel hTT hU hEx hr0 hok h01 hA W1 W2 q1.1)
    (fun q2 hq2 => hcorr W2 W1 q2 hq2) (g ^ c)
  rcases this with ⟨h1, h2⟩ | ⟨w1, w2, h1, h2, hr⟩
  · left
    show (honestX coreProgram fs H C r0.hdr (twoRef tk r0 W2).T (twoRef tk r0 W2).X).read (g ^ c) =
      (honestX coreProgram fs H C r0.hdr (twoRef tk r0 W1).T (twoRef tk r0 W1).X).read (g ^ c)
    unfold honestX
    rw [h1, h2]
  · rcases hr with rfl | ⟨j, hj, rfl, rfl⟩
    · left
      show (honestX coreProgram fs H C r0.hdr (twoRef tk r0 W2).T (twoRef tk r0 W2).X).read (g ^ c) =
        (honestX coreProgram fs H C r0.hdr (twoRef tk r0 W1).T (twoRef tk r0 W1).X).read (g ^ c)
      unfold honestX
      rw [h1, h2]
    · right
      exact ⟨j, hj, h1, h2⟩

end Two

end

end

end LeanVM.Guest.EndExec
