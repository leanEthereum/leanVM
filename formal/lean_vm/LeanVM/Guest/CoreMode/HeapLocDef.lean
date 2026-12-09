/-
  LeanVM.Guest.CoreMode.HeapLocDef

  The rows an atom of the lean heap walk defines hold after it: a load's cell, a product's, quotient's, copy's or
  constant's monomial, a sum, a heap hint's run.
-/

module

public import LeanVM.Guest.CoreMode.HeapLocRows

/-!
# Rows defined by atoms

On a path that does not get stuck and whose events hold, its atoms all of the certificate's kind (`Sem.Ok`), the row an atom's item defines holds from the next
position (`atom_def`, `rows_ok`'s `hdef` at an atom), from the rows live at the atom (`GoodAt`): a `load`'s cell
written (`W`, `load_row`), the monomial of a `mul`'s product or quotient, of a `copy`'s or `assertEq`'s value, of a
`const`, of a read naming a ghost or taking the word stored at its cell (`E`, `ghost_row`, `stored_row`), an `add`'s
sum (`A`), a heap hint's run (`R`).
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local

@[expose] public noncomputable section

/-- **A path of a body that does not get stuck, its events holding.** -/
structure Sem.Ok (S : Sem) : Prop where
  ns : Memory.walk S.σ S.ss ≠ .stuck
  hold : ∀ e ∈ (Memory.walk S.σ S.ss).evs, e.Holds S.rd S.σ
  /-- Every atom is of the certificate's kind (`entryOk_kind`). -/
  kd : ∀ a, S.H.kindOk a = true

/-- An event a run statement makes holds. -/
theorem Sem.Ok.ev {S : Sem} (hS : S.Ok) {q : ℕ} {s : Stmt} {c : Ctx} (hat : S.At q s c) (hr : S.Runs q) {e : Ev}
    (he : EvAt S.σ s e) : e.Holds S.rd S.σ := by
  refine hS.hold e ?_
  rw [← walkP_evs 0]
  exact List.mem_map.mpr ⟨_, mem_walkP hat hr (walkP_ne_stuck hS.ns) he, rfl⟩

theorem vIs_eq {v : V} {k : ℕ} (h : vIs v k = true) : v = V.n k := by
  unfold vIs at h
  split at h
  · rename_i n hn; rw [vnum_eq hn, beq_t h]
  · cases h

theorem pk2V_eq {d s : V} {c : ℕ} (h : pk2V d s c = true) : d = V.n (c % 2097152) ∧ s = V.n (c / 2097152) := by
  unfold pk2V at h
  split at h
  · rename_i d' s' hd hs
    simp only [Bool.and_eq_true] at h
    have h1 := blt_t h.1.1; have h2 := blt_t h.1.2; have h3 := beq_t h.2
    unfold pk2 at h3
    rw [vnum_eq hd, vnum_eq hs]
    exact ⟨by congr 1; omega, by congr 1; omega⟩
  · cases h

theorem pk3V_eq {d a b : V} {c : ℕ} (h : pk3V d a b c = true) :
    d = V.n (c % 2097152) ∧ a = V.n (c / 2097152 % 2097152) ∧ b = V.n (c / 4398046511104) := by
  unfold pk3V at h
  split at h
  · rename_i d' a' b' hd ha hb
    simp only [Bool.and_eq_true] at h
    have h1 := blt_t h.1.1.1; have h2 := blt_t h.1.1.2; have h3 := blt_t h.1.2; have h4 := beq_t h.2
    unfold pk3 at h4
    rw [vnum_eq hd, vnum_eq ha, vnum_eq hb]
    exact ⟨by congr 1; omega, by congr 1; omega, by congr 1; omega⟩
  · cases h

/-- What may be expected at an atom: nothing, witnesses of cells and runs, a join's sources. -/
def ExA : Ex → Prop
  | .rdef .. | .qdef .. | .witQ .. | .fac .. | .ptsP .. => False
  | .cells _ nx | .mem _ _ nx | .pts _ _ _ nx | .witR _ _ _ _ nx | .runs _ _ _ _ _ _ nx => ExA nx
  | _ => True

theorem exA_cellsEx {l : List CCell} {nx : Ex} (h : ExA nx) : ExA (cellsEx l nx) := by
  unfold cellsEx; split <;> exact h

theorem exA_witAt {g : G} {fs : List Fr} {x cw : ℕ} {nx e : Ex} (h : witAt g fs x cw nx = some e) (hn : ExA nx) :
    ExA e := by
  rcases witAt_cases h with ⟨-, rfl⟩ | ⟨-, -, l, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ |
    ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
  exacts [hn, exA_cellsEx hn, hn, hn, hn, hn, hn]

theorem exA_ptsNext {c S n : ℕ} {nx e : Ex} (h : ptsNext c S n nx = some e) (hn : ExA nx) : ExA e := by
  unfold ptsNext at h
  rcases kif_or h with ⟨-, h⟩ | ⟨-, h⟩
  · cases h; exact hn
  · obtain ⟨-, h⟩ := kif_some h; cases h; exact hn

theorem exA_ptsEx {c S lo hi : ℕ} {nx e : Ex} (h : ptsEx c S lo hi nx = some e) (hn : ExA nx) : ExA e := by
  unfold ptsEx at h
  rcases kif_or h with ⟨-, h⟩ | ⟨-, h⟩
  · cases h; exact hn
  · rw [Exec.natSeq_eq] at h; obtain ⟨-, h⟩ := kif_some h; cases h; exact hn

theorem exA_runsNext {c S lo hi d n : ℕ} {nx e : Ex} (h : runsNext c S lo hi d n nx = some e) (hn : ExA nx) :
    ExA e := by
  unfold runsNext at h
  rcases kif_or h with ⟨-, h⟩ | ⟨-, h⟩
  · cases h; exact hn
  · obtain ⟨-, h⟩ := kif_some h; cases h; exact hn

theorem exA_witRV {g : G} {q : ℕ} {fs : List Fr} {x c0 S lo hi : ℕ} {nx e : Ex} (h : WitRV g q fs x c0 S lo hi nx e)
    (hn : ExA nx) : ExA e := by
  cases h with
  | pts _ _ _ _ _ he => exact exA_ptsEx he hn
  | _ => exact hn

theorem exA_srcEx (r lv : ℕ) (l : List (ℕ × ℕ × Bool)) : ExA (srcEx r lv l) := by
  unfold srcEx; split <;> trivial

/-- **At an atom** nothing but witnesses or a join's sources is expected. -/
theorem path_atom {g : G} {q : ℕ} {a : Atom} {c : Ctx} {pp fs : List Fr} {cn0 : Cn} {cu0 : Cur} {cn : Cn} {cu : Cur}
    {L : List ℕ} {ex : Ex} (h : Path g q (some (.atom a)) c pp fs cn0 cu0 .none L cn cu ex) : ExA ex := by
  induction h with
  | refl => trivial
  | @tail L cn cu ex x cn' cu' ex' _ ho ih =>
    cases one_view ho with
    | wit he => exact exA_witAt he trivial
    | pts hn he => exact exA_witAt he (exA_ptsNext hn ih)
    | runs hn h => exact exA_witRV h (exA_runsNext hn ih)
    | ptsP => exact ih.elim
    | ptsQ => exact ih.elim
    | mem => exact ih
    | cells => exact exA_cellsEx ih
    | witR h => exact exA_witRV h ih
    | witQ => exact ih.elim
    | rdef => exact ih.elim
    | qdef => exact ih.elim
    | facEnd => exact ih.elim
    | facMid => exact ih.elim
    | src => exact exA_srcEx ..
    | fact => trivial
    | base => trivial
    | eqn => trivial
    | sel => trivial
    | joinW => exact exA_srcEx ..
    | joinR => exact exA_srcEx ..
    | stmt _ _ _ hs h =>
      cases hs
      cases stmtItem_view h with
      | load => cases Nat.beq (fld x 169 18446744073709551616) 1 <;> trivial
      | loadW => cases Nat.beq (fld x 169 18446744073709551616) 1 <;> trivial
      | loadE => trivial
      | log2 => trivial
      | mul => trivial
      | copy => trivial
      | const => trivial
      | add => trivial
      | hint => trivial
      | call hs => cases hs
      | callIf hs => cases hs
      | ret hs => cases hs
      | loopRet hs => cases hs

variable {g : G} {S : Sem}

/-- **A load's `W` row** (kind 7, `W[r4]`): its cell written after the load, its word the loaded value's. -/
theorem load_row {q : ℕ} (hS : S.Ok) (hG : GoodAt g.T S q) {d ptr : V} {off : ℕ} {c : Ctx}
    (hat : S.At q (.atom (.load d ptr off)) c) (hr : S.Runs q) {x : ℕ}
    (hI : defItem g.T x 7 q (fld x 89 1048576) (fld x 25 18446744073709551616) = true) (hlv : fld x 297 16 = 0)
    (hptr : vIs ptr (fld x 109 1048576) = true) (hoff : fld x 129 1048576 = off) (hn : fld x 149 1048576 ≠ 1048575)
    (hY : fld x 305 18446744073709551616 = 0 ∨ vIs d (fld x 305 18446744073709551616 - 1) = true) :
    S.Hd (rowF g.T 0 (fld x 149 1048576)) (q + 1) := by
  have hl := defW_load hG.E hI hlv
  obtain ⟨-, hc, -, hv⟩ := hl.2 hn
  have hld : LoadHolds S.rd (S.σ ptr) off (S.σ d) := hS.ev hat hr rfl
  show (HFact.wv (dec g.T (lane g.T.W (3 * fld x 149 1048576))) (lane g.T.W (3 * fld x 149 1048576 + 2))).Holds
    S.rd (S.W (q + 1)) S.σ
  rw [hc, hv]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [hl.1, ← vIs_eq hptr, hoff]
    exact .inl (wAt_after hat hr hS.ns (e := .atom (.load d ptr off)) rfl ⟨hS.kd _, rfl⟩)
  · rcases hY with hY | hY
    · omega
    · rw [hk, Nat.add_sub_cancel] at hY
      rw [hl.1, ← vIs_eq hptr, hoff, ← vIs_eq hY]
      exact hld.2

/-- **A read naming a ghost's `E` row** (kind 7, `hv = 2`, `E[Vl]`): the loaded value is ghost `Vh`'s word, the
word at own parameter word `gw[Z]`'s cell (`GwOk`). -/
theorem ghost_row {q : ℕ} (hS : S.Ok) (hgw : GwOk g.own S.rd S.σ) (hG : GoodAt g.T S q) {d ptr : V} {off : ℕ} {c : Ctx}
    (hat : S.At q (.atom (.load d ptr off)) c) (hr : S.Runs q) {cn : Cn} {x : ℕ}
    (hI : defItem g.T x 7 q (fld x 89 1048576) (fld x 25 18446744073709551616) = true) (hlv : fld x 297 16 = 0)
    (hptr : vIs ptr (fld x 109 1048576) = true) (hoff : fld x 129 1048576 = off) (hv : fld x 301 16 = 2)
    (hY : fld x 305 18446744073709551616 = 0 ∨ vIs d (fld x 305 18446744073709551616 - 1) = true)
    (hg : gwOk g cn x = true) : ∀ W, (envOf g.T (fld x 389 4294967296)).Holds S.rd W S.σ := by
  obtain ⟨hY0, -, he, hb, -⟩ := dLoad_ghost (def_load hI) hv
  obtain ⟨-, cc, hz, hcv⟩ := gwOk_spec hg
  have hld : LoadHolds S.rd (S.σ ptr) off (S.σ d) := hS.ev hat hr rfl
  have hd : d = V.n (fld x 305 18446744073709551616 - 1) := vIs_eq (hY.resolve_left (by omega))
  intro W
  unfold envOf
  rw [he, dec_isBase hb, show (⟨[(GB + fld x 421 4294967296, 1)], 0⟩ : CCell) =
    baseC (GB + fld x 421 4294967296) from rfl]
  refine HFact.env_of_valW ?_
  rw [valW_baseC]
  show S.σ (V.n (fld x 305 18446744073709551616 - 1)) = _
  rw [← hd]
  refine (hgw cc _ (by rw [nth_eq] at hz; exact List.mem_of_getElem? hz) _ ?_).symm
  have hA : cc.addrW (vw S.σ) = (dec g.T (fld x 25 18446744073709551616)).addr S.σ := by
    rw [addr_eq, CCell.addrW, CCell.addrW, valW_cellV hcv]
  rw [hA, (defW_load hG.E hI hlv).1, ← vIs_eq hptr, hoff]
  exact hld.2

/-- **A read taking the word stored at its cell** (kind 7, `hv = 3`, `E[Vl]`): memory is written once, so the loaded
value is the value `u` whose word `W[Vh]` says is at the cell, of `E[Z]`'s cell. -/
theorem stored_row {q : ℕ} (hS : S.Ok) (hG : GoodAt g.T S q) {d ptr : V} {off : ℕ} {c : Ctx}
    (hat : S.At q (.atom (.load d ptr off)) c) (hr : S.Runs q) {x : ℕ}
    (hI : defItem g.T x 7 q (fld x 89 1048576) (fld x 25 18446744073709551616) = true) (hlv : fld x 297 16 = 0)
    (hptr : vIs ptr (fld x 109 1048576) = true) (hoff : fld x 129 1048576 = off) (hv : fld x 301 16 = 3)
    (hY : fld x 305 18446744073709551616 = 0 ∨ vIs d (fld x 305 18446744073709551616 - 1) = true) :
    ∀ W, (envOf g.T (fld x 389 4294967296)).Holds S.rd W S.σ := by
  obtain ⟨hY0, hw, hc, hl, hu, hz, he, hb, -⟩ := dLoad_stored (def_load hI) hv
  have hld : LoadHolds S.rd (S.σ ptr) off (S.σ d) := hS.ev hat hr rfl
  have hd : d = V.n (fld x 305 18446744073709551616 - 1) := vIs_eq (hY.resolve_left (by omega))
  have hW := (hG.W _ hw hl).2 (lane g.T.W (3 * fld x 421 4294967296 + 2) - 1) (by omega)
  rw [hc, (defW_load hG.E hI hlv).1, ← vIs_eq hptr, hoff] at hW
  have hdu := Option.some.inj (hld.2.symm.trans hW)
  intro W
  unfold envOf
  rw [he, hb]
  refine HFact.env_of_valW ?_
  rw [← hG.env hz]
  show S.σ (V.n (fld x 305 18446744073709551616 - 1)) = S.σ (V.n _)
  rw [← hd, hdu]

/-- **The row an atom's item defines holds after it**, from the rows live at the atom. -/
theorem atom_def (W : Wk g S.ss) (hS : S.Ok) (hgw : GwOk g.own S.rd S.σ) (hp : g.pows.Ok) (h0 : B0 g.T)
    (hM : prodsOk g.T = true) {i r q : ℕ} {a : Atom} {c : Ctx} (hi : i ≤ 7) (hd : DefAt W i r q (.atom a) c)
    (hG : GoodAt g.T S q) (hr : S.Runs q) : S.Hd (rowF g.T i r) (q + 1) := by
  obtain ⟨hat, fs, cn1, cu1, ex1, x, cn2, cu2, ex2, L1, L2, cnE, cuE, -, hx, -, -, hxq, hpa, ho, e1, e2, -, h11, h13,
    h16, h9, h10⟩ := hd
  have hIx := W.hI x hx
  have hev : ∀ e, EvAt S.σ (.atom a) e → e.Holds S.rd S.σ := fun e he ↦ hS.ev hat hr he
  subst hxq
  cases one_view ho with
  | wit => omega
  | witR => omega
  | witQ => omega
  | pts => omega
  | runs => omega
  | ptsP => omega
  | ptsQ => omega
  | mem => omega
  | cells => omega
  | facEnd => omega
  | facMid => omega
  | src => omega
  | rdef => exact (path_atom hpa).elim
  | qdef => exact (path_atom hpa).elim
  | fact hk => exact absurd hk h11
  | base hk => exact absurd hk h13
  | eqn hk hlv => exact absurd hlv (h9 hk)
  | sel hk hlv => exact absurd hlv (h10 hk)
  | joinW hk => exact absurd hk h16
  | joinR hk => exact absurd hk h16
  | stmt _ _ _ hs hst =>
    cases hs
    cases stmtItem_view hst with
    | load => have := bump_idx (bump_k cn1 _) hi (by rw [e1, e2]); omega
    | log2 => have := bump_idx (bump_k cn1 _) hi (by rw [e1, e2]); omega
    | @loadW d ptr off hs hk _ hlv hptr hoff _ hn h85 _ hY =>
      cases hs
      obtain rfl := bump_idx (bump_wk cn1) hi (by rw [e1, e2])
      obtain rfl : fld x 149 1048576 = r := h85.trans e1
      exact load_row hS hG hat hr (item_k hIx hk (by omega)) hlv hptr hoff hn hY
    | @loadE d ptr off hs hk _ hlv hptr hoff _ hv hE hn h85 _ hY =>
      cases hs
      have h2 := loadE_ctr cn1 hi
      rw [e1, e2] at h2
      rcases (by split at h2 <;> omega : i = 0 ∨ i = 3) with rfl | rfl
      · obtain rfl : fld x 149 1048576 = r := h85.trans e1
        exact load_row hS hG hat hr (item_k hIx hk (by omega)) hlv hptr hoff hn hY
      · obtain rfl : fld x 389 4294967296 = r := hE.trans e1
        rcases hv with ⟨hv, hg⟩ | hv
        · exact ghost_row hS hgw hG hat hr (item_k hIx hk (by omega)) hlv hptr hoff hv hY hg _
        · exact stored_row hS hG hat hr (item_k hIx hk (by omega)) hlv hptr hoff hv hY _
    | @mul d a' b hs h25 _ hk =>
      cases hs
      obtain rfl := bump_idx (bump_e cn1) hi (by rw [e1, e2])
      obtain rfl : fld x 89 1048576 = r := h25.trans e1
      have hm : S.σ d = S.σ a' * S.σ b := hev _ rfl
      rcases hk with ⟨hk, hpk⟩ | ⟨hk, hpk | hpk⟩
      · obtain ⟨rfl, rfl, rfl⟩ := pk3V_eq hpk
        exact (defE_mul hM hG (item_k hIx hk (by omega)) hm).2.2 _
      · obtain ⟨rfl, rfl, rfl⟩ := pk3V_eq hpk
        exact (defE_div h0 hG (item_k hIx hk (by omega)) hm).2.2 _
      · obtain ⟨rfl, rfl, rfl⟩ := pk3V_eq hpk
        exact (defE_div h0 hG (item_k hIx hk (by omega)) (by rw [hm, mul_comm])).2.2 _
    | @copy d s0 hs hk h25 _ hpk =>
      obtain rfl := bump_idx (bump_e cn1) hi (by rw [e1, e2])
      obtain rfl : fld x 89 1048576 = r := h25.trans e1
      have heq : S.σ d = S.σ s0 := by
        rcases hs with hs | hs <;> cases hs
        · exact hev _ rfl
        · exact char2_eq (hev _ rfl)
      rcases hpk with hpk | hpk <;> obtain ⟨rfl, rfl⟩ := pk2V_eq hpk
      · exact (defE_copy hG (item_k hIx hk (by omega)) heq).2.2 _
      · exact (defE_copy hG (item_k hIx hk (by omega)) heq.symm).2.2 _
    | @const d e hs hk h25 _ hd hpow =>
      cases hs
      obtain rfl := bump_idx (bump_e cn1) hi (by rw [e1, e2])
      obtain rfl : fld x 89 1048576 = r := h25.trans e1
      have he : S.σ d = e := hev _ rfl
      rw [vIs_eq hd, powOf_ok hp hpow] at he
      exact (defE_const h0 (item_k hIx hk (by omega)) he).2.2 _
    | @add d a' b hs hk _ h25 _ hpk =>
      cases hs
      obtain rfl := bump_idx (bump_a cn1) hi (by rw [e1, e2])
      obtain rfl : fld x 89 1048576 = r := h25.trans e1
      have hsum : S.σ d = S.σ a' + S.σ b := hev _ rfl
      have h := def_add (item_k hIx hk (by omega))
      simp only [dAdd, Bool.and_eq_true] at h
      obtain ⟨rfl, rfl, rfl⟩ := pk3V_eq hpk
      show S.σ (V.n (lane g.T.A (2 * fld x 89 1048576) % 2097152)) =
        (baseC (lane g.T.A (2 * fld x 89 1048576) / 2097152 % 2097152)).valW (vw S.σ) +
          (baseC (lane g.T.A (2 * fld x 89 1048576) / 4398046511104)).valW (vw S.σ)
      rw [beq_t h.1.2, valW_baseC, valW_baseC]
      exact hsum
    | @hint h ptr off len hs hh hk h25 _ hptr hoff hlen =>
      cases hs
      obtain rfl := bump_idx (bump_r cn1) hi (by rw [e1, e2])
      obtain rfl : fld x 89 1048576 = r := h25.trans e1
      refine (defR_hint h0 hG (item_k hIx hk (by omega))).2.2 _ fun k hk' ↦ ?_
      rw [← vIs_eq hptr, hoff]
      exact .inl (wAt_after hat hr hS.ns (e := .atom (.hint h)) rfl
        ⟨hS.kd _, ptr, off, len, hh, k, hlen ▸ hk', rfl⟩)
    | call hs => cases hs
    | callIf hs => cases hs
    | ret hs => cases hs
    | loopRet hs => cases hs

end

end LeanVM.Guest.CoreMode.HLoc
