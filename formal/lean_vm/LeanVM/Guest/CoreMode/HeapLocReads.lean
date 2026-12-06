/-
  LeanVM.Guest.CoreMode.HeapLocReads

  What the lean heap walk's items at a statement establish: a load's read written, every heap bit a `log2Ceil`
  reads, a return's returned words' monomials.
-/

module

public import LeanVM.Guest.CoreMode.HeapLocWit
public import LeanVM.Guest.CoreMode.HeapLocRows
import LeanVM.Guest.CoreMode.HeapLocDef
import LeanVM.Guest.TrieFacts

/-!
# Reads and returned words

Along the items of a position (`Steps`): a `load` with a read item (`fin`: one, where the certificate names a
witness) has its cell written (`steps_load`); a `log2Ceil` of heap bits has each bit it reads written
(`steps_bits`); a return's monomial items (kind 22) give its returned words (`steps_retM`), its guarantees over
values are written (`steps_postN`), its equation items (kind 22, `hv = 1`) give its equations (`steps_eq`).
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local
open LeanVM.Guest.Exec (natSeq_eq)

@[expose] public noncomputable section

variable {g : G} {S : Sem} {q : ℕ}

theorem k_setW (cn : Cn) (v : ℕ) : (cn.setW v).k = cn.k := by cases cn; rfl
theorem k_setR (cn : Cn) (v : ℕ) : (cn.setR v).k = cn.k := by cases cn; rfl
theorem k_setF (cn : Cn) (v : ℕ) : (cn.setF v).k = cn.k := by cases cn; rfl
theorem k_setE (cn : Cn) (v : ℕ) : (cn.setE v).k = cn.k := by cases cn; rfl
theorem k_setQ (cn : Cn) (v : ℕ) : (cn.setQ v).k = cn.k := by cases cn; rfl
theorem k_setK (cn : Cn) (v : ℕ) : (cn.setK v).k = v := by cases cn; rfl

/-- **A read item's cell** (kind 7, `lv = 0`, a witness after it): written at `q`, the pointer's cell plus `r3`. -/
theorem read_w (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {fs : List Fr} (hpo : PathOk g S fs)
    {so : Option Stmt} {c : Ctx} {pp : List Fr} {x : ℕ} (hIx : item g.T x = true) (hxq : fld x 5 1048576 = q)
    (hk : x % 32 = 7) (hlv : fld x 297 16 = 0) {L : List ℕ} {cn : Cn} {cu : Cur} {cnE : Cn} {cuE : Cur}
    (hst : Steps g q so c pp fs L cn cu (.wit (fld x 25 18446744073709551616)) cnE cuE) (hgq : Gd S (guardAt so))
    (hI : ∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) :
    S.W q (cellAt S.σ (V.n (fld x 109 1048576)) (fld x 129 1048576)) := by
  have hw : S.Hd (.w (dec g.T (fld x 25 18446744073709551616))) q := steps_obl h0 hp hG hpo hst hgq hI
  subst hxq
  rw [← (defW_load hG.E (item_k hIx hk (by omega)) hlv).1]
  exact hw

/-! ## Loads that are not reads -/

/-- **The reads' keys** (`keysGo`): above `lo`, strictly increasing, lane `i + j` of `K` the key of `l[j]`. -/
theorem keysGo_spec {T : Tabs} : ∀ {l : List (ℕ × List (ℕ × ℕ × Wit))} {i lo : ℕ}, keysGo T l i lo = true →
    (∀ r ∈ l, lo ≤ r.1) ∧ l.Pairwise (fun a b ↦ a.1 < b.1) ∧ ∀ j (hj : j < l.length), lane T.K (i + j) = l[j].1
  | [], _, _, _ => ⟨fun _ h ↦ (by cases h), .nil, fun _ hj ↦ (by cases hj)⟩
  | r :: l, i, lo, h => by
    have h' : (Nat.ble lo r.1 && Nat.beq (lane T.K i) r.1 && keysGo T l (i + 1) (r.1 + 1)) = true := h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    obtain ⟨hlo, hpw, hk⟩ := keysGo_spec h3
    refine ⟨fun r' hr' ↦ ?_, .cons (fun r' hr' ↦ hlo r' hr') hpw, fun j hj ↦ ?_⟩
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ble_t h1
      · have := hlo r' hr'; have := ble_t h1; omega
    · cases j with
      | zero => exact beq_t h2
      | succ j => rw [show i + (j + 1) = i + 1 + j by omega]; exact hk j (by simpa using hj)

/-- A word's reads in the trie of the reads are those of one of its entries. -/
theorem readT_get : ∀ (l : List (ℕ × List (ℕ × ℕ × Wit))) (t : Exec.Trie (List (ℕ × ℕ × Wit))) {k : ℕ}
    {b : List (ℕ × ℕ × Wit)}, Check.getF (readGo l t) k =
      some b → (∃ r ∈ l, r.1 = k ∧ r.2 = b) ∨ Check.getF t k = some b
  | [], _, _, _, h => .inr h
  | r :: l, t, _, _, h => by
    rw [show readGo (r :: l) t = readGo l (Check.setF r.2 Exec.indexDepth t r.1) from Exec.Trie.seq_eq _ _] at h
    rcases readT_get l _ h with ⟨r', hr', h1⟩ | h
    · exact .inl ⟨r', List.mem_cons_of_mem _ hr', h1⟩
    · rcases Check.getF_setF h with ⟨rfl, rfl⟩ | h
      · exact .inl ⟨r, List.mem_cons_self .., rfl, rfl⟩
      · exact .inr h

/-- **A load the walk takes for no read has no read witness** (`notRead`): its destination is no key of the reads,
or a key whose reads do not name its cell; the keys are the reads', strictly increasing (`entryOk`). -/
theorem notRead_none {H : HCert} (hK : g.T.nK = H.reads.length) (hk : keysGo g.T H.reads 0 0 = true)
    (hr : g.reads = H.reads) {d ptr : V} {off i hv : ℕ} (h : notRead g d ptr off i hv = true) :
    readWitT H.readT d ptr off = none := by
  obtain ⟨-, hpw, hlane⟩ := keysGo_spec hk
  simp only [Nat.zero_add] at hlane
  have hlt := List.pairwise_iff_getElem.mp hpw
  have hle : ∀ a b (ha : a < H.reads.length) (hb : b < H.reads.length), a ≤ b → H.reads[a].1 ≤ H.reads[b].1 :=
    fun a b ha hb hab ↦ by
      rcases Nat.eq_or_lt_of_le hab with rfl | hab
      · exact le_rfl
      · exact (hlt a b ha hb hab).le
  unfold notRead at h
  unfold readWitT
  cases hd : vnum d with
  | none => rw [hd] at h
  | some n =>
    rw [hd] at h
    dsimp only at h
    cases hp : vnum ptr with
    | none => rfl
    | some p =>
      dsimp only
      cases hg : Check.getF H.readT n with
      | none => rfl
      | some l' =>
        dsimp only
        obtain ⟨r, hrm, rfl, rfl⟩ := (readT_get H.reads .nil hg).resolve_right fun h ↦ by cases h
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrm
        cases h0 : Nat.beq hv 0
        · rw [h0] at h; dsimp only at h
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hi, hKi⟩, hf⟩ := h
          have hi := blt_t hi
          rw [hK] at hi
          have hKi := (hlane i hi).symm.trans (beq_t hKi)
          obtain rfl : i = j := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with h' | h'
            · have := hlt i j hi hj h'; omega
            · have := hlt j i hj hi h'; omega
          rw [hr, nth_eq, List.getElem?_eq_getElem hi, hp] at hf
          rcases hri : H.reads[i] with ⟨k0, l⟩
          rw [hri] at hf
          exact Option.isNone_iff_eq_none.mp hf
        · rw [h0] at h; dsimp only at h
          simp only [Bool.and_eq_true, Bool.or_eq_true] at h
          obtain ⟨⟨hi, hlo⟩, hhi⟩ := h
          have hi := ble_t hi
          rw [hK] at hi
          exfalso
          rcases Nat.lt_or_ge j i with hji | hji
          · rcases hlo with h1 | h1
            · rw [beq_t h1] at hji; omega
            · have h1 := blt_t h1
              rw [hlane (i - 1) (by omega)] at h1
              have := hle j (i - 1) hj (by omega) (by omega)
              omega
          · rcases hhi with h1 | h1
            · rw [beq_t h1, hK] at hji; omega
            · have h1 := blt_t h1
              rw [hlane i (by omega)] at h1
              have := hle i j (by omega) hj hji
              omega

/-- **A load with a read item has its cell written.** -/
theorem steps_load (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {fs : List Fr} (hpo : PathOk g S fs)
    {d ptr : V} {off : ℕ} {c : Ctx} {pp : List Fr} (hrd : ∀ i hv, notRead g d ptr off i hv = false) :
    ∀ {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} {cnE : Cn} {cuE : Cur},
      Steps g q (some (.atom (.load d ptr off))) c pp fs L cn cu ex cnE cuE →
      (∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) → cn.k = 0 → cnE.k ≠ 0 → S.W q (cellAt S.σ ptr off)
  | _, _, _, _, _, _, .nil _ _, _, h1, h2 => absurd h1 h2
  | _, cn, cu, _, _, _, .cons (x := x) ho hst, hI, hk0, hkE => by
    have hx := hI _ (List.mem_cons_self ..)
    have hI' : ∀ y ∈ _, item g.T y = true ∧ fld y 5 1048576 = q := fun y hy ↦ hI y (List.mem_cons_of_mem _ hy)
    cases one_view ho with
    | wit => exact steps_load h0 hp hG hpo hrd hst hI' hk0 hkE
    | witR => exact steps_load h0 hp hG hpo hrd hst hI' hk0 hkE
    | witQ => exact steps_load h0 hp hG hpo hrd hst hI' hk0 hkE
    | pts => exact steps_load h0 hp hG hpo hrd hst hI' hk0 hkE
    | runs => exact steps_load h0 hp hG hpo hrd hst hI' hk0 hkE
    | ptsP => exact steps_load h0 hp hG hpo hrd hst hI' hk0 hkE
    | ptsQ => exact steps_load h0 hp hG hpo hrd hst hI' hk0 hkE
    | mem => exact steps_load h0 hp hG hpo hrd hst hI' hk0 hkE
    | cells => exact steps_load h0 hp hG hpo hrd hst hI' hk0 hkE
    | rdef => exact steps_load h0 hp hG hpo hrd hst hI' (by rw [k_setR, hk0]) hkE
    | qdef => exact steps_load h0 hp hG hpo hrd hst hI' (by rw [k_setQ, hk0]) hkE
    | facEnd => exact steps_load h0 hp hG hpo hrd hst hI' hk0 hkE
    | facMid => exact steps_load h0 hp hG hpo hrd hst hI' hk0 hkE
    | src => exact steps_load h0 hp hG hpo hrd hst hI' hk0 hkE
    | fact => exact steps_load h0 hp hG hpo hrd hst hI' (by rw [k_setF, hk0]) hkE
    | base => exact steps_load h0 hp hG hpo hrd hst hI' (by rw [k_setE, hk0]) hkE
    | eqn => exact steps_load h0 hp hG hpo hrd hst hI' (by rw [k_setE, hk0]) hkE
    | sel => exact steps_load h0 hp hG hpo hrd hst hI' (by rw [k_setE, hk0]) hkE
    | joinW => exact steps_load h0 hp hG hpo hrd hst hI' (by rw [k_setW, hk0]) hkE
    | joinR => exact steps_load h0 hp hG hpo hrd hst hI' (by rw [k_setR, hk0]) hkE
    | stmt _ _ _ hss h =>
      have hv := stmtItem_view h
      clear h
      cases hss
      cases hv with
      | load hs hk _ hlv hptr hoff hJ _ =>
        cases hs
        rcases hJ with hJ | ⟨-, hJ⟩
        · rw [hJ, Nat.beq_refl] at hst; dsimp only at hst
          have := read_w h0 hp hG hpo hx.1 hx.2 hk hlv hst (gd_zero S) hI'
          rwa [← vIs_eq hptr, hoff] at this
        · rw [hrd] at hJ; cases hJ
      | loadW hs hk _ hlv hptr hoff hJ _ _ _ =>
        cases hs
        rcases hJ with hJ | ⟨-, hJ⟩
        · rw [hJ, Nat.beq_refl] at hst; dsimp only at hst
          have := read_w h0 hp hG hpo hx.1 hx.2 hk hlv hst (gd_zero S) hI'
          rwa [← vIs_eq hptr, hoff] at this
        · rw [hrd] at hJ; cases hJ
      | loadE hs hk _ hlv hptr hoff _ _ _ _ _ _ _ =>
        cases hs
        have := read_w h0 hp hG hpo hx.1 hx.2 hk hlv hst (gd_zero S) hI'
        rwa [← vIs_eq hptr, hoff] at this
      | log2 h1 => cases h1
      | mul h1 => cases h1
      | copy h1 => rcases h1 with h1 | h1 <;> cases h1
      | const h1 => cases h1
      | add h1 => cases h1
      | hint h1 => cases h1
      | call h1 => cases h1
      | callIf h1 => cases h1
      | ret h1 => cases h1
      | loopRet h1 => cases h1

/-- **A `log2Ceil` of heap bits has each bit it reads written**, from the items' count `cn.k`. -/
theorem steps_bits (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {fs : List Fr} (hpo : PathOk g S fs)
    {ptr : V} {off len nbits : ℕ} {a : ℕ} {b : V} {c : Ctx} {pp : List Fr} :
    ∀ {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} {cnE : Cn} {cuE : Cur},
      Steps g q (some (.atom (.hint (.log2Ceil (.heap ptr off len) nbits a b)))) c pp fs L cn cu ex cnE cuE →
      (∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) →
      ∀ k, cn.k ≤ k → k < cnE.k → S.W q (cellAt S.σ ptr (off + k))
  | _, _, _, _, _, _, .nil _ _, _, _, h1, h2 => absurd h2 (by omega)
  | _, cn, cu, _, _, _, .cons (x := x) ho hst, hI, k, hk1, hk2 => by
    have hx := hI _ (List.mem_cons_self ..)
    have hI' : ∀ y ∈ _, item g.T y = true ∧ fld y 5 1048576 = q := fun y hy ↦ hI y (List.mem_cons_of_mem _ hy)
    cases one_view ho with
    | wit => exact steps_bits h0 hp hG hpo hst hI' k hk1 hk2
    | witR => exact steps_bits h0 hp hG hpo hst hI' k hk1 hk2
    | witQ => exact steps_bits h0 hp hG hpo hst hI' k hk1 hk2
    | pts => exact steps_bits h0 hp hG hpo hst hI' k hk1 hk2
    | runs => exact steps_bits h0 hp hG hpo hst hI' k hk1 hk2
    | ptsP => exact steps_bits h0 hp hG hpo hst hI' k hk1 hk2
    | ptsQ => exact steps_bits h0 hp hG hpo hst hI' k hk1 hk2
    | mem => exact steps_bits h0 hp hG hpo hst hI' k hk1 hk2
    | cells => exact steps_bits h0 hp hG hpo hst hI' k hk1 hk2
    | rdef => exact steps_bits h0 hp hG hpo hst hI' k (by rw [k_setR]; exact hk1) hk2
    | qdef => exact steps_bits h0 hp hG hpo hst hI' k (by rw [k_setQ]; exact hk1) hk2
    | facEnd => exact steps_bits h0 hp hG hpo hst hI' k hk1 hk2
    | facMid => exact steps_bits h0 hp hG hpo hst hI' k hk1 hk2
    | src => exact steps_bits h0 hp hG hpo hst hI' k hk1 hk2
    | fact => exact steps_bits h0 hp hG hpo hst hI' k (by rw [k_setF]; exact hk1) hk2
    | base => exact steps_bits h0 hp hG hpo hst hI' k (by rw [k_setE]; exact hk1) hk2
    | eqn => exact steps_bits h0 hp hG hpo hst hI' k (by rw [k_setE]; exact hk1) hk2
    | sel => exact steps_bits h0 hp hG hpo hst hI' k (by rw [k_setE]; exact hk1) hk2
    | joinW => exact steps_bits h0 hp hG hpo hst hI' k (by rw [k_setW]; exact hk1) hk2
    | joinR => exact steps_bits h0 hp hG hpo hst hI' k (by rw [k_setR]; exact hk1) hk2
    | stmt _ _ _ hss h =>
      have hv := stmtItem_view h
      clear h
      cases hss
      cases hv with
      | log2 hs hk _ hlv hptr hoff _ _ =>
        cases hs
        rcases Nat.lt_or_ge cn.k k with hlt | hge
        · exact steps_bits h0 hp hG hpo hst hI' k (by rw [k_setK]; omega) hk2
        · obtain rfl : k = cn.k := by omega
          have := read_w h0 hp hG hpo hx.1 hx.2 hk hlv hst (gd_zero S) hI'
          rwa [← vIs_eq hptr, hoff] at this
      | load h1 => cases h1
      | loadW h1 => cases h1
      | loadE h1 => cases h1
      | mul h1 => cases h1
      | copy h1 => rcases h1 with h1 | h1 <;> cases h1
      | const h1 => cases h1
      | add h1 => cases h1
      | hint h1 hh => cases h1; cases hh
      | call h1 => cases h1
      | callIf h1 => cases h1
      | ret h1 => cases h1
      | loopRet h1 => cases h1

theorem def_retm {T : Tabs} {x p r1 c : ℕ} (h : defItem T x 22 p r1 c = true) :
    dRet T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h; exact h

/-- **A return's returned words are its monomials**: each entry its items take from `mb` (kind 22), all taken by
the end (`fin`), at the parameters' words. -/
theorem steps_retM (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {fs : List Fr} (hpo : PathOk g S fs)
    (hlp : g.lp = none) {vs : List V} {c : Ctx} {pp : List Fr} :
    ∀ {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} {cnE : Cn} {cuE : Cur},
      Steps g q (some (.ret vs)) c pp fs L cn cu ex cnE cuE →
      (∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) → cuE.mb = [] →
      ∀ jc ∈ cu.mb, (vs.map S.σ)[jc.1]? = some (jc.2.valW (slotW ((List.range g.m).map (vw S.σ))))
  | _, _, _, _, _, _, .nil _ _, _, hm => by rw [hm]; exact fun _ h ↦ (by cases h)
  | _, cn, cu, _, _, _, .cons (x := x) (cu1 := cu1) ho hst, hI, hm => by
    have hx := hI _ (List.mem_cons_self ..)
    have hI' : ∀ y ∈ _, item g.T y = true ∧ fld y 5 1048576 = q := fun y hy ↦ hI y (List.mem_cons_of_mem _ hy)
    have ih := steps_retM h0 hp hG hpo hlp hst hI' hm
    have keep : cu1.mb = cu.mb → ∀ jc ∈ cu.mb, (vs.map S.σ)[jc.1]? =
        some (jc.2.valW (slotW ((List.range g.m).map (vw S.σ)))) := fun he ↦ he ▸ ih
    cases one_view ho with
    | stmt _ _ _ hss h =>
      have hv := stmtItem_view h
      clear h
      cases hss
      cases hv with
      | ret h1 _ hr =>
        cases h1
        cases hr with
        | fas => exact keep rfl
        | pre h => exact keep (by cases h <;> (cases cu; rfl))
        | pb => exact keep (by cases cu; rfl)
        | rb => exact keep (by cases cu; rfl)
        | eq => exact keep rfl
        | @retM j s' mb v e _ hmb hnth hk hvJ he =>
          intro jc hjc
          rw [hmb] at hjc
          rcases List.mem_cons.mp hjc with rfl | hjc
          · have hd := def_retm (item_k hx.1 hk (by omega))
            simp only [dRet, natSeq_eq, Bool.and_eq_true, nmod, hk, show Nat.beq 22 20 = false from rfl] at hd
            obtain ⟨⟨⟨⟨hc, h1⟩, hJ⟩, hcell⟩, hlv, -⟩ := hd
            have hob := steps_obl h0 hp hG hpo hst (gd_zero S) hI'
            have hval := sigCellX_valW h0 hG.E (slotOk_ret S.σ g.m []) he (hx.2 ▸ hc) fun _ fl he' ↦ by
              rw [he'] at hob; exact hob.1
            rw [List.map_nil, List.append_nil] at hval
            have henv := HFact.env_valW (hG.E _ (blt_t h1) (hx.2 ▸ hlv))
            rw [beq_t hJ, beq_t hcell, hval] at henv
            rw [nth_eq] at hnth
            rw [List.getElem?_map, hnth, Option.map_some, vIs_eq hvJ]
            exact congrArg some henv
          · exact ih _ hjc
      | loopRet _ hl => rw [hlp] at hl; cases hl
      | load => exact keep rfl
      | loadW => exact keep rfl
      | loadE => exact keep rfl
      | log2 => exact keep rfl
      | mul => exact keep rfl
      | copy => exact keep rfl
      | const => exact keep rfl
      | add => exact keep rfl
      | hint => exact keep rfl
      | call h1 => cases h1
      | callIf h1 => cases h1
    | _ => exact ih

/-- **A return's guarantees over values are written**: each point and run its items take from `pb` and `rb`
(at `nvSlot`), all taken by the end. -/
theorem steps_postN (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {fs : List Fr}
    (hpo : PathOk g S fs) (hlp : g.lp = none) {vs : List V} {c : Ctx} {pp : List Fr} {w : ℕ → E}
    (hsl : SlotOk S.σ (nvSlot g.own.nv) w) :
    ∀ {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} {cnE : Cn} {cuE : Cur},
      Steps g q (some (.ret vs)) c pp fs L cn cu ex cnE cuE →
      (∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) → cuE.pb = [] → cuE.rb = [] →
      (∀ y ∈ cu.pb, S.W q (y.addrW w)) ∧ ∀ y ∈ cu.rb, y.F (S.W q) w
  | _, _, _, _, _, _, .nil _ _, _, hb, hr => by rw [hb, hr]; exact ⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
  | _, cn, cu, _, _, _, .cons (x := x) (cu1 := cu1) ho hst, hI, hb, hr => by
    have hx := hI _ (List.mem_cons_self ..)
    have hI' : ∀ y ∈ _, item g.T y = true ∧ fld y 5 1048576 = q := fun y hy ↦ hI y (List.mem_cons_of_mem _ hy)
    have ih := steps_postN h0 hp hG hpo hlp hsl hst hI' hb hr
    have hob := steps_obl h0 hp hG hpo hst (gd_zero S) hI'
    have keep : cu1.pb = cu.pb → cu1.rb = cu.rb → (∀ y ∈ cu.pb, S.W q (y.addrW w)) ∧ ∀ y ∈ cu.rb, y.F (S.W q) w :=
      fun h1 h2 ↦ h1 ▸ h2 ▸ ih
    cases one_view ho with
    | stmt _ _ _ hss h =>
      have hv := stmtItem_view h
      clear h
      cases hss
      cases hv with
      | ret h1 _ hr' =>
        cases h1
        cases hr' with
        | fas => exact keep rfl rfl
        | pre h => exact keep (by cases h <;> (cases cu; rfl)) (by cases h <;> (cases cu; rfl))
        | retM => exact keep (by cases cu; rfl) (by cases cu; rfl)
        | eq => exact keep rfl rfl
        | @pb s' pb e _ _ hpb hk _ _ he =>
          rw [Cur.setPb_eq] at ih
          refine ⟨fun y hy ↦ ?_, ih.2⟩
          rw [hpb] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact pt_need h0 hG hsl hx.1 hx.2 hk he hob
          · exact ih.1 y hy
        | @rb s' rb e _ _ _ hrb hk _ he =>
          rw [Cur.setRb_eq] at ih
          refine ⟨ih.1, fun y hy ↦ ?_⟩
          rw [hrb] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact run_need h0 hG hsl hx.1 hx.2 hk he hob
          · exact ih.2 y hy
      | loopRet _ hl => rw [hlp] at hl; cases hl
      | load h1 => cases h1
      | loadW h1 => cases h1
      | loadE h1 => cases h1
      | log2 h1 => cases h1
      | mul h1 => cases h1
      | copy h1 => rcases h1 with h1 | h1 <;> cases h1
      | const h1 => cases h1
      | add h1 => cases h1
      | hint h1 => cases h1
      | call h1 => cases h1
      | callIf h1 => cases h1
    | _ => exact ih

/-- **A return's equation item** (kind 22, `hv = 1`): `retEq[k] = (a, b)` holds at the slots, `a`'s word the value
`J`'s by `E[r1]` and `b`'s, a constant, by `E[r4]`. -/
theorem eq_holds (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {fs : List Fr} (hpo : PathOk g S fs)
    {vs : List V} {c : Ctx} {pp : List Fr} {x : ℕ} (hIx : item g.T x = true) (hxq : fld x 5 1048576 = q)
    (hk : x % 32 = 22) (hv : fld x 301 16 = 1) {a b : CCell} (hb : b.bases = [])
    (hX : fld x 233 18446744073709551616 = b.off) {e : Ex}
    (he : sigCellX (retSlot g.m vs) a (fld x 297 16) (fld x 305 18446744073709551616) (fld x 129 1048576)
      (fld x 25 18446744073709551616) .none = some e) {L : List ℕ} {cn : Cn} {cu : Cur} {cnE : Cn} {cuE : Cur}
    (hst : Steps g q (some (.ret vs)) c pp fs L cn cu e cnE cuE)
    (hI : ∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) :
    a.valW (slotW ((List.range g.m).map (vw S.σ) ++ vs.map S.σ)) =
      b.valW (slotW ((List.range g.m).map (vw S.σ) ++ vs.map S.σ)) := by
  have hd := def_retm (item_k hIx hk (by omega))
  simp only [dRet, natSeq_eq, Bool.and_eq_true, nmod, hk, hv, show Nat.beq 22 20 = false from rfl,
    show Nat.beq 1 1 = true from rfl, Bool.not_true, Bool.false_or] at hd
  obtain ⟨⟨⟨⟨hc, h1⟩, hJ⟩, hcell⟩, ⟨hlv, ⟨hX32, h4⟩, hc4⟩⟩ := hd
  have hob := steps_obl h0 hp hG hpo hst (gd_zero S) hI
  have hval := sigCellX_valW h0 hG.E (slotOk_ret S.σ g.m vs) he (hxq ▸ hc) fun _ fl he' ↦ by
    rw [he'] at hob; exact hob.1
  have hA := HFact.env_valW (hG.E _ (blt_t h1) (hxq ▸ hlv))
  rw [beq_t hJ, beq_t hcell, hval] at hA
  have hB := hG.env (hxq ▸ h4)
  rw [beq_t hc4, dec_const h0 (blt_t hX32), hX, valW_const] at hB
  rw [← hA, hB, valW_nil (by rw [hb]; rfl)]

/-- **A return's equations hold**: each one its items meet (kind 22, `hv = 1`), counted by `k` in order. -/
theorem steps_eq (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {fs : List Fr} (hpo : PathOk g S fs)
    (hlp : g.lp = none) {vs : List V} {c : Ctx} {pp : List Fr} :
    ∀ {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} {cnE : Cn} {cuE : Cur},
      Steps g q (some (.ret vs)) c pp fs L cn cu ex cnE cuE →
      (∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) → ∀ k ab, cn.k ≤ k → k < cnE.k → nth g.own.retEq k = some ab →
      ab.1.valW (slotW ((List.range g.m).map (vw S.σ) ++ vs.map S.σ)) =
        ab.2.valW (slotW ((List.range g.m).map (vw S.σ) ++ vs.map S.σ))
  | _, _, _, _, _, _, .nil _ _, _, k, _, h1, h2, _ => absurd h2 (by omega)
  | _, cn, cu, _, _, _, .cons (x := x) ho hst, hI, k, ab, hk1, hk2, hab => by
    have hx := hI _ (List.mem_cons_self ..)
    have hI' : ∀ y ∈ _, item g.T y = true ∧ fld y 5 1048576 = q := fun y hy ↦ hI y (List.mem_cons_of_mem _ hy)
    have ih := steps_eq h0 hp hG hpo hlp hst hI' k ab
    cases one_view ho with
    | stmt _ _ _ hss h =>
      have hv := stmtItem_view h
      clear h
      cases hss
      cases hv with
      | ret h1 _ hr =>
        cases h1
        cases hr with
        | fas => exact ih (by rw [k_setW]; exact hk1) hk2 hab
        | pre h => exact ih (by rw [preV_cn h]; exact hk1) hk2 hab
        | retM => exact ih hk1 hk2 hab
        | pb => exact ih hk1 hk2 hab
        | rb => exact ih hk1 hk2 hab
        | @eq a b e _ _ _ _ hk' hk hv hb hX he =>
          rcases Nat.lt_or_ge cn.k k with hlt | hge
          · exact ih (by rw [k_setK]; omega) hk2 hab
          · obtain rfl : k = cn.k := by omega
            rw [hk'] at hab
            cases hab
            exact eq_holds h0 hp hG hpo hx.1 hx.2 hk hv hb hX he hst hI'
      | loopRet _ hl => rw [hlp] at hl; cases hl
      | load h1 => cases h1
      | loadW h1 => cases h1
      | loadE h1 => cases h1
      | log2 h1 => cases h1
      | mul h1 => cases h1
      | copy h1 => rcases h1 with h1 | h1 <;> cases h1
      | const h1 => cases h1
      | add h1 => cases h1
      | hint h1 => cases h1
      | call h1 => cases h1
      | callIf h1 => cases h1
    | wit => exact ih hk1 hk2 hab
    | witR => exact ih hk1 hk2 hab
    | witQ => exact ih hk1 hk2 hab
    | pts => exact ih hk1 hk2 hab
    | runs => exact ih hk1 hk2 hab
    | ptsP => exact ih hk1 hk2 hab
    | ptsQ => exact ih hk1 hk2 hab
    | mem => exact ih hk1 hk2 hab
    | cells => exact ih hk1 hk2 hab
    | rdef => exact ih (by rw [k_setR]; exact hk1) hk2 hab
    | qdef => exact ih (by rw [k_setQ]; exact hk1) hk2 hab
    | facEnd => exact ih hk1 hk2 hab
    | facMid => exact ih hk1 hk2 hab
    | src => exact ih hk1 hk2 hab
    | fact => exact ih (by rw [k_setF]; exact hk1) hk2 hab
    | base => exact ih (by rw [k_setE]; exact hk1) hk2 hab
    | eqn => exact ih (by rw [k_setE]; exact hk1) hk2 hab
    | sel => exact ih (by rw [k_setE]; exact hk1) hk2 hab
    | joinW => exact ih (by rw [k_setW]; exact hk1) hk2 hab
    | joinR => exact ih (by rw [k_setR]; exact hk1) hk2 hab

/-- **The items of a statement's position**: a chain of them from the walk's counters and the statement's lists,
each checked and of the position, its obligations met. -/
theorem pos_steps {ss : List Stmt} (W : Wk g ss) {q : ℕ} {s : Stmt} {c : Ctx} (hat : AtB ss q s c) :
    ∃ pp fs L cnE cuE, InOk ss q fs ∧ Steps g q (some s) c pp fs L (cs (W.F q)) (curOf g s) .none cnE cuE ∧
      (∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) ∧ fin g s cnE.k cuE = true := by
  have h0 := W.hfr0
  have hq : q < sizeL ss := by have := hat.range; have := size_pos s; omega
  obtain ⟨s', c', fs1, L, cnE, cuE, hat', -, hin, hI, hL, hst, hf, -⟩ := walk_pos W.hn h0 W.hs hq
  obtain ⟨rfl, rfl⟩ := atL_unique hat hat'
  refine ⟨_, fs1, L, cnE, cuE, hin, hst, fun y hy ↦ ⟨W.hI y ?_, hL y hy⟩, hf⟩
  have := walk_suffix W.hn h0 W.hs q hq.le y (by rw [hI]; exact List.mem_append_left _ hy)
  rwa [W.hI0] at this

end

end LeanVM.Guest.CoreMode.HLoc
