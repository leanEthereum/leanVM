/-
  LeanVM.Guest.Local.JustSound

  What a local certificate's witnesses give: the offsets a run passed hold, so the facts their
  instructions name hold, each atom on its values' cells.
-/

module

public import LeanVM.Guest.Local.Book
public import LeanVM.Guest.Local.Check

/-!
# Justifications from witnesses

A local certificate names, for each fact it relies on, the instruction offsets the fact rests on
(its witnesses). The soundness walk knows which offsets the run passed; write-once memory makes
each passed offset's relation (`OffHolds`, `Step.lean`) a fact of the final memory.

**What the run passed, by the layout.** `PathHolds Y Hd p`: every offset `w < p` whose run's
block's range holds `p` satisfies `Hd` (dominance: the run reached `p` from the function's
entry, so it passed `w`). `BlockHolds Y Hd cs ce`: every offset whose run's block's range holds
`cs` and that lies before `ce` does (the offsets an atom of a block `[cs, ce)` may rest on,
`LCert.witAt`'s test: before the block, dominating it, or on its path, which the run passes
before it leaves). From a run of hops (`Layout.Hops`, `Layout.visits`): `pathHolds_of_hops`
from the function's entry, `blockHolds_of` from the block's start to its end.

**What a witness is.** `LCert.LanesSpec D code`: the code lanes are the code's instructions,
with their run's block and range (what `LCert.codeOk` checks). Then a witness the check accepts
is the instruction at its offset, in a block whose range holds `cs` (`witAt_spec`), and under
`BlockHolds` it holds (`witsHold_of`, `WitsHold`).

**What an atom's witnesses give** (`atomOk_holds`): `LCert.atomOk` true and its witnesses
holding, the core atom holds under the valuation of the cells `D.cellAt`, case by case as
`Check.atomOk_sound` (a `KECCAK` through the witness book, `Book.lean`, and `keccakOk_sound`).
A frame address reads its self cell from the entry environment's trie (`hself`, from `EnvHolds`).
-/

namespace LeanVM.Guest.Local

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-- **The offsets a run passed on its way to `p`**, by the layout: each `w < p` whose run's
block's range holds `p`. -/
def PathHolds (Y : Layout) (Hd : ℕ → Prop) (p : ℕ) : Prop :=
  ∀ w r, Y.InRun r w → w < p → p < (Y.blk (Y.run r).b).ce → Hd w

/-- **The offsets an atom of a block `[cs, ce)` may rest on**: each `w < ce` whose run's block's
range holds `cs`. -/
def BlockHolds (Y : Layout) (Hd : ℕ → Prop) (cs ce : ℕ) : Prop :=
  ∀ w r, Y.InRun r w → Y.InRange (Y.run r).b cs → w < ce → Hd w

/-- The code lanes are the code's instructions, with their run's block and its range (what
`LCert.codeOk` checks). -/
def LCert.LanesSpec (D : LCert) (code : List OffsetInstruction) : Prop :=
  D.lay.n = code.length ∧ ∀ o ins, code[o]? = some ins → insOf (D.lane o) = ins ∧
    ∃ r, D.lay.InRun r o ∧ laneBid (D.lane o) = (D.lay.run r).b ∧
      laneCs (D.lane o) = (D.lay.blk (D.lay.run r).b).cs ∧ laneCe (D.lane o) = (D.lay.blk (D.lay.run r).b).ce

/-- Every witness of an atom record the check accepts in a block `[cs, ce)` holds. -/
def WitsHold {κ : ℕ} (L : MemoryImage κ) (fp : K) (D : LCert) (r : AtomRec) (cs ce : ℕ) : Prop :=
  ∀ k ins, D.witAt r k cs ce = some ins → ∃ pc, InsHolds L fp pc ins

end

public section

/-! ## What the run passed -/

section Path

variable {Y : Layout} {Hd : ℕ → Prop}

/-- **A run of hops from the function's entry passed every offset dominating its last.** -/
theorem pathHolds_of_hops (hY : Y.ok = true) {t : List ℕ} (hh : Layout.Hops (Layout.Hop Y) 0 t)
    (hd : ∀ w ∈ 0 :: t, w < Layout.lastOf 0 t → Hd w) : PathHolds Y Hd (Layout.lastOf 0 t) :=
  fun w _ hr hw hp ↦ hd w (Layout.visits hY hr 0 t hh (Nat.zero_le _) hw (Or.inr hp)) hw

/-- A fall-through is a hop. -/
theorem hop_succ (u : ℕ) : Layout.Hop Y u (u + 1) :=
  ⟨Nat.lt_succ_self u, fun _ _ h1 h2 _ ↦ absurd h2 (by omega)⟩

theorem PathHolds.mono {p : ℕ} {Hd' : ℕ → Prop} (h : PathHolds Y Hd p) (hH : ∀ w, Hd w → Hd' w) :
    PathHolds Y Hd' p :=
  fun w r hr hw hp ↦ hH w (h w r hr hw hp)

/-- **A run of hops through a block, entered with the offsets dominating its start holding,
passed every offset its atoms may rest on.** -/
theorem blockHolds_of (hY : Y.ok = true) {cs ce : ℕ} (hP : PathHolds Y Hd cs) {t : List ℕ}
    (hh : Layout.Hops (Layout.Hop Y) cs t) (hl : Layout.lastOf cs t = ce)
    (hd : ∀ w ∈ cs :: t, w < ce → Hd w) : BlockHolds Y Hd cs ce := by
  intro w r hr hcs hw
  by_cases hlt : w < cs
  · exact hP w r hr hlt hcs.2
  · exact hd w (Layout.visits hY hr cs t hh (by omega) (by rw [hl]; exact hw) (Or.inl hcs.1)) hw

/-- A block's offsets dominating its start: those of `PathHolds` at the start. -/
theorem BlockHolds.path (hY : Y.ok = true) {cs ce : ℕ} (h : BlockHolds Y Hd cs ce) (hce : cs ≤ ce) :
    PathHolds Y Hd cs :=
  fun w r hr hw hp ↦ h w r hr ⟨((Layout.run_range hY hr).1).trans hw.le, hp⟩ (by omega)

end Path

/-! ## Witnesses -/

section Wit

variable {D : LCert} {code : List OffsetInstruction}

/-- **A witness the check accepts** is the instruction at its offset, below the block's end, in a
block whose range holds the block's start. -/
theorem witAt_spec (hD : D.LanesSpec code) {r : AtomRec} {k cs ce : ℕ} (hce : ce ≤ code.length)
    {ins : OffsetInstruction} (h : D.witAt r k cs ce = some ins) :
    ∃ w, r.wit k = w + 1 ∧ code[w]? = some ins ∧ w < ce ∧
      ∃ rr, D.lay.InRun rr w ∧ D.lay.InRange (D.lay.run rr).b cs := by
  simp only [LCert.witAt, seqN_eq, Bool.cond_eq_ite, Nat.beq_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  split_ifs at h with h0 h1
  obtain rfl := Option.some.inj h
  obtain ⟨⟨⟨-, hc1⟩, hc2⟩, hw⟩ := h1
  have hwl : r.wit k - 1 < code.length := by omega
  obtain ⟨hi, rr, hrr, -, hcs, hce'⟩ := hD.2 _ _ (List.getElem?_eq_getElem hwl)
  refine ⟨r.wit k - 1, by omega, by rw [List.getElem?_eq_getElem hwl, hi], hw, rr, hrr, ?_⟩
  exact ⟨by rw [← hcs]; exact hc1, by rw [← hce']; exact hc2⟩

/-- **The witnesses of a block's atoms hold** when the offsets they may rest on do. -/
theorem witsHold_of {κ : ℕ} {L : MemoryImage κ} {fp : K} {entry : ℕ} (hD : D.LanesSpec code)
    {cs ce : ℕ} (hce : ce ≤ code.length) (hB : BlockHolds D.lay (OffHolds L fp entry code) cs ce)
    (r : AtomRec) : WitsHold L fp D r cs ce := by
  intro k ins h
  obtain ⟨w, -, hw, hwc, rr, hrr, hin⟩ := witAt_spec hD hce h
  exact ⟨entry + w, hB w rr hrr hin hwc ins hw⟩

theorem witIs_some {r : AtomRec} {k cs ce : ℕ} {p : OffsetInstruction → Bool}
    (h : D.witIs r k cs ce p = true) : ∃ ins, D.witAt r k cs ce = some ins ∧ p ins = true := by
  unfold LCert.witIs at h
  cases hw : D.witAt r k cs ce with
  | none => rw [hw] at h; exact absurd h Bool.false_ne_true
  | some ins => rw [hw] at h; exact ⟨ins, rfl, h⟩

theorem wit_holds {κ : ℕ} {L : MemoryImage κ} {fp : K} {r : AtomRec} {cs ce : ℕ}
    (hW : WitsHold L fp D r cs ce) {k : ℕ} {p : OffsetInstruction → Bool} (h : D.witIs r k cs ce p = true) :
    ∃ ins pc, p ins = true ∧ InsHolds L fp pc ins := by
  obtain ⟨ins, hw, hp⟩ := witIs_some h
  obtain ⟨pc, hh⟩ := hW k ins hw
  exact ⟨ins, pc, hp, hh⟩

end Wit

/-! ## The witnesses' facts -/

section Facts

variable {κ : ℕ} {L : MemoryImage κ} {fp : K}

theorem isSet_holds {o k0 k1 pc : ℕ} {ins : OffsetInstruction} (hp : LCert.isSet o k0 k1 ins = true)
    (hh : InsHolds L fp pc ins) : L.read (fp * addressOfIndex o) = some (OffsetInstruction.immediateWord k0 k1) := by
  cases ins <;> simp only [LCert.isSet, Bool.and_eq_true, Nat.beq_eq, Bool.false_eq_true] at hp
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
  exact hh

theorem isMul_holds {d a b pc : ℕ} {ins : OffsetInstruction} (hp : LCert.isMul d a b ins = true)
    (hh : InsHolds L fp pc ins) : wd L fp d = wd L fp a * wd L fp b := by
  cases ins <;> simp only [LCert.isMul, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Bool.false_eq_true] at hp
  obtain ⟨vA, vB, hA, hB, hC⟩ := hh
  obtain ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := hp
  · rw [wd_of hA, wd_of hB, wd_of hC]
  · rw [wd_of hA, wd_of hB, wd_of hC, mul_comm]

theorem isLoad_holds {d p off pc : ℕ} {ins : OffsetInstruction} (hp : LCert.isLoad d p off ins = true)
    (hh : InsHolds L fp pc ins) : Core.LoadHolds L.read (wd L fp p) off (wd L fp d) := by
  cases ins with
  | deref o1 o2 o3 m =>
    cases m <;> simp only [LCert.isLoad, Bool.and_eq_true, Nat.beq_eq, Bool.false_eq_true] at hp
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
    obtain ⟨pv, v3, h1, hK, h3, h2⟩ := hh
    rw [wd_of h1, wd_of h3]
    exact ⟨hK, h2⟩
  | _ => simp [LCert.isLoad] at hp

theorem imm_one : OffsetInstruction.immediateWord 1 0 = (1 : E) := (imm_of_ofBits rfl).trans ofK_one

/-- `fp[a] = fp[b]` by `LCert.sameOk`. -/
theorem sameOk_wd {D : LCert} {r : AtomRec} {cs ce : ℕ} (hW : WitsHold L fp D r cs ce) {a b : ℕ}
    (h : D.sameOk r cs ce a b = true) : wd L fp a = wd L fp b := by
  simp only [LCert.sameOk, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with rfl | h
  · rfl
  obtain ⟨ins, pc, hp, hh⟩ := wit_holds hW h
  cases ins with
  | mul x y z =>
    obtain ⟨vX, vY, hX, hY, hZ⟩ := hh
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hp
    rcases hp with ⟨hz, h1⟩ | ⟨hz, h1⟩
    · obtain ⟨ins', pc', hp', hh'⟩ := wit_holds hW h1
      have hy := isSet_holds hp' hh'
      rw [imm_one] at hy
      obtain rfl := Option.some.inj (hY.symm.trans hy)
      rw [mul_one] at hZ
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [wd_of hZ, wd_of hX]
      · rw [wd_of hZ, wd_of hX]
    · obtain ⟨ins', pc', hp', hh'⟩ := wit_holds hW h1
      have hx := isSet_holds hp' hh'
      rw [imm_one] at hx
      obtain rfl := Option.some.inj (hX.symm.trans hx)
      rw [one_mul] at hZ
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [wd_of hZ, wd_of hY]
      · rw [wd_of hZ, wd_of hY]
  | xor x y z =>
    obtain ⟨vX, vY, hX, hY, hZ⟩ := hh
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hp
    obtain ⟨hxy, h1⟩ := hp
    obtain ⟨ins', pc', hp', hh'⟩ := wit_holds hW h1
    have hz := isSet_holds hp' hh'
    rw [imm_zero] at hz
    have he := eq_of_add_eq_zero (Option.some.inj (hZ.symm.trans hz))
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [wd_of hX, wd_of hY, he]
    · rw [wd_of hX, wd_of hY, he]
  | _ => simp only [Bool.false_eq_true] at hp

theorem LCert.cellsAre_eq {D : LCert} : ∀ {vs : List Core.V} {cs : List ℕ}, D.cellsAre vs cs = true →
    vs.map D.cellAt = cs
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h Bool.false_ne_true
  | _ :: _, [], h => absurd h Bool.false_ne_true
  | v :: vs, c :: cs, h => by
    have h' : (Nat.beq (D.cellAt v) c && D.cellsAre vs cs) = true := h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h'
    rw [List.map_cons, h'.1, LCert.cellsAre_eq h'.2]

theorem LCert.runFrom_spec {D : LCert} : ∀ {vs : List Core.V} {base : ℕ}, D.runFrom vs base = true →
    ∀ i (hi : i < vs.length), D.cellAt vs[i] = base + i
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | v :: vs, base, h, i, hi => by
    have h' : (Nat.beq (D.cellAt v) base && D.runFrom vs (base + 1)) = true := h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h'
    cases i with
    | zero => simpa using h'.1
    | succ i =>
      simp only [List.getElem_cons_succ]
      rw [LCert.runFrom_spec h'.2 i (by simpa using hi)]
      omega

/-- The entry environment's self cell is in it. -/
theorem selfOf_mem : ∀ {env : List (ℕ × Sym)} {o e : ℕ}, LCert.selfOf env o = some e → (o, .fpg e) ∈ env
  | [], _, _, h => absurd h (by simp [LCert.selfOf])
  | p :: env, o, e, h => by
    have h' : (bif Nat.beq p.1 o then (match p.2 with | .fpg e => some e | _ => none) else LCert.selfOf env o) =
        some e := h
    cases hb : Nat.beq p.1 o
    · rw [hb, Bool.cond_false] at h'
      exact List.mem_cons_of_mem _ (selfOf_mem h')
    · rw [hb, Bool.cond_true] at h'
      obtain ⟨p1, p2⟩ := p
      rw [Nat.beq_eq] at hb
      subst hb
      cases p2 with
      | fpg e' => obtain rfl := Option.some.inj h'; exact List.mem_cons_self
      | _ => exact absurd h' (by simp)

/-- A frame pointer through a hinted cell: `DEREF *(fp[h]) ← fp` and `DEREF *(fp[h]) = fp[x]`. -/
theorem cellIs_bounce {pc pc' h x f : ℕ} (h1 : Guest.Holds L pc fp (.deref h 0 x .cell))
    (h2 : Guest.Holds L pc' fp (.deref h 0 f .fp)) : CellIs L fp x (.fpg 0) := by
  have hB := bookW_holds (L := L) (fp := fp) (ws := [witAtom pc (.deref h 0 x .cell), witAtom pc' (.deref h 0 f .fp)])
    (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact h1
      · exact h2)
  have := bounceOk_sound hB (bounceOk_of (pc := pc) (pc' := pc') List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self))
  unfold CellIs
  rw [this, Sym.val, gpow_zero', mul_one]

/-- A bounce the check accepts gives its cell `fp`. -/
theorem bounceAt_cellIs {D : LCert} {r : AtomRec} {cs ce : ℕ} (hW : WitsHold L fp D r cs ce) {x e : ℕ}
    (h : D.bounceAt r cs ce x = some e) : CellIs L fp x (.fpg e) := by
  unfold LCert.bounceAt at h
  split at h
  · rename_i hh x' h' f h2 h3
    simp only [Bool.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq] at h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨pc, hp⟩ := hW 2 _ h2
    obtain ⟨pc', hp'⟩ := hW 3 _ h3
    exact cellIs_bounce hp hp'
  · exact absurd h (by simp)

/-- A frame address's base the check accepts holds its frame address. -/
theorem selfAt_cellIs {D : LCert} {F : Exec.Facts}
    (hself : ∀ x e, (Exec.envOf F.env).get x = some (.fpg e) → CellIs L fp x (.fpg e)) {r : AtomRec}
    {cs ce : ℕ} (hW : WitsHold L fp D r cs ce) {x e : ℕ} (h : D.selfAt F r cs ce x = some e) :
    CellIs L fp x (.fpg e) := by
  unfold LCert.selfAt at h
  split at h
  · rename_i e' he
    obtain rfl := Option.some.inj h
    exact hself _ _ he
  · exact bounceAt_cellIs hW h

/-- **An atom the local check accepts holds**, under the valuation of its cells, when its
witnesses do. -/
theorem atomOk_holds {D : LCert} {F : Exec.Facts} (hF : F.pows.Ok)
    (hself : ∀ x e, (Exec.envOf F.env).get x = some (.fpg e) → CellIs L fp x (.fpg e)) {r : AtomRec} {cs ce : ℕ}
    (hW : WitsHold L fp D r cs ce) {a : Core.Atom} (h : D.atomOk F r cs ce a = true) :
    a.Holds L.read (fun v ↦ wd L fp (D.cellAt v)) := by
  cases a with
  | const d x =>
    obtain ⟨ins, pc, hp, hh⟩ := wit_holds hW h
    have := isSet_holds hp hh
    rw [← eq_imm_of_limbs rfl rfl] at this
    exact wd_of this
  | add d a b =>
    obtain ⟨ins, pc, hp, hh⟩ := wit_holds hW h
    cases ins with
    | xor x y z =>
      obtain ⟨vX, vY, hX, hY, hZ⟩ := hh
      exact perm3_sound hp hX hY hZ
    | _ => exact absurd hp Bool.false_ne_true
  | mul d a b =>
    obtain ⟨ins, pc, hp, hh⟩ := wit_holds hW h
    exact isMul_holds hp hh
  | copy d s => exact sameOk_wd hW h
  | load d p off =>
    obtain ⟨ins, pc, hp, hh⟩ := wit_holds hW h
    exact isLoad_holds hp hh
  | assertEq a b =>
    show wd L fp _ + wd L fp _ = 0
    rw [sameOk_wd hW h, CharTwo.add_self_eq_zero]
  | assertNe x i p =>
    have h' : (D.witIs r 0 cs ce (LCert.isMul (D.cellAt p) (D.cellAt x) (D.cellAt i)) &&
        D.witIs r 1 cs ce (LCert.isSet (D.cellAt p) 1 0)) = true := h
    rw [Bool.and_eq_true] at h'
    obtain ⟨ins, pc, hp, hh⟩ := wit_holds hW h'.1
    obtain ⟨ins', pc', hp', hh'⟩ := wit_holds hW h'.2
    refine ⟨isMul_holds hp hh, ?_⟩
    have := isSet_holds hp' hh'
    rw [imm_one] at this
    exact wd_of this
  | rangeCheck x y t1 t2 k =>
    have h' : (D.witIs r 0 cs ce (LCert.isLoad (D.cellAt t1) (D.cellAt x) 0) &&
        D.witIs r 1 cs ce (LCert.isMul (D.cellAt k) (D.cellAt x) (D.cellAt y)) &&
        D.witIs r 2 cs ce (LCert.isLoad (D.cellAt t2) (D.cellAt y) 0)) = true := h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    obtain ⟨i1, p1, hp1, hh1⟩ := wit_holds hW h1
    obtain ⟨i2, p2, hp2, hh2⟩ := wit_holds hW h2
    obtain ⟨i3, p3, hp3, hh3⟩ := wit_holds hW h3
    exact ⟨isLoad_holds hp1 hh1, isMul_holds hp2 hh2, isLoad_holds hp3 hh3⟩
  | assertInK a b =>
    obtain ⟨ins, pc, hp, hh⟩ := wit_holds hW h
    cases ins with
    | jump oc od of =>
      simp only [Bool.and_eq_true, Nat.beq_eq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨c, d, f, -, hd, hf, -, hdK, hfK⟩ := hh
      show IsInK (wd L fp _) ∧ IsInK (wd L fp _)
      rw [wd_of hd, wd_of hf]
      exact ⟨hdK, hfK⟩
    | _ => exact absurd hp Bool.false_ne_true
  | keccak ins outs inOdd outOdd =>
    obtain ⟨wi, pc, hp, hh⟩ := wit_holds hW h
    cases wi with
    | keccak m0 m1 m2 m3 tail b8 cap out iO oO oC =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨⟨⟨⟨rfl, rfl⟩, hi⟩, ho⟩, -⟩ := hp
      have hk := keccakOk_of (ws := [witAtom pc (.keccak m0 m1 m2 m3 tail b8 cap out iO oO oC)])
        (pc := pc) List.mem_cons_self
      rw [← keccakInsK_eq, ← LCert.cellsAre_eq hi, ← LCert.cellsAre_eq ho] at hk
      have hB := bookW_holds (L := L) (fp := fp) (ws := [witAtom pc _]) (by
        intro b hb; rw [List.mem_singleton] at hb; subst hb; exact witAtom_holds hh)
      obtain ⟨h1, oc, h2, h3⟩ := keccakOk_sound hB hk
      refine ⟨by simpa using h1, oc, by simpa using h2, ?_⟩
      simpa [List.map_map, Function.comp_def] using h3
    | _ => exact absurd hp Bool.false_ne_true
  | frameAddr p run =>
    obtain ⟨ins, pc, hp, hh⟩ := wit_holds hW h
    cases ins with
    | mul x y z =>
      simp only [Bool.and_eq_true, Nat.beq_eq] at hp
      obtain ⟨rfl, hp⟩ := hp
      split at hp
      · rename_i e1 o k0 k1 hs hw1
        simp only [Bool.and_eq_true, Nat.beq_eq] at hp
        obtain ⟨⟨rfl, rfl⟩, hp⟩ := hp
        split at hp
        · rename_i e2 hk
          obtain ⟨pc', hh'⟩ := hW 1 _ hw1
          have hy := CellIs.of_set (pc := pc') hF hh' hk
          have hx := selfAt_cellIs hself hW hs
          obtain ⟨vX, vY, hX, hY, hZ⟩ := hh
          unfold CellIs at hx hy
          obtain rfl := Option.some.inj (hX.symm.trans hx)
          obtain rfl := Option.some.inj (hY.symm.trans hy)
          have hp' : wd L fp (D.cellAt p) = ofK (fp * addressOfIndex (e1 + e2)) := by
            rw [wd_of hZ, Sym.val, Sym.val, ← ofK_mul, mul_assoc, addressOfIndex, addressOfIndex,
              addressOfIndex, ← pow_add]
          show IsInK (wd L fp (D.cellAt p)) ∧ _
          rw [hp']
          refine ⟨(isInK_iff _).mpr ⟨_, rfl⟩, fun k hk w hw ↦ ?_⟩
          have hl : (ofK (fp * addressOfIndex (e1 + e2))).limb 0 = fp * addressOfIndex (e1 + e2) := by simp
          have ha : fp * addressOfIndex (e1 + e2) * addressOfIndex k = fp * addressOfIndex (e1 + e2 + k) := by
            rw [mul_assoc, addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add]
          change L.read ((wd L fp (D.cellAt p)).limb 0 * addressOfIndex k) = some w at hw
          rw [hp', hl, ha] at hw
          show w = wd L fp (D.cellAt run[k])
          rw [LCert.runFrom_spec hp k hk]
          exact (wd_of hw).symm
        · exact absurd hp Bool.false_ne_true
      · exact absurd hp Bool.false_ne_true
    | _ => exact absurd hp Bool.false_ne_true
  | hint _ => trivial
  | touch t p =>
    obtain ⟨ins, pc, hp, hh⟩ := wit_holds hW h
    exact isLoad_holds hp hh

end Facts

/-! ## Control statements' facts -/

section Ctl

variable {κ : ℕ} {L : MemoryImage κ} {fp : K} {D : LCert} {code : List OffsetInstruction} {entry : ℕ}

/-- An offset of the code is its lane's instruction. -/
theorem lane_code (hD : D.LanesSpec code) {w : ℕ} (hw : w < code.length) :
    code[w]? = some (insOf (D.lane w)) := by
  rw [List.getElem?_eq_getElem hw, (hD.2 w _ (List.getElem?_eq_getElem hw)).1]

/-- An offset of the code is in its lane's run, block and range. -/
theorem lane_run (hD : D.LanesSpec code) {w : ℕ} (hw : w < code.length) :
    ∃ r, D.lay.InRun r w ∧ laneBid (D.lane w) = (D.lay.run r).b ∧
      laneCs (D.lane w) = (D.lay.blk (D.lay.run r).b).cs ∧ laneCe (D.lane w) = (D.lay.blk (D.lay.run r).b).ce :=
  (hD.2 w _ (List.getElem?_eq_getElem hw)).2

/-- **A control statement's anchor** is a `JUMP` of the code, on block `b`'s path. -/
theorem anchorJump_spec (hD : D.LanesSpec code) {x b oc od of : ℕ} (hx : x < code.length)
    (h : D.anchorJump x b = some (oc, od, of)) :
    code[x]? = some (.jump oc od of) ∧ ∃ r, D.lay.InRun r x ∧ (D.lay.run r).b = b := by
  simp only [LCert.anchorJump, Bool.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  split_ifs at h with hb
  · obtain ⟨r, hr, hbid, -, -⟩ := lane_run hD hx
    refine ⟨?_, r, hr, hbid ▸ hb.2⟩
    rw [lane_code hD hx]
    split at h
    · rename_i oc' od' of' he
      obtain ⟨⟨⟩⟩ := h
      rw [he]
    · exact absurd h (by simp)

/-- **An offset dominating `p`, by its lane**: before `p`, its block's range holding `p`. -/
theorem offHolds_of_path (hD : D.LanesSpec code) {p : ℕ} (hP : PathHolds D.lay (OffHolds L fp entry code) p)
    {w : ℕ} (hn : w < code.length) (hw : w < p) (hce : p < laneCe (D.lane w)) : OffHolds L fp entry code w := by
  obtain ⟨r, hr, -, -, he⟩ := lane_run hD hn
  exact hP w r hr hw (he ▸ hce)

/-- A cell a `SET` that ran defines, of an immediate the powers name. -/
theorem cellIs_of_off {F : Exec.Facts} (hF : F.pows.Ok) {w o k0 k1 : ℕ} {s : Sym}
    (hO : OffHolds L fp entry code w) (hw : code[w]? = some (.set o k0 k1)) (hs : F.symOf k0 k1 = some s) :
    CellIs L fp o s :=
  CellIs.of_set (pc := entry + w) hF (hO _ hw) hs

/-- A one-entry environment, at a depth that fits its key. -/
noncomputable def single (o : ℕ) (s : Sym) : Trie Sym := (Trie.nil : Trie Sym).set s (o + 1) o

theorem single_get (o : ℕ) (s : Sym) : (single o s).get o = some s := Trie.get_set_self Nat.lt_two_pow_self

/-- **A known cell, as an environment** (for the window checker's lemmas that read one). -/
theorem envHolds_of_cellIs {o : ℕ} {s : Sym} (h : CellIs L fp o s) : EnvHolds L fp (single o s) :=
  EnvHolds.nil.set h

/-- **A range check bounds both its cells**: `DEREF *(fp[x])`, `MUL fp[z] = fp[x]·fp[y]`,
`DEREF *(fp[y])` with `fp[z] = g^m` give `fp[x] = g^e`, `fp[y] = g^e'`, `e, e' ≤ m`
(`rangeFact_holds`). -/
theorem range_bound (hκ : κ ≤ 32) {pc0 pc1 pc2 x y z t1 t2 m : ℕ}
    (h0 : Guest.Holds L pc0 fp (.deref x 0 t1 .cell)) (h1 : Guest.Holds L pc1 fp (.mul x y z))
    (h2 : Guest.Holds L pc2 fp (.deref y 0 t2 .cell)) (hz : CellIs L fp z (.gp m)) (hm : m < 2 ^ 63) :
    BndHolds L fp [(x, m + 1), (y, m + 1)] := by
  have hprev : ∀ p ∈ [(pc1, OffsetInstruction.mul x y z), (pc0, .deref x 0 t1 .cell)],
      Guest.Holds L p.1 fp p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact h1
    · exact h0
  have := rangeFact_holds hκ (envHolds_of_cellIs hz) hprev h2
  have hr : rangeFact (single z (.gp m)) y [(pc1, .mul x y z), (pc0, .deref x 0 t1 .cell)] =
      [.range x y (m + 1)] := by
    simp only [rangeFact, single_get, Sym.expo, and_self, ite_true, hm]
  rw [hr] at this
  obtain ⟨e, e', hs, hx, hy⟩ := this _ List.mem_cons_self
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨e, by simp only; omega, hx⟩
  · exact ⟨e', by simp only; omega, hy⟩

/-- The valuation of the cells is `valG` when the cells are `Cert.locs`' (what `cellsOk` checks). -/
theorem val_eq_valG {C : Cert} (h : ∀ v : Core.V, D.cellAt v = C.locs.getD v.idx 0) :
    (fun v ↦ wd L fp (D.cellAt v)) = valG L fp C := by
  funext v; rw [h]; rfl

end Ctl

/-! ## Known cells from the instructions that made them -/

section Cells

variable {κ : ℕ} {L : MemoryImage κ} {fp : K}

/-- A product of a known frame address by a known power of `g`: `fp·g^(e₁+e₂)`. -/
theorem cellIs_mulFpg {pc x y z e1 e2 : ℕ} (hh : Guest.Holds L pc fp (.mul x y z))
    (hx : CellIs L fp x (.fpg e1)) (hy : CellIs L fp y (.gp e2)) : CellIs L fp z (.fpg (e1 + e2)) := by
  obtain ⟨vX, vY, hX, hY, hZ⟩ := hh
  unfold CellIs at hx hy ⊢
  obtain rfl := Option.some.inj (hX.symm.trans hx)
  obtain rfl := Option.some.inj (hY.symm.trans hy)
  rw [hZ, Sym.val, Sym.val, Sym.val, ← ofK_mul, mul_assoc, addressOfIndex, addressOfIndex, addressOfIndex,
    ← pow_add]

/-- A word stored through a frame cell and read back at the same place: `DEREF fp[q]·g^off ← fp[s]`
with `fp[s]` known, then `DEREF fp[q]·g^off = fp[d]`. -/
theorem cellIs_load {pc pc' q off s d : ℕ} {v : Sym} (hst : Guest.Holds L pc fp (.deref q off s .cell))
    (hs : CellIs L fp s v) (hld : Guest.Holds L pc' fp (.deref q off d .cell)) : CellIs L fp d v := by
  obtain ⟨p, v3, hp, -, h3, h4⟩ := hst
  obtain ⟨p', v3', hp', -, h3', h4'⟩ := hld
  obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
  unfold CellIs at hs ⊢
  obtain rfl := Option.some.inj (h3.symm.trans hs)
  rw [h3']
  exact congrArg some (Option.some.inj (h4'.symm.trans h4))

/-- `main`'s frame is `1`: the self frame pointer `fp·g^e` is `g^e`. -/
theorem cellIs_main (hfp : fp = 1) {o e : ℕ} (h : CellIs L fp o (.gp e)) : CellIs L fp o (.fpg e) := by
  unfold CellIs at h ⊢
  rw [h, Sym.val, Sym.val, hfp, one_mul]

end Cells

/-! ## More of the window checker's tests on the witness book -/

theorem envStoresOk_of {ws : List Exec.Atom} {q : ℕ} {env : List (ℕ × Sym)}
    (h : ∀ p ∈ env, p.2 = .fpg 0 ∧ ∃ pc, .instr pc (.deref q p.1 q .cell) ∈ ws) :
    envStoresOk (bookW ws) q env = true := by
  refine List.all_eq_true.mpr fun p hp ↦ ?_
  obtain ⟨h1, pc, h2⟩ := h p hp
  rw [Bool.and_eq_true, h1]
  exact ⟨by simp [Sym.beq], loadOk_of h2⟩

end

end LeanVM.Guest.Local
