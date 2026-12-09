/-
  LeanVM.Guest.B2C.CellsHold

  What a frame holding what the honest memory puts there gives of the cells a certificate names.
-/

module

public import LeanVM.Guest.B2C.CplSpec
public import LeanVM.Guest.B2C.CLoc
public import LeanVM.Guest.CheckSound
import Mathlib.Data.List.GetD
import LeanVM.Parameters.Field

/-!
# The facts on a frame's cells

`LHolds`: what an atom on frame cells (`Check.LAtom`) says of the memory. `clocW_get`: a window's
packed cells are the certificate's (`LocOk`). `val_cell`, `locC_holds`: on a frame holding what the
honest memory puts there (`FrameHolds`), each value the path names is at its cell, and each atom of
the path holds on its cells.
-/

namespace LeanVM.Guest.B2C

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec
open LeanVM.Guest.Check LeanVM.Guest.Memory

@[expose] public section

theorem gpow_addC (a b : ℕ) : addressOfIndex (a + b) = addressOfIndex a * addressOfIndex b := by
  simp [Parameters.addressOfIndex, pow_add]

theorem isInK_ofK (a : K) : IsInK (ofK a) := (isInK_iff _).mpr ⟨a, rfl⟩

theorem imm_one : OffsetInstruction.immediateWord 1 0 = 1 := (imm_of_ofBits rfl).trans ofK_one

section Sem

variable {κ : ℕ} (L : MemoryImage κ) (fp : ℕ)

/-- The word of frame cell `o`. -/
noncomputable abbrev rdc (o : ℕ) : Option E := L.read (addressOfIndex fp * addressOfIndex o)

/-- **What a fact on frame cells says.** -/
def LHolds : LAtom → Prop
  | .const d x => rdc L fp d = some x
  | .add d a b => ∃ va vb, rdc L fp a = some va ∧ rdc L fp b = some vb ∧ rdc L fp d = some (va + vb)
  | .mul d a b => ∃ va vb, rdc L fp a = some va ∧ rdc L fp b = some vb ∧ rdc L fp d = some (va * vb)
  | .same a b => ∃ v, rdc L fp a = some v ∧ rdc L fp b = some v
  | .load d p off => ∃ pv vd, rdc L fp p = some pv ∧ IsInK pv ∧ rdc L fp d = some vd ∧
      L.read (pv.limb 0 * addressOfIndex off) = some vd
  | .ne x i p => ∃ vx vi, rdc L fp x = some vx ∧ rdc L fp i = some vi ∧
      rdc L fp p = some (vx * vi) ∧ vx * vi = 1
  | .range x y t1 t2 k => ∃ vx vy v1 v2, rdc L fp x = some vx ∧ IsInK vx ∧ rdc L fp y = some vy ∧
      IsInK vy ∧ rdc L fp t1 = some v1 ∧ rdc L fp t2 = some v2 ∧
      L.read (vx.limb 0 * addressOfIndex 0) = some v1 ∧ L.read (vy.limb 0 * addressOfIndex 0) =
          some v2 ∧
      rdc L fp k = some (vx * vy)
  | .inK a b => ∃ va vb, rdc L fp a = some va ∧ IsInK va ∧ rdc L fp b = some vb ∧ IsInK vb
  | .keccak ins outs inOdd outOdd => ∃ oc : KeccakOutputCells, outs.length = oc.cellCount ∧
      ∃ input output : Fin 13 → E,
      (∀ c : Fin 13, rdc L fp (ins.getD c 0) = some (input c)) ∧
      (∀ c : Fin 13, c.val < oc.cellCount → rdc L fp (outs.getD c 0) = some (output c)) ∧
      KeccakCellsRelation input output (.cells inOdd outOdd oc)
  | .keccakMode ins outs mode => outs.length = mode.cellCount ∧
      ∃ input output : Fin 13 → E,
      (∀ c : Fin 13, rdc L fp (ins.getD c 0) = some (input c)) ∧
      (∀ c : Fin 13, c.val < mode.cellCount → rdc L fp (outs.getD c 0) = some (output c)) ∧
      KeccakCellsRelation input output mode
  | .addr p run => ∃ c0 rest, run = c0 :: rest ∧ rdc L fp p = some (ofK (addressOfIndex (fp + c0)))
  | .none => True

end Sem

/-! ## A window's cells -/

theorem packC_digit : ∀ (l : List ℕ), (∀ c ∈ l, c < 65536) → ∀ k (hk : k < l.length),
    Nat.mod (Nat.div (packC l) (Nat.pow 65536 k)) 65536 = l[k]
  | [], _, k, hk => absurd hk (Nat.not_lt_zero _)
  | c :: cs, h, 0, _ => by
    have hc := h c List.mem_cons_self
    show (c + packC cs * 65536) / 65536 ^ 0 % 65536 = c
    rw [Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  | c :: cs, h, k + 1, hk => by
    have hc := h c List.mem_cons_self
    have hk' : k < cs.length := by simpa using hk
    have ih := packC_digit cs (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) k hk'
    rw [List.getElem_cons_succ]
    show (c + packC cs * 65536) / 65536 ^ (k + 1) % 65536 = cs[k]
    rw [Nat.pow_succ, Nat.mul_comm (65536 ^ k), ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hc, Nat.zero_add]
    exact ih

theorem insC_get : ∀ {v c : ℕ} (ps : List (ℕ × ℕ × ℕ)), insC v ps = some c → ∃ j, (v, c, j) ∈ ps
  | _, _, [], h => by simp [insC] at h
  | v, c, p :: ps, h => by
    simp only [insC] at h
    cases hb : Nat.beq p.1 v
    · rw [hb] at h
      obtain ⟨j, hj⟩ := insC_get ps h
      exact ⟨j, List.mem_cons_of_mem _ hj⟩
    · rw [hb] at h
      obtain rfl := Nat.eq_of_beq_eq_true hb
      obtain rfl := Option.some.inj h
      exact ⟨p.2.2, List.mem_cons_self⟩

/-- A base-`2^16` digit by a shift and a mask, as `CLoc.get?` reads it. -/
theorem digit16_eq (x k : ℕ) :
    Nat.land (Nat.shiftRight x (Nat.mul 16 k)) 65535 = Nat.mod (Nat.div x (Nat.pow 65536 k)) 65536 := by
  have h1 : Nat.land (Nat.shiftRight x (Nat.mul 16 k)) 65535 = (x >>> (16 * k)) &&& (2 ^ 16 - 1) := rfl
  rw [h1, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  rfl

/-- **A window's packed cells are the certificate's.** -/
theorem clocW_get {C : Cert} {n i : ℕ} (hcont : Cont C n) (hi : i ≤ n)
    (hins : C.insOk (listElementOrDefault C.ins i []) = true) (hn : C.cuts.length = n)
    (hb : (listElementOrDefault C.cells i []).all (fun c ↦ Nat.blt c 65536) = true) {v c : ℕ}
    (h : (clocW C i).get? v = some c) : C.locs.getD v 0 = c := by
  unfold CLoc.get? clocW at h
  simp only at h
  cases hr : (Nat.ble (listElementOrDefault C.los i 0) v && Nat.blt v (Nat.add (listElementOrDefault C.los i 0) (listElementOrDefault C.cells i []).length))
  · rw [hr] at h
    obtain ⟨j, hj⟩ := insC_get _ h
    have := List.all_eq_true.mp hins _ hj
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at this
    obtain ⟨⟨hjn, hlo⟩, hget⟩ := this
    obtain ⟨hm, hget⟩ := List.getElem?_eq_some_iff.mp hget
    rw [show v = listElementOrDefault C.los j 0 + (v - listElementOrDefault C.los j 0)
        by omega, cont_locs hcont (hn ▸ hjn) hm, hget]
  · rw [hr] at h
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hr
    obtain ⟨h1, h2⟩ := hr
    have hm : v - listElementOrDefault C.los i 0 < (listElementOrDefault C.cells i []).length := by
      change v < listElementOrDefault C.los i 0 + _ at h2
      omega
    simp only [Bool.cond_true, Option.some.injEq] at h
    rw [show v = listElementOrDefault C.los i 0 + (v - listElementOrDefault C.los i 0)
        by omega, cont_locs hcont hi hm]
    rw [digit16_eq, show Nat.sub v (listElementOrDefault C.los i 0) = v - listElementOrDefault C.los i 0
        from rfl,
      packC_digit _ (fun x hx ↦ Nat.blt_eq.mp (List.all_eq_true.mp hb x hx)) _ hm] at h
    exact h

/-! ## The atoms of a path hold -/

section Frame

variable {κ : ℕ} {L : MemoryImage κ} {j fp : ℕ} {σ : Val} {es : List Ev} {vs : List V}
  {kfps : List ℕ} {hdr : E × E} {loc : CLoc}

/-- A window's cells are the certificate's. -/
def LocOk (j : ℕ) (loc : CLoc) : Prop := ∀ (v : V) (c : ℕ), loc.get? v.idx = some c → cellJ j v = c

theorem loc_cell (hl : LocOk j loc) {v : V} (h : 2 ≤ loc.cell v) : cellJ j v = loc.cell v := by
  unfold CLoc.cell at h ⊢
  rcases hg : loc.get? v.idx with _ | c
  · rw [hg] at h; simp at h
  · rw [Option.getD_some]
    exact hl v c hg

theorem inFrame_mem {n : ℕ} : ∀ {l : List ℕ}, inFrame n l = true → ∀ c ∈ l, 2 ≤ c ∧ c < n
  | [], _, _, hc => (List.not_mem_nil hc).elim
  | x :: l, h, c, hc => by
    simp only [inFrame, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨h.1.1, h.1.2⟩
    · exact inFrame_mem h.2 c hc

theorem uses_named {e : Ev} (he : e ∈ es) {v : V} (hv : v ∈ e.uses) :
    v ∈ namedOf (coreOf j).params es vs := by
  unfold namedOf
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hv⟩))

/-- **A value the path names holds its word at its cell.** -/
theorem val_cell (hF : FrameHolds L j fp σ es vs kfps hdr) (hl : LocOk j loc) {v : V}
    (hv : v ∈ namedOf (coreOf j).params es vs) (h2 : 2 ≤ loc.cell v) (h3 : loc.cell v < fsN j) :
    rdc L fp (loc.cell v) = some (σ v) := by
  have e := loc_cell hl h2
  have := hF.val v hv (e ▸ h2) (e ▸ h3)
  rw [e, gpow_addC] at this
  exact this

theorem mem_nextCells {locs : List ℕ} {n : ℕ} {ta : List V} {c : ℕ} (h : c ∈ nextCells locs n ta) :
    ∃ k w, ta[k]? = some w ∧ locs.getD w.idx 0 = c ∧ c = n + (2 + k) := by
  unfold nextCells at h
  obtain ⟨p, hp, hpc⟩ := List.mem_filterMap.mp h
  cases hb : Nat.beq (locs.getD p.1.idx 0) (n + (2 + p.2))
  · rw [hb] at hpc; cases hpc
  · rw [hb, Bool.cond_true, Option.some.injEq] at hpc
    exact ⟨p.2, p.1, List.mem_zipIdx_iff_getElem?.mp hp, (Nat.eq_of_beq_eq_true hb).trans hpc, hpc.symm⟩

/-- A value at one of the next frame's cells (`nxOf`) holds its word. -/
theorem next_cell (hF : FrameHolds L j fp σ es vs kfps hdr) (hl : LocOk j loc) {v : V}
    (hv : v ∈ namedOf (coreOf j).params es vs) (h : (nxOf j).any (Nat.beq (loc.cell v)) = true) :
    rdc L fp (loc.cell v) = some (σ v) := by
  obtain ⟨c, hc, hvc⟩ := List.any_eq_true.mp h
  obtain rfl := Nat.eq_of_beq_eq_true hvc
  obtain ⟨k, w, hk, hw, hck⟩ := mem_nextCells hc
  have hv' : cellJ j v = fsN j + (2 + k) := by rw [loc_cell hl (by omega), hck]
  have := hF.nxt k w v hk (by rw [← hck]; exact hw) hv hv'
  rw [← hck, gpow_addC] at this
  exact this

/-- **A value whose cell is `cellOkC` holds its word at its cell.** -/
theorem cellOk_cell (hF : FrameHolds L j fp σ es vs kfps hdr) (hl : LocOk j loc) {v : V}
    (hv : v ∈ namedOf (coreOf j).params es vs) (h : cellOkC loc (fsN j) (nxOf j) v = true) :
    rdc L fp (loc.cell v) = some (σ v) := by
  unfold cellOkC at h
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · have := inFrame_mem h _ List.mem_cons_self
    exact val_cell hF hl hv this.1 this.2
  · exact next_cell hF hl hv h

/-- A range check's temporary holds its word at its cell. -/
theorem tmp_cell (hF : FrameHolds L j fp σ es vs kfps hdr) (hl : LocOk j loc) {e : Ev} (he : e ∈ es)
    {t : V} (ht : t ∈ e.tmps) (h2 : 2 ≤ loc.cell t) (h3 : loc.cell t < fsN j) :
    rdc L fp (loc.cell t) = some (σ t) := by
  have e' := loc_cell hl h2
  have := hF.tmp e he t ht (e' ▸ h2) (e' ▸ h3)
  rw [e', gpow_addC] at this
  exact this

/-- **An atom of the path holds on its cells.** -/
theorem locC_holds (hF : FrameHolds L j fp σ es vs kfps hdr) (hl : LocOk j loc)
    (hev : ∀ e ∈ es, e.Holds L.read σ) {a : Core.Atom} (ha : Ev.atom a ∈ es)
    (hin0 : inFrame (fsN j) (cellsC (locC loc a)) = true ∨
      nxtAtom loc (fsN j) (nxOf j) a = true) : LHolds L fp (locC loc a) := by
  have hh := hev _ ha
  have hall : inFrame (fsN j) (cellsC (locC loc a)) = true ∨
      ∀ v ∈ atomUses a, cellOkC loc (fsN j) (nxOf j) v = true := by
    rcases hin0 with h | h
    · exact .inl h
    · right
      cases a <;> simp only [nxtAtom, Bool.and_eq_true, reduceCtorEq] at h <;>
        simp only [atomUses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
        tauto
  have V : ∀ v ∈ Ev.uses (.atom a), loc.cell v ∈ cellsC (locC loc a) →
      rdc L fp (loc.cell v) = some (σ v) := fun v hv hc ↦ by
    rcases hall with h | h
    · exact val_cell hF hl (uses_named ha hv) (inFrame_mem h _ hc).1 (inFrame_mem h _ hc).2
    · exact cellOk_cell hF hl (uses_named ha hv) (h v (by simpa [Ev.uses] using hv))
  have hin : (nxtAtom loc (fsN j) (nxOf j) a = false) → inFrame (fsN j) (cellsC (locC loc a)) = true :=
    fun hn ↦ hin0.resolve_right (by rw [hn]; exact Bool.false_ne_true)
  cases a with
  | const d x =>
    exact (V d (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC])).trans (by rw [hh])
  | add d x y =>
    refine ⟨σ x, σ y, V x (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC]),
      V y (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC]), ?_⟩
    rw [V d (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC])]
    exact congrArg some hh
  | mul d x y =>
    refine ⟨σ x, σ y, V x (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC]),
      V y (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC]), ?_⟩
    rw [V d (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC])]
    exact congrArg some hh
  | copy d x =>
    refine ⟨σ x, ?_, V x (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC])⟩
    rw [V d (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC])]
    exact congrArg some hh
  | load d p off =>
    obtain ⟨hK, hr⟩ := hh
    exact ⟨σ p, σ d, V p (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC]), hK,
      V d (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC]), hr⟩
  | assertEq x y =>
    refine ⟨σ x, V x (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC]), ?_⟩
    rw [V y (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC])]
    exact congrArg some (eq_of_add_eq_zero hh).symm
  | assertNe x i p =>
    obtain ⟨h1, h2⟩ := hh
    refine ⟨σ x, σ i, V x (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC]),
      V i (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC]), ?_, h1 ▸ h2⟩
    rw [V p (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC]), h1]
  | rangeCheck x y t1 t2 k =>
    have hin := hin rfl
    obtain ⟨⟨hKx, h1⟩, hk, ⟨hKy, h2⟩⟩ := hh
    have T : ∀ t ∈ [t1, t2], loc.cell t ∈ cellsC (locC loc (.rangeCheck x y t1 t2 k)) →
        rdc L fp (loc.cell t) = some (σ t) := fun t ht hc ↦
      tmp_cell hF hl ha (by simpa [Ev.tmps, atomTmps] using ht) (inFrame_mem hin _ hc).1
        (inFrame_mem hin _ hc).2
    refine ⟨σ x, σ y, σ t1, σ t2, V x (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC]), hKx,
      V y (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC]), hKy,
      T t1 (by simp) (by simp [locC, cellsC]), T t2 (by simp) (by simp [locC, cellsC]), h1, h2, ?_⟩
    rw [V k (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC]), hk]
  | touch t p =>
    have hin := hin rfl
    obtain ⟨hK, hr⟩ := hh
    have ht := inFrame_mem hin (loc.cell t) (by simp [locC, cellsC])
    exact ⟨σ p, σ t, V p (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC]), hK,
      tmp_cell hF hl ha (by simp [Ev.tmps, atomTmps]) ht.1 ht.2, hr⟩
  | assertInK x y =>
    obtain ⟨hx, hy⟩ := hh
    exact ⟨σ x, σ y, V x (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC]), hx,
      V y (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC]), hy⟩
  | keccak ins outs inOdd outOdd =>
    obtain ⟨hli, oc, hlo, hk⟩ := hh
    have W : ∀ (l : List Core.V) (c : Fin 13), c.val < l.length → (∀ v ∈ l, v ∈ ins ++ outs) →
        rdc L fp ((l.map loc.cell).getD c 0) = some (cells13 (l.map σ) c) := by
      intro l c hc hs
      have hm : l[c.val] ∈ ins ++ outs := hs _ (List.getElem_mem hc)
      rw [List.getD_eq_getElem _ _ (by simpa using hc), cells13,
        List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_map]
      apply V _ (by simpa [Ev.uses, atomUses] using hm)
      simp only [locC, cellsC, List.mem_append, List.mem_map]
      rcases List.mem_append.mp hm with h | h
      · exact .inl ⟨_, h, rfl⟩
      · exact .inr ⟨_, h, rfl⟩
    exact ⟨oc, by simpa using hlo, _, _,
      fun c ↦ W ins c (by rw [hli]; exact c.isLt) (fun v hv ↦ List.mem_append_left _ hv),
      fun c hc ↦ W outs c (by rw [hlo]; exact hc) (fun v hv ↦ List.mem_append_right _ hv), hk⟩
  | keccakMode ins outs mode =>
    obtain ⟨hli, hlo, hk⟩ := hh
    have W : ∀ (l : List Core.V) (c : Fin 13), c.val < l.length → (∀ v ∈ l, v ∈ ins ++ outs) →
        rdc L fp ((l.map loc.cell).getD c 0) = some (cells13 (l.map σ) c) := by
      intro l c hc hs
      have hm : l[c.val] ∈ ins ++ outs := hs _ (List.getElem_mem hc)
      rw [List.getD_eq_getElem _ _ (by simpa using hc), cells13,
        List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_map]
      apply V _ (by simpa [Ev.uses, atomUses] using hm)
      simp only [locC, cellsC, List.mem_append, List.mem_map]
      rcases List.mem_append.mp hm with h | h
      · exact .inl ⟨_, h, rfl⟩
      · exact .inr ⟨_, h, rfl⟩
    exact ⟨by simpa using hlo, _, _,
      fun c ↦ W ins c (by rw [hli]; exact c.isLt) (fun v hv ↦ List.mem_append_left _ hv),
      fun c hc ↦ W outs c (by rw [hlo]; exact hc) (fun v hv ↦ List.mem_append_right _ hv), hk⟩
  | frameAddr p run =>
    cases run with
    | nil => trivial
    | cons r rs =>
      have hr := inFrame_mem (hin rfl) (loc.cell r) (by simp [locC, cellsC])
      have hp : (p, r) ∈ addrs es := List.mem_filterMap.mpr ⟨_, ha, rfl⟩
      refine ⟨loc.cell r, rs.map loc.cell, rfl, ?_⟩
      rw [V p (by simp [Ev.uses, atomUses]) (by simp [locC, cellsC]), hF.addr _ hp,
        loc_cell hl hr.1]
  | hint h => trivial

end Frame

end
end LeanVM.Guest.B2C
