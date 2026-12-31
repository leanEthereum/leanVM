module

public import LeanVM.Compiler.Check.Moded.Core

/-! # Joins, calls and statements of the packed walk -/

namespace LeanVM.Compiler.ModedWalk

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Parameters

@[expose] public section

variable {E : Env} {cx : MCx} {B s : MSt} {f : St} {z : R}

/-! ## Several writes at once -/

/-- `s'` is `s` with the cells `C` and the slots `D` written. -/
structure Ext (s s' : MSt) (C : ℕ → Prop) (D : ℕ → ℕ → Prop) : Prop where
  S : ∀ c, s'.has c = true ↔ s.has c = true ∨ C c
  H : ∀ o k, s'.hasH o k = true ↔ s.hasH o k = true ∨ D o k
  aS : ∀ c, c ∈ s'.aS ↔ c ∈ s.aS ∨ C c
  aH : ∀ o k, (o, k) ∈ s'.aH ↔ (o, k) ∈ s.aH ∨ D o k
  ones : s'.ones = s.ones
  aO : s'.aO = s.aO
  cur : s'.cur = s.cur
  hq : s'.hq = s.hq
  bq : s'.bq = s.bq
  cq : s'.cq = s.cq
  res : s'.res = s.res

theorem Ext.refl (s : MSt) : Ext s s (fun _ => False) (fun _ _ => False) :=
  ⟨by simp, by simp, by simp, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Ext.add {s s' : MSt} {C D} (h : Ext s s' C D) (c : ℕ) : Ext s (s'.add c) (fun d => C d ∨ d = c) D where
  S d := by rw [MSt.has_add, h.S]; tauto
  H := h.H
  aS d := by change d ∈ c :: s'.aS ↔ _; rw [List.mem_cons, h.aS]; tauto
  aH := h.aH
  ones := h.ones
  aO := h.aO
  cur := h.cur
  hq := h.hq
  bq := h.bq
  cq := h.cq
  res := h.res

theorem Ext.addH {s s' : MSt} {C D} (h : Ext s s' C D) (o j : ℕ) :
    Ext s (s'.addH o j) C (fun o' j' => D o' j' ∨ (o' = o ∧ j' = j)) where
  S := h.S
  H o' j' := by rw [MSt.hasH_addH, h.H]; tauto
  aS := h.aS
  aH o' j' := by change (o', j') ∈ (o, j) :: s'.aH ↔ _; rw [List.mem_cons, h.aH, Prod.mk.injEq]; tauto
  ones := h.ones
  aO := h.aO
  cur := h.cur
  hq := h.hq
  bq := h.bq
  cq := h.cq
  res := h.res

theorem Ext.congr {s s' : MSt} {C C' : ℕ → Prop} {D D' : ℕ → ℕ → Prop} (h : Ext s s' C D) (hC : ∀ c, C c ↔ C' c)
    (hD : ∀ o k, D o k ↔ D' o k) : Ext s s' C' D' :=
  { h with S := fun c => by rw [h.S, hC], H := fun o k => by rw [h.H, hD], aS := fun c => by rw [h.aS, hC],
           aH := fun o k => by rw [h.aH, hD] }

theorem Ext.foldAddH (o lo : ℕ) : ∀ (l : List ℕ) {s s' : MSt} {C D}, Ext s s' C D →
    Ext s (l.foldl (fun st k => st.addH o (lo + k)) s') C (fun o' j' => D o' j' ∨ (o' = o ∧ ∃ k ∈ l, j' = lo + k))
  | [], _, _, _, _, h => h.congr (fun _ => Iff.rfl) (by simp)
  | k :: l, _, _, _, _, h => (foldAddH o lo l (h.addH o (lo + k))).congr (fun _ => Iff.rfl) (by
      intro o' j'
      simp only [List.mem_cons, exists_eq_or_imp]
      tauto)

/-- **A callee frame's stores** (`callStores`): the arguments from slot `argBase`, then the callee's own frame pointer
and its return target, in the slots `selfFp`, `1` and `0`. Through `nfp`, the slots below `argBase + n`. -/
theorem Ext.stores (s : MSt) (nfp n : ℕ) :
    Ext s ((((s.addHRun nfp argBase n).addH nfp selfFp).addH nfp 1).addH nfp 0) (fun _ => False)
      (fun o j => o = nfp ∧ j < argBase + n) :=
  (((((Ext.refl s).foldAddH nfp argBase (List.range n)).addH nfp selfFp).addH nfp 1).addH nfp 0).congr
    (fun _ => Iff.rfl) fun o j => by
      -- The header's three slots are those below the first argument's.
      simp only [false_or, List.mem_range, argBase, selfFp]
      constructor
      · rintro (((⟨rfl, k, hk, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) <;> exact ⟨rfl, by omega⟩
      · rintro ⟨rfl, h⟩
        by_cases h3 : 3 ≤ j
        · exact Or.inl (Or.inl (Or.inl ⟨rfl, j - 3, by omega, by omega⟩))
        · have h2 : j = 2 ∨ j = 1 ∨ j = 0 := by omega
          rcases h2 with rfl | rfl | rfl <;> simp

/-- `Ext.readRets`, from return cell `i` on. -/
theorem Ext.readRetsFrom (nfp n : ℕ) : ∀ (rets : List ℕ) (i : ℕ) {s s' : MSt} {C},
    Ext s s' C (fun o j => o = nfp ∧ j < argBase + n + i) →
    Ext s ((rets.zipIdx i).foldl (fun st (r, i) => (st.add r).addH nfp (argBase + n + i)) s')
      (fun c => C c ∨ c ∈ rets) (fun o j => o = nfp ∧ j < argBase + n + i + rets.length)
  | [], i, _, _, _, h => h.congr (by simp) (by simp)
  | r :: rets, i, _, _, _, h =>
      (readRetsFrom nfp n rets (i + 1) (((h.add r).addH nfp (argBase + n + i)).congr (fun _ => Iff.rfl) fun o j => by
        omega)).congr (by intro c; simp only [List.mem_cons]; tauto) fun o j => by
          simp only [List.length_cons]; omega

/-- **The returned words read back** through `nfp`, after the callee frame's stores (`Ext.stores`): the cells `rets`,
and through `nfp` the slots below `argBase + n + rets.length`, the callee's whole signature. -/
theorem Ext.readRets (nfp n : ℕ) (rets : List ℕ) {s s' : MSt} {C}
    (h : Ext s s' C (fun o j => o = nfp ∧ j < argBase + n)) :
    Ext s (readRets s' nfp n rets) (fun c => C c ∨ c ∈ rets)
      (fun o j => o = nfp ∧ j < argBase + n + rets.length) :=
  Ext.readRetsFrom nfp n rets 0 h

/-- **A run of writes, in any order.** -/
theorem Rel.ext (h : Rel B f s) {s' : MSt} {f' : St} {C D} (e : Ext s s' C D)
    (hS : ∀ c, bit f'.S c = true ↔ bit f.S c = true ∨ C c) (hO : f'.O = f.O)
    (hH : ∀ o k, bit (getH f'.H o) k = true ↔ bit (getH f.H o) k = true ∨ D o k)
    (hG : ∀ o k, f'.G.mem o k ↔ f.G.mem o k ∨ D o k) (hc : f'.cur = f.cur) (hq : f'.q = f.q) (hr : f'.res = f.res) :
    Rel B f' s' where
  S c := by rw [Bool.eq_iff_iff, hS, e.S, h.S]
  O c := by rw [hO, e.ones]; exact h.O c
  H o k := by rw [Bool.eq_iff_iff, hH, e.H, h.H]
  cur := by rw [hc, e.cur]; exact h.cur
  hq := by rw [hq, e.hq]; exact h.hq
  bq := by rw [hq, e.bq]; exact h.bq
  cq := by rw [hq, e.cq]; exact h.cq
  res := by rw [hr, e.res]; exact h.res
  gS c := by rw [e.S, e.aS, h.gS]; tauto
  gO c := by rw [e.ones, e.aO]; exact h.gO c
  gH o k := by rw [e.H, e.aH, h.gH]; tauto
  G o k := by rw [e.H, hG, h.G]; tauto

theorem bit_insL : ∀ (cs : List ℕ) (S d : ℕ), bit (insL S cs) d = true ↔ bit S d = true ∨ d ∈ cs
  | [], S, d => by simp [insL]
  | c :: cs, S, d => by
      change bit (natSeqK (ins S c) (fun S => insL S cs)) d = true ↔ _
      rw [natSeqK_eq, bit_insL cs, bit_ins, List.mem_cons]
      simp only [Bool.or_eq_true, decide_eq_true_eq]; tauto

theorem setH_H (f : St) (o m o' k : ℕ) :
    bit (getH (Rel.setH f o m).H o') k = true ↔ bit (getH f.H o') k = true ∨ (o' = o ∧ bit m k = true) := by
  change bit (getH (f.H.set o _) o') k = true ↔ _
  rw [getH_set]
  split
  · next e => subst e; rw [bit_mix, Bool.or_eq_true]; tauto
  · next e => simp [e]

theorem setH_G (f : St) (o m o' k : ℕ) : (Rel.setH f o m).G.mem o' k ↔ f.G.mem o' k ∨ (o' = o ∧ bit m k = true) := by
  change (_ ∨ _) ↔ _; tauto

/-- The mask of the slots a call writes through its callee's frame pointer, the callee's whole signature: its return
target, its own frame pointer, its `n` arguments and its `m` returned words. -/
theorem bit_frame (n m k : ℕ) : bit (runB 0 (Nat.add argBase (Nat.add n m))) k = true ↔ k < argBase + n + m := by
  rw [bit_runB]
  change (decide (0 ≤ k) && decide (k - 0 < argBase + (n + m))) = true ↔ _
  simp only [Nat.zero_le, decide_true, Bool.true_and, decide_eq_true_eq]
  omega

/-! ## Queues -/

theorem pairO_ok (hE : EnvOk E cx) : ∀ {bq : List RHint} {cq : List Core.Hint} {q}, pairO E bq cq = some q →
    pairQ cx.locs cx.pk bq cq = some q
  | [], cq, q, h => by cases cq <;> simpa [pairO, pairQ] using h
  | rh :: bq, [], q, h => by simpa [pairO, pairQ] using h
  | rh :: bq, ch :: cq, q, h => by
      change ife _ _ _ = _ at h
      rw [ife_eq] at h
      split at h
      · next h1 => simp only [pairQ, bufP_ok hE h1, ↓reduceIte]; exact pairO_ok hE h
      · cases h

theorem sameQ_ok (hE : EnvOk E cx) {a b : Q} {base w : MSt} (h1 : a.bq = base.bq) (h2 : a.cq = base.cq)
    (h3 : b.bq = w.bq)
    (h4 : b.cq = w.cq) (h : sameQ E a b = true) : sameBufs cx base w = true := by
  have key : ∀ a b : Q, (match pairO E a.bq a.cq, pairO E b.bq b.cq with
      | some x, some y => band (y.1 == x.1) (y.2 == x.2)
      | _, _ => false) = true → a.bq = base.bq → a.cq = base.cq → b.bq = w.bq → b.cq = w.cq →
          sameBufs cx base w = true := by
    intro a b h h1 h2 h3 h4
    split at h
    · next x y hx hy =>
        have hx := pairO_ok hE hx
        have hy := pairO_ok hE hy
        rw [h1, h2] at hx
        rw [h3, h4] at hy
        unfold sameBufs pairBufs
        rw [hx, hy]
        rw [band_eq] at h
        exact h
    · cases h
  cases a with
  | e => cases b with
    | e =>
        unfold sameBufs pairBufs
        rw [← h1, ← h2, ← h3, ← h4]
        simp [Q.bq, Q.cq, pairQ]
    | mk _ _ _ => exact key _ _ h h1 h2 h3 h4
  | mk _ _ _ => exact key _ _ h h1 h2 h3 h4

theorem doneQ_ok (hE : EnvOk E cx) (h : Rel B f s) (hd : doneQ E f.q = true) : bufsDone cx s = true := by
  have h1 := h.bq; have h2 := h.cq
  unfold bufsDone pairBufs
  rw [← h1, ← h2]
  cases hq : f.q with
  | e => simp [Q.bq, Q.cq, pairQ]
  | mk a b c =>
      rw [hq] at hd
      unfold doneQ at hd
      dsimp only at hd
      split at hd
      · next x hx =>
          simp only [Q.bq, Q.cq, pairO_ok hE hx, Option.map_some]
          rw [band_eq, isNil_eq, isNil_eq] at hd
          exact hd
      · cases hd

theorem noH_ok (hE : EnvOk E cx) {pos n : ℕ} (h : noH E pos n = true) : noHints cx pos n = true := by
  unfold noHints
  rw [List.all_eq_true]
  intro i hi
  unfold noH at h
  rw [Nat.beq_eq] at h
  have := congrArg (·.testBit i) h
  simp only [Nat.zero_testBit] at this
  change ((E.HM >>> (pos + 64)) &&& onesN n).testBit i = false at this
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_onesN, decide_eq_true (List.mem_range.mp hi), Bool.and_true,
    show pos + 64 + i = pos + i + 64 by omega, ← bit_eq] at this
  rw [hE.hints]; unfold ModedWalk.hk
  rw [ife_eq, this]
  rfl

/-! ## Joins -/

/-- What a way gained since the branch. -/
structure Gain (b w : MSt) : Prop where
  S : ∀ c, w.has c = true ↔ b.has c = true ∨ c ∈ w.aS
  O : ∀ c, w.ones.contains c = true ↔ b.ones.contains c = true ∨ c ∈ w.aO
  H : ∀ o k, w.hasH o k = true ↔ b.hasH o k = true ∨ (o, k) ∈ w.aH

/-- `j` is the meet of the ways `ws` of a branch at `b`. -/
structure JRel (b : MSt) (j : J) (ws : List MSt) : Prop where
  ne : ws ≠ []
  S : ∀ c, bit j.S c = true ↔ ∀ w ∈ ws, w.has c = true
  O : ∀ c, bit j.O c = true ↔ ∀ w ∈ ws, w.ones.contains c = true
  G : ∀ o k, (b.hasH o k = true ∨ j.G.mem o k) ↔ ∀ w ∈ ws, w.hasH o k = true
  res : j.res = ws.any (·.res)
  gain : ∀ w ∈ ws, Gain b w

theorem Rel.gain {b w : MSt} {fw : St} (h : Rel b fw w) : Gain b w := ⟨h.gS, h.gO, h.gH⟩

theorem j1_ok {b w : MSt} {fw : St} (h : Rel b fw w) : JRel b (j1 fw) [w] := by
  obtain ⟨S, O, H, G, c, q, r⟩ := fw
  refine ⟨by simp, fun c => ?_, fun c => ?_, fun o k => ?_, ?_, ?_⟩
  · have := h.S c; simp only at this; simp [j1, this]
  · have := h.O c; simp only at this; simp [j1, this]
  · have := h.G o k; simp only at this; simp [j1, this]
  · have := h.res; simp only at this; simp [j1, this]
  · intro w' hw; rw [List.mem_singleton] at hw; subst hw; exact h.gain

theorem meetG_ok {β : Type} (H : Trie ℕ) (k : GL → β) : ∀ (G acc : GL), ∃ G', meetG H G acc k = k G' ∧
    ∀ o j, G'.mem o j ↔ acc.mem o j ∨ (G.mem o j ∧ bit (getH H o) j = true)
  | .nil, acc => ⟨acc, rfl, by simp [GL.mem]⟩
  | .c o m G, acc => by
      have e : meetG H (.c o m G) acc k = ife (Nat.beq (Nat.land m (getH H o)) 0) (meetG H G acc k)
          (meetG H G (.c o (Nat.land m (getH H o)) acc) k) := by
        have : meetG H (.c o m G) acc k = natSeqK (Nat.land m (getH H o)) fun m => ife (Nat.beq m 0) (meetG H G acc k)
            (meetG H G (.c o m acc) k) := rfl
        rw [this, natSeqK_eq]
      rw [e, ife_eq]
      split
      · next h0 =>
          obtain ⟨G', h1, h2⟩ := meetG_ok H k G acc
          refine ⟨G', h1, fun o' j => ?_⟩
          rw [h2]
          have : ∀ j, ¬ (bit m j = true ∧ bit (getH H o) j = true) := fun j hj => by
            have h3 := bit_land m (getH H o) j
            rw [Nat.beq_eq.mp h0, bit_zero, hj.1, hj.2] at h3
            cases h3
          simp only [GL.mem]
          constructor
          · tauto
          · rintro (h | ⟨⟨rfl, h⟩ | h, h'⟩)
            · exact Or.inl h
            · exact absurd ⟨h, h'⟩ (this j)
            · exact Or.inr ⟨h, h'⟩
      · obtain ⟨G', h1, h2⟩ := meetG_ok H k G (.c o (Nat.land m (getH H o)) acc)
        refine ⟨G', h1, fun o' j => ?_⟩
        rw [h2]
        simp only [GL.mem, bit_land, Bool.and_eq_true]
        constructor
        · rintro ((⟨rfl, h, h'⟩ | h) | h)
          · exact Or.inr ⟨Or.inl ⟨rfl, h⟩, h'⟩
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr h.1, h.2⟩
        · rintro (h | ⟨⟨rfl, h⟩ | h, h'⟩)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl ⟨rfl, h, h'⟩)
          · exact Or.inr ⟨h, h'⟩

theorem j2_ok {b w : MSt} {fw : St} {j : J} {ws : List MSt} (hj : JRel b j ws) (h : Rel b fw w) {k : J → R}
    (hk : j2 j fw k = z) : ∃ j', JRel b j' (ws ++ [w]) ∧ k j' = z := by
  obtain ⟨S, O, H, G, c, q, r⟩ := fw
  obtain ⟨S', O', G', r'⟩ := j
  unfold j2 at hk
  simp only [natSeqK_eq, seqB_eq] at hk
  obtain ⟨G1, h1, h2⟩ := meetG_ok H (fun G => k ⟨Nat.land S' S, Nat.land O' O, G, bor r' r⟩) G' .nil
  rw [h1] at hk
  refine ⟨_, ⟨by simp, fun c => ?_, fun c => ?_, fun o k => ?_, ?_, ?_⟩, hk⟩
  · have a := h.S c; have b := hj.S c
    simp only at a b
    rw [bit_land, Bool.and_eq_true, b, a]
    simp [or_imp, forall_and]
  · have a := h.O c; have b := hj.O c
    simp only at a b
    rw [bit_land, Bool.and_eq_true, b, a]
    simp [or_imp, forall_and]
  · have a := h.H o k; have b := hj.G o k; have c := h.gH o k
    simp only at a b
    rw [h2, a]
    simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, ← b, GL.mem, false_or]
    constructor
    · rintro (h | h)
      · exact ⟨Or.inl h, c.mpr (Or.inl h)⟩
      · exact ⟨Or.inr h.1, h.2⟩
    · rintro ⟨h | h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, h'⟩
  · have a := h.res; have b := hj.res
    simp only at a b
    simp [a, b]
  · intro w' hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hj.gain w' hw
    · rw [List.mem_singleton] at hw; subst hw; exact h.gain

theorem addG_ok (k : St → R) : ∀ (G : GL) (f : St), ∃ f', addG G f k = k f' ∧ f'.S = f.S ∧ f'.O = f.O ∧ f'.cur = f.cur ∧
    f'.q = f.q ∧ f'.res = f.res ∧
    (∀ o j, bit (getH f'.H o) j = true ↔ bit (getH f.H o) j = true ∨ G.mem o j) ∧
    ∀ o j, f'.G.mem o j ↔ f.G.mem o j ∨ G.mem o j
  | .nil, f => ⟨f, rfl, rfl, rfl, rfl, rfl, rfl, by simp [GL.mem], by simp [GL.mem]⟩
  | .c o m G, f => by
      obtain ⟨f', h1, h2, h3, h4, h5, h6, h7, h8⟩ := addG_ok k G (Rel.setH f o m)
      refine ⟨f', ?_, h2, h3, h4, h5, h6, fun o' j => ?_, fun o' j => ?_⟩
      · change putH f o m (fun st => addG G st k) = _
        rw [putH_eq, h1]
      · rw [h7, setH_H]; simp only [GL.mem]; tauto
      · rw [h8, setH_G]; simp only [GL.mem]; tauto

/-- **A join.** -/
theorem joinK_ok {b : MSt} {j : J} {ws : List MSt} (h : Rel B f b) (hj : JRel b j ws) {k : St → R}
    (hk : joinK f j k = z) :
    ∃ f', Rel B f' (joinAll b ws) ∧ k f' = z := by
  obtain ⟨S, O, H, G, c, q, r⟩ := f
  obtain ⟨S', O', G', r'⟩ := j
  unfold joinK at hk
  simp only [seqB_eq] at hk
  obtain ⟨f', h1, h2, h3, h4, h5, h6, h7, h8⟩ := addG_ok k G' ⟨S', O', H, G, c, q, bor r' r⟩
  rw [h1] at hk
  refine ⟨f', ?_, hk⟩
  cases ws with
  | nil => exact absurd rfl hj.ne
  | cons w ws =>
      have gw := hj.gain w List.mem_cons_self
      have mem : ∀ {P : MSt → Prop}, (∀ x ∈ w :: ws, P x) → P w := fun h => h w List.mem_cons_self
      have hS : ∀ d, (joinAll b (w :: ws)).has d = true ↔ (d ∈ w.aS ∧ ∀ x ∈ w :: ws, x.has d = true) ∨
        b.has d = true := by
        intro d
        simp only [joinAll, MSt.has]
        rw [nmap_foldInsert, List.mem_filter, List.all_eq_true]
      have hO : ∀ d, (joinAll b (w :: ws)).ones.contains d = true ↔
          (d ∈ w.aO ∧ ∀ x ∈ w :: ws, x.ones.contains d = true) ∨ b.ones.contains d = true := by
        intro d
        simp only [joinAll]
        rw [nmap_foldInsert, List.mem_filter, List.all_eq_true]
      have hH : ∀ o k, (joinAll b (w :: ws)).hasH o k = true ↔
          ((o, k) ∈ w.aH ∧ ∀ x ∈ w :: ws, x.hasH o k = true) ∨ b.hasH o k = true := by
        intro o k
        simp only [joinAll, MSt.hasH]
        rw [pmap_foldInsert, List.mem_filter, List.all_eq_true]
      have aS : ∀ d, d ∈ (joinAll b (w :: ws)).aS ↔ (d ∈ w.aS ∧ ∀ x ∈ w :: ws, x.has d = true) ∨ d ∈ b.aS := by
        intro d
        simp only [joinAll]
        rw [List.mem_append, List.mem_filter, List.all_eq_true]
      have aO : ∀ d, d ∈ (joinAll b (w :: ws)).aO ↔
          (d ∈ w.aO ∧ ∀ x ∈ w :: ws, x.ones.contains d = true) ∨ d ∈ b.aO := by
        intro d
        simp only [joinAll]
        rw [List.mem_append, List.mem_filter, List.all_eq_true]
      have aH : ∀ o k, (o, k) ∈ (joinAll b (w :: ws)).aH ↔
          ((o, k) ∈ w.aH ∧ ∀ x ∈ w :: ws, x.hasH o k = true) ∨ (o, k) ∈ b.aH := by
        intro o k
        simp only [joinAll]
        rw [List.mem_append, List.mem_filter, List.all_eq_true]
      have eS : ∀ d, (joinAll b (w :: ws)).has d = true ↔ ∀ x ∈ w :: ws, x.has d = true := fun d => by
        rw [hS]
        constructor
        · rintro (h | h)
          · exact h.2
          · exact fun x hx => ((hj.gain x hx).S d).mpr (Or.inl h)
        · intro h
          rcases (gw.S d).mp (mem h) with h' | h'
          · exact Or.inr h'
          · exact Or.inl ⟨h', h⟩
      have eO : ∀ d, (joinAll b (w :: ws)).ones.contains d = true ↔ ∀ x ∈ w :: ws, x.ones.contains d =
        true := fun d => by
        rw [hO]
        constructor
        · rintro (h | h)
          · exact h.2
          · exact fun x hx => ((hj.gain x hx).O d).mpr (Or.inl h)
        · intro h
          rcases (gw.O d).mp (mem h) with h' | h'
          · exact Or.inr h'
          · exact Or.inl ⟨h', h⟩
      have eH : ∀ o k, (joinAll b (w :: ws)).hasH o k = true ↔ ∀ x ∈ w :: ws, x.hasH o k = true := fun o k => by
        rw [hH]
        constructor
        · rintro (h | h)
          · exact h.2
          · exact fun x hx => ((hj.gain x hx).H o k).mpr (Or.inl h)
        · intro h
          rcases (gw.H o k).mp (mem h) with h' | h'
          · exact Or.inr h'
          · exact Or.inl ⟨h', h⟩
      refine ⟨fun d => ?_, fun d => ?_, fun o k => ?_, ?_, ?_, ?_, ?_, ?_, fun d => ?_, fun d => ?_, fun o k =>
        ?_, fun o k => ?_⟩
      · rw [Bool.eq_iff_iff, h2, eS]; exact hj.S d
      · rw [Bool.eq_iff_iff, h3, eO]; exact hj.O d
      · have := h.H o k
        simp only at this
        rw [Bool.eq_iff_iff, h7, eH, this]; exact hj.G o k
      · rw [h4]; exact h.cur
      · rw [h5]; exact h.hq
      · rw [h5]; exact h.bq
      · rw [h5]; exact h.cq
      · have a := h.res; have b := hj.res
        simp only at a b
        rw [h6]
        simp only [bor_eq, a, b, joinAll, Bool.or_comm]
      · rw [hS, aS, h.gS]; tauto
      · rw [hO, aO, h.gO]; tauto
      · rw [hH, aH, h.gH]; tauto
      · rw [eH, h8, ← hj.G o k, h.G o k]; tauto

theorem Rel.fresh {b : MSt} (h : Rel B f b) : Rel b { f with G := .nil } b.fresh :=
  ⟨h.S, h.O, h.H, h.cur, h.hq, h.bq, h.cq, h.res, fun _ => by simp [MSt.fresh, MSt.has],
    fun _ => by simp [MSt.fresh], fun _ _ => by simp [MSt.fresh, MSt.hasH], fun _ _ => by
      simp [MSt.fresh, MSt.hasH, GL.mem]⟩

/-! ## Calls -/

variable {cs cs' : List Stmt} {f' : St} {n' pos : ℕ}

theorem names_cons (hE : EnvOk E cx) (h : Rel B f s) (v : V) (vs : List V) :
    (nm E f.S v && nms E f.S vs) = cellsIn cx s (v :: vs) := by
  rw [nm_eq hE h, nms_eq hE h]; exact (namesIn_cons v vs).symm

/-- The reservation `resOf` accepts is the call's. -/
theorem resOf_ok {c : CallSite} {h : LHint} (hh : resOf c h = true) : (h == callRes c) = true := by
  unfold resOf at hh
  unfold callRes
  split at hh
  · split at hh
    · next m hm =>
        rw [hm]
        simp only [band_eq, beq_eq', len_eq, Bool.and_eq_true] at hh
        obtain ⟨h1, h2, h3, h4⟩ := hh
        have h1 := beq_iff_eq.mp h1; have h2 := beq_iff_eq.mp h2; have h4 := beq_iff_eq.mp h4
        subst h1 h2 h4
        show (_ == _ && (_ == _ && (_ == m && _ == _))) = true
        rw [h3]
        simp
    · cases hh
  · split at hh
    · next hm =>
        rw [hm]
        simp only [band_eq, beq_eq', Bool.and_eq_true] at hh
        have h1 := beq_iff_eq.mp hh.1; have h2 := beq_iff_eq.mp hh.2
        subst h1 h2
        show (_ == _ && _ == _) = true
        simp
    · cases hh
  · cases hh

theorem stHints_ok {res : LHint → Bool} {r : LHint} (hr : ∀ {h}, res h = true → (h == r) = true) {hs : List LHint}
    (h : stHints res hs = true) : storeHints hs r = some hs.dropLast := by
  have key : ∀ {hs : List LHint}, stHints res hs = true →
      ∃ r, hs.getLast? = some r ∧ res r = true ∧ (hs.dropLast.all fun h => (bufHint? h).isSome) = true := by
    intro hs
    induction hs with
    | nil => intro h; cases h
    | cons h hs ih =>
        intro hh
        cases hs with
        | nil => exact ⟨h, rfl, hh, rfl⟩
        | cons h' hs =>
            change band _ (stHints res (h' :: hs)) = true at hh
            rw [band_eq, Bool.and_eq_true] at hh
            obtain ⟨r, h1, h2, h3⟩ := ih hh.2
            refine ⟨r, by rw [List.getLast?_cons_cons]; exact h1, h2, ?_⟩
            rw [List.dropLast_cons_cons, List.all_cons, h3, Bool.and_true]
            have := hh.1
            split at this <;> first | rfl | cases this
  obtain ⟨r', h1, h2, h3⟩ := key h
  unfold storeHints
  rw [h1]
  simp only [hr h2, h3, Bool.and_self, ↓reduceIte]

theorem calleeB_ok (hE : EnvOk E cx) (h : Rel B f s) {c : CallSite} {st : Stmt} (hc : calleeB E c f.S st = true) :
    (match (generalizing := false) st with
      | .call f args rets => f == c.callee && cellsIn cx s args &&
          args.length == c.args.length && rets.length == c.rets.length &&
          (rets.zip c.rets).all fun q => isCell cx q.1 q.2
      | .callIf cv f args => f == c.callee && cellsIn cx s (cv :: args) &&
          args.length == c.args.length && c.rets.isEmpty && c.loop.isSome
      | _ => false) = true := by
  cases st with
  | call g args rets =>
      simp only [calleeB, band_eq, beq_eq', len_eq, nms_eq hE h, cZip_eq hE, Bool.and_eq_true] at hc
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨⟨hc.1, hc.2.1⟩, hc.2.2.1⟩, hc.2.2.2.1⟩, hc.2.2.2.2⟩
  | callIf cv g args =>
      simp only [calleeB, band_eq, beq_eq', len_eq, isNil_eq, Bool.and_eq_true] at hc
      simp only [Bool.and_eq_true]
      refine ⟨⟨⟨⟨hc.1, ?_⟩, hc.2.2.2.1⟩, hc.2.2.2.2.1⟩, ?_⟩
      · rw [← names_cons hE h, hc.2.1, hc.2.2.1]; rfl
      · have := hc.2.2.2.2.2
        cases hl : c.loop <;> simp_all
  | _ => cases hc

theorem fire0_ok (hE : EnvOk E cx) (hz : z ≠ .no) (h : Rel B f s) {k : St → R}
    (hk : (pr E f fun st => chk (isNil st.q.hq) (k st)) = z) : ∃ s' f', fireH cx s [] = some s' ∧ Rel B f' s' ∧
    k f' = z := by
  obtain ⟨s1, f1, h4, h5, h6⟩ := pr_ok hE hz h hk
  obtain ⟨h7, h6⟩ := chk_ok hz h6
  rw [isNil_eq, h5.hq] at h7
  exact ⟨s1, f1, by simp [fireH, fire_nil, h4, need_of h7], h5, h6⟩

theorem allS (h : Rel B f s) (l : List ℕ) : allL (bit f.S) l = l.all s.has := by
  rw [allL_eq]; congr 1; funext c; exact h.S c

theorem storeArgs_ok {s : MSt} {nfp : ℕ} {args : List ℕ} (h : args.all s.has = true) : storeArgs s nfp args =
    some (s.addHRun nfp argBase args.length) := need_of h

/-- **A callee's frame stored**: what `storesK` accepts, `storesSt` accepts, for a reservation `res` that `resB` tests
(`hres`) and that, what it reads written (`need`), writes `nfp` (`hneed`). The walk's state `f0` after it is `s0`'s,
to which `storesSt` adds the stores' slots, those of `Ext.stores`. -/
theorem storesK_ok (hE : EnvOk E cx) (hz : z ≠ .no) (h : Rel B f s) {p nfp back : ℕ} {args : List ℕ}
    {resB : LHint → Bool} {res : LHint} {need : St → Bool} {k : St → R}
    (hres : ∀ {h}, resB h = true → (h == res) = true)
    (hneed : ∀ {f1 : St} {s1 : MSt}, Rel B f1 s1 → need f1 = true →
      lhintIn cx [] s1 res = some (({ s1 with res := true } : MSt).add nfp))
    (hw : storesK E p resB need nfp back args f k = z) :
    ∃ s0 f0, storesSt cx s (hk E p) res nfp back args =
        some ((((s0.addHRun nfp argBase args.length).addH nfp selfFp).addH nfp 1).addH nfp 0) ∧
      Rel B f0 s0 ∧ k f0 = z := by
  obtain ⟨b1, hw⟩ := chk_ok hz hw
  obtain ⟨b2, hw⟩ := chk_ok hz hw
  have e : hk E p = hintsOf E.HT p := by unfold hk; rw [ife_eq, ite_eq_left b1]
  have key : ∀ (k : St → R), (match hintsOf E.HT p with
        | [_] => pr E f fun st => chk (isNil st.q.hq) (k st)
        | hs => fireHs E hs.dropLast f k) = z →
      ∃ s1 f1, fireH cx s (hintsOf E.HT p).dropLast = some s1 ∧ Rel B f1 s1 ∧ k f1 = z := by
    intro k hw
    split at hw
    · next h0 => rw [h0]; exact fire0_ok hE hz h hw
    · exact fireHs_ok hE hz h hw
  obtain ⟨s1, f1, h1, r1, hw⟩ := key _ hw
  obtain ⟨b3, hw⟩ := chk_ok hz hw
  rw [putRes_eq, setC_eq] at hw
  have r2 := (r1.setRes true).ins nfp
  obtain ⟨b4, hw⟩ := chk_ok hz hw
  simp only [band_eq, allS r2, r2.S, Bool.and_eq_true] at b4
  refine ⟨_, _, ?_, r2, hw⟩
  have hn : (({ s1 with res := true } : MSt).add nfp).has nfp = true := MSt.has_add.mpr (Or.inl rfl)
  simp only [storesSt, e, stHints_ok hres b2, h1, hneed r1 b3, Option.bind_some, storeArgs_ok b4.1]
  exact need_of (by simp only [MSt.has, MSt.addHRun_S] at hn b4 ⊢; rw [hn, b4.2.1, b4.2.2]; rfl)

end
end LeanVM.Compiler.ModedWalk
