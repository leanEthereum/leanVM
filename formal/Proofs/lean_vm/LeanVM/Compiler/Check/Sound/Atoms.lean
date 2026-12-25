/-
  LeanVM.Compiler.Check.Sound.Atoms

  The check is sound: facts and atoms.
-/

module

public import LeanVM.Compiler.Sound.Nodes
public import LeanVM.Core.KeccakFacts
public import LeanVM.Compiler.Check.Sound.Parts
import all LeanVM.Compiler.Check.Sound.Parts

/-!
# The check is sound: facts and atoms
-/

namespace LeanVM.Compiler.CheckS

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Compiler

@[expose] public section

theorem cond_elim {b x y : Bool} (h : (bif b then x else y) = true) :
    (b = true ∧ x = true) ∨ (b = false ∧ y = true) := by cases b <;> simp_all

section

variable {κ : ℕ} (Γ : Site κ) (fp : K)

/-- What a fact says of its cell. -/
def Fact.Sem (o : Cell) : Fact → Prop
  | .const a b c => wd Γ.L fp o = Core.word a b c
  | .xor a b => wd Γ.L fp o = wd Γ.L fp a + wd Γ.L fp b
  | .mul a b => wd Γ.L fp o = wd Γ.L fp a * wd Γ.L fp b
  | .self => wd Γ.L fp o = ofK fp
  | .atSelf => IsInK (wd Γ.L fp o) ∧
      Γ.L.read ((wd Γ.L fp o).limb 0 * addressOfIndex 0) = some (ofK fp)
  | .frame => wd Γ.L fp o = ofK (addressOfIndex Γ.frame)

/-- A `DEREF` of a cell, in words. -/
def LoadSem (p off o : ℕ) : Prop :=
  IsInK (wd Γ.L fp p) ∧ Γ.L.read ((wd Γ.L fp p).limb 0 * addressOfIndex off) = some (wd Γ.L fp o)

/-- The facts hold. -/
structure Ok (f : Facts) : Prop where
  defs : ∀ o x, f.defs.get o = some x → x.Sem Γ fp o
  loads : ∀ p t off o, f.loads.get p = some t → t.get off = some o → LoadSem Γ fp p off o

/-- What an instruction passed says, in words. -/
def OpRel : LOp → Prop
  | .set o (.const a b c) => wd Γ.L fp o = Core.word a b c
  | .set o .frameSize => wd Γ.L fp o = ofK (addressOfIndex Γ.frame)
  | .xor a b c => wd Γ.L fp c = wd Γ.L fp a + wd Γ.L fp b
  | .mul a b c => wd Γ.L fp c = wd Γ.L fp a * wd Γ.L fp b
  | .deref p off o .cell => LoadSem Γ fp p off o
  | .deref p off _ .fp => IsInK (wd Γ.L fp p) ∧
      Γ.L.read ((wd Γ.L fp p).limb 0 * addressOfIndex off) = some (ofK fp)
  | .jump z a b => wd Γ.L fp z = 0 → IsInK (wd Γ.L fp a) ∧ IsInK (wd Γ.L fp b)
  | .keccak m0 m1 m2 m3 t b8 cap out x0 x1 fl =>
      ∃ pc, Holds Γ.L pc fp (.keccak m0 m1 m2 m3 t b8 cap out x0 x1 fl)
  | _ => True

end

variable {κ : ℕ} {Γ : Site κ} {fp : K}

theorem opRel_of_holds (hpow : Γ.l.PowOk) (hfr : Γ.frame < 2 ^ 128) {pc : ℕ} {o : LOp}
    (hj : plain o = true) (h : Holds Γ.L pc fp (Γ.R o)) : OpRel Γ fp o := by
  cases o with
  | set o v => cases v with
    | const a b c => exact holds_set_const h
    | frameSize => exact holds_set_frame hpow hfr h
    | _ => trivial
  | xor a b c => exact holds_xor h
  | mul a b c => exact holds_mul h
  | deref p off o m => cases m with
    | cell => exact holds_deref h
    | fp => exact holds_deref_fp h
    | pc => trivial
  | jump => cases hj
  | keccak => exact ⟨pc, h⟩
  | _ => trivial

/-! ## Learning -/

theorem learnDef_ok {f : Facts} {o : Cell} {x : Fact} {k : Facts → Bool}
    (h : learnDef f o x k = true) :
    ∃ f', k f' = true ∧ (Ok Γ fp f → x.Sem Γ fp o → Ok Γ fp f') := by
  unfold learnDef at h
  split at h
  · exact ⟨f, h, fun h _ => h⟩
  · rw [Trie.seq_eq] at h
    refine ⟨_, h, fun hf hx => ⟨fun o' x' h' => ?_, hf.loads⟩⟩
    rw [Trie.get_set] at h'
    split at h'
    · next he => cases h'; exact he ▸ hx
    · exact hf.defs o' x' h'

theorem learnLoad_ok {f : Facts} {p off o : ℕ} {k : Facts → Bool}
    (h : learnLoad f p off o k = true) :
    ∃ f', k f' = true ∧ (Ok Γ fp f → LoadSem Γ fp p off o → Ok Γ fp f') := by
  have key : ∀ t : Trie Cell, (∀ off' o', t.get off' = some o' → Ok Γ fp f → LoadSem Γ fp p off' o') →
      ((t.set off o).seq fun t => (f.loads.set p t).seq fun l => k ⟨f.defs, l⟩) = true →
      ∃ f', k f' = true ∧ (Ok Γ fp f → LoadSem Γ fp p off o → Ok Γ fp f') := by
    intro t ht h
    rw [Trie.seq_eq, Trie.seq_eq] at h
    refine ⟨_, h, fun hf hx => ⟨hf.defs, fun p' t' off' o' h1 h2 => ?_⟩⟩
    rw [Trie.get_set] at h1
    split at h1
    · next he =>
      cases h1; subst he
      rw [Trie.get_set] at h2
      split at h2
      · next he => cases h2; exact he ▸ hx
      · exact ht _ _ h2 hf
    · exact hf.loads p' t' off' o' h1 h2
  unfold learnLoad at h
  split at h
  · exact key .nil (fun _ _ h => by simp at h) h
  · next t ht =>
    split at h
    · exact ⟨f, h, fun h _ => h⟩
    · exact key t (fun _ _ h hf => hf.loads _ _ _ _ ht h) h

theorem isAtSelf_ok {f : Facts} {p : Cell} (h : isAtSelf f p = true) (hf : Ok Γ fp f) :
    Fact.Sem Γ fp p .atSelf := by
  unfold isAtSelf at h
  split at h
  · next hx => exact hf.defs _ _ hx
  · cases h

theorem learn_ok {f : Facts} {o : LOp} {k : Facts → Bool} (h : learn f o k = true) :
    ∃ f', k f' = true ∧ (Ok Γ fp f → OpRel Γ fp o → Ok Γ fp f') := by
  have triv : k f = true → ∃ f', k f' = true ∧ (Ok Γ fp f → OpRel Γ fp o → Ok Γ fp f') :=
    fun h => ⟨f, h, fun h _ => h⟩
  cases o with
  | set o v => cases v with
    | const a b c => exact learnDef_ok h
    | frameSize => exact learnDef_ok h
    | _ => exact triv h
  | xor a b c => exact learnDef_ok h
  | mul a b c => exact learnDef_ok h
  | deref p off o m => cases m with
    | cell =>
      rcases cond_elim (show (bif _ then _ else _) = true from h) with ⟨hc, h⟩ | ⟨-, h⟩
      · rw [Bool.and_eq_true, Nat.beq_eq] at hc
        obtain ⟨f', hk, hf'⟩ := learnDef_ok (Γ := Γ) (fp := fp) h
        refine ⟨f', hk, fun hf hr => hf' hf ?_⟩
        have h1 := (isAtSelf_ok hc.2 hf).2
        have h2 := (show LoadSem Γ fp p off o from hr).2
        rw [hc.1, h1] at h2
        exact (Option.some.inj h2).symm
      · exact learnLoad_ok h
    | fp =>
      rcases cond_elim (show (bif _ then _ else _) = true from h) with ⟨hc, h⟩ | ⟨-, h⟩
      · rw [Nat.beq_eq] at hc
        subst hc
        exact learnDef_ok h
      · exact triv h
    | pc => exact triv h
  | _ => exact triv h

/-! ## Reading -/

theorem isConst_ok {f : Facts} {x : Cell} {c : ℕ} (h : isConst f x c = true) (hf : Ok Γ fp f) :
    wd Γ.L fp x = Core.word c 0 0 := by
  unfold isConst at h
  split at h
  · next hx =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hf.defs _ _ hx
  · cases h

theorem isOne_ok {f : Facts} {x : Cell} (h : isOne f x = true) (hf : Ok Γ fp f) :
    wd Γ.L fp x = 1 := (isConst_ok h hf).trans word_one

theorem isSelf_ok {f : Facts} {main : Bool} {x : Cell} (hm : main = true → fp = 1)
    (h : isSelf f main x = true) (hf : Ok Γ fp f) : wd Γ.L fp x = ofK fp := by
  unfold isSelf at h
  split at h
  · next hx => exact hf.defs _ _ hx
  · next hx =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨hma, rfl, rfl, rfl⟩ := h
    have h1 : wd Γ.L fp x = Core.word 1 0 0 := hf.defs _ _ hx
    have h2 : ofK fp = 1 := by rw [hm hma, ofK_one]
    rw [h1, h2, word_one]
  · cases h

theorem mat_ok {f : Facts} {stop : Cell → Bool} {e : ℕ} {w : E} (hf : Ok Γ fp f)
    (hs : ∀ x, stop x = true → wd Γ.L fp x = w) : ∀ (n : ℕ) (x acc : ℕ),
      mat f stop e n x acc = true →
      wd Γ.L fp x * ofK (K.ofBits acc) = w * ofK (addressOfIndex e)
  | 0, _, _, h => by simp [mat] at h
  | n + 1, x, acc, h => by
    rw [mat] at h
    rcases cond_elim h with ⟨hc, h⟩ | ⟨-, h⟩
    · simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
      rw [hs x hc, h.2, gpowBits_ok h.1]
    · split at h
      · next a c hx =>
        split at h
        · next c0 c1 c2 hy =>
          simp only [Bool.and_eq_true, Nat.beq_eq, natSeqK_eq] at h
          obtain ⟨rfl, rfl, h⟩ := h
          have ih := mat_ok hf hs n a _ h
          have h1 : wd Γ.L fp x = wd Γ.L fp a * wd Γ.L fp c := hf.defs _ _ hx
          have h2 : wd Γ.L fp c = Core.word c0 0 0 := hf.defs _ _ hy
          rw [← ih, h1, h2, word_low, ofBits_mulN, ofK_mul]
          ring
        · cases h
      · cases h

/-! ## Places -/

section

variable {F : Places} {G : VMap Loc} (hP : ∀ v l, F v = some l → G[v]? = some l)

include hP

theorem offs_ok {f : Facts} {v : V} {x : Cell} {e : ℕ} (h : offs F f v x = some e)
    (hf : Ok Γ fp f) : valP Γ.L fp G v = wd Γ.L fp x * ofK (addressOfIndex e) := by
  unfold offs at h
  split at h
  · next n hv =>
    cases hb : Nat.beq n x <;> rw [hb] at h
    · cases h
    · cases h
      rw [Nat.beq_eq] at hb
      subst hb
      rw [valP_of_cell (hP _ _ hv)]
      exact mul_gpow_zero _
  · next n e' hv =>
    have hv' : valP Γ.L fp G v = wd Γ.L fp n * ofK (addressOfIndex e') := by
      rw [valP, hP _ _ hv]; rfl
    cases hb : Nat.beq n x <;> rw [hb] at h
    · simp only [Bool.cond_false] at h
      cases hm : mat f (Nat.beq n) e' matFuel x 1 <;> rw [hm] at h
      · cases h
      · cases h
        have := mat_ok (w := wd Γ.L fp n) hf (fun y hy => by rw [Nat.beq_eq] at hy; rw [hy]) _ _ _ hm
        rw [ofBits_one, mul_one] at this
        rw [hv', ← this]
        exact mul_gpow_zero _
    · cases h
      rw [Nat.beq_eq] at hb
      subst hb
      exact hv'
  · cases h

theorem cellIs_ok {f : Facts} {v : V} {x : Cell} (h : cellIs F f v x = true) (hf : Ok Γ fp f) :
    wd Γ.L fp x = valP Γ.L fp G v := by
  unfold cellIs at h
  split at h
  · next e he =>
    rw [Nat.beq_eq] at h
    subst h
    rw [offs_ok hP he hf, addressOfIndex, pow_zero, ofK_one, mul_one]
  · cases h

theorem cellsAre_ok {f : Facts} (hf : Ok Γ fp f) : ∀ {vs : List V} {cs : List Cell},
    cellsAre F f vs cs = true →
      List.Forall₂ (fun v n => wd Γ.L fp n = valP Γ.L fp G v) vs cs
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [cellsAre] at h
  | _ :: _, [], h => by simp [cellsAre] at h
  | v :: vs, c :: cs, h => by
    rw [cellsAre, Bool.and_eq_true] at h
    exact .cons (cellIs_ok hP h.1 hf) (cellsAre_ok hf h.2)

theorem isAt_ok {v : V} {x : Cell} (h : isAt F v x = true) : G[v]? = some (.cell x) := by
  unfold isAt at h
  split at h
  · next n hv => rw [Nat.beq_eq] at h; exact h ▸ hP _ _ hv
  · cases h

theorem areAt_ok : ∀ {vs : List V} {cs : List Cell}, areAt F vs cs = true →
    List.Forall₂ (fun v n => G[v]? = some (.cell n)) vs cs
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [areAt] at h
  | _ :: _, [], h => by simp [areAt] at h
  | v :: vs, c :: cs, h => by
    rw [areAt, Bool.and_eq_true] at h
    exact .cons (isAt_ok hP h.1) (areAt_ok h.2)

theorem runAt_ok : ∀ {vs : List V} {base : ℕ}, runAt F vs base = true →
    ∀ k (hk : k < vs.length), G[vs[k]]? = some (.cell (base + k))
  | [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | v :: vs, base, h, k, hk => by
    rw [runAt, natSeqK_eq, Bool.and_eq_true] at h
    cases k with
    | zero => exact isAt_ok hP h.1
    | succ k =>
      have := runAt_ok h.2 k (Nat.lt_of_succ_lt_succ hk)
      rw [List.getElem_cons_succ, this, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 k]

theorem runAt_map {vs : List V} {base : ℕ} (h : runAt F vs base = true) :
    vs.map (valP Γ.L fp G) = frameWords Γ.L fp base vs.length := by
  apply List.ext_getElem (by simp [frameWords])
  intro k h1 _
  simp only [List.getElem_map, frameWords, List.getElem_range]
  exact valP_of_cell (runAt_ok hP h k (by simpa using h1))

/-! ## Relations -/

/-- What a relation says. -/
def Mi.Holds (rd : Reader) (σ : Val) : Mi → Prop
  | .set d k => σ d = Core.word k.1 k.2.1 k.2.2
  | .add d a b => σ d = σ a + σ b
  | .mul d a b => σ d = σ a * σ b
  | .load d p off => LoadHolds rd (σ p) off (σ d)
  | .eq a b => σ a = σ b
  | .inK a b => IsInK (σ a) ∧ IsInK (σ b)
  | .frame p run => (Atom.frameAddr p run).Holds rd σ
  | .kec ins outs fl => (Atom.keccak ins outs fl).Holds rd σ

omit hP in
theorem atomMi_ok {rd : Reader} {σ : Val} (a : Atom) (h : ∀ m ∈ atomMi a, m.Holds rd σ) :
    a.Holds rd σ := by
  cases a <;> simp only [atomMi, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Mi.Holds] at h
  case const d c => exact h.trans (word_limbsOf c)
  case copy => exact h.symm
  case assertEq a b => show σ a + σ b = 0; rw [h]; exact CharTwo.add_self_eq_zero _
  case assertNe => exact ⟨h.1, h.2.trans word_one⟩
  case hint => trivial
  all_goals exact h

omit hP in
theorem sumIs_ok {a b : Option ℕ} {e : ℕ} (h : sumIs a b e = true) :
    ∃ x y, a = some x ∧ b = some y ∧ x + y = e := by
  unfold sumIs at h
  split at h
  · split at h
    · exact ⟨_, _, rfl, rfl, Nat.eq_of_beq_eq_true h⟩
    · cases h
  · cases h

theorem miOp_ok {f : Facts} {m : Mi} {o : LOp} (h : miOp F f m o = true) (hf : Ok Γ fp f)
    (ho : OpRel Γ fp o) : m.Holds Γ.L.read (valP Γ.L fp G) := by
  cases m with
  | set d k =>
    simp only [miOp] at h
    split at h
    · simp only [Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨h1, rfl, rfl, rfl⟩ := h
      exact (cellIs_ok hP h1 hf).symm.trans ho
    · cases h
  | add d a b =>
    simp only [miOp] at h
    split at h
    · next x y z =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      have ho' : wd Γ.L fp z = wd Γ.L fp x + wd Γ.L fp y := ho
      show valP Γ.L fp G d = valP Γ.L fp G a + valP Γ.L fp G b
      rw [← cellIs_ok hP h.1 hf, ho']
      rcases h.2 with h | h <;> rw [← cellIs_ok hP h.1 hf, ← cellIs_ok hP h.2 hf]
      rw [add_comm]
    · cases h
  | mul d a b =>
    simp only [miOp] at h
    split at h
    · next x y z =>
      split at h
      · next e he =>
        have ho' : wd Γ.L fp z = wd Γ.L fp x * wd Γ.L fp y := ho
        show valP Γ.L fp G d = valP Γ.L fp G a * valP Γ.L fp G b
        rw [offs_ok hP he hf, ho']
        rw [Bool.or_eq_true] at h
        rcases h with h | h <;> obtain ⟨i, j, h1, h2, rfl⟩ := sumIs_ok h <;>
          rw [offs_ok hP h1 hf, offs_ok hP h2 hf, ← ofK_gpow_add] <;> ring
      · cases h
    · cases h
  | load d p off =>
    simp only [miOp] at h
    split at h
    · next x off' y =>
      rw [Bool.and_eq_true] at h
      obtain ⟨i, j, h1, h2, rfl⟩ := sumIs_ok h.2
      cases h2
      obtain ⟨hK, hr⟩ : LoadSem Γ fp x (i + off) y := ho
      show LoadHolds Γ.L.read (valP Γ.L fp G p) off (valP Γ.L fp G d)
      rw [offs_ok hP h1 hf, ← cellIs_ok hP h.1 hf]
      refine ⟨isInK_mul hK (isInK_ofK _), ?_⟩
      rw [limb_mul_ofK hK, ← hr, mul_assoc, addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add]
    · cases h
  | eq a b =>
    simp only [miOp] at h
    split at h
    · next x y z =>
      simp only [Bool.and_eq_true] at h
      have ho' : wd Γ.L fp z = wd Γ.L fp x * wd Γ.L fp y := ho
      show valP Γ.L fp G a = valP Γ.L fp G b
      rw [← cellIs_ok hP h.2.1 hf, ← cellIs_ok hP h.2.2 hf, ho', isOne_ok h.1 hf, mul_one]
    · cases h
  | inK a b =>
    simp only [miOp] at h
    split at h
    · next z x y =>
      simp only [Bool.and_eq_true] at h
      have ho' : wd Γ.L fp z = 0 → IsInK (wd Γ.L fp x) ∧ IsInK (wd Γ.L fp y) := ho
      show IsInK (valP Γ.L fp G a) ∧ IsInK (valP Γ.L fp G b)
      rw [← cellIs_ok hP h.2.1 hf, ← cellIs_ok hP h.2.2 hf]
      exact ho' ((isConst_ok h.1 hf).trans word_zero)
    · cases h
  | frame => simp [miOp] at h
  | kec ins outs fl =>
    simp only [miOp] at h
    split at h
    · next m0 m1 m2 m3 t b8 cap out x0 x1 fl' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
      obtain ⟨rfl, hins, hlen, houts⟩ := h
      obtain ⟨pc, hk⟩ := ho
      obtain ⟨ws, os, hwl, hol, hrd, hwr, hrel⟩ := keccakHolds_of_holds Γ.L hk
      rw [← keccakIns_eq] at hins
      have hi := cellsAre_ok hP hf hins
      have hil := (forall₂_getElem hi).1
      have hl17 : (keccakIns m0 m1 m2 m3 t b8 cap x0 x1).length = 17 := by simp [keccakIns]
      have hws : ws = ins.map (valP Γ.L fp G) := by
        refine list_eq_of_getD (by simp [hwl, hil, hl17]) fun c hc => ?_
        rw [hwl] at hc
        rw [← forall₂_cells hi, getD_map_wd _ (by rw [hl17]; exact hc), keccakIns_getD _ _ _ _ _ _ _ _ _ hc]
        exact (wd_of_read (hrd c hc)).symm
      have hos : os = outs.map (valP Γ.L fp G) := by
        refine list_eq_of_getD (by simp [hol, hlen]) fun k hk' => ?_
        rw [hol] at hk'
        have hko : k < outs.length := by rw [hlen]; exact hk'
        rw [List.getD_eq_getElem?_getD (l := outs.map _), List.getElem?_map,
          List.getElem?_eq_getElem hko, Option.map_some, Option.getD_some,
          valP_of_cell (runAt_ok hP houts k hko)]
        exact (wd_of_read (hwr k hk')).symm
      refine ⟨by rw [hil, hl17], hlen, ?_⟩
      rw [← hws, ← hos]
      exact hrel
    · cases h

omit hP in
theorem toOp_ok {o : Cell} {x : Fact} {op : LOp} (h : x.toOp o = some op) (hx : x.Sem Γ fp o) :
    OpRel Γ fp op := by
  cases x <;> cases h <;> exact hx

omit hP in
theorem defOp_ok {f : Facts} {d : V} {op : LOp} (h : defOp F f d = some op) (hf : Ok Γ fp f) :
    OpRel Γ fp op := by
  unfold defOp at h
  split at h
  · obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact toOp_ok h2 (hf.defs _ _ h1)
  · obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact toOp_ok h2 (hf.defs _ _ h1)
  · cases h

omit hP in
theorem cand_ok {f : Facts} {m : Mi} {op : LOp} (h : cand F f m = some op) (hf : Ok Γ fp f) :
    OpRel Γ fp op := by
  cases m with
  | set => exact defOp_ok h hf
  | add => exact defOp_ok h hf
  | mul => exact defOp_ok h hf
  | load d p off =>
    simp only [cand] at h
    split at h
    · obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨o, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
      cases h4
      exact hf.loads _ _ _ _ h1 h3
    · obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨o, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
      cases h4
      exact hf.loads _ _ _ _ h1 h3
    · cases h
  | _ => cases h

theorem sameLoc_ok {a b : V} (h : sameLoc F a b = true) :
    valP Γ.L fp G a = valP Γ.L fp G b := by
  unfold sameLoc at h
  split at h
  · next ha => rw [valP_of_cell (hP _ _ ha), valP_of_cell (isAt_ok hP h)]
  · next ha =>
    split at h
    · next hb =>
      rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
      rw [valP, valP, hP _ _ ha, hP _ _ hb, h.1, h.2]
    · cases h
  · cases h

theorem miPool_ok {main : Bool} (hm : main = true → fp = 1) {f : Facts} {m : Mi}
    (h : miPool F main f m = true) (hf : Ok Γ fp f) : m.Holds Γ.L.read (valP Γ.L fp G) := by
  have gen : (match cand F f m with
      | some o => miOp F f m o
      | none => false) = true → m.Holds Γ.L.read (valP Γ.L fp G) := by
    intro h
    split at h
    · next hc => exact miOp_ok hP h hf (cand_ok hc hf)
    · cases h
  cases m with
  | eq a b => exact sameLoc_ok hP h
  | frame p run =>
    simp only [miPool] at h
    split at h
    · cases h
    · next r rs =>
      split at h
      · next base hr =>
        rw [Bool.and_eq_true] at h
        have hp : valP Γ.L fp G p = ofK fp * ofK (addressOfIndex base) := by
          have h2 := h.2
          unfold isAddr at h2
          split at h2
          · next s e hs =>
            rw [Bool.and_eq_true, Nat.beq_eq] at h2
            rw [valP, hP _ _ hs, ← h2.2, ← isSelf_ok hm h2.1 hf]
            rfl
          · next x hx =>
            have := mat_ok (w := ofK fp) hf (fun y hy => isSelf_ok hm hy hf) _ _ _ h2
            rw [ofBits_one, mul_one] at this
            rw [valP_of_cell (hP _ _ hx), this]
          · cases h2
        have hp' : valP Γ.L fp G p = ofK (fp * addressOfIndex base) := by rw [hp, ofK_mul]
        refine ⟨by rw [hp']; exact isInK_ofK _, fun k hk w hr => ?_⟩
        rw [valP_of_cell (runAt_ok hP h.1 k hk)]
        rw [hp'] at hr
        have he : (ofK (fp * addressOfIndex base)).limb 0 * addressOfIndex k =
            fp * addressOfIndex (base + k) := by
          simp [addressOfIndex, pow_add, mul_assoc]
        rw [he] at hr
        exact (wd_of_read hr).symm
      · cases h
  | _ => exact gen h

end

end
end LeanVM.Compiler.CheckS
