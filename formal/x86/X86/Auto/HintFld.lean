module

public import X86.Auto.HintSem

/-!
# `Reader::hint`: what a leaf stored

`outRd`: a `u32` of the result read from a leaf's symbolic write. `fld_val`: the record's word `j` stored by one of
its `forms` is the word (a flag normalized or set when below 2). `lay_facts`, `hd_of_ok`, `hintR_pure`: the model's
side for the tags that read nothing more.
-/

namespace X86.Auto.Hint

open X86 X86.Sym X86.Cfg X86.Code.F.Hint_ff2c07b7 X86.Pilot.IsaFrom X86.Pilot.FvPModel X86.Pilot.FvPH
open X86.Pilot.RHint (lay)
open X86.Pilot.NodeAggCallees (rhVec)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

theorem outRd {t : Nat} {S : SState} {d' : MachineData} (hpre : Pre m) (hm : Match (E k m t) S d')
    (hr : S.regions[1]? = some 40) {off : Nat} (ho : off + 4 ≤ 40) :
    u32At d'.dmem (outP m) off = ((loadSym S.mem 1 off 4).eval (E k m t)).toNat := by
  have h := hm.read (wfE hpre t) (r := 1) (o := off) (n := 4) hr ho (by decide)
  rw [Env.base_eq (show (E k m t).regions[1]? = some (outP m, 40) from rfl)] at h
  have e : wordN d'.dmem (outP m + BitVec.ofNat 64 off) 4 = (loadSym S.mem 1 off 4).eval (E k m t) := by
    unfold wordN
    rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold u32At
  rw [e]

theorem tagVal {t c : Nat} {S : SState} {d' : MachineData} (hpre : Pre m) (hm : Match (E k m t) S d')
    (hr : S.regions[1]? = some 40) (hc : c < 2 ^ 32) (h : tagIs S c = true) : u32At d'.dmem (outP m) 0 = c := by
  rw [outRd hpre hm hr (by decide)]
  unfold tagIs at h
  rw [beq_iff_eq] at h
  rw [h]
  simp only [Sym.eval, BitVec.toNat_ofNat]
  omega

omit [XHostV] [AllocModel] in
theorem kind_dst {t j : Nat} (h : kind t j = .dst) : j ≤ 2 := by
  unfold kind at h
  split at h
  · rename_i h1
    omega
  · split at h <;> cases h

omit [XHostV] [AllocModel] in
theorem kind_flg {t j : Nat} (h : kind t j = .flg) : j = 8 := by
  unfold kind at h
  split at h
  · cases h
  · split at h
    · omega
    · cases h

/-- **A word the leaf stored**: the record's word `j`, whatever its form, with a flag below 2 where it is one. -/
theorem fld_val {t j off : Nat} {S : SState} {d' : MachineData} (hpre : Pre m) (hm : Match (E k m t) S d')
    (hr : S.regions[1]? = some 40) (hj1 : 1 ≤ j) (hj9 : j ≤ 9) (ho : off + 4 ≤ 40)
    (hd : kind t j ≠ .cpy → u32At m.dmem (wP m) (4 * (j + 1)) < 2) (h : fldOk S t j off = true) :
    u32At d'.dmem (outP m) off = u32At m.dmem (wP m) (4 * (j + 1)) := by
  rw [outRd hpre hm hr ho]
  unfold fldOk at h
  have hs := List.contains_iff_mem.mp h
  have hN := u32_lt hpre (o := 4 * (j + 1)) (by omega)
  have hP := u32_lt hpre (o := 4 * j) (by omega)
  have fin : ∀ {x : Nat}, x = u32At m.dmem (wP m) (4 * (j + 1)) →
      ∀ {e : BitVec 64}, e = BitVec.ofNat 64 x → e.toNat = u32At m.dmem (wP m) (4 * (j + 1)) := by
    intro x hx e he
    rw [he, BitVec.toNat_ofNat, hx]
    omega
  generalize hl : loadSym S.mem 1 off 4 = s at hs
  have lN := ldE (k := k) (t := t) hpre (o := 4 * (j + 1)) (by omega)
  have lP := ldE (k := k) (t := t) hpre (o := 4 * j) (by omega)
  cases hk : kind t j
  · rw [hk] at hs
    simp only [forms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at hs
    rcases hs with (rfl | rfl | rfl) | ⟨hj8, rfl⟩
    · exact fin rfl lN
    · exact fin rfl (pk_lane1 lP hP lN hN)
    · exact fin rfl (pl_lane1 lP hP lN hN)
    · exact fin rfl (pl_lane0 lN hN (ldE hpre (o := 4 * (j + 2)) (by omega))
        (u32_lt hpre (o := 4 * (j + 2)) (by omega)))
  · rw [hk] at hs
    have hj2 := kind_dst hk
    have hd' := hd (by rw [hk]; decide)
    simp only [forms, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · refine fin rfl ?_
      rw [tr_dE lN hN]
      simp only [hd', ↓reduceIte]
    · refine fin rfl ?_
      rw [pk_lane0 lN hN (ldE hpre (o := 4 * (j + 2)) (by omega)) (u32_lt hpre (o := 4 * (j + 2)) (by omega))]
      simp only [hd', ↓reduceIte]
  · rw [hk] at hs
    have hd' := hd (by rw [hk]; decide)
    simp only [forms, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    refine fin rfl ?_
    rw [fl_eval lN hN]
    by_cases e : u32At m.dmem (wP m) (4 * (j + 1)) = 1
    · simp [e]
    · have h0 : u32At m.dmem (wP m) (4 * (j + 1)) = 0 := by omega
      simp [h0]

omit [XHostV] [AllocModel] in
theorem rvOut_get {d : DataMem} {i : Nat} (hi : i < 10) :
    (rvOut d m).getD i 0 = u32At d (outP m) (4 * i) := by
  unfold rvOut
  simp [List.getD_eq_getElem?_getD, hi]

end

/-- Every kept word of a tag: inside the result, a multiple of 4, its source a word of the record. -/
theorem lay_facts : ∀ t < 16, ∀ p ∈ lay t true, 1 ≤ p.1 ∧ p.1 ≤ 9 ∧ p.2 % 4 = 0 ∧ p.2 + 4 ≤ 40 := by decide

theorem lay_false : ∀ t < 16, ∀ p ∈ lay t false, p ∈ lay t true := by decide

theorem lay_sub {t : Nat} (ht : t < 16) (f : Bool) {p : Nat × Nat} (h : p ∈ lay t f) : p ∈ lay t true := by
  cases f
  · exact lay_false t ht p h
  · exact h

theorem rhVec_none : ∀ t ∈ pureTags, rhVec t = none := by decide

/-- The checks that pass make the flags the record's. -/
theorem hd_of_ok {w : List Nat} {t j : Nat} (hok : hintOk w = true) (htag : w.getD 0 0 = t)
    (hk : kind t j ≠ .cpy) : w.getD j 0 < 2 := by
  unfold kind at hk
  unfold hintOk at hok
  rw [htag] at hok
  split at hk
  · rename_i h
    rcases h with ⟨rfl, rfl⟩ | ⟨h1, rfl⟩
    · simp_all
    · rcases h1 with rfl | rfl | rfl | rfl <;> simp_all
  · split at hk
    · rename_i h
      obtain ⟨rfl, rfl⟩ := h
      simp_all
    · exact absurd rfl hk

/-- A tag that reads nothing more: the hint is the record's first words. -/
theorem hintR_pure {w : List Nat} {t : Nat} (ht : t ∈ pureTags) (ht16 : t < 16) (hok : hintOk w = true)
    (htag : w.getD 0 0 = t) (g : List UInt8) :
    (hintR w).run g = some (⟨w.take (hintLen w), [], []⟩, g) := by
  unfold hintR
  simp only [hok, ↓reduceIte, htag]
  simp only [pureTags, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | omega | rfl

end

end X86.Auto.Hint
