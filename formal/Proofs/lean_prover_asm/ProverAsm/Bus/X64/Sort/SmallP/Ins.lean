module

public import ProverAsm.Bus.X64.Sort.SmallP.Into

/-!
# `small_sort_general<(usize, Placement)>`: the insertions' lists and the scratch's memory

The insertion's steps on lists (`ins_step`, from `Model.Sort.holeAt`), the presort's groups as its first steps
(`ins_grp`), and the elements a leaf stores (`put_elem`: by the leaf's writes, `cpB`) or keeps in the scratch
(`sp_keep`: a byte the leaf's ranges miss).
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## Lists -/

/-- **An insertion step**: `tmp = L[i]` into the hole at `h`, above `L[h - 1]` and below `L[h..i)`. -/
theorem ins_step {src L : List T} {i h : Nat} (hi : i < src.length) (hI : Ins src L i) (hh : h ≤ i)
    (hlo : 0 < h → (L.getD (h - 1) default).2.2 ≤ (L.getD i default).2.2)
    (hhi : ∀ r, h ≤ r → r < i → (L.getD i default).2.2 < (L.getD r default).2.2) :
    Ins src (holeAt L h i (L.getD i default)) (i + 1) := by
  obtain ⟨hl, hd, hp, hs⟩ := hI
  obtain ⟨d', p', l'⟩ := holeAt_next hl (by omega) hd hp hh
  exact ⟨l', d', p', holeAt_sorted (R := Le) (fun h1 h2 => Nat.le_trans h1 h2) hh (by omega) hs hlo
    (fun r h1 h2 => Nat.le_of_lt (hhi r h1 h2))⟩

/-- An insertion at its end: a sorted permutation. -/
theorem ins_done {src L : List T} (hI : Ins src L src.length) : L.Perm src ∧ L.Pairwise Le := by
  obtain ⟨hl, -, hp, hs⟩ := hI
  rw [List.take_of_length_le (by omega)] at hp hs
  rw [List.take_length] at hp
  exact ⟨hp, hs⟩

/-- One element is sorted. -/
theorem ins_one {src : List T} : Ins src src 1 := ⟨rfl, rfl, .refl _, pairwise_take_one _⟩

/-- Element `i` of the step's list is the source's. -/
theorem ins_get {src L : List T} {i : Nat} (hI : Ins src L i) (hi : i < src.length) :
    L.getD i default = src.getD i default := by
  rw [getD_of_drop (by rw [hI.1]; exact hi) hi hI.2.1, getD_eq hi]

/-- The left half's elements are the slice's. -/
theorem srcL_get {xs : List T} {i : Nat} (hi : i < (srcL xs).length) :
    (srcL xs).getD i default = xs.getD (0 + i) default := by
  simp only [List.length_take] at hi
  rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD]

/-- The right half's. -/
theorem srcR_get {xs : List T} {i : Nat} : (srcR xs).getD i default = xs.getD (hl xs + i) default := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

/-- `sort4_stable` on the elements. -/
theorem grp_eq (xs : List T) (o : Nat) :
    grp xs o = sort4M (ltB tripleKey.key) (xs.getD o default) (xs.getD (o + 1) default) (xs.getD (o + 2) default)
      (xs.getD (o + 3) default) :=
  (Sort8K.sort4M_map (ltB tripleKey.key) (xs.getD · default) o (o + 1) (o + 2) (o + 3)).symm

theorem grp_length (xs : List T) (o : Nat) : (grp xs o).length = 4 := by
  rw [grp_eq]; exact Sort8K.sort4M_length _ _ _ _ _

/-- The group sorted, as `s4`'s choices and the fifth comparison give it. -/
theorem grp_s4 (xs : List T) (o : Nat) : grp xs o =
    let s := s4 (ltI xs) o
    [xs.getD s.1 default, xs.getD (if ltI xs s.2.2.1 s.2.1 then s.2.2.1 else s.2.1) default,
      xs.getD (if ltI xs s.2.2.1 s.2.1 then s.2.1 else s.2.2.1) default, xs.getD s.2.2.2 default] := rfl

/-- **A group sorted is the insertion's first `4` steps** of a source whose first four are the group's. -/
theorem ins_grp {xs src : List T} {o : Nat} (h4 : 4 ≤ src.length)
    (hsrc : ∀ j < 4, src.getD j default = xs.getD (o + j) default) :
    Ins src (grp xs o ++ src.drop 4) 4 := by
  have hg := grp_length xs o
  have ht : (grp xs o ++ src.drop 4).take 4 = grp xs o := List.take_left' hg
  refine ⟨by simp only [List.length_append, hg, List.length_drop]; omega, List.drop_left' hg, ?_, ?_⟩
  · rw [ht, grp_eq]
    have e : src.take 4 = [xs.getD o default, xs.getD (o + 1) default, xs.getD (o + 2) default,
        xs.getD (o + 3) default] := by
      match src, h4 with
      | a :: b :: c :: d :: rest, _ =>
        have h0 := hsrc 0 (by decide)
        have h1 := hsrc 1 (by decide)
        have h2 := hsrc 2 (by decide)
        have h3 := hsrc 3 (by decide)
        simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at h0 h1 h2 h3
        simp only [List.take_succ_cons, List.take_zero, h0, h1, h2, h3]
    rw [e]
    unfold sort4M
    exact sort4Sel_perm _ _ _ _ _ _ _ _ _
  · rw [ht, grp_eq]
    exact Sort8K.sort4M_sorted (ltOf tripleKey.key) _ _ _ _

/-- `holeAt`'s first `i + 1` with the hole at `i - 1` holding `L[i - 1]`: the first `i`, then `L[i - 1]`. -/
theorem holeAt_first {L : List T} {i : Nat} (hi1 : 1 ≤ i) (hi : i < L.length) :
    (holeAt L (i - 1) i (L.getD (i - 1) default)).take (i + 1) = L.take i ++ [L.getD (i - 1) default] := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [(holeAt_take_drop (by omega) hi).1, show j + 1 - j = 1 by omega, List.drop_eq_getElem_cons (by omega),
    List.take_succ_cons, List.take_zero, getD_eq (by omega)]
  rw [List.take_succ_eq_append_getElem (show j < L.length by omega), List.append_assoc]
  rfl

/-- A hole's list with an element stored in it. -/
theorem holeAt_take_set {L : List T} {h i : Nat} {y y' : T} (hh : h ≤ i) (hi : i < L.length) :
    ((holeAt L h i y).take (i + 1)).set h y' = (holeAt L h i y').take (i + 1) := by
  rw [← List.take_set, holeAt_set hh hi]

/-- Element `r` of a hole's list below the hole. -/
theorem holeAt_take_get {L : List T} {h i r : Nat} {y : T} (hr : r < h) (hh : h ≤ i) (hi : i < L.length) :
    ((holeAt L h i y).take (i + 1)).getD r default = L.getD r default := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD,
    holeAt_get_lt hr hh hi]

theorem holeAt_take_length {L : List T} {h i : Nat} {y : T} (hh : h ≤ i) (hi : i < L.length) :
    ((holeAt L h i y).take (i + 1)).length = i + 1 := by
  rw [List.length_take, holeAt_length hh hi]; omega

/-! ## Elements a leaf stores -/

/-- The bytes a leaf's writes `src` give at byte `o` of region `r`. -/
theorem put_bytes [Kraken.Labels] {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d) {r o m n : Nat}
    {b : BitVec 64} (hr : E.regions[r]? = some (b, n)) {src : Nat → Sym} (hc : cpB Sy r o m src = true)
    (hon : o + m ≤ n) :
    ∀ i < m, d.dmem.get? (b + BitVec.ofNat 64 (o + i)) = some (byteOf ((src (i / 8)).eval E) (i % 8)) := by
  intro i hi
  have hf := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [beq_iff_eq] at hf
  rw [hm.mem _ _ _ hr (o + i) (by omega)]
  unfold memByte
  rw [hf]

/-- **An element a leaf stores**: its words `src`, each the load of a word of an element at byte `o'` of region
`r'`. -/
theorem put_elem [Kraken.Labels] {β : Type} {At : DataMem → BitVec 64 → β → Prop} {sz : Nat} (hmv : Moves At sz)
    (hmap : ElemMapped At sz) {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d) {r o n : Nat}
    {b : BitVec 64} (hr : E.regions[r]? = some (b, n)) {src : Nat → Sym} (hc : cpB Sy r o sz src = true)
    (hon : o + sz ≤ n) {r' o' : Nat} (hsrc : ∀ w, 8 * w < sz → (src w).eval E = E.load r' (o' + 8 * w) 8) {x : β}
    (hx : At E.mem0 (E.base r' + BitVec.ofNat 64 o') x) : At d.dmem (b + BitVec.ofNat 64 o) x :=
  copy_bytes hmv hmap (fun i hi => by
    rw [addr_add, put_bytes hm hr hc hon i hi, hsrc _ (by omega)]) hx

/-! ## The scratch kept -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- A scratch byte, as a number. -/
theorem sp_add_toNat (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {j : Nat} (hj : j ≤ 1152) :
    (sp m0 + BitVec.ofNat 64 j).toNat = (sp m0).toNat + j := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre.1
  exact toNat_add_ofNat _ _ (by rw [sp_toNat (by omega)]; omega)

/-- **A scratch byte a leaf keeps**: outside its range `[lo, hi)` of region `r` (the scratch's element `t` on), and
not the frame's. -/
theorem sp_keep (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) [Kraken.Labels] {E : Env} {r t n lo hi : Nat}
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48)) (hr : E.regions[r]? = some (el (sp m0) t, n))
    (hhi : 24 * t + hi ≤ 1152) {j : Nat} (hj : j < 1152) (hout : j < 24 * t + lo ∨ 24 * t + hi ≤ j) :
    ¬InLim E (frD ++ [(r, lo, hi)]) (sp m0 + BitVec.ofNat 64 j) := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre.1
  rintro ⟨q, hq, b', n', hb', h1, h2⟩
  simp only [frD, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rw [sp_add_toNat hpre hSt (by omega)] at h1 h2
  have hsp := sp_toNat (m0 := m0) (by omega)
  rcases hq with rfl | rfl
  · rw [h0, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [rsp_sub (by omega)] at h1
    simp only at h1
    omega
  · rw [hr, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [el_sp_toNat hpre hSt (by omega)] at h1 h2
    simp only at h1 h2
    omega

/-- **Scratch elements a leaf keeps.** -/
theorem sp_eat_keep (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) [Kraken.Labels] {E : Env} {r t n lo hi : Nat}
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48)) (hr : E.regions[r]? = some (el (sp m0) t, n))
    (hhi : 24 * t + hi ≤ 1152) {d d' : DataMem} (hso : SameOutside d d' (InLim E (frD ++ [(r, lo, hi)])))
    {o : Nat} {M : List T} (hM : 24 * (o + M.length) ≤ 1152)
    (hdis : 24 * (o + M.length) ≤ 24 * t + lo ∨ 24 * t + hi ≤ 24 * o) (hv : ElemsAt TripleAt 24 d (el (sp m0) o) M) :
    ElemsAt TripleAt 24 d' (el (sp m0) o) M :=
  ElemsAt.of_eq tripleAt_local hv fun i hi => by
    rw [addr_add]
    exact hso _ (sp_keep hpre hSt h0 hr hhi (by omega) (by omega))

/-- **A scratch element a leaf stores, the others kept**: slot `j` of the elements at the scratch's `o` the leaf's
range `[24, 48)` of region `r`, at the scratch's element `o + j - 1`. -/
theorem sp_eat_set (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) [Kraken.Labels] {E : Env} {r n : Nat}
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48)) {o j : Nat} (hj : 1 ≤ j)
    (hr : E.regions[r]? = some (el (sp m0) (o + j - 1), n)) {d d' : DataMem}
    (hso : SameOutside d d' (InLim E (frD ++ [(r, 24, 48)]))) {M : List T} (hM : 24 * (o + M.length) ≤ 1152)
    (hjM : j < M.length) (hv : ElemsAt TripleAt 24 d (el (sp m0) o) M) {x : T}
    (hx : TripleAt d' (el (el (sp m0) o) j) x) : ElemsAt TripleAt 24 d' (el (sp m0) o) (M.set j x) :=
  ElemsAt.set tripleAt_local hv hx fun t ht hout => by
    rw [addr_add]
    exact hso _ (sp_keep hpre hSt h0 hr (by omega) (by omega) (by omega))

/-- The same at slot `0`: the leaf's range `[lo, lo + 24)` of region `r` at the scratch's element `o`. -/
theorem sp_eat_set0 (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) [Kraken.Labels] {E : Env} {r n lo : Nat}
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48)) {o : Nat}
    (hr : E.regions[r]? = some (el (sp m0) o, n)) (hlo : lo = 0) {d d' : DataMem}
    (hso : SameOutside d d' (InLim E (frD ++ [(r, lo, lo + 24)]))) {M : List T} (hM : 24 * (o + M.length) ≤ 1152)
    (hjM : 0 < M.length) (hv : ElemsAt TripleAt 24 d (el (sp m0) o) M) {x : T}
    (hx : TripleAt d' (el (el (sp m0) o) 0) x) : ElemsAt TripleAt 24 d' (el (sp m0) o) (M.set 0 x) := by
  subst hlo
  exact ElemsAt.set tripleAt_local hv hx fun t ht hout => by
    rw [addr_add]
    exact hso _ (sp_keep hpre hSt h0 hr (by omega) (by omega) (by omega))

/-- **A scratch element a leaf appends**: slot `M.length`, the leaf's range `[24, 48)` of region `r` at the scratch's
element `o + M.length - 1`. -/
theorem sp_eat_snoc (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) [Kraken.Labels] {E : Env} {r n : Nat}
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48)) {o : Nat} {M : List T} (hM1 : 1 ≤ M.length)
    (hr : E.regions[r]? = some (el (sp m0) (o + M.length - 1), n)) (hM : 24 * (o + M.length) + 24 ≤ 1152)
    {d d' : DataMem} (hso : SameOutside d d' (InLim E (frD ++ [(r, 24, 48)])))
    (hv : ElemsAt TripleAt 24 d (el (sp m0) o) M) {x : T} (hx : TripleAt d' (el (el (sp m0) o) M.length) x) :
    ElemsAt TripleAt 24 d' (el (sp m0) o) (M ++ [x]) := by
  have hk := sp_eat_keep hpre hSt h0 hr (by omega) hso (by omega) (.inl (by omega)) hv
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j M.length with h | h
  · rw [List.getElem_append_left h]; exact hk j h
  · obtain rfl : j = M.length := by omega
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa using hx

end

end

end ProverAsm.Bus.X64.Sort.SmallP
