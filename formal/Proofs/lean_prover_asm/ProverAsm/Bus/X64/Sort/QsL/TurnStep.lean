module

public import ProverAsm.Bus.X64.Sort.QsL.Turn

/-!
# A Lomuto `quicksort`: a turn's step

`turn_step`: from a turn's cut, the turn on the next element (or, at the last, the copy) to the next turn's cut, the
last turn's, or the pivot's swap back with the partition done (`PFs`). The turns' phase (`phT`) goes down.
-/

namespace ProverAsm.Bus.X64.Sort.QsL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

/-- The turns' phase: before the last turn its counter (ghost 35), at the last its counter (ghost 39). -/
def phT (last : Bool) (g : Nat → BitVec 64) : Nat := if last then 2 ^ 66 + (g 39).toNat else 2 ^ 67 + (g 35).toNat

section
variable [Kraken.Labels]

/-- `substG`'s value: the term's under the edge's ghosts. -/
theorem ev_substG {σ' : List (Nat × Sym)} {E : Env} :
    ∀ {x : Sym}, substOk x = true → (substG σ' x).eval E = x.eval { E with vars := gOf σ' E }
  | .var _, _ => rfl
  | .lit _, _ => rfl
  | .bin op w a b, h => by
    simp only [substOk, Bool.and_eq_true] at h
    show op.apply w ((substG σ' a).eval E) ((substG σ' b).eval E) = _
    rw [ev_substG h.1, ev_substG h.2]; rfl
  | .un op w a, h => by
    show op.apply w ((substG σ' a).eval E) = _
    rw [ev_substG (x := a) h]; rfl
  | .reg _, h | .ptr _ _, h | .label _, h | .load _ _ _, h | .loadx _ _ _ _, h | .tern _ _ _ _ _, h | .retAddr, h
  | .vreg _ _, h | .ite _ _ _, h => by simp [substOk] at h

theorem keeps_eq {σ' : List (Nat × Sym)} {js : List Nat} (h : keeps σ' js = true) {E : Env} {j : Nat}
    (hj : j ∈ js) : gOf σ' E j = E.vars j := by
  have := List.all_eq_true.mp h j hj
  simp only [beq_iff_eq] at this
  show (sv σ' j).eval E = _
  rw [this]; rfl

omit [Kraken.Labels] in
/-- `2^64 - sz` is `-sz`. -/
theorem neg_sz {sz : Nat} (h : sz ≤ 2 ^ 64) : BitVec.ofNat 64 (2 ^ 64 - sz) + BitVec.ofNat 64 sz = 0#64 := by
  rw [← BitVec.ofNat_add, Nat.sub_add_cancel h]; decide

omit [Kraken.Labels] in
theorem add_neg_sz (x : BitVec 64) {sz : Nat} (h : sz ≤ 2 ^ 64) :
    x + BitVec.ofNat 64 (2 ^ 64 - sz) + BitVec.ofNat 64 sz = x := by
  rw [BitVec.add_assoc, neg_sz h, BitVec.add_zero]

omit [Kraken.Labels] in
/-- The gap advanced: `sz + (a + sz) - sz`. -/
theorem gap_step (a : BitVec 64) {sz : Nat} (h : sz ≤ 2 ^ 64) :
    BitVec.ofNat 64 sz + (a + BitVec.ofNat 64 sz) + BitVec.ofNat 64 (2 ^ 64 - sz) = a + BitVec.ofNat 64 sz := by
  rw [BitVec.add_comm (BitVec.ofNat 64 sz), BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 sz), neg_sz h,
    BitVec.add_zero]

theorem ev_decSz {s : Shape} {E : Env} {j m : Nat} (hj : E.vars j = BitVec.ofNat 64 (s.sz * (m + 1)))
    (h : s.sz * (m + 1) < 2 ^ 64) : (decSz s j).eval E = BitVec.ofNat 64 (s.sz * m) := by
  have : s.sz ≤ s.sz * (m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [decSz, ev_add]
  show BitVec.ofNat 64 (2 ^ 64 - s.sz) + E.vars j = _
  rw [hj, BitVec.add_comm, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 s.sz),
    neg_sz (by omega), BitVec.add_zero]

end

/-! ## The turn's facts -/

section
variable [Host] {s : Shape} {α : Type} [Inhabited α] {E : Elem α s.sz s.ko} {rt : Runtime} {S L k : Nat}
  {σ : RtState} {xs : List α} {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}

/-- A turn's writes: the frame and its regions, inside the slice. -/
theorem turn_lim {eq last same : Bool} {σc : RtState} {pre : List α} {p : α} {ys M : List α} {gi kk : Nat}
    (hT : TurnSt s E rt S L σ xs m0 eq last g st.data σc pre p ys M gi kk)
    (h36 : same = false → g 36 = g 20 + BitVec.ofNat 64 (s.sz * (kk + 1))) :
    LimOk s.sz 96 xs m0 (tcut s eq last same) g (limOf (tcut s eq last same)) := fun q hq => by
  obtain ⟨r1, r2⟩ := turn_regs (k := 0) (st := st) (same := same) hT h36
  have hlen := part_len hT.part
  have hgi : gi < ys.length := hT.cyc.hg
  have hkg : kk ≤ gi := hT.cyc.hk
  have hroom : gi + (if last then 1 else 2) ≤ ys.length := by
    cases hl' : last
    · have := (hT.next hl').1; simp; omega
    · have := (hT.fin hl').1; simp; omega
  rw [limOf_tcut] at hq
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  have mle : ∀ a b, a ≤ b → s.sz * a ≤ s.sz * b := fun a b h => Nat.mul_le_mul_left _ h
  rcases hq with (rfl | rfl) | hq
  · exact .inl ⟨rfl, le_rfl⟩
  · refine .inr ⟨_, _, r1, le_rfl, ⟨s.sz * (pre.length + 1 + gi), ?_, rfl⟩⟩
    cases hl : last
    · have := mle (pre.length + 1 + gi + 2) xs.length (by simp [hl] at hroom; omega)
      rw [Nat.mul_add] at this
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have := mle (pre.length + 1 + gi + 1) xs.length (by simp [hl] at hroom; omega)
      rw [Nat.mul_add] at this
      simp only [↓reduceIte]; omega
  · by_cases hsm : same = true
    · simp [hsm] at hq
    · have hsm' : same = false := by simpa using hsm
      simp only [hsm', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hq
      subst hq
      refine .inr ⟨_, _, r2 hsm', le_rfl, ⟨s.sz * (pre.length + 1 + kk), ?_, rfl⟩⟩
      have := mle (pre.length + 1 + kk + 1) xs.length (by omega)
      rw [Nat.mul_succ] at this; omega

omit [Host] [Inhabited α] in
/-- The copy's key, the word the last turn reads. -/
theorem copy_key (hs : ShapeOk s) {x : α} (h : CopyG s E g x) : g (45 + s.ko / 8) = BitVec.ofNat 64 (E.key x) := by
  obtain ⟨d0, a, hx, hb⟩ := h
  have hk := E.hkey _ _ _ hx
  have hko := E.hko
  have hw := hs.ko_w
  have hu : UsizeAt d0 (off a s.ko) (g (45 + s.ko / 8)).toNat := usizeAt_of_bytes fun i hi => by
    rw [off, addr_add, hb (s.ko + i) (by omega), show (s.ko + i) / 8 = s.ko / 8 by omega,
      show (s.ko + i) % 8 = i by omega]
  have := (word_of_usizeAt hu).symm.trans (word_of_usizeAt hk)
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

omit [Host] [Inhabited α] in
/-- The copy kept by the ghosts a turn keeps. -/
theorem CopyG.keep {g' : Nat → BitVec 64} {x : α} (h : CopyG s E g x)
    (hk : ∀ j ∈ keptT s, g' j = g j) (hw : s.sz % 8 = 0) : CopyG s E g' x := by
  obtain ⟨d0, a, hx, hb⟩ := h
  refine ⟨d0, a, hx, fun t ht => ?_⟩
  rw [hb t ht, hk _ (List.mem_append_right _ (List.mem_map.2 ⟨t / 8, List.mem_range.2 (by omega), rfl⟩))]

/-- Where a turn's step goes: the next turn's cut (its phase lower), or the pivot's swap back. -/
def TNext (s : Shape) (E : Elem α s.sz s.ko) (k S L : Nat) (rt : Runtime) (σ : RtState) (xs : List α)
    (m0 : MachineData) (eq last : Bool) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  (∃ last' same' g', AtP s k S σ xs m0 (tcut s eq last' same') (PT s E rt S L σ xs m0 eq last' same') g' st ∧
    g' 21 = g 21 ∧ phT last' g' < phT last g) ∨
  ∃ zero g', AtP s k S σ xs m0 ((if eq then fe s else fs s) zero) (PFs s E rt S L σ xs m0 eq zero) g' st ∧
    g' 21 = g 21


omit [Host] [Inhabited α] in
theorem tcut_i (s : Shape) (eq last same : Bool) : (tcut s eq last same).i = (tcut s eq last true).i := by
  cases last <;> cases eq <;> rfl

omit [Host] [Inhabited α] in
theorem tEdge_parts [Kraken.Labels] {A B : Cut2} {eq last same : Bool} {lf : Leaf}
    (h : tEdge s A B eq last same lf = true) :
    edgeOk2 (σOf B lf.S) A B 1 lf.S (limOf A) = true ∧ keeps (σOf B lf.S) [20, 21, 22, 23] = true ∧
      turnW s same last lf.S.mem = true ∧ sv (σOf B lf.S) 30 = s.cntOf eq (xW s last (s.ko / 8)) ∧
      (B.rs.any (·.1 == 36) = true → sv (σOf B lf.S) 36 = substG (σOf B lf.S) s.leftA) ∧
      (B.rs.any (·.1 == 40) = true → sv (σOf B lf.S) 40 = substG (σOf B lf.S) s.cntA) := by
  simp only [tEdge, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, fun h => h5.resolve_left (by rw [h]; decide), fun h => h6.resolve_left (by rw [h]; decide)⟩

omit [Host] [Inhabited α] in
theorem tNext_parts {last' : Bool} {σ' : List (Nat × Sym)} (h : tNext s last' σ' = true) :
    keeps σ' (keptT s) = true ∧ sv σ' 44 = nextA s ∧ sv σ' 31 = .bin .add .W64 (sv σ' 44) (.lit (2 ^ 64 - s.sz)) ∧
      (last' = true → sv σ' 37 = next37 s ∧ sv σ' 38 = .var 34 ∧ sv σ' 39 = .var 35) ∧
      (last' = false → sv σ' 32 = .var 32 ∧ sv σ' 34 = decSz s 34 ∧ sv σ' 35 = decSz s 35) := by
  simp only [tNext, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun hl => ?_, fun hl => ?_⟩
  · rw [hl] at h4; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h4; exact ⟨h4.1.1, h4.1.2, h4.2⟩
  · rw [hl] at h4; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h4
    exact ⟨h4.1.1, h4.1.2, h4.2⟩

/-- The pivot's swap back's cut. -/
abbrev bcut (s : Shape) (eq zero : Bool) : Cut2 := (if eq then fe s else fs s) zero

omit [Host] [Inhabited α] in
theorem bcut_rs (eq zero : Bool) : (bcut s eq zero).rs = rs0 ++ [(20, s.sz)] ++
    (if zero then [] else [(40, s.sz)]) := by
  cases eq <;> rfl

/-- **A leaf into the pivot's swap back** `bcut eq zero`, the partition done (`PFs`); the count's element (ghost 40)
unless the count is `0`. -/
theorem to_back (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtP s k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, 104)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, 96)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {eq zero : Bool}
    (hpc : st'.pc = Host.addrOf (k + (bcut s eq zero).i)) {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ' A (bcut s eq zero) 1 Sy lim = true) (hl : LimOk s.sz 96 xs m0 A g lim)
    (hP : PFs s E rt S L σ xs m0 eq zero (gOf σ' (A.envAt k g st.data)) st'.data)
    (h40 : ∀ kk, kk < 2 ^ 64 → gOf σ' (A.envAt k g st.data) 30 = BitVec.ofNat 64 kk → zero = false →
      gOf σ' (A.envAt k g st.data) 40 = gOf σ' (A.envAt k g st.data) 20 + BitVec.ofNat 64 (s.sz * kk)) :
    AtP s k S σ xs m0 (bcut s eq zero) (PFs s E rt S L σ xs m0 eq zero) (gOf σ' (A.envAt k g st.data)) st' := by
  set E0 := A.envAt k g st.data with hE0
  set g' := gOf σ' E0 with hg'
  set B := bcut s eq zero with hB
  obtain ⟨σc, pre, p, ys, M, kk, hPt, hperm, -, hkM, hz, h30⟩ := id hP
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen := part_len hPt
  have hML : M.length = ys.length := hperm.length_eq
  have hsz8 := hs.sz8
  have h17 : g' 17 = g 17 := by show (sv _ 17).eval E0 = _; rw [sv_low2 hok (by decide)]; rfl
  have hrs := bcut_rs (s := s) eq zero
  have e20 : g' 20 = off (reg m0 .rdi) (s.sz * pre.length) := hPt.v
  have mle : ∀ a b, a ≤ b → s.sz * a ≤ s.sz * b := fun a b h => Nat.mul_le_mul_left _ h
  have m1 := mle (pre.length + 1) xs.length (by omega)
  have m2 := mle (pre.length + kk + 1) xs.length (by omega)
  have hkx : kk < 2 ^ 64 := by have := Nat.mul_le_mul_right xs.length hsz8; omega
  rw [Nat.mul_succ] at m1 m2
  rw [Nat.mul_add] at m2
  have s20 : InSl s.sz xs m0 (g' 20) s.sz := ⟨s.sz * pre.length, m1, by rw [e20]⟩
  have s40 : InSl s.sz xs m0 (g' 20 + BitVec.ofNat 64 (s.sz * kk)) s.sz :=
    ⟨s.sz * pre.length + s.sz * kk, m2, by rw [e20, off, addr_add]⟩
  have hreg : ∀ j, 1 ≤ j → ∀ b n, (B.regions g')[j]? = some (b, n) →
      (j = 1 ∧ b = g' 20 ∧ n = s.sz) ∨ (j = 2 ∧ zero = false ∧ b = g' 40 ∧ n = s.sz) :=
    fun j hj b n hb => by
      rw [Cut.regions_get, hrs] at hb
      cases zero
      · match j, hj, hb with
        | 1, _, hb => simp only [rs0] at hb; simp at hb; exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
        | 2, _, hb => simp only [rs0] at hb; simp at hb; exact .inr ⟨rfl, rfl, hb.1.symm, hb.2.symm⟩
        | j + 3, _, hb => simp [rs0] at hb
      · match j, hj, hb with
        | 1, _, hb => simp only [rs0] at hb; simp at hb; exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
        | j + 2, _, hb => simp [rs0] at hb
  have hborn : B.born = if zero then [1] else [1, 2] := by cases eq <;> rfl
  have hk0 : zero = false → 1 ≤ kk := fun h => by
    rcases Nat.eq_zero_or_pos kk with h0 | h0
    · rw [← hz] at h0; rw [h0] at h; cases h
    · exact h0
  refine to_cut hpre hS hA hA0 hAd hm hpc hok hl (by rw [hrs]; rfl) (by cases eq <;> rfl) h17
    (fun j hj b n hb => ?_) (fun j j2 b n b2 n2 hj hj2 hne hb hb2 _ => ?_) (fun q hq => ?_)
    (bd_of hs hpre hS hA (by rw [hrs]; rfl) (by cases eq <;> rfl) h17 _) hP
  · rcases hreg j hj b n hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2, rfl, rfl⟩
    · exact regOk_of_sl hpre s20 (by omega) (by rw [hborn]; cases zero <;> simp)
    · rw [h40 kk hkx h30 h2]; exact regOk_of_sl hpre s40 (by omega) (by rw [hborn, h2]; simp)
  · have t20 : (g' 20).toNat = (reg m0 .rdi).toNat + s.sz * pre.length := by
      rw [e20, off, toNat_add_ofNat _ _ (by omega)]
    have t40 : zero = false → (g' 40).toNat = (reg m0 .rdi).toNat + s.sz * pre.length + s.sz * kk := fun h2 => by
      rw [h40 kk hkx h30 h2, e20, off, addr_add, toNat_add_ofNat _ _ (by omega)]; omega
    have ap : zero = false → s.sz ≤ s.sz * kk := fun h2 => by
      have := mle 1 kk (hk0 h2); omega
    rcases hreg j hj b n hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2, rfl, rfl⟩ <;>
      rcases hreg j2 hj2 b2 n2 hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2', rfl, rfl⟩
    · exact absurd rfl hne
    · have := ap h2'; unfold Apart; rw [t20, t40 h2']; omega
    · have := ap h2; unfold Apart; rw [t20, t40 h2]; omega
    · exact absurd rfl hne
  · have hb : ∀ j b n, (B.regions g')[j]? = some (b, n) → (B.envAt k g' st'.data).base j = b :=
      fun j b n h => Env.base_eq h
    have b1 : (B.envAt k g' st'.data).base 1 = g' 20 := hb 1 _ _ (by rw [Cut.regions_get, hrs]; rfl)
    have z : BitVec.ofInt 64 0 = 0#64 := rfl
    have hal : B.aliases = [(.var 20, 1, 0), (s.cntA, if zero then 1 else 2, 0)] := by cases eq <;> rfl
    rw [hal] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show g' 20 = _; rw [b1, z, BitVec.add_zero]
    · show s.cntA.eval _ = _
      have hk60 : kk < 2 ^ 60 := by have := Nat.mul_le_mul_right xs.length hsz8; omega
      rw [hs.hcnt _ kk h30 hk60, z, BitVec.add_zero]
      cases hzz : zero
      · exact ((hb 2 _ _ (by rw [Cut.regions_get, hrs, hzz]; rfl)).trans (h40 kk hkx h30 hzz)).symm
      · have : kk = 0 := hz.mp hzz
        subst this
        show g' 20 + _ = (B.envAt k g' st'.data).base 1
        rw [b1, Nat.mul_zero]; exact BitVec.add_zero _


omit [Host] [Inhabited α] in
/-- The partition's bit as the code computes it. -/
theorem bit_eq (eq : Bool) (p x : α) :
    (if qOf s E eq p x then 1 else 0) = (if (if eq then E.key x ≤ E.key p else E.key x < E.key p) then 1 else 0) := by
  by_cases h : qOf s E eq p x
  · rw [ite_eq_left h, ite_eq_left (by unfold qOf at h; exact h)]
  · rw [ite_eq_right h, ite_eq_right (by unfold qOf at h; exact h)]

/-- **The turn's element's key**, as the walk reads it: the next element's (region 1 from `sz`) or the copy's. -/
theorem turn_key (hs : ShapeOk s) {eq last same : Bool} {σc : RtState} {pre : List α} {p : α} {ys M : List α}
    {gi kk : Nat} (hT : TurnSt s E rt S L σ xs m0 eq last g st.data σc pre p ys M gi kk) :
    (xW s last (s.ko / 8)).eval ((tcut s eq last same).envAt k g st.data) =
      BitVec.ofNat 64 (E.key (if last then ys.getD 0 default else M.getD (gi + 1) default)) ∧
    E.key (if last then ys.getD 0 default else M.getD (gi + 1) default) < 2 ^ 64 := by
  have hw := hs.ko_w
  cases hl : last
  · have hr : gi + 1 < M.length := by rw [hT.cyc.len]; exact (hT.next hl).1
    have hx := elem_M (E := E) hT.part.mem hr
    have hk := E.hkey _ _ _ hx
    have r1 : ((tcut s eq false same).envAt k g st.data).regions[1]? = some (g 31, 2 * s.sz) := by
      show ((tcut s eq false same).regions g)[1]? = _; rw [Cut.regions_get, tcut_rs]; rfl
    have a : g 31 + BitVec.ofNat 64 (s.sz + 8 * (s.ko / 8)) =
        off (reg m0 .rdi + BitVec.ofNat 64 (s.sz * (pre.length + 1 + (gi + 1)))) s.ko := by
      rw [hT.gap, hT.part.v, off, off, addr_add, addr_add, addr_add]
      exact congrArg _ (congrArg _ (by simp only [Nat.mul_add, Nat.mul_one]; omega))
    simp only [xW, Bool.false_eq_true, ↓reduceIte]
    rw [← a] at hk
    exact ⟨Coarsen.load_usize r1 hk, hk.1⟩
  · simp only [xW, ↓reduceIte]
    exact ⟨copy_key hs hT.copy, (E.hkey _ _ _ hT.copy.choose_spec.choose_spec.1).1⟩

/-- **The count after a turn**, as the walk computes it. -/
theorem turn_cnt (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) {eq last same : Bool} {σc : RtState}
    {pre : List α} {p : α} {ys M : List α} {gi kk : Nat}
    (hT : TurnSt s E rt S L σ xs m0 eq last g st.data σc pre p ys M gi kk) :
    (s.cntOf eq (xW s last (s.ko / 8))).eval ((tcut s eq last same).envAt k g st.data) = BitVec.ofNat 64
      (kk + if qOf s E eq p (if last then ys.getD 0 default else M.getD (gi + 1) default) then 1 else 0) := by
  obtain ⟨hxk, hxl⟩ := turn_key (k := k) (same := same) hs hT
  have hP := hT.part
  have hlb := len_bound hpre
  have hlen := part_len hP
  have hgi : gi < ys.length := hT.cyc.hg
  have hkg : kk ≤ gi := hT.cyc.hk
  have hpk : E.key p < 2 ^ 64 := by
    have := hP.mem pre.length (by simp)
    rw [List.getElem_append_right (by omega)] at this
    simp only [Nat.sub_self, List.getElem_cons_zero] at this
    exact (E.hkey _ _ _ this).1
  have hk60 : kk < 2 ^ 60 := by have := Nat.mul_le_mul_right xs.length hs.sz8; omega
  have h33 : (((tcut s eq last same).envAt k g st.data).vars 33).toNat = E.key p := by
    rw [show ((tcut s eq last same).envAt k g st.data).vars 33 = g 33 from rfl, hT.piv, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hpk]
  have hc := hs.hcntOf _ eq _ kk _ hT.cnt hk60 hxk hxl (by rw [h33]; exact hpk)
  rw [h33, ← bit_eq] at hc
  exact hc

/-- **A turn's leaf** into `B` by a turn's edge: the partition `M` becomes `cyc M kk gi x`, the count `kk` plus
`x`'s bit; `v`, `n`, the limit, the ancestor pivot kept; the count's element where `B` has it. -/
theorem turn_leaf (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S) {eq last same : Bool}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtP s k S σ xs m0 (tcut s eq last same) P g st)
    {σc : RtState} {pre : List α} {p : α} {ys M : List α} {gi kk : Nat}
    (hT : TurnSt s E rt S L σ xs m0 eq last g st.data σc pre p ys M gi kk) (hsame : same = true ↔ kk = gi)
    (h36 : same = false → g 36 = g 20 + BitVec.ofNat 64 (s.sz * (kk + 1))) {lf : Leaf}
    (hm : Match ((tcut s eq last same).envAt k g st.data) lf.S st'.data) {B : Cut2}
    (he : tEdge s (tcut s eq last same) B eq last same lf = true) :
    let x := if last then ys.getD 0 default else M.getD (gi + 1) default
    let kk' := kk + if qOf s E eq p x then 1 else 0
    let g' := gOf (σOf B lf.S) ((tcut s eq last same).envAt k g st.data)
    Part E.At s.sz E.Le rt S L σ xs m0 eq g' st'.data σc pre p ys (cyc M kk gi x) ∧ g' 30 = BitVec.ofNat 64 kk' ∧
      (∀ j ∈ [20, 21, 22, 23], g' j = g j) ∧
      (B.rs.any (·.1 == 36) = true → g' 36 = g' 20 + BitVec.ofNat 64 (s.sz * (kk' + 1))) ∧
      (B.rs.any (·.1 == 40) = true → g' 40 = g' 20 + BitVec.ofNat 64 (s.sz * kk')) := by
  intro x kk' g'
  set A := tcut s eq last same with hAdef
  set E0 := A.envAt k g st.data with hE0
  obtain ⟨hok, hkp, hW, h30, h36', h40'⟩ := tEdge_parts he
  have hP := hT.part
  have hlb := len_bound hpre
  have hlen := part_len hP
  have hgi : gi < ys.length := hT.cyc.hg
  have hkg : kk ≤ gi := hT.cyc.hk
  have hsz8 := hs.sz8
  have hw := ww_of_edgeOk2 hok
  have hkeep : ∀ j ∈ [20, 21, 22, 23], g' j = g j := fun j hj => keeps_eq hkp hj
  have hmem := turn_mem hs hpre hS hA hT hsame h36 hm hw hW
  have hc := turn_cnt (k := k) (same := same) hs hpre hT
  have g30 : g' 30 = BitVec.ofNat 64 kk' := by show (sv _ 30).eval E0 = _; rw [h30]; exact hc
  have hk' : kk' ≤ ys.length := by unfold kk'; split <;> omega
  have hk'60 : kk' < 2 ^ 60 := by have := Nat.mul_le_mul_right xs.length hsz8; omega
  have env' : ∀ y : Sym, substOk y = true → (substG (σOf B lf.S) y).eval E0 = y.eval { E0 with vars := g' } :=
    fun y hy => ev_substG hy
  have hl := turn_lim hT h36
  obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA (tcut_rs0 s eq last same) (fun q hq => by
    rw [tcut_dirty] at hq; exact List.mem_singleton.mp hq) hm hw hl
  refine ⟨⟨hrtf hP.now, (Coarsen.df_leaf hm).trans hP.df, ?_, hmem, hP.perm, hP.done, ?_, hP.low, ?_, ?_, hP.big⟩,
    g30, hkeep, fun h => ?_, fun h => ?_⟩
  · show 0 < L ∧ (g' 22).toNat < 2 ^ 32 ∧ (g' 22).toNat ≤ L - 1
    rw [hkeep 22 (by simp)]; exact hP.lim
  · show AncOk E.At s.sz E.Le m0 (g' 23) pre (p :: ys)
    rw [hkeep 23 (by simp)]; exact hP.anc
  · rw [hkeep 20 (by simp)]; exact hP.v
  · rw [hkeep 21 (by simp)]; exact hP.n
  · show (sv _ 36).eval E0 = _
    rw [h36' h, env' _ hs.subst_ok.1, hs.hleft _ kk' g30 hk'60]
  · show (sv _ 40).eval E0 = _
    rw [h40' h, env' _ hs.subst_ok.2, hs.hcnt _ kk' g30 hk'60]


omit [Host] [Inhabited α] in
theorem tcut_dirty' {eq last same : Bool} : ∀ q ∈ (tcut s eq last same).dirty, q = (0, 0, 96) := fun q hq => by
  rw [tcut_dirty] at hq; exact List.mem_singleton.mp hq

/-- **A turn's step**: from a turn's cut, the turn on its element to the next turn's cut, the last's, or the pivot's
swap back with the partition done. -/
theorem turn_step (C : Code s) (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S)
    (hp : Placed C.code k) {eq last same : Bool}
    (hA : AtP s k S σ xs m0 (tcut s eq last same) (PT s E rt S L σ xs m0 eq last same) g st) :
    Eventually (step1 Host.exe) (TNext s E k S L rt σ xs m0 eq last g) st := by
  obtain ⟨σc, pre, p, ys, M, gi, kk, hT, hsame, h36⟩ := hA.p
  obtain ⟨lv, hw, hall⟩ := C.wT eq last same
  have hP := hT.part
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen := part_len hP
  have hgi : gi < ys.length := hT.cyc.hg
  have hkg : kk ≤ gi := hT.cyc.hk
  have hsz8 := hs.sz8
  have mle : ∀ a b, a ≤ b → s.sz * a ≤ s.sz * b := fun a b h => Nat.mul_le_mul_left _ h
  have hxl := mle (pre.length + (ys.length + 1)) xs.length (by omega)
  have hlim := turn_lim hT h36
  have hx8 := Nat.mul_le_mul_right xs.length hsz8
  have hszx : s.sz ≤ s.sz * xs.length := Nat.le_mul_of_pos_right _ (by omega)
  set A := tcut s eq last same with hAdef
  set E0 := A.envAt k g st.data with hE0
  have v20 : E0.vars 20 = g 20 := rfl
  have t20 : (g 20).toNat = (reg m0 .rdi).toNat + s.sz * pre.length := by
    rw [hP.v, off, toNat_add_ofNat _ _ (by rw [Nat.mul_add] at hxl; omega)]
  refine At2.walk hp hA (cuts := cuts s) (jt := C.jt) hw (allOf_of_forall fun lf hlf => ?_)
    (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold tOk at h
    cases hst : lf.stop with
    | «at» _ => trivial
    | stuck _ => trivial
    | _ => rw [hst] at h; exact absurd h (by simp)
  intro st' ⟨hm, hc, hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  unfold tOk at h
  cases hst : lf.stop with
  | stuck _ =>
    -- the bounds check: the count is below `n`
    rw [hst] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hl1, hcb⟩ := h
    subst hl1
    have hv := condB_eval hc hcb
    have hk := turn_cnt (k := k) (same := same) hs hpre hT
    have hfin := (hT.fin rfl).1
    rw [ev_ult, hk, show (Sym.var 21).eval E0 = g 21 from rfl, hP.n] at hv
    simp only [↓reduceIte, decide_eq_false_iff_not] at hv
    exfalso; apply hv
    have hb : (if qOf s E eq p (ys.getD 0 default) then 1 else 0) ≤ 1 := by split <;> omega
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  | «at» i =>
    rw [hst] at h hpc
    dsimp only at h
    split at h
    · -- the last turn
      rename_i hl
      subst hl
      obtain ⟨hfin, h37, h39⟩ := hT.fin rfl
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨-, hlc⟩ | ⟨⟨hi, -⟩, hall'⟩
      · exfalso
        have := condB_eval hc hlc
        rw [lastC, ev_not, ev_eq, ev_add, show (Sym.var 39).eval E0 = g 39 from rfl, h39, ev_lit, ev_lit,
          neg_sz (by omega)] at this
        simp at this
      · set x := ys.getD 0 default with hx
        set kk' := kk + if qOf s E eq p x then 1 else 0 with hkk'
        have he := List.all_eq_true.mp hall' (decide (kk' = 0)) (by cases decide (kk' = 0) <;> simp)
        obtain ⟨hPt, g30, hkeep, -, h40n⟩ := turn_leaf hs hpre hS hA hT hsame h36 hm he
        obtain ⟨hML, hperm, hsplit⟩ := cyc_last hT.cyc hfin
        have hk' : kk' ≤ ys.length := by rw [hkk']; split <;> omega
        refine .done _ (.inr ⟨decide (kk' = 0), _, to_back hs hpre hS hA (tcut_rs0 s eq true same) tcut_dirty' hm
          (by rw [hpc, hi]; cases eq <;> rfl) (tEdge_parts he).1 hlim
          ⟨σc, pre, p, ys, _, kk', hPt, hperm, hsplit,
            by show kk' ≤ (cyc M kk gi (ys.getD 0 default)).length; rw [hML]; exact hk', by simp, g30⟩
          (fun kk0 hk0 h30 hz => ?_), hkeep 21 (by simp)⟩)
        have : kk0 = kk' := (ofNat_inj hk0 (by omega)).mp (h30.symm.trans g30)
        subst this
        exact h40n (by rw [bcut_rs, hz]; simp)
    · -- a turn on the slice's next element
      rename_i hl
      have hl' : last = false := by simp at hl; exact hl
      subst hl'
      obtain ⟨hr, h32, h34, h35⟩ := hT.next rfl
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      have g44 := hT.n44
      have hsz64 : s.sz ≤ 2 ^ 64 := by omega
      -- `moreC`: two elements left
      have X1 : s.sz * pre.length + s.sz * ys.length + s.sz ≤ s.sz * xs.length := by
        have := hxl; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at this; omega
      have X2 : s.sz * gi + s.sz + s.sz ≤ s.sz * ys.length := by
        have := mle (gi + 2) ys.length (by omega); rw [Nat.mul_add] at this; omega
      have hmore : (moreC s).eval E0 = decide (gi + 2 < ys.length) := by
        have e44 : g 44 = reg m0 .rdi + BitVec.ofNat 64 (s.sz * pre.length + s.sz * gi + s.sz + s.sz) := by
          rw [g44, hT.gap, hP.v, off, addr_add, addr_add, Nat.mul_succ]; congr 2; omega
        have e32 : g 32 = reg m0 .rdi + BitVec.ofNat 64 (s.sz * pre.length + s.sz * ys.length + s.sz) := by
          rw [h32, hP.v, off, addr_add, Nat.mul_succ]; congr 2; omega
        have hlt : s.sz * (gi + 2) < s.sz * ys.length ↔ gi + 2 < ys.length := Nat.mul_lt_mul_left (by omega)
        rw [Nat.mul_add] at hlt
        rw [moreC, ev_ult, ev_add, ev_lit, show (Sym.var 44).eval E0 = g 44 from rfl,
          show (Sym.var 32).eval E0 = g 32 from rfl, BitVec.add_comm, e44, e32, addr_add,
          toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
        apply decide_eq_decide.mpr
        omega
      have go : ∀ last' : Bool, i = (tcut s eq last' true).i → (last' = false ↔ gi + 2 < ys.length) →
          (∀ sm, tEdge s A (tcut s eq last' sm) eq false same lf = true ∧ tNext s last' (σOf (tcut s eq last' sm) lf.S)
            = true) →
          TNext s E k S L rt σ xs m0 eq false g st' := by
        intro last' hi hlt hsm
        set x := M.getD (gi + 1) default with hx
        set kk' := kk + if qOf s E eq p x then 1 else 0 with hkk'
        obtain ⟨he, hn⟩ := hsm (decide (kk' = gi + 1))
        obtain ⟨hPt, g30, hkeep, h36n, -⟩ := turn_leaf hs hpre hS hA hT hsame h36 hm he
        obtain ⟨hkT, t44, t31, tfin, tnext⟩ := tNext_parts hn
        set B := tcut s eq last' (decide (kk' = gi + 1)) with hB
        set g' := gOf (σOf B lf.S) E0 with hg'
        have hok := (tEdge_parts he).1
        have k17 : g' 17 = g 17 := by show (sv _ 17).eval E0 = _; rw [sv_low2 hok (by decide)]; rfl
        have kT : ∀ j ∈ keptT s, g' j = g j := fun j hj => keeps_eq hkT hj
        have n44 : g' 44 = BitVec.ofNat 64 s.sz + g 44 := by
          show (sv _ 44).eval E0 = _; rw [t44, nextA, ev_add]; rfl
        have n31 : g' 31 = g 31 + BitVec.ofNat 64 s.sz := by
          show (sv _ 31).eval E0 = _; rw [t31, ev_add]
          show g' 44 + _ = _
          rw [n44, g44, ev_lit, gap_step _ hsz64]
        have hcyc := cyc_step hT.cyc hr
        have hgi' : gi + 1 < ys.length := hr
        have hTn : TurnSt s E rt S L σ xs m0 eq last' g' st'.data σc pre p ys (cyc M kk gi x) (gi + 1) kk' := by
          refine ⟨hPt, hcyc, by rw [kT 33 (by simp [keptT])]; exact hT.piv, CopyG.keep hT.copy kT hs.sz_w, ?_, g30,
            ?_, fun hl2 => ?_, fun hl2 => ?_⟩
          · rw [n31, hT.gap, hkeep 20 (by simp), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add_one s.sz (gi + 1)]
          · rw [n44, n31, g44, BitVec.add_comm (BitVec.ofNat 64 s.sz)]
          · have h2 := hlt.mp hl2
            obtain ⟨u32, u34, u35⟩ := tnext hl2
            refine ⟨by omega, ?_, ?_, ?_⟩
            · show (sv _ 32).eval E0 = _; rw [u32, hkeep 20 (by simp)]; exact h32
            · show (sv _ 34).eval E0 = _
              rw [u34, ev_decSz (m := ys.length - 2 - (gi + 1)) (by
                rw [show E0.vars 34 = g 34 from rfl, h34, show ys.length - 2 - gi = ys.length - 2 - (gi + 1)
                  + 1 by omega])
                (by have := mle (ys.length - 2 - (gi + 1) + 1) xs.length (by omega); omega)]
            · show (sv _ 35).eval E0 = _
              rw [u35, ev_decSz (m := ys.length - 1 - (gi + 1)) (by
                rw [show E0.vars 35 = g 35 from rfl, h35, show ys.length - 1 - gi = ys.length - 1 - (gi + 1)
                  + 1 by omega])
                (by have := mle (ys.length - 1 - (gi + 1) + 1) xs.length (by omega); omega)]
          · have h2 : ¬gi + 2 < ys.length := fun h' => by rw [← hlt] at h'; rw [h'] at hl2; cases hl2
            obtain ⟨u37, u38, u39⟩ := tfin hl2
            have z34 : g 34 = 0#64 := by rw [h34, show ys.length - 2 - gi = 0 by omega, Nat.mul_zero]
            refine ⟨by omega, ?_, ?_⟩
            · show (sv _ 37).eval E0 = _
              rw [u37, next37]
              show (if (next37.ancZ34).eval E0 then (Sym.ptr 0 8).eval E0 else (nextA s).eval E0) = _
              rw [next37.ancZ34, cond_zero, show (Sym.var 34).eval E0 = g 34 from rfl, z34, ite_eq_left
                (decide_eq_true rfl)]
              show E0.base 0 + BitVec.ofInt 64 8 = _
              rw [Env.base_eq (show E0.regions[0]? = some (g 17, 104) by
                  show (A.regions g)[0]? = _; rw [Cut.regions_get, tcut_rs0]; rfl), k17]
              rfl
            · show (sv _ 39).eval E0 = _
              rw [u39]
              show g 35 = _
              rw [h35, show ys.length - 1 - gi = 1 by omega, Nat.mul_one]
        have hAt := to_turn hs hpre hS hA (tcut_rs0 s eq false same) tcut_dirty' hm
          (by rw [hpc, hi, tcut_i s eq last' (decide _)]) hok hlim hTn (by simp)
            (fun hsf => h36n (by rw [tcut_rs, hsf]; simp))
        refine .inl ⟨last', _, g', hAt, hkeep 21 (by simp), ?_⟩
        unfold phT
        cases hl2 : last'
        · obtain ⟨-, -, -, u35⟩ := hTn.next hl2
          have h2 := hlt.mp hl2
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [u35, h35, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by have := mle (ys.length - 1 - (gi + 1)) xs.length (by omega); omega),
            Nat.mod_eq_of_lt (by have := mle (ys.length - 1 - gi) xs.length (by omega); omega)]
          have := Nat.mul_lt_mul_of_pos_left (show ys.length - 1 - (gi + 1) < ys.length - 1 - gi by omega)
            (show 0 < s.sz by omega)
          omega
        · simp only [↓reduceIte, Bool.false_eq_true]
          have := (g' 39).isLt
          omega
      rcases h with ⟨⟨hi, hcd⟩, hall'⟩ | ⟨⟨hi, hcd⟩, hall'⟩
      · have h2 : gi + 2 < ys.length := by
          have := condB_eval hc hcd; rw [hmore] at this; exact of_decide_eq_true this
        exact .done _ (go false hi (by simp [h2]) fun sm =>
          by simpa [Bool.and_eq_true] using List.all_eq_true.mp hall' sm (by cases sm <;> simp))
      · have h2 : ¬gi + 2 < ys.length := by
          have := condB_eval hc hcd; rw [hmore] at this; exact of_decide_eq_false this
        exact .done _ (go true hi (by simp [h2]) fun sm =>
          by simpa [Bool.and_eq_true] using List.all_eq_true.mp hall' sm (by cases sm <;> simp))
  | _ => rw [hst] at h; exact absurd h (by simp)

end

end

end ProverAsm.Bus.X64.Sort.QsL
