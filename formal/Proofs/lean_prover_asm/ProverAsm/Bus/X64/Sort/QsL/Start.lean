module

public import ProverAsm.Bus.X64.Sort.QsL.TurnStep

/-!
# A Lomuto `quicksort`: the partition's start

`pc_step`: from a partition's start, the pivot `cur[i]` swapped to `v[0]` (`swapL cur 0 i`), the copy of the slice's
first element after it in the frame, into the first turn with the count `0` and the gap at `v + sz` (`cyc_init`).
-/

namespace ProverAsm.Bus.X64.Sort.QsL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

/-- A leaf's byte that its writes copy from a byte of region `r'`: that byte before the leaf. -/
theorem byte_copy [Kraken.Labels] {E : Env} {Sy : SState} {d' : DataMem}
    (hmem : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → ∀ i < n,
      d'.get? (b + BitVec.ofNat 64 i) = memByte E Sy.mem r b i)
    {r r' : Nat} {b b' : BitVec 64} {n n' o o' t : Nat} (hr : E.regions[r]? = some (b, n))
    (hr' : E.regions[r']? = some (b', n')) (ho : o + t < n) (ho' : o' + t < n')
    (hmap : ∀ i < n', (E.mem0.get? (b' + BitVec.ofNat 64 i)).isSome)
    (hf : findWrite r (o + t) Sy.mem = some (.load r' (o' + 8 * (t / 8)) 8, t % 8)) :
    d'.get? (b + BitVec.ofNat 64 (o + t)) = E.mem0.get? (b' + BitVec.ofNat 64 (o' + t)) := by
  rw [hmem _ _ _ hr (o + t) ho]
  unfold memByte
  rw [hf]
  dsimp only
  rw [show (Sym.load r' (o' + 8 * (t / 8)) 8).eval E = E.load r' (o' + 8 * (t / 8)) 8 from rfl,
    byteOf_load (Nat.mod_lt _ (by decide)) (by decide), Env.base_eq hr',
    show o' + 8 * (t / 8) + t % 8 = o' + t by omega]
  have := hmap (o' + t) ho'
  revert this
  cases E.mem0.get? (b' + BitVec.ofNat 64 (o' + t)) <;> simp

/-- A leaf's byte that its writes leave: the byte before the leaf. -/
theorem byte_none [Kraken.Labels] {E : Env} {Sy : SState} {d' : DataMem}
    (hmem : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → ∀ i < n,
      d'.get? (b + BitVec.ofNat 64 i) = memByte E Sy.mem r b i)
    {r : Nat} {b : BitVec 64} {n i : Nat} (hr : E.regions[r]? = some (b, n)) (hi : i < n)
    (hf : findWrite r i Sy.mem = none) : d'.get? (b + BitVec.ofNat 64 i) = E.mem0.get? (b + BitVec.ofNat 64 i) := by
  rw [hmem _ _ _ hr i hi]
  unfold memByte
  rw [hf]

section
variable {α : Type} [Inhabited α]

omit [Inhabited α] in
/-- The ancestor pivot's facts over `cur` hold over a permutation of it. -/
theorem AncOk.perm {At : DataMem → BitVec 64 → α → Prop} {sz : Nat} {Le : α → α → Prop} {m0 : MachineData}
    {a : BitVec 64} {pre cur cur' : List α} (h : AncOk At sz Le m0 a pre cur) (hp : cur'.Perm cur) :
    AncOk At sz Le m0 a pre cur' := by
  rcases h with h | ⟨h1, h2, h3, p, hp', hle⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨h1, h2, h3, p, hp', fun x hx => hle x (hp.mem_iff.mp hx)⟩)
  · exact .inr (.inr h)

omit [Inhabited α] in
theorem Done.perm {Le : α → α → Prop} {pre cur cur' : List α} (h : Model.Sort.Done Le pre cur) (hp : cur'.Perm cur) :
    Model.Sort.Done Le pre cur' :=
  ⟨h.1, fun x hx y hy => h.2 x hx y (hp.mem_iff.mp hy)⟩

/-- The slice's start after the pivot `cur[i]` went to the front. -/
theorem swapL_cons {cur : List α} {i : Nat} (hi : i < cur.length) :
    swapL cur 0 i = cur.getD i default :: (swapL cur 0 i).tail := by
  have hl : 0 < (swapL cur 0 i).length := by rw [swapL_length]; omega
  obtain ⟨y, ys, he⟩ : ∃ y ys, swapL cur 0 i = y :: ys := by
    cases h : swapL cur 0 i with
    | nil => rw [h] at hl; simp at hl
    | cons y ys => exact ⟨y, ys, rfl⟩
  rw [he]
  have := swapL_getD (L := cur) (i := 0) (j := i) (by omega) hi 0
  rw [he] at this
  by_cases h0 : i = 0
  · subst h0; simpa using this
  · rw [ite_eq_right (Ne.symm h0), ite_eq_left rfl] at this
    simp only [List.getD_cons_zero] at this
    rw [this]; rfl

end



theorem limOf_part (s : Shape) (i r : Nat) (o : Int) :
    limOf (part s i r o) = [(0, 0, 96), (1, 0, 2 * s.sz)] ++ (if r = 2 then [(2, 0, s.sz)] else []) := by
  by_cases h : r = 2 <;> simp [limOf, part, rs0, h, List.zipIdx]

/-- The element the pivot's swap puts at `j`: the pivot at `0`, `v[0]` at the pivot's place. -/
def piSw (i j : Nat) : Nat := if j = i then 0 else if j = 0 then i else j

section
variable [Host] {s : Shape} {α : Type} [Inhabited α] {E : Elem α s.sz s.ko} {rt : Runtime} {S L k : Nat}
  {σ : RtState} {xs : List α} {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **The partition's start's memory**: the slice `pre ++ cur` becomes `pre ++ swapL cur 0 i`. -/
theorem pc_mem (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S) {i0 r : Nat} {o : Int}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtP s k S σ xs m0 (part s i0 r o) P g st)
    {pre cur : List α} {i : Nat} (hv : ElemsAt E.At s.sz st.data.dmem (reg m0 .rdi) (pre ++ cur))
    (hlen : pre.length + cur.length = xs.length) (h33 : 33 ≤ cur.length) (hi : i < cur.length)
    (hpos : PosOk s r o i) (e20 : g 20 = off (reg m0 .rdi) (s.sz * pre.length))
    (e29 : r = 2 → g 29 = g 20 + BitVec.ofNat 64 (s.sz * i)) {Sy : SState}
    (hm : Match ((part s i0 r o).envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (limOf (part s i0 r o)) = true) (hW : pcW s r o Sy.mem = true) :
    ElemsAt E.At s.sz st'.data.dmem (reg m0 .rdi) (pre ++ swapL cur 0 i) := by
  set A := part s i0 r o with hAdef
  set E0 := A.envAt k g st.data with hE0
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hsz8 := hs.sz8
  have mle : ∀ a b, a ≤ b → s.sz * a ≤ s.sz * b := fun a b h => Nat.mul_le_mul_left _ h
  have hxl := mle (pre.length + cur.length) xs.length (by omega)
  rw [Nat.mul_add] at hxl
  have ad : ∀ a, a ≤ s.sz * xs.length → (reg m0 .rdi + BitVec.ofNat 64 a).toNat = (reg m0 .rdi).toNat + a :=
    fun a ha => toNat_add_ofNat _ _ (by omega)
  have a20 : ∀ a, g 20 + BitVec.ofNat 64 a = reg m0 .rdi + BitVec.ofNat 64 (s.sz * pre.length + a) := fun a => by
    rw [e20, off, addr_add]
  have hrs : A.rs = rs0 ++ [(20, 2 * s.sz)] ++ (if r = 2 then [(29, s.sz)] else []) := rfl
  have r1 : E0.regions[1]? = some (g 20, 2 * s.sz) := by
    show (A.regions g)[1]? = _; rw [Cut.regions_get, hrs]; rfl
  have r2 : r = 2 → E0.regions[2]? = some (g 29, s.sz) := fun h => by
    show (A.regions g)[2]? = _; rw [Cut.regions_get, hrs, ite_eq_left h]; rfl
  have hmem0 : E0.mem0 = st.data.dmem := rfl
  have hso := hm.sameOutside_within hA.wf hw
  -- bytes outside the regions are kept
  have hkeep : ∀ a, a < s.sz * xs.length → ¬(s.sz * pre.length ≤ a ∧ a < s.sz * pre.length + 2 * s.sz) →
      (r = 2 → ¬(s.sz * pre.length + s.sz * i ≤ a ∧ a < s.sz * pre.length + s.sz * i + s.sz)) →
      st'.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 a) = st.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 a) := by
    intro a ha h1 h2
    refine hso _ fun ⟨q, hq, b, n, hb, hq1, hq2⟩ => ?_
    rw [limOf_part] at hq
    have aa := ad a ha.le
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl) | hq
    · have hfr : Qs.Fr 96 m0 (reg m0 .rdi + BitVec.ofNat 64 a) := fr_of hpre hS hA rfl rfl le_rfl hb hq1 hq2
      have hsl : Sl s.sz xs m0 (reg m0 .rdi + BitVec.ofNat 64 a) := by
        unfold Sl; rw [inRange_iff (by omega), aa]; omega
      exact (sl_byte hpre hsl).2.2 (scratch_scratchRet' (fr_scratch hpre hS hfr))
    · rw [r1] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      simp only at hq1 hq2
      rw [show g 20 = reg m0 .rdi + BitVec.ofNat 64 (s.sz * pre.length + 0) by rw [← a20, BitVec.add_zero],
        ad (s.sz * pre.length + 0) (by omega), aa] at hq1 hq2
      exact h1 ⟨by omega, by omega⟩
    · by_cases h2r : r = 2
      · simp only [h2r, ↓reduceIte, List.mem_singleton] at hq
        subst hq
        rw [r2 h2r] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        simp only at hq1 hq2
        have := mle i cur.length hi.le
        rw [e29 h2r, a20, ad (s.sz * pre.length + s.sz * i) (by omega), aa] at hq1 hq2
        exact h2 h2r ⟨by omega, by omega⟩
      · simp [h2r] at hq
  -- the writes
  have hf : ∀ t < s.sz,
      (if r == 2 then findWrite 2 t Sy.mem == some (Sym.load 1 (0 + 8 * (t / 8)) 8, t % 8) &&
          findWrite 1 t Sy.mem == some (Sym.load 2 (0 + 8 * (t / 8)) 8, t % 8) &&
          findWrite 1 (s.sz + t) Sy.mem == none
      else if o == 0 then (findWrite 1 t Sy.mem == none || findWrite 1 t Sy.mem == some
        (Sym.load 1 (0 + 8 * (t / 8)) 8, t % 8)) &&
          findWrite 1 (s.sz + t) Sy.mem == none
      else findWrite 1 t Sy.mem == some (Sym.load 1 (s.sz + 8 * (t / 8)) 8, t % 8) &&
          findWrite 1 (s.sz + t) Sy.mem == some (Sym.load 1 (0 + 8 * (t / 8)) 8, t % 8)) = true :=
    fun t ht => List.all_eq_true.mp hW t (List.mem_range.2 ht)
  have m1 := hA.wf.mapped 1 _ _ r1
  -- each element of `cur` after the swap
  have hnew : ∀ j < cur.length, ∀ t < s.sz,
      st'.data.dmem.get? (g 20 + BitVec.ofNat 64 (s.sz * j + t)) =
        st.data.dmem.get? (g 20 + BitVec.ofNat 64 (s.sz * piSw i j + t)) := by
    intro j hj t ht
    have hjx := mle (j + 1) cur.length hj
    rw [Nat.mul_succ] at hjx
    by_cases hj01 : j = 0 ∨ j = 1 ∨ j = i
    · have pw : ∀ J K, (J = i → K = 0) → (J ≠ i → J = 0 → K = i) → (J ≠ i → J ≠ 0 → K = J) → piSw i J = K :=
        fun J K h1 h2 h3 => by unfold piSw; split_ifs with ha hb <;> [exact (h1 ha).symm; exact (h2 ha hb).symm;
          exact (h3 ha hb).symm]
      rcases hpos with ⟨rfl, rfl, hi2⟩ | ⟨rfl, ho, hi1⟩
      · have h := hf t ht
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨w2, w1⟩, w1s⟩ := h
        have m2 := hA.wf.mapped 2 _ _ (r2 rfl)
        rcases hj01 with rfl | rfl | hji
        · have := byte_copy hm.mem r1 (r2 rfl) (o := 0) (o' := 0) (t := t) (by omega) (by omega) m2
            (by rw [Nat.zero_add]; exact w1)
          rw [e29 rfl, addr_add, hmem0] at this
          rw [pw 0 i (by omega) (fun _ _ => rfl) (by omega)]
          simpa only [Nat.mul_zero, Nat.zero_add] using this
        · have := byte_none hm.mem r1 (i := s.sz + t) (by omega) w1s
          rw [hmem0] at this
          rw [pw 1 1 (by omega) (by omega) (fun _ _ => rfl)]
          simpa only [Nat.mul_one] using this
        · rw [hji]
          have := byte_copy hm.mem (r2 rfl) r1 (o := 0) (o' := 0) (t := t) (by omega) (by omega) m1
            (by rw [Nat.zero_add]; exact w2)
          rw [e29 rfl, addr_add, hmem0] at this
          rw [pw i 0 (fun _ => rfl) (by omega) (by omega)]
          simpa only [Nat.mul_zero, Nat.zero_add] using this
      · have hr2 : (1 == 2) = false := rfl
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · have ho0 : o = 0 := by rw [ho]; simp
          subst ho0
          have h := hf t ht
          simp only [hr2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
            beq_iff_eq] at h
          obtain ⟨w1, w1s⟩ := h
          have h0 : st'.data.dmem.get? (g 20 + BitVec.ofNat 64 t) = st.data.dmem.get? (g 20 + BitVec.ofNat 64 t) := by
            rcases w1 with w1 | w1
            · exact byte_none hm.mem r1 (i := t) (by omega) w1
            · have := byte_copy hm.mem r1 r1 (o := 0) (o' := 0) (t := t) (by omega) (by omega) m1
                (by rw [Nat.zero_add]; exact w1)
              simpa only [Nat.zero_add, hmem0] using this
          rcases hj01 with rfl | rfl | hji
          · rw [pw 0 0 (fun _ => rfl) (by omega) (by omega)]
            simpa only [Nat.mul_zero, Nat.zero_add] using h0
          · have := byte_none hm.mem r1 (i := s.sz + t) (by omega) w1s
            rw [hmem0] at this
            rw [pw 1 1 (by omega) (by omega) (fun _ _ => rfl)]
            simpa only [Nat.mul_one] using this
          · rw [hji, pw 0 0 (fun _ => rfl) (by omega) (by omega)]
            simpa only [Nat.mul_zero, Nat.zero_add] using h0
        · have ho1 : o = (s.sz : Int) := by rw [ho]; simp
          subst ho1
          have hz : ((s.sz : Int) == 0) = false := by simp; omega
          have h := hf t ht
          simp only [hr2, hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨w1, w1s⟩ := h
          have h0 := byte_copy hm.mem r1 r1 (o := 0) (o' := s.sz) (t := t) (by omega) (by omega) m1
            (by rw [Nat.zero_add]; exact w1)
          have h1 := byte_copy hm.mem r1 r1 (o := s.sz) (o' := 0) (t := t) (by omega) (by omega) m1 w1s
          rw [hmem0] at h0 h1
          rcases hj01 with rfl | rfl | hji
          · rw [pw 0 1 (by omega) (fun _ _ => rfl) (by omega)]
            simpa only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] using h0
          · rw [pw 1 0 (fun _ => rfl) (by omega) (by omega)]
            simpa only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] using h1
          · rw [hji, pw 1 0 (fun _ => rfl) (by omega) (by omega)]
            simpa only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] using h1
    · -- an element no write touches
      simp only [not_or] at hj01
      obtain ⟨h0, h1, hji⟩ := hj01
      have hpj : piSw i j = j := by simp [piSw, hji, h0]
      rw [hpj, a20]
      have hj2 := mle 2 j (by omega)
      refine hkeep _ (by omega) (fun h => by omega) (fun h2 h => ?_)
      rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
      · have := mle (j + 1) i hlt; rw [Nat.mul_succ] at this; omega
      · have := mle (i + 1) j hgt; rw [Nat.mul_succ] at this; omega
  -- the whole slice
  have hsplit := (ElemsAt.append (A := pre) (B := cur)).mp hv
  refine (ElemsAt.append (A := pre) (B := swapL cur 0 i)).mpr ⟨?_, ?_⟩
  · refine ElemsAt.of_eq E.moves.local hsplit.1 fun a ha => hkeep a (by omega) (fun h => by omega)
      (fun _ h => by have := mle 0 i (Nat.zero_le _); omega)
  · rw [← e20]
    intro j hj
    rw [swapL_length] at hj
    have hg := swapL_getD (L := cur) (i := 0) (j := i) (by omega) hi j
    have hpj : piSw i j < cur.length := by unfold piSw; split <;> [omega; split <;> omega]
    have hx := hsplit.2 (piSw i j) hpj
    rw [← e20] at hx
    rw [← getD_eq (by rw [swapL_length]; exact hj), hg]
    have he : (if j = i then cur.getD 0 default else if j = 0 then cur.getD i default else cur.getD j default) =
        cur[piSw i j] := by
      rw [← getD_eq hpj]; unfold piSw; split <;> [rfl; split <;> rfl]
    rw [he]
    exact E.moves _ _ _ _ _ hx fun t ht => by rw [off, off, addr_add, addr_add]; exact hnew j hj t ht


omit [Host] [Inhabited α] in
theorem pcOk_parts {eq : Bool} {r : Nat} {o : Int} {lf : Leaf} (h : pcOk s eq r o lf = true) :
    let A := part s (if eq then s.iPe else s.iPl) r o
    let B := tcut s eq false true
    let σ' := σOf B lf.S
    lf.stop = .at B.i ∧ edgeOk2 σ' A B 1 lf.S (limOf A) = true ∧ keeps σ' [20, 21, 22, 23] = true ∧
      sv σ' 30 = .lit 0 ∧ sv σ' 44 = .bin .add .W64 (.var 20) (.lit (2 * s.sz)) ∧
      sv σ' 31 = .bin .add .W64 (sv σ' 44) (.lit (2 ^ 64 - s.sz)) ∧ sv σ' 32 = .bin .add .W64 (.var 20) s.nSz ∧
      sv σ' 34 = .bin .add .W64 (.lit (2 ^ 64 - 3 * s.sz)) s.nSz ∧
      sv σ' 35 = .bin .add .W64 (.lit (2 ^ 64 - 2 * s.sz)) s.nSz ∧ sv σ' 33 = .load r (o.toNat + s.ko) 8 ∧
      (∀ j < s.sz / 8, sv σ' (45 + j) = .load 1 (cpo s o + 8 * j) 8) ∧ pcW s r o lf.S.mem = true := by
  simp only [pcOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun j hj => by simpa using h11 j hj, h12⟩

omit [Host] [Inhabited α] in
/-- `ofNat (2^64 - c) + ofNat (s.sz n)` is `s.sz n - c`. -/
theorem neg_add {c a : Nat} (hc : c ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 (2 ^ 64 - c) + BitVec.ofNat 64 a = BitVec.ofNat 64 (a - c) := by
  rw [show a = (a - c) + c by omega, BitVec.ofNat_add (a - c) c, BitVec.add_comm (BitVec.ofNat 64 (a - c)),
    ← BitVec.add_assoc, neg_sz (by omega), BitVec.zero_add, Nat.add_sub_cancel]

/-- **The partition's start**: the pivot to the front, the copy of the slice's next element in the frame, to the
first turn. -/
theorem pc_step (C : Code s) (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S) (hp : Placed C.code k)
    {eq : Bool} {r : Nat} {o : Int}
    (hA : AtP s k S σ xs m0 (part s (if eq then s.iPe else s.iPl) r o) (PPc s E rt S L σ xs m0 eq r o) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtP s k S σ xs m0 (tcut s eq false true)
      (PT s E rt S L σ xs m0 eq false true) g' st' ∧ g' 21 = g 21) st := by
  obtain ⟨hdf, h33, hlim, σc, pre, cur, i, hrt, ⟨hv, hperm, hdone, e20, e21, hanc⟩, hi, e24, hpos, hle⟩ := hA.p
  set A := part s (if eq then s.iPe else s.iPl) r o with hAdef
  set E0 := A.envAt k g st.data with hE0
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hsz8 := hs.sz8
  have hlen : pre.length + cur.length = xs.length := by simpa using hperm.length_eq
  have hx8 := Nat.mul_le_mul_right xs.length hsz8
  have mle : ∀ a b, a ≤ b → s.sz * a ≤ s.sz * b := fun a b h => Nat.mul_le_mul_left _ h
  have hxl := mle (pre.length + cur.length) xs.length (by omega)
  rw [Nat.mul_add] at hxl
  have hN : cur.length < 2 ^ 60 := by omega
  have hc33 : 33 ≤ cur.length := by
    rw [e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h33; exact h33
  have hmemr : (r, o) ∈ [((1 : Nat), (0 : Int)), (1, (s.sz : Int)), (2, 0)] := by
    rcases hpos with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, hi1⟩
    · simp
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp
      · simp
  obtain ⟨lv, hw, hall⟩ := C.wPc eq r o hmemr
  have hrs : A.rs = rs0 ++ [(20, 2 * s.sz)] ++ (if r = 2 then [(29, s.sz)] else []) := rfl
  have r1 : E0.regions[1]? = some (g 20, 2 * s.sz) := by
    show (A.regions g)[1]? = _; rw [Cut.regions_get, hrs]; rfl
  -- the pivot's address
  have hpvA : pvA.eval E0 = E0.base r + BitVec.ofInt 64 o := hA.m.aliases pvA r o (by
    show A.aliases.lookup pvA = _
    rfl)
  have epv : pvA.eval E0 = g 20 + BitVec.ofNat 64 (s.sz * i) := by
    rw [pvA, ev_add]; show g 20 + g 24 = _; rw [e24]
  have e29 : r = 2 → g 29 = g 20 + BitVec.ofNat 64 (s.sz * i) := fun h2 => by
    subst h2
    have ho : o = 0 := by rcases hpos with ⟨-, h, -⟩ | ⟨h, -⟩; exact h; omega
    subst ho
    rw [← epv, hpvA, Env.base_eq (show E0.regions[2]? = some (g 29, s.sz) by
      show (A.regions g)[2]? = _; rw [Cut.regions_get, hrs]; rfl), show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
  have hpr : ∃ b n, E0.regions[r]? = some (b, n) ∧ s.sz ≤ n ∧ b + BitVec.ofNat 64 o.toNat = g 20 + BitVec.ofNat 64
    (s.sz * i) := by
    rcases hpos with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, hi1⟩
    · exact ⟨g 29, s.sz, by show (A.regions g)[2]? = _; rw [Cut.regions_get, hrs]; rfl, le_rfl,
        by rw [e29 rfl]; simp⟩
    · exact ⟨g 20, 2 * s.sz, r1, by omega, by congr 2⟩
  have hpx : E.At st.data.dmem (g 20 + BitVec.ofNat 64 (s.sz * i)) (cur.getD i default) := by
    have := (ElemsAt.append.mp hv).2 i hi
    rw [getD_eq hi, e20]
    exact this
  -- the limits
  have hl : LimOk s.sz 96 xs m0 A g (limOf A) := fun q hq => by
    rw [limOf_part] at hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl) | hq
    · exact .inl ⟨rfl, le_rfl⟩
    · exact .inr ⟨_, _, r1, le_rfl, ⟨s.sz * pre.length, by have := mle 2 cur.length (by omega); omega,
        by rw [e20]⟩⟩
    · by_cases h2 : r = 2
      · simp only [h2, ↓reduceIte, List.mem_singleton] at hq
        subst hq
        refine .inr ⟨_, _, (show (A.regions g)[2]? = some (g 29, s.sz) by
          rw [Cut.regions_get, hrs, ite_eq_left h2]; rfl), le_rfl, ⟨s.sz * pre.length + s.sz * i, ?_, ?_⟩⟩
        · have := mle (i + 1) cur.length hi; rw [Nat.mul_succ] at this; omega
        · rw [e29 h2, e20, off, addr_add]
      · simp [h2] at hq
  refine At2.walk hp hA (cuts := cuts s) (jt := C.jt) hw (allOf_of_forall fun lf hlf => ?_)
    (allOf_of_forall fun lf hlf => ?_)
  · have h := (pcOk_parts (List.all_eq_true.mp hall lf hlf)).1
    show lf.stop.RetOk _ _
    rw [h]; trivial
  intro st' ⟨hm, hc, hpc⟩
  obtain ⟨hst, hok, hkp, h30, h44, h31, h32, h34, h35, h33', hcp, hW⟩ := pcOk_parts (List.all_eq_true.mp hall lf hlf)
  rw [hst] at hpc
  set B := tcut s eq false true with hB
  set g' := gOf (σOf B lf.S) E0 with hg'
  have hkeep : ∀ j ∈ [20, 21, 22, 23], g' j = g j := fun j hj => keeps_eq hkp hj
  have hw' := ww_of_edgeOk2 hok
  obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA rfl (fun q hq => List.mem_singleton.mp hq) hm hw' hl
  have hmem := pc_mem hs hpre hS hA hv hlen hc33 hi hpos e20 e29 hm hw' hW
  have hsw := swapL_perm (L := cur) (i := 0) (j := i) (by omega) hi
  set p := cur.getD i default with hpdef
  set ys := (swapL cur 0 i).tail with hys
  have hsc := swapL_cons hi
  rw [hsc] at hmem
  have hys1 : ys.length + 1 = cur.length := by rw [hys, List.length_tail, swapL_length]; omega
  have hmemb : ∀ y ∈ ys, y ∈ cur := fun y hy => hsw.mem_iff.mp (by rw [hsc]; exact List.mem_cons_of_mem _ hy)
  have hpc' : (p :: ys).Perm cur := by rw [← hsc]; exact hsw
  have g'v : ∀ j, sv (σOf B lf.S) j = Sym.var j → g' j = g j := fun j h => by
    show (sv _ j).eval E0 = _; rw [h]; rfl
  have hPt : Part E.At s.sz E.Le rt S L σ xs m0 eq g' st'.data σc pre p ys ys := by
    refine ⟨hrtf hrt, (Coarsen.df_leaf hm).trans hdf, ?_, hmem, ?_, Done.perm hdone hpc', ?_,
      fun he y hy => hle he y (hmemb y hy), ?_, ?_, by omega⟩
    · show 0 < L ∧ (g' 22).toNat < 2 ^ 32 ∧ (g' 22).toNat ≤ L - 1
      rw [hkeep 22 (by simp)]; exact hlim
    · exact (List.Perm.append_left pre hpc').trans hperm
    · show AncOk E.At s.sz E.Le m0 (g' 23) pre (p :: ys)
      rw [hkeep 23 (by simp)]; exact AncOk.perm hanc hpc'
    · rw [hkeep 20 (by simp)]; exact e20
    · rw [hkeep 21 (by simp), e21, ← hys1]
  -- the edge's ghosts
  have v20 : E0.vars 20 = g 20 := rfl
  have v21 : E0.vars 21 = BitVec.ofNat 64 cur.length := e21
  have hnSz := hs.hnSz E0 cur.length v21 hN
  have hcl := mle 3 cur.length (by omega)
  have hcx : s.sz * cur.length < 2 ^ 64 := by have := mle cur.length xs.length (by omega); omega
  have g44 : g' 44 = g 20 + BitVec.ofNat 64 s.sz + BitVec.ofNat 64 s.sz := by
    show (sv _ 44).eval E0 = _
    rw [h44, ev_add, BitVec.add_assoc, ← BitVec.ofNat_add, show s.sz + s.sz = 2 * s.sz by omega]; rfl
  have g31 : g' 31 = g 20 + BitVec.ofNat 64 s.sz := by
    show (sv _ 31).eval E0 = _
    rw [h31, ev_add]
    show g' 44 + _ = _
    rw [g44, ev_lit, BitVec.add_assoc (g 20 + _), BitVec.add_comm (BitVec.ofNat 64 s.sz), neg_sz (by omega),
      BitVec.add_zero]
  -- the key and the copy
  have hkey : g' 33 = BitVec.ofNat 64 (E.key p) := by
    show (sv _ 33).eval E0 = _
    rw [h33']
    obtain ⟨b, n, hb, hn, hbe⟩ := hpr
    show E0.load r (o.toNat + s.ko) 8 = _
    have hk := E.hkey _ _ _ hpx
    rw [off, ← hbe, addr_add] at hk
    exact Coarsen.load_usize hb hk
  have hosz : (o == (s.sz : Int)) = decide (i = 1) := by
    rcases hpos with ⟨-, rfl, hi2⟩ | ⟨-, rfl, hi1⟩
    · rw [decide_eq_false (by omega)]; exact beq_eq_false_iff_ne.mpr (by omega)
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rw [decide_eq_false (by omega)]; exact beq_eq_false_iff_ne.mpr (by omega)
      · rw [decide_eq_true rfl]; exact beq_iff_eq.mpr (by omega)
  have hcpo : cpo s o = s.sz * (if i = 1 then 0 else 1) := by
    unfold cpo
    rw [hosz]
    by_cases h1 : i = 1 <;> simp [h1]
  have hx0 : ys.getD 0 default = cur.getD (if i = 1 then 0 else 1) default := by
    have := swapL_getD (L := cur) (i := 0) (j := i) (by omega) hi 1
    rw [hsc] at this
    simp only [List.getD_cons_succ] at this
    rw [this]
    by_cases h1 : i = 1
    · rw [ite_eq_left h1.symm, ite_eq_left h1]
    · rw [ite_eq_right (Ne.symm h1), ite_eq_right (by omega), ite_eq_right h1]
  have hcopy : CopyG s E g' (ys.getD 0 default) := by
    have hj : (if i = 1 then 0 else 1) < cur.length := by split <;> omega
    have hx := (ElemsAt.append.mp hv).2 _ hj
    rw [← e20, ← getD_eq hj, ← hx0, ← hcpo] at hx
    refine ⟨st.data.dmem, _, hx, fun t ht => ?_⟩
    have hj8 : t / 8 < s.sz / 8 := by have := hs.sz_w; omega
    have hcp2 : cpo s o + s.sz ≤ 2 * s.sz := by rw [hcpo]; split <;> omega
    show _ = some (byteOf ((sv _ (45 + t / 8)).eval E0) (t % 8))
    rw [hcp _ hj8]
    show _ = some (byteOf (E0.load 1 (cpo s o + 8 * (t / 8)) 8) (t % 8))
    rw [byteOf_load (Nat.mod_lt _ (by decide)) (by decide), Env.base_eq r1,
      show cpo s o + 8 * (t / 8) + t % 8 = cpo s o + t by omega, off, addr_add, show E0.mem0 = st.data.dmem from rfl]
    have := hA.wf.mapped 1 _ _ r1 (cpo s o + t) (by omega)
    revert this
    show (st.data.dmem.get? _).isSome = true → _
    cases st.data.dmem.get? (g 20 + BitVec.ofNat 64 (cpo s o + t)) <;> simp
  have hT : TurnSt s E rt S L σ xs m0 eq false g' st'.data σc pre p ys ys 0 0 := by
    refine ⟨hPt, cyc_init _ (by omega), hkey, hcopy, ?_, ?_, ?_, fun _ => ⟨by omega, ?_, ?_, ?_⟩, fun h => nomatch h⟩
    · rw [g31, hkeep 20 (by simp), Nat.mul_one]
    · show (sv _ 30).eval E0 = _; rw [h30]; rfl
    · rw [g44, g31]
    · show (sv _ 32).eval E0 = _
      rw [h32, ev_add, ev_var, v20, hnSz, hkeep 20 (by simp), hys1]
    · show (sv _ 34).eval E0 = _
      rw [h34, ev_add, ev_lit, hnSz, neg_add (c := 3 * s.sz) (by omega) hcx,
        show ys.length - 2 - 0 = cur.length - 3 by omega]
      obtain ⟨c, hc⟩ : ∃ c, cur.length = c + 3 := ⟨cur.length - 3, by omega⟩
      rw [hc, Nat.add_sub_cancel, Nat.mul_add]
      congr 1; omega
    · show (sv _ 35).eval E0 = _
      rw [h35, ev_add, ev_lit, hnSz, neg_add (c := 2 * s.sz) (by omega) hcx,
        show ys.length - 1 - 0 = cur.length - 2 by omega]
      obtain ⟨c, hc⟩ : ∃ c, cur.length = c + 2 := ⟨cur.length - 2, by omega⟩
      rw [hc, Nat.add_sub_cancel, Nat.mul_add]
      congr 1; omega
  refine .done _ ⟨g', to_turn hs hpre hS hA rfl (fun q hq => List.mem_singleton.mp hq) hm hpc hok hl hT
    (by simp) (fun h => nomatch h), hkeep 21 (by simp)⟩


end

end

end ProverAsm.Bus.X64.Sort.QsL
