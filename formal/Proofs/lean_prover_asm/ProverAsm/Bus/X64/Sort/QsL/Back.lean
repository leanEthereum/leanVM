module

public import ProverAsm.Bus.X64.Sort.QsL.Start

/-!
# A Lomuto `quicksort`: the pivot's swap back

`bk_mem`: the pivot at the front of the partitioned `M` swapped to the count `k` (`swapL (p :: M) 0 k`, by `pivot_split`
the left part `L`, the pivot, the right part `R`). `bk_loop`: the loop's state after it, `L` and the pivot joining the
done prefix (`done_join`; `L` sorted by the call on it, or in the equal partition all equal to the pivot). The right
part's start and length as the code computes them (`ev_nextV`, `ev_restN`).
-/

namespace ProverAsm.Bus.X64.Sort.QsL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {E : Env}

/-- The right part's length, `n - k - 1`. -/
theorem ev_restN {k n : Nat} (h30 : E.vars 30 = BitVec.ofNat 64 k) (h21 : E.vars 21 = BitVec.ofNat 64 n)
    (hk : k < n) (hn : n < 2 ^ 64) : restN.eval E = BitVec.ofNat 64 (n - k - 1) := by
  show BinOp.apply .add .W64 (UnOp.apply .not .W64 (E.vars 30)) (E.vars 21) = _
  simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64]
  rw [h30, h21]
  apply BitVec.eq_of_toNat_eq
  have hk' : (~~~(BitVec.ofNat 64 k)).toNat = 2 ^ 64 - 1 - k := by
    rw [BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hk', BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (show n - k - 1 < 2 ^ 64 by omega), show 2 ^ 64 - 1 - k + n = (n - k - 1) + 2 ^ 64 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (show n - k - 1 < 2 ^ 64 by omega)]

end

/-- The bytes `[a, a + n)` of `[0, N)`. -/
def InR (a n i : Nat) : Prop := a ≤ i ∧ i < a + n

section
variable [Host] {s : Shape} {α : Type} [Inhabited α] {E : Elem α s.sz s.ko} {rt : Runtime} {S L k : Nat}
  {σ : RtState} {xs : List α} {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}

omit [Host] [Inhabited α] in
theorem bcut_born (eq zero : Bool) : (bcut s eq zero).born = if zero then [1] else [1, 2] := by cases eq <;> rfl

omit [Host] [Inhabited α] in
theorem bcut_ro (eq zero : Bool) : (bcut s eq zero).ro = [] := by cases eq <;> rfl

omit [Host] [Inhabited α] in
theorem limOf_bcut (eq zero : Bool) :
    limOf (bcut s eq zero) = [(0, 0, 96), (1, 0, s.sz)] ++ (if zero then [] else [(2, 0, s.sz)]) := by
  unfold limOf
  rw [bcut_rs, bcut_ro]
  cases zero <;> simp [rs0, List.zipIdx]

/-- **The pivot's swap back's memory**: the slice `pre ++ p :: M` becomes `pre ++ swapL (p :: M) 0 kk`. -/
theorem bk_mem (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S) {eq zero : Bool}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtP s k S σ xs m0 (bcut s eq zero) P g st)
    {pre M : List α} {p : α} (hv : ElemsAt E.At s.sz st.data.dmem (reg m0 .rdi) (pre ++ p :: M))
    (hlen : pre.length + (M.length + 1) = xs.length) {kk : Nat} (hkM : kk ≤ M.length) (hz : zero = true ↔ kk = 0)
    (e20 : g 20 = off (reg m0 .rdi) (s.sz * pre.length))
    (e40 : zero = false → g 40 = g 20 + BitVec.ofNat 64 (s.sz * kk)) {Sy : SState}
    (hm : Match ((bcut s eq zero).envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (limOf (bcut s eq zero)) = true) (hW : backW s zero Sy.mem = true) :
    ElemsAt E.At s.sz st'.data.dmem (reg m0 .rdi) (pre ++ swapL (p :: M) 0 kk) := by
  set A := bcut s eq zero with hAdef
  set E0 := A.envAt k g st.data with hE0
  set cur := p :: M with hcur
  have hcl : cur.length = M.length + 1 := rfl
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
  have hrs := bcut_rs (s := s) eq zero
  have r1 : E0.regions[1]? = some (g 20, s.sz) := by
    show (A.regions g)[1]? = _; rw [Cut.regions_get, hrs]; rfl
  have r2 : zero = false → E0.regions[2]? = some (g 40, s.sz) := fun h => by
    show (A.regions g)[2]? = _; rw [Cut.regions_get, hrs, h]; rfl
  have hmem0 : E0.mem0 = st.data.dmem := rfl
  have hso := hm.sameOutside_within hA.wf hw
  have hkc : kk < cur.length := by omega
  have hkeep : ∀ a, a < s.sz * xs.length → ¬InR (s.sz * pre.length) s.sz a →
      (zero = false → ¬InR (s.sz * pre.length + s.sz * kk) s.sz a) →
      st'.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 a) = st.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 a) := by
    intro a ha h1 h2
    refine hso _ fun ⟨q, hq, b, n, hb, hq1, hq2⟩ => ?_
    rw [limOf_bcut] at hq
    have aa := ad a ha.le
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl) | hq
    · have hfr : Qs.Fr 96 m0 (reg m0 .rdi + BitVec.ofNat 64 a) :=
        fr_of hpre hS hA (by rw [hrs]; rfl) rfl le_rfl hb hq1 hq2
      have hsl : Sl s.sz xs m0 (reg m0 .rdi + BitVec.ofNat 64 a) := by
        unfold Sl; rw [inRange_iff (by omega), aa]; omega
      exact (sl_byte hpre hsl).2.2 (scratch_scratchRet' (fr_scratch hpre hS hfr))
    · rw [r1] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      simp only at hq1 hq2
      rw [show g 20 = reg m0 .rdi + BitVec.ofNat 64 (s.sz * pre.length + 0) by rw [← a20, BitVec.add_zero],
        ad (s.sz * pre.length + 0) (by omega), aa] at hq1 hq2
      exact h1 ⟨by omega, by omega⟩
    · cases hzz : zero
      · simp only [hzz, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hq
        subst hq
        rw [r2 hzz] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        simp only at hq1 hq2
        have := mle kk cur.length hkc.le
        rw [e40 hzz, a20, ad (s.sz * pre.length + s.sz * kk) (by omega), aa] at hq1 hq2
        exact h2 hzz ⟨by omega, by omega⟩
      · simp [hzz] at hq
  have hf : ∀ t < s.sz, (if zero then findWrite 1 t Sy.mem == none ||
        findWrite 1 t Sy.mem == some (Sym.load 1 (8 * (t / 8)) 8, t % 8)
      else findWrite 1 t Sy.mem == some (Sym.load 2 (8 * (t / 8)) 8, t % 8) &&
        findWrite 2 t Sy.mem == some (Sym.load 1 (8 * (t / 8)) 8, t % 8)) = true :=
    fun t ht => List.all_eq_true.mp hW t (List.mem_range.2 ht)
  have m1 := hA.wf.mapped 1 _ _ r1
  have hnew : ∀ j < cur.length, ∀ t < s.sz,
      st'.data.dmem.get? (g 20 + BitVec.ofNat 64 (s.sz * j + t)) =
        st.data.dmem.get? (g 20 + BitVec.ofNat 64 (s.sz * piSw kk j + t)) := by
    intro j hj t ht
    have hjx := mle (j + 1) cur.length hj
    rw [Nat.mul_succ] at hjx
    have pw : ∀ J K, (J = kk → K = 0) → (J ≠ kk → J = 0 → K = kk) → (J ≠ kk → J ≠ 0 → K = J) → piSw kk J = K :=
      fun J K h1 h2 h3 => by unfold piSw; split_ifs with ha hb <;> [exact (h1 ha).symm; exact (h2 ha hb).symm;
        exact (h3 ha hb).symm]
    have h := hf t ht
    cases hzz : zero
    · rw [hzz] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨w1, w2⟩ := h
      have hk0 : kk ≠ 0 := fun h0 => by rw [← hz] at h0; rw [hzz] at h0; cases h0
      have m2 := hA.wf.mapped 2 _ _ (r2 hzz)
      by_cases hj0 : j = 0
      · subst hj0
        have := byte_copy hm.mem r1 (r2 hzz) (o := 0) (o' := 0) (t := t) (by omega) (by omega) m2
          (by rw [Nat.zero_add, Nat.zero_add]; exact w1)
        rw [e40 hzz, addr_add, hmem0] at this
        rw [pw 0 kk (by omega) (fun _ _ => rfl) (by omega)]
        simpa only [Nat.mul_zero, Nat.zero_add] using this
      · by_cases hjk : j = kk
        · rw [hjk]
          have := byte_copy hm.mem (r2 hzz) r1 (o := 0) (o' := 0) (t := t) (by omega) (by omega) m1
            (by rw [Nat.zero_add, Nat.zero_add]; exact w2)
          rw [e40 hzz, addr_add, hmem0] at this
          rw [pw kk 0 (fun _ => rfl) (by omega) (by omega)]
          simpa only [Nat.mul_zero, Nat.zero_add] using this
        · rw [pw j j (by omega) (by omega) (fun _ _ => rfl), a20]
          have hj1 := mle 1 j (by omega)
          refine hkeep _ (by omega) (fun h => by unfold InR at h; omega) (fun _ h => ?_)
          unfold InR at h
          rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
          · have := mle (j + 1) kk hlt; rw [Nat.mul_succ] at this; omega
          · have := mle (kk + 1) j hgt; rw [Nat.mul_succ] at this; omega
    · have hk0 : kk = 0 := hz.mp hzz
      subst hk0
      rw [hzz] at h
      simp only [↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h
      by_cases hj0 : j = 0
      · subst hj0
        rw [pw 0 0 (fun _ => rfl) (by omega) (by omega)]
        rcases h with w1 | w1
        · have := byte_none hm.mem r1 (i := t) (by omega) w1
          simpa only [Nat.mul_zero, Nat.zero_add, hmem0] using this
        · have := byte_copy hm.mem r1 r1 (o := 0) (o' := 0) (t := t) (by omega) (by omega) m1
            (by rw [Nat.zero_add, Nat.zero_add]; exact w1)
          simpa only [Nat.mul_zero, Nat.zero_add, hmem0] using this
      · rw [pw j j (by omega) (by omega) (fun _ _ => rfl), a20]
        have hj1 := mle 1 j (by omega)
        exact hkeep _ (by omega) (fun h => by unfold InR at h; omega) (fun h => by rw [hzz] at h; cases h)
  have hsplit := (ElemsAt.append (A := pre) (B := cur)).mp hv
  refine (ElemsAt.append (A := pre) (B := swapL cur 0 kk)).mpr ⟨?_, ?_⟩
  · refine ElemsAt.of_eq E.moves.local hsplit.1 fun a ha => hkeep a (by omega) (fun h => by unfold InR at h; omega)
      (fun _ h => by unfold InR at h; have := mle 0 kk (Nat.zero_le _); omega)
  · rw [← e20]
    intro j hj
    rw [swapL_length] at hj
    have hg := swapL_getD (L := cur) (i := 0) (j := kk) (by omega) hkc j
    have hpj : piSw kk j < cur.length := by unfold piSw; split <;> [omega; split <;> omega]
    have hx := hsplit.2 (piSw kk j) hpj
    rw [← e20] at hx
    rw [← getD_eq (by rw [swapL_length]; exact hj), hg]
    have he : (if j = kk then cur.getD 0 default else if j = 0 then cur.getD kk default else cur.getD j default) =
        cur[piSw kk j] := by
      rw [← getD_eq hpj]; unfold piSw; split <;> [rfl; split <;> rfl]
    rw [he]
    exact E.moves _ _ _ _ _ hx fun t ht => by rw [off, off, addr_add, addr_add]; exact hnew j hj t ht


omit [Host] in
/-- **The partition split at the count**, the pivot swapped there: the left part `L` (in `qOf`, at most the pivot),
the pivot, the right part `R` (at least it). -/
theorem bk_split {eq : Bool} {p : α} {M ys : List α} {kk : Nat} (hMp : M.Perm ys) (hs : Split (qOf s E eq p) kk M)
    (hk : kk ≤ M.length) :
    swapL (p :: M) 0 kk = (swapL (p :: M) 0 kk).take kk ++ p :: (swapL (p :: M) 0 kk).drop (kk + 1) ∧
      (p :: ys).Perm ((swapL (p :: M) 0 kk).take kk ++ p :: (swapL (p :: M) 0 kk).drop (kk + 1)) ∧
      (∀ x ∈ (swapL (p :: M) 0 kk).take kk, E.Le x p) ∧ (∀ y ∈ (swapL (p :: M) 0 kk).drop (kk + 1), E.Le p y) := by
  obtain ⟨hV, he, hq, hnq⟩ := pivot_split (p := p) hk hs
  refine ⟨he, ?_, fun x hx => ?_, fun y hy => ?_⟩
  · rw [← he]; exact (hV.trans (List.Perm.cons p hMp)).symm
  · have := hq x hx; unfold qOf at this; unfold Elem.Le; split at this <;> omega
  · have := hnq y hy; unfold qOf at this; unfold Elem.Le; split at this <;> omega

omit [Inhabited α] in
/-- The element at the count's address, at the pivot's swap back. -/
theorem bk_e40 (hs : ShapeOk s) {eq zero : Bool} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtP s k S σ xs m0 (bcut s eq zero) P g st) {kk : Nat} (h30 : g 30 = BitVec.ofNat 64 kk) (hk : kk < 2 ^ 60) :
    zero = false → g 40 = g 20 + BitVec.ofNat 64 (s.sz * kk) := fun hz => by
  have hal : (bcut s eq zero).aliases = [(.var 20, 1, 0), (s.cntA, if zero then 1 else 2, 0)] := by cases eq <;> rfl
  have h := hA.m.aliases s.cntA 2 0 (by
    show (bcut s eq zero).aliases.lookup _ = _
    rw [hal, hz]; simp [List.lookup, hs.cnt_ne])
  rw [hs.hcnt _ kk h30 hk, Env.base_eq (show ((bcut s eq zero).envAt k g st.data).regions[2]? = some (g 40, s.sz) by
    show ((bcut s eq zero).regions g)[2]? = _; rw [Cut.regions_get, bcut_rs, hz]; rfl),
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  exact h.symm

omit [Inhabited α] in
/-- The pivot's swap back's writes, inside the slice. -/
theorem bk_lim {eq zero : Bool} {pre M : List α} (hlen : pre.length + (M.length + 1) = xs.length)
    {kk : Nat} (hkM : kk ≤ M.length) (e20 : g 20 = off (reg m0 .rdi) (s.sz * pre.length))
    (e40 : zero = false → g 40 = g 20 + BitVec.ofNat 64 (s.sz * kk)) :
    LimOk s.sz 96 xs m0 (bcut s eq zero) g (limOf (bcut s eq zero)) := fun q hq => by
  have mle : ∀ a b, a ≤ b → s.sz * a ≤ s.sz * b := fun a b h => Nat.mul_le_mul_left _ h
  rw [limOf_bcut] at hq
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (rfl | rfl) | hq
  · exact .inl ⟨rfl, le_rfl⟩
  · refine .inr ⟨_, _, (show ((bcut s eq zero).regions g)[1]? = some (g 20, s.sz) by
      rw [Cut.regions_get, bcut_rs]; rfl), le_rfl, ⟨s.sz * pre.length, ?_, by rw [e20]⟩⟩
    have := mle (pre.length + 1) xs.length (by omega); rw [Nat.mul_succ] at this; omega
  · cases hz : zero
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hq
      subst hq
      refine .inr ⟨_, _, (show ((bcut s eq false).regions g)[2]? = some (g 40, s.sz) by
        rw [Cut.regions_get, bcut_rs]; rfl), le_rfl, ⟨s.sz * pre.length + s.sz * kk, ?_, ?_⟩⟩
      · have := mle (pre.length + kk + 1) xs.length (by omega); rw [Nat.mul_succ, Nat.mul_add] at this; omega
      · rw [e40 hz, e20, off, addr_add]
    · simp [hz] at hq

omit [Host] [Inhabited α] in
/-- **The loop's state after a partition**: the left part `L'` (a sorted permutation of `L`) and the pivot join the
done prefix; the right part the loop's rest. -/
theorem bk_loop {pre : List α} {p : α} {ys L L' R : List α}
    (hdone : Model.Sort.Done E.Le pre (p :: ys)) (hperm : (pre ++ p :: ys).Perm xs)
    (hc : (p :: ys).Perm (L ++ p :: R)) (hL : ∀ x ∈ L, E.Le x p) (hR : ∀ y ∈ R, E.Le p y) (hL' : L'.Perm L)
    (hs : L'.Pairwise E.Le) :
    Model.Sort.Done E.Le (pre ++ L' ++ [p]) R ∧ (pre ++ L' ++ [p] ++ R).Perm xs := by
  refine ⟨done_join (E.le_trans) hdone hc hL hR hL' hs, ?_⟩
  refine List.Perm.trans ?_ hperm
  rw [List.append_assoc, List.append_assoc, List.singleton_append]
  refine List.Perm.append_left pre ?_
  exact (((hL'.append_right (p :: R))).trans hc.symm)

omit [Host] [Inhabited α] in
/-- The equal partition's left part, sorted: all at most the pivot, the pivot at most each. -/
theorem eq_sorted {p : α} {ys L R : List α} (hc : (p :: ys).Perm (L ++ p :: R)) (hL : ∀ x ∈ L, E.Le x p)
    (hlow : ∀ y ∈ ys, E.Le p y) : L.Pairwise E.Le := by
  refine List.pairwise_iff_forall_sublist.2 fun {x y} h => E.le_trans _ _ _ (hL x (h.subset (by simp))) ?_
  have hy : y ∈ p :: ys := hc.symm.subset (by simp [h.subset (by simp : y ∈ [x, y])])
  rcases List.mem_cons.1 hy with rfl | hy
  · exact Nat.le_refl _
  · exact hlow y hy

end

end

end ProverAsm.Bus.X64.Sort.QsL
