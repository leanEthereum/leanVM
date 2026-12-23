module

public import ProverAsm.Bus.X64.Sort.QsK.Start
public import ProverAsm.Bus.X64.Sort.Qs.Rec

/-!
# The 16-byte quicksorts: after the partition

At `fs` or `fe` the slice is `pre ++ p :: M'`, `M'` split at the count `kk`. The pivot goes back to the count
(`fn_mem`): the slice `pre ++ V`, `V = swapL (p :: M') 0 kk` (`pivot_split`): the left part `V[0..kk)`, the pivot,
the right part.

- `fe_step`: the equal partition's left part is done (every element equal to the pivot, `done_eq`); the loop goes on
  with the right part, no ancestor pivot, at the loop's head or the small sort.
-/

namespace ProverAsm.Bus.X64.Sort.QsK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

/-- `fs`' or `fe`'s writable bytes. -/
theorem limOf_fnC (s : Shape) (eq zero : Bool) :
    limOf (fnC s eq zero) = [(0, 0, s.F), (1, 0, 16)] ++ (if zero then [] else [(2, 0, 16)]) := by
  have hro : (fnC s eq zero).ro = [] := by cases eq <;> rfl
  unfold limOf
  rw [fnC_rs, hro]
  cases zero <;> simp [rs0, List.zipIdx]

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData} {s : Shape}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- `fs`' or `fe`'s regions: `v[0]`, the element at the count. -/
theorem fn_regs {eq zero : Bool} (hA : AtK s k S σ xs m0 (fnC s eq zero) P g st) {kk : Nat}
    (e30 : g 30 = BitVec.ofNat 64 kk) (hk : 16 * kk < 2 ^ 64) :
    ((fnC s eq zero).envAt k g st.data).regions[1]? = some (g 20, 16) ∧
      (zero = false → ((fnC s eq zero).envAt k g st.data).regions[2]? = some (g 20 + BitVec.ofNat 64 (16 * kk), 16)) := by
  refine ⟨by show ((fnC s eq zero).regions g)[1]? = _; rw [Cut.regions_get, fnC_rs]; cases zero <;> rfl, fun hz => ?_⟩
  have r2 : ((fnC s eq zero).envAt k g st.data).regions[2]? = some (g 40, 16) := by
    show ((fnC s eq zero).regions g)[2]? = _; rw [Cut.regions_get, fnC_rs, hz]; rfl
  have hl : (fnC s eq zero).S.aliases.lookup cntA = some (2, 0) := by
    show (fnC s eq zero).aliases.lookup _ = _
    subst hz; cases eq <;> simp [fnC, fin, List.lookup, cntA, bin_ne_var]
  have h := hA.m.aliases _ _ _ hl
  rw [Env.base_eq r2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  rw [r2, ← h]
  show some (BinOp.apply .add .W64 (g 20) (BinOp.apply .shl .W64 (g 30) (BitVec.ofNat 64 4)), 16) = _
  rw [shl4, e30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rfl

/-- **The pivot back to the count**: the slice `pre ++ swapL (p :: M') 0 kk`. -/
theorem fn_mem (C : Code s) (hpre : Pre C.Le rt S L σ xs m0) (hS : s.F ≤ S) {eq zero : Bool}
    (hA : AtK s k S σ xs m0 (fnC s eq zero) P g st) {Sy : SState}
    (hm : Match ((fnC s eq zero).envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (limOf (fnC s eq zero)) = true) (hW : swapW zero Sy.mem = true)
    {pre cur : List T} {kk : Nat} (hkl : kk < cur.length) (hz : zero = true ↔ kk = 0)
    (hlen : pre.length + cur.length = xs.length) (e20 : g 20 = off (reg m0 .rdi) (16 * pre.length))
    (e30 : g 30 = BitVec.ofNat 64 kk) (hv : ElemsAt PairAt 16 st.data.dmem (reg m0 .rdi) (pre ++ cur)) :
    ElemsAt PairAt 16 st'.data.dmem (reg m0 .rdi) (pre ++ swapL cur 0 kk) := by
  set A := fnC s eq zero with hAdef
  set E := A.envAt k g st.data with hE
  set w := reg m0 .rdi with hw'
  set P0 := pre.length with hP0
  have hlb := len_bound hpre
  have hend : w.toNat + 16 * xs.length < 2 ^ 64 := slice_end hpre.1.1
  have e : ∀ a b, a = b → w + BitVec.ofNat 64 a = w + BitVec.ofNat 64 b := fun a b h => by rw [h]
  have ad : ∀ a, a ≤ 16 * xs.length → (w + BitVec.ofNat 64 a).toNat = w.toNat + a :=
    fun a h => toNat_add_ofNat _ _ (by omega)
  obtain ⟨r1, r2⟩ := fn_regs hA e30 (by omega)
  rw [e20] at r1 r2
  have r2' : zero = false → E.regions[2]? = some (w + BitVec.ofNat 64 (16 * (P0 + kk)), 16) := fun h => by
    rw [r2 h, off, addr_add, Nat.mul_add]
  have hf : ∀ t < 16, (if zero then findWrite 1 t Sy.mem == some (.load 1 (8 * (t / 8)) 8, t % 8)
      else findWrite 1 t Sy.mem == some (.load 2 (8 * (t / 8)) 8, t % 8) &&
        findWrite 2 t Sy.mem == some (.load 1 (8 * (t / 8)) 8, t % 8)) = true := fun t ht =>
    List.all_eq_true.mp hW t (List.mem_range.2 ht)
  have hso := hm.sameOutside_within hA.wf hw
  have hmem0 : E.mem0 = st.data.dmem := rfl
  have hmap1 := hA.wf.mapped _ _ _ r1
  -- the bytes kept
  have hkeep : ∀ a, a < 16 * xs.length → ¬(16 * P0 ≤ a ∧ a < 16 * P0 + 16) →
      (zero = false → ¬(16 * (P0 + kk) ≤ a ∧ a < 16 * (P0 + kk) + 16)) →
      st'.data.dmem.get? (w + BitVec.ofNat 64 a) = st.data.dmem.get? (w + BitVec.ofNat 64 a) := by
    intro a ha h1 h2'
    refine hso _ fun ⟨q, hq, bq, nq, hb, hq1, hq2⟩ => ?_
    rw [limOf_fnC] at hq
    have aa := ad a (by omega)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl) | hq
    · have hfr : Qs.Fr s.F m0 (w + BitVec.ofNat 64 a) :=
        fr_of hpre hS hA (by rw [fnC_rs]; rfl) rfl le_rfl hb hq1 hq2
      have hsl : Sl 16 xs m0 (w + BitVec.ofNat 64 a) := by
        unfold Sl; rw [← hw', inRange_iff (by omega), aa]; omega
      exact (sl_byte hpre hsl).2.2 (scratch_scratchRet' (fr_scratch hpre hS hfr))
    · rw [r1] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      simp only at hq1 hq2
      rw [off, ad (16 * P0) (by omega), aa] at hq1 hq2
      exact h1 ⟨by omega, by omega⟩
    · by_cases hz2 : zero = true
      · simp [hz2] at hq
      · have hz' : zero = false := by simpa using hz2
        simp only [hz', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hq
        subst hq
        rw [r2' hz'] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        simp only at hq1 hq2
        rw [ad (16 * (P0 + kk)) (by omega), aa] at hq1 hq2
        exact h2' hz' ⟨by omega, by omega⟩
  obtain ⟨hpv, hcur⟩ := ElemsAt.append.mp hv
  have hpre' : ElemsAt PairAt 16 st'.data.dmem w pre :=
    ElemsAt.of_eq pairAt_local hpv fun a ha => hkeep a (by omega) (fun h => by omega) (fun _ h => by omega)
  by_cases hz2 : zero = true
  · -- the count `0`: `v[0]` copied to itself
    have hk0 : kk = 0 := hz.mp hz2
    subst hk0
    rw [swapL_eq (by omega) (by omega)]
    simp only [List.set_getElem_self]
    refine ElemsAt.append.mpr ⟨hpre', ElemsAt.of_eq pairAt_local hcur fun a ha => ?_⟩
    rw [off, addr_add]
    by_cases ha16 : a < 16
    · have hc := copy_bytes hm.mem r1 r1 (o := 0) (o' := 0) (sz := 16) (by omega) (by omega) hmap1 (fun t ht => by
        have := hf t ht
        simp only [hz2, ↓reduceIte, beq_iff_eq] at this
        rw [Nat.zero_add, Nat.zero_add]; exact this) a ha16
      rw [Nat.zero_add] at hc
      rw [off, addr_add] at hc
      rw [hc, hmem0]
    · exact hkeep _ (by omega) (fun h => by omega) (fun h => absurd h (by simp [hz2]))
  · have hz' : zero = false := by simpa using hz2
    have hk1 : kk ≠ 0 := fun h => hz2 (hz.mpr h)
    have r2'' := r2' hz'
    have hmap2 := hA.wf.mapped _ _ _ r2''
    have hf' : ∀ t < 16, findWrite 1 t Sy.mem = some (.load 2 (8 * (t / 8)) 8, t % 8) ∧
        findWrite 2 t Sy.mem = some (.load 1 (8 * (t / 8)) 8, t % 8) := fun t ht => by
      have := hf t ht
      simp only [hz', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at this
      exact this
    have ab : ∀ j t, off w (16 * P0) + BitVec.ofNat 64 (16 * j + t) = w + BitVec.ofNat 64 (16 * (P0 + j) + t) :=
      fun j t => by rw [off, addr_add]; exact e _ _ (by ring)
    have r1' : E.regions[1]? = some (w + BitVec.ofNat 64 (16 * (P0 + 0)), 16) := by rw [r1, off]; rfl
    have hsw := ElemsAt.swap pairAt_moves (d' := st'.data.dmem) (i := 0) (j := kk) (by omega) hkl hcur
      (fun t ht => ?_) (fun t ht => ?_)
      (fun j hj hj0 hjk t ht => ?_)
    · rw [← swapL_eq (by omega) hkl] at hsw
      exact ElemsAt.append.mpr ⟨hpre', hsw⟩
    · have hc := copy_bytes hm.mem r1' r2'' (o := 0) (o' := 0) (sz := 16) (by omega) (by omega) hmap2
        (fun t ht => by rw [Nat.zero_add, Nat.zero_add]; exact (hf' t ht).1) t ht
      rw [ab, ab, ← addr_add, ← addr_add]
      simp only [Nat.zero_add] at hc
      rw [hc, hmem0]
    · have hc := copy_bytes hm.mem r2'' r1' (o := 0) (o' := 0) (sz := 16) (by omega) (by omega) hmap1
        (fun t ht => by rw [Nat.zero_add, Nat.zero_add]; exact (hf' t ht).2) t ht
      rw [ab, ab, ← addr_add, ← addr_add]
      simp only [Nat.zero_add] at hc
      rw [hc, hmem0]
    · rw [ab]
      exact hkeep _ (by
        have := Nat.mul_le_mul_left 16 (show P0 + j + 1 ≤ xs.length by omega); rw [Nat.mul_succ] at this; omega)
        (fun h => by omega) (fun _ h => by omega)

end


/-! ## The equal partition's end -/

section
variable [Kraken.Labels] {E : Env}

/-- The right part's start, `v + 16 (k + 1)`. -/
theorem ev_vR {kk : Nat} (e30 : E.vars 30 = BitVec.ofNat 64 kk) (hk : 16 * (kk + 1) < 2 ^ 64) :
    vR.eval E = E.vars 20 + BitVec.ofNat 64 (16 * (kk + 1)) := by
  show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (E.vars 30) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 4)) (E.vars 20) = _
  have h1 : BinOp.apply .add .W64 (E.vars 30) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (kk + 1) := by
    simp only [BinOp.apply, low_W64, ext_W64]; rw [e30, BitVec.ofNat_add]
  rw [h1, shl4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BinOp.apply, low_W64, ext_W64]
  exact BitVec.add_comm _ _

/-- The right part's length, `n - (k + 1)`. -/
theorem ev_nR {kk n : Nat} (e30 : E.vars 30 = BitVec.ofNat 64 kk) (e21 : E.vars 21 = BitVec.ofNat 64 n)
    (hk : kk + 1 ≤ n) (hn : n < 2 ^ 64) : nR.eval E = BitVec.ofNat 64 (n - (kk + 1)) := by
  show BinOp.apply .sub .W64 (E.vars 21) (BinOp.apply .add .W64 (E.vars 30) (BitVec.ofNat 64 1)) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [e30, e21, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  have hw : 2 ^ Width.W64.bits = 2 ^ 64 := rfl
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hw]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : kk + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n - (kk + 1) < 2 ^ 64)]
  omega

theorem ev_lt33 {x : Sym} {n : Nat} (hx : x.eval E = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (lt33 x).eval E = decide (n < 33) := by
  show CmpOp.apply .ult .W64 (x.eval E) (BitVec.ofNat 64 33) = _
  rw [Coarsen.ult64, hx, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

end

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData} {s : Shape}
  {g : Nat → BitVec 64} {st : MachineState}

/-- `fs`' or `fe`'s writes: the frame and its regions, inside the slice. -/
theorem fn_lim {Le : T → T → Prop} (hpre : Pre Le rt S L σ xs m0) {eq zero : Bool} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtK s k S σ xs m0 (fnC s eq zero) P g st) {pre : List T} {n kk : Nat}
    (hlen : pre.length + n = xs.length) (hkn : kk < n) (e20 : g 20 = off (reg m0 .rdi) (16 * pre.length))
    (e30 : g 30 = BitVec.ofNat 64 kk) :
    LimOk 16 s.F xs m0 (fnC s eq zero) g (limOf (fnC s eq zero)) := fun q hq => by
  have hlb := len_bound hpre
  obtain ⟨r1, r2⟩ := fn_regs hA e30 (by omega)
  rw [limOf_fnC] at hq
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (rfl | rfl) | hq
  · exact .inl ⟨rfl, le_rfl⟩
  · exact .inr ⟨_, _, r1, le_rfl, ⟨16 * pre.length, by omega, by rw [e20]⟩⟩
  · by_cases hz : zero = true
    · simp [hz] at hq
    · have hz' : zero = false := by simpa using hz
      simp only [hz', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hq
      subst hq
      exact .inr ⟨_, _, r2 hz', le_rfl, ⟨16 * pre.length + 16 * kk, by omega, by rw [e20, off, addr_add]⟩⟩

/-- Where the loop goes back: its head, on fewer than `n0` elements, or the small sort. -/
def Back (s : Shape) (Le : T → T → Prop) (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List T)
    (m0 : MachineData) (k n0 : Nat) (st : MachineState) : Prop :=
  (∃ g, AtK s k S σ xs m0 (lp s) (PLp PairAt 16 Le rt S L σ xs m0) g st ∧ (g 21).toNat < n0) ∨
    ∃ g, AtK s k S σ xs m0 (ss s) (PSs Le rt S σ xs m0) g st

/-- **After the equal partition**: its left part done, the loop on the right part, without an ancestor pivot. -/
theorem fe_step (C : Code s) (hs : FrameOk s) (hpre : Pre C.Le rt S L σ xs m0) (hS : s.F ≤ S)
    (hp : Placed C.code k) {zero : Bool}
    (hA : AtK s k S σ xs m0 (fnC s true zero) (PFn C rt S L σ xs m0 true zero) g st) :
    Eventually (step1 Host.exe) (Back s C.Le rt S L σ xs m0 k (g 21).toNat) st := by
  obtain ⟨σc, pre, p, ys, M', kk, hP, hMp, hsplit, e30, hkl, hz⟩ := hA.p
  obtain ⟨lv, hw, hall⟩ := C.wFe zero
  set A := fnC s true zero with hAdef
  set E := A.envAt k g st.data with hE
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen : pre.length + (ys.length + 1) = xs.length := by simpa using hP.perm.length_eq
  have hML : M'.length = ys.length := hMp.length_eq
  have e21 : g 21 = BitVec.ofNat 64 (ys.length + 1) := hP.n
  have hA0 : A.rs[0]? = some (17, s.F + 8) := by rw [hAdef, fnC_rs]; rfl
  have hAd : ∀ q ∈ A.dirty, q = (0, 0, s.F) := fun q hq => by
    have : A.dirty = frD s := by rw [hAdef]; rfl
    rw [this] at hq; exact List.mem_singleton.mp hq
  have hl := fn_lim hpre hA (n := ys.length + 1) (by omega) (by omega) hP.v e30
  -- the model: the pivot to the count
  obtain ⟨hVp, hVs, hLq, hRq⟩ := pivot_split (p := p) (by omega : kk ≤ M'.length) hsplit
  set V := swapL (p :: M') 0 kk with hV
  set Lft := V.take kk with hLft
  set R := V.drop (kk + 1) with hR
  have hRl : R.length = ys.length - kk := by
    rw [hR, List.length_drop, hV, swapL_length]; simp [hML]
  have hcur : (p :: ys).Perm (Lft ++ p :: R) := by
    rw [← hVs]; exact ((hVp.trans (List.Perm.cons p hMp))).symm
  have hpp : C.Le p p := (C.le_total p p).elim id id
  have hlow := hP.low rfl
  have hdone : Model.Sort.Done C.Le (pre ++ Lft ++ [p]) R :=
    done_eq C.le_trans C.le_total hP.done (a := p) (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hpp
      · exact hlow y hy) hpp hcur (fun x hx => by have := hLq x hx; simpa [Qf] using this)
      (fun y hy => by have := hRq y hy; simpa [Qf] using this)
  have hLl : Lft.length = kk := by
    rw [hLft, List.length_take, hV, swapL_length]; simp; omega
  have hperm' : (pre ++ Lft ++ [p] ++ R).Perm xs := by
    have : pre ++ Lft ++ [p] ++ R = pre ++ V := by rw [hVs]; simp
    rw [this]
    exact ((List.Perm.append_left pre (hVp.trans (List.Perm.cons p hMp)))).trans hP.perm
  refine At2.walk hp hA (cuts := cuts s) (jt := C.jt) hw (allOf_of_forall fun lf hlf => ?_)
    (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold feOk at h
    cases hst : lf.stop with
    | «at» _ => trivial
    | _ => rw [hst] at h; exact absurd h (by simp)
  intro st' ⟨hm, hc, hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  unfold feOk at h
  cases hst : lf.stop with
  | «at» i =>
    rw [hst] at hpc h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hW, hbr⟩ := h
    -- the leaf's memory and runtime
    rcases hbr with ⟨⟨⟨⟨hi, hcd⟩, hok⟩, hσ⟩, hk22⟩ | ⟨⟨⟨⟨hi, hcd⟩, hok⟩, h20⟩, h21⟩ <;>
    · have hw' := ww_of_edgeOk2 hok
      have hmem := fn_mem C hpre hS hA hm hw' hW (pre := pre) (cur := p :: M') (by simp; omega) hz
        (by simp; omega) hP.v e30 hP.mem
      rw [← hV, hVs, show pre ++ (Lft ++ p :: R) = pre ++ Lft ++ [p] ++ R by simp] at hmem
      obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw' hl
      have vR' : vR.eval E = off (reg m0 .rdi) (16 * (pre ++ Lft ++ [p]).length) := by
        rw [ev_vR e30 (by omega)]
        show g 20 + _ = _
        rw [hP.v, off, addr_add]; simp [hLl]; ring_nf
      have nR' : nR.eval E = BitVec.ofNat 64 R.length := by
        rw [ev_nR e30 e21 (by omega) (by omega), hRl]; congr 1; omega
      have h33 := condB_eval hc hcd
      rw [ev_lt33 nR' (by omega)] at h33
      first
      | (subst hi
         have hge : 33 ≤ R.length := by simpa using h33
         refine .done _ (.inl ⟨_, to_lp hs hpre hS hA hA0 hAd hm hpc hok hl hσ (pre := pre ++ Lft ++ [p]) (cur := R)
           (by rw [hperm'.length_eq]) vR' nR' hge ?_, ?_⟩)
         · obtain ⟨⟨s20, s21, s22, s23⟩, -, -⟩ := σLp_eq hσ
           refine ⟨(Coarsen.df_leaf hm).trans hP.df, ?_, ?_, σc, pre ++ Lft ++ [p], R, hrtf hP.now, hmem, hperm', hdone,
             ?_, ?_, .inl ?_⟩
           · show 33 ≤ ((sv _ 21).eval E).toNat
             rw [s21, nR', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hge
           · obtain ⟨hL0, hL1, hL2⟩ := hP.lim
             show ((sv _ 22).eval E).toNat < 2 ^ 32 ∧ ((sv _ 22).eval E).toNat ≤ L
             rcases ev_keep22 (E := E) hk22 with h' | h'
             · rw [h', show (E.vars 22).toNat % 2 ^ 32 = (g 22).toNat from Nat.mod_eq_of_lt hL1]; omega
             · rw [h']; show (g 22).toNat < _ ∧ (g 22).toNat ≤ L; omega
           · show (sv _ 20).eval E = _; rw [s20]; exact vR'
           · show (sv _ 21).eval E = _; rw [s21]; exact nR'
           · show (sv _ 23).eval E = 0; rw [s23]; rfl
         · obtain ⟨⟨-, s21, -, -⟩, -, -⟩ := σLp_eq hσ
           show ((sv _ 21).eval E).toNat < (g 21).toNat
           rw [s21, nR', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), e21, BitVec.toNat_ofNat,
             Nat.mod_eq_of_lt (by omega)]
           omega)
      | (subst hi
         have hlt : R.length < 33 := by simpa using h33
         refine .done _ (.inr ⟨_, to_ss hs hpre hS hA hA0 hAd hm hpc hok hl ⟨(Coarsen.df_leaf hm).trans hP.df, ?_,
           σc, pre ++ Lft ++ [p], R, hrtf hP.now, hmem, hperm', hdone, ?_, ?_⟩⟩)
         · show ((sv _ 21).eval E).toNat < 33
           rw [h21, nR', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt
         · show (sv _ 20).eval E = _; rw [h20]; exact vR'
         · show (sv _ 21).eval E = _; rw [h21]; exact nR')
  | _ => rw [hst] at h; exact absurd h (by simp)

end

end

end ProverAsm.Bus.X64.Sort.QsK
