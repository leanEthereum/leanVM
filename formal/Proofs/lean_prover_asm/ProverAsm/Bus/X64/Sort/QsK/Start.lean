module

public import ProverAsm.Bus.X64.Sort.QsK.Turns

/-!
# The 16-byte quicksorts: a partition's start

`pl_mem`: the pivot `cur[i]` swaps to `v[0]` (the leaf's writes `plW`), the slice `pre ++ swapL cur 0 i`.
`pl_step`: from a partition's start (`pcOf`) to the unrolled loop's first turn, the partition of `ys`, the slice after
the pivot, begun (`cyc_init`), `v[1]` in the copy.
-/

namespace ProverAsm.Bus.X64.Sort.QsK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

theorem pc_rs (s : Shape) (i r : Nat) (o : Int) :
    (pc s i r o).rs = rs0 s ++ [(20, 32)] ++ (if r = 2 then [(29, 16)] else []) := rfl

/-- A partition's start's writable bytes. -/
theorem limOf_pc (s : Shape) (i r : Nat) (o : Int) :
    limOf (pc s i r o) = [(0, 0, s.F), (1, 0, 32)] ++ (if r = 2 then [(2, 0, 16)] else []) := by
  unfold limOf
  rw [pc_rs, show (pc s i r o).ro = [] from rfl]
  by_cases h : r = 2 <;> simp [h, rs0, List.zipIdx]

/-- A leaf of a partition's start, past its first test. -/
structure PlLeaf [Kraken.Labels] (s : Shape) (pw2 eq : Bool) (r : Nat) (o : Int) (lf : Leaf) : Prop where
  stop : lf.stop = .at (t1 s eq true).i
  cond : condB plC true lf = true
  ok : edgeOk2 (σOf (t1 s eq true) lf.S) (pcOf s eq r o) (t1 s eq true) 1 lf.S (limOf (pcOf s eq r o)) = true
  keeps : keeps (σOf (t1 s eq true) lf.S) [20, 21, 23, 24] = true
  k22 : keep22 (sv (σOf (t1 s eq true) lf.S) 22) = true
  s30 : sv (σOf (t1 s eq true) lf.S) 30 = .lit 0
  s31 : sv (σOf (t1 s eq true) lf.S) 31 = .bin .add .W64 (.bin .add .W64 (.var 20) (.lit 32)) (.lit (2 ^ 64 - 16))
  s44 : sv (σOf (t1 s eq true) lf.S) 44 = .bin .add .W64 (.var 20) (.lit 32)
  s32 : sv (σOf (t1 s eq true) lf.S) 32 =
    .bin .add .W64 (.lit (2 ^ 64 - 16)) (.bin .add .W64 (.var 20) (.bin .shl .W64 (.var 21) (.lit 4)))
  s38 : sv (σOf (t1 s eq true) lf.S) 38 = .bin .shl .W64 (.var 21) (.lit 4)
  s33 : sv (σOf (t1 s eq true) lf.S) 33 = .load r o.toNat 8
  s34 : pw2 = true → sv (σOf (t1 s eq true) lf.S) 34 = .load r (o.toNat + 8) 8
  s45 : sv (σOf (t1 s eq true) lf.S) 45 = .load 1 (if o = 16 then 0 else 16) 8
  s46 : sv (σOf (t1 s eq true) lf.S) 46 = .load 1 (if o = 16 then 8 else 24) 8
  w : plW r o.toNat lf.S.mem = true

theorem plOk_cases [Kraken.Labels] {s : Shape} {pw2 eq : Bool} {r : Nat} {o : Int} {lf : Leaf}
    (h : plOk s pw2 eq r o lf = true) :
    (condB plC false lf = true ∧ ∃ i, lf.stop = .at i) ∨ PlLeaf s pw2 eq r o lf := by
  unfold plOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  rcases h with ⟨h, ha⟩ | h
  · refine .inl ⟨h, ?_⟩
    cases hs : lf.stop <;> rw [hs] at ha <;> first | exact ⟨_, rfl⟩ | cases ha
  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
    exact .inr ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun hp => h12.resolve_left (by simp [hp]), h13, h14, h15⟩

/-- `v + 32` and `v + 16 n - 16`, from `v` (ghost 20) and `n` (ghost 21): the unrolled loop's end. -/
theorem ev_end16 [Kraken.Labels] {E : Env} {n : Nat} (h21 : E.vars 21 = BitVec.ofNat 64 n) (hn : 16 * n < 2 ^ 64)
    (h1 : 1 ≤ n) :
    (Sym.bin .add .W64 (.lit (2 ^ 64 - 16)) (.bin .add .W64 (.var 20) (.bin .shl .W64 (.var 21) (.lit 4)))).eval E =
      E.vars 20 + BitVec.ofNat 64 (16 * (n - 1)) := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 64 - 16))
    (BinOp.apply .add .W64 (E.vars 20) (BinOp.apply .shl .W64 (E.vars 21) (BitVec.ofNat 64 4))) = _
  rw [shl4, h21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show 16 * n = 16 * (n - 1) + 16 by omega, BitVec.ofNat_add,
    show ∀ a b c d : BitVec 64, a + (b + (c + d)) = b + c + (a + d) from fun _ _ _ _ => by ac_rfl,
    show BitVec.ofNat 64 (2 ^ 64 - 16) + BitVec.ofNat 64 16 = 0#64 by decide, BitVec.add_zero]

/-- `16 n`, from `n` (ghost 21). -/
theorem ev_n16 [Kraken.Labels] {E : Env} {n : Nat} (h21 : E.vars 21 = BitVec.ofNat 64 n) (hn : 16 * n < 2 ^ 64) :
    (Sym.bin .shl .W64 (.var 21) (.lit 4)).eval E = BitVec.ofNat 64 (16 * n) := by
  show BinOp.apply .shl .W64 (E.vars 21) (BitVec.ofNat 64 4) = _
  rw [shl4, h21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- `v + 32 - 16`. -/
theorem ev_v16 [Kraken.Labels] {E : Env} :
    (Sym.bin .add .W64 (.bin .add .W64 (.var 20) (.lit 32)) (.lit (2 ^ 64 - 16))).eval E =
      E.vars 20 + BitVec.ofNat 64 16 := by
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (E.vars 20) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 (2 ^ 64 - 16)) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_assoc, show BitVec.ofNat 64 32 + BitVec.ofNat 64 (2 ^ 64 - 16) = BitVec.ofNat 64 16 by decide]

/-- The partition's start's test: from `4` elements, `v + 32 < v + 16 n - 16`. -/
theorem ev_plC [Kraken.Labels] {E : Env} {n : Nat} (h21 : E.vars 21 = BitVec.ofNat 64 n)
    (hb : (E.vars 20).toNat + 16 * n < 2 ^ 64) (h3 : 4 ≤ n) : plC.eval E = true := by
  show CmpOp.apply .ult .W64 ((Sym.bin .add .W64 (.var 20) (.lit 32)).eval E) (Sym.eval E (.bin .add .W64
    (.lit (2 ^ 64 - 16)) (.bin .add .W64 (.var 20) (.bin .shl .W64 (.var 21) (.lit 4))))) = true
  rw [ev_end16 h21 (by omega) (by omega), ev_add, Coarsen.ult64]
  show decide ((E.vars 20 + BitVec.ofNat 64 32).toNat < _) = true
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  simp only [decide_eq_true_eq]
  omega

section
variable [Host] {Le : T → T → Prop} {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {s : Shape} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **The pivot to `v[0]`**: the pivot `cur[i]` at `PosK r o i`, the leaf's writes `plW`; the slice
`pre ++ swapL cur 0 i`. -/
theorem pl_mem (hpre : Pre Le rt S L σ xs m0) (hS : s.F ≤ S) {i0 r : Nat} {o : Int}
    (hA : AtK s k S σ xs m0 (pc s i0 r o) P g st) {Sy : SState}
    (hm : Match ((pc s i0 r o).envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (limOf (pc s i0 r o)) = true) (hW : plW r o.toNat Sy.mem = true)
    {pre cur : List T} {i : Nat} (hpos : PosK r o i) (hi : i < cur.length) (h2 : 2 ≤ cur.length)
    (hlen : pre.length + cur.length = xs.length) (e20 : g 20 = off (reg m0 .rdi) (16 * pre.length))
    (e29 : r = 2 → g 29 = g 20 + BitVec.ofNat 64 (16 * i))
    (hv : ElemsAt PairAt 16 st.data.dmem (reg m0 .rdi) (pre ++ cur)) :
    ElemsAt PairAt 16 st'.data.dmem (reg m0 .rdi) (pre ++ swapL cur 0 i) := by
  set A := pc s i0 r o with hAdef
  set E := A.envAt k g st.data with hE
  set w := reg m0 .rdi with hw'
  set P0 := pre.length with hP0
  have hlb := len_bound hpre
  have hend : w.toNat + 16 * xs.length < 2 ^ 64 := slice_end hpre.1.1
  have e : ∀ a b, a = b → w + BitVec.ofNat 64 a = w + BitVec.ofNat 64 b := fun a b h => by rw [h]
  have ad : ∀ a, a ≤ 16 * xs.length → (w + BitVec.ofNat 64 a).toNat = w.toNat + a :=
    fun a h => toNat_add_ofNat _ _ (by omega)
  have r1 : E.regions[1]? = some (w + BitVec.ofNat 64 (16 * P0), 32) := by
    show (A.regions g)[1]? = _; rw [Cut.regions_get, pc_rs]; simp [rs0, e20, off]
  have r2 : r = 2 → E.regions[2]? = some (w + BitVec.ofNat 64 (16 * (P0 + i)), 16) := fun h => by
    show (A.regions g)[2]? = _
    rw [Cut.regions_get, pc_rs, ite_eq_left h]
    simp only [rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some]
    rw [e29 h, e20, off, addr_add, Nat.mul_add]
  have hf : ∀ t < 16, findWrite 1 t Sy.mem = some (.load r (o.toNat + 8 * (t / 8)) 8, t % 8) ∧
      (r = 1 ∧ o.toNat = 0 ∨ findWrite r (o.toNat + t) Sy.mem = some (.load 1 (8 * (t / 8)) 8, t % 8)) ∧
      (r = 1 ∧ o.toNat = 16 ∨ findWrite 1 (16 + t) Sy.mem = none) := fun t ht => by
    have := List.all_eq_true.mp hW t (List.mem_range.2 ht)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  -- the pivot's region
  have hpr : ∃ b n, E.regions[r]? = some (b, n) ∧ o.toNat + 16 ≤ n ∧
      b + BitVec.ofNat 64 o.toNat = w + BitVec.ofNat 64 (16 * (P0 + i)) := by
    rcases hpos with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, hi1⟩
    · exact ⟨_, _, r2 rfl, by simp, by simp⟩
    · refine ⟨_, _, r1, by omega, ?_⟩
      rw [addr_add]; exact e _ _ (by omega)
  obtain ⟨b, n, hrb, hon, hbo⟩ := hpr
  have hmapr := hA.wf.mapped _ _ _ hrb
  have hmap1 := hA.wf.mapped _ _ _ r1
  -- the bytes kept
  have hso := hm.sameOutside_within hA.wf hw
  have hkeep : ∀ a, a < 16 * xs.length → ¬(16 * P0 ≤ a ∧ a < 16 * P0 + 32) →
      (r = 2 → ¬(16 * (P0 + i) ≤ a ∧ a < 16 * (P0 + i) + 16)) →
      st'.data.dmem.get? (w + BitVec.ofNat 64 a) = st.data.dmem.get? (w + BitVec.ofNat 64 a) := by
    intro a ha h1 h2'
    refine hso _ fun ⟨q, hq, bq, nq, hb, hq1, hq2⟩ => ?_
    rw [limOf_pc] at hq
    have aa := ad a (by omega)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl) | hq
    · have hfr : Qs.Fr s.F m0 (w + BitVec.ofNat 64 a) := fr_of hpre hS hA rfl rfl le_rfl hb hq1 hq2
      have hsl : Sl 16 xs m0 (w + BitVec.ofNat 64 a) := by
        unfold Sl; rw [← hw', inRange_iff (by omega), aa]; omega
      exact (sl_byte hpre hsl).2.2 (scratch_scratchRet' (fr_scratch hpre hS hfr))
    · rw [r1] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      simp only at hq1 hq2
      rw [ad (16 * P0) (by omega), aa] at hq1 hq2
      exact h1 ⟨by omega, by omega⟩
    · by_cases hr2 : r = 2
      · rw [ite_eq_left hr2, List.mem_singleton] at hq
        subst hq
        rw [r2 hr2] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        simp only at hq1 hq2
        rw [ad (16 * (P0 + i)) (by omega), aa] at hq1 hq2
        exact h2' hr2 ⟨by omega, by omega⟩
      · rw [ite_eq_right hr2] at hq; simp at hq
  have hcur := (ElemsAt.append.mp hv).2
  rw [show off w (16 * pre.length) = w + BitVec.ofNat 64 (16 * P0) from rfl] at hcur
  have ab : ∀ j t, w + BitVec.ofNat 64 (16 * P0) + BitVec.ofNat 64 (16 * j + t) =
      w + BitVec.ofNat 64 (16 * (P0 + j) + t) := fun j t => by rw [addr_add]; exact e _ _ (by ring)
  have hmem0 : E.mem0 = st.data.dmem := rfl
  -- `v[0]` takes the pivot
  have h0 : ∀ t < 16, st'.data.dmem.get? (w + BitVec.ofNat 64 (16 * P0) + BitVec.ofNat 64 (16 * 0 + t)) =
      st.data.dmem.get? (w + BitVec.ofNat 64 (16 * P0) + BitVec.ofNat 64 (16 * i + t)) := fun t ht => by
    have := copy_bytes hm.mem r1 hrb (o := 0) (o' := o.toNat) (sz := 16) (by omega) hon hmapr
      (fun t ht => by rw [Nat.zero_add]; exact (hf t ht).1) t ht
    rw [Nat.zero_add] at this
    rw [Nat.mul_zero, Nat.zero_add, this, hmem0, ← addr_add, hbo, ab, addr_add]
  have hswap := ElemsAt.swap pairAt_moves (i := 0) (j := i) (by omega) hi hcur h0 (fun t ht => ?_)
    (fun j hj hj0 hji t ht => ?_)
  · rw [← swapL_eq (by omega) hi] at hswap
    refine ElemsAt.append.mpr ⟨ElemsAt.of_eq pairAt_local (ElemsAt.append.mp hv).1 fun a ha => ?_, ?_⟩
    · exact hkeep a (by omega) (fun h => by omega) (fun _ h => by omega)
    · exact hswap
  · -- the pivot's place takes `v[0]`
    by_cases hi0 : i = 0
    · subst hi0; exact h0 t ht
    · have hro : ¬(r = 1 ∧ o.toNat = 0) := fun ⟨h1, ho⟩ => by
        rcases hpos with ⟨h, -, -⟩ | ⟨-, ho', -⟩
        · omega
        · omega
      have := copy_bytes hm.mem hrb r1 (o := o.toNat) (o' := 0) (sz := 16) hon (by omega) hmap1
        (fun t ht => by rw [Nat.zero_add]; exact (hf t ht).2.1.resolve_left hro) t ht
      rw [Nat.zero_add] at this
      rw [ab i t, ← addr_add, ← hbo, addr_add, this, hmem0, Nat.mul_zero, Nat.zero_add]
  · -- the others
    have hjl : j < cur.length := hj
    by_cases hj1 : j = 1
    · subst hj1
      have hnone : findWrite 1 (16 + t) Sy.mem = none := by
        rcases (hf t ht).2.2 with ⟨rfl, ho⟩ | h
        · rcases hpos with ⟨h, -, -⟩ | ⟨-, ho', -⟩
          · cases h
          · exact absurd (show i = 1 by omega) (Ne.symm hji)
        · exact h
      have hb := hm.mem 1 _ _ r1 (16 + t) (by omega)
      unfold memByte at hb
      rw [hnone] at hb
      rw [ab, show 16 * (P0 + 1) + t = 16 * P0 + (16 + t) by ring, ← addr_add]
      exact hb
    · rw [ab]
      exact hkeep _ (by
        have := Nat.mul_le_mul_left 16 (show P0 + j + 1 ≤ xs.length by omega); rw [Nat.mul_succ] at this; omega)
        (fun h => by omega) (fun _ h => by
          have : j ≠ i := hji
          omega)


omit [Host] in
/-- The list after the swap of the pivot to the front: the pivot, then `ys`. -/
theorem swapL_front {cur : List T} {i : Nat} (hi : i < cur.length) :
    swapL cur 0 i = cur.getD i default :: (swapL cur 0 i).tail := by
  have hl : 0 < (swapL cur 0 i).length := by rw [swapL_length]; omega
  obtain ⟨a, t, ht⟩ : ∃ a t, swapL cur 0 i = a :: t := by
    cases h : swapL cur 0 i with
    | nil => rw [h] at hl; simp at hl
    | cons a t => exact ⟨a, t, rfl⟩
  rw [ht]
  have := swapL_getD (L := cur) (i := 0) (j := i) (by omega) hi 0
  rw [ht] at this
  simp only [List.getD_cons_zero] at this
  rw [this]
  by_cases h0 : 0 = i
  · subst h0; simp
  · simp [h0]

omit [Host] in
/-- `ys[0]` after the swap: `cur[1]`, or `cur[0]` when the pivot was `cur[1]`. -/
theorem swapL_one {cur : List T} {i : Nat} (hi : i < cur.length) (h2 : 2 ≤ cur.length) :
    (swapL cur 0 i).tail.getD 0 default = cur.getD (if i = 1 then 0 else 1) default := by
  have := swapL_getD (L := cur) (i := 0) (j := i) (by omega) hi 1
  rw [swapL_front hi] at this
  simp only [List.getD_cons_succ] at this
  rw [this]
  by_cases h1 : i = 1
  · subst h1; simp
  · rw [ite_eq_right (Ne.symm h1), ite_eq_right (by omega), ite_eq_right h1]

/-- **A partition's start**: the pivot to `v[0]`, the partition of `ys`, the slice after it, begun, at the unrolled
loop's first turn. -/
theorem pl_step (C : Code s) (hs : FrameOk s) (hpre : Pre C.Le rt S L σ xs m0) (hS : s.F ≤ S)
    (hp : Placed C.code k) {eq : Bool} {r : Nat} {o : Int} (hro : (r, o) ∈ [((1 : Nat), (0 : Int)), (1, 16), (2, 0)])
    (hA : AtK s k S σ xs m0 (pcOf s eq r o) (PPc C.Le rt S L σ xs m0 eq r o) g st) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g' μ, AtK s k S σ xs m0 (turnCut s eq 0 true) (PT C rt S L σ xs m0 eq 0 true μ) g' st ∧
        g' 21 = g 21) st := by
  obtain ⟨hdf, h33, ⟨hL0, hL1, hL2⟩, σc, pre, cur, i, hrt, ⟨hv, hperm, hdone, e20, e21, hanc⟩, hi, e24, hpos, hle⟩ :=
    hA.p
  obtain ⟨lv, hw, hall⟩ := C.wPc eq r o hro
  set A := pcOf s eq r o with hAdef
  set E := A.envAt k g st.data with hE
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen : pre.length + cur.length = xs.length := by simpa using hperm.length_eq
  have hc : 33 ≤ cur.length := by
    rw [e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h33; exact h33
  have t20 : (g 20).toNat = (reg m0 .rdi).toNat + 16 * pre.length := by
    rw [e20, off, toNat_add_ofNat _ _ (by omega)]
  have hb20 : (g 20).toNat + 16 * cur.length < 2 ^ 64 := by rw [t20]; omega
  have hr : r = 1 ∨ r = 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hro; omega
  have hA0 : A.rs[0]? = some (17, s.F + 8) := by rw [hAdef, pcOf, pc_rs]; rfl
  have hAd : ∀ q ∈ A.dirty, q = (0, 0, s.F) := fun q h => List.mem_singleton.mp h
  -- the pivot's address
  have e29 : r = 2 → g 29 = g 20 + BitVec.ofNat 64 (16 * i) := fun h2 => by
    have hl : A.S.aliases.lookup pvA = some (r, o) := by
      show A.aliases.lookup _ = _
      subst h2
      simp [hAdef, pcOf, pc, List.lookup, pvA, bin_ne_var]
    have h := hA.m.aliases _ _ _ hl
    have r2 : E.regions[2]? = some (g 29, 16) := by
      show (A.regions g)[2]? = _; rw [Cut.regions_get, hAdef, pcOf, pc_rs, ite_eq_left h2]; rfl
    subst h2
    rcases hpos with ⟨-, rfl, -⟩ | ⟨h, -, -⟩
    · rw [Env.base_eq r2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h
      rw [← h, pvA, ev_add]; show g 20 + g 24 = _; rw [e24]
    · cases h
  -- the pivot's region
  have hpr : ∃ b n, E.regions[r]? = some (b, n) ∧ b + BitVec.ofNat 64 o.toNat = g 20 + BitVec.ofNat 64 (16 * i) := by
    rcases hpos with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · refine ⟨g 29, 16, ?_, by rw [e29 rfl]; simp⟩
      show (A.regions g)[2]? = _; rw [Cut.regions_get, hAdef, pcOf, pc_rs, ite_eq_left rfl]; rfl
    · refine ⟨g 20, 32, ?_, by rw [show (16 * (i : Int)).toNat = 16 * i by omega]⟩
      show (A.regions g)[1]? = _; rw [Cut.regions_get, hAdef, pcOf, pc_rs]; rfl
  obtain ⟨bp, np, hrp, hbp⟩ := hpr
  have hpx : PairAt st.data.dmem (g 20 + BitVec.ofNat 64 (16 * i)) (cur.getD i default) := by
    have := (ElemsAt.append.mp hv).2 i hi
    rw [getD_eq hi, e20]; exact this
  rw [← hbp] at hpx
  refine At2.walk hp hA (cuts := cuts s) (jt := C.jt) hw (allOf_of_forall fun lf hlf => ?_)
    (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    rcases plOk_cases h with ⟨-, i, hi⟩ | h
    · rw [hi]; trivial
    · rw [h.stop]; trivial
  intro st' ⟨hm, hc', hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  rcases plOk_cases h with ⟨h, -⟩ | h
  · -- fewer than `4` elements: not here
    have := condB_eval hc' h
    rw [ev_plC (n := cur.length) e21 hb20 (by omega)] at this
    cases this
  rw [h.stop] at hpc
  set p := cur.getD i default with hpd
  set ys := (swapL cur 0 i).tail with hys
  have hsL : swapL cur 0 i = p :: ys := swapL_front hi
  have hyl : ys.length + 1 = cur.length := by
    have := congrArg List.length hsL; rw [swapL_length] at this; simp at this; omega
  have hsw : (p :: ys).Perm cur := hsL ▸ swapL_perm (by omega) hi
  set g' := gOf (σOf (t1 s eq true) lf.S) E with hg'
  have kp := fun j (hj : j ∈ [20, 21, 23, 24]) => keeps_eq (E := E) h.keeps hj
  have g20 : g' 20 = g 20 := kp 20 (by simp)
  have g21 : g' 21 = g 21 := kp 21 (by simp)
  have g23 : g' 23 = g 23 := kp 23 (by simp)
  have hw' := ww_of_edgeOk2 h.ok
  have hl : LimOk 16 s.F xs m0 A g (limOf A) := fun q hq => by
    rw [hAdef, pcOf, limOf_pc] at hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl) | hq
    · exact .inl ⟨rfl, le_rfl⟩
    · refine .inr ⟨g 20, 32, (by show (A.regions g)[1]? = _; rw [Cut.regions_get, hAdef, pcOf, pc_rs]; rfl), le_rfl,
        ⟨16 * pre.length, by omega, by rw [e20]⟩⟩
    · by_cases h2 : r = 2
      · rw [ite_eq_left h2, List.mem_singleton] at hq
        subst hq
        have hi2 : 2 ≤ i := by rcases hpos with ⟨-, -, h⟩ | ⟨h', -, -⟩ <;> omega
        refine .inr ⟨g 29, 16, (by show (A.regions g)[2]? = _; rw [Cut.regions_get, hAdef, pcOf, pc_rs, ite_eq_left h2]; rfl),
          le_rfl, ⟨16 * pre.length + 16 * i, by omega, by rw [e29 h2, e20, off, addr_add]⟩⟩
      · rw [ite_eq_right h2] at hq; simp at hq
  obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw' hl
  have hmem := pl_mem hpre hS hA hm hw' h.w hpos hi (by omega) hlen e20 e29 hv
  rw [hsL] at hmem
  -- the pivot's and the copy's words
  have hpb : p.1 < 2 ^ 64 ∧ p.2 < 2 ^ 64 := ⟨hpx.1.1, hpx.2.1⟩
  have g33 : g' 33 = BitVec.ofNat 64 p.1 := by
    show (sv _ 33).eval E = _; rw [h.s33]; exact Coarsen.load_usize hrp hpx.1
  have g34 : C.pw2 = true → g' 34 = BitVec.ofNat 64 p.2 := fun hp2 => by
    show (sv _ 34).eval E = _; rw [h.s34 hp2]
    exact Coarsen.load_usize hrp (by have := hpx.2; rwa [off, addr_add] at this)
  have hcopy : ((g' 45).toNat, (g' 46).toNat) = ys.getD 0 default := by
    rw [hys, swapL_one hi (by omega)]
    set j := if i = 1 then 0 else 1 with hj
    have hjl : j < cur.length := by rw [hj]; split <;> omega
    have hx := (ElemsAt.append.mp hv).2 j hjl
    rw [← getD_eq hjl] at hx
    have r1 : E.regions[1]? = some (g 20, 32) := by
      show (A.regions g)[1]? = _; rw [Cut.regions_get, hAdef, pcOf, pc_rs]; rfl
    have ho : (if o = 16 then (0 : Nat) else 16) = 16 * j := by
      rw [hj]
      rcases hpos with ⟨rfl, rfl, h2⟩ | ⟨rfl, rfl, h1⟩
      · simp; omega
      · by_cases h1' : i = 1
        · simp [h1']
        · simp [h1']
    have ho8 : (if o = 16 then (8 : Nat) else 24) = 16 * j + 8 := by
      rw [show (if o = 16 then (8 : Nat) else 24) = (if o = 16 then (0 : Nat) else 16) + 8 by split <;> rfl, ho]
    rw [← e20] at hx
    show (((sv _ 45).eval E).toNat, ((sv _ 46).eval E).toNat) = _
    rw [h.s45, h.s46, ho, ho8]
    rw [show Sym.eval E (.load 1 (16 * j) 8) = BitVec.ofNat 64 (cur.getD j default).1 from
        Coarsen.load_usize r1 hx.1,
      show Sym.eval E (.load 1 (16 * j + 8) 8) = BitVec.ofNat 64 (cur.getD j default).2 from
        Coarsen.load_usize r1 (by have := hx.2; rwa [off, addr_add] at this),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.1.1, Nat.mod_eq_of_lt hx.2.1]
  have g22 : (g' 22).toNat < 2 ^ 32 ∧ (g' 22).toNat ≤ L - 1 := by
    show ((sv _ 22).eval E).toNat < _ ∧ ((sv _ 22).eval E).toNat ≤ _
    rcases ev_keep22 (E := E) h.k22 with h' | h'
    · rw [h', show (E.vars 22).toNat % 2 ^ 32 = (g 22).toNat from Nat.mod_eq_of_lt hL1]; exact ⟨hL1, hL2⟩
    · rw [h']; exact ⟨hL1, hL2⟩
  have hT : TurnSt C rt S L σ xs m0 eq 0 g' st'.data σc pre p ys ys 0 0 := by
    refine ⟨⟨hrtf hrt, (Coarsen.df_leaf hm).trans hdf, ⟨hL0, g22⟩, hmem, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩,
      cyc_init _ (by omega), ⟨g33, g34⟩, hcopy, ?_, ?_, fun _ => ⟨?_, ?_⟩, fun h => absurd h (by omega),
      fun _ => by omega, fun h => by omega, fun h => absurd h (by omega)⟩
    · exact (List.Perm.append_left pre hsw).trans hperm
    · exact ⟨hdone.1, fun x hx y hy => hdone.2 x hx y (hsw.subset hy)⟩
    · rw [g23]
      rcases hanc with h0 | ⟨h1, h2, h3, q, hq, hq'⟩ | h2
      · exact .inl h0
      · exact .inr (.inl ⟨h1, h2, h3, q, hq, fun y hy => hq' y (hsw.subset hy)⟩)
      · exact .inr (.inr h2)
    · intro he y hy
      exact hle he y (hsw.subset (List.mem_cons_of_mem _ hy))
    · rw [g20]; exact e20
    · rw [g21, e21, ← hyl]
    · show (sv _ 31).eval E = g' 20 + _
      rw [h.s31, ev_v16, g20]; rfl
    · show (sv _ 30).eval E = _
      rw [h.s30]; rfl
    · show (sv _ 32).eval E = g' 20 + _
      rw [h.s32, ev_end16 e21 (by omega) (by omega), g20, ← hyl, Nat.add_sub_cancel]
      rfl
    · show (sv _ 38).eval E = _
      rw [h.s38, ev_n16 e21 (by omega), hyl]
  refine .done _ ⟨_, _, to_turn C hs hpre hS hA hA0 hAd hm (κ := 0) (same := true) (by omega) hpc h.ok hl hT
    (by simp) (fun _ => ?_) (fun h => nomatch h) (fun h => absurd h (by omega)) (fun h => absurd h (by omega)), g21⟩
  show (sv _ 44).eval E = (sv _ 31).eval E + _
  rw [h.s44, h.s31, ev_v16, ev_add]
  show g 20 + BitVec.ofNat 64 32 = g 20 + BitVec.ofNat 64 16 + BitVec.ofInt 64 16
  rw [BitVec.add_assoc]; rfl

end

end

end ProverAsm.Bus.X64.Sort.QsK
