module

public import ProverAsm.Bus.X64.Sort.QsK.Part

/-!
# The 16-byte quicksorts: a turn of the partition

`turn_mem`: a turn's leaf, its writes `turnW`, takes the slice `pre ++ p :: M` to `pre ++ p :: cyc M k gi x`, `x` the
next element `M[gi + 1]` or, at the last turn, the copy `ys[0]`.
-/

namespace ProverAsm.Bus.X64.Sort.QsK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

/-- A turn's cut's writable bytes: the frame, region 1, region 2 unless the count is at the gap. -/
theorem limOf_turnCut (s : Shape) (eq : Bool) (κ : Nat) (same : Bool) (hκ : κ ≤ 3) :
    limOf (turnCut s eq κ same) =
      [(0, 0, s.F), (1, 0, if κ = 3 then 16 else 32)] ++ (if same then [] else [(2, 0, 16)]) := by
  have hro : (turnCut s eq κ same).ro = [] := by
    obtain rfl | rfl | rfl | rfl : κ = 0 ∨ κ = 1 ∨ κ = 2 ∨ κ = 3 := by omega
    all_goals cases eq <;> rfl
  unfold limOf
  rw [turnCut_rs s eq κ same hκ, hro]
  cases same <;> simp [rs0, List.zipIdx]

theorem bin_ne_var (op : BinOp) (w : Width) (a b : Sym) (j : Nat) : (Sym.bin op w a b == Sym.var j) = false := by
  rw [beq_eq_false_iff_ne]; exact fun h => nomatch h

/-- The count's element's alias at a turn's cut. -/
theorem turnCut_alias (s : Shape) (eq : Bool) (κ : Nat) (same : Bool) (hκ : κ ≤ 3) :
    (turnCut s eq κ same).S.aliases.lookup (leftOf (kOf s eq κ)) = some (if same then 1 else 2, (0 : Int)) := by
  show (turnCut s eq κ same).aliases.lookup _ = _
  obtain rfl | rfl | rfl | rfl : κ = 0 ∨ κ = 1 ∨ κ = 2 ∨ κ = 3 := by omega
  all_goals cases eq <;> cases same <;>
    simp [turnCut, t1, t2, tt, m1, m2, e1, e2, turn, tailE, tailC, kOf, k2Of, List.lookup, leftOf, bin_ne_var]

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData} {s : Shape}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

omit [Host] in
/-- An element of `M` in the slice `pre ++ p :: M`. -/
theorem elem_M {d : DataMem} {pre M : List T} {p : T} (h : ElemsAt PairAt 16 d (reg m0 .rdi) (pre ++ p :: M))
    {r : Nat} (hr : r < M.length) :
    PairAt d (reg m0 .rdi + BitVec.ofNat 64 (16 * (pre.length + 1 + r))) (M.getD r default) := by
  have := h (pre.length + 1 + r) (by simp; omega)
  rw [List.getElem_append_right (by omega)] at this
  simp only [show pre.length + 1 + r - pre.length = r + 1 by omega, List.getElem_cons_succ] at this
  rw [getD_eq hr]
  exact this

/-- **A turn's regions**: the gap (and the next element) at `gi`, the count's element at `kk`. -/
theorem turn_regs (C : Code s) (hpre : Pre C.Le rt S L σ xs m0) {eq : Bool} {κ : Nat} {same : Bool} (hκ : κ ≤ 3)
    (hA : AtK s k S σ xs m0 (turnCut s eq κ same) P g st) {σc : RtState} {pre : List T} {p : T} {ys M : List T}
    {gi kk : Nat} (hT : TurnSt C rt S L σ xs m0 eq κ g st.data σc pre p ys M gi kk) :
    ((turnCut s eq κ same).envAt k g st.data).regions[1]? =
        some (reg m0 .rdi + BitVec.ofNat 64 (16 * (pre.length + 1 + gi)), if κ = 3 then 16 else 32) ∧
      (same = false → ((turnCut s eq κ same).envAt k g st.data).regions[2]? =
        some (reg m0 .rdi + BitVec.ofNat 64 (16 * (pre.length + 1 + kk)), 16)) := by
  set A := turnCut s eq κ same with hAdef
  set E := A.envAt k g st.data with hE
  have hP := hT.part
  have hcy := hT.cyc
  have hlb := len_bound hpre
  have hlen : pre.length + (ys.length + 1) = xs.length := by simpa using hP.perm.length_eq
  have hgi : gi < ys.length := hcy.hg
  have hkg : kk ≤ gi := hcy.hk
  set P0 := pre.length + 1 with hP0
  set v := reg m0 .rdi with hv
  have e : ∀ a b, a = b → v + BitVec.ofNat 64 a = v + BitVec.ofNat 64 b := fun a b h => by rw [h]
  have a20 : g 20 = v + BitVec.ofNat 64 (16 * pre.length) := hP.v
  have hrs := turnCut_rs s eq κ same hκ
  have hk16 : 16 * kk < 2 ^ 64 := by omega
  refine ⟨?_, ?_⟩
  · show (A.regions g)[1]? = _
    rw [Cut.regions_get, hrs, ← show g 31 = v + BitVec.ofNat 64 (16 * (P0 + gi)) by
      rw [hT.gap, a20, addr_add]; exact e _ _ (by omega)]
    rfl
  have hgs : gs (kOf s eq κ) = true := by unfold kOf; split; exacts [C.hk2 eq, rfl]
  have hal := hA.m.aliases _ _ _ (turnCut_alias s eq κ same hκ)
  rw [ev_leftOf hgs hT.cnt hk16] at hal
  intro h2
  have r2 : E.regions[2]? = some (g 36, 16) := by
    show (A.regions g)[2]? = _; rw [Cut.regions_get, hrs, h2]; rfl
  rw [r2]
  have : g 36 = g 20 + BitVec.ofNat 64 (16 * (kk + 1)) := by
    have h := hal
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
    rw [Env.base_eq r2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h.symm
  rw [this, a20, addr_add, e _ _ (show 16 * pre.length + 16 * (kk + 1) = 16 * (P0 + kk) by omega)]

/-- **A turn's element**: the next, `M[gi + 1]`, or at the last turn the copy `ys[0]`; its words the turn's `xW`. -/
theorem turn_x (C : Code s) (hpre : Pre C.Le rt S L σ xs m0) {eq : Bool} {κ : Nat} {same : Bool} (hκ : κ ≤ 3)
    (hA : AtK s k S σ xs m0 (turnCut s eq κ same) P g st) {σc : RtState} {pre : List T} {p : T}
    {ys M : List T} {gi kk : Nat} (hT : TurnSt C rt S L σ xs m0 eq κ g st.data σc pre p ys M gi kk) :
    let x := if κ = 3 then ys.getD 0 default else M.getD (gi + 1) default
    (xW (decide (κ = 3)) 0).eval ((turnCut s eq κ same).envAt k g st.data) = BitVec.ofNat 64 x.1 ∧
      (xW (decide (κ = 3)) 1).eval ((turnCut s eq κ same).envAt k g st.data) = BitVec.ofNat 64 x.2 ∧
      x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64 := by
  intro x
  have hP := hT.part
  have hcy := hT.cyc
  have hlen : pre.length + (ys.length + 1) = xs.length := by simpa using hP.perm.length_eq
  have hML : M.length = ys.length := hcy.len
  have r1 := (turn_regs C hpre hκ hA hT).1
  by_cases h3 : κ = 3
  · have hc := hT.copy
    simp only [x, h3, ↓reduceIte, decide_true, xW]
    rw [← hc]
    exact ⟨show g 45 = _ by simp, show g 46 = _ by simp, BitVec.isLt _, BitVec.isLt _⟩
  · have hr : gi + 1 < M.length := by have := hT.room0; have := hT.room1; omega
    have hpx := elem_M hP.mem hr
    simp only [x, h3, ↓reduceIte, decide_false, xW]
    have b16 : reg m0 .rdi + BitVec.ofNat 64 (16 * (pre.length + 1 + (gi + 1))) =
        reg m0 .rdi + BitVec.ofNat 64 (16 * (pre.length + 1 + gi)) + BitVec.ofNat 64 16 := by
      rw [addr_add]; exact congrArg (reg m0 .rdi + BitVec.ofNat 64 ·) (by omega)
    rw [b16] at hpx
    refine ⟨Coarsen.load_usize r1 hpx.1, Coarsen.load_usize r1 ?_, hpx.1.1, hpx.2.1⟩
    have := hpx.2
    rwa [off, addr_add] at this

/-- **A turn's memory**: the slice `pre ++ p :: M` takes `x` (the next element, or the copy at the last turn) at the
count `kk` and the count's element at the gap `gi`; `x`'s words are the turn's `xW`. -/
theorem turn_mem (C : Code s) (hpre : Pre C.Le rt S L σ xs m0) (hS : s.F ≤ S) {eq : Bool} {κ : Nat} {same : Bool}
    (hκ : κ ≤ 3) (hA : AtK s k S σ xs m0 (turnCut s eq κ same) P g st) {σc : RtState} {pre : List T} {p : T}
    {ys M : List T} {gi kk : Nat} (hT : TurnSt C rt S L σ xs m0 eq κ g st.data σc pre p ys M gi kk)
    (hsame : same = true ↔ kk = gi) {Sy : SState} (hm : Match ((turnCut s eq κ same).envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (limOf (turnCut s eq κ same)) = true) (hW : turnW same (decide (κ = 3)) Sy.mem = true) :
    let x := if κ = 3 then ys.getD 0 default else M.getD (gi + 1) default
    (xW (decide (κ = 3)) 0).eval ((turnCut s eq κ same).envAt k g st.data) = BitVec.ofNat 64 x.1 ∧
      (xW (decide (κ = 3)) 1).eval ((turnCut s eq κ same).envAt k g st.data) = BitVec.ofNat 64 x.2 ∧
      x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64 ∧
      ElemsAt PairAt 16 st'.data.dmem (reg m0 .rdi) (pre ++ p :: cyc M kk gi x) := by
  intro x
  set A := turnCut s eq κ same with hAdef
  set E := A.envAt k g st.data with hE
  have hP := hT.part
  have hcy := hT.cyc
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen : pre.length + (ys.length + 1) = xs.length := by simpa using hP.perm.length_eq
  have hML : M.length = ys.length := hcy.len
  have hgi : gi < ys.length := hcy.hg
  have hkg : kk ≤ gi := hcy.hk
  set P0 := pre.length + 1 with hP0
  set v := reg m0 .rdi with hv
  have e : ∀ a b, a = b → v + BitVec.ofNat 64 a = v + BitVec.ofNat 64 b := fun a b h => by rw [h]
  -- addresses
  have a20 : g 20 = v + BitVec.ofNat 64 (16 * pre.length) := hP.v
  have ad : ∀ i, i ≤ 16 * xs.length → (v + BitVec.ofNat 64 i).toNat = v.toNat + i :=
    fun i hi => toNat_add_ofNat _ _ (by omega)
  have a31 : g 31 = v + BitVec.ofNat 64 (16 * (P0 + gi)) := by
    rw [hT.gap, a20, addr_add]; exact e _ _ (by omega)
  have hrs := turnCut_rs s eq κ same hκ
  set n1 := if κ = 3 then 16 else 32 with hn1
  have r1 : E.regions[1]? = some (g 31, n1) := by
    show (A.regions g)[1]? = _; rw [Cut.regions_get, hrs]; rfl
  have hn1' : n1 ≤ 16 * (ys.length - gi) := by
    have := hT.room0; have := hT.room1; have := hT.room3
    rw [hn1]; split <;> omega
  -- the count's element
  have hk16 : 16 * kk < 2 ^ 64 := by omega
  have a36 : same = false → E.regions[2]? = some (v + BitVec.ofNat 64 (16 * (P0 + kk)), 16) :=
    (turn_regs C hpre hκ hA hT).2
  have hkne : same = false → kk ≠ gi := fun h2 he => by rw [← hsame] at he; rw [he] at h2; cases h2
  have hmem0 : E.mem0 = st.data.dmem := rfl
  -- the old elements
  have hvM : ∀ r, r < M.length → PairAt st.data.dmem (v + BitVec.ofNat 64 (16 * (P0 + r))) (M.getD r default) :=
    fun r hr => by have := elem_M hP.mem hr; rwa [show pre.length + 1 + r = P0 + r from rfl] at this
  have hx : (xW (decide (κ = 3)) 0).eval E = BitVec.ofNat 64 x.1 ∧
      (xW (decide (κ = 3)) 1).eval E = BitVec.ofNat 64 x.2 ∧ x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64 :=
    turn_x C hpre hκ hA hT
  refine ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, ?_⟩
  -- the bytes written
  have hso := hm.sameOutside_within hA.wf hw
  have hlim := limOf_turnCut s eq κ same hκ
  have hf : ∀ t < 16, (decide (κ = 3) || findWrite 1 (16 + t) Sy.mem == none) = true ∧
      (if same then findWrite 1 t Sy.mem == some (xW (decide (κ = 3)) (t / 8), t % 8)
      else findWrite 1 t Sy.mem == some (.load 2 (8 * (t / 8)) 8, t % 8) &&
        findWrite 2 t Sy.mem == some (xW (decide (κ = 3)) (t / 8), t % 8)) = true := fun t ht => by
    have := List.all_eq_true.mp hW t (List.mem_range.2 ht)
    simp only [Bool.and_eq_true] at this
    exact this
  -- `x` where it is written
  have hxw : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, E.regions[r]? = some (b, n) → 16 ≤ n →
      (∀ t < 16, findWrite r t Sy.mem = some (xW (decide (κ = 3)) (t / 8), t % 8)) → PairAt st'.data.dmem b x :=
    fun {r b n} hr hn hfw => by
      have u0 := usize_write hm.mem hr (o := 0) (by omega) (v := xW (decide (κ = 3)) 0) fun t ht => by
        rw [Nat.zero_add, hfw t (by omega), Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt (by omega : t < 8)]
      have u1 := usize_write hm.mem hr (o := 8) (by omega) (v := xW (decide (κ = 3)) 1) fun t ht => by
        rw [hfw (8 + t) (by omega)]
        rw [show (8 + t) / 8 = 1 by omega, show (8 + t) % 8 = t by omega]
      rw [hx.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.2.2.1] at u0
      rw [hx.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.2.2.2] at u1
      refine ⟨?_, u1⟩
      simpa using u0
  -- the bytes kept: outside the frame, region 1 and region 2
  have hkeep : ∀ i, i < 16 * xs.length → ¬(16 * (P0 + gi) ≤ i ∧ i < 16 * (P0 + gi) + n1) →
      (same = true ∨ ¬(16 * (P0 + kk) ≤ i ∧ i < 16 * (P0 + kk) + 16)) →
      st'.data.dmem.get? (v + BitVec.ofNat 64 i) = st.data.dmem.get? (v + BitVec.ofNat 64 i) := by
    intro i hi h1 h2
    refine hso _ fun ⟨q, hq, b, n, hb, hq1, hq2⟩ => ?_
    rw [hlim] at hq
    have ai := ad i (by omega)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl) | hq
    · have hfr : Qs.Fr s.F m0 (v + BitVec.ofNat 64 i) := fr_of hpre hS hA (by rw [hrs]; rfl) rfl le_rfl hb hq1 hq2
      have hsl : Sl 16 xs m0 (v + BitVec.ofNat 64 i) := by
        unfold Sl; rw [← hv, inRange_iff (by omega), ai]; omega
      exact (sl_byte hpre hsl).2.2 (scratch_scratchRet' (fr_scratch hpre hS hfr))
    · rw [r1] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      simp only at hq1 hq2
      rw [a31, ad (16 * (P0 + gi)) (by omega), ai] at hq1 hq2
      exact h1 ⟨by omega, by omega⟩
    · cases hsm : same
      · rw [hsm] at hq; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hq
        subst hq
        rw [a36 hsm] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        simp only at hq1 hq2
        rw [ad (16 * (P0 + kk)) (by omega), ai] at hq1 hq2
        rcases h2 with h2 | h2
        · rw [hsm] at h2; cases h2
        · exact h2 ⟨by omega, by omega⟩
      · rw [hsm] at hq; simp at hq
  -- the whole slice
  have hpre' : ElemsAt PairAt 16 st'.data.dmem v (pre ++ [p]) := by
    have h0 : ElemsAt PairAt 16 st.data.dmem v (pre ++ [p]) := by
      have := (ElemsAt.append (A := pre ++ [p]) (B := M)).mp (by simpa using hP.mem)
      exact this.1
    refine ElemsAt.of_eq pairAt_local h0 fun i hi => hkeep i (by simp at hi; omega) (fun h => by simp at hi; omega)
      (.inr fun h => by simp at hi; omega)
  have hw0 : off v (16 * (pre ++ [p]).length) = v + BitVec.ofNat 64 (16 * P0) := by simp [off, hP0]
  have hM' : ElemsAt PairAt 16 st'.data.dmem (v + BitVec.ofNat 64 (16 * P0)) (cyc M kk gi x) := by
    have hM0 : ElemsAt PairAt 16 st.data.dmem (v + BitVec.ofNat 64 (16 * P0)) M := by
      have := (ElemsAt.append (A := pre ++ [p]) (B := M)).mp (by simpa using hP.mem)
      rw [hw0] at this
      exact this.2
    have ab : ∀ r t, v + BitVec.ofNat 64 (16 * P0) + BitVec.ofNat 64 (16 * r + t) =
        v + BitVec.ofNat 64 (16 * (P0 + r) + t) := fun r t => by rw [addr_add]; exact e _ _ (by ring)
    refine ElemsAt.cyc pairAt_moves (by omega) (by omega) hM0 (fun hne t ht => ?_) ?_ (fun r hr hrg hrk t ht => ?_)
    · -- the gap takes the count's element
      have h2 : same = false := by cases h : same; rfl; exact absurd (hsame.mp h).symm hne
      have hc := copy_bytes hm.mem r1 (a36 h2) (o := 0) (o' := 0) (sz := 16) (by rw [hn1]; split <;> omega) (by omega)
        (hA.wf.mapped _ _ _ (a36 h2)) (fun t ht => by
          have := (hf t ht).2
          rw [h2] at this
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at this
          simpa using this.1) t ht
      rw [ab, ab, ← addr_add]
      rw [a31, Nat.zero_add] at hc
      rw [hc, hmem0, addr_add]
    · -- `x` at the count
      rw [off, addr_add, e _ _ (show 16 * P0 + 16 * kk = 16 * (P0 + kk) by ring)]
      cases hsm : same
      · exact hxw (a36 hsm) le_rfl fun t ht => by
          have := (hf t ht).2
          rw [hsm] at this
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at this
          exact this.2
      · have := hsame.mp hsm
        subst this
        rw [← a31]
        exact hxw r1 (by rw [hn1]; split <;> omega) fun t ht => by
          have := (hf t ht).2
          rw [hsm] at this
          simpa using this
    · -- the others
      rw [ab]
      by_cases hn : r = gi + 1 ∧ κ ≠ 3
      · -- the next element: region 1 from `16`, not written
        obtain ⟨rfl, h3⟩ := hn
        have hnone : findWrite 1 (16 + t) Sy.mem = none := by
          have := (hf t ht).1
          simpa [h3] using this
        have hb := hm.mem 1 _ _ r1 (16 + t) (by rw [hn1, ite_eq_right h3]; omega)
        unfold memByte at hb
        rw [hnone] at hb
        rw [show v + BitVec.ofNat 64 (16 * (P0 + (gi + 1)) + t) = g 31 + BitVec.ofNat 64 (16 + t) by
          rw [a31, addr_add]; exact e _ _ (by ring)]
        exact hb
      · refine hkeep _ (by rw [hML] at hr; omega) (fun h => ?_) (.inr fun h => ?_)
        · have : r = gi ∨ (r = gi + 1 ∧ κ ≠ 3) := by
            rw [hn1] at h; split at h <;> [left; skip] <;> omega
          rcases this with h' | h'
          · exact hrg h'
          · exact hn h'
        · exact hrk (by omega)
  have := (ElemsAt.append (A := pre ++ [p]) (B := cyc M kk gi x)).mpr ⟨hpre', by rw [hw0]; exact hM'⟩
  simpa using this


omit [Host] in
theorem tEdge_parts [Kraken.Labels] {cnt : Bool → Sym → Sym → Sym → Sym → Bool} {A B : Cut2} {eq same copy : Bool}
    {kA kB : Sym} {lf : Leaf} (h : tEdge cnt A B eq same copy kA kB lf = true) :
    edgeOk2 (σOf B lf.S) A B 1 lf.S (limOf A) = true ∧ keeps (σOf B lf.S) [20, 21, 22, 23, 24, 33, 34, 45, 46] = true ∧
      turnW same copy lf.S.mem = true ∧ cnt eq kA (xW copy 0) (xW copy 1) (substG (σOf B lf.S) kB) = true ∧
      ((B.rs.any (·.1 == 36)) = true → sv (σOf B lf.S) 36 = substG (σOf B lf.S) (leftOf kB)) ∧
      ((B.rs.any (·.1 == 40)) = true → sv (σOf B lf.S) 40 = substG (σOf B lf.S) cntA) := by
  simp only [tEdge, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, fun h => h5.resolve_left (by rw [h]; decide), fun h => h6.resolve_left (by rw [h]; decide)⟩

omit [Host] in
theorem keeps_eq [Kraken.Labels] {σ' : List (Nat × Sym)} {js : List Nat} (h : keeps σ' js = true) {E : Env} {j : Nat}
    (hj : j ∈ js) : gOf σ' E j = E.vars j := by
  have := List.all_eq_true.mp h j hj
  simp only [beq_iff_eq] at this
  show (sv σ' j).eval E = _
  rw [this]; rfl

omit [Host] in
/-- The count's element's address under an edge's ghosts. -/
theorem ev_substLeft [Kraken.Labels] {σ' : List (Nat × Sym)} {E : Env} {x : Sym} (hx : gs x = true) {k : Nat}
    (hk : gev x (gOf σ' E) = BitVec.ofNat 64 k) (hk' : 16 * k < 2 ^ 64) :
    (substG σ' (leftOf x)).eval E = gOf σ' E 20 + BitVec.ofNat 64 (16 * (k + 1)) := by
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 ((sv σ' 20).eval E) (BitVec.ofNat 64 16))
    (BinOp.apply .shl .W64 ((substG σ' x).eval E) (BitVec.ofNat 64 4)) = _
  rw [ev_substG hx, hk, shl4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm 16]
  rfl

omit [Host] in
theorem turnCut_rs0 (s : Shape) (eq : Bool) (κ : Nat) (same : Bool) (hκ : κ ≤ 3) :
    (turnCut s eq κ same).rs[0]? = some (17, s.F + 8) := by
  rw [turnCut_rs s eq κ same hκ]; rfl

omit [Host] in
theorem turnCut_dirty (s : Shape) (eq : Bool) (κ : Nat) (same : Bool) (hκ : κ ≤ 3) :
    ∀ q ∈ (turnCut s eq κ same).dirty, q = (0, 0, s.F) := fun q hq => by
  have : (turnCut s eq κ same).dirty = frD s := by
    obtain rfl | rfl | rfl | rfl : κ = 0 ∨ κ = 1 ∨ κ = 2 ∨ κ = 3 := by omega
    all_goals cases eq <;> rfl
  rw [this] at hq; exact List.mem_singleton.mp hq

/-- A turn's writes: the frame and its regions, inside the slice. -/
theorem turn_lim (C : Code s) (hpre : Pre C.Le rt S L σ xs m0) {eq : Bool} {κ : Nat} {same : Bool} (hκ : κ ≤ 3)
    (hA : AtK s k S σ xs m0 (turnCut s eq κ same) P g st) {σc : RtState} {pre : List T} {p : T} {ys M : List T}
    {gi kk : Nat} (hT : TurnSt C rt S L σ xs m0 eq κ g st.data σc pre p ys M gi kk) :
    LimOk 16 s.F xs m0 (turnCut s eq κ same) g (limOf (turnCut s eq κ same)) := fun q hq => by
  obtain ⟨r1, r2⟩ := turn_regs C hpre hκ hA hT
  have hlen : pre.length + (ys.length + 1) = xs.length := by simpa using hT.part.perm.length_eq
  have hgi : gi < ys.length := hT.cyc.hg
  have hkg : kk ≤ gi := hT.cyc.hk
  rw [limOf_turnCut s eq κ same hκ] at hq
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  have hn1 : (if κ = 3 then 16 else 32) ≤ 16 * (ys.length - gi) := by
    have := hT.room0; have := hT.room1; have := hT.room3
    split <;> omega
  rcases hq with (rfl | rfl) | hq
  · exact .inl ⟨rfl, le_rfl⟩
  · exact .inr ⟨_, _, r1, le_rfl, ⟨16 * (pre.length + 1 + gi), by omega, rfl⟩⟩
  · by_cases hsm : same = true
    · simp [hsm] at hq
    · have hsm' : same = false := by simpa using hsm
      simp only [hsm', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hq
      subst hq
      exact .inr ⟨_, _, r2 hsm', le_rfl, ⟨16 * (pre.length + 1 + kk), by omega, rfl⟩⟩

open Classical in
/-- **A turn's leaf**: into `B` by a turn's edge, the partition `M` becomes `cyc M kk gi x`, the count `kk` plus `x`'s
bit; the pivot's words, the copy's and the ghosts `v`, `n`, the limit, the ancestor pivot kept. -/
theorem turn_leaf (C : Code s) (hpre : Pre C.Le rt S L σ xs m0) (hS : s.F ≤ S) {eq : Bool} {κ : Nat} {same : Bool}
    (hκ : κ ≤ 3) (hA : AtK s k S σ xs m0 (turnCut s eq κ same) P g st) {σc : RtState} {pre : List T} {p : T}
    {ys M : List T} {gi kk : Nat} (hT : TurnSt C rt S L σ xs m0 eq κ g st.data σc pre p ys M gi kk)
    (hsame : same = true ↔ kk = gi) {lf : Leaf}
    (hm : Match ((turnCut s eq κ same).envAt k g st.data) lf.S st'.data) {B : Cut2} {kB : Sym} (hkB : gs kB = true)
    (he : tEdge C.cntOk (turnCut s eq κ same) B eq same (decide (κ = 3)) (kOf s eq κ) kB lf = true) :
    let x := if κ = 3 then ys.getD 0 default else M.getD (gi + 1) default
    let kk' := kk + if Qf C.Le eq p x then 1 else 0
    let g' := gOf (σOf B lf.S) ((turnCut s eq κ same).envAt k g st.data)
    Qs.Part PairAt 16 C.Le rt S L σ xs m0 eq g' st'.data σc pre p ys (cyc M kk gi x) ∧ PivW C.pw2 g' p ∧
      ((g' 45).toNat, (g' 46).toNat) = ys.getD 0 default ∧ gev kB g' = BitVec.ofNat 64 kk' ∧
      (∀ j ∈ [20, 21, 22, 23, 24, 33, 34, 45, 46], g' j = g j) ∧
      ((B.rs.any (·.1 == 36)) = true → g' 36 = g' 20 + BitVec.ofNat 64 (16 * (kk' + 1))) := by
  intro x kk' g'
  set A := turnCut s eq κ same with hAdef
  set E := A.envAt k g st.data with hE
  obtain ⟨hok, hkp, hW, hcn, h36, -⟩ := tEdge_parts he
  have hP := hT.part
  have hcy := hT.cyc
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen : pre.length + (ys.length + 1) = xs.length := by simpa using hP.perm.length_eq
  have hgi : gi < ys.length := hcy.hg
  have hkg : kk ≤ gi := hcy.hk
  have hw := ww_of_edgeOk2 hok
  have hkeep : ∀ j ∈ [20, 21, 22, 23, 24, 33, 34, 45, 46], g' j = g j := fun j hj => keeps_eq hkp hj
  obtain ⟨hx0, hx1, hxl0, hxl1, hmem⟩ := turn_mem C hpre hS hκ hA hT hsame hm hw hW
  -- the pivot's words are below `2^64`
  have hpb : p.1 < 2 ^ 64 ∧ p.2 < 2 ^ 64 := by
    have := hP.mem pre.length (by simp)
    rw [List.getElem_append_right (by omega)] at this
    simp only [Nat.sub_self, List.getElem_cons_zero] at this
    exact ⟨this.1.1, this.2.1⟩
  -- the count
  have hgsA : gs (kOf s eq κ) = true := by unfold kOf; split; exacts [C.hk2 eq, rfl]
  have hkA : (kOf s eq κ).eval E = BitVec.ofNat 64 kk := by rw [ev_gs hgsA]; exact hT.cnt
  have hc := C.hcnt E eq _ _ _ _ p x hcn hT.piv hx0 hx1 hxl0 hxl1 hpb.1 hpb.2
  rw [ev_substG hkB, hkA] at hc
  have hcnt : gev kB g' = BitVec.ofNat 64 kk' := by
    show gev kB (gOf (σOf B lf.S) E) = _
    unfold kk' Qf
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, ite_eq_left h2, BitVec.ofNat_add]; rfl
    · rw [h1, ite_eq_right h2, Nat.add_zero]
  have hl := turn_lim C hpre hκ hA hT
  have hA0 := turnCut_rs0 s eq κ same hκ
  have hAd := turnCut_dirty s eq κ same hκ
  obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw hl
  have g20 := hkeep 20 (by simp)
  refine ⟨⟨hrtf hP.now, (Coarsen.df_leaf hm).trans hP.df, ?_, hmem, hP.perm, hP.done, ?_, hP.low, ?_, ?_, hP.big⟩,
    ⟨by rw [hkeep 33 (by simp)]; exact hT.piv.1, fun h => by rw [hkeep 34 (by simp)]; exact hT.piv.2 h⟩,
    by rw [hkeep 45 (by simp), hkeep 46 (by simp)]; exact hT.copy, hcnt, hkeep, fun h => ?_⟩
  · show 0 < L ∧ (g' 22).toNat < 2 ^ 32 ∧ (g' 22).toNat ≤ L - 1
    rw [hkeep 22 (by simp)]; exact hP.lim
  · show AncOk PairAt 16 C.Le m0 (g' 23) pre (p :: ys)
    rw [hkeep 23 (by simp)]; exact hP.anc
  · rw [g20]; exact hP.v
  · rw [hkeep 21 (by simp)]; exact hP.n
  · have hk1 : kk' ≤ ys.length := by unfold kk'; split <;> omega
    show (sv _ 36).eval E = _
    rw [h36 h]
    exact ev_substLeft hkB hcnt (by omega)


open Classical in
/-- **A turn to the next**, `κ ≤ 2` (on an element), into the turn's cut `κ'`: the gap one on, the count by `x`'s bit,
the count at the gap when `same'`; the next turn's ghosts as `TurnSt` needs. -/
theorem turn_to (C : Code s) (hs : FrameOk s) (hpre : Pre C.Le rt S L σ xs m0) (hS : s.F ≤ S) {eq : Bool} {κ : Nat}
    {same : Bool} (hκ : κ ≤ 2) (hA : AtK s k S σ xs m0 (turnCut s eq κ same) P g st) {σc : RtState} {pre : List T}
    {p : T} {ys M : List T} {gi kk : Nat} (hT : TurnSt C rt S L σ xs m0 eq κ g st.data σc pre p ys M gi kk)
    (hsame : same = true ↔ kk = gi) {lf : Leaf}
    (hm : Match ((turnCut s eq κ same).envAt k g st.data) lf.S st'.data) {κ' : Nat} {same' : Bool} (hκ' : κ' ≤ 3)
    (hpc : st'.pc = Host.addrOf (k + (turnCut s eq κ' same').i))
    (he : tEdge C.cntOk (turnCut s eq κ same) (turnCut s eq κ' same') eq same (decide (κ = 3)) (kOf s eq κ)
      (kOf s eq κ') lf = true)
    (hsame' : same' = true ↔ kk + (if Qf C.Le eq p (M.getD (gi + 1) default) then 1 else 0) = gi + 1)
    (h31 : gOf (σOf (turnCut s eq κ' same') lf.S) ((turnCut s eq κ same).envAt k g st.data) 31 =
      g 20 + BitVec.ofNat 64 (16 * (gi + 2)))
    (h44 : gOf (σOf (turnCut s eq κ' same') lf.S) ((turnCut s eq κ same).envAt k g st.data) 44 =
      gOf (σOf (turnCut s eq κ' same') lf.S) ((turnCut s eq κ same).envAt k g st.data) 31 +
        BitVec.ofInt 64 (if κ' = 1 then 0 else 16))
    (hends : κ' ≤ 1 → gOf (σOf (turnCut s eq κ' same') lf.S) ((turnCut s eq κ same).envAt k g st.data) 32 =
        g 20 + BitVec.ofNat 64 (16 * ys.length) ∧
      gOf (σOf (turnCut s eq κ' same') lf.S) ((turnCut s eq κ same).envAt k g st.data) 38 =
        BitVec.ofNat 64 (16 * (ys.length + 1)))
    (h39 : 2 ≤ κ' → gOf (σOf (turnCut s eq κ' same') lf.S) ((turnCut s eq κ same).envAt k g st.data) 39 =
      g 20 + BitVec.ofNat 64 (16 * (ys.length + 1)))
    (h37 : κ' = 2 → gOf (σOf (turnCut s eq κ' same') lf.S) ((turnCut s eq κ same).envAt k g st.data) 37 =
      gOf (σOf (turnCut s eq κ' same') lf.S) ((turnCut s eq κ same).envAt k g st.data) 31 + BitVec.ofInt 64 16)
    (h37c : κ' = 3 → gOf (σOf (turnCut s eq κ' same') lf.S) ((turnCut s eq κ same).envAt k g st.data) 37 =
      g 17 + BitVec.ofInt 64 s.copyO)
    (hr0 : κ' = 0 → gi + 3 < ys.length) (hr1 : κ' = 1 ∨ κ' = 2 → gi + 2 < ys.length)
    (hr3 : κ' = 3 → gi + 2 = ys.length) :
    AtK s k S σ xs m0 (turnCut s eq κ' same') (PT C rt S L σ xs m0 eq κ' same' (ys.length - (gi + 1)))
      (gOf (σOf (turnCut s eq κ' same') lf.S) ((turnCut s eq κ same).envAt k g st.data)) st' ∧
      gOf (σOf (turnCut s eq κ' same') lf.S) ((turnCut s eq κ same).envAt k g st.data) 21 = g 21 := by
  set B := turnCut s eq κ' same' with hB
  set g' := gOf (σOf B lf.S) ((turnCut s eq κ same).envAt k g st.data) with hg'
  have hκ3 : κ ≠ 3 := by omega
  have hgsB : gs (kOf s eq κ') = true := by unfold kOf; split; exacts [C.hk2 eq, rfl]
  obtain ⟨hpart, hpiv, hcopy, hcnt, hkeep, h36⟩ := turn_leaf C hpre hS (by omega) hA hT hsame hm hgsB he
  simp only [hκ3, ↓reduceIte] at hpart hcnt h36
  have hg1 : gi + 1 < ys.length := by
    rcases Nat.lt_or_ge (gi + 1) ys.length with h | h
    · exact h
    · exfalso
      obtain rfl | rfl | rfl : κ = 0 ∨ κ = 1 ∨ κ = 2 := by omega
      · have := hT.room0 rfl; omega
      · have := hT.room1 (.inl rfl); omega
      · have := hT.room1 (.inr rfl); omega
  have hcy := cyc_step hT.cyc hg1
  rw [← hT.cyc.len] at hg1
  have hok := (tEdge_parts he).1
  have g20 : g' 20 = g 20 := hkeep 20 (by simp)
  refine ⟨to_turn C hs hpre hS hA (turnCut_rs0 s eq κ same (by omega)) (turnCut_dirty s eq κ same (by omega)) hm hκ'
    hpc hok (turn_lim C hpre (by omega) hA hT) (σc := σc) (pre := pre) (p := p) (ys := ys)
    (M := cyc M kk gi (M.getD (gi + 1) default)) (gi := gi + 1) ?_ hsame' (fun _ => h44) (fun h2 => ?_) h37 h37c,
    hkeep 21 (by simp)⟩
  · refine ⟨hpart, hcy, hpiv, hcopy, ?_, hcnt, fun h => ?_, fun h => ⟨?_, ?_⟩, hr0, hr1, hr3⟩
    · show g' 31 = g' 20 + _
      rw [h31, g20]
    · show g' 32 = g' 20 + _ ∧ g' 38 = _
      rw [g20]; exact hends h
    · show g' 39 = g' 20 + _
      rw [g20]; exact h39 h
    · show g' 44 = g' 31 + 16
      rw [h44, ite_eq_right (by omega)]
      rfl
  · have hb : (B.rs.any (·.1 == 36)) = true := by
      rw [hB, turnCut_rs s eq κ' same' hκ', h2]; simp
    exact h36 hb


/-! ## The partition's end -/

open Classical in
/-- **After the partition**, at `fs` or `fe` (`zero`: the count `0`): `ys` partitioned as `M'` at the count `kk`
(ghost 30), by the pivot `p` at `v[0]`. -/
def PFn [Kraken.Labels] (C : Code s) (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List T) (m0 : MachineData)
    (eq zero : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σc pre p ys M' kk, Qs.Part PairAt 16 C.Le rt S L σ xs m0 eq g d σc pre p ys M' ∧ M'.Perm ys ∧
    Split (Qf C.Le eq p) kk M' ∧ g 30 = BitVec.ofNat 64 kk ∧ kk ≤ ys.length ∧ (zero = true ↔ kk = 0)

omit [Host] in
theorem fnC_rs (s : Shape) (eq zero : Bool) :
    (fnC s eq zero).rs = rs0 s ++ [(20, 16)] ++ (if zero then [] else [(40, 16)]) := by
  cases eq <;> rfl

/-- **A leaf into `fs` or `fe`**. -/
theorem to_fn (C : Code s) (hs : FrameOk s) (hpre : Pre C.Le rt S L σ xs m0) (hS : s.F ≤ S) {A : Cut2}
    (hA : AtK s k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some (17, s.F + 8)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, s.F))
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {eq zero : Bool}
    (hpc : st'.pc = Host.addrOf (k + (fnC s eq zero).i)) {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ' A (fnC s eq zero) 1 Sy lim = true) (hl : LimOk 16 s.F xs m0 A g lim)
    (hP : PFn C rt S L σ xs m0 eq zero (gOf σ' (A.envAt k g st.data)) st'.data)
    (h40 : zero = false → gOf σ' (A.envAt k g st.data) 40 = BinOp.apply .add .W64 (gOf σ' (A.envAt k g st.data) 20)
      (BinOp.apply .shl .W64 (gOf σ' (A.envAt k g st.data) 30) (BitVec.ofNat 64 4))) :
    AtK s k S σ xs m0 (fnC s eq zero) (PFn C rt S L σ xs m0 eq zero) (gOf σ' (A.envAt k g st.data)) st' := by
  set E := A.envAt k g st.data with hE
  set g' := gOf σ' E with hg'
  obtain ⟨σc, pre, p, ys, M', kk, hpart, -, -, e30, hkl, hz⟩ := id hP
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen : pre.length + (ys.length + 1) = xs.length := by simpa using hpart.perm.length_eq
  have h17 : g' 17 = g 17 := by show (sv _ 17).eval E = _; rw [sv_low2 hok (by decide)]; rfl
  have e20 : g' 20 = off (reg m0 .rdi) (16 * pre.length) := hpart.v
  have e40 : zero = false → g' 40 = g' 20 + BitVec.ofNat 64 (16 * kk) := fun h => by
    rw [h40 h, shl4, e30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
  have s20 : InSl 16 xs m0 (g' 20) 16 := ⟨16 * pre.length, by omega, by rw [e20]⟩
  have s40 : zero = false → InSl 16 xs m0 (g' 40) 16 := fun h =>
    ⟨16 * pre.length + 16 * kk, by omega, by rw [e40 h, e20, off, addr_add]⟩
  have hrs := fnC_rs s eq zero
  have hreg : ∀ j, 1 ≤ j → ∀ b n, ((fnC s eq zero).regions g')[j]? = some (b, n) →
      (j = 1 ∧ b = g' 20 ∧ n = 16) ∨ (j = 2 ∧ zero = false ∧ b = g' 40 ∧ n = 16) := fun j hj b n hb => by
    rw [Cut.regions_get, hrs] at hb
    cases zero
    · match j, hj, hb with
      | 1, _, hb => simp only [rs0] at hb; simp at hb; exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
      | 2, _, hb => simp only [rs0] at hb; simp at hb; exact .inr ⟨rfl, rfl, hb.1.symm, hb.2.symm⟩
      | j + 3, _, hb => simp [rs0] at hb
    · match j, hj, hb with
      | 1, _, hb => simp only [rs0] at hb; simp at hb; exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
      | j + 2, _, hb => simp [rs0] at hb
  have hborn : (fnC s eq zero).born = if zero then [1] else [1, 2] := by cases eq <;> rfl
  have hbd : (fnC s eq zero).bounds = bd0 s := by cases eq <;> rfl
  have hdirty : (fnC s eq zero).dirty = [(0, 0, s.F)] := by cases eq <;> rfl
  refine to_cut hpre hS hA hA0 hAd hm hpc hok hl (by rw [hrs]; rfl) hdirty h17 (fun j hj b n hb => ?_)
    (fun j j2 b n b2 n2 hj hj2 hne hb hb2 _ => ?_) (fun q hq => ?_) (bd_at hs hpre hS hA hbd h17 (by rw [hrs]; rfl)) hP
  · rcases hreg j hj b n hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2, rfl, rfl⟩
    · exact regOk_of_sl hpre s20 (by decide) (by rw [hborn]; cases zero <;> simp)
    · exact regOk_of_sl hpre (s40 h2) (by decide) (by rw [hborn, h2]; simp)
  · have t20 : (g' 20).toNat = (reg m0 .rdi).toNat + 16 * pre.length := by
      rw [e20, off, toNat_add_ofNat _ _ (by omega)]
    have t40 : zero = false → (g' 40).toNat = (reg m0 .rdi).toNat + 16 * pre.length + 16 * kk := fun h => by
      rw [e40 h, e20, off, addr_add, toNat_add_ofNat _ _ (by omega)]; omega
    have hk1 : zero = false → 1 ≤ kk := fun h => by
      rcases Nat.eq_zero_or_pos kk with h0 | h0
      · rw [← hz] at h0; rw [h0] at h; cases h
      · exact h0
    rcases hreg j hj b n hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2, rfl, rfl⟩ <;>
      rcases hreg j2 hj2 b2 n2 hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2', rfl, rfl⟩
    · exact absurd rfl hne
    · have := hk1 h2'; unfold Apart; rw [t20, t40 h2']; omega
    · have := hk1 h2; unfold Apart; rw [t20, t40 h2]; omega
    · exact absurd rfl hne
  · have hal : (fnC s eq zero).aliases = [(.var 20, 1, 0), (cntA, if zero then 1 else 2, 0)] := by cases eq <;> rfl
    rw [hal] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have hb : ∀ j b n, ((fnC s eq zero).regions g')[j]? = some (b, n) →
        ((fnC s eq zero).envAt k g' st'.data).base j = b := fun j b n h => Env.base_eq h
    have z : BitVec.ofInt 64 0 = 0#64 := rfl
    have b1 : ((fnC s eq zero).envAt k g' st'.data).base 1 = g' 20 :=
      hb 1 _ 16 (by rw [Cut.regions_get, hrs]; cases zero <;> rfl)
    rcases hq with rfl | rfl
    · show g' 20 = _
      rw [b1, z, BitVec.add_zero]
    · show BinOp.apply .add .W64 (g' 20) (BinOp.apply .shl .W64 (g' 30) (BitVec.ofNat 64 4)) =
        ((fnC s eq zero).envAt k g' st'.data).base (if zero = true then 1 else 2) + BitVec.ofInt 64 0
      rw [shl4, e30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), z, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      by_cases hzz : zero = true
      · have : kk = 0 := hz.mp hzz
        subst this
        rw [ite_eq_left hzz, b1]
        simp
      · have hzz' : zero = false := by simpa using hzz
        rw [ite_eq_right hzz, hb 2 _ 16 (by rw [Cut.regions_get, hrs, hzz']; rfl), e40 hzz']


open Classical in
/-- **The last turn, on the copy, to the partition's end**: `ys` partitioned at the count. -/
theorem fin_to (C : Code s) (hs : FrameOk s) (hpre : Pre C.Le rt S L σ xs m0) (hS : s.F ≤ S) {eq same : Bool}
    (hA : AtK s k S σ xs m0 (turnCut s eq 3 same) P g st) {σc : RtState} {pre : List T} {p : T} {ys M : List T}
    {gi kk : Nat} (hT : TurnSt C rt S L σ xs m0 eq 3 g st.data σc pre p ys M gi kk) (hsame : same = true ↔ kk = gi)
    {lf : Leaf} (hm : Match ((turnCut s eq 3 same).envAt k g st.data) lf.S st'.data) {zero : Bool}
    (hpc : st'.pc = Host.addrOf (k + (fnC s eq zero).i))
    (he : tEdge C.cntOk (turnCut s eq 3 same) (fnC s eq zero) eq same true (.var 30) (.var 30) lf = true)
    (hzero : zero = true ↔ kk + (if Qf C.Le eq p (ys.getD 0 default) then 1 else 0) = 0) :
    AtK s k S σ xs m0 (fnC s eq zero) (PFn C rt S L σ xs m0 eq zero)
      (gOf (σOf (fnC s eq zero) lf.S) ((turnCut s eq 3 same).envAt k g st.data)) st' ∧
      gOf (σOf (fnC s eq zero) lf.S) ((turnCut s eq 3 same).envAt k g st.data) 21 = g 21 := by
  set g' := gOf (σOf (fnC s eq zero) lf.S) ((turnCut s eq 3 same).envAt k g st.data) with hg'
  obtain ⟨hpart, -, -, hcnt, hkeep, -⟩ := turn_leaf C hpre hS (κ := 3) le_rfl hA hT hsame hm (kB := .var 30) rfl he
  simp only [↓reduceIte] at hpart hcnt
  obtain ⟨-, hperm, hsplit⟩ := cyc_last hT.cyc (hT.room3 rfl)
  obtain ⟨hok, -, -, -, -, h40⟩ := tEdge_parts he
  have hkg := hT.cyc.hk
  have hgi := hT.room3 rfl
  refine ⟨to_fn C hs hpre hS hA (turnCut_rs0 s eq 3 same le_rfl) (turnCut_dirty s eq 3 same le_rfl) hm hpc hok
    (turn_lim C hpre le_rfl hA hT)
    ⟨σc, pre, p, ys, _, _, hpart, hperm, hsplit, hcnt, by split <;> omega, hzero⟩ fun h => ?_, hkeep 21 (by simp)⟩
  have hb : ((fnC s eq zero).rs.any (·.1 == 40)) = true := by rw [fnC_rs, h]; simp
  show (sv _ 40).eval _ = _
  rw [h40 hb]
  rfl

end

end

end ProverAsm.Bus.X64.Sort.QsK
