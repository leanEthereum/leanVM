module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.ScanQ

/-!
# `quicksort`'s first partition: the unrolled loop's later stores

`q_next`: a store `j` of the unrolled loop (`q1` to `q3`) writes its word to its slot, then reads the
next word and computes its side and slot (`q2` to `q4`). `q1_step` to `q3_step` are its instances.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- `is_less(x, y)` as the unrolled loop's later compares compute it, `sa`, `sb` the sizes of `y`
and `x`: `sa < sb` when the sizes differ, else `x < y`. -/
def lessN (sa sb x y : Sym) : Sym :=
  .ite (.not (.cmp .eq .W64 sa sb)) (Sort4.bit32 (.cmp .ult .W64 sa sb)) (Sort4.bit32 (.cmp .ult .W64 x y))

/-- A compare's bit `b` tested: `b AND b ≠ 0`. -/
def lessOf (b : Sym) : SBool := .not (.cmp .eq .W8 (.bin .and .W8 b b) (.lit 0))

/-- The left count after a word: `zext(side) + count`. -/
def cnt32 : Sym := add64 (.un (.zext .W8) .W32 (.var 55)) (.var 32)

section
variable [Kraken.Labels] {E : Env}

theorem eval_lessN (sa sb x y : Sym) :
    (lessN sa sb x y).eval E =
      Sort4.bitv (Sort4.isLessV (sa.eval E) (sb.eval E) (x.eval E) (y.eval E)) := by
  unfold lessN Sort4.isLessV
  simp only [Sym.eval, SBool.eval, Sort4.eval_bit32, CmpOp.apply, low]
  by_cases h : sa.eval E = sb.eval E <;> simp [h, BitVec.ult]

theorem eval_lessOf {b : Sym} {c : Bool} (h : b.eval E = Sort4.bitv c) : (lessOf b).eval E = c := by
  unfold lessOf
  simp only [SBool.eval, Sym.eval, h]
  cases c <;> decide

theorem ev_zext8 {a : Sym} {c : Bool} (h : a.eval E = Sort4.bitv c) :
    (Sym.un (.zext .W8) .W32 a).eval E = Sort4.bitv c := by
  simp only [Sym.eval, h]
  cases c <;> decide

end

/-- The left count after one more word. -/
theorem cnt_succ (q : Nat → Bool) (ys : List Nat) (x : Nat) :
    Sort4.bitv (q x) + BitVec.ofNat 64 (ys.filter q).length =
      BitVec.ofNat 64 ((ys ++ [x]).filter q).length := by
  rw [List.filter_append, List.length_append, List.filter_singleton]
  cases h : q x
  · simp [Sort4.bitv]
  · simp only [Sort4.bitv, Bool.cond_true, List.length_singleton, ite_true]
    rw [Nat.add_comm, BitVec.ofNat_add]

/-- `b + 8 (y + m) + c = b + 8 y` when `8 m + c` wraps to `0`. -/
theorem subK (b : BitVec 64) (y m c : Nat) (hc : BitVec.ofNat 64 (8 * m) + BitVec.ofNat 64 c = 0#64) :
    b + BitVec.ofNat 64 (8 * (y + m)) + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (8 * y) := by
  rw [Nat.mul_add, ← addr_add, BitVec.add_assoc (b + _), hc, BitVec.add_zero]

theorem take_succ_getD {l : List Nat} {w : Nat} (h : w < l.length) :
    l.take (w + 1) = l.take w ++ [l.getD w 0] := by
  rw [List.take_succ_eq_append_getElem h, getD_eq h]

theorem frameCut_q2 : FrameCut q2 := frameCut_sCut
theorem frameCut_q3 : FrameCut q3 := frameCut_sCut
theorem frameCut_q4 : FrameCut q4 := frameCut_sCut

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- `LF` across a leaf that writes only words of the scratch and the frame. -/
theorem LF.store (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {L' ℓ : Nat}
    {A cur B : List Nat} {g : Nat → BitVec 64} {d d' : MachineData} {R : BitVec 64 → Prop}
    (hso : SameOutside d.dmem d'.dmem R)
    (hR : ∀ a, R a → (∃ w, w + 1 ≤ (reg m0 .rcx).toNat ∧
      InRange (reg m0 .rdx + BitVec.ofNat 64 (8 * w)) 8 a) ∨ FrameByte m0 a)
    (h : LF L' ℓ m0 sizes xs A cur B e c g d) : LF L' ℓ m0 sizes xs A cur B e c g d' := by
  obtain ⟨hc, ⟨e22, e23, hv, hperm, hks⟩, rest⟩ := h
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  refine ⟨hc, ⟨e22, e23, StackOffsets.UsizesAt.of_eq hv fun t ht => hso _ fun h => ?_, hperm, hks⟩,
    rest⟩
  rcases hR _ h with ⟨w, hw, h⟩ | h
  · exact v_not_piece hpre (o' := w) (m' := 1) (by decide) hw (by rw [← hlen]; exact ht) (by simpa using h)
  · exact (VS.ok hpre (v_vs hpre (by omega))).2.1 (h.ok hpre hS).1

/-- **A scan's store**: the leaf wrote the word `x` (`s`) at its slot (region `rs`) and the frame
only; `v` is kept and the parts take `x`. -/
theorem q_store (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hm : Match (A'.envAt k g st.data) Sy st'.data) {rs : Nat} {s : Sym}
    (hww : writesWithin Sy [(0, 0, 128), (rs, 0, 8)] = true) (hW : WritesW Sy rs 0 s)
    {L' ℓ : Nat} {A cur B : List Nat} {q : Nat → Bool} {ys : List Nat} {x : Nat}
    (hlf : LF L' ℓ m0 sizes xs A cur B e c g st.data) (hparts : Parts m0 q cur.length ys st.data)
    (hys : ys.length < cur.length) (hslot : slot q cur.length ys x < cur.length)
    (hrs : (A'.envAt k g st.data).regions[rs]? =
      some (reg m0 .rdx + BitVec.ofNat 64 (8 * slot q cur.length ys x), 8))
    (hs : s.eval (A'.envAt k g st.data) = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) :
    LF L' ℓ m0 sizes xs A cur B e c g st'.data ∧ Parts m0 q cur.length (ys ++ [x]) st'.data := by
  have hperm := hlf.2.1.2.2.2.1
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hrcx := (pre_parts hpre).2.2.2.2.2.2.1
  have hso := hm.sameOutside_within hA.wf hww
  have hR : ∀ a, (∃ p ∈ [((0 : Nat), (0 : Nat), (128 : Nat)), (rs, 0, 8)], ∃ b sz,
      (A'.envAt k g st.data).regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ a.toNat ∧
        a.toNat < b.toNat + p.2.2) →
      InRange (reg m0 .rdx + BitVec.ofNat 64 (8 * slot q cur.length ys x)) 8 a ∨ FrameByte m0 a := by
    rintro a ⟨p, hp, rest⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .inr (dirty_frame hA hcA ⟨_, List.mem_singleton_self _, rest⟩)
    · have := inLim_word hpre (r := rs) (lo := 0) (b := slot q cur.length ys x) (by decide)
        (by omega) hrs ⟨_, List.mem_singleton_self _, rest⟩
      rw [Nat.zero_div, Nat.add_zero] at this
      exact .inl this
  have hv' : UsizeAt st'.data.dmem
      (reg m0 .rdx + BitVec.ofNat 64 (8 * slot q cur.length ys x)) x := by
    have := Coarsen.usize_leaf (off := 0) hm hrs (by decide) hW
    rwa [hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, BitVec.add_zero] at this
  exact ⟨hlf.store hpre hS hso fun a h => (hR a h).imp_left fun h => ⟨_, by omega, h⟩,
    parts_store hpre hS hso (by omega) hys hparts hR hv'⟩

/-- The bounds check of a store's next word: `cur[i + j]` an index of `sizes`. -/
theorem q_bound (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {iA : Nat} {ℓ pp i t j : Nat}
    {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) (sCut iA .r12 .r13 .rbp)
      (Pq rt σ S m0 (sCut iA .r12 .r13 .rbp) (PQ L ℓ m0 sizes xs A cur B e c sp pp i t j)) g st (rtRel σ.own))
    (hj : j < 4) :
    ((Sym.load 5 (8 * j) 8).eval ((sCut iA .r12 .r13 .rbp).envAt k g st.data)).toNat <
      ((Sym.var 44).eval ((sCut iA .r12 .r13 .rbp).envAt k g st.data)).toNat := by
  show (((sCut iA .r12 .r13 .rbp).envAt k g st.data).load 5 (8 * j) 8).toNat < (g 44).toNat
  obtain ⟨-, -, -, -, hP⟩ := hA.p
  obtain ⟨hlf, -, hpv, -, -, e44, e30, -, -, -, ht, -, -, hi4, -⟩ := hP
  obtain ⟨-, ⟨e22, -, hv, hperm, -⟩, -⟩ := hlf
  have htn : t ≤ cur.length := by have := hpv.1; rcases ht with h | ⟨h, -⟩ <;> omega
  have hvc : UsizesAt st.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hv).1).2
  have hw := cur_word hpre hperm (getD_mem (show i + j < cur.length by omega))
  rw [load_cur (show ((sCut iA .r12 .r13 .rbp).envAt k g st.data).regions[5]? =
    some (g 22 + BitVec.ofNat 64 (8 * i), 32) by rw [← e30]; rfl) hvc (by omega), e44,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw.2, Nat.mod_eq_of_lt (slen_lt hpre)]
  exact hw.1

/-- **A store of the unrolled loop and the next word's side** (`q1` to `q3`): the word `i + j - 1`
at its slot, the parts after it; the word `i + j`, its side and its slot. -/
theorem q_next (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {iA iB : Nat} {rb rx ry : Reg64} {ℓ pp i t j : Nat} {A cur B : List Nat} {g : Nat → BitVec 64}
    {st st' : MachineState} {Sy : SState} {σ' : List (Nat × Sym)} {p r o cc : Nat} {bse : Sym}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) (sCut iA .r12 .r13 .rbp)
      (Pq rt σ S m0 (sCut iA .r12 .r13 .rbp) (PQ L ℓ m0 sizes xs A cur B e c sp pp i t j)) g st (rtRel σ.own))
    (hj : j < 4)
    (hm : Match ((sCut iA .r12 .r13 .rbp).envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + (sCut iB rb rx ry).i))
    (hok : edgeOkF 18 σ' (sCut iA .r12 .r13 .rbp) (sCut iB rb rx ry) p Sy
      (writable (sCut iA .r12 .r13 .rbp)) = true)
    (hww : writesWithin Sy [(0, 0, 128), (11, 0, 8)] = true) (hW : WritesW Sy 11 0 (.var 35))
    (hr : r = 6 + j) (ho : o = 8 * j)
    (h35 : sv σ' 35 = .load 5 o 8)
    (h55 : sv σ' 55 = lessN (.var 56) (.load r 0 8) (.load 5 o 8) (.var 28))
    (h54 : sv σ' 54 = .ite (lessOf (lessN (.var 56) (.load r 0 8) (.load 5 o 8) (.var 28))) (.var 3) bse)
    (h32 : sv σ' 32 = cnt32)
    (h57 : sv σ' 57 =
      add64 (.ite (lessOf (lessN (.var 56) (.load r 0 8) (.load 5 o 8) (.var 28))) (.var 3) bse)
        (mul8 cnt32))
    (hfix : (lfJ ++ [28, 30, 33, 34, 36, 37, 38, 39, 40, 43, 44, 56]).all
      (fun j => decide (sv σ' j = Sym.var j)) = true)
    (hcc : BitVec.ofNat 64 (8 * (j + 1)) + BitVec.ofNat 64 cc = 0#64)
    (hbse : bse.eval ((sCut iA .r12 .r13 .rbp).envAt k g st.data) = g 31 + BitVec.ofNat 64 cc)
    (h31 : ∀ y, 4 ≤ y → g 31 = reg m0 .rdx + BitVec.ofNat 64 (8 * y) →
      gOf σ' ((sCut iA .r12 .r13 .rbp).envAt k g st.data) 31 =
        reg m0 .rdx + BitVec.ofNat 64 (8 * (y - if j + 1 = 4 then 4 else 0))) :
    At2 k m0 128 (Out σ S m0) (Hv m0) (sCut iB rb rx ry)
      (Pq rt σ S m0 (sCut iB rb rx ry) (PQ L ℓ m0 sizes xs A cur B e c sp pp i t (j + 1)))
      (gOf σ' ((sCut iA .r12 .r13 .rbp).envAt k g st.data)) st' (rtRel σ.own) := by
  subst hr ho
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨hlf, hℓ0, hpv, e28, e43, e44, e30, e31, e32, e34, ht, hparts, e33, hi4, hj1, -, e35, e36,
    e37, e38, e39, e40, e56, e55, e57⟩ := hP
  have htn : t ≤ cur.length := by have := hpv.1; rcases ht with h | ⟨h, -⟩ <;> omega
  obtain ⟨hclo, ⟨e22, -, hv, hperm, -⟩, -⟩ := _root_.id hlf
  have hkeep := keeps_at hpre hS hA frameCut_sCut
  set E := (sCut iA .r12 .r13 .rbp).envAt k g st.data with hE
  set q := qP sizes cur pp
  set w := i + j - 1
  set x := cur.getD w 0
  set x' := cur.getD (i + j) 0
  have hw1 : w + 1 = i + j := by omega
  have hvc : UsizesAt st.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hv).1).2
  have hr5 : E.regions[5]? = some (g 22 + BitVec.ofNat 64 (8 * i), 32) := by rw [← e30]; rfl
  have hwx := cur_word hpre hperm (getD_mem (show w < cur.length by omega))
  have hwx' := cur_word hpre hperm (getD_mem (show i + j < cur.length by omega))
  have hwp := cur_word hpre hperm (getD_mem hpv.1)
  have hrr : E.regions[6 + j]? = some (szA sp x', 8) := by
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
    · rw [← e37]; rfl
    · rw [← e38]; rfl
    · rw [← e39]; rfl
  have Lx : E.load 5 (8 * j) 8 = BitVec.ofNat 64 x' := load_cur hr5 hvc (by omega)
  have Ls : E.load (6 + j) 0 8 = BitVec.ofNat 64 (sizes.getD x' 0) := load_size' hpre hrr hkeep hwx'.1
  have hbit : (lessN (.var 56) (.load (6 + j) 0 8) (.load 5 (8 * j) 8) (.var 28)).eval E =
      Sort4.bitv (q x') := by
    rw [eval_lessN, show (Sym.load (6 + j) 0 8).eval E = E.load (6 + j) 0 8 from rfl,
      show (Sym.load 5 (8 * j) 8).eval E = E.load 5 (8 * j) 8 from rfl, Ls, Lx,
      show (Sym.var 56).eval E = g 56 from rfl, show (Sym.var 28).eval E = g 28 from rfl, e56, e28,
      isLessV_key sizes hwx'.2 hwp.2 (size_lt hpre _) (size_lt hpre _)]
    rfl
  have hlr := List.length_eq_length_filter_add (l := cur.take (i + j)) q
  rw [List.length_take, Nat.min_eq_left (by omega)] at hlr
  have htake : cur.take (i + j) = cur.take w ++ [x] := by
    rw [← hw1]; exact take_succ_getD (by omega)
  -- the edge's ghosts
  have hk' := keeps_leaf hpre hS hA frameCut_sCut hreg.bornVS hm (ww_of_edgeOkF hok).1
  have e17' := e17_edge hA hok
  set g' := gOf σ' E with hg'
  have f : ∀ j, j ∈ lfJ ++ [28, 30, 33, 34, 36, 37, 38, 39, 40, 43, 44, 56] → g' j = g j :=
    fix_of hfix
  have fl : ∀ j, j ∈ lfJ → g' j = g j := fun j hj => f j (List.mem_append_left _ hj)
  have g3 : (Sym.var 3).eval E = reg m0 .rdx := hA.fixed.regs .rdx
  have e35' : g' 35 = BitVec.ofNat 64 x' := (gOf_sv h35).trans Lx
  have e55' : g' 55 = Sort4.bitv (q x') := (gOf_sv h55).trans hbit
  have e32' : g' 32 = BitVec.ofNat 64 ((cur.take (i + j)).filter q).length := by
    rw [hg', gOf_sv h32, cnt32, ev_add, ev_zext8 (E := E) (a := .var 55) (c := q x) e55,
      show (Sym.var 32).eval E = g 32 from rfl, e32, cnt_succ, htake]
  simp only [show j ≠ 4 by omega, ↓reduceIte, Nat.sub_zero] at e31
  have e54' : (Sym.ite (lessOf (lessN (.var 56) (.load (6 + j) 0 8) (.load 5 (8 * j) 8) (.var 28)))
      (.var 3) bse).eval E =
        if q x' then reg m0 .rdx else reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - (i + j + 1))) := by
    rw [ev_ite, eval_lessOf hbit, g3, hbse, e31,
      show cur.length - i = cur.length - (i + j + 1) + (j + 1) by omega, subK _ _ _ _ hcc]
  have e57' : g' 57 = reg m0 .rdx + BitVec.ofNat 64 (8 * slot q cur.length (cur.take (i + j)) x') := by
    rw [hg', gOf_sv h57, ev_add, ev_mul8, e54', ← gOf_sv h32 (E := E), ← hg', e32', ofNat_mul8', slot]
    by_cases hq : q x'
    · simp only [hq, ↓reduceIte]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      rw [addr_add]
      congr 2
      omega
  -- the store
  have hlr0 := List.length_eq_length_filter_add (l := cur.take w) q
  rw [List.length_take, Nat.min_eq_left (by omega)] at hlr0
  have hslot0 : slot q cur.length (cur.take w) x < cur.length := by
    unfold slot; split <;> omega
  have hslot : slot q cur.length (cur.take (i + j)) x' < cur.length := by
    unfold slot; split <;> omega
  obtain ⟨hlfs, hparts'⟩ := q_store hpre hS hA frameCut_sCut hm hww hW hlf hparts
    (by simp only [List.length_take]; omega) hslot0 (show E.regions[11]? = some (_, 8) by rw [← e57]; rfl)
    e35 hwx.2
  rw [← htake] at hparts'
  have hlf' := hlfs.ghosts fl
  have hP' : PQ L ℓ m0 sizes xs A cur B e c sp pp i t (j + 1) g' st'.data := by
    unfold PQ PQW
    rw [show i + (j + 1) - 1 = i + j by omega]
    refine ⟨hlf', hℓ0, hpv.ghosts fl, ?_, ?_, ?_, ?_, h31 _ (by omega) e31, e32', ?_, ht, hparts', ?_, hi4,
      by omega, by omega, e35', ?_, ?_, ?_, ?_, ?_, ?_, e55', e57'⟩ <;> rw [f _ (by decide)]
    exacts [e28, e43, e44, by rw [f 22 (by decide)]; exact e30, e34, by rw [f 22 (by decide)]; exact e33,
      e36, e37, e38, e39, e40, e56]
  obtain ⟨-, -, -, e28', e43', -, e30', -, -, -, -, -, -, -, -, -, -, e36', e37', e38', e39', e40', -⟩ :=
    _root_.id hP'
  obtain ⟨hreg', hba'⟩ := sCut_regs (ii := iB) (rb := rb) (rx := rx) (ry := ry) hpre hperm hlf'.1 e17'
    hlf'.2.1.1 e30' (by omega) hpv.1 e36' e37' e38' e39' e40' e57' hslot
  refine next_at hpre hS hA frameCut_sCut frameCut_sCut (List.mem_singleton_self _) hm hpc hok hreg' hba'
    (fun q hq => ?_) (fun q hq => by cases hq) hP'
  set E' := (sCut iB rb rx ry).envAt k g' st'.data
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  have h43' : E'.vars 43 = sp := (Coarsen.envAt_vars _ _ _ _ 43).trans e43'
  have hvc' : UsizesAt st'.data.dmem (g' 22) cur := by
    rw [hlf'.2.1.1]; exact (UsizesAt.split (UsizesAt.split hlf'.2.1.2.2.1).1).2
  have hr5' : E'.regions[5]? = some (g' 22 + BitVec.ofNat 64 (8 * i), 32) := by rw [← e30']; rfl
  change q ∈ clos2 ++ _ at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact clos2_al hpre (B := sCut iB rb rx ry) rfl e17' hlf'.1 hk' q hq
  simp only [szAlS, dAl, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact al_var (B' := sCut iB rb rx ry) (r := 5) 32 rfl
  · rw [base_of (B := sCut iB rb rx ry) (r := 6) (j := 36) (n := 8) rfl, z0, BitVec.add_zero]
    exact (ev_sizeAt (x := .load 5 0 8) h43' (load_cur (j := 0) hr5' hvc' (by omega))).trans e36'.symm
  · rw [base_of (B := sCut iB rb rx ry) (r := 7) (j := 37) (n := 8) rfl, z0, BitVec.add_zero]
    exact (ev_sizeAt (x := .load 5 (8 * 1) 8) h43' (load_cur (j := 1) hr5' hvc' (by omega))).trans
      e37'.symm
  · rw [base_of (B := sCut iB rb rx ry) (r := 8) (j := 38) (n := 8) rfl, z0, BitVec.add_zero]
    exact (ev_sizeAt (x := .load 5 (8 * 2) 8) h43' (load_cur (j := 2) hr5' hvc' (by omega))).trans
      e38'.symm
  · rw [base_of (B := sCut iB rb rx ry) (r := 9) (j := 39) (n := 8) rfl, z0, BitVec.add_zero]
    exact (ev_sizeAt (x := .load 5 (8 * 3) 8) h43' (load_cur (j := 3) hr5' hvc' (by omega))).trans
      e39'.symm
  · rw [base_of (B := sCut iB rb rx ry) (r := 10) (j := 40) (n := 8) rfl, z0, BitVec.add_zero]
    exact (ev_sizeAt (x := .var 28) h43' e28').trans e40'.symm
  · rw [base_of (B := sCut iB rb rx ry) (r := 11) (j := 57) (n := 8) rfl, z0, BitVec.add_zero]
    show (add64 (.var 54) (mul8 (.var 32))).eval E' = _
    rw [ev_add, ev_mul8, ev_gvar (c := sCut iB rb rx ry) (g := g') (d := st'.data) 54,
      ev_gvar (c := sCut iB rb rx ry) (g := g') (d := st'.data) 32, hg', gOf_sv h54, gOf_sv h32,
      gOf_sv h57, ev_add, ev_mul8]

/-! ## The instances -/

/-- **The unrolled loop's first store** and its second word's side (`q2`). -/
theorem q1_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) q1
      (Pq rt σ S m0 q1 (PQ L ℓ m0 sizes xs A cur B e c sp pp i t 1)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) q2
        (Pq rt σ S m0 q2 (PQ L ℓ m0 sizes xs A cur B e c sp pp i t 2)) g st (rtRel σ.own)) ∨ Stp st) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQ1 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (panic_false hc.1 (q_bound (iA := 164) (j := 1) hpre hA (by decide))).elim
  refine .done _ (.inl ⟨_, q_next (r := 7) (o := 8) (cc := 18446744073709551600)
    (bse := add64 (.var 31) (.lit 18446744073709551600)) hS hpre hA (by decide) hm hpc okQ1Q2
    wrQ1.2.1 wrQ1.2.2 rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · decide
  · decide
  · rw [ev_add]; rfl
  · intro y _ h
    rw [gOf_sv (s := .var 31) rfl]
    exact h


/-- **The unrolled loop's second store** and its third word's side (`q3`). -/
theorem q2_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) q2
      (Pq rt σ S m0 q2 (PQ L ℓ m0 sizes xs A cur B e c sp pp i t 2)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) q3
        (Pq rt σ S m0 q3 (PQ L ℓ m0 sizes xs A cur B e c sp pp i t 3)) g st (rtRel σ.own)) ∨ Stp st) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQ2 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (panic_false hc.1 (q_bound (iA := 180) (j := 2) hpre hA (by decide))).elim
  refine .done _ (.inl ⟨_, q_next (r := 8) (o := 16) (cc := 18446744073709551592)
    (bse := add64 (.var 31) (.lit 18446744073709551592)) hS hpre hA (by decide) hm hpc okQ2Q3
    wrQ2.2.1 wrQ2.2.2 rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · decide
  · decide
  · rw [ev_add]; rfl
  · intro y _ h
    rw [gOf_sv (s := .var 31) rfl]
    exact h

/-- **The unrolled loop's third store** and its fourth word's side (`q4`), RCX four words lower. -/
theorem q3_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) q3
      (Pq rt σ S m0 q3 (PQ L ℓ m0 sizes xs A cur B e c sp pp i t 3)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) q4
        (Pq rt σ S m0 q4 (PQ L ℓ m0 sizes xs A cur B e c sp pp i t 4)) g st (rtRel σ.own)) ∨ Stp st) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQ3 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (panic_false hc.1 (q_bound (iA := 196) (j := 3) hpre hA (by decide))).elim
  refine .done _ (.inl ⟨_, q_next (r := 9) (o := 24) (cc := 18446744073709551584)
    (bse := add64 (.lit 18446744073709551584) (.var 31)) hS hpre hA (by decide) hm hpc okQ3Q4
    wrQ3.2.1 wrQ3.2.2 rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · decide
  · decide
  · rw [ev_add, BitVec.add_comm]; rfl
  · intro y hy h
    obtain ⟨z, rfl⟩ : ∃ z, y = z + 4 := ⟨y - 4, by omega⟩
    rw [gOf_sv (s := add64 (.lit 18446744073709551584) (.var 31)) rfl, ev_add,
      show (if 3 + 1 = 4 then 4 else 0) = 4 from rfl]
    show BitVec.ofNat 64 18446744073709551584 + g 31 = _
    rw [h, BitVec.add_comm, subK _ _ _ _ (by decide), Nat.add_sub_cancel]
end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
