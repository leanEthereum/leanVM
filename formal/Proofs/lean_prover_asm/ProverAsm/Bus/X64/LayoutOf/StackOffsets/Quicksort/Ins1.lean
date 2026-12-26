module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.InsKit

/-!
# `quicksort`'s small sort: the first half's insertion, its head

The words of the first half past the `p` presorted ones are inserted one by one into the scratch
(`insertion_sort_shift_left` on the scratch's words `[0, n / 2)`). At `ia` the scratch's first `i`
words hold `keySort` of `xs`'s first `i` (`PIA`); `ia_step` stores `x = xs[i]` at the scratch's
word `i`, reads the word before it and both sizes (`ib`, `PIB`): the scratch's first `i + 1` words
are `L1 i = keySort (W xs 0 i) ++ [x]`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

/-- The scratch's first `i + 1` words during the insertion of `xs[i]`. -/
abbrev L1 (sizes xs : List Nat) (i : Nat) : List Nat := keySort sizes (W xs 0 i) ++ [xs.getD i 0]

/-- The facts of both halves' insertions: the small sort's, `p` presorted (ghost 32), `sizes`'
pointer and length (ghosts 43, 44). -/
def IBase [Kraken.Labels] (p : Nat) (m0 : MachineData) (sizes xs : List Nat) (e c sp : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  SF m0 xs e c g d ∧ 1 ≤ p ∧ p ≤ xs.length / 2 ∧ p ≤ 8 ∧ g 32 = BitVec.ofNat 64 p ∧ g 43 = sp ∧
    g 44 = BitVec.ofNat 64 sizes.length

/-- The first half's counters: `i` (ghost 24), `8 i` (25), `v`'s word `i` (26), the scratch's word
`i - 1` (27). -/
def Idx1 (m0 : MachineData) (i : Nat) (g : Nat → BitVec 64) : Prop :=
  g 24 = BitVec.ofNat 64 i ∧ g 25 = BitVec.ofNat 64 (8 * i) ∧
    g 26 = reg m0 .rdi + BitVec.ofNat 64 (8 * i) ∧ g 27 = reg m0 .rdx + BitVec.ofNat 64 (8 * (i - 1))

/-- The facts at `ia`: `p ≤ i < n / 2`, the scratch's first `i` words sorted, the second half's
first `p`. -/
def PIA [Kraken.Labels] (p i : Nat) (m0 : MachineData) (sizes xs : List Nat) (e c sp : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IBase p m0 sizes xs e c sp g d ∧ Idx1 m0 i g ∧ p ≤ i ∧ i < xs.length / 2 ∧
    Piece m0 d 0 (keySort sizes (W xs 0 i)) ∧
    Piece m0 d (xs.length / 2) (keySort sizes (W xs (xs.length / 2) p))

/-- The facts at `ib`: `x = xs[i]` (ghost 30) stored at the scratch's word `i`, the word before it
(31), their sizes' addresses (28, 29). -/
def PIB [Kraken.Labels] (p i : Nat) (m0 : MachineData) (sizes xs : List Nat) (e c sp : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IBase p m0 sizes xs e c sp g d ∧ Idx1 m0 i g ∧ p ≤ i ∧ i < xs.length / 2 ∧
    g 30 = BitVec.ofNat 64 (xs.getD i 0) ∧ g 31 = BitVec.ofNat 64 ((L1 sizes xs i).getD (i - 1) 0) ∧
    g 28 = sp + BitVec.ofNat 64 (xs.getD i 0) * BitVec.ofNat 64 8 ∧
    g 29 = sp + BitVec.ofNat 64 ((L1 sizes xs i).getD (i - 1) 0) * BitVec.ofNat 64 8 ∧
    Piece m0 d 0 (L1 sizes xs i) ∧
    Piece m0 d (xs.length / 2) (keySort sizes (W xs (xs.length / 2) p))

theorem frameCut_ia : FrameCut ia := ⟨rfl, fun q hq => by simpa [ia] using hq⟩
theorem frameCut_ib : FrameCut ib := ⟨rfl, fun q hq => by simpa [ib, ia] using hq⟩

theorem L1_length (sizes xs : List Nat) {i : Nat} (h : i ≤ xs.length) : (L1 sizes xs i).length = i + 1 := by
  simp [L1, length_keySort_W sizes xs (o := 0) (m := i) (by omega)]

/-- A word of `keySort (W xs 0 i)` is a word of `xs`. -/
theorem L1_get_mem {sizes xs : List Nat} {i r : Nat} (hi : i < xs.length) (hr : r ≤ i) :
    (L1 sizes xs i).getD r 0 ∈ xs := by
  have hl := L1_length sizes xs (i := i) (by omega)
  have hr' : r < (L1 sizes xs i).length := by rw [hl]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr', Option.getD_some]
  rcases List.mem_append.mp (List.getElem_mem hr') with h | h
  · exact mem_of_keySort_W h
  · rw [List.mem_singleton.mp h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- A word of `xs` is below `2^64` and an index of `sizes`. -/
theorem word_ok (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {x : Nat} (hx : x ∈ xs) :
    x < sizes.length ∧ x < 2 ^ 64 :=
  ⟨(pre_parts hpre).2.2.2.1 x hx, Nat.lt_trans ((pre_parts hpre).2.2.2.1 x hx) (slen_lt hpre)⟩

/-- **The regions of a cut of the insertion** whose regions are `rs0`, then two born regions 5 and
6, then read-only ones from 7 on. -/
theorem ins_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2} {g : Nat → BitVec 64}
    (hclo : Clo m0 e c g) (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128) (hrs : B.rs.take 5 = rs0)
    (hro : 0 ∉ B.ro ∧ 1 ∈ B.ro ∧ 2 ∈ B.ro ∧ 3 ∈ B.ro ∧ 4 ∈ B.ro) (hborn : B.born = [5, 6])
    {b5 b6 : BitVec 64} {n5 n6 : Nat} (h5 : (B.regions g)[5]? = some (b5, n5))
    (h6 : (B.regions g)[6]? = some (b6, n6)) (r5 : RegionOk σ S m0 B 5 b5 n5)
    (r6 : RegionOk σ S m0 B 6 b6 n6) (hap : Apart b5 n5 b6 n6)
    (hext : ∀ r, 7 ≤ r → ∀ b n, (B.regions g)[r]? = some (b, n) → RegionOk σ S m0 B r b n) :
    RegsOk σ S m0 B g ∧ BornApart B g := by
  refine ⟨fun r b n hbr => ?_, fun r r2 b b2 n n2 hne hr hr2 hb hb2 => ?_⟩
  · by_cases hr : r < 5
    · exact rs0_ok hpre hrs hro (by simp [hborn]) e17 hclo hr hbr
    · by_cases h7 : 7 ≤ r
      · exact hext r h7 b n hbr
      · obtain rfl | rfl : r = 5 ∨ r = 6 := by omega
        · rw [h5] at hbr; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr); exact r5
        · rw [h6] at hbr; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr); exact r6
  · rw [hborn] at hr hr2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    rcases hr with rfl | rfl <;> rcases hr2 with rfl | rfl
    · exact absurd rfl hne
    · rw [h5] at hb; rw [h6] at hb2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
      exact hap
    · rw [h6] at hb; rw [h5] at hb2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
      exact Apart.symm' hap
    · exact absurd rfl hne

/-- **The regions of a cut of the insertion** whose regions are `rs0`, then one born region 5, then
read-only ones from 6 on. -/
theorem ins_regs1 (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2} {g : Nat → BitVec 64}
    (hclo : Clo m0 e c g) (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128) (hrs : B.rs.take 5 = rs0)
    (hro : 0 ∉ B.ro ∧ 1 ∈ B.ro ∧ 2 ∈ B.ro ∧ 3 ∈ B.ro ∧ 4 ∈ B.ro) (hborn : B.born = [5])
    {b5 : BitVec 64} {n5 : Nat} (h5 : (B.regions g)[5]? = some (b5, n5))
    (r5 : RegionOk σ S m0 B 5 b5 n5)
    (hext : ∀ r, 6 ≤ r → ∀ b n, (B.regions g)[r]? = some (b, n) → RegionOk σ S m0 B r b n) :
    RegsOk σ S m0 B g ∧ BornApart B g := by
  refine ⟨fun r b n hbr => ?_, fun r r2 b b2 n n2 hne hr hr2 _ _ => ?_⟩
  · by_cases hr : r < 5
    · exact rs0_ok hpre hrs hro (by simp [hborn]) e17 hclo hr hbr
    · by_cases h6 : 6 ≤ r
      · exact hext r h6 b n hbr
      · obtain rfl : r = 5 := by omega
        rw [h5] at hbr; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr); exact r5
  · rw [hborn, List.mem_singleton] at hr hr2
    exact absurd (hr.trans hr2.symm) hne

/-- **`ia`'s regions**: `rs0`, `v`'s word `i` and the scratch's words `i - 1`, `i`, born. -/
theorem ia_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64} {i : Nat}
    (hclo : Clo m0 e c g) (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128) (hN : xs.length ≤ 32)
    (h1 : 1 ≤ i) (hi : i < xs.length / 2) (hx : Idx1 m0 i g) :
    RegsOk σ S m0 ia g ∧ BornApart ia g := by
  have hroom := room hpre hN
  obtain ⟨-, -, e26, e27⟩ := hx
  refine ins_regs hpre hclo e17 rfl (by decide) rfl (b5 := g 26) (b6 := g 27) rfl rfl ?_ ?_ ?_
    fun r hr b n hbr => absurd hbr (by rw [Cut.regions_get, List.getElem?_eq_none (by simp [ia, rs0]; omega)]; simp)
  · rw [e26]; exact v_born hpre (j := i) (m := 1) (by decide) (by decide) (by decide) (by omega)
  · rw [e27]; exact s_born hpre (j := i - 1) (m := 2) (by decide) (by decide) (by decide) (by omega)
  · rw [e26, e27]
    exact vs_apart hpre (j := i) (m := 1) (j' := i - 1) (m' := 2) (by omega) (by omega)
      (by decide) (by decide)

/-- **`ia`'s aliases.** -/
theorem ia_al (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64} {d : MachineData}
    {i : Nat} (hclo : Clo m0 e c g) (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi) (e3 : g 3 = reg m0 .rdx) (h1 : 1 ≤ i) (hx : Idx1 m0 i g)
    (hk : Keeps σ S m0 d.dmem) {B : Cut2} (hrs : B.rs.take 7 = ia.rs) :
    ∀ q ∈ ia.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨e24, -, e26, e27⟩ := hx
  have hr : ∀ r < 7, B.rs[r]? = ia.rs[r]? := fun r hr => by rw [← List.getElem?_take_of_lt hr, hrs]
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · have h5 : (B.rs.take 7).take 5 = rs0 := by rw [hrs]; rfl
    rw [List.take_take, show min 5 7 = 5 from rfl] at h5
    exact clos2_al hpre h5 e17 hclo hk q hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show (add64 (.var 22) (mul8 (.var 24))).eval _ = _ + BitVec.ofInt 64 0
      rw [ev_add, ev_mul8, base_of (hr 5 (by decide))]
      show g 22 + g 24 * _ = g 26 + _
      rw [e22, e24, e26, ofNat_mul8']; exact (BitVec.add_zero _).symm
    · show (add64 (.var 3) (mul8 (.var 24))).eval _ = _ + BitVec.ofInt 64 8
      rw [ev_add, ev_mul8, base_of (hr 6 (by decide))]
      show g 3 + g 24 * _ = g 27 + _
      rw [e3, e24, e27, ofNat_mul8', show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i - 1) + 8 = 8 * i by omega]

/-- **`ib`'s regions**: `ia`'s, the two sizes' words, read only. -/
theorem ib_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64} {i x y : Nat}
    (hclo : Clo m0 e c g) (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128) (hN : xs.length ≤ 32)
    (h1 : 1 ≤ i) (hi : i < xs.length / 2) (hx : Idx1 m0 i g) (hxs : x < sizes.length)
    (hys : y < sizes.length) (e28 : g 28 = sp + BitVec.ofNat 64 x * BitVec.ofNat 64 8)
    (e29 : g 29 = sp + BitVec.ofNat 64 y * BitVec.ofNat 64 8) :
    RegsOk σ S m0 ib g ∧ BornApart ib g := by
  have hroom := room hpre hN
  obtain ⟨-, -, e26, e27⟩ := hx
  refine ins_regs hpre hclo e17 rfl (by decide) rfl (b5 := g 26) (b6 := g 27) rfl rfl ?_ ?_ ?_
    fun r hr b n hbr => ?_
  · rw [e26]; exact v_born hpre (j := i) (m := 1) (by decide) (by decide) (by decide) (by omega)
  · rw [e27]; exact s_born hpre (j := i - 1) (m := 2) (by decide) (by decide) (by decide) (by omega)
  · rw [e26, e27]
    exact vs_apart hpre (j := i) (m := 1) (j' := i - 1) (m' := 2) (by omega) (by omega)
      (by decide) (by decide)
  · match r, hr, hbr with
    | 7, _, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e28]; exact size_regionOk hpre (by decide) (by decide) hxs
    | 8, _, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e29]; exact size_regionOk hpre (by decide) (by decide) hys
    | r + 9, _, hbr => cases hbr

omit [Host] in
/-- One `usize`. -/
theorem usizes_one {d : DataMem} {b : BitVec 64} {x : Nat} (hnw : NoWrap b 8) (h : UsizeAt d b x) :
    UsizesAt d b [x] :=
  ⟨by simpa using hnw, fun i hi => by
    obtain rfl : i = 0 := by simpa using hi
    simpa [off] using h⟩

/-- **`ia` to `ib`**: `xs[i]` stored at the scratch's word `i`, the word before it read; both words
are indices of `sizes` (the bounds checks' panics refuted). -/
theorem ia_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {p i : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) ia (Pq rt σ S m0 ia (PIA p i m0 sizes xs e c sp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ib (Pq rt σ S m0 ib (PIB p i m0 sizes xs e c sp)) g st (rtRel σ.own))
      st := by
  obtain ⟨-, -, -, -, hb, hx, hpi, hiH, hp0, hpH⟩ := hA.p
  obtain ⟨hsf, h1p, hpH', hp8, e32, e43, e44⟩ := hb
  obtain ⟨hclo, e22, e23, h2, hN, hv⟩ := hsf
  obtain ⟨e24, e25, e26, e27⟩ := hx
  have hroom := room hpre hN
  have hkeep := keeps_at hpre hS hA frameCut_ia
  have e17 := base17 hA
  have e3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have h1 : 1 ≤ i := by omega
  have hilen : i < xs.length := by omega
  have hKl : (keySort sizes (W xs 0 i)).length = i := length_keySort_W _ _ (by omega)
  obtain ⟨hxs, hx64⟩ := word_ok hpre (getD_mem hilen)
  have hy : (L1 sizes xs i).getD (i - 1) 0 = (keySort sizes (W xs 0 i)).getD (i - 1) 0 :=
    getD_left (by omega)
  obtain ⟨hys, hy64⟩ := word_ok hpre (L1_get_mem (sizes := sizes) hilen (r := i - 1) (by omega))
  rw [hy] at hys hy64
  set E := ia.envAt k g st.data with hE
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 (xs.getD i 0) :=
    Sort4.load_elem (show E.regions[5]? = _ from (by show some (g 26, 8) = _; rw [e26])) hv hilen
  have L6 : E.load 6 0 8 = BitVec.ofNat 64 ((keySort sizes (W xs 0 i)).getD (i - 1) 0) :=
    load_piece (o := 0) (t := i - 1) (by show some (g 27, 16) = _; rw [e27, Nat.zero_add]) hp0
      (by omega)
  have hslen := slen_lt hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wIa ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · refine (panic_false hc.1 ?_).elim
    show (E.load 5 0 8).toNat < (g 44).toNat
    rw [L5, e44, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64, Nat.mod_eq_of_lt hslen]
    exact hxs
  · refine (panic_false hc.1 ?_).elim
    show (E.load 6 0 8).toNat < (g 44).toNat
    rw [L6, e44, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy64, Nat.mod_eq_of_lt hslen]
    exact hys
  · obtain ⟨hwr, hww⟩ := wrIa
    set g' := gOf σIb E with hg'
    have hso := hm.sameOutside_within hA.wf hww
    have hR : ∀ a, InLim E [(6, 8, 16)] a →
        InRange (reg m0 .rdx + BitVec.ofNat 64 (8 * i)) 8 a ∨ FrameByte m0 a := fun a h => by
      have := inLim_word hpre (r := 6) (lo := 8) (b := i - 1) (by decide) (by omega)
        (show E.regions[6]? = some (_, 16) from (by show some (g 27, 16) = _; rw [e27])) h
      exact .inl (by rwa [show i - 1 + 8 / 8 = i by omega] at this)
    have hword : UsizeAt st'.data.dmem (reg m0 .rdx + BitVec.ofNat 64 (8 * i)) (xs.getD i 0) := by
      have := Coarsen.usize_leaf (off := 8) hm (show E.regions[6]? = some (g 27, 16) from rfl)
        (by decide) hwr
      rwa [show (Sym.load 5 0 8).eval E = E.load 5 0 8 from rfl, L5, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hx64, e27, addr_add,
        show 8 * (i - 1) + 8 = 8 * i by omega] at this
    have hnws := (s_region hpre).1.1
    unfold NoWrap at hnws
    have hp0' := piece_keep' hpre (w := i) hso hR hS hp0 (by omega) (by omega) (.inr (by omega))
    have hL1 : Piece m0 st'.data 0 (L1 sizes xs i) :=
      UsizesAt.append hp0' (by
        rw [hKl, addr_add, Nat.zero_add]
        exact usizes_one (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) hword)
        (by unfold NoWrap; rw [L1_length _ _ (by omega)]; simp only [Nat.mul_zero]
            rw [toNat_add_ofNat _ _ (by omega)]; omega)
    have e30 : g' 30 = BitVec.ofNat 64 (xs.getD i 0) := L5
    have e31 : g' 31 = BitVec.ofNat 64 ((L1 sizes xs i).getD (i - 1) 0) := by rw [hy]; exact L6
    have e28 : g' 28 = sp + BitVec.ofNat 64 (xs.getD i 0) * BitVec.ofNat 64 8 := by
      show (sizeAt (.load 5 0 8)).eval E = _
      rw [sizeAt, ev_add, ev_mul8]; show g 43 + E.load 5 0 8 * _ = _; rw [e43, L5]
    have e29 : g' 29 = sp + BitVec.ofNat 64 ((L1 sizes xs i).getD (i - 1) 0) * BitVec.ofNat 64 8 := by
      show (sizeAt (.load 6 0 8)).eval E = _
      rw [sizeAt, ev_add, ev_mul8]; show g 43 + E.load 6 0 8 * _ = _; rw [e43, L6, hy]
    have hx' : Idx1 m0 i g' := ⟨e24, e25, e26, e27⟩
    obtain ⟨hreg', hba'⟩ := ib_regs hpre (g := g') hclo e17 hN h1 hiH hx' hxs (hy ▸ hys) e28 e29
    have hk' := keeps_leaf hpre hS hA frameCut_ia (hA.p.2.2.1.bornVS) hm (ww_of_edgeOkF okIaIb).1
    refine .done _ ⟨g', next_at hpre hS hA frameCut_ia frameCut_ib (by decide) hm hpc okIaIb hreg' hba'
      (fun q hq => ?_) (fun q hq => by cases hq)
      ⟨⟨⟨hclo, e22, e23, h2, hN, v_keep' hpre hso
        (fun a h => (hR a h).imp_left fun h => ⟨i, by omega, h⟩) hS hv⟩, h1p, hpH', hp8, e32, e43, e44⟩,
        hx', hpi, hiH, e30, e31, e28, e29, hL1,
        piece_keep' hpre (w := i) hso hR hS hpH (by rw [length_keySort_W _ _ (by omega)]; omega)
          (by omega) (.inl (by omega))⟩⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact ia_al (k := k) (g := g') hpre hclo e17 e22 e3 h1 hx' hk' (B := ib) rfl q hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
      rcases hq with rfl | rfl | rfl
      · show (sizeAt (.var 30)).eval _ = _ + BitVec.ofInt 64 0
        rw [sizeAt, ev_add, ev_mul8, base_of (B := ib) (r := 7) rfl, z0, BitVec.add_zero]
        show g 43 + g' 30 * _ = g' 28
        rw [e28, e30, e43]
      · show (sizeAt (.var 31)).eval _ = _ + BitVec.ofInt 64 0
        rw [sizeAt, ev_add, ev_mul8, base_of (B := ib) (r := 8) rfl, z0, BitVec.add_zero]
        show g 43 + g' 31 * _ = g' 29
        rw [e29, e31, e43]
      · show (add64 (.var 3) (.var 25)).eval _ = _ + BitVec.ofInt 64 8
        rw [ev_add, base_of (B := ib) (r := 6) rfl]
        show g' 3 + g' 25 = g' 27 + _
        show g 3 + g 25 = g 27 + _
        rw [e3, e25, e27, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc,
          ← BitVec.ofNat_add, show 8 * (i - 1) + 8 = 8 * i by omega]

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
