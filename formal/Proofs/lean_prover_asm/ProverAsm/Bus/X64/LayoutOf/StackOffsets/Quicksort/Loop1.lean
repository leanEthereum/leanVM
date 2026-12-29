module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Presorted

/-!
# `quicksort`'s small sort: the first half's insertion loop

`x = xs[i]` is inserted into the scratch's first `i` words, `keySort` of `xs`'s first `i`: with
`L = L1 i` (those words, then `x`), the hole moves left from `i` (`Hole1`: the scratch's first `i + 1`
words are `holeAt L h i y`, `x` below each word it passed). `ib_step` compares `x` with the word
before it: not below, `x` stays; below, that word moves right, and the hole is at `i - 1`: at `0`
(`z1`) or the inner loop's read (`ic`, `PIC`: the hole at `j - 1`, `2 ≤ j`). `ic_step` reads the
word before the hole (`id`, `PID`); `id_step` compares: `x` below it, it moves right (to `z1` or
back to `ic`); else `x` fills the hole. `z1_step` stores `x` at `0`. Each fill leaves the scratch's
first `i + 1` words `keySort` of `xs`'s first `i + 1` (`ins_done`); then the next word (`ia`), the
second half (`ja`) or the final merge (`x`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- The hole at `h` holding `y` in the scratch's first `i + 1` words, `L1 i` there before;
`x = xs[i]` below each word it passed. -/
def Hole1 (sizes xs : List Nat) (i h y : Nat) (m0 d : MachineData) : Prop :=
  Piece m0 d 0 (holeAt (L1 sizes xs i) h i y) ∧
    ∀ r, h ≤ r → r < i → KeyLt sizes (xs.getD i 0) ((L1 sizes xs i).getD r 0)

/-- The facts at `z1`: the hole at `0`, `x` (ghost 30) below every word before it. -/
def PZ1 [Kraken.Labels] (p i : Nat) (m0 : MachineData) (sizes xs : List Nat) (e c sp : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IBase p m0 sizes xs e c sp g d ∧ Idx1 m0 i g ∧ p ≤ i ∧ i < xs.length / 2 ∧
    g 30 = BitVec.ofNat 64 (xs.getD i 0) ∧ Hole1 sizes xs i 0 ((L1 sizes xs i).getD 0 0) m0 d ∧
    Piece m0 d (xs.length / 2) (keySort sizes (W xs (xs.length / 2) p))

/-- The facts at `ic`: the hole at `j - 1` (`8 j`, ghost 33), `x`'s size (34), the scratch's word
`j - 2` (35). -/
def PIC [Kraken.Labels] (p i j : Nat) (m0 : MachineData) (sizes xs : List Nat) (e c sp : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IBase p m0 sizes xs e c sp g d ∧ Idx1 m0 i g ∧ p ≤ i ∧ i < xs.length / 2 ∧ 2 ≤ j ∧ j ≤ i ∧
    g 30 = BitVec.ofNat 64 (xs.getD i 0) ∧ g 33 = BitVec.ofNat 64 (8 * j) ∧
    g 34 = BitVec.ofNat 64 (sizes.getD (xs.getD i 0) 0) ∧
    g 35 = reg m0 .rdx + BitVec.ofNat 64 (8 * (j - 2)) ∧
    Hole1 sizes xs i (j - 1) ((L1 sizes xs i).getD (j - 1) 0) m0 d ∧
    Piece m0 d (xs.length / 2) (keySort sizes (W xs (xs.length / 2) p))

/-- The facts at `id`: `ic`'s, the word `y` before the hole (ghost 37), its size's address (36). -/
def PID [Kraken.Labels] (p i j : Nat) (m0 : MachineData) (sizes xs : List Nat) (e c sp : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PIC p i j m0 sizes xs e c sp g d ∧ g 37 = BitVec.ofNat 64 ((L1 sizes xs i).getD (j - 2) 0) ∧
    g 36 = sp + BitVec.ofNat 64 ((L1 sizes xs i).getD (j - 2) 0) * BitVec.ofNat 64 8

theorem frameCut_z1 : FrameCut z1 := ⟨rfl, fun q hq => by simpa [z1] using hq⟩
theorem frameCut_ic : FrameCut ic := ⟨rfl, fun q hq => by simpa [ic] using hq⟩
theorem frameCut_id : FrameCut id := ⟨rfl, fun q hq => by simpa [id, ic] using hq⟩
theorem id_rs : id.rs.take 6 = ic.rs := rfl

/-! ## The code's arithmetic -/

/-- `x + 8 a - 16`, `-16` as the code's literal. -/
theorem add_m16 (x : BitVec 64) {a : Nat} (ha : 2 ≤ a) :
    x + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 18446744073709551600 =
      x + BitVec.ofNat 64 (8 * (a - 2)) := by
  rw [show 8 * a = 8 * (a - 2) + 16 by omega, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
    show BitVec.ofNat 64 16 + BitVec.ofNat 64 18446744073709551600 = 0#64 from rfl, BitVec.add_zero]

/-- `-8 + 8 a`. -/
theorem m8_add {a : Nat} (ha : 1 ≤ a) :
    BitVec.ofNat 64 18446744073709551608 + BitVec.ofNat 64 (8 * a) = BitVec.ofNat 64 (8 * (a - 1)) := by
  rw [show 8 * a = 8 * (a - 1) + 8 by omega, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_assoc,
    show BitVec.ofNat 64 8 + BitVec.ofNat 64 18446744073709551608 = 0#64 from rfl, BitVec.add_zero]

/-- The presorted length's bytes as the code computes them. -/
theorem pres8_eval [Kraken.Labels] {E : Env} {p : Nat} (h : E.vars 32 = BitVec.ofNat 64 p) (hp : p ≤ 8) :
    (Sym.un .trunc .W32 (.bin .mul .W64 (.var 32) (.lit 8))).eval E = BitVec.ofNat 64 (8 * p) := by
  show UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (E.vars 32) (BitVec.ofNat 64 8)) = _
  rw [h]
  interval_cases p <;> rfl

section
variable [Kraken.Labels] {E : Env} {n : Nat}

/-- `i + 1 = n / 2`. -/
theorem cond_last (h23 : E.vars 23 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) {i : Nat}
    (h24 : E.vars 24 = BitVec.ofNat 64 i) (hi : i + 1 < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.var 24) (.lit 1)) half).eval E = decide (i + 1 = n / 2) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (E.vars 24) (BitVec.ofNat 64 1)) (half.eval E) = _
  rw [h24, Coarsen.add64, ← BitVec.ofNat_add, ev_half h23 hn, eq_nat hi (by omega)]

/-- A ghost equal to a word count's bytes, against a literal. -/
theorem cond_eq8 {v : Sym} {a b : Nat} (hv : v.eval E = BitVec.ofNat 64 (8 * a))
    (ha : 8 * a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (SBool.cmp .eq .W64 v (.lit b)).eval E = decide (8 * a = b) := by
  show CmpOp.apply .eq .W64 (v.eval E) (BitVec.ofNat 64 b) = _
  rw [hv, eq_nat ha hb]

end

/-! ## The scratch's first words -/

theorem L1_getD_lt {sizes xs : List Nat} {i r : Nat} (hi : i ≤ xs.length) (hr : r < i) :
    (L1 sizes xs i).getD r 0 = (keySort sizes (W xs 0 i)).getD r 0 :=
  getD_left (by rw [length_keySort_W _ _ (by omega)]; exact hr)

theorem L1_getD_self {sizes xs : List Nat} {i : Nat} (hi : i ≤ xs.length) :
    (L1 sizes xs i).getD i 0 = xs.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right
    (by rw [length_keySort_W _ _ (by omega)]), length_keySort_W _ _ (by omega), Nat.sub_self]; rfl

/-- **The insertion of `xs[i]` done**, the hole at `h`. -/
theorem fill1 {sizes xs : List Nat} {i h : Nat} (hi : i < xs.length) (hh : h ≤ i)
    (hlo : 0 < h → ¬KeyLt sizes (xs.getD i 0) ((L1 sizes xs i).getD (h - 1) 0))
    (hhi : ∀ r, h ≤ r → r < i → KeyLt sizes (xs.getD i 0) ((L1 sizes xs i).getD r 0)) :
    holeAt (L1 sizes xs i) h i (xs.getD i 0) = keySort sizes (W xs 0 (i + 1)) := by
  have := ins_done sizes xs (o := 0) (i := i) (h := h) (by omega) hh
    (fun h0 => by rw [Nat.zero_add, ← L1_getD_lt (by omega) (by omega)]; exact hlo h0)
    (fun r h1 h2 => by rw [Nat.zero_add, ← L1_getD_lt (by omega) h2]; exact hhi r h1 h2)
  simpa only [Nat.zero_add] using this

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-! ## The next word -/

/-- **A leaf to the next word's head** (`σIaN`), the scratch's first `i + 1` words sorted. -/
theorem ia_next (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut A) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + ia.i)) (hok : edgeOkF 18 σIaN A ia 5 Sy (writable A) = true)
    {p i : Nat} (hb : IBase p m0 sizes xs e c sp g st'.data) (hx : Idx1 m0 i g) (hpi : p ≤ i)
    (hi : i + 1 < xs.length / 2) (h0 : Piece m0 st'.data 0 (keySort sizes (W xs 0 (i + 1))))
    (hH : Piece m0 st'.data (xs.length / 2) (keySort sizes (W xs (xs.length / 2) p))) :
    At2 k m0 128 (Out σ S m0) (Hv m0) ia (Pq rt σ S m0 ia (PIA p (i + 1) m0 sizes xs e c sp))
      (gOf σIaN (A.envAt k g st.data)) st' (rtRel σ.own) := by
  obtain ⟨-, -, hregA, -, -⟩ := hA.p
  obtain ⟨hww, -⟩ := ww_of_edgeOkF hok
  have hk' := keeps_leaf hpre hS hA hcA hregA.bornVS hm hww
  obtain ⟨⟨hclo, e22, e23, h2, hN, hv⟩, h1p, hpH, hp8, e32, e43, e44⟩ := hb
  obtain ⟨e24, e25, e26, e27⟩ := hx
  set E := A.envAt k g st.data
  set g' := gOf σIaN E
  have hclo' : Clo m0 e c g' := hclo
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 128 := by have := base17 hA; exact this
  have e3 : g' 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have e22' : g' 22 = reg m0 .rdi := e22
  have hx' : Idx1 m0 (i + 1) g' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (add64 (.var 24) (.lit 1)).eval E = _
      rw [ev_add]; show g 24 + BitVec.ofNat 64 1 = _; rw [e24, ← BitVec.ofNat_add]
    · show (add64 (.lit 8) (.var 25)).eval E = _
      rw [ev_add]; show BitVec.ofNat 64 8 + g 25 = _
      rw [e25, ← BitVec.ofNat_add, show 8 + 8 * i = 8 * (i + 1) by omega]
    · show (add64 (.var 26) (.lit 8)).eval E = _
      rw [ev_add]; show g 26 + BitVec.ofNat 64 8 = _
      rw [e26, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * i + 8 = 8 * (i + 1) by omega]
    · show (add64 (.var 27) (.lit 8)).eval E = _
      rw [ev_add]; show g 27 + BitVec.ofNat 64 8 = _
      rw [e27, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i - 1) + 8 = 8 * (i + 1 - 1) by omega]
  obtain ⟨hreg, hba⟩ := ia_regs hpre hclo' e17 hN (by omega) hi hx'
  exact next_at hpre hS hA hcA frameCut_ia (by decide) hm hpc hok hreg hba
    (ia_al (k := k) hpre hclo' e17 e22' e3 (by omega) hx' hk' (B := ia) rfl) (fun q hq => by cases hq)
    ⟨⟨⟨hclo, e22, e23, h2, hN, hv⟩, h1p, hpH, hp8, e32, e43, e44⟩, hx', by omega, hi, h0, hH⟩

/-- `v`'s word `j` as a region `r` of a leaf's environment: the final merge's written range. -/
theorem v_word_lim (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {E : Env} {r j : Nat}
    (hj : j < xs.length) (hr : E.regions[r]? = some (reg m0 .rdi + BitVec.ofNat 64 (8 * j), 8)) :
    (∀ t < 8, InLim E [(r, 0, 8)] (reg m0 .rdi + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 t)) ∧
      ∀ a, InLim E [(r, 0, 8)] a → VS m0 a := by
  have hnwv := (v_region hpre).1.1
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  unfold NoWrap at hnwv
  rw [hn] at hnwv
  have hb : (reg m0 .rdi + BitVec.ofNat 64 (8 * j)).toNat = (reg m0 .rdi).toNat + 8 * j :=
    toNat_add_ofNat _ _ (by omega)
  refine ⟨fun t ht => ?_, fun a ⟨q, hq, b, sz, hbq, h1, h2⟩ => ?_⟩
  · have ht' : (reg m0 .rdi + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 t).toNat =
        (reg m0 .rdi).toNat + 8 * j + t := by rw [toNat_add_ofNat _ _ (by rw [hb]; omega), hb]
    exact ⟨(r, 0, 8), List.mem_singleton_self _, _, _, hr, by simp only; omega, by simp only; omega⟩
  · rw [List.mem_singleton] at hq
    subst hq
    rw [hr, Option.some.injEq, Prod.mk.injEq] at hbq
    obtain ⟨rfl, rfl⟩ := hbq
    simp only at h1 h2
    refine .inl ?_
    rw [inRange_iff (by rw [hn]; omega), hn]
    omega

/-- The outcomes once the first half's word `i` is in place: the next word, the second half, the
final merge. -/
abbrev Fin1 [Kraken.Labels] (Stp : MachineState → Prop)
    (k : Nat) (rt : Runtime) (σ : RtState) (S p i : Nat) (m0 : MachineData)
    (sizes xs : List Nat) (e c sp : BitVec 64) (st : MachineState) : Prop :=
  (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ia (Pq rt σ S m0 ia (PIA p (i + 1) m0 sizes xs e c sp)) g st (rtRel σ.own)) ∨
    (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ja (Pq rt σ S m0 ja (PJA p p m0 sizes xs e c sp)) g st (rtRel σ.own)) ∨
    (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) x (Pq rt σ S m0 x (PX m0 sizes xs)) g st (rtRel σ.own)) ∨ Stp st

/-- **A leaf from an insertion to the second half's** (`σJaG`), the first half sorted. -/
theorem ja_next (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut A) (hAs : A.rs.take 5 = rs0) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + ja.i)) (hok : edgeOkF 18 σJaG A ja 5 Sy (writable A) = true)
    {p : Nat} (hb : IBase p m0 sizes xs e c sp g st'.data) (hr : p < xs.length - xs.length / 2)
    (h0 : Piece m0 st'.data 0 (keySort sizes (W xs 0 (xs.length / 2))))
    (hH : Piece m0 st'.data (xs.length / 2) (keySort sizes (W xs (xs.length / 2) p))) :
    At2 k m0 128 (Out σ S m0) (Hv m0) ja (Pq rt σ S m0 ja (PJA p p m0 sizes xs e c sp))
      (gOf σJaG (A.envAt k g st.data)) st' (rtRel σ.own) :=
  have ⟨hsf, h1p, hpH, hp8, e32, _⟩ := hb
  to_ja hpre hS hA hcA hAs hm hpc (pres := .var 32) e32 (pres8_eval e32 hp8) hok hsf h1p hp8 hpH hr
    h0 hH

/-- **A leaf storing one word of the scratch**, the word `w` (at `lo` of region `r`, which starts
at the scratch's word `b`), and maybe the frame. -/
theorem store1 (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut A) (hm : Match (A.envAt k g st.data) Sy st'.data) {r b n lo w val : Nat}
    {v : Sym} (hr : (A.envAt k g st.data).regions[r]? = some (reg m0 .rdx + BitVec.ofNat 64 (8 * b), n))
    (hlo : lo % 8 = 0) (hw : w = b + lo / 8) (hn : lo + 8 ≤ n) (hroom : w + 1 ≤ (reg m0 .rcx).toNat)
    (hwr : WritesW Sy r lo v) {lim : List (Nat × Nat × Nat)} (hww : writesWithin Sy lim = true)
    (hlim : ∀ a, InLim (A.envAt k g st.data) lim a →
      InLim (A.envAt k g st.data) [(r, lo, lo + 8)] a ∨ InLim (A.envAt k g st.data) [(0, 0, 128)] a)
    (hv : (v.eval (A.envAt k g st.data)).toNat = val) :
    UsizeAt st'.data.dmem (reg m0 .rdx + BitVec.ofNat 64 (8 * w)) val ∧
      SameOutside st.data.dmem st'.data.dmem
        (fun a => InRange (reg m0 .rdx + BitVec.ofNat 64 (8 * w)) 8 a ∨ FrameByte m0 a) := by
  have hso := hm.sameOutside_within hA.wf hww
  have hnws := (s_region hpre).1.1
  unfold NoWrap at hnws
  refine ⟨?_, fun a ha => hso a fun h => ha ?_⟩
  · have := Coarsen.usize_leaf (off := lo) hm hr hn hwr
    rwa [hv, addr_add, show 8 * b + lo = 8 * w by omega] at this
  · rcases hlim a h with h | h
    · exact .inl (hw ▸ inLim_word hpre hlo (by omega) hr h)
    · exact .inr (dirty_frame hA hcA h)

/-- **A leaf at `z1`**, the hole at `0`. -/
theorem z1_at (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut A) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + z1.i)) (hok : edgeOkF 18 [] A z1 5 Sy (writable A) = true)
    {p i : Nat} (hP : PZ1 p i m0 sizes xs e c sp (gOf [] (A.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) z1 (Pq rt σ S m0 z1 (PZ1 p i m0 sizes xs e c sp))
      (gOf [] (A.envAt k g st.data)) st' (rtRel σ.own) := by
  obtain ⟨-, -, hregA, -, -⟩ := hA.p
  obtain ⟨hww, -⟩ := ww_of_edgeOkF hok
  have hk' := keeps_leaf hpre hS hA hcA hregA.bornVS hm hww
  have hclo := hP.1.1.1
  have hroom := room hpre hP.1.1.2.2.2.2.1
  set g' := gOf [] (A.envAt k g st.data)
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 128 := by have := base17 hA; exact this
  have e3 : g' 3 = reg m0 .rdx + BitVec.ofNat 64 (8 * 0) := by
    show g 3 = _; rw [show g 3 = reg m0 .rdx from hA.fixed.regs .rdx]; simp
  have r5 : RegionOk σ S m0 z1 5 (g' 3) 8 := by
    rw [e3]; exact s_born hpre (j := 0) (m := 1) (by decide) (by decide) (by decide) (by omega)
  obtain ⟨hreg, hba⟩ := ins_regs1 hpre (B := z1) hclo e17 rfl (by decide) rfl (b5 := g' 3) rfl r5
    fun r hr b n hbr => absurd hbr (by
      rw [Cut.regions_get, List.getElem?_eq_none (by simp [z1, rs0]; omega)]; simp)
  refine next_at hpre hS hA hcA frameCut_z1 (by decide) hm hpc hok hreg hba (fun q hq => ?_)
    (fun q hq => by cases hq) hP
  rcases List.mem_append.mp hq with hq | hq
  · exact clos2_al hpre (B := z1) rfl e17 hclo hk' q hq
  · rw [List.mem_singleton] at hq
    subst hq
    show g' 3 = (z1.envAt k g' st'.data).base 5 + BitVec.ofInt 64 0
    rw [base_of (B := z1) (r := 5) rfl]
    exact (BitVec.add_zero _).symm

/-- **`ic`'s aliases**, at a cut whose regions start with `ic`'s. -/
theorem ic_al (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    {d : MachineData} {j : Nat} (hclo : Clo m0 e c g) (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e3 : g 3 = reg m0 .rdx) (h2 : 2 ≤ j) (e33 : g 33 = BitVec.ofNat 64 (8 * j))
    (e35 : g 35 = reg m0 .rdx + BitVec.ofNat 64 (8 * (j - 2))) (hk : Keeps σ S m0 d.dmem) {B : Cut2}
    (hrs : B.rs.take 6 = ic.rs) :
    ∀ q ∈ ic.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · have h5 : (B.rs.take 6).take 5 = rs0 := by rw [hrs]; rfl
    rw [List.take_take, show min 5 6 = 5 from rfl] at h5
    exact clos2_al hpre h5 e17 hclo hk q hq
  · rw [List.mem_singleton] at hq
    subst hq
    show (add64 (.var 3) (.var 33)).eval _ = _ + BitVec.ofInt 64 16
    rw [ev_add, base_of (B := B) (r := 5) (j := 35) (n := 16)
      (by rw [← List.getElem?_take_of_lt (show 5 < 6 by decide), hrs]; rfl)]
    show g 3 + g 33 = g 35 + _
    rw [e3, e33, e35, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    congr 2
    omega

/-- **A leaf at `ic`**, the hole at `j - 1`. -/
theorem ic_at (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut A) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + ic.i)) {σ' : List (Nat × Sym)}
    (hok : edgeOkF 18 σ' A ic 5 Sy (writable A) = true) {p i j : Nat}
    (hP : PIC p i j m0 sizes xs e c sp (gOf σ' (A.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) ic (Pq rt σ S m0 ic (PIC p i j m0 sizes xs e c sp))
      (gOf σ' (A.envAt k g st.data)) st' (rtRel σ.own) := by
  obtain ⟨-, -, hregA, -, -⟩ := hA.p
  obtain ⟨hww, hfx⟩ := ww_of_edgeOkF hok
  have hk' := keeps_leaf hpre hS hA hcA hregA.bornVS hm hww
  have ⟨⟨⟨hclo, _, _, _, hN, _⟩, _⟩, _, _, hiH, h2j, hji, _, e33, _, e35, _⟩ := hP
  have hroom := room hpre hN
  set g' := gOf σ' (A.envAt k g st.data)
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 128 := by
    rw [← base17 hA]; show (sv σ' 17).eval _ = _; rw [fixed_sv hfx (by decide)]; rfl
  have e3 : g' 3 = reg m0 .rdx := by
    show (sv σ' 3).eval _ = _; rw [fixed_sv hfx (by decide)]; exact hA.fixed.regs .rdx
  have r5 : RegionOk σ S m0 ic 5 (g' 35) 16 := by
    rw [e35]; exact s_born hpre (j := j - 2) (m := 2) (by decide) (by decide) (by decide) (by omega)
  obtain ⟨hreg, hba⟩ := ins_regs1 hpre (B := ic) hclo e17 rfl (by decide) rfl (b5 := g' 35) rfl r5
    fun r hr b n hbr => absurd hbr (by
      rw [Cut.regions_get, List.getElem?_eq_none (by simp [ic, rs0]; omega)]; simp)
  exact next_at hpre hS hA hcA frameCut_ic (by decide) hm hpc hok hreg hba
    (ic_al hpre hclo e17 e3 h2j e33 e35 hk' rfl) (fun q hq => by cases hq) hP

/-! ## The steps -/

/-- **`ib`**: `x = xs[i]` against the word `y` before it. Not below: `x` stays, then on (`Fin1`).
Below: `y` moves right, the hole at `i - 1`: at `0` (`z1`) or the inner loop (`ic`). -/
theorem ib_step (hp : Placed code k) (hS : 200 ≤ S) (hmg : MergeS Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {p i : Nat} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) ib (Pq rt σ S m0 ib (PIB p i m0 sizes xs e c sp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st => Fin1 Stp k rt σ S p i m0 sizes xs e c sp st ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) z1 (Pq rt σ S m0 z1 (PZ1 p i m0 sizes xs e c sp)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ic (Pq rt σ S m0 ic (PIC p i i m0 sizes xs e c sp)) g st (rtRel σ.own)))
      st := by
  have hS128 : 128 ≤ S := by omega
  obtain ⟨-, -, -, -, hb, hx, hpi, hiH, e30, e31, e28, e29, hL1, hpH⟩ := hA.p
  have ⟨⟨hclo, e22, e23, h2, hN, hv⟩, h1p, hpH', hp8, e32, e43, e44⟩ := hb
  have ⟨e24, e25, e26, e27⟩ := hx
  have hroom := room hpre hN
  have hkeep := keeps_at hpre hS128 hA frameCut_ib
  have h1 : 1 ≤ i := by omega
  have hilen : i < xs.length := by omega
  have hn64 : xs.length < 2 ^ 64 := by omega
  have hLl := L1_length sizes xs (i := i) (by omega)
  have hKl : (keySort sizes (W xs (xs.length / 2) p)).length = p := length_keySort_W _ _ (by omega)
  obtain ⟨hxs, hx64⟩ := word_ok hpre (getD_mem hilen)
  obtain ⟨hys, hy64⟩ := word_ok hpre (L1_get_mem (sizes := sizes) hilen (r := i - 1) (by omega))
  set E := ib.envAt k g st.data with hE
  have h23 : E.vars 23 = BitVec.ofNat 64 xs.length := by rw [Coarsen.envAt_vars, e23, rsi_eq hpre]
  have L7 : E.load 7 0 8 = BitVec.ofNat 64 (sizes.getD (xs.getD i 0) 0) :=
    load_size' hpre (by show some (g 28, 8) = _; rw [e28]) hkeep hxs
  have L8 : E.load 8 0 8 = BitVec.ofNat 64 (sizes.getD ((L1 sizes xs i).getD (i - 1) 0) 0) :=
    load_size' hpre (by show some (g 29, 8) = _; rw [e29]) hkeep hys
  have hcmp : (lessIb (.load 8 0 8) (.load 7 0 8) (.var 30) (.var 31)).eval E =
      !decide (KeyLt sizes (xs.getD i 0) ((L1 sizes xs i).getD (i - 1) 0)) := by
    rw [lessIb_eval]
    show (!Sort4.isLessV (E.load 8 0 8) (E.load 7 0 8) (g 30) (g 31)) = _
    rw [L7, L8, e30, e31, isLessV_key sizes hx64 hy64 (size_lt hpre _) (size_lt hpre _)]
  have hself : holeAt (L1 sizes xs i) i i (xs.getD i 0) = L1 sizes xs i := by
    rw [← L1_getD_self (sizes := sizes) (by omega)]; exact holeAt_self (by omega)
  -- the leaves that write the frame only: `x` stays
  have stay : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      writesWithin Sy [(0, 0, 128)] = true →
      ¬KeyLt sizes (xs.getD i 0) ((L1 sizes xs i).getD (i - 1) 0) →
      IBase p m0 sizes xs e c sp g st'.data ∧
        Piece m0 st'.data 0 (keySort sizes (W xs 0 (i + 1))) ∧
        Piece m0 st'.data (xs.length / 2) (keySort sizes (W xs (xs.length / 2) p)) :=
    fun {st' Sy} hm hw hlt => by
      have hso := hm.sameOutside_within hA.wf hw
      have hR : ∀ a, InLim E [(0, 0, 128)] a → FrameByte m0 a := fun a h =>
        dirty_frame hA frameCut_ib h
      refine ⟨⟨⟨hclo, e22, e23, h2, hN, vs_frame hpre hS128 hso hR hv fun t ht => v_vs hpre ht⟩,
        h1p, hpH', hp8, e32, e43, e44⟩, ?_,
        vs_frame hpre hS128 hso hR hpH fun t ht => piece_vs hpre (by rw [hKl]; omega) ht⟩
      rw [← fill1 (sizes := sizes) hilen le_rfl (fun _ => hlt) (fun r h1 h2 => absurd h2 (by omega)),
        hself]
      exact vs_frame hpre hS128 hso hR hL1 fun t ht => piece_vs hpre (by rw [hLl]; omega) ht
  -- the leaves where `y` moves right: the hole at `i - 1`
  have shift : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      WritesW Sy 6 8 (.var 31) → writesWithin Sy [(6, 8, 16)] = true →
      IBase p m0 sizes xs e c sp g st'.data ∧
        Piece m0 st'.data 0 (holeAt (L1 sizes xs i) (i - 1) i ((L1 sizes xs i).getD (i - 1) 0)) ∧
        Piece m0 st'.data (xs.length / 2) (keySort sizes (W xs (xs.length / 2) p)) :=
    fun {st' Sy} hm hwr hww => by
      obtain ⟨hword, hso⟩ := store1 hpre hA frameCut_ib hm (r := 6) (b := i - 1) (n := 16) (lo := 8) (w := i)
        (by show some (g 27, 16) = _; rw [e27]) (by decide) (by omega) (by decide) (by omega) hwr
        hww (fun a h => .inl h)
        (by show (g 31).toNat = _; rw [e31, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy64])
      refine ⟨⟨⟨hclo, e22, e23, h2, hN, v_keep' hpre hso
        (fun a h => h.imp_left fun h => ⟨i, by omega, h⟩) hS128 hv⟩, h1p, hpH', hp8, e32, e43, e44⟩,
        ?_, piece_keep' hpre (w := i) hso (fun a h => h) hS128 hpH (by omega) (by omega)
          (.inl (by omega))⟩
      have := piece_store hpre hso (fun a h => h) hS128 hL1 (by rw [hLl]; omega) (Nat.zero_le _)
        (by rw [hLl]; omega) hword
      have hseq : (L1 sizes xs i).set (i - 0) ((L1 sizes xs i).getD (i - 1) 0) =
          holeAt (L1 sizes xs i) (i - 1) i ((L1 sizes xs i).getD (i - 1) 0) :=
        calc (L1 sizes xs i).set (i - 0) ((L1 sizes xs i).getD (i - 1) 0)
            = (holeAt (L1 sizes xs i) i i (xs.getD i 0)).set i ((L1 sizes xs i).getD (i - 1) 0) := by
              rw [hself, Nat.sub_zero]
          _ = holeAt (L1 sizes xs i) i i ((L1 sizes xs i).getD (i - 1) 0) :=
              holeAt_set le_rfl (by omega) _
          _ = _ := holeAt_shift (by omega) le_rfl (by omega)
      rwa [hseq] at this
  obtain ⟨wa, wb, wc, wd, we⟩ := wrIb
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wIb
    ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the half's last word, the second half presorted whole: the final merge
    have c0 : (SBool.not (.cmp .ult .W64 (.var 32) (.bin .sub .W64 (.var 23) half))).eval E = true :=
      hc.1
    have c1 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 24) (.lit 1)) half).eval E = true := hc.2.1
    have c2 : (lessIb (.load 8 0 8) (.load 7 0 8) (.var 30) (.var 31)).eval E = true := hc.2.2.1
    rw [SBool.eval, cond_rest_of h23 hn64 (a := .var 32) e32 (by omega), Bool.not_eq_true',
      decide_eq_false_iff_not] at c0
    rw [cond_last h23 hn64 e24 (by omega), decide_eq_true_eq] at c1
    rw [hcmp, Bool.not_eq_true', decide_eq_false_iff_not] at c2
    obtain ⟨-, h0', hH'⟩ := stay hm wc c2
    obtain ⟨v5, v5'⟩ := v_word_lim hpre (E := E) (r := 5) (j := i) hilen
      (by show some (g 26, 8) = _; rw [e26])
    refine Eventually.mono (ins_merge hS hmg hpre hA frameCut_ib hm argsIbX hpc rfl okIbX ?_ v5'
      ⟨hclo, e22, e23, h2, hN, hv⟩ (by rw [← c1]; exact h0')
      (by rw [show xs.length - xs.length / 2 = p by omega]; exact hH'))
      fun _ h => .inl (h.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr h)))
    intro r b n hbr hb t ht hin
    simp only [ib, ia, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e26]; exact v5 t ht
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      exact absurd hin (by rw [e27]; exact s_not_v hpre (m := 2) (by omega) ht)
  · -- the half's last word: the second half
    have c0 : (SBool.not (.cmp .ult .W64 (.var 32) (.bin .sub .W64 (.var 23) half))).eval E = false :=
      hc.1
    have c1 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 24) (.lit 1)) half).eval E = true := hc.2.1
    have c2 : (lessIb (.load 8 0 8) (.load 7 0 8) (.var 30) (.var 31)).eval E = true := hc.2.2.1
    rw [SBool.eval, cond_rest_of h23 hn64 (a := .var 32) e32 (by omega), Bool.not_eq_false',
      decide_eq_true_eq] at c0
    rw [cond_last h23 hn64 e24 (by omega), decide_eq_true_eq] at c1
    rw [hcmp, Bool.not_eq_true', decide_eq_false_iff_not] at c2
    obtain ⟨hb', h0', hH'⟩ := stay hm wd c2
    exact .done _ (.inl (.inr (.inl ⟨_, ja_next hpre hS128 hA frameCut_ib rfl hm hpc okIbJa hb' c0
      (by rw [← c1]; exact h0') hH'⟩)))
  · -- the next word
    have c0 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 24) (.lit 1)) half).eval E = false := hc.1
    have c1 : (lessIb (.load 8 0 8) (.load 7 0 8) (.var 30) (.var 31)).eval E = true := hc.2.1
    rw [cond_last h23 hn64 e24 (by omega), decide_eq_false_iff_not] at c0
    rw [hcmp, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    obtain ⟨hb', h0', hH'⟩ := stay hm we c1
    exact .done _ (.inl (.inl ⟨_, ia_next hpre hS128 hA frameCut_ib hm hpc okIbIa hb' hx hpi
      (by omega) h0' hH'⟩))
  · -- `y` moved right, the hole at `0`
    have c0 : (SBool.cmp .eq .W64 (.var 25) (.lit 8)).eval E = true := hc.1
    have c1 : (lessIb (.load 8 0 8) (.load 7 0 8) (.var 30) (.var 31)).eval E = false := hc.2.1
    rw [cond_eq8 (E := E) (v := .var 25) e25 (by omega) (by decide), decide_eq_true_eq] at c0
    rw [hcmp, Bool.not_eq_false', decide_eq_true_eq] at c1
    obtain ⟨hb', h0', hH'⟩ := shift hm wa wb
    rw [show i - 1 = 0 by omega] at h0' c1
    exact .done _ (.inr (.inl ⟨_, z1_at hpre hS128 hA frameCut_ib hm hpc okIbZ1
      ⟨hb', hx, hpi, hiH, e30, ⟨h0', fun r _ hr => by rwa [show r = 0 by omega]⟩, hH'⟩⟩))
  · -- `y` moved right, the inner loop
    have c0 : (SBool.cmp .eq .W64 (.var 25) (.lit 8)).eval E = false := hc.1
    have c1 : (lessIb (.load 8 0 8) (.load 7 0 8) (.var 30) (.var 31)).eval E = false := hc.2.1
    rw [cond_eq8 (E := E) (v := .var 25) e25 (by omega) (by decide), decide_eq_false_iff_not] at c0
    rw [hcmp, Bool.not_eq_false', decide_eq_true_eq] at c1
    obtain ⟨hb', h0', hH'⟩ := shift hm wa wb
    refine .done _ (.inr (.inr ⟨_, ic_at hpre hS128 hA frameCut_ib hm hpc okIbIc
      ⟨hb', hx, hpi, hiH, by omega, le_rfl, e30, e25, L7, ?_, ⟨h0', fun r h1 h2 => by
        rwa [show r = i - 1 by omega]⟩, hH'⟩⟩))
    show (add64 (add64 (.var 3) (.var 25)) m16).eval E = _
    rw [ev_add, ev_add]
    show g 3 + g 25 + BitVec.ofNat 64 18446744073709551600 = _
    rw [show g 3 = reg m0 .rdx from hA.fixed.regs .rdx, e25, add_m16 _ (by omega)]

/-- **`z1`**: `x` stored at the scratch's word `0`, the insertion done. -/
theorem z1_step (hp : Placed code k) (hS : 200 ≤ S) (hmg : MergeS Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {p i : Nat} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) z1 (Pq rt σ S m0 z1 (PZ1 p i m0 sizes xs e c sp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (Fin1 Stp k rt σ S p i m0 sizes xs e c sp) st := by
  have hS128 : 128 ≤ S := by omega
  obtain ⟨-, -, -, -, hb, hx, hpi, hiH, e30, ⟨hh, hlt⟩, hpH⟩ := hA.p
  have ⟨⟨hclo, e22, e23, h2, hN, hv⟩, h1p, hpH', hp8, e32, e43, e44⟩ := hb
  have ⟨e24, e25, e26, e27⟩ := hx
  have hroom := room hpre hN
  have hilen : i < xs.length := by omega
  have hn64 : xs.length < 2 ^ 64 := by omega
  have hLl := L1_length sizes xs (i := i) (by omega)
  have hKl : (keySort sizes (W xs (xs.length / 2) p)).length = p := length_keySort_W _ _ (by omega)
  obtain ⟨hxs, hx64⟩ := word_ok hpre (getD_mem hilen)
  set E := z1.envAt k g st.data with hE
  have h23 : E.vars 23 = BitVec.ofNat 64 xs.length := by rw [Coarsen.envAt_vars, e23, rsi_eq hpre]
  have hHl : (holeAt (L1 sizes xs i) 0 i ((L1 sizes xs i).getD 0 0)).length = i + 1 := by
    rw [holeAt_length (Nat.zero_le _) (by omega), hLl]
  -- each leaf stores `x` at the word `0`
  have fill : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      WritesW Sy 5 0 (.var 30) → writesWithin Sy [(0, 0, 128), (5, 0, 8)] = true →
      IBase p m0 sizes xs e c sp g st'.data ∧
        Piece m0 st'.data 0 (keySort sizes (W xs 0 (i + 1))) ∧
        Piece m0 st'.data (xs.length / 2) (keySort sizes (W xs (xs.length / 2) p)) :=
    fun {st' Sy} hm hwr hww => by
      obtain ⟨hword, hso⟩ := store1 hpre hA frameCut_z1 hm (r := 5) (b := 0) (n := 8) (lo := 0) (w := 0)
        (by show some (g 3, 8) = _; rw [show g 3 = reg m0 .rdx from hA.fixed.regs .rdx]; simp)
        (by decide) (by omega) (by decide) (by omega) hwr hww
        (fun a h => (inLim_append.mp (show InLim E ([(0, 0, 128)] ++ [(5, 0, 8)]) a from h)).symm)
        (by show (g 30).toNat = _; rw [e30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64])
      refine ⟨⟨⟨hclo, e22, e23, h2, hN, v_keep' hpre hso
        (fun a h => h.imp_left fun h => ⟨0, by omega, h⟩) hS128 hv⟩, h1p, hpH', hp8, e32, e43, e44⟩,
        ?_, piece_keep' hpre (w := 0) hso (fun a h => h) hS128 hpH (by omega) (by omega)
          (.inl (by omega))⟩
      have := piece_store hpre hso (fun a h => h) hS128 hh (by rw [hHl]; omega) le_rfl
        (by rw [hHl]; omega) hword
      rwa [Nat.sub_zero, holeAt_set (Nat.zero_le _) (by omega),
        fill1 hilen (Nat.zero_le _) (fun h => absurd h (by omega)) hlt] at this
  obtain ⟨wa, wb, wc, wd, we, wf⟩ := wrZ1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZ1 ⟨rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · have c0 : (SBool.not (.cmp .ult .W64 (.var 32) (.bin .sub .W64 (.var 23) half))).eval E = true :=
      hc.1
    have c1 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 24) (.lit 1)) half).eval E = true := hc.2.1
    rw [SBool.eval, cond_rest_of h23 hn64 (a := .var 32) e32 (by omega), Bool.not_eq_true',
      decide_eq_false_iff_not] at c0
    rw [cond_last h23 hn64 e24 (by omega), decide_eq_true_eq] at c1
    obtain ⟨-, h0', hH'⟩ := fill hm wa wb
    refine Eventually.mono (ins_merge hS hmg hpre hA frameCut_z1 hm argsZ1X hpc rfl okZ1X ?_
      (fun a ⟨_, hq, _⟩ => by cases hq) ⟨hclo, e22, e23, h2, hN, hv⟩ (by rw [← c1]; exact h0')
      (by rw [show xs.length - xs.length / 2 = p by omega]; exact hH'))
      fun _ h => h.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr h))
    intro r b n hbr hb t ht hin
    simp only [z1, List.mem_singleton] at hb
    subst hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    exact absurd hin (by
      rw [show g 3 = reg m0 .rdx + BitVec.ofNat 64 (8 * 0) by
        rw [show g 3 = reg m0 .rdx from hA.fixed.regs .rdx]; simp]
      exact s_not_v hpre (m := 1) (by omega) ht)
  · have c0 : (SBool.not (.cmp .ult .W64 (.var 32) (.bin .sub .W64 (.var 23) half))).eval E = false :=
      hc.1
    have c1 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 24) (.lit 1)) half).eval E = true := hc.2.1
    rw [SBool.eval, cond_rest_of h23 hn64 (a := .var 32) e32 (by omega), Bool.not_eq_false',
      decide_eq_true_eq] at c0
    rw [cond_last h23 hn64 e24 (by omega), decide_eq_true_eq] at c1
    obtain ⟨hb', h0', hH'⟩ := fill hm wc wd
    exact .done _ (.inr (.inl ⟨_, ja_next hpre hS128 hA frameCut_z1 rfl hm hpc okZ1Ja hb' c0
      (by rw [← c1]; exact h0') hH'⟩))
  · have c0 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 24) (.lit 1)) half).eval E = false := hc.1
    rw [cond_last h23 hn64 e24 (by omega), decide_eq_false_iff_not] at c0
    obtain ⟨hb', h0', hH'⟩ := fill hm we wf
    exact .done _ (.inl ⟨_, ia_next hpre hS128 hA frameCut_z1 hm hpc okZ1Ia hb' hx hpi (by omega)
      h0' hH'⟩)

/-- **`ic`**: the word `y` before the hole read, an index of `sizes` (the bounds check's panic
refuted). -/
theorem ic_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {p i j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) ic (Pq rt σ S m0 ic (PIC p i j m0 sizes xs e c sp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) id (Pq rt σ S m0 id (PID p i j m0 sizes xs e c sp)) g st (rtRel σ.own))
      st := by
  obtain ⟨-, -, hregA, -, hP⟩ := hA.p
  have ⟨hb, hx, hpi, hiH, h2j, hji, e30, e33, e34, e35, ⟨hh, hlt⟩, hpH⟩ := hP
  have ⟨⟨hclo, e22, e23, h2, hN, hv⟩, h1p, hpH', hp8, e32, e43, e44⟩ := hb
  have hroom := room hpre hN
  have hilen : i < xs.length := by omega
  have hLl := L1_length sizes xs (i := i) (by omega)
  have hKl : (keySort sizes (W xs (xs.length / 2) p)).length = p := length_keySort_W _ _ (by omega)
  have hHl : (holeAt (L1 sizes xs i) (j - 1) i ((L1 sizes xs i).getD (j - 1) 0)).length = i + 1 := by
    rw [holeAt_length (by omega) (by omega), hLl]
  set E := ic.envAt k g st.data with hE
  have hy : (holeAt (L1 sizes xs i) (j - 1) i ((L1 sizes xs i).getD (j - 1) 0)).getD (j - 2) 0 =
      (L1 sizes xs i).getD (j - 2) 0 := holeAt_get_lt (by omega) (by omega) (by omega)
  obtain ⟨hys, hy64⟩ := word_ok hpre (L1_get_mem (sizes := sizes) hilen (r := j - 2) (by omega))
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 ((L1 sizes xs i).getD (j - 2) 0) := by
    rw [← hy]
    exact load_piece (o := 0) (t := j - 2) (by show some (g 35, 16) = _; rw [e35, Nat.zero_add]) hh
      (by rw [hHl]; omega)
  have hslen := slen_lt hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wIc ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · refine (panic_false hc.1 ?_).elim
    show (E.load 5 0 8).toNat < (g 44).toNat
    rw [L5, e44, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy64, Nat.mod_eq_of_lt hslen]
    exact hys
  · have hso := hm.sameOutside_within hA.wf wrIc
    have hR : ∀ a, InLim E [] a → FrameByte m0 a := fun a ⟨_, hq, _⟩ => by cases hq
    have hk' := keeps_leaf hpre hS hA frameCut_ic hregA.bornVS hm (ww_of_edgeOkF okIcId).1
    set g' := gOf σId E with hg'
    have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 128 := by have := base17 hA; exact this
    have e3 : g' 3 = reg m0 .rdx := hA.fixed.regs .rdx
    have e37 : g' 37 = BitVec.ofNat 64 ((L1 sizes xs i).getD (j - 2) 0) := L5
    have e36 : g' 36 = sp + BitVec.ofNat 64 ((L1 sizes xs i).getD (j - 2) 0) * BitVec.ofNat 64 8 := by
      show (sizeAt (.load 5 0 8)).eval E = _
      rw [sizeAt, ev_add, ev_mul8]; show g 43 + E.load 5 0 8 * _ = _; rw [e43, L5]
    have r5 : RegionOk σ S m0 id 5 (g' 35) 16 := by
      rw [show g' 35 = g 35 from rfl, e35]
      exact s_born hpre (j := j - 2) (m := 2) (by decide) (by decide) (by decide) (by omega)
    obtain ⟨hreg, hba⟩ := ins_regs1 hpre (B := id) (g := g') hclo e17 rfl (by decide) rfl
      (b5 := g' 35) rfl r5 fun r hr b n hbr => by
        match r, hr, hbr with
        | 6, _, hbr =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
          rw [e36]; exact size_regionOk hpre (by decide) (by decide) hys
        | r + 7, _, hbr => cases hbr
    refine .done _ ⟨g', next_at hpre hS hA frameCut_ic frameCut_id (by decide) hm hpc okIcId hreg hba
      (fun q hq => ?_) (fun q hq => by cases hq)
      ⟨⟨⟨⟨hclo, e22, e23, h2, hN, vs_frame hpre hS hso hR hv fun t ht => v_vs hpre ht⟩, h1p, hpH', hp8,
        e32, e43, e44⟩, hx, hpi, hiH, h2j, hji, e30, e33, e34, e35,
        ⟨vs_frame hpre hS hso hR hh fun t ht => piece_vs hpre (by rw [hHl]; omega) ht, hlt⟩,
        vs_frame hpre hS hso hR hpH fun t ht => piece_vs hpre (by rw [hKl]; omega) ht⟩, e37, e36⟩⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact ic_al hpre (g := g') hclo e17 e3 h2j e33 e35 hk' id_rs q hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show (sizeAt (.var 37)).eval _ = _ + BitVec.ofInt 64 0
        rw [sizeAt, ev_add, ev_mul8, base_of (B := id) (r := 6) rfl,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        show g 43 + g' 37 * _ = g' 36
        rw [e36, e37, e43]
      · show (add64 (.var 3) (add64 m8 (.var 33))).eval _ = _ + BitVec.ofInt 64 8
        rw [ev_add, ev_add, base_of (B := id) (r := 5) rfl]
        show g' 3 + (BitVec.ofNat 64 18446744073709551608 + g' 33) = g' 35 + _
        rw [e3, show g' 33 = g 33 from rfl, e33, show g' 35 = g 35 from rfl, e35, m8_add (by omega),
          show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 8 * (j - 2) + 8 = 8 * (j - 1) by omega]

/-- **`id`**: `x` against `y` before the hole. Below: `y` moves right, the hole one word left, at
`0` (`z1`) or back to `ic`. Else `x` fills the hole, then on (`Fin1`). -/
theorem id_step (hp : Placed code k) (hS : 200 ≤ S) (hmg : MergeS Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {p i j : Nat} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) id (Pq rt σ S m0 id (PID p i j m0 sizes xs e c sp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st => Fin1 Stp k rt σ S p i m0 sizes xs e c sp st ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) z1 (Pq rt σ S m0 z1 (PZ1 p i m0 sizes xs e c sp)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ic
        (Pq rt σ S m0 ic (PIC p i (j - 1) m0 sizes xs e c sp)) g st (rtRel σ.own))) st := by
  have hS128 : 128 ≤ S := by omega
  obtain ⟨-, -, -, -, ⟨hb, hx, hpi, hiH, h2j, hji, e30, e33, e34, e35, ⟨hh, hlt⟩, hpH⟩, e37, e36⟩ := hA.p
  have ⟨⟨hclo, e22, e23, h2, hN, hv⟩, h1p, hpH', hp8, e32, e43, e44⟩ := hb
  have ⟨e24, e25, e26, e27⟩ := hx
  have hroom := room hpre hN
  have hkeep := keeps_at hpre hS128 hA frameCut_id
  have hilen : i < xs.length := by omega
  have hn64 : xs.length < 2 ^ 64 := by omega
  have hLl := L1_length sizes xs (i := i) (by omega)
  have hKl : (keySort sizes (W xs (xs.length / 2) p)).length = p := length_keySort_W _ _ (by omega)
  have hHl : (holeAt (L1 sizes xs i) (j - 1) i ((L1 sizes xs i).getD (j - 1) 0)).length = i + 1 := by
    rw [holeAt_length (by omega) (by omega), hLl]
  obtain ⟨hxs, hx64⟩ := word_ok hpre (getD_mem hilen)
  obtain ⟨hys, hy64⟩ := word_ok hpre (L1_get_mem (sizes := sizes) hilen (r := j - 2) (by omega))
  set E := id.envAt k g st.data with hE
  have h23 : E.vars 23 = BitVec.ofNat 64 xs.length := by rw [Coarsen.envAt_vars, e23, rsi_eq hpre]
  have L6 : E.load 6 0 8 = BitVec.ofNat 64 (sizes.getD ((L1 sizes xs i).getD (j - 2) 0) 0) :=
    load_size' hpre (by show some (g 36, 8) = _; rw [e36]) hkeep hys
  have hcmp : (lessId (.load 6 0 8) (.var 34) (.var 30) (.var 37)).eval E =
      decide (KeyLt sizes (xs.getD i 0) ((L1 sizes xs i).getD (j - 2) 0)) := by
    rw [lessId_eval]
    show Sort4.isLessV (E.load 6 0 8) (g 34) (g 30) (g 37) = _
    rw [L6, e34, e30, e37, isLessV_key sizes hx64 hy64 (size_lt hpre _) (size_lt hpre _)]
  have e33' : (add64 m8 (.var 33)).eval E = BitVec.ofNat 64 (8 * (j - 1)) := by
    rw [ev_add]; show BitVec.ofNat 64 18446744073709551608 + g 33 = _; rw [e33, m8_add (by omega)]
  have hr5 : E.regions[5]? = some (reg m0 .rdx + BitVec.ofNat 64 (8 * (j - 2)), 16) := by
    show some (g 35, 16) = _; rw [e35]
  -- the leaf where `y` moves right: the hole one word left
  have shift : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      WritesW Sy 5 8 (.var 37) → writesWithin Sy [(5, 8, 16)] = true →
      IBase p m0 sizes xs e c sp g st'.data ∧
        Piece m0 st'.data 0 (holeAt (L1 sizes xs i) (j - 2) i ((L1 sizes xs i).getD (j - 2) 0)) ∧
        Piece m0 st'.data (xs.length / 2) (keySort sizes (W xs (xs.length / 2) p)) :=
    fun {st' Sy} hm hwr hww => by
      obtain ⟨hword, hso⟩ := store1 hpre hA frameCut_id hm (r := 5) (b := j - 2) (n := 16) (lo := 8)
        (w := j - 1) hr5 (by decide) (by omega) (by decide) (by omega) hwr hww (fun a h => .inl h)
        (by show (g 37).toNat = _; rw [e37, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy64])
      refine ⟨⟨⟨hclo, e22, e23, h2, hN, v_keep' hpre hso
        (fun a h => h.imp_left fun h => ⟨j - 1, by omega, h⟩) hS128 hv⟩, h1p, hpH', hp8, e32, e43,
        e44⟩, ?_, piece_keep' hpre (w := j - 1) hso (fun a h => h) hS128 hpH (by omega) (by omega)
          (.inl (by omega))⟩
      have := piece_store hpre hso (fun a h => h) hS128 hh (by rw [hHl]; omega) (Nat.zero_le _)
        (by rw [hHl]; omega) hword
      rwa [Nat.sub_zero, holeAt_set (by omega) (by omega), show j - 2 = j - 1 - 1 by omega,
        holeAt_shift (by omega) (by omega) (by omega)] at this
  -- the leaves where `x` fills the hole
  have fill : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      WritesW Sy 5 8 (.var 30) → writesWithin Sy [(0, 0, 128), (5, 8, 16)] = true →
      ¬KeyLt sizes (xs.getD i 0) ((L1 sizes xs i).getD (j - 2) 0) →
      IBase p m0 sizes xs e c sp g st'.data ∧
        Piece m0 st'.data 0 (keySort sizes (W xs 0 (i + 1))) ∧
        Piece m0 st'.data (xs.length / 2) (keySort sizes (W xs (xs.length / 2) p)) :=
    fun {st' Sy} hm hwr hww hge => by
      obtain ⟨hword, hso⟩ := store1 hpre hA frameCut_id hm (r := 5) (b := j - 2) (n := 16) (lo := 8)
        (w := j - 1) hr5 (by decide) (by omega) (by decide) (by omega) hwr hww
        (fun a h => (inLim_append.mp (show InLim E ([(0, 0, 128)] ++ [(5, 8, 16)]) a from h)).symm)
        (by show (g 30).toNat = _; rw [e30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64])
      refine ⟨⟨⟨hclo, e22, e23, h2, hN, v_keep' hpre hso
        (fun a h => h.imp_left fun h => ⟨j - 1, by omega, h⟩) hS128 hv⟩, h1p, hpH', hp8, e32, e43,
        e44⟩, ?_, piece_keep' hpre (w := j - 1) hso (fun a h => h) hS128 hpH (by omega) (by omega)
          (.inl (by omega))⟩
      have := piece_store hpre hso (fun a h => h) hS128 hh (by rw [hHl]; omega) (Nat.zero_le _)
        (by rw [hHl]; omega) hword
      rwa [Nat.sub_zero, holeAt_set (by omega) (by omega),
        fill1 hilen (by omega) (fun _ => by rwa [show j - 1 - 1 = j - 2 by omega]) hlt] at this
  obtain ⟨wa, wb, wc, wd, we, wf, wg, wh⟩ := wrId
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wId
    ⟨trivial, trivial, rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `y` moved right, the hole at `0`
    have c0 : (SBool.cmp .eq .W64 (add64 m8 (.var 33)) (.lit 8)).eval E = true := hc.1
    have c1 : (lessId (.load 6 0 8) (.var 34) (.var 30) (.var 37)).eval E = true := hc.2.1
    rw [cond_eq8 e33' (by omega) (by decide), decide_eq_true_eq] at c0
    rw [hcmp, decide_eq_true_eq] at c1
    obtain ⟨hb', h0', hH'⟩ := shift hm wa wb
    rw [show j - 2 = 0 by omega] at h0' c1
    exact .done _ (.inr (.inl ⟨_, z1_at hpre hS128 hA frameCut_id hm hpc okIdZ1
      ⟨hb', hx, hpi, hiH, e30, ⟨h0', fun r _ hr => by
        rcases Nat.eq_zero_or_pos r with rfl | hr0
        · exact c1
        · exact hlt r (by omega) hr⟩, hH'⟩⟩))
  · -- `y` moved right, back to the inner loop
    have c0 : (SBool.cmp .eq .W64 (add64 m8 (.var 33)) (.lit 8)).eval E = false := hc.1
    have c1 : (lessId (.load 6 0 8) (.var 34) (.var 30) (.var 37)).eval E = true := hc.2.1
    rw [cond_eq8 e33' (by omega) (by decide), decide_eq_false_iff_not] at c0
    rw [hcmp, decide_eq_true_eq] at c1
    obtain ⟨hb', h0', hH'⟩ := shift hm wa wb
    have e35' : (add64 (.var 35) m8).eval E = reg m0 .rdx + BitVec.ofNat 64 (8 * (j - 1 - 2)) := by
      rw [ev_add]; show g 35 + BitVec.ofNat 64 18446744073709551608 = _
      rw [e35, add_m8 _ (by omega), show j - 2 - 1 = j - 1 - 2 by omega]
    rw [show j - 2 = j - 1 - 1 by omega] at h0'
    refine .done _ (.inr (.inr ⟨_, ic_at hpre hS128 hA frameCut_id hm hpc okIdIc
      ⟨hb', hx, hpi, hiH, by omega, by omega, e30, e33', e34, e35', ⟨h0', fun r h1 h2 => ?_⟩, hH'⟩⟩))
    rcases Nat.lt_or_ge r (j - 1) with h | h
    · rwa [show r = j - 2 by omega]
    · exact hlt r h h2
  · -- `x` in place, the half's last word, the second half presorted whole: the final merge
    have c0 : (SBool.not (.cmp .ult .W64 (.var 32) (.bin .sub .W64 (.var 23) half))).eval E = true :=
      hc.1
    have c1 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 24) (.lit 1)) half).eval E = true := hc.2.1
    have c2 : (lessId (.load 6 0 8) (.var 34) (.var 30) (.var 37)).eval E = false := hc.2.2.1
    rw [SBool.eval, cond_rest_of h23 hn64 (a := .var 32) e32 (by omega), Bool.not_eq_true',
      decide_eq_false_iff_not] at c0
    rw [cond_last h23 hn64 e24 (by omega), decide_eq_true_eq] at c1
    rw [hcmp, decide_eq_false_iff_not] at c2
    obtain ⟨-, h0', hH'⟩ := fill hm wc wd c2
    refine Eventually.mono (ins_merge hS hmg hpre hA frameCut_id hm argsIdX hpc rfl okIdX ?_
      (fun a ⟨_, hq, _⟩ => by cases hq) ⟨hclo, e22, e23, h2, hN, hv⟩ (by rw [← c1]; exact h0')
      (by rw [show xs.length - xs.length / 2 = p by omega]; exact hH'))
      fun _ h => .inl (h.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr h)))
    intro r b n hbr hb t ht hin
    simp only [id, ic, List.mem_singleton] at hb
    subst hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    exact absurd hin (by rw [e35]; exact s_not_v hpre (m := 2) (by omega) ht)
  · -- `x` in place, the half's last word: the second half
    have c0 : (SBool.not (.cmp .ult .W64 (.var 32) (.bin .sub .W64 (.var 23) half))).eval E = false :=
      hc.1
    have c1 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 24) (.lit 1)) half).eval E = true := hc.2.1
    have c2 : (lessId (.load 6 0 8) (.var 34) (.var 30) (.var 37)).eval E = false := hc.2.2.1
    rw [SBool.eval, cond_rest_of h23 hn64 (a := .var 32) e32 (by omega), Bool.not_eq_false',
      decide_eq_true_eq] at c0
    rw [cond_last h23 hn64 e24 (by omega), decide_eq_true_eq] at c1
    rw [hcmp, decide_eq_false_iff_not] at c2
    obtain ⟨hb', h0', hH'⟩ := fill hm we wf c2
    exact .done _ (.inl (.inr (.inl ⟨_, ja_next hpre hS128 hA frameCut_id rfl hm hpc okIdJa hb' c0
      (by rw [← c1]; exact h0') hH'⟩)))
  · -- `x` in place: the next word
    have c0 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 24) (.lit 1)) half).eval E = false := hc.1
    have c1 : (lessId (.load 6 0 8) (.var 34) (.var 30) (.var 37)).eval E = false := hc.2.1
    rw [cond_last h23 hn64 e24 (by omega), decide_eq_false_iff_not] at c0
    rw [hcmp, decide_eq_false_iff_not] at c1
    obtain ⟨hb', h0', hH'⟩ := fill hm wg wh c1
    exact .done _ (.inl (.inl ⟨_, ia_next hpre hS128 hA frameCut_id hm hpc okIdIa hb' hx hpi
      (by omega) h0' hH'⟩))

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
