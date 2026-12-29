module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Loop1

/-!
# `quicksort`'s small sort: the second half's insertion

As the first half's (`Loop1`), from the scratch's word `n / 2`: with `L = L2 i` (`keySort` of the
second half's first `i` words, then its word `i`, `x`), `ja_step` stores `x` and reads the word `y`
before it (`jb`, `PJB`); `jb_step` compares, `x` stays or `y` moves right and the hole is at the
half's word `0` (`z2`) or the inner loop's read (`jc`, `PJC`); `jc_step` reads the word before the
hole (`jd`, `PJD`); `jd_step` moves it right or fills the hole with `x`; `z2_step` stores `x` at the
half's word `0`. Each fill leaves the half's first `i + 1` words sorted; then the next word (`ja`)
or the final merge (`x`). The code counts the hole with `8 + 8 p - 8 j` (ghosts 26, 37).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- The second half's first `i + 1` words during the insertion of its word `i`. -/
abbrev L2 (sizes xs : List Nat) (i : Nat) : List Nat :=
  keySort sizes (W xs (xs.length / 2) i) ++ [xs.getD (xs.length / 2 + i) 0]

/-- The hole at `h` holding `y` in the half's first `i + 1` words, `L2 i` there before; the half's
word `i` below each word it passed. -/
def Hole2 (sizes xs : List Nat) (i h y : Nat) (m0 d : MachineData) : Prop :=
  Piece m0 d (xs.length / 2) (holeAt (L2 sizes xs i) h i y) ∧
    ∀ r, h ≤ r → r < i → KeyLt sizes (xs.getD (xs.length / 2 + i) 0) ((L2 sizes xs i).getD r 0)

/-- The facts at `jb`: `x` (ghost 33) stored at the half's word `i`, the word `y` before it (34),
their sizes' addresses (30, 31). -/
def PJB [Kraken.Labels] (p i : Nat) (m0 : MachineData) (sizes xs : List Nat) (e c sp : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IBase p m0 sizes xs e c sp g d ∧ Idx2 m0 xs.length p i g ∧ p ≤ i ∧
    i < xs.length - xs.length / 2 ∧
    g 33 = BitVec.ofNat 64 (xs.getD (xs.length / 2 + i) 0) ∧
    g 34 = BitVec.ofNat 64 ((L2 sizes xs i).getD (i - 1) 0) ∧
    g 30 = sp + BitVec.ofNat 64 (xs.getD (xs.length / 2 + i) 0) * BitVec.ofNat 64 8 ∧
    g 31 = sp + BitVec.ofNat 64 ((L2 sizes xs i).getD (i - 1) 0) * BitVec.ofNat 64 8 ∧
    Piece m0 d 0 (keySort sizes (W xs 0 (xs.length / 2))) ∧ Piece m0 d (xs.length / 2) (L2 sizes xs i)

/-- The facts at `z2`: the hole at the half's word `0` (ghost 35). -/
def PZ2 [Kraken.Labels] (p i : Nat) (m0 : MachineData) (sizes xs : List Nat) (e c sp : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IBase p m0 sizes xs e c sp g d ∧ Idx2 m0 xs.length p i g ∧ p ≤ i ∧
    i < xs.length - xs.length / 2 ∧ g 33 = BitVec.ofNat 64 (xs.getD (xs.length / 2 + i) 0) ∧
    g 35 = reg m0 .rdx + BitVec.ofNat 64 (8 * (xs.length / 2)) ∧
    Hole2 sizes xs i 0 ((L2 sizes xs i).getD 0 0) m0 d ∧
    Piece m0 d 0 (keySort sizes (W xs 0 (xs.length / 2)))

/-- The facts at `jc`: the hole at the half's word `j - 1`; the code's `8 (n / 2 + j - p)` (ghost 36)
and `8 + 8 p - 8 j` (37), `x`'s size (38), the scratch's word `n / 2 + j - 2` (39). -/
def PJC [Kraken.Labels] (p i j : Nat) (m0 : MachineData) (sizes xs : List Nat) (e c sp : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IBase p m0 sizes xs e c sp g d ∧ Idx2 m0 xs.length p i g ∧ p ≤ i ∧
    i < xs.length - xs.length / 2 ∧ 2 ≤ j ∧ j ≤ i ∧
    g 33 = BitVec.ofNat 64 (xs.getD (xs.length / 2 + i) 0) ∧
    g 36 = reg m0 .rdx + BitVec.ofNat 64 (8 * (xs.length / 2 + j - p)) ∧
    g 37 = BitVec.ofNat 64 (8 + 8 * p) - BitVec.ofNat 64 (8 * j) ∧
    g 38 = BitVec.ofNat 64 (sizes.getD (xs.getD (xs.length / 2 + i) 0) 0) ∧
    g 39 = reg m0 .rdx + BitVec.ofNat 64 (8 * (xs.length / 2 + j - 2)) ∧
    Hole2 sizes xs i (j - 1) ((L2 sizes xs i).getD (j - 1) 0) m0 d ∧
    Piece m0 d 0 (keySort sizes (W xs 0 (xs.length / 2)))

/-- The facts at `jd`: `jc`'s, the word `y` before the hole (ghost 40), its size's address (41). -/
def PJD [Kraken.Labels] (p i j : Nat) (m0 : MachineData) (sizes xs : List Nat) (e c sp : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PJC p i j m0 sizes xs e c sp g d ∧ g 40 = BitVec.ofNat 64 ((L2 sizes xs i).getD (j - 2) 0) ∧
    g 41 = sp + BitVec.ofNat 64 ((L2 sizes xs i).getD (j - 2) 0) * BitVec.ofNat 64 8

theorem frameCut_jb : FrameCut jb := ⟨rfl, fun q hq => by simpa [jb, ja] using hq⟩
theorem frameCut_z2 : FrameCut z2 := ⟨rfl, fun q hq => by simpa [z2] using hq⟩
theorem frameCut_jc : FrameCut jc := ⟨rfl, fun q hq => by simpa [jc] using hq⟩
theorem frameCut_jd : FrameCut jd := ⟨rfl, fun q hq => by simpa [jd, jc] using hq⟩
theorem jd_rs : jd.rs.take 6 = jc.rs := rfl

/-! ## The second half's words -/

section
variable {sizes xs : List Nat} {i : Nat}

theorem L2_length (h : xs.length / 2 + i ≤ xs.length) : (L2 sizes xs i).length = i + 1 := by
  simp [L2, length_keySort_W sizes xs h]

theorem L2_getD_lt (h : xs.length / 2 + i ≤ xs.length) {r : Nat} (hr : r < i) :
    (L2 sizes xs i).getD r 0 = (keySort sizes (W xs (xs.length / 2) i)).getD r 0 :=
  getD_left (by rw [length_keySort_W _ _ h]; exact hr)

theorem L2_getD_self (h : xs.length / 2 + i ≤ xs.length) :
    (L2 sizes xs i).getD i 0 = xs.getD (xs.length / 2 + i) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [length_keySort_W _ _ h]),
    length_keySort_W _ _ h, Nat.sub_self]; rfl

theorem L2_get_mem (h : xs.length / 2 + i < xs.length) {r : Nat} (hr : r ≤ i) :
    (L2 sizes xs i).getD r 0 ∈ xs := by
  have hl := L2_length (sizes := sizes) (by omega : xs.length / 2 + i ≤ xs.length)
  have hr' : r < (L2 sizes xs i).length := by rw [hl]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr', Option.getD_some]
  rcases List.mem_append.mp (List.getElem_mem hr') with h' | h'
  · exact mem_of_keySort_W h'
  · rw [List.mem_singleton.mp h']; exact getD_mem h

/-- **The insertion of the half's word `i` done**, the hole at `h`. -/
theorem fill2 (hi : xs.length / 2 + i < xs.length) {h : Nat} (hh : h ≤ i)
    (hlo : 0 < h → ¬KeyLt sizes (xs.getD (xs.length / 2 + i) 0) ((L2 sizes xs i).getD (h - 1) 0))
    (hhi : ∀ r, h ≤ r → r < i →
      KeyLt sizes (xs.getD (xs.length / 2 + i) 0) ((L2 sizes xs i).getD r 0)) :
    holeAt (L2 sizes xs i) h i (xs.getD (xs.length / 2 + i) 0) =
      keySort sizes (W xs (xs.length / 2) (i + 1)) :=
  ins_done sizes xs hi hh
    (fun h0 => by rw [← L2_getD_lt (by omega) (by omega)]; exact hlo h0)
    (fun r h1 h2 => by rw [← L2_getD_lt (by omega) h2]; exact hhi r h1 h2)

end

/-! ## The code's arithmetic -/

theorem ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨fun h => by
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this,
    fun h => h ▸ rfl⟩

/-- The hole's counter one word left. -/
theorem ctr_step {p j : Nat} (hj : 1 ≤ j) :
    BitVec.ofNat 64 8 + (BitVec.ofNat 64 (8 + 8 * p) - BitVec.ofNat 64 (8 * j)) =
      BitVec.ofNat 64 (8 + 8 * p) - BitVec.ofNat 64 (8 * (j - 1)) := by
  rw [show 8 * j = 8 * (j - 1) + 8 by omega, BitVec.ofNat_add (n := 64) (8 * (j - 1)) 8]
  abel

/-- The next word's counter. -/
theorem ctr_next {p i : Nat} :
    BitVec.ofNat 64 18446744073709551608 + (BitVec.ofNat 64 (8 + 8 * p) - BitVec.ofNat 64 (8 * i)) =
      BitVec.ofNat 64 (8 + 8 * p) - BitVec.ofNat 64 (8 * (i + 1)) := by
  rw [show 8 * (i + 1) = 8 * i + 8 by omega, BitVec.ofNat_add (n := 64) (8 * i) 8,
    show BitVec.ofNat 64 18446744073709551608 = -BitVec.ofNat 64 8 from rfl]
  abel

section
variable [Kraken.Labels] {E : Env} {n : Nat}

/-- `i + 1 = n - n / 2`. -/
theorem cond_last2 (h23 : E.vars 23 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) {i : Nat}
    (h24 : E.vars 24 = BitVec.ofNat 64 i) (hi : i + 1 < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.var 24) (.lit 1)) (.bin .sub .W64 (.var 23) half)).eval E =
      decide (i + 1 = n - n / 2) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (E.vars 24) (BitVec.ofNat 64 1))
    ((Sym.bin .sub .W64 (.var 23) half).eval E) = _
  rw [h24, Coarsen.add64, ← BitVec.ofNat_add, ev_rest h23 hn, eq_nat hi (by omega)]

/-- The hole's counter against `8 p`: the hole at `j = 1`. -/
theorem cond_ctr {v : Sym} {p j : Nat} (h25 : E.vars 25 = BitVec.ofNat 64 (8 * p))
    (hv : v.eval E = BitVec.ofNat 64 (8 + 8 * p) - BitVec.ofNat 64 (8 * j)) (hp : p < 2 ^ 32)
    (hj : j < 2 ^ 32) :
    (SBool.cmp .eq .W64 (.var 25) v).eval E = decide (j = 1) := by
  show CmpOp.apply .eq .W64 (E.vars 25) (v.eval E) = _
  have : (BitVec.ofNat 64 (8 * p) = BitVec.ofNat 64 (8 + 8 * p) - BitVec.ofNat 64 (8 * j)) ↔ j = 1 := by
    rw [BitVec.eq_sub_iff_add_eq, ← BitVec.ofNat_add, ofNat_eq_iff (by omega) (by omega)]
    omega
  rw [h25, hv]
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_iff]; exact this)

end

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-! ## The cuts -/

/-- **A leaf to the half's next word** (`σJaN`), the half's first `i + 1` words sorted. -/
theorem ja_next2 (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut A) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + ja.i)) (hok : edgeOkF 18 σJaN A ja 5 Sy (writable A) = true)
    {p i : Nat} (hb : IBase p m0 sizes xs e c sp g st'.data) (hx : Idx2 m0 xs.length p i g)
    (hpi : p ≤ i) (hi : i + 1 < xs.length - xs.length / 2)
    (h0 : Piece m0 st'.data 0 (keySort sizes (W xs 0 (xs.length / 2))))
    (hH : Piece m0 st'.data (xs.length / 2) (keySort sizes (W xs (xs.length / 2) (i + 1)))) :
    At2 k m0 128 (Out σ S m0) (Hv m0) ja (Pq rt σ S m0 ja (PJA p (i + 1) m0 sizes xs e c sp))
      (gOf σJaN (A.envAt k g st.data)) st' (rtRel σ.own) := by
  obtain ⟨-, -, hregA, -, -⟩ := hA.p
  obtain ⟨hww, -⟩ := ww_of_edgeOkF hok
  have hk' := keeps_leaf hpre hS hA hcA hregA.bornVS hm hww
  have ⟨⟨hclo, e22, e23, h2, hN, hv⟩, h1p, hpH, hp8, e32, e43, e44⟩ := hb
  obtain ⟨e24, e25, e26, e27, e28, e29⟩ := hx
  set E := A.envAt k g st.data
  set g' := gOf σJaN E
  have hclo' : Clo m0 e c g' := hclo
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 128 := by have := base17 hA; exact this
  have e3 : g' 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have e22' : g' 22 = reg m0 .rdi := e22
  have e23' : g' 23 = reg m0 .rsi := e23
  have hx' : Idx2 m0 xs.length p (i + 1) g' := by
    refine ⟨?_, e25, ?_, ?_, ?_, ?_⟩
    · show (add64 (.var 24) (.lit 1)).eval E = _
      rw [ev_add]; show g 24 + BitVec.ofNat 64 1 = _; rw [e24, ← BitVec.ofNat_add]
    · show (add64 m8 (.var 26)).eval E = _
      rw [ev_add]; show BitVec.ofNat 64 18446744073709551608 + g 26 = _; rw [e26, ctr_next]
    · show (add64 (.lit 8) (.var 27)).eval E = _
      rw [ev_add]; show BitVec.ofNat 64 8 + g 27 = _
      rw [e27, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 8 * (xs.length / 2 + (i - p)) + 8 = 8 * (xs.length / 2 + (i + 1 - p)) by omega]
    · show (add64 (.var 28) (.lit 8)).eval E = _
      rw [ev_add]; show g 28 + BitVec.ofNat 64 8 = _
      rw [e28, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 8 * (xs.length / 2 + i) + 8 = 8 * (xs.length / 2 + (i + 1)) by omega]
    · show (add64 (.var 29) (.lit 8)).eval E = _
      rw [ev_add]; show g 29 + BitVec.ofNat 64 8 = _
      rw [e29, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 8 * (xs.length / 2 + i - 1) + 8 = 8 * (xs.length / 2 + (i + 1) - 1) by omega]
  obtain ⟨hreg, hba⟩ := ja_regs hpre hclo' e17 hN (by omega) hi hx'
  exact next_at hpre hS hA hcA frameCut_ja (by decide) hm hpc hok hreg hba
    (ja_al (k := k) hpre hclo' e17 e22' e3 e23' hN (by omega) hx' hk' (B := ja) rfl)
    (fun q hq => by cases hq)
    ⟨⟨⟨hclo, e22, e23, h2, hN, hv⟩, h1p, hpH, hp8, e32, e43, e44⟩, hx', by omega, hi, h0, hH⟩

/-- **A leaf at `z2`**, the hole at the half's word `0`. -/
theorem z2_at (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut A) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + z2.i)) {σ' : List (Nat × Sym)}
    (hok : edgeOkF 18 σ' A z2 5 Sy (writable A) = true) {p i : Nat}
    (hP : PZ2 p i m0 sizes xs e c sp (gOf σ' (A.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) z2 (Pq rt σ S m0 z2 (PZ2 p i m0 sizes xs e c sp))
      (gOf σ' (A.envAt k g st.data)) st' (rtRel σ.own) := by
  obtain ⟨-, -, hregA, -, -⟩ := hA.p
  obtain ⟨hww, hfx⟩ := ww_of_edgeOkF hok
  have hk' := keeps_leaf hpre hS hA hcA hregA.bornVS hm hww
  have ⟨⟨⟨hclo, _, e23, _, hN, _⟩, _⟩, _, _, hiH, _, e35, _⟩ := hP
  have hroom := room hpre hN
  set g' := gOf σ' (A.envAt k g st.data)
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 128 := by
    rw [← base17 hA]; show (sv σ' 17).eval _ = _; rw [fixed_sv hfx (by decide)]; rfl
  have e3 : g' 3 = reg m0 .rdx := by
    show (sv σ' 3).eval _ = _; rw [fixed_sv hfx (by decide)]; exact hA.fixed.regs .rdx
  have r5 : RegionOk σ S m0 z2 5 (g' 35) 8 := by
    rw [e35]
    exact s_born hpre (j := xs.length / 2) (m := 1) (by decide) (by decide) (by decide) (by omega)
  obtain ⟨hreg, hba⟩ := ins_regs1 hpre (B := z2) hclo e17 rfl (by decide) rfl (b5 := g' 35) rfl r5
    fun r hr b n hbr => absurd hbr (by
      rw [Cut.regions_get, List.getElem?_eq_none (by simp [z2, rs0]; omega)]; simp)
  refine next_at hpre hS hA hcA frameCut_z2 (by decide) hm hpc hok hreg hba (fun q hq => ?_)
    (fun q hq => by cases hq) hP
  rcases List.mem_append.mp hq with hq | hq
  · exact clos2_al hpre (B := z2) rfl e17 hclo hk' q hq
  · rw [List.mem_singleton] at hq
    subst hq
    show (add64 (.var 3) (mul8 half)).eval _ = _ + BitVec.ofInt 64 0
    rw [ev_add, ev_mul8, ev_half (n := xs.length) (by rw [Coarsen.envAt_vars]; exact e23.trans (rsi_eq hpre))
      (by omega), ofNat_mul8', base_of (B := z2) (r := 5) rfl,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    show g' 3 + _ = g' 35
    rw [e3, e35]

/-- **`jc`'s aliases**, at a cut whose regions start with `jc`'s. -/
theorem jc_al (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    {d : MachineData} {p j : Nat} (hclo : Clo m0 e c g) (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (hpH : p ≤ xs.length / 2) (h2 : 2 ≤ j) (e25 : g 25 = BitVec.ofNat 64 (8 * p))
    (e36 : g 36 = reg m0 .rdx + BitVec.ofNat 64 (8 * (xs.length / 2 + j - p)))
    (e39 : g 39 = reg m0 .rdx + BitVec.ofNat 64 (8 * (xs.length / 2 + j - 2)))
    (hk : Keeps σ S m0 d.dmem) {B : Cut2} (hrs : B.rs.take 6 = jc.rs) :
    ∀ q ∈ jc.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · have h5 : (B.rs.take 6).take 5 = rs0 := by rw [hrs]; rfl
    rw [List.take_take, show min 5 6 = 5 from rfl] at h5
    exact clos2_al hpre h5 e17 hclo hk q hq
  · rw [List.mem_singleton] at hq
    subst hq
    show (add64 (.var 36) (.var 25)).eval _ = _ + BitVec.ofInt 64 16
    rw [ev_add, base_of (B := B) (r := 5) (j := 39) (n := 16)
      (by rw [← List.getElem?_take_of_lt (show 5 < 6 by decide), hrs]; rfl)]
    show g 36 + g 25 = g 39 + _
    rw [e36, e25, e39, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc,
      BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      show 8 * (xs.length / 2 + j - p) + 8 * p = 8 * (xs.length / 2 + j - 2) + 16 by omega]

/-- **A leaf at `jc`**, the hole at the half's word `j - 1`. -/
theorem jc_at (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut A) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + jc.i)) {σ' : List (Nat × Sym)}
    (hok : edgeOkF 18 σ' A jc 5 Sy (writable A) = true) {p i j : Nat}
    (hP : PJC p i j m0 sizes xs e c sp (gOf σ' (A.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) jc (Pq rt σ S m0 jc (PJC p i j m0 sizes xs e c sp))
      (gOf σ' (A.envAt k g st.data)) st' (rtRel σ.own) := by
  obtain ⟨-, -, hregA, -, -⟩ := hA.p
  obtain ⟨hww, hfx⟩ := ww_of_edgeOkF hok
  have hk' := keeps_leaf hpre hS hA hcA hregA.bornVS hm hww
  have ⟨⟨⟨hclo, _, _, _, hN, _⟩, _, hpH, _⟩, ⟨_, e25, _⟩, _, hiH, h2j, hji, _, e36, _, _, e39, _⟩ := hP
  have hroom := room hpre hN
  set g' := gOf σ' (A.envAt k g st.data)
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 128 := by
    rw [← base17 hA]; show (sv σ' 17).eval _ = _; rw [fixed_sv hfx (by decide)]; rfl
  have r5 : RegionOk σ S m0 jc 5 (g' 39) 16 := by
    rw [e39]
    exact s_born hpre (j := xs.length / 2 + j - 2) (m := 2) (by decide) (by decide) (by decide)
      (by omega)
  obtain ⟨hreg, hba⟩ := ins_regs1 hpre (B := jc) hclo e17 rfl (by decide) rfl (b5 := g' 39) rfl r5
    fun r hr b n hbr => absurd hbr (by
      rw [Cut.regions_get, List.getElem?_eq_none (by simp [jc, rs0]; omega)]; simp)
  exact next_at hpre hS hA hcA frameCut_jc (by decide) hm hpc hok hreg hba
    (jc_al hpre hclo e17 hpH h2j e25 e36 e39 hk' rfl) (fun q hq => by cases hq) hP

/-- The outcomes once the second half's word `i` is in place: the next word, the final merge. -/
abbrev Fin2 [Kraken.Labels] (Stp : MachineState → Prop)
    (k : Nat) (rt : Runtime) (σ : RtState) (S p i : Nat) (m0 : MachineData)
    (sizes xs : List Nat) (e c sp : BitVec 64) (st : MachineState) : Prop :=
  (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ja (Pq rt σ S m0 ja (PJA p (i + 1) m0 sizes xs e c sp)) g st (rtRel σ.own)) ∨
    (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) x (Pq rt σ S m0 x (PX m0 sizes xs)) g st (rtRel σ.own)) ∨ Stp st

/-! ## The steps -/

/-- **`ja` to `jb`**: the half's word `i` stored at the scratch's word `n / 2 + i`, the word before
it read; both are indices of `sizes` (the bounds checks' panics refuted). -/
theorem ja_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {p i : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) ja (Pq rt σ S m0 ja (PJA p i m0 sizes xs e c sp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) jb (Pq rt σ S m0 jb (PJB p i m0 sizes xs e c sp)) g st (rtRel σ.own))
      st := by
  obtain ⟨-, -, hregA, -, hb, hx, hpi, hiH, hp0, hpH⟩ := hA.p
  have ⟨⟨hclo, e22, e23, h2, hN, hv⟩, h1p, hpH', hp8, e32, e43, e44⟩ := hb
  have ⟨e24, e25, e26, e27, e28, e29⟩ := hx
  have hroom := room hpre hN
  have hnws := (s_region hpre).1.1
  unfold NoWrap at hnws
  have hkeep := keeps_at hpre hS hA frameCut_ja
  have e17 := base17 hA
  have e3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have h1 : 1 ≤ i := by omega
  have hilen : xs.length / 2 + i < xs.length := by omega
  have hKl : (keySort sizes (W xs (xs.length / 2) i)).length = i := length_keySort_W _ _ (by omega)
  have hK0 : (keySort sizes (W xs 0 (xs.length / 2))).length = xs.length / 2 :=
    length_keySort_W _ _ (by omega)
  obtain ⟨hxs, hx64⟩ := word_ok hpre (getD_mem hilen)
  have hy := L2_getD_lt (sizes := sizes) (xs := xs) (i := i) (by omega) (r := i - 1) (by omega)
  obtain ⟨hys, hy64⟩ := word_ok hpre (L2_get_mem (sizes := sizes) hilen (r := i - 1) (by omega))
  rw [hy] at hys hy64
  set E := ja.envAt k g st.data with hE
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 (xs.getD (xs.length / 2 + i) 0) :=
    Sort4.load_elem (by show some (g 28, 8) = _; rw [e28]) hv hilen
  have L6 : E.load 6 0 8 =
      BitVec.ofNat 64 ((keySort sizes (W xs (xs.length / 2) i)).getD (i - 1) 0) :=
    load_piece (o := xs.length / 2) (t := i - 1)
      (by show some (g 29, 16) = _; rw [e29, show xs.length / 2 + i - 1 = xs.length / 2 + (i - 1) by omega])
      hpH (by omega)
  have hslen := slen_lt hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wJa ⟨trivial, trivial, trivial, trivial⟩ ?_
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
  · obtain ⟨hwr, hww⟩ := wrJa
    obtain ⟨hword, hso⟩ := store1 hpre hA frameCut_ja hm (r := 6) (b := xs.length / 2 + i - 1)
      (n := 16) (lo := 8) (w := xs.length / 2 + i) (by show some (g 29, 16) = _; rw [e29])
      (by decide) (by omega) (by decide) (by omega) hwr hww (fun a h => .inl h)
      (by show (E.load 5 0 8).toNat = _; rw [L5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64])
    have hH' : Piece m0 st'.data (xs.length / 2) (L2 sizes xs i) := by
      refine UsizesAt.append (piece_keep' hpre (w := xs.length / 2 + i) hso (fun a h => h) hS hpH
        (by omega) (by omega) (.inr (by rw [hKl]))) ?_ ?_
      · rw [hKl, addr_add, ← Nat.mul_add]
        exact usizes_one (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) hword
      · unfold NoWrap
        simp only [List.length_append, hKl, List.length_singleton]
        rw [toNat_add_ofNat _ _ (by omega)]; omega
    set g' := gOf σJb E with hg'
    have e33 : g' 33 = BitVec.ofNat 64 (xs.getD (xs.length / 2 + i) 0) := L5
    have e34 : g' 34 = BitVec.ofNat 64 ((L2 sizes xs i).getD (i - 1) 0) := by rw [hy]; exact L6
    have e30 : g' 30 = sp + BitVec.ofNat 64 (xs.getD (xs.length / 2 + i) 0) * BitVec.ofNat 64 8 := by
      show (sizeAt (.load 5 0 8)).eval E = _
      rw [sizeAt, ev_add, ev_mul8]; show g 43 + E.load 5 0 8 * _ = _; rw [e43, L5]
    have e31 : g' 31 = sp + BitVec.ofNat 64 ((L2 sizes xs i).getD (i - 1) 0) * BitVec.ofNat 64 8 := by
      show (sizeAt (.load 6 0 8)).eval E = _
      rw [sizeAt, ev_add, ev_mul8]; show g 43 + E.load 6 0 8 * _ = _; rw [e43, L6, hy]
    have hx' : Idx2 m0 xs.length p i g' := ⟨e24, e25, e26, e27, e28, e29⟩
    have hclo' : Clo m0 e c g' := hclo
    have e17' : g' 17 = rspOf m0 - BitVec.ofNat 64 128 := e17
    have hk' := keeps_leaf hpre hS hA frameCut_ja hregA.bornVS hm (ww_of_edgeOkF okJaJb).1
    have r5 : RegionOk σ S m0 jb 5 (g 28) 8 := by
      rw [e28]
      exact v_born hpre (j := xs.length / 2 + i) (m := 1) (by decide) (by decide) (by decide) (by omega)
    have r6 : RegionOk σ S m0 jb 6 (g 29) 16 := by
      rw [e29]
      exact s_born hpre (j := xs.length / 2 + i - 1) (m := 2) (by decide) (by decide) (by decide)
        (by omega)
    have a56 : Apart (g 28) 8 (g 29) 16 := by
      rw [e28, e29]
      exact vs_apart hpre (j := xs.length / 2 + i) (m := 1) (j' := xs.length / 2 + i - 1) (m' := 2)
        (by omega) (by omega) (by decide) (by decide)
    obtain ⟨hreg', hba'⟩ := ins_regs hpre (B := jb) (g := g') hclo' e17' rfl (by decide) rfl
      (b5 := g 28) (b6 := g 29) rfl rfl r5 r6 a56
      fun r hr b n hbr => by
        match r, hr, hbr with
        | 7, _, hbr =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
          rw [e30]; exact size_regionOk hpre (by decide) (by decide) hxs
        | 8, _, hbr =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
          rw [e31]; exact size_regionOk hpre (by decide) (by decide) (by rw [hy]; exact hys)
        | r + 9, _, hbr => cases hbr
    refine .done _ ⟨g', next_at hpre hS hA frameCut_ja frameCut_jb (by decide) hm hpc okJaJb hreg' hba'
      (fun q hq => ?_) (fun q hq => by cases hq)
      ⟨⟨⟨hclo, e22, e23, h2, hN, v_keep' hpre hso
        (fun a h => h.imp_left fun h => ⟨xs.length / 2 + i, by omega, h⟩) hS hv⟩, h1p, hpH', hp8, e32,
        e43, e44⟩, hx', hpi, hiH, e33, e34, e30, e31,
        piece_keep' hpre (w := xs.length / 2 + i) hso (fun a h => h) hS hp0 (by omega) (by omega)
          (.inr (by rw [hK0]; omega)), hH'⟩⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact ja_al (k := k) (g := g') hpre hclo' e17' e22 e3 e23 hN h1 hx' hk' (B := jb) rfl q hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
      rcases hq with rfl | rfl | rfl
      · show (sizeAt (.var 33)).eval _ = _ + BitVec.ofInt 64 0
        rw [sizeAt, ev_add, ev_mul8, base_of (B := jb) (r := 7) rfl, z0, BitVec.add_zero]
        show g 43 + g' 33 * _ = g' 30
        rw [e30, e33, e43]
      · show (sizeAt (.var 34)).eval _ = _ + BitVec.ofInt 64 0
        rw [sizeAt, ev_add, ev_mul8, base_of (B := jb) (r := 8) rfl, z0, BitVec.add_zero]
        show g 43 + g' 34 * _ = g' 31
        rw [e31, e34, e43]
      · show (add64 (.var 27) (.var 25)).eval _ = _ + BitVec.ofInt 64 8
        rw [ev_add, base_of (B := jb) (r := 6) rfl]
        show g 27 + g 25 = g 29 + _
        rw [e27, e25, e29, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc,
          BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          show 8 * (xs.length / 2 + (i - p)) + 8 * p = 8 * (xs.length / 2 + i - 1) + 8 by omega]

/-- **`jb`**: the half's word `x` against the word `y` before it. Not below: `x` stays, then on
(`Fin2`). Below: `y` moves right, the hole at the half's `0` (`z2`) or the inner loop (`jc`). -/
theorem jb_step (hp : Placed code k) (hS : 200 ≤ S) (hmg : MergeS Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {p i : Nat} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) jb (Pq rt σ S m0 jb (PJB p i m0 sizes xs e c sp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st => Fin2 Stp k rt σ S p i m0 sizes xs e c sp st ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) z2 (Pq rt σ S m0 z2 (PZ2 p i m0 sizes xs e c sp)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) jc (Pq rt σ S m0 jc (PJC p i i m0 sizes xs e c sp)) g st (rtRel σ.own)))
      st := by
  have hS128 : 128 ≤ S := by omega
  obtain ⟨-, -, -, -, hb, hx, hpi, hiH, e33, e34, e30, e31, hp0, hL2⟩ := hA.p
  have ⟨⟨hclo, e22, e23, h2, hN, hv⟩, h1p, hpH', hp8, e32, e43, e44⟩ := hb
  have ⟨e24, e25, e26, e27, e28, e29⟩ := hx
  have hroom := room hpre hN
  have hkeep := keeps_at hpre hS128 hA frameCut_jb
  have h1 : 1 ≤ i := by omega
  have hilen : xs.length / 2 + i < xs.length := by omega
  have hn64 : xs.length < 2 ^ 64 := by omega
  have hLl := L2_length (sizes := sizes) (xs := xs) (i := i) (by omega)
  have hK0 : (keySort sizes (W xs 0 (xs.length / 2))).length = xs.length / 2 :=
    length_keySort_W _ _ (by omega)
  obtain ⟨hxs, hx64⟩ := word_ok hpre (getD_mem hilen)
  obtain ⟨hys, hy64⟩ := word_ok hpre (L2_get_mem (sizes := sizes) hilen (r := i - 1) (by omega))
  set E := jb.envAt k g st.data with hE
  have h23 : E.vars 23 = BitVec.ofNat 64 xs.length := by rw [Coarsen.envAt_vars, e23, rsi_eq hpre]
  have L7 : E.load 7 0 8 = BitVec.ofNat 64 (sizes.getD (xs.getD (xs.length / 2 + i) 0) 0) :=
    load_size' hpre (by show some (g 30, 8) = _; rw [e30]) hkeep hxs
  have L8 : E.load 8 0 8 = BitVec.ofNat 64 (sizes.getD ((L2 sizes xs i).getD (i - 1) 0) 0) :=
    load_size' hpre (by show some (g 31, 8) = _; rw [e31]) hkeep hys
  have hcmp : (lessIb (.load 8 0 8) (.load 7 0 8) (.var 33) (.var 34)).eval E =
      !decide (KeyLt sizes (xs.getD (xs.length / 2 + i) 0) ((L2 sizes xs i).getD (i - 1) 0)) := by
    rw [lessIb_eval]
    show (!Sort4.isLessV (E.load 8 0 8) (E.load 7 0 8) (g 33) (g 34)) = _
    rw [L7, L8, e33, e34, isLessV_key sizes hx64 hy64 (size_lt hpre _) (size_lt hpre _)]
  have hself : holeAt (L2 sizes xs i) i i (xs.getD (xs.length / 2 + i) 0) = L2 sizes xs i := by
    rw [← L2_getD_self (sizes := sizes) (by omega)]; exact holeAt_self (by omega)
  have e26' : (Sym.var 26).eval E = BitVec.ofNat 64 (8 + 8 * p) - BitVec.ofNat 64 (8 * i) := e26
  -- the leaves that write the frame only: `x` stays
  have stay : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      writesWithin Sy [(0, 0, 128)] = true →
      ¬KeyLt sizes (xs.getD (xs.length / 2 + i) 0) ((L2 sizes xs i).getD (i - 1) 0) →
      IBase p m0 sizes xs e c sp g st'.data ∧
        Piece m0 st'.data 0 (keySort sizes (W xs 0 (xs.length / 2))) ∧
        Piece m0 st'.data (xs.length / 2) (keySort sizes (W xs (xs.length / 2) (i + 1))) :=
    fun {st' Sy} hm hw hlt => by
      have hso := hm.sameOutside_within hA.wf hw
      have hR : ∀ a, InLim E [(0, 0, 128)] a → FrameByte m0 a := fun a h =>
        dirty_frame hA frameCut_jb h
      refine ⟨⟨⟨hclo, e22, e23, h2, hN, vs_frame hpre hS128 hso hR hv fun t ht => v_vs hpre ht⟩,
        h1p, hpH', hp8, e32, e43, e44⟩,
        vs_frame hpre hS128 hso hR hp0 fun t ht => piece_vs hpre (by rw [hK0]; omega) ht, ?_⟩
      rw [← fill2 (sizes := sizes) hilen le_rfl (fun _ => hlt) (fun r h1 h2 => absurd h2 (by omega)),
        hself]
      exact vs_frame hpre hS128 hso hR hL2 fun t ht => piece_vs hpre (by rw [hLl]; omega) ht
  -- the leaves where `y` moves right: the hole at `i - 1`
  have shift : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      WritesW Sy 6 8 (.var 34) → writesWithin Sy [(6, 8, 16)] = true →
      IBase p m0 sizes xs e c sp g st'.data ∧
        Piece m0 st'.data 0 (keySort sizes (W xs 0 (xs.length / 2))) ∧
        Piece m0 st'.data (xs.length / 2)
          (holeAt (L2 sizes xs i) (i - 1) i ((L2 sizes xs i).getD (i - 1) 0)) :=
    fun {st' Sy} hm hwr hww => by
      obtain ⟨hword, hso⟩ := store1 hpre hA frameCut_jb hm (r := 6) (b := xs.length / 2 + i - 1)
        (n := 16) (lo := 8) (w := xs.length / 2 + i) (by show some (g 29, 16) = _; rw [e29])
        (by decide) (by omega) (by decide) (by omega) hwr hww (fun a h => .inl h)
        (by show (g 34).toNat = _; rw [e34, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy64])
      refine ⟨⟨⟨hclo, e22, e23, h2, hN, v_keep' hpre hso
        (fun a h => h.imp_left fun h => ⟨xs.length / 2 + i, by omega, h⟩) hS128 hv⟩, h1p, hpH', hp8,
        e32, e43, e44⟩, piece_keep' hpre (w := xs.length / 2 + i) hso (fun a h => h) hS128 hp0
          (by omega) (by omega) (.inr (by rw [hK0]; omega)), ?_⟩
      have := piece_store hpre hso (fun a h => h) hS128 hL2 (by rw [hLl]; omega) (by omega)
        (by rw [hLl]; omega) hword
      rwa [show xs.length / 2 + i - xs.length / 2 = i by omega, ← hself,
        holeAt_set le_rfl (by omega), hself, holeAt_shift (by omega) le_rfl (by omega)] at this
  obtain ⟨wa, wb, wc, wd⟩ := wrJb
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wJb
    ⟨rfl, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the half's last word: the final merge
    have c0 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 24) (.lit 1))
      (.bin .sub .W64 (.var 23) half)).eval E = true := hc.1
    have c1 : (lessIb (.load 8 0 8) (.load 7 0 8) (.var 33) (.var 34)).eval E = true := hc.2.1
    rw [cond_last2 h23 hn64 e24 (by omega), decide_eq_true_eq] at c0
    rw [hcmp, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    obtain ⟨-, h0', hH'⟩ := stay hm wc c1
    obtain ⟨v5, v5'⟩ := v_word_lim hpre (E := E) (r := 5) (j := xs.length / 2 + i) hilen
      (by show some (g 28, 8) = _; rw [e28])
    refine Eventually.mono (ins_merge hS hmg hpre hA frameCut_jb hm argsJbX hpc rfl okJbX ?_ v5'
      ⟨hclo, e22, e23, h2, hN, hv⟩ h0' (by rw [← c0]; exact hH'))
      fun _ h => .inl (h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h))
    intro r b n hbr hb t ht hin
    simp only [jb, ja, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e28]; exact v5 t ht
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      exact absurd hin (by rw [e29]; exact s_not_v hpre (m := 2) (by omega) ht)
  · -- the next word
    have c0 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 24) (.lit 1))
      (.bin .sub .W64 (.var 23) half)).eval E = false := hc.1
    have c1 : (lessIb (.load 8 0 8) (.load 7 0 8) (.var 33) (.var 34)).eval E = true := hc.2.1
    rw [cond_last2 h23 hn64 e24 (by omega), decide_eq_false_iff_not] at c0
    rw [hcmp, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    obtain ⟨hb', h0', hH'⟩ := stay hm wd c1
    exact .done _ (.inl (.inl ⟨_, ja_next2 hpre hS128 hA frameCut_jb hm hpc okJbJa hb' hx hpi
      (by omega) h0' hH'⟩))
  · -- `y` moved right, the hole at the half's `0`
    have c0 : (SBool.cmp .eq .W64 (.var 25) (.var 26)).eval E = true := hc.1
    have c1 : (lessIb (.load 8 0 8) (.load 7 0 8) (.var 33) (.var 34)).eval E = false := hc.2.1
    rw [cond_ctr e25 e26' (by omega) (by omega), decide_eq_true_eq] at c0
    rw [hcmp, Bool.not_eq_false', decide_eq_true_eq] at c1
    obtain ⟨hb', h0', hH'⟩ := shift hm wa wb
    rw [show i - 1 = 0 by omega] at hH' c1
    have e35 : (gOf σZ2 E) 35 = reg m0 .rdx + BitVec.ofNat 64 (8 * (xs.length / 2)) := by
      show (add64 (.var 3) (mul8 half)).eval E = _
      rw [ev_add, ev_mul8, ev_half h23 hn64, ofNat_mul8']
      show g 3 + _ = _; rw [show g 3 = reg m0 .rdx from hA.fixed.regs .rdx]
    exact .done _ (.inr (.inl ⟨_, z2_at hpre hS128 hA frameCut_jb hm hpc okJbZ2
      ⟨hb', hx, hpi, hiH, e33, e35, ⟨hH', fun r _ hr => by rwa [show r = 0 by omega]⟩, h0'⟩⟩))
  · -- `y` moved right, the inner loop
    have c0 : (SBool.cmp .eq .W64 (.var 25) (.var 26)).eval E = false := hc.1
    have c1 : (lessIb (.load 8 0 8) (.load 7 0 8) (.var 33) (.var 34)).eval E = false := hc.2.1
    rw [cond_ctr e25 e26' (by omega) (by omega), decide_eq_false_iff_not] at c0
    rw [hcmp, Bool.not_eq_false', decide_eq_true_eq] at c1
    obtain ⟨hb', h0', hH'⟩ := shift hm wa wb
    refine .done _ (.inr (.inr ⟨_, jc_at hpre hS128 hA frameCut_jb hm hpc okJbJc
      ⟨hb', hx, hpi, hiH, by omega, le_rfl, e33, ?_, e26, L7, ?_,
        ⟨hH', fun r h1 h2 => by rwa [show r = i - 1 by omega]⟩, h0'⟩⟩))
    · show g 27 = _
      rw [e27, show xs.length / 2 + (i - p) = xs.length / 2 + i - p by omega]
    · show (add64 (add64 (.var 27) (.var 25)) m16).eval E = _
      rw [ev_add, ev_add]
      show g 27 + g 25 + BitVec.ofNat 64 18446744073709551600 = _
      rw [e27, e25, BitVec.add_assoc (reg m0 .rdx), ← BitVec.ofNat_add,
        show 8 * (xs.length / 2 + (i - p)) + 8 * p = 8 * (xs.length / 2 + i) by omega,
        add_m16 _ (by omega)]

/-- **`z2`**: the half's word stored at its word `0`, the insertion done. -/
theorem z2_step (hp : Placed code k) (hS : 200 ≤ S) (hmg : MergeS Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {p i : Nat} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) z2 (Pq rt σ S m0 z2 (PZ2 p i m0 sizes xs e c sp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (Fin2 Stp k rt σ S p i m0 sizes xs e c sp) st := by
  have hS128 : 128 ≤ S := by omega
  obtain ⟨-, -, -, -, hb, hx, hpi, hiH, e33, e35, ⟨hh, hlt⟩, hp0⟩ := hA.p
  have ⟨⟨hclo, e22, e23, h2, hN, hv⟩, h1p, hpH', hp8, e32, e43, e44⟩ := hb
  have ⟨e24, e25, e26, e27, e28, e29⟩ := hx
  have hroom := room hpre hN
  have hilen : xs.length / 2 + i < xs.length := by omega
  have hn64 : xs.length < 2 ^ 64 := by omega
  have hLl := L2_length (sizes := sizes) (xs := xs) (i := i) (by omega)
  have hK0 : (keySort sizes (W xs 0 (xs.length / 2))).length = xs.length / 2 :=
    length_keySort_W _ _ (by omega)
  obtain ⟨hxs, hx64⟩ := word_ok hpre (getD_mem hilen)
  set E := z2.envAt k g st.data with hE
  have h23 : E.vars 23 = BitVec.ofNat 64 xs.length := by rw [Coarsen.envAt_vars, e23, rsi_eq hpre]
  have hHl : (holeAt (L2 sizes xs i) 0 i ((L2 sizes xs i).getD 0 0)).length = i + 1 := by
    rw [holeAt_length (Nat.zero_le _) (by omega), hLl]
  have fill : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      WritesW Sy 5 0 (.var 33) → writesWithin Sy [(0, 0, 128), (5, 0, 8)] = true →
      IBase p m0 sizes xs e c sp g st'.data ∧
        Piece m0 st'.data 0 (keySort sizes (W xs 0 (xs.length / 2))) ∧
        Piece m0 st'.data (xs.length / 2) (keySort sizes (W xs (xs.length / 2) (i + 1))) :=
    fun {st' Sy} hm hwr hww => by
      obtain ⟨hword, hso⟩ := store1 hpre hA frameCut_z2 hm (r := 5) (b := xs.length / 2) (n := 8)
        (lo := 0) (w := xs.length / 2) (by show some (g 35, 8) = _; rw [e35])
        (by decide) (by omega) (by decide) (by omega) hwr hww
        (fun a h => (inLim_append.mp (show InLim E ([(0, 0, 128)] ++ [(5, 0, 8)]) a from h)).symm)
        (by show (g 33).toNat = _; rw [e33, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64])
      refine ⟨⟨⟨hclo, e22, e23, h2, hN, v_keep' hpre hso
        (fun a h => h.imp_left fun h => ⟨xs.length / 2, by omega, h⟩) hS128 hv⟩, h1p, hpH', hp8, e32,
        e43, e44⟩, piece_keep' hpre (w := xs.length / 2) hso (fun a h => h) hS128 hp0 (by omega)
          (by omega) (.inr (by rw [hK0]; omega)), ?_⟩
      have := piece_store hpre hso (fun a h => h) hS128 hh (by rw [hHl]; omega) le_rfl
        (by rw [hHl]; omega) hword
      rwa [Nat.sub_self, holeAt_set (Nat.zero_le _) (by omega),
        fill2 hilen (Nat.zero_le _) (fun h => absurd h (by omega)) hlt] at this
  obtain ⟨wa, wb, wc, wd⟩ := wrZ2
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZ2 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have c0 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 24) (.lit 1))
      (.bin .sub .W64 (.var 23) half)).eval E = true := hc.1
    rw [cond_last2 h23 hn64 e24 (by omega), decide_eq_true_eq] at c0
    obtain ⟨-, h0', hH'⟩ := fill hm wa wb
    refine Eventually.mono (ins_merge hS hmg hpre hA frameCut_z2 hm argsZ2X hpc rfl okZ2X ?_
      (fun a ⟨_, hq, _⟩ => by cases hq) ⟨hclo, e22, e23, h2, hN, hv⟩ h0' (by rw [← c0]; exact hH'))
      fun _ h => h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h)
    intro r b n hbr hb t ht hin
    simp only [z2, List.mem_singleton] at hb
    subst hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    exact absurd hin (by rw [e35]; exact s_not_v hpre (m := 1) (by omega) ht)
  · have c0 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 24) (.lit 1))
      (.bin .sub .W64 (.var 23) half)).eval E = false := hc.1
    rw [cond_last2 h23 hn64 e24 (by omega), decide_eq_false_iff_not] at c0
    obtain ⟨hb', h0', hH'⟩ := fill hm wc wd
    exact .done _ (.inl ⟨_, ja_next2 hpre hS128 hA frameCut_z2 hm hpc okZ2Ja hb' hx hpi (by omega)
      h0' hH'⟩)

/-- **`jc`**: the word `y` before the hole read, an index of `sizes`. -/
theorem jc_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {p i j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) jc (Pq rt σ S m0 jc (PJC p i j m0 sizes xs e c sp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) jd (Pq rt σ S m0 jd (PJD p i j m0 sizes xs e c sp)) g st (rtRel σ.own))
      st := by
  obtain ⟨-, -, hregA, -, hP⟩ := hA.p
  have ⟨hb, hx, hpi, hiH, h2j, hji, e33, e36, e37, e38, e39, ⟨hh, hlt⟩, hp0⟩ := hP
  have ⟨⟨hclo, e22, e23, h2, hN, hv⟩, h1p, hpH', hp8, e32, e43, e44⟩ := hb
  have hroom := room hpre hN
  have hilen : xs.length / 2 + i < xs.length := by omega
  have hLl := L2_length (sizes := sizes) (xs := xs) (i := i) (by omega)
  have hK0 : (keySort sizes (W xs 0 (xs.length / 2))).length = xs.length / 2 :=
    length_keySort_W _ _ (by omega)
  have hHl : (holeAt (L2 sizes xs i) (j - 1) i ((L2 sizes xs i).getD (j - 1) 0)).length = i + 1 := by
    rw [holeAt_length (by omega) (by omega), hLl]
  set E := jc.envAt k g st.data with hE
  have hy : (holeAt (L2 sizes xs i) (j - 1) i ((L2 sizes xs i).getD (j - 1) 0)).getD (j - 2) 0 =
      (L2 sizes xs i).getD (j - 2) 0 := holeAt_get_lt (by omega) (by omega) (by omega)
  obtain ⟨hys, hy64⟩ := word_ok hpre (L2_get_mem (sizes := sizes) hilen (r := j - 2) (by omega))
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 ((L2 sizes xs i).getD (j - 2) 0) := by
    rw [← hy]
    exact load_piece (o := xs.length / 2) (t := j - 2)
      (by show some (g 39, 16) = _; rw [e39, show xs.length / 2 + j - 2 = xs.length / 2 + (j - 2) by omega])
      hh (by rw [hHl]; omega)
  have hslen := slen_lt hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wJc ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · refine (panic_false hc.1 ?_).elim
    show (E.load 5 0 8).toNat < (g 44).toNat
    rw [L5, e44, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy64, Nat.mod_eq_of_lt hslen]
    exact hys
  · have hso := hm.sameOutside_within hA.wf wrJc
    have hR : ∀ a, InLim E [] a → FrameByte m0 a := fun a ⟨_, hq, _⟩ => by cases hq
    have hk' := keeps_leaf hpre hS hA frameCut_jc hregA.bornVS hm (ww_of_edgeOkF okJcJd).1
    set g' := gOf σJd E with hg'
    have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 128 := by have := base17 hA; exact this
    have e40 : g' 40 = BitVec.ofNat 64 ((L2 sizes xs i).getD (j - 2) 0) := L5
    have e41 : g' 41 = sp + BitVec.ofNat 64 ((L2 sizes xs i).getD (j - 2) 0) * BitVec.ofNat 64 8 := by
      show (sizeAt (.load 5 0 8)).eval E = _
      rw [sizeAt, ev_add, ev_mul8]; show g 43 + E.load 5 0 8 * _ = _; rw [e43, L5]
    have r5 : RegionOk σ S m0 jd 5 (g' 39) 16 := by
      rw [show g' 39 = g 39 from rfl, e39]
      exact s_born hpre (j := xs.length / 2 + j - 2) (m := 2) (by decide) (by decide) (by decide)
        (by omega)
    obtain ⟨hreg, hba⟩ := ins_regs1 hpre (B := jd) (g := g') hclo e17 rfl (by decide) rfl
      (b5 := g' 39) rfl r5 fun r hr b n hbr => by
        match r, hr, hbr with
        | 6, _, hbr =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
          rw [e41]; exact size_regionOk hpre (by decide) (by decide) hys
        | r + 7, _, hbr => cases hbr
    refine .done _ ⟨g', next_at hpre hS hA frameCut_jc frameCut_jd (by decide) hm hpc okJcJd hreg hba
      (fun q hq => ?_) (fun q hq => by cases hq)
      ⟨⟨⟨⟨hclo, e22, e23, h2, hN, vs_frame hpre hS hso hR hv fun t ht => v_vs hpre ht⟩, h1p, hpH', hp8,
        e32, e43, e44⟩, hx, hpi, hiH, h2j, hji, e33, e36, e37, e38, e39,
        ⟨vs_frame hpre hS hso hR hh fun t ht => piece_vs hpre (by rw [hHl]; omega) ht, hlt⟩,
        vs_frame hpre hS hso hR hp0 fun t ht => piece_vs hpre (by rw [hK0]; omega) ht⟩, e40, e41⟩⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact jc_al hpre (g := g') hclo e17 hpH' h2j hx.2.1 e36 e39 hk' jd_rs q hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      have e8 : (add64 m8 (.var 36)).eval (jd.envAt k g' st'.data) + g' 25 =
          g' 39 + BitVec.ofNat 64 8 := by
        rw [ev_add]
        show BitVec.ofNat 64 18446744073709551608 + g 36 + g 25 = g 39 + _
        rw [e36, hx.2.1, e39, BitVec.add_comm (BitVec.ofNat 64 18446744073709551608), add_m8 _ (by omega),
          BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          show 8 * (xs.length / 2 + j - p - 1) + 8 * p = 8 * (xs.length / 2 + j - 2) + 8 by omega]
      rcases hq with rfl | rfl | rfl
      · show (sizeAt (.var 40)).eval _ = _ + BitVec.ofInt 64 0
        rw [sizeAt, ev_add, ev_mul8, base_of (B := jd) (r := 6) rfl,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        show g 43 + g' 40 * _ = g' 41
        rw [e41, e40, e43]
      · show (add64 (add64 m8 (.var 36)) (.var 25)).eval _ = _ + BitVec.ofInt 64 8
        rw [ev_add, base_of (B := jd) (r := 5) rfl]
        exact e8
      · show (add64 (.var 25) (add64 m8 (.var 36))).eval _ = _ + BitVec.ofInt 64 8
        rw [ev_add, base_of (B := jd) (r := 5) rfl, BitVec.add_comm]
        exact e8

/-- **`jd`**: the half's word `x` against `y` before the hole. Below: `y` moves right, the hole one
word left, at the half's `0` (`z2`) or back to `jc`. Else `x` fills the hole, then on (`Fin2`). -/
theorem jd_step (hp : Placed code k) (hS : 200 ≤ S) (hmg : MergeS Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {p i j : Nat} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) jd (Pq rt σ S m0 jd (PJD p i j m0 sizes xs e c sp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st => Fin2 Stp k rt σ S p i m0 sizes xs e c sp st ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) z2 (Pq rt σ S m0 z2 (PZ2 p i m0 sizes xs e c sp)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) jc
        (Pq rt σ S m0 jc (PJC p i (j - 1) m0 sizes xs e c sp)) g st (rtRel σ.own))) st := by
  have hS128 : 128 ≤ S := by omega
  obtain ⟨-, -, -, -, ⟨hb, hx, hpi, hiH, h2j, hji, e33, e36, e37, e38, e39, ⟨hh, hlt⟩, hp0⟩, e40,
    e41⟩ := hA.p
  have ⟨⟨hclo, e22, e23, h2, hN, hv⟩, h1p, hpH', hp8, e32, e43, e44⟩ := hb
  have ⟨e24, e25, e26, e27, e28, e29⟩ := hx
  have hroom := room hpre hN
  have hkeep := keeps_at hpre hS128 hA frameCut_jd
  have hilen : xs.length / 2 + i < xs.length := by omega
  have hn64 : xs.length < 2 ^ 64 := by omega
  have hLl := L2_length (sizes := sizes) (xs := xs) (i := i) (by omega)
  have hK0 : (keySort sizes (W xs 0 (xs.length / 2))).length = xs.length / 2 :=
    length_keySort_W _ _ (by omega)
  have hHl : (holeAt (L2 sizes xs i) (j - 1) i ((L2 sizes xs i).getD (j - 1) 0)).length = i + 1 := by
    rw [holeAt_length (by omega) (by omega), hLl]
  obtain ⟨hxs, hx64⟩ := word_ok hpre (getD_mem hilen)
  obtain ⟨hys, hy64⟩ := word_ok hpre (L2_get_mem (sizes := sizes) hilen (r := j - 2) (by omega))
  set E := jd.envAt k g st.data with hE
  have h23 : E.vars 23 = BitVec.ofNat 64 xs.length := by rw [Coarsen.envAt_vars, e23, rsi_eq hpre]
  have L6 : E.load 6 0 8 = BitVec.ofNat 64 (sizes.getD ((L2 sizes xs i).getD (j - 2) 0) 0) :=
    load_size' hpre (by show some (g 41, 8) = _; rw [e41]) hkeep hys
  have hcmp : (lessId (.load 6 0 8) (.var 38) (.var 33) (.var 40)).eval E =
      decide (KeyLt sizes (xs.getD (xs.length / 2 + i) 0) ((L2 sizes xs i).getD (j - 2) 0)) := by
    rw [lessId_eval]
    show Sort4.isLessV (E.load 6 0 8) (g 38) (g 33) (g 40) = _
    rw [L6, e38, e33, e40, isLessV_key sizes hx64 hy64 (size_lt hpre _) (size_lt hpre _)]
  have e37' : (add64 (.lit 8) (.var 37)).eval E =
      BitVec.ofNat 64 (8 + 8 * p) - BitVec.ofNat 64 (8 * (j - 1)) := by
    rw [ev_add]; show BitVec.ofNat 64 8 + g 37 = _; rw [e37, ctr_step (by omega)]
  have hr5 : E.regions[5]? =
      some (reg m0 .rdx + BitVec.ofNat 64 (8 * (xs.length / 2 + j - 2)), 16) := by
    show some (g 39, 16) = _; rw [e39]
  have shift : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      WritesW Sy 5 8 (.var 40) → writesWithin Sy [(5, 8, 16)] = true →
      IBase p m0 sizes xs e c sp g st'.data ∧
        Piece m0 st'.data 0 (keySort sizes (W xs 0 (xs.length / 2))) ∧
        Piece m0 st'.data (xs.length / 2)
          (holeAt (L2 sizes xs i) (j - 2) i ((L2 sizes xs i).getD (j - 2) 0)) :=
    fun {st' Sy} hm hwr hww => by
      obtain ⟨hword, hso⟩ := store1 hpre hA frameCut_jd hm (r := 5) (b := xs.length / 2 + j - 2)
        (n := 16) (lo := 8) (w := xs.length / 2 + j - 1) hr5 (by decide) (by omega) (by decide)
        (by omega) hwr hww (fun a h => .inl h)
        (by show (g 40).toNat = _; rw [e40, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy64])
      refine ⟨⟨⟨hclo, e22, e23, h2, hN, v_keep' hpre hso
        (fun a h => h.imp_left fun h => ⟨xs.length / 2 + j - 1, by omega, h⟩) hS128 hv⟩, h1p, hpH',
        hp8, e32, e43, e44⟩, piece_keep' hpre (w := xs.length / 2 + j - 1) hso (fun a h => h) hS128
          hp0 (by omega) (by omega) (.inr (by rw [hK0]; omega)), ?_⟩
      have := piece_store hpre hso (fun a h => h) hS128 hh (by rw [hHl]; omega) (by omega)
        (by rw [hHl]; omega) hword
      rwa [show xs.length / 2 + j - 1 - xs.length / 2 = j - 1 by omega,
        holeAt_set (by omega) (by omega), show j - 2 = j - 1 - 1 by omega,
        holeAt_shift (by omega) (by omega) (by omega)] at this
  have fill : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      WritesW Sy 5 8 (.var 33) → writesWithin Sy [(0, 0, 128), (5, 8, 16)] = true →
      ¬KeyLt sizes (xs.getD (xs.length / 2 + i) 0) ((L2 sizes xs i).getD (j - 2) 0) →
      IBase p m0 sizes xs e c sp g st'.data ∧
        Piece m0 st'.data 0 (keySort sizes (W xs 0 (xs.length / 2))) ∧
        Piece m0 st'.data (xs.length / 2) (keySort sizes (W xs (xs.length / 2) (i + 1))) :=
    fun {st' Sy} hm hwr hww hge => by
      obtain ⟨hword, hso⟩ := store1 hpre hA frameCut_jd hm (r := 5) (b := xs.length / 2 + j - 2)
        (n := 16) (lo := 8) (w := xs.length / 2 + j - 1) hr5 (by decide) (by omega) (by decide)
        (by omega) hwr hww
        (fun a h => (inLim_append.mp (show InLim E ([(0, 0, 128)] ++ [(5, 8, 16)]) a from h)).symm)
        (by show (g 33).toNat = _; rw [e33, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64])
      refine ⟨⟨⟨hclo, e22, e23, h2, hN, v_keep' hpre hso
        (fun a h => h.imp_left fun h => ⟨xs.length / 2 + j - 1, by omega, h⟩) hS128 hv⟩, h1p, hpH',
        hp8, e32, e43, e44⟩, piece_keep' hpre (w := xs.length / 2 + j - 1) hso (fun a h => h) hS128
          hp0 (by omega) (by omega) (.inr (by rw [hK0]; omega)), ?_⟩
      have := piece_store hpre hso (fun a h => h) hS128 hh (by rw [hHl]; omega) (by omega)
        (by rw [hHl]; omega) hword
      rwa [show xs.length / 2 + j - 1 - xs.length / 2 = j - 1 by omega,
        holeAt_set (by omega) (by omega),
        fill2 hilen (by omega) (fun _ => by rwa [show j - 1 - 1 = j - 2 by omega]) hlt] at this
  obtain ⟨wa, wb, wc, wd, we, wf⟩ := wrJd
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wJd
    ⟨trivial, trivial, rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `y` moved right, the hole at the half's `0`
    have c0 : (SBool.cmp .eq .W64 (.var 25) (add64 (.lit 8) (.var 37))).eval E = true := hc.1
    have c1 : (lessId (.load 6 0 8) (.var 38) (.var 33) (.var 40)).eval E = true := hc.2.1
    rw [cond_ctr e25 e37' (by omega) (by omega), decide_eq_true_eq] at c0
    rw [hcmp, decide_eq_true_eq] at c1
    obtain ⟨hb', h0', hH'⟩ := shift hm wa wb
    rw [show j - 2 = 0 by omega] at hH' c1
    have e35 : (gOf σZ2 E) 35 = reg m0 .rdx + BitVec.ofNat 64 (8 * (xs.length / 2)) := by
      show (add64 (.var 3) (mul8 half)).eval E = _
      rw [ev_add, ev_mul8, ev_half h23 hn64, ofNat_mul8']
      show g 3 + _ = _; rw [show g 3 = reg m0 .rdx from hA.fixed.regs .rdx]
    exact .done _ (.inr (.inl ⟨_, z2_at hpre hS128 hA frameCut_jd hm hpc okJdZ2
      ⟨hb', hx, hpi, hiH, e33, e35, ⟨hH', fun r _ hr => by
        rcases Nat.eq_zero_or_pos r with rfl | hr0
        · exact c1
        · exact hlt r (by omega) hr⟩, h0'⟩⟩))
  · -- `y` moved right, back to the inner loop
    have c0 : (SBool.cmp .eq .W64 (.var 25) (add64 (.lit 8) (.var 37))).eval E = false := hc.1
    have c1 : (lessId (.load 6 0 8) (.var 38) (.var 33) (.var 40)).eval E = true := hc.2.1
    rw [cond_ctr e25 e37' (by omega) (by omega), decide_eq_false_iff_not] at c0
    rw [hcmp, decide_eq_true_eq] at c1
    obtain ⟨hb', h0', hH'⟩ := shift hm wa wb
    have e36' : (add64 m8 (.var 36)).eval E =
        reg m0 .rdx + BitVec.ofNat 64 (8 * (xs.length / 2 + (j - 1) - p)) := by
      rw [ev_add]; show BitVec.ofNat 64 18446744073709551608 + g 36 = _
      rw [e36, BitVec.add_comm, add_m8 _ (by omega),
        show xs.length / 2 + j - p - 1 = xs.length / 2 + (j - 1) - p by omega]
    have e39' : (add64 (.var 39) m8).eval E =
        reg m0 .rdx + BitVec.ofNat 64 (8 * (xs.length / 2 + (j - 1) - 2)) := by
      rw [ev_add]; show g 39 + BitVec.ofNat 64 18446744073709551608 = _
      rw [e39, add_m8 _ (by omega),
        show xs.length / 2 + j - 2 - 1 = xs.length / 2 + (j - 1) - 2 by omega]
    rw [show j - 2 = j - 1 - 1 by omega] at hH'
    refine .done _ (.inr (.inr ⟨_, jc_at hpre hS128 hA frameCut_jd hm hpc okJdJc
      ⟨hb', hx, hpi, hiH, by omega, by omega, e33, e36', e37', e38, e39',
        ⟨hH', fun r h1 h2 => ?_⟩, h0'⟩⟩))
    rcases Nat.lt_or_ge r (j - 1) with h | h
    · rwa [show r = j - 2 by omega]
    · exact hlt r h h2
  · -- `x` in place, the half's last word: the final merge
    have c0 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 24) (.lit 1))
      (.bin .sub .W64 (.var 23) half)).eval E = true := hc.1
    have c1 : (lessId (.load 6 0 8) (.var 38) (.var 33) (.var 40)).eval E = false := hc.2.1
    rw [cond_last2 h23 hn64 e24 (by omega), decide_eq_true_eq] at c0
    rw [hcmp, decide_eq_false_iff_not] at c1
    obtain ⟨-, h0', hH'⟩ := fill hm wc wd c1
    refine Eventually.mono (ins_merge hS hmg hpre hA frameCut_jd hm argsJdX hpc rfl okJdX ?_
      (fun a ⟨_, hq, _⟩ => by cases hq) ⟨hclo, e22, e23, h2, hN, hv⟩ h0' (by rw [← c0]; exact hH'))
      fun _ h => .inl (h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h))
    intro r b n hbr hb t ht hin
    simp only [jd, jc, List.mem_singleton] at hb
    subst hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    exact absurd hin (by rw [e39]; exact s_not_v hpre (m := 2) (by omega) ht)
  · -- `x` in place: the next word
    have c0 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 24) (.lit 1))
      (.bin .sub .W64 (.var 23) half)).eval E = false := hc.1
    have c1 : (lessId (.load 6 0 8) (.var 38) (.var 33) (.var 40)).eval E = false := hc.2.1
    rw [cond_last2 h23 hn64 e24 (by omega), decide_eq_false_iff_not] at c0
    rw [hcmp, decide_eq_false_iff_not] at c1
    obtain ⟨hb', h0', hH'⟩ := fill hm we wf c1
    exact .done _ (.inl (.inl ⟨_, ja_next2 hpre hS128 hA frameCut_jd hm hpc okJdJa hb' hx hpi
      (by omega) h0' hH'⟩))

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
