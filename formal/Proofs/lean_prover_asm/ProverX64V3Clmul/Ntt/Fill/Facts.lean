module

public import ProverX64V3Clmul.Ntt.Fill.Contract

/-!
# A run of `Stage::fill`: its quantities and their arithmetic

`Run` bundles the entry state `m0`, `Stage` and the message's words; from them the stage `s` of
`len` words (`rows` rows), `t0`, `octet`, the frame `F` (the 184 bytes below the entry's RSP),
the padding `pad = row_words - n_lanes` and the octet's padding count `p` (`min 8 (pad - 8 octet)`:
lane `k < 8` of the octet is padding iff `k < p`, `lt_p_iff`), the row `i`'s 512 bytes of the
stage (`rowAddr`) and lane `k`'s 64 bytes of it in the message (`laneAddr`: words `w0 k + s +
i · 2^log_step`, `s < 8`).

Under `FillPre` (`Run.Pre`): the stage's rows and the lanes' words do not wrap around
(`toNat_rowAddr`, `toNat_laneAddr`), a data lane's words are the message's first
`n_lanes · msg_rows` (`idx_lt`), and the word `fillWord` gives is the lane's word or zero
(`word_data`, `word_pad`).
-/

namespace ProverX64V3Clmul.Ntt.Fill

open NativeRustcX64

@[expose] public section

/-- **A run of `Stage::fill`**: its entry state, `Stage`, the message's words. -/
structure Run where
  st : Stage
  msg : Nat → BitVec 64
  m0 : MachineData

namespace Run

variable (R : Run)

/-- The stage's address. -/
def s : BitVec 64 := reg R.m0 .rsi
/-- The stage's length in words. -/
def len : Nat := (reg R.m0 .rdx).toNat
/-- The stage's rows of 64 words. -/
def rows : Nat := R.len / 64
/-- `t0`. -/
def t0 : Nat := (reg R.m0 .rcx).toNat
/-- `octet`. -/
def oct : Nat := (reg R.m0 .r8).toNat
/-- The frame: the `fillStack` bytes below the entry's RSP. -/
def F : BitVec 64 := stackBelow R.m0 fillStack
/-- The padding lanes of a row. -/
def pad : Nat := R.st.rowWords - R.st.nLanes
/-- The octet's padding lanes, a prefix of its 8. -/
def p : Nat := min 8 (R.pad - 8 * R.oct)
/-- The residues' rows apart. -/
def step : Nat := 2 ^ R.st.logStep
/-- Lane `k`'s word of row `t0`. -/
def w0 (k : Nat) : Nat := (R.st.rowWords - 1 - (8 * R.oct + k)) * R.st.msgRows + R.t0
/-- Lane `k`'s base: its word of row `t0`'s address. -/
def base (k : Nat) : BitVec 64 := R.st.msg + BitVec.ofNat 64 (8 * R.w0 k)
/-- Row `i` of the stage. -/
def rowAddr (i : Nat) : BitVec 64 := R.s + BitVec.ofNat 64 (512 * i)
/-- Lane `k`'s 8 words of row `i`. -/
def laneAddr (i k : Nat) : BitVec 64 := R.base k + BitVec.ofNat 64 (8 * (i * R.step))
/-- The word `Stage::fill` writes at `64 i + j`. -/
def word (i j : Nat) : BitVec 64 := fillWord R.st R.msg R.t0 R.oct i j
/-- `FillPre` of the run. -/
def Pre : Prop := FillPre R.st R.msg R.m0

end Run

end

namespace Run

variable {R : Run}

public section

theorem lt_p_iff {k : Nat} (hk : k < 8) : k < R.p ↔ 8 * R.oct + k < R.pad := by
  unfold p
  omega

theorem p_le : R.p ≤ 8 := Nat.min_le_left _ _

/-- The data lanes `k ≥ p` of the octet carry data. -/
theorem word_data (i : Nat) {j : Nat} (hk : R.p ≤ j % 8) :
    R.word i j = R.msg (R.w0 (j % 8) + (j / 8 + i * R.step)) := by
  have h : ¬8 * R.oct + j % 8 < R.st.rowWords - R.st.nLanes :=
    fun h ↦ absurd ((lt_p_iff (Nat.mod_lt _ (by omega))).mpr h) (by omega)
  simp only [word, fillWord, h, ↓reduceIte, w0, step]
  congr 1
  omega

/-- A padding lane's word is zero. -/
theorem word_pad (i : Nat) {j : Nat} (hk : j % 8 < R.p) : R.word i j = 0 := by
  have h : 8 * R.oct + j % 8 < R.st.rowWords - R.st.nLanes :=
    (lt_p_iff (Nat.mod_lt _ (by omega))).mp hk
  simp only [word, fillWord, h, ↓reduceIte]

variable (h : R.Pre)
include h

theorem args : FillArgs R.st R.len R.t0 R.oct := h.2.2.2.1

theorem len_eq : R.len = 64 * R.rows := (args h).1

theorem stageAt : StageAt R.m0.dmem (reg R.m0 .rdi) R.st := h.2.1

theorem rowWords_lt : R.st.rowWords < 2 ^ 64 := (stageAt h).2.2.2.2.2.2.2.2.2.2

/-- The octet's lanes' indices are below `2^64`. -/
theorem oct_lt : 8 * R.oct + 8 < 2 ^ 64 := by
  have := (args h).2.1
  have := rowWords_lt h
  simp only [oct] at *
  omega

theorem logStep_lt : R.st.logStep < 64 := (args h).2.2.2.1

theorem len_lt : 8 * R.len < 2 ^ 63 := h.2.2.2.2.2.1

theorem s_noWrap : R.s.toNat + 8 * R.len ≤ 2 ^ 64 := h.2.2.2.2.2.2.2.2.1

theorem msg_noWrap : R.st.msg.toNat + 8 * (R.st.nLanes * R.st.msgRows) ≤ 2 ^ 64 :=
  h.2.2.2.2.2.2.2.1

/-- Row `i`'s 512 bytes are in the stage, without wrapping around. -/
theorem toNat_rowAddr {i : Nat} (hi : i < R.rows) :
    (R.rowAddr i).toNat = R.s.toNat + 512 * i ∧ R.s.toNat + 512 * i + 512 ≤ R.s.toNat + 8 * R.len := by
  have hs := s_noWrap h
  have hl := len_eq h
  have : (R.rowAddr i).toNat = R.s.toNat + 512 * i := by
    unfold rowAddr
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact ⟨this, by omega⟩

/-- A data lane's words of a row are the message's: below `n_lanes · msg_rows`. -/
theorem idx_lt {k i s : Nat} (hk8 : k < 8) (hk : R.p ≤ k) (hi : i < R.rows) (hs : s < 8) :
    R.w0 k + (s + i * R.step) < R.st.nLanes * R.st.msgRows := by
  obtain ⟨_, ho, hn, _, ht, _⟩ := args h
  have hpad : R.st.rowWords - R.st.nLanes ≤ 8 * R.oct + k := by
    have := (lt_p_iff hk8 (R := R)).not.mp (by omega)
    unfold pad at this
    omega
  have ht : R.t0 + (R.rows - 1) * R.step + 8 ≤ R.st.msgRows := ht (show 0 < R.rows by omega)
  have hmul : i * R.step ≤ (R.rows - 1) * R.step := Nat.mul_le_mul_right _ (by omega)
  have hlane : R.st.rowWords - 1 - (8 * R.oct + k) + 1 ≤ R.st.nLanes := by omega
  have hm := Nat.mul_le_mul_right R.st.msgRows hlane
  rw [Nat.add_mul, Nat.one_mul] at hm
  show (R.st.rowWords - 1 - (8 * R.oct + k)) * R.st.msgRows + R.t0 + (s + i * R.step) < _
  omega

/-- A data lane's 8 words of row `i`, without wrapping around. -/
theorem toNat_laneAddr {k i : Nat} (hk8 : k < 8) (hk : R.p ≤ k) (hi : i < R.rows) :
    (R.laneAddr i k).toNat = R.st.msg.toNat + 8 * (R.w0 k + i * R.step) ∧
      R.st.msg.toNat + 8 * (R.w0 k + i * R.step) + 64 ≤
        R.st.msg.toNat + 8 * (R.st.nLanes * R.st.msgRows) := by
  have hm := msg_noWrap h
  have h7 := idx_lt h hk8 hk hi (s := 7) (by omega)
  have : (R.laneAddr i k).toNat = R.st.msg.toNat + 8 * (R.w0 k + i * R.step) := by
    unfold laneAddr base
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  exact ⟨this, by omega⟩

end

end Run

end ProverX64V3Clmul.Ntt.Fill
