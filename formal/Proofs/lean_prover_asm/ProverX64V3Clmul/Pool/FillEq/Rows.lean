module

public import ProverX64V3Clmul.Pool.FillEq.Steps
public import ProverX64V3Clmul.Pool.FillEq.Contract

/-!
# The rows of a chunk (x86-64)

The output's bytes written so far are a range of offsets from the output's base, each the byte
`fillByte` of the tables in the memory `d0` the claim started from (`Written`).

`group_loop`: from `L19` at block `q` of a row whose entries start at `E`, with `high[row]` in the
row's registers (`RowRegs`), the blocks `q` to `L / 4` write the row's entries `E + 4 q` to `E + L`
(`GroupSpec` for the products, `groupEnd_spec` for the loop's step), then the row's end (`b22`).

`row_loop`: from `L18` at row `j` of the rows from `R0` (the chunk's first, entries from
`E0 = R0 L`), the rows `j` to `nr` write their entries (`rowStart_spec`, `RowSpec`, `rowMid_spec`,
`group_loop`, `rowEnd_spec`), then `L21` (`rowsDone_spec`).
-/

namespace ProverX64V3Clmul.Pool.FillEq

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure02
open ProverAsm.Runtime (WordAt FillLayout FillOk fillByte fillEntry word192 byte192 fieldMul
  writeBytes get?_writeBytes wordOf wordOf_congr)

@[expose] public section

/-- Memory `d` is `d0` with the output's bytes at the offsets `lo` to `hi` from its base written,
each `fillByte` of `d0`'s tables. -/
def Written (y : FillLayout) (d0 d : DataMem) (lo hi : Nat) : Prop :=
  ∀ p, d.get? p = if lo ≤ (p - y.base).toNat ∧ (p - y.base).toNat < hi then
    some (fillByte fieldMul y d0 p) else d0.get? p

end

public section

/-! ## Words -/

theorem wordOf_lt (d : DataMem) (a : BitVec 64) : ∀ n, wordOf d a n < 256 ^ n
  | 0 => by simp [wordOf]
  | n + 1 => by
    have ih := wordOf_lt d a n
    have hb := ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat_lt
    rw [wordOf, List.range_succ, List.map_append, List.sum_append, ← wordOf] at *
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [Nat.pow_succ]
    have : ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat * 256 ^ n ≤ 255 * 256 ^ n :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- A mapped 24 bytes hold their 192-bit word. -/
theorem wordAt_word192 {d : DataMem} {a : BitVec 64} (h : Mapped d a 24) :
    WordAt d a 24 (word192 d a).toNat :=
  ⟨h, by rw [word192, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    have := wordOf_lt d a 24; omega)]⟩

theorem addr_add (a : BitVec 64) (x z : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 z = a + BitVec.ofNat 64 (x + z) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem sub_base (a : BitVec 64) (x : Nat) (hx : x < 2 ^ 64) :
    (a + BitVec.ofNat 64 x - a).toNat = x := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

/-! ## The bytes written -/

theorem Written.refl (y : FillLayout) (d0 : DataMem) (lo : Nat) : Written y d0 d0 lo lo := fun p ↦ by
  rw [ite_eq_right (by omega)]

/-- Outside the output, memory is `d0`'s. -/
theorem Written.outside {y : FillLayout} {d0 d : DataMem} {lo hi : Nat} (h : Written y d0 d lo hi)
    (hhi : hi ≤ 24 * y.n) {q : BitVec 64} (hq : ¬ y.Out q) : d.get? q = d0.get? q := by
  rw [h q, ite_eq_right fun h' ↦ hq (by simp only [FillLayout.Out, InRange]; omega)]

theorem Written.mapped {y : FillLayout} {d0 d : DataMem} {lo hi : Nat} (h : Written y d0 d lo hi)
    {a : BitVec 64} {n : Nat} (hm : Mapped d0 a n) : Mapped d a n := fun i hi ↦ by
  rw [h]
  split
  · rfl
  · exact hm i hi

/-- **A block's four entries**: the 96 bytes from offset `hi`, the products of `h` by the `l i`,
are the next entries. -/
theorem Written.step {y : FillLayout} (hok : FillOk y) {d0 d : DataMem} {lo hi : Nat}
    (hw : Written y d0 d lo hi) (hlo : lo ≤ hi) (h24 : hi % 24 = 0) (hn : hi + 96 ≤ 24 * y.n)
    {h : BitVec 192} {l : Nat → BitVec 192}
    (hval : ∀ i < 4, fillEntry fieldMul y d0 (hi / 24 + i) = fieldMul h (l i)) :
    Written y d0 (writeBytes d (y.base + BitVec.ofNat 64 hi)
      (fun b ↦ byte192 (fieldMul h (l (b / 24))) (b % 24)) 96) lo (hi + 96) := fun p ↦ by
  have hb := hok.base_lt
  rw [get?_writeBytes _ _ _ _ _ (by decide), hw p]
  have key : (p - (y.base + BitVec.ofNat 64 hi)).toNat < 96 ↔
      hi ≤ (p - y.base).toNat ∧ (p - y.base).toNat < hi + 96 := by
    constructor <;> intro h' <;> bv_omega
  by_cases hin : (p - (y.base + BitVec.ofNat 64 hi)).toNat < 96
  · have h' := key.mp hin
    have he : (p - (y.base + BitVec.ofNat 64 hi)).toNat = (p - y.base).toNat - hi := by bv_omega
    rw [ite_eq_left hin, ite_eq_left ⟨by omega, h'.2⟩, he, fillByte]
    obtain ⟨x, hx⟩ : ∃ x, (p - y.base).toNat = hi + x := ⟨_, (Nat.add_sub_cancel' h'.1).symm⟩
    rw [hx, Nat.add_sub_cancel_left, show (hi + x) / 24 = hi / 24 + x / 24 by omega,
      show (hi + x) % 24 = x % 24 by omega, hval _ (by omega)]
  · rw [ite_eq_right hin]
    by_cases h2 : lo ≤ (p - y.base).toNat ∧ (p - y.base).toNat < hi
    · rw [ite_eq_left h2, ite_eq_left ⟨h2.1, by omega⟩]
    · rw [ite_eq_right h2, ite_eq_right fun h3 ↦ by
        rcases Nat.lt_or_ge (p - y.base).toNat hi with h4 | h4
        · exact h2 ⟨h3.1, h4⟩
        · exact hin (key.mpr ⟨h4, h3.2⟩)]

/-- A table's word in `d` is `d0`'s, the table apart from the output. -/
theorem Written.word {y : FillLayout} (hok : FillOk y) {d0 d : DataMem} {lo hi : Nat}
    (hw : Written y d0 d lo hi) (hhi : hi ≤ 24 * y.n) {a : BitVec 64}
    (hr : ∀ j < 24, y.Reads (a + BitVec.ofNat 64 j)) (hm : Mapped d0 a 24) :
    WordAt d a 24 (word192 d0 a).toNat := by
  have hag : ∀ j < 24, d.get? (a + BitVec.ofNat 64 j) = d0.get? (a + BitVec.ofNat 64 j) :=
    fun j hj ↦ hw.outside hhi fun ho ↦ hok.apart _ ho (hr j hj)
  have := wordAt_word192 (hw.mapped hm)
  rwa [word192, wordOf_congr hag] at this

/-! ## The blocks of a row -/

theorem ofNat_sub_one {r : Nat} (hr : 0 < r) (h64 : r < 2 ^ 64) :
    BitVec.ofNat 64 r - 1#64 = BitVec.ofNat 64 (r - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem ofNat_eq_zero {r : Nat} (h64 : r < 2 ^ 64) : BitVec.ofNat 64 r = 0#64 ↔ r = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64] at this
    exact this
  · rintro rfl
    rfl

variable [h : Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-- **The blocks of a row**, from block `q`. -/
theorem group_loop (hp : Placed Closure0Closure02.code k) (hv : VecSpecs k Rd Wr) {y : FillLayout}
    (hok : FillOk y) {d0 : DataMem} (hlowm : Mapped d0 y.lp (24 * y.L))
    (houtm : Mapped d0 y.base (24 * y.n)) {E lo : Nat}
    {hrow : BitVec 192} (hlo : lo ≤ 24 * E) (hEL : E + y.L ≤ y.n)
    (hval : ∀ i < y.L, fillEntry fieldMul y d0 (E + i) =
      fieldMul hrow (word192 d0 (y.lp + BitVec.ofNat 64 (24 * i))))
    (hRl : ∀ i < 24 * y.L, Rd (y.lp + BitVec.ofNat 64 i))
    (hWo : ∀ i, 24 * E ≤ i → i < 24 * (E + y.L) → Rd (y.base + BitVec.ofNat 64 i) ∧ Wr (y.base + BitVec.ofNat 64 i)) :
    ∀ r q (st : MachineState), q + r = y.L / 4 → 0 < r →
      st.pc = Host.addrOf (k + b21Offset) → reg st.data .r14 = BitVec.ofNat 64 r →
      reg st.data .r15 = BitVec.ofNat 64 (96 * q) → reg st.data .r8 = y.lp + 64#64 →
      reg st.data .r10 = y.base + BitVec.ofNat 64 (24 * E) + 64#64 →
      st.data.zmms.get (.ymm .mm0) = gSpill → RowRegs hrow st.data.zmms →
      Written y d0 st.data.dmem lo (24 * E + 96 * q) →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b22Offset) ∧
        (∀ r, r ≠ .r14 → r ≠ .r15 → reg st'.data r = reg st.data r) ∧
        st'.data.zmms.get (.ymm .mm0) = gSpill ∧ RowRegs hrow st'.data.zmms ∧
        st'.data.df = st.data.df ∧ Written y d0 st'.data.dmem lo (24 * (E + y.L))) st
  | 0, _, _, _, hr, _, _, _, _, _, _, _, _ => absurd hr (Nat.lt_irrefl 0)
  | r + 1, q, st, hqr, _, hpc, hr14, hr15, hr8, hr10, hz0, hrr, hw => by
    have hS := scalarAt_strip (h := h) hp
    have hA : ∀ i, @Host.addrOf (stripZmmsDfHost h) i = Host.addrOf i := addrOf_stripZmmsDfHost h
    have hb := hok.base_lt
    have hL4 := hok.L_four
    have hq4 : 4 * q + 4 ≤ y.L := by omega
    have hhi : 24 * E + 96 * q + 96 ≤ 24 * y.n := by omega
    -- The four words of `low` and the 96 bytes of output.
    have hladdr : ∀ i, reg st.data .r8 + reg st.data .r15 - 64#64 + BitVec.ofNat 64 (24 * i) =
        y.lp + BitVec.ofNat 64 (24 * (4 * q + i)) := fun i ↦ by
      rw [hr8, hr15, BitVec.add_assoc, BitVec.add_comm 64#64, ← BitVec.add_assoc,
        BitVec.add_sub_cancel, addr_add]
      congr 2
      omega
    have hoaddr : reg st.data .r10 + reg st.data .r15 - 64#64 =
        y.base + BitVec.ofNat 64 (24 * E + 96 * q) := by
      rw [hr10, hr15, BitVec.add_assoc, BitVec.add_comm 64#64, ← BitVec.add_assoc,
        BitVec.add_sub_cancel, addr_add]
    have hlw : ∀ i < 4, WordAt st.data.dmem (reg st.data .r8 + reg st.data .r15 - 64#64 +
        BitVec.ofNat 64 (24 * i)) 24 (word192 d0 (y.lp + BitVec.ofNat 64 (24 * (4 * q + i)))).toNat :=
      fun i hi ↦ by
        rw [hladdr]
        refine hw.word hok (by omega) (fun j hj ↦ .inr ?_) (fun j hj ↦ ?_)
        · simp only [InRange]
          rw [addr_add, sub_base _ _ (by have := hok.lp_lt; omega)]
          omega
        · rw [addr_add]
          exact hlowm _ (by omega)
    have hom : Mapped st.data.dmem (reg st.data .r10 + reg st.data .r15 - 64#64) 96 := by
      rw [hoaddr]
      exact hw.mapped (GPowers.mapped_sub houtm hhi)
    -- The four entries of `low` and the 96 bytes of output: no wrap, apart.
    have hla0 : reg st.data .r8 + reg st.data .r15 - 64#64 = y.lp + BitVec.ofNat 64 (24 * (4 * q)) := by
      have := hladdr 0
      rwa [show BitVec.ofNat 64 (24 * 0) = 0#64 from rfl, BitVec.add_zero,
        show 4 * q + 0 = 4 * q by omega] at this
    have hlp := hok.lp_lt
    have hlaN : (reg st.data .r8 + reg st.data .r15 - 64#64).toNat = y.lp.toNat + 96 * q := by
      rw [hla0, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hoaN : (reg st.data .r10 + reg st.data .r15 - 64#64).toNat = y.base.toNat + (24 * E + 96 * q) := by
      rw [hoaddr, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hap : Apart (reg st.data .r8 + reg st.data .r15 - 64#64) 96
        (reg st.data .r10 + reg st.data .r15 - 64#64) 96 := by
      unfold Apart
      rw [hlaN, hoaN]
      by_contra hc
      let p : BitVec 64 := BitVec.ofNat 64 (max (y.lp.toNat + 96 * q) (y.base.toNat + (24 * E + 96 * q)))
      have hpn : p.toNat = max (y.lp.toNat + 96 * q) (y.base.toNat + (24 * E + 96 * q)) := by
        simp only [p, BitVec.toNat_ofNat]
        omega
      refine hok.apart p ?_ (.inr ?_)
      · simp only [FillLayout.Out, InRange]
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hpn]; omega)), hpn]
        omega
      · simp only [InRange]
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hpn]; omega)), hpn]
        omega
    refine Eventually.bindR (hv.group st hrow
      (fun i ↦ word192 d0 (y.lp + BitVec.ofNat 64 (24 * (4 * q + i)))) hpc hz0 hrr hlw hom
      (by rw [hlaN]; omega) (by rw [hoaN]; omega) hap
      (fun i hi ↦ by rw [hla0, addr_add]; exact hRl _ (by omega))
      (fun i hi ↦ by rw [hoaddr, addr_add]; exact hWo _ (by omega) (by omega)))
      fun st1 ⟨hpc1, hregs1, hdf1, hz1, hrr1, hd1⟩ ↦ ?_
    have hw1 : Written y d0 st1.data.dmem lo (24 * E + 96 * q + 96) := by
      rw [hd1, hoaddr]
      refine hw.step hok (h := hrow)
        (l := fun i ↦ word192 d0 (y.lp + BitVec.ofNat 64 (24 * (4 * q + i)))) (by omega) (by omega)
        hhi fun i hi ↦ ?_
      rw [show (24 * E + 96 * q) / 24 + i = E + (4 * q + i) by omega]
      exact hval _ (by omega)
    have hreg1 : ∀ r, reg st1.data r = reg st.data r := hregs1
    refine Eventually.bindR (Eventually.lift_stripZmmsDfAcc (@groupEnd_spec (stripZmmsDfHost h) k Rd Wr hS st1
      (by rw [hA]; exact hpc1))) fun st2 ⟨⟨hpc2, hr142, hr152, hk2, hd2⟩, hz2, hdf2⟩ ↦ ?_
    simp only [hA] at hpc2
    have hr64 : r + 1 < 2 ^ 64 := by omega
    rw [hreg1, hr14, ofNat_sub_one (by omega) hr64, Nat.add_sub_cancel] at hpc2 hr142
    rw [hreg1, hr15] at hr152
    have hw2 : Written y d0 st2.data.dmem lo (24 * E + 96 * q + 96) := by rw [hd2]; exact hw1
    have hk : ∀ r, r ≠ .r14 → r ≠ .r15 → reg st2.data r = reg st.data r := fun r h1 h2 ↦
      (hk2 r h1 h2).trans (hreg1 r)
    by_cases hr0 : r = 0
    · subst hr0
      rw [ite_eq_left rfl] at hpc2
      refine .done _ ⟨hpc2, hk, by rw [hz2]; exact hz1, by rw [hz2]; exact hrr1,
        by rw [hdf2, hdf1], ?_⟩
      rw [show 24 * (E + y.L) = 24 * E + 96 * q + 96 by omega]
      exact hw2
    · rw [ite_eq_right (fun h ↦ hr0 ((ofNat_eq_zero (by omega)).mp h))] at hpc2
      have hw2' : Written y d0 st2.data.dmem lo (24 * E + 96 * (q + 1)) := by
        rw [show 24 * E + 96 * (q + 1) = 24 * E + 96 * q + 96 by omega]
        exact hw2
      refine (group_loop hp hv hok hlowm houtm hlo hEL hval hRl hWo r (q + 1) st2 (by omega) (by omega)
        hpc2 hr142 ?_ ((hk .r8 (by decide) (by decide)).trans hr8)
        ((hk .r10 (by decide) (by decide)).trans hr10) (by rw [hz2]; exact hz1)
        (by rw [hz2]; exact hrr1) hw2').monoR
        fun st' ⟨hpc', hk', hz', hrr', hdf', hw'⟩ ↦ ⟨hpc', fun r h1 h2 ↦ (hk' r h1 h2).trans
          (hk r h1 h2), hz', hrr', by rw [hdf', hdf2, hdf1], hw'⟩
      rw [hr152, show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, ← BitVec.ofNat_add]
      congr 1

/-! ## The rows -/

/-- The registers the rows keep. -/
@[expose] def rowsKept : List Reg64 :=
  [.rax, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r11, .r12, .r13]

omit h in
/-- Entry `x` of row `R` is `high[R]` times `low[x - R L]`. -/
theorem fillEntry_row (y : FillLayout) (hL : 0 < y.L) (d0 : DataMem) (R i : Nat) (hi : i < y.L) :
    fillEntry fieldMul y d0 (R * y.L + i) =
      fieldMul (word192 d0 (y.hp + BitVec.ofNat 64 (24 * R)))
        (word192 d0 (y.lp + BitVec.ofNat 64 (24 * i))) := by
  rw [fillEntry, Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hi, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

/-- **The rows of a chunk**, from row `j`. -/
theorem row_loop (hp : Placed Closure0Closure02.code k) (hv : VecSpecs k Rd Wr) {y : FillLayout}
    (hok : FillOk y) {d0 : DataMem} (hlowm : Mapped d0 y.lp (24 * y.L))
    (houtm : Mapped d0 y.base (24 * y.n)) (hhighm : Mapped d0 y.hp (24 * y.H)) {R0 nr lo : Nat}
    (hlo : lo ≤ 24 * (R0 * y.L)) (hRn : R0 + nr ≤ y.H) (hL4 : 4 ≤ y.L)
    (hRl : ∀ i < 24 * y.L, Rd (y.lp + BitVec.ofNat 64 i)) (hRh : ∀ i < 24 * y.H, Rd (y.hp + BitVec.ofNat 64 i))
    (hWo : ∀ i, 24 * (R0 * y.L) ≤ i → i < 24 * (R0 * y.L + nr * y.L) →
      Rd (y.base + BitVec.ofNat 64 i) ∧ Wr (y.base + BitVec.ofNat 64 i)) :
    ∀ rr j (st : MachineState), j + rr = nr → 0 < rr →
      st.pc = Host.addrOf (k + b20Offset) → reg st.data .rbx = BitVec.ofNat 64 j →
      reg st.data .rax = BitVec.ofNat 64 nr → reg st.data .rdx = BitVec.ofNat 64 (y.L / 4) →
      reg st.data .r8 = y.lp + 64#64 →
      reg st.data .r10 = y.base + BitVec.ofNat 64 (24 * (R0 * y.L + j * y.L)) + 64#64 →
      reg st.data .r11 = BitVec.ofNat 64 (24 * y.L) →
      reg st.data .rdi = y.hp + BitVec.ofNat 64 (24 * R0) →
      st.data.zmms.get (.ymm .mm0) = gSpill →
      Written y d0 st.data.dmem lo (24 * (R0 * y.L + j * y.L)) →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b3Offset) ∧
        (∀ r ∈ rowsKept, reg st'.data r = reg st.data r) ∧
        st'.data.zmms.get (.ymm .mm0) = gSpill ∧ st'.data.df = st.data.df ∧
        Written y d0 st'.data.dmem lo (24 * (R0 * y.L + nr * y.L))) st
  | 0, _, _, _, hr, _, _, _, _, _, _, _, _, _, _ => absurd hr (Nat.lt_irrefl 0)
  | rr + 1, j, st, hjr, _, hpc, hrbx, hrax, hrdx, hr8, hr10, hr11, hrdi, hz0, hw => by
    have hS := scalarAt_strip (h := h) hp
    have hA : ∀ i, @Host.addrOf (stripZmmsDfHost h) i = Host.addrOf i := addrOf_stripZmmsDfHost h
    have hL0 : 0 < y.L := by omega
    have hn := hok.n_eq
    have hjH : R0 + j < y.H := by omega
    have hEn : R0 * y.L + j * y.L + y.L ≤ y.n := by
      rw [hn, ← Nat.add_mul, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    -- `3 j` to R14.
    refine Eventually.bindR (Eventually.lift_stripZmmsDfAcc (@rowStart_spec (stripZmmsDfHost h) k Rd Wr hS st
      (by rw [hA]; exact hpc))) fun st1 ⟨⟨hpc1, hr141, hk1, hd1⟩, hz1, hdf1⟩ ↦ ?_
    simp only [hA] at hpc1
    -- `high[R0 + j]` to the row's registers.
    have haddr : reg st1.data .rdi + reg st1.data .r14 * 8#64 =
        y.hp + BitVec.ofNat 64 (24 * (R0 + j)) := by
      rw [hk1 .rdi (by decide), hrdi, hr141, hrbx]
      have : (BitVec.ofNat 64 j + BitVec.ofNat 64 j * 2#64) * 8#64 = BitVec.ofNat 64 (24 * j) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [this, addr_add]
      congr 2
      omega
    have hhw : WordAt st1.data.dmem (reg st1.data .rdi + reg st1.data .r14 * 8#64) 24
        (word192 d0 (y.hp + BitVec.ofNat 64 (24 * (R0 + j)))).toNat := by
      rw [haddr, hd1]
      refine hw.word hok (by omega) (fun i hi ↦ .inl ?_) (fun i hi ↦ ?_)
      · simp only [InRange]
        rw [addr_add, sub_base _ _ (by have := hok.hp_lt; omega)]
        omega
      · rw [addr_add]
        exact hhighm _ (by omega)
    have hnwr : (reg st1.data .rdi + reg st1.data .r14 * 8#64).toNat + 24 ≤ 2 ^ 64 := by
      rw [haddr, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := hok.hp_lt
      omega
    refine Eventually.bindR (hv.row st1 _ hpc1 hhw hnwr
      fun i hi ↦ by rw [haddr, addr_add]; exact hRh _ (by omega))
      fun st2 ⟨hpc2, hreg2, hd2, hdf2, hz2, hrr2⟩ ↦ ?_
    -- The block count and `0` to R14 and R15.
    refine Eventually.bindR (Eventually.lift_stripZmmsDfAcc (@rowMid_spec (stripZmmsDfHost h) k Rd Wr hS st2
      (by rw [hA]; exact hpc2))) fun st3 ⟨⟨hpc3, hr143, hr153, hk3, hd3⟩, hz3, hdf3⟩ ↦ ?_
    simp only [hA] at hpc3
    have hk13 : ∀ r, r ≠ .r14 → r ≠ .r15 → reg st3.data r = reg st.data r := fun r h1 h2 ↦
      ((hk3 r h1 h2).trans (hreg2 r)).trans (hk1 r h1)
    -- The row's blocks.
    have hval : ∀ i < y.L, fillEntry fieldMul y d0 (R0 * y.L + j * y.L + i) =
        fieldMul (word192 d0 (y.hp + BitVec.ofNat 64 (24 * (R0 + j))))
          (word192 d0 (y.lp + BitVec.ofNat 64 (24 * i))) := fun i hi ↦ by
      rw [← Nat.add_mul]
      exact fillEntry_row y hL0 d0 (R0 + j) i hi
    have hw3 : Written y d0 st3.data.dmem lo (24 * (R0 * y.L + j * y.L) + 96 * 0) := by
      rw [hd3, hd2, hd1]
      exact hw
    refine Eventually.bindR (group_loop hp hv hok hlowm houtm (by
        have := Nat.mul_le_mul_left 24 (Nat.le_add_right (R0 * y.L) (j * y.L)); omega)
      (by omega) hval hRl (fun i h1 h2 ↦ hWo i (by omega) (by
        have := Nat.mul_le_mul_right y.L (show j + 1 ≤ nr by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega)) (y.L / 4) 0 st3 (by omega) (by omega) hpc3
      (by rw [hr143, hreg2, hk1 .rdx (by decide), hrdx])
      (by rw [hr153]) ((hk13 .r8 (by decide) (by decide)).trans hr8)
      ((hk13 .r10 (by decide) (by decide)).trans hr10) (by rw [hz3, hz2, hz1]; exact hz0)
      (by rw [hz3]; exact hrr2) hw3) fun st4 ⟨hpc4, hk4, hz4, _, hdf4, hw4⟩ ↦ ?_
    have hk14 : ∀ r, r ≠ .r14 → r ≠ .r15 → reg st4.data r = reg st.data r := fun r h1 h2 ↦
      (hk4 r h1 h2).trans (hk13 r h1 h2)
    -- The row's end.
    refine Eventually.bindR (Eventually.lift_stripZmmsDfAcc (@rowEnd_spec (stripZmmsDfHost h) k Rd Wr hS st4
      (by rw [hA]; exact hpc4))) fun st5 ⟨⟨hpc5, hrbx5, hr105, hk5, hd5⟩, hz5, hdf5⟩ ↦ ?_
    simp only [hA] at hpc5
    rw [hk14 .rbx (by decide) (by decide), hrbx, hk14 .rax (by decide) (by decide), hrax]
      at hpc5
    rw [hk14 .rbx (by decide) (by decide), hrbx] at hrbx5
    rw [hk14 .r10 (by decide) (by decide), hr10, hk14 .r11 (by decide) (by decide), hr11] at hr105
    have hk15 : ∀ r ∈ rowsKept, reg st5.data r = reg st.data r := fun r hr ↦
      (hk5 r (by revert hr; cases r <;> simp [rowsKept]) (by revert hr; cases r <;> simp [rowsKept])).trans
        (hk14 r (by revert hr; cases r <;> simp [rowsKept]) (by revert hr; cases r <;> simp [rowsKept]))
    have hw5 : Written y d0 st5.data.dmem lo (24 * (R0 * y.L + (j + 1) * y.L)) := by
      rw [hd5, Nat.succ_mul j y.L, ← Nat.add_assoc]
      exact hw4
    have hnr : nr < 2 ^ 64 := by have := hok.hp_lt; omega
    have hult : BitVec.ult (BitVec.ofNat 64 j + 1#64) (BitVec.ofNat 64 nr) = decide (j + 1 < nr) := by
      rw [show BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) from (BitVec.ofNat_add ..).symm]
      simp only [BitVec.ult, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hnr]
    rw [hult] at hpc5
    by_cases hlast : j + 1 < nr
    · rw [ite_eq_left (decide_eq_true hlast)] at hpc5
      refine (row_loop hp hv hok hlowm houtm hhighm hlo hRn hL4 hRl hRh hWo rr (j + 1) st5 (by omega)
        (by omega) hpc5 (by rw [hrbx5]; exact (BitVec.ofNat_add ..).symm)
        ((hk15 .rax (by simp [rowsKept])).trans hrax) ((hk15 .rdx (by simp [rowsKept])).trans hrdx)
        ((hk15 .r8 (by simp [rowsKept])).trans hr8) ?_ ((hk15 .r11 (by simp [rowsKept])).trans hr11)
        ((hk15 .rdi (by simp [rowsKept])).trans hrdi) (by rw [hz5, hz4]) hw5).monoR
        fun st' ⟨hpc', hk', hz', hdf', hw'⟩ ↦ ⟨hpc', fun r hr ↦ (hk' r hr).trans (hk15 r hr), hz',
          by rw [hdf', hdf5, hdf4, hdf3, hdf2, hdf1], hw'⟩
      rw [hr105, show 24 * (R0 * y.L + (j + 1) * y.L) = 24 * (R0 * y.L + j * y.L) + 24 * y.L by
        have := Nat.add_mul j 1 y.L; omega, BitVec.ofNat_add]
      ac_rfl
    · rw [ite_eq_right (by simp [hlast])] at hpc5
      refine (Eventually.lift_stripZmmsDfAcc (@rowsDone_spec (stripZmmsDfHost h) k Rd Wr hS st5
        (by rw [hA]; exact hpc5))).monoR fun st6 ⟨⟨hpc6, hk6, hd6⟩, hz6, hdf6⟩ ↦
          ⟨by rw [← hA]; exact hpc6, fun r hr ↦ (hk6 r).trans (hk15 r hr), by rw [hz6, hz5, hz4],
            by rw [hdf6, hdf5, hdf4, hdf3, hdf2, hdf1], ?_⟩
      rw [hd6, show nr = j + 1 by omega]
      exact hw5

end

end ProverX64V3Clmul.Pool.FillEq
