module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Ins1

/-!
# `quicksort`'s small sort: the second half's insertion, its facts

The second half's words past the `p` presorted ones are inserted one by one into the scratch from
its word `n / 2`, the first half already sorted there. At `ja` the scratch's words `n / 2` on hold
`keySort` of the second half's first `i` words (`PJA`); the code keeps `i`, `8 p`, a counter and
the addresses in ghosts 24 to 29 (`Idx2`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

/-- The second half's counters, `n` words, `p` presorted, at its word `i`: `i` (ghost 24), `8 p`
(25), `8 + 8 p - 8 i` (26), the scratch's word `n / 2 + i - p` (27), `v`'s word `n / 2 + i` (28), the
scratch's word `n / 2 + i - 1` (29). -/
def Idx2 (m0 : MachineData) (n p i : Nat) (g : Nat → BitVec 64) : Prop :=
  g 24 = BitVec.ofNat 64 i ∧ g 25 = BitVec.ofNat 64 (8 * p) ∧
    g 26 = BitVec.ofNat 64 (8 + 8 * p) - BitVec.ofNat 64 (8 * i) ∧
    g 27 = reg m0 .rdx + BitVec.ofNat 64 (8 * (n / 2 + (i - p))) ∧
    g 28 = reg m0 .rdi + BitVec.ofNat 64 (8 * (n / 2 + i)) ∧
    g 29 = reg m0 .rdx + BitVec.ofNat 64 (8 * (n / 2 + i - 1))

/-- The facts at `ja`: `p ≤ i < n - n / 2`, the first half sorted in the scratch, the second's first
`i` words sorted from its word `n / 2`. -/
def PJA [Kraken.Labels] (p i : Nat) (m0 : MachineData) (sizes xs : List Nat) (e c sp : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IBase p m0 sizes xs e c sp g d ∧ Idx2 m0 xs.length p i g ∧ p ≤ i ∧
    i < xs.length - xs.length / 2 ∧ Piece m0 d 0 (keySort sizes (W xs 0 (xs.length / 2))) ∧
    Piece m0 d (xs.length / 2) (keySort sizes (W xs (xs.length / 2) i))

theorem frameCut_ja : FrameCut ja := ⟨rfl, fun q hq => by simpa [ja] using hq⟩

/-- `x + 8 a - 8`, `-8` as the code's literal. -/
theorem add_m8 (x : BitVec 64) {a : Nat} (ha : 1 ≤ a) :
    x + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 18446744073709551608 =
      x + BitVec.ofNat 64 (8 * (a - 1)) := by
  rw [show 8 * a = 8 * (a - 1) + 8 by omega, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
    show BitVec.ofNat 64 8 + BitVec.ofNat 64 18446744073709551608 = 0#64 from rfl, BitVec.add_zero]

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **`ja`'s regions**: `rs0`, `v`'s word `n / 2 + i` and the scratch's words `n / 2 + i - 1`,
`n / 2 + i`, born. -/
theorem ja_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64} {p i : Nat}
    (hclo : Clo m0 e c g) (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128) (hN : xs.length ≤ 32)
    (h1 : 1 ≤ i) (hi : i < xs.length - xs.length / 2) (hx : Idx2 m0 xs.length p i g) :
    RegsOk σ S m0 ja g ∧ BornApart ja g := by
  have hroom := room hpre hN
  obtain ⟨-, -, -, -, e28, e29⟩ := hx
  refine ins_regs hpre hclo e17 rfl (by decide) rfl (b5 := g 28) (b6 := g 29) rfl rfl ?_ ?_ ?_
    fun r hr b n hbr => absurd hbr (by rw [Cut.regions_get, List.getElem?_eq_none (by simp [ja, rs0]; omega)]; simp)
  · rw [e28]
    exact v_born hpre (j := xs.length / 2 + i) (m := 1) (by decide) (by decide) (by decide) (by omega)
  · rw [e29]
    exact s_born hpre (j := xs.length / 2 + i - 1) (m := 2) (by decide) (by decide) (by decide)
      (by omega)
  · rw [e28, e29]
    exact vs_apart hpre (j := xs.length / 2 + i) (m := 1) (j' := xs.length / 2 + i - 1) (m' := 2)
      (by omega) (by omega) (by decide) (by decide)

/-- **`ja`'s aliases**, at a cut whose regions start with `ja`'s. -/
theorem ja_al (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64} {d : MachineData}
    {p i : Nat} (hclo : Clo m0 e c g) (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi) (e3 : g 3 = reg m0 .rdx) (e23 : g 23 = reg m0 .rsi)
    (hN : xs.length ≤ 32) (h1 : 1 ≤ i) (hx : Idx2 m0 xs.length p i g)
    (hk : Keeps σ S m0 d.dmem) {B : Cut2} (hrs : B.rs.take 7 = ja.rs) :
    ∀ q ∈ ja.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨e24, -, -, -, e28, e29⟩ := hx
  have hr : ∀ r < 7, B.rs[r]? = ja.rs[r]? := fun r hr => by rw [← List.getElem?_take_of_lt hr, hrs]
  have ehalf : (mul8 half).eval (B.envAt k g d) = BitVec.ofNat 64 (8 * (xs.length / 2)) := by
    rw [ev_mul8, ev_half (by rw [Coarsen.envAt_vars, e23, rsi_eq hpre]) (by omega), ofNat_mul8']
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · have h5 : (B.rs.take 7).take 5 = rs0 := by rw [hrs]; rfl
    rw [List.take_take, show min 5 7 = 5 from rfl] at h5
    exact clos2_al hpre h5 e17 hclo hk q hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show (add64 (add64 (.var 22) (mul8 half)) (mul8 (.var 24))).eval _ = _ + BitVec.ofInt 64 0
      rw [ev_add, ev_add, ev_mul8 (.var 24), ehalf, base_of (hr 5 (by decide))]
      show g 22 + _ + g 24 * _ = g 28 + _
      rw [e22, e24, e28, ofNat_mul8', BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
      exact (BitVec.add_zero _).symm
    · show (add64 scrH (mul8 (.var 24))).eval _ = _ + BitVec.ofInt 64 8
      rw [scrH, ev_add, ev_add, ev_mul8 (.var 24), ehalf, base_of (hr 6 (by decide))]
      show g 3 + _ + g 24 * _ = g 29 + _
      rw [e3, e24, e29, ofNat_mul8', show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl,
        BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show 8 * (xs.length / 2) + 8 * i = 8 * (xs.length / 2 + i - 1) + 8 by omega]

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
