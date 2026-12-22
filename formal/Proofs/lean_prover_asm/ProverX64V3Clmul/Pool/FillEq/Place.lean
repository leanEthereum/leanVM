module

public import ProverX64V3Clmul.Pool.FillEq.Contract
public import Elf.X64.Frame

/-!
# Where the trampoline's scalar code is (x86-64)

`ScalarAt k`: the trampoline's blocks and slices without vector instructions, and the labels they
branch to, from `k`, in any `Host`. The trampoline placed at `k` in a host `h` (`Placed`) gives it
in `stripZmmsDfHost h` (`scalarAt_strip`), the host whose runs keep the vector registers and the
direction flag (`Eventually.lift_stripZmmsDf`).
-/

namespace ProverX64V3Clmul.Pool.FillEq

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure02

@[expose] public section

/-- The trampoline's scalar blocks and slices and the labels they branch to, from `k`. -/
structure ScalarAt [Host] (k : Nat) : Prop where
  b0 : b0.IsInfixAt Host.prog (k + b0Offset)
  b1a : (slice b1 0 2).IsInfixAt Host.prog (k + b1Offset)
  b1j : (slice b1 3 1).IsInfixAt Host.prog (k + b1Offset + 3)
  b3 : b3.IsInfixAt Host.prog (k + b3Offset)
  b4 : b4.IsInfixAt Host.prog (k + b4Offset)
  b5 : b5.IsInfixAt Host.prog (k + b5Offset)
  b6 : b6.IsInfixAt Host.prog (k + b6Offset)
  b7 : b7.IsInfixAt Host.prog (k + b7Offset)
  b9 : b9.IsInfixAt Host.prog (k + b9Offset)
  b11 : b11.IsInfixAt Host.prog (k + b11Offset)
  b12 : b12.IsInfixAt Host.prog (k + b12Offset)
  b13 : b13.IsInfixAt Host.prog (k + b13Offset)
  b14 : b14.IsInfixAt Host.prog (k + b14Offset)
  b15 : b15.IsInfixAt Host.prog (k + b15Offset)
  b17 : b17.IsInfixAt Host.prog (k + b17Offset)
  b18 : b18.IsInfixAt Host.prog (k + b18Offset)
  b19 : b19.IsInfixAt Host.prog (k + b19Offset)
  b20a : (slice b20 0 2).IsInfixAt Host.prog (k + b20Offset)
  b20b : (slice b20 11 3).IsInfixAt Host.prog (k + b20Offset + 11)
  b21t : (slice b21 87 3).IsInfixAt Host.prog (k + b21Offset + 87)
  b22 : b22.IsInfixAt Host.prog (k + b22Offset)
  b23 : b23.IsInfixAt Host.prog (k + b23Offset)
  b24a : (slice b24 0 4).IsInfixAt Host.prog (k + b24Offset)
  b24b : (slice b24 5 1).IsInfixAt Host.prog (k + b24Offset + 5)
  l2 : Kraken.label! label_2 = Host.addrOf (k + b4Offset)
  l4 : Kraken.label! label_4 = Host.addrOf (k + b9Offset)
  l9 : Kraken.label! label_9 = Host.addrOf (k + b7Offset)
  l10 : Kraken.label! label_10 = Host.addrOf (k + b11Offset)
  l13 : Kraken.label! label_13 = Host.addrOf (k + b17Offset)
  l16 : Kraken.label! label_16 = Host.addrOf (k + b18Offset)
  l18 : Kraken.label! label_18 = Host.addrOf (k + b20Offset)
  l19 : Kraken.label! label_19 = Host.addrOf (k + b21Offset)
  l21 : Kraken.label! label_21 = Host.addrOf (k + b3Offset)
  l22 : Kraken.label! label_22 = Host.addrOf (k + b24Offset)

end

public section

variable [h : Host] {k : Nat}

/-- **The scalar code in the stripped host.** -/
theorem scalarAt_strip (hp : Placed Closure0Closure02.code k) :
    @ScalarAt (stripZmmsDfHost h) k := by
  have hb : ∀ {b : List Directive} {j : Nat}, b.IsInfixAt Closure0Closure02.code j → b ≠ [] →
      b.all noZmmsDf = true → b.IsInfixAt (stripZmmsDfHost h).prog (k + j) :=
    fun hj hne hno ↦ isInfixAt_stripZmmsDfHost h (hj.trans hp.1 hne) hno
  have hl : ∀ {l : Label} {j : Nat}, Closure0Closure02.code[j]? = some (.label l) →
      @Kraken.label! (@instLabelsOfHost (stripZmmsDfHost h)) l =
        @Host.addrOf (stripZmmsDfHost h) (k + j) := fun hj ↦ by
    rw [stripZmmsDfHost_labels, addrOf_stripZmmsDfHost]
    exact hp.label hj
  have hs : ∀ {b : List Directive} {i n j : Nat}, b.IsInfixAt Closure0Closure02.code j →
      i ≤ b.length → (slice b i n).IsInfixAt Closure0Closure02.code (j + i) :=
    fun hj hi ↦ hj.slice' _ _ hi
  have hc : ∀ {b : List Directive} {j : Nat}, b.IsInfixAt Closure0Closure02.code j → b ≠ [] →
      b.all noZmmsDf = true → b.IsInfixAt (stripZmmsDfHost h).prog (k + j) := hb
  exact @ScalarAt.mk (stripZmmsDfHost h) k
    (hb b0_in_code (List.cons_ne_nil _ _) (by decide))
    (hb (hs b1_in_code (by decide)) (by decide) (by decide))
    (by rw [Nat.add_assoc]; exact hb (hs b1_in_code (by decide)) (by decide) (by decide))
    (hb b3_in_code (List.cons_ne_nil _ _) (by decide))
    (hb b4_in_code (List.cons_ne_nil _ _) (by decide))
    (hb b5_in_code (List.cons_ne_nil _ _) (by decide))
    (hb b6_in_code (List.cons_ne_nil _ _) (by decide))
    (hb b7_in_code (List.cons_ne_nil _ _) (by decide))
    (hb b9_in_code (List.cons_ne_nil _ _) (by decide))
    (hb b11_in_code (List.cons_ne_nil _ _) (by decide))
    (hb b12_in_code (List.cons_ne_nil _ _) (by decide))
    (hb b13_in_code (List.cons_ne_nil _ _) (by decide))
    (hb b14_in_code (List.cons_ne_nil _ _) (by decide))
    (hb b15_in_code (List.cons_ne_nil _ _) (by decide))
    (hb b17_in_code (List.cons_ne_nil _ _) (by decide))
    (hb b18_in_code (List.cons_ne_nil _ _) (by decide))
    (hb b19_in_code (List.cons_ne_nil _ _) (by decide))
    (hb (hs b20_in_code (by decide)) (by decide) (by decide))
    (by rw [Nat.add_assoc]; exact hc (hs b20_in_code (by decide)) (by decide) (by decide))
    (by rw [Nat.add_assoc]; exact hc (hs b21_in_code (by decide)) (by decide) (by decide))
    (hb b22_in_code (List.cons_ne_nil _ _) (by decide))
    (hb b23_in_code (List.cons_ne_nil _ _) (by decide))
    (hb (hs b24_in_code (by decide)) (by decide) (by decide))
    (by rw [Nat.add_assoc]; exact hc (hs b24_in_code (by decide)) (by decide) (by decide))
    (hl label_2_at) (hl label_4_at) (hl label_9_at) (hl label_10_at) (hl label_13_at)
    (hl label_16_at) (hl label_18_at) (hl label_19_at) (hl label_21_at) (hl label_22_at)

end

end ProverX64V3Clmul.Pool.FillEq
