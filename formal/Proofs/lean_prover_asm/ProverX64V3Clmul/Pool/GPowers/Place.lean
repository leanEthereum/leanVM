module

public import ProverX64V3Clmul.Pool.GPowers.Head
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import Elf.X64.Frame

/-!
# Where the trampoline's scalar code is (x86-64)

`ScalarAt k`: the trampoline's blocks without vector instructions (all but `b1`'s two vector moves
and the seed's loop), and the labels they branch to, from `k`, in any `Host`. The trampoline placed
at `k` in a host `h` (`Placed`) gives it in `stripZmmsDfHost h` (`scalarAt_strip`), the host
whose runs keep the vector registers and the direction flag (`Eventually.lift_stripZmmsDf`).
-/

namespace ProverX64V3Clmul.Pool.GPowers

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure0

@[expose] public section

/-- The trampoline's scalar blocks and the labels they branch to, from `k`. -/
structure ScalarAt [Host] (k : Nat) : Prop where
  head : HeadAt k
  fill : FillCode k
  b0 : b0.IsInfixAt Host.prog (k + b0Offset)
  b1a : (slice b1 0 4).IsInfixAt Host.prog (k + b1Offset)
  b1j : (slice b1 6 1).IsInfixAt Host.prog (k + b1Offset + 6)
  b3 : b3.IsInfixAt Host.prog (k + b3Offset)
  b16 : b16.IsInfixAt Host.prog (k + b16Offset)
  b28 : b28.IsInfixAt Host.prog (k + b28Offset)
  l2 : Kraken.label! label_2 = Host.addrOf (k + b4Offset)
  l25 : Kraken.label! label_25 = Host.addrOf (k + b28Offset)

end

public section

variable [h : Host] {k : Nat}

/-- **The scalar code in the stripped host.** -/
theorem scalarAt_strip (hp : Placed Closure0Closure0.code k) : @ScalarAt (stripZmmsDfHost h) k := by
  have hb : ∀ {b : List Directive} {j : Nat}, b.IsInfixAt Closure0Closure0.code j → b ≠ [] →
      b.all noZmmsDf = true → b.IsInfixAt (stripZmmsDfHost h).prog (k + j) :=
    fun hj hne hno ↦ isInfixAt_stripZmmsDfHost h (hj.trans hp.1 hne) hno
  have hl : ∀ {l : Label} {j : Nat}, Closure0Closure0.code[j]? = some (.label l) →
      @Kraken.label! (@instLabelsOfHost (stripZmmsDfHost h)) l =
        @Host.addrOf (stripZmmsDfHost h) (k + j) := fun hj ↦ by
    rw [stripZmmsDfHost_labels, addrOf_stripZmmsDfHost]
    exact hp.label hj
  have hs : ∀ {i n j : Nat}, b1.IsInfixAt Closure0Closure0.code j → i ≤ b1.length →
      (slice b1 i n).IsInfixAt Closure0Closure0.code (j + i) := fun hj hi ↦ hj.slice' _ _ hi
  exact @ScalarAt.mk (stripZmmsDfHost h) k
    (@HeadAt.mk (stripZmmsDfHost h) k (hb b4_in_code (List.cons_ne_nil _ _) (by decide))
      (hb b5_in_code (List.cons_ne_nil _ _) (by decide))
      (hb b6_in_code (List.cons_ne_nil _ _) (by decide))
      (hb b7_in_code (List.cons_ne_nil _ _) (by decide))
      (hb b14_in_code (List.cons_ne_nil _ _) (by decide))
      (hl label_4_at) (hl label_9_at) (hl label_11_at))
    (@FillCode.mk (stripZmmsDfHost h) k (hb b17_in_code (List.cons_ne_nil _ _) (by decide))
      (hb b18_in_code (List.cons_ne_nil _ _) (by decide))
      (hb b19_in_code (List.cons_ne_nil _ _) (by decide))
      (hb b20_in_code (List.cons_ne_nil _ _) (by decide))
      (hb b21_in_code (List.cons_ne_nil _ _) (by decide))
      (hb b22_in_code (List.cons_ne_nil _ _) (by decide))
      (hb b24_in_code (List.cons_ne_nil _ _) (by decide))
      (hb b25_in_code (List.cons_ne_nil _ _) (by decide))
      (hb b26_in_code (List.cons_ne_nil _ _) (by decide))
      (hb b27_in_code (List.cons_ne_nil _ _) (by decide))
      (hl label_18_at) (hl label_20_at) (hl label_22_at) (hl label_23_at) (hl label_24_at))
    (hb b0_in_code (List.cons_ne_nil _ _) (by decide))
    (hb (hs b1_in_code (by decide)) (by decide) (by decide))
    (by rw [Nat.add_assoc]; exact hb (hs b1_in_code (by decide)) (by decide) (by decide))
    (hb b3_in_code (List.cons_ne_nil _ _) (by decide))
    (hb b16_in_code (List.cons_ne_nil _ _) (by decide))
    (hb b28_in_code (List.cons_ne_nil _ _) (by decide))
    (hl label_2_at) (hl label_25_at)

end

end ProverX64V3Clmul.Pool.GPowers
