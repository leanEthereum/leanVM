module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Scan

/-!
# `quicksort`'s first partition: from the pivot's choice

`pk_step`: the limit less one saved; with an ancestor pivot to its comparison (`an`); without, the
scan from `cur`'s word `0` to the pivot: its unrolled loop (`a0`, at least four words before the
pivot), its single-word loop (`b0`), or the pivot's turn (`pv`, the pivot `cur`'s word `0`). The
pivot's bounds check, the scratch's (`k ≥ n`) and the copy at `pp = n` are refuted.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **The scan's start** from `pk`: the scan's ghosts at `cur`'s word `0`, its end `pp`. -/
theorem pk_scan (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {ℓ pp : Nat} {A cur B : List Nat}
    {g : Nat → BitVec 64} {st : MachineState} {d : MachineData}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) pk (Pq rt σ S m0 pk (PPK L ℓ m0 sizes xs A cur B e c)) g st (rtRel σ.own))
    (hlf : LF L ℓ m0 sizes xs A cur B e c g d) (hℓ0 : 1 ≤ ℓ) (hpv : Piv cur pp g)
    {σ' : List (Nat × Sym)}
    (e28 : gOf σ' (pk.envAt k g st.data) 28 = BitVec.ofNat 64 (cur.getD pp 0))
    (e43 : gOf σ' (pk.envAt k g st.data) 43 = sp)
    (e44 : gOf σ' (pk.envAt k g st.data) 44 = BitVec.ofNat 64 sizes.length)
    (e30 : gOf σ' (pk.envAt k g st.data) 30 = (pk.envAt k g st.data).vars 22)
    (e31 : gOf σ' (pk.envAt k g st.data) 31 =
      (add64 (.var 3) (.bin .mul .W64 (.var 23) (.lit 8))).eval (pk.envAt k g st.data))
    (e32 : gOf σ' (pk.envAt k g st.data) 32 = 0#64)
    (e34 : gOf σ' (pk.envAt k g st.data) 34 = ppS.eval (pk.envAt k g st.data))
    (hfix : ∀ j, j ∈ [22, 23, 24, 25, 26, 18, 19, 20, 21, 42] →
      gOf σ' (pk.envAt k g st.data) j = g j) :
    Scan L ℓ m0 sizes xs A cur B e c sp pp 0 pp (gOf σ' (pk.envAt k g st.data)) d := by
  set E := pk.envAt k g st.data
  set g' := gOf σ' E
  obtain ⟨⟨e18, e19, e20, e21, e42⟩, ⟨e22, e23, hv, hperm, hks⟩, h33, e25, hℓ, hℓL, hanc⟩ := hlf
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hnwv := (v_region hpre).1.1
  unfold NoWrap at hnwv
  rw [hn] at hnwv
  have f : ∀ j, j ∈ [22, 23, 24, 25, 26, 18, 19, 20, 21, 42] → g' j = g j := hfix
  have hanc' : Anc m0 sizes cur g' := by
    unfold Anc; rw [f 24 (by simp)]; exact hanc
  refine ⟨⟨⟨by rw [f 18 (by simp)]; exact e18, by rw [f 19 (by simp)]; exact e19,
    by rw [f 20 (by simp)]; exact e20, by rw [f 21 (by simp)]; exact e21,
    by rw [f 42 (by simp)]; exact e42⟩,
    ⟨by rw [f 22 (by simp)]; exact e22, by rw [f 23 (by simp)]; exact e23, hv, hperm, hks⟩, h33,
    by rw [f 25 (by simp)]; exact e25, hℓ, hℓL, hanc'⟩, hℓ0,
    ⟨hpv.1, by rw [f 26 (by simp), f 22 (by simp)]; exact hpv.2⟩, e28, e43, e44,
    by rw [e30, f 22 (by simp)]; simp; rfl, ?_, by rw [e32]; simp, ?_, Nat.zero_le _, .inl rfl,
    parts_nil⟩
  · rw [e31, ev_add, ev_mulLit (E := E) (a := .var 23) (y := cur.length) e23, Nat.sub_zero, Nat.mul_comm]
    exact congrArg (· + _) (hA.fixed.regs .rdx)
  · have := hpv.1
    rw [e34]
    exact ev_ppS (E := E) hpv.2 (by omega)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
