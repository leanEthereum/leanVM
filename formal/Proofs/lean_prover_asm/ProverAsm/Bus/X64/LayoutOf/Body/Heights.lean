module

public import ProverAsm.Bus.X64.LayoutOf.Body.Entry
public import ProverAsm.Bus.X64.LayoutOf.Body.VecMath
public import ProverAsm.Bus.X64.LayoutOf.Body.VecStep
public import Bridge.ProverX64V3Clmul.Code.Witness.LayoutLayoutOf
import ProverAsm.Heavy

/-!
# `layout_of`'s body: the vector part of `table_log_heights`

`vec_run`: directives 26 to 47. From a state whose `ymm0` holds four words and whose `ymm1` is the table of the leading
zeros of a half byte, the run ends with `ymm1` and `ymm0` the two parts of the words' leading zeros (`lzHi`, `lzLo`).
Nothing else changes but vector registers.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Body

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Witness.LayoutLayoutOf

@[expose] public section

variable [Host]

omit [Host] in
/-- The lanes of the mask `nibF` in memory. -/
theorem nibF_of [Kraken.Labels] {env : Env} {x : BitVec 256}
    (h : VecOk env [.lit 0x0f0f0f0f0f0f0f0f, .lit 0x0f0f0f0f0f0f0f0f, .lit 0x0f0f0f0f0f0f0f0f,
        .lit 0x0f0f0f0f0f0f0f0f] x) :
    x = nibF := by
  refine ext_lane64 fun j hj ↦ (h j (by omega)).trans ?_
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

omit [Host] in
/-- The lanes of the table `nibT` in memory. -/
theorem nibT_of [Kraken.Labels] {env : Env} {x : BitVec 256}
    (h : VecOk env [.lit 0x0101010102020304, .lit 0, .lit 0x0101010102020304, .lit 0] x) : x = nibT := by
  refine ext_lane64 fun j hj ↦ (h j (by omega)).trans ?_
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

/-- The last operand of a `vpand`. -/
def andSrc : Option Directive → AvxRegOrMem .W256
  | some (.instr (.avx _ .W256 (.vpand _ _ src))) => src
  | _ => .avx (.ymm .mm0)

/-- The operand in memory of directive 28. -/
def op28 : AvxRegOrMem .W256 := andSrc (ProverX64V3Clmul.Witness.LayoutLayoutOf.code[28]?)

/-- **The vector part.** -/
theorem vec_run {k : Nat} (hp : Placed code k) {s : MachineData} {env : Env} {S : SState} (hwf : env.WFRo)
    (hm : Match env S s)
    (hS : ({ S with vregs := [] } : SState).readV (w := .W256) op28 =
      some [.lit 0x0f0f0f0f0f0f0f0f, .lit 0x0f0f0f0f0f0f0f0f, .lit 0x0f0f0f0f0f0f0f0f, .lit 0x0f0f0f0f0f0f0f0f])
    {x : BitVec 256} (h0 : s.zmms.get (w := .W256) (.ymm .mm0) = x)
    (h1 : s.zmms.get (w := .W256) (.ymm .mm1) = nibT) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ z : RegZmms, st = ⟨{ s with zmms := z }, Host.addrOf (k + 48)⟩ ∧
      z.get (w := .W256) (.ymm .mm0) = lzLo x ∧ z.get (w := .W256) (.ymm .mm1) = lzHi x) ⟨s, Host.addrOf (k + 26)⟩ := by
  obtain ⟨z0, hz⟩ : ∃ z, s.zmms = z := ⟨_, rfl⟩
  rw [hz] at h0 h1
  have hs : s = { s with zmms := z0 } := by rw [← hz]
  rw [hs]
  refine Eventually.bind (vstep (placed_at hp (i := 26) rfl) fun _ _ ↦ rfl) fun st h ↦ ?_
  obtain ⟨z1, rfl, e, keep⟩ := h
  replace e : z1.get (w := .W256) (.ymm .mm2) =
      BitVec.shuffleBytes (w := .W256) (z0.get (w := .W256) (.ymm .mm1)) (z0.get (w := .W256) (.ymm .mm0)) := e
  rw [h1, h0] at e
  replace h0 := (keep .mm0 (by decide)).trans h0
  replace h1 := (keep .mm1 (by decide)).trans h1
  have h2 := e
  clear keep
  refine Eventually.bind (vstep (placed_at hp (i := 27) rfl)
    (v := BitVec.mapLanes (simdW := .W256) .W16 (· >>> 4) (z1.get (w := .W256) (.ymm .mm0)) (by decide)) fun _ _ ↦ by
      dsimp only [AvxOperation.interp, AvxShiftCount.interp, ConstExpr.interp!]
      rfl) fun st h ↦ ?_
  obtain ⟨z2, rfl, e, keep⟩ := h
  replace e : z2.get (w := .W256) (.ymm .mm3) =
      BitVec.mapLanes (simdW := .W256) .W16 (· >>> 4) (z1.get (w := .W256) (.ymm .mm0)) (by decide) := e
  rw [h0] at e
  replace h0 := (keep .mm0 (by decide)).trans h0
  replace h1 := (keep .mm1 (by decide)).trans h1
  replace h2 := (keep .mm2 (by decide)).trans h2
  have h3 := e
  clear keep
  refine Eventually.bind (vstep_mem (placed_at hp (i := 28) rfl) hwf hm hS (fun _ h ↦ nibF_of h)
    (f := fun b ↦ z2.get (w := .W256) (.ymm .mm3) &&& b) fun _ _ ↦ rfl) fun st h ↦ ?_
  obtain ⟨z3, rfl, e, keep⟩ := h
  replace e : z3.get (w := .W256) (.ymm .mm3) =
      z2.get (w := .W256) (.ymm .mm3) &&& nibF := e
  rw [h3] at e
  replace h0 := (keep .mm0 (by decide)).trans h0
  replace h1 := (keep .mm1 (by decide)).trans h1
  replace h2 := (keep .mm2 (by decide)).trans h2
  replace h3 := e
  clear keep
  refine Eventually.bind (vstepx (placed_at hp (i := 29) rfl) fun _ _ ↦ rfl) fun st h ↦ ?_
  obtain ⟨z4, rfl, e, keep⟩ := h
  replace e : z4.get (w := .W256) (.ymm .mm4) = 0 := e.trans (by rw [BitVec.xor_self]; rfl)
  replace h0 := (keep .mm0 (by decide)).trans h0
  replace h1 := (keep .mm1 (by decide)).trans h1
  replace h2 := (keep .mm2 (by decide)).trans h2
  replace h3 := (keep .mm3 (by decide)).trans h3
  have h4 := e
  clear keep
  refine Eventually.bind (vstep (placed_at hp (i := 30) rfl) fun _ _ ↦ rfl) fun st h ↦ ?_
  obtain ⟨z5, rfl, e, keep⟩ := h
  replace e : z5.get (w := .W256) (.ymm .mm5) =
      BitVec.packedBinOp (simdW := .W256) .W8 (fun x y ↦ if x == y then .allOnes _ else 0)
          (z4.get (w := .W256) (.ymm .mm3)) (z4.get (w := .W256) (.ymm .mm4)) (by decide) := e
  rw [h3, h4] at e
  replace h0 := (keep .mm0 (by decide)).trans h0
  replace h1 := (keep .mm1 (by decide)).trans h1
  replace h2 := (keep .mm2 (by decide)).trans h2
  replace h3 := (keep .mm3 (by decide)).trans h3
  replace h4 := (keep .mm4 (by decide)).trans h4
  have h5 := e
  clear keep
  refine Eventually.bind (vstep (placed_at hp (i := 31) rfl) fun _ _ ↦ rfl) fun st h ↦ ?_
  obtain ⟨z6, rfl, e, keep⟩ := h
  replace e : z6.get (w := .W256) (.ymm .mm2) =
      (z5.get (w := .W256) (.ymm .mm2)) &&& (z5.get (w := .W256) (.ymm .mm5)) := e
  rw [h2, h5] at e
  replace h0 := (keep .mm0 (by decide)).trans h0
  replace h1 := (keep .mm1 (by decide)).trans h1
  replace h3 := (keep .mm3 (by decide)).trans h3
  replace h4 := (keep .mm4 (by decide)).trans h4
  replace h2 := e
  clear keep
  clear h5
  refine Eventually.bind (vstep (placed_at hp (i := 32) rfl) fun _ _ ↦ rfl) fun st h ↦ ?_
  obtain ⟨z7, rfl, e, keep⟩ := h
  replace e : z7.get (w := .W256) (.ymm .mm1) =
      BitVec.shuffleBytes (w := .W256) (z6.get (w := .W256) (.ymm .mm1)) (z6.get (w := .W256) (.ymm .mm3)) := e
  rw [h1, h3] at e
  replace h0 := (keep .mm0 (by decide)).trans h0
  replace h2 := (keep .mm2 (by decide)).trans h2
  replace h4 := (keep .mm4 (by decide)).trans h4
  replace h1 := e
  clear keep
  clear h3
  refine Eventually.bind (vstep (placed_at hp (i := 33) rfl) fun _ _ ↦ rfl) fun st h ↦ ?_
  obtain ⟨z8, rfl, e, keep⟩ := h
  replace e : z8.get (w := .W256) (.ymm .mm1) =
      BitVec.packedBinOp (simdW := .W256) .W8 (· + ·) (z7.get (w := .W256) (.ymm .mm2))
          (z7.get (w := .W256) (.ymm .mm1)) (by decide) := e
  rw [h2, h1] at e
  replace h0 := (keep .mm0 (by decide)).trans h0
  replace h4 := (keep .mm4 (by decide)).trans h4
  replace h1 := e
  clear keep
  clear h2
  refine Eventually.bind (vstep (placed_at hp (i := 34) rfl) fun _ _ ↦ rfl) fun st h ↦ ?_
  obtain ⟨z9, rfl, e, keep⟩ := h
  replace e : z9.get (w := .W256) (.ymm .mm2) =
      BitVec.packedBinOp (simdW := .W256) .W8 (fun x y ↦ if x == y then .allOnes _ else 0)
          (z8.get (w := .W256) (.ymm .mm0)) (z8.get (w := .W256) (.ymm .mm4)) (by decide) := e
  rw [h0, h4] at e
  replace h0 := (keep .mm0 (by decide)).trans h0
  replace h1 := (keep .mm1 (by decide)).trans h1
  replace h4 := (keep .mm4 (by decide)).trans h4
  have h2 := e
  clear keep
  refine Eventually.bind (vstep (placed_at hp (i := 35) rfl)
    (v := BitVec.mapLanes (simdW := .W256) .W16 (· >>> 8) (z9.get (w := .W256) (.ymm .mm2)) (by decide)) fun _ _ ↦ by
      dsimp only [AvxOperation.interp, AvxShiftCount.interp, ConstExpr.interp!]
      rfl) fun st h ↦ ?_
  obtain ⟨z10, rfl, e, keep⟩ := h
  replace e : z10.get (w := .W256) (.ymm .mm2) =
      BitVec.mapLanes (simdW := .W256) .W16 (· >>> 8) (z9.get (w := .W256) (.ymm .mm2)) (by decide) := e
  rw [h2] at e
  replace h0 := (keep .mm0 (by decide)).trans h0
  replace h1 := (keep .mm1 (by decide)).trans h1
  replace h4 := (keep .mm4 (by decide)).trans h4
  replace h2 := e
  clear keep
  refine Eventually.bind (vstep (placed_at hp (i := 36) rfl) fun _ _ ↦ rfl) fun st h ↦ ?_
  obtain ⟨z11, rfl, e, keep⟩ := h
  replace e : z11.get (w := .W256) (.ymm .mm2) =
      (z10.get (w := .W256) (.ymm .mm1)) &&& (z10.get (w := .W256) (.ymm .mm2)) := e
  rw [h1, h2] at e
  replace h0 := (keep .mm0 (by decide)).trans h0
  replace h1 := (keep .mm1 (by decide)).trans h1
  replace h4 := (keep .mm4 (by decide)).trans h4
  replace h2 := e
  clear keep
  refine Eventually.bind (vstep (placed_at hp (i := 37) rfl)
    (v := BitVec.mapLanes (simdW := .W256) .W16 (· >>> 8) (z11.get (w := .W256) (.ymm .mm1)) (by decide)) fun _ _ ↦ by
      dsimp only [AvxOperation.interp, AvxShiftCount.interp, ConstExpr.interp!]
      rfl) fun st h ↦ ?_
  obtain ⟨z12, rfl, e, keep⟩ := h
  replace e : z12.get (w := .W256) (.ymm .mm1) =
      BitVec.mapLanes (simdW := .W256) .W16 (· >>> 8) (z11.get (w := .W256) (.ymm .mm1)) (by decide) := e
  rw [h1] at e
  replace h0 := (keep .mm0 (by decide)).trans h0
  replace h2 := (keep .mm2 (by decide)).trans h2
  replace h4 := (keep .mm4 (by decide)).trans h4
  replace h1 := e
  clear keep
  refine Eventually.bind (vstep (placed_at hp (i := 38) rfl) fun _ _ ↦ rfl) fun st h ↦ ?_
  obtain ⟨z13, rfl, e, keep⟩ := h
  replace e : z13.get (w := .W256) (.ymm .mm1) =
      BitVec.packedBinOp (simdW := .W256) .W16 (· + ·) (z12.get (w := .W256) (.ymm .mm1))
          (z12.get (w := .W256) (.ymm .mm2)) (by decide) := e
  rw [h1, h2] at e
  replace h0 := (keep .mm0 (by decide)).trans h0
  replace h4 := (keep .mm4 (by decide)).trans h4
  replace h1 := e
  clear keep
  clear h2
  refine Eventually.bind (vstep (placed_at hp (i := 39) rfl) fun _ _ ↦ rfl) fun st h ↦ ?_
  obtain ⟨z14, rfl, e, keep⟩ := h
  replace e : z14.get (w := .W256) (.ymm .mm2) =
      BitVec.packedBinOp (simdW := .W256) .W16 (fun x y ↦ if x == y then .allOnes _ else 0)
          (z13.get (w := .W256) (.ymm .mm0)) (z13.get (w := .W256) (.ymm .mm4)) (by decide) := e
  rw [h0, h4] at e
  replace h0 := (keep .mm0 (by decide)).trans h0
  replace h1 := (keep .mm1 (by decide)).trans h1
  replace h4 := (keep .mm4 (by decide)).trans h4
  have h2 := e
  clear keep
  refine Eventually.bind (vstep (placed_at hp (i := 40) rfl)
    (v := BitVec.mapLanes (simdW := .W256) .W32 (· >>> 16) (z14.get (w := .W256) (.ymm .mm2)) (by decide)) fun _ _ ↦ by
      dsimp only [AvxOperation.interp, AvxShiftCount.interp, ConstExpr.interp!]
      rfl) fun st h ↦ ?_
  obtain ⟨z15, rfl, e, keep⟩ := h
  replace e : z15.get (w := .W256) (.ymm .mm2) =
      BitVec.mapLanes (simdW := .W256) .W32 (· >>> 16) (z14.get (w := .W256) (.ymm .mm2)) (by decide) := e
  rw [h2] at e
  replace h0 := (keep .mm0 (by decide)).trans h0
  replace h1 := (keep .mm1 (by decide)).trans h1
  replace h4 := (keep .mm4 (by decide)).trans h4
  replace h2 := e
  clear keep
  refine Eventually.bind (vstep (placed_at hp (i := 41) rfl) fun _ _ ↦ rfl) fun st h ↦ ?_
  obtain ⟨z16, rfl, e, keep⟩ := h
  replace e : z16.get (w := .W256) (.ymm .mm2) =
      (z15.get (w := .W256) (.ymm .mm1)) &&& (z15.get (w := .W256) (.ymm .mm2)) := e
  rw [h1, h2] at e
  replace h0 := (keep .mm0 (by decide)).trans h0
  replace h1 := (keep .mm1 (by decide)).trans h1
  replace h4 := (keep .mm4 (by decide)).trans h4
  replace h2 := e
  clear keep
  refine Eventually.bind (vstep (placed_at hp (i := 42) rfl)
    (v := BitVec.mapLanes (simdW := .W256) .W32 (· >>> 16) (z16.get (w := .W256) (.ymm .mm1)) (by decide)) fun _ _ ↦ by
      dsimp only [AvxOperation.interp, AvxShiftCount.interp, ConstExpr.interp!]
      rfl) fun st h ↦ ?_
  obtain ⟨z17, rfl, e, keep⟩ := h
  replace e : z17.get (w := .W256) (.ymm .mm1) =
      BitVec.mapLanes (simdW := .W256) .W32 (· >>> 16) (z16.get (w := .W256) (.ymm .mm1)) (by decide) := e
  rw [h1] at e
  replace h0 := (keep .mm0 (by decide)).trans h0
  replace h2 := (keep .mm2 (by decide)).trans h2
  replace h4 := (keep .mm4 (by decide)).trans h4
  replace h1 := e
  clear keep
  refine Eventually.bind (vstep (placed_at hp (i := 43) rfl) fun _ _ ↦ rfl) fun st h ↦ ?_
  obtain ⟨z18, rfl, e, keep⟩ := h
  replace e : z18.get (w := .W256) (.ymm .mm1) =
      BitVec.packedBinOp (simdW := .W256) .W32 (· + ·) (z17.get (w := .W256) (.ymm .mm1))
          (z17.get (w := .W256) (.ymm .mm2)) (by decide) := e
  rw [h1, h2] at e
  replace h0 := (keep .mm0 (by decide)).trans h0
  replace h4 := (keep .mm4 (by decide)).trans h4
  replace h1 := e
  clear keep
  clear h2
  refine Eventually.bind (vstep (placed_at hp (i := 44) rfl) fun _ _ ↦ rfl) fun st h ↦ ?_
  obtain ⟨z19, rfl, e, keep⟩ := h
  replace e : z19.get (w := .W256) (.ymm .mm0) =
      BitVec.packedBinOp (simdW := .W256) .W32 (fun x y ↦ if x == y then .allOnes _ else 0)
          (z18.get (w := .W256) (.ymm .mm0)) (z18.get (w := .W256) (.ymm .mm4)) (by decide) := e
  rw [h0, h4] at e
  replace h1 := (keep .mm1 (by decide)).trans h1
  replace h0 := e
  clear keep
  clear h4
  refine Eventually.bind (vstep (placed_at hp (i := 45) rfl)
    (v := BitVec.mapLanes (simdW := .W256) .W64 (· >>> 32) (z19.get (w := .W256) (.ymm .mm0)) (by decide)) fun _ _ ↦ by
      dsimp only [AvxOperation.interp, AvxShiftCount.interp, ConstExpr.interp!]
      rfl) fun st h ↦ ?_
  obtain ⟨z20, rfl, e, keep⟩ := h
  replace e : z20.get (w := .W256) (.ymm .mm0) =
      BitVec.mapLanes (simdW := .W256) .W64 (· >>> 32) (z19.get (w := .W256) (.ymm .mm0)) (by decide) := e
  rw [h0] at e
  replace h1 := (keep .mm1 (by decide)).trans h1
  replace h0 := e
  clear keep
  refine Eventually.bind (vstep (placed_at hp (i := 46) rfl) fun _ _ ↦ rfl) fun st h ↦ ?_
  obtain ⟨z21, rfl, e, keep⟩ := h
  replace e : z21.get (w := .W256) (.ymm .mm0) =
      (z20.get (w := .W256) (.ymm .mm1)) &&& (z20.get (w := .W256) (.ymm .mm0)) := e
  rw [h1, h0] at e
  replace h1 := (keep .mm1 (by decide)).trans h1
  replace h0 := e
  clear keep
  refine Eventually.bind (vstep (placed_at hp (i := 47) rfl)
    (v := BitVec.mapLanes (simdW := .W256) .W64 (· >>> 32) (z21.get (w := .W256) (.ymm .mm1)) (by decide)) fun _ _ ↦ by
      dsimp only [AvxOperation.interp, AvxShiftCount.interp, ConstExpr.interp!]
      rfl) fun st h ↦ ?_
  obtain ⟨z22, rfl, e, keep⟩ := h
  replace e : z22.get (w := .W256) (.ymm .mm1) =
      BitVec.mapLanes (simdW := .W256) .W64 (· >>> 32) (z21.get (w := .W256) (.ymm .mm1)) (by decide) := e
  rw [h1] at e
  replace h0 := (keep .mm0 (by decide)).trans h0
  replace h1 := e
  clear keep
  exact .done _ ⟨z22, rfl, h0, h1⟩

end

#guard_axioms vec_run

end ProverAsm.Bus.X64.LayoutOf.Body
