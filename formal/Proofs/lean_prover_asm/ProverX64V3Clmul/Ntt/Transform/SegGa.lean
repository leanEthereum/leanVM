module

public import ProverX64V3Clmul.Ntt.Transform.SegKit
public import ProverX64V3Clmul.Ntt.Transform.Sites

/-!
# `transform`'s gathered pass's dispatch: the segment `c602` to `c457`

The kit's `disp_specK` on a gathered pass's site (`gaK`), between the cuts `c602` and `c457`
(`Segments.gathered`): from the head's facts (`KitIn`) and the pass's batch (`GaTag`: RBX's low byte
`1` and R15 `8` for a `Lanes` pass, else `0` and `1`, which make the inline path's test 723 the
count's zero test) to a stop entry or the dispatch's end (`KitDone`), R9 the pass's first layer plus
its layers.

Besides: `208(%rsp)` 16-aligned at a pass's head (`c461`'s bound, the job's environment the
dispatch stores there with `vmovdqa` at 564), which holds for every cut whose frame base (ghost `17`)
is `8` modulo `16`, as the entry's RSP less `624` is.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform (code)

@[expose] public section

/-- The entry's RSP `8` modulo `16` (the call's alignment) gives the frame's base `8` modulo `16`. -/
theorem fbase_mod {x : BitVec 64} (h : x.toNat % 16 = 8) :
    (x - BitVec.ofNat 64 fsz).toNat % 16 = 8 := by
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64), Nat.add_mod,
    show (2 ^ 64 - (BitVec.ofNat 64 fsz).toNat) % 16 = 0 by decide, h]

variable [Host]

/-- **`c461`'s bound**: `208(%rsp)`, region `0`'s offset `216`, 16-aligned, for a frame base `8`
modulo `16`. -/
theorem c461_bounds {k : Nat} {g : Nat → BitVec 64} {d : MachineData} (h : (g 17).toNat % 16 = 8) :
    ∀ q ∈ c461.bounds, (q.1.eval (c461.envAt k g d)).toNat < q.2 := by
  intro q hq
  rw [show c461.bounds = [alignFactAt 0 216 16] from rfl, List.mem_singleton] at hq
  subst hq
  have hb : (c461.envAt k g d).base 0 = g 17 :=
    Env.base_eq (show (c461.toCut.regions g)[0]? = some (g 17, 632) by rw [Cut.regions_get]; rfl)
  show (BinOp.apply .and .W64 ((c461.envAt k g d).base 0 + BitVec.ofInt 64 216)
    (BitVec.ofNat 64 15)).toNat < 1
  have h15 : ∀ x : BitVec 64, (BinOp.apply .and .W64 x (BitVec.ofNat 64 15)).toNat = x.toNat % 16 := by
    intro x
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4
  rw [h15, hb, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64), Nat.add_mod, h]
  decide


/-- **The pass's batch** at `c602`: RBX's low byte (ghost `85`) `1` and R15 (ghost `86`) `8` for a
`Lanes` pass, else `0` and `1`. -/
def GaTag (g : Nat → BitVec 64) : Prop :=
  ((g 85).toNat % 256 = 1 ∧ g 86 = 8#64) ∨ ((g 85).toNat % 256 = 0 ∧ g 86 = 1#64)

/-- The batch's bit, RBX's low byte merged into R13 `0`. -/
theorem gaB_eval {env : Env} (h13 : env.regs .r13 = 0#64) {b : Nat} (hb : (env.regs .rbx).toNat % 256 = b) :
    (gaB.eval env).toNat = b := by
  show ((env.regs .r13).replaceLow (low .W8 (UnOp.apply .trunc .W8 (env.regs .rbx)))).toNat = b
  rw [h13, toNat_replaceLow_of_lt .W8 _ (by decide)]
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, Nat.reducePow]
  omega

/-- **The task count** the head computes: R14 shifted right by `3` with the batch's bit. -/
theorem gaN_eval {env : Env} (h13 : env.regs .r13 = 0#64) {b : Nat} (hb : (env.regs .rbx).toNat % 256 = b)
    (hb1 : b ≤ 1) : (gaK.nS.eval env).toNat = (env.regs .r14).toNat / 2 ^ (3 * b) := by
  have hB := gaB_eval h13 hb
  have hB' : gaB.eval env = BitVec.ofNat 64 b := by
    apply BitVec.eq_of_toNat_eq
    rw [hB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  show (BinOp.apply .shr .W64 (env.regs .r14) (UnOp.apply .trunc .W32
    (BinOp.apply .add .W64 (gaB.eval env) (BinOp.apply .mul .W64 (gaB.eval env) (BitVec.ofNat 64 2))))).toNat = _
  rw [hB']
  have hc : shiftCount .W64 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 b + BitVec.ofNat 64 b * 2#64)) =
      3 * b := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb1 with rfl | rfl <;> rfl
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [hc]
  show (env.regs .r14 >>> (3 * b)).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- **The inline path's test** (723, R15 above R14) is the count's zero test, for the batch's
`GaTag`. -/
theorem gaCI_eval {env : Env} {x y b n : Nat} (hx : (env.regs .r14).toNat = x)
    (hy : (env.regs .r15).toNat = y) (htag : (b = 1 ∧ y = 8) ∨ (b = 0 ∧ y = 1))
    (hn : n = x / 2 ^ (3 * b)) : gaK.cI.eval env = decide (n = 0) := by
  have hu : CmpOp.apply .ult .W64 (env.regs .r15) (env.regs .r14) = decide (y < x) := by
    simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult, hx, hy]
  have he : CmpOp.apply .eq .W64 (env.regs .r15) (env.regs .r14) = decide (y = x) := by
    simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, hx, hy]
  show (!(CmpOp.apply .ult .W64 (env.regs .r15) (env.regs .r14)) &&
    !(CmpOp.apply .eq .W64 (env.regs .r15) (env.regs .r14))) = _
  rw [hu, he]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  rcases htag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> subst hn <;>
    simp only [Nat.reduceMul, Nat.reducePow, Nat.div_one] <;> omega

/-- **A gathered pass's dispatch** as a segment of `transform`, for the kit's walks on its site
(`D`, `I`), facts at `c602` that give the kit's (`KitIn`, its output, what the dispatch did and the calls'
preconditions by the cut's ghosts: the pass's layer) and the batch's (`GaTag`), facts at `c457`
that follow from the kit's end (`KitDone`), the heap part kept. -/
theorem ga_seg {k : Nat} {rt : Runtime} {X : DispPool}
    {Hd : (Nat → BitVec 64) → DispCtx → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (D : DispCode code gaK) (I : InlCode code gaK D.rs)
    (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop} {Bf : (Nat → BitVec 64) → BitVec 64 → Prop}
    {heap : Nat → (Nat → BitVec 64) → BitVec 64 → Prop}
    {fact : Nat → (Nat → BitVec 64) → MachineData → Prop} {Q : MachineState → Prop}
    {Val : (Nat → BitVec 64) → RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreD PreI : (Nat → BitVec 64) → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hin : ∀ g st, At2 k m0 fsz Out (heap 602) c602 (fact 602) g st →
      KitIn gaK k Out (Bf g) (Val g) (PreD g) (PreI g) g (g 8) rt X (Hd g) st.data)
    (htag : ∀ g d, fact 602 g d → GaTag g)
    (hout : ∀ g st d, At2 k m0 fsz Out (heap 602) c602 (fact 602) g st →
      KitDone gaK k Out (Bf g) (Val g) (PreD g) g (g 8) rt X (fun kc σ l d1 ↦ Hd g kc σ l d1 ∧ d1 = st.data) d →
      fact 457 g d)
    (hheap : ∀ g a, heap 602 g a → heap 457 g a) (hQ : ∀ st, AtStop st → Q st) :
    SegSpecSame k m0 Out heap fact Q c602 c457 := by
  intro g st hA
  obtain ⟨c, σc, lines, n, Sd, Si, Sw, hK, hT, hHd⟩ := hin g st hA
  have hrsp : st.data.regs.get64 .rsp = g 17 + 8#64 := (hA.m.regs .rsp _ rfl).trans rfl
  have hr12 : st.data.regs.get64 .r12 = g 83 := hA.m.regs .r12 _ rfl
  have hr13 : st.data.regs.get64 .r13 = 0#64 := hA.m.regs .r13 _ rfl
  have hr14 : st.data.regs.get64 .r14 = g 84 := hA.m.regs .r14 _ rfl
  have hrbx : st.data.regs.get64 .rbx = g 85 := hA.m.regs .rbx _ rfl
  have hr15 : st.data.regs.get64 .r15 = g 86 := hA.m.regs .r15 _ rfl
  -- a frame word of `c602` at region `0`'s `o`, the kit's `o + 8`
  have hword : ∀ {o j : Nat}, (⟨0, o, 8, .var j⟩ : Write) ∈ c602.words →
      WordAt st.data.dmem (c.base + BitVec.ofNat 64 (o + 8)) 8 (g j).toNat := fun hw ↦
    ProverX64V3Clmul.Trace.wordAt_of_bytesAt fun i hi ↦ by
      simp only [List.length_map, List.length_range] at hi
      rw [hK.base, kbase_off, List.getElem_map, List.getElem_range, add_add_ofNat]
      exact hA.m.known _ hw i hi
  -- `IN_TASK`'s address at `(%rsp)` (ghost `81`), the kit's `16`
  have h81 := hword (o := 8) (j := 81) (by decide)
  have hb0 : (gaK.headEnv c st.data).base 0 = c.base := rfl
  have hit : c.X.it = g 81 := by
    rw [← hK.it]
    show (gaK.headEnv c st.data).load 0 16 8 = _
    rw [ProverX64V3Clmul.Trace.eval_load (by rw [hb0]; exact h81), ProverX64V3Clmul.Trace.ofNat_toNat']
  -- the pass's first layer at `96(%rsp)` (ghost `80`), the kit's `112`
  have h80 := hword (o := 104) (j := 80) (by decide)
  have hcnt : n = (g 84).toNat / 2 ^ (3 * ((g 85).toNat % 256)) := by
    have hc := congrArg BitVec.toNat hK.cnt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hK.nLt] at hc
    rw [← hc]
    have hb : (g 85).toNat % 256 ≤ 1 := by rcases htag g st.data hA.p with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    have e85 : ((gaK.headEnv c st.data).regs .rbx).toNat % 256 = (g 85).toNat % 256 := by
      rw [show (gaK.headEnv c st.data).regs .rbx = g 85 from hrbx]
    rw [gaN_eval (env := gaK.headEnv c st.data) hr13 e85 hb,
      show (gaK.headEnv c st.data).regs .r14 = g 84 from hr14]
  have hh : AtHeadK gaK k c σc lines n st :=
    ⟨hA.pc, by rw [show rspOf st.data = _ from hrsp, hK.base, kbase_16], hK.it, hK.cnt, hK.nLt,
      hK.inv, hK.df, fun r hr ↦ absurd hr List.not_mem_nil,
      .inr (.inr (.inl (by rw [hit]; exact h81))), .inr fun env henv ↦ ?_, fun _ h ↦ by cases h⟩
  · refine (disp_specK D I k c n Sd Si Sw (Bf g) (Val g) (PreD g) (PreI g) hp hK.sd hT.si hK.sw hK.wake lines σc
      st hK.bf hK.drain hK.preD hT.tramp hT.preI hT.empty hh).mono ?_
    rintro ⟨d', pc'⟩ (hs | ⟨σ', lines', hd⟩)
    · exact .inl (hQ _ hs)
    · have hpc : pc' = Host.addrOf (k + gaK.done) := hd.pc
      subst hpc
      refine .inr (kit_hop hA hK hd rfl (fun _ h ↦ by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto) (by decide) (fun p hp ↦ ?_)
        (hheap g) (hout g st d' hA ⟨c, σc, lines, n, Sd, Sw, st.data, σ', lines', hK, ⟨hHd, rfl⟩, hd⟩))
      rw [List.mem_singleton.mp hp]
      refine (hd.regs (.r9, .addW .r12 112) (List.mem_singleton_self _)).trans ?_
      show reg st.data .r12 + BitVec.ofNat 64 (wordOf st.data.dmem (c.base + BitVec.ofNat 64 (104 + 8)) 8) =
        BinOp.apply .add .W64 (g 80) (g 83)
      rw [show reg st.data .r12 = g 83 from hr12, h80.2, ProverX64V3Clmul.Trace.ofNat_toNat']
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      exact BitVec.add_comm _ _
  · have h14 : env.regs .r14 = g 84 := (henv (.r14, .reg .r14) (List.mem_cons_self ..)).trans hr14
    have h15 : env.regs .r15 = g 86 := (henv (.r15, .reg .r15) (List.mem_cons_of_mem _ (List.mem_cons_self ..))).trans hr15
    refine gaCI_eval (congrArg BitVec.toNat h14) (congrArg BitVec.toNat h15) ?_ hcnt
    rcases htag g st.data hA.p with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact .inl ⟨h, by rw [h']; rfl⟩
    · exact .inr ⟨h, by rw [h']; rfl⟩

end

end ProverX64V3Clmul.Ntt.Transform
