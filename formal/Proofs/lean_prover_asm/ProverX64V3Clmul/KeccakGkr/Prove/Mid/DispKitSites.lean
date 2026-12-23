module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitSpec
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitSpec
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve
public import ProverAsm.Witness.Commit
public import ProverAsm.Witness.TranscriptTier

/-!
# `Witness::prove`'s dispatches: the kit's walks for `map_collect`'s site

The kit's hypotheses on a site's code (`DispCode`, `InlCode`) hold of `WitnessProve.code`: the walks
of `map_collect`'s `BitFold` dispatch (the segment `702 → 883`) with every check the kit asks,
so `disp_spec`, `pub_spec` and `disp_spec_pool` apply to it. The site's own proofs (the head's cut,
the calls' contracts) are the site's segment's.

The kit's own premises are satisfiable: `kitD1` and `kitI1` are `DispCode` and `InlCode` of the
pinned code, and `proveVt_sat` is a memory with the job's vtable (`ProveVt`); the run's blocks may
be none (`∀ b ∈ [], 0 < b.2`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessProve
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs WakeCodeG)

set_option Elab.async false

public section

/-- The walks' cuts: the site's, the stops and the slow paths. -/
abbrev sCuts (l : List Nat) : List Nat := l ++ stopSites ++ (jt.map Prod.snd).filter (2170 ≤ ·)

/-! ## `map_collect`'s site (`746 → 883`) -/

/-- The site's numbers. -/
@[expose] def kitK1 : DispSite where
  head := 746
  inl := 874
  back := 802
  tback := 881
  clear := 881
  done := 883
  itS := .bin .add .W64 (.reg .rax) (.label ProverX64V3Clmul.Mle.FillTab.inTaskDtpoff)
  nS := .reg .r14
  data := 344
  vt := ".Lanon.1c3fde9392cb6b7d548c96c127253740.16"
  tramp := "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_11map_collectNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul8bit_fold7BitFoldNCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open9step_sumsKj2_Es_0E0E0B1Y_"
  slots := [(48, 8, .it), (64, 8, .lock), (72, 4, .zero)]
  hslots := [(48, 8, .it)]
  callRegs := [(.r14, .kept .r14)]
  outRegs := [(.r13, .it), (.r14, .kept .r14), (.r15, .lea 104), (.rbp, .word 16)]
  headRegs := [(.r15, .lea 104), (.rbp, .word 16)]
  itO := 48

/-- The head's registers at the inline path and the pool. -/
@[expose] def kitRs1 : List (Reg64 × Sym) :=
  [(.r14, .reg .r14), (.r13, kitK1.itS), (.r15, .reg .r15), (.rbp, .reg .rbp)]

/-- The wake loop's registers. -/
@[expose] def kitR1 : WakeRegs := ⟨.r13, .rbx, .rbp, .r12, [.r14, .r15]⟩

sym_walk k1Head := run code jt (sCuts [874, 761]) 746 kitK1.headS
sym_walk k1Lock := run code jt (sCuts [928, 799, 938, 805, 816, 821, 883]) 761 lockS
sym_walk k1Setup := run code jt (sCuts [928, 799, 938, 805, 816, 821, 883]) 928 (wake0S .r15)
sym_walk k1Call := run code jt (sCuts [928, 799, 938, 805, 816, 821, 883]) 799 callS
sym_walk k1J0 := run code jt (sCuts [928, 799, 938, 805, 816, 821, 883]) 802 (joinS .r15)
sym_walk k1Close := run code jt (sCuts [928, 799, 938, 805, 816, 821, 883]) 805 (joinS .r15)
sym_walk k1Un := run code jt (sCuts [928, 799, 938, 805, 816, 821, 883]) 821 (unS 48 64 .r15)
sym_walk k1WHead := run code jt (sCuts [938, 799, 945]) 938 kitR1.wakeS
sym_walk k1WPark := run code jt (sCuts [938, 799, 945]) 945 kitR1.parkSG
sym_walk k1WBack := run code jt (sCuts [938, 799, 945]) 956 (init [])
sym_walk k1Inl := run code jt (sCuts [881, 883]) 874 inlS
sym_walk k1Clr := run code jt (sCuts [881, 883]) 881 (clrS kitK1 [.r13])

/-- A walk's leaves. -/
def lvOf : Option (List Leaf) → List Leaf
  | some l => l
  | none => []

variable [Kraken.Labels]

/-- The head's walk. -/
@[expose] def kitH1 : HeadCode code kitK1 kitRs1 where
  jt := jt
  cuts := sCuts [874, 761]
  sIT := 2187
  sTopo := 2193
  pool := 761
  cN := .cmp .ult .W64 (.reg .r14) (.lit 2)
  cT := (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))
  s0 := k1Head.S0
  s1 := k1Head.S1
  s2 := k1Head.S2
  s3 := k1Head.S3
  s4 := k1Head.S3
  wH := k1Head
  cN_eval := fun env n hn h ↦ by
    show CmpOp.apply .ult .W64 ((Sym.reg .r14).eval env) (BitVec.ofNat 64 2) = _
    rw [show (Sym.reg .r14).eval env = _ from h, ProverX64V3Clmul.Trace.ult_apply hn (by decide)]
  cT_eval := fun env perf eff hp he ↦ by
    have hx : (Sym.bin .add .W64 (.load 2 8 8) (.load 2 0 8)).eval env =
        BitVec.ofNat 64 ((eff + perf) % 2 ^ 64) := by
      show BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8) = _
      rw [he, hp, ProverX64V3Clmul.Trace.add_ofNat_apply]
      apply BitVec.eq_of_toNat_eq
      simp
    show (CmpOp.apply .ult .W64 _ (BitVec.ofNat 64 1) || CmpOp.apply .eq .W64 _ (BitVec.ofNat 64 1)) = _
    rw [hx, ProverX64V3Clmul.Trace.ult_apply (Nat.mod_lt _ (by decide)) (by decide),
      ProverX64V3Clmul.Trace.eq_apply (Nat.mod_lt _ (by decide)) (by decide)]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  ok := by heavy_decide

/-- The wake loop, through `syscall`'s GOT slot. -/
@[expose] def kitW1 : WakeCodeG code kitR1 where
  jt := jt
  cuts := sCuts [938, 799, 945]
  head := 938
  park := 945
  back := 956
  done := 799
  h0 := k1WHead.S0
  h1 := k1WHead.S1
  h2 := k1WHead.S2
  wH_eq := k1WHead
  h0_S := by heavy_decide
  h1_S := by heavy_decide
  h2_S := by heavy_decide
  p0 := k1WPark.S0
  p1 := k1WPark.S1
  wP_eq := k1WPark
  p0_S := by heavy_decide
  p1_S := by heavy_decide
  o0 := k1WBack.S0
  wO_eq := k1WBack
  o0_S := by heavy_decide
  saved := by decide

/-- **The site's walks on the pool's path.** -/
@[expose] def kitD1 : DispCode code kitK1 where
  rs := kitRs1
  H := kitH1
  jt := jt
  cuts := sCuts [928, 799, 938, 805, 816, 821, 883]
  pR := .r15
  lim := .rbx
  kr := [.r14]
  wake0 := 928
  lvL := lvOf (run code jt (sCuts [928, 799, 938, 805, 816, 821, 883]) 761 lockS)
  wL := k1Lock.trans (by rw [k1Lock]; rfl)
  okL := by rw [k1Lock]; heavy_decide
  R := kitR1
  Wk := .got kitW1
  lvS := lvOf (run code jt (sCuts [928, 799, 938, 805, 816, 821, 883]) 928 (wake0S .r15))
  wS := k1Setup.trans (by rw [k1Setup]; rfl)
  okS := by rw [k1Setup]; heavy_decide
  okKr := by decide
  lvC := lvOf (run code jt (sCuts [928, 799, 938, 805, 816, 821, 883]) 799 callS)
  wC := k1Call.trans (by rw [k1Call]; rfl)
  okC := by rw [k1Call]; heavy_decide
  cl := 805
  un := 821
  lockO := 64
  lvJ := lvOf (run code jt (sCuts [928, 799, 938, 805, 816, 821, 883]) 802 (joinS .r15))
  wJ := k1J0.trans (by rw [k1J0]; rfl)
  okJ := by rw [k1J0]; heavy_decide
  lvCl := lvOf (run code jt (sCuts [928, 799, 938, 805, 816, 821, 883]) 805 (joinS .r15))
  wCl := k1Close.trans (by rw [k1Close]; rfl)
  okCl := by rw [k1Close]; heavy_decide
  lvU := lvOf (run code jt (sCuts [928, 799, 938, 805, 816, 821, 883]) 821 (unS 48 64 .r15))
  wU := k1Un.trans (by rw [k1Un]; rfl)
  okU := by rw [k1Un]; heavy_decide
  okCR := by decide
  okData := by decide
  okN := by decide
  okSl := by decide
  okHs := by decide
  okIt := by decide
  okLo := by decide
  okCs := by decide

/-- **The site's inline path and clear.** -/
@[expose] def kitI1 : InlCode code kitK1 kitRs1 where
  jt := jt
  cuts := sCuts [881, 883]
  tr := [(.r13, .it), (.r14, .kept .r14), (.r15, .kept .r15), (.rbp, .kept .rbp)]
  itR := [.r13]
  lvI := lvOf (run code jt (sCuts [881, 883]) 874 inlS)
  wI := k1Inl.trans (by rw [k1Inl]; rfl)
  okI := by rw [k1Inl]; heavy_decide
  lvT := lvOf (run code jt (sCuts [881, 883]) 881 (clrS kitK1 [.r13]))
  wT := k1Clr.trans (by rw [k1Clr]; rfl)
  okT := by rw [k1Clr]; heavy_decide
  lvE := lvOf (run code jt (sCuts [881, 883]) 881 (clrS kitK1 [.r13]))
  wE := k1Clr.trans (by rw [k1Clr]; rfl)
  okE := by rw [k1Clr]; heavy_decide
  okItR := by decide
  okRs := by decide
  okSv := by decide

end

/-! ## The vtable's premise -/

/-- Every label at `0`. -/
@[instance_reducible] def zLabels : Kraken.Labels where
  label? _ := some 0

/-- The vtable at `0`: `48` zero bytes, the `call` slot (`40`) the trampoline's address `0`. -/
def vtMem : DataMem := ProverAsm.Witness.Commit.storeAll {} [(0#64, 48, List.replicate 48 0)]

/-- **`ProveVt` is satisfiable**: with every label at `0`, `vtMem` holds site 1's vtable. -/
theorem proveVt_sat : @ProveVt zLabels (fun _ ↦ True) vtMem kitK1.vt kitK1.tramp := by
  let _ := zLabels
  have hh := ProverAsm.Witness.Commit.holdsAt_storeAll [(0#64, 48, List.replicate 48 0)] {}
    (by decide) (by decide) _ List.mem_cons_self
  have hw : WordAt vtMem (0#64 + BitVec.ofNat 64 40) 8 0 :=
    ⟨ProverAsm.Witness.Commit.mapped_at hh 40 8 (by decide),
      (ProverAsm.Witness.Commit.wordOf_at hh 40 8 (by decide)).trans (by decide)⟩
  exact ⟨⟨hw, ProverAsm.Witness.Commit.noWrap_of (by decide)⟩,
    ProverAsm.Witness.Commit.noWrap_of (by decide), fun _ _ ↦ trivial⟩

#guard_axioms proveVt_sat

end ProverX64V3Clmul.KeccakGkr.Prove
