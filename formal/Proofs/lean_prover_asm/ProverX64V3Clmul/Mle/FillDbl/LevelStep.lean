module

public import ProverX64V3Clmul.Mle.FillDbl.Level

/-!
# One level of `fill_eq_doubling` on x86-64

**`level_step`**: from the level loop's head (directive 27) with `LevelAt r m0 i i`, `i < |r|`, the
machine reaches `.LBB758_2` (directive 22) with `LevelAt r m0 i (i + 1)`.

The head (`wHead`) runs in the environment of the frame (region 0) and `r_i` (region 1, read-only);
its bounds checks hold (`2^(i+1) ≤ 2^|r|`, `i < 60`), so it reaches the tail (`half < 4`) or the
block loop. `HeadOut` collects what both leaves keep. A level of `half ≥ 4` entries runs the block
loop (`block_loop`) and the empty tail (`wSkip`); one of `half ∈ {1, 2}` its tail. Both end in
`LevelEnd`, the next level's state by `LevelEnd.levelAt`.
-/

namespace ProverX64V3Clmul.Mle.FillDbl

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Mle
  ProverX64V3Clmul.Field.MultilinearFillEqDoubling
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.Calib (frame_noWrap)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll keepsAll)
open ProverAsm.Runtime (WordAt addrOf)

@[expose] public section

/-- The head's bounds check of `2 half ≤ out.len`: its failure. -/
def c349S : SBool :=
  .and (.not (.cmp .ult .W64 twoHalfS (.reg .rcx))) (.not (.cmp .eq .W64 twoHalfS (.reg .rcx)))

/-- The head's check of `i = 63`. -/
def r63S : SBool := .cmp .eq .W64 (.reg .r10) (.lit 63)

/-- The head's test of no block. -/
def blkS : SBool := .cmp .eq .W64 (.bin .and .W64 blocksS blocksS) (.lit 0)

/-- `half % 4` of R14 or RSI, as the tail computes it. -/
def and3S (q : Reg64) : Sym := .bin .and .W32 (.un .trunc .W32 (.reg q)) (.lit 3)

/-- The tail's test of no entry left. -/
def skipC : SBool :=
  .cmp .eq .W64 (.bin .and .W64
    (.ite (.cmp .ult .W64 (and3S .rsi) (and3S .r14)) (and3S .rsi) (and3S .r14))
    (.ite (.cmp .ult .W64 (and3S .rsi) (and3S .r14)) (and3S .rsi) (and3S .r14))) (.lit 0)

/-- The head's environment: region 0 the frame, region 1 `r_i`, read-only. -/
abbrev headEnv [Kraken.Labels] (m0 d : MachineData) (i : Nat) : Env :=
  { Env.ofMachine d [(stackBelow m0 152, 160), (reg m0 .rdi + BitVec.ofNat 64 (24 * i), 24)] with
    roRegions := [1] }

/-- The registers the level keeps. -/
def levelRegs : List Reg64 := [.rsp, .rdx, .rcx, .rdi, .rax, .r10, .r11, .rbx, .r8]

end

public section

/-! ## The head's conditions -/

variable [Kraken.Labels] {env : Env} {i n : Nat}

theorem halves_eval (hi : i < 60) (h10 : env.regs .r10 = BitVec.ofNat 64 i)
    (h11 : env.regs .r11 = 2#64) (hbx : env.regs .rbx = 1#64) :
    twoHalfS.eval env = BitVec.ofNat 64 (2 * 2 ^ i) ∧ halfS.eval env = BitVec.ofNat 64 (2 ^ i) := by
  have hp : 2 ^ i < 2 ^ 60 := Nat.pow_lt_pow_right (by omega) hi
  refine ⟨?_, ?_⟩
  · simp only [twoHalfS, Sym.eval, h10, h11]
    exact shl_ofNat (c := 2) (by omega) (by omega)
  · simp only [halfS, Sym.eval, h10, hbx]
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, shl_ofNat (by omega) (by omega),
      one_mul]

theorem head_conds (hin : i < n) (hn : n < 60) (h10 : env.regs .r10 = BitVec.ofNat 64 i)
    (h11 : env.regs .r11 = 2#64) (hbx : env.regs .rbx = 1#64)
    (hcx : env.regs .rcx = BitVec.ofNat 64 (2 ^ n)) :
    c349S.eval env = false ∧ r63S.eval env = false ∧
      blkS.eval env = decide (2 ^ i / 4 = 0) ∧
      blocksS.eval env = BitVec.ofNat 64 (2 ^ i / 4) ∧ halfS.eval env = BitVec.ofNat 64 (2 ^ i) ∧
      (Sym.bin .sub .W64 twoHalfS halfS).eval env = BitVec.ofNat 64 (2 ^ i) := by
  obtain ⟨h2, h1⟩ := halves_eval (by omega) h10 h11 hbx
  have hp : 2 * 2 ^ i ≤ 2 ^ n := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) hin
  have hpn : 2 ^ n < 2 ^ 60 := Nat.pow_lt_pow_right (by omega) hn
  have hsub : BinOp.apply .sub .W64 (BitVec.ofNat 64 (2 * 2 ^ i)) (BitVec.ofNat 64 (2 ^ i)) =
      BitVec.ofNat 64 (2 ^ i) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Width.bits]
    omega
  have hq : BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 ^ i)) (BitVec.ofNat 64 2) =
      BitVec.ofNat 64 (2 ^ i / 4) := shr2_ofNat (by omega)
  have hblk : blocksS.eval env = BitVec.ofNat 64 (2 ^ i / 4) := by
    simp only [blocksS, Sym.eval, SBool.eval, h1, h2, hsub, hq]
    split <;> rfl
  refine ⟨?_, ?_, ?_, hblk, h1, by simp only [Sym.eval, h1, h2, hsub]⟩
  · simp only [c349S, SBool.eval, Sym.eval, CmpOp.apply, low_W64, h2, hcx, BitVec.ult,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 * 2 ^ i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 2 ^ n < 2 ^ 64 by omega)]
    by_cases he : 2 * 2 ^ i = 2 ^ n
    · simp [he]
    · have : 2 * 2 ^ i < 2 ^ n := by omega
      simp [this]
  · simp only [r63S, SBool.eval, Sym.eval, CmpOp.apply, low_W64, h10]
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat] at this
    omega
  · simp only [blkS, SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, hblk,
      BitVec.and_self]
    by_cases hz : 2 ^ i / 4 = 0
    · simp [hz]
    · simp only [hz, decide_false, beq_eq_false_iff_ne, ne_eq]
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
      omega

theorem and3_eval {q : Reg64} {h : Nat} (hq : env.regs q = BitVec.ofNat 64 h) (h4 : h % 4 = 0) :
    (and3S q).eval env = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [and3S, Sym.eval, BinOp.apply, UnOp.apply, ext, low, hq, Width.bits,
    BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (3 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem skipC_eval {h : Nat} (hsi : env.regs .rsi = BitVec.ofNat 64 h)
    (h14 : env.regs .r14 = BitVec.ofNat 64 h) (h4 : h % 4 = 0) : skipC.eval env = true := by
  simp only [skipC, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
    and3_eval hsi h4, and3_eval h14 h4]
  simp

/-! ## Memory -/

omit [Kraken.Labels] in
theorem apart_mono {a b : BitVec 64} {n n' m : Nat} (h : Apart a n b m) (hn : n' ≤ n) :
    Apart a n' b m := by
  unfold Apart at *
  omega

omit [Kraken.Labels] in
theorem noWrap_mono {a : BitVec 64} {n n' : Nat} (h : NoWrap a n) (hn : n' ≤ n) : NoWrap a n' := by
  unfold NoWrap at *
  omega

/-- An 8-byte word a walk stored at offset `o` of region 0. -/
theorem wordAt_of_find {S : SState} {m : MachineData} {b : BitVec 64} {sz o : Nat} {v : Sym}
    (hm : Match env S m) (hb : env.regions[0]? = some (b, sz)) (ho : o + 8 ≤ sz)
    (hf : ∀ t < 8, findWrite 0 (o + t) S.mem = some (v, t)) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
  ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf fun t ht ↦ by
    simp only [List.length_map, List.length_range] at ht
    rw [addr_ofNat_add, hm.mem 0 b sz hb (o + t) (by omega), memByte, hf t ht]
    simp [ProverX64V3Clmul.Pool.GPowers.symByteOf_eq]

/-- A limb packed by the head, its lanes. -/
theorem packed_of_packS {x : Sym} {z : BitVec 512} (h : VecOk env (packS x) z) :
    Packed z (x.eval env) :=
  ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩

end

/-! ## The head -/

public section

variable [Kraken.Labels] {r : List E} {m0 : MachineData} {i : Nat}

/-- What both of the head's leaves keep: the level's registers, memory but the spills, the table. -/
structure HeadOut (m0 : MachineData) (d d' : MachineData) : Prop where
  regs : ∀ q ∈ levelRegs, reg d' q = reg d q
  same : ∀ p, ¬ InRange (stackBelow m0 152) 96 p → d'.dmem.get? p = d.dmem.get? p
  kept : Kept d.dmem d'.dmem
  tab : TableReg d'.zmms

theorem headOut {d : MachineData} (hpre : FillDblPre r m0) (hL : LevelAt r m0 i i d)
    (hwf : (headEnv m0 d i).WFRo) {S : SState} {d' : MachineData} (hm : Match (headEnv m0 d i) S d')
    (hmem : S.mem = headWrites) (hkeep : keepsAll S [.rax, .rbx, .rcx, .rdx, .r8, .r10, .r11] = true)
    (hsp : S.reg .rsp = some (.ptr 0 0)) (hdi : S.reg .rdi = some (.ptr 1 0))
    (h1 : S.vreg .mm1 = some spill4) : HeadOut m0 d d' := by
  have hk : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rdx, .r8, .r10, .r11], reg d' q = reg d q :=
    fun q hq ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hkeep hq
  refine ⟨fun q hq ↦ ?_, fun p hp ↦ hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp ?_,
    hm.kept_ro hwf, table_of_vecOk (hm.vregs _ _ h1)⟩
  · simp only [levelRegs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine (hm.regs _ _ hsp).trans ?_
      show stackBelow m0 152 + BitVec.ofInt 64 0 = _
      simp [hL.rsp]
    · exact hk _ (by simp)
    · exact hk _ (by simp)
    · refine (hm.regs _ _ hdi).trans ?_
      show reg m0 .rdi + BitVec.ofNat 64 (24 * i) + BitVec.ofInt 64 0 = _
      simp [hL.rdi]
    all_goals exact hk _ (by simp)
  · rw [hmem] at hw
    obtain ⟨hr, hn⟩ := headWrites_in w hw
    rw [hr] at hb
    simp only [Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnwF := frame_noWrap hpre.stack
    rw [inRange_iff (noWrap_mono hnwF (by omega))]
    omega

end

public section

variable [Host] {k : Nat} [Kraken.Labels] {r : List E} {m0 : MachineData} {i : Nat}

/-- **One level.** -/
theorem level_step (hp : Placed code k) (hpre : FillDblPre r m0) (hi : i < r.length)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 27)) (hL : LevelAt r m0 i i st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 22) ∧
      LevelEnd r m0 i st.data st'.data) st := by
  have hn := length_lt hpre.nwO
  have hnwF := frame_noWrap hpre.stack
  have hnwR := hpre.nwR
  have hnwO := hpre.nwO
  unfold NoWrap at hnwF hnwR hnwO
  have hpi : 2 * 2 ^ i ≤ 2 ^ r.length := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) hi
  have hrAn : (reg m0 .rdi + BitVec.ofNat 64 (24 * i)).toNat = (reg m0 .rdi).toNat + 24 * i :=
    toNat_add_ofNat (by omega)
  -- `r_i`, as at the entry.
  have hrE : EAt st.data.dmem (reg m0 .rdi + BitVec.ofNat 64 (24 * i)) r[i] := by
    refine eAt_of_agree (hpre.rAt i hi) fun t ht ↦ hL.same _ ?_ ?_
    · refine not_inRange_of_apart (Or.symm hpre.apOR) hpre.nwO ?_
      rw [addr_ofNat_add, toNat_add_ofNat (by omega)]
      omega
    · intro h
      refine not_inRange_of_apart (Or.symm hpre.apFR) (frame_noWrap hpre.stack) ?_
        (inRange_mono h (by omega))
      rw [addr_ofNat_add, toNat_add_ofNat (by omega)]
      omega
  have hframe : Mapped st.data.dmem (stackBelow m0 152) 160 := fun j hj ↦
    hL.kept _ (hpre.stack.2.2 j hj)
  let env : Env := { Env.ofMachine st.data [(stackBelow m0 152, 160),
    (reg m0 .rdi + BitVec.ofNat 64 (24 * i), 24)] with roRegions := [1] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hframe, frame_noWrap hpre.stack⟩, ⟨hrE.mapped, by
      unfold NoWrap; omega⟩, trivial⟩ ?_
    intro q q' b b' n n' hq hne h1 h2
    have hq2 : q < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' : q' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hq0 : q = 0 := by simp only [env, List.mem_singleton] at hq; omega
    subst hq0
    obtain rfl : q' = 1 := by omega
    simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    have := hpre.apFR
    unfold Apart at this ⊢
    rw [hrAn]
    omega
  have hm0 : Match env { init [160, 24] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)] with
      roRegions := [1] } st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show reg st.data .rsp = stackBelow m0 152 + BitVec.ofInt 64 0
      simp [hL.rsp]
    · show reg st.data .rdi = reg m0 .rdi + BitVec.ofNat 64 (24 * i) + BitVec.ofInt 64 0
      simp [hL.rdi]
  have hm : Match env headS st.data := hm0.withVReg .mm1 (vecOk_table hL.tab)
  obtain ⟨hc349, hc63, hcblk, hblocks, hhalf, hsub⟩ := head_conds (env := env) hi hn hL.r10 hL.r11
    hL.rbx (hL.rcx.trans hpre.rcx)
  obtain ⟨hr0, hr1, hr2⟩ := ProverX64V3Clmul.Mle.EqEval.EAt.loads (env := env) (q := 1) hrE
  refine walk_then hp wHead hwf (by simp [AllOf, Stop.RetOk]) hpc hm
    ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, fun st2 h ↦ ?_, fun st2 h ↦ ?_, trivial⟩
  · obtain ⟨-, hc, -⟩ := h
    simp only [CondsOk, AllOf, and_true] at hc
    change c349S.eval env = true at hc
    rw [hc349] at hc
    cases hc
  · obtain ⟨-, hc, -⟩ := h
    simp only [CondsOk, AllOf, and_true] at hc
    change r63S.eval env = true ∧ c349S.eval env = false at hc
    rw [hc63] at hc
    cases hc.1
  · -- The tail: `half ∈ {1, 2}`.
    sorry
  · -- The block loop: `half ≥ 4`.
    sorry

end

end ProverX64V3Clmul.Mle.FillDbl
