module

public import ProverX64V3Clmul.Pool.FinishCounts.Exec
public import ProverAsm.Runtime.FinishSite
public import ProverAsm.Runtime.RegsIn
public import ProverX64V3Clmul.Pool.GPowers.Seed

/-!
# A segment's step of the count pass (x86-64)

- `seg1_spec`: one step of the remainder loop (`L17`, `b16`): the running total `x` (a `u32`)
  written to a segment's count at `A`, the count added to it;
- `seg4_spec`: one step of the unrolled loop (`L20`, `b22`): the same for four segments, their
  counts at `A 0` to `A 3`.

Each runs in the environment of the words it reads (the segments' arrays' addresses, read-only)
and the counts it writes, under the step relation `step1Acc Rd Wr`: the bytes read are of `Rd`, those
written of `Wr`. The `u32` arithmetic is `add32_ofNat`, a `u32`'s bytes `byteOf_mod32`.
-/

namespace ProverX64V3Clmul.Pool.FinishCounts

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.FinishClosure2Closure0
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll sub8_apply)
open ProverAsm.Runtime (WordAt wordOf u32Byte u32Byte_mod)
open ProverAsm.Runtime (EnvIn exec_atIn roIn rwIn bytes_words inRange_add_ofNat)

@[expose] public section

/-- The registers a segment's step keeps. -/
def segKept : List Reg64 := [.rax, .rdx, .rsi, .rdi, .rsp, .r8, .r9, .r10, .r11, .r15]

/-- The registers the remainder loop's step keeps. -/
def seg1Kept : List Reg64 := .r14 :: segKept

/-- The first `m` of the counts `c`, summed. -/
def csum (c : Nat → Nat) (m : Nat) : Nat := ((List.range m).map c).sum

end

public section

theorem csum_succ (c : Nat → Nat) (m : Nat) : csum c (m + 1) = csum c m + c m := by
  simp [csum, List.range_succ]

theorem csum_zero (c : Nat → Nat) : csum c 0 = 0 := rfl

/-- The running totals of four counts. -/
theorem csum_four (c : Nat → Nat) (x : Nat) :
    x + csum c 0 = x ∧ x + csum c 1 = x + c 0 ∧ x + csum c 2 = x + c 0 + c 1 ∧
      x + csum c 3 = x + c 0 + c 1 + c 2 ∧ x + csum c 4 = x + c 0 + c 1 + c 2 + c 3 := by
  simp only [csum_succ, csum_zero]
  omega

/-! ## `u32` arithmetic -/

theorem trunc32_ofNat (a : Nat) :
    UnOp.apply .trunc .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 64 (a % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem add32_ofNat (a b : Nat) :
    BinOp.apply .add .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
      BitVec.ofNat 64 ((a + b) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

/-- Byte `i < 4` of a `u32` modulo `2 ^ 32` is the `u32`'s. -/
theorem byteOf_mod32 (x : Nat) {i : Nat} (hi : i < 4) :
    Sym.byteOf (BitVec.ofNat 64 (x % 2 ^ 32)) i = u32Byte x i := by
  rw [Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), u32Byte_mod x i hi,
    show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]

theorem u32Byte_mod32 (x : Nat) {i : Nat} (hi : i < 4) : u32Byte (x % 2 ^ 32) i = u32Byte x i := by
  rw [u32Byte_mod _ _ hi, u32Byte_mod _ _ hi, Nat.mod_mod]

theorem wordOf_lt32 (d : DataMem) (a : BitVec 64) : wordOf d a 4 < 2 ^ 32 :=
  GPowers.wordOf_lt d a 4

/-! ## Addresses -/

/-- Two ranges of bytes that do not wrap and share no address are apart. -/
theorem apart_of_inRange {a b : BitVec 64} {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (ha : a.toNat + n ≤ 2 ^ 64) (hb : b.toNat + m ≤ 2 ^ 64)
    (h : ∀ p, InRange a n p → ¬ InRange b m p) : Apart a n b m := by
  unfold Apart
  refine Classical.byContradiction fun hc ↦ ?_
  rcases Nat.le_total a.toNat b.toNat with hab | hab
  · exact h b ((inRange_iff ha).mpr ⟨hab, by omega⟩) ((inRange_iff hb).mpr ⟨le_rfl, by omega⟩)
  · exact h a ((inRange_iff ha).mpr ⟨le_rfl, by omega⟩) ((inRange_iff hb).mpr ⟨hab, by omega⟩)

/-- Four words from `a` are its 32 bytes. -/
theorem mapped32 {d : DataMem} {a : BitVec 64}
    (h : ∀ m < 4, Mapped d (a + BitVec.ofNat 64 (8 * m)) 8) : Mapped d a 32 := fun i hi ↦ by
  have := h (i / 8) (by omega) (i % 8) (Nat.mod_lt _ (by decide))
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at this

theorem eval_cntAddr [Kraken.Labels] (env : Env) (o : Nat) :
    (cntAddr o).eval env = env.regs .r9 + env.load 0 o 8 + env.regs .r10 * BitVec.ofNat 64 4 := by
  simp only [cntAddr, eval_mkAdd64, eval_mkBin, Sym.eval, BinOp.apply, low_W64, ext_W64]
  exact BitVec.add_zero _

/-! ## Memory after a step -/

variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}

/-- A byte of a region of 4 bytes that one write of the block covers whole. -/
theorem get?_written (hm : Match env S m) {r : Nat} {b : BitVec 64}
    (hb : env.regions[r]? = some (b, 4)) {v : Sym}
    (hf : ∀ i < 4, findWrite r i S.mem = some (v, i)) {p : BitVec 64} (hp : InRange b 4 p) :
    m.dmem.get? p = some (Sym.byteOf (v.eval env) (p - b).toNat) := by
  have hi : (p - b).toNat < 4 := hp
  have hpb : p = b + BitVec.ofNat 64 (p - b).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [show m.dmem.get? p = m.dmem.get? (b + BitVec.ofNat 64 (p - b).toNat) by rw [← hpb],
    hm.mem r b 4 hb _ hi]
  simp only [memByte, hf _ hi]

end

public section

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-- A block of the trampoline placed at `k`. -/
theorem at_code (hp : Placed code k) {b : List Directive} {j : Nat} (hb : b.IsInfixAt code j)
    (hne : b ≠ []) : b.IsInfixAt Host.prog (k + j) :=
  hb.trans hp.1 hne

/-- A block without memory accesses, from any state, in the environment without regions:
`GPowers.run_none` with the direction flag. -/
theorem run_free {ds : List Directive} {K : Nat} {S' : SState} {x : Exit}
    (hk : ds.IsInfixAt Host.prog K) (hx : exec ds GPowers.noneS = some (S', x))
    (hnc : ∀ l, x ≠ .call l) (hmem : S'.mem = []) {st : MachineState}
    (hpc : st.pc = Host.addrOf K) {R : MachineState → Prop}
    (cont : ∀ st', (∀ r v, S'.reg r = some v → reg st'.data r = v.eval (Env.ofMachine st.data [])) →
      st'.data.dmem = st.data.dmem → st'.data.df = st.data.df →
      PcOk (Env.ofMachine st.data []) x (Host.addrOf (K + ds.length)) st' →
      Eventually (step1Acc Rd Wr Host.exe) R st') :
    Eventually (step1Acc Rd Wr Host.exe) R st :=
  exec_atIn hk hx (Env.wf_nil st.data).toWFRo (EnvIn.of trivial) (fun l h ↦ absurd h (hnc l)) hpc (match_nil st.data)
    fun st' hm hp ↦ cont st' (fun r v h ↦ hm.regs r v h) (hm.dmem_eq (Env.wf_nil st.data) hmem)
      hm.df hp

/-! ## The remainder loop's step -/

/-- **One segment** (`L17`, `b16`): from the running total `x` in EBP and the address `a` of the
segment's array's address in RBX, its count at `A` becomes `x`, and `x` grows by it. -/
theorem seg1_spec (hp : Placed code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b16Offset)) {a sg A : BitVec 64} {x : Nat}
    (hrbx : reg st.data .rbx = a) (hw : WordAt st.data.dmem a 8 sg.toNat)
    (hna : a.toNat + 8 ≤ 2 ^ 64) (hA : reg st.data .r9 + sg + reg st.data .r10 * BitVec.ofNat 64 4 = A)
    (hmA : Mapped st.data.dmem A 4) (hnA : A.toNat + 4 ≤ 2 ^ 64) (hap : Apart A 4 a 8)
    (hrd : ∀ i < 8, Rd (a + BitVec.ofNat 64 i))
    (hwr : ∀ i < 4, Rd (A + BitVec.ofNat 64 i) ∧ Wr (A + BitVec.ofNat 64 i))
    (hrbp : reg st.data .rbp = BitVec.ofNat 64 x) {R : MachineState → Prop}
    (cont : ∀ st', reg st'.data .rbx = a + 8#64 →
      reg st'.data .rbp = BitVec.ofNat 64 ((x + wordOf st.data.dmem A 4) % 2 ^ 32) →
      reg st'.data .r12 = reg st.data .r12 - 8#64 →
      (∀ r ∈ seg1Kept, reg st'.data r = reg st.data r) →
      (∀ p, InRange A 4 p → st'.data.dmem.get? p = some (u32Byte x (p - A).toNat)) →
      (∀ p, ¬ InRange A 4 p → st'.data.dmem.get? p = st.data.dmem.get? p) →
      st'.data.df = st.data.df →
      st'.pc = (if reg st.data .r12 - 8#64 = 0 then Host.addrOf (k + b17Offset)
        else Host.addrOf (k + b16Offset)) →
      Eventually (step1Acc Rd Wr Host.exe) R st') :
    Eventually (step1Acc Rd Wr Host.exe) R st := by
  let env : Env := { Env.ofMachine st.data [(a, 8), (A, 4)] with roRegions := [0] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hw.1, hna⟩, ⟨hmA, hnA⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr1 : r = 1 := by simp only [env, List.mem_singleton] at hr; omega
    have hr0 : r' = 0 := by omega
    subst hr1 hr0
    simp only [env] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact hap
  have hld0 : env.load 0 0 8 = sg := by
    rw [load_eq_wordOf, show env.base 0 + BitVec.ofNat 64 0 = a from BitVec.add_zero _]
    show BitVec.ofNat 64 (wordOf st.data.dmem a 8) = sg
    rw [hw.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hm : Match env (initRo [0] [8, 4] [(.rbx, .ptr 0 0)] [] [] [(cntAddr 0, 1, 0)]) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rbx = a + BitVec.ofInt 64 0
      rw [hrbx]
      exact (BitVec.add_zero _).symm
    · show (cntAddr 0).eval env = A + BitVec.ofInt 64 0
      rw [eval_cntAddr, hld0]
      exact hA.trans (BitVec.add_zero _).symm
  obtain ⟨hx16, hrbx', hrbp', hr12', hkeep, hmem⟩ := p16_out
  refine exec_atIn (at_code hp b16_in_code (by decide)) p16.run hwf
    (EnvIn.of ⟨roIn (ro := [0]) (by decide) hrd, rwIn hwr, trivial⟩)
    (fun _ h ↦ by rw [hx16] at h; cases h) hpc hm fun st' hm' hp' ↦ ?_
  rw [hx16] at hp'
  have hld1 : env.load 1 0 4 = BitVec.ofNat 64 (wordOf st.data.dmem A 4) := by
    rw [load_eq_wordOf, show env.base 1 + BitVec.ofNat 64 0 = A from BitVec.add_zero _]
    rfl
  have hval : (Sym.un .trunc .W32 (.reg .rbp)).eval env = BitVec.ofNat 64 (x % 2 ^ 32) := by
    show UnOp.apply .trunc .W32 (reg st.data .rbp) = _
    rw [hrbp, trunc32_ofNat]
  refine cont st' ?_ ?_ ?_ (fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep
    (by revert hr; cases r <;> simp [seg1Kept, segKept])) (fun p hp ↦ ?_) (fun p hp ↦ ?_) hm'.df ?_
  · refine (hm'.regs .rbx _ hrbx').trans ?_
    show a + BitVec.ofInt 64 8 = a + 8#64
    rfl
  · refine (hm'.regs .rbp _ hrbp').trans ?_
    show BinOp.apply .add .W32 ((Sym.un .trunc .W32 (.reg .rbp)).eval env) (env.load 1 0 4) = _
    rw [hval, hld1, add32_ofNat, Nat.mod_add_mod]
  · refine (hm'.regs .r12 _ hr12').trans ?_
    exact sub8_apply _
  · rw [get?_written hm' (r := 1) (v := .un .trunc .W32 (.reg .rbp)) rfl
      (by rw [hmem]; intro i hi; simp [findWrite, hi]) hp, hval,
      byteOf_mod32 _ hp]
  · refine hm'.get?_mem0_ro hwf fun ⟨w, hw', b, sz, hb, h1, h2⟩ ↦ hp ?_
    rw [hmem, List.mem_singleton] at hw'
    subst hw'
    simp only [env] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact (inRange_iff hnA).mpr ⟨by omega, by omega⟩
  · simp only [PcOk] at hp'
    rw [hp', show Kraken.label! label_17 = Host.addrOf (k + b16Offset) from hp.label label_17_at,
      Nat.add_assoc, b16_next]
    by_cases h0 : reg st.data .r12 - 8#64 = 0
    · rw [ite_eq_left h0, ite_eq_right]
      simp only [SBool.eval, Sym.eval, sub8_apply, CmpOp.apply, low_W64]
      show ¬ (!(reg st.data .r12 - 8#64 == BitVec.ofNat 64 0)) = true
      rw [h0]
      decide
    · rw [ite_eq_right h0, ite_eq_left]
      simp only [SBool.eval, Sym.eval, sub8_apply, CmpOp.apply, low_W64]
      show (!(reg st.data .r12 - 8#64 == BitVec.ofNat 64 0)) = true
      simpa using h0

/-! ## The unrolled loop's step -/

/-- **Four segments** (`L20`, `b22`): from the running total `x` in EBP and the address `a` of the
four segments' arrays' addresses in RBX, the count at `A m` becomes `x` plus the counts before it,
and `x` grows by the four. -/
theorem seg4_spec (hp : Placed code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b22Offset)) {a : BitVec 64} {sg A : Nat → BitVec 64} {x : Nat}
    (hrbx : reg st.data .rbx = a)
    (hw : ∀ m < 4, WordAt st.data.dmem (a + BitVec.ofNat 64 (8 * m)) 8 (sg m).toNat)
    (hna : a.toNat + 32 ≤ 2 ^ 64)
    (hA : ∀ m < 4, reg st.data .r9 + sg m + reg st.data .r10 * BitVec.ofNat 64 4 = A m)
    (hmA : ∀ m < 4, Mapped st.data.dmem (A m) 4) (hnA : ∀ m < 4, (A m).toNat + 4 ≤ 2 ^ 64)
    (hap : ∀ m < 4, Apart (A m) 4 a 32)
    (hrd : ∀ i < 32, Rd (a + BitVec.ofNat 64 i))
    (hwr : ∀ m < 4, ∀ i < 4, Rd (A m + BitVec.ofNat 64 i) ∧ Wr (A m + BitVec.ofNat 64 i))
    (hapc : ∀ m m', m < 4 → m' < 4 → m ≠ m' → Apart (A m) 4 (A m') 4)
    (hrbp : reg st.data .rbp = BitVec.ofNat 64 x) {R : MachineState → Prop}
    (cont : ∀ st', reg st'.data .rbx = a + 32#64 →
      reg st'.data .rbp =
        BitVec.ofNat 64 ((x + csum (fun m ↦ wordOf st.data.dmem (A m) 4) 4) % 2 ^ 32) →
      (∀ r ∈ segKept, reg st'.data r = reg st.data r) →
      (∀ m < 4, ∀ p, InRange (A m) 4 p → st'.data.dmem.get? p =
        some (u32Byte (x + csum (fun m ↦ wordOf st.data.dmem (A m) 4) m) (p - A m).toNat)) →
      (∀ p, (∀ m < 4, ¬ InRange (A m) 4 p) → st'.data.dmem.get? p = st.data.dmem.get? p) →
      st'.data.df = st.data.df →
      st'.pc = (if a + 32#64 = reg st.data .r11 then Host.addrOf (k + b23Offset)
        else Host.addrOf (k + b22Offset)) →
      Eventually (step1Acc Rd Wr Host.exe) R st') :
    Eventually (step1Acc Rd Wr Host.exe) R st := by
  let env : Env := { Env.ofMachine st.data [(a, 32), (A 0, 4), (A 1, 4), (A 2, 4), (A 3, 4)] with
    roRegions := [0] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨mapped32 fun m hm ↦ (hw m hm).1, hna⟩,
      ⟨hmA 0 (by decide), hnA 0 (by decide)⟩, ⟨hmA 1 (by decide), hnA 1 (by decide)⟩,
      ⟨hmA 2 (by decide), hnA 2 (by decide)⟩, ⟨hmA 3 (by decide), hnA 3 (by decide)⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr5 : r < 5 := (List.getElem?_eq_some_iff.mp h1).1
    have hr5' : r' < 5 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r ≠ 0 := by rintro rfl; simp [env] at hr
    interval_cases r <;> interval_cases r' <;> simp only [env] at h1 h2 <;> (try omega) <;>
      obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2 <;>
      first
      | exact hap _ (by decide)
      | exact hapc _ _ (by decide) (by decide) (by decide)
  have hld : ∀ m < 4, env.load 0 (8 * m) 8 = sg m := fun m hm ↦ by
    rw [load_eq_wordOf]
    show BitVec.ofNat 64 (wordOf st.data.dmem (a + BitVec.ofNat 64 (8 * m)) 8) = sg m
    rw [(hw m hm).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hal : ∀ m < 4, (cntAddr (8 * m)).eval env = env.base (m + 1) + BitVec.ofInt 64 0 :=
    fun m hm ↦ by
      rw [eval_cntAddr, hld m hm]
      refine (hA m hm).trans ?_
      interval_cases m <;> exact (BitVec.add_zero _).symm
  have hm : Match env (initRo [0] [32, 4, 4, 4, 4] [(.rbx, .ptr 0 0)] [] []
      [(cntAddr 0, 1, 0), (cntAddr 8, 2, 0), (cntAddr 16, 3, 0), (cntAddr 24, 4, 0)]) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial
      ⟨hal 0 (by decide), hal 1 (by decide), hal 2 (by decide), hal 3 (by decide), trivial⟩
    show reg st.data .rbx = a + BitVec.ofInt 64 0
    rw [hrbx]
    exact (BitVec.add_zero _).symm
  obtain ⟨hx22, hrbx', hrbp', hkeep, hmem⟩ := p22_out
  refine exec_atIn (at_code hp b22_in_code (by decide)) p22.run hwf
    (EnvIn.of ⟨roIn (ro := [0]) (by decide) hrd, rwIn (hwr 0 (by decide)), rwIn (hwr 1 (by decide)),
      rwIn (hwr 2 (by decide)), rwIn (hwr 3 (by decide)), trivial⟩)
    (fun _ h ↦ by rw [hx22] at h; cases h) hpc hm fun st' hm' hp' ↦ ?_
  rw [hx22] at hp'
  obtain ⟨c, hcd⟩ : ∃ c : Nat → Nat, c = fun m ↦ wordOf st.data.dmem (A m) 4 := ⟨_, rfl⟩
  rw [← hcd] at cont
  have hc : ∀ m < 4, env.load (m + 1) 0 4 = BitVec.ofNat 64 (c m) := fun m hm ↦ by
    rw [load_eq_wordOf, BitVec.add_zero, hcd]
    interval_cases m <;> rfl
  obtain ⟨s0, s1, s2, s3, s4⟩ := csum_four c x
  have v0 : (Sym.un .trunc .W32 (.reg .rbp)).eval env = BitVec.ofNat 64 ((x + c 0 * 0) % 2 ^ 32) := by
    show UnOp.apply .trunc .W32 (reg st.data .rbp) = _
    rw [hrbp, trunc32_ofNat, Nat.mul_zero, Nat.add_zero]
  have v1 : (sumS (.reg .rbp) 1).eval env = BitVec.ofNat 64 ((x + c 0) % 2 ^ 32) := by
    show BinOp.apply .add .W32 (reg st.data .rbp) (env.load 1 0 4) = _
    rw [hrbp, hc 0 (by decide), add32_ofNat]
  have v2 : (sumS (sumS (.reg .rbp) 1) 2).eval env =
      BitVec.ofNat 64 ((x + c 0 + c 1) % 2 ^ 32) := by
    show BinOp.apply .add .W32 ((sumS (.reg .rbp) 1).eval env) (env.load 2 0 4) = _
    rw [v1, hc 1 (by decide), add32_ofNat, Nat.mod_add_mod]
  have v3 : (sumS (sumS (sumS (.reg .rbp) 1) 2) 3).eval env =
      BitVec.ofNat 64 ((x + c 0 + c 1 + c 2) % 2 ^ 32) := by
    show BinOp.apply .add .W32 ((sumS (sumS (.reg .rbp) 1) 2).eval env) (env.load 3 0 4) = _
    rw [v2, hc 2 (by decide), add32_ofNat, Nat.mod_add_mod]
  have v4 : sum4S.eval env = BitVec.ofNat 64 ((x + c 0 + c 1 + c 2 + c 3) % 2 ^ 32) := by
    show BinOp.apply .add .W32 ((sumS (sumS (sumS (.reg .rbp) 1) 2) 3).eval env)
      (env.load 4 0 4) = _
    rw [v3, hc 3 (by decide), add32_ofNat, Nat.mod_add_mod]
  refine cont st' ?_ ?_ (fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep
    (by revert hr; cases r <;> simp [segKept])) (fun m hm4 p hp ↦ ?_) (fun p hp ↦ ?_) hm'.df ?_
  · refine (hm'.regs .rbx _ hrbx').trans ?_
    show a + BitVec.ofInt 64 32 = a + 32#64
    rfl
  · refine (hm'.regs .rbp _ hrbp').trans ?_
    rw [v4, s4]
  · have hi : (p - A m).toNat < 4 := hp
    interval_cases m
    · rw [get?_written hm' (r := 1) (v := .un .trunc .W32 (.reg .rbp)) rfl
        (by rw [hmem]; intro i hi; simp [findWrite, hi]) hp, v0, byteOf_mod32 _ hi, s0,
        Nat.mul_zero, Nat.add_zero]
    · rw [get?_written hm' (r := 2) (v := sumS (.reg .rbp) 1) rfl
        (by rw [hmem]; intro i hi; simp [findWrite, hi]) hp, v1, byteOf_mod32 _ hi, s1]
    · rw [get?_written hm' (r := 3) (v := sumS (sumS (.reg .rbp) 1) 2) rfl
        (by rw [hmem]; intro i hi; simp [findWrite, hi]) hp, v2, byteOf_mod32 _ hi, s2]
    · rw [get?_written hm' (r := 4) (v := sumS (sumS (sumS (.reg .rbp) 1) 2) 3) rfl
        (by rw [hmem]; intro i hi; simp [findWrite, hi]) hp, v3, byteOf_mod32 _ hi, s3]
  · refine hm'.get?_mem0_ro hwf fun ⟨w, hw', b, sz, hb, h1, h2⟩ ↦ ?_
    simp only [hmem, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl <;> simp only [env] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;>
      simp only at h1 h2
    · exact hp 3 (by decide) ((inRange_iff (hnA 3 (by decide))).mpr ⟨by omega, by omega⟩)
    · exact hp 2 (by decide) ((inRange_iff (hnA 2 (by decide))).mpr ⟨by omega, by omega⟩)
    · exact hp 1 (by decide) ((inRange_iff (hnA 1 (by decide))).mpr ⟨by omega, by omega⟩)
    · exact hp 0 (by decide) ((inRange_iff (hnA 0 (by decide))).mpr ⟨by omega, by omega⟩)
  · simp only [PcOk] at hp'
    rw [hp', show Kraken.label! label_20 = Host.addrOf (k + b22Offset) from hp.label label_20_at,
      Nat.add_assoc, b22_next]
    have he : (SBool.not (.cmp .eq .W64 (.ptr 0 32) (.reg .r11))).eval env =
        !(a + 32#64 == reg st.data .r11) := rfl
    rw [he]
    by_cases h0 : a + 32#64 = reg st.data .r11
    · rw [ite_eq_left h0, ite_eq_right (by simp [h0])]
    · rw [ite_eq_right h0, ite_eq_left (by simpa using h0)]

end

end ProverX64V3Clmul.Pool.FinishCounts
