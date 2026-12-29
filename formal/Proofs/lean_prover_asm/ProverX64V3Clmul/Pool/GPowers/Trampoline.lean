module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.Pool.GPowers.Task
public import ProverX64V3Clmul.Pool.GPowers.Seed
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Runtime.FirstDispatch
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Runtime.Hole

/-!
# `g_powers`'s trampoline (x86-64)

`trampoline_run`: the trampoline placed at `k` in a host `h`, given its vector code's behaviour
(`VmovSpec`, `SeedSpec`), run on a claim `[start, stop)` of `g_powers`'s job from a state with the
job's invariant `GPowersInv`, `S ≥ 40` bytes of stack below RSP and the job's bytes apart from
them and from the return address, writes the claim's tasks (`gPowersEff gWord`) and returns, with
the callee-saved registers and the direction flag kept, memory the claim's effect but for the
scratch stack.

The run: the prologue (`prologue_spec`), `b1`'s vector moves (`VmovSpec`) and jump
(`jump_spec`), then a task (`task_spec`) and the loop's end (`next_spec`) for each `t` from `start`
to `stop` (`loop`), then the epilogue (`epilogue_spec`). Memory in the loop is the prologue's with
the tasks `[start, t)` written (`LoopAt`); the words the head reads, the constant, the saved
registers and the return address lie outside the buffer, and all but the first two inside the stack
apart from the job's bytes, so they keep their values.

The run accesses only the environment's words and the constant (`GPowersR`), the claim's chunks and its stack (`step1Acc`).

`gPowers_run`: so the trampoline is a confined walk (`ClaimRunIn`), for the pool's one contract (`GPowers/Local.lean`).
`gPowersTrampoline_spec`: it meets the job's contract `JobSpec`. The vector code meets `VmovSpec` and `SeedSpec` (`vmov_spec`,
`seed_spec`).
-/

namespace ProverX64V3Clmul.Pool.GPowers

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure0
open ProverAsm.Runtime (WordAt gLo InTasks gByte GPowersInv GPowersJ gPowersWords gPowersEff
  addrOf gPowersConst gPowersConstWord scratch)
open ProverX64V3Clmul.Calib (stackBelow_toNat)
open scoped Classical

@[expose] public section

/-- The bytes the trampoline reads but its buffer and its stack: the environment's words and the constant. -/
def GPowersR [Kraken.Labels] (data e v : BitVec 64) (p : BitVec 64) : Prop :=
  (∃ a ∈ gPowersWords data e v, InRange a 8 p) ∨ InRange (addrOf gPowersConst) 16 p

/-- The task loop's head at task `t` of a claim from `start`, in a run from `m` with `e` the
environment's word, `d1` the memory after the prologue. -/
def LoopAt (m : MachineData) (e base : BitVec 64) (n start : Nat) (d1 : DataMem) (t : Nat)
    (m' : MachineData) : Prop :=
  reg m' .rsi = BitVec.ofNat 64 t ∧ reg m' .rcx = reg m .rdx ∧ reg m' .r8 = e ∧
    reg m' .r9 = evenMask ∧ rspOf m' = stackBelow m 40 ∧ reg m' .rbp = reg m .rbp ∧
    reg m' .r13 = reg m .r13 ∧ Consts m'.zmms ∧ m'.df = m.df ∧
    ∀ q, m'.dmem.get? q = if InTasks base n start t q then some (gByte gWord base q) else d1.get? q

end

public section

/-! ## Addresses -/

theorem inTasks_buf {base q : BitVec 64} {n s t : Nat} (h : InTasks base n s t q) :
    InRange base (8 * n) q := by
  simp only [InTasks, gLo, InRange] at *
  omega

theorem inTasks_succ {base q : BitVec 64} {n s t : Nat} (hst : s ≤ t) :
    (InTasks base n t (t + 1) q ∨ InTasks base n s t q) ↔ InTasks base n s (t + 1) q := by
  simp only [InTasks, gLo]
  omega

theorem not_inTasks_self {base q : BitVec 64} {n s : Nat} : ¬ InTasks base n s s q := by
  simp only [InTasks]
  omega

/-- The stack and the return address: `S + 8` bytes from `S` below RSP. -/
theorem inStack_iff {m : MachineData} {S : Nat} (hst : StackOk m S) {q : BitVec 64} :
    InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) q ↔
      (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := by
  have h := stackBelow_toNat (m0 := m) hst.1
  rw [stackBelow] at h
  have := hst.1
  have := hst.2.1
  rw [inRange_iff (by rw [h]; omega), h]
  omega

theorem inFrame_iff {m : MachineData} (h40 : 40 ≤ (rspOf m).toNat) {q : BitVec 64} :
    InRange (stackBelow m 40) 40 q ↔ (rspOf m).toNat - 40 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat := by
  have h := stackBelow_toNat (m0 := m) h40
  rw [inRange_iff (by rw [h]; have := (rspOf m).isLt; omega), h]
  omega

theorem stackOk_mono {m : MachineData} {S F : Nat} (hst : StackOk m S) (hF : F ≤ S) :
    StackOk m F := by
  refine ⟨by have := hst.1; omega, hst.2.1, ?_⟩
  have e : rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - F) = rspOf m - BitVec.ofNat 64 F := by
    have := hst.1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (rspOf m).isLt
    omega
  rw [← e]
  exact mapped_sub hst.2.2 (by omega)

/-- `n` bytes none of which lies in the stack are apart from the prologue's frame. -/
theorem apart_frame {m : MachineData} {S : Nat} (hst : StackOk m S) (h40 : 40 ≤ S) {a : BitVec 64}
    {n : Nat} (hn : 0 < n) (ha : a.toNat + n ≤ 2 ^ 64)
    (h : ∀ i < n, ¬ InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) (a + BitVec.ofNat 64 i)) :
    Apart (stackBelow m 40) 48 a n := by
  have hf := stackBelow_toNat (m0 := m) (show 40 ≤ (rspOf m).toNat by have := hst.1; omega)
  unfold Apart
  rw [hf]
  by_contra hc
  let i := if (rspOf m).toNat - 40 ≤ a.toNat then 0 else (rspOf m).toNat - 40 - a.toNat
  have hi : i < n := by simp only [i]; split <;> omega
  have := hst.1
  refine h i hi ((inStack_iff hst).mpr ?_)
  rw [toNat_add_ofNat _ _ (by omega)]
  simp only [i]
  split <;> omega

/-- A word of the environment. -/
theorem word_in [Kraken.Labels] {data e v : BitVec 64} {P : BitVec 64 → Prop} (hR : ∀ q, GPowersR data e v q → P q)
    {a : BitVec 64} (ha : a ∈ gPowersWords data e v) : ∀ i < 8, P (a + BitVec.ofNat 64 i) :=
  fun _ hi ↦ hR _ (.inl ⟨a, ha, ProverAsm.Runtime.inRange_ofNat hi (by decide)⟩)

theorem gLo_mono (n : Nat) {s t : Nat} (h : s ≤ t) : gLo n s ≤ gLo n t := by
  simp only [gLo]
  omega

/-- The claim's chunks are its write set. -/
theorem chunks_in {base : BitVec 64} {n : Nat} (hb : base.toNat + 8 * n < 2 ^ 64) {c : ProverAsm.Runtime.Claim} {i : Nat}
    (h1 : 8 * gLo n c.start ≤ i) (h2 : i < 8 * gLo n c.stop) :
    ProverAsm.Runtime.gPowersW base n c (base + BitVec.ofNat 64 i) := by
  have hn : gLo n c.stop ≤ n := Nat.min_le_left _ _
  unfold ProverAsm.Runtime.gPowersW InTasks
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨h1, h2⟩

variable [h : Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-! ## The loop -/

/-- **The task loop**: from task `t`'s head, the epilogue (`L25`) with the tasks to `stop`
written. -/
theorem loop (hp : Placed Closure0Closure0.code k) (hs : SeedSpec k Rd Wr) {m : MachineData}
    {data e v base : BitVec 64} {n start stop : Nat} {d1 : DataMem}
    (hrdx : reg m .rdx = BitVec.ofNat 64 stop) (hstop : stop ≤ (n + 4096 - 1) / 4096)
    (hn64 : base.toNat + 8 * n < 2 ^ 64)
    (hv : WordAt d1 (e + 8#64) 8 v.toNat) (hb : WordAt d1 v 8 base.toNat)
    (hw : WordAt d1 (v + 8#64) 8 4096) (hn : WordAt d1 (v + 16#64) 8 n)
    (hwb : ∀ a ∈ [e + 8#64, v, v + 8#64, v + 16#64], ∀ i < 8,
      ¬ InRange base (8 * n) (a + BitVec.ofNat 64 i))
    (hev : (e + 8#64).toNat + 8 ≤ 2 ^ 64) (hvw : v.toNat + 24 ≤ 2 ^ 64)
    (hmap : Mapped d1 base (8 * n)) (hR : ∀ q, GPowersR data e v q → Rd q)
    (hWo : ∀ i, 8 * gLo n start ≤ i → i < 8 * gLo n stop → Rd (base + BitVec.ofNat 64 i) ∧ Wr (base + BitVec.ofNat 64 i)) :
    ∀ j t (st : MachineState), t + j = stop → start ≤ t → 0 < j →
      st.pc = Host.addrOf (k + b4Offset) → LoopAt m e base n start d1 t st.data →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b28Offset) ∧
        rspOf st'.data = stackBelow m 40 ∧ reg st'.data .rbp = reg m .rbp ∧
        reg st'.data .r13 = reg m .r13 ∧ st'.data.df = m.df ∧
        ∀ q, st'.data.dmem.get? q =
          if InTasks base n start stop q then some (gByte gWord base q) else d1.get? q) st
  | 0, _, _, _, _, hj, _, _ => absurd hj (Nat.lt_irrefl 0)
  | j + 1, t, st, htj, hst, _, hpc, ⟨hrsi, hrcx, hr8, hr9, hrsp, hrbp, hr13, hc, hdf, hmem⟩ => by
    have hS := scalarAt_strip (h := h) hp
    have hA : ∀ i, @Host.addrOf (stripZmmsDfHost h) i = Host.addrOf i := addrOf_stripZmmsDfHost h
    -- Memory outside the buffer is `d1`'s.
    have hout : ∀ q, ¬ InRange base (8 * n) q → st.data.dmem.get? q = d1.get? q := fun q hq ↦ by
      rw [hmem q, ite_eq_right fun h ↦ hq (inTasks_buf h)]
    have hword : ∀ {a : BitVec 64} {x : Nat}, a ∈ [e + 8#64, v, v + 8#64, v + 16#64] →
        WordAt d1 a 8 x → WordAt st.data.dmem a 8 x := fun ha hx ↦
      hx.of_agree fun i hi ↦ hout _ (hwb _ ha i hi)
    have hmap' : Mapped st.data.dmem base (8 * n) := fun i hi ↦ by
      rw [hmem]
      split
      · rfl
      · exact hmap i hi
    refine Eventually.bindR (task_spec hp hs hpc hr8 hrsi hr9 hc (hword (by simp) hv)
      (hword (by simp) hb) (hword (by simp) hw) (hword (by simp) hn) hev hvw hn64 (by omega) hmap'
      (word_in hR (by simp [gPowersWords]))
      (words3 (word_in hR (by simp [gPowersWords])) (word_in hR (by simp [gPowersWords])) (word_in hR (by simp [gPowersWords])))
      fun i h1 h2 ↦ hWo i (by have := gLo_mono n hst; omega) (by have := gLo_mono n (show t + 1 ≤ stop by omega); omega))
      fun st1 ⟨hpc1, hk1, hc1, hdf1, hmem1⟩ ↦ ?_
    refine Eventually.bindR (Eventually.lift_stripZmmsDfAcc (@next_spec (stripZmmsDfHost h) k Rd Wr hS st1
      (by rw [hA]; exact hpc1))) fun st2 ⟨⟨hrsi2, hpc2, hk2, hd2⟩, hz2, hdf2⟩ ↦ ?_
    have hk : ∀ r ∈ [Reg64.rcx, .r8, .r9, .rbp, .r13, .rsp], reg st2.data r = reg st.data r :=
      fun r hr ↦ (hk2 r (by revert hr; cases r <;> simp)).trans
        (hk1 r (by revert hr; cases r <;> simp [taskKept]))
    have hrsi2' : reg st2.data .rsi = BitVec.ofNat 64 (t + 1) := by
      rw [hrsi2, hk1 .rsi (by simp [taskKept]), hrsi, BitVec.ofNat_add]
    have hmem2 : ∀ q, st2.data.dmem.get? q =
        if InTasks base n start (t + 1) q then some (gByte gWord base q) else d1.get? q := by
      intro q
      rw [hd2, hmem1, hmem]
      by_cases h1 : InTasks base n t (t + 1) q
      · rw [ite_eq_left h1, ite_eq_left ((inTasks_succ hst).mp (Or.inl h1))]
      · rw [ite_eq_right h1]
        by_cases h2 : InTasks base n start t q
        · rw [ite_eq_left h2, ite_eq_left ((inTasks_succ hst).mp (Or.inr h2))]
        · rw [ite_eq_right h2, ite_eq_right fun h ↦ ((inTasks_succ hst).mpr h).elim h1 h2]
    have hstop64 : stop < 2 ^ 64 := by omega
    have heq : (reg st1.data .rsi + 1#64 = reg st1.data .rcx) ↔ j = 0 := by
      rw [hk1 .rsi (by simp [taskKept]), hk1 .rcx (by simp [taskKept]), hrsi, hrcx, hrdx,
        show BitVec.ofNat 64 t + 1#64 = BitVec.ofNat 64 (t + 1) by rw [BitVec.ofNat_add]]
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        omega
      · intro h
        congr 1
        omega
    simp only [hA] at hpc2
    by_cases hj : j = 0
    · subst hj
      rw [ite_eq_left (heq.mpr rfl)] at hpc2
      refine .done _ ⟨hpc2, ?_, ?_, ?_, by rw [hdf2, hdf1, hdf], ?_⟩
      · exact (hk .rsp (by simp)).trans hrsp
      · exact (hk .rbp (by simp)).trans hrbp
      · exact (hk .r13 (by simp)).trans hr13
      · rw [show stop = t + 1 by omega]
        exact hmem2
    · rw [ite_eq_right (fun h ↦ hj (heq.mp h))] at hpc2
      exact loop hp hs hrdx hstop hn64 hv hb hw hn hwb hev hvw hmap hR hWo j (t + 1) st2 (by omega)
        (by omega) (by omega) hpc2
        ⟨hrsi2', (hk .rcx (by simp)).trans hrcx, (hk .r8 (by simp)).trans hr8,
          (hk .r9 (by simp)).trans hr9, (hk .rsp (by simp)).trans hrsp,
          (hk .rbp (by simp)).trans hrbp, (hk .r13 (by simp)).trans hr13,
          by rw [hz2]; exact hc1, by rw [hdf2, hdf1, hdf], hmem2⟩


/-! ## A claim -/

/-- **The trampoline on a claim** `c` of `g_powers`'s job, the job's invariant given by its facts:
the claim's tasks written, every other byte the same outside the scratch stack, the return to
`retOf m` with RSP 8 above, the callee-saved registers and the direction flag kept. -/
theorem trampoline_run (hp : Placed Closure0Closure0.code k) (hv : VmovSpec k Rd Wr) (hs : SeedSpec k Rd Wr)
    {S : Nat} (hS : 40 ≤ S) {data e v base : BitVec 64} {n : Nat} {c : ProverAsm.Runtime.Claim}
    (hc : c.start < c.stop) (hcn : c.stop ≤ (n + 4096 - 1) / 4096) {m : MachineData}
    (hrdi : reg m .rdi = data) (hrsi : (reg m .rsi).toNat = c.start)
    (hrdx : (reg m .rdx).toNat = c.stop) (hst : StackOk m S)
    (hJ : ∀ p, InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) p → ¬ GPowersJ data e v base n p)
    (h0 : WordAt m.dmem data 8 e.toNat) (h1 : WordAt m.dmem (e + 8#64) 8 v.toNat)
    (h2 : WordAt m.dmem v 8 base.toNat) (h3 : WordAt m.dmem (v + 8#64) 8 4096)
    (h4 : WordAt m.dmem (v + 16#64) 8 n) (hvw : v.toNat + 24 ≤ 2 ^ 64)
    (hbm : Mapped m.dmem base (8 * n)) (hb64 : base.toNat + 8 * n < 2 ^ 64)
    (hconst : WordAt m.dmem (addrOf gPowersConst) 16 gPowersConstWord)
    (hca : (addrOf gPowersConst).toNat % 16 = 0)
    (hwords : ∀ a ∈ gPowersWords data e v, a.toNat + 8 ≤ 2 ^ 64 ∧
      ∀ i < 8, ¬ InRange base (8 * n) (a + BitVec.ofNat 64 i))
    (hR : ∀ q, GPowersR data e v q → Rd q)
    (hWo : ∀ i, 8 * gLo n c.start ≤ i → i < 8 * gLo n c.stop → Rd (base + BitVec.ofNat 64 i) ∧ Wr (base + BitVec.ofNat 64 i))
    (hfr : ∀ i < 48, Rd (stackBelow m 40 + BitVec.ofNat 64 i) ∧ Wr (stackBelow m 40 + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      SameOutside (gPowersEff gWord base n c m.dmem) st.data.dmem (scratch m S) ∧
      Saved m st.data ∧ st.data.df = m.df)
      ⟨m, Kraken.label! ProverAsm.Runtime.gPowersTrampoline⟩ := by
  have hS' := scalarAt_strip (h := h) hp
  have hA : ∀ i, @Host.addrOf (stripZmmsDfHost h) i = Host.addrOf i := addrOf_stripZmmsDfHost h
  have hentry : Kraken.label! ProverAsm.Runtime.gPowersTrampoline = Host.addrOf (k + b0Offset) :=
    hp.label entry_at
  rw [hentry]
  have hst40 := stackOk_mono hst hS
  have hr40 : 40 ≤ (rspOf m).toNat := by have := hst.1; omega
  -- What lies in the stack is none of the job's bytes.
  have hnotJ : ∀ p, GPowersJ data e v base n p →
      ¬ InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) p := fun p hj hin ↦ hJ p hin hj
  have hin8 : ∀ (a : BitVec 64) (N i : Nat), i < N → InRange a N (a + BitVec.ofNat 64 i) :=
    fun a N i hi ↦ by
      rw [InRange, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega
  have hwJ : ∀ a ∈ gPowersWords data e v, ∀ i < 8,
      ¬ InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) (a + BitVec.ofNat 64 i) :=
    fun a ha i hi ↦ hnotJ _ (Or.inr (Or.inl ⟨a, ha, hin8 a 8 i hi⟩))
  have hframe : ∀ q, InRange (stackBelow m 40) 40 q →
      InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) q := fun q hq ↦ by
    rw [inFrame_iff hr40] at hq
    rw [inStack_iff hst]
    omega
  have hstackBuf : ∀ q, InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) q →
      ¬ InRange base (8 * n) q := fun q hq hb ↦ hJ q hq (Or.inl hb)
  have hmemW : ∀ {a : BitVec 64}, a ∈ gPowersWords data e v → a.toNat + 8 ≤ 2 ^ 64 :=
    fun ha ↦ (hwords _ ha).1
  -- The prologue.
  have hpro := Eventually.lift_stripZmmsDfAcc (@prologue_spec (stripZmmsDfHost h) k Rd Wr hS' m data e hst40
    hrdi h0 (hmemW (by simp [gPowersWords]))
    (apart_frame hst hS (by decide) (hmemW (by simp [gPowersWords]))
      (hwJ data (by simp [gPowersWords])))
    (by rw [hrsi, hrdx]; exact hc) (word_in hR (by simp [gPowersWords])) hfr)
  simp only [hA] at hpro
  refine Eventually.bindR hpro fun st1 ⟨⟨hpc1, hrax1, hrcx1, hr81, hr91, hrsp1, hk1, hso1, hkept1,
    hsv1⟩, hz1, hdf1⟩ ↦ ?_
  let d1 := st1.data.dmem
  -- Bytes outside the frame are `m`'s.
  have hagree : ∀ q, ¬ InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) q → d1.get? q = m.dmem.get? q :=
    fun q hq ↦ hso1 q fun h ↦ hq (hframe q h)
  have hword : ∀ {a : BitVec 64} {x : Nat}, a ∈ gPowersWords data e v → WordAt m.dmem a 8 x →
      WordAt d1 a 8 x := fun ha hx ↦ hx.of_agree fun i hi ↦ hagree _ (hwJ _ ha i hi)
  -- `b1`'s vector moves.
  have hconst1 : WordAt d1 (addrOf gPowersConst) 16 gPowersConstWord :=
    hconst.of_agree fun i hi ↦ hagree _ (hnotJ _ (Or.inr (Or.inr (hin8 _ 16 i hi))))
  refine Eventually.bindR (hv st1 hpc1 hrax1 hconst1 hca fun i hi ↦ hR _ (.inr (hin8 _ 16 i hi))) fun st2 ⟨hpc2, hreg2, hd2, hdf2, hc2⟩ ↦ ?_
  have hjump := Eventually.lift_stripZmmsDfAcc (@jump_spec (stripZmmsDfHost h) k Rd Wr hS' st2
    (by rw [hA]; exact hpc2))
  simp only [hA] at hjump
  refine Eventually.bindR hjump fun st3 ⟨⟨hpc3, hreg3, hd3⟩, hz3, hdf3⟩ ↦ ?_
  have hr3 : ∀ r, reg st3.data r = reg st1.data r := fun r ↦ (hreg3 r).trans (hreg2 r)
  have hrdx' : reg m .rdx = BitVec.ofNat 64 c.stop := by
    rw [← hrdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- The task loop.
  have hloop := loop (d1 := d1) (start := c.start) hp hs hrdx' hcn hb64
    (hword (by simp [gPowersWords]) h1) (hword (by simp [gPowersWords]) h2)
    (hword (by simp [gPowersWords]) h3) (hword (by simp [gPowersWords]) h4)
    (fun a ha i hi ↦ (hwords a (by simp only [gPowersWords]; simp at ha ⊢; tauto)).2 i hi)
    (hmemW (by simp [gPowersWords])) hvw (fun i hi ↦ hkept1 _ (hbm i hi)) hR hWo
    (c.stop - c.start) c.start st3 (by omega) le_rfl (by omega) hpc3
    ⟨by rw [hr3, hk1 .rsi (by simp), ← hrsi, BitVec.ofNat_toNat, BitVec.setWidth_eq],
      by rw [hr3, hrcx1], by rw [hr3, hr81], by rw [hr3, hr91],
      by show reg st3.data .rsp = _; rw [hr3]; exact hrsp1,
      by rw [hr3, hk1 .rbp (by simp)], by rw [hr3, hk1 .r13 (by simp)],
      by rw [hz3]; exact hc2, by rw [hdf3, hdf2, hdf1],
      fun q ↦ by rw [ite_eq_right not_inTasks_self, hd3, hd2]⟩
  refine Eventually.bindR hloop fun st4 ⟨hpc4, hrsp4, hrbp4, hr134, hdf4, hmem4⟩ ↦ ?_
  -- The epilogue.
  have hout4 : ∀ q, ¬ InRange base (8 * n) q → st4.data.dmem.get? q = d1.get? q := fun q hq ↦ by
    rw [hmem4 q, ite_eq_right fun h ↦ hq (inTasks_buf h)]
  have hsv4 : Saves m st4.data.dmem := by
    have hslot : ∀ (o : Nat) (x : Nat), o + 8 ≤ 40 →
        WordAt d1 (stackBelow m 40 + BitVec.ofNat 64 o) 8 x →
        WordAt st4.data.dmem (stackBelow m 40 + BitVec.ofNat 64 o) 8 x := fun o x ho hx ↦
      hx.of_agree fun i hi ↦ hout4 _ (hstackBuf _ (hframe _ (by
        rw [inFrame_iff hr40, BitVec.add_assoc, ← BitVec.ofNat_add,
          toNat_add_ofNat _ _ (by have := stackBelow_toNat (m0 := m) hr40; omega),
          stackBelow_toNat hr40]
        omega)))
    exact ⟨hslot 8 _ (by decide) hsv1.1, hslot 16 _ (by decide) hsv1.2.1,
      hslot 24 _ (by decide) hsv1.2.2.1, hslot 32 _ (by decide) hsv1.2.2.2⟩
  have hret4 : ∀ j < 8, st4.data.dmem.get? (rspOf m + BitVec.ofNat 64 j) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 j) := fun j hj ↦ by
    have hin : InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) (rspOf m + BitVec.ofNat 64 j) := by
      rw [inStack_iff hst, toNat_add_ofNat _ _ (by have := hst.2.1; omega)]
      have := hst.1
      omega
    rw [hout4 _ (hstackBuf _ hin), hso1 _ fun h ↦ by
      rw [inFrame_iff hr40, toNat_add_ofNat _ _ (by have := hst.2.1; omega)] at h
      omega]
  have hmap4 : Mapped st4.data.dmem (stackBelow m 40) 48 := fun i hi ↦ by
    rw [hmem4]
    split
    · rfl
    · exact hkept1 _ (hst40.2.2 i hi)
  have hepi := Eventually.lift_stripZmmsDfAcc (@epilogue_spec (stripZmmsDfHost h) k Rd Wr hS' m hst40 st4
    (by rw [hA]; exact hpc4) hrsp4 hsv4 hmap4 hret4 hfr)
  refine hepi.monoR fun st5 ⟨⟨hpc5, hrsp5, hd5, hk5, hk5'⟩, _, hdf5⟩ ↦
    ⟨hpc5, hrsp5, fun q hq ↦ ?_, ⟨fun r hr ↦ ?_, fun q hq ↦ ?_⟩, by rw [hdf5, hdf4]⟩
  · -- Memory: the claim's effect outside the scratch stack.
    rw [hd5, hmem4, ProverAsm.Runtime.get?_gPowersEff gWord hb64]
    split
    · rfl
    · refine hso1 q fun h ↦ hq ?_
      rw [inFrame_iff hr40] at h
      show InRange (rspOf m - BitVec.ofNat 64 S) S q
      have hs := stackBelow_toNat (m0 := m) (F := S) hst.1
      rw [stackBelow] at hs
      rw [inRange_iff (by rw [hs]; have := hst.1; omega), hs]
      omega
  · -- The callee-saved registers.
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact hk5 .rbx (by simp)
    · exact (hk5' .rbp (by simp)).trans hrbp4
    · exact hk5 .r12 (by simp)
    · exact (hk5' .r13 (by simp)).trans hr134
    · exact hk5 .r14 (by simp)
    · exact hk5 .r15 (by simp)
  · -- Mapped memory stays mapped.
    rw [hd5, hmem4]
    split
    · rfl
    · exact hkept1 q hq


/-- **`g_powers`'s trampoline is a confined walk**: placed at `k`, with a stack of `S ≥ 40` bytes, its code reads only
`GPowersR`, the claim's chunks and its stack, and writes only the chunks and its stack; it returns with the claim's tasks run. -/
theorem gPowers_run (hp : Placed Closure0Closure0.code k) (rt : ProverAsm.Runtime.Runtime) {S T : Nat} (hS : 40 ≤ S)
    (data vt e v base : BitVec 64) (n : Nat) (cell : BitVec 64) (stop : MachineState → Prop) :
    ProverAsm.Runtime.ClaimRunIn rt S T (ProverAsm.Runtime.gPowersJob data vt n) cell (GPowersInv data e v base n)
      (GPowersJ data e v base n) (gPowersEff gWord base n) (ProverAsm.Runtime.gPowersW base n) (fun _ ↦ GPowersR data e v) stop := by
  intro c ⟨hc, hcn, _⟩ m ⟨hrdi, hrsi, hrdx, hst, _, hJ, _, hinv, _, hdf⟩ _
  obtain ⟨h0, h1, h2, h3, h4, hvw, hbm, hb64, hconst, hca, hwords, -⟩ := hinv
  refine Eventually.of_imp (fun _ _ h ↦ Or.inl (step1Acc_iff.mp h)) ?_
  refine (trampoline_run hp (vmov_spec hp) (seed_spec hp) hS hc hcn hrdi hrsi hrdx hst hJ h0 h1 h2 h3 h4 hvw hbm hb64
    hconst hca hwords (fun _ h ↦ .inl h) (fun i h1 h2 ↦ ?_) (fun i hi ↦ ?_)).monoR
    fun st ⟨h1, h2, h3, h4, h5⟩ ↦ .inl ⟨h1, h2, h3, h4, h5.trans hdf⟩
  · exact ⟨.inr (.inl (chunks_in hb64 h1 h2)), .inl (chunks_in hb64 h1 h2)⟩
  · have h := ProverAsm.Runtime.frame_scratchRet hst hS (show 48 ≤ 40 + 8 by decide) i hi
    exact ⟨.inr (.inr h), .inr h⟩

/-- **`g_powers`'s trampoline meets the job's contract**: placed at `k`, with a stack of `S ≥ 40`
bytes (its five pushes), on every claim
of `g_powers`'s job its effect is the claim's tasks, the words `gWord j` (`gPowersEff gWord`). It
needs no readiness of the claims: it holds for every `Ready`. It writes only the buffer and its
stack, off the runtime's state (`OffRt`), so the runtime's state and the workers' scratches stay
as they were (`RtStep` to `σ` and `lines`). -/
theorem gPowersTrampoline_spec (hp : Placed Closure0Closure0.code k)
    (rt : ProverAsm.Runtime.Runtime) {S T : Nat} (tbs : Nat → BitVec 64) (off : Nat) (hS : 40 ≤ S)
    (data vt e v base : BitVec 64) (n : Nat) (cell : BitVec 64)
    (Ready : ProverAsm.Runtime.Claim → DataMem → Prop) :
    ProverAsm.Runtime.JobSpec rt S T tbs off (ProverAsm.Runtime.gPowersJob data vt n) cell
      (GPowersInv data e v base n) (GPowersJ data e v base n) Ready (gPowersEff gWord base n) Eq (fun _ ↦ []) := by
  intro _ c ⟨hc, hcn, _⟩ σ lines m ⟨⟨hrdi, hrsi, hrdx, hst, _, hJ, _, hinv, _, hdf⟩, _, hrt, htls, hoff⟩
  obtain ⟨h0, h1, h2, h3, h4, hvw, hbm, hb64, hconst, hca, hwords, -⟩ := hinv
  refine (trampoline_run (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) hp (vmov_spec hp) (seed_spec hp) hS hc hcn hrdi hrsi hrdx
    hst hJ h0 h1 h2 h3 h4 hvw hbm hb64 hconst hca hwords (fun _ _ ↦ trivial) (fun _ _ _ ↦ ⟨trivial, trivial⟩)
    fun _ _ ↦ ⟨trivial, trivial⟩).step1.mono fun st ⟨hpc, hrsp, hso, hsv, hdf'⟩ ↦
      Or.inl ⟨hpc, hrsp, σ, lines, ⟨⟨_, rfl, fun p hp ↦ hso p fun h ↦ hp (Or.inl h)⟩, ⟨hsv.1, fun q _ ↦ hsv.2 q⟩,
        hdf'.trans hdf, ?_⟩, ?_⟩
  -- The hole: memory changed only in the buffer and the stack, both mapped.
  · refine ProverAsm.Runtime.HoleKept.of_sameOutside (R := fun p ↦ scratch m S p ∨ InRange base (8 * n) p)
      (fun p hp ↦ ?_)
      fun p hp ↦ hp.elim (hst.isSome_of_scratch le_rfl) hbm.isSome_of_inRange
    rw [hso p fun h ↦ hp (.inl h), ProverAsm.Runtime.get?_gPowersEff gWord hb64,
      ite_eq_right fun h ↦ hp (.inr (inTasks_buf h))]
  -- Memory changed only in the job's bytes and the stack.
  have hW : SameOutside m.dmem st.data.dmem
      (fun p ↦ GPowersJ data e v base n p ∨ ProverAsm.Runtime.scratchRet m S p) := fun p hp ↦ by
    rw [hso p fun h ↦ hp (Or.inr (by
      simp only [scratch, ProverAsm.Runtime.scratchRet, InRange] at h ⊢; omega)),
      ProverAsm.Runtime.get?_gPowersEff gWord hb64,
      ite_eq_right fun h ↦ hp (Or.inl (Or.inl (inTasks_buf h)))]
  exact ⟨ProverX64V3Clmul.Runtime.rtStep_of_offRt hrt htls hsv.2 hW hoff,
    fun _ h ↦ (nomatch h)⟩

end

#guard_axioms gPowersTrampoline_spec
#guard_axioms gPowers_run

end ProverX64V3Clmul.Pool.GPowers
