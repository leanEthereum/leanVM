module

public import ProverX64V3Clmul.Pool.Fixups.ExecTask
public import ProverX64V3Clmul.Pool.Fixups.Panic
public import ProverX64V3Clmul.Pool.FillEq.Head

/-!
# A task's head (x86-64)

`task_head`: from a task's head (`L2`, directive `19`) at task `t` below the task count
`⌈L / w⌉`, the machine reaches the chunk's first segment's head (`L9`, `59`) with R13 the chunk's
first output `base + 584·w·t` and RAX its end `base + 584·min (w·(t + 1)) L`, memory, RBX, RCX,
RSI and R12 kept; or a panic (`w = 0`).

The run: `wTask` (the view's width and length), the 64- or 32-bit `div` (`step_div`, the
environment's variables the quotient and the remainder of `L` by `w`), then `wT64` or `wT32`, whose
leaves but the segment's head contradict `t < ⌈L / w⌉` (the task at or past the count, or an empty
chunk).
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02
open ProverX64V3Clmul.Pool.FillEq (cnt_apply shr_or_eq_zero mul_apply len_apply div32_apply
  div64_apply)
open ProverX64V3Clmul.Pool.GPowers (ult_ofNat)
open ProverAsm.Runtime (EnvIn walk_thenIn WordAt AtStop FixupsLayout FinishFixupsEnvAt chunkLo chunkHi)

public section

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-- A directive of the placed code is an infix of the program at its index. -/
theorem infix_at (hp : Placed Execute.ExecuteRunClosure02.code k) {j : Nat} {d : Directive}
    (hj : Execute.ExecuteRunClosure02.code[j]? = some d) : [d].IsInfixAt Host.prog (k + j) := by
  rw [List.isInfixAt_iff_getElem?]
  intro i hi
  have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
  subst hi0
  obtain ⟨hjl, hd⟩ := List.getElem?_eq_some_iff.mp hj
  have := (List.isInfixAt_iff_getElem?.mp hp.1) j hjl
  rw [hd] at this
  exact this

omit [Host] in
/-- The `n` bytes from `a`, none the last address and each outside the frame, and mapped: a region
of a walk. -/
theorem region_of {m : MachineData} {d : DataMem} (hnf : NoWrap (stackBelow m 208) 216)
    {a : BitVec 64} {n : Nat} (hn : 0 < n) (hm : Mapped d a n)
    (h : ∀ i < n, (a + BitVec.ofNat 64 i).toNat + 1 < 2 ^ 64 ∧
      ¬ InFrame m (a + BitVec.ofNat 64 i)) :
    Mapped d a n ∧ NoWrap a n ∧ Apart (stackBelow m 208) 216 a n :=
  ⟨hm, noWrap_of_low fun i hi ↦ (h i hi).1,
    apart_of_bytes hnf (by decide) hn fun i hi ↦ (h i hi).2⟩

/-- What a task's head leaves at the chunk's first segment. -/
structure HeadOut (F : FixupsLayout) (t : Nat) (st st' : MachineData) : Prop where
  mem : st'.dmem = st.dmem
  rsp : rspOf st' = rspOf st
  regs : ∀ r ∈ [Reg64.rbx, .rcx, .rsi, .r12], reg st' r = reg st r
  df : st'.df = st.df
  rax : reg st' .rax = F.base + BitVec.ofNat 64 (584 * chunkHi F.w F.L t)
  r13 : reg st' .r13 = F.base + BitVec.ofNat 64 (584 * chunkLo F.w t)

/-- After the `div`: the walk's leaves but the segment's head contradict the facts `hcGe` and
`hcEmpty`; at the segment's head, `HeadOut`. -/
theorem after_div (hp : Placed Execute.ExecuteRunClosure02.code k) {j : Nat} {S : SState}
    {S0 S1 S2 S3 S4 : SState}
    (hw : run Execute.ExecuteRunClosure02.code (jumpTable Execute.ExecuteRunClosure02.code) cuts j
      S = some
      [⟨[(cLast, true), (cGe, true)], S0, .ret (.load 0 208 8)⟩,
       ⟨[(cLast, false), (cGe, true)], S1, .at 19⟩,
       ⟨[(cLast, true), (cEmpty, true), (cGe, false)], S2, .ret (.load 0 208 8)⟩,
       ⟨[(cLast, false), (cEmpty, true), (cGe, false)], S3, .at 19⟩,
       ⟨[(cEmpty, false), (cGe, false)], S4, .at 59⟩])
    (h4 : S4.reg .rsp = some (.ptr 0 8) ∧ S4.reg .rax = some segHi ∧
      S4.reg .r13 = some segLo ∧ S4.reg .r12 = some (.ptr 1 (-8)) ∧
      keepsAll S4 [.rbx, .rcx, .rsi] = true ∧ S4.mem = [])
    {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vars : Nat → BitVec 64}
    {st : MachineData} (hwf : (fenv m st rs ro vars).WFRo) (hin : EnvIn Rd Wr (fenv m st rs ro vars))
    (hcGe : cGe.eval (fenv m st rs ro vars) = false)
    (hcEmpty : cEmpty.eval (fenv m st rs ro vars) = false)
    {F : FixupsLayout} {t : Nat} (hrsp : rspOf st = stackBelow m 200)
    (hr12 : (Sym.ptr 1 (-8)).eval (fenv m st rs ro vars) = reg st .r12)
    (hlo : segLo.eval (fenv m st rs ro vars) = F.base + BitVec.ofNat 64 (584 * chunkLo F.w t))
    (hhi : segHi.eval (fenv m st rs ro vars) = F.base + BitVec.ofNat 64 (584 * chunkHi F.w F.L t))
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + j)) (hm : Match (fenv m st rs ro vars) S s.data) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ AtStop st' ∨
      (st'.pc = Host.addrOf (k + 59) ∧ HeadOut F t st st'.data)) s := by
  obtain ⟨hrsp4, hrax4, hr134, hr124, hk4, hmem4⟩ := h4
  refine walk_thenIn hp hw hwf hin (by simp [AllOf, Stop.RetOk]) hpc hm
    ⟨fun _ ⟨_, hc, _⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ ?_,
      fun _ ⟨_, hc, _⟩ ↦ ?_, fun s' ⟨hm', _, hpc'⟩ ↦ ?_, trivial⟩
  · exact absurd (hc.2.1.symm.trans hcGe) (by decide)
  · exact absurd (hc.2.1.symm.trans hcGe) (by decide)
  · exact absurd (hc.2.1.symm.trans hcEmpty) (by decide)
  · exact absurd (hc.2.1.symm.trans hcEmpty) (by decide)
  · refine .done _ (.inr ⟨hpc', ⟨hm'.dmem_eq_ro hwf hmem4, (leaf_rsp hm' hrsp4).trans hrsp.symm,
      fun r hr ↦ ?_, hm'.df, (hm'.regs .rax _ hrax4).trans hhi, (hm'.regs .r13 _ hr134).trans hlo⟩⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk4 (by simp)
    · exact reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk4 (by simp)
    · exact reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk4 (by simp)
    · exact (hm'.regs .r12 _ hr124).trans hr12

/-- **A task's head**: at the chunk's first segment's head, or a panic. -/
theorem task_head (hp : Placed Execute.ExecuteRunClosure02.code k) {m : MachineData} {F : FixupsLayout} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 19)) (hrsp : rspOf st.data = stackBelow m 200)
    (hf : Mapped st.data.dmem (stackBelow m 208) 216) (hnf : NoWrap (stackBelow m 208) 216)
    (hfr : FrameIn Rd Wr m) (hRd : ∀ a, (a = F.e + 8#64 ∨ a = F.v ∨ a = F.v + 8#64 ∨ a = F.v + 16#64) →
      ∀ i < 8, Rd (a + BitVec.ofNat 64 i))
    (henv : FinishFixupsEnvAt F st.data.dmem)
    (hR : ∀ a, (a = F.e + 8#64 ∨ a = F.v ∨ a = F.v + 8#64 ∨ a = F.v + 16#64) → ∀ i < 8,
      (a + BitVec.ofNat 64 i).toNat + 1 < 2 ^ 64 ∧ ¬ InFrame m (a + BitVec.ofNat 64 i))
    (hL : F.base.toNat + 584 * F.L < 2 ^ 64)
    (hr12 : reg st.data .r12 = F.e) {t : Nat} (hrsi : reg st.data .rsi = BitVec.ofNat 64 t)
    (ht : t < (F.L + F.w - 1) / F.w) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ AtStop st' ∨
      (st'.pc = Host.addrOf (k + 59) ∧ HeadOut F t st.data st'.data)) st := by
  have hw0 : 0 < F.w := by
    rcases Nat.eq_zero_or_pos F.w with h | h
    · simp [h] at ht
    · exact h
  obtain ⟨w', hw'⟩ : ∃ w', F.w = w' + 1 := ⟨F.w - 1, by omega⟩
  have hwL : F.w * t < F.L := by
    by_contra hc
    have h1 : (F.L + F.w - 1) / F.w < t + 1 := by
      rw [Nat.div_lt_iff_lt_mul hw0, Nat.succ_mul, Nat.mul_comm t]
      omega
    omega
  have hnL : (F.L + F.w - 1) / F.w ≤ F.L := by
    apply Nat.div_le_of_le_mul
    rw [hw', Nat.succ_mul]
    have : w' * 1 ≤ w' * F.L := Nat.mul_le_mul_left w' (by omega)
    omega
  have hL64 : F.L < 2 ^ 64 := by omega
  have hw64 : F.w < 2 ^ 64 := by
    have := wordAt_lt henv.width; omega
  have ht64 : t < 2 ^ 64 := by omega
  -- The environment: the view's address (region 1, at `e + 8`) and the view (region 2).
  have hmap24 : Mapped st.data.dmem F.v 24 := fun i hi ↦ by
    rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24)) with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact henv.base.1 i h
    · have := henv.width.1 (i - 8) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
    · have := henv.len.1 (i - 16) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega] at this
  have hr1 := region_of hnf (by decide) henv.view.1 (hR _ (.inl rfl))
  have hr2 := region_of hnf (by decide) hmap24 fun i hi ↦ by
    rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24)) with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hR _ (.inr (.inl rfl)) i h
    · have := hR _ (.inr (.inr (.inl rfl))) (i - 8) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
    · have := hR _ (.inr (.inr (.inr rfl))) (i - 16) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega] at this
  let vars : Nat → BitVec 64 := fun j ↦
    if j = 0 then BitVec.ofNat 64 (F.L / F.w) else BitVec.ofNat 64 (F.L % F.w)
  let env := fenv m st.data [(F.e + 8#64, 8), (F.v, 24)] [1, 2] vars
  have hwf : env.WFRo := fenv_wf hf hnf (by simpa using ⟨hr1, hr2⟩)
    (.inr fun r h1 h2 ↦ by
      simp only [List.length_cons, List.length_nil] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega)
  have hin : EnvIn Rd Wr env := fenv_in hfr (fun x hx i hi ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hRd _ (.inl rfl) i hi
      · rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24)) with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hRd _ (.inr (.inl rfl)) i h
        · have := hRd _ (.inr (.inr (.inl rfl))) (i - 8) (by omega)
          rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
        · have := hRd _ (.inr (.inr (.inr rfl))) (i - 16) (by omega)
          rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega] at this)
    fun r h1 h2 ↦ by
      simp only [List.length_cons, List.length_nil] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
  have hb1 : env.base 1 = F.e + 8#64 := fenv_base (r := 0) rfl
  have hb2 : env.base 2 = F.v := fenv_base (r := 1) rfl
  have hv : env.load 1 0 8 = F.v := by
    show (Sym.load 1 0 8).eval env = _
    rw [load0_eval (by rw [hb1]; exact henv.view), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hbase : env.load 2 0 8 = F.base := by
    show (Sym.load 2 0 8).eval env = _
    rw [load0_eval (by rw [hb2]; exact henv.base), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hwv : env.load 2 8 8 = BitVec.ofNat 64 F.w := load_eval (by rw [hb2]; exact henv.width)
  have hLv : env.load 2 16 8 = BitVec.ofNat 64 F.L := load_eval (by rw [hb2]; exact henv.len)
  have hm : Match env taskS st.data :=
    match_ofMachine_ro (ro := [1, 2]) ⟨rfl, rfl, rfl, trivial⟩
      ⟨fenv_rsp hrsp, by
        show reg st.data .r12 = env.base 1 + BitVec.ofInt 64 (-8)
        rw [hb1, hr12, BitVec.add_assoc]
        exact (BitVec.add_zero _).symm, trivial⟩ trivial trivial
      ⟨by
        show env.load 1 0 8 = env.base 2 + BitVec.ofInt 64 0
        rw [hv, hb2]
        exact (BitVec.add_zero _).symm, trivial⟩
  have hcW0 : cW0.eval env = false := by
    simp only [cW0, SBool.eval, Sym.eval, hwv, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self]
    rw [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat]
    omega
  have hcHi : cHi.eval env = decide (F.L < 2 ^ 32 ∧ F.w < 2 ^ 32) := by
    simp only [cHi, SBool.eval, Sym.eval, hwv, hLv]
    exact shr_or_eq_zero hL64 hw64
  -- After the `div`: the task count, `t` below it, the chunk not empty.
  have hn : nTS.eval env = BitVec.ofNat 64 ((F.L + F.w - 1) / F.w) := by
    simp only [nTS, Sym.eval, SBool.eval]
    exact cnt_apply hL64 hw0
  have hrsiE : env.regs .rsi = BitVec.ofNat 64 t := hrsi
  have hcGe : cGe.eval env = false := by
    simp only [cGe, SBool.eval, Sym.eval, hn, hrsiE]
    rw [ult_ofNat ht64 (by omega)]
    simp [ht]
  have hlo : loS.eval env = BitVec.ofNat 64 (F.w * t) := by
    simp only [loS, Sym.eval, hwv, hrsiE]
    exact mul_apply _ _
  have hcEmpty : cEmpty.eval env = false := by
    simp only [cEmpty, SBool.eval, hlo, Sym.eval, hLv, CmpOp.apply, low_W64]
    rw [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat]
    omega
  -- The segment's head.
  have hlen : lenS.eval env = BitVec.ofNat 64 (min (F.L - F.w * t) F.w) := by
    simp only [lenS, Sym.eval, SBool.eval, hlo, hLv, hwv]
    exact len_apply hL64 hw64 hwL
  have hsegLo : segLo.eval env = F.base + BitVec.ofNat 64 (584 * chunkLo F.w t) := by
    simp only [segLo, Sym.eval, hbase, hlo]
    simp only [BinOp.apply, low_W64, ext_W64, chunkLo]
    rw [← BitVec.ofNat_mul, Nat.mul_comm (F.w * t), Nat.mul_comm F.w t]
  have hsegHi : segHi.eval env = F.base + BitVec.ofNat 64 (584 * chunkHi F.w F.L t) := by
    simp only [segHi, Sym.eval, hsegLo, hlen]
    simp only [BinOp.apply, low_W64, ext_W64, chunkLo, chunkHi]
    rw [BitVec.add_assoc, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.add_mul, Nat.one_mul]
    congr 2
    have e1 : F.w * t = t * F.w := Nat.mul_comm _ _
    omega
  have hr12' : (Sym.ptr 1 (-8)).eval env = reg st.data .r12 := by
    show env.base 1 + BitVec.ofInt 64 (-8) = _
    rw [hb1, hr12, BitVec.add_assoc]
    exact BitVec.add_zero _
  refine walk_thenIn hp wTask_eq hwf hin (by simp [AllOf, Stop.RetOk]) hpc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ (panic_spec hp (by decide) hpc1 (leaf_rsp hm1 wTask_S0)
      (leaf_frame hm1 hwf hf) hnf hfr).monoR fun _ h ↦ .inl h, fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, trivial⟩
  · -- The 32-bit `div`.
    simp only [CondsOk, AllOf, hcHi, hcW0, and_true, decide_eq_true_eq] at hc1
    obtain ⟨hL32, hw32⟩ := hc1
    obtain ⟨hrax1, hrdx1, hr91⟩ := wTask_S1
    obtain ⟨d1, pc1⟩ := st1
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hq := div32_apply F.L F.w hL32 hw32
    refine Eventually.bindR (step_divAcc (Or.inl rfl) (r := .r9) (i := 0) (j := 1)
      (infix_at hp div32_at) hm1 (by rw [hm1.regs .rdx _ hrdx1]; rfl) (by
        rw [hm1.regs .r9 _ hr91]
        show low .W32 (env.load 2 8 8) ≠ 0
        rw [hwv]
        intro h
        have := congrArg BitVec.toNat h
        simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at this
        change F.w % 2 ^ 64 % 2 ^ 32 = 0 at this
        omega)
      (by
        rw [hm1.regs .rax _ hrax1, hm1.regs .r9 _ hr91]
        show _ = udivW .W32 (UnOp.apply .trunc .W32 (env.load 2 16 8)) (env.load 2 8 8)
        rw [hLv, hwv, hq.1]; rfl)
      (by
        rw [hm1.regs .rax _ hrax1, hm1.regs .r9 _ hr91]
        show _ = umodW .W32 (UnOp.apply .trunc .W32 (env.load 2 16 8)) (env.load 2 8 8)
        rw [hLv, hwv, hq.2]; rfl)) fun s ⟨hps, hms⟩ ↦ ?_
    exact after_div hp wT32_eq wT32_S4 hwf hin hcGe hcEmpty hrsp hr12' hsegLo hsegHi hps hms
  · -- The 64-bit `div`.
    obtain ⟨hrax1, hrdx1, hr91⟩ := wTask_S2
    obtain ⟨d1, pc1⟩ := st1
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hq := div64_apply F.L F.w hL64 hw64
    refine Eventually.bindR (step_divAcc (Or.inr rfl) (r := .r9) (i := 0) (j := 1)
      (infix_at hp div64_at) hm1 (by rw [hm1.regs .rdx _ hrdx1]; rfl) (by
        rw [hm1.regs .r9 _ hr91]
        show low .W64 (env.load 2 8 8) ≠ 0
        rw [hwv, low_W64]
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        change F.w % 2 ^ 64 = 0 at this
        omega)
      (by
        rw [hm1.regs .rax _ hrax1, hm1.regs .r9 _ hr91]
        show _ = udivW .W64 (env.load 2 16 8) (env.load 2 8 8)
        rw [hLv, hwv, hq.1]; rfl)
      (by
        rw [hm1.regs .rax _ hrax1, hm1.regs .r9 _ hr91]
        show _ = umodW .W64 (env.load 2 16 8) (env.load 2 8 8)
        rw [hLv, hwv, hq.2]; rfl)) fun s ⟨hps, hms⟩ ↦ ?_
    exact after_div hp wT64_eq wT64_S4 hwf hin hcGe hcEmpty hrsp hr12' hsegLo hsegHi hps hms

end

end ProverX64V3Clmul.Pool.Fixups
