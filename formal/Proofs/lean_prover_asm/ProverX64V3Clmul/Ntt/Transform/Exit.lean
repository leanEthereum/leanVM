module

public import ProverX64V3Clmul.Ntt.Transform.Steps1
public import ProverX64V3Clmul.Ntt.Transform.Walks2

/-!
# `transform`'s returns

Two leaves return: `c1160`'s when `0 < deep_start < log_d` (the deep pass deferred, no hand-over,
`ret1160`), and `c1417`'s after the hand-over (`w1417`). Each writes the result's words (`ResW`) and
pops the frame (`exitOk`). `Call.ret_leaf`: such a leaf, from a cut whose fact's phase-memory part
gives the dispatches' facts, the sink's blocks and the window's final rows (`Call.Ends`, `PMExit`),
returns in `TransformPost` (`Call.DoneAt.post`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform (code)

set_option Elab.async false

@[expose] public section

section
variable [Host]

/-- **At cut `A`** with its fact. -/
abbrev Call.AtF (c : Call) (k : Nat) (PM : PMem) (A : Cut2) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k c.m0 fsz c.Out (c.heap A.i) A (fact c PM A.i) g st

/-- **At cut `A`** with its fact, for some ghosts. -/
def Call.Lands (c : Call) (k : Nat) (PM : PMem) (A : Cut2) (s : MachineState) : Prop :=
  ∃ g, c.AtF k PM A g s

/-- **At `c1160`'s return leaf** (`ret1160`), from `c1160` with its fact. -/
def Call.Ret1160 (c : Call) (k : Nat) (PM : PMem) (s : MachineState) : Prop :=
  ∃ g st, c.AtF k PM c1160 g st ∧ ret1160.Holds (c1160.envAt k g st.data) k s

/-- **The return** in `TransformPost`. -/
def Call.Ret (c : Call) (s : MachineState) : Prop :=
  s.pc = retOf c.m0 ∧ rspOf s.data = rspOf c.m0 + 8#64 ∧
    TransformPost c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.H c.m0 s.data

end

section
variable [Kraken.Labels]

/-- **What the dispatches did by a return**: the dispatches' facts and the job's heap, the sink called on the
plan's blocks, the window holding its final rows, the dispatcher's `IN_TASK` clear. -/
def Call.Ends (c : Call) (d : MachineData) : Prop :=
  ∃ bs σ' lines', c.DoneAt bs σ' lines' d ∧ c.HeapAt σ' lines' d ∧ Blocks c.a.firstRow c.a.windowRows c.kL bs ∧
    c.WinAt c.final d.dmem ∧ WordAt d.dmem (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0

/-- **What the returns need of the phase-memory part `PM`**: `Call.Ends` at `c1160` when the deep pass is
deferred (its return's branch), and at `c1417`. -/
structure PMExit (c : Call) (PM : PMem) : Prop where
  e1160 : ∀ g d, PM 1160 g d → c.plan.fusesRows = true → c.Ends d
  e1417 : ∀ g d, PM 1417 g d → c.Ends d

end

/-! ## A return leaf -/

section
variable [Host] {k : Nat} {c : Call} {PM : PMem}

omit [Host] in
/-- Byte `0` of a word truncated to a byte, its value modulo `256` the defer flag's byte. -/
theorem byteOf_trunc_flag {x : BitVec 64} {b : Bool} (h : x.toNat % 256 = if b then 1 else 0) :
    byteOf (UnOp.apply .trunc .W8 x) 0 = if b then 1 else 0 := by
  have e : (UnOp.apply .trunc .W8 x).toNat = x.toNat % 256 := by
    simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
    omega
  unfold byteOf
  rw [e, h]
  cases b <;> rfl

omit [Host] in
/-- The defer flag's byte, as the plan's `fusesRows`. -/
theorem flag_fuses {x : BitVec 64}
    (h : x.toNat % 256 = if 0 < c.plan.deepStart ∧ c.plan.deepStart < c.a.N then 1 else 0) :
    x.toNat % 256 = if c.plan.fusesRows then 1 else 0 := by
  rw [h]
  by_cases hf : 0 < c.plan.deepStart ∧ c.plan.deepStart < c.a.N
  · have e : c.plan.fusesRows = true := (Call.fuses_iff (c := c)).mpr hf
    simp only [hf, e, and_self, ↓reduceIte]
  · have e : c.plan.fusesRows = false := by
      cases h' : c.plan.fusesRows
      · rfl
      · exact absurd ((Call.fuses_iff (c := c)).mp h') hf
    simp only [hf, e, ↓reduceIte, Bool.false_eq_true]

/-- The dispatcher's `IN_TASK` byte is off the stack and the result. -/
theorem Pre.it_apart (hp : Pre c) :
    ¬ scratch c.m0 c.S (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) ∧
      ¬ InRange (reg c.m0 .rdi) 48 (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) := by
  obtain ⟨-, -, hRt, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, -⟩ := hp.pre
  have mI : (c.sc.tbs 0 + addrOf inTaskDtpoffLabel, 1) ∈ inlineDispatchRegions c.sc transformVtables :=
    List.mem_cons_self
  have mR : (reg c.m0 .rdi, 48) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++
      tableRegions transformTables := List.mem_append_left _ List.mem_cons_self
  have hI := (hR.1 _ (List.mem_cons_of_mem _ (List.mem_append_right _ mI))).1
  have hres := (hR.1 _ (List.mem_cons_of_mem _ (List.mem_append_left _ mR))).1
  have hap := (List.pairwise_append.mp (List.pairwise_cons.mp hR.2).2).2.2 _ mR _ mI
  have hin : InRange (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) := by
    unfold InRange
    simp
  have hnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
    have := hRt.1.2.1
    have := hRt.1.1
    have := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf c.m0) (n := c.S) hRt.1.1
    unfold NoWrap
    omega
  exact ⟨fun hs ↦ not_both_of_apart hI.2 hI.1 hnw hin (scratch_ret hs),
    fun hr ↦ not_both_of_apart hap hres.1 hI.1 hr hin⟩

/-- A byte a return writes: the frame's (scratch stack) or the result's. -/
theorem lim_res (hp : Pre c) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {i : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out (c.heap i) A P g st)
    (hr0 : A.rs[0]? = some (17, fsz + 8)) (hr4 : A.rs[4]? = some (Reg64.rdi.idx, 48)) {a : BitVec 64}
    (h : InLim (A.envAt k g st.data) limR a) : scratch c.m0 c.S a ∨ InRange (reg c.m0 .rdi) 48 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [limR, limF, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [regions_at hr0] at hb
    cases hb
    obtain ⟨hS0, hS1, -⟩ := hp.stackOk
    have hfs := hp.stack
    have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
      rw [← hA.fixed.base, BitVec.add_sub_cancel]
    have e17 : (g 17).toNat = (rspOf c.m0).toNat - fsz := by
      rw [h17]
      exact ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
    have eS : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S :=
      ProverAsm.Commit.X64.toNat_sub_ofNat hS0
    refine .inl ?_
    unfold scratch
    rw [inRange_iff (by omega), eS]
    simp only [fsz] at h1 h2 e17 hfs
    omega
  · rw [regions_at hr4, hA.fixed.regs .rdi] at hb
    cases hb
    have hnw := hA.wf.noWrap 4 _ _ (by rw [regions_at hr4, hA.fixed.regs .rdi])
    refine .inr ?_
    rw [inRange_iff hnw]
    simp only at h1 h2
    omega

/-- **A return leaf**, from cut `A` past `c842` with its fact, writing the result's words (`ResW`): with what the
dispatches did by then (`Call.Ends`), the return in `TransformPost`. -/
theorem Call.ret_leaf (hp : Pre c) {A : Cut2} {g : Nat → BitVec 64} {st s : MachineState} {S : SState}
    (hA : c.AtF k PM A g st) (hr0 : A.rs[0]? = some (17, fsz + 8))
    (hr4 : A.rs[4]? = some (Reg64.rdi.idx, 48)) (hi : 842 < A.i)
    (hm : Match (A.envAt k g st.data) S s.data)
    (hpc : s.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)))
    (hok : exitOk fsz A.toCut S (.var 16) limR = true) (hw : ResW S) (hE : c.Ends st.data) : c.Ret s := by
  obtain ⟨hpc', hrsp, hsv, -⟩ := hA.exit hm hpc hok
  have hww : writesWithin S limR = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  obtain ⟨⟨-, hB⟩, -⟩ := hA.p
  obtain ⟨bs, σ', lines', hd, hJH, hbs, hwin, hit⟩ := hE
  obtain ⟨w0, w8, w16, w24, w32, w40⟩ := hw
  let env := A.envAt k g st.data
  have hb4 : env.regions[4]? = some (reg c.m0 .rdi, 48) := by
    rw [regions_at hr4, hA.fixed.regs .rdi]
  have u : ∀ {o : Nat} {j : Nat} {n : Nat}, o + 8 ≤ 48 → (g j).toNat = n →
      (∀ t < 8, findWrite 4 (o + t) S.mem = some (.var j, t)) → UsizeAt s.data.dmem (off (reg c.m0 .rdi) o) n :=
    fun ho hj hw' ↦ hj ▸ ProverAsm.Bus.X64.Coarsen.usize_leaf hm hb4 ho hw'
  have hst := g_start hp hA
  have hso := (hm.sameOutside_within hA.wf hww).mono fun a h ↦ lim_res hp hA hr0 hr4 h
  have hit' : WordAt s.data.dmem (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 := by
    refine ProverAsm.Runtime.WordAt.of_agree hit fun i hi ↦ ?_
    obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    obtain ⟨h1, h2⟩ := hp.it_apart
    exact hso _ (by rintro (h | h) <;> contradiction)
  refine ⟨hpc', hrsp, Call.DoneAt.post hp hd hJH hbs hwin hsv ((hm.df).trans hB.b0.df) (hm.kept_ro hA.wf)
    hso ⟨?_, u (by omega) hB.b0.num w8,
      u (by omega) hst w16, u (by omega) (hB.g26 (by omega)) w24, ⟨_, u (by omega) rfl w32⟩, ?_⟩ hit'⟩
  · have := u (o := 0) (by omega) hB.b0.logd w0
    rwa [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · intro i hi'
    obtain rfl : i = 0 := by simpa using hi'
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem 4 _ 48 hb4 (40 + 0) (by omega)]
    unfold memByte
    rw [w40]
    exact congrArg some (byteOf_trunc_flag (flag_fuses (hB.g40 hi)))

/-- **`c1160`'s return**: its branch is the deferred deep pass (`0 < deep_start < log_d`). -/
theorem Call.ret1160 (hp : Pre c) (hX : PMExit c PM) {s : MachineState} (h : c.Ret1160 k PM s) : c.Ret s := by
  obtain ⟨g, st, hA, hm, hc, hpc⟩ := h
  obtain ⟨⟨-, hB⟩, hPM⟩ := hA.p
  obtain ⟨h1, h2, -⟩ := hc
  have h1' : SBool.eval (c1160.envAt k g st.data)
      (.and (.not (.cmp .ult .W64 (.var 21) (.var 26))) (.not (.cmp .eq .W64 (.var 21) (.var 26)))) = true := h1
  rw [gt_eval, decide_eq_true_eq] at h1'
  have h2' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 26) (g 26)) (BitVec.ofNat 64 0) = false := h2
  rw [ProverAsm.Commit.X64.Absorb.and_self_apply, ProverAsm.Commit.X64.Absorb.eq_apply,
    decide_eq_false_iff_not] at h2'
  have e26 : (g 26).toNat = c.plan.deepStart := hB.g26 (by decide)
  have e21 : (g 21).toNat = c.a.N := hB.b0.logd
  have hf : c.plan.fusesRows = true := (Call.fuses_iff (c := c)).mpr ⟨by
    rw [← e26]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h2'
    omega, by
    rw [← e26, ← e21]
    exact h1'⟩
  exact Call.ret_leaf hp hA rfl rfl (by decide) hm hpc w1160_ret w1160_resW (hX.e1160 _ _ hPM hf)

/-- **`c1417`'s return**, after the hand-over. -/
theorem Call.s1417 (hk : Placed code k) (hp : Pre c) (hX : PMExit c PM) {g : Nat → BitVec 64}
    {st : MachineState} (hA : c.AtF k PM c1417 g st) : Eventually (step1 Host.exe) c.Ret st :=
  At2.walk hk hA w1417 ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ ↦ .done _ (Call.ret_leaf hp hA rfl rfl (by decide) hm hpc w1417_ret w1417_resW
      (hX.e1417 _ _ hA.p.2)), trivial⟩

end

#guard_axioms Call.ret1160
#guard_axioms Call.s1417

end

end ProverX64V3Clmul.Ntt.Transform
