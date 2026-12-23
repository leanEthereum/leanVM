module

public import ProverAsm.Layout.FillJob.Keccak.ColLoop

/-!
# `KECCAK`'s fill's trampoline: the tasks, the return, the claim

`cols_step`: the column loop, from its head to the task's end. `c52_step`: at a task's end, the
next task's head, or the epilogue after the claim's last task. `c2567_exit`: the return.
`task_step`, `claim_step`, `keccak_claim`: a task, the claim's tasks, the claim from its entry.
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverX64V3Clmul.Witness.Closure0Closure2

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **At the epilogue** (`c2567`): the claim's tasks done. -/
def P2567 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FrameG x g ∧ RtC x d.dmem ∧ Done x x.cl.stop d.dmem ∧ d.df = false

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- **The column loop**, from its head to the task's end. -/
theorem cols_step (hp : Placed code k) (hx : Ok x) (hmc : MemcpySpec x.Sb) :
    ∀ n (g : Nat → BitVec 64) (st : MachineState), At2 k x.m0 48 x.Out NoH c2514 (P2514 x) g st →
      137 - (g 40).toNat ≤ n →
      Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 48 x.Out NoH c52 (P52 x) g' st' ∧ g' 26 = g 26) st
  | n, g, st, hA, hn => by
    have c40 := hA.p.2.1.1
    have next : ∀ g' st', At2 k x.m0 48 x.Out NoH c2514 (P2514 x) g' st' → g' 26 = g 26 →
        (g' 40).toNat = (g 40).toNat + 1 →
        Eventually (step1 Host.exe) (fun st' ↦ ∃ g'', At2 k x.m0 48 x.Out NoH c52 (P52 x) g'' st' ∧ g'' 26 = g 26) st' :=
      fun g' st' hA' e26 e40 ↦ by
        cases n with
        | zero => omega
        | succ n =>
          exact (cols_step hp hx hmc n g' st' hA' (by have := hA'.p.2.1.1; omega)).mono
            fun _ ⟨g'', h, e⟩ ↦ ⟨g'', h, e.trans e26⟩
    have tail : ∀ g2 st2, At2 k x.m0 48 x.Out NoH c2497 (P2497 x) g2 st2 → g2 26 = g 26 → g2 40 = g 40 →
        Eventually (step1 Host.exe) (fun st' ↦ ∃ g'', At2 k x.m0 48 x.Out NoH c52 (P52 x) g'' st' ∧ g'' 26 = g 26) st2 :=
      fun g2 st2 hA2 e26 e40 ↦ (c2497_step hp hx hmc hA2).bind fun _ ⟨g3, hA3, f26, f40⟩ ↦
        (c2507_step hp hx hA3).bind fun _ h ↦ by
          rcases h with ⟨g4, hA4, h26⟩ | ⟨g4, hA4, h26, h40⟩
          · exact .done _ ⟨g4, hA4, by rw [h26, f26, e26]⟩
          · exact next g4 _ hA4 (by rw [h26, f26, e26]) (by rw [h40, f40, e40])
    refine (c2514_step hp hx hmc hA).bind fun st1 h ↦ ?_
    rcases h with ⟨g1, hA1, e1⟩ | ⟨g1, hA1, e1, e40⟩ | ⟨g1, hA1, e1, e40⟩
    · exact .done _ ⟨g1, hA1, e1⟩
    · exact next g1 st1 hA1 e1 e40
    · refine (c2539_step hp hx hA1).bind fun st2 h2 ↦ ?_
      rcases h2 with ⟨g2, hA2, f26, f40⟩ | ⟨g2, hA2, f26, f40⟩
      · exact tail g2 st2 hA2 (by rw [f26, e1]) (by rw [f40, e40])
      · exact (c2555_step hp hx hA2).bind fun _ hA3 ↦ (c2566_step hp hx hA3).bind fun _ ⟨g4, hA4, h26, h40⟩ ↦
          tail g4 _ hA4 (by rw [h26, f26, e1]) (by rw [h40, f40, e40])

/-- `t + 1 = stop`, as the task loop tests it. -/
theorem condStop {E : Env} {s : Nat} (hs : s < 2 ^ 64) (h3 : E.vars 3 = BitVec.ofNat 64 s)
    (h : (E.vars 26).toNat < s) :
    SBool.eval E (.cmp .eq .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 3)) =
      decide ((E.vars 26).toNat + 1 = s) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, h3]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  have hb : (2 : Nat) ^ Width.W64.bits = 2 ^ 64 := rfl
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hb] at this
    omega
  · intro he
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hb]
    omega

/-- **A task's end**: the next task's head, or the epilogue after the claim's last task. -/
theorem c52_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out NoH c52 (P52 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 48 x.Out NoH head (Ph x) g' st' ∧ (g' 26).toNat = (g 26).toNat + 1) ∨
        ∃ g', At2 k x.m0 48 x.Out NoH c2567 (P2567 x) g' st') st := by
  obtain ⟨⟨f20, f21, f22, f23, f24, f25⟩, ht, hrt, hdone, hdf⟩ := hA.p
  obtain ⟨t1, t2, t27, t28, t29, t30, t31⟩ := ht
  have h17 := g17_of hA
  let env := c52.envAt k g st.data
  have hstop : x.cl.stop < 2 ^ 64 := by rw [← hx.rdx]; exact BitVec.isLt _
  have g3 : env.vars 3 = BitVec.ofNat 64 x.cl.stop := by
    show g 3 = _
    rw [show g 3 = g Reg64.rdx.idx from rfl, hA.fixed.regs .rdx, ← hx.rdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcond := condStop (E := env) hstop g3 t2
  obtain ⟨-, b4, -, -, r4, -⟩ := base_rsH (k := k) (g := g) (d := st.data) (c := c52) rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w52 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  all_goals
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hW := hm.sameOutside_within hA.wf (lim := limF) chk_52.1
    have hWs : ∀ a, InLim env limF a → scratchRet x.m0 x.S a := fun a h ↦
      (dirtyH hx (c := c52) rfl f20 h17 (fun q hq ↦ by
        simp only [limF, List.mem_singleton] at hq; subst hq; exact .inr ⟨rfl, le_rfl⟩) h).1
    obtain ⟨σ, hc0⟩ := hrt
    have hrt' : RtC x st'.data.dmem := ⟨σ, hc0.frame hx hk hW fun a h ↦ .inl (hWs a h)⟩
    have hdone' : Done x ((g 26).toNat + 1) st'.data.dmem :=
      done_frame hx hdone hW fun a h ↦ .inl (hx.noJ a (hWs a h))
  · -- the claim's last task: the epilogue
    have h1 : SBool.eval env (.cmp .eq .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 3)) = true := hc.1
    rw [hcond, decide_eq_true_iff] at h1
    have h1' : (g 26).toNat + 1 = x.cl.stop := h1
    refine .done _ (.inr ⟨_, hA.next hm hpc (B := c2567) (σ := []) (p := 5) (lim := limF) chk_52.2.1
      (fresh2_none (by decide)) (fun q hq ↦ by cases hq) ?_
      (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h))
      ⟨f20, hrt', by rw [← h1']; exact hdone', hm.df.trans hdf⟩⟩)
    intro q hq
    simp only [c2567, List.mem_singleton] at hq
    subst hq
    exact alignAt_ok (o := 8) hx (show g 20 = _ from f20) (by decide) (by decide)
  · -- the next task
    have h1 : SBool.eval env (.cmp .eq .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 3)) = false := hc.1
    rw [hcond, decide_eq_false_iff_not] at h1
    have h1' : ¬ (g 26).toNat + 1 = x.cl.stop := h1
    let g' := gOf σT env
    have hg : ∀ j, (j < 26 ∨ 31 < j) → g' j = g j := fun j hj ↦ by
      show (sv σT j).eval env = g j
      have : ∀ i, 26 ≤ i → i ≤ 31 → (j == i) = false := fun i a b ↦ by simp only [beq_eq_false_iff_ne]; omega
      simp only [sv, σT, List.lookup, this 26 (by decide) (by decide), this 27 (by decide) (by decide),
        this 28 (by decide) (by decide), this 29 (by decide) (by decide), this 30 (by decide) (by decide),
        this 31 (by decide) (by decide), Option.getD_none]
      rfl
    have e26 : (g' 26).toNat = (g 26).toNat + 1 := by
      show (g 26 + 1#64).toNat = _
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have nat : ∀ (a b : BitVec 64) (n : Nat), a.toNat = n % 2 ^ 64 → b = a → b.toNat = n % 2 ^ 64 :=
      fun _ _ _ h e ↦ e ▸ h
    refine .done _ (.inl ⟨_, hA.next hm hpc (B := head) (σ := σT) (p := 7) (lim := limF) chk_52.2.2
      (fresh2_none (by decide)) ?_ ?_ (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h))
      ⟨⟨show g' 20 = _ from (hg 20 (by omega)).trans f20, (hg 21 (by omega)).trans f21, (hg 22 (by omega)).trans f22,
          (hg 23 (by omega)).trans f23, (hg 24 (by omega)).trans f24, (hg 25 (by omega)).trans f25⟩,
        ⟨by rw [e26]; omega, by rw [e26]; omega, ?_, ?_, ?_, ?_, ?_⟩, hrt', by rw [e26]; exact hdone',
        hm.df.trans hdf⟩, e26⟩)
    · intro q hq
      simp only [head, base, baseAliases, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] <;>
        first | exact hg 21 (by omega) | exact hg 23 (by omega)
    · intro q hq
      simp only [head, base, List.mem_singleton] at hq
      subst hq
      exact alignAt_ok (o := 8) hx (show g' 20 = _ from (hg 20 (by omega)).trans f20) (by decide) (by decide)
    all_goals
      rw [e26]
      apply BitVec.eq_of_toNat_eq
    · show (32#64 + g 27).toNat = _
      rw [t27]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · show (18446744073709551584#64 + g 28).toNat = _
      rw [t28]; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · show (256#64 + g 29).toNat = _
      rw [t29]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · show (256#64 + g 30).toNat = _
      rw [t30]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · show (18446744073709551360#64 + g 31).toNat = _
      rw [t31]; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- **A task**, from its head to its end, or a stop entry. -/
theorem task_step (hp : Placed code k) (hx : Ok x) (hspec : KeccakBlockSpec x.rt x.Sb) (hmc : MemcpySpec x.Sb)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 48 x.Out NoH head (Ph x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 48 x.Out NoH c52 (P52 x) g' st' ∧ g' 26 = g 26) ∨ AtStop st') st :=
  (head_step hp hx hmc hA).bind fun _ ⟨g1, hA1, e1⟩ ↦ (c78_step hp hx hA1).bind fun _ ⟨g2, hA2, e2⟩ ↦
    (block_step hp hx hspec hA2).bind fun _ h ↦ h.elim
      (fun hA3 ↦ (c2481_step hp hx hA3).bind fun _ ⟨g4, hA4, e4, h40⟩ ↦
        (cols_step hp hx hmc 137 g4 _ hA4 (by omega)).mono fun _ ⟨g5, hA5, e5⟩ ↦
          .inl ⟨g5, hA5, by rw [e5, e4, e2, e1]⟩)
      fun hs ↦ .done _ (.inr hs)

end

end

end ProverAsm.Contract.Layout.FillJobKeccak
