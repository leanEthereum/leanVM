module

public import ProverX64V3Clmul.Ntt.Deep.Prologue
public import ProverAsm.Commit.X64.Absorb.Div
public import Elf.X64.Sym.Cfg.Div
public meta import ProverX64V3Clmul.Ntt.Deep.Walks

/-!
# `DeepPass::in_place`'s closure: a task's head

`head_c69`: from the task loop's head at task `t` to the task's view (`c69`). The head tests the chunk (`0`
panics; a chunk is `num_ntts · 2^lt > 0`), then divides the view's words by it (`div`, 32-bit when both are
below `2^32`): the quotient and the remainder are ghosts `50` and `51` of the head (`At2.update`, set to
`held / 2^lt` and `0` before the walk), and the walk goes on from the state `step_div` leaves (`wD32`,
`wD64`). The task is one of the chunks (`t < held / 2^lt`), so the walks' other leaves are not reached. At
`c69` the task's words are at `w + 8 · chunk · t` (ghost `37`), `chunk` of them (ghost `38`).
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0
open ProverAsm.Commit.X64.Absorb (shl3_apply shr_or_eq_zero div64_apply div32_apply low32_ne ofNat_ne eq_apply
  and_self_apply)
open ProverX64V3Clmul.Ntt.HandOver (load_usize add_ofNat_zero ofNat_toNat')

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The count of the view's chunks from the division's quotient (`50`) and remainder (`51`). -/
def qS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.var 50) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 51) (.lit 1)) (.lit 1) (.lit 0))

namespace DCtx

variable (x : DCtx)

/-- **At the task's view** (`c69`), task `t`: its words' address (ghost `37`) and count (ghost `38`), `clp`
(ghost `60`). -/
def P69 [Kraken.Labels] (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.Gh g ∧ g 35 = BitVec.ofNat 64 t ∧ x.c.start ≤ t ∧ t < x.c.stop ∧ g 60 = x.clp ∧
    g 37 = x.w + BitVec.ofNat 64 (8 * (x.chunk * t)) ∧ g 38 = BitVec.ofNat 64 x.chunk ∧ x.Run t d

end DCtx

end

public section

theorem code61 : DeepDeepPassClosure0.code[61]? = some (divDir .W32 .rdi) := by decide +kernel
theorem code43 : DeepDeepPassClosure0.code[43]? = some (divDir .W64 .rdi) := by decide +kernel
theorem c29_free50 : stFree (some 50) c29.S = true := by decide +kernel
theorem c29_free51 : stFree (some 51) c29.S = true := by decide +kernel

theorem mul_ofNat (a b : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod]

theorem sub_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hba : b ≤ a) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  have hb : b < 2 ^ 64 := Nat.lt_of_le_of_lt hba ha
  have hle : BitVec.ofNat 64 b ≤ BitVec.ofNat 64 a := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    exact hba
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)]

theorem ult_apply (a b : BitVec 64) : CmpOp.apply .ult .W64 a b = decide (a.toNat < b.toNat) := by
  simp [CmpOp.apply, BitVec.ult]

/-- The chunks' count, the remainder `0`: the quotient. -/
theorem qS_eval [Kraken.Labels] {env : Env} {q : Nat} (h0 : env.vars 50 = BitVec.ofNat 64 q)
    (h1 : env.vars 51 = BitVec.ofNat 64 0) : qS.eval env = BitVec.ofNat 64 q := by
  show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (env.vars 50) (BitVec.ofNat 64 18446744073709551615))
    (if (SBool.cmp .ult .W64 (.var 51) (.lit 1)).eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  have hc : (SBool.cmp .ult .W64 (.var 51) (.lit 1)).eval env = true := by
    show CmpOp.apply .ult .W64 (env.vars 51) (BitVec.ofNat 64 1) = true
    rw [h1]; decide
  rw [hc, h0]
  simp only [↓reduceIte, BinOp.apply, low_W64, ext_W64]
  have e : ∀ y : BitVec 64, y - BitVec.ofNat 64 18446744073709551615 - BitVec.ofNat 64 1 = y := by
    intro y; bv_omega
  exact e _

namespace DCtx

variable {x : DCtx}

/-- `Gh` reads only its ghosts. -/
theorem Gh.congr [Kraken.Labels] {g g' : Nat → BitVec 64} (h : x.Gh g) (he : ∀ i ∈ ghKeys, g' i = g i) :
    x.Gh g' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (rwa [he _ (by decide)])

/-- The head's facts read none of the ghosts but `Gh`'s and the task's. -/
theorem PH.setG [Kraken.Labels] {t : Nat} {g : Nat → BitVec 64} {d : MachineData} {j : Nat} {v : BitVec 64}
    (h : x.PH t g d) (hj : j ∉ ghKeys) (h35 : j ≠ 35) : x.PH t (setG g j v) d :=
  ⟨h.1.congr fun i hi ↦ setG_ne fun e ↦ hj (e ▸ hi), by rw [setG_ne (Ne.symm h35)]; exact h.2.1, h.2.2⟩

variable [Host] {k : Nat}

/-- **A task's head**: from the task loop's head at task `t` to the task's view. -/
theorem head_c69 (hp : Placed code k) (hx : x.Ok) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA0 : At2 k x.m0 208 x.Out NoH c29 (x.PH t) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c69 (x.P69 t) g' st') st := by
  obtain ⟨-, g35, hlo, hhi, G, σ, l, hrun⟩ := hA0.p
  have hE := hx.run_E hrun
  have hl64 : x.len < 2 ^ 64 := hE.1.2.2.2.2.2.2.1
  have hc64 : x.chunk < 2 ^ 64 := hE.1.2.2.2.2.2.1.1
  have hc0 : 0 < x.chunk := Nat.mul_pos hx.nPos (Nat.two_pow_pos _)
  have hlen := hx.len_eq
  have hstop := hx.stop_le
  have hq : x.len / x.chunk = x.held / 2 ^ x.lt := by rw [hlen, Nat.mul_div_cancel _ hc0]
  have hr : x.len % x.chunk = 0 := by rw [hlen, Nat.mul_mod_left]
  have htq : t < x.held / 2 ^ x.lt := Nat.lt_of_lt_of_le hhi hstop
  have hct : x.chunk * t + x.chunk ≤ x.len := by
    rw [hlen, Nat.mul_comm (x.held / 2 ^ x.lt)]
    have := Nat.mul_le_mul_left x.chunk (Nat.succ_le_of_lt htq)
    rw [Nat.mul_succ] at this
    exact this
  have hwn := hx.win_nw
  have hq64 : x.held / 2 ^ x.lt < 2 ^ 64 := by have := Nat.div_le_self x.len x.chunk; omega
  -- The quotient and the remainder as ghosts `50` and `51`.
  have hA : At2 k x.m0 208 x.Out NoH c29 (x.PH t)
      (setG (setG g 50 (BitVec.ofNat 64 (x.len / x.chunk))) 51 (BitVec.ofNat 64 (x.len % x.chunk))) st :=
    At2.update (At2.update hA0 (by decide) (by decide) c29_free50 (fun _ ↦ Iff.rfl)
      (hA0.p.setG (by decide) (by decide))) (by decide) (by decide) c29_free51 (fun _ ↦ Iff.rfl)
      ((hA0.p.setG (by decide) (by decide)).setG (by decide) (by decide))
  generalize hg1 : setG (setG g 50 (BitVec.ofNat 64 (x.len / x.chunk))) 51 (BitVec.ofNat 64 (x.len % x.chunk)) =
    g1 at hA
  have e50 : g1 50 = BitVec.ofNat 64 (x.len / x.chunk) := by rw [← hg1, setG_ne (by decide), setG_eq]
  have e51 : g1 51 = BitVec.ofNat 64 (x.len % x.chunk) := by rw [← hg1, setG_eq]
  have e35 : g1 35 = BitVec.ofNat 64 t := by rw [← hg1, setG_ne (by decide), setG_ne (by decide)]; exact g35
  have hgh := hA.p.1
  let env := c29.envAt k g1 st.data
  have b5 : env.base 5 = x.view :=
    Env.base_eq (env := env) (n := 24) ((regions_rsH (c := c29) (by decide) hgh (r := 5) (by decide)).trans rfl)
  have b3 : env.base 3 = x.e :=
    Env.base_eq (env := env) (n := 16) ((regions_rsH (c := c29) (by decide) hgh (r := 3) (by decide)).trans rfl)
  have lw : env.load 5 0 8 = x.w :=
    (load_usize (env := env) (r := 5) (o := 0) (n := x.w.toNat) (by
      rw [b5, add_ofNat_zero]; exact hE.1.2.2.2.2.1)).trans (ofNat_toNat' _)
  have lc : env.load 5 8 8 = BitVec.ofNat 64 x.chunk :=
    load_usize (env := env) (by rw [b5]; exact hE.1.2.2.2.2.2.1)
  have ll : env.load 5 16 8 = BitVec.ofNat 64 x.len :=
    load_usize (env := env) (by rw [b5]; exact hE.1.2.2.2.2.2.2)
  have lclp : env.load 3 0 8 = x.clp :=
    (load_usize (env := env) (r := 3) (o := 0) (n := x.clp.toNat) (by
      rw [b3, add_ofNat_zero]; exact hE.1.2.1)).trans (ofNat_toNat' _)
  have hqS : qS.eval env = BitVec.ofNat 64 (x.held / 2 ^ x.lt) := by
    rw [← hq]; exact qS_eval e50 (by show g1 51 = _; rw [e51, hr])
  -- The task is one of the chunks.
  have hin : (SBool.cmp .ult .W64 (.var 35) qS).eval env = true := by
    show CmpOp.apply .ult .W64 (g1 35) (qS.eval env) = true
    rw [e35, hqS, ult_apply, decide_eq_true_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact htq
  -- From a leaf at `c69`: the task's view.
  have to69 : ∀ {S : SState} {s : MachineState}, Match env S s.data → s.pc = Host.addrOf (k + c69.i) →
      edgeOk2 σ69 c29 c69 17 S [] = true → (c29.dirty ++ []).all (covered σ69 [] c29 c69) = true →
      Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c69 (x.P69 t) g' st') s := by
    intro S s hm hpc hok hcv
    have hk := hm.kept_ro hA.wf
    have hrun' := hx.run_stack hrun (fun a h ↦ by obtain ⟨q, hq, -⟩ := h; cases hq)
      (hm.sameOutside_within hA.wf (wi_edge hok)) hk (hm.df.trans hrun.df)
    have hgh' : x.Gh (gOf σ69 env) := hgh.gOf (by decide) rfl
    have e60 : gOf σ69 env 60 = x.clp := lclp
    have h8 : 8 * (x.chunk * t) < 2 ^ 64 := by omega
    have e37 : gOf σ69 env 37 = x.w + BitVec.ofNat 64 (8 * (x.chunk * t)) := by
      show BinOp.apply .add .W64 (env.load 5 0 8)
        (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (env.load 5 8 8) (g1 35)) (BitVec.ofNat 64 3)) = _
      rw [lw, lc, e35, mul_ofNat, shl3_apply h8]
      simp only [BinOp.apply, low_W64, ext_W64]
    have e38 : gOf σ69 env 38 = BitVec.ofNat 64 x.chunk := by
      have hs := sub_ofNat hl64 (show x.chunk * t ≤ x.len by omega)
      have e35' : env.vars 35 = BitVec.ofNat 64 t := e35
      have hnlt : ¬ (x.len - x.chunk * t < x.chunk) := by omega
      have h1 : x.len - x.chunk * t < 2 ^ 64 := by omega
      show Sym.eval env v38 = _
      simp only [v38, Sym.eval, SBool.eval, lc, ll, e35', mul_ofNat, hs, ult_apply, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hc64, hnlt, decide_false, Bool.not_false, ↓reduceIte]
    refine .done _ ⟨gOf σ69 env, hA.next (S := S) (B := c69) (σ := σ69) (p := 17) (lim := []) hm hpc hok
      (fresh2_none (by decide)) (fun q hq ↦ ?_) (fun q hq ↦ by simp [c69, base] at hq)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) hcv (fun _ h ↦ h))
      ⟨hgh', (gOf_none (σ := σ69) (j := 35) rfl).trans e35, hlo, hhi, e60, e37, e38, _, _, _, hrun'⟩⟩
    rcases List.mem_append.mp hq with hq | hq
    · rw [List.mem_singleton] at hq
      subst hq
      show gOf σ69 env 60 = _
      rw [e60, Env.base_eq (n := 8) ((regions_rsH (c := c69) (by decide) hgh' (r := 4) (by decide)).trans rfl)]
      exact (BitVec.add_zero _).symm
    · exact aliasesH_ok (by decide) hgh' (hx.run_E hrun') q hq
  refine At2.walk hp hA wHead ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ ↦ ?_, fun s ⟨hm, hc, hpc⟩ ↦ ?_, fun s ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The chunk `0`: none.
    exfalso
    have h0 := hc.1
    simp only [SBool.eval, Sym.eval] at h0
    rw [lc, and_self_apply, eq_apply, decide_eq_true_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h0
    omega
  · -- The 32-bit `div`.
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 61) at hpc
    subst hpc
    have hc32 := hc.1
    simp only [SBool.eval, Sym.eval] at hc32
    rw [ll, lc, shr_or_eq_zero hl64 hc64, decide_eq_true_iff] at hc32
    obtain ⟨hL32, hC32⟩ := hc32
    obtain ⟨hq32, hr32⟩ := div32_apply x.len x.chunk hL32 hC32
    have hrax := hm.regs .rax _ wHead_regs.1
    have hrdi := hm.regs .rdi _ wHead_regs.2.1
    have hrdx := hm.regs .rdx _ wHead_regs.2.2.1
    simp only [Sym.eval] at hrax hrdi hrdx
    rw [ll] at hrax
    rw [lc] at hrdi
    refine Eventually.bind (step_div (Or.inl rfl) (r := .rdi) (i := 50) (j := 51) (placed_infix hp code61) hm
      (by rw [hrdx]; rfl) (by rw [hrdi]; exact low32_ne hC32 hc0)
      (by rw [hrax, hrdi, hq32]; exact e50) (by rw [hrax, hrdi, hr32]; exact e51)) fun s' ⟨hps, hms⟩ ↦ ?_
    refine walk_then hp wD32 hA.wf ⟨trivial, trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun s'' ⟨hm', _, hpc'⟩ ↦ to69 hm' hpc' wD32_0 wD32_0_cov, fun s'' ⟨_, hc', _⟩ ↦ ?_, trivial⟩
    exfalso
    have h1 := hc'.1
    change (SBool.cmp .ult .W64 (.var 35) qS).eval env = false at h1
    rw [hin] at h1
    cases h1
  · -- The 64-bit `div`.
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 43) at hpc
    subst hpc
    obtain ⟨hq64, hr64⟩ := div64_apply x.len x.chunk hl64 hc64
    have hrax := hm.regs .rax _ wHead_regs.2.2.2.1
    have hrdi := hm.regs .rdi _ wHead_regs.2.2.2.2.1
    have hrdx := hm.regs .rdx _ wHead_regs.2.2.2.2.2.1
    simp only [Sym.eval] at hrax hrdi hrdx
    rw [ll] at hrax
    rw [lc] at hrdi
    refine Eventually.bind (step_div (Or.inr rfl) (r := .rdi) (i := 50) (j := 51) (placed_infix hp code43) hm
      (by rw [hrdx]; rfl) (by rw [hrdi]; exact ofNat_ne hc64 hc0)
      (by rw [hrax, hrdi, hq64]; exact e50) (by rw [hrax, hrdi, hr64]; exact e51)) fun s' ⟨hps, hms⟩ ↦ ?_
    refine walk_then hp wD64 hA.wf ⟨trivial, trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun s'' ⟨_, hc', _⟩ ↦ ?_, fun s'' ⟨hm', _, hpc'⟩ ↦ to69 hm' hpc' wD64_1 wD64_1_cov, trivial⟩
    exfalso
    have h1 := hc'.1
    change (!(SBool.cmp .ult .W64 (.var 35) qS).eval env) = true at h1
    rw [hin] at h1
    cases h1

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
