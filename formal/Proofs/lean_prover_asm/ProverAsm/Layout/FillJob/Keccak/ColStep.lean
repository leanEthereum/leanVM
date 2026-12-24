module

public import ProverAsm.Layout.FillJob.Keccak.ColCopy
public import ProverX64V3Clmul.Pool.Basic

/-!
# `KECCAK`'s fill's trampoline: the column loop's head

`c2514_step`: at the column loop's head, an empty window is skipped, to the task's end after the
last column (`c52`) or to the next column (`c2514`); a window of the height's head is copied by
`memcpy` (`c2539`).
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverAsm.Witness.X64.Tramp (Copied toNat_add_ofNat_of)
open ProverX64V3Clmul.Witness.Closure0Closure2

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The copy's ghosts: window `c` of the height, its address (`45`), the head's bytes (`46`), the
bytes after it (`47`), the destination (`48`) and the source (`49`). -/
def CopyG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  WinOn x (g 40).toNat ∧ g 45 = (win x (g 40).toNat).1 ∧
    (g 46).toNat = headN x (g 26).toNat (g 40).toNat ∧
    (g 46).toNat + (g 47).toNat = 8 * rowsOf x (g 26).toNat ∧ g 48 = dstA x (g 26).toNat (g 40).toNat ∧
    g 49 = srcA x (g 40).toNat

/-- **After the head's copy** (`c2539`): the column loop's facts, the copy's ghosts, the head
written. -/
def P2539 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P2514 x g d ∧ CopyG x g ∧ ColBytes x (g 26).toNat (g 40).toNat (headN x (g 26).toNat (g 40).toNat) d.dmem

end

theorem toNat_and_m64 (a : BitVec 64) :
    (a &&& 18446744073709551552#64).toNat = a.toNat - a.toNat % 64 := by
  have lo : ∀ i < 6, (18446744073709551552#64).getLsbD i = false := by decide
  have hiB : ∀ i < 64, 6 ≤ i → (18446744073709551552#64).getLsbD i = true := by decide
  have e : a &&& 18446744073709551552#64 = (a >>> 6) <<< 6 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : i < 6
    · simp [h, lo i h]
    · simp [h, show 6 + (i - 6) = i by omega, hiB i hi (by omega), hi]
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := a.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The bytes up to the next 64-byte boundary.** -/
theorem alignUp (d : BitVec 64) :
    (((63#64 + d) &&& 18446744073709551552#64) - d).toNat = (64 - d.toNat % 64) % 64 := by
  rw [BitVec.toNat_sub, toNat_and_m64, BitVec.toNat_add]
  have := d.isLt
  simp only [BitVec.toNat_ofNat]
  omega

section
variable [Kraken.Labels] {x : Ctx}

/-- The window's destination, evaluated. -/
theorem dstE_eval (E : Env) : dstE.eval E = E.load 7 8 8 + E.vars 34 * 8#64 := by
  simp only [dstE, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]

/-- The column's buffer, evaluated. -/
theorem srcE_eval (E : Env) :
    srcE.eval E = 16392#64 + (E.base 4 + 8#64 + BitVec.ofNat 64 (256 * (E.vars 40).toNat)) := by
  simp only [srcE, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [shiftCount8, shl8]; rfl

/-- The head's bytes, evaluated. -/
theorem headE_eval (E : Env) {D : BitVec 64} (hD : dstE.eval E = D) :
    (headE.eval E).toNat = min (E.vars 42).toNat ((64 - D.toNat % 64) % 64) := by
  have ha := alignUp D
  simp only [headE, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits,
    BitVec.setWidth_eq, hD]
  split <;> rename_i h
  · simp only [BitVec.ult, decide_eq_true_eq] at h; omega
  · simp only [BitVec.ult, Bool.not_eq_true, decide_eq_false_iff_not, Nat.not_lt] at h; omega

/-- `c + 1 = 137`, as the loop tests it. -/
theorem cond137 {E : Env} (h : (E.vars 40).toNat < 137) :
    SBool.eval E (.cmp .eq .W64 (.bin .add .W64 (.var 40) (.lit 1)) (.lit 137)) =
      decide ((E.vars 40).toNat + 1 = 137) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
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

/-- The window's tag byte is `0`, as the loop tests it. -/
theorem condTag {E : Env} {v : Nat} (hv : v < 2) (h : E.load 7 0 1 = BitVec.ofNat 64 v) :
    SBool.eval E (.cmp .eq .W8 (.load 7 0 1) (.lit 0)) = decide (v = 0) := by
  obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
  all_goals (simp only [SBool.eval, Sym.eval, CmpOp.apply, h]; decide)


omit [Kraken.Labels] in
theorem srcA_succ (c : Nat) : srcA x (c + 1) = srcA x c + 256#64 := by
  unfold srcA
  rw [show 256 * (c + 1) = 256 * c + 256 by omega, ← ProverAsm.Witness.X64.Tramp.add_ofNat_add]

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- The column loop's facts under other ghosts that agree from `20` to `44`. -/
theorem P2514.congr {g g' : Nat → BitVec 64} {d : MachineData} (h : P2514 x g d)
    (e : ∀ j, 20 ≤ j → j < 45 → g' j = g j) : P2514 x g' d := by
  obtain ⟨h1, ⟨c40, c41, c42, c43, c44⟩, hcd⟩ := h
  have e26 := e 26 (by decide) (by decide)
  have e40 := e 40 (by decide) (by decide)
  refine ⟨h1.congr fun j a b ↦ e j a (by omega), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [e40]; exact c40
  · rw [e 41 (by decide) (by decide), e40]; exact c41
  · rw [e 42 (by decide) (by decide), e26]; exact c42
  · rw [e 43 (by decide) (by decide), e 42 (by decide) (by decide)]; exact c43
  · rw [e 44 (by decide) (by decide), e40]; exact c44
  · rw [e26, e40]; exact hcd


omit [Host] in
theorem noLim {E : Env} (a : BitVec 64) : ¬ InLim E [] a := fun ⟨_, hq, _⟩ ↦ by cases hq

/-- What a column's walk to a cut without a copy leaves: the task's facts, the memory as it was. -/
theorem P2514.walk (hx : Ok x) {g : Nat → BitVec 64} {d d' : MachineData} (h : P2514 x g d)
    (hk : Kept d.dmem d'.dmem) {E : Env} (hs : SameOutside d.dmem d'.dmem (InLim E []))
    (hdf : d'.df = false) : P2514 x g d' :=
  h.frame hx hk hs (fun a h ↦ (noLim a h).elim) hdf

/-- A byte of the outer stack is no byte of the buffer. -/
theorem Ok.lowNotBuf (hx : Ok x) {a : BitVec 64} (h : InRange x.lo (x.fr - 8#64 - x.lo).toNat a) :
    ¬ InRange (bufA x) 35072 a := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hft := hx.frTop
  have hb := hx.bufA_toNat
  have e : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
    simp only [Ctx.lo, Ctx.rsp0] at *; bv_omega
  intro hin
  simp only [InRange] at h hin
  rw [e, BitVec.toNat_sub] at h
  rw [BitVec.toNat_sub, hb] at hin
  have := a.isLt
  simp only [Ctx.rsp0] at *
  omega

/-- **The column loop's head**: an empty window is skipped, to the task's end after the last column
or to the next column; a window of the height's head is copied. -/
theorem c2514_step (hp : Placed code k) (hx : Ok x) (hmc : MemcpySpec x.Sb) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out NoH c2514 (P2514 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 48 x.Out NoH c52 (P52 x) g' st' ∧ g' 26 = g 26) ∨
      (∃ g', At2 k x.m0 48 x.Out NoH c2514 (P2514 x) g' st' ∧ g' 26 = g 26 ∧
        (g' 40).toNat = (g 40).toNat + 1) ∨
      (∃ g', At2 k x.m0 48 x.Out NoH c2539 (P2539 x) g' st' ∧ g' 26 = g 26 ∧ g' 40 = g 40)) st := by
  have hP := hA.p
  obtain ⟨⟨⟨⟨f20, f21, f22, f23, f24, f25⟩, ht, -, -, hdf⟩, ⟨r32, r33, r34⟩, hbuf⟩, ⟨c40, c41, c42, c43, c44⟩,
    hcd⟩ := hP
  have h17 := g17_of hA
  let env := c2514.envAt k g st.data
  obtain ⟨-, b4, -, -, b7, r4, -, -⟩ := base_rsC (k := k) (g := g) (d := st.data) (c := c2514) rfl
  have hd : ∀ a, InLim env c2514.dirty a → scratchRet x.m0 x.S a := fun a h ↦
    (dirtyC hx (c := c2514) rfl f20 h17 (colDirty rfl) h).1
  have t26 : 32 * (g 26).toNat < x.a.height := hx.task_lt ht.2.1
  have hlen := hx.winLen
  have hcl : (g 40).toNat < x.a.windows.length := by omega
  have henvW := hx.inv.1.2.2.2.2.2.2.2.2.2.2 (g 40).toNat hcl
  have hwo : (x.y.wo, 16 * 137) ∈ fillEnvRegions .keccak x.y := by
    have := wo_mem (x := x); rw [keccakN_eq] at this; exact this
  have wordSt : ∀ o n v, o + n ≤ 16 → WordAt x.m0.dmem (x.y.wo + BitVec.ofNat 64 (16 * (g 40).toNat + o)) n v →
      WordAt st.data.dmem (env.base 7 + BitVec.ofNat 64 o) n v := fun o n v hon hv ↦ by
    rw [b7, c44, ProverAsm.Witness.X64.Tramp.add_ofNat_add]
    exact hv.of_agree fun i hi ↦ by
      rw [ProverAsm.Witness.X64.Tramp.add_ofNat_add]
      exact readSame hx hA hd (envRegions_of hwo (by omega))
  have tagv : env.load 7 0 1 = BitVec.ofNat 64 (if x.a.windows[(g 40).toNat].2 = 0 then 0 else 1) := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    exact congrArg (BitVec.ofNat 64) (wordSt 0 1 _ (by decide) (by simpa using henvW.1)).2
  have hc137 := cond137 (E := env) c40
  have hcT := condTag (E := env) (by split <;> decide) tagv
  have frameLowC : ∀ (l : List (Nat × Nat × Nat)), (∀ q ∈ l, q.1 = 4 ∧ q.2.2 ≤ 16400) →
      ∀ a, InLim env l a → scratchRet x.m0 x.S a ∧ ¬ InRange (bufA x) 35072 a := fun l hl a h ↦
    hx.frameLow hl (by rw [r4, f20]) h
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w2514 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcc, hpc⟩ ↦ ?_, trivial⟩
  · -- the last column, an empty window: the task's end
    obtain ⟨h1, h2, -⟩ := hc
    rw [hc137, decide_eq_true_iff] at h1
    rw [hcT, decide_eq_true_iff] at h2
    have h0 : x.a.windows[(g 40).toNat].2 = 0 := by by_contra hne; simp [hne] at h2
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hW := hm.sameOutside_within hA.wf (lim := []) chk_2514.1
    obtain ⟨⟨⟨hB, hT, ⟨σ, hrc⟩, hdone, -⟩, -, -⟩, -, hcd'⟩ := hA.p.walk hx hk hW (hm.df.trans hdf)
    have hcd137 : ColDone x (g 26).toNat 137 st'.data.dmem := by
      have := colDone_skip hcd' fun hl ↦ h0
      rwa [show (g 40).toNat + 1 = 137 from h1] at this
    refine .done _ (.inl ⟨_, hA.next hm hpc (B := c52) (σ := []) (p := 7) (lim := []) chk_2514.2.1
      (fresh2_none (by decide)) ?_ ?_ (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h))
      ⟨hB, hT, ⟨σ, hrc⟩, done_succ hx hdone hcd137, hm.df.trans hdf⟩, rfl⟩)
    · intro q hq
      simp only [c52, base, baseAliases, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] <;> rfl
    · intro q hq
      simp only [c52, base, List.mem_singleton] at hq
      subst hq
      exact alignAt_ok (o := 8) hx (show g 20 = _ from f20) (by decide) (by decide)
  · -- an empty window before the last column: the next column
    obtain ⟨h1, h2, -⟩ := hc
    rw [hc137, decide_eq_false_iff_not] at h1
    rw [hcT, decide_eq_true_iff] at h2
    have h0 : x.a.windows[(g 40).toNat].2 = 0 := by by_contra hne; simp [hne] at h2
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hW := hm.sameOutside_within hA.wf (lim := []) chk_2514.1
    obtain ⟨hp1, -, hcd'⟩ := hA.p.walk hx hk hW (hm.df.trans hdf)
    have e40 : (g 40 + 1#64).toNat = (g 40).toNat + 1 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    let g' := gOf σCn env
    have hg : ∀ j, j ≠ 40 → j ≠ 41 → j ≠ 44 → g' j = g j := fun j a b c ↦ by
      show (sv σCn j).eval env = g j
      simp only [sv, σCn, List.lookup, show (j == 40) = false by simpa using a,
        show (j == 41) = false by simpa using b, show (j == 44) = false by simpa using c, Option.getD_none]
      rfl
    have g40 : (g' 40).toNat = (g 40).toNat + 1 := e40
    have g41 : g' 41 = 256#64 + g 41 := rfl
    have g44 : g' 44 = x.y.wo + BitVec.ofNat 64 (16 * ((g 40).toNat + 1)) := by
      show g 25 + (g 40 + 1#64) <<< shiftCount .W64 4#64 = _
      rw [shiftCount4, shl4, e40, f25]
    have g25 : g' 25 = x.y.wo := (hg 25 (by decide) (by decide) (by decide)).trans f25
    have h1' : ¬ (g 40).toNat + 1 = 137 := h1
    refine .done _ (.inr (.inl ⟨_, hA.next hm hpc (B := c2514) (σ := σCn) (p := 7) (lim := []) chk_2514.2.2.1
      (fresh7 hx rfl rfl rfl (hA.kept.trans hk) h17 f20 (c := (g 40).toNat + 1) (by omega) g44)
      (colAliases rfl rfl (by show g' 44 = g' 25 + _; rw [g44, g25, g40]))
      ?_ (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h))
      ⟨hp1.congr fun j a b ↦ hg j (by omega) (by omega) (by omega),
        ⟨show (g' 40).toNat < 137 by rw [g40]; omega,
          show g' 41 = srcA x (g' 40).toNat + 32#64 by rw [g41, c41, g40, srcA_succ]; ac_rfl,
          show (g' 42).toNat = 8 * rowsOf x (g' 26).toNat by
            rw [hg 42 (by decide) (by decide) (by decide), hg 26 (by decide) (by decide) (by decide)]; exact c42,
          show g' 43 = g' 42 by
            rw [hg 42 (by decide) (by decide) (by decide), hg 43 (by decide) (by decide) (by decide)]; exact c43,
          show g' 44 = _ by rw [g44, g40]⟩,
        show ColDone x (g 26).toNat (g' 40).toNat st'.data.dmem by rw [g40]; exact colDone_skip hcd' fun _ ↦ h0⟩,
      hg 26 (by decide) (by decide) (by decide), g40⟩))
    intro q hq
    simp only [c2514, colBase, base, List.mem_singleton] at hq
    subst hq
    exact alignAt_ok (o := 8) hx (show g' 20 = _ from (hg 20 (by decide) (by decide) (by decide)).trans f20)
      (by decide) (by decide)
  · -- a window of the height: the head's copy
    obtain ⟨-, -, -, hWS1, hrsp, hrdi, hrsi, hrdx, hok⟩ := chk_2514
    have hc' : SBool.eval env (.cmp .eq .W8 (.load 7 0 1) (.lit 0)) = false := hcc.1
    rw [hcT, decide_eq_false_iff_not] at hc'
    have hne : x.a.windows[(g 40).toNat].2 ≠ 0 := fun h0 ↦ hc' (by simp [h0])
    have hw : WinOn x (g 40).toNat := ⟨hcl, hne⟩
    have hW := hm.sameOutside_within hA.wf (lim := limH) hWS1
    have hk1 : Kept x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hW8 : env.load 7 8 8 = (win x (g 40).toNat).1 := by
      rw [ProverAsm.Runtime.LibcWitness.load_of_wordAt (v := (win x (g 40).toNat).1.toNat)
        (wordSt 8 8 _ (by decide) (by rw [win_eq hcl]; exact wordAt_of_usizeAt (henvW.2 hne))),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hdst : dstE.eval env = dstA x (g 26).toNat (g 40).toNat := by
      have e34 : env.vars 34 * 8#64 = BitVec.ofNat 64 (256 * (g 26).toNat) := by
        change g 34 * 8#64 = _
        rw [r34]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega
      exact (dstE_eval env).trans (congrArg₂ (· + ·) hW8 e34)
    have hsrc : srcE.eval env = srcA x (g 40).toNat := by
      rw [srcE_eval, b4, show g 20 = x.fr - 8#64 from f20, BitVec.sub_add_cancel]
      change 16392#64 + (x.fr + BitVec.ofNat 64 (256 * (g 40).toNat)) = x.fr + 16392#64 + _
      rw [← BitVec.add_assoc, BitVec.add_comm 16392#64 x.fr]
    have hhead : (headE.eval env).toNat = headN x (g 26).toNat (g 40).toNat := by
      have c42' : (env.vars 42).toNat = 8 * rowsOf x (g 26).toNat := c42
      rw [headE_eval env hdst, c42']
      rfl
    have hhl := headN_le (x := x) (g 26).toNat (g 40).toNat
    have hr : rspOf st1.data = x.fr - 8#64 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
      show env.base 4 + BitVec.ofInt 64 0 = _
      rw [b4, show g 20 = x.fr - 8#64 from f20, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hdi : reg st1.data .rdi = dstA x (g 26).toNat (g 40).toNat + BitVec.ofNat 64 0 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi, hdst, show BitVec.ofNat 64 0 = 0#64 from rfl,
        BitVec.add_zero]
    have hsi : reg st1.data .rsi = srcA x (g 40).toNat + BitVec.ofNat 64 0 := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi, hsrc, show BitVec.ofNat 64 0 = 0#64 from rfl,
        BitVec.add_zero]
    have hdx : (reg st1.data .rdx).toNat = headN x (g 26).toNat (g 40).toNat := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx, hhead]
    obtain ⟨hpre, hpost⟩ := hx.winCopy (n0 := 0) hw c40 t26 (by omega) hr hk1 hdi hsi hdx (hm.df.trans hdf)
      ht.1 ht.2.1
    let env2 := fun (d : MachineData) ↦ gC σ2539 [] [] env d
    refine (At2.call hA hm hpc (B := c2539) hmc hpre rfl (σ := σ2539) (res := []) (resM := []) (p := 8)
      (lim := limH) (clim := limR) (cp := [])
      (Rc := fun a ↦ InRange (dstA x (g 26).toNat (g 40).toNat + BitVec.ofNat 64 0)
        (headN x (g 26).toNat (g 40).toNat) a ∨ ProverAsm.Runtime.scratch st1.data x.Sb a)
      hok fun st2 ⟨hpost2, hdf2⟩ ↦ ?_).mono fun st2 h ↦ .inr (.inr ⟨_, h, rfl, rfl⟩)
    obtain ⟨hcp, hso, hkp, hsv⟩ := hpost st2.data hpost2
    have hg : ∀ j, 20 ≤ j → j < 45 → env2 st2.data j = g j := by
      intro j h1 h2
      interval_cases j <;> rfl
    have rows : ∀ p, InRange (dstA x (g 26).toNat (g 40).toNat + BitVec.ofNat 64 0)
        (headN x (g 26).toNat (g 40).toNat) p → RowsAt x (g 26).toNat (g 40).toNat p := fun p hp ↦ by
      obtain ⟨i, hi, rfl⟩ := eq_add_off hp
      rw [ProverAsm.Witness.X64.Tramp.add_ofNat_add, Nat.zero_add]
      exact (hx.winByte hw t26 (by omega)).2.2
    refine ⟨?_, ?_, fresh2_none (by decide),
      colAliases rfl rfl (by
        show g 44 = g 25 + BitVec.ofNat 64 (16 * (g 40).toNat)
        rw [c44, f25]), ?_, ?_, ?_⟩
    · exact hx.copyEff hA rfl hr hk1 rows ht.1 ht.2.1 hso hkp hsv
    · intro c hc; cases hc
    · intro q hq
      simp only [c2539, colBase, base, List.mem_singleton] at hq
      subst hq
      exact alignAt_ok (o := 8) hx (show g 20 = _ from f20) (by decide) (by decide)
    · exact fun a h ↦ (covered_cov (gC_gok σ2539 [] [] env st2.data) (by decide +kernel)
        (H' := NoH (gC σ2539 [] [] env st2.data)) (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h)
    · -- the facts after the head's copy
      have hs02 := hW.trans hso
      have hk02 : Kept st.data.dmem st2.data.dmem := (hm.kept_ro hA.wf).trans hkp
      have hwalk : ∀ a, InLim env limH a → scratchRet x.m0 x.S a ∧ ¬ InRange (bufA x) 35072 a :=
        frameLowC limH fun q hq ↦ by
          simp only [limH, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩
      have hP2 : P2514 x g st2.data := hA.p.frame hx hk02 hs02 (fun a h ↦ by
        rcases h with h | h | h
        · exact .inl (hwalk a h)
        · exact .inr ⟨(g 40).toNat, le_rfl, rows a h⟩
        · have hl := (hx.callee hr hk1).2.2 a h
          exact .inl ⟨hx.outLow hl, hx.lowNotBuf hl⟩) hdf2
      have e47 : (gC σ2539 [] [] env st2.data 47).toNat = 8 * rowsOf x (g 26).toNat - headN x (g 26).toNat (g 40).toNat := by
        change (g 42 - headE.eval env).toNat = _
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hhead, c42]; exact hhl), hhead, c42]
      have e46 : (gC σ2539 [] [] env st2.data 46).toNat = headN x (g 26).toNat (g 40).toNat := hhead
      have e26 : gC σ2539 [] [] env st2.data 26 = g 26 := rfl
      refine ⟨hP2.congr hg, ⟨hw, hW8, e46, by rw [e46, e47, e26]; omega, hdst, hsrc⟩, ?_⟩
      have := ColBytes.ext (n := 0) (m := headN x (g 26).toNat (g 40).toNat) (d := st2.data.dmem)
        (d' := st2.data.dmem) (fun i hi ↦ absurd hi (Nat.not_lt_zero _)) (fun i hi ↦ absurd hi (Nat.not_lt_zero _))
        fun j hj ↦ by
          rw [hcp j hj, Nat.zero_add]
          have hin := (hx.bufCol (c := (g 40).toNat) (i := j) c40 (by unfold rowsOf runRows at hhl; omega)).2
          rw [← srcA_eq] at hin
          rw [hW _ fun h ↦ (hwalk _ h).2 hin]
          exact bufAt_byte hbuf c40 (by unfold rowsOf runRows at hhl; omega)
      rwa [Nat.zero_add] at this

end

end

end ProverAsm.Contract.Layout.FillJobKeccak
