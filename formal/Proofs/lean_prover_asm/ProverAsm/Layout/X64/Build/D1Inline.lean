module

public import ProverAsm.Layout.X64.Build.D1Drain
public import ProverAsm.Layout.X64.Build.D1InlineWalks
public import ProverAsm.Runtime.X64.Reserve

/-!
# `g_powers`' inline path (D1): the tasks' invariant and the steps

From the tasks' loop's head (`c377`) at task `t` (ghost 93), the words `[0, min (4096 t) n)` of `g_powers`' buffer
(ghost 22, `n` words, ghost 26) hold `gWord` (`Done`). A task computes its seed `g^(4096 t)` by square-and-multiply
(`c436`, `c444`) and writes its chunk's words (`c466`, `c479`, `c501`); the last task ends at `split_stack`'s start
(`c339`) with every word written (`PJ`).

With `n = 0` the task count RBX is `0` and the loop runs `2^64` turns, each with an empty chunk (`ChunkAt`'s second
case), so the facts carry `t < 2^64` and either `t < ⌈n / 4096⌉` or `n = 0`.

Every step keeps `PD` (`inline_next`): the walks write only the turn's words, bytes of the buffer, a block handed out
along the fragment (`RunB.walkBuf`), and their writes past the target's dirty ranges are outer memory or were not data
memory at the start.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (RtK FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution
open ProverX64V3Clmul.Pool.GPowers (gWord mulByG stepS maskS powAcc)

set_option Elab.async false

@[expose] public section

/-! ## The facts -/

/-- `g_powers`' length `n` (ghost 26). -/
abbrev nOf (g : Nat → BitVec 64) : Nat := (g 26).toNat

/-- The task count `⌈n / 4096⌉`. -/
def nTasks (n : Nat) : Nat := (n + 4095) / 4096

/-- Task `t`'s chunk's length, `min (n - 4096 t) 4096`. -/
def lenOf (n t : Nat) : Nat := min (n - 4096 * t) 4096

/-- **The buffer's first `j` words hold `gWord`.** -/
def Done (g : Nat → BitVec 64) (d : MachineData) (j : Nat) : Prop :=
  ∀ i < j, WordAt d.dmem (g 22 + BitVec.ofNat 64 (8 * i)) 8 (gWord i).toNat

/-- **Task `t` at the tasks' loop**: ghost 93; the tasks before it written, or no task at all. -/
def TaskAt (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  t < 2 ^ 64 ∧ g 93 = BitVec.ofNat 64 t ∧ (t < nTasks (nOf g) ∨ nOf g = 0) ∧ Done g d (min (4096 * t) (nOf g))

/-- **Task `t`'s chunk** (ghosts 100, 101): its words' address and length, or empty with no task. -/
def ChunkAt (t : Nat) (g : Nat → BitVec 64) : Prop :=
  (t < nTasks (nOf g) ∧ g 100 = g 22 + BitVec.ofNat 64 (8 * (4096 * t)) ∧
    g 101 = BitVec.ofNat 64 (lenOf (nOf g) t)) ∨ (nOf g = 0 ∧ g 101 = 0)

/-- **The remainder loop at word `j` of task `t`'s chunk** (`c479`): RAX the word (ghost 96), R9 its address (103),
R11 the words left times `8` (104), R10 `8 len - 8` (105). -/
def Rem (t j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  t < 2 ^ 64 ∧ g 93 = BitVec.ofNat 64 t ∧ t < nTasks (nOf g) ∧
    g 100 = g 22 + BitVec.ofNat 64 (8 * (4096 * t)) ∧ g 101 = BitVec.ofNat 64 (lenOf (nOf g) t) ∧
    j < lenOf (nOf g) t % 4 ∧ g 103 = g 100 + BitVec.ofNat 64 (8 * j) ∧ g 96 = gWord (4096 * t + j) ∧
    g 104 = BitVec.ofNat 64 (8 * (lenOf (nOf g) t % 4 - j)) ∧
    g 105 = BitVec.ofNat 64 (8 * lenOf (nOf g) t - 8) ∧ Done g d (4096 * t + j)

/-- **The unrolled loop at word `j` of task `t`'s chunk** (`c501`): RAX the word (ghost 96), R9 its address (103),
RCX the chunk's end (106). -/
def Unr (t j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  t < 2 ^ 64 ∧ g 93 = BitVec.ofNat 64 t ∧ t < nTasks (nOf g) ∧
    g 100 = g 22 + BitVec.ofNat 64 (8 * (4096 * t)) ∧ g 101 = BitVec.ofNat 64 (lenOf (nOf g) t) ∧
    j < lenOf (nOf g) t ∧ j % 4 = lenOf (nOf g) t % 4 ∧ g 103 = g 100 + BitVec.ofNat 64 (8 * j) ∧
    g 96 = gWord (4096 * t + j) ∧ g 106 = g 100 + BitVec.ofNat 64 (8 * lenOf (nOf g) t) ∧
    Done g d (4096 * t + j)

/-! ## Arithmetic -/

theorem lenOf_le (n t : Nat) : lenOf n t ≤ 4096 := Nat.min_le_right _ _

theorem lenOf_pos {n t : Nat} (ht : t < nTasks n) : 0 < lenOf n t := by
  unfold lenOf nTasks at *
  omega

/-- The words a task ends with: `min (4096 (t + 1)) n`. -/
theorem lenOf_add {n t : Nat} (ht : t < nTasks n) : 4096 * t + lenOf n t = min (4096 * (t + 1)) n := by
  unfold lenOf nTasks at *
  omega

/-- The last task ends with all `n` words. -/
theorem lenOf_last {n t : Nat} (ht : t + 1 = nTasks n) : 4096 * t + lenOf n t = n := by
  unfold lenOf nTasks at *
  omega

theorem nTasks_le {n : Nat} (hn : n < 2 ^ 61) : nTasks n < 2 ^ 50 := by
  unfold nTasks
  omega

/-- `(n + 4095) >> 12` is the task count below `2^61`. -/
theorem tasksS_eval [Kraken.Labels] {env : Env} (hn : (env.vars 26).toNat < 2 ^ 61) :
    tasksS.eval env = BitVec.ofNat 64 (nTasks (env.vars 26).toNat) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 12) = 12 := rfl
  show BinOp.apply .shr .W64 (BinOp.apply .add .W64 (env.vars 26) (BitVec.ofNat 64 4095)) (BitVec.ofNat 64 12) = _
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  change ((env.vars 26 + 4095#64) >>> 12).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  unfold nTasks
  simp only [Width.bits] at *
  omega

/-! ## The buffer's words -/

section
variable {g : Nat → BitVec 64}

/-- `Done` reads ghosts 22 only. -/
theorem Done.congr {g' : Nat → BitVec 64} {d : MachineData} {j : Nat} (h : Done g d j) (h22 : g' 22 = g 22) :
    Done g' d j := by
  intro i hi
  rw [h22]
  exact h i hi

theorem Done.mono {d : MachineData} {j j' : Nat} (h : Done g d j) (hj : j' ≤ j) : Done g d j' :=
  fun i hi => h i (by omega)

/-- The buffer's byte `i` past word `w`'s start. -/
theorem buf_addr (hnw : (g 22).toNat + 8 * nOf g ≤ 2 ^ 64) {w i : Nat} (hw : 8 * w + i < 8 * nOf g) :
    (g 22 + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 i).toNat = (g 22).toNat + 8 * w + i := by
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- **The written words across a change of memory** off the words `[j, j + m)` and off a set `W` apart from the
buffer: kept. -/
theorem Done.keep {d d' : MachineData} {j m : Nat} (h : Done g d j) (hnw : (g 22).toNat + 8 * nOf g ≤ 2 ^ 64)
    (hjn : j + m ≤ nOf g) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem fun q => W q ∨ InRange (g 22 + BitVec.ofNat 64 (8 * j)) (8 * m) q)
    (hW : ∀ q, W q → ¬ InRange (g 22) (8 * nOf g) q) : Done g d' j := by
  intro i hi
  refine (h i hi).of_agree fun l hl => hs _ fun hw => ?_
  have ha : (g 22 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 l).toNat = (g 22).toNat + 8 * i + l :=
    buf_addr hnw (by omega)
  rcases hw with hw | hw
  · refine hW _ hw ((inRange_iff hnw).mpr ⟨by omega, by omega⟩)
  · have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by
      rw [h0] at hw
      exact absurd hw (by unfold InRange; simp)
    have hj : (g 22 + BitVec.ofNat 64 (8 * j)).toNat = (g 22).toNat + 8 * j := by
      have := buf_addr (g := g) (w := j) (i := 0) hnw (by omega)
      simpa using this
    rw [inRange_iff (by omega)] at hw
    omega

end

/-! ## The runtime across the inline path's walks -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}

/-- **`RunB` across a walk that writes only bytes of blocks handed out along the fragment.** -/
theorem RunB.walkBuf (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) {σ : RtState} (hr : RunB rt σs T pool wp cell sc m0 σ st.data)
    (hm : Match (A.envAt k g st.data) S' st1.data) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S' lim = true)
    (hW : ∀ q, InLim (A.envAt k g st.data) lim q → ∃ bf, FreshK σs σ m0 bf st.data ∧ InRange bf.1 bf.2 q) :
    RunB rt σs T pool wp cell sc m0 σ st1.data := by
  have hs := hm.sameOutside_within hA.wf hw
  refine ⟨hr.1.frame (hm.kept_ro hA.wf) hs fun p hp => ?_, hr.2.1, fun q hq hsm => ?_⟩
  · obtain ⟨bf, hf, hin⟩ := hW p hp
    obtain ⟨-, hoff⟩ := RunW.fresh h hr.toW hA.kept hf hin
    refine ⟨hoff.1, fun l hl i hi he => hoff.2.1 l hl i hi ?_⟩
    rw [← he]
    unfold InRange
    simp
  · rw [hs q fun hw => ?_]
    · exact hr.2.2 q hq hsm
    · obtain ⟨bf, hf, hin⟩ := hW q hw
      exact FreshK_byte hf hin hsm (ready_off h hS hq).1

/-- **The heap part `Unm m0` adds nothing** to `At2`'s frame. -/
theorem At2.dropUnm {fsz : Nat} (hA : At2 k m0 fsz Out (fun _ a => Unm m0 a) A P g st) :
    At2 k m0 fsz Out (fun _ _ => False) A P g st :=
  { hA with frame := hA.frame.mono fun _ hq => hq.imp_right fun h => h.elim (fun h => .inr (.inr h)) .inr }

end

/-! ## An edge of the inline path -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- The inline path's dispatch facts. -/
abbrev PDI (rt : Runtime) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (k : Nat)
    (tb : BitVec 64) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  PD rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0

/-- The inline path's outer memory. -/
abbrev OutI (S : Nat) (σs : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (tb : BitVec 64)
    (m0 : MachineData) : BitVec 64 → Prop :=
  OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0

/-- **A leaf of an inline walk at the next cut**: `PD` and the target's facts `Q'`, given the edge's check, its new
region `rD` (the turn's words, if any), the target's extra bounds and its facts. The walk writes only region `rD` of
the source, bytes of the buffer. -/
theorem inline_next (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {A B : Cut2} {rA rB : List (Nat × Nat)} {xb : List (Sym × Nat)} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}
    (hA : At2 k m0 8 (OutI S σs pool wp T sc tb m0) (fun _ _ => False) A
      (fun g d => PDI rt σs T pool wp cell sc k tb m0 g d ∧ Q g d) g st)
    (hAr : A.rs = rsD ++ rA) (hAa : A.aliases = aliasD) (hBr : B.rs = rsD ++ rB) (hBa : B.aliases = aliasD)
    (hBb : B.bounds = boundsD ++ xb) (hAd : A.dirty = dirtyD) (hBd : B.dirty = dirtyD)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 93 ≤ q.1)
    (hok : edgeOk2 σ A B rD S' (limI A) = true) (hcv : (A.dirty ++ dirtyD).all (covered σ [] A B) = true)
    (hw : writesWithin S' [(rD, 0, sizeAt A.toCut rD)] = true)
    (hbuf : ∀ q, InLim (A.envAt k g st.data) [(rD, 0, sizeAt A.toCut rD)] q →
      InRange (g 22) (8 * (g 26).toNat) q)
    (hfr : Fresh2 m0 st1.data (OutI S σs pool wp T sc tb m0) B (gOf σ (A.envAt k g st.data)) rD)
    (hxb : ∀ q ∈ xb, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st1.data)).toNat < q.2)
    (hQ : PDI rt σs T pool wp cell sc k tb m0 (gOf σ (A.envAt k g st.data)) st1.data →
      Q' (gOf σ (A.envAt k g st.data)) st1.data) :
    At2 k m0 8 (OutI S σs pool wp T sc tb m0) (fun _ _ => False) B
      (fun g d => PDI rt σs T pool wp cell sc k tb m0 g d ∧ Q' g d) (gOf σ (A.envAt k g st.data)) st1 := by
  obtain ⟨hP, -⟩ := hA.p
  obtain ⟨⟨⟨hB, σr, hrb, hbf⟩, -⟩, h83, -, -, h87⟩ := id hP
  have hit : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hg : ∀ j < 88, gOf σ (A.envAt k g st.data) j = g j := fun j hj =>
    gOf_low (n := 93) hσ _ (by omega)
  have h87' := (hg 87 (by decide)).trans h87
  have hAa' : A.aliases.lookup inTaskS = some (4, 0) := by rw [hAa]; rfl
  -- the walk's writes: bytes of the buffer, handed out along the fragment, or none
  have hbyte : ∀ q, InLim (A.envAt k g st.data) [(rD, 0, sizeAt A.toCut rD)] q →
      FreshK σs σr m0 (g 22, 8 * (g 26).toNat) st.data ∧ InRange (g 22) (8 * (g 26).toNat) q := fun q hq => by
    refine ⟨hbf.resolve_left fun h0 => ?_, hbuf q hq⟩
    have := hbuf q hq
    rw [h0] at this
    exact absurd this (by unfold InRange; simp)
  have hrun : RunB rt σs T pool wp cell sc m0 σr st1.data :=
    RunB.walkBuf h hS8 hA hrb hm hw fun q hq => ⟨(g 22, 8 * (g 26).toNat), hbyte q hq⟩
  have hP' : PDI rt σs T pool wp cell sc k tb m0 (gOf σ (A.envAt k g st.data)) st1.data :=
    hP.move hg hm.df hrun (hbf.imp id fun hf => hf.keep hf.1 (hm.kept_ro hA.wf))
  refine At2.dropUnm (At2.next_out (H' := fun _ a => Unm m0 a) hA hm hpc hok hfr
    (fun q hq => by
      rw [hBa] at hq
      exact aliasD_at hA hAr hAa' hBr hg h87' _ q hq)
    (fun q hq => by
      rw [hBb] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact boundsD_at h hA (B := { B with bounds := boundsD }) (by show B.rs[0]? = _; rw [hBr]; rfl)
          (by show B.rs[rLcpi0]? = _; rw [hBr]; rfl) rfl (hg 17 (by decide)) h87' st1.data q hq
      · exact hxb q hq)
    (fun q hq => ?_) ⟨hP', hQ hP'⟩)
  rcases hq with hq | hq
  · rcases inLim_append.mp hq with hq | hq
    · exact .inl (hBd ▸ covered_all (fun _ _ => rfl) hcv (inLim_append.mpr (.inl hq)))
    · unfold limI at hq
      rcases inLim_append.mp hq with hq | hq
      · exact .inl (hBd ▸ covered_all (fun _ _ => rfl) hcv (inLim_append.mpr (.inr (hAd ▸ hq))))
      · split at hq
        · obtain ⟨hf, hin⟩ := hbyte q hq
          obtain ⟨i, hi, rfl⟩ := inRange_eq hin
          rcases hf.2.2.2.2 i hi with ho | hu
          · exact .inr (.inr (outB_own h hS8 ho))
          · exact .inr (.inl hu)
        · obtain ⟨_, hx, -⟩ := hq
          cases hx
  · exact hq.elim

end

end

/-! ## The loop's conditions and counters -/

section
variable [Kraken.Labels] {env : Env}

theorem not_eval (x : SBool) : (SBool.not x).eval env = !(x.eval env) := rfl

/-- The next task is the last: `t + 1 = ⌈n / 4096⌉` modulo `2^64`. -/
theorem nextTask_eval {t : Nat} (h93 : env.vars 93 = BitVec.ofNat 64 t) (hn : (env.vars 26).toNat < 2 ^ 61) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.var 93) (.lit 1)) tasksS).eval env =
      decide ((t + 1) % 2 ^ 64 = nTasks (env.vars 26).toNat) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (env.vars 93) (BitVec.ofNat 64 1)) (tasksS.eval env) = _
  rw [tasksS_eval hn, h93]
  have hN := nTasks_le hn
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits] at *
  omega

/-- The task's next value, `t + 1`. -/
theorem next93_eval {t : Nat} (h93 : env.vars 93 = BitVec.ofNat 64 t) :
    (Sym.bin .add .W64 (.var 93) (.lit 1)).eval env = BitVec.ofNat 64 (t + 1) := by
  show BinOp.apply .add .W64 (env.vars 93) (BitVec.ofNat 64 1) = _
  rw [h93]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]

/-- The remainder loop's counter less one word, `m ≥ 1` words left. -/
theorem cnt104_eval {m : Nat} (h : env.vars 104 = BitVec.ofNat 64 (8 * m)) (hm : 1 ≤ m) (hm' : m < 2 ^ 60) :
    cnt104.eval env = BitVec.ofNat 64 (8 * (m - 1)) ∧
      (SBool.cmp .eq .W64 cnt104 (.lit 0)).eval env = decide (m = 1) := by
  have e : cnt104.eval env = BitVec.ofNat 64 (8 * (m - 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (env.vars 104) = _
    rw [h]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Width.bits] at *
    omega
  refine ⟨e, ?_⟩
  show CmpOp.apply .eq .W64 (cnt104.eval env) (BitVec.ofNat 64 0) = _
  rw [e]
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- `8 len - 8` below `24`: fewer than four words. -/
theorem ult24_eval {L : Nat} (h : env.vars 105 = BitVec.ofNat 64 (8 * L - 8)) (hL : L ≤ 4096) :
    (SBool.cmp .ult .W64 (.var 105) (.lit 24)).eval env = decide (L < 4) := by
  show CmpOp.apply .ult .W64 (env.vars 105) (BitVec.ofNat 64 24) = _
  rw [h]
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.ult, decide_eq_true_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits] at *
  omega

/-- The unrolled loop's end, `p + 8 len`. -/
theorem end106_eval {p : BitVec 64} {L : Nat} (h100 : env.vars 100 = p) (h101 : env.vars 101 = BitVec.ofNat 64 L) : end106.eval env = p + BitVec.ofNat 64 (8 * L) := by
  show BinOp.apply .add .W64 (env.vars 100) (BinOp.apply .mul .W64 (env.vars 101) (BitVec.ofNat 64 8)) = _
  rw [h100, h101]
  simp only [BinOp.apply, low_W64, ext_W64]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits] at *
  omega

end

/-! ## The turn's words -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- A fill cut's region `rD`: the turn's `n` bytes at ghost 103. -/
theorem regions_rD {B : Cut2} {n : Nat} (hBr : B.rs = rsD ++ [(103, n)]) (g : Nat → BitVec 64) (d : MachineData) :
    (B.envAt k g d).regions[rD]? = some (g 103, n) := by
  show (B.regions g)[rD]? = _
  rw [Cut.regions_get, hBr]
  rfl

omit [Host] in
/-- A byte of `[(rD, 0, n)]` is one of region `rD`'s. -/
theorem inLim_rD [Kraken.Labels] {env : Env} {b : BitVec 64} {n : Nat} (hb : env.regions[rD]? = some (b, n))
    (hnw : b.toNat + n ≤ 2 ^ 64) {q : BitVec 64} (hq : InLim env [(rD, 0, n)] q) : InRange b n q := by
  obtain ⟨p, hp, b', sz, hb', h1, h2⟩ := hq
  rw [List.mem_singleton] at hp
  subst hp
  rw [hb] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  exact (inRange_iff hnw).mpr ⟨by simpa using h1, h2⟩

omit [Host] in
/-- Word `w`'s `sz` bytes are the buffer's. -/
theorem inBuf {g : Nat → BitVec 64} {w sz : Nat}
    (hw : 8 * w + sz ≤ 8 * nOf g) {q : BitVec 64} (hq : InRange (g 22 + BitVec.ofNat 64 (8 * w)) sz q) :
    InRange (g 22) (8 * nOf g) q := by
  obtain ⟨i, hi, rfl⟩ := inRange_eq hq
  rw [add_ofNat_add]
  exact inR _ (by omega)

/-- **The turn's words, new at a fill cut** (region `rD`, born): `sz` bytes of the buffer from word `w`, handed out
along the fragment, so data memory, apart from the dispatch's regions (each data memory at the start and none of the
runtime's), and the runtime's at the start or not data memory then. -/
theorem fresh_buf (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) {rest : List (Nat × Nat)} (hAr : A.rs = rsD ++ rest) (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h83 : g 83 = pool) (h87 : g 87 = addrOf ".LCPI325_0") {B : Cut2} {sz : Nat} (hBr : B.rs = rsD ++ [(103, sz)])
    (hBb : rD ∈ B.born) {g' : Nat → BitVec 64} (he : ∀ j < 88, g' j = g j) {σ : RtState} {d : MachineData}
    (hf : FreshK σs σ m0 (g 22, 8 * nOf g) d) {w : Nat} (hsz : 0 < sz) (hw : 8 * w + sz ≤ 8 * nOf g)
    (h103 : g' 103 = g 22 + BitVec.ofNat 64 (8 * w)) :
    Fresh2 m0 d (OutI S σs pool wp T sc tb m0) B g' rD := by
  have hnw : (g 22).toNat + 8 * nOf g ≤ 2 ^ 64 := hf.2.2.2.1
  have hb : (g 22 + BitVec.ofNat 64 (8 * w)).toNat = (g 22).toNat + 8 * w := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hnwW : NoWrap (g 22 + BitVec.ofNat 64 (8 * w)) sz := by unfold NoWrap; omega
  have h21 : (B.regions g')[21]? = some (g 22 + BitVec.ofNat 64 (8 * w), sz) := by
    rw [Cut.regions_get, hBr, ← h103]; rfl
  have h22 : ∀ r b n, 22 ≤ r → (B.regions g')[r]? ≠ some (b, n) := fun r b n hr hb => by
    rw [Cut.regions_get, hBr, List.getElem?_eq_none (by simp [rsD, rs1, labR]; omega)] at hb
    cases hb
  -- a byte of the turn's words that was data memory at the start was the runtime's
  have off : ∀ p, InRange (g 22 + BitVec.ofNat 64 (8 * w)) sz p → (m0.dmem.get? p).isSome → ¬ σs.own p → False :=
    fun p hp hs ho => FreshK_byte hf (inBuf hw hp) hs ho
  intro r hr b n hbr
  rcases (show r = 21 ∨ 22 ≤ r by have : rD = 21 := rfl; omega) with rfl | hr2
  · rw [h21] at hbr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
    refine ⟨fun i hi => ?_, hnwW, fun r2 b2 n2 hne hb2 _ => ?_, fun hn => absurd hBb hn, fun _ i hi => ?_⟩
    · rw [add_ofNat_add]
      exact hf.2.2.1 _ (by omega)
    · rcases (show r2 < 19 ∨ r2 = 19 ∨ r2 = 20 ∨ r2 = 21 ∨ 22 ≤ r2 by omega) with hr2 | rfl | rfl | rfl | hr2
      · have hb2' : (A.regions g)[r2]? = some (b2, n2) := by rw [← regions_low hAr hBr he (by omega)]; exact hb2
        exact Fragment.apart_of_disjoint hsz (rsD_pos hAr (by omega) hb2') hnwW
          (hA.wf.noWrap r2 b2 n2 hb2') fun p h1 h2 => by
            obtain ⟨i, hi, rfl⟩ := inRange_eq h2
            have := b_off h hS8 (s1_regionOf hA hAr hAl hg hr2 hb2' hi)
            exact off _ h1 this.2.1 this.1
      · have hb2' : (A.regions g)[19]? = some (b2, n2) := by rw [← regions_low hAr hBr he (by omega)]; exact hb2
        rw [Cut.regions_get, hAr] at hb2'
        have hb2'' : some (g 83, 640) = some (b2, n2) := hb2'
        rw [h83] at hb2''
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2'')
        have hpp := h.2.2.2.2.1.2.1
        exact Fragment.apart_of_disjoint hsz (by decide) hnwW (hA.wf.noWrap 19 _ _ (by
          show (A.regions g)[19]? = _; rw [Cut.regions_get, hAr]; show some (g 83, 640) = _; rw [h83]))
          fun p h1 h2 => off p h1 (hpp.pool.2.2.2.2.2.2.2.2.2.2.2.1 _ (PoolW.mem (.inl h2)))
            (hpp.own _ (PoolW.mem (.inl h2)))
      · have hb2' : (A.regions g)[20]? = some (b2, n2) := by rw [← regions_low hAr hBr he (by omega)]; exact hb2
        rw [Cut.regions_get, hAr] at hb2'
        have hb2'' : some (g 87, 16) = some (b2, n2) := hb2'
        rw [h87] at hb2''
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2'')
        refine Fragment.apart_of_disjoint hsz (by decide) hnwW (lcpi0_ok (σ := σs) h hS8).1 fun p h1 h2 => ?_
        obtain ⟨r, hr, hin⟩ := lcpi_rod h2
        obtain ⟨i, hi, rfl⟩ := inRange_eq hin
        have := rod_facts h hr hi
        exact off _ h1 this.2.2.1 this.2.2.2
      · exact absurd rfl hne
      · exact absurd hb2 (h22 r2 b2 n2 hr2)
    · rcases hf.2.2.2.2 (8 * w + i) (by omega) with ho | hu
      · exact .inl (by rw [add_ofNat_add]; exact outB_own h hS8 ho)
      · refine .inr ?_
        rw [add_ofNat_add]
        exact Option.isNone_iff_eq_none.mp hu
  · exact absurd hbr (h22 r b n hr2)

omit [Host] in
/-- **The word a fill writes**: `Done` grows by the words `ws` at word `J`, the walk writing only region `rD` at
word `J`. -/
theorem Done.write {d d' : MachineData} {J m : Nat} (hD : Done g d J) (hnw : (g 22).toNat + 8 * nOf g ≤ 2 ^ 64)
    (hJ : J + m ≤ nOf g)
    (hs : SameOutside d.dmem d'.dmem fun q => InRange (g 22 + BitVec.ofNat 64 (8 * J)) (8 * m) q)
    (hnew : ∀ i < m, WordAt d'.dmem (g 22 + BitVec.ofNat 64 (8 * (J + i))) 8 (gWord (J + i)).toNat) :
    Done g d' (J + m) := by
  have hk : Done g d' J := hD.keep (m := m) hnw hJ (W := fun _ => False)
    (hs.mono fun q hq => .inr hq) fun _ h => h.elim
  intro i hi
  by_cases hiJ : i < J
  · exact hk i hiJ
  · have := hnew (i - J) (by omega)
    rwa [show J + (i - J) = i by omega] at this

end

/-! ## The remainder loop -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **The remainder loop's turn** (`c479`): word `j` written; on to word `j + 1`, to the unrolled loop, or, the
chunk written, to the next task or `split_stack`'s start. -/
theorem c479_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {t j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutI S σs pool wp T sc tb m0) (fun _ _ => False) c479
      (fun g d => PDI rt σs T pool wp cell sc k tb m0 g d ∧ Rem t j g d) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, At2 k m0 8 (OutI S σs pool wp T sc tb m0) (fun _ _ => False) c479
        (fun g d => PDI rt σs T pool wp cell sc k tb m0 g d ∧ Rem t (j + 1) g d) g st2) ∨
      (∃ g, At2 k m0 8 (OutI S σs pool wp T sc tb m0) (fun _ _ => False) c501
        (fun g d => PDI rt σs T pool wp cell sc k tb m0 g d ∧ Unr t (j + 1) g d) g st2) ∨
      (∃ g, At2 k m0 8 (OutI S σs pool wp T sc tb m0) (fun _ _ => False) c377
        (fun g d => PDI rt σs T pool wp cell sc k tb m0 g d ∧ TaskAt (t + 1) g d) g st2) ∨
      (∃ g, At2 k m0 8 (OutI S σs pool wp T sc tb m0) (fun _ _ => False) c339
        (fun g d => PDI rt σs T pool wp cell sc k tb m0 g d ∧ Done g d (nOf g)) g st2)) st := by
  obtain ⟨hP, ht64, h93, htN, h100, h101, hjr, h103, h96, h104, h105, hD⟩ := hA.p
  obtain ⟨⟨⟨hB, σr, -, hbf⟩, -⟩, h83, -, -, h87⟩ := id hP
  have hn61 : nOf g < 2 ^ 61 := hB.2.2.2.2.2
  have hN := nTasks_le hn61
  have hL4 := lenOf_le (nOf g) t
  have hLn : 4096 * t + lenOf (nOf g) t ≤ nOf g := by
    have := lenOf_add htN
    omega
  have hf : FreshK σs σr m0 (g 22, 8 * nOf g) st.data := hbf.resolve_left fun h0 => by
    have : nOf g = 0 := by simp [nOf, h0]
    unfold nTasks at htN
    omega
  have hnw : (g 22).toNat + 8 * nOf g ≤ 2 ^ 64 := hf.2.2.2.1
  have hg3 : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel := ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  -- word `j`'s address
  have hJ : g 103 = g 22 + BitVec.ofNat 64 (8 * (4096 * t + j)) := by
    rw [h103, h100, add_ofNat_add, Nat.mul_add]
  have hreg := regions_rD (k := k) (B := c479) (n := 8) rfl g st.data
  have hbuf : ∀ q, InLim (c479.envAt k g st.data) [(rD, 0, 8)] q → InRange (g 22) (8 * (g 26).toNat) q :=
    fun q hq => inBuf (w := 4096 * t + j) (by omega) (hJ ▸ inLim_rD hreg (hA.wf.noWrap _ _ _ hreg) hq)
  -- the word the turn writes, at any leaf
  have word : ∀ {S' : SState} {st1 : MachineState}, Match (c479.envAt k g st.data) S' st1.data →
      S'.mem = [⟨rD, 0, 8, .var 96⟩] → writesWithin S' [(rD, 0, sizeAt c479.toCut rD)] = true ∧
        Done g st1.data (4096 * t + (j + 1)) := fun {S'} {st1} hm hmem => by
    have hw : writesWithin S' [(rD, 0, sizeAt c479.toCut rD)] = true := by
      unfold writesWithin; rw [hmem]; rfl
    refine ⟨hw, ?_⟩
    have hs := hm.sameOutside_within hA.wf hw
    rw [← Nat.add_assoc]
    refine hD.write hnw (m := 1) (by omega) (hs.mono fun q hq => ?_) fun i hi => ?_
    · have := inLim_rD hreg (hA.wf.noWrap _ _ _ hreg) hq
      rwa [hJ] at this
    · obtain rfl : i = 0 := by omega
      have hw8 := ProverAsm.Runtime.X64.Reserve.wordAt_at hm hreg (off := 0) (by omega) (v := .var 96)
        fun t ht => by rw [hmem]; simp [findWrite, ht]
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hJ] at hw8
      rw [Nat.add_zero]
      exact (show ((Sym.var 96).eval (c479.envAt k g st.data)).toNat = (gWord (4096 * t + j)).toNat by
        rw [← h96]; rfl) ▸ hw8
  have hok := w479_ok
  rw [w479] at hok
  simp only [Option.getD_some, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hok
  obtain ⟨k0, k1, k2, k3⟩ := hok
  simp only [leafOkI, cutI, Bool.and_eq_true] at k0 k1 k2 k3
  obtain ⟨σ0, σ377, σ339, σ501, m0', m1', m2'⟩ := w479_facts
  rw [σ0] at k0
  rw [σ339] at k1
  rw [σ377] at k2
  rw [σ501] at k3
  -- the target's ghosts below 88 are the source's
  have hlow : ∀ {σ : List (Nat × Sym)}, (∀ q ∈ σ, 93 ≤ q.1) → ∀ j < 88,
      gOf σ (c479.envAt k g st.data) j = g j := fun hσ j hj => gOf_low (n := 93) hσ _ (by omega)
  have hnext : gOf [(96, stepS (.var 96)), (103, .ptr rD 8)] (c479.envAt k g st.data) 103 =
      g 22 + BitVec.ofNat 64 (8 * (4096 * t + (j + 1))) := by
    show (Sym.ptr rD ((8 : Nat) : Int)).eval (c479.envAt k g st.data) = _
    rw [eval_ptr hreg 8, hJ, add_ofNat_add]
    congr 2
  have hnext' : gOf [(96, stepS (.var 96)), (103, .ptr rD 8), (104, cnt104)]
      (c479.envAt k g st.data) 103 = g 22 + BitVec.ofNat 64 (8 * (4096 * t + (j + 1))) := hnext
  have hnext501 : gOf [(96, stepS (.var 96)), (103, .ptr rD 8), (106, end106)]
      (c479.envAt k g st.data) 103 = g 22 + BitVec.ofNat 64 (8 * (4096 * t + (j + 1))) := hnext
  have hw96 : (stepS (.var 96)).eval (c479.envAt k g st.data) = gWord (4096 * t + (j + 1)) := by
    rw [ProverX64V3Clmul.Pool.GPowers.eval_stepS]
    show mulByG (g 96) = _
    rw [h96]
    rfl
  have hm1 : 1 ≤ lenOf (nOf g) t % 4 - j := by omega
  have hcnt := cnt104_eval (env := c479.envAt k g st.data) (m := lenOf (nOf g) t % 4 - j) h104 hm1 (by omega)
  have hult := ult24_eval (env := c479.envAt k g st.data) (L := lenOf (nOf g) t) h105 hL4
  have htask : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 93) (.lit 1)) tasksS).eval (c479.envAt k g st.data) =
      decide ((t + 1) % 2 ^ 64 = nTasks (nOf g)) := nextTask_eval h93 hn61
  refine At2.walk (cuts := cutsI) (jt := jt) hp hA w479 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_, trivial⟩
  · -- word `j + 1`, in the remainder loop
    obtain ⟨hm, ⟨hc, -⟩, hpc⟩ := hl
    obtain ⟨hw, hD1⟩ := word hm m0'
    have hc' : (SBool.not (SBool.cmp .eq .W64 cnt104 (.lit 0))).eval (c479.envAt k g st.data) = true := hc
    rw [not_eval, hcnt.2] at hc'
    have hj1 : j + 1 < lenOf (nOf g) t % 4 := by simp at hc'; omega
    refine .done _ (.inl ⟨_, inline_next (A := c479) (B := c479) (rA := [(103, 8)]) (rB := [(103, 8)]) (xb := [])
      (S' := w479.S0) (σ := [(96, stepS (.var 96)), (103, .ptr rD 8), (104, cnt104)]) h hS8 hA rfl rfl rfl rfl
      (List.append_nil _).symm rfl rfl hm hpc (by decide) k0.1 k0.2 hw hbuf (fresh_buf h hS8 hA rfl rfl hg3 h83 h87 (B := c479) rfl (by decide)
        (hlow (by decide)) (hf.keep hf.1 (hm.kept_ro hA.wf)) (w := 4096 * t + (j + 1)) (by decide) (by omega) hnext')
      (fun _ h => by cases h) fun _ => ⟨ht64, h93, htN, h100, h101, hj1, ?_, hw96 ▸ rfl, ?_, h105, hD1.congr rfl⟩⟩)
    · show gOf _ _ 103 = g 100 + _
      rw [hnext', h100, add_ofNat_add, Nat.mul_add]
    · show cnt104.eval _ = _
      rw [hcnt.1]
      congr 2
  · -- the chunk written, the last task: `split_stack`'s start
    obtain ⟨hm, ⟨hc1, hc2, hc3, -⟩, hpc⟩ := hl
    obtain ⟨hw, hD1⟩ := word hm m1'
    have hc1' : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 93) (.lit 1)) tasksS).eval (c479.envAt k g st.data) = true :=
      hc1
    have hc3' : (SBool.not (SBool.cmp .eq .W64 cnt104 (.lit 0))).eval (c479.envAt k g st.data) = false := hc3
    rw [htask] at hc1'
    rw [hult] at hc2
    rw [not_eval, hcnt.2] at hc3'
    simp only [decide_eq_true_eq, Bool.not_eq_false'] at hc1' hc2 hc3'
    have hlast : t + 1 = nTasks (nOf g) := by rw [Nat.mod_eq_of_lt (by omega)] at hc1'; exact hc1'
    have hjL : j + 1 = lenOf (nOf g) t := by omega
    refine .done _ (.inr (.inr (.inr ⟨_, inline_next (A := c479) (B := c339) (rA := [(103, 8)]) (rB := [])
      (xb := []) (S' := w479.S1) (σ := []) h hS8 hA rfl rfl (List.append_nil _).symm rfl
      (List.append_nil _).symm rfl rfl hm hpc (by decide) k1.1 k1.2 hw hbuf (fresh2_none (by decide))
      (fun _ h => by cases h) fun _ => ?_⟩)))
    have := hD1.congr (g' := gOf [] (c479.envAt k g st.data)) rfl
    rwa [hjL, lenOf_last hlast] at this
  · -- the chunk written: the next task
    obtain ⟨hm, ⟨hc1, hc2, hc3, -⟩, hpc⟩ := hl
    obtain ⟨hw, hD1⟩ := word hm m1'
    have hc1' : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 93) (.lit 1)) tasksS).eval (c479.envAt k g st.data) = false :=
      hc1
    have hc3' : (SBool.not (SBool.cmp .eq .W64 cnt104 (.lit 0))).eval (c479.envAt k g st.data) = false := hc3
    rw [htask] at hc1'
    rw [hult] at hc2
    rw [not_eval, hcnt.2] at hc3'
    simp only [decide_eq_false_iff_not, decide_eq_true_eq, Bool.not_eq_false'] at hc1' hc2 hc3'
    have hnl : t + 1 < nTasks (nOf g) := by rw [Nat.mod_eq_of_lt (by omega)] at hc1'; omega
    have hjL : j + 1 = lenOf (nOf g) t := by omega
    refine .done _ (.inr (.inr (.inl ⟨_, inline_next (A := c479) (B := c377) (rA := [(103, 8)]) (rB := [])
      (xb := []) (S' := w479.S1) (σ := [(93, .bin .add .W64 (.var 93) (.lit 1))]) h hS8 hA rfl rfl
      (List.append_nil _).symm rfl (List.append_nil _).symm rfl rfl hm hpc (by decide) k2.1 k2.2 hw hbuf (fresh2_none (by decide))
      (fun _ h => by cases h) fun _ => ⟨by omega, next93_eval h93, .inl hnl, ?_⟩⟩)))
    have := hD1.congr (g' := gOf [(93, .bin .add .W64 (.var 93) (.lit 1))] (c479.envAt k g st.data)) rfl
    rwa [hjL, lenOf_add htN] at this
  · -- the remainder written, on to the unrolled loop
    obtain ⟨hm, ⟨hc2, hc3, -⟩, hpc⟩ := hl
    obtain ⟨hw, hD1⟩ := word hm m2'
    have hc3' : (SBool.not (SBool.cmp .eq .W64 cnt104 (.lit 0))).eval (c479.envAt k g st.data) = false := hc3
    rw [hult] at hc2
    rw [not_eval, hcnt.2] at hc3'
    simp only [decide_eq_false_iff_not, Bool.not_eq_false', decide_eq_true_eq] at hc2 hc3'
    have hj4 : j + 1 + 4 ≤ lenOf (nOf g) t := by omega
    refine .done _ (.inr (.inl ⟨_, inline_next (A := c479) (B := c501) (rA := [(103, 8)]) (rB := [(103, 32)])
      (xb := []) (S' := w479.S2) (σ := [(96, stepS (.var 96)), (103, .ptr rD 8), (106, end106)]) h hS8 hA rfl rfl rfl
      rfl (List.append_nil _).symm rfl rfl hm hpc (by decide) k3.1 k3.2 hw hbuf (fresh_buf h hS8 hA rfl rfl hg3 h83 h87 (B := c501) rfl (by decide)
        (hlow (by decide)) (hf.keep hf.1 (hm.kept_ro hA.wf)) (w := 4096 * t + (j + 1)) (by decide) (by omega)
        hnext501)
      (fun _ h => by cases h) fun _ => ⟨ht64, h93, htN, h100, h101, show j + 1 < lenOf (nOf g) t by omega,
        show (j + 1) % 4 = lenOf (nOf g) t % 4 by omega, ?_, hw96 ▸ rfl, ?_, hD1.congr rfl⟩⟩))
    · show gOf _ _ 103 = g 100 + _
      rw [hnext501, h100, add_ofNat_add, Nat.mul_add]
    · show end106.eval (c479.envAt k g st.data) = g 100 + BitVec.ofNat 64 (8 * lenOf (nOf g) t)
      exact end106_eval rfl h101

end

/-! ## The unrolled loop -/

section
variable [Kraken.Labels] {env : Env}

/-- **A word's `mul_by_g` with the mask of the word before it doubled**: `(x + x)`'s top bit is `mul_by_g x`'s. -/
theorem pairStep_eval {x y : Sym} (hy : y.eval env = mulByG (x.eval env)) :
    (Sym.bin .xor .W64 (maskS (.bin .add .W64 x x)) (.bin .add .W64 y y)).eval env = mulByG (y.eval env) := by
  have hm : ((Sym.bin .add .W64 x x).eval env).msb = (y.eval env).msb := by
    show (BinOp.apply .add .W64 (x.eval env) (x.eval env)).msb = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hy, ProverX64V3Clmul.Pool.GPowers.msb_mulByG, ProverX64V3Clmul.Pool.GPowers.add_self_eq]
  show BinOp.apply .xor .W64 ((maskS _).eval env) (BinOp.apply .add .W64 (y.eval env) (y.eval env)) = _
  rw [ProverX64V3Clmul.Pool.GPowers.eval_maskS, hm]
  simp only [BinOp.apply, low_W64, ext_W64, ProverX64V3Clmul.Pool.GPowers.add_self_eq, mulByG]
  exact BitVec.xor_comm _ _

/-- `pairStep_eval` with the `xor`'s operands swapped. -/
theorem pairStep_eval' {x y : Sym} (hy : y.eval env = mulByG (x.eval env)) :
    (Sym.bin .xor .W64 (.bin .add .W64 y y) (maskS (.bin .add .W64 x x))).eval env = mulByG (y.eval env) := by
  rw [← pairStep_eval hy]
  show BinOp.apply .xor .W64 _ _ = BinOp.apply .xor .W64 _ _
  simp only [BinOp.apply, low_W64, ext_W64]
  exact BitVec.xor_comm _ _

/-- The unrolled loop's words from `gWord J`. -/
theorem fv_eval {J : Nat} (h96 : env.vars 96 = gWord J) :
    fv1.eval env = gWord (J + 1) ∧ fv2.eval env = gWord (J + 2) ∧ fv3.eval env = gWord (J + 3) ∧
      fv4.eval env = gWord (J + 4) := by
  have e1 : fv1.eval env = mulByG ((Sym.var 96).eval env) := ProverX64V3Clmul.Pool.GPowers.eval_stepS env _
  have e2 : fv2.eval env = mulByG (fv1.eval env) := pairStep_eval e1
  have e3 : fv3.eval env = mulByG (fv2.eval env) := pairStep_eval e2
  have e4 : fv4.eval env = mulByG (fv3.eval env) := pairStep_eval' e3
  have e0 : (Sym.var 96).eval env = gWord J := h96
  rw [e0] at e1
  rw [e1] at e2
  rw [e2] at e3
  rw [e3] at e4
  exact ⟨e1, e2, e3, e4⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **The unrolled loop's turn** (`c501`): words `j` to `j + 3` written; on to word `j + 4` or, the chunk written,
to the next task or `split_stack`'s start. -/
theorem c501_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {t j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutI S σs pool wp T sc tb m0) (fun _ _ => False) c501
      (fun g d => PDI rt σs T pool wp cell sc k tb m0 g d ∧ Unr t j g d) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, At2 k m0 8 (OutI S σs pool wp T sc tb m0) (fun _ _ => False) c501
        (fun g d => PDI rt σs T pool wp cell sc k tb m0 g d ∧ Unr t (j + 4) g d) g st2) ∨
      (∃ g, At2 k m0 8 (OutI S σs pool wp T sc tb m0) (fun _ _ => False) c377
        (fun g d => PDI rt σs T pool wp cell sc k tb m0 g d ∧ TaskAt (t + 1) g d) g st2) ∨
      (∃ g, At2 k m0 8 (OutI S σs pool wp T sc tb m0) (fun _ _ => False) c339
        (fun g d => PDI rt σs T pool wp cell sc k tb m0 g d ∧ Done g d (nOf g)) g st2)) st := by
  obtain ⟨hP, ht64, h93, htN, h100, h101, hjL, hjm, h103, h96, h106, hD⟩ := hA.p
  obtain ⟨⟨⟨hB, σr, -, hbf⟩, -⟩, h83, -, -, h87⟩ := id hP
  have hn61 : nOf g < 2 ^ 61 := hB.2.2.2.2.2
  have hN := nTasks_le hn61
  have hL4 := lenOf_le (nOf g) t
  have hLn : 4096 * t + lenOf (nOf g) t ≤ nOf g := by
    have := lenOf_add htN
    omega
  have hj4 : j + 4 ≤ lenOf (nOf g) t := by omega
  have hf : FreshK σs σr m0 (g 22, 8 * nOf g) st.data := hbf.resolve_left fun h0 => by
    have : nOf g = 0 := by simp [nOf, h0]
    unfold nTasks at htN
    omega
  have hnw : (g 22).toNat + 8 * nOf g ≤ 2 ^ 64 := hf.2.2.2.1
  have hg3 : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel := ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  have hJ : g 103 = g 22 + BitVec.ofNat 64 (8 * (4096 * t + j)) := by
    rw [h103, h100, add_ofNat_add, Nat.mul_add]
  have hreg := regions_rD (k := k) (B := c501) (n := 32) rfl g st.data
  have hbuf : ∀ q, InLim (c501.envAt k g st.data) [(rD, 0, 32)] q → InRange (g 22) (8 * (g 26).toNat) q :=
    fun q hq => inBuf (w := 4096 * t + j) (by omega) (hJ ▸ inLim_rD hreg (hA.wf.noWrap _ _ _ hreg) hq)
  obtain ⟨e1, e2, e3, e4⟩ := fv_eval (env := c501.envAt k g st.data) (J := 4096 * t + j) h96
  -- the four words the turn writes, at any leaf
  have word : ∀ {S' : SState} {st1 : MachineState}, Match (c501.envAt k g st.data) S' st1.data →
      S'.mem = [⟨rD, 24, 8, fv3⟩, ⟨rD, 16, 8, fv2⟩, ⟨rD, 8, 8, fv1⟩, ⟨rD, 0, 8, .var 96⟩] →
      writesWithin S' [(rD, 0, sizeAt c501.toCut rD)] = true ∧ Done g st1.data (4096 * t + (j + 4)) :=
      fun {S'} {st1} hm hmem => by
    have hw : writesWithin S' [(rD, 0, sizeAt c501.toCut rD)] = true := by
      unfold writesWithin; rw [hmem]; rfl
    refine ⟨hw, ?_⟩
    have hs := hm.sameOutside_within hA.wf hw
    rw [← Nat.add_assoc]
    refine hD.write hnw (m := 4) (by omega) (hs.mono fun q hq => ?_) fun i hi => ?_
    · have := inLim_rD hreg (hA.wf.noWrap _ _ _ hreg) hq
      rwa [hJ] at this
    · have addr : ∀ i, g 103 + BitVec.ofNat 64 (8 * i) = g 22 + BitVec.ofNat 64 (8 * (4096 * t + j + i)) :=
        fun i => by rw [hJ, add_ofNat_add, Nat.mul_add 8 (4096 * t + j) i]
      have w := fun (o : Nat) (v : Sym) (hv : ∀ u < 8, findWrite rD (o + u) S'.mem = some (v, u)) (ho : o + 8 ≤ 32) =>
        ProverAsm.Runtime.X64.Reserve.wordAt_at hm hreg (off := o) ho hv
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      · have := w 0 (.var 96) (by rw [hmem]; decide) (by omega)
        rwa [show 0 = 8 * 0 from rfl, addr 0, show (Sym.var 96).eval (c501.envAt k g st.data) = gWord (4096 * t + j + 0)
          from h96] at this
      · have := w 8 fv1 (by rw [hmem]; decide) (by omega)
        rwa [show 8 = 8 * 1 from rfl, addr 1, e1] at this
      · have := w 16 fv2 (by rw [hmem]; decide) (by omega)
        rwa [show 16 = 8 * 2 from rfl, addr 2, e2] at this
      · have := w 24 fv3 (by rw [hmem]; decide) (by omega)
        rwa [show 24 = 8 * 3 from rfl, addr 3, e3] at this
  have hok := w501_ok
  rw [w501] at hok
  simp only [Option.getD_some, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hok
  obtain ⟨k0, k1, k2⟩ := hok
  simp only [leafOkI, cutI, Bool.and_eq_true] at k0 k1 k2
  obtain ⟨σ0, σ377, σ339, m0', m1'⟩ := w501_facts
  rw [σ0] at k0
  rw [σ339] at k1
  rw [σ377] at k2
  have hlow : ∀ {σ : List (Nat × Sym)}, (∀ q ∈ σ, 93 ≤ q.1) → ∀ j < 88,
      gOf σ (c501.envAt k g st.data) j = g j := fun hσ j hj => gOf_low (n := 93) hσ _ (by omega)
  have hnext : gOf [(96, fv4), (103, .ptr rD 32)] (c501.envAt k g st.data) 103 =
      g 22 + BitVec.ofNat 64 (8 * (4096 * t + (j + 4))) := by
    show (Sym.ptr rD ((32 : Nat) : Int)).eval (c501.envAt k g st.data) = _
    rw [eval_ptr hreg 32, hJ, add_ofNat_add]
    congr 2
  -- the turn's end against the chunk's: `j + 4 = len`
  have hend : (SBool.cmp .eq .W64 (.ptr rD 32) (.var 106)).eval (c501.envAt k g st.data) =
      decide (j + 4 = lenOf (nOf g) t) := by
    show CmpOp.apply .eq .W64 ((Sym.ptr rD ((32 : Nat) : Int)).eval (c501.envAt k g st.data)) (g 106) = _
    rw [eval_ptr hreg 32, hJ, add_ofNat_add, h106, h100, add_ofNat_add]
    simp only [CmpOp.apply, low_W64]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have htask : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 93) (.lit 1)) tasksS).eval (c501.envAt k g st.data) =
      decide ((t + 1) % 2 ^ 64 = nTasks (nOf g)) := nextTask_eval h93 hn61
  refine At2.walk (cuts := cutsI) (jt := jt) hp hA w501 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_, trivial⟩
  · -- words `j + 4` on
    obtain ⟨hm, ⟨hc, -⟩, hpc⟩ := hl
    obtain ⟨hw, hD1⟩ := word hm m0'
    have hc' : (SBool.not (SBool.cmp .eq .W64 (.ptr rD 32) (.var 106))).eval (c501.envAt k g st.data) = true := hc
    rw [not_eval, hend] at hc'
    have hj8 : j + 8 ≤ lenOf (nOf g) t := by
      have hne : ¬ j + 4 = lenOf (nOf g) t := fun he => by simp [he] at hc'
      omega
    refine .done _ (.inl ⟨_, inline_next (A := c501) (B := c501) (rA := [(103, 32)]) (rB := [(103, 32)]) (xb := [])
      (S' := w501.S0) (σ := [(96, fv4), (103, .ptr rD 32)]) h hS8 hA rfl rfl rfl rfl (List.append_nil _).symm rfl rfl
      hm hpc (by decide) k0.1 k0.2 hw hbuf (fresh_buf h hS8 hA rfl rfl hg3 h83 h87 (B := c501) rfl (by decide)
        (hlow (by decide)) (hf.keep hf.1 (hm.kept_ro hA.wf)) (w := 4096 * t + (j + 4)) (by decide) (by omega) hnext)
      (fun _ h => by cases h) fun _ => ⟨ht64, h93, htN, h100, h101, show j + 4 < lenOf (nOf g) t by omega,
        show (j + 4) % 4 = lenOf (nOf g) t % 4 by omega, ?_, e4, h106, hD1.congr rfl⟩⟩)
    show gOf _ _ 103 = g 100 + _
    rw [hnext, h100, add_ofNat_add, Nat.mul_add]
  · -- the chunk written, the last task
    obtain ⟨hm, ⟨hc1, hc, -⟩, hpc⟩ := hl
    obtain ⟨hw, hD1⟩ := word hm m1'
    have hc1' : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 93) (.lit 1)) tasksS).eval (c501.envAt k g st.data) = true :=
      hc1
    have hc' : (SBool.not (SBool.cmp .eq .W64 (.ptr rD 32) (.var 106))).eval (c501.envAt k g st.data) = false := hc
    rw [htask] at hc1'
    rw [not_eval, hend] at hc'
    simp only [decide_eq_true_eq, Bool.not_eq_false'] at hc1' hc'
    have hlast : t + 1 = nTasks (nOf g) := by rw [Nat.mod_eq_of_lt (by omega)] at hc1'; exact hc1'
    refine .done _ (.inr (.inr ⟨_, inline_next (A := c501) (B := c339) (rA := [(103, 32)]) (rB := []) (xb := [])
      (S' := w501.S1) (σ := []) h hS8 hA rfl rfl (List.append_nil _).symm rfl
      (List.append_nil _).symm rfl rfl hm hpc (by decide) k1.1 k1.2 hw hbuf (fresh2_none (by decide))
      (fun _ h => by cases h) fun _ => ?_⟩))
    have := hD1.congr (g' := gOf [] (c501.envAt k g st.data)) rfl
    rwa [hc', lenOf_last hlast] at this
  · -- the chunk written: the next task
    obtain ⟨hm, ⟨hc1, hc, -⟩, hpc⟩ := hl
    obtain ⟨hw, hD1⟩ := word hm m1'
    have hc1' : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 93) (.lit 1)) tasksS).eval (c501.envAt k g st.data) =
      false := hc1
    have hc' : (SBool.not (SBool.cmp .eq .W64 (.ptr rD 32) (.var 106))).eval (c501.envAt k g st.data) = false := hc
    rw [htask] at hc1'
    rw [not_eval, hend] at hc'
    simp only [decide_eq_false_iff_not, decide_eq_true_eq, Bool.not_eq_false'] at hc1' hc'
    have hnl : t + 1 < nTasks (nOf g) := by rw [Nat.mod_eq_of_lt (by omega)] at hc1'; omega
    refine .done _ (.inr (.inl ⟨_, inline_next (A := c501) (B := c377) (rA := [(103, 32)]) (rB := []) (xb := [])
      (S' := w501.S1) (σ := [(93, .bin .add .W64 (.var 93) (.lit 1))]) h hS8 hA rfl rfl (List.append_nil _).symm rfl
      (List.append_nil _).symm rfl rfl hm hpc (by decide) k2.1 k2.2 hw hbuf (fresh2_none (by decide))
      (fun _ h => by cases h) fun _ => ⟨show t + 1 < 2 ^ 64 by omega, next93_eval h93, .inl hnl, ?_⟩⟩))
    have := hD1.congr (g' := gOf [(93, .bin .add .W64 (.var 93) (.lit 1))] (c501.envAt k g st.data)) rfl
    rwa [hc', lenOf_add htN] at this

end

end ProverAsm.Layout.X64.Build
