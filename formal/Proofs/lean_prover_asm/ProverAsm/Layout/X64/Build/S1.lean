module

public import ProverAsm.Layout.X64.Build.Pool
public import ProverAsm.Layout.X64.Build.Walks1
public import ProverAsm.Layout.X64.Build.Stops
public import ProverAsm.Commit.X64.Keep.Hold
public import ProverX64V3Clmul.Runtime.Common
public meta import ProverAsm.Layout.X64.Build.Walks1

/-!
# The build fragment's first segment (S1): from its start to `__tls_get_addr`'s return

At `c0` the state is the start `m0` (`P0`). The walk `w0` reaches `panic` (1289), `capacity_overflow` (177), the
dangling buffer `8` (`n = 0`, to `cZ`) or `malloc`'s call (to `cM`); `wM` a null block's `handle_error` (7571) or
`cZ`; `wZ` `__tls_get_addr`'s call (to `cT`, where D1 begins). The facts every cut from `cM` on carries (`PB`): the
direction flag clear, the regions' ghosts as at the start, the edge ghosts (`σ0`) at their values over the start,
`g_powers`' length `n` (ghost 26) below `2^61` (`w0`'s bound on `capacity_overflow`'s branch). With them the runtime
along the fragment and what the start set up (`RunB`: `RtK`, the start's live blocks live, the pool's and the
`tls_index`'s bytes kept, so that the pool is ready, `poolReady_at`) and the buffer (ghost 22): `malloc`'s result
(`PM`), then `8` when `n = 0` or a block of `8 n` bytes handed out along the fragment (`PZ`); at `cT` ghost 23 is the
thread's block of thread-local storage `tb` (`PT`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Commit.X64.Keep (RtK FreshK unm_of_kept)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## The facts -/

section
variable [Host]

/-- The facts at `c0`: the state is the start. -/
def P0 (m0 : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop := d = m0

/-- The facts every cut of S1 from `cM` on carries, `IN_TASK` at `it`: the direction flag clear; the bases of the
execution, the `Blocks` and `IN_TASK` as at the start; the edge ghosts (24 to 55) at their values over the start
(`σ0`); `n` below `2^61`. -/
def PB (k : Nat) (it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 18 = startG it m0 18 ∧ g 19 = startG it m0 19 ∧ g 56 = it ∧
    (∀ j, 24 ≤ j → j < 56 → g j = (sv σ0 j).eval (c0.envAt k (startG it m0) m0)) ∧ (g 26).toNat < 2 ^ 61

/-- The facts at `cM`: `PB`'s; `RunB` at some `σ`; `malloc`'s result (ghost 22) null or a block of `8 n` bytes
handed out along the fragment. -/
def PM (rt : Runtime) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (k : Nat) (it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB k it m0 g d ∧ ∃ σ, RunB rt σs T pool wp cell sc m0 σ d ∧
    (g 22 = 0 ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d)

/-- The facts at `cZ`: `PB`'s; `RunB` at some `σ`; the buffer (ghost 22) the dangling `8` when `n = 0`, else a
block of `8 n` bytes handed out along the fragment. -/
def PZ (rt : Runtime) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (k : Nat) (it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB k it m0 g d ∧ ∃ σ, RunB rt σs T pool wp cell sc m0 σ d ∧
    ((g 26 = 0 ∧ g 22 = 8) ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d)

/-- The facts at `cT`: `PZ`'s, and ghost 23 the thread's block of thread-local storage `tb`. -/
def PT (rt : Runtime) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (k : Nat) (tb it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PZ rt σs T pool wp cell sc k it m0 g d ∧ g 23 = tb

end

/-! ## A `Vec<u64>`'s allocation's conditions

`w0` allocates `g_powers`' buffer of `n` words (`nS`), `split_stack`'s `w339` the stack `q` (`qLenS`): the same
checks on a count `x` of words. -/

/-- `8 x` is above `2^63 - 8`. -/
def ovf8 (x : Sym) : SBool :=
  (SBool.cmp .ult .W64 (.bin .mul .W64 x (.lit 8)) (.lit 9223372036854775800)).not.and
    (SBool.cmp .eq .W64 (.bin .mul .W64 x (.lit 8)) (.lit 9223372036854775800)).not

/-- `x` is above `2^61 - 1`. -/
def ovfN (x : Sym) : SBool :=
  (SBool.cmp .ult .W64 x (.lit 2305843009213693951)).not.and
    (SBool.cmp .eq .W64 x (.lit 2305843009213693951)).not

/-- `capacity_overflow`'s branch: `seta`'s two bytes, or-ed (`orb %al, %cl`), zero, the bytes merged into `u`
and `v`. -/
def ovfC (x u v : Sym) : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 u (.ite (ovf8 x) (.lit 1) (.lit 0)))
    (.bin .merge .W8 v (.ite (ovfN x) (.lit 1) (.lit 0)))) (.lit 0)

/-- The buffer's size `8 x` is zero (`testq`). -/
def zC (x : Sym) : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.bin .mul .W64 x (.lit 8)) (.bin .mul .W64 x (.lit 8))) (.lit 0)

/-- The low byte of a byte merged in (as `Commit.X64.Absorb.low8_merge`, whose module this one does not import). -/
private theorem low8_merge (v y : BitVec 64) : low .W8 (BinOp.apply .merge .W8 v y) = low .W8 y := by
  show BitVec.setWidth 8 (v.replaceLow (y.setWidth 8)) = y.setWidth 8
  generalize BitVec.setWidth 8 y = z
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 8) (y := z) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [show i < 64 by omega]
  exact h

section
variable [Kraken.Labels] {env : Env}

/-- **`n` is below `2^61`** past `capacity_overflow`'s branch. -/
theorem n_lt {x u v : Sym} (h : (ovfC x u v).eval env = true) : (x.eval env).toNat < 2 ^ 61 := by
  by_contra hx
  have hC : (BitVec.ofNat 64 2305843009213693951).toNat = 2 ^ 61 - 1 := rfl
  have hN : (ovfN x).eval env = true := by
    have hu : (x.eval env).ult (BitVec.ofNat 64 2305843009213693951) = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not, hC]
      omega
    have he : (x.eval env == BitVec.ofNat 64 2305843009213693951) = false := by
      simp only [beq_eq_false_iff_ne]
      intro hh
      rw [hh, hC] at hx
      omega
    simp only [ovfN, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hu, he]
    rfl
  have hor : ∀ x y : BitVec 64, low .W8 (BinOp.apply .or .W8 x y) = low .W8 x ||| low .W8 y :=
    fun _ _ => low_ext _ _
  revert h
  simp only [ovfC, SBool.eval, Sym.eval, CmpOp.apply, hor, low8_merge, hN]
  cases SBool.eval env (ovf8 x) <;> decide

omit [Kraken.Labels] in
/-- The buffer's size `8 n`, `n` below `2^61`. -/
theorem size_eq {x : BitVec 64} (hx : x.toNat < 2 ^ 61) :
    (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)).toNat = 8 * x.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  omega

/-- **`n = 0`** on the dangling buffer's branch. -/
theorem n_zero {x : Sym} (h : (zC x).eval env = true) (hb : (x.eval env).toNat < 2 ^ 61) : x.eval env = 0 := by
  have hs := size_eq hb
  simp only [zC, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
    beq_iff_eq] at h hs
  rw [h] at hs
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat] at hs
  show _ = 0
  omega

/-- **`n > 0`** on `malloc`'s branch. -/
theorem n_pos {x : Sym} (h : (zC x).eval env = false) (hb : (x.eval env).toNat < 2 ^ 61) :
    0 < (x.eval env).toNat := by
  have hs := size_eq hb
  simp only [zC, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
    beq_eq_false_iff_ne] at h hs
  rcases Nat.eq_zero_or_pos (x.eval env).toNat with h0 | h0
  · exact absurd (BitVec.eq_of_toNat_eq (by rw [hs, h0]; rfl)) h
  · exact h0

end

/-! ## From the start (`c0`) -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **From the start**: `w0` reaches a stop, `cZ` (`n = 0`) or `malloc`'s call; `malloc`'s contract (with
`Sr + 8 ≤ S` bytes of stack) returns at `cM`. -/
theorem c0_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c0 (P0 m0)
      (startG (tb + addrOf inTaskDtpoffLabel) m0) st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cM
        (PM rt σs T pool wp cell sc k (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cZ
        (PZ rt σs T pool wp cell sc k (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨ AtStop st2) st := by
  obtain ⟨d, pc⟩ := st
  have hd : m0 = d := hA.p.symm
  subst hd
  have hS8 : 8 ≤ S := by omega
  have hF := h.frame
  have hRt := h.rtPre
  have hstk := hRt.1
  have hrs : c0.rs[0]? = some (17, 2888 + 8) := rfl
  have h0 := Fragment.region0 hA hrs m0
  refine At2.walk (cuts := cuts1) (jt := jt) hp hA w0 ⟨trivial, trivial, rfl, trivial, trivial⟩ ?_
  obtain ⟨r0, r3, r1⟩ := stops1_rsp
  refine ⟨fun s hl => (stop_leaf hp hA hrs hl.1 r0 (by decide) hl.2.2).mono fun _ h => .inr (.inr h),
    fun st1 hl => ?_, fun st1 hl => ?_,
    fun s hl => (stop_leaf hp hA hrs hl.1 r3 (by decide) hl.2.2).mono fun _ h => .inr (.inr h), trivial⟩
  · -- `n = 0`: the dangling buffer, to `cZ`
    obtain ⟨hm, ⟨hz, hov, -⟩, hpc⟩ := hl
    have hb := n_lt (x := nS) (u := .lit 9223372036854775800) (v := .load 1 272 8) hov
    have hn0 := n_zero (x := nS) hz hb
    obtain ⟨hok, hcov⟩ := w0_z_ok
    have hw : writesWithin w0.S1 dirtyB = true := by
      simp only [edgeOk2, Bool.and_eq_true] at hok
      exact hok.1.1.2
    have hrt := RunB.walk h hS8 hA hrs (runB_start h) hm (by decide) hw
    refine .done _ (.inr (.inl ⟨_, At2.next (B := cZ) (σ := (22, .lit 8) :: σ0) (p := 19) (lim := dirtyB)
      (H' := fun _ _ => False) (P' := PZ rt σs T pool wp cell sc k (tb + addrOf inTaskDtpoffLabel) m0) hA hm hpc hok
      (fresh2_none (by decide)) (fun q hq => by simp [cZ] at hq)
      (aligned_at (B := cZ) (g' := gOf ((22, .lit 8) :: σ0) _) h hA rfl rfl rfl _) (fun a ha => .inl ?_) ?_⟩))
    · rcases ha with ha | ha
      · exact covered_all (fun _ _ => rfl) hcov (by
          rcases inLim_append.mp ha with ha | ha
          · obtain ⟨q, hq, -⟩ := ha; cases hq
          · exact ha)
      · exact ha.elim
    · refine ⟨⟨hm.df.trans h.1, rfl, rfl, rfl, fun j h1 h2 => ?_, hb⟩, σs, hrt, .inl ⟨hn0, rfl⟩⟩
      show (sv ((22, .lit 8) :: σ0) j).eval (c0.envAt k (startG (tb + addrOf inTaskDtpoffLabel) m0) m0) = _
      simp only [sv, List.lookup_cons, show (j == 22) = false by simp; omega]
  · -- `malloc`'s call, to `cM`
    obtain ⟨hm, ⟨hz, hov, -⟩, hpc, hret⟩ := hl
    have hb := n_lt (x := nS) (u := .lit 9223372036854775800) (v := .load 1 272 8) hov
    have hnp := n_pos (x := nS) hz hb
    obtain ⟨rdi, rsp⟩ := w0_malloc_regs
    obtain ⟨hok, hcov⟩ := w0_malloc_ok
    have hw := writes_of_callOk2 hok
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hrsp := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs hm rsp
    have hrb := RunB.walk h hS8 hA hrs (runB_start h) hm (by decide) hw
    have hrt := hrb.1
    have hrdi : (reg st1.data .rdi).toNat = 8 * (nS.eval (c0.envAt k (startG (tb + addrOf inTaskDtpoffLabel) m0) m0)).toNat := by
      rw [show reg st1.data .rdi = _ from hm.regs _ _ rdi]
      exact size_eq hb
    have hpre : RtPre rt Sr σs st1.data :=
      Fragment.callee_rtPre hRt hSr hrsp hk1 hrt.1 hrt.2.1 hrt.2.2.1 fun _ h => .inl h
    refine (At2.call (B := cM) (σ := σ0) (res := [(.rax, 22)]) (resM := []) (p := 19) (lim := dirtyB) (clim := [])
      (cp := []) (Rc := fun q => σs.own q ∨ scratch st1.data Sr q ∨ (st1.data.dmem.get? q).isNone)
      (H' := fun _ _ => False) (P' := PM rt σs T pool wp cell sc k (tb + addrOf inTaskDtpoffLabel) m0)
      hA hm ⟨hpc, hret⟩ (hmal σs) ⟨hpre, by rw [hrdi]; exact Nat.mul_pos (by decide) hnp, hm.df.trans h.1⟩ rfl hok fun st2 hq => ?_).mono
      fun _ h => .inl ⟨_, h⟩
    obtain ⟨⟨σ', hpost, hres⟩, hdf2⟩ := hq
    refine ⟨call_effB h hSr hA (fun r b n hr i hi => s1_region hA rfl rfl ⟨rfl, rfl, rfl⟩ hr hi) hm hrsp
        (fun _ h => .inl h) (fun _ h => h.elim) hpost,
      fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => by simp [cM] at hq,
      aligned_at (B := cM) (g' := gC σ0 [(.rax, 22)] [] _ st2.data) h hA rfl rfl rfl _, fun a ha => .inl ?_,
      ⟨hdf2, rfl, rfl, rfl, fun j h1 h2 => ?_, hb⟩, σ', ?_, ?_⟩
    · rcases ha with ha | ha
      · exact covered_all (gC_gok σ0 [(.rax, 22)] [] _ st2.data) hcov (by
          rcases inLim_append.mp ha with ha | ha
          · rcases inLim_append.mp ha with ha | ha
            · obtain ⟨q, hq, -⟩ := ha; cases hq
            · exact ha
          · obtain ⟨q, hq, -⟩ := ha; cases hq)
      · exact ha.elim
    · exact gC_gok σ0 [(.rax, 22)] [] _ st2.data j (by simp [exOf]; omega)
    · refine hrb.call h hSr hk1 hrsp hpost (fun b hb' => by
        rcases hres with ⟨-, hl⟩ | ⟨-, -, -, hl⟩ <;> rw [hl] <;> simp [hb']) fun b hb hn q hq => ?_
      rcases hres with ⟨-, hl⟩ | ⟨-, hH, -, hl⟩
      · exact absurd (hl ▸ hb) hn
      · rw [hl] at hb
        rcases List.mem_cons.mp hb with rfl | hb
        · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
          exact (hH.2.2 j hj).1.elim .inl fun h => .inr (h.resolve_right id)
        · exact absurd hb hn
    · rcases hres with ⟨h0', -⟩ | ⟨-, hH, -, hl⟩
      · exact .inl h0'
      · refine .inr ?_
        rw [hrdi] at hH hl
        exact freshK_of_handed hRt.2.2.1 hk1 (fun _ h => .inl h) hH (by rw [hl]; exact List.mem_cons_self)
          (Nat.mul_pos (by decide) hnp)

/-- **From `malloc`'s return** (`cM`): a null block stops (`handle_error`, 7571), else `wM` reaches `cZ`. -/
theorem cM_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cM
      (PM rt σs T pool wp cell sc k (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cZ
        (PZ rt σs T pool wp cell sc k (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨ AtStop st2) st := by
  have hrs : cM.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨hB, σ, hrb, hbuf⟩ := hA.p
  refine At2.walk (cuts := cuts1) (jt := jt) hp hA wM ⟨trivial, trivial, trivial⟩ ?_
  obtain ⟨-, -, r1⟩ := stops1_rsp
  refine ⟨fun s hl => (stop_leaf hp hA hrs hl.1 r1 (by decide) hl.2.2).mono fun _ h => .inr h,
    fun st1 hl => ?_, trivial⟩
  obtain ⟨hm, ⟨hc, -⟩, hpc⟩ := hl
  obtain ⟨hok, hcov⟩ := wM_z_ok
  have hw : writesWithin wM.S1 [] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hrb1 := RunB.walk h hS8 hA hrs hrb hm (by decide) hw
  have hg : gOf [] (cM.envAt k g st.data) = g := rfl
  refine .done _ (.inl ⟨_, At2.next (B := cZ) (σ := []) (p := 19) (lim := [])
    (H' := fun _ _ => False) (P' := PZ rt σs T pool wp cell sc k (tb + addrOf inTaskDtpoffLabel) m0) hA hm hpc hok
    (fresh2_none (by decide)) (fun q hq => by simp [cZ] at hq)
    (aligned_at (B := cZ) (g' := gOf [] _) h hA rfl rfl rfl _) (fun a ha => .inl ?_) ?_⟩)
  · rcases ha with ha | ha
    · exact covered_all (fun _ _ => rfl) hcov (by rwa [List.append_nil] at ha)
    · exact ha.elim
  · rw [hg]
    refine ⟨⟨hm.df.trans hB.1, hB.2⟩, σ, hrb1, .inr ?_⟩
    rcases hbuf with h0 | hf
    · -- a null block took the branch to 7571
      exfalso
      revert hc
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
      show (g 22 == BitVec.ofNat 64 0) = false → False
      rw [h0]
      decide
    · exact hf.keep hf.1 (hm.kept_ro hA.wf)

/-- **`__tls_get_addr`'s call to `cT`**: from `cZ`, `wZ` calls it through its procedure linkage table entry with
`IN_TASK`'s `tls_index` (`addrOf inTaskTlsIndexLabel`, whose module offset at `addrOf inTaskTlsIndexLabel + 8` is `0`), so it returns the thread's block
`tb` (ghost 23), `IN_TASK` at `@DTPOFF` (`dtpoff`) above it. -/
theorem cZ_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cZ
      (PZ rt σs T pool wp cell sc k (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0)
      (fun _ _ => False) cT (PT rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) st := by
  have hS8 : 8 ≤ S := by omega
  have hrs : cZ.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨hB, σ, hrb, hbuf⟩ := hA.p
  refine At2.walk (cuts := cuts1) (jt := jt) hp hA wZ ⟨rfl, trivial⟩ ⟨fun st1 hl => ?_, trivial⟩
  obtain ⟨hm, -, hpc, hret⟩ := hl
  obtain ⟨rdi, rsp⟩ := wZ_tls_regs
  obtain ⟨hok, hcov⟩ := wZ_tls_ok
  have hw := writes_of_callOk2 hok
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrsp := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs hm rsp
  have hrb1 := RunB.walk h hS8 hA hrs hrb hm (by decide) hw
  have hrt := hrb1.1
  have hrdi : reg st1.data .rdi = addrOf inTaskTlsIndexLabel := by
    rw [show reg st1.data .rdi = _ from hm.regs _ _ rdi]
    rfl
  -- the `tls_index`: data memory, not wrapping, its module offset `0`
  have hr : (addrOf inTaskTlsIndexLabel, 16) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) ++
      ((ProverAsm.Statement.vtableRegions buildVtables ++ ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel]) ++
        buildRod) :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  have hnw : NoWrap (addrOf inTaskTlsIndexLabel) 16 := (h.regions.1 _ hr).1.1
  have hmap : Mapped st1.data.dmem (addrOf inTaskTlsIndexLabel) 16 := fun i hi => hk1 _ (h.2.2.2.2.2.2.1 i hi)
  have h8 : wordOf st1.data.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 = 0 := by
    have hw0 : ProverAsm.Runtime.WordAt m0.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 := h.2.2.2.2.2.2.2.1
    exact (hw0.of_agree fun i hi => hrb1.2.2 _ (.inr (.inl (inR2 _ (by omega)))) (hw0.1 i hi)).2
  have hpre : RtPre rt Sr σ st1.data :=
    Fragment.callee_rtPre h.rtPre hSr hrsp hk1 hrt.1 hrt.2.1 hrt.2.2.1 hrt.2.2.2.1
  refine (At2.call (B := cT) (σ := []) (res := [(.rax, 23)]) (resM := []) (p := 19) (lim := dirtyB) (clim := [])
    (cp := []) (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ (st1.data.dmem.get? q).isNone)
    (H' := fun _ _ => False) (P' := PT rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0)
    hA hm ⟨hpc, hret⟩ (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σ)
      ⟨hpre, by rw [hrdi]; exact hmap, by rw [hrdi]; exact hnw, hm.df.trans hB.1⟩ rfl hok
      fun st2 hq => ?_).mono fun _ h => ⟨_, h⟩
  obtain ⟨⟨σ', hpost, hlive, hrax⟩, hdf2⟩ := hq
  rw [hrdi, h8] at hrax
  have hgC : ∀ j, j ≠ 23 → gC [] [(.rax, 23)] [] (cZ.envAt k g st.data) st2.data j = g j := fun j hj =>
    gC_gok [] [(.rax, 23)] [] _ st2.data j (by simp [exOf]; omega)
  have h23 : gC [] [(.rax, 23)] [] (cZ.envAt k g st.data) st2.data 23 = tb := by
    show st2.data.regs.get64 .rax = tb
    rw [show st2.data.regs.get64 .rax = reg st2.data .rax from rfl, hrax]
    exact BitVec.add_zero _
  have hσ : ∀ q, σ.own q → σs.own q ∨ Unm m0 q := hrt.2.2.2.1
  refine ⟨call_effB h hSr hA (fun r b n hr i hi => s1_region hA rfl rfl ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩ hr hi) hm
      hrsp hσ (fun _ h => h.elim) hpost,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => ?_,
    aligned_at (B := cT) (g' := gC [] [(.rax, 23)] [] _ st2.data) h hA rfl rfl (hgC 17 (by decide)) _,
    fun a ha => .inl ?_, ⟨⟨⟨hdf2, ?_, ?_, ?_, fun j h1 h2 => ?_, ?_⟩, σ', hrb1.call h hSr hk1 hrsp hpost
      (fun b hb => hlive ▸ hb) (fun b hb hn => absurd (hlive ▸ hb) hn), ?_⟩, h23⟩⟩
  · -- `IN_TASK` at `tb + @DTPOFF`, region 4's base
    simp only [cT, List.mem_singleton] at hq
    subst hq
    show gC [] [(.rax, 23)] [] (cZ.envAt k g st.data) st2.data 23 + (Kraken.Labels.label! inTaskDtpoffLabel).toBitVec =
      gC [] [(.rax, 23)] [] (cZ.envAt k g st.data) st2.data 56 + BitVec.ofInt 64 0
    rw [h23, hgC 56 (by decide), hB.2.2.2.1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  · rcases ha with ha | ha
    · exact covered_all (gC_gok [] [(.rax, 23)] [] _ st2.data) hcov (by rwa [List.append_nil] at ha)
    · exact ha.elim
  · rw [hgC 18 (by decide)]; exact hB.2.1
  · rw [hgC 19 (by decide)]; exact hB.2.2.1
  · rw [hgC 56 (by decide)]; exact hB.2.2.2.1
  · rw [hgC j (by omega)]; exact hB.2.2.2.2.1 j h1 h2
  · rw [hgC 26 (by decide)]; exact hB.2.2.2.2.2
  · rw [hgC 22 (by decide), hgC 26 (by decide)]
    rcases hbuf with h0 | hf
    · exact .inl h0
    · exact .inr (hf.keep (hlive ▸ hf.1) ((hm.kept_ro hA.wf).trans hpost.1.2))

end

end

end ProverAsm.Layout.X64.Build
