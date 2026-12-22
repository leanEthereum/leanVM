module

public import ProverAsm.Witness.X64.Tramp.Run.Call
public import ProverAsm.Witness.X64.Tramp.Run.Pad
public meta import ProverAsm.Witness.X64.Tramp.Run.Walks

/-!
# `run`'s trampoline: a block task's allocations

`head_step`: from the task loop's head, a task at or past `written` goes to the padding task
(`c749`); a task below `written` calls `calloc` for the block's state (`c88`); the failed checks'
calls of stop entries end the run. `c88_step`: a failed allocation ends the run, else `calloc` for
`u` (`c94`). `c94_step`: a failed allocation ends the run, else `block`'s first loop's start
(`c98`), the state and `u` live, `u` zeros.
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- A block's bytes: the state's and `u`'s. -/
abbrev blockBytes : Nat := 102400

/-- The block task's ghosts: the task below `written`, the block's instances (`33`), the inputs
(`34`), `depth` (`35`) and `&column` (`37`). -/
def BlockG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  (g 25).toNat < x.written ∧ g 33 = BitVec.ofNat 64 (min 512 (x.nInputs - 512 * (g 25).toNat)) ∧
    g 34 = x.inp ∧ g 35 = BitVec.ofNat 64 x.depth ∧ g 37 = x.cp

/-- A block task's facts, but the runtime: the ghosts, the finished blocks, the direction flag. -/
def PB0 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ TaskG x g ∧ BlockG x g ∧ ColDone x x.start (g 25).toNat d.dmem ∧ d.df = false

/-- After the first allocation (`c88`): the state allocated, or the allocation failed. -/
def P88 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB0 x g d ∧ ((g 32 = 0 ∧ RtNow x [] d.dmem) ∨ (g 32 ≠ 0 ∧ RtNow x [(g 32, blockBytes)] d.dmem))

/-- After the second allocation (`c94`): the state allocated; `u` allocated, holding zeros, or the
allocation failed. -/
def P94 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB0 x g d ∧ g 32 ≠ 0 ∧ ((g 38 = 0 ∧ RtNow x [(g 32, blockBytes)] d.dmem) ∨
    (g 38 ≠ 0 ∧ RtNow x [(g 38, blockBytes), (g 32, blockBytes)] d.dmem ∧
      BytesAt d.dmem (g 38) (List.replicate blockBytes 0)))

/-- At `block`'s first loop's start (`c98`): the state and `u` live, `u` zeros. -/
def P98 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB0 x g d ∧ g 32 ≠ 0 ∧ g 38 ≠ 0 ∧
    RtNow x [(g 38, blockBytes), (g 32, blockBytes)] d.dmem ∧
    BytesAt d.dmem (g 38) (List.replicate blockBytes 0)

/-- The block's instances: what is left of the inputs from the block's first, at most `512`. -/
def σ33 : Sym :=
  .bin .sub .W64
    (.ite (.cmp .ult .W64 (.load 5 16 8) (.bin .add .W64 (.bin .shl .W64 (.var 25) (.lit 9)) (.lit 512)))
      (.load 5 16 8) (.bin .add .W64 (.bin .shl .W64 (.var 25) (.lit 9)) (.lit 512)))
    (.bin .shl .W64 (.var 25) (.lit 9))

/-- The edge from the head to the first allocation's return. -/
def σ88 : List (Nat × Sym) :=
  [(33, σ33), (34, .load 5 8 8), (35, .load 7 0 8), (37, .load 5 40 8)]

section
variable [Host] {k : Nat} {x : Ctx}

/-- The runtime at a call's start: the leaf's writes are in the frame's region. -/
theorem rtNow_leaf (hx : Ok x) {A : Cut2} (hrs : A.rs = rs9) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k x.m0 48 x.Out H A P g st) (h20 : g 20 = x.fr - 8#64) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hW : SameOutside st.data.dmem st1.data.dmem (InLim (A.envAt k g st.data) [(4, 0, 1320)]))
    {bs : List (BitVec 64 × Nat)} (hrt : RtNow x bs st.data.dmem) : RtNow x bs st1.data.dmem :=
  hrt.frame (hm.kept_ro hA.wf) hW fun _ h ↦ hx.stackOff (hx.limFrame hrs h20 h)

/-- RSP at a call: the frame less `8`. -/
theorem rsp_call {A : Cut2} (hrs : A.rs = rs9) {g : Nat → BitVec 64} {d d1 : MachineData}
    {S : SState} (hm : Match (A.envAt k g d) S d1) (hr : S.reg .rsp = some (.ptr 4 0)) :
    rspOf d1 = g 20 := by
  rw [show rspOf d1 = _ from hm.regs .rsp _ hr]
  show (A.envAt k g d).base 4 + BitVec.ofInt 64 0 = _
  rw [(base_rs9 hrs).1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- A word the environment holds, loaded at the closure. -/
theorem load5 {A : Cut2} (hrs : A.rs = rs9) {g : Nat → BitVec 64} {d : MachineData}
    (h21 : g 21 = x.c) (hws : ∀ q ∈ x.ws, WordAt d.dmem q.1 8 q.2) {o v : Nat}
    (hq : (x.c + BitVec.ofNat 64 o, v) ∈ x.ws) :
    (A.envAt k g d).load 5 o 8 = BitVec.ofNat 64 v :=
  load_word (by rw [(base_rs9 hrs).2.1, h21]) (hws _ hq)

/-- The block's instances, as the head computes them. -/
theorem eval_σ33 (hx : Ok x) {A : Cut2} (hrs : A.rs = rs9) {g : Nat → BitVec 64}
    {d : MachineData} (h21 : g 21 = x.c) (hws : ∀ q ∈ x.ws, WordAt d.dmem q.1 8 q.2)
    (ht : (g 25).toNat < x.written) :
    σ33.eval (A.envAt k g d) = BitVec.ofNat 64 (min 512 (x.nInputs - 512 * (g 25).toNat)) := by
  have hL : (A.envAt k g d).load 5 16 8 = BitVec.ofNat 64 x.nInputs :=
    load5 hrs h21 hws (o := 16) (by simp [Ctx.ws, runWords])
  have hN : 200 * x.nInputs ≤ 2 ^ 64 := by have := hx.inpNoWrap; unfold NoWrap at this; omega
  have hb : 512 * (g 25).toNat + 512 ≤ x.nInputs + 511 := by
    have := hx.written_eq; omega
  have hs : g 25 <<< 9 = BitVec.ofNat 64 (512 * (g 25).toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  simp only [σ33, Sym.eval, SBool.eval, BinOp.apply, CmpOp.apply, low, ext, Width.bits,
    BitVec.setWidth_eq, hL]
  have hN' : x.nInputs < 2 ^ 64 := by omega
  have hT : 512 * (g 25).toNat + 512 < 2 ^ 64 := by omega
  have hs' : (A.envAt k g d).vars 25 <<< shiftCount Width.W64 9#64 =
      BitVec.ofNat 64 (512 * (g 25).toNat) := hs
  have hu : (BitVec.ofNat 64 x.nInputs).ult (BitVec.ofNat 64 (512 * (g 25).toNat + 512)) =
      decide (x.nInputs < 512 * (g 25).toNat + 512) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN', Nat.mod_eq_of_lt hT]
  rw [hs', ← BitVec.ofNat_add, hu]
  by_cases hc : x.nInputs < 512 * (g 25).toNat + 512 <;> simp only [hc, decide_true,
      decide_false, Bool.false_eq_true, ↓reduceIte] <;>
    apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits] <;> omega

/-- **From the head**: the padding task, the first allocation's return, or a stop entry. -/
theorem head_step (hp : Placed code k) (hx : Ok x) (hcs : CallocSpec x.rt x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) head (Ph x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (∃ g', At2 k x.m0 48 x.Out (Hh x) c749 (P749 x) g' st' ∧ g' 25 = g 25) ∨
      ∃ g', At2 k x.m0 48 x.Out (Hh x) c88 (P88 x) g' st' ∧ g' 25 = g 25) st := by
  obtain ⟨hB, ht, hrt, hcol, hdf⟩ := hA.p
  obtain ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ := hB
  have hws := hx.wordsAtBase hA rfl rfl f20 fun a h ↦ hx.cols_in (Nat.le_of_lt ht.2.1) h
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wHead
    ⟨trivial, trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (.inl (head_749 hx hA hm hc hpc))),
    fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm (by heavy_decide) (by decide) hpc).mono
      fun _ h ↦ .inl h,
    fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm (by heavy_decide) (by decide) hpc).mono
      fun _ h ↦ .inl h,
    fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  let env := head.envAt k g st.data
  -- the task is below `written`
  have hwr : (g 25).toNat < x.written := by
    have h := hc.2.2.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
      Bool.not_eq_false'] at h
    rw [load_word (a := x.w) (by show g 22 + _ = _; rw [f22, BitVec.add_zero]) (hws _ w_mem)] at h
    simp only [BitVec.ult, decide_eq_true_eq] at h
    have hlt : x.written < 2 ^ 64 := by
      have := ProverAsm.Runtime.LibcWitness.wordOf_lt st.data.dmem x.w
      rw [(hws _ w_mem).2] at this
      exact this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h
    exact h
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 1320)]) (by heavy_decide)
  have hk1 : Kept x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrt1 := rtNow_leaf hx rfl hA f20 hm hW hrt
  have hr : rspOf st1.data = x.fr - 8#64 := (rsp_call rfl hm (by heavy_decide)).trans f20
  have hcol1 := hcol.frame hx (by have := ht.2.1; have := hx.stopLe; omega) hW
    fun a h hin ↦ (hx.colOff a hin).1 (hx.limFrame rfl f20 h)
  obtain ⟨σ, hrtσ, htls, hlive, hown, hborn⟩ := hrt1
  have hrdi : reg st1.data .rdi = 102400#64 := hm.regs .rdi (.lit 102400) (by heavy_decide)
  have hrsi : reg st1.data .rsi = 1#64 := hm.regs .rsi (.lit 1) (by heavy_decide)
  refine (At2.call hA hm hpc (B := c88) (hcs σ) ⟨hx.rtPre hr hk1 hrtσ hown, hm.df.trans hdf⟩
    rfl (σ := σ88) (res := [(.rax, 32)]) (resM := []) (p := 9) (lim := [(4, 0, 1320)])
    (clim := []) (cp := [])
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data x.S' a ∨ (fun _ : BitVec 64 ↦ False) a ∨
      (st1.data.dmem.get? a).isNone) (by heavy_decide) fun st2 ⟨hpost, hdf2⟩ ↦ ?_).mono
    fun st2 h ↦ .inr (.inr ⟨_, h, rfl⟩)
  obtain ⟨σ', hrp, hres⟩ := RtNow.calloc hx.tls htls hlive hown hborn hk1 (hx.cellOff hr) hpost
  have hframe := hrp.2.2.2.1
  let g' := gC σ88 [(.rax, 32)] [] env st2.data
  have hcol2 := hcol1.frame hx (by have := ht.2.1; have := hx.stopLe; omega) hframe
    fun a h hin ↦ by
      rcases h with h | h | h | h
      · rcases hown a h with h | h
        · exact (hx.colOff a hin).2.1 h
        · unfold Unm at h
          have := hx.colMapped _ (eq_add_of_inRange hin).2
          rw [← (eq_add_of_inRange hin).1, Option.isNone_iff_eq_none.mp h] at this; cases this
      · exact (hx.colOff a hin).1 (hx.calleeRet hr (by
          simp only [scratch, scratchRet, InRange] at h ⊢; omega))
      · exact h
      · have := hk1 _ (hx.colMapped _ (eq_add_of_inRange hin).2)
        rw [← (eq_add_of_inRange hin).1, Option.isNone_iff_eq_none.mp h] at this; cases this
  refine ⟨hx.callEff hA rfl rfl rfl ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ hm hr hframe hrp.1
      fun a h ↦ ?_, (fun c hc ↦ by cases hc), fresh2_none (by decide),
    baseAliases_ok rfl rfl (by show g 26 = g 21; rw [f26, f21]), frameAlign_ok hx rfl rfl f20,
    fun a h ↦ (covered_cov (gC_gok σ88 [(.rax, 32)] [] env st2.data) (by heavy_decide)
      (H' := Hh x g') (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h), ?_⟩
  · rcases h with h | h | h | h
    · rcases hown a h with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr h)))
    · exact h.elim
    · exact .inr (.inr (.inr (.inl h)))
  · have hn : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = blockBytes := by
      rw [hrdi, hrsi]; rfl
    refine ⟨⟨⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩, ht, ⟨hwr, eval_σ33 hx rfl f21 hws hwr, ?_, ?_, ?_⟩,
      hcol2, hdf2⟩, ?_⟩
    · show env.load 5 8 8 = _
      rw [load5 rfl f21 hws (o := 8) (v := x.inp.toNat) (by simp [Ctx.ws, runWords])]; simp
    · show env.load 7 0 8 = _
      rw [load_word (a := x.dp) (by rw [(base_rs9 rfl).2.2.2.1, f23, BitVec.add_zero])
        (hws _ dp_mem)]
    · show env.load 5 40 8 = _
      rw [load5 rfl f21 hws (o := 40) (v := x.cp.toNat) (by simp [Ctx.ws, runWords])]; simp
    · rw [show gC σ88 [(.rax, 32)] [] env st2.data 32 = reg st2.data .rax from rfl]
      rcases hres with ⟨h0, h⟩ | ⟨h0, -, -, -, h⟩
      · exact .inl ⟨h0, h⟩
      · rw [hn] at h; exact .inr ⟨h0, h⟩


/-- **The finished blocks stay through a call into the runtime**: its footprint (the runtime's
memory, the callee's stack, `G`, what was not data memory) misses the column. -/
theorem ColDone.rtCall (hx : Ok x) {t : Nat} (ht : t ≤ x.nBlocks) {d1 d2 : MachineData}
    (h : ColDone x x.start t d1.dmem) (hr : rspOf d1 = x.fr - 8#64) (hk1 : Kept x.m0.dmem d1.dmem)
    {σ : RtState} (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p) {G : BitVec 64 → Prop}
    (hG : ∀ p, G p → ¬ InRange x.col (8 * (x.slots * x.n)) p)
    (hs : SameOutside d1.dmem d2.dmem
      (fun p ↦ σ.own p ∨ scratch d1 x.S' p ∨ G p ∨ (d1.dmem.get? p).isNone)) :
    ColDone x x.start t d2.dmem :=
  h.frame hx ht hs fun a h hin ↦ by
    have hmap : (x.m0.dmem.get? a).isSome := by
      have := hx.colMapped _ (eq_add_of_inRange hin).2
      rwa [← (eq_add_of_inRange hin).1] at this
    rcases h with h | h | h | h
    · rcases hown a h with h | h
      · exact (hx.colOff a hin).2.1 h
      · unfold Unm at h
        rw [Option.isNone_iff_eq_none.mp h] at hmap; cases hmap
    · exact (hx.colOff a hin).1 (hx.calleeRet hr (by
        simp only [scratch, scratchRet, InRange] at h ⊢; omega))
    · exact hG a h hin
    · have := hk1 _ hmap
      rw [Option.isNone_iff_eq_none.mp h] at this; cases this

omit [Host] in
/-- The footprint of a call into the runtime, as `Ok.callEff` asks for it. -/
theorem rtFoot {σ : RtState} (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p)
    {G : BitVec 64 → Prop} (hG : ∀ p, G p → x.σ0.own p ∨ Unm x.m0 p) {d1 : MachineData}
    {a : BitVec 64} (h : σ.own a ∨ scratch d1 x.S' a ∨ G a ∨ (d1.dmem.get? a).isNone) :
    x.σ0.own a ∨ Unm x.m0 a ∨ x.Cols x.start x.stop a ∨ (d1.dmem.get? a).isNone ∨
      scratch d1 x.S' a := by
  rcases h with h | h | h | h
  · rcases hown a h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inr h)))
  · rcases hG a h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inl h)))

/-- **After the first allocation**: a failed one ends the run, else `calloc` for `u`. -/
theorem c88_step (hp : Placed code k) (hx : Ok x) (hcs : CallocSpec x.rt x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) c88 (P88 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k x.m0 48 x.Out (Hh x) c94 (P94 x) g' st' ∧ g' 25 = g 25) st := by
  obtain ⟨⟨hB, ht, hbg, hcol, hdf⟩, hrt⟩ := hA.p
  obtain ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ := hB
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w88 ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm (by heavy_decide) (by decide) hpc).mono
      fun _ h ↦ .inl h, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  let env := c88.envAt k g st.data
  have h32 : g 32 ≠ 0 := by
    have h := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, Width.bits,
      BitVec.setWidth_eq, BitVec.and_self] at h
    change (g 32 == 0#64) = false at h
    intro h0; rw [h0] at h; exact absurd h (by decide)
  have hrt0 : RtNow x [(g 32, blockBytes)] st.data.dmem := by
    rcases hrt with ⟨h0, -⟩ | ⟨-, h⟩
    · exact absurd h0 h32
    · exact h
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 1320)]) (by heavy_decide)
  have hk1 : Kept x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrt1 := rtNow_leaf hx rfl hA f20 hm hW hrt0
  have hr : rspOf st1.data = x.fr - 8#64 := (rsp_call rfl hm (by heavy_decide)).trans f20
  have hcol1 := hcol.frame hx (by have := ht.2.1; have := hx.stopLe; omega) hW
    fun a h hin ↦ (hx.colOff a hin).1 (hx.limFrame rfl f20 h)
  obtain ⟨σ, hrtσ, htls, hlive, hown, hborn⟩ := hrt1
  have hrdi : reg st1.data .rdi = 102400#64 := hm.regs .rdi (.lit 102400) (by heavy_decide)
  have hrsi : reg st1.data .rsi = 1#64 := hm.regs .rsi (.lit 1) (by heavy_decide)
  refine (At2.call hA hm hpc (B := c94) (hcs σ) ⟨hx.rtPre hr hk1 hrtσ hown, hm.df.trans hdf⟩
    rfl (σ := []) (res := [(.rax, 38)]) (resM := []) (p := 9) (lim := [(4, 0, 1320)])
    (clim := []) (cp := [])
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data x.S' a ∨ (fun _ : BitVec 64 ↦ False) a ∨
      (st1.data.dmem.get? a).isNone) (by heavy_decide) fun st2 ⟨hpost, hdf2⟩ ↦ ?_).mono
    fun st2 h ↦ .inr ⟨_, h, rfl⟩
  obtain ⟨σ', hrp, hres⟩ := RtNow.calloc hx.tls htls hlive hown hborn hk1 (hx.cellOff hr) hpost
  have hframe := hrp.2.2.2.1
  have hcol2 := hcol1.rtCall hx (by have := ht.2.1; have := hx.stopLe; omega) hr hk1 hown
    (G := fun _ ↦ False) (fun _ h ↦ h.elim) hframe
  refine ⟨hx.callEff hA rfl rfl rfl ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ hm hr hframe hrp.1
      fun a h ↦ rtFoot hown (G := fun _ ↦ False) (fun _ h ↦ h.elim) h, (fun c hc ↦ by cases hc), fresh2_none (by decide),
    baseAliases_ok rfl rfl (by show g 26 = g 21; rw [f26, f21]), frameAlign_ok hx rfl rfl f20,
    fun a h ↦ (covered_cov (gC_gok [] [(.rax, 38)] [] env st2.data) (by heavy_decide)
      (H' := Hh x (gC [] [(.rax, 38)] [] env st2.data)) (fun a h ↦ h) a h).elim .inl
        fun h ↦ .inr (.inl h), ?_⟩
  have hn : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = blockBytes := by
    rw [hrdi, hrsi]; rfl
  refine ⟨⟨⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩, ht, hbg, hcol2, hdf2⟩, h32, ?_⟩
  rw [show gC [] [(.rax, 38)] [] env st2.data 38 = reg st2.data .rax from rfl]
  rcases hres with ⟨h0, h⟩ | ⟨h0, -, -, hz, h⟩
  · exact .inl ⟨h0, h⟩
  · rw [hn] at h hz; exact .inr ⟨h0, h, hz⟩

/-- **After the second allocation**: a failed one ends the run, else `block`'s first loop's start. -/
theorem c94_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) c94 (P94 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k x.m0 48 x.Out (Hh x) c98 (P98 x) g' st' ∧ g' 25 = g 25) st := by
  obtain ⟨⟨hB, ht, hbg, hcol, hdf⟩, h32, hrt⟩ := hA.p
  obtain ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ := hB
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w94 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm (by heavy_decide) (by decide) hpc).mono
      fun _ h ↦ .inl h, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have h38 : g 38 ≠ 0 := by
    have h := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, Width.bits,
      BitVec.setWidth_eq, BitVec.and_self] at h
    change (g 38 == 0#64) = false at h
    intro h0; rw [h0] at h; exact absurd h (by decide)
  obtain ⟨hrt0, hz⟩ : RtNow x [(g 38, blockBytes), (g 32, blockBytes)] st.data.dmem ∧
      BytesAt st.data.dmem (g 38) (List.replicate blockBytes 0) := by
    rcases hrt with ⟨h0, -⟩ | ⟨-, h, hz⟩
    · exact absurd h0 h38
    · exact ⟨h, hz⟩
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 1320)]) (by heavy_decide)
  have hWs : ∀ a, InLim (c94.envAt k g st.data) [(4, 0, 1320)] a → scratchRet x.m0 x.S a :=
    fun a h ↦ hx.limFrame rfl f20 h
  -- `u`'s bytes are the runtime's at the entry or were not data memory: not the frame's
  have hz' : BytesAt st'.data.dmem (g 38) (List.replicate blockBytes 0) := fun i hi ↦ by
    rw [hW _ fun h ↦ ?_]
    · exact hz i hi
    · obtain ⟨σ, -, -, -, -, hborn⟩ := hrt0
      have hs := hx.stackOff (hWs _ h)
      rcases hborn _ List.mem_cons_self i (by simpa using hi) with h | h
      · exact hs.1 h
      · exact hs.2.1 h
  refine .done _ (.inr ⟨_, hA.next hm hpc (B := c98) (σ := []) (p := 9) (lim := [(4, 0, 1320)])
    (by heavy_decide) (fresh2_none (by decide)) (baseAliases_ok rfl rfl (by
      show g 26 = g 21; rw [f26, f21])) (frameAlign_ok hx rfl rfl f20)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) (by heavy_decide) (H' := Hh x g) fun _ h ↦ h)
    ⟨⟨⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩, ht, hbg,
      hcol.frame hx (by have := ht.2.1; have := hx.stopLe; omega) hW
        fun a h hin ↦ (hx.colOff a hin).1 (hWs a h), hm.df.trans hdf⟩, h32, h38,
      hrt0.frame (hm.kept_ro hA.wf) hW fun a h ↦ hx.stackOff (hWs a h), hz'⟩, rfl⟩)

end

end

end ProverAsm.Witness.X64.Tramp.Run
