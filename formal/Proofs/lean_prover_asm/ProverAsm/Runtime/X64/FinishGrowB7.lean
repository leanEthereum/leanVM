module

public import ProverAsm.Runtime.X64.OutFrame
public meta import ProverAsm.Runtime.X64.OutFrame
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow
public meta import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow
import ProverAsm.Heavy
import Elf.X64.Sym.Cfg.RtPost

/-!
# `finish_grow` of `alloc` (`finish_growB7_`), its fresh allocations

`RawVecInner::finish_grow(out, align, ptr, size)` (RDI, RSI, RDX, RCX) of the `alloc` crate, for
bytes (`String`, `CString`, `read_to_string`): RSI is the current block's alignment, `0` when there
is none (`Option<(ptr, Layout)>`'s niche), RCX the new block's byte count. A count with its sign bit
set (`Layout`'s overflow) writes the error `1` at `out`; else with no current block it takes
`malloc(size)` (the dangling pointer `1` for size `0`), and writes `0` and the block at `out`, or
the error `1` when `malloc` fails. With a current block it calls `realloc`: not stated here
(`FgB7Pre` asks RSI `0`, as `string_of`'s call passes). The overflow is an error the contract
states, not a panic.

The cuts (`OutFrame`, the frame of 48 bytes: five pushes and the callee's return slot; `out`; the
GOT slots of `malloc` and `realloc`): the entry, `mal` at `.LBB43_4` (the size's test and
`malloc`'s call), `postM` after the call.
-/

namespace ProverAsm.Runtime.X64.FinishGrowB7

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.RawVecInnerFinishGrow
open ProverAsm.Runtime.X64.FinishGrow (word_at cZero cZero_spec unm_of_kept)
open ProverAsm.Runtime.X64.OutFrame (OutPre Out Ent NoH okq got entry_at entry_regions
  mid_regions regions_ent rtAt0 rtpre_callee scratch_out handed_up inLim_ent gotSlots_write exit_rt)

set_option Elab.async false

@[expose] public section

/-! ## The cuts -/

/-- The runtime functions it calls through their GOT slots. -/
abbrev syms : List Label := ["malloc", "realloc"]

/-- The cuts' regions. -/
abbrev frameRs [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) := OutFrame.frameRs 48 syms m0

/-- The entry's ghosts. -/
abbrev g0 [Host] (m0 : MachineData) : Nat → BitVec 64 := OutFrame.g0 48 syms m0

/-- The entry; the call of `realloc` returns to directive 17. -/
abbrev entry : Cut2 := OutFrame.entry 48 syms 17

/-- The frame's words: the return address and the pushed RBP, R15, R14 and RBX. -/
def frameWords : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩,
    ⟨0, 16, 8, .var 1⟩]

/-- A cut inside the function at `i`, its calls returning to `ret`: RBX `out`, R14 the size (RCX,
ghost 2), R15 `1`, RBP the frame pointer; RAX `rax`. -/
abbrev mid (i ret : Nat) (rax : List (Reg64 × Sym)) : Cut2 :=
  OutFrame.mid 48 syms i ret ([(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 2), (.r15, .lit 1),
    (.rbp, .ptr 0 40), (.r12, .var 12), (.r13, .var 13)] ++ rax) frameWords

/-- `.LBB43_4`: no current block; the size's test, then `malloc`. -/
abbrev mal : Cut2 := mid 24 29 []

/-- After the call of `malloc`: RAX its result (ghost 20). -/
abbrev postM : Cut2 := mid 29 0 [(.rax, .var 20)]

sym_walk wEntry := run code (jumpTable code) [24] entry.i entry.S

sym_walk wMal := run code (jumpTable code) [] mal.i mal.S

sym_walk wPostM := run code (jumpTable code) [] postM.i postM.S

/-! ## The contract -/

/-- `finish_growB7_`'s symbol. -/
def fgB7Sym : Label :=
  "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7_"

/-- **`finish_growB7_`'s precondition**, a fresh allocation, the runtime at `σ` with `S` bytes of
stack: `out`'s (`OutPre`: DF clear, the runtime's precondition, `out`'s 24 bytes data memory, not
wrapping, apart from the stack, not the runtime's and apart from its GOT slots); no current block
(RSI `0`). -/
def FgB7Pre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  OutPre rt S σ m ∧ reg m .rsi = 0

/-- **`finish_growB7_`'s postcondition**: DF clear; the hole left alone (`HoleKept`);
the runtime at some `σ'`, memory changed only
in `out` and the runtime's memory (`RtPost`), the runtime owning only what it owned or what was not
data memory; `out` holds the error `1`, the live blocks unchanged (a size with its sign bit set, or
`malloc` failed), or `0` and the block `q` at `out + 8`: the dangling `1` for size `0`, else a new
live block of the size, handed out. -/
def FgB7Post [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  let out := reg m .rdi; let n := (reg m .rcx).toNat; let q := word m'.dmem (out + 8#64)
  m'.df = false ∧ HoleKept m m' ∧ ∃ σ', RtPost rt S σ σ' (InRange out 24) m m' ∧
    (∀ a, σ'.own a → σ.own a ∨ (m.dmem.get? a).isNone) ∧
    ((word m'.dmem out = 1#64 ∧ σ'.live = σ.live) ∨
      (word m'.dmem out = 0#64 ∧ ((n = 0 ∧ q = 1#64 ∧ σ'.live = σ.live) ∨
        (n ≠ 0 ∧ n < 2 ^ 63 ∧ q ≠ 0 ∧ Handed S σ σ' (fun _ ↦ False) m m' q n ∧
          σ'.live = (q, n) :: σ.live))))

/-- **`finish_growB7_`'s contract** for a fresh allocation, for every runtime state. -/
def FgB7Spec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! fgB7Sym) (FgB7Pre rt S σ) (FgB7Post rt S σ)

/-- At `.LBB43_4`: the hole as at the entry; the size `n` below `2 ^ 63`, the runtime's memory and
GOT slots as at the entry. -/
def MalP [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (_g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ (reg m0 .rcx).toNat < 2 ^ 63 ∧ rt.Inv σ0 d.dmem ∧ GotSlots σ0 d.dmem

/-- After `malloc`: the hole as at the entry; the size `n`, not zero and below `2 ^ 63`; RAX
(ghost 20) null, the live blocks unchanged, or the new block. -/
def PostP [Host] (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ (reg m0 .rcx).toNat ≠ 0 ∧ (reg m0 .rcx).toNat < 2 ^ 63 ∧
    ∃ σ1, OutFrame.RtAt rt σ0 m0 σ1 d ∧
    ((g 20 = 0 ∧ σ1.live = σ0.live) ∨ (g 20 ≠ 0 ∧
      Handed S σ0 σ1 (fun _ ↦ False) m0 d (g 20) (reg m0 .rcx).toNat ∧
      σ1.live = (g 20, (reg m0 .rcx).toNat) :: σ0.live))

/-- The function's return, its contract's. -/
def Done [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ FgB7Post rt S σ0 m0 st.data

end

/-! ## The proof -/

theorem syms_sub : syms.Sublist runtimeSyms := by decide

theorem syms_labs : OutFrame.LabsOk syms := by unfold OutFrame.LabsOk; decide

public section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}


omit [Host] in
/-- **A walk's writes to the entry's own bytes leave the hole alone**: from a state `d` that keeps
the entry's data memory, a change only on bytes `Ent` (data memory at the entry) maps no byte. -/
theorem holeKept_ent {σ0 : RtState} {S fsz : Nat} {m0 d d' : MachineData} {R : BitVec 64 → Prop}
    (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ a, R a → Ent σ0 S fsz m0 a) : HoleKept d d' :=
  HoleKept.of_sameOutside hs fun a h => hk.getRt (fun ho => (hR a h).2 (.inl ho)) (hR a h).1

omit [Host] in
/-- The size's sign bit (`js`): set exactly when the size is at least `2 ^ 63`. -/
theorem msb_and_self [Kraken.Labels] {env : Env} {x : Sym} :
    (SBool.msb .W64 (.bin .and .W64 x x)).eval env = decide (2 ^ 63 ≤ (x.eval env).toNat) := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
    BitVec.and_self]
  generalize x.eval env = v
  rw [BitVec.msb_eq_decide]

/-- **The entry's walk**: a size with its sign bit set returns the error; else, with no current
block, `.LBB43_4`; the call of `realloc` needs one. -/
theorem entry_step (hp : NativeRustcX64.Placed code k) (hS : 48 ≤ S) (hpre : FgB7Pre rt S σ0 m0) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 m0 st' ∨
      ∃ g', At2 k m0 48 (Out σ0 S 48 m0) NoH mal (MalP rt σ0 m0) g' st' (rtRel σ0.own)) ⟨m0, Host.addrOf k⟩ := by
  have hA := (entry_at (k := k) 17 syms_sub hpre.1 hS).toRel (rel := rtRel σ0.own)
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions 17 m0
  have hb1 : (entry.envAt k (g0 m0) m0).regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg]; rfl
  have hg2 : g0 m0 2 = reg m0 .rcx := hA.fixed.regs .rcx
  have hg4 : g0 m0 4 = reg m0 .rsi := hA.fixed.regs .rsi
  refine At2.walk hp hA (cuts := [24]) (jt := jumpTable code) wEntry
    ⟨trivial, trivial, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
  · -- the size's sign bit: the error
    intro st' ⟨hm, hc, hpc⟩
    have hn : 2 ^ 63 ≤ (reg m0 .rcx).toNat := by
      have : (SBool.msb .W64 (.bin .and .W64 (.var 2) (.var 2))).eval
          (entry.envAt k (g0 m0) m0) = true := hc.1
      rw [msb_and_self] at this
      rw [← hg2]
      exact of_decide_eq_true this
    obtain ⟨h1, h2, hdf', -, hpost, hso, -⟩ := exit_rt syms_sub hpre.1 hS hA hreg hm hpc
      (lim := [(0, 0, 48), (1, 0, 24)]) (by decide +kernel) (by decide +kernel) hA.p (rtAt0 hpre.1.2.1)
    have hw := word_at hm (r := 1) (off := 0) (v := .lit 1) hb1 (by decide) (by decide +kernel)
    rw [BitVec.add_zero] at hw
    exact .done _ (.inl ⟨h1, h2, hdf', holeKept_ent (Kept.toRel fun _ h => h) hso fun _ h => h, σ0, hpost,
      fun a h => .inl h, .inl ⟨hw, rfl⟩⟩)
  · -- no current block: `.LBB43_4`
    intro st' ⟨hm, hc, hpc⟩
    have hn : (reg m0 .rcx).toNat < 2 ^ 63 := by
      have : (SBool.msb .W64 (.bin .and .W64 (.var 2) (.var 2))).eval
          (entry.envAt k (g0 m0) m0) = false := hc.2.1
      rw [msb_and_self] at this
      rw [← hg2]
      exact Nat.lt_of_not_le (of_decide_eq_false this)
    have hso := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) (by decide +kernel)
    have hinv : rt.Inv σ0 st'.data.dmem := rt.inv_frame σ0 _ _ hpre.1.2.1.2.1 fun a ha =>
      hso a fun h => (inLim_ent syms_sub hpre.1 hS hreg (by decide) h).2 (.inl ha)
    exact .done _ (.inr ⟨_, hA.next (B := mal) hm hpc (σ := []) (p := 4)
      (lim := [(0, 0, 48)]) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (l := entry.dirty ++ [(0, 0, 48)]) (fun _ _ => rfl)
        (by decide +kernel) (h.elim id False.elim)))
      ⟨hm.df.trans hA.p, holeKept_ent (Kept.toRel fun _ h => h) hso fun _ h =>
        inLim_ent syms_sub hpre.1 hS hreg (by decide) h, hn, hinv,
        gotSlots_write hpre.1 hS hreg (by decide) hpre.1.2.1.2.2.2.2.1 hso⟩⟩)
  · -- `realloc`: a current block, which the precondition excludes
    intro st' ⟨hm, hc, hpc⟩
    exfalso
    have h := cZero_spec hc.1
    have h4 : (Sym.var 4).eval (entry.envAt k (g0 m0) m0) = 0#64 := hg4.trans hpre.2
    rw [h4] at h
    exact absurd h (by decide)

/-- **`.LBB43_4`**: size `0` returns the dangling block `1`; else the call of `malloc`. -/
theorem mal_step (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sr) (hS : Sr + 48 ≤ S)
    (hpre : FgB7Pre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S 48 m0) NoH mal (MalP rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 m0 st' ∨
      ∃ g', At2 k m0 48 (Out σ0 S 48 m0) NoH postM (PostP rt σ0 S m0) g' st' (rtRel σ0.own)) st := by
  have hS48 : 48 ≤ S := by omega
  have hreg : (mal.envAt k g st.data).regions = frameRs m0 := mid_regions syms_labs hA
  have hb1 : (mal.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg]; rfl
  have hg2 : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
  obtain ⟨hdf, hhk, hn63, hinv0, hgs0⟩ := hA.p
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wMal ⟨trivial, rfl, trivial⟩ ⟨?_, ?_, trivial⟩
  · -- size `0`: the dangling block
    intro st' ⟨hm, hc, hpc⟩
    have hz : reg m0 .rcx = 0 := by
      have := cZero_spec hc.1
      rw [← hg2]; exact of_decide_eq_true this.symm
    obtain ⟨h1, h2, hdf', -, hpost, hso, -⟩ := exit_rt syms_sub hpre.1 hS48 hA hreg hm hpc
      (lim := [(1, 0, 24)]) (by decide +kernel) (by decide +kernel) hdf
      ⟨hinv0, hpre.1.2.1.2.2.1.kept_rt hA.kept, .refl hgs0, fun _ h => .inl h⟩
    have hw0 := word_at hm (r := 1) (off := 0) (v := .lit 0) hb1 (by decide) (by decide +kernel)
    have hw8 := word_at hm (r := 1) (off := 8) (v := .lit 1) hb1 (by decide) (by decide +kernel)
    rw [BitVec.add_zero] at hw0
    refine .done _ (.inl ⟨h1, h2, hdf', hhk.trans (holeKept_ent hA.kept hso fun _ h => h), σ0, hpost,
      fun a h => .inl h, .inr ⟨hw0, .inl ⟨?_, hw8, rfl⟩⟩⟩)
    rw [hz]; rfl
  · -- the call of `malloc`
    intro st1 ⟨hm, hc, hpc⟩
    have hnz : (reg m0 .rcx).toNat ≠ 0 := by
      have := cZero_spec hc.1
      have h2 : (Sym.var 2).eval (mal.envAt k g st.data) = reg m0 .rcx := hg2
      rw [h2] at this
      intro h
      exact absurd (this.trans (decide_eq_true (BitVec.eq_of_toNat_eq h))) (by decide)
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (mal.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (env := mal.envAt k g st.data) (b := rspOf m0 - BitVec.ofNat 64 48)
        (n := 56) (by rw [hreg]; rfl)]
      exact BitVec.add_zero _
    have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) (by decide +kernel)
    have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hinv0 fun a ha =>
      hso1 a fun h => (inLim_ent syms_sub hpre.1 hS48 hreg (by decide) h).2 (.inl ha)
    have hPc := rtpre_callee hpre.1.2.1 hS hrsp hk1 hinv (gotSlots_write hpre.1 hS48 hreg (by decide) hgs0 hso1)
    have hhk1 : HoleKept m0 st1.data := hhk.trans (holeKept_ent hA.kept hso1 fun _ h =>
      inLim_ent syms_sub hpre.1 hS48 hreg (by decide) h)
    have hrdi : reg st1.data .rdi = reg m0 .rcx := (hm.regs .rdi (.var 2) rfl).trans hg2
    refine Eventually.mono (At2.call hA hm hpc (hmal σ0)
      ⟨hPc, by rw [hrdi]; omega, hm.df.trans hdf⟩ rfl (σ := [])
      (res := [(.rax, 20)]) (resM := []) (p := 4) (lim := [(0, 0, 48)]) (clim := []) (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h => .inr ⟨_, h⟩
    intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
    have hpost := hal.1
    refine ⟨CallEff.of_rt hpost hk1 (fun a h => .inl h) (fun a h => .inl (.inl h))
        (fun a h => .inl (scratch_out hpre.1.2.1 hS hrsp h)) (fun a h => h.elim)
        (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi))
        (fun r b n hr i hi h => ?_),
      (fun c hc => by cases hc), fresh2_none (by decide : postM.rs.length ≤ 4),
      (fun q hq => by cases hq), (fun q hq => by cases hq),
      fun a h => .inl (covered_all (ex := exOf [(.rax, 20)] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) (h.elim id False.elim)), ?_⟩
    · have he := (regions_ent syms_sub hpre.1 hS48 hreg hr).2 i hi
      exact h.elim (fun h => he.2 (.inl h)) fun h => h.elim
        (fun h => he.2 (scratch_out hpre.1.2.1 hS hrsp h)) fun h => h.elim
    · refine ⟨hdf2, hhk1.trans hal.2.2, hnz, hn63, σ1,
        ⟨hpost.2.1, hpost.2.2.1, hpost.tail, fun a ha => ?_⟩, ?_⟩
      · rcases hpost.2.2.2.2.1 a ha with h | h | h
        · exact .inl h
        · exact hk1.isNoneRt h
        · exact h.elim
      · show (reg st2.data .rax = 0 ∧ _) ∨ _
        rcases hal.2.1 with ⟨h0, hl⟩ | ⟨h0, hH, -, hlv⟩
        · exact .inl ⟨h0, hl⟩
        · rw [hrdi] at hH hlv
          exact .inr ⟨h0, handed_up hpre.1.2.1 hk1 hH, hlv⟩

/-- **After `malloc`, the return**: the error `1` when it failed, else `0` and the block. -/
theorem postM_step (hp : NativeRustcX64.Placed code k) (hS : 48 ≤ S) (hpre : FgB7Pre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S 48 m0) NoH postM (PostP rt σ0 S m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) st := by
  have hreg : (postM.envAt k g st.data).regions = frameRs m0 := mid_regions syms_labs hA
  have hb1 : (postM.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg]; rfl
  obtain ⟨hdf, hhk, hnz, hn63, σ1, hrt, hcase⟩ := hA.p
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPostM ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `malloc` gave a block
    have hz : (SBool.not (cZero (.var 20))).eval (postM.envAt k g st.data) = true := hc.1
    simp only [SBool.eval, Bool.not_eq_true'] at hz
    have h20 : g 20 ≠ 0 := of_decide_eq_false (cZero_spec hz).symm
    obtain ⟨h1, h2, hdf', -, hpost, hso, hk⟩ := exit_rt syms_sub hpre.1 hS hA hreg hm hpc
      (lim := [(1, 0, 24)]) (by decide +kernel) (by decide +kernel) hdf hrt
    have hw0 := word_at hm (r := 1) (off := 0) (v := .lit 0) hb1 (by decide) (by decide +kernel)
    have hw8 := word_at hm (r := 1) (off := 8) (v := .var 20) hb1 (by decide) (by decide +kernel)
    rw [BitVec.add_zero] at hw0
    rcases hcase with ⟨h0, -⟩ | ⟨-, hH, hl⟩
    · exact absurd h0 h20
    refine .done _ ⟨h1, h2, hdf', hhk.trans (holeKept_ent hA.kept hso fun _ h => h), σ1, hpost,
      fun a ha => ?_, .inr ⟨hw0, .inr ⟨hnz, hn63, ?_⟩⟩⟩
    · rcases hrt.2.2.2 a ha with h | h
      · exact .inl h
      · exact .inr h
    · show word st'.data.dmem (reg m0 .rdi + BitVec.ofNat 64 8) ≠ 0 ∧ _
      rw [hw8]
      exact ⟨h20, ⟨fun j hj => hk _ (hH.1 j hj), hH.2.1, hH.2.2⟩, hl⟩
  · -- `malloc` failed: the error
    have hz : (SBool.not (cZero (.var 20))).eval (postM.envAt k g st.data) = false := hc.1
    simp only [SBool.eval, Bool.not_eq_false'] at hz
    have h20 : g 20 = 0 := of_decide_eq_true (cZero_spec hz).symm
    obtain ⟨h1, h2, hdf', -, hpost, hso, -⟩ := exit_rt syms_sub hpre.1 hS hA hreg hm hpc
      (lim := [(1, 0, 24)]) (by decide +kernel) (by decide +kernel) hdf hrt
    have hw0 := word_at hm (r := 1) (off := 0) (v := .lit 1) hb1 (by decide) (by decide +kernel)
    rw [BitVec.add_zero] at hw0
    rcases hcase with ⟨-, hl⟩ | ⟨h0, -⟩
    · refine .done _ ⟨h1, h2, hdf', hhk.trans (holeKept_ent hA.kept hso fun _ h => h), σ1, hpost,
        fun a ha => ?_, .inl ⟨hw0, hl⟩⟩
      rcases hrt.2.2.2 a ha with h | h
      · exact .inl h
      · exact .inr h
    · exact absurd h20 h0

end

public section

/-- **`finish_growB7_` meets its contract** for a fresh allocation, given `malloc`'s with 48
bytes less of stack. -/
theorem fgB7_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S Sr : Nat}
    (hmal : MallocSpec rt Sr) (hS : Sr + 48 ≤ S) : FgB7Spec rt S := by
  intro σ0 m0 hpre
  rw [show Kraken.label! fgB7Sym = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.bind (entry_step hp (by omega) hpre) fun st h => ?_
  rcases h with h | ⟨g, h⟩
  · exact .done _ h
  · refine Eventually.bind (mal_step hp hmal hS hpre h) fun st' h' => ?_
    rcases h' with h' | ⟨_, h'⟩
    · exact .done _ h'
    · exact postM_step hp (by omega) hpre h'

end

#guard_axioms fgB7_spec

end ProverAsm.Runtime.X64.FinishGrowB7
