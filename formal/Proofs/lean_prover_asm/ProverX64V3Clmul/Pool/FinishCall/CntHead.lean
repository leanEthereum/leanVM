module

public import ProverX64V3Clmul.Pool.FinishCall.Copy
public import ProverX64V3Clmul.Pool.FinishCall.FinCtx

/-!
# The count pass's head in `segments::run`: `IN_TASK` cleared, the buffer allocated and filled (x86-64)

`cnt_head`: from `L608` (`3849`), where the fixups' dispatch ends, under `CntSite` and
`__rust_alloc`'s contract (`RustAllocSpec`), `run` clears `IN_TASK`, allocates the buffer of the
segments' count arrays' addresses (`8 L` bytes, none for no output) and copies them (`copy_spec`),
to `L636` (`3927`, `CHead`); or `handle_alloc_error` (a stop).

`CntSite` is what the count pass's code takes at `L608` besides the pool, memory `d`: the frame's place and
words, the runtime's state, the thread's facts, the outputs (their count arrays' addresses `seg`),
the run's state (`rs`: the counts' address `tot` at `32`, their count `P` at `40`), the counts
(`CountsApart`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall.Cnt

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Pool.Fixups (keepsAll reg_of_keepsAll)

@[expose] public section

section
variable [Kraken.Labels]

/-- The count pass's bytes off the frame: the outputs, the run's state's two words, the counts. -/
def CntFar (base rs tot : BitVec 64) (seg : Nat → BitVec 64) (L P : Nat) (q : BitVec 64) : Prop :=
  InRange base (584 * L) q ∨ InRange (rs + 32#64) 16 q ∨ ∃ j < P, slotReg tot seg L j q

/-- **What the count pass's code takes at `L608`**, memory `d`. -/
structure CntSite (rt : Runtime) (S Sa : Nat) (R it cell base rs tot : BitVec 64)
    (seg : Nat → BitVec 64) (L P T : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (d : DataMem) : Prop where
  frame : FrameFit S R
  sa : Sa ≤ S
  lowOk : ∀ q, stk R S q → (d.get? q).isSome ∧ ¬ σ.own q
  got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ stk R S (gotAddr l + BitVec.ofNat 64 i)
  rt : RtAt rt σ d
  topo : TopologyAt T d
  topoNw : NoWrap (addrOf topologyLabel) topoBytes
  tlt : T < 2 ^ 64
  itm : Mapped d it 1
  itNw : NoWrap it 1
  itStatics : ¬ Statics it
  itOwn : ¬ σ.own it
  itGot : GotApart it 1
  statLow : ∀ q, Statics q → ¬ stk R S q
  itLow : ¬ stk R S it
  wL : WordAt d (R + 16#64) 8 L
  wBase : WordAt d (R + 24#64) 8 base.toNat
  wEnd : WordAt d (R + 104#64) 8 (base + BitVec.ofNat 64 (584 * L)).toNat
  wIt : WordAt d (R + 64#64) 8 it.toNat
  wRs : WordAt d (R + 120#64) 8 rs.toNat
  rsTot : WordAt d (rs + 32#64) 8 tot.toNat
  rsP : WordAt d (rs + 40#64) 8 P
  rsNw : NoWrap (rs + 32#64) 16
  outs : Mapped d base (584 * L)
  outNw : base.toNat + 584 * L ≤ 2 ^ 64
  o64 : 584 * L < 2 ^ 64
  segW : ∀ k < L, WordAt d (outW base k) 8 (seg k).toNat
  cnt : CountsApart tot seg L P cell
  cntM : ∀ j < P, ∀ q < L + 1, Mapped d (countAddr tot seg j q) 4
  cntNw : ∀ j < P, ∀ q < L + 1, (countAddr tot seg j q).toNat + 4 ≤ 2 ^ 64
  totNw : tot.toNat + 4 * P < 2 ^ 64
  far : ∀ q, CntFar base rs tot seg L P q → ¬ stk R S q ∧ ¬ InRange it 1 q
  frameCnt : ∀ q, stk R S q → ∀ j < P, ¬ slotReg tot seg L j q
  rtOff : ∀ q, stk R S q ∨ InRange it 1 q ∨ CntFar base rs tot seg L P q → OffRt σ T tbs off lines q
  statOff : ∀ q, Statics q → OffRt σ T tbs off lines q

/-- **What the allocation leaves**, from `d` and the runtime at `σ` to `d1` and `σ'`, the call's stack
`Sa` below the return slot: the runtime's state in memory; the runtime owning only what it owned or
what was unmapped; the threads the same; the live blocks still live; for `L ≥ 1` outputs, the buffer `b` of `8 L` bytes a
new live block not wrapping around, each byte the runtime's or unmapped before and not the
runtime's now; mapped
memory that the runtime did not own kept; memory changed only where the runtime owned it, where it was unmapped, `IN_TASK`, the
call's stack and the frame's word at `312`; `IN_TASK` clear. -/
structure AllocOut (rt : Runtime) (Sa : Nat) (R it : BitVec 64) (σ σ' : RtState) (b : BitVec 64) (L : Nat)
    (d d1 : DataMem) : Prop where
  rt : RtAt rt σ' d1
  own : ∀ p, σ'.own p → σ.own p ∨ (d.get? p).isNone
  threads : SameThreads σ σ'
  live : ∀ x ∈ σ.live, x ∈ σ'.live
  blk : L = 0 ∨ ((b, 8 * L) ∈ σ'.live ∧ NoWrap b (8 * L) ∧
    ∀ i < 8 * L, (σ.own (b + BitVec.ofNat 64 i) ∨ (d.get? (b + BitVec.ofNat 64 i)).isNone) ∧
      ¬ σ'.own (b + BitVec.ofNat 64 i))
  kept : KeptOff (σ.own ·) d d1
  same : ∀ q, (d.get? q).isSome → ¬ σ.own q → ¬ InRange it 1 q → ¬ wakeSt R Sa q →
    ¬ InRange (R + 312#64) 8 q → d1.get? q = d.get? q
  it0 : WordAt d1 it 1 0
  liveNew : ∀ x ∈ σ'.live, x ∈ σ.live ∨ x = (b, 8 * L)

end

section
variable [Host]

/-- **At `L636`** (`3927`), from `L608`'s memory `d`: RAX the buffer `b`, RCX `0`, RSP the frame,
the direction flag clear; for some runtime state `σ'` and memory `d1` after the allocation
(`AllocOut`), the buffer filled from `d1` (`Copied`), the callee-saved registers as at `L608`. -/
def CHead (k : Nat) (rt : Runtime) (Sa : Nat) (R it base : BitVec 64) (L : Nat) (σ : RtState)
    (d : DataMem) (st0 st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 3927) ∧ reg st.data .rcx = 0#64 ∧ reg st.data .rsp = R ∧
    st.data.df = false ∧ (∀ r ∈ copyKeep, reg st.data r = reg st0.data r) ∧
    ∃ σ' d1, AllocOut rt Sa R it σ σ' (reg st.data .rax) L d d1 ∧
      Copied (reg st.data .rax) base L d1 st.data.dmem L

end

/-! ## The frame's bytes -/

theorem wakeSt_lt {S Sw : Nat} {R q : BitVec 64} (hF : FrameFit S R) (hsw : Sw ≤ S) (h : wakeSt R Sw q) :
    q.toNat < R.toNat := by
  have h3 := hF.hi
  have h4 := hF.lo
  have e := hF.wakeSt_toNat hsw
  have := q.isLt
  unfold wakeSt InRange at h
  rw [BitVec.toNat_sub, e] at h
  omega

/-- A frame window's bytes are at least `R + lo`. -/
theorem _root_.ProverX64V3Clmul.Pool.FinishCall.FrameFit.win_ge {S : Nat} {R q : BitVec 64} (h : FrameFit S R) {lo n : Nat}
    (hl : lo + n ≤ 2448) (hn : 0 < n) (hq : InRange (R + BitVec.ofNat 64 lo) n q) :
    R.toNat + lo ≤ q.toNat ∧ q.toNat < R.toNat + lo + n := by
  have hh := h.hi
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h.off_toNat (by omega)]; omega), h.off_toNat (by omega)] at hq
  exact hq

/-- A frame word below `312` is off the call's stack and the frame's word at `312`. -/
theorem frame_lo {S Sa : Nat} {R q : BitVec 64} (hF : FrameFit S R) (hsa : Sa ≤ S) {o n : Nat}
    (hon : o + n ≤ 312) (hn : 0 < n) (hq : InRange (R + BitVec.ofNat 64 o) n q) :
    stk R S q ∧ ¬ wakeSt R Sa q ∧ ¬ InRange (R + 312#64) 8 q := by
  have h1 := hF.win_ge (by omega) hn hq
  refine ⟨hF.win_stk (by omega) hn hq, fun hw ↦ ?_, fun h3 ↦ ?_⟩
  · have := wakeSt_lt hF hsa hw
    omega
  · have := hF.win_ge (lo := 312) (n := 8) (by decide) (by decide) h3
    omega

section
variable [Host] {k : Nat}

/-- What the head's walk leaves off its writes: the return slot, the frame's word at `312`,
`IN_TASK`. -/
theorem kH1_out {R it ret : BitVec 64} {m0 m : MachineData}
    (hwf : (renv R m0 [(it, 1)] [] (fun _ ↦ 0) ret).WFRo) (hm : Match (renv R m0 [(it, 1)] [] (fun _ ↦ 0) ret) kH.S1 m) {q : BitVec 64}
    (h1 : ¬ InRange (R - 8#64) 8 q) (h2 : ¬ InRange (R + 312#64) 8 q) (h3 : ¬ InRange it 1 q) :
    m.dmem.get? q = m0.dmem.get? q := by
  have hnw := hwf.noWrap 0 (R - 8#64) 2456 rfl
  have hnw1 := hwf.noWrap 1 it 1 rfl
  have e312 : (R + 312#64).toNat = (R - 8#64).toNat + 320 := by
    rw [show R + 312#64 = R - 8#64 + BitVec.ofNat 64 (312 + 8) from (fr_add R 312).symm,
      toNat_add_ofNat _ _ (by omega)]
  refine hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, hl, hh⟩ ↦ ?_
  rw [kH_S.2.2.2.2.2.2.2.2.2.1] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · simp only [Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at hl hh
    exact h1 ((ProverX64V3Clmul.Runtime.inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  · simp only [Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at hl hh
    exact h2 ((ProverX64V3Clmul.Runtime.inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  · simp only [Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at hl hh
    exact h3 ((ProverX64V3Clmul.Runtime.inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)

end

end

/-! ## The head -/

public section

section
variable [Host] {k : Nat}

/-- No output, as `run` tests it: the outputs' end (the frame's word at `104`) their base. -/
theorem cNone_eval {R base : BitVec 64} {L : Nat} {m : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} (hB : WordAt m.dmem (R + 24#64) 8 base.toNat)
    (hE : WordAt m.dmem (R + 104#64) 8 (base + BitVec.ofNat 64 (584 * L)).toNat) (hL : 584 * L < 2 ^ 64) :
    cNone.eval (renv R m rs ro vars ret) = decide (L = 0) := by
  show CmpOp.apply .eq .W64 ((Sym.load 0 (24 + 8) 8).eval (renv R m rs ro vars ret))
    ((Sym.load 0 (104 + 8) 8).eval (renv R m rs ro vars ret)) = _
  rw [renv_word hB, renv_word hE, ProverX64V3Clmul.Trace.ofNat_toNat',
    ProverX64V3Clmul.Trace.ofNat_toNat']
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro he
    have h0 : BitVec.ofNat 64 (584 * L) = 0#64 := by
      have := congrArg (· - base) he
      simp only [BitVec.sub_self] at this
      rw [BitVec.add_comm, BitVec.add_sub_cancel] at this
      exact this.symm
    have h1 := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL] at h1
    have h2 : 584 * L = 0 := h1
    exact (Nat.mul_eq_zero.mp h2).resolve_left (by decide)
  · rintro rfl
    show base = base + 0#64
    exact (BitVec.add_zero base).symm

/-- **The count pass's head** (`L608`, `3849`): `IN_TASK` cleared; the buffer of the count arrays'
addresses allocated (none for no output) and filled, to `L636` (`CHead`); or `handle_alloc_error`. -/
theorem cnt_head (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {S Sa : Nat}
    (halloc : RustAllocSpec rt Sa) {R it cell base rs tot : BitVec 64} {seg : Nat → BitVec 64}
    {L P T : Nat} {σ : RtState} {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat}
    {d : DataMem} (h : CntSite rt S Sa R it cell base rs tot seg L P T σ tbs off lines d)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3849)) (hd : st.data.dmem = d)
    (hrsp : reg st.data .rsp = R) (hrax : reg st.data .rax = it) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ CHead k rt Sa R it base L σ d st st') st := by
  subst hd
  have hF := h.frame
  have hsa := h.sa
  refine (Eventually.dfKept hdk (Q := fun st' ↦ AtStop st' ∨
    (st'.data.df = false → CHead k rt Sa R it base L σ st.data.dmem st st')) ?_).mono
      fun s ⟨hs, hsdf⟩ ↦ hs.imp id fun hc ↦ hc (hsdf.trans hdf)
  have hfm : Mapped st.data.dmem (R - 8#64) 2456 := fun i hi ↦ (h.lowOk _ (hF.frame_stk hi)).1
  have hfnw : NoWrap (R - 8#64) 2456 := by
    have := hF.fb; have := hF.hi; unfold NoWrap; omega
  let env : Env := renv R st.data [(it, 1)] [] (fun _ ↦ 0) (Host.addrOf (k + 3860)).toBitVec
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨hfm, hfnw⟩, ⟨h.itm, h.itNw⟩, trivial⟩
      (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
    intro b hb
    rw [List.mem_singleton] at hb
    subst hb
    exact hF.apart Nat.one_pos fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      rw [BitVec.add_zero]; exact h.itLow
  have hm : Match env copyH st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨renv_rsp hrsp, ?_, trivial⟩ trivial trivial trivial
    show reg st.data .rax = it + BitVec.ofInt 64 0
    rw [hrax, ProverX64V3Clmul.Trace.add_ofInt_zero]
  have hL : 584 * L < 2 ^ 64 := h.o64
  have c_none : cNone.eval env = decide (L = 0) := cNone_eval h.wBase h.wEnd hL
  obtain ⟨hs0, hax0, hcx0, hmem0, hk0, hs1, hdi1, hsi1, -, hmem1, hk1⟩ := kH_S
  have hit_stk : ∀ q, stk R S q → ¬ InRange it 1 q := fun q hq hi ↦ by
    rw [ProverX64V3Clmul.Runtime.eq_of_inRange_one hi] at hq; exact h.itLow hq
  have hwOwn : ∀ q, InRange it 1 q → ¬ σ.own q := fun q hq ↦ by
    rw [ProverX64V3Clmul.Runtime.eq_of_inRange_one hq]; exact h.itOwn
  have hwGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange it 1 (gotAddr l + BitVec.ofNat 64 i) :=
    fun l hl i hi hq ↦ h.itGot l hl i hi (by
      rw [ProverX64V3Clmul.Runtime.eq_of_inRange_one hq]; simp [InRange])
  refine walk_then hp kH_eq hwf.toWFRo (by walk_ret) hpc hm ⟨?_, ?_, trivial⟩
  · -- No output: no allocation.
    rintro st1 ⟨hm', ⟨hc, -⟩, hpc1⟩
    rw [c_none] at hc
    have hL0 : L = 0 := of_decide_eq_true hc
    subst hL0
    have hk : Kept st.data.dmem st1.data.dmem := hm'.kept_ro hwf.toWFRo
    have hso : SameOutside st.data.dmem st1.data.dmem (InRange it 1) := fun q hq ↦
      hm'.get?_mem0_ro hwf.toWFRo fun ⟨w, hw, b, sz, hb, hl, hh⟩ ↦ by
        have hw' : w ∈ kH.S0.mem := hw
        rw [hmem0, List.mem_singleton] at hw'
        subst hw'
        simp only [env, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only at hl hh
        have := h.itNw
        unfold NoWrap at this
        exact hq ((ProverX64V3Clmul.Runtime.inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
    have hit0 : WordAt st1.data.dmem it 1 0 := by
      have := ProverX64V3Clmul.Pool.Fixups.wordAt_of_write hm' (r := 1) (off := 0) (n := 1) (x := 0)
        (v := .lit 0) rfl (by decide)
        (fun i hi ↦ by obtain rfl : i = 0 := (by omega); show findWrite 1 0 kH.S0.mem = _; rw [hmem0]; rfl)
        rfl (by decide) (by decide)
      rwa [BitVec.add_zero] at this
    have hax : reg st1.data .rax = 8#64 := (hm'.regs .rax _ hax0).trans rfl
    refine .done _ (.inr fun hdf1 ↦ ⟨hpc1, (hm'.regs .rcx _ hcx0).trans rfl,
      (hm'.regs .rsp _ hs0).trans (renv_rsp hrsp).symm |>.trans hrsp, hdf1,
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk0 hr, σ, st1.data.dmem, ?_, ?_⟩)
    · exact ⟨RtAt.of_same h.rt hk hso hwOwn hwGot, fun _ h ↦ .inl h, ⟨rfl, rfl⟩, fun _ h ↦ h, .inl rfl, fun q _ hq ↦ hk q hq,
        fun q _ _ hq _ _ ↦ hso q hq, hit0, fun _ h ↦ .inl h⟩
    · exact ⟨fun i hi ↦ absurd hi (by omega), fun _ _ ↦ rfl, fun _ h ↦ h⟩
  · -- `__rust_alloc(8 L, 8)`.
    rintro st1 ⟨hm', ⟨hc, -⟩, hpc1⟩
    rw [c_none] at hc
    have hL0 : L ≠ 0 := of_decide_eq_false hc
    have hk1' : Kept st.data.dmem st1.data.dmem := hm'.kept_ro hwf.toWFRo
    -- The walk wrote the return slot, the frame's word at `312` and `IN_TASK`.
    let W1 : BitVec 64 → Prop := fun q ↦
      InRange (R - 8#64) 8 q ∨ InRange (R + 312#64) 8 q ∨ InRange it 1 q
    have hso1 : SameOutside st.data.dmem st1.data.dmem W1 := fun q hq ↦
      kH1_out hwf.toWFRo hm' (fun h' ↦ hq (.inl h')) (fun h' ↦ hq (.inr (.inl h')))
        (fun h' ↦ hq (.inr (.inr h')))
    have hW1stk : ∀ q, InRange (R - 8#64) 8 q ∨ InRange (R + 312#64) 8 q → stk R S q := by
      rintro q (hq | hq)
      · exact wakeSt_stk hF hsa (wakeSt_of_ret hF hsa hq)
      · exact hF.win_stk (by decide) (by decide) hq
    have hW1own : ∀ q, W1 q → ¬ σ.own q := by
      rintro q (hq | hq | hq)
      · exact (h.lowOk q (hW1stk q (.inl hq))).2
      · exact (h.lowOk q (hW1stk q (.inr hq))).2
      · exact hwOwn q hq
    have hW1got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W1 (gotAddr l + BitVec.ofNat 64 i) := by
      rintro l hl i hi (hq | hq | hq)
      · exact h.got l hl i hi (hW1stk _ (.inl hq))
      · exact h.got l hl i hi (hW1stk _ (.inr hq))
      · exact hwGot l hl i hi hq
    have hrsp1 : rspOf st1.data = R - 8#64 :=
      (hm'.regs .rsp _ hs1).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _)
    have hLv : (LS'.eval env) = BitVec.ofNat 64 L := renv_word (o := 16) h.wL
    have hdi : (reg st1.data .rdi).toNat = 8 * L := by
      have e : reg st1.data .rdi = _ := hm'.regs .rdi _ hdi1
      rw [e]
      show (BinOp.apply .mul .W64 (LS'.eval env) (BitVec.ofNat 64 8)).toNat = _
      rw [hLv, ProverX64V3Clmul.Trace.mul_apply, BitVec.toNat_ofNat]
      omega
    have hsi : (reg st1.data .rsi).toNat = 8 := by
      have e : reg st1.data .rsi = _ := hm'.regs .rsi _ hsi1
      rw [e]; rfl
    have hws : ∀ q, wakeSt R Sa q → (st.data.dmem.get? q).isSome ∧ ¬ σ.own q := fun q hq ↦
      h.lowOk q (wakeSt_stk hF hsa hq)
    have hpre : RtPre rt Sa σ st1.data := by
      have e := hF.wakeSt_toNat hsa
      have e1 := hF.fb
      have := hF.lo
      refine ⟨⟨by rw [hrsp1]; omega, by rw [hrsp1]; omega, fun i hi ↦ ?_⟩,
        rt.inv_frame σ _ _ h.rt.1 fun q hq ↦ hso1 q fun hW ↦ hW1own q hW hq,
        LiveApart.of_kept h.rt.2.1 hk1', fun q hq ↦ ?_,
        GotSlots.of_sameOutside h.rt.2.2 hso1 hW1got, fun l hl i hi hq ↦ ?_⟩
      · rw [hrsp1]
        exact hk1' _ (hws _ (inRange_add (by omega) hi)).1
      · unfold scratchRet at hq; rw [hrsp1] at hq; exact (hws q hq).2
      · unfold scratchRet at hq; rw [hrsp1] at hq
        exact h.got l hl i hi (wakeSt_stk hF hsa hq)
    refine call_leaf (env := env) hpc1 (halloc σ)
      ⟨hpre, by rw [hdi]; omega, ⟨3, by rw [hsi]⟩, hm'.df.trans hdf⟩ ?_
    rintro st2 hpc2 hrsp2 ⟨⟨σ', hpost, hres, -⟩, -⟩
    rw [hdi] at hres
    obtain ⟨hsv, hinv2, hla2, hso2, hown2, hgs2, hth2⟩ := hpost
    have hk12 : KeptOff (σ.own ·) st1.data.dmem st2.data.dmem := fun q hn hq ↦ hsv.2 q (fun h ↦ h.elim hn id) hq
    have hrsp2' : reg st2.data .rsp = R := by
      show rspOf st2.data = R
      rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
    -- Memory after the call, against `L608`'s.
    have hsame : ∀ q, (st.data.dmem.get? q).isSome → ¬ σ.own q → ¬ InRange it 1 q → ¬ wakeSt R Sa q →
        ¬ InRange (R + 312#64) 8 q → st2.data.dmem.get? q = st.data.dmem.get? q := by
      intro q hq ho hi hw h3
      have hq1 : st1.data.dmem.get? q = st.data.dmem.get? q := hso1 q (by
        rintro (h' | h' | h')
        exacts [hw (wakeSt_of_ret hF hsa h'), h3 h', hi h'])
      rw [hso2 q ?_, hq1]
      rintro (h' | h' | h' | h')
      · exact ho h'
      · exact hw (wakeSt_of_scratch (by unfold scratch at h'; rw [hrsp1] at h'; exact h'))
      · exact h'
      · have h4 := hk1' q hq
        rw [Option.isNone_iff_eq_none] at h'
        rw [h'] at h4
        exact absurd h4 (by simp)
    have hk2 : KeptOff (σ.own ·) st.data.dmem st2.data.dmem := fun q hn hq ↦ hk12 q hn (hk1' q hq)
    have hun : ∀ q, (st1.data.dmem.get? q).isNone → (st.data.dmem.get? q).isNone := fun q hq ↦ by
      cases e : st.data.dmem.get? q with
      | none => rfl
      | some _ =>
        have := hk1' q (by rw [e]; rfl)
        rw [Option.isNone_iff_eq_none] at hq
        rw [hq] at this
        exact absurd this (by simp)
    -- The frame's words below `312` as at `L608`.
    have hfw : ∀ {o n v : Nat}, o + n ≤ 312 → 0 < n → WordAt st.data.dmem (R + BitVec.ofNat 64 o) n v →
        WordAt st2.data.dmem (R + BitVec.ofNat 64 o) n v := by
      intro o n v hon hn hw
      refine hw.of_agree fun i hi ↦ ?_
      have hq := inRange_add (a := R + BitVec.ofNat 64 o) (show n < 2 ^ 64 by omega) hi
      obtain ⟨hstk, hws, h3⟩ := frame_lo hF hsa hon hn hq
      exact hsame _ (h.lowOk _ hstk).1 (h.lowOk _ hstk).2 (hit_stk _ hstk) hws h3
    -- `IN_TASK` clear.
    have hit1 : WordAt st1.data.dmem it 1 0 := by
      have := ProverX64V3Clmul.Pool.Fixups.wordAt_of_write hm' (r := 1) (off := 0) (n := 1) (x := 0)
        (v := .lit 0) rfl (by decide)
        (fun i hi ↦ by obtain rfl : i = 0 := (by omega); show findWrite 1 0 kH.S1.mem = _; rw [hmem1]; rfl)
        rfl (by decide) (by decide)
      rwa [BitVec.add_zero] at this
    have hitm : (st.data.dmem.get? it).isSome := by
      have := h.itm 0 (by decide); rwa [BitVec.add_zero] at this
    have hit2 : WordAt st2.data.dmem it 1 0 := hit1.of_agree fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      rw [BitVec.add_zero]
      refine hso2 it ?_
      rintro (h' | h' | h' | h')
      · exact h.itOwn h'
      · exact h.itLow (wakeSt_stk hF hsa (wakeSt_of_scratch (by unfold scratch at h'; rw [hrsp1] at h'; exact h')))
      · exact h'
      · have := hk1' it hitm
        rw [Option.isNone_iff_eq_none] at h'
        rw [h'] at this
        exact absurd this (by simp)
    have hL55 : L < 2 ^ 55 := by omega
    have hfm2 : Mapped st2.data.dmem (R - 8#64) 2456 := fun i hi ↦ hk2 _ (h.lowOk _ (hF.frame_stk hi)).2 (hfm i hi)
    -- The block, when one: off every mapped byte the runtime did not own.
    have hctx : reg st2.data .rax ≠ 0 → CopyCtx R it (reg st2.data .rax) base L st2.data.dmem := by
      intro hb0
      obtain ⟨hbm, hbnw, hbB⟩ := (hres.resolve_left fun h' ↦ hb0 h'.1).2.1
      have hnotb : ∀ q, (st.data.dmem.get? q).isSome → ¬ σ.own q →
          ¬ InRange (reg st2.data .rax) (8 * L) q := fun q hq ho hin ↦ by
        have e := ProverX64V3Clmul.Runtime.addr_of_sub' (reg st2.data .rax) q
        have hi : (q - reg st2.data .rax).toNat < 8 * L := hin
        rcases (hbB _ hi).1 with h' | h' | h'
        · rw [e] at h'; exact ho h'
        · rw [e] at h'
          have := hun q h'
          rw [Option.isNone_iff_eq_none] at this
          rw [this] at hq
          exact absurd hq (by simp)
        · exact h'
      have hout : ∀ q, InRange base (584 * L) q → (st.data.dmem.get? q).isSome ∧ ¬ σ.own q := by
        intro q hq
        refine ⟨?_, (h.rtOff q (.inr (.inr (.inl hq)))).1⟩
        have e := ProverX64V3Clmul.Runtime.addr_of_sub' base q
        rw [← e]
        exact h.outs _ hq
      exact ⟨⟨hbnw, by omega, h.outNw, h.o64, hbm, fun i hi ↦ hk2 _ (hout _ (inRange_add hL hi)).2 (h.outs i hi),
          fun q hq ↦ hnotb q (hout q hq).1 (hout q hq).2⟩,
        hfm2, hfnw, hit2, h.itNw,
        fun q hq ↦ hnotb q (h.lowOk q (hF.stk_of_frame hq)).1 (h.lowOk q (hF.stk_of_frame hq)).2,
        hnotb it hitm h.itOwn,
        hfw (by decide) (by decide) h.wL, hfw (by decide) (by decide) h.wBase,
        hfw (by decide) (by decide) h.wIt⟩
    refine (copy_spec hp (hpc2.trans rfl) hrsp2' (Nat.pos_of_ne_zero hL0) hctx hfm2 hfnw
      (hfw (by decide) (by decide) h.wL) (hfw (by decide) (by decide) h.wBase) hL55).mono
      fun s hs ↦ hs.imp id fun ⟨hb0, hce⟩ hdfs ↦ ?_
    unfold CopyEnd at hce
    obtain ⟨hpcs, hax, hcx, hrsps, hcop, hregs, -⟩ := hce
    obtain ⟨-, hhand, -, hlive⟩ := hres.resolve_left fun h' ↦ hb0 h'.1
    refine ⟨hpcs, hcx, hrsps, hdfs, fun r hr ↦ ?_, σ', st2.data.dmem, ?_, by rw [hax]; exact hcop⟩
    · have hcs : calleeSaved r = true := by
        simp only [copyKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
      exact (hregs r hr).trans ((hsv.1 r hcs).trans
        (reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk1 hr))
    · rw [hax]
      refine ⟨⟨hinv2, hla2, hgs2⟩, fun p hp ↦ ?_, hth2, fun x hx ↦ by rw [hlive]; exact List.mem_cons_of_mem _ hx,
        .inr ⟨by rw [hlive]; exact List.mem_cons_self .., hhand.2.1, fun i hi ↦ ⟨?_, (hhand.2.2 i hi).2.1⟩⟩,
        hk2, hsame, hit2, fun x hx ↦ ?_⟩
      · rcases hown2 p hp with h' | h' | h'
        · exact .inl h'
        · exact .inr (hun p h')
        · exact h'.elim
      · rcases (hhand.2.2 i hi).1 with h' | h' | h'
        · exact .inl h'
        · exact .inr (hun _ h')
        · exact h'.elim
      · rw [hlive, List.mem_cons] at hx
        exact hx.symm

end

end

end ProverX64V3Clmul.Pool.FinishCall.Cnt
