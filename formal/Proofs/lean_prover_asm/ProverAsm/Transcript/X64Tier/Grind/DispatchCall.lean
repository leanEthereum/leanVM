module

public import ProverAsm.Transcript.X64Tier.Grind.DispatchJob
public import ProverAsm.Runtime.FirstDispatch
public import ProverX64V3Clmul.Runtime.WakeLoop
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Runtime.WakeLoop
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind
import ProverAsm.Heavy

/-!
# `grind`'s window dispatch: `drain`'s call and its precondition (x86-64)

Past the wake loop (`.LBB151_29`, directive 191) `grind` calls `drain(p)`, R12 the `Pool`, and
`drain` returns to directive 195 (`.Ltmp3240`).

- `call_drain`: the call, from RSP `F`: at `drain`'s entry with RDI the `Pool`, the return address
  directive 195 in the slot at `F - 8`, memory changed only there.
- `drain_pre`: at `drain`'s entry, from the dispatch's `DispatchPre` and memory changed since only
  where the lock and the wake loop write (`PreW`: the lock guard's slots, the pool's memory, the
  futex wake's stack with the return slot), with the job's words and the counter `0` in the
  `Pool`: `grind_drain`'s precondition for the window's job, the workers' blocks of thread-local
  storage rebased to `drain`'s `@DTPOFF` (`rebase`).
- `best_align`, `cell_notJ`: `grind_drain`'s side conditions.

The dispatch's area (`dispatchArea`) is the bytes from `dispatchStack S` below `F` to the frame's
end, as `toNat`s (`inArea`).
-/

namespace ProverAsm.Transcript.X64Tier.Grind.DispCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Transcript
  ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Keccak
open LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)
open ProverX64V3Clmul.Runtime (inRange_add RtAt.of_same PoolAt.bytes TopologyAt.of_agree
  frame_same Statics)
open ProverX64V3Clmul.Runtime.WakeLoop (wakeSt wakeSt_toNat)
open ProverX64V3Clmul.Trace (add_ofInt_zero writesIn)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)

@[expose] public section

/-- `drain`'s call: the call (191) and its return (195). -/
def cuts : List Nat := [191, 195]

/-- At the call: region 0 the return slot, the 8 bytes from `F - 8`. -/
def callS : SState := initRo [] [8] [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_walk wCall := run code (jumpTable code) cuts 191 callS

@[expose] public section

theorem wCall_eq : run code (jumpTable code) cuts 191 callS =
    some [⟨[], wCall.S0, .call drainLabel 195⟩] := by
  rw [wCall]; rfl

/-- RDI the `Pool` (R12), the return address pushed, the callee-saved registers kept. -/
theorem wCall_S : wCall.S0.reg .rsp = some (.ptr 0 0) ∧ wCall.S0.reg .rdi = some (.reg .r12) ∧
    writesIn [0] wCall.S0 = true ∧ keepsAll wCall.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] = true := by
  heavy_decide

section
variable [Host]

/-- **`drain`'s call** (directive 191): at `drain`'s entry, RSP the return slot `F - 8` holding
directive 195, RDI the `Pool` (R12), the callee-saved registers and the direction flag kept, memory
changed only in the return slot. -/
theorem call_drain {k : Nat} (hp : Placed code k) {F : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 191)) (hrsp : reg st.data .rsp = F)
    (hfm : Mapped st.data.dmem (F - 8#64) 8) (hnw : NoWrap (F - 8#64) 8) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! drainLabel ∧
      retOf st'.data = Host.addrOf (k + 195) ∧ rspOf st'.data = F - 8#64 ∧
      reg st'.data .rdi = reg st.data .r12 ∧
      (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st'.data r = reg st.data r) ∧
      st'.data.df = st.data.df ∧ Kept st.data.dmem st'.data.dmem ∧
      SameOutside st.data.dmem st'.data.dmem (InRange (F - 8#64) 8)) st := by
  let env : Env := Env.ofMachine st.data [(F - 8#64, 8)] (fun _ ↦ 0) (Host.addrOf (k + 195)).toBitVec
  have hwf : env.WF := Env.wf_of ⟨⟨hfm, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env callS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
  obtain ⟨hs0, hdi0, hw0, hk0⟩ := wCall_S
  refine walk_then hp wCall_eq hwf.toWFRo ⟨rfl, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d3, pc3⟩ ⟨hm', -, hpc3, hret3⟩
  refine .done _ ⟨hpc3, hret3, (hm'.regs .rsp (.ptr 0 0) hs0).trans (add_ofInt_zero _),
    hm'.regs .rdi _ hdi0, fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk0 hr, hm'.df,
    hm'.kept hwf, fun q hq ↦ ?_⟩
  exact frame_same hm' hwf.toWFRo rfl (rs := []) hw0 (P := fun i ↦ i < 8)
    (fun i hi hP ↦ absurd hi hP) (fun hin ↦ absurd hin hq) (fun r hr ↦ by cases hr)

end

/-! ## Addresses -/

theorem toNat_addN {a : BitVec 64} {x : Nat} (h : a.toNat + x < 2 ^ 64) :
    (a + BitVec.ofNat 64 x).toNat = a.toNat + x := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
    Nat.mod_eq_of_lt h]

theorem toNat_subN {a : BitVec 64} {x : Nat} (h : x ≤ a.toNat) :
    (a - BitVec.ofNat 64 x).toNat = a.toNat - x := by
  have := a.isLt
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- `InRange` of `n` bytes from `a` (whose `toNat` is `A`) that do not wrap around, as `toNat`s. -/
theorem inRange_toNat {a q : BitVec 64} {A : Nat} (n : Nat) (e : a.toNat = A) (h : A + n ≤ 2 ^ 64) :
    InRange a n q ↔ A ≤ q.toNat ∧ q.toNat < A + n := by
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; exact h), e]

/-- A byte of the frame's `n` bytes at offset `o`, as a `toNat`. -/
theorem frame_in {F q : BitVec 64} {o n : Nat} (hF : F.toNat + frameBytes ≤ 2 ^ 64)
    (hn : 0 < n) (hon : o + n ≤ frameBytes) (hq : InRange (F + BitVec.ofNat 64 o) n q) :
    F.toNat + o ≤ q.toNat ∧ q.toNat < F.toNat + o + n := by
  have hfb : frameBytes = 672 := rfl
  have e := toNat_addN (a := F) (x := o) (by omega)
  exact (inRange_toNat n e (by omega)).mp hq

/-- **The dispatch's area**, as `toNat`s: from `dispatchStack S` below `F` to the frame's end. -/
theorem inArea {S : Nat} {F q : BitVec 64} (h1 : dispatchStack S ≤ F.toNat)
    (h2 : F.toNat + frameBytes ≤ 2 ^ 64) (hlo : F.toNat - dispatchStack S ≤ q.toNat)
    (hhi : q.toNat < F.toNat + frameBytes) :
    InRange (dispatchArea S F).1 (dispatchArea S F).2 q := by
  have e := toNat_subN (a := F) h1
  show InRange (F - BitVec.ofNat 64 (dispatchStack S)) (dispatchStack S + frameBytes) q
  generalize dispatchStack S = D at *
  generalize frameBytes = N at *
  exact (inRange_toNat (D + N) e (by omega)).mpr ⟨hlo, by omega⟩

/-- The futex wake's stack with the return slot, as `toNat`s. -/
theorem wakeSt_iff {F q : BitVec 64} {S : Nat} (h : 8 + S ≤ F.toNat) :
    wakeSt F S q ↔ F.toNat - 8 - S ≤ q.toNat ∧ q.toNat < F.toNat := by
  have e := wakeSt_toNat (F := F) h
  unfold wakeSt
  rw [inRange_toNat (S + 8) e (by have := F.isLt; omega)]
  omega

/-- The workers' blocks of thread-local storage, rebased so that `SCRATCH` is at `@DTPOFF` `off`:
`scratchCell (rebase sc off i) off` is `scratchCell (sc.tbs i) sc.off`. -/
def rebase (sc : Scratches) (off : Nat) (i : Nat) : BitVec 64 :=
  sc.tbs i + BitVec.ofNat 64 sc.off - BitVec.ofNat 64 off

theorem scratchCell_rebase (sc : Scratches) (off i : Nat) :
    scratchCell (rebase sc off i) off = scratchCell (sc.tbs i) sc.off :=
  BitVec.sub_add_cancel _ _

theorem rebase_eq (sc : Scratches) (off : Nat) :
    (fun i ↦ scratchCell (rebase sc off i) off) = fun i ↦ scratchCell (sc.tbs i) sc.off :=
  funext (scratchCell_rebase sc off)

section
variable [Kraken.Labels]

theorem offRt_rebase {σ : RtState} {T : Nat} (sc : Scratches) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (q : BitVec 64) :
    OffRt σ T (rebase sc off) off lines q ↔ OffRt σ T sc.tbs sc.off lines q := by
  simp only [OffRt, scratchCell_rebase]

omit [Kraken.Labels] in
theorem tlsScratch_rebase {σ : RtState} {T : Nat} (sc : Scratches) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (d : DataMem) :
    TlsScratch σ T (rebase sc off) off lines d ↔ TlsScratch σ T sc.tbs sc.off lines d := by
  simp only [TlsScratch, scratchCell_rebase]

/-- The writes before `drain`'s call, from the dispatch's memory `d0`: the lock guard's slots, the
pool's memory and the futex wake's stack with the return slot. -/
def PreW (S : Nat) (F p wp : BitVec 64) (T : Nat) (d0 : DataMem) (q : BitVec 64) : Prop :=
  InRange (F + 12#64) 12 q ∨ PoolMem p wp T d0 q ∨ wakeSt F S q

end

/-! ## At `drain`'s entry -/

section
variable [Host]

variable {k : Nat} {rt : Runtime} {S : Nat} {cell : BitVec 64} {σ : RtState} {T : Nat}
  {p wp : BitVec 64} {sc : Scratches} {it dtpoff : BitVec 64} {tmpl : KeccakState} {pos bits w : Nat}
  {st : MachineState}

theorem _root_.ProverAsm.Transcript.X64Tier.Grind.DispatchPre.lo (h : DispatchPre k rt S cell σ T p wp sc it dtpoff tmpl pos bits w st) :
    dispatchStack S ≤ (rspOf st.data).toNat := h.stack.1

theorem _root_.ProverAsm.Transcript.X64Tier.Grind.DispatchPre.hi (h : DispatchPre k rt S cell σ T p wp sc it dtpoff tmpl pos bits w st) :
    (rspOf st.data).toNat + frameBytes ≤ 2 ^ 64 := h.frameNw

/-- A write before `drain`'s call is in the dispatch's area below the frame's offset `24`, or the
pool's memory. -/
theorem preW_cases (h : DispatchPre k rt S cell σ T p wp sc it dtpoff tmpl pos bits w st) {q : BitVec 64}
    (hq : PreW S (rspOf st.data) p wp T st.data.dmem q) :
    ((rspOf st.data).toNat - dispatchStack S ≤ q.toNat ∧ q.toNat < (rspOf st.data).toNat + 24) ∨
      PoolMem p wp T st.data.dmem q := by
  have h1 := h.lo
  have h2 := h.hi
  have hfb : frameBytes = 672 := rfl
  have hds : dispatchStack S = S + drainFrame + 8 := rfl
  rcases hq with hq | hq | hq
  · have := frame_in (o := 12) (n := 12) h2 (by decide) (by decide) hq
    exact .inl ⟨by omega, by omega⟩
  · exact .inr hq
  · rw [wakeSt_iff (by omega)] at hq
    exact .inl ⟨by omega, by omega⟩

/-- **The window's job's bytes**: the frame from offset `28`, or `first_nonce`'s tables. -/
theorem jFrame {F q : BitVec 64} (hF : F.toNat + frameBytes ≤ 2 ^ 64)
    (hJ : GrindJ (frameEnv F) (frameData F) q) :
    (F.toNat + 28 ≤ q.toNat ∧ q.toNat < F.toNat + frameBytes) ∨
      InRegions (tableRegions firstNonceTables) q := by
  have hfb : frameBytes = 672 := rfl
  obtain ⟨r, hr, hq⟩ := hJ
  simp only [grindJobRegions, GrindEnv.reads, frameEnv, frameData, List.cons_append, List.mem_cons,
    List.mem_append, List.not_mem_nil] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ht
  · have := frame_in (o := 80) (n := 8) hF (by decide) (by decide) hq; exact .inl ⟨by omega, by omega⟩
  · have := frame_in (o := 88) (n := 16) hF (by decide) (by decide) hq; exact .inl ⟨by omega, by omega⟩
  · have := frame_in (o := 136) (n := 16) hF (by decide) (by decide) hq; exact .inl ⟨by omega, by omega⟩
  · have := frame_in (o := 152) (n := 24) hF (by decide) (by decide) hq; exact .inl ⟨by omega, by omega⟩
  · have := frame_in (o := 128) (n := 8) hF (by decide) (by decide) hq; exact .inl ⟨by omega, by omega⟩
  · have := frame_in (o := 416) (n := 200) hF (by decide) (by decide) hq; exact .inl ⟨by omega, by omega⟩
  · have := frame_in (o := 72) (n := 8) hF (by decide) (by decide) hq; exact .inl ⟨by omega, by omega⟩
  · have := frame_in (o := 28) (n := 1) hF (by decide) (by decide) hq; exact .inl ⟨by omega, by omega⟩
  · exact .inr ⟨r, ht.resolve_left id, hq⟩

/-- `best` is 8-aligned. -/
theorem best_align (h : DispatchPre k rt S cell σ T p wp sc it dtpoff tmpl pos bits w st) :
    (frameEnv (rspOf st.data)).best.toNat % 8 = 0 := by
  have h2 := h.hi
  have hfb : frameBytes = 672 := rfl
  show (rspOf st.data + BitVec.ofNat 64 80).toNat % 8 = 0
  rw [toNat_addN (by omega)]
  have := h.align
  omega

/-- No byte of the dispatcher's `WORKER_ID` is one of the job's. -/
theorem cell_notJ (h : DispatchPre k rt S cell σ T p wp sc it dtpoff tmpl pos bits w st) :
    ∀ i < 8, ¬ GrindJ (frameEnv (rspOf st.data)) (frameData (rspOf st.data))
      (cell + BitVec.ofNat 64 i) := fun i hi hJ ↦ by
  have hfb : frameBytes = 672 := rfl
  have hsh := h.shared (cell + BitVec.ofNat 64 i) (.inl (.inr (.inr (.inr (inRange_add (by decide) hi)))))
  rcases jFrame h.hi hJ with ⟨h1, h2⟩ | ht
  · exact hsh.2.2 (inArea h.lo h.hi (by omega) h2)
  · obtain ⟨r, hr, hq⟩ := ht
    exact hsh.1 ⟨r, List.mem_append_right _ hr, hq⟩

/-- **`grind_drain`'s precondition at `drain`'s entry**: from the dispatch's `DispatchPre` at `st`,
memory changed only where the lock and the wake loop write (`PreW`) and mapped memory kept, RSP the
return slot `F - 8`, RDI the `Pool`, the direction flag clear, the job's words and the counter `0`
in the `Pool`. -/
theorem drain_pre (h : DispatchPre k rt S cell σ T p wp sc it dtpoff tmpl pos bits w st) (off : Nat)
    {w0 : Nat} (hw0 : WordAt st.data.dmem cell 8 w0) (hlt : w0 < T) {m : MachineData}
    (hrsp : rspOf m = rspOf st.data - 8#64) (hrdi : reg m .rdi = p) (hdf : m.df = false)
    (hk : Kept st.data.dmem m.dmem)
    (hs : SameOutside st.data.dmem m.dmem (PreW S (rspOf st.data) p wp T st.data.dmem))
    (hj0 : WordAt m.dmem (p + BitVec.ofNat 64 poolJob) 8 (frameData (rspOf st.data)).toNat)
    (hj1 : WordAt m.dmem (p + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf grindVtableLabel).toNat)
    (hj2 : WordAt m.dmem (p + BitVec.ofNat 64 (poolJob + 16)) 8 512)
    (hctr : WordAt m.dmem (p + BitVec.ofNat 64 poolCounter) 8 0) :
    DrainPre S T (grindJob (frameData (rspOf st.data))) cell 0 w0 m ∧
      GrindInv (frameData (rspOf st.data)) (frameEnv (rspOf st.data)) tmpl pos bits w m.dmem ∧
      RtAt rt σ m.dmem ∧ TlsScratch σ T (rebase sc off) off sc.lines m.dmem ∧
      (∀ q, GrindJ (frameEnv (rspOf st.data)) (frameData (rspOf st.data)) q ∨
          scratchRet m (S + drainFrame) q → OffRt σ T (rebase sc off) off sc.lines q) ∧
      ∀ q, scratchRet m (S + drainFrame) q →
        ¬ GrindJ (frameEnv (rspOf st.data)) (frameData (rspOf st.data)) q := by
  set F := rspOf st.data with hF
  set d0 := st.data.dmem with hd0
  have hFn : F.toNat = (rspOf st.data).toNat := rfl
  have h1 : dispatchStack S ≤ F.toNat := h.lo
  have h2 : F.toNat + frameBytes ≤ 2 ^ 64 := h.hi
  have hal : F.toNat % 16 = 0 := h.align
  have hfb : frameBytes = 672 := rfl
  have hds : dispatchStack S = S + drainFrame + 8 := rfl
  have hdr : drainFrame = 128 := rfl
  have hA : ∀ q, F.toNat - dispatchStack S ≤ q.toNat → q.toNat < F.toNat + frameBytes →
      InRange (dispatchArea S F).1 (dispatchArea S F).2 q := fun q hlo hhi ↦ inArea h1 h2 hlo hhi
  -- A byte off the dispatch's area and the pool's memory, and a frame byte from offset `24`, are
  -- as at the dispatch.
  have keep0 : ∀ q, ¬ InRange (dispatchArea S F).1 (dispatchArea S F).2 q →
      ¬ PoolMem p wp T d0 q → m.dmem.get? q = d0.get? q := fun q hnA hnP ↦
    hs q fun hw ↦ (preW_cases h hw).elim (fun ⟨a, b⟩ ↦ hnA (hA q a (by omega))) hnP
  have keepHi : ∀ q, F.toNat + 24 ≤ q.toNat → q.toNat < F.toNat + frameBytes →
      m.dmem.get? q = d0.get? q := fun q hlo hhi ↦
    hs q fun hw ↦ (preW_cases h hw).elim (fun ⟨_, b⟩ ↦ by omega)
      fun hP ↦ (h.off q (.inl (hA q (by omega) hhi))).2.1 hP
  have keepJ : ∀ q, GrindJ (frameEnv F) (frameData F) q → m.dmem.get? q = d0.get? q := fun q hJ ↦
    (jFrame h2 hJ).elim (fun ⟨a, b⟩ ↦ keepHi q (by omega) b) fun ht ↦
      keep0 q (h.tablesOff q · ht) (h.off q (.inr ht)).2.1
  -- The scratch stack of `drain`'s callees, below the return slot.
  have hrspN : (rspOf m).toNat = F.toNat - 8 := by rw [hrsp, toNat_subN (by omega)]
  have scr : ∀ q, scratchRet m (S + drainFrame) q →
      F.toNat - dispatchStack S ≤ q.toNat ∧ q.toNat < F.toNat := fun q hq ↦ by
    have e : (rspOf m - BitVec.ofNat 64 (S + drainFrame)).toNat = F.toNat - dispatchStack S := by
      rw [toNat_subN (by omega), hrspN]; omega
    unfold scratchRet at hq
    rw [inRange_toNat (S + drainFrame + 8) e (by omega)] at hq
    omega
  have hJnS : ∀ q, scratchRet m (S + drainFrame) q → ¬ GrindJ (frameEnv F) (frameData F) q :=
    fun q hq hJ ↦ by
      have ⟨a, b⟩ := scr q hq
      rcases jFrame h2 hJ with ⟨c, _⟩ | ht
      · omega
      · exact h.tablesOff q (hA q a (by omega)) ht
  have hPS : ∀ q, PoolMem p wp T d0 q → ¬ Statics q := fun q ↦ h.pool.not_statics (q := q)
  refine ⟨?_, ?_, ?_, ?_, fun q hq ↦ ?_, hJnS⟩
  · -- `drain`'s precondition.
    refine ⟨?_, by rw [hrspN]; omega, ?_, by rw [hrdi]; exact (PoolAt.bytes h.ready.2.1.pool).2,
      by rw [hrdi]; exact hctr, ?_, ?_, hlt, hdf⟩
    · have e : rspOf m - BitVec.ofNat 64 (S + drainFrame) = F - BitVec.ofNat 64 (dispatchStack S) :=
        BitVec.eq_of_toNat_eq (by rw [toNat_subN (by omega), toNat_subN h1, hrspN]; omega)
      refine ⟨by omega, by omega, fun i hi ↦ ?_⟩
      rw [e]
      exact hk _ (h.stack.2.2 i (by omega))
    · exact TopologyAt.of_agree h.ready.1 fun i hi ↦ keep0 _
        (h.shared _ (.inl (.inr (.inl (inRange_add (by decide) (by unfold topoBytes at hi; omega)))))).2.2
        fun hP ↦ hPS _ hP (.inl (inRange_add (by decide) hi))
    · rw [hrdi]
      refine ⟨fun h0 ↦ ?_, hj0, hj1, hj2, ?_, h.vt.2⟩
      · have h0' : F + BitVec.ofNat 64 88 = 0#64 := h0
        have := congrArg BitVec.toNat h0'
        rw [toNat_addN (by omega)] at this
        simp at this
      · refine h.vt.1.of_agree fun i hi ↦ ?_
        have e : addrOf grindVtableLabel + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i =
            addrOf grindVtableLabel + BitVec.ofNat 64 (vtableCall + i) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hi' : vtableCall + i < 48 := by unfold vtableCall; omega
        rw [e]
        exact keep0 _ (h.shared _ (.inr (.inr (.inl (inRange_add (by decide) hi'))))).2.2
          (h.vtPool _ hi')
    · exact hw0.of_agree fun i hi ↦ keep0 _
        (h.shared _ (.inl (.inr (.inr (.inr (inRange_add (by decide) hi)))))).2.2 (h.pool.cellApart i hi)
  · -- The job's invariant.
    refine grindInv_of_agree h.inv hk fun r hr i hi ↦ keepJ _ ⟨r, ?_, ?_⟩
    · unfold grindJobRegions
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ hr)
      · exact List.mem_append_right _ hr
    · have hd := h.inv.2.2.2.2.2.2 r hr
      have hnw : NoWrap r.1 r.2 := hd.1 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      exact inRange_add' hi (by unfold NoWrap at hnw; omega)
  · -- The runtime's state.
    refine RtAt.of_same h.rtAt hk hs (fun q hq ↦ ?_) fun l hl i hi hq ↦ ?_
    · rcases preW_cases h hq with ⟨a, b⟩ | hP
      · exact (h.off q (.inl (hA q a (by omega)))).1.1
      · exact h.pool.own q hP
    · rcases preW_cases h hq with ⟨a, b⟩ | hP
      · exact (h.off _ (.inl (hA _ a (by omega)))).1.2.1 l hl i hi (by simp [InRange])
      · exact h.pool.got l hl i hi hP
  · -- The workers' scratches.
    rw [tlsScratch_rebase]
    intro i hi
    obtain ⟨hsa, hl, hd, ho⟩ := h.ready.2.2.2 i hi
    exact ⟨hsa.of_sameOutside hk hs fun j hj _ hw ↦ by
      rcases preW_cases h hw with ⟨a, b⟩ | hP
      · exact (h.off _ (.inl (hA _ a (by omega)))).1.2.2 i hi (.inl (inRange_add (by decide) hj))
      · exact (h.shared _ (.inl (.inl hP))).1 ⟨(scratchCell (sc.tbs i) sc.off, scratchCellBytes),
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩),
          inRange_add (n := scratchCellBytes) (by decide) hj⟩, hl, hd, ho⟩
  · -- The job's bytes and `drain`'s stack are off the runtime's state.
    rw [offRt_rebase]
    rcases hq with hJ | hS'
    · rcases jFrame h2 hJ with ⟨a, b⟩ | ht
      · exact (h.off q (.inl (hA q (by omega) b))).1
      · exact (h.off q (.inr ht)).1
    · have ⟨a, b⟩ := scr q hS'
      exact (h.off q (.inl (hA q a (by omega)))).1

end

end

#guard_axioms call_drain
#guard_axioms drain_pre

end ProverAsm.Transcript.X64Tier.Grind.DispCall
