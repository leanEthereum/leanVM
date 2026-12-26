module

public import ProverAsm.Commit.X64.Keep.Loop
import Elf.X64.Sym.Cfg.RtPost
public meta import ProverAsm.Commit.X64.Keep.Walks

/-!
# `commit_keeping` after its windows: `cT` to `cL`, `free`'s call or `memcpy`

From `cT` (`wT`): while windows are left, back to the loop's head `cL` (`PL` from `PT`). After the last window,
on `transform`'s defer flag (the byte at `520`) and the by-halves flag (the word at `80`, ghost 49): the panic at
7851 (a flag byte of `2`, which `ResultAt` rules out, but the panic is a stop either way); `free`'s call of the
window's buffer when the plan keeps nothing (by halves, `cFr` with `PFr`); or `memcpy` of the builder to `480`
when the codeword keeps the buffer (`cC` with `PC`: the whole domain's window, before its deep layers if the plan
defers them). The `memcpy` that keeps nothing of an empty window is dead: the window has words.

After the last window the plan `transform` returned is ghosts 52 to 56 (`PlanG`), the words the walk copies from
`480` into the codeword at `320`, and the codeword's rows are in the buffer (`RowsAt`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **The plan `transform` returned** for the last window of `2^b`, ghosts 52 to 56: `log_d` the codeword's log
`N`, `num_ntts` `row_words`, `start` `log_inv_rate`, `deep_start` `deep`, `max_g` `maxG`; with `ResultAt`'s facts on
the defer flag. -/
def PlanG (m0 : MachineData) (b : Nat) (g : Nat → BitVec 64) (deferred : Bool) (deep maxG : Nat) : Prop :=
  g 52 = BitVec.ofNat 64 (codeLogOf m0) ∧ g 53 = BitVec.ofNat 64 (rwOf m0) ∧
    g 54 = BitVec.ofNat 64 (proveCommitLoc.rate m0) ∧ g 55 = BitVec.ofNat 64 deep ∧ g 56 = BitVec.ofNat 64 maxG ∧
    proveCommitLoc.rate m0 ≤ deep ∧ deep ≤ codeLogOf m0 ∧ (deferred = true → 0 < deep ∧ deep < codeLogOf m0) ∧
    (2 ^ (codeLogOf m0 - b) < 2 ^ codeLogOf m0 → deferred = true)

/-- **The codeword's rows in the buffer at `buf`**, all `2^N` of them: before the layers from `deep` on when the plan
defers them, else the codeword (`ResultAt`'s rows of the one window of the whole domain). -/
def RowsAt (m0 : MachineData) (msg : List K) (buf : BitVec 64) (deferred : Bool) (deep : Nat) (d : DataMem) :
    Prop :=
  let a := keepArgs m0 msg 0 1 buf
  ∀ r < 2 ^ a.N, ∀ l < a.numNtts, BytesAt d (off buf (8 * (r * a.numNtts + l)))
    (if deferred = true then beforeDeepAt a.N a.start deep a.lane r l else codewordAt a.N a.start a.lane r l).toBytes

/-- **The builder's copy at `480`**: its 328 bytes are those at `1344`. -/
def CopyAt (m0 : MachineData) (d : DataMem) : Prop :=
  ∀ i < 328, d.get? (frameAt m0 480 + BitVec.ofNat 64 i) = d.get? (frameAt m0 1344 + BitVec.ofNat 64 i)

/-- **The facts after the windows**: `PL`'s ghosts up to the window's words, the plan (`PlanG`), and the runtime
from the start a call that dispatches, the table kept, `J` after all `2^b` windows; `X` what else holds for the
plan's defer flag and deep layers, at the runtime state `σ` with the scratches holding `lines`. -/
def PE (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (m0 : MachineData)
    (J : JRel)
    (X : Bool → Nat → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ GhostN m0 g ∧ FlagOk T m0 g ∧ g 43 = BitVec.ofNat 64 (winWords m0 (g 38).toNat) ∧
    ∃ deferred deep maxG, PlanG m0 (g 38).toNat g deferred deep maxG ∧
      ∃ σ lines ev tb, DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d ∧
        NttL σ0 m0 σ T lines (g 42, 8 * winWords m0 (g 38).toNat) ev tb d ∧
        J (otherBlocks m0 (g 42, 8 * winWords m0 (g 38).toNat) ev tb) (2 ^ (g 38).toNat) σ lines d ∧
        X deferred deep σ lines d

/-- **At `free`'s call** (`cFr`), the plan keeping nothing: `PE`, the window's buffer handed out along the
fragment and off the scratches' lines. -/
def PFr (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (m0 : MachineData)
    (J : JRel) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  PE rt σ0 T pool wp cell sc m0 J (fun _ _ σ lines d => FreshK σ0 σ m0 (g 42, 8 * winWords m0 (g 38).toNat) d ∧
    OffLines T lines (g 42, 8 * winWords m0 (g 38).toNat)) g d

/-- **After `memcpy`, the codeword keeping the buffer** (`cC`): `PE` with the one window of the whole domain
(`b = 0`), the codeword's tag (ghost 50) `1` when the plan defers its deep layers and `0` when not, its rows in the
buffer, the buffer handed out along the fragment and off the scratches' lines, and the builder's copy at `480`. -/
def PC (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (m0 : MachineData)
    (msg : List K) (J : JRel) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  PE rt σ0 T pool wp cell sc m0 J (fun deferred deep σ lines d => (g 38).toNat = 0 ∧
    g 50 = BitVec.ofNat 64 (if deferred = true then 1 else 0) ∧ RowsAt m0 msg (g 42) deferred deep d.dmem ∧
    FreshK σ0 σ m0 (g 42, 8 * winWords m0 (g 38).toNat) d ∧
    OffLines T lines (g 42, 8 * winWords m0 (g 38).toNat) ∧ ((g 42).toNat % 8 = 0 ∧ g 42 ≠ 0#64) ∧
    CopyAt m0 d.dmem) g d

/-- **After `free`** of the window's buffer (`cF`), the plan keeping nothing: `PE`. -/
def PF (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (m0 : MachineData)
    (J : JRel) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  PE rt σ0 T pool wp cell sc m0 J (fun _ _ _ _ _ => True) g d

/-- **After `memcpy`, the plan keeping nothing** (`cC2`): `PE` and the builder's copy at `480`. -/
def PC2 (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (m0 : MachineData)
    (J : JRel) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  PE rt σ0 T pool wp cell sc m0 J (fun _ _ _ _ d => CopyAt m0 d.dmem) g d

/-- **`J` across `free`** (`Sr` bytes of stack, all protected and none of the builder's) of one of the other blocks `bb ∈ os`, handed out
along the fragment: the runtime takes from `σ` to `σ'`, its gift `G` in `bb`, which `free` may unmap, every other live
block kept. -/
def JFree (rt : Runtime) (Sr : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (J : JRel) :
    Prop :=
  ∀ os i σ σ' lines (d d' : MachineData) (bb : BitVec 64 × Nat) (G : BitVec 64 → Prop), J os i σ lines d →
    bb ∈ os → FreshK σ0 σ m0 bb d → (∀ a, G a → InRange bb.1 bb.2 a) →
    (∀ p, scratch d Sr p → Prot σ0 T sc m0 p ∧ ¬ InRange (frameAt m0 1344) 328 p) → RtPostFree rt Sr σ σ' G d d' →
    (∀ c ∈ σ.live, c ≠ bb → c ∈ σ'.live) → J os i σ' lines d'

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- A byte of the start's stack or return address is protected. -/
theorem prot_ret (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {p : BitVec 64}
    (hsr : scratchRet m0 S p) : Prot σ0 T sc m0 p := by
  have hRt := h.2.2.2.1
  refine ⟨hRt.2.2.2.1 p hsr, ?_, h.2.2.1.stackScratch hsr⟩
  have := hRt.1.2.2 _ hsr
  rwa [eq_add_off] at this

omit [Kraken.Labels] in
/-- **A byte of the codeword's rows is the window's buffer's**: the word of row `r`, lane `l`, of the one window
of the whole domain. -/
theorem rows_inRange (buf : BitVec 64) {r l i : Nat}
    (hr : r < 2 ^ codeLogOf m0) (hl : l < rwOf m0) (hi : i < 8) :
    InRange buf (8 * winWords m0 0) (off buf (8 * (r * rwOf m0 + l)) + BitVec.ofNat 64 i) := by
  have hrl : r * rwOf m0 + l < 2 ^ codeLogOf m0 * rwOf m0 := by
    have := Nat.mul_le_mul_right (rwOf m0) (show r + 1 ≤ 2 ^ codeLogOf m0 from hr)
    rw [Nat.succ_mul] at this
    omega
  rw [show off buf (8 * (r * rwOf m0 + l)) + BitVec.ofNat 64 i =
    buf + BitVec.ofNat 64 (8 * (r * rwOf m0 + l) + i) from addr_add _ _ _]
  exact inRange_add _ (by unfold winWords; rw [Nat.sub_zero]; omega)

/-- **The codeword's rows** stay in memory that keeps the window's buffer. -/
theorem RowsAt.keep {buf : BitVec 64} {deferred : Bool} {deep : Nat} {d d' : DataMem}
    (h : RowsAt m0 msg buf deferred deep d)
    (hk : ∀ p, InRange buf (8 * winWords m0 0) p → d'.get? p = d.get? p) : RowsAt m0 msg buf deferred deep d' :=
  fun r hr l hl i hi => (hk _ (rows_inRange buf hr hl hi)).trans (h r hr l hl i hi)

/-- A byte of the stack below the frame is protected. -/
theorem prot_below (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {p : BitVec 64}
    (hp : InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) p) : Prot σ0 T sc m0 p :=
  prot_ret h (by unfold scratchRet InRange at *; omega)

omit [Kraken.Labels] in
/-- **The plan's words** at `480` (`ResultAt`'s) as the loads of region 0 (the frame from `fragBase`), and the
defer flag's byte at `520`. -/
theorem res_loads {env : Env} (h0 : env.regions[0]? = some (Fragment.fragBase m0, 2888 + 8))
    {N rw ρ deep maxG : Nat} {deferred : Bool} (u0 : UsizeAt env.mem0 (frameAt m0 480) N)
    (u8 : UsizeAt env.mem0 (off (frameAt m0 480) 8) rw) (u16 : UsizeAt env.mem0 (off (frameAt m0 480) 16) ρ)
    (u24 : UsizeAt env.mem0 (off (frameAt m0 480) 24) deep)
    (u32 : UsizeAt env.mem0 (off (frameAt m0 480) 32) maxG)
    (hby : BytesAt env.mem0 (off (frameAt m0 480) 40) [if deferred = true then 1 else 0]) :
    env.load 0 488 8 = BitVec.ofNat 64 N ∧ env.load 0 496 8 = BitVec.ofNat 64 rw ∧
      env.load 0 504 8 = BitVec.ofNat 64 ρ ∧ env.load 0 512 8 = BitVec.ofNat 64 deep ∧
      env.load 0 520 8 = BitVec.ofNat 64 maxG ∧
      env.load 0 528 1 = BitVec.ofNat 64 (if deferred = true then 1 else 0) := by
  have e : ∀ j o, j = 480 + o + 8 → Fragment.fragBase m0 + BitVec.ofNat 64 j = off (frameAt m0 480) o :=
    fun j o hj => by rw [fragBase_frame m0 (o := 480 + o) hj, off_frame]
  refine ⟨ProverAsm.Bus.X64.Coarsen.load_usize h0 (by rw [fragBase_frame m0 (o := 480) rfl]; exact u0),
    ProverAsm.Bus.X64.Coarsen.load_usize h0 (by rw [e 496 8 rfl]; exact u8),
    ProverAsm.Bus.X64.Coarsen.load_usize h0 (by rw [e 504 16 rfl]; exact u16),
    ProverAsm.Bus.X64.Coarsen.load_usize h0 (by rw [e 512 24 rfl]; exact u24),
    ProverAsm.Bus.X64.Coarsen.load_usize h0 (by rw [e 520 32 rfl]; exact u32), ?_⟩
  have := Env.load_of_bytesAt (env := env) (r := 0) (off := 528) (n := 1) rfl
    (by rw [Env.base_eq h0, e 528 40 rfl]; exact hby)
  rw [this]
  cases deferred <;> rfl

/-- A word's test against zero (`testq %r, %r`). -/
theorem ev_eq0 {env : Env} {j : Nat} :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = decide ((env.vars j).toNat = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.vars j) (env.vars j)) (BitVec.ofNat 64 0) = _
  rw [ProverAsm.Commit.X64.Absorb.and_self_apply, ProverAsm.Commit.X64.Absorb.eq_apply]
  rfl

/-- A word's test against zero, negated. -/
theorem ev_ne0 {env : Env} {j : Nat} :
    (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0))).eval env =
      !decide ((env.vars j).toNat = 0) := by
  show (!(SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env) = _
  rw [ev_eq0]

/-- The defer flag's byte (`movzbl 520(%rsp), %eax`) is not `2`, and not `0` exactly when the plan defers. -/
theorem flag_conds {env : Env} {x : Bool} (h : env.load 0 528 1 = BitVec.ofNat 64 (if x = true then 1 else 0)) :
    (SBool.cmp .eq .W32 (.un (.zext .W8) .W32 (.load 0 528 1)) (.lit 2)).eval env = false ∧
    (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.un (.zext .W8) .W32 (.load 0 528 1))
      (.un (.zext .W8) .W32 (.load 0 528 1))) (.lit 0))).eval env = x := by
  show CmpOp.apply .eq .W32 (UnOp.apply (.zext .W8) .W32 (env.load 0 528 1)) (BitVec.ofNat 64 2) = false ∧
    (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (UnOp.apply (.zext .W8) .W32 (env.load 0 528 1))
      (UnOp.apply (.zext .W8) .W32 (env.load 0 528 1))) (BitVec.ofNat 64 0)) = x
  rw [h]
  cases x <;> decide

/-- **Blocks a call that dispatches freed need not be named** when each was not live at its start or was one of
the scratches' lines then, and each byte of them was memory the runtime could change then (`RtMem`: its own, not
data memory, or a line's; the flags' block may be an old line handed out again). -/
theorem dispatchRt_drop {σ σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    {f : List (BitVec 64 × Nat)} (h : DispatchRt rt σ σ' pool wp cell T sc f lines' m m')
    (hf : ∀ c ∈ f, (c ∉ σ.live ∨ c ∈ sc.blocks T) ∧ ∀ p, InRange c.1 c.2 p → RtMem σ T sc.lines m.dmem p) :
    DispatchRt rt σ σ' pool wp cell T sc [] lines' m m' := by
  have hreg : ∀ p, InRegions f p → RtMem σ T sc.lines m.dmem p := fun p ⟨c, hc, hp⟩ => (hf c hc).2 p hp
  have hrt : ∀ p, RtMem σ T sc.lines m.dmem p ∨ InRegions f p → RtMem σ T sc.lines m.dmem p ∨ InRegions [] p :=
    fun p hp => .inl (hp.elim id (hreg p))
  refine ⟨h.1, fun b hb hn _ => h.2.1 b hb hn fun hbf => (hf b hbf).1.elim (· hb) hn, h.2.2.1, h.2.2.2.1,
    fun i hi p hp => hrt p (h.2.2.2.2.1 i hi p hp), fun b hb hn p hp => hrt p (h.2.2.2.2.2.1 b hb hn p hp),
    fun p ho => ?_, h.2.2.2.2.2.2.2⟩
  have rtm : RtMem σ T sc.lines m.dmem p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions ([] ++ sc.blocks T) p
    | .inl h1 => .inl h1
    | .inr (.inl h1) => .inr (.inl h1)
    | .inr (.inr ⟨i, hi, hp⟩) =>
      .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), hp⟩)
  rcases h.2.2.2.2.2.2.1 p ho with h1 | h1 | ⟨c, hc, hp⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · rcases List.mem_append.mp hc with hc | hc
    · exact rtm (hreg p ⟨c, hc, hp⟩)
    · exact .inr (.inr ⟨c, List.mem_append_right _ hc, hp⟩)

/-- **A byte of a worker's thread-local storage is none of what the runtime could change at the start**: not the
runtime's, data memory, and in no live block, so on no start line. -/
theorem tls_not_rtMem (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {i : Nat} (hi : i < T)
    {q : BitVec 64} (hq : TlsByte sc i q) : ¬ RtMem σ0 T sc.lines m0.dmem q := by
  have hR := h.2.2.2.2.1
  have ht := PoolReady.tlsByte hR hi hq
  rintro (ho | hu | ⟨j, hj, hl⟩)
  · exact ht.2 ho
  · exact not_none_of_some ht.1 hu
  · exact (hR.1.2.2.2.1 i hi).2.2.2.2.2.2 q hq _
      ((hR.1.2.2.2.1 j hj).2.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) (line_pos hl))) hl

/-- **A started or waiting worker's record is live since the start**: the dispatches keep the threads. -/
theorem thr_live0 (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d)
    {i : Nat} (h0 : 0 < i) (hi : i < T) : (σ.thr i, threadBytes) ∈ σ0.live := by
  rw [hrt.2.2.2.2.2.2.2.2]
  exact ((h.2.2.2.2.1.1.2.2.2.2.2.2.1 (by omega)).2.2.2 i h0 hi).1

/-- **The runtime after the dispatches since the start owns no byte the pool reads.** -/
theorem dispatch_not_own (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) {q : BitVec 64}
    (hq : PoolReads pool wp T cell sc.tbs sc.off d.dmem q) : ¬ σ.own q := fun ho => by
  rcases hq with hq | ⟨i, hi, hc⟩
  · rcases hrt.2.2.2.2.2.2.1 q ho with h1 | h1 | h1
    · exact not_poolReads_of (lines := lines) h hS hrt.2.2.2.1 (.inl (.inl h1)) (.inl hq)
    · exact not_poolReads_of (lines := lines) h hS hrt.2.2.2.1 (.inl (.inr h1)) (.inl hq)
    · have hq0 : DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q := by
        rcases hq with h2 | h2
        · exact (hrt.2.2.2.1 q h2).imp .inl fun hr => let ⟨hT, hl⟩ := lateMem_record hr; lateMem_worker hT hl
        · exact .inl (.inr h2)
      obtain ⟨r, hr, hin⟩ := blocks_regions h1
      exact (h.2.2.1.used hq0).2.2.2 ⟨r, List.mem_append_left _ hr, hin⟩
  · exact ((hrt.2.2.1.1.2.2.2.1 i hi).2.2.2.1 q hc).1 ho

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}
  {J : JRel}

/-- **The runtime, the table and `J` across a walk** from a cut whose region 0 is the frame, writing frame slots
`lim` apart from the table's and the builder's; the blocks handed out along the fragment keep their bytes. -/
theorem walkK (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hJF : JFrame σ0 T sc m0 J) {A : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) H A P g st (relK σ0 T sc m0)) (hrs : A.rs[0]? = some (17, 2888 + 8))
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {bb : BitVec 64 × Nat} {ev tb : BitVec 64}
    {os : List (BitVec 64 × Nat)} {i : Nat}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 st.data) (hnl : NttL σ0 m0 σ T lines bb ev tb st.data)
    (hJ : J os i σ lines st.data) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    {lim : List (Nat × Nat × Nat)} (hwr : writesWithin Sy lim = true) (hsl : InSlots lim = true)
    (hl1 : LimApart 1712 48 lim = true) (hl2 : LimApart 1344 328 lim = true) :
    Kept st.data.dmem st1.data.dmem ∧ DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 st1.data ∧
      NttL σ0 m0 σ T lines bb ev tb st1.data ∧ J os i σ lines st1.data ∧
      ∀ r, FreshK σ0 σ m0 r st.data → ∀ p, InRange r.1 r.2 p → st1.data.dmem.get? p = st.data.dmem.get? p := by
  obtain ⟨hN0, hft⟩ := hnl
  have hF := h.2.2.1
  have h0 := Fragment.region0 hA hrs st.data
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf hwr
  have hWL : ∀ a, InLim (A.envAt k g st.data) lim a → SlotW m0 a := fun a ha =>
    slotW_of_inLim hF.1 hF.2.1 h0 hsl ha
  refine ⟨hk, dispatchRt_walk h hS hrt hk hs1 hWL, ⟨?_, fun r hr hn =>
    ⟨(hft r hr hn).1.keep (hft r hr hn).1.1 hk, (hft r hr hn).2⟩⟩,
    hJF _ _ _ _ _ _ hJ hk (hs1.mono fun a ha => ⟨prot_frame h hS (slotW_frag h (hWL a ha)),
      (lim_frame h h0 (o := 1344) (n := 328) (by decide) hl2 ha).2⟩),
    fun r hf p hp => hs1 p fun hw => (prot_frame h hS (slotW_frag h (hWL p hw))).not_fresh hf hp⟩
  exact nttAt_agree hN0 (noWrap_slot h (by decide) (by decide)) fun a ⟨r, hr, ha⟩ => hs1 a fun hw => by
    obtain ⟨hfr, hn⟩ := lim_frame h h0 (o := 1712) (n := 48) (by decide) hl1 hw
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hn ha
    · exact (prot_frame h hS hfr).not_fresh (hft r hr (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)).1 ha

/-- **`PT`'s runtime, table, buffer and `J` across a walk from `cT`** that writes frame slots `lim` apart from the
table's and the builder's; the buffer keeps its bytes. -/
theorem walkT (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hJF : JFrame σ0 T sc m0 J) {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cT (PT rt σ0 T pool wp cell sc m0 msg J) g st
      (relK σ0 T sc m0))
    {Sy : SState} (hm : Match (cT.envAt k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)}
    (hwr : writesWithin Sy lim = true) (hsl : InSlots lim = true) (hl1 : LimApart 1712 48 lim = true)
    (hl2 : LimApart 1344 328 lim = true) :
    ∃ σ lines ev tb, DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 st1.data ∧
      NttL σ0 m0 σ T lines (g 42, 8 * winWords m0 (g 38).toNat) ev tb st1.data ∧
      FreshK σ0 σ m0 (g 42, 8 * winWords m0 (g 38).toNat) st1.data ∧
      OffLines T lines (g 42, 8 * winWords m0 (g 38).toNat) ∧
      J (otherBlocks m0 (g 42, 8 * winWords m0 (g 38).toNat) ev tb) (2 ^ (g 38).toNat - (g 48).toNat) σ lines
        st1.data ∧
      ∀ p, InRange (g 42) (8 * winWords m0 (g 38).toNat) p → st1.data.dmem.get? p = st.data.dmem.get? p := by
  obtain ⟨-, -, -, -, -, -, -, -, -, σ, lines, ev, tb, hrt, hnl, hfb, hlb, -, hJ, -⟩ := hA.p
  obtain ⟨hk, hrt1, hnl1, hJ1, hkeep⟩ := walkK h hS hJF hA rfl hrt hnl hJ hm hwr hsl hl1 hl2
  exact ⟨σ, lines, ev, tb, hrt1, hnl1, hfb.keep hfb.1 hk, hlb, hJ1, hkeep _ hfb⟩

/-- **`memcpy` of the builder to `480`** from a cut whose regions are `rsL` to `B`, after the dispatches since the
start: `memcpy` writes the copy and its own stack, both protected, so the runtime, the table, the blocks handed out
along the fragment and `J` keep, and the 328 bytes at `480` are the builder's (`CopyAt`). -/
theorem memcpy_call (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {Sm : Nat}
    (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec Sm) (hJF : JFrame σ0 T sc m0 J) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s1 : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) A P g st (relK σ0 T sc m0)) (hrs : A.rs = rsL)
    (hl : A.labels = labsL) (hBr : B.rs.length ≤ 4) (hBa : B.aliases = []) (hBb : B.bounds = [])
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy s1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k s1 (.call "memcpy" i)) (hi : B.i = i)
    (rdi : Sy.reg .rdi = some (.ptr 0 488)) (rsi : Sy.reg .rsi = some (.ptr 0 1352))
    (rdx : Sy.reg .rdx = some (.lit 328)) (rsp : Sy.reg .rsp = some (.ptr 0 0)) {σv : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : callOk2 σv [] [] A B 4 Sy lim climC [] = true)
    (hcov : (A.dirty ++ lim ++ climC).all (covered σv [] A B) = true) (hdf : s1.data.df = false)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {bb : BitVec 64 × Nat} {ev tb : BitVec 64}
    {os : List (BitVec 64 × Nat)} {j : Nat}
    (hrt1 : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 s1.data) (hnl : NttL σ0 m0 σ T lines bb ev tb s1.data)
    (hJ1 : J os j σ lines s1.data)
    (hP' : ∀ st2 : MachineState, st2.data.df = false → Kept s1.data.dmem st2.data.dmem →
      DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 st2.data → NttL σ0 m0 σ T lines bb ev tb st2.data →
      J os j σ lines st2.data → CopyAt m0 st2.data.dmem →
      (∀ r a, FreshK σ0 σ m0 r s1.data → InRange r.1 r.2 a → st2.data.dmem.get? a = s1.data.dmem.get? a) →
      P' (gC σv [] [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun s => ∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) B P' g' s
      (relK σ0 T sc m0))
      s1 := by
  have hS8 : 8 ≤ S := by omega
  have hF := h.2.2.1
  have hRt := h.2.2.2.1
  have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have h8 : 8 ≤ (rspOf m0).toNat := hF.1
  have hrs0 : A.rs[0]? = some (17, 2888 + 8) := by rw [hrs]; rfl
  have h0 := Fragment.region0 hA hrs0 st.data
  have hrsp := rsp_frag hA hrs0 hm rsp
  have hrdi : reg s1.data .rdi = frameAt m0 480 := reg_frame hA hrs0 hm rdi rfl
  have hrsi : reg s1.data .rsi = frameAt m0 1344 := reg_frame hA hrs0 hm rsi rfl
  have hrdx : reg s1.data .rdx = BitVec.ofNat 64 328 := hm.regs .rdx _ rdx
  have hk1 : KeptOff (RtMem σ0 T sc.lines m0.dmem) m0.dmem s1.data.dmem :=
    hA.kept.off.trans_kept (hm.kept_ro hA.wf)
  have hpreC : RtPre rt Sm σ s1.data := rtPre_dispatch h hSm hrt1 hk1 hrsp
  have hframe : ∀ {o n : Nat}, o + n ≤ 2888 → Mapped s1.data.dmem (frameAt m0 o) n :=
    frame_mapped h hS8 hk1
  have hfa : ∀ o, o < 2888 → (frameAt m0 o).toNat = (rspOf m0).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega)
  have hPc : MemcpyPre s1.data ∧ StackOk s1.data Sm ∧ s1.data.df = false := by
    refine ⟨?_, hpreC.1, hdf⟩
    simp only [MemcpyPre, hrdi, hrsi, hrdx, show (BitVec.ofNat 64 328).toNat = 328 from rfl]
    refine ⟨LibcWitness.stackOk_zero hpreC.1, hframe (by decide), hframe (by decide),
      noWrap_slot h (by decide) (by decide), noWrap_slot h (by decide) (by decide), ?_, ?_⟩
    · unfold Apart
      rw [hfa 480 (by decide), hfa 1344 (by decide)]
      omega
    · unfold Apart
      rw [hfa 480 (by decide), hrsp, Fragment.fragBase_toNat h8]
      omega
  refine (At2.call (Rc := scratch s1.data Sm) hA hm hpc hmc hPc hi hok fun st2 hq => ?_).mono fun _ h => ⟨_, h⟩
  obtain ⟨⟨⟨dm, hpost, hsc⟩, hk12⟩, hdf2⟩ := hq
  simp only [MemcpyPost, hrdi, hrsi, hrdx, show (BitVec.ofNat 64 328).toNat = 328 from rfl] at hpost
  obtain ⟨-, hbytes, hsame, hsaved⟩ := hpost
  -- what `memcpy` writes: the copy and its own stack, both protected
  have h12 : SameOutside s1.data.dmem st2.data.dmem
      (fun q => InRange (frameAt m0 480) 328 q ∨ scratch s1.data Sm q) :=
    fun q hq => (hsc q fun h => hq (.inr h)).trans (hsame q fun h => hq (.inl h))
  have hbel : ∀ q, scratch s1.data Sm q → InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) q := fun q hq =>
    (Fragment.callee_scratch hRt.1 hSm hrsp hq).1
  have hprot : ∀ q, (InRange (frameAt m0 480) 328 q ∨ scratch s1.data Sm q) → Prot σ0 T sc m0 q := fun q hq =>
    hq.elim (fun h1 => prot_frame h hS8 (hF.inFrag_slot (show 480 + 328 ≤ 2888 by decide) h1))
      fun h1 => prot_below h (hbel q h1)
  have keep2 : ∀ q, (Fragment.InFrag m0 2888 q ∧ ¬ InRange (frameAt m0 480) 328 q) →
      st2.data.dmem.get? q = s1.data.dmem.get? q :=
    fun q ⟨hq1, hq2⟩ => h12 q fun hw => hw.elim hq2 fun hs => hF.not_below hRt.1 hq1 (hbel q hs)
  have keepF : ∀ r q, FreshK σ0 σ m0 r s1.data → InRange r.1 r.2 q → st2.data.dmem.get? q = s1.data.dmem.get? q :=
    fun r q hf hq => h12 q fun hw => (hprot q hw).not_fresh hf hq
  have hrt2 : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 st2.data := DispatchRt.keep hrt1 hk12 h12
    (fun q hw => ⟨Prot.not_own hrt1 (hprot q hw), not_poolReads_of h hS8 hrt1.2.2.2.1
      (hw.elim (fun h1 => .inr (.inr (slotW_frame (o := 480) (n := 328) (by decide) h1)))
        fun h1 => .inr (.inl (hbel q h1)))⟩)
    fun l hl i hi hw => hw.elim
      (fun h1 => hF.gotApart l hl i hi (hF.inFrag_slot (show 480 + 328 ≤ 2888 by decide) h1))
      fun h1 => (got_off h hl (inRange_add _ hi)).2.2 (hbel _ h1)
  have hcopy : CopyAt m0 st2.data.dmem := fun i hi => by
    have hd : InRange (frameAt m0 480) 328 (frameAt m0 480 + BitVec.ofNat 64 i) := inRange_add _ hi
    have hs : InRange (frameAt m0 1344) 328 (frameAt m0 1344 + BitVec.ofNat 64 i) := inRange_add _ hi
    rw [hsc _ (fun h1 => hF.not_below hRt.1 (hF.inFrag_slot (show 480 + 328 ≤ 2888 by decide) hd) (hbel _ h1)),
      keep2 _ (slot_off h (o := 480) (n := 328) (by decide) (by decide) (by decide) hs),
      hbytes i (by simp [NativeRustcX64.bytesOf]; omega)]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hframe (o := 1344) (n := 328) (by decide) i hi)
    rw [hx]
    rfl
  obtain ⟨hN1, hft⟩ := hnl
  refine ⟨⟨fun a ha => h12 a fun hw => hw.elim (fun h1 => ha (.inl (inLim_slot h h0 (o := 480) (n := 328)
        (by decide) (show (0, 488, 816) ∈ climC by decide) (by decide) (by decide) h1))) fun h1 => ha (.inr (.inl h1)),
      fun a ha => .inl (outK_below h hS8 (hbel a ha)),
      fun r b n hr i hi hs => (regionL hA hrs hl hr hi).elim (fun hf => hF.not_below hRt.1 hf (hbel _ hs))
        fun ⟨l, hl, hin⟩ => (got_off h hl hin).2.2 (hbel _ hs),
      Kept.toRel hk12, hsaved.1⟩, fun c hc => absurd hc List.not_mem_nil, fresh2_none hBr,
    fun q hq => by rw [hBa] at hq; exact absurd hq List.not_mem_nil,
    fun q hq => by rw [hBb] at hq; exact absurd hq List.not_mem_nil,
    fun a ha => .inl (covered_all (gC_gok _ _ _ _ st2.data) hcov (ha.resolve_right fun h => h)),
    hP' st2 hdf2 hk12 hrt2 ⟨nttAt_agree hN1 (noWrap_slot h (by decide) (by decide)) fun a ⟨r, hr, ha⟩ => by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact keep2 a (slot_off h (o := 480) (n := 328) (o' := 1712) (n' := 48) (by decide) (by decide)
            (by decide) ha)
        · exact keepF r a (hft r hr (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)).1 ha,
      fun r hr hn => ⟨(hft r hr hn).1.keep (hft r hr hn).1.1 hk12, (hft r hr hn).2⟩⟩
      (hJF _ _ _ _ _ _ hJ1 hk12 (h12.mono fun a ha => ⟨hprot a ha, fun hb => ha.elim
        (fun h1 => (slot_off h (o := 1344) (n := 328) (by decide) (by decide) (by decide) h1).2 hb)
        fun h1 => hF.not_below hRt.1 (hF.inFrag_slot (show 1344 + 328 ≤ 2888 by decide) hb) (hbel a h1)⟩))
      hcopy keepF⟩

/-- **`memcpy` of the builder to `480`** after the last window, the codeword keeping the buffer (the one window of
the whole domain, its tag `t` the defer flag's byte): `cC` with `PC` (`memcpy_call`). -/
theorem memcpy_leaf (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {Sm : Nat}
    (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec Sm) (hJF : JFrame σ0 T sc m0 J) {g : Nat → BitVec 64}
    {st s1 : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cT (PT rt σ0 T pool wp cell sc m0 msg J) g st
      (relK σ0 T sc m0))
    {Sy : SState} (hm : Match (cT.envAt k g st.data) Sy s1.data)
    (hpc : Stop.Ok (cT.envAt k g st.data) k s1 (.call "memcpy" 3631))
    (rdi : Sy.reg .rdi = some (.ptr 0 488)) (rsi : Sy.reg .rsi = some (.ptr 0 1352))
    (rdx : Sy.reg .rdx = some (.lit 328)) (rsp : Sy.reg .rsp = some (.ptr 0 0)) {t : Nat}
    (hok : callOk2 (σC t) [] [] cT cC 4 Sy limT climC [] = true) (hwr : writesWithin Sy limT = true)
    (hcov : (cT.dirty ++ limT ++ climC).all (covered (σC t) [] cT cC) = true)
    (h48 : (g 48).toNat = 0) (h38 : (g 38).toNat = 0)
    (ht : ∀ x : Bool, (cT.envAt k g st.data).load 0 528 1 = BitVec.ofNat 64 (if x = true then 1 else 0) →
      t = if x = true then 1 else 0) :
    Eventually (step1 Host.exe) (fun s => ∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cC
      (PC rt σ0 T pool wp cell sc m0 msg J) g' s (relK σ0 T sc m0)) s1 := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨hdf, hG, -, hfl, v43, -, -, -, -, -, -, -, -, -, -, -, -, hal, -, hres⟩ := hA.p
  rw [h48, h38] at hres
  obtain ⟨deferred, deep, maxG, u0, u8, u16, u24, u32, hsd, hdN, hby, hdef1, hdef2, hrows⟩ := hres
  have h0 := Fragment.region0 hA (show cT.rs[0]? = some (17, 2888 + 8) from rfl) st.data
  obtain ⟨L52, L53, L54, L55, L56, L528⟩ := res_loads h0 u0 u8 u16 u24 u32 hby
  have htd := ht deferred L528
  obtain ⟨σ, lines, ev, tb, hrt1, hnl1, hfb1, hlb, hJ1, hbuf⟩ :=
    walkT h hS8 hJF hA hm hwr (by decide) (by decide) (by decide)
  rw [h48, h38] at hJ1
  rw [h38] at hfb1 hlb hbuf hnl1
  refine memcpy_call h hSm hmc hJF hA rfl rfl (by decide) rfl rfl hm hpc rfl rdi rsi rdx rsp hok hcov
    (hm.df.trans hdf) hrt1 hnl1 hJ1 fun st2 hdf2 hk12 hrt2 hnl2 hJ2 hcopy keepF => ?_
  have hrow2 : RowsAt m0 msg (g 42) deferred deep st2.data.dmem := fun r hr l hl i hi => by
    have hb := hrows r (show r < 2 ^ (codeLogOf m0 - 0) by rw [Nat.sub_zero]; exact hr) l hl
    rw [show (keepArgs m0 msg 0 (0 + 1) (g 42)).firstRow + r = r by simp [keepArgs]] at hb
    have hin := rows_inRange (g 42) hr hl hi
    exact (keepF _ _ hfb1 hin).trans ((hbuf _ hin).trans (hb i hi))
  have look : ∀ j, j < 50 → gC (σC t) [] [] (cT.envAt k g st.data) st2.data j = g j := fun j hj => by
    rw [gC_gok (σC t) [] [] _ st2.data j (by simp [exOf])]
    exact gOf_lt fun q hq => by
      simp only [σC, σFr, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  have eσ : ∀ j, gC (σC t) [] [] (cT.envAt k g st.data) st2.data j = gOf (σC t) (cT.envAt k g st.data) j :=
    fun j => gC_gok (σC t) [] [] _ st2.data j (by simp [exOf])
  unfold PC PE
  rw [look 38 (by omega), look 42 (by omega), look 43 (by omega), h38]
  rw [h38] at v43
  exact ⟨hdf2, hG.of_low fun j hj => look j (by omega), by show _ ∨ _; rw [look 38 (by omega)]; exact hfl, v43,
    deferred, deep, maxG, ⟨(eσ 52).trans L52, (eσ 53).trans L53, (eσ 54).trans L54, (eσ 55).trans L55,
      (eσ 56).trans L56, hsd, hdN, hdef1, hdef2⟩, σ, lines, ev, tb, hrt2, hnl2, hJ2,
    rfl, (eσ 50).trans (by rw [htd]; rfl), hrow2, hfb1.keep hfb1.1 hk12, hlb, hal, hcopy⟩

/-- **From `cT`**: back to the windows' loop while windows are left (`cL`, `PL`); after the last, the panic at
7851, `free`'s call when the plan keeps nothing (`cFr`, `PFr`), or `memcpy` of the builder when the codeword keeps
the buffer (`cC`, `PC`, `memcpy_leaf`). The `memcpy` that keeps nothing of an empty window is dead. -/
theorem cT_step (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {Sm : Nat}
    (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec Sm) (hJF : JFrame σ0 T sc m0 J) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cT (PT rt σ0 T pool wp cell sc m0 msg J) g st
      (relK σ0 T sc m0)) :
    Eventually (step1 Host.exe) (fun s =>
      (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL rt σ0 T pool wp cell sc m0 J) g' s
        (relK σ0 T sc m0) ∧
        g' 48 = g 48) ∨
      (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cFr (PFr rt σ0 T pool wp cell sc m0 J) g' s
        (relK σ0 T sc m0)) ∨
      (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cC
        (PC rt σ0 T pool wp cell sc m0 msg J) g' s (relK σ0 T sc m0)) ∨ AtStop s) st := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨-, h57, hρ1, hrw8, hrw64, -, -⟩ := plan_vals h
  obtain ⟨hdf, hG, v34, hfl, v43, v47, v49, v46, hw48, -, -, -, -, -, -, -, -, -, -, hres⟩ := hA.p
  obtain ⟨b, hb1, v38⟩ : ∃ b, b ≤ 1 ∧ g 38 = BitVec.ofNat 64 b :=
    hfl.elim (fun e => ⟨0, by omega, e⟩) fun e => ⟨1, Nat.le_refl _, e.1⟩
  have hb38 : (g 38).toNat = b := by rw [v38, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨deferred, deep, maxG, u0, u8, u16, u24, u32, hsd, hdN, hby, hdef1, hdef2, -⟩ := hres
  have hrs : cT.rs[0]? = some (17, 2888 + 8) := rfl
  have h0 := Fragment.region0 hA hrs st.data
  obtain ⟨L52, L53, L54, L55, L56, L528⟩ := res_loads h0 u0 u8 u16 u24 u32 hby
  obtain ⟨fl2, fl0⟩ := flag_conds L528
  have hval : ∀ x : Bool, (cT.envAt k g st.data).load 0 528 1 = BitVec.ofNat 64 (if x = true then 1 else 0) →
      x = deferred := fun x hx => by
    rw [L528] at hx
    cases x <;> cases deferred <;> first | rfl | exact absurd hx (by decide)
  obtain ⟨r1, rdi2, rsi2, rdx2, rsp2, rdi5, rsi5, rdx5, rsp5⟩ := wT_regs
  obtain ⟨⟨ok0, wr0, cov0⟩, ⟨ok4, wr4, cov4⟩, ⟨ok2, wr2, cov2⟩, ⟨ok5, wr5, cov5⟩⟩ := wT_ok
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wT ⟨trivial, trivial, rfl, rfl, trivial, rfl, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_,
      fun s hs => (stop_leaf hp hA rfl hs.1 r1 (by decide) hs.2.2).mono fun _ h => .inr (.inr (.inr h)),
      fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_,
      fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- back to the loop's head: windows are left
    replace hm : Match (cT.envAt k g st.data) wT.S0 s.data := hm
    replace hpc : s.pc = Host.addrOf (k + cL.i) := hpc
    have h48 : (g 48).toNat ≠ 0 := by
      have c : (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.var 48) (.var 48)) (.lit 0))).eval
          (cT.envAt k g st.data) = true := hc.1
      rw [ev_ne0, Bool.not_eq_true', decide_eq_false_iff_not] at c
      exact c
    obtain ⟨σ, lines, ev, tb, hrt1, hnl1, hfb1, hlb1, hJ1, -⟩ :=
      walkT h hS8 hJF hA hm wr0 (by decide) (by decide) (by decide)
    refine .done _ (.inl ⟨_, At2.next hA hm hpc ok0 (fresh2_none (by decide)) (fun q hq => by simp [cL] at hq)
      (fun q hq => by simp [cL] at hq)
      (fun a ha => ha.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) cov0 h)) fun h => h.elim) ?_, rfl⟩)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hal, -, -⟩ := hA.p
    have e : gOf [] (cT.envAt k g st.data) = g := funext fun _ => rfl
    rw [e]
    exact ⟨hm.df.trans hdf, hG, v34, hfl, v43, v47, v49, v46, Nat.pos_of_ne_zero h48, Nat.le_of_lt hw48,
      σ, lines, ev, tb, hrt1, hnl1, hfb1, hlb1, hal, hJ1⟩
  · -- `memcpy`, the plan before its deep layers kept (the one window of the whole domain)
    replace hm : Match (cT.envAt k g st.data) wT.S2 s.data := hm
    replace hpc : Stop.Ok (cT.envAt k g st.data) k s (.call "memcpy" 3631) := hpc
    have c1 : decide (((cT.envAt k g st.data).vars 49).toNat = 0) = true := by rw [← ev_eq0]; exact hc.1
    have c4 : (!decide (((cT.envAt k g st.data).vars 48).toNat = 0)) = false := by
      rw [← ev_eq0]; exact hc.2.2.2.1
    rw [Bool.not_eq_false'] at c4
    have h49 : (g 49).toNat = 0 := of_decide_eq_true c1
    have hd : deferred = true := fl0.symm.trans hc.2.2.1
    exact (memcpy_leaf h hSm hmc hJF hA hm hpc rdi2 rsi2 rdx2 rsp2 ok2 wr2 cov2 (of_decide_eq_true c4)
      (by rw [← v49]; exact h49)
      (fun x hx => by rw [hval x hx, hd]; rfl)).mono fun _ h => .inr (.inr (.inl h))
  · -- `memcpy` of nothing kept from an empty window: dead, the window has words
    exfalso
    have c0' : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 43) (.var 43)) (.lit 0)).eval (cT.envAt k g st.data) =
        true := hc.1
    rw [ev_eq0] at c0'
    have c0 : (g 43).toNat = 0 := of_decide_eq_true c0'
    have hW0 : 0 < winWords m0 (g 38).toNat := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have hW63 : winWords m0 (g 38).toNat ≤ 2 ^ 63 :=
      Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
        (show codeLogOf m0 - (g 38).toNat ≤ 57 by omega)) hrw64) (by decide)
    rw [v43, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at c0
    omega
  · -- `free`'s call, the plan keeping nothing (by halves)
    replace hm : Match (cT.envAt k g st.data) wT.S4 s.data := hm
    replace hpc : s.pc = Host.addrOf (k + cFr.i) := hpc
    have c4 : (!decide (((cT.envAt k g st.data).vars 48).toNat = 0)) = false := by
      rw [← ev_eq0]; exact hc.2.2.2.2.1
    rw [Bool.not_eq_false'] at c4
    have h48 : (g 48).toNat = 0 := of_decide_eq_true c4
    obtain ⟨σ, lines, ev, tb, hrt1, hnl1, hfb1, hlb1, hJ1, -⟩ :=
      walkT h hS8 hJF hA hm wr4 (by decide) (by decide) (by decide)
    rw [h48] at hJ1
    refine .done _ (.inr (.inl ⟨_, At2.next hA hm hpc ok4 (fresh2_none (by decide)) (fun q hq => by simp [cFr] at hq)
      (fun q hq => by simp [cFr] at hq)
      (fun a ha => ha.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) cov4 h)) fun h => h.elim) ?_⟩))
    have look : ∀ j, j < 52 → gOf σFr (cT.envAt k g st.data) j = g j := fun j hj => gOf_lt fun q hq => by
      simp only [σFr, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    unfold PFr PE
    rw [look 38 (by omega), look 42 (by omega), look 43 (by omega)]
    exact ⟨hm.df.trans hdf, hG.of_low fun j hj => look j (by omega),
      by show _ ∨ _; rw [look 38 (by omega)]; exact hfl, v43, deferred, deep, maxG,
      ⟨L52, L53, L54, L55, L56, hsd, hdN, hdef1, hdef2⟩, σ, lines, ev, tb, hrt1, hnl1, hJ1, hfb1, hlb1⟩
  · -- `memcpy`, the whole codeword kept: the plan does not defer, so the window is the whole domain
    replace hm : Match (cT.envAt k g st.data) wT.S5 s.data := hm
    replace hpc : Stop.Ok (cT.envAt k g st.data) k s (.call "memcpy" 3631) := hpc
    have c4 : (!decide (((cT.envAt k g st.data).vars 48).toNat = 0)) = false := by
      rw [← ev_eq0]; exact hc.2.1
    have hnd : deferred = false := fl0.symm.trans hc.1
    have hb0 : (g 38).toNat = 0 := by
      rw [hb38]
      by_contra hb
      have hlt : 2 ^ (codeLogOf m0 - b) < 2 ^ codeLogOf m0 :=
        Nat.pow_lt_pow_right (by decide) (by unfold codeLogOf; omega)
      rw [← hb38] at hlt
      exact absurd (hdef2 hlt) (by rw [hnd]; decide)
    rw [Bool.not_eq_false'] at c4
    exact (memcpy_leaf h hSm hmc hJF hA hm hpc rdi5 rsi5 rdx5 rsp5 ok5 wr5 cov5 (of_decide_eq_true c4) hb0
      (fun x hx => by rw [hval x hx, hnd]; rfl)).mono fun _ h => .inr (.inr (.inl h))

/-- **From `cFr`: `free` of the window's buffer** (`Sr + 8 ≤ S` bytes of stack for it), the plan keeping nothing,
to `cF` with `PF`. The buffer was handed out along the fragment (`FreshK`), so the runtime after `free` is still one
call that dispatches from the start with no block freed (`dispatchRt_drop`); `J` follows the runtime (`JFree`). -/
theorem cFr_step (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {Sr : Nat}
    (hSr : Sr + 8 ≤ S) (hfree : FreeSpec rt Sr) (hJF : JFrame σ0 T sc m0 J) (hJE : JFree rt Sr σ0 T sc m0 J)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cFr (PFr rt σ0 T pool wp cell sc m0 J) g st
      (relK σ0 T sc m0)) :
    Eventually (step1 Host.exe) (fun s => ∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cF
      (PF rt σ0 T pool wp cell sc m0 J) g' s (relK σ0 T sc m0)) st := by
  have hS8 : 8 ≤ S := by omega
  have hF := h.2.2.1
  obtain ⟨hdf, hG, hfl, v43, deferred, deep, maxG, hpl, σ, lines, ev, tb, hrt, hnl, hJ, hfb, hlb⟩ := hA.p
  have hpos8 : 0 < 8 * winWords m0 (g 38).toNat :=
    Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos _) (by have := (plan_vals h).2.2.2.1; omega))
  have hrs : cFr.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨rdi, rsp⟩ := wFr_regs
  obtain ⟨hok, hwr, hcov⟩ := wFr_ok
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wFr ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  replace hm : Match (cFr.envAt k g st.data) wFr.S0 s1.data := hm
  replace hpc : Stop.Ok (cFr.envAt k g st.data) k s1 (.call "free" 3615) := hpc
  obtain ⟨hk, hrt1, hnl1, hJ1, -⟩ := walkK h hS8 hJF hA hrs hrt hnl hJ hm hwr (by decide) (by decide) (by decide)
  have hfb1 := hfb.keep hfb.1 hk
  have hrsp := rsp_frag hA hrs hm rsp
  have hrdi : reg s1.data .rdi = g 42 := hm.regs .rdi _ rdi
  have hk1 : KeptOff (RtMem σ0 T sc.lines m0.dmem) m0.dmem s1.data.dmem :=
    hA.kept.off.trans_kept hk
  have hPc : FreePre rt Sr σ (8 * winWords m0 (g 38).toNat) s1.data ∧ s1.data.df = false := by
    refine ⟨freePre_live (rtPre_dispatch h hSr hrt1 hk1 hrsp) (by
      show (reg s1.data .rdi, _) ∈ _; rw [hrdi]; exact hfb1.1) fun i hi hs => ?_,
      hm.df.trans hdf⟩
    replace hs : scratchRet s1.data Sr (reg s1.data .rdi + BitVec.ofNat 64 i) := hs
    rw [hrdi] at hs
    have ho := callee_old h hSr hrsp hs
    exact not_new_of ho.1 ho.2 (hfb1.byte (ProverAsm.Runtime.inRange_add hi))
  refine (At2.call (Rc := TrW Sr σ0 σ T pool wp sc lines m0 (g 42, 8 * winWords m0 (g 38).toNat)
      (otherBlocks m0 (g 42, 8 * winWords m0 (g 38).toNat) ev tb) s1.data)
    hA hm hpc (hfree σ (8 * winWords m0 (g 38).toNat)) hPc rfl hok fun st2 hq => ?_).mono fun _ h => ⟨_, h⟩
  obtain ⟨⟨σ', hcase⟩, hdf2⟩ := hq
  -- either branch: a return with a gift in the buffer, the other live blocks kept, none new
  obtain ⟨G, hG1, hpost, hl1, hl2⟩ : ∃ G : BitVec 64 → Prop,
      (∀ a, G a → InRange (g 42) (8 * winWords m0 (g 38).toNat) a) ∧
      RtPostFree rt Sr σ σ' G s1.data st2.data ∧
      (∀ c ∈ σ.live, c ≠ (g 42, 8 * winWords m0 (g 38).toNat) → c ∈ σ'.live) ∧ ∀ c ∈ σ'.live, c ∈ σ.live := by
    rcases hcase with ⟨-, hp1, hl⟩ | ⟨-, hp1, hl⟩
    · exact ⟨_, fun _ h => h.elim, hp1.toFree, fun c hc _ => by rw [hl]; exact hc, fun c hc => by rw [← hl]; exact hc⟩
    · rw [hrdi] at hp1 hl
      exact ⟨_, fun _ h => h, hp1, fun c hc hne => by rw [hl]; exact (List.mem_erase_of_ne hne).mpr hc,
        fun c hc => by rw [hl] at hc; exact List.mem_of_mem_erase hc⟩
  have hD2 : DispatchRt rt σ σ' pool wp cell T { sc with lines := lines } [(g 42, 8 * winWords m0 (g 38).toNat)]
      lines s1.data st2.data :=
    DispatchRt.of_rtPostRel hpost (fun q hq => ⟨_, List.mem_singleton_self _, hG1 q hq⟩) hrt1.2.2.1
      (fun q hq _ hx => by
        rcases hx with ho | hs | hg
        · exact dispatch_not_own h hS8 hrt1 hq ho
        · exact not_poolReads_of h hS8 hrt1.2.2.2.1
            (.inr (.inl (Fragment.callee_scratch h.2.2.2.1.1 hSr hrsp hs).1)) hq
        · exact not_poolReads_of h hS8 hrt1.2.2.2.1 (.inl (hfb1.byte (hG1 q hg))) hq)
      (fun b hb hbl => by
        rw [List.mem_singleton] at hb
        subst hb
        obtain ⟨i, hi, e⟩ := List.mem_map.mp hbl
        have hself : InRange (g 42) (8 * winWords m0 (g 38).toNat) (g 42) := by
          unfold InRange
          rw [BitVec.sub_self]
          exact hpos8
        exact hlb i (List.mem_range.mp hi) _ (e ▸ hself) hself)
      (fun q hq ⟨r, hr, hin⟩ => by
        rw [List.mem_singleton] at hr
        subst hr
        have hr0 : RtMem σ0 T sc.lines m0.dmem q := (hfb1.byte hin).elim .inl fun hu => .inr (.inl hu)
        rcases hq with hp | ⟨i, hi, ht⟩
        · exact not_poolReads_of (lines := lines) h hS8 hrt1.2.2.2.1 (.inl (hfb1.byte hin)) (.inl (.inl hp))
        · have ht : TlsByte sc i q := ht
          exact tls_not_rtMem h hi ht hr0)
      (fun i h0 hi hf => hfb.2.1 (List.mem_singleton.mp hf ▸ thr_live0 h hrt1 h0 hi))
      (fun b hb hn => hl1 b hb fun e => hn (by rw [e]; exact List.mem_singleton_self _))
      (fun b hb hn => absurd (hl2 b hb) hn)
      fun q ho => (hpost.2.2.2.2.1 q ho).imp id fun h1 => h1.imp id fun hg =>
        ⟨_, List.mem_singleton_self _, hG1 q hg⟩
  have hD : DispatchRt rt σ0 σ' pool wp cell T sc [] lines m0 st2.data :=
    dispatchRt_drop (DispatchRt.trans_live hrt1 hD2 (hk1.mono fun _ => .inl) fun b hb hbs hbf =>
      hl1 b (hrt1.2.1 b hb hbs List.not_mem_nil) fun e => hbf (by rw [e]; simp)) fun c hc => by
        simp only [List.nil_append, List.mem_singleton] at hc
        subst hc
        exact ⟨.inl hfb.2.1, fun p hp => (hfb.byte hp).elim .inl fun h1 => .inr (.inl h1)⟩
  -- what `free` writes: the runtime's memory, its stack, the buffer, the unmapped; no GOT slot's byte
  have hfoot : SameOutside s1.data.dmem st2.data.dmem
      (TrW Sr σ0 σ T pool wp sc lines m0 (g 42, 8 * winWords m0 (g 38).toNat)
        (otherBlocks m0 (g 42, 8 * winWords m0 (g 38).toNat) ev tb) s1.data) := fun a ha => by
    by_cases hg : GotB a
    · exact got_same hrt1.1.2.2 hpost.got hg
    · refine hpost.2.2.2.1 a fun hx => ha ⟨hg, ?_⟩
      rcases hx with ho | hs | hg' | hu
      · exact .inl (.inr (.inl ho))
      · exact .inl (.inl hs)
      · exact .inr (.inl (hG1 a hg'))
      · exact .inl (.inr (.inr (.inl hu)))
  obtain ⟨hN1, hft⟩ := hnl1
  have hnl2 : NttL σ0 m0 σ' T lines (g 42, 8 * winWords m0 (g 38).toNat) ev tb st2.data := by
    refine ⟨nttAt_agree hN1 (noWrap_slot h (by decide) (by decide)) fun a ⟨r, hr, ha⟩ => hfoot a ?_,
      fun r hr hn => ⟨(hft r hr hn).1.keep_off (hl1 r (hft r hr hn).1.1 fun e => ?_) hpost.1.2 fun i hi hR => ?_,
        (hft r hr hn).2⟩⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact frame_not_trW h hSr hrt1 hk1 hrsp hfb1 (hF.inFrag_slot (show 1712 + 48 ≤ 2888 by decide) ha)
      · have hf := hft r hr (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)
        exact fresh_not_trW h hSr hrt1 hrsp hfb1.2.2.2.1 (List.mem_cons_of_mem _ hr) hf.1 hf.2.1 hf.2.2 ha
    · have hap := (hft r hr hn).2.2
      rw [e] at hap
      unfold Apart at hap
      omega
    · have hin : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
      exact hR.elim (live_not_own hrt1.1.2.1 (hft r hr hn).1.1 hin) fun hg =>
        not_both_of_apart (hft r hr hn).2.2 hfb1.2.2.2.1 (hft r hr hn).1.2.2.2.1 (hG1 _ hg) hin
  refine ⟨⟨fun a ha => hfoot a fun h1 => ha (.inr (.inl h1)),
      fun a ha => trW_out h hSr hrt1 hk1 hrsp hfb1 ha, fun r b' n hr i hi hx =>
        (regionL hA rfl rfl hr hi).elim (fun hf => frame_not_trW h hSr hrt1 hk1 hrsp hfb1 hf hx) fun hg => hx.1 hg,
      hpost.1.2.map_rt fun p hp => hp.elim (fun ho => ⟨rtMem_trW hrt1 (.inl ho), .inl (rtMem_start hrt1 hk1 (.inl ho))⟩)
        fun hg => ⟨⟨live_not_got hrt1.1.2.2 hfb1.1 (hG1 p hg), .inr (.inl (hG1 p hg))⟩,
          (hfb1.byte (hG1 p hg)).imp_left .inl⟩,
      hpost.regs⟩, fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide),
    fun q hq => by simp [cF] at hq, fun q hq => by simp [cF] at hq,
    fun a ha => .inl (covered_all (gC_gok [] [] [] _ st2.data) (A := cFr) (B := cF)
      (l := cFr.dirty ++ [(0, 0, 8)] ++ []) hcov (ha.resolve_right fun h => h)), ?_⟩
  have eg : gC [] [] [] (cFr.envAt k g st.data) st2.data = g :=
    funext fun j => gC_gok [] [] [] _ st2.data j (by simp [exOf])
  rw [eg]
  exact ⟨hdf2, hG, hfl, v43, deferred, deep, maxG, hpl, σ', lines, ev, tb, hD, hnl2,
    hJE _ _ σ σ' lines s1.data st2.data _ G hJ1 List.mem_cons_self hfb1 hG1
      (fun p hs => ⟨prot_below h (Fragment.callee_scratch h.2.2.2.1.1 hSr hrsp hs).1, fun hb =>
        hF.not_below h.2.2.2.1.1 (hF.inFrag_slot (show 1344 + 328 ≤ 2888 by decide) hb)
          (Fragment.callee_scratch h.2.2.2.1.1 hSr hrsp hs).1⟩) hpost hl1, trivial⟩

/-- **From `cF`: `memcpy` of the builder to `480`**, the plan keeping nothing, to `cC2` with `PC2`
(`memcpy_call`). -/
theorem cF_step (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {Sm : Nat}
    (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec Sm) (hJF : JFrame σ0 T sc m0 J) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cF (PF rt σ0 T pool wp cell sc m0 J) g st
      (relK σ0 T sc m0)) :
    Eventually (step1 Host.exe) (fun s => ∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cC2
      (PC2 rt σ0 T pool wp cell sc m0 J) g' s (relK σ0 T sc m0)) st := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨hdf, hG, hfl, v43, deferred, deep, maxG, hpl, σ, lines, ev, tb, hrt, hnl, hJ, -⟩ := hA.p
  obtain ⟨rdi, rsi, rdx, rsp⟩ := wF_regs
  obtain ⟨hok, hwr, hcov⟩ := wF_ok
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wF ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  replace hm : Match (cF.envAt k g st.data) wF.S0 s1.data := hm
  replace hpc : Stop.Ok (cF.envAt k g st.data) k s1 (.call "memcpy" 3631) := hpc
  obtain ⟨-, hrt1, hnl1, hJ1, -⟩ := walkK h hS8 hJF hA rfl hrt hnl hJ hm hwr (by decide) (by decide) (by decide)
  refine memcpy_call h hSm hmc hJF hA rfl rfl (by decide) rfl rfl hm hpc rfl rdi rsi rdx rsp hok hcov
    (hm.df.trans hdf) hrt1 hnl1 hJ1 fun st2 hdf2 _ hrt2 hnl2 hJ2 hcopy _ => ?_
  have eg : gC [] [] [] (cF.envAt k g st.data) st2.data = g :=
    funext fun j => gC_gok [] [] [] _ st2.data j (by simp [exOf])
  rw [eg]
  exact ⟨hdf2, hG, hfl, v43, deferred, deep, maxG, hpl, σ, lines, ev, tb, hrt2, hnl2, hJ2, hcopy⟩

end

end

end ProverAsm.Commit.X64.Keep
