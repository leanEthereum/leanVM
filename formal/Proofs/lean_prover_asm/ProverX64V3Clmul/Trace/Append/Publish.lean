module

public import ProverX64V3Clmul.Trace.Append.Copy
public import ProverX64V3Clmul.Runtime.Publish
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Copy

/-!
# `Rows::append`'s job published, in `RowSet::append` (x86-64)

After the chunk pointers (`Copy.lean`), a table's dispatch hands its job to the pool
(`ProverX64V3Clmul.Runtime.Publish` lists the sequence). The `SET` dispatch (`setSeg`, from
`.LBB507_254`, directive 258):

- `wPub` (258): `dst`'s `Vec` `{C, dp, C}` at `F + 104`, the closure's environment `e` at
  `F + 136` (the tasks' `Vec`'s address `F + 56`, then `dst`'s `F + 104`) and its address at
  `F + 96`, the task count `n` at `F + 24`; `IN_TASK` (R12) checked and set; `TOPOLOGY`; fewer
  than two tasks or threads to the inline path (`.LBB507_280`, 396), else to `POOL` (283).
- `wLock` (283): `POOL`, the dispatch lock, `GLOBAL_PANIC_COUNT`, the poison byte, the job's
  words (`data` `F + 96`, the vtable `setVtLabel`, `n` tasks), the counters, `lock inc`, the
  workers' count, to the wake loop (`.LBB507_289`, the segment `wakeSeg`).
- the wake loop: `wWake0` (its setup), `wWake` (a worker's head, 11), `wPark` (a parked started
  worker, 18: the `xchg` and the futex wake's call), `wWoke` (after the call, 30); back to
  `.LBB507_264` (321).
- `wCall` (321): `drain(p)`.

**`pub_spec`**: from the job (`PStart`), under `FutexWakeSpec`, the machine reaches `drain`'s
call with `drain`'s precondition (`PCall`), or the inline path (`PInline`).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-! ## The segments and the walks -/

/-- The job's publication: `.LBB507_254` to `drain`'s call (`.LBB507_264`). -/
def pubSeg : List Directive :=
  b305 ++ (b306 ++ (b307 ++ (b308 ++ (b309 ++ (b310 ++ (b311 ++ (b312 ++ (b313 ++ (b314 ++ (b315))))))))))

theorem pubSeg_in_code : pubSeg.IsInfixAt code b305Offset := by
  have h314 := isInfixAt_append_of' b314_in_code b314_next b315_in_code
  have h313 := isInfixAt_append_of' b313_in_code b313_next h314
  have h312 := isInfixAt_append_of' b312_in_code b312_next h313
  have h311 := isInfixAt_append_of' b311_in_code b311_next h312
  have h310 := isInfixAt_append_of' b310_in_code b310_next h311
  have h309 := isInfixAt_append_of' b309_in_code b309_next h310
  have h308 := isInfixAt_append_of' b308_in_code b308_next h309
  have h307 := isInfixAt_append_of' b307_in_code b307_next h308
  have h306 := isInfixAt_append_of' b306_in_code b306_next h307
  exact isInfixAt_append_of' b305_in_code b305_next h306

theorem pubSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed pubSeg (K + b305Offset) :=
  Placed.infix hp pubSeg_in_code fun h ↦ by
    have := congrArg List.length h
    rw [pubSeg, List.length_append, b305_length] at this
    unfold b305Length at this
    rw [List.length_nil] at this
    omega

/-- The wake loop: `.LBB507_289` to `.LBB507_291`'s futex wake and the jump back. -/
def wakeSeg : List Directive :=
  b344 ++ (b345 ++ (b346 ++ (b347 ++ (b348 ++ (b349 ++ (b350 ++ b351))))))

theorem wakeSeg_in_code : wakeSeg.IsInfixAt code b344Offset := by
  have h350 := isInfixAt_append_of' b350_in_code b350_next b351_in_code
  have h349 := isInfixAt_append_of' b349_in_code b349_next h350
  have h348 := isInfixAt_append_of' b348_in_code b348_next h349
  have h347 := isInfixAt_append_of' b347_in_code b347_next h348
  have h346 := isInfixAt_append_of' b346_in_code b346_next h347
  have h345 := isInfixAt_append_of' b345_in_code b345_next h346
  exact isInfixAt_append_of' b344_in_code b344_next h345

theorem wakeSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed wakeSeg (K + b344Offset) :=
  Placed.infix hp wakeSeg_in_code fun h ↦ by
    have := congrArg List.length h
    rw [wakeSeg, List.length_append, b344_length] at this
    unfold b344Length at this
    rw [List.length_nil] at this
    omega

/-- The `SET` closure's vtable. -/
def setVtLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.26"

/-- The cuts of the publication: `POOL` (25), `.LBB507_264` (63). -/
def cutsP : List Nat := [25, 63]

/-- The job: region 0 the frame, region 1 `IN_TASK` (R12), region 2 `TOPOLOGY`'s 20 bytes. -/
def pubS : SState := initRo [2] [176, 1, 20] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)] [(topologyLabel, 2)]

/-- `POOL`: region 0 the frame, region 1 `POOL`'s 12 bytes, region 2 `GLOBAL_PANIC_COUNT`, region 3
the `Pool` (at `POOL`'s word). -/
def lockS : SState := initRo [1, 2] [176, 12, 8, 640] [(.rsp, .ptr 0 8)]
  [(poolLabel, 1), (globalPanicCountLabel, 2)] [] [(.load 1 0 8, 3, 0)]

/-- The wake loop's cuts: a worker's head (`.LBB507_291`, 11), a parked started worker (18). -/
def cutsW : List Nat := [11, 18]

/-- The wake loop's setup: region 0 the `Pool` (R13), region 1 `syscall`'s GOT slot. -/
def wake0S : SState := initRo [0, 1] [640, 8] [(.r13, .ptr 0 0)] [(gotLabel "syscall", 1)]

/-- A worker's head, R12 `24 (j - 1)`: region 0 worker `j` (R14 the workers' array). -/
def wakeS : SState := initRo [0] [24] [] [] [] [(.bin .add .W64 (.reg .r14) (.reg .r12), 0, -24)]

/-- A parked started worker: region 0 the frame, region 1 worker `j`, region 2 its thread's
parker word. -/
def parkS : SState := initRo [1] [176, 24, 4] [(.rsp, .ptr 0 8)] [] []
  [(.bin .add .W64 (.reg .r14) (.reg .r12), 1, -24), (.load 1 0 8, 2, -40)]

set_option Elab.async false

sym_walk wPub := run pubSeg (jumpTable pubSeg) cutsP 0 pubS
sym_walk wLock := run pubSeg (jumpTable pubSeg) cutsP 25 lockS
sym_walk wCall := run pubSeg (jumpTable pubSeg) cutsP 63 frS
sym_walk wWake0 := run wakeSeg (jumpTable wakeSeg) cutsW 0 wake0S
sym_walk wWake := run wakeSeg (jumpTable wakeSeg) cutsW 11 wakeS
sym_walk wPark := run wakeSeg (jumpTable wakeSeg) cutsW 18 parkS
sym_walk wWoke := run wakeSeg (jumpTable wakeSeg) cutsW 30 (init [])

public section

/-! ## The frame's bytes -/

theorem eq_of_inRange_one {a x : BitVec 64} (h : InRange a 1 x) : x = a := by
  unfold InRange at h
  have h0 : x - a = 0#64 := BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
  rw [← BitVec.sub_add_cancel x a, h0, BitVec.zero_add]

/-- A byte of the frame's region is in the frame's word at `o` exactly when its offset in the
region is in `[o + 8, o + 8 + n)`. -/
theorem frame_off_iff {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) {o n : Nat} (hon : o + 8 + n ≤ 176)
    (hq : InRange (F - 8#64) 176 q) :
    InRange (slot F o) n q ↔ o + 8 ≤ (q - (F - 8#64)).toNat ∧ (q - (F - 8#64)).toNat < o + 8 + n := by
  have h1 := hF.fb
  have h2 := hF.hi
  have h3 := hF.lo
  have hs : (slot F o).toNat = F.toNat + o := hF.slot_toNat (by omega)
  have hq' := hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq'
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hs]
  unfold InRange at hq
  rw [BitVec.toNat_sub, h1] at hq ⊢
  constructor <;> intro h <;> omega

/-- `F - 8 + o` as a frame word's address. -/
theorem fb_ofInt (F : BitVec 64) {x : Int} (o : Nat) (h : BitVec.ofInt 64 x = 8#64 + BitVec.ofNat 64 o) :
    F - 8#64 + BitVec.ofInt 64 x = slot F o := by
  rw [h, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rfl

/-- **The bytes a walk left**: a byte of the frame's region (region 0) whose offset no write covers
(`P` the offsets written), or of no other region a write goes to, is as before. -/
theorem frame_same [Kraken.Labels] {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d')
    (hwf : env.WFRo) {F : BitVec 64} (hb0 : env.regions[0]? = some (F - 8#64, 176)) {rs : List Nat}
    (hwi : writesIn (0 :: rs) S' = true) {P : Nat → Prop}
    (hf : ∀ i < 176, ¬ P i → findWrite 0 i S'.mem = none) {q : BitVec 64}
    (hq0 : InRange (F - 8#64) 176 q → ¬ P (q - (F - 8#64)).toNat)
    (hqr : ∀ r ∈ rs, ∀ b sz, env.regions[r]? = some (b, sz) → ¬ InRange b sz q) :
    d'.dmem.get? q = env.mem0.get? q := by
  by_cases hin : InRange (F - 8#64) 176 q
  · have := hm.mem 0 _ 176 hb0 _ hin
    unfold memByte at this
    rw [hf _ hin (hq0 hin), addr_of_sub'] at this
    exact this
  · refine get?_of_unwritten hm hwf hwi fun r hr b sz hb hin' ↦ ?_
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [hb0] at hb; cases hb; exact hin hin'
    · exact hqr r hr b sz hb hin'

/-- **No write covers region `r`'s offsets below `n` outside the ranges `ws`**, a check. -/
def keepsOff (r n : Nat) (ws : List (Nat × Nat)) (mem : List Write) : Bool :=
  (List.range n).all fun i ↦ ws.any (fun ab ↦ decide (ab.1 ≤ i ∧ i < ab.2)) || (findWrite r i mem).isNone

theorem keepsOff_none {r n : Nat} {ws : List (Nat × Nat)} {mem : List Write} (h : keepsOff r n ws mem = true)
    {i : Nat} (hi : i < n) (hw : ∀ ab ∈ ws, ¬ (ab.1 ≤ i ∧ i < ab.2)) : findWrite r i mem = none := by
  unfold keepsOff at h
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at this
  rcases this with ⟨ab, hab, h'⟩ | h'
  · exact absurd h' (hw ab hab)
  · exact h'

/-- **The `n` bytes at `o` of region `r` are `v`'s**, a check. -/
def wroteAt (r o n : Nat) (v : Sym) (mem : List Write) : Bool :=
  (List.range n).all fun i ↦ findWrite r (o + i) mem == some (v, i)

theorem wroteAt_get {r o n : Nat} {v : Sym} {mem : List Write} (h : wroteAt r o n v mem = true) :
    ∀ i < n, findWrite r (o + i) mem = some (v, i) := fun i hi ↦ by
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simpa using this

/-- `24 T` fits a word where `24 T` bytes do not wrap around. -/
theorem mul24_lt {T : Nat} (h : 24 * T ≤ 2 ^ 64) : 24 * T < 2 ^ 64 :=
  Nat.lt_of_le_of_ne h fun e ↦ by
    have h3 : (24 * T) % 3 = 0 := by rw [show 24 * T = 3 * (8 * T) by omega]; exact Nat.mul_mod_right _ _
    rw [e] at h3
    exact absurd h3 (by decide)

/-- **No write covers the `n` bytes at `o` of region `r`**, a check. -/
def untouched (r o n : Nat) (mem : List Write) : Bool :=
  (List.range n).all fun i ↦ (findWrite r (o + i) mem).isNone

/-- A word no write covers is as before. -/
theorem wordAt_untouched [Kraken.Labels] {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d')
    {r : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) {o n v : Nat}
    (hon : o + n ≤ sz) (hu : untouched r o n S'.mem = true) (hw : WordAt env.mem0 (b + BitVec.ofNat 64 o) n v) :
    WordAt d'.dmem (b + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    have hn := List.all_eq_true.mp hu i (List.mem_range.mpr hi)
    simp only [Option.isNone_iff_eq_none] at hn
    have := hm.mem r b sz hb (o + i) (by omega)
    unfold memByte at this
    rw [hn, ← add_ofNat_add_ofNat] at this
    exact this

/-- A byte written reads back as a 1-byte word. -/
theorem wordAt1_of_bytesAt {d : DataMem} {a x : BitVec 64}
    (h : BytesAt d a ((List.range 1).map (Sym.byteOf x))) (hx : x.toNat < 256) : WordAt d a 1 x.toNat :=
  wordAt_of_digits (by simpa using hx) fun i hi ↦ by
    have := h i (by simp; omega)
    obtain rfl : i = 0 := by omega
    rw [this, List.getElem_map, List.getElem_range, Sym.byteOf]

/-! ## The site's hypotheses and states -/

section
variable [Kraken.Labels]

/-- The `SET` closure's vtable's address. -/
abbrev setVt : BitVec 64 := (Kraken.label! setVtLabel).toBitVec

/-- What the publication takes, at the job's memory `d`, the runtime at `σ`: the frame's place
(`grow_one`'s and the calls' stack `S` below it, `F` 16-byte aligned), the futex wake's stack `Sw`
and `drain`'s `Sd` within it; the frame and the stack data memory the runtime does not own, its GOT
slots apart; the runtime's state; the dispatching thread (`PubPre`), its bytes apart from the frame;
the vtable's `call` slot holding the trampoline, apart from the frame and `IN_TASK`. -/
structure PHyp (rt : Runtime) (S Sw Sd : Nat) (F it cell : BitVec 64) (T w0 : Nat) (σ : RtState)
    (d : DataMem) : Prop where
  frame : FrameFit S F
  align : F.toNat % 16 = 0
  sw : Sw ≤ S
  sd : Sd + drainFrame ≤ S
  lowOk : ∀ q, low F S q → (d.get? q).isSome ∧ ¬ σ.own q
  got : GotApart (F - BitVec.ofNat 64 (S + 8)) (S + 184)
  rt : RtAt rt σ d
  pub : PubPre T it cell w0 σ d
  tlt : T < 2 ^ 64
  lowPub : ∀ q, low F S q → ¬ PubBytes it cell q
  vt : WordAt d (setVt + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! RowKind.srow.trampoline).toBitVec.toNat
  vtNw : NoWrap setVt (vtableCall + 8)
  vtOff : ∀ i < 8, ¬ low F S (setVt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) ∧
    ¬ InRange it 1 (setVt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)

/-- The pool at `p` (workers at `wp`) for the dispatch, apart from the frame and the vtable's slot. -/
structure PPool (S : Nat) (F it cell p wp : BitVec 64) (T : Nat) (σ : RtState) (d : DataMem) : Prop where
  pre : PoolPre p wp T it cell σ d
  lowPool : ∀ q, PoolMem p wp T d q → ¬ low F S q
  vtPool : ∀ i < 8, ¬ PoolMem p wp T d (setVt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)

/-- The frame's words that the publication writes: `n` at `F + 24`; the closure's environment at
`F + 136` (the tasks' `Vec` at `F + 56`, `dst`'s at `F + 104`), its address at `F + 96`; `dst`'s
`Vec` `{C, dp, C}` at `F + 104`. -/
structure PFrame (F : BitVec 64) (n C : Nat) (dp : BitVec 64) (d : DataMem) : Prop where
  n : WordAt d (slot F 24) 8 n
  data : WordAt d (slot F 96) 8 (slot F 136).toNat
  dcap : WordAt d (slot F 104) 8 C
  dptr : WordAt d (slot F 112) 8 dp.toNat
  dlen : WordAt d (slot F 120) 8 C
  tasks : WordAt d (slot F 136) 8 (slot F 56).toNat
  dst : WordAt d (slot F 144) 8 (slot F 104).toNat

/-- The frame's bytes the publication writes. -/
def frameW (F : BitVec 64) (q : BitVec 64) : Prop :=
  InRange (slot F 24) 8 q ∨ InRange (slot F 96) 56 q ∨ InRange (slot F 160) 8 q

end

section
variable [Host]

/-- The job (`.LBB507_254`): RSP the frame, R12 `IN_TASK`, R13 the chunks `C`, RAX `dst`; the tasks'
count `n` at `F + 72`; memory `d0`. -/
def PStart (k : Nat) (F it : BitVec 64) (n C : Nat) (dp : BitVec 64) (d0 : DataMem)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 0) ∧ reg st.data .rsp = F ∧ st.data.df = false ∧ reg st.data .r12 = it ∧
    reg st.data .r13 = BitVec.ofNat 64 C ∧ C < 2 ^ 64 ∧ reg st.data .rax = dp ∧ st.data.dmem = d0 ∧
    WordAt d0 (slot F 72) 8 n

/-- What the publication's states share, memory `d` from `d0`: RSP the frame, the direction flag
clear, the frame's words written, `IN_TASK` set, memory kept and changed only in the frame's words,
`IN_TASK` and `W`. -/
def PAt (F it : BitVec 64) (n C : Nat) (dp : BitVec 64) (d0 : DataMem) (W : BitVec 64 → Prop)
    (m : MachineData) : Prop :=
  reg m .rsp = F ∧ m.df = false ∧ PFrame F n C dp m.dmem ∧ WordAt m.dmem it 1 1 ∧
    Kept d0 m.dmem ∧ SameOutside d0 m.dmem (fun q ↦ frameW F q ∨ InRange it 1 q ∨ W q)

/-- With fewer than two tasks or threads, to the inline path (`.LBB507_280`). -/
def PInline (F it : BitVec 64) (n C : Nat) (dp : BitVec 64) (T : Nat) (d0 : DataMem)
    (st : MachineState) : Prop :=
  st.pc = Kraken.label! ".LRowSetAppend_280" ∧ (n < 2 ∨ T < 2) ∧
    PAt F it n C dp d0 (fun _ ↦ False) st.data

/-- At `POOL` (directive 25): two tasks and two threads at least. -/
def P25 (k : Nat) (F it : BitVec 64) (n C : Nat) (dp : BitVec 64) (T : Nat) (d0 : DataMem)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 25) ∧ 2 ≤ n ∧ 2 ≤ T ∧ PAt F it n C dp d0 (fun _ ↦ False) st.data

/-- The job's words in the `Pool` at `p`: the environment `data`, the vtable, `n` tasks, the counter
`0`. -/
def PJob [Kraken.Labels] (p data : BitVec 64) (n : Nat) (d : DataMem) : Prop :=
  WordAt d (p + BitVec.ofNat 64 poolJob) 8 data.toNat ∧
    WordAt d (p + BitVec.ofNat 64 (poolJob + 8)) 8 setVt.toNat ∧
    WordAt d (p + BitVec.ofNat 64 (poolJob + 16)) 8 n ∧ WordAt d (p + BitVec.ofNat 64 poolCounter) 8 0

/-- At the wake loop (`.LBB507_289`): the job published in the `Pool` at `p`, R13 `p`, RBX `24 T`. -/
def PWake0 (F it : BitVec 64) (n C : Nat) (dp p wp : BitVec 64) (T : Nat) (d0 : DataMem)
    (st : MachineState) : Prop :=
  st.pc = Kraken.label! ".LRowSetAppend_289" ∧ 2 ≤ T ∧
    PAt F it n C dp d0 (InRange p poolBytes) st.data ∧ reg st.data .r13 = p ∧
    reg st.data .rbx = BitVec.ofNat 64 (24 * T) ∧ PJob p (slot F 96) n st.data.dmem ∧
    WordAt st.data.dmem (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat

end

/-! ## The frame's words -/

/-- The frame's written bytes are the frame's. -/
theorem frameW_frame {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (h : frameW F q) : InRange F 168 q := by
  have hs : ∀ {o n : Nat}, o + n ≤ 168 → InRange (slot F o) n q → InRange F 168 q := fun {o n} hon hin ↦ by
    rw [← addr_of_sub' (slot F o) q]
    exact slot_inRange (by unfold InRange at hin; omega) hF.hi
  rcases h with h | h | h
  · exact hs (by decide) h
  · exact hs (by decide) h
  · exact hs (by decide) h

theorem frameW_low {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (h : frameW F q) : low F S q :=
  hF.low_of_frame (frame_of_inRange hF (frameW_frame hF h))

/-- The frame's words survive a change of memory that keeps the frame's bytes below `F + 152`. -/
theorem PFrame.of_agree {F : BitVec 64} {n C : Nat} {dp : BitVec 64} {d d' : DataMem}
    (h : PFrame F n C dp d)
    (hag : ∀ o i, o + i < 152 → d'.get? (slot F o + BitVec.ofNat 64 i) = d.get? (slot F o + BitVec.ofNat 64 i)) :
    PFrame F n C dp d' :=
  ⟨h.n.of_agree fun i hi ↦ hag _ _ (by omega), h.data.of_agree fun i hi ↦ hag _ _ (by omega),
    h.dcap.of_agree fun i hi ↦ hag _ _ (by omega), h.dptr.of_agree fun i hi ↦ hag _ _ (by omega),
    h.dlen.of_agree fun i hi ↦ hag _ _ (by omega), h.tasks.of_agree fun i hi ↦ hag _ _ (by omega),
    h.dst.of_agree fun i hi ↦ hag _ _ (by omega)⟩

/-! ## The job's head -/

section
variable [Host]

theorem pub_head {k : Nat} (hp : Placed pubSeg k) {rt : Runtime} {S Sw Sd : Nat}
    {F it cell : BitVec 64} {T w0 : Nat} {σ : RtState} {n C : Nat} {dp : BitVec 64} {d0 : DataMem}
    (hy : PHyp rt S Sw Sd F it cell T w0 σ d0) {st : MachineState}
    (h : PStart k F it n C dp d0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ P25 k F it n C dp T d0 st' ∨
      PInline F it n C dp T d0 st') st := by
  obtain ⟨hpc, hrsp, hdf, hr12, hr13, hC64, hrax, hd0, hn⟩ := h
  have hF := hy.frame
  have hpub := hy.pub
  have hn64 : n < 2 ^ 64 := lt_of_wordAt hn
  obtain ⟨perf, eff, hperf, heff, hT, hT1⟩ := TopologyAt.counts hpub.topo
  have hitLow : ∀ i < 1, ¬ low F S (it + BitVec.ofNat 64 i) := fun i hi hl ↦
    hy.lowPub _ hl (.inr (.inl (inRange_off0 hi (by decide))))
  have htopoLow : ∀ i < topoBytes, ¬ low F S (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi hl ↦
    hy.lowPub _ hl (.inl (.inl (inRange_off0 hi (by decide))))
  have hitTopo : Apart it 1 (addrOf topologyLabel) topoBytes :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ by
      have e := eq_of_inRange_one hin
      exact hpub.itStatics (e ▸ .inl (inRange_off0 hi (by decide)))
  let env : Env := { Env.ofMachine st.data [(F - 8#64, 176), (it, 1), (addrOf topologyLabel, topoBytes)]
    with roRegions := [2] }
  have hmem : env.mem0 = d0 := hd0
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ by
        show (st.data.dmem.get? _).isSome = true; rw [hd0]; exact (hy.lowOk _ (hF.frame_low hi)).1,
        hF.noWrap⟩,
      ⟨by show Mapped st.data.dmem _ 1; rw [hd0]; exact hpub.inTask.1, hpub.itNw⟩,
      ⟨by show Mapped st.data.dmem _ topoBytes; rw [hd0]; exact TopologyAt.mapped hpub.topo,
        hpub.topoNw⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact hF.apart (by decide) hitLow
      · exact hF.apart (by decide) htopoLow
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm (hF.apart (by decide) hitLow)
      · exact hitTopo
  have hm0 : Match env pubS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    · show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show reg st.data .r12 = it + BitVec.ofInt 64 0
      rw [hr12, add_ofInt_zero]
  have hL1 : env.load 1 0 1 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt st.data.dmem (it + BitVec.ofNat 64 0) 1 0; rw [add_ofNat_zero, hd0]; exact hpub.inTask)
  have hL2 : env.load 2 16 4 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 0; rw [hd0]
                  exact TopologyAt.once hpub.topo)
  have hLp : env.load 2 0 8 = BitVec.ofNat 64 perf :=
    eval_load (by show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
                  rw [hd0, add_ofNat_zero]; exact hperf)
  have hLe : env.load 2 8 8 = BitVec.ofNat 64 eff :=
    eval_load (by show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 8) 8 eff
                  rw [hd0]; exact heff)
  have hL80 : env.load 0 80 8 = BitVec.ofNat 64 n := frame_load rfl rfl (by rw [hmem]; exact hn)
  have c_it : ((SBool.cmp .eq .W8 (.load 1 0 1) (.lit 0)).not).eval env = false := by
    show (!CmpOp.apply .eq .W8 (env.load 1 0 1) (BitVec.ofNat 64 0)) = false
    rw [hL1]; decide
  have c_topo : ((SBool.cmp .eq .W32 (.bin .and .W32 (.load 2 16 4) (.load 2 16 4)) (.lit 0)).not).eval env =
      false := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 2 16 4) (env.load 2 16 4))
      (BitVec.ofNat 64 0)) = false
    rw [hL2]; decide
  have c_n : (SBool.cmp .ult .W64 (.load 0 80 8) (.lit 2)).eval env = decide (n < 2) := by
    show CmpOp.apply .ult .W64 (env.load 0 80 8) (BitVec.ofNat 64 2) = _
    rw [hL80, ult_apply hn64 (by decide)]
  have c_T : ((SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
      (SBool.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))).eval env =
      decide (T ≤ 1) := by
    show (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8)) (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8)) (BitVec.ofNat 64 1)) = _
    have hT64 := hy.tlt
    rw [hLe, hLp, add_ofNat_apply, ult_apply (by omega) (by decide), eq_apply (by omega) (by decide)]
    by_cases h1 : eff + perf < 1 <;> by_cases h2 : eff + perf = 1 <;> simp [h1, h2] <;> omega
  -- The memory after the walk: the frame's words and `IN_TASK` written.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [0, 1] S' = true →
      keepsOff 0 176 [(32, 40), (104, 160)] S'.mem = true →
      wroteAt 0 (24 + 8) 8 (.load 0 80 8) S'.mem = true →
      wroteAt 0 (96 + 8) 8 (.ptr 0 144) S'.mem = true →
      wroteAt 0 (104 + 8) 8 (.reg .r13) S'.mem = true →
      wroteAt 0 (112 + 8) 8 (.reg .rax) S'.mem = true →
      wroteAt 0 (120 + 8) 8 (.reg .r13) S'.mem = true →
      wroteAt 0 (136 + 8) 8 (.ptr 0 64) S'.mem = true →
      wroteAt 0 (144 + 8) 8 (.ptr 0 112) S'.mem = true →
      wroteAt 1 0 1 (.lit 1) S'.mem = true →
      d.df = false ∧ PFrame F n C dp d.dmem ∧ WordAt d.dmem it 1 1 ∧ Kept d0 d.dmem ∧
        SameOutside d0 d.dmem (fun q ↦ frameW F q ∨ InRange it 1 q ∨ False) := by
    intro S' d hm hwi hfw w24 w96 w104 w112 w120 w136 w144 wit
    replace w24 := wroteAt_get w24
    replace w96 := wroteAt_get w96
    replace w104 := wroteAt_get w104
    replace w112 := wroteAt_get w112
    replace w120 := wroteAt_get w120
    replace w136 := wroteAt_get w136
    replace w144 := wroteAt_get w144
    replace wit := wroteAt_get wit
    have hb0 : env.regions[0]? = some (F - 8#64, 176) := rfl
    have hr13' : ((Sym.reg .r13).eval env).toNat = C := by
      show (reg st.data .r13).toNat = C
      rw [hr13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hC64]
    have hp : ∀ (x : Int) (o : Nat), BitVec.ofInt 64 x = 8#64 + BitVec.ofNat 64 o →
        (Sym.ptr 0 x).eval env = slot F o := fun x o h ↦ fb_ofInt F o h
    refine ⟨hm.df.trans hdf, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hd0 ▸ hm.kept_ro hwf, fun q hq ↦ ?_⟩
    · have := frame_write hm hb0 (o := 24) (by omega) w24
      rwa [show (Sym.load 0 80 8).eval env = env.load 0 80 8 from rfl, hL80, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hn64] at this
    · have := frame_write hm hb0 (o := 96) (by omega) w96
      rwa [hp 144 136 (by decide)] at this
    · have := frame_write hm hb0 (o := 104) (by omega) w104
      rwa [hr13'] at this
    · have := frame_write hm hb0 (o := 112) (by omega) w112
      rwa [show (Sym.reg .rax).eval env = dp from hrax] at this
    · have := frame_write hm hb0 (o := 120) (by omega) w120
      rwa [hr13'] at this
    · have := frame_write hm hb0 (o := 136) (by omega) w136
      rwa [hp 64 56 (by decide)] at this
    · have := frame_write hm hb0 (o := 144) (by omega) w144
      rwa [hp 112 104 (by decide)] at this
    · have := wordAt1_of_bytesAt (hm.bytesAt_write (r := 1) rfl (o := 0) (n := 1) (by omega) wit)
        (by show (BitVec.ofNat 64 1).toNat < 256; decide)
      rw [add_ofNat_zero] at this
      exact this
    · simp only [frameW, or_false, not_or] at hq
      obtain ⟨⟨hq24, hq96, -⟩, hqit⟩ := hq
      refine (frame_same hm hwf hb0 (rs := [1]) hwi
        (P := fun i ↦ 32 ≤ i ∧ i < 40 ∨ 104 ≤ i ∧ i < 160)
        (fun i hi hP ↦ keepsOff_none hfw hi (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ab (rfl | rfl) <;> simp only at * <;> omega))
        (fun hin hP ↦ ?_) fun r hr b sz hb hin ↦ ?_).trans
        (congrArg (fun d ↦ Std.ExtHashMap.get? d q) hmem)
      · rcases hP with hP | hP
        · exact hq24 ((frame_off_iff hF (by omega) hin).mpr (by omega))
        · exact hq96 ((frame_off_iff hF (by omega) hin).mpr (by omega))
      · rw [List.mem_singleton] at hr
        subst hr
        cases hb
        exact hqit hin
  refine walk_then hp wPub hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_it] at hc1
    cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_topo] at hc1
    cases hc1
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_n] at hc1
    obtain ⟨g1, g2, g3, g4, g5⟩ := post hm' (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    exact .done _ (.inr ⟨hpc', .inl (of_decide_eq_true hc1),
      (hm'.regs .rsp _ rfl).trans (fb_add8 F), g1, g2, g3, g4, g5⟩)
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_T] at hc1
    obtain ⟨g1, g2, g3, g4, g5⟩ := post hm' (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    exact .done _ (.inr ⟨hpc', .inr (by have := of_decide_eq_true hc1; omega),
      (hm'.regs .rsp _ rfl).trans (fb_add8 F), g1, g2, g3, g4, g5⟩)
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    rw [c_T] at hc1
    rw [c_n] at hc2
    obtain ⟨g1, g2, g3, g4, g5⟩ := post hm' (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    exact .done _ (.inl ⟨hpc', by have := of_decide_eq_false hc2; omega,
      by have := of_decide_eq_false hc1; omega, (hm'.regs .rsp _ rfl).trans (fb_add8 F), g1, g2, g3, g4, g5⟩)

/-! ## The dispatch lock and the job's words -/

theorem pub_lock {k : Nat} (hp : Placed pubSeg k) {rt : Runtime} {S Sw Sd : Nat}
    {F it cell : BitVec 64} {T w0 : Nat} {σ : RtState} {n C : Nat} {dp p wp : BitVec 64}
    {d0 : DataMem} (hy : PHyp rt S Sw Sd F it cell T w0 σ d0) (hpp : PPool S F it cell p wp T σ d0)
    {st : MachineState} (h : P25 k F it n C dp T d0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ PWake0 F it n C dp p wp T d0 st') st := by
  obtain ⟨hpc, hn2, hT2, hrsp, hdf, hfr, hit1, hk0, hs0⟩ := h
  have hF := hy.frame
  have hpub := hy.pub
  have hpa := hpp.pre.pool
  set d := st.data.dmem with hd
  -- Memory off the frame and `IN_TASK` is the job's.
  have hag : ∀ q, ¬ low F S q → ¬ InRange it 1 q → d.get? q = d0.get? q := fun q hl hi ↦
    hs0 q fun h ↦ by
      rcases h with h | h | h
      · exact hl (frameW_low hF h)
      · exact hi h
      · exact h
  have hstat : ∀ q, Statics q → d.get? q = d0.get? q := fun q hq ↦
    hag q (fun hl ↦ hy.lowPub q hl (.inl hq)) fun hi ↦ hpub.itStatics (eq_of_inRange_one hi ▸ hq)
  have hpool : ∀ q, PoolMem p wp T d0 q → d.get? q = d0.get? q := fun q hq ↦
    hag q (hpp.lowPool q hq) fun hi ↦ hpp.pre.itApart (eq_of_inRange_one hi ▸ hq)
  have hP : ∀ i < poolBytes, PoolMem p wp T d0 (p + BitVec.ofNat 64 i) := fun i hi ↦
    .inl (inRange_off0 hi (by decide))
  have hPS : ∀ i < poolStaticBytes, Statics (addrOf poolLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl (inRange_off0 hi (by decide)))
  have hGS : ∀ i < 8, Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (inRange_off0 hi (by decide)))
  have hwP : ∀ {o m v : Nat}, o + m ≤ poolBytes → WordAt d0 (p + BitVec.ofNat 64 o) m v →
      WordAt d (p + BitVec.ofNat 64 o) m v := fun hom hw ↦ hw.of_agree fun i hi ↦ by
    rw [add_ofNat_add_ofNat]; exact hpool _ (hP _ (by omega))
  let env : Env := { Env.ofMachine st.data [(F - 8#64, 176), (addrOf poolLabel, poolStaticBytes),
    (addrOf globalPanicCountLabel, 8), (p, poolBytes)] with roRegions := [1, 2] }
  have hmem : env.mem0 = d := rfl
  have hfm : Mapped d (F - 8#64) 176 := fun i hi ↦ hk0 _ (hy.lowOk _ (hF.frame_low hi)).1
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hF.noWrap⟩,
      ⟨fun i hi ↦ hk0 _ (PoolAt.staticMapped hpa i hi), hpub.poolNw⟩,
      ⟨fun i hi ↦ hk0 _ (hpa.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi), hpub.panicNw⟩,
      ⟨fun i hi ↦ hk0 _ ((PoolAt.bytes hpa).1 i hi), (PoolAt.bytes hpa).2⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne h1 h2
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have hr4' : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hr03 : r = 0 ∨ r = 3 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have h01 : Apart (F - 8#64) 176 (addrOf poolLabel) poolStaticBytes :=
      hF.apart (by decide) fun i hi hl ↦ hy.lowPub _ hl (.inl (hPS i hi))
    have h02 : Apart (F - 8#64) 176 (addrOf globalPanicCountLabel) 8 :=
      hF.apart (by decide) fun i hi hl ↦ hy.lowPub _ hl (.inl (hGS i hi))
    have h03 : Apart (F - 8#64) 176 p poolBytes :=
      hF.apart (by decide) fun i hi hl ↦ hpp.lowPool _ (hP i hi) hl
    have h31 : Apart p poolBytes (addrOf poolLabel) poolStaticBytes :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
        hpp.pre.statics _ (.inl hin) (hPS i hi)
    have h32 : Apart p poolBytes (addrOf globalPanicCountLabel) 8 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
        hpp.pre.statics _ (.inl hin) (hGS i hi)
    rcases hr03 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h2
      · exact h01
      · exact h02
      · exact h03
    · rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl <;> cases h2
      · exact apart_symm h03
      · exact h31
      · exact h32
  have hLp : env.load 1 0 8 = p := by
    rw [eval_load (v := p.toNat) (by
      show WordAt d (addrOf poolLabel + BitVec.ofNat 64 0) 8 p.toNat
      rw [add_ofNat_zero]
      exact hpa.1.of_agree fun i hi ↦ hstat _ (by rw [← add_ofNat_zero (addrOf poolLabel), add_ofNat_add_ofNat]; exact hPS _ (by unfold poolStaticBytes; omega))),
      ofNat_toNat']
  have hm0 : Match env lockS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show env.load 1 0 8 = p + BitVec.ofInt 64 0
      rw [hLp, add_ofInt_zero]
  have hLonce : env.load 1 8 4 = BitVec.ofNat 64 0 :=
    eval_load (hpa.2.1.of_agree fun i hi ↦ hstat _ (by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
      exact hPS _ (by unfold poolStaticBytes; omega)))
  have hLpanic : env.load 2 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by
      show WordAt d (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
      rw [add_ofNat_zero]
      exact (PoolAt.noPanic hpa).of_agree fun i hi ↦ hstat _ (hGS i hi))
  have hLlock : env.load 3 536 4 = BitVec.ofNat 64 0 := eval_load (hwP (by decide) (PoolAt.lock hpa))
  have hLpoison : env.load 3 540 1 = BitVec.ofNat 64 0 := eval_load (hwP (by decide) (PoolAt.poison hpa))
  have hLlen : env.load 3 584 8 = BitVec.ofNat 64 T := eval_load (hwP (by decide) (PoolAt.workers hpa).2)
  have h24 : 24 * T < 2 ^ 64 := mul24_lt (by have := (PoolAt.array hpa).2; unfold NoWrap workerBytes at this; omega)
  have c_once : ((SBool.cmp .eq .W32 (.bin .and .W32 (.load 1 8 4) (.load 1 8 4)) (.lit 0)).not).eval env =
      false := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 1 8 4) (env.load 1 8 4))
      (BitVec.ofNat 64 0)) = false
    rw [hLonce]; decide
  have c_lock : (SBool.cmp .eq .W32 (.lit 0) (.load 3 536 4)).eval env = true := by
    show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) (env.load 3 536 4) = true
    rw [hLlock]; decide
  have c_panic : ((SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 2 0 8) (.lit 1))
      (.bin .shl .W64 (.load 2 0 8) (.lit 1))) (.lit 0)).not).eval env = false := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
    rw [hLpanic]; decide
  have c_poison : ((SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 3 540 1))
      (.un (.zext .W8) .W32 (.load 3 540 1))) (.lit 0)).not).eval env = false := by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env.load 3 540 1))
      (UnOp.apply (.zext .W8) .W32 (env.load 3 540 1))) (BitVec.ofNat 64 0)) = false
    rw [hLpoison]; decide
  have c_len : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 3 584 8) (.load 3 584 8)) (.lit 0)).eval env =
      decide (T = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 3 584 8) (env.load 3 584 8))
      (BitVec.ofNat 64 0) = _
    rw [hLlen, and_self_apply, eq_apply hy.tlt (by decide)]
  have e24 : (Sym.bin .add .W64 (.bin .shl .W64 (.load 3 584 8) (.lit 3))
      (.bin .mul .W64 (.bin .shl .W64 (.load 3 584 8) (.lit 3)) (.lit 2))).eval env =
      BitVec.ofNat 64 (24 * T) := by
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (env.load 3 584 8) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (env.load 3 584 8) (BitVec.ofNat 64 3))
        (BitVec.ofNat 64 2)) = _
    rw [hLlen, shl_apply _ _ (by decide), mul_apply, add_ofNat_apply]
    congr 1
    omega
  have c_24 : ((SBool.cmp .eq .W64 (.bin .add .W64 (.bin .shl .W64 (.load 3 584 8) (.lit 3))
      (.bin .mul .W64 (.bin .shl .W64 (.load 3 584 8) (.lit 3)) (.lit 2))) (.lit 24)).not).eval env =
      !decide (T = 1) := by
    show (!CmpOp.apply .eq .W64 ((Sym.bin .add .W64 (.bin .shl .W64 (.load 3 584 8) (.lit 3))
      (.bin .mul .W64 (.bin .shl .W64 (.load 3 584 8) (.lit 3)) (.lit 2))).eval env)
      (BitVec.ofNat 64 24)) = _
    rw [e24, eq_apply h24 (by decide)]
    simp only [Bool.not_inj_iff, decide_eq_decide]
    omega
  refine walk_then hp wLock hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    hpc hm0 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_once] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_panic] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_poison] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_len] at hc1
    have := of_decide_eq_true hc1; omega
  · rintro ⟨d', pc⟩ ⟨hm', -, hpc'⟩
    have hb0 : env.regions[0]? = some (F - 8#64, 176) := rfl
    have hb3 : env.regions[3]? = some (p, poolBytes) := rfl
    have hwi : writesIn [0, 3] wLock.S4 = true := by decide
    have hfw : keepsOff 0 176 [(168, 176)] wLock.S4.mem = true := by decide
    -- Memory off the frame's slot at `F + 160` and the `Pool` is as before.
    have hsame : ∀ q, ¬ InRange (slot F 160) 8 q → ¬ InRange p poolBytes q → d'.dmem.get? q = d.get? q :=
      fun q h1 h2 ↦ frame_same hm' hwf hb0 (rs := [3]) hwi (P := fun i ↦ 168 ≤ i ∧ i < 176)
        (fun i hi hP ↦ keepsOff_none hfw hi (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ab rfl; simp only at *; omega))
        (fun hin hP ↦ h1 ((frame_off_iff hF (by omega) hin).mpr (by omega)))
        (fun r hr b sz hb hin ↦ by
          rw [List.mem_singleton] at hr; subst hr; rw [hb3] at hb; cases hb; exact h2 hin)
    have hpw : ∀ {o : Nat} {v : Sym}, o + 8 ≤ poolBytes → wroteAt 3 o 8 v wLock.S4.mem = true →
        WordAt d'.dmem (p + BitVec.ofNat 64 o) 8 (v.eval env).toNat := fun ho hw ↦
      wordAt_of_bytesAt (hm'.bytesAt_write hb3 ho (wroteAt_get hw))
    have hframe : ∀ o i, o + i < 152 →
        d'.dmem.get? (slot F o + BitVec.ofNat 64 i) = d.get? (slot F o + BitVec.ofNat 64 i) := by
      intro o i hoi
      refine hsame _ (fun hin ↦ ?_) fun hin ↦ hpp.lowPool _ (.inl hin) (hF.slot_low (by omega))
      have e : (slot F o + BitVec.ofNat 64 i).toNat = F.toNat + (o + i) := by
        unfold slot; rw [add_ofNat_add_ofNat, toNat_add_ofNat _ _ (by have := hF.hi; omega)]
      have e2 := hF.slot_toNat (o := 160) (by omega)
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by have := hF.hi; omega), e, e2] at hin
      omega
    have hd'it : ∀ q, InRange it 1 q → d'.dmem.get? q = d.get? q := fun q hq ↦ by
      rw [eq_of_inRange_one hq]
      have hii : InRange it 1 it := inRange_off0 (a := it) (n := 1) (i := 0) (by decide) (by decide) |> fun h ↦ by
        rwa [add_ofNat_zero] at h
      refine hsame _ (fun hin ↦ hy.lowPub it (by
        have h := hF.slot_low (o := 160) (i := (it - slot F 160).toNat) (by unfold InRange at hin; omega)
        rwa [addr_of_sub'] at h) (.inr (.inl hii)))
        fun hin ↦ hpp.pre.itApart (.inl hin)
    refine .done _ ⟨hpc', hT2, ⟨(hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hdf,
      hfr.of_agree hframe, hit1.of_agree fun i hi ↦ hd'it _ (inRange_off0 hi (by decide)),
      fun q hq ↦ hm'.kept_ro hwf q (hk0 q hq), fun q hq ↦ ?_⟩, (hm'.regs .r13 _ rfl).trans hLp,
      (hm'.regs .rbx _ rfl).trans e24, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [not_or] at hq
      obtain ⟨hqf, hqit, hqp⟩ := hq
      rw [hsame q (fun h ↦ hqf (.inr (.inr h))) hqp]
      exact hs0 q (by simp only [not_or]; exact ⟨hqf, hqit, id⟩)
    · have := hpw (o := 512) (v := .ptr 0 104) (by decide) (by decide)
      rwa [show (Sym.ptr 0 104).eval env = slot F 96 from fb_ofInt F 96 (by decide)] at this
    · exact hpw (o := 520) (v := .label setVtLabel) (by decide) (by decide)
    · have := hpw (o := 528) (v := .load 0 32 8) (by decide) (by decide)
      rwa [show (Sym.load 0 32 8).eval env = BitVec.ofNat 64 n from frame_load rfl rfl hfr.n,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_wordAt hfr.n)] at this
    · exact hpw (o := 128) (v := .lit 0) (by decide) (by decide)
    · exact wordAt_untouched hm' hb3 (o := poolWorkers) (by decide) (by decide)
        (hwP (by decide) (PoolAt.workers hpa).1)
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_24] at hc1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1
    omega
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_lock] at hc1; cases hc1

end

/-! ## The wake loop -/

/-- The futex wake's stack: `Sw` bytes below the return slot at `F - 8`, and the slot. -/
def wakeSt (F : BitVec 64) (Sw : Nat) : BitVec 64 → Prop :=
  InRange (F - 8#64 - BitVec.ofNat 64 Sw) (Sw + 8)

theorem wakeSt_low {S Sw : Nat} {F q : BitVec 64} (hF : FrameFit S F) (hsw : Sw ≤ S) (h : wakeSt F Sw q) :
    low F S q := by
  have h1 := hF.fb
  have h2 := hF.lowBase
  have h3 := hF.hi
  have h4 := hF.lo
  have h5 := F.isLt
  have e : (F - 8#64 - BitVec.ofNat 64 Sw).toNat = F.toNat - 8 - Sw := by
    have hsw : Sw % 2 ^ 64 = Sw := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub, h1, BitVec.toNat_ofNat, hsw]; omega
  unfold wakeSt at h
  unfold low
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e] at h
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), h2]
  omega

/-- The return slot's bytes are the wake's stack. -/
theorem ret_wakeSt {S Sw : Nat} {F q : BitVec 64} (hF : FrameFit S F) (hsw : Sw ≤ S)
    (hq : InRange (F - 8#64) 176 q) (h8 : (q - (F - 8#64)).toNat < 8) : wakeSt F Sw q := by
  have h1 := hF.fb
  have h3 := hF.hi
  have h4 := hF.lo
  have h5 := F.isLt
  have e : (F - 8#64 - BitVec.ofNat 64 Sw).toNat = F.toNat - 8 - Sw := by
    have hsw : Sw % 2 ^ 64 = Sw := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub, h1, BitVec.toNat_ofNat, hsw]; omega
  have hq' := hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq'
  unfold InRange at hq
  unfold wakeSt
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e]
  rw [BitVec.toNat_sub, h1] at h8
  omega

theorem and32_self_apply {v : Nat} (hv : v < 2 ^ 32) :
    BinOp.apply .and .W32 (BitVec.ofNat 64 v) (BitVec.ofNat 64 v) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, BitVec.toNat_setWidth,
    BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits, Nat.and_self]
  omega

section
variable [Kraken.Labels]

/-- What the wake loop takes, its start's memory `d1`: the frame's place, the futex wake's stack within
`S`; the pool's array and parker words (`WakeOk`) mapped and apart from the frame; `24 T` a word. -/
structure WCtx (S Sw : Nat) (F p wp : BitVec 64) (T : Nat) (d1 : DataMem) : Prop where
  frame : FrameFit S F
  sw : Sw ≤ S
  wake : WakeOk p wp T d1
  arrMapped : Mapped d1 wp (workerBytes * T)
  lowMapped : ∀ q, low F S q → (d1.get? q).isSome
  arrLow : ∀ q, InRange wp (workerBytes * T) q → ¬ low F S q
  parkLow : ∀ i < T, WordAt d1 (onceAddr wp i) 4 0 → ∀ j < 4, ¬ low F S (parkerOf d1 wp i + BitVec.ofNat 64 j)
  parkMapped : ∀ i < T, WordAt d1 (onceAddr wp i) 4 0 → Mapped d1 (parkerOf d1 wp i) 4
  t24 : 24 * T < 2 ^ 64

end

section
variable [Host]

/-- Worker `t + 1`'s head (`.LBB507_291`, directive 11), R12 `24 t`: memory woken from `d1`. -/
def WHead (kw : Nat) (F p wp : BitVec 64) (T Sw t : Nat) (d1 : DataMem) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (kw + 11) ∧ t + 1 < T ∧ reg st.data .rsp = F ∧ st.data.df = false ∧
    reg st.data .r12 = BitVec.ofNat 64 (24 * t) ∧ reg st.data .rbx = BitVec.ofNat 64 (24 * (T - 1)) ∧
    reg st.data .r14 = wp ∧ reg st.data .r13 = p ∧ reg st.data .r15 = (Kraken.label! "syscall").toBitVec ∧
    Woken wp T (wakeSt F Sw) d1 st.data.dmem

/-- Worker `t + 1` parked and started (directive 18). -/
def WPark (kw : Nat) (F p wp : BitVec 64) (T Sw t : Nat) (d1 : DataMem) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (kw + 18) ∧ t + 1 < T ∧ reg st.data .rsp = F ∧ st.data.df = false ∧
    reg st.data .r12 = BitVec.ofNat 64 (24 * t) ∧ reg st.data .rbx = BitVec.ofNat 64 (24 * (T - 1)) ∧
    reg st.data .r14 = wp ∧ reg st.data .r13 = p ∧ reg st.data .r15 = (Kraken.label! "syscall").toBitVec ∧
    Woken wp T (wakeSt F Sw) d1 st.data.dmem ∧ WordAt st.data.dmem (onceAddr wp (t + 1)) 4 0

/-- The workers woken, at `drain`'s call (`.LBB507_264`). -/
def WDone (F p wp : BitVec 64) (T Sw : Nat) (d1 : DataMem) (st : MachineState) : Prop :=
  st.pc = Kraken.label! ".LRowSetAppend_264" ∧ reg st.data .rsp = F ∧ st.data.df = false ∧
    reg st.data .r13 = p ∧ Woken wp T (wakeSt F Sw) d1 st.data.dmem

end

section
variable [Kraken.Labels]

theorem r12_next {env : Env} {t : Nat} (h : env.regs .r12 = BitVec.ofNat 64 (24 * t)) :
    (Sym.bin .add .W64 (.lit 24) (.reg .r12)).eval env = BitVec.ofNat 64 (24 * (t + 1)) := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (env.regs .r12) = _
  rw [h, add_ofNat_apply]
  congr 1
  omega

theorem end_eval {env : Env} {t T : Nat} (h24 : 24 * T < 2 ^ 64) (ht : t + 1 < T)
    (hrbx : env.regs .rbx = BitVec.ofNat 64 (24 * (T - 1))) (hr12 : env.regs .r12 = BitVec.ofNat 64 (24 * t)) :
    (SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 24) (.reg .r12))).eval env = decide (t + 2 = T) := by
  show CmpOp.apply .eq .W64 (env.regs .rbx) ((Sym.bin .add .W64 (.lit 24) (.reg .r12)).eval env) = _
  rw [r12_next hr12, hrbx, eq_apply (by omega) (by omega)]
  simp only [decide_eq_decide]
  omega

end

section
variable [Host]

/-- **The wake loop's setup** (`.LBB507_289`): the workers' array, `syscall`'s address, to worker 1. -/
theorem wake0 {kw : Nat} (hp : Placed wakeSeg kw) {S Sw : Nat} {F it : BitVec 64} {n C : Nat}
    {dp p wp : BitVec 64} {T : Nat} {d0 : DataMem} {st : MachineState}
    (h : PWake0 F it n C dp p wp T d0 st) (hc : WCtx S Sw F p wp T st.data.dmem)
    (hpool : Mapped st.data.dmem p poolBytes ∧ NoWrap p poolBytes)
    (hgot : WordAt st.data.dmem (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec.toNat ∧
      NoWrap (gotAddr "syscall") 8) :
    Eventually (step1 Host.exe) (WHead kw F p wp T Sw 0 st.data.dmem) st := by
  obtain ⟨hpc, hT2, ⟨hrsp, hdf, -⟩, hr13, hrbx, -, hw576⟩ := h
  let env : Env := { Env.ofMachine st.data [(p, poolBytes), (gotAddr "syscall", 8)] with roRegions := [0, 1] }
  have hwf : env.WFRo := Env.wf_of_ro (env := env) ⟨hpool, ⟨hgot.1.1, hgot.2⟩, trivial⟩
    fun r r' b b' m m' hr hne h1 ↦ by
      have : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
  have hm0 : Match env wake0S st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    show reg st.data .r13 = p + BitVec.ofInt 64 0
    rw [hr13, add_ofInt_zero]
  have hpc0 : st.pc = Host.addrOf (kw + 0) := hpc.trans (hp.label (j := 0) rfl)
  refine walk_then hp wWake0 hwf ⟨trivial, trivial⟩ hpc0 hm0 ⟨?_, trivial⟩
  rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
  have hd : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
  refine .done _ ⟨hpc', by omega, (hm'.regs .rsp _ rfl).trans hrsp, hm'.df.trans hdf,
    hm'.regs .r12 _ rfl, ?_, ?_, (hm'.regs .r13 _ rfl).trans (by show p + BitVec.ofInt 64 0 = p; rw [add_ofInt_zero]),
    ?_, by rw [hd]; exact Woken.refl _ _ _ _⟩
  · refine (hm'.regs .rbx _ rfl).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (reg st.data .rbx) = _
    rw [hrbx, add_apply]
    have := hc.t24
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · refine (hm'.regs .r14 _ rfl).trans ?_
    show env.load 0 576 8 = wp
    rw [eval_load (v := wp.toNat) hw576, ofNat_toNat']
  · refine (hm'.regs .r15 _ rfl).trans ?_
    show env.load 1 0 8 = _
    rw [eval_load (v := (Kraken.label! "syscall").toBitVec.toNat)
      (by show WordAt st.data.dmem (gotAddr "syscall" + BitVec.ofNat 64 0) 8 _; rw [add_ofNat_zero]; exact hgot.1),
      ofNat_toNat']

end

/-- Worker `j`'s address. -/
abbrev wAddr (wp : BitVec 64) (j : Nat) : BitVec 64 := wp + BitVec.ofNat 64 (workerBytes * j)

theorem wAddr_inRange {wp : BitVec 64} {T j : Nat} (hj : j < T) {i : Nat} (hi : i < 24) :
    InRange wp (workerBytes * T) (wAddr wp j + BitVec.ofNat 64 i) := by
  have := worker_inRange (wp := wp) hj (o := 0) (i := i) (by unfold workerBytes; omega)
  rwa [Nat.add_zero] at this

theorem wAddr_alias {wp : BitVec 64} {t : Nat} :
    wp + BitVec.ofNat 64 (24 * t) = wAddr wp (t + 1) + BitVec.ofInt 64 (-24) := by
  rw [wAddr, show workerBytes * (t + 1) = 24 * t + 24 by unfold workerBytes; omega, BitVec.ofNat_add,
    BitVec.add_assoc, BitVec.add_assoc, show BitVec.ofNat 64 24 + BitVec.ofInt 64 (-24) = 0#64 by decide,
    BitVec.add_zero]

theorem wAddr_noWrap {wp : BitVec 64} {T j : Nat} (hj : j < T) (hw : NoWrap wp (workerBytes * T)) :
    NoWrap (wAddr wp j) 24 := by
  unfold NoWrap at *
  have : workerBytes * (j + 1) ≤ workerBytes * T := Nat.mul_le_mul_left _ hj
  rw [Nat.mul_succ] at this
  rw [wAddr, toNat_add_ofNat _ _ (by unfold workerBytes at *; omega)]
  unfold workerBytes at *
  omega

section
variable [Host]

/-- **Worker `t + 1`'s head**: not parked or not started, to the next worker or past the last;
parked and started, to its wake. -/
theorem wake_head {kw : Nat} (hp : Placed wakeSeg kw) {S Sw : Nat} {F p wp : BitVec 64} {T t : Nat}
    {d1 : DataMem} (hc : WCtx S Sw F p wp T d1) {st : MachineState} (h : WHead kw F p wp T Sw t d1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ WHead kw F p wp T Sw (t + 1) d1 st' ∨
      WPark kw F p wp T Sw t d1 st' ∨ WDone F p wp T Sw d1 st') st := by
  obtain ⟨hpc, ht, hrsp, hdf, hr12, hrbx, hr14, hr13, hr15, hwk⟩ := h
  have hst : ∀ q, wakeSt F Sw q → ¬ InRange wp (workerBytes * T) q := fun q hq hin ↦
    hc.arrLow q hin (wakeSt_low hc.frame hc.sw hq)
  have harr := hwk.array hc.wake hst
  have hbm : Mapped st.data.dmem (wAddr wp (t + 1)) 24 := fun i hi ↦ by
    rw [harr _ (wAddr_inRange ht hi), wAddr, add_ofNat_add_ofNat]
    have := hc.arrMapped (workerBytes * (t + 1) + i) (by
      have : workerBytes * (t + 1 + 1) ≤ workerBytes * T := Nat.mul_le_mul_left _ ht
      rw [Nat.mul_succ] at this; unfold workerBytes at *; omega)
    exact this
  let env : Env := { Env.ofMachine st.data [(wAddr wp (t + 1), 24)] with roRegions := [0] }
  have hwf : env.WFRo := Env.wf_of_ro (env := env) ⟨⟨hbm, wAddr_noWrap ht hc.wake.array⟩, trivial⟩
    fun r r' b b' m m' hr hne h1 ↦ by
      have : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
  have hm0 : Match env wakeS st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    show BinOp.apply .add .W64 (reg st.data .r14) (reg st.data .r12) = wAddr wp (t + 1) + BitVec.ofInt 64 (-24)
    rw [hr14, hr12, add_apply, wAddr_alias]
  have c_end := end_eval (env := env) hc.t24 ht hrbx hr12
  have done : ∀ {S' : SState} {d : MachineState}, Match env S' d.data → S'.mem = [] →
      d.pc = Kraken.label! ".LRowSetAppend_264" → S'.reg .rsp = some (.reg .rsp) →
      S'.reg .r13 = some (.reg .r13) → WDone F p wp T Sw d1 d := fun hm hmem hpc' hs hs13 ↦ ⟨hpc',
        (hm.regs .rsp _ hs).trans hrsp, hm.df.trans hdf, (hm.regs .r13 _ hs13).trans hr13,
        by rw [hm.dmem_eq_ro hwf hmem]; exact hwk⟩
  refine walk_then hp wWake hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨hm', -, hpc'⟩
    exact .done _ (.inr (.inr (done hm' rfl hpc' rfl rfl)))
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_end] at hc1
    have := of_decide_eq_false hc1
    exact .done _ (.inl ⟨hpc', by omega, (hm'.regs .rsp _ rfl).trans hrsp, hm'.df.trans hdf,
      (hm'.regs .r12 _ rfl).trans (r12_next hr12), (hm'.regs .rbx _ rfl).trans hrbx,
      (hm'.regs .r14 _ rfl).trans hr14, (hm'.regs .r13 _ rfl).trans hr13, (hm'.regs .r15 _ rfl).trans hr15,
      by rw [hm'.dmem_eq_ro hwf rfl]; exact hwk⟩)
  · rintro st' ⟨hm', -, hpc'⟩
    exact .done _ (.inr (.inr (done hm' rfl hpc' rfl rfl)))
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_end] at hc1
    have := of_decide_eq_false hc1
    exact .done _ (.inl ⟨hpc', by omega, (hm'.regs .rsp _ rfl).trans hrsp, hm'.df.trans hdf,
      (hm'.regs .r12 _ rfl).trans (r12_next hr12), (hm'.regs .rbx _ rfl).trans hrbx,
      (hm'.regs .r14 _ rfl).trans hr14, (hm'.regs .r13 _ rfl).trans hr13, (hm'.regs .r15 _ rfl).trans hr15,
      by rw [hm'.dmem_eq_ro hwf rfl]; exact hwk⟩)
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    have hd : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    -- The worker's `Once` word is `0`.
    set w := wordOf st.data.dmem (wAddr wp (t + 1) + BitVec.ofNat 64 8) 4 with hw
    have hw32 : w < 2 ^ 32 := wordOf_lt' _ _ 4
    have hL : env.load 0 8 4 = BitVec.ofNat 64 w := load_eq_wordOf' env 0 8 4
    have hc1' : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 0 8 4) (env.load 0 8 4))
        (BitVec.ofNat 64 0)) = false := hc1
    rw [hL, and32_self_apply hw32, eq32_apply hw32 (by decide)] at hc1'
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1'
    have honce : WordAt st.data.dmem (onceAddr wp (t + 1)) 4 0 := by
      have e : onceAddr wp (t + 1) = wAddr wp (t + 1) + BitVec.ofNat 64 8 := by
        rw [wAddr, add_ofNat_add_ofNat]; rfl
      rw [e]
      exact ⟨fun i hi ↦ by rw [add_ofNat_add_ofNat]; exact hbm _ (by omega), hc1'⟩
    exact .done _ (.inr (.inl ⟨hpc', ht, (hm'.regs .rsp _ rfl).trans hrsp, hm'.df.trans hdf,
      (hm'.regs .r12 _ rfl).trans hr12, (hm'.regs .rbx _ rfl).trans hrbx,
      (hm'.regs .r14 _ rfl).trans hr14, (hm'.regs .r13 _ rfl).trans hr13, (hm'.regs .r15 _ rfl).trans hr15,
      by rw [hd]; exact hwk, by rw [hd]; exact honce⟩))

end

section
variable [Host]

/-- **A parked started worker's wake**: its parker word exchanged with `1` and, where it was `-1`, a
futex wake (`FutexWakeSpec`); to the next worker or past the last. -/
theorem wake_park {kw : Nat} (hp : Placed wakeSeg kw) {S Sw : Nat} {F p wp : BitVec 64} {T t : Nat}
    {d1 : DataMem} (hc : WCtx S Sw F p wp T d1) (hwake : FutexWakeSpec Sw) {st : MachineState}
    (h : WPark kw F p wp T Sw t d1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ WHead kw F p wp T Sw (t + 1) d1 st' ∨
      WDone F p wp T Sw d1 st') st := by
  obtain ⟨hpc, ht, hrsp, hdf, hr12, hrbx, hr14, hr13, hr15, hwk, honce⟩ := h
  have hF := hc.frame
  have hst : ∀ q, wakeSt F Sw q → ¬ InRange wp (workerBytes * T) q := fun q hq hin ↦
    hc.arrLow q hin (wakeSt_low hc.frame hc.sw hq)
  have harr := hwk.array hc.wake hst
  have honce1 : WordAt d1 (onceAddr wp (t + 1)) 4 0 := once_congr ht (fun q hq ↦ (harr q hq).symm) honce
  have hpk : parkerOf st.data.dmem wp (t + 1) = parkerOf d1 wp (t + 1) := parkerOf_congr ht harr
  obtain ⟨hpkNw, hpkA⟩ := hc.wake.parker (t + 1) ht honce1
  have hpkLow := hc.parkLow (t + 1) ht honce1
  have hpkMap := hc.parkMapped (t + 1) ht honce1
  rw [← hpk] at hpkNw hpkA hpkLow hpkMap
  set pk := parkerOf st.data.dmem wp (t + 1) with hpkdef
  have hbm : Mapped st.data.dmem (wAddr wp (t + 1)) 24 := fun i hi ↦ by
    rw [harr _ (wAddr_inRange ht hi), wAddr, add_ofNat_add_ofNat]
    have := hc.arrMapped (workerBytes * (t + 1) + i) (by
      have : workerBytes * (t + 1 + 1) ≤ workerBytes * T := Nat.mul_le_mul_left _ ht
      rw [Nat.mul_succ] at this; unfold workerBytes at *; omega)
    exact this
  let env : Env := { Env.ofMachine st.data [(F - 8#64, 176), (wAddr wp (t + 1), 24), (pk, 4)] (fun _ ↦ 0)
    (Host.addrOf (kw + 30)).toBitVec with roRegions := [1] }
  have h01 : Apart (F - 8#64) 176 (wAddr wp (t + 1)) 24 :=
    hF.apart (by decide) fun i hi hl ↦ hc.arrLow _ (wAddr_inRange ht hi) hl
  have h02 : Apart (F - 8#64) 176 pk 4 := hF.apart (by decide) fun i hi hl ↦ hpkLow i hi hl
  have h21 : Apart pk 4 (wAddr wp (t + 1)) 24 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ by
      have := (hpkA ((wAddr wp (t + 1) + BitVec.ofNat 64 i) - pk).toNat hin).2
      rw [addr_of_sub'] at this
      exact this (wAddr_inRange ht hi)
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ hwk.1 _ (hc.lowMapped _ (hF.frame_low hi)), hF.noWrap⟩,
      ⟨hbm, wAddr_noWrap ht hc.wake.array⟩, ⟨fun i hi ↦ hwk.1 _ (hpkMap i hi), hpkNw⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr02 : r = 0 ∨ r = 2 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr02 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact h01
      · exact h02
    · rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm h02
      · exact h21
  have hm0 : Match env parkS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show BinOp.apply .add .W64 (reg st.data .r14) (reg st.data .r12) =
        wAddr wp (t + 1) + BitVec.ofInt 64 (-24)
      rw [hr14, hr12, add_apply, wAddr_alias]
    · show env.load 1 0 8 = pk + BitVec.ofInt 64 (-40)
      rw [load_eq_wordOf']
      show BitVec.ofNat 64 (wordOf st.data.dmem (wAddr wp (t + 1) + BitVec.ofNat 64 0) 8) =
        parkerOf st.data.dmem wp (t + 1) + BitVec.ofInt 64 (-40)
      rw [add_ofNat_zero]
      unfold parkerOf
      rw [BitVec.add_assoc, show BitVec.ofNat 64 threadParker + BitVec.ofInt 64 (-40) = 0#64 by decide,
        BitVec.add_zero]
  have c_end := end_eval (env := env) hc.t24 ht hrbx hr12
  -- The exchange: the parker word written, nothing else.
  have xchg : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [2] S' = true →
      Woken wp T (wakeSt F Sw) d1 d.dmem := fun hm hwi ↦
    Woken.step hwk hc.wake hst ht honce (hm.kept_ro hwf) fun q hq ↦
      get?_of_unwritten hm hwf hwi fun r hr b sz hb hin ↦ by
        rw [List.mem_singleton] at hr; subst hr; cases hb; exact hq (.inl hin)
  refine walk_then hp wPark hwf ⟨trivial, trivial, rfl, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · rintro st' ⟨hm', -, hpc'⟩
    exact .done _ (.inr ⟨hpc', (hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hdf,
      (hm'.regs .r13 _ rfl).trans hr13, xchg hm' (by decide)⟩)
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_end] at hc1
    have := of_decide_eq_false hc1
    exact .done _ (.inl ⟨hpc', by omega, (hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hdf,
      (hm'.regs .r12 _ rfl).trans (r12_next hr12), (hm'.regs .rbx _ rfl).trans hrbx,
      (hm'.regs .r14 _ rfl).trans hr14, (hm'.regs .r13 _ rfl).trans hr13, (hm'.regs .r15 _ rfl).trans hr15,
      xchg hm' (by decide)⟩)
  · -- The futex wake.
    rintro ⟨dm, pcm⟩ ⟨hm', -, hpc'⟩
    have hwi : writesIn [0, 2] wPark.S1 = true := by decide
    have hfw : keepsOff 0 176 [(0, 8)] wPark.S1.mem = true := by decide
    have hwm : Woken wp T (wakeSt F Sw) d1 dm.dmem :=
      Woken.step hwk hc.wake hst ht honce (hm'.kept_ro hwf) fun q hq ↦
        frame_same hm' hwf rfl (rs := [2]) hwi (P := fun i ↦ i < 8)
          (fun i hi hP ↦ keepsOff_none hfw hi (by
            simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ab rfl; simp only at *; omega))
          (fun hin hP ↦ hq (.inr (ret_wakeSt hF hc.sw hin hP)))
          (fun r hr b sz hb hin ↦ by
            rw [List.mem_singleton] at hr; subst hr; cases hb; exact hq (.inl hin))
    have hrspm : rspOf dm = F - 8#64 := (hm'.regs .rsp (.ptr 0 0) rfl).trans (add_ofInt_zero _)
    have ht15 : Int64.ofBitVec ((Sym.reg .r15).eval env) = Kraken.label! "syscall" := by
      show Int64.ofBitVec (reg st.data .r15) = _
      rw [hr15]
      rfl
    have hfb := hF.fb
    have hlo := hF.lo
    have hhi := hF.hi
    have hsw := hc.sw
    have hstk : StackOk dm Sw := by
      refine ⟨by rw [hrspm, hfb]; omega, by rw [hrspm, hfb]; omega, fun i hi ↦ ?_⟩
      rw [hrspm]
      exact hwm.1 _ (hc.lowMapped _ (wakeSt_low hF hc.sw (inRange_off0 hi (by have := F.isLt; omega))))
    have hrdi : (reg dm .rdi).toNat = 202 := by rw [show reg dm .rdi = _ from hm'.regs .rdi _ rfl]; rfl
    have hrdx : (reg dm .rdx).toNat = 129 := by rw [show reg dm .rdx = _ from hm'.regs .rdx _ rfl]; rfl
    refine callAt_leaf (env := env) hpc' (l := "syscall") ht15 hwake
      ⟨⟨hstk, hrdi, .inr hrdx⟩, hm'.df.trans hdf⟩ fun st2 hpc2 hrsp2 hq ↦ ?_
    obtain ⟨⟨hso, hsv⟩, hdf2⟩ := hq
    have hw2 : Woken wp T (wakeSt F Sw) d1 st2.data.dmem := hwm.of_st hsv.2 fun q hq' ↦ hso q fun hs ↦ hq' (by
      unfold scratch at hs
      rw [hrspm] at hs
      unfold wakeSt InRange at *
      omega)
    have hk : ∀ r, calleeSaved r = true → reg st2.data r = reg st.data r := fun r hr ↦
      (hsv.1 r hr).trans (hm'.regs r (.reg r) (by revert hr; cases r <;> decide))
    have hrsp2' : reg st2.data .rsp = F := by
      show rspOf st2.data = F
      rw [hrsp2, hrspm, BitVec.sub_add_cancel]
    let env2 : Env := Env.ofMachine st2.data []
    have c_end2 := end_eval (env := env2) hc.t24 ht ((hk .rbx rfl).trans hrbx) ((hk .r12 rfl).trans hr12)
    refine walk_then hp wWoke (Env.wf_nil st2.data).toWFRo ⟨trivial, trivial, trivial⟩ hpc2 (match_nil st2.data)
      ⟨?_, ?_, trivial⟩
    · rintro st3 ⟨hm3, -, hpc3⟩
      have hd3 := hm3.dmem_eq_ro (Env.wf_nil st2.data).toWFRo rfl
      exact .done _ (.inr ⟨hpc3, (hm3.regs .rsp _ rfl).trans hrsp2', hm3.df.trans hdf2,
        (hm3.regs .r13 _ rfl).trans ((hk .r13 rfl).trans hr13), by rw [hd3]; exact hw2⟩)
    · rintro ⟨d3, pc3⟩ ⟨hm3, ⟨hc1, -⟩, hpc3⟩
      rw [c_end2] at hc1
      have := of_decide_eq_false hc1
      have hd3 := hm3.dmem_eq_ro (Env.wf_nil st2.data).toWFRo rfl
      exact .done _ (.inl ⟨hpc3, by omega, (hm3.regs .rsp _ rfl).trans hrsp2', hm3.df.trans hdf2,
        (hm3.regs .r12 _ rfl).trans (r12_next ((hk .r12 rfl).trans hr12)),
        (hm3.regs .rbx _ rfl).trans ((hk .rbx rfl).trans hrbx),
        (hm3.regs .r14 _ rfl).trans ((hk .r14 rfl).trans hr14),
        (hm3.regs .r13 _ rfl).trans ((hk .r13 rfl).trans hr13),
        (hm3.regs .r15 _ rfl).trans ((hk .r15 rfl).trans hr15), by rw [hd3]; exact hw2⟩)

/-- **The wake loop**, from worker `t + 1`: past the last worker, at `drain`'s call. -/
theorem wake_loop {kw : Nat} (hp : Placed wakeSeg kw) {S Sw : Nat} {F p wp : BitVec 64} {T : Nat}
    {d1 : DataMem} (hc : WCtx S Sw F p wp T d1) (hwake : FutexWakeSpec Sw) :
    ∀ m t, T - t = m → ∀ st, WHead kw F p wp T Sw t d1 st →
      Eventually (step1 Host.exe) (WDone F p wp T Sw d1) st := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t hm st h
    have ht := h.2.1
    refine Eventually.bind (wake_head hp hc h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1 | h1
    · exact ih _ (by omega) (t + 1) rfl st1 h1
    · refine Eventually.bind (wake_park hp hc hwake h1) fun st2 h2 ↦ ?_
      rcases h2 with h2 | h2
      · exact ih _ (by omega) (t + 1) rfl st2 h2
      · exact .done _ h2
    · exact .done _ h1

end

/-! ## `drain`'s call -/

section
variable [Kraken.Labels]

/-- What the publication writes, from the job's memory `d0`: the frame's words, `IN_TASK`, the
`Pool`, the started workers' parker words, the futex wake's stack and the return slot. -/
def pubW (F : BitVec 64) (Sw : Nat) (it p wp : BitVec 64) (T : Nat) (d0 : DataMem) (q : BitVec 64) : Prop :=
  frameW F q ∨ InRange it 1 q ∨ InRange p poolBytes q ∨ Parkers wp T d0 q ∨ wakeSt F Sw q

end

/-- Two runs of bytes apart share no byte. -/
theorem not_inRange_of_apart {a b q : BitVec 64} {n m : Nat} (h : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hq : InRange b m q) : ¬ InRange a n q := fun hq' ↦ by
  unfold NoWrap at ha hb
  rw [ProverX64V3Clmul.Runtime.inRange_iff ha] at hq'
  rw [ProverX64V3Clmul.Runtime.inRange_iff hb] at hq
  unfold Apart at h
  omega

/-- The frame's words are above the futex wake's stack. -/
theorem slot_not_wakeSt {S Sw : Nat} {F : BitVec 64} (hF : FrameFit S F) (hsw : Sw ≤ S) {o i : Nat}
    (hoi : o + i < 168) : ¬ wakeSt F Sw (slot F o + BitVec.ofNat 64 i) := by
  have h1 := hF.fb
  have h3 := hF.hi
  have h4 := hF.lo
  have h5 := F.isLt
  have e : (F - 8#64 - BitVec.ofNat 64 Sw).toNat = F.toNat - 8 - Sw := by
    have hsw : Sw % 2 ^ 64 = Sw := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub, h1, BitVec.toNat_ofNat, hsw]; omega
  have e2 : (slot F o + BitVec.ofNat 64 i).toNat = F.toNat + (o + i) := by
    unfold slot; rw [add_ofNat_add_ofNat, toNat_add_ofNat _ _ (by omega)]
  unfold wakeSt
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e, e2]
  omega

section
variable [Host]

/-- **At `drain`'s call**, `drain(p)`: the return address directive 68, RSP the return slot, `drain`'s
precondition for the `SET` job of `n` tasks (environment `F + 96`) with the counter at `0`, the
runtime's state, the frame's words, `IN_TASK` set; memory kept, changed only in `pubW`. -/
def PCall (k Sd : Nat) (rt : Runtime) (σ : RtState) (F it cell : BitVec 64) (n C : Nat) (dp p wp : BitVec 64)
    (T w0 Sw : Nat) (d0 : DataMem) (st : MachineState) : Prop :=
  st.pc = Kraken.label! drainLabel ∧ retOf st.data = Host.addrOf (k + 68) ∧ reg st.data .rsp = F - 8#64 ∧
    reg st.data .rdi = p ∧ DrainPre Sd T (appendJob .srow (slot F 96) setVt n) cell 0 w0 st.data ∧
    RtAt rt σ st.data.dmem ∧ PFrame F n C dp st.data.dmem ∧ WordAt st.data.dmem it 1 1 ∧
    Kept d0 st.data.dmem ∧ SameOutside d0 st.data.dmem (pubW F Sw it p wp T d0)

/-- The wake loop's context from the job's hypotheses, at the wake loop's start `m1`. -/
theorem wctx_of {rt : Runtime} {S Sw Sd : Nat} {F it cell : BitVec 64} {T w0 : Nat} {σ : RtState}
    {n C : Nat} {dp p wp : BitVec 64} {d0 : DataMem} (hy : PHyp rt S Sw Sd F it cell T w0 σ d0)
    (hpp : PPool S F it cell p wp T σ d0) {m1 : MachineData}
    (hpa : PAt F it n C dp d0 (InRange p poolBytes) m1) :
    (∀ q, InRange wp (workerBytes * T) q → m1.dmem.get? q = d0.get? q) ∧ WCtx S Sw F p wp T m1.dmem := by
  have hF := hy.frame
  have hpool := hpp.pre.pool
  have harrM := (PoolAt.array hpool)
  have hpb := PoolAt.bytes hpool
  have harr : ∀ q, InRange wp (workerBytes * T) q → m1.dmem.get? q = d0.get? q := fun q hq ↦
    hpa.2.2.2.2.2 q fun h ↦ by
      have hpm : PoolMem p wp T d0 q := .inr (.inl hq)
      rcases h with h | h | h
      · exact hpp.lowPool q hpm (frameW_low hF h)
      · exact hpp.pre.itApart (eq_of_inRange_one h ▸ hpm)
      · exact not_inRange_of_apart hpp.pre.workers hpb.2 harrM.2 hq h
  have hwake := hpp.pre.wakeOk.of_agree harr
  refine ⟨harr, hF, hy.sw, hwake, fun i hi ↦ hpa.2.2.2.2.1 _ (harrM.1 i hi),
    fun q hq ↦ hpa.2.2.2.2.1 _ (hy.lowOk q hq).1, fun q hq hl ↦ hpp.lowPool q (.inr (.inl hq)) hl,
    fun i hi ho j hj hl ↦ ?_, fun i hi ho j hj ↦ ?_, mul24_lt (by have := harrM.2; unfold NoWrap workerBytes at this; omega)⟩
  · have ho0 := once_congr hi (fun q hq ↦ (harr q hq).symm) ho
    rw [parkerOf_congr hi harr] at hl
    exact hpp.lowPool _ (.inr (.inr ⟨i, hi, ho0, inRange_off0 hj (by decide)⟩)) hl
  · have ho0 := once_congr hi (fun q hq ↦ (harr q hq).symm) ho
    rw [parkerOf_congr hi harr]
    exact hpa.2.2.2.2.1 _ (PoolAt.parkerMapped hpool hi ho0 j hj)

/-- **`drain`'s call** (`.LBB507_264`): after the wake loop, `drain(p)`, its precondition met. -/
theorem pub_call {k : Nat} (hp : Placed pubSeg k) {rt : Runtime} {S Sw Sd : Nat}
    {F it cell : BitVec 64} {T w0 : Nat} {σ : RtState} {n C : Nat} {dp p wp : BitVec 64}
    {d0 : DataMem} (hy : PHyp rt S Sw Sd F it cell T w0 σ d0) (hpp : PPool S F it cell p wp T σ d0)
    {m1 : MachineData} (hpa : PAt F it n C dp d0 (InRange p poolBytes) m1) (hj : PJob p (slot F 96) n m1.dmem)
    {st : MachineState} (h : WDone F p wp T Sw m1.dmem st) :
    Eventually (step1 Host.exe) (PCall k Sd rt σ F it cell n C dp p wp T w0 Sw d0) st := by
  obtain ⟨harr, hc⟩ := wctx_of (Sw := Sw) hy hpp hpa
  obtain ⟨hpc, hrsp, hdf, hr13, hwk⟩ := h
  obtain ⟨-, -, hfr, hit1, hk01, hs01⟩ := hpa
  have hF := hy.frame
  have hpub := hy.pub
  have hpre := hpp.pre
  have hpool := hpre.pool
  have hpb := PoolAt.bytes hpool
  have hst : ∀ q, wakeSt F Sw q → low F S q := fun q hq ↦ wakeSt_low hF hy.sw hq
  have hPlow : ∀ q, InRange p poolBytes q → ¬ low F S q := fun q hq ↦ hpp.lowPool q (.inl hq)
  -- A started worker's parker word in `m1` is one in `d0`.
  have hpk : ∀ q, Parkers wp T m1.dmem q → Parkers wp T d0 q := fun q ⟨i, hi, ho, hin⟩ ↦
    ⟨i, hi, once_congr hi (fun q hq ↦ (harr q hq).symm) ho, by rwa [parkerOf_congr hi harr] at hin⟩
  set d2 := st.data.dmem
  let env : Env := Env.ofMachine st.data [(F - 8#64, 176)] (fun _ ↦ 0) (Host.addrOf (k + 68)).toBitVec
  have hfm : Mapped d2 (F - 8#64) 176 := fun i hi ↦ hwk.1 _ (hk01 _ (hy.lowOk _ (hF.frame_low hi)).1)
  have hwf : env.WF := Env.wf_of ⟨⟨hfm, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env frS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have hpc0 : st.pc = Host.addrOf (k + 63) := hpc.trans (hp.label (j := 63) rfl)
  refine walk_then hp wCall hwf.toWFRo ⟨rfl, trivial⟩ hpc0 hm0 ⟨?_, trivial⟩
  rintro ⟨d3, pc3⟩ ⟨hm', -, hpc3, hret3⟩
  have hfw : keepsOff 0 176 [(0, 8)] wCall.S0.mem = true := by decide
  -- The call's push wrote the return slot only.
  have h23 : ∀ q, ¬ wakeSt F Sw q → d3.dmem.get? q = d2.get? q := fun q hq ↦
    frame_same hm' hwf.toWFRo rfl (rs := []) (by decide) (P := fun i ↦ i < 8)
      (fun i hi hP ↦ keepsOff_none hfw hi (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ab rfl; simp only at *; omega))
      (fun hin hP ↦ hq (ret_wakeSt hF hy.sw hin hP)) (fun r hr ↦ by cases hr)
  have hkeep : ∀ q, ¬ pubW F Sw it p wp T d0 q → d3.dmem.get? q = d0.get? q := fun q hq ↦ by
    simp only [pubW, not_or] at hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := hq
    rw [h23 q h5, hwk.2 q fun h ↦ h.elim (fun h ↦ h4 (hpk q h)) h5]
    exact hs01 q fun h ↦ h.elim h1 fun h ↦ h.elim h2 h3
  have hk03 : Kept d0 d3.dmem := fun q hq ↦ hm'.kept hwf q (hwk.1 q (hk01 q hq))
  -- What the publication writes is the frame's, `IN_TASK`'s, the pool's or the stack's.
  have hWlow : ∀ q, pubW F Sw it p wp T d0 q → low F S q ∨ InRange it 1 q ∨ PoolMem p wp T d0 q := by
    intro q hq
    rcases hq with h | h | h | h | h
    · exact .inl (frameW_low hF h)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inl (hst q h)
  have nW : ∀ q, ¬ low F S q → ¬ InRange it 1 q → ¬ PoolMem p wp T d0 q → ¬ pubW F Sw it p wp T d0 q :=
    fun q h1 h2 h3 hq ↦ (hWlow q hq).elim h1 fun h ↦ h.elim h2 h3
  have nWstat : ∀ q, Statics q → ¬ pubW F Sw it p wp T d0 q := fun q hq ↦
    nW q (fun hl ↦ hy.lowPub q hl (.inl hq)) (fun hi ↦ hpub.itStatics (eq_of_inRange_one hi ▸ hq))
      (fun hm ↦ hpre.statics q hm hq)
  have hrspm : rspOf d3 = F - 8#64 := (hm'.regs .rsp (.ptr 0 0) rfl).trans (add_ofInt_zero _)
  have hrdi : reg d3 .rdi = p := (hm'.regs .rdi _ rfl).trans hr13
  -- The `Pool`'s bytes are `m1`'s.
  have hP13 : ∀ q, InRange p poolBytes q → d3.dmem.get? q = m1.dmem.get? q := fun q hq ↦ by
    rw [h23 q fun h ↦ hPlow q hq (hst q h)]
    refine hwk.2 q fun h ↦ h.elim (fun h ↦ ?_) (fun h ↦ hPlow q hq (hst q h))
    obtain ⟨i, hi, ho, hin⟩ := hpk q h
    have := (hpre.parker i hi ho).2 (q - parkerOf d0 wp i).toNat hin
    rw [addr_of_sub'] at this
    exact this.1 hq
  have hPw : ∀ {o v : Nat}, o + 8 ≤ poolBytes → WordAt m1.dmem (p + BitVec.ofNat 64 o) 8 v →
      WordAt d3.dmem (p + BitVec.ofNat 64 o) 8 v := fun ho hw ↦ hw.of_agree fun i hi ↦
    hP13 _ (by rw [add_ofNat_add_ofNat]; exact inRange_off0 (by omega) (by decide))
  have hrng := hF.fb
  have hlo := hF.lo
  have hhi := hF.hi
  have hal := hy.align
  have hsd := hy.sd
  refine .done _ ⟨hpc3, hret3, hrspm, hrdi, ?_, ?_, ?_, ?_, hk03, hkeep⟩
  · -- `drain`'s precondition.
    show DrainPre Sd T _ cell 0 w0 d3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hpub.w0, hm'.df.trans hdf⟩
    · refine ⟨by rw [hrspm, hrng]; omega, by rw [hrspm, hrng]; omega, fun i hi ↦ ?_⟩
      rw [hrspm]
      exact hk03 _ (hy.lowOk _ (wakeSt_low hF hsd (inRange_off0 hi (by have := F.isLt; omega)))).1
    · rw [hrspm, hrng]; omega
    · exact TopologyAt.of_agree hpub.topo fun i hi ↦ hkeep _ (nWstat _ (.inl (inRange_off0 hi (by decide))))
    · rw [hrdi]; exact hpb.2
    · rw [hrdi]; exact hPw (by decide) hj.2.2.2
    · rw [hrdi]
      refine ⟨fun h0 ↦ ?_, hPw (by decide) hj.1, hPw (by decide) hj.2.1, hPw (by decide) hj.2.2.1,
        hy.vt.of_agree fun i hi ↦ hkeep _ (nW _ (hy.vtOff i hi).1 (hy.vtOff i hi).2 (hpp.vtPool i hi)), hy.vtNw⟩
      have h0' : slot F 96 = 0#64 := h0
      have := congrArg BitVec.toNat h0'
      rw [hF.slot_toNat (o := 96) (by omega)] at this
      simp at this
    · exact hpub.cellW.of_agree fun i hi ↦ hkeep _ (nW _
        (fun hl ↦ hy.lowPub _ hl (.inr (.inr (inRange_off0 hi (by decide)))))
        (fun hit ↦ hpub.itCell (eq_of_inRange_one hit ▸ inRange_off0 hi (by decide)))
        (hpre.cellApart i hi))
  · exact RtAt.of_same hy.rt hk03 hkeep
      (fun q hq ↦ (hWlow q hq).elim (fun hl ↦ (hy.lowOk q hl).2) fun h ↦ h.elim
        (fun hi ↦ eq_of_inRange_one hi ▸ hpub.itOwn) (hpre.own q))
      (fun l hl i hi hq ↦ (hWlow _ hq).elim (fun hl' ↦ hy.got l hl i hi hl') fun h ↦ h.elim
        (fun hit ↦ hpub.itGot l hl i hi (by
          rw [eq_of_inRange_one hit]; exact inRange_off0 (n := 1) (i := 0) (by decide) (by decide) |>
            fun h ↦ by rwa [add_ofNat_zero] at h)) (hpre.got l hl i hi))
  · refine hfr.of_agree fun o i hoi ↦ ?_
    have hnl : ¬ wakeSt F Sw (slot F o + BitVec.ofNat 64 i) := slot_not_wakeSt hF hy.sw (by omega)
    rw [h23 _ hnl]
    exact hwk.2 _ fun h ↦ h.elim (fun h ↦ hpp.lowPool _ (hpk _ h).poolMem (hF.slot_low (by omega))) hnl
  · refine hit1.of_agree fun i hi ↦ ?_
    have hit : InRange it 1 (it + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
    have hnl : ¬ low F S (it + BitVec.ofNat 64 i) := fun hl ↦ hy.lowPub _ hl (.inr (.inl hit))
    rw [h23 _ fun h ↦ hnl (hst _ h)]
    exact hwk.2 _ fun h ↦ h.elim (fun h ↦ hpre.itApart (eq_of_inRange_one hit ▸ (hpk _ h).poolMem))
      fun h ↦ hnl (hst _ h)

/-- **The job published** (the `SET` dispatch's, from `.LBB507_254`): with two tasks and two threads or
more, the job is in the pool, the workers woken, and `drain(p)` called with its precondition
(`PCall`); else to the inline path (`PInline`). -/
theorem pub_spec {k kw : Nat} (hp : Placed pubSeg k) (hpw : Placed wakeSeg kw) {rt : Runtime}
    {S Sw Sd : Nat} {F it cell : BitVec 64} {T w0 : Nat} {σ : RtState} {n C : Nat} {dp : BitVec 64}
    {d0 : DataMem} (hy : PHyp rt S Sw Sd F it cell T w0 σ d0)
    (hpool : 2 ≤ T → ∃ p wp, PPool S F it cell p wp T σ d0) (hwake : FutexWakeSpec Sw)
    {st : MachineState} (h : PStart k F it n C dp d0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ p wp, PCall k Sd rt σ F it cell n C dp p wp T w0 Sw d0 st') ∨
      PInline F it n C dp T d0 st') st := by
  refine Eventually.bind (pub_head hp hy h) fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1
  · obtain ⟨p, wp, hpp⟩ := hpool h1.2.2.1
    refine Eventually.bind (pub_lock hp hy hpp h1) fun st2 h2 ↦ ?_
    obtain ⟨harr, hc⟩ := wctx_of (Sw := Sw) hy hpp h2.2.2.1
    have hpa := h2.2.2.1
    have hgot := hy.rt.2.2.1 "syscall" (by simp [runtimeSyms])
    have hgotW : WordAt st2.data.dmem (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec.toNat :=
      hgot.1.of_agree fun i hi ↦ hpa.2.2.2.2.2 _ fun h ↦ by
        rcases h with h | h | h
        · exact hy.got "syscall" (by simp [runtimeSyms]) i hi (frameW_low hy.frame h)
        · exact hy.pub.itGot "syscall" (by simp [runtimeSyms]) i hi (by
            rw [eq_of_inRange_one h]; exact inRange_off0 (n := 1) (i := 0) (by decide) (by decide) |>
              fun h ↦ by rwa [add_ofNat_zero] at h)
        · exact hpp.pre.got "syscall" (by simp [runtimeSyms]) i hi (.inl h)
    have hpm : Mapped st2.data.dmem p poolBytes ∧ NoWrap p poolBytes :=
      ⟨fun i hi ↦ hpa.2.2.2.2.1 _ ((PoolAt.bytes hpp.pre.pool).1 i hi), (PoolAt.bytes hpp.pre.pool).2⟩
    refine Eventually.bind (wake0 hpw h2 hc hpm ⟨hgotW, hgot.2.1⟩) fun st3 h3 ↦ ?_
    refine Eventually.bind (wake_loop hpw hc hwake _ 0 rfl st3 h3) fun st4 h4 ↦ ?_
    exact Eventually.mono (pub_call hp hy hpp hpa h2.2.2.2.2.2.1 h4) fun st5 h5 ↦ .inl ⟨p, wp, h5⟩
  · exact .done _ (.inr h1)

end

/-! ## From the chunks' pointers -/

section
variable [Kraken.Labels]

/-- What the publication takes at the dispatch's entry `m0`, with the bytes `K` that the dispatch
keeps: `F` 16-byte aligned, the futex wake's and `drain`'s stacks within `S`, `num_threads()` a word;
the dispatching thread (`PubPre`) and, for two threads or more, the pool (`PoolPre`), their bytes
kept; the vtable's `call` slot holding the trampoline, kept, apart from `IN_TASK` and the pool. -/
structure PubEntry (S Sw Sd : Nat) (F it cell : BitVec 64) (T w0 : Nat) (σ0 : RtState)
    (K : BitVec 64 → Prop) (d : DataMem) : Prop where
  align : F.toNat % 16 = 0
  sw : Sw ≤ S
  sd : Sd + drainFrame ≤ S
  tlt : T < 2 ^ 64
  pub : PubPre T it cell w0 σ0 d
  pubK : ∀ q, PubBytes it cell q → K q
  vt : WordAt d (setVt + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! RowKind.srow.trampoline).toBitVec.toNat
  vtNw : NoWrap setVt (vtableCall + 8)
  vtK : ∀ i < 8, K (setVt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  vtIt : ∀ i < 8, ¬ InRange it 1 (setVt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  pool : 2 ≤ T → ∃ p wp, PoolPre p wp T it cell σ0 d ∧ (∀ q, PoolMem p wp T d q → K q) ∧
    ∀ i < 8, ¬ PoolMem p wp T d (setVt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)

/-- **The publication's hypotheses at the copy's end**, from the entry's and what the resize kept. -/
theorem PubEntry.phyp {rt : Runtime} {S Sw Sd : Nat} {m0 : MachineData} {F it cell hb : BitVec 64}
    {T w0 : Nat} {σ0 σ : RtState} {K : BitVec 64 → Prop} {d : DataMem}
    (he : PubEntry S Sw Sd F it cell T w0 σ0 K m0.dmem) (hy : RHyp S F K hb) (hr : RsRt rt S m0 F K hb σ d) :
    PHyp rt S Sw Sd F it cell T w0 σ d ∧ (2 ≤ T → ∃ p wp, PPool S F it cell p wp T σ d) := by
  have hit : InRange it 1 it := by simp [InRange]
  refine ⟨⟨hy.frame, he.align, he.sw, he.sd, fun q hq ↦ ⟨(hr.lowOk q hq).1, (hr.lowOk q hq).2.1⟩, hy.got,
    hr.rt, he.pub.of_agree (fun q hq ↦ (hr.keep q (he.pubK q hq)).1)
      (hr.keep it (he.pubK it (.inr (.inl hit)))).2.2.1, he.tlt,
    fun q hl hq ↦ hy.keepLow q (he.pubK q hq) hl,
    he.vt.of_agree fun i hi ↦ (hr.keep _ (he.vtK i hi)).1, he.vtNw,
    fun i hi ↦ ⟨fun hl ↦ hy.keepLow _ (he.vtK i hi) hl, he.vtIt i hi⟩⟩, fun hT ↦ ?_⟩
  obtain ⟨p, wp, hpre, hpK, hvt⟩ := he.pool hT
  have harr : ∀ q, InRange wp (workerBytes * T) q → d.get? q = m0.dmem.get? q := fun q hq ↦
    (hr.keep q (hpK q (.inr (.inl hq)))).1
  have hpm : ∀ q, PoolMem p wp T d q ↔ PoolMem p wp T m0.dmem q := poolMem_congr harr
  refine ⟨p, wp, hpre.of_agree (fun q hq ↦ (hr.keep q (hq.elim (hpK q) fun hs ↦ he.pubK q (.inl hs))).1)
    (fun q hq ↦ (hr.keep q (hpK q hq)).2.2.1), fun q hq hl ↦ hy.keepLow q (hpK q ((hpm q).mp hq)) hl,
    fun i hi hq ↦ hvt i hi ((hpm _).mp hq)⟩

end

section
variable [Host]

/-- **The `SET` job published, from the chunks' pointers** (`CDone`, `dst` at `p`): `drain(p')`
called with its precondition (`PCall`) or the inline path (`PInline`), from the copy's state `CState`
(its memory `d`, which the publication changes only in `pubW`). -/
theorem set_publish {k kp kw : Nat} (hps : Placed setTab.seg k) (hpp : Placed pubSeg kp)
    (hpw : Placed wakeSeg kw) {rt : Runtime} {S Sw Sd : Nat} {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} {cell : BitVec 64} {T w0 n : Nat} (hy : RHyp S X.F K X.hb)
    (he : PubEntry S Sw Sd X.F X.tls cell T w0 X.σ0 K m0.dmem) (hn : WordAt X.d0 (slot X.F 72) 8 n)
    (hwake : FutexWakeSpec Sw) {p : BitVec 64} {st : MachineState} (h : CDone k rt S m0 K X p st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ hc cp, CState rt S m0 K X σ hc cp p (chunksOf X.E) st.data.dmem ∧
      ((∃ p' wp, PCall kp Sd rt σ X.F X.tls cell n (chunksOf X.E) p p' wp T w0 Sw st.data.dmem st') ∨
        PInline X.F X.tls n (chunksOf X.E) p T st.data.dmem st')) st := by
  obtain ⟨hpc, σ, hc, cp, hcs, hrsp, hdf, hrax, hr13, -, hr12, -⟩ := h
  obtain ⟨hy', hpool⟩ := he.phyp hy hcs.ast.rs
  have hC : chunksOf X.E < 2 ^ 64 := by have := hc.cap.isLt; have := hcs.ast.capC; omega
  have hpc' : st.pc = Host.addrOf (kp + 0) :=
    hpc.trans ((hps.label (j := 203) rfl).symm.trans (hpp.label (j := 0) rfl))
  exact Eventually.mono (pub_spec hpp hpw hy' hpool hwake
    ⟨hpc', hrsp, hdf, hr12, hr13, hC, hrax, rfl, hcs.ast.word hy.frame (by omega) hn⟩)
    fun st' h' ↦ ⟨σ, hc, cp, hcs, h'⟩

end

section
variable [Host]

/-- **`drain`'s call for the `SET` job** (`append_site_env`): under the pool's contract and the
trampoline's, from `drain`'s call (`PCall`) with the job's layout `L` (its environment at `F + 96`,
its `n` tasks) and its invariant in memory, the machine returns to directive 68 with the table's
rows written (`AppendPost`), or stops. -/
theorem set_drain {kp : Nat} {rt : Runtime} {Sd off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt Sd cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat} {F it : BitVec 64} {n C : Nat} {dp p wp : BitVec 64} {T w0 Sw : Nat}
    {d0 : DataMem} {L : AppendLayout} (hc : Consecutive L.pos L.len)
    (hr : RowsApart .srow L.chunkPtr (L.pos L.n) cell)
    (hjob : JobSpec rt Sd T tbs off (appendJob .srow L.data setVt L.n) cell (AppendInv .srow L) (L.J .srow)
      (fun _ _ ↦ True) (appendEff .srow L.chunkPtr L.bytes L.pos L.len L.n) Eq (fun _ ↦ []))
    (hL : L.data = slot F 96) (hLn : L.n = n) {st : MachineState}
    (h : PCall kp Sd rt σ F it cell n C dp p wp T w0 Sw d0 st) (hinv : AppendInv .srow L st.data.dmem)
    (htls : TlsScratch σ T tbs off lines st.data.dmem)
    (hoff : ∀ q, L.J .srow q ∨ scratchRet st.data (Sd + drainFrame) q → OffRt σ T tbs off lines q)
    (hJ : ∀ q, scratchRet st.data (Sd + drainFrame) q → ¬ L.J .srow q) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (kp + 68) ∧ reg st'.data .rsp = F ∧
      AppendPost .srow L.chunkPtr L.bytes L.pos L.n Sd σ T lines st.data st'.data) ∨ AtStop st') st := by
  obtain ⟨hpc, hret, hrsp, -, hpre, hrt, -⟩ := h
  rw [← hL, ← hLn] at hpre
  have hs := append_site_env hd (σ := σ) (lines := lines) (w0 := w0) hc hr hjob st.data
    ⟨hpre, hinv, hrt, htls, hoff, hJ⟩
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine hs.mono fun st' h' ↦ h'.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1.trans hret, ?_, h3⟩
  show rspOf st'.data = F
  rw [h2, show rspOf d = F - 8#64 from hrsp, BitVec.sub_add_cancel]

end

end

end

end ProverX64V3Clmul.Trace.Append
