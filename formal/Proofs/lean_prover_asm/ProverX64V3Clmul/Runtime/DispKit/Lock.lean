module

public import ProverX64V3Clmul.Runtime.DispKit.Walk

/-!
# Inline pool dispatches: the dispatch lock and the job's words (x86-64)

From `POOL`'s test (`AtPool`, two tasks and two threads) a site's code takes `POOL` (initialized),
the dispatch lock (free), reads `GLOBAL_PANIC_COUNT` (`0`) and the poison byte (clear), writes the
job's words (the environment, region `0`'s `DispSite.data`, or the register `DispSite.dataR` that
holds it from before the head; the vtable `DispSite.vt`; the task count `DispSite.nS`), the
counters `0`, the generation, the lock, and in the frame the slots of
`DispSite.slots` the head did not write (the lock's address, the "was panicking" flag `0`), then
reads the workers' count and goes to the wake loop's setup (`AtLockK`).

The lock's walk (`lockS`): region `0` the frame (`K.fsz` bytes from `c.base`, RSP its `16`), `1`
`POOL`'s `12` bytes, `2` `GLOBAL_PANIC_COUNT`, `3` the `Pool` (at `POOL`'s word). Its leaves pass
`leavesOk (lockGood …) lockBad`: the slow paths are infeasible (`lock_step`).

`PubMemK` is what memory keeps from the lock to `drain`'s call: `PubKeep` with every slot, the
`Pool` the head's off the publication's offsets, the workers' array the head's, the job's words,
the counters and the lock.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (PubOff keepsOff keepsOff_none wroteAt wroteAt_get)
open ProverX64V3Clmul.Trace (eval_load writesIn get?_of_unwritten apart_of_not_inRange apart_symm)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)

@[expose] public section

/-- At `POOL`'s test: region `0` the frame's `fsz` bytes (RSP its `16`), `1` `POOL`'s `12` bytes, `2`
`GLOBAL_PANIC_COUNT` (both read-only), `3` the `Pool` (at `POOL`'s word). -/
def lockS (fsz : Nat) : SState := initRo [1, 2] [fsz, 12, 8, 640] [(.rsp, .ptr 0 16)]
  [(poolLabel, 1), (globalPanicCountLabel, 2)] [] [(.load 1 0 8, 3, 0)]

namespace DVal

/-- The value the lock writes to a slot, in `lockS`'s regions: the dispatch lock's address, `0`. -/
def lockSym : DVal → Option Sym
  | .lock => some (.bin .add .W64 (.load 1 0 8) (.lit 536))
  | .zero => some (.lit 0)
  | _ => none

/-- The register a slot keeps from the head (`.kept r`), which the lock's walk may store from
the register itself when the head's walk names it (`lockSlotOk`). -/
def keptReg : DVal → Option Reg64
  | .kept r => some r
  | _ => none

theorem keptReg_eq {v : DVal} {r : Reg64} (h : v.keptReg = some r) : v = .kept r := by
  cases v <;> simp only [keptReg, reduceCtorEq, Option.some.injEq] at h
  rw [h]

end DVal

/-- The job's word the lock writes, in `lockS`'s regions: the register `DispSite.dataR`, else the
address `.ptr 0 data`. -/
def DispSite.dataSym (K : DispSite) : Sym :=
  match K.dataR with
  | some r => .reg r
  | none => .ptr 0 K.data

/-- The `w` bytes at region `0`'s `o` lie in the frame's `(K.fsz - 8)` bytes above the calls' slot and in
none of the site's slots. -/
def frameFree (K : DispSite) (o w : Nat) : Bool :=
  decide (16 ≤ o ∧ o + w ≤ (K.fsz - 8)) && K.slots.all fun s ↦ decide (s.1 + s.2.1 ≤ o ∨ o + w ≤ s.1)

/-- `s` at the walks' starts holds the head's `t`: a register the head's walk names with `t`
(`rs`), or the frame word `t` off the slots. -/
def symOk (K : DispSite) (rs : List (Reg64 × Sym)) : Sym → Sym → Bool
  | .reg r, t => rs.any fun p ↦ decide (p.1 = r) && decide (p.2 = t)
  | .load r o w, t => decide (t = .load r o w) && decide (r = 0) && decide (w = 8) && frameFree K o 8
  | _, _ => false

/-- The task count at the walks' starts (`DispSite.nC`) holds the head's (`nS`); the registers the
inline path's test reads (`zR`) are the head's walk's (`rs`). -/
def nOk (K : DispSite) (rs : List (Reg64 × Sym)) : Bool :=
  symOk K rs K.nC K.nS && K.zR.all fun r ↦ rs.any fun p ↦ decide (p.1 = r.1) && decide (p.2 = r.2)

/-- The slots the head did not write. -/
def DispSite.lslots (K : DispSite) : List (Nat × Nat × DVal) := K.slots.filter (· ∉ K.hslots)

/-- **A slot the lock writes**, the slot `s` in `mem`: the value `DVal.lockSym` names, or
`IN_TASK`'s address from a register the head's walk names `itS` (`rs`, so `AtPool.regs`), or a
register kept from the head (`.kept r`) stored from `r`, which the head's walk names unchanged
(`(r, .reg r) ∈ rs`, so `AtPool.regs`). -/
def lockSlotOk (K : DispSite) (rs : List (Reg64 × Sym)) (s : Nat × Nat × DVal) (mem : List Write) :
    Bool :=
  match s.2.2.lockSym with
  | some v => wroteAt 0 s.1 s.2.1 v mem
  | none => (decide (s.2.2 = .it) &&
    rs.any fun q ↦ decide (q.2 = K.itS) && wroteAt 0 s.1 s.2.1 (.reg q.1) mem) ||
    match s.2.2.keptReg with
    | some r => rs.any (fun q ↦ decide (q = (r, Sym.reg r))) && wroteAt 0 s.1 s.2.1 (.reg r) mem
    | none => false

/-- No write to region `r`'s `w` bytes at `o`. -/
def unwritten (r o w : Nat) (mem : List Write) : Bool :=
  (List.range w).all fun i ↦ (findWrite r (o + i) mem).isNone

/-- **The lock's good leaf**, at the wake loop's setup `wake0`: RSP region `0`'s `16`; `pR` the
`Pool`, `lim` its workers' bytes; writes in the frame and the `Pool` only; in the `Pool` only the
publication's offsets, the job's words (the environment `DispSite.dataSym`), the counters `0` and
the lock `1`; in the frame only the calls' slot and the slots the head did not write, those with
their values (`lockSlotOk`); the head's slots unwritten; the registers `kr` kept but the lock's
(`DispSite.lockRegs`), which hold the lock's address; with `cSet`, `cR` `CLOSED` (`2^63`, for the
join: `DispCode.cSet`). -/
def lockGood (K : DispSite) (rs : List (Reg64 × Sym)) (pR lim : Reg64) (kr : List Reg64)
    (wake0 : Nat) (cR : Reg64) (cSet : Bool) (lf : Leaf) : Bool :=
  let S := lf.S
  decide (lf.stop = .at wake0) && decide (S.reg .rsp = some (.ptr 0 16)) &&
    decide (S.reg pR = some (.load 1 0 8)) && decide (S.reg lim = some wBytes) &&
    writesIn [0, 3] S &&
    keepsOff 3 640 [(0, 8), (128, 136), (256, 264), (384, 392), (512, 540)] S.mem &&
    wroteAt 3 512 8 K.dataSym S.mem && wroteAt 3 520 8 (.label K.vt) S.mem &&
    wroteAt 3 528 8 K.nC S.mem && wroteAt 3 128 8 (.lit 0) S.mem &&
    wroteAt 3 256 8 (.lit 0) S.mem && wroteAt 3 384 8 (.lit 0) S.mem &&
    wroteAt 3 536 4 (.lit 1) S.mem &&
    keepsOff 0 K.fsz ((0, 16) :: K.lslots.map fun s ↦ (s.1, s.1 + s.2.1)) S.mem &&
    K.lslots.all (fun s ↦ decide (s.2.1 = 8 ∨ s.2.2 = .zero) && lockSlotOk K rs s S.mem) &&
    K.hslots.all (fun s ↦ unwritten 0 s.1 s.2.1 S.mem) &&
    keepsAll S (kr.filter fun x ↦ !regIn K.lockRegs x) &&
    K.lockRegs.all (fun x ↦ decide (S.reg x = DVal.lock.lockSym)) &&
    (!cSet || decide (S.reg cR = some (.lit 9223372036854775808)))

/-- The registers the wake loop and `drain`'s call keep: `kr`, and with `cSet` the register `cR`
that holds `CLOSED` from the lock on. -/
def krW (kr : List Reg64) (cR : Reg64) (cSet : Bool) : List Reg64 := if cSet then cR :: kr else kr

/-- The registers at the wake loop's setup: those of `POOL`'s test (`v`), but `cR` `CLOSED` with
`cSet` and the lock's registers `lR` the lock's address `a`. -/
def lockV (v : Reg64 → BitVec 64) (cR : Reg64) (cSet : Bool) (lR : List Reg64) (a : BitVec 64)
    (r : Reg64) : BitVec 64 :=
  bif cSet && decide (r = cR) then BitVec.ofNat 64 9223372036854775808 else
    bif regIn lR r then a else v r

/-- The site's slots: in the frame's `(K.fsz - 8)` bytes above the calls' slot, of `8` bytes or `0`. -/
def slotsOk (K : DispSite) : Bool :=
  K.slots.all fun s ↦ decide (16 ≤ s.1 ∧ s.1 + s.2.1 ≤ (K.fsz - 8) ∧ 0 < s.2.1 ∧ s.2.1 ≤ 8)

section
variable [Host]

/-- The lock's environment over a machine's data. -/
def lockEnv [Kraken.Labels] (K : DispSite) (c : DispCtx) (d : MachineData) : Env :=
  { Env.ofMachine d [(c.base, K.fsz), (addrOf poolLabel, 12), (addrOf globalPanicCountLabel, 8),
    (c.X.p, 640)] with roRegions := [1, 2] }

/-- **What memory keeps from the lock to `drain`'s call**, from the head's `d0`, `n` tasks:
`PubKeep` with every slot; the `Pool` the head's off the publication's offsets; the workers' array
the head's; the job's words, the counters `0`, the lock taken. -/
structure PubMemK (K : DispSite) (c : DispCtx) (n : Nat) (d0 : MachineData) (d : DataMem) : Prop where
  keep : PubKeep K c K.slots d0 d
  pool : ∀ i < poolBytes, ¬ PubOff i →
    d.get? (c.X.p + BitVec.ofNat 64 i) = d0.dmem.get? (c.X.p + BitVec.ofNat 64 i)
  arr : ∀ q, InRange c.X.wp (workerBytes * c.X.T) q → d.get? q = d0.dmem.get? q
  data : WordAt d (c.X.p + BitVec.ofNat 64 poolJob) 8 (K.e c).toNat
  vt : WordAt d (c.X.p + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf K.vt).toNat
  tasks : WordAt d (c.X.p + BitVec.ofNat 64 (poolJob + 16)) 8 n
  counter : WordAt d (c.X.p + BitVec.ofNat 64 poolCounter) 8 0
  entry : WordAt d (c.X.p + BitVec.ofNat 64 ProverAsm.Runtime.poolEntry) 8 0
  exited : WordAt d (c.X.p + BitVec.ofNat 64 ProverAsm.Runtime.poolExited) 8 0
  lock : WordAt d (c.X.p + BitVec.ofNat 64 poolDispatchLock) 4 1

end

section
variable [Host]

/-- **At the wake loop's setup** (`wake0`): RSP region `0`'s `16`, the direction flag clear, `pR`
the `Pool`, `lim` the workers' bytes `24 T`, the registers `kr` at `v`; memory `PubMemK`. -/
structure AtLockK (K : DispSite) (k : Nat) (c : DispCtx) (pR lim : Reg64) (kr : List Reg64)
    (wake0 n : Nat) (d0 : MachineData) (v : Reg64 → BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + wake0)
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  pool : reg st.data pR = c.X.p
  lim : reg st.data lim = BitVec.ofNat 64 (24 * c.X.T)
  kept : ∀ r ∈ kr, reg st.data r = v r
  mem : PubMemK K c n d0 st.data.dmem

end

end

/-! ## Memory from the head -/

public section

variable [Host] {c : DispCtx} {K : DispSite} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {d0 : MachineData} {d : DataMem}

omit [Host] in
/-- `IN_TASK` is a shared byte of the dispatch. -/
theorem shared_it [Kraken.Labels] {X : DispPool}
    {lines : Nat → BitVec 64 × Nat} {d : DataMem} {q : BitVec 64} (h : q = X.it) :
    X.Shared lines d q := by
  subst h
  exact Or.inl (Or.inr (Or.inl (by unfold InRange; simp)))

/-- The frame byte at region `0`'s `o` is in none of the site's slots. -/
@[expose] def OffSlots (K : DispSite) (c : DispCtx) (o : Nat) : Prop :=
  ∀ s ∈ K.slots, ¬InRange (c.base + BitVec.ofNat 64 s.1) s.2.1 (c.base + BitVec.ofNat 64 o)

/-- **A frame byte from offset `16`, off the site's slots, is none of the dispatch's writes.** -/
theorem notDispW_frame (hI : HeadInv K c σc lines d0) {o : Nat}
    (h16 : 16 ≤ o) (ho : o < K.fsz) (hs : OffSlots K c o) :
    ¬DispW K c d0 (c.base + BitVec.ofNat 64 o) := by
  have hf := hI.fr
  have := hf.top
  have hqn : (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o := hf.base_add (by omega)
  have hst := hf.frame_stack ho
  rintro (hx | hx | ⟨s, hs', hin⟩ | hx | hx)
  · exact hI.stackX _ (hst) (shared_it hx)
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hqn] at hx
    omega
  · exact hs s hs' hin
  · exact hI.stackX _ (hst) (.inl (.inl hx))
  · have := (hI.fr.out_stack hx).2
    omega

omit [Host] in
/-- The frame byte `o` avoids the slot of `s` bytes at `a` when it is before it or after it. -/
theorem offSlot_of {o a s : Nat} (hf : FrameOk K c) (ho : o < K.fsz) (ha : a + s ≤ K.fsz)
    (h : o < a ∨ a + s ≤ o) :
    ¬InRange (c.base + BitVec.ofNat 64 a) s (c.base + BitVec.ofNat 64 o) := fun hin ↦ by
  have := hf.top
  have hqn : (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o := hf.base_add (by omega)
  by_cases hs0 : s = 0
  · subst hs0; exact Nat.not_lt_zero _ hin
  have han : (c.base + BitVec.ofNat 64 a).toNat = c.base.toNat + a := hf.base_add (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [han]; omega), han, hqn] at hin
  omega

/-- **A frame byte** from offset `16`, off the slots, keeps its value. -/
theorem frame_same (hI : HeadInv K c σc lines d0)
    {sl : List (Nat × Nat × DVal)} (hk : PubKeep K c sl d0 d) {o : Nat}
    (h16 : 16 ≤ o) (ho : o < K.fsz) (hs : OffSlots K c o) :
    d.get? (c.base + BitVec.ofNat 64 o) = d0.dmem.get? (c.base + BitVec.ofNat 64 o) :=
  hk.frame _ (notDispW_frame hI h16 ho hs) (inRange_of_lt _ ho)

omit [Host] in
/-- `frameFree`'s bytes are off the slots. -/
theorem offSlots_of_free (hF : FrameOk K c) (hsl : slotsOk K = true) {o w : Nat}
    (hf : frameFree K o w = true) {i : Nat} (hi : i < w) : OffSlots K c (o + i) := by
  simp only [frameFree, slotsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf hsl
  intro s hs
  have h1 := hsl s hs
  have h2 := hf.2 s hs
  exact offSlot_of hF (by omega) (by omega) (by omega)

omit [Host] in
/-- A `frameFree` word is none of the slots. -/
theorem not_mem_slots_of_free {o : Nat} {v : DVal} (hf : frameFree K o 8 = true) :
    (o, 8, v) ∉ K.slots := fun hs ↦ by
  simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
  have := hf.2 _ hs
  dsimp only at this
  omega

/-- A shared byte of the dispatch is none of the bytes `PubKeep` lets change but the pool's memory
and `IN_TASK`: no frame byte and no byte of the callees' stack. -/
theorem shared_not_stack (hI : HeadInv K c σc lines d0) {q : BitVec 64}
    (hs : c.X.Shared lines d0.dmem q) : ¬ InRange c.base K.fsz q ∧ ¬ InRange c.lo (c.S - 8) q :=
  ⟨fun h ↦ hI.stackX q ((hI.fr.frame_stk h)) hs,
    fun h ↦ hI.stackX q ((hI.fr.out_stack h).1) hs⟩

/-- **A shared byte off the pool's memory and `IN_TASK` is the head's** under `PubKeep`. -/
theorem PubKeep.shared (hI : HeadInv K c σc lines d0)
    {sl : List (Nat × Nat × DVal)} (hk : PubKeep K c sl d0 d) {q : BitVec 64}
    (hs : c.X.Shared lines d0.dmem q) (hp : ¬ (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q))
    (hi : q ≠ c.X.it) : d.get? q = d0.dmem.get? q :=
  hk.same q fun hx ↦ by
    have ⟨h1, h2⟩ := shared_not_stack hI hs
    rcases hx with hx | hx | hx | hx
    · exact hi hx
    · exact h1 hx
    · exact hp hx
    · exact h2 hx

/-- **A value at the walks' starts** (`symOk`: the task count `nC`) is the head's `t`, along the
publication: a register the head's walk names with `t` (`rs`), or a frame word off the slots. -/
theorem headSym_eval (hI : HeadInv K c σc lines d0) (hsl : slotsOk K = true)
    {rs : List (Reg64 × Sym)} {s t : Sym} (hn : symOk K rs s t = true)
    {sl : List (Nat × Nat × DVal)} {d : MachineData} (hk : PubKeep K c sl d0 d.dmem)
    (hregs : ∀ r ∈ rs, reg d r.1 = r.2.eval (K.headEnv c d0)) {env : Env}
    (hr : ∀ x, env.regs x = reg d x) (hb0 : env.base 0 = c.base) (hm : env.mem0 = d.dmem) :
    s.eval env = t.eval (K.headEnv c d0) := by
  revert hn
  cases s <;> intro hn <;> simp only [symOk, Bool.false_eq_true] at hn
  case reg r =>
    obtain ⟨q, hq, hqr⟩ := List.any_eq_true.mp hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hqr
    have := hregs q hq
    rw [hqr.1, hqr.2] at this
    exact (hr r).trans this
  case load r o w =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hf⟩ := hn
    have hf' := hf
    simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq] at hf'
    have hwo : wordOf d.dmem (c.base + BitVec.ofNat 64 o) 8 =
        wordOf d0.dmem (c.base + BitVec.ofNat 64 o) 8 := wordOf_congr fun i hi ↦ by
      rw [add_add_ofNat]
      exact frame_same hI hk (by omega) (by omega) (offSlots_of_free hI.fr hsl hf hi)
    show env.load 0 o 8 = (K.headEnv c d0).load 0 o 8
    rw [ProverX64V3Clmul.Trace.load_eq_wordOf', ProverX64V3Clmul.Trace.load_eq_wordOf', hb0, hm]
    exact congrArg (BitVec.ofNat 64) hwo

/-- A static is a shared byte, off the pool's memory and `IN_TASK`. -/
theorem statics_shared (hI : HeadInv K c σc lines d0) (hT : 2 ≤ c.X.T) {q : BitVec 64}
    (hq : ProverX64V3Clmul.Runtime.Statics q) :
    c.X.Shared lines d0.dmem q ∧ ¬ (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q) ∧
      q ≠ c.X.it :=
  ⟨.inr (.inl hq), fun hm ↦ (hI.pool hT).not_statics hm.2 hq,
    fun he ↦ hI.pub.itStatics (he ▸ hq)⟩

end

/-! ## The lock -/

public section

variable [Host] {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)} {k : Nat}
  {c : DispCtx} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {n : Nat}

/-- **The dispatch lock and the job's words**: from `POOL`'s test with two tasks and two threads,
to the wake loop's setup. -/
theorem lock_step {H : HeadCode code K rs} (hp : Placed code k)
    {sh : MachineState} (hh : AtHeadK K k c σc lines n sh)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} {pR lim : Reg64} {kr : List Reg64}
    {wake0 : Nat} {cR : Reg64} {cSet : Bool} (hw : run code jt cuts H.pool (lockS K.fsz) = some lv)
    (hok : leavesOk (lockGood K rs pR lim kr wake0 cR cSet) lockBad lv = true)
    (hn : nOk K rs = true)
    (hsl : slotsOk K = true) {st : MachineState} (h : AtPool H k c n sh.data st) :
    Eventually (step1 Host.exe)
      (AtLockK K k c pR lim (krW kr cR cSet) wake0 n sh.data
        (lockV (fun r ↦ reg st.data r) cR cSet K.lockRegs
          (c.X.p + BitVec.ofNat 64 poolDispatchLock))) st := by
  have hI := hh.inv
  have hT := h.T2
  have PP := hI.pool hT
  have hpa := PP.pool
  set d0 := sh.data with hd0
  have hf := hI.fr
  have htop := hf.top
  have hS0 : ∀ q, InRange c.base K.fsz q → ¬ c.X.Shared lines d0.dmem q := fun q hq ↦
    hI.stackX q ((hI.fr.frame_stk hq))
  have hpool : ∀ q, PoolMem c.X.p c.X.wp c.X.T d0.dmem q → st.data.dmem.get? q = d0.dmem.get? q :=
    fun q hq ↦ h.pool q hT hq
  have hstat : ∀ q, ProverX64V3Clmul.Runtime.Statics q → st.data.dmem.get? q = d0.dmem.get? q :=
    fun q hq ↦ by
      obtain ⟨a, b, e⟩ := statics_shared hI hT hq
      exact h.keep.shared hI a b e
  have inR : ∀ {a : BitVec 64} {N o i : Nat}, o + i < N → N < 2 ^ 64 →
      InRange a N (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun h1 h2 ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ProverX64V3Clmul.Runtime.inRange_add h2 h1
  have hPSt : ∀ {o i : Nat}, o + i < 12 →
      ProverX64V3Clmul.Runtime.Statics (addrOf poolLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun h1 ↦ .inr (.inl (inR h1 (by decide)))
  have hGS : ∀ i < 8, ProverX64V3Clmul.Runtime.Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inr (.inr (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))
  have hPm : ∀ i < poolBytes, InRange c.X.p poolBytes (c.X.p + BitVec.ofNat 64 i) := fun i hi ↦
    ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
  have wPool : ∀ {o n v : Nat}, o + n ≤ poolBytes → WordAt d0.dmem (c.X.p + BitVec.ofNat 64 o) n v →
      WordAt st.data.dmem (c.X.p + BitVec.ofNat 64 o) n v := fun hon hw ↦
    hw.of_agree fun i hi ↦ hpool _ ⟨hT, .inl (inR (by omega) (by decide))⟩
  -- The lock's environment.
  set env := lockEnv K c st.data with henv
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env)
      ⟨⟨fun i hi ↦ h.keep.kept _ (hI.stkMapped _ (hf.frame_stack hi)), hf.frame_nw⟩,
        ⟨fun i hi ↦ h.keep.kept _ (ProverX64V3Clmul.Runtime.PoolAt.staticMapped hpa i hi), hI.pub.poolNw⟩,
        ⟨fun i hi ↦ h.keep.kept _ ((ProverX64V3Clmul.Runtime.PoolAt.noPanic hpa).1 i hi), hI.pub.panicNw⟩,
        ⟨fun i hi ↦ h.keep.kept _ ((ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).1 i hi), (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).2⟩, trivial⟩ ?_
    have h01 : Apart c.base K.fsz (addrOf poolLabel) 12 :=
      apart_of_not_inRange (by have := hf.f16; omega) (by decide) fun i hi hin ↦
        hS0 _ hin (.inr (.inl (by
          have := hPSt (o := 0) (i := i) (by omega); rwa [BitVec.add_zero] at this)))
    have h02 : Apart c.base K.fsz (addrOf globalPanicCountLabel) 8 :=
      apart_of_not_inRange (by have := hf.f16; omega) (by decide) fun i hi hin ↦
        hS0 _ hin (.inr (.inl (hGS i hi)))
    have h03 : Apart c.base K.fsz c.X.p 640 :=
      apart_of_not_inRange (by have := hf.f16; omega) (by decide) fun i hi hin ↦
        hS0 _ hin (.inl (.inl ⟨hT, hT, .inl (hPm i hi)⟩))
    have h31 : Apart c.X.p 640 (addrOf poolLabel) 12 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
        PP.not_statics ⟨hT, .inl hin⟩ (by
          have := hPSt (o := 0) (i := i) (by omega); rwa [BitVec.add_zero] at this)
    have h32 : Apart c.X.p 640 (addrOf globalPanicCountLabel) 8 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
        PP.not_statics ⟨hT, .inl hin⟩ (hGS i hi)
    intro r r' b b' m m' hr hne h1 h2
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have hr4' : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hr03 : r = 0 ∨ r = 3 := by
      simp only [env, lockEnv, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr03 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h2
      · exact h01
      · exact h02
      · exact h03
    · rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl <;> cases h2
      · exact apart_symm h03
      · exact h31
      · exact h32
  have hLp : env.load 1 0 8 = c.X.p := by
    rw [eval_load (v := c.X.p.toNat) (by
      show WordAt st.data.dmem (addrOf poolLabel + BitVec.ofNat 64 0) 8 c.X.p.toNat
      rw [BitVec.add_zero]
      refine hpa.1.of_agree fun i hi ↦ ?_
      have := hstat _ (hPSt (o := 0) (i := i) (by omega))
      rwa [BitVec.add_zero] at this), ProverX64V3Clmul.Trace.ofNat_toNat']
  have hm0 : Match env (lockS K.fsz) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · show reg st.data .rsp = c.base + BitVec.ofInt 64 16
      exact h.rsp
    · show env.load 1 0 8 = c.X.p + BitVec.ofInt 64 0
      rw [hLp, ProverX64V3Clmul.Trace.add_ofInt_zero]
  have hLonce : env.load 1 8 4 = BitVec.ofNat 64 0 :=
    eval_load (hpa.2.1.of_agree fun i hi ↦ hstat _ (hPSt (o := 8) (by omega)))
  have hLpanic : env.load 2 0 8 = BitVec.ofNat 64 0 := eval_load (by
    show WordAt st.data.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
    rw [BitVec.add_zero]
    exact (ProverX64V3Clmul.Runtime.PoolAt.noPanic hpa).of_agree fun i hi ↦ hstat _ (hGS i hi))
  have hLlock : env.load 3 536 4 = BitVec.ofNat 64 0 := eval_load (wPool (by decide) (ProverX64V3Clmul.Runtime.PoolAt.lock hpa))
  have hLpoison : env.load 3 540 1 = BitVec.ofNat 64 0 :=
    eval_load (wPool (by decide) (ProverX64V3Clmul.Runtime.PoolAt.poison hpa))
  have hLlen : env.load 3 584 8 = BitVec.ofNat 64 c.X.T :=
    eval_load (wPool (by decide) (ProverX64V3Clmul.Runtime.PoolAt.workers hpa).2)
  have h24 : 24 * c.X.T < 2 ^ 64 := ProverX64V3Clmul.Runtime.mul24_lt (by
    have := (ProverX64V3Clmul.Runtime.PoolAt.array hpa).2; unfold NoWrap workerBytes at this; omega)
  have hTlt : c.X.T < 2 ^ 64 := by omega
  have e24 : wBytes.eval env = BitVec.ofNat 64 (24 * c.X.T) := by
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (env.load 3 584 8) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (env.load 3 584 8) (BitVec.ofNat 64 3))
        (BitVec.ofNat 64 2)) = _
    rw [hLlen, ProverX64V3Clmul.Trace.shl_apply _ _ (by decide), ProverX64V3Clmul.Trace.mul_apply,
      ProverX64V3Clmul.Trace.add_ofNat_apply]
    congr 1
    omega
  have and64 : ∀ a : BitVec 64, BinOp.apply .and .W64 a a = a := fun a ↦ by
    apply BitVec.eq_of_toNat_eq
    simp [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits]
  have hbad : ∀ cc ∈ lockBad, cc.1.eval env = !cc.2 := by
    intro cc hcc
    simp only [lockBad, List.mem_cons, List.not_mem_nil, or_false] at hcc
    rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl
    · show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 1 8 4) (env.load 1 8 4))
        (BitVec.ofNat 64 0)) = false
      rw [hLonce]; decide
    · show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
        (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))
        (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
      rw [hLpanic]; decide
    · show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env.load 3 540 1))
        (UnOp.apply (.zext .W8) .W32 (env.load 3 540 1))) (BitVec.ofNat 64 0)) = false
      rw [hLpoison]; decide
    · show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 3 584 8) (env.load 3 584 8))
        (BitVec.ofNat 64 0) = false
      rw [hLlen, and64, ProverX64V3Clmul.Trace.eq_apply hTlt (by decide)]
      simp only [decide_eq_false_iff_not]; omega
    · show (!CmpOp.apply .eq .W64 (wBytes.eval env) (BitVec.ofNat 64 24)) = true
      rw [e24, ProverX64V3Clmul.Trace.eq_apply h24 (by decide)]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
    · show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) (env.load 3 536 4) = true
      rw [hLlock]; decide
  -- The good leaf.
  refine walk_cases hp hw hwf (leavesOk_retOk hok) h.pc hm0 fun lf hlf st' h' ↦ ?_
  obtain ⟨hm', hcs, hpc'⟩ := h'
  have hg := leaf_good hok hbad hlf hcs
  simp only [lockGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstop, hsp⟩, hpR⟩, hlim⟩, hwi⟩, hpw⟩, w512⟩, w520⟩, w528⟩, w128⟩, w256⟩,
    w384⟩, w536⟩, hfw⟩, hls⟩, hhs⟩, hkr⟩, hlr⟩, hcl⟩ := hg
  rw [hstop] at hpc'
  have hb0 : env.regions[0]? = some (c.base, K.fsz) := rfl
  have hb3 : env.regions[3]? = some (c.X.p, 640) := rfl
  -- A byte of a region no write covers is as before.
  have rbyte : ∀ {r : Nat} {b : BitVec 64} {sz : Nat}, env.regions[r]? = some (b, sz) →
      ∀ {i : Nat}, i < sz → findWrite r i lf.S.mem = none →
        st'.data.dmem.get? (b + BitVec.ofNat 64 i) = st.data.dmem.get? (b + BitVec.ofNat 64 i) :=
    fun hb i hi hn ↦ by
      have := hm'.mem _ _ _ hb i hi
      unfold memByte at this
      rw [hn] at this
      exact this
  have hout : ∀ q, ¬ InRange c.base K.fsz q → ¬ InRange c.X.p 640 q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun q h0 h3 ↦
    get?_of_unwritten hm' hwf hwi fun r hr b sz hb hin ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hb0] at hb; cases hb; exact h0 hin
      · rw [hb3] at hb; cases hb; exact h3 hin
  have hw8 : ∀ {o : Nat} {v : Sym} {rr : Nat} {b : BitVec 64} {sz : Nat},
      env.regions[rr]? = some (b, sz) → o + 8 ≤ sz → wroteAt rr o 8 v lf.S.mem = true →
      WordAt st'.data.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
    fun hb ho hw ↦ ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm'.bytesAt_write hb ho (wroteAt_get hw))
  have hkd' : Kept d0.dmem st'.data.dmem := fun q hq ↦ hm'.kept_ro hwf q (h.keep.kept q hq)
  -- The task count.
  have hnS : K.nC.eval env = BitVec.ofNat 64 n :=
    (headSym_eval hI hsl ((Bool.and_eq_true _ _).mp hn).1 h.keep h.regs (fun _ ↦ rfl)
      (Env.base_eq hb0) rfl).trans hh.cnt
  have hnLt := hh.nLt
  refine .done _ ⟨hpc', (hm'.regs .rsp _ hsp).trans (by
      show c.base + BitVec.ofInt 64 16 = c.base + 16#64
      rfl), hm'.df.trans h.df, (hm'.regs pR _ hpR).trans hLp, (hm'.regs lim _ hlim).trans e24,
    fun r hr ↦ ?_, ?_⟩
  · -- `kr` kept but the lock's registers, which hold the lock; with `cSet`, `cR` `CLOSED`
    unfold lockV
    by_cases hc : (cSet && decide (r = cR)) = true
    · rw [hc, Bool.cond_true]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hs, rfl⟩ := hc
      simp only [hs, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hcl
      exact hm'.regs _ _ hcl
    · rw [Bool.eq_false_iff.mpr hc, Bool.cond_false]
      by_cases hl : r ∈ K.lockRegs
      · rw [regIn_iff.mpr hl, Bool.cond_true]
        have hrl : lf.S.reg r = some (.bin .add .W64 (.load 1 0 8) (.lit 536)) :=
          of_decide_eq_true (List.all_eq_true.mp hlr r hl)
        refine (hm'.regs r _ hrl).trans ?_
        show BinOp.apply .add .W64 (env.load 1 0 8) (BitVec.ofNat 64 536) = _
        rw [ProverX64V3Clmul.Trace.add_apply, hLp]; rfl
      · rw [regIn_false hl, Bool.cond_false]
        refine reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkr
          (List.mem_filter.mpr ⟨?_, by rw [regIn_false hl]; rfl⟩)
        unfold krW at hr
        split at hr
        · rcases List.mem_cons.mp hr with rfl | hr
          · simp_all
          · exact hr
        · exact hr
  -- Memory.
  have hitF : ¬ InRange c.base K.fsz c.X.it := fun hin ↦ hS0 _ hin (shared_it rfl)
  have hitP : ¬ InRange c.X.p 640 c.X.it := fun hin ↦ PP.itApart ⟨hT, .inl hin⟩
  refine ⟨⟨hkd', fun q hq ↦ ?_, (hout _ hitF hitP).trans h.keep.it, fun q hq hin ↦ ?_,
    fun s hs ↦ ?_⟩, fun i hi hn ↦ ?_, fun q hq ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- same
    refine (hout q (fun h0 ↦ hq (.inr (.inl h0))) fun h3 ↦ hq (.inr (.inr (.inl ⟨hT, hT, .inl h3⟩)))).trans
      (h.keep.same q hq)
  · -- the frame off `DispW`
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
    refine (rbyte hb0 hj (keepsOff_none hfw hj ?_)).trans (h.keep.frame _ hq hin)
    intro ab hab hj'
    simp only [List.mem_cons, List.mem_map] at hab
    rcases hab with rfl | ⟨s, hs, rfl⟩
    · exact hq (.inr (.inl (inRange_of_lt _ hj'.2)))
    · exact hq (.inr (.inr (.inl ⟨s, (List.mem_filter.mp hs).1,
        inRange_of_off hj'.1 hj'.2 (by omega)⟩)))
  · -- the slots
    have hsl' := List.all_eq_true.mp hsl s hs
    simp only [decide_eq_true_eq] at hsl'
    by_cases hh' : s ∈ K.hslots
    · have hun := List.all_eq_true.mp hhs s hh'
      refine (h.keep.slots s hh').of_agree fun i hi ↦ ?_
      rw [add_add_ofNat]
      refine rbyte hb0 (by omega) ?_
      have := List.all_eq_true.mp hun i (List.mem_range.mpr hi)
      exact Option.isNone_iff_eq_none.mp this
    · have hls' := List.all_eq_true.mp hls s (List.mem_filter.mpr ⟨hs, by simp [hh']⟩)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hls'
      obtain ⟨hw8z, hwr⟩ := hls'
      unfold lockSlotOk at hwr
      cases hv : s.2.2.lockSym with
      | none =>
        rw [hv] at hwr
        simp only [Bool.or_eq_true] at hwr
        rcases hwr with hwr | hwr
        · -- `IN_TASK`'s address, from a register that holds it at `POOL`'s test
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hwr
          obtain ⟨hit, q, hq, hqS, hwq⟩ := hwr
          have h8 : s.2.1 = 8 := hw8z.resolve_right (by rw [hit]; decide)
          have hb := hm'.bytesAt_write hb0 (o := s.1) (n := s.2.1) (by omega) (wroteAt_get hwq)
          have hval : (Sym.reg q.1).eval env = s.2.2.eval c d0 := by
            rw [hit]
            show reg st.data q.1 = c.X.it
            rw [h.regs q hq, hqS]
            exact hh.it
          have := wordAt_of_bytesAt' hb (by rw [h8]; exact ((Sym.reg q.1).eval env).isLt)
          rwa [hval] at this
        · -- a register kept from the head, which `POOL`'s test still holds
          cases hk : s.2.2.keptReg with
          | none => rw [hk] at hwr; simp at hwr
          | some r =>
            rw [hk] at hwr
            simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hwr
            obtain ⟨⟨q, hr, hq⟩, hwq⟩ := hwr
            subst hq
            have hd : s.2.2 = .kept r := DVal.keptReg_eq hk
            have h8 : s.2.1 = 8 := hw8z.resolve_right (by rw [hd]; intro hz; cases hz)
            have hb := hm'.bytesAt_write hb0 (o := s.1) (n := s.2.1) (by omega) (wroteAt_get hwq)
            have hval : (Sym.reg r).eval env = s.2.2.eval c d0 := by
              rw [hd]
              show reg st.data r = reg d0 r
              exact h.regs _ hr
            have := wordAt_of_bytesAt' hb (by rw [h8]; exact ((Sym.reg r).eval env).isLt)
            rwa [hval] at this
      | some v =>
        rw [hv] at hwr
        have hb := hm'.bytesAt_write hb0 (o := s.1) (n := s.2.1) (by omega) (wroteAt_get hwr)
        have hval : v.eval env = s.2.2.eval c d0 := by
          cases hd : s.2.2 <;> rw [hd] at hv <;> simp only [DVal.lockSym, Option.some.injEq,
            reduceCtorEq] at hv <;> subst hv
          · show BinOp.apply .add .W64 (env.load 1 0 8) (BitVec.ofNat 64 536) = _
            rw [ProverX64V3Clmul.Trace.add_apply, hLp]; rfl
          · rfl
        have := wordAt_of_bytesAt' hb (by
          rcases hw8z with h8 | hz
          · rw [h8]; exact (v.eval env).isLt
          · rw [hz] at hv; simp only [DVal.lockSym, Option.some.injEq] at hv; subst hv
            show (BitVec.ofNat 64 0).toNat < _
            simp)
        rwa [hval] at this
  · -- the `Pool` off the publication's offsets
    refine (rbyte hb3 hi (keepsOff_none hpw hi ?_)).trans (hpool _ ⟨hT, .inl (hPm i hi)⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    unfold PubOff at hn
    rintro ab (rfl | rfl | rfl | rfl | rfl) <;> simp only <;> omega
  · -- the workers' array
    have hnP : ¬ InRange c.X.p 640 q := fun hin ↦
      ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).2
        (ProverX64V3Clmul.Runtime.PoolAt.array hpa).2 hq hin
    exact (hout q (fun h0 ↦ hS0 q h0 (.inl (.inl ⟨hT, hT, .inr (.inl hq)⟩))) hnP).trans
      (hpool q ⟨hT, .inr (.inl hq)⟩)
  · have hd : K.dataSym.eval env = K.e c := by
      unfold DispSite.dataSym
      cases hr : K.dataR with
      | some r => exact h.dat r hr
      | none =>
        show c.base + BitVec.ofInt 64 (K.data : Int) = c.base + BitVec.ofNat 64 K.data
        rw [BitVec.ofInt_natCast]
    have := hw8 (o := 512) (v := K.dataSym) hb3 (by decide) w512
    rwa [hd] at this
  · exact hw8 (o := 520) (v := .label K.vt) hb3 (by decide) w520
  · have := hw8 (o := 528) (v := K.nC) hb3 (by decide) w528
    rwa [hnS, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt] at this
  · exact hw8 (o := 128) (v := .lit 0) hb3 (by decide) w128
  · exact hw8 (o := 256) (v := .lit 0) hb3 (by decide) w256
  · exact hw8 (o := 384) (v := .lit 0) hb3 (by decide) w384
  · exact wordAt_of_bytesAt' (x := BitVec.ofNat 64 1) (n := 4)
      (hm'.bytesAt_write hb3 (o := 536) (v := .lit 1) (by decide) (wroteAt_get w536)) (by decide)

end

end ProverX64V3Clmul.DispKit
