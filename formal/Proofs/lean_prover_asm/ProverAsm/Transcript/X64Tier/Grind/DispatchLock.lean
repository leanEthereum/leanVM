module

public import ProverX64V3Clmul.Runtime.Publish
public import ProverX64V3Clmul.Runtime.Join
public import ProverX64V3Clmul.Trace.Common
public import ProverX64V3Clmul.Pool.GPowers.Exec
public import ProverX64V3Clmul.Pool.Fixups.Common
public import ProverAsm.Transcript.X64Tier.Grind.DispatchIface
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Pool.GPowers.Exec
public meta import ProverX64V3Clmul.Runtime.Publish
public meta import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind
import ProverAsm.Heavy

/-!
# `grind`'s window dispatch: the dispatch lock and the job's words (x86-64)

From `.LBB151_9` (directive 153, `DispatchPre`), the frame at `F` (RSP): `POOL`'s test, the
dispatch lock (`lock cmpxchg` at `p + 536`), `GLOBAL_PANIC_COUNT`, the lock guard's "was panicking"
flag (`F + 12`, directive 170) and the lock's address (`F + 16`, directive 160), the poison byte,
the job's words (the environment `F + 88`, the closure's vtable, `512` tasks) and the counters at
`128` and `384`, to the store that opens the dispatch (directive 182), `Pool::entry` still closed, with
R12 the `Pool` (`lock_spec`). From that store on, workers join and run claims (`DispatchOpen.lean`).

The slow paths are stops of the walk (`stopCuts`): `POOL`'s setup (314), `lock_contended` (318,
335), a panic in progress (326, 342, 372, 380), the poison byte (452, 473), no worker (465), a
futex wake on unlock (349, 361), a payload (501). Under `DispatchPre` the walk reaches none of
them.
-/

namespace ProverAsm.Transcript.X64Tier.Grind.Lock

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)
open ProverAsm.Statement.TranscriptTier (grindVtableLabel)
open ProverX64V3Clmul.Trace (eval_load add_apply shl_apply mul_apply add_ofNat_apply eq_apply
  add_ofInt_zero ofNat_toNat' wordAt_of_bytesAt writesIn get?_of_unwritten apart_of_not_inRange apart_symm)
open ProverX64V3Clmul.Pool.GPowers (keepsAll)

@[expose] public section

/-- The slow paths' blocks, where the walk stops. -/
def stopCuts : List Nat := [314, 318, 326, 335, 342, 349, 361, 372, 380, 452, 465, 473, 501]

/-- The walk's cuts: the store that opens the dispatch (182) and the slow paths. -/
def cuts : List Nat := 182 :: stopCuts

/-- At the lock: region 0 the frame (`F`, RSP), region 1 `POOL`'s 12 bytes, region 2
`GLOBAL_PANIC_COUNT` (both read-only), region 3 the `Pool` (`POOL`'s word). -/
def lockS : SState :=
  initRo [1, 2] [672, 12, 8, 640] [(.rsp, .ptr 0 0)] [(poolLabel, 1), (globalPanicCountLabel, 2)]
    [] [(.load 1 0 8, 3, 0)]

end

set_option Elab.async false

sym_walk wLock := run code (jumpTable code) cuts 153 lockS

/-! ## The walk's facts -/

/-- At the opening: RSP the frame, R12 the `Pool`, R15 and RBP kept; the writes in the frame and the `Pool`. -/
public theorem lockFacts : wLock.S3.reg .rsp = some (.ptr 0 0) ∧ wLock.S3.reg .r12 = some (.load 1 0 8) ∧
    keepsAll wLock.S3 [.r15, .rbp] = true ∧ writesIn [0, 3] wLock.S3 = true := by
  decide +kernel

/-- What the lock writes, offset by offset: in the frame only the guard's `12` bytes at `12`, in the
`Pool` only the publication's offsets, but not the generation or `Pool::entry`; the job's words, the counters, the lock, the guard. -/
public theorem lockWrites :
    keepsOff 0 672 [(12, 24)] wLock.S3.mem = true ∧
    keepsOff 3 640 [(128, 136), (384, 392), (512, 540)] wLock.S3.mem = true ∧
    wroteAt 3 512 8 (.ptr 0 88) wLock.S3.mem = true ∧
    wroteAt 3 520 8 (.label grindVtableLabel) wLock.S3.mem = true ∧
    wroteAt 3 528 8 (.lit 512) wLock.S3.mem = true ∧ wroteAt 3 128 8 (.lit 0) wLock.S3.mem = true ∧
    wroteAt 3 384 8 (.lit 0) wLock.S3.mem = true ∧
    wroteAt 3 536 4 (.lit 1) wLock.S3.mem = true ∧
    wroteAt 0 16 8 (.bin .add .W64 (.load 1 0 8) (.lit 536)) wLock.S3.mem = true := by
  decide +kernel

/-! ## What the lock leaves -/

@[expose] public section

section
variable [Kraken.Labels]

/-- The offsets of the `Pool` that the lock writes: the publication's but the generation's and `Pool::entry`'s, which the site
writes from the opening on. -/
def LockOff (i : Nat) : Prop := 128 ≤ i ∧ i < 136 ∨ 384 ≤ i ∧ i < 392 ∨ 512 ≤ i ∧ i < 540

/-- **What the lock leaves**, from memory `d` and the registers `R`, the frame at `F`: RSP `F`, the direction flag clear,
R12 the `Pool` at `p`, R15 and RBP kept; memory kept and changed only in the lock guard's `12` bytes at
`F + 12` and in the `Pool`, there only at the lock's offsets (`LockOff`). The job's words (the
environment `F + 88`, the closure's vtable, `512` tasks), the counter and `exited` `0`, the
lock taken; the lock's address in the guard. -/
structure GLockOut (F p : BitVec 64) (R : Reg64 → BitVec 64) (d : DataMem) (m : MachineData) : Prop where
  rsp : reg m .rsp = F
  df : m.df = false
  r12 : reg m .r12 = p
  r15 : reg m .r15 = R .r15
  rbp : reg m .rbp = R .rbp
  kept : Kept d m.dmem
  same : SameOutside d m.dmem (fun q ↦ InRange (F + 12#64) 12 q ∨ InRange p poolBytes q)
  data : WordAt m.dmem (p + BitVec.ofNat 64 poolJob) 8 (frameData F).toNat
  vt : WordAt m.dmem (p + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf grindVtableLabel).toNat
  tasks : WordAt m.dmem (p + BitVec.ofNat 64 (poolJob + 16)) 8 512
  counter : WordAt m.dmem (p + BitVec.ofNat 64 poolCounter) 8 0
  exited : WordAt m.dmem (p + BitVec.ofNat 64 poolExited) 8 0
  lock : WordAt m.dmem (p + BitVec.ofNat 64 poolDispatchLock) 4 1
  lockAddr : WordAt m.dmem (F + 16#64) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat
  poolKeep : ∀ i < poolBytes, ¬ LockOff i →
    m.dmem.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)

end

/-- The frame's bytes are the dispatch's area's. -/
theorem area_of_frame {F q : BitVec 64} {ds n : Nat} (hds : ds ≤ F.toNat) (hnw : NoWrap F n)
    (hq : InRange F n q) : InRange (F - BitVec.ofNat 64 ds) (ds + n) q := by
  have hF := F.isLt
  have e : (F - BitVec.ofNat 64 ds).toNat = F.toNat - ds := by
    have h4 : ds % 2 ^ 64 = ds := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, h4]
    omega
  unfold NoWrap at hnw
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw] at hq
  have hnw' : (F - BitVec.ofNat 64 ds).toNat + (ds + n) ≤ 2 ^ 64 := by
    rw [e]; omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw', e]
  omega

/-- A frame byte off the guard's `12` bytes at `F + 12` has its offset outside `[12, 24)`. -/
theorem off_guard {F q : BitVec 64} (hnw : NoWrap F 672) (hq : InRange F 672 q)
    (hg : ¬ InRange (F + 12#64) 12 q) : ¬ (12 ≤ (q - F).toNat ∧ (q - F).toNat < 24) := by
  unfold NoWrap at hnw
  have e12 : (F + 12#64).toNat = F.toNat + 12 := toNat_add_ofNat _ _ (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw] at hq
  have hnw' : (F + 12#64).toNat + 12 ≤ 2 ^ 64 := by omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw', e12] at hg
  have e : (q - F).toNat = q.toNat - F.toNat := by
    rw [BitVec.toNat_sub]; have := q.isLt; omega
  rw [e]
  omega

/-! ## The lock -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {cell : BitVec 64} {σ : RtState} {T : Nat}
  {p wp : BitVec 64} {sc : ProverAsm.Statement.Commit.X64.Scratches} {it : BitVec 64}
  {tmpl : LeanVM.Semantics.KeccakState} {pos bits w : Nat}

/-- **The dispatch lock and the job's words**: from `DispatchPre` at directive 153, the lock taken,
the job published, to the store that opens the dispatch (directive 182) with `GLockOut`. -/
theorem lock_spec (hp : Placed code k) {st : MachineState}
    (h : DispatchPre k rt S cell σ T p wp sc it tmpl pos bits w st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 182) ∧
      GLockOut (rspOf st.data) p (reg st.data) st.data.dmem st'.data) st := by
  set F := rspOf st.data with hFdef
  set d := st.data.dmem with hd
  have PP := h.pool
  have hpa := PP.pool
  have hFnw : NoWrap F 672 := h.frameNw
  have hds : dispatchStack S ≤ F.toNat := h.stack.1
  -- A frame byte is in the dispatch's area: none of the pool's memory, no static.
  have hfr : ∀ {q}, InRange F 672 q → ¬ PoolMem p wp T d q ∧ ¬ Statics q := fun hq ↦
    let ho := h.off _ (.inl (area_of_frame hds hFnw hq))
    ⟨ho.2.1, ho.2.2.1⟩
  have hPS : ∀ i < poolStaticBytes, Statics (addrOf poolLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))
  have hGS : ∀ i < 8, Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))
  have hPm : ∀ i < poolBytes, PoolMem p wp T d (p + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨h.two, .inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)⟩
  let env : Env := { Env.ofMachine st.data [(F, 672), (addrOf poolLabel, poolStaticBytes),
    (addrOf globalPanicCountLabel, 8), (p, poolBytes)] with roRegions := [1, 2] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨h.frameMapped, hFnw⟩,
      ⟨PoolAt.staticMapped hpa, h.poolNw⟩,
      ⟨hpa.2.2.2.2.2.2.2.2.2.2.2.2.1, h.panicNw⟩,
      ⟨(PoolAt.bytes hpa).1, (PoolAt.bytes hpa).2⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne h1 h2
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have hr4' : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hr03 : r = 0 ∨ r = 3 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have h01 : Apart F 672 (addrOf poolLabel) poolStaticBytes :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ (hfr hin).2 (hPS i hi)
    have h02 : Apart F 672 (addrOf globalPanicCountLabel) 8 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ (hfr hin).2 (hGS i hi)
    have h03 : Apart F 672 p poolBytes :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ (hfr hin).1 (hPm i hi)
    have h31 : Apart p poolBytes (addrOf poolLabel) poolStaticBytes :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ PP.not_statics ⟨h.two, .inl hin⟩ (hPS i hi)
    have h32 : Apart p poolBytes (addrOf globalPanicCountLabel) 8 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ PP.not_statics ⟨h.two, .inl hin⟩ (hGS i hi)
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
      rw [BitVec.add_zero]; exact (PoolAt.static hpa).1), ofNat_toNat']
  have hm0 : Match env lockS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · show reg st.data .rsp = F + BitVec.ofInt 64 0
      rw [add_ofInt_zero]; rfl
    · show env.load 1 0 8 = p + BitVec.ofInt 64 0
      rw [hLp, add_ofInt_zero]
  have hLonce : env.load 1 8 4 = BitVec.ofNat 64 0 := eval_load (PoolAt.static hpa).2
  have hLpanic : env.load 2 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by
      show WordAt d (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
      rw [BitVec.add_zero]; exact PoolAt.noPanic hpa)
  have hLlock : env.load 3 536 4 = BitVec.ofNat 64 0 := eval_load (PoolAt.lock hpa)
  have hLpoison : env.load 3 540 1 = BitVec.ofNat 64 0 := eval_load (PoolAt.poison hpa)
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
  refine walk_then hp wLock hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    h.pc hm0 ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_once] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_panic] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_poison] at hc1; cases hc1
  · rintro ⟨d', pc⟩ ⟨hm', -, hpc'⟩
    obtain ⟨hsp, h12, hkeep, hwi⟩ := lockFacts
    obtain ⟨hfw, hpw, w512, w520, w528, w128, w384, w536, w16⟩ := lockWrites
    have hb0 : env.regions[0]? = some (F, 672) := rfl
    have hb3 : env.regions[3]? = some (p, poolBytes) := rfl
    have hsame : ∀ q, ¬ InRange (F + 12#64) 12 q → ¬ InRange p poolBytes q →
        d'.dmem.get? q = d.get? q := fun q hg hpq ↦ by
      by_cases hin : InRange F 672 q
      · have := hm'.mem 0 F 672 hb0 _ hin
        unfold memByte at this
        rw [keepsOff_none hfw hin (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
          exact off_guard hFnw hin hg), addr_of_sub'] at this
        exact this
      · refine get?_of_unwritten hm' hwf hwi fun r hr b sz hb hin' ↦ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [hb0] at hb; cases hb; exact hin hin'
        · rw [hb3] at hb; cases hb; exact hpq hin'
    have hw8 : ∀ {o : Nat} {v : Sym} {rr : Nat} {b : BitVec 64} {sz : Nat},
        env.regions[rr]? = some (b, sz) → o + 8 ≤ sz → wroteAt rr o 8 v wLock.S3.mem = true →
        WordAt d'.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
      fun hb ho hw ↦ wordAt_of_bytesAt (hm'.bytesAt_write hb ho (wroteAt_get hw))
    have hrsp : reg d' .rsp = F := (hm'.regs .rsp _ hsp).trans (add_ofInt_zero F)
    have hr12 : reg d' .r12 = p := (hm'.regs .r12 _ h12).trans hLp
    have hkr : ∀ r ∈ [Reg64.r15, .rbp], reg d' r = reg st.data r := fun r hr ↦
      ProverX64V3Clmul.Pool.Fixups.reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hr
    have hdf : d'.df = false := hm'.df.trans h.df
    have hkept : Kept d d'.dmem := fun q hq ↦ hm'.kept_ro hwf q hq
    refine .done _ ⟨hpc', hrsp, hdf, hr12, hkr .r15 (by simp), hkr .rbp (by simp), hkept,
      fun q hq ↦ hsame q (fun h ↦ hq (.inl h)) fun h ↦ hq (.inr h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi hP ↦ ?_⟩
    · have := hw8 (o := 512) (v := .ptr 0 88) hb3 (by decide) w512
      rwa [show (Sym.ptr 0 88).eval env = frameData F by
        show F + BitVec.ofInt 64 88 = F + 88#64; rfl] at this
    · exact hw8 (o := 520) (v := .label grindVtableLabel) hb3 (by decide) w520
    · exact hw8 (o := 528) (v := .lit 512) hb3 (by decide) w528
    · exact hw8 (o := 128) (v := .lit 0) hb3 (by decide) w128
    · exact hw8 (o := 384) (v := .lit 0) hb3 (by decide) w384
    · exact ProverX64V3Clmul.Pool.Fixups.wordAt_of_write hm' hb3 (off := 536) (n := 4) (by decide)
        (wroteAt_get (v := .lit 1) w536) rfl (by decide) (by decide)
    · have := hw8 (o := 16) (v := .bin .add .W64 (.load 1 0 8) (.lit 536)) hb0 (by decide) w16
      rwa [show (Sym.bin .add .W64 (.load 1 0 8) (.lit 536)).eval env =
          p + BitVec.ofNat 64 poolDispatchLock by
        show BinOp.apply .add .W64 (env.load 1 0 8) (BitVec.ofNat 64 536) = _
        rw [ProverX64V3Clmul.Trace.add_apply, hLp]; rfl] at this
    · -- The pool's other bytes: the lock's writes are at its offsets.
      have := hm'.mem 3 p poolBytes hb3 i hi
      unfold memByte at this
      rw [keepsOff_none hpw hi (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        unfold LockOff at hP
        rintro ab (rfl | rfl | rfl) <;> simp only <;> omega)] at this
      exact this
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_lock] at hc1; cases hc1

end

end

#guard_axioms lock_spec

end ProverAsm.Transcript.X64Tier.Grind.Lock
