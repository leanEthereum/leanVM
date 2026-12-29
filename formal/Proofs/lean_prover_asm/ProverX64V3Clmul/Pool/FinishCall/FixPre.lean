module

public import ProverX64V3Clmul.Pool.FinishCall.FinCtx
public import ProverX64V3Clmul.Pool.FinishCall.FixHead
public import ProverAsm.Runtime.FixupsTable

/-!
# What the first pass of `finish` needs at `L567` besides `FinPre` (x86-64)

`FinG.FixPre`: INPUT facts about the memory `F.d` at `finish`'s first block, all in one structure. They are not a proved real entry: each
field's docstring says where it is expected from, and names a supplier only where a theorem or a contract on this base states the fact.

`FixPre.inv` gives the job's invariant (`FixupsInv`) at a memory of the pass (`SiteG.Near`), once the head has written the environment's words.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier

namespace FinG

@[expose] public section

variable [Kraken.Labels] (F : FinG)

omit [Kraken.Labels] in
/-- What a segment's fixups read (`SegFixupsReads`): the outputs and the bytes `sb`. -/
def FixSegs (sb : BitVec 64 → Prop) (q : BitVec 64) : Prop := InRange F.base (584 * F.L) q ∨ sb q

/-- What the fixups read besides the environment's words: the outputs, the bytes `sb` (the fixups' buffers, the overlays' tables, the rows'
chunk entries), the trampoline's jump table. -/
def FixReads (sb : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  InRange F.base (584 * F.L) q ∨ sb q ∨ InRange (addrOf fixupsJT) 24 q

omit [Kraken.Labels] in
/-- What the fixups write: the counts that they add to. -/
def FixWrites (q : BitVec 64) : Prop := ∃ k < F.L, segReg F.fx k q

/-- **What the fixups' pass needs at `L567`** besides `FinPre`. INPUT facts, not a proved real entry; NO THEOREM ON THIS BASE STATES ANY OF THEM.
Where each is expected from:
- `wIt`: the frame's word at `64` is `IN_TASK`'s address. No supplier on this base; expected from `run`'s code before `L567`, which stores
  `__tls_get_addr`'s result there;
- `outLow`, `low`: the outputs end below `2 ^ 64`, and no byte that a segment's fixups read or write is the last address, so that no word of theirs
  wraps around. Expected from the allocator (`LiveMapped`);
- `jtNw`: the jump table does not wrap around. Expected from the link;
- `segs`: each output holds a segment's fixups and an overlay table, and `F.fx` lists the counts' addresses and the deltas (`SegFixupsAt`); the bytes
  that the trampoline reads for it are among `FixSegs`. No supplier on this base; expected from the segments' run;
- `jt`: the trampoline's jump table holds its arms. No supplier on this base; expected from the link;
- `apart`, `reads`: no count is a count of another segment, or a byte that the fixups read. No supplier on this base; expected from the segments' run
  and the allocator's separation of blocks;
- `still`: the job's bytes are data memory at `L567` and none of the runtime's, a scratch's, the stack's, `IN_TASK`'s, the pool's or its threads'. No
  supplier on this base; expected from the allocator, the link and the threads' layout;
- `pool`: with two threads or more, none of them is a static that a dispatch reads, a `WORKER_ID` or a started worker's record either. The same;
- `vt`, `vtNw`, `vtOff`: the fixups' vtable's `call` slot holds the trampoline, and is off all of these and off what the passes write. No supplier
  on this base; expected from the link. -/
structure FixPre (sb : BitVec 64 → Prop) : Prop where
  wIt : WordAt F.d (F.R + BitVec.ofNat 64 64) 8 F.it.toNat
  outLow : F.base.toNat + 584 * F.L < 2 ^ 64
  segs : ∀ k < F.L, ∃ s fp ctrl t cp nch addr, SegFixupsAt F.d (F.base + BitVec.ofNat 64 (584 * k)) s fp ctrl t cp nch addr (F.fx k) ∧
    ∀ q, SegFixupsReads (F.base + BitVec.ofNat 64 (584 * k)) fp ctrl s.fixups.size t.mask cp nch q → F.FixSegs sb q
  jtNw : NoWrap (addrOf fixupsJT) 24
  jt : ∀ i < 6, JTEntryAt F.d i
  apart : ∀ k k', k < F.L → k' < F.L → k ≠ k' → ∀ q, segReg F.fx k q → ¬ segReg F.fx k' q
  reads : ∀ q, F.FixReads sb q → ¬ F.FixWrites q
  still : ∀ q, F.FixReads sb q ∨ F.FixWrites q → F.Still q
  low : ∀ q, F.FixSegs sb q ∨ F.FixWrites q → q.toNat + 1 < 2 ^ 64
  pool : 2 ≤ F.T → ∀ q, F.FixReads sb q ∨ F.FixWrites q → ¬ PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q
  vt : WordAt F.d (addrOf Fix.fixVt + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! finishFixupsTrampoline).toBitVec.toNat
  vtNw : NoWrap (addrOf Fix.fixVt) (vtableCall + 8)
  vtOff : ∀ q, InRange (addrOf Fix.fixVt + BitVec.ofNat 64 vtableCall) 8 q → F.Still q ∧ ¬ F.PassW q ∧ ¬ scratchRet F.m0 F.S0 q

/-- The fixups' job's layout, as the head publishes it. -/
abbrev fixF (sb : BitVec 64 → Prop) : FixupsLayout := Fix.fixLayout F.R F.base F.L F.T (F.FixSegs sb)

end

public section

variable [Kraken.Labels] {F : FinG} {rt : Runtime} {sb : BitVec 64 → Prop} {d d' : DataMem}

/-! ## The job's bytes -/

omit [Kraken.Labels] in
/-- The environment's words are in `run`'s frame, at the offsets `704` to `1048`. -/
theorem env_in {a q : BitVec 64} (ha : a = (F.fixF sb).data ∨ a = (F.fixF sb).e + 8#64 ∨ a = (F.fixF sb).v ∨ a = (F.fixF sb).v + 8#64 ∨
    a = (F.fixF sb).v + 16#64) (hq : InRange a 8 q) : InRange (F.R + BitVec.ofNat 64 704) 344 q := by
  have key : ∀ {o : Nat}, 704 ≤ o → o + 8 ≤ 1048 → InRange (F.R + BitVec.ofNat 64 o) 8 q → InRange (F.R + BitVec.ofNat 64 704) 344 q :=
    fun {o} h1 h2 h ↦ inRange_sub (m := o - 704) (n := 8)
      (by rwa [ProverAsm.Runtime.add_ofNat_add_ofNat, show 704 + (o - 704) = o by omega]) (by omega) (by decide)
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact key (o := 704) (by decide) (by decide) hq
  · refine key (o := 808) (by decide) (by decide) ?_
    rwa [show F.R + BitVec.ofNat 64 808 = F.R + 800#64 + 8#64 by rw [BitVec.add_assoc]; rfl]
  · exact key (o := 1024) (by decide) (by decide) hq
  · refine key (o := 1032) (by decide) (by decide) ?_
    rwa [show F.R + BitVec.ofNat 64 1032 = F.R + 1024#64 + 8#64 by rw [BitVec.add_assoc]; rfl]
  · refine key (o := 1040) (by decide) (by decide) ?_
    rwa [show F.R + BitVec.ofNat 64 1040 = F.R + 1024#64 + 16#64 by rw [BitVec.add_assoc]; rfl]

omit [Kraken.Labels] in
/-- The environment's words survive a change of memory off them. -/
theorem env_keep (h : FinishFixupsEnvAt (F.fixF sb) d) (hs : ∀ q, InRange (F.R + BitVec.ofNat 64 704) 344 q → d'.get? q = d.get? q) :
    FinishFixupsEnvAt (F.fixF sb) d' := by
  have hw : ∀ {a v}, (a = (F.fixF sb).data ∨ a = (F.fixF sb).e + 8#64 ∨ a = (F.fixF sb).v ∨ a = (F.fixF sb).v + 8#64 ∨
      a = (F.fixF sb).v + 16#64) → WordAt d a 8 v → WordAt d' a 8 v :=
    fun ha hw ↦ hw.of_agree fun i hi ↦ hs _ (env_in ha (inRange_add (by decide) hi))
  exact ⟨hw (.inl rfl) h.data, hw (.inr (.inl rfl)) h.view, hw (.inr (.inr (.inl rfl))) h.base, hw (.inr (.inr (.inr (.inl rfl)))) h.width,
    hw (.inr (.inr (.inr (.inr rfl)))) h.len⟩

theorem fixF_reads {q : BitVec 64} (hq : (F.fixF sb).Reads q) : InRange (F.R + BitVec.ofNat 64 704) 344 q ∨ F.FixReads sb q := by
  rcases hq with ⟨a, ha, hq⟩ | hq | hq | hq
  · exact .inl (env_in ha hq)
  · exact .inr (.inl hq)
  · exact .inr (hq.imp_right .inl)
  · exact .inr (.inr (.inr hq))

theorem fixF_J {q : BitVec 64} (hq : (F.fixF sb).J F.fx q) :
    InRange (F.R + BitVec.ofNat 64 704) 344 q ∨ F.FixReads sb q ∨ F.FixWrites q :=
  hq.elim (fun hq ↦ (fixF_reads hq).imp_right .inl) fun hq ↦ .inr (.inr hq)

theorem FinPre.env_stk (h : F.FinPre rt) {q : BitVec 64} (hq : InRange (F.R + BitVec.ofNat 64 704) 344 q) : stk F.R F.S q :=
  h.stack.frame.win_stk (by decide) (by decide) hq

/-- A byte of the environment's words is above the calls' stack and the return slot. -/
theorem FinPre.env_above (h : F.FinPre rt) {q : BitVec 64} (hq : InRange (F.R + BitVec.ofNat 64 704) 344 q) :
    F.R.toNat + 704 ≤ q.toNat ∧ q.toNat < F.R.toNat + 1048 := by
  have hh := h.stack.frame.hi
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h.stack.frame.off_toNat (by decide)]; omega), h.stack.frame.off_toNat (by decide)] at hq
  omega

/-- **The job's invariant before the claims.** -/
theorem FixPre.inv (hx : F.FixPre sb) (h : F.FinPre rt) (N : F.Near d) (henv : FinishFixupsEnvAt (F.fixF sb) d) : FixupsInv F.fx (F.fixF sb) d := by
  have hout : ∀ i < 584 * F.L, F.FixReads sb (F.base + BitVec.ofNat 64 i) := fun i hi ↦ .inl (inRange_add (by have := hx.outLow; omega) hi)
  refine ⟨henv, fun k hk ↦ ?_, fun k hk x hxm i hi ↦ ?_, fun q hq k hk hs ↦ ?_, fun i hi ↦ ?_, hx.outLow, fun i hi ↦ ?_, hx.jtNw, fun q hq ↦ ?_⟩
  · obtain ⟨s, fp, ctrl, t, cp, nch, addr, hs, hr⟩ := hx.segs k hk
    exact ⟨s, fp, ctrl, t, cp, nch, addr, hs.of_agree fun q hq ↦ N.still (hx.still q (.inl ((hr q hq).imp_right .inl))), hr⟩
  · have hq : F.FixWrites (x.1 + BitVec.ofNat 64 i) := ⟨k, hk, x, hxm, inRange_add (by decide) hi⟩
    exact N.kept _ (hx.still _ (.inr hq)).m
  · rcases fixF_reads hq with hq | hq
    · exact (hx.still q (.inr ⟨k, hk, hs⟩)).stk (h.env_stk hq)
    · exact hx.reads q hq ⟨k, hk, hs⟩
  · exact N.kept _ (hx.still _ (.inl (hout i hi))).m
  · obtain ⟨v, hv, he⟩ := hx.jt i hi
    refine ⟨v, N.word (fun j hj ↦ hx.still _ (.inl (.inr (.inr ?_)))) hv, he⟩
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact inRange_add (by decide) (by omega)
  · rcases hq with ⟨a, ha, hq⟩ | hq | hq | hq
    · have := h.env_above (env_in ha hq)
      have := h.stack.frame.hi
      omega
    · exact hx.low q (.inl (.inl hq))
    · exact hx.low q (.inl hq)
    · exact hx.low q (.inr hq)

/-- The counts of different segments are apart, and none is of the dispatcher's `WORKER_ID`. -/
theorem FixPre.fixApart (hx : F.FixPre sb) (hcell : ∀ i < 8, ¬ F.FixWrites (F.cell + BitVec.ofNat 64 i)) : FixupsApart F.fx F.L F.cell :=
  ⟨hx.apart, fun k hk i hi hs ↦ hcell i hi ⟨k, hk, hs⟩⟩

theorem FinPre.cell_fix (h : F.FinPre rt) : ∀ i < 8, ¬ F.FixWrites (F.cell + BitVec.ofNat 64 i) := fun _ hi hw ↦
  (h.stat (.inr (inRange_ofLt hi))).2 (.inl hw)

/-! ## The pass's effect -/

/-- **The fixups' bytes at the end**: memory is the tasks run in order from a memory of the pass, but for what a pass leaves unstated. -/
theorem FixPre.bytes (hx : F.FixPre sb) (hcell : ∀ i < 8, ¬ F.FixWrites (F.cell + BitVec.ofNat 64 i)) (N : F.Near d) {w : Nat} (hw : 0 < w)
    (h : ∀ q, ¬ F.FixG F.σ F.lines F.d q → d'.get? q = (tasksRun (fixupsTask F.fx w F.L) ((F.L + w - 1) / w) d).get? q) :
    FixupsBytes F.fx F.L (F.FixG F.σ F.lines F.d) F.d d' := by
  have hb := fixupsBytes_of_tasksRun hw (hx.fixApart hcell) h
  have hR := segs_taskRegions (hx.fixApart hcell)
  intro q hq
  refine ⟨fun k hk hs ↦ ((hb q hq).1 k hk hs).trans (hR.reads k hk _ _ (fun p hp ↦ N.still (hx.still p (.inr ⟨k, hk, hp⟩))) q hs),
    fun hn ↦ ((hb q hq).2 hn).trans (N.same q ?_)⟩
  rintro (h' | h' | ⟨hT, h'⟩)
  · exact hq (.inl h')
  · exact hq (.inr (.inl h'))
  · exact hq (.inr (.inr (.inl ⟨hT, .inl ⟨hT, .inl h'⟩⟩)))

end

end FinG

end ProverX64V3Clmul.Pool.FinishCall
