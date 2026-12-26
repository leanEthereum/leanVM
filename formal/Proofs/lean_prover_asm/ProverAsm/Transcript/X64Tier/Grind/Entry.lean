module

public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Transcript.X64Tier.Grind.Cuts
public import ProverAsm.Transcript.X64Tier.Grind.Call
public import ProverAsm.Transcript.X64Tier.Grind.DispatchIface
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Transcript.X64Tier.Grind.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind

/-!
# `grind`'s entry, to the zero nonce's join

The entry is at `Cuts.entry` (`entry_at`): the frame (`grind`'s 672 bytes and the return address, in
the stack above its outer part) and the state, apart from the outer memory (`Out`). The walk from
the entry (`wEntry`) reaches `join0`, directly or through the copy's `duplex` (`afterDup0`), with the
copy at the frame's offset 184 a state whose nonce's absorption is the state's (`Pj0`).
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Keccak (firstNonceStack firstNonceTables)
open ProverAsm.Commit.X64 (Apart.symm Apart.sub InRange.exists)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeRustcX64.Hasher NativeProver.Transcript NativeRustcProverX64.Transcript
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wDup0 := run code (jumpTable code) cuts afterDup0.i afterDup0.S

public section

/-! ## The facts -/

/-- No heap part. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The zero nonce absorbed into `s` (`absorb` with `DS_POW_NONCE`): the grind's template. -/
@[expose] def nonced (s : Sponge) : Sponge := Id.run (absorb (m := Id) keccakF1600 s 0 dsPowNonce)

/-- Memory as at the entry but on the call's stack below the entry's RSP. -/
@[expose] def StackOnly (c : Call) (d : MachineData) : Prop := SameOutside c.m0.dmem d.dmem (scratch c.m0 c.n)

/-- At the entry: the state of the sponge (ghost 5, RDI), the direction flag clear, memory as at the
entry but on the stack. -/
@[expose] def P0 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FsAt d.dmem (g 5) c.sponge ∧ d.df = false ∧ StackOnly c d

/-- At `join0`: the state as at the entry, the copy (the frame's offset 184) a state of a sponge
whose nonce's absorption is the state's, with `p < 4` scalars waiting (ghost 30). -/
@[expose] def Pj0 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P0 c g d ∧ (g 30).toNat < 4 ∧ ∃ s, FsAt d.dmem (g 17 + BitVec.ofNat 64 184) s ∧
    s.pending.length = (g 30).toNat ∧ nonced s = nonced c.sponge

/-- After the copy's `duplex`: the state as at the entry, four scalars waited, the copy a state of
the `duplexed` sponge. -/
@[expose] def Pd0 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P0 c g d ∧ c.sponge.pending.length = 4 ∧
    FsAt d.dmem (g 17 + BitVec.ofNat 64 184) (duplexed c.sponge)

/-- With four scalars waiting, the zero nonce's absorption duplexes first. -/
theorem nonced_duplexed {s : Sponge} (h : s.pending.length = 4) : nonced (duplexed s) = nonced s := by
  simp [nonced, absorb, duplexed, duplex, h, rateScalars]

/-- The count of a state at offset `o` of a region, as the environment loads it. -/
theorem load_count_at [Kraken.Labels] {env : Env} {r o : Nat} {s : Sponge}
    (h : FsAt env.mem0 (env.base r + BitVec.ofNat 64 o) s) :
    env.load r (o + 232) 8 = BitVec.ofNat 64 s.pending.length := by
  obtain ⟨B, hB, hat⟩ := h
  have := BytesAt.drop hat 232
  rw [drop_count hB, addr_add] at this
  rw [load_word this]
  rfl

/-! ## The copy -/

/-- **The state's copy**: a walk that wrote, at the frame's offset `184 + j`, byte `j % 8` of the
state's word at `8 (j / 8)` for each `j < 240`, leaves there a state of the sponge. -/
theorem fsAt_copy [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {b0 : BitVec 64} (hb0 : env.regions[0]? = some (b0, 680)) {s : Sponge}
    (hfs : FsAt env.mem0 (env.base 1) s)
    (hfw : ∀ j < 240, findWrite 0 (184 + j) S.mem = some (.load 1 (8 * (j / 8)) 8, j % 8)) :
    FsAt d.dmem (b0 + BitVec.ofNat 64 184) s := by
  obtain ⟨B, hB, hat⟩ := hfs
  have hBl : B.length = 240 := length_stateBytes hB
  refine ⟨B, hB, fun i hi => ?_⟩
  rw [addr_add, hm.mem 0 b0 680 hb0 (184 + i) (by omega), memByte, hfw i (by omega)]
  have h := byteOf_load_bytes (env := env) (r := 1) (o := 8 * (i / 8)) (t := i % 8) hat
    (Nat.mod_lt _ (by decide)) (by omega)
  rw [show 8 * (i / 8) + i % 8 = i from Nat.div_add_mod i 8, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some] at h
  exact congrArg some h

/-! ## The frame -/

section
variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

omit [Kraken.Labels] he in
theorem n_ge (c : Call) : 672 ≤ c.n := by
  show 672 ≤ grindStack c.S
  unfold grindStack
  omega

theorem base_toNat : (rspOf c.m0 - BitVec.ofNat 64 672).toNat = (rspOf c.m0).toNat - 672 := by
  have := he.stack.1
  have := n_ge c
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem stk_toNat : c.stk.1.toNat = (rspOf c.m0).toNat - c.n := by
  have := he.stack.1
  show (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = _
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- **The frame lies in the stack, above its outer part.** -/
theorem frame_in {q : BitVec 64} (h : InRange (rspOf c.m0 - BitVec.ofNat 64 672) 680 q) :
    InRange c.stk.1 c.stk.2 q ∧ ¬InRange c.stk.1 (c.n - 672) q := by
  have h1 := he.stack.1
  have h2 := he.stack.2.1
  have hn := n_ge c
  have hg := base_toNat he
  have hs := stk_toNat he
  obtain ⟨j, hj, rfl⟩ := InRange.exists h
  have hq : (rspOf c.m0 - BitVec.ofNat 64 672 + BitVec.ofNat 64 j).toNat =
      (rspOf c.m0).toNat - 672 + j := by
    rw [toNat_add_ofNat _ _ (by omega), hg]
  have hst : c.stk.2 = c.n + 8 := rfl
  unfold InRange
  rw [BitVec.toNat_sub, hq, hs, hst]
  constructor <;> omega

/-- The frame's bytes are mapped. -/
theorem frame_mapped : Mapped c.m0.dmem (rspOf c.m0 - BitVec.ofNat 64 672) 680 := fun i hi => by
  have h1 := he.stack.1
  have h2 := he.stack.2.1
  have hn := n_ge c
  have hg := base_toNat he
  have hs := stk_toNat he
  have := he.stack.2.2 (c.n - 672 + i) (by omega)
  have e : rspOf c.m0 - BitVec.ofNat 64 c.n + BitVec.ofNat 64 (c.n - 672 + i) =
      rspOf c.m0 - BitVec.ofNat 64 672 + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    have hs' : (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = (rspOf c.m0).toNat - c.n := hs
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), hs', hg]
    omega
  rwa [e] at this

/-- A byte of the frame, mapped at the entry, is still mapped when a run releases only `c.R0`. -/
theorem frame_kept {d : DataMem} (hk : KeptRel (rtRel c.R0) c.m0.dmem d) {q : BitVec 64}
    (h : InRange (rspOf c.m0 - BitVec.ofNat 64 672) 680 q) (hm : (c.m0.dmem.get? q).isSome) :
    (d.get? q).isSome :=
  Call.kept_at hk (he.not_R0 (.inl (frame_in he h).1)) hm

/-- A byte of the stack, mapped at the entry, is still mapped when a run releases only `c.R0`. -/
theorem stk_kept {d : DataMem} (hk : KeptRel (rtRel c.R0) c.m0.dmem d) {q : BitVec 64}
    (h : InRange c.stk.1 c.stk.2 q) : (d.get? q).isSome :=
  Call.kept_at hk (he.not_R0 (.inl h)) (by
    obtain ⟨j, hj, rfl⟩ := InRange.exists h
    exact he.stack.2.2 j hj)

/-- A byte of the state, mapped at the entry, is still mapped when a run releases only `c.R0`. -/
theorem ps_kept {d : DataMem} (hk : KeptRel (rtRel c.R0) c.m0.dmem d) {q : BitVec 64}
    (h : InRange c.ps psSize q) : (d.get? q).isSome :=
  Call.kept_at hk (he.not_R0 (.inr h)) (by
    obtain ⟨j, hj, rfl⟩ := InRange.exists h
    exact he.psMap j hj)

theorem frame_nw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 672) 680 := by
  have h2 := he.stack.2.1
  have hg := base_toNat he
  unfold NoWrap
  omega

/-- The frame is apart from the state. -/
theorem frame_ps : Apart (rspOf c.m0 - BitVec.ofNat 64 672) 680 c.ps psSize := by
  have ha := he.stk_ps
  have hg := base_toNat he
  have hs := stk_toNat he
  have hn := n_ge c
  have := he.stack.1
  have hst : c.stk.2 = c.n + 8 := rfl
  unfold Apart at *
  rw [hst, hs] at ha
  omega

/-- **`TOPOLOGY`'s bytes the code reads** are shared memory (`GrindShared`): none of the call's
stack, tables, state, blocks or scratches, not the runtime's, and no outer memory. -/
theorem topo {q : BitVec 64} (hq : InRange (addrOf topologyLabel) topoBytes q) :
    ¬InRegions (c.stk :: c.rest ++ c.sc.regions c.T) q ∧ ¬c.σ.own q ∧ ¬Out c q := by
  obtain ⟨hreg, hown⟩ := he.shared q (.inl (.inr (.inl (InRange.mono hq (by decide)))))
  refine ⟨hreg, hown, ?_⟩
  rintro (h | h | h | (⟨i, hi, hs⟩ | h | h) | ⟨b, hb, h⟩)
  · exact hreg ⟨_, List.mem_append_left _ (List.mem_cons_self ..),
      InRange.mono h (show c.n - 672 ≤ c.n + 8 by omega)⟩
  · exact hown h
  · exact (he.pool_statics h.2).1 (.inl (InRange.mono hq (by decide)))
  · simp only [InScratch] at hs
    rcases hs with hs | hs
    · exact hreg ⟨_, List.mem_append_right _
        (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩), hs⟩
    · exact hreg ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩), hs⟩
  · exact hown h
  · obtain ⟨j, hj, rfl⟩ := InRange.exists hq
    have := ProverX64V3Clmul.Runtime.TopologyAt.mapped he.ready.1.1 j hj
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at this
    exact absurd this (by decide)
  · exact hreg ⟨b, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb))))),
      h⟩

/-- The frame is apart from `TOPOLOGY`'s bytes. -/
theorem frame_topo : Apart (rspOf c.m0 - BitVec.ofNat 64 672) 680 (addrOf topologyLabel) 20 :=
  apart_of_bytes (by decide) (by decide) (frame_nw he) fun i hi h =>
    (topo he h).1 ⟨_, List.mem_append_left _ (List.mem_cons_self ..), (frame_in he (inRange_add _ hi)).1⟩

omit [Kraken.Labels] he in
/-- The stack holds `duplex`'s below the frame. -/
theorem n_dup (c : Call) : 672 + duplexStack ≤ c.n := by
  have h1 : duplexStack = 296 := rfl
  have h2 : ProverAsm.Statement.Keccak.firstNonceStack = 2680 := rfl
  show 672 + duplexStack ≤ grindStack c.S
  unfold grindStack
  omega

/-- The frame is apart from the tables, the state and its blocks. -/
theorem frame_rest {r : Region} (hr : r ∈ c.rest) :
    Apart (rspOf c.m0 - BitVec.ofNat 64 672) 680 r.1 r.2 := by
  have ha := he.stk_apart r hr
  have hg := base_toNat he
  have hs := stk_toNat he
  have hn := n_ge c
  have := he.stack.1
  have hst : c.stk.2 = c.n + 8 := rfl
  rw [hst] at ha
  refine Apart.sub ha (by rw [hs, hg]; omega) (by rw [hs, hg]; omega)

/-- The window's dispatch area, at `F` the entry's RSP less 664 (RSP after the prologue), lies in the
call's stack. -/
theorem area_stk {q : BitVec 64}
    (h : InRange (dispatchArea c.S (rspOf c.m0 - BitVec.ofNat 64 664)).1
      (dispatchArea c.S (rspOf c.m0 - BitVec.ofNat 64 664)).2 q) :
    InRange c.stk.1 c.stk.2 q := by
  have h1 := he.stack.1
  have h2 := he.stack.2.1
  have hs := stk_toNat he
  have hn : 672 + c.S + drainFrame ≤ c.n := by
    show 672 + c.S + drainFrame ≤ grindStack c.S
    unfold grindStack
    have := Nat.le_max_right (max duplexStack firstNonceStack) (c.S + drainFrame)
    omega
  have hst : c.stk.2 = c.n + 8 := rfl
  have hF : (rspOf c.m0 - BitVec.ofNat 64 664).toNat = (rspOf c.m0).toNat - 664 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hA : (rspOf c.m0 - BitVec.ofNat 64 664 - BitVec.ofNat 64 (dispatchStack c.S)).toNat =
      (rspOf c.m0).toNat - 664 - dispatchStack c.S := by
    rw [BitVec.toNat_sub, hF, BitVec.toNat_ofNat]
    have : dispatchStack c.S = c.S + drainFrame + 8 := rfl
    omega
  have : dispatchStack c.S = c.S + drainFrame + 8 := rfl
  refine inRange_sub h ?_ ?_
  · show c.stk.1.toNat ≤ (rspOf c.m0 - BitVec.ofNat 64 664 - BitVec.ofNat 64 (dispatchStack c.S)).toNat
    rw [hA, hs]; omega
  · show (rspOf c.m0 - BitVec.ofNat 64 664 - BitVec.ofNat 64 (dispatchStack c.S)).toNat +
      (dispatchStack c.S + frameBytes) ≤ c.stk.1.toNat + c.stk.2
    rw [hA, hs, hst]
    show _ + (dispatchStack c.S + 672) ≤ _
    omega

omit he in
/-- **The bytes a dispatch reads and `IN_TASK` are shared memory** (`GrindShared`). -/
theorem grindShared_of_reads {q : BitVec 64}
    (hq : DispatchReads c.p c.wp c.T c.cell c.m0.dmem q ∨ InRange c.it 1 q) :
    GrindShared c.p c.wp c.T c.tb c.cell c.m0.dmem q := by
  rcases hq with (h | h | h | h | h) | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl (InRange.mono h (by decide))))
  · exact .inl (.inr (.inr (.inl (InRange.mono h (by decide)))))
  · exact .inl (.inr (.inr (.inr h)))
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- **`grind`'s entry gives the window dispatch's memory facts** (`DispatchPre`'s `vt`, `vtPool`,
`tablesOff` and `shared`) at the frame `F`, the entry's RSP less 664: the vtable's `call` slot and its
bytes none of the pool's; the tables apart from the dispatch's stack and frame (`TablesAt`'s stack
apartness); the bytes a dispatch reads and `IN_TASK` apart from the scratches,
the tables and that area, and not the runtime's (`GrindShared`'s clause). -/
theorem dispatchPre_of_grindPre :
    VtableSlotAt c.m0.dmem (addrOf grindVtableLabel) vtableCall (Kraken.label! grindClaimSym) ∧
    (∀ i < 48, ¬ PoolMem c.p c.wp c.T c.m0.dmem (addrOf grindVtableLabel + BitVec.ofNat 64 i)) ∧
    (∀ q, InRange (dispatchArea c.S (rspOf c.m0 - BitVec.ofNat 64 664)).1
        (dispatchArea c.S (rspOf c.m0 - BitVec.ofNat 64 664)).2 q →
      ¬ InRegions (tableRegions firstNonceTables) q) ∧
    (∀ q, DispatchReads c.p c.wp c.T c.cell c.m0.dmem q ∨ InRange c.it 1 q →
      ¬ InRegions (c.sc.regions c.T ++ tableRegions firstNonceTables) q ∧ ¬ c.σ.own q ∧
        ¬ InRange (dispatchArea c.S (rspOf c.m0 - BitVec.ofNat 64 664)).1
          (dispatchArea c.S (rspOf c.m0 - BitVec.ofNat 64 664)).2 q) := by
  have hrest : ∀ q, InRegions (tableRegions firstNonceTables) q → InRegions c.rest q :=
    fun q ⟨r, hr, h⟩ => ⟨r, List.mem_append_left _ hr, h⟩
  refine ⟨he.vt, he.vtPool, fun q hq ⟨r, hr, hin⟩ => ?_, fun q hq => ?_⟩
  · have hs := area_stk he hq
    have hr' : r ∈ c.rest := List.mem_append_left _ hr
    have hnw : NoWrap r.1 r.2 :=
      Disjoint.noWrap he.disj r (List.mem_cons_of_mem _ hr')
    obtain ⟨j, hj, rfl⟩ := InRange.exists hin
    exact not_inRange_of_apart (Apart.symm (he.stk_apart r hr')) hnw he.stk_nw hj hs
  · obtain ⟨hreg, hown⟩ := he.shared q (grindShared_of_reads hq)
    refine ⟨fun ⟨r, hr, hin⟩ => hreg ⟨r, ?_, hin⟩, hown, fun ha => hreg ⟨c.stk, ?_, area_stk he ha⟩⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_right _ hr
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ hr))
    · exact List.mem_append_left _ (List.mem_cons_self ..)

/-- `len` bytes `o` below the entry's RSP, `len ≤ o ≤ n`, are the call's scratch stack. -/
theorem below_scratch {a : BitVec 64} {o len : Nat} (ha : a = rspOf c.m0 - BitVec.ofNat 64 o)
    (ho : o ≤ c.n) (hlen : len ≤ o) {q : BitVec 64} (h : InRange a len q) : scratch c.m0 c.n q := by
  have h1 := he.stack.1
  have h2 := he.stack.2.1
  have hat : a.toNat = (rspOf c.m0).toNat - o := by
    rw [ha, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hs : (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = (rspOf c.m0).toNat - c.n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold scratch
  exact inRange_sub h (by rw [hs, hat]; omega) (by rw [hs, hat]; omega)

omit [Kraken.Labels] he in
theorem rcBytes_length : ProverAsm.Statement.Keccak.rcBytes.length = 192 := by
  rw [ProverAsm.Statement.Keccak.rcBytes, List.length_flatMap]
  simp only [NativeRustc.length_wordBytes]
  rfl

omit he in
/-- The round constants are among `first_nonce`'s tables. -/
theorem rc_tables : (Statement.TranscriptTier.rcAddr, rcSize) ∈ tableRegions firstNonceTables := by
  have h : (Statement.TranscriptTier.rcAddr, rcSize) =
      ((Kraken.label! ProverAsm.Statement.Keccak.rcLabel).toBitVec,
        ProverAsm.Statement.Keccak.rcBytes.length) := by
    rw [rcBytes_length]
  rw [h]
  exact List.mem_cons_self ..

omit he in
/-- The round constants are among the regions the stack is apart from. -/
theorem rc_rest : (Statement.TranscriptTier.rcAddr, rcSize) ∈ c.rest :=
  List.mem_append_left _ rc_tables

end

section
variable [Host] {k : Nat} {c : Call} (he : Entry c)
include he

/-- **The entry, at `Cuts.entry`**. -/
theorem entry_at {P : (Nat → BitVec 64) → MachineData → Prop}
    (hP : P (entryG c.m0 672 labs0) c.m0) :
    At2 k c.m0 672 (Out c) NoH entry P (entryG c.m0 672 labs0) ⟨c.m0, Host.addrOf k⟩ := by
  have hg17 : entryG c.m0 672 labs0 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [entryG_low (by decide)]; rfl
  have hg5 : entryG c.m0 672 labs0 5 = c.ps := by
    rw [entryG_low (by decide)]; exact fixedG_reg c.m0 672 .rdi
  have hg18 : entryG c.m0 672 labs0 18 = addrOf topologyLabel := by
    unfold entryG; rw [dite_eq_left (by decide)]; rfl
  have hwf : (entry.envAt k (entryG c.m0 672 labs0) c.m0).WFRo := by
    refine Env.wf_of_ro ?_ ?_
    · show AllOf _ [(entryG c.m0 672 labs0 17, 680), (entryG c.m0 672 labs0 5, 288),
        (entryG c.m0 672 labs0 18, 20)]
      rw [hg17, hg5, hg18]
      exact ⟨⟨frame_mapped he, frame_nw he⟩, ⟨he.psMap, he.ps_nw⟩,
        ⟨ProverX64V3Clmul.Runtime.TopologyAt.mapped he.ready.1.1, he.topoNw⟩, trivial⟩
    · intro r r' b b' n n' hro hne hb hb'
      have hL : (entry.envAt k (entryG c.m0 672 labs0) c.m0).regions =
          [(entryG c.m0 672 labs0 17, 680), (entryG c.m0 672 labs0 5, 288),
            (entryG c.m0 672 labs0 18, 20)] := rfl
      have hR : (entry.envAt k (entryG c.m0 672 labs0) c.m0).roRegions = [1, 2] := rfl
      rw [hL] at hb hb'
      rw [hR] at hro
      match r, r', hb, hb' with
      | 0, 1, hb, hb' =>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
          Prod.mk.injEq] at hb hb'
        obtain ⟨rfl, rfl⟩ := hb
        obtain ⟨rfl, rfl⟩ := hb'
        rw [hg17, hg5]
        exact frame_ps he
      | 0, 2, hb, hb' =>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
          Prod.mk.injEq] at hb hb'
        obtain ⟨rfl, rfl⟩ := hb
        obtain ⟨rfl, rfl⟩ := hb'
        rw [hg17, hg18]
        exact frame_topo he
      | 1, _, _, _ => simp at hro
      | 2, _, _, _ => simp at hro
      | 0, 0, _, _ => exact absurd rfl hne
      | r + 3, _, hb, _ => simp at hb
      | 0, r' + 3, _, hb' => simp at hb'
  refine At2.entry2 (rest := [(Reg64.rdi.idx, 288)]) (labs := labs0) (lw := []) (ret := 36)
    (ro := [1, 2]) hwf (fun w hw => by cases hw) (fun r b n hr i hi => ?_) hP
  match r, hr with
  | 0, hr =>
    have : (some (entryG c.m0 672 labs0 17, 680) : Option (BitVec 64 × Nat)) = some (b, n) := hr
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [hg17]
    have h := frame_in he (inRange_add _ hi)
    exact he.not_out (.inl h.1) h.2
  | 1, hr =>
    have : (some (entryG c.m0 672 labs0 5, 288) : Option (BitVec 64 × Nat)) = some (b, n) := hr
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [hg5]
    have hin : InRange c.ps psSize (c.ps + BitVec.ofNat 64 i) := inRange_add _ hi
    refine he.not_out (.inr hin) fun hl => ?_
    obtain ⟨j, hj, e⟩ := InRange.exists (InRange.mono hl (show c.n - 672 ≤ c.stk.2 by
      show c.n - 672 ≤ c.n + 8; omega))
    exact not_inRange_of_apart he.stk_ps he.stk_nw he.ps_nw hj (e ▸ hin)
  | 2, hr =>
    have : (some (entryG c.m0 672 labs0 18, 20) : Option (BitVec 64 × Nat)) = some (b, n) := hr
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [hg18]
    exact (topo he (inRange_add _ hi)).2.2
  | r + 3, hr =>
    simp only [Cut2.entry, Cut.entry, Cut.regions] at hr
    simp [labs0] at hr

omit he in
/-- **After the copy's `duplex`, to `join0`**: the count reloaded, zero. -/
theorem dup0_join (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) NoH afterDup0 (Pd0 c) g st) {R : MachineState → Prop}
    (kJ : ∀ g st, At2 k c.m0 672 (Out c) NoH join0 (Pj0 c) g st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨hfs, hdf, hstk⟩, h4, hcp⟩ := hA.p
  have hcnt : (afterDup0.envAt k g st.data).load 0 416 8 = BitVec.ofNat 64 0 :=
    load_count_at (o := 184) (s := duplexed c.sponge) hcp
  refine At2.walk hp hA wDup0 (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hsame := hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)
  have none : ∀ {a : BitVec 64}, ¬InLim (afterDup0.envAt k g st.data) [] a := fun ⟨_, hq, _⟩ => by
    cases hq
  refine kJ _ _ (hA.next (B := join0) hm hpc (σ := [(30, .load 0 416 8)]) (p := 3) (lim := [])
    (by decide +kernel) (fresh2_none (by decide : join0.rs.length ≤ 3)) (fun q hq => by cases hq)
    (fun q hq => ?_)
    (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel)
      (h.elim id False.elim)))
    ⟨⟨FsAt.keep hfs hsame fun _ _ => none, hm.df.trans hdf,
      (hstk.trans hsame).mono fun a h => h.elim id fun h => (none h).elim⟩, ?_, duplexed c.sponge,
      FsAt.keep hcp hsame fun _ _ => none, ?_, nonced_duplexed h4⟩)
  · simp only [join0, List.mem_singleton] at hq
    subst hq
    show ((afterDup0.envAt k g st.data).load 0 416 8).toNat < 4
    rw [hcnt]; decide
  · show ((afterDup0.envAt k g st.data).load 0 416 8).toNat < 4
    rw [hcnt]; decide
  · show 0 = ((afterDup0.envAt k g st.data).load 0 416 8).toNat
    rw [hcnt]; rfl


/-- **The copy's `duplex`**, four scalars waiting: the copy (the frame's offset 184) a state of the
sponge, its output at 424, its stack below the frame (outer memory); then `afterDup0` with the copy
the `duplexed` sponge's. -/
theorem dup0_call (hD : DuplexSpec)
    (hA : At2 k c.m0 672 (Out c) NoH entry (P0 c) (entryG c.m0 672 labs0) ⟨c.m0, Host.addrOf k⟩)
    (hfsE : FsAt (entry.envAt k (entryG c.m0 672 labs0) c.m0).mem0
      ((entry.envAt k (entryG c.m0 672 labs0) c.m0).base 1) c.sponge)
    (h4 : c.sponge.pending.length = 4) {st1 : MachineState}
    (hm : Match (entry.envAt k (entryG c.m0 672 labs0) c.m0) wEntry.S2 st1.data)
    (hpc : Stop.Ok (entry.envAt k (entryG c.m0 672 labs0) c.m0) k st1 (.call duplexSym 36)) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g, At2 k c.m0 672 (Out c) NoH afterDup0 (Pd0 c) g st2) st1 := by
  have hg17 : entryG c.m0 672 labs0 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [entryG_low (by decide)]; rfl
  have hg5 : entryG c.m0 672 labs0 5 = c.ps := by
    rw [entryG_low (by decide)]; exact fixedG_reg c.m0 672 .rdi
  generalize hBdef : rspOf c.m0 - BitVec.ofNat 64 672 = B at hg17
  have hB : B.toNat = (rspOf c.m0).toNat - 672 := hBdef ▸ base_toNat he
  have hst := he.stack
  have hn0 : c.n ≤ (rspOf c.m0).toNat := hst.1
  have hrsp8 : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := hst.2.1
  have hn := n_dup c
  have hDS : duplexStack = 296 := rfl
  have hs := stk_toNat he
  have hstk2 : c.stk.2 = c.n + 8 := rfl
  have hfp := frame_ps he
  rw [hBdef] at hfp
  have hsp := he.stk_ps
  have hpnw := he.ps_nw
  have hrc := he.stk_apart _ (rc_rest (c := c))
  have hrcnw : NoWrap Statement.TranscriptTier.rcAddr rcSize :=
    Disjoint.noWrap he.disj _ (List.mem_cons_of_mem _ (rc_rest (c := c)))
  have hRS : rcSize = 192 := rfl
  have hPS : psSize = 288 := rfl
  have hSS : scalarSize = 24 := rfl
  have hStS : stateSize = 240 := rfl
  have hrc' : Apart c.stk.1 (c.n + 8) Statement.TranscriptTier.rcAddr 192 := hrc
  have hrcnw' : NoWrap Statement.TranscriptTier.rcAddr 192 := hrcnw
  have hBnw : NoWrap B 680 := by unfold NoWrap; omega
  have t184 : (B + BitVec.ofNat 64 184).toNat = B.toNat + 184 := toNat_add_ofNat _ _ (by omega)
  have t424 : (B + BitVec.ofNat 64 424).toNat = B.toNat + 424 := toNat_add_ofNat _ _ (by omega)
  have t296 : (B - BitVec.ofNat 64 296).toNat = B.toNat - 296 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hk1 : Kept c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hs1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 672)]) (by decide +kernel)
  have hrsp1 : rspOf st1.data = B := by
    rw [show rspOf st1.data = _ from (hm.regs .rsp (.ptr 0 0) rfl).trans (eval_ptr (sz := 680) rfl 0),
      hg17]
    exact BitVec.add_zero _
  have hrsi1 : reg st1.data .rsi = B + BitVec.ofNat 64 184 := by
    rw [show reg st1.data .rsi = _ from (hm.regs .rsi (.ptr 0 184) rfl).trans
      (eval_ptr (sz := 680) rfl 184), hg17]
  have hrdi1 : reg st1.data .rdi = B + BitVec.ofNat 64 424 := by
    rw [show reg st1.data .rdi = _ from (hm.regs .rdi (.ptr 0 424) rfl).trans
      (eval_ptr (sz := 680) rfl 424), hg17]
  -- The frame's writes: not the state, not the round constants.
  have hlim : ∀ {a : BitVec 64}, InLim (entry.envAt k (entryG c.m0 672 labs0) c.m0) [(0, 0, 672)] a →
      InRange B 672 a := fun h => by
    have := inLim_single (env := entry.envAt k (entryG c.m0 672 labs0) c.m0) (r := 0) (b := B)
      (sz := 680) (by rw [← hg17]; rfl) (by unfold NoWrap; omega) h
    exact this
  have hps1 : FsAt st1.data.dmem c.ps c.sponge := FsAt.keep he.fs hs1 fun i hi h =>
    not_inRange_of_apart (Apart.symm hfp) hpnw hBnw
      (Nat.lt_of_lt_of_le hi (by decide)) (InRange.mono (m := 680) (hlim h) (by decide))
  have hpre : DuplexPre c.sponge st1.data := by
    refine ⟨hm.df.trans he.df, ⟨by rw [hrsp1]; omega, by rw [hrsp1]; omega, fun i hi => hk1 _ ?_⟩,
      BytesAt.keep he.rc hs1 fun i hi h => not_inRange_of_apart (Apart.symm ?_) hrcnw
        hBnw (by rw [rcBytes_length] at hi; exact hi) (InRange.mono (m := 680) (hlim h) (by decide)),
      ?_, ?_, ?_⟩
    · have := hst.2.2 (c.n - 968 + i) (by omega)
      have e : rspOf c.m0 - BitVec.ofNat 64 c.n + BitVec.ofNat 64 (c.n - 968 + i) =
          rspOf st1.data - BitVec.ofNat 64 duplexStack + BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        have hs' : (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = (rspOf c.m0).toNat - c.n := hs
        rw [hrsp1, hDS, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), hs', t296]
        omega
      rwa [e] at this
    · unfold Apart at hrc' ⊢
      rw [hs] at hrc'
      omega
    · rw [hrsi1]
      have := fsAt_copy hm rfl hfsE (by decide +kernel)
      rwa [hg17] at this
    · rw [hrdi1]
      intro i hi
      rw [addr_add]
      exact hk1 _ ((hBdef ▸ frame_mapped he : Mapped c.m0.dmem B 680) (424 + i) (by omega))
    · have hsr : stackRegion st1.data duplexStack = (B - BitVec.ofNat 64 296, 304) := by
        unfold stackRegion
        rw [hrsp1]
      rw [hrsi1, hrdi1, hsr]
      have hrc2 := hrc'
      unfold Apart at hrc2
      rw [hs] at hrc2
      refine disjoint4_iff.mpr ⟨⟨?_, hrcnw, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [NoWrap, Apart, hRS, hStS, hSS] <;> omega
  -- The callee's writes: the copy, its output (in the frame), its stack (outer memory).
  have hsc : ∀ a, scratch st1.data duplexStack a → InRange (B - BitVec.ofNat 64 296) 296 a :=
    fun a h => by unfold scratch at h; rwa [hrsp1, hDS] at h
  have hout : ∀ a, scratch st1.data duplexStack a → Out c a := fun a h =>
    .inl (inRange_sub (hsc a h) (by rw [t296, hs]; omega) (by rw [t296, hs]; omega))
  have hrc' : ∀ a, scratch st1.data duplexStack a → Out c a ∨ Unm c.m0 a := fun a h => .inl (hout a h)
  refine At2.call (B := afterDup0) (H' := NoH) (P' := Pd0 c) hA hm hpc (hD c.sponge) hpre rfl
    (σ := []) (res := []) (resM := []) (p := 3) (lim := [(0, 0, 672)]) (clim := [(0, 184, 448)])
    (cp := []) (Rc := scratch st1.data duplexStack) (by decide +kernel) (fun st2 hq => ?_) |>.mono
    fun st2 h => ⟨_, h⟩
  obtain ⟨-, hfs2, hso, hsv, hdf2⟩ := hq
  rw [hrsi1, hrdi1] at hso
  rw [hrsi1] at hfs2
  have hframe : ∀ a, InRange (B + BitVec.ofNat 64 184) stateSize a ∨
      InRange (B + BitVec.ofNat 64 424) scalarSize a →
      InLim (entry.envAt k (entryG c.m0 672 labs0) c.m0) [(0, 184, 448)] a := fun a h => by
    have hb0 : (entry.envAt k (entryG c.m0 672 labs0) c.m0).regions[0]? = some (B, 680) := by
      rw [← hg17]; rfl
    rcases h with h | h
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      refine ⟨_, List.mem_singleton_self _, B, 680, hb0, ?_, ?_⟩ <;>
        simp only [addr_add, toNat_add_ofNat _ _ (show B.toNat + (184 + j) < 2 ^ 64 by omega)] <;>
        omega
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      refine ⟨_, List.mem_singleton_self _, B, 680, hb0, ?_, ?_⟩ <;>
        simp only [addr_add, toNat_add_ofNat _ _ (show B.toNat + (424 + j) < 2 ^ 64 by omega)] <;>
        omega
  have hg' : ∀ j, gC [] [] [] (entry.envAt k (entryG c.m0 672 labs0) c.m0) st2.data j =
      entryG c.m0 672 labs0 j := fun j => (gC_gok [] [] [] _ _ j (by simp [exOf])).trans rfl
  refine ⟨⟨hso.mono fun a h => ?_, hrc', fun r b n hr i hi h => ?_, hsv.2, hsv.1⟩,
    (fun cc hc => by cases hc), fresh2_none (by decide : afterDup0.rs.length ≤ 3),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel)
      (h.elim id False.elim)), ⟨⟨?_, hdf2, ?_⟩, h4, ?_⟩⟩
  · rcases h with h | h | h
    · exact .inl (hframe a (.inl h))
    · exact .inl (hframe a (.inr h))
    · exact .inr (.inl h)
  · -- The callee's stack is apart from the frame and the state.
    have hL : (entry.envAt k (entryG c.m0 672 labs0) c.m0).regions =
        [(entryG c.m0 672 labs0 17, 680), (entryG c.m0 672 labs0 5, 288),
          (entryG c.m0 672 labs0 18, 20)] := rfl
    rw [hL] at hr
    have h' := hsc _ h
    match r, hr with
    | 0, hr =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hg17] at h'
      exact not_inRange_of_apart (show Apart B 680 (B - BitVec.ofNat 64 296) 296 by
        unfold Apart; omega) (by unfold NoWrap; omega) (by unfold NoWrap; omega) hi h'
    | 1, hr =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hg5] at h'
      exact not_inRange_of_apart (show Apart c.ps 288 (B - BitVec.ofNat 64 296) 296 by
        unfold Apart at hsp ⊢; rw [hstk2, hs] at hsp; omega) hpnw (by unfold NoWrap; omega) hi h'
    | 2, hr =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have hg18 : entryG c.m0 672 labs0 18 = addrOf topologyLabel := by
        unfold entryG; rw [dite_eq_left (by decide)]; rfl
      rw [hg18] at h
      exact (topo he (inRange_add _ hi)).2.2 (hout _ h)
    | r + 3, hr => simp at hr
  · show FsAt st2.data.dmem (gC [] [] [] _ st2.data 5) c.sponge
    rw [hg' 5, hg5]
    refine FsAt.keep hps1 hso fun i hi h => ?_
    rcases h with h | h | h
    · exact not_inRange_of_apart (show Apart c.ps 288 (B + BitVec.ofNat 64 184) 240 by
        unfold Apart at hfp ⊢; omega) hpnw (by unfold NoWrap; omega)
        (Nat.lt_of_lt_of_le hi (by decide)) h
    · exact not_inRange_of_apart (show Apart c.ps 288 (B + BitVec.ofNat 64 424) 24 by
        unfold Apart at hfp ⊢; omega) hpnw (by unfold NoWrap; omega)
        (Nat.lt_of_lt_of_le hi (by decide)) h
    · exact not_inRange_of_apart (show Apart c.ps 288 (B - BitVec.ofNat 64 296) 296 by
        unfold Apart at hsp ⊢; rw [hstk2, hs] at hsp; omega) hpnw (by unfold NoWrap; omega)
        (Nat.lt_of_lt_of_le hi (by decide)) (hsc _ h)
  · -- Memory: the frame and the callee's stack, below the entry's RSP.
    have hfr : ∀ {a : BitVec 64}, InRange B 672 a → scratch c.m0 c.n a :=
      below_scratch he hBdef.symm (n_ge c) (le_refl _)
    have hstk0 : StackOnly c st1.data := hs1.mono fun a h => hfr (InRange.mono (m := 672) (hlim h)
      (le_refl _))
    refine (hstk0.trans hso).mono fun a h => h.elim id fun h => ?_
    rcases h with h | h | h
    · exact hfr (inRange_sub h (by rw [t184]; omega) (by rw [t184]; omega))
    · exact hfr (inRange_sub h (by rw [t424]; omega) (by rw [t424]; omega))
    · exact below_scratch he (show B - BitVec.ofNat 64 296 = rspOf c.m0 - BitVec.ofNat 64 968 by
        apply BitVec.eq_of_toNat_eq; rw [t296, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
        (by have := n_dup c; omega) (by omega) (hsc _ h)
  · show FsAt st2.data.dmem (gC [] [] [] _ st2.data 17 + BitVec.ofNat 64 184) (duplexed c.sponge)
    rw [hg' 17, hg17]
    exact hfs2

/-- **From the entry to `join0`**: the ground is empty, so no panic; with four scalars waiting the
copy's `duplex` (`dup0_call`), then `dup0_join`; the copy a state whose zero nonce's absorption is
the state's. -/
theorem entry_join (hp : Placed code k) (hD : DuplexSpec) {R : MachineState → Prop}
    (kJ : ∀ g st, At2 k c.m0 672 (Out c) NoH join0 (Pj0 c) g st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨c.m0, Host.addrOf k⟩ := by
  have hg5 : entryG c.m0 672 labs0 5 = c.ps := by
    rw [entryG_low (by decide)]; exact fixedG_reg c.m0 672 .rdi
  have hA : At2 k c.m0 672 (Out c) NoH entry (P0 c) (entryG c.m0 672 labs0) ⟨c.m0, Host.addrOf k⟩ :=
    entry_at he ⟨by rw [hg5]; exact he.fs, he.df, SameOutside.refl _ _⟩
  have hfsE : FsAt (entry.envAt k (entryG c.m0 672 labs0) c.m0).mem0
      ((entry.envAt k (entryG c.m0 672 labs0) c.m0).base 1) c.sponge := by
    show FsAt c.m0.dmem (entryG c.m0 672 labs0 5) c.sponge
    rw [hg5]; exact he.fs
  have htag := load_tag hfsE he.ground
  have hcount := load_count hfsE
  refine At2.walk hp hA wEntry (by simp [AllOf, Stop.RetOk]; rfl)
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- The ground taken: unreachable.
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, htag] at hc
    exact absurd hc.1 (by decide)
  · -- Fewer than four scalars wait: `join0`, the copy the state's.
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, htag, hcount] at hc
    have h4 := FsAt.count_le he.fs
    have hlt : c.sponge.pending.length < 4 := by
      rcases Nat.lt_or_ge c.sponge.pending.length 4 with h | h
      · exact h
      · exfalso
        have h' : c.sponge.pending.length = 4 := by omega
        rw [h'] at hc
        exact absurd hc (by decide)
    have hcN : (BitVec.ofNat 64 c.sponge.pending.length).toNat = c.sponge.pending.length := by
      rw [BitVec.toNat_ofNat]; omega
    have hsame := hm.sameOutside_within hA.wf (lim := [(0, 0, 672)]) (by decide +kernel)
    refine kJ _ _ (hA.next (B := join0) hm hpc (σ := [(30, .load 1 232 8)]) (p := 3)
      (lim := [(0, 0, 672)]) (by decide +kernel) (fresh2_none (by decide : join0.rs.length ≤ 3))
      (fun q hq => by cases hq) (fun q hq => ?_)
      (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel)
        (h.elim id False.elim)))
      ⟨⟨?_, hm.df.trans he.df, hsame.mono fun a h => ?_⟩, ?_, c.sponge, ?_, ?_, rfl⟩)
    · simp only [join0, List.mem_singleton] at hq
      subst hq
      show ((entry.envAt k (entryG c.m0 672 labs0) c.m0).load 1 232 8).toNat < 4
      rw [hcount, hcN]; exact hlt
    · show FsAt st'.data.dmem (entryG c.m0 672 labs0 5) c.sponge
      rw [hg5]
      refine FsAt.keep he.fs hsame fun i hj => ?_
      have := not_inLim hA.wf (r' := 1) (hi := 240) (lim := [(0, 0, 672)]) rfl (by decide)
        (by decide +kernel) (Nat.zero_le _) hj
      have e : entryG c.m0 672 labs0 (Reg64.rdi.idx, 288).1 = c.ps := hg5
      rw [e] at this
      exact this
    · have hg17 : entryG c.m0 672 labs0 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
        rw [entryG_low (by decide)]; rfl
      have h1 := he.stack.1
      have hB := base_toNat he
      refine below_scratch he rfl (n_ge c) (le_refl _) (InRange.mono (m := 672)
        (inLim_single (env := entry.envAt k (entryG c.m0 672 labs0) c.m0) (r := 0)
          (b := rspOf c.m0 - BitVec.ofNat 64 672) (sz := 680) (by rw [← hg17]; rfl)
          (by unfold NoWrap; omega) h) (le_refl _))
    · show ((entry.envAt k (entryG c.m0 672 labs0) c.m0).load 1 232 8).toNat < 4
      rw [hcount, hcN]; exact hlt
    · exact fsAt_copy hm rfl hfsE (by decide +kernel)
    · show _ = ((entry.envAt k (entryG c.m0 672 labs0) c.m0).load 1 232 8).toNat
      rw [hcount, hcN]
  · -- Four scalars wait: the copy's `duplex`, then `join0`.
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, htag, hcount] at hc
    have hlt : c.sponge.pending.length < 2 ^ 64 := by have := FsAt.count_le he.fs; omega
    have h4 : c.sponge.pending.length = 4 := by
      have e := hc.1
      simp only [Bool.not_eq_false', beq_iff_eq] at e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
      exact this
    exact Eventually.bind (dup0_call he hD hA hfsE h4 hm hpc) fun st2 ⟨_, hA2⟩ => dup0_join hp hA2 kJ

end

end

end ProverAsm.Transcript.X64Tier.Grind
