module

public import ProverAsm.Transcript.X64Tier.AddScalar.Reserve
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.At
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddScalar
public meta import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public meta import NativeRustcProverX64.Transcript.Proof.ObserveExec
public meta import ProverAsm.Transcript.X64Tier.AddScalar.Cuts

/-!
# `ProverState::add_scalar` of the x86v3clmul tier

**`add_scalar_spec`**: the ingested `add_scalar(ps, &x)`, placed, meets `AddScalarSpec` given
`DuplexSpec` and `ReserveSpec`, on an entry whose return address is not the runtime's
(`RetFree`).

The function, by its cuts (`Elf.X64.Sym.Cfg`), its frame the 368 bytes from `frameSize` below the
entry's RSP (region 0: the scratch stack, `duplex`'s output at 304, the four pushed registers from
328, the return address at 360), the `ProverState` at RDI (region 1) and the scalar at RSI
(region 2). The scalar's limbs are read into R14, R15 and R12 (ghosts 19 to 21) before anything is
called.

- `entry`, `afterDuplex`, `join`: `observe` inlined, as in `Observe.lean`; from `join` the walk
  stops at the store at the symbolic lane `4 c`, and goes on per `c < 4` (`wStore0` to `wStore3`):
  the scalar stored, the count incremented, then the proof's room tested: with fewer than 24 bytes
  free, the call of `do_reserve_and_handle` (`grown`), else `slot`;
- `grown`: after `do_reserve_and_handle`, a `SpecOrStop` (`At.ret`), with the 24 bytes after the
  proof's bytes in its block (region 3, ghost 22), the length reloaded, `slot`;
- `slot` (`.LBB148_6`): RSI the proof's length (ghost 23), the block's pointer loaded: the scalar's
  bytes stored at region 3 (the alias of pointer plus length), the length increased by 24, the
  return.

`Mid` is the state of the run at `grown` and `slot`, after the proof's block is grown or found
large enough: the runtime at `σ'`, the proof's `Vec` with room for the scalar, the rest of the
`ProverState` as at the entry.

The modules: `AddScalar/Cuts` (the cuts and the facts at them), `AddScalar/Entry` (the entry's
facts), `AddScalar/Slot` (`slot` and `grown` to the return), `AddScalar/Store` (the store, with
room), `AddScalar/Reserve` (the growth); this one, the walks from the entry, `afterDuplex` and
`join`, and `add_scalar_spec`. A walk's states are definitions without an exposed body, so each
walk is in the module whose proofs evaluate its states.
-/

namespace ProverAsm.Transcript.X64Tier.AddScalar

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeRustcX64.Hasher NativeProver.Transcript
open NativeRustcProverX64.Transcript.Observe (stored getD_memByte)
open ProverX64V3Clmul.Transcript.ProverStateAddScalar (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wDuplex := run code (jumpTable code) cuts afterDuplex.i afterDuplex.S
sym_walk wJoin := run code (jumpTable code) cuts join.i join.S
sym_walk wStore0 := run code (jumpTable code) [33] 23 (storeS 0)
sym_walk wStore1 := run code (jumpTable code) [33] 23 (storeS 1)
sym_walk wStore2 := run code (jumpTable code) [33] 23 (storeS 2)
sym_walk wStore3 := run code (jumpTable code) [33] 23 (storeS 3)

@[expose] public section

section
variable [Host] {k : Nat}

/-- **From `join`**: the bound check passes, the scalar is stored at lane `4 c`, then the proof's
block has room (`room_leaf`) or is grown (`reserve_leaf`). -/
theorem join_spec (hp : Placed code k) {c : Call} (he : Entry c) (hR : ReserveSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At k c.m0 frameSize join (X c) (Pj c) g st) :
    Eventually (step1 Host.exe) (Done c) st := by
  have hc4 := hA.p.2.1
  have hsh := shl_two hc4
  refine At.walk hp hA wJoin (by simp [AllOf, Stop.RetOk])
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- The bound check fails: unreachable.
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      shiftCount_lit .W64 2 (by decide)] at hc
    change (!((g 18 <<< 2).ult (BitVec.ofNat 64 22))) = true ∧ True at hc
    rw [hsh.1] at hc
    exact absurd hc.1 (by decide)
  · -- The store, at the literal lane index.
    have hS : wJoin.S0 = stuck := by
      unfold stuck
      rw [wJoin]
      rfl
    have hrdi : st'.data.regs.get64 .rdi =
        (Sym.lit (4 * (g 18).toNat)).eval (join.envAt k g st.data) := by
      rw [hm.regs .rdi (.bin .shl .W64 (.var 18) (.lit 2)) rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 2 (by decide)]
      exact hsh.2
    have hm' : Match (join.envAt k g st.data) (storeS (g 18).toNat) st'.data := by
      rw [storeS, ← hS]
      exact hm.withReg hrdi
    generalize hc : (g 18).toNat = cc at hm' hc4
    match cc, hc4 with
    | 0, _ =>
      exact walk_then hp wStore0 hA.wf (by simp [AllOf, Stop.RetOk]; rfl) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => reserve_leaf hp he hR hA hc hm1 hpc1 (by decide +kernel)
          (by decide +kernel) rfl rfl rfl rfl (by decide +kernel),
        fun st1 ⟨hm1, hc1, hpc1⟩ => room_leaf hp he hA hc hm1 hpc1 hc1.1 (by decide +kernel)
          (by decide +kernel), trivial⟩
    | 1, _ =>
      exact walk_then hp wStore1 hA.wf (by simp [AllOf, Stop.RetOk]; rfl) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => reserve_leaf hp he hR hA hc hm1 hpc1 (by decide +kernel)
          (by decide +kernel) rfl rfl rfl rfl (by decide +kernel),
        fun st1 ⟨hm1, hc1, hpc1⟩ => room_leaf hp he hA hc hm1 hpc1 hc1.1 (by decide +kernel)
          (by decide +kernel), trivial⟩
    | 2, _ =>
      exact walk_then hp wStore2 hA.wf (by simp [AllOf, Stop.RetOk]; rfl) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => reserve_leaf hp he hR hA hc hm1 hpc1 (by decide +kernel)
          (by decide +kernel) rfl rfl rfl rfl (by decide +kernel),
        fun st1 ⟨hm1, hc1, hpc1⟩ => room_leaf hp he hA hc hm1 hpc1 hc1.1 (by decide +kernel)
          (by decide +kernel), trivial⟩
    | 3, _ =>
      exact walk_then hp wStore3 hA.wf (by simp [AllOf, Stop.RetOk]; rfl) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => reserve_leaf hp he hR hA hc hm1 hpc1 (by decide +kernel)
          (by decide +kernel) rfl rfl rfl rfl (by decide +kernel),
        fun st1 ⟨hm1, hc1, hpc1⟩ => room_leaf hp he hA hc hm1 hpc1 hc1.1 (by decide +kernel)
          (by decide +kernel), trivial⟩

/-- **After `duplex`**: the count, zero, reloaded, then `join` on the `duplexed` sponge. -/
theorem afterDuplex_spec (hp : Placed code k) {c : Call} (he : Entry c) (hR : ReserveSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k c.m0 frameSize afterDuplex (X c) (Pd c) g st) (h4 : c.sponge.pending.length = 4) :
    Eventually (step1 Host.exe) (Done c) st := by
  obtain ⟨hfs, hlimbs, hfine⟩ := hA.p
  refine At.walk hp hA wDuplex (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hsame := (hA.leaf hm (lim := []) (by decide +kernel)).2
  have hcount : (afterDuplex.envAt k g st.data).load 1 232 8 = BitVec.ofNat 64 0 :=
    load_count (s := duplexed c.sponge) hfs
  refine join_spec hp he hR (hA.next (B := join) hm hpc (σ := [(18, .load 1 232 8)]) (p := 3)
    (lim := []) (by decide +kernel) (fresh_none (by decide)) (fun q hq => by cases hq)
    (fun q hq => by cases hq) (fun a h => h.elim id fun h => (not_inLim_nil h).elim)
    ⟨⟨duplexed c.sponge, ?_, ?_, observed_duplexed h4 c.x⟩, ?_, hlimbs, ?_⟩)
  · exact FsAt.keep hfs hsame fun _ _ => not_inLim_nil
  · show 0 = ((afterDuplex.envAt k g st.data).load 1 232 8).toNat
    rw [hcount]
    rfl
  · show ((afterDuplex.envAt k g st.data).load 1 232 8).toNat < 4
    rw [hcount]
    decide
  · exact (hfine.trans hsame).mono fun a h => h.elim id fun h => (not_inLim_nil h).elim

omit [Host] in
/-- The scalar's limbs, loaded from its bytes (region 2). -/
theorem limbs_of [Kraken.Labels] {env : Env} {x : E} (hx : BytesAt env.mem0 (env.base 2) x.toBytes)
    {g' : Nat → BitVec 64} (h19 : g' 19 = env.load 2 0 8) (h20 : g' 20 = env.load 2 8 8)
    (h21 : g' 21 = env.load 2 16 8) : Limbs x g' := by
  have hxl : x.toBytes.length = 24 := length_toBytes x
  intro t ht
  rw [h19, h20, h21]
  exact ⟨(byteOf_load_bytes (o := 0) hx ht (by omega)).trans (by rw [Nat.zero_add]),
    byteOf_load_bytes (o := 8) hx ht (by omega), byteOf_load_bytes (o := 16) hx ht (by omega)⟩

/-- The limbs' ghosts from the entry: the scalar's three words. -/
abbrev σLimbs : List (Nat × Sym) := [(19, .load 2 0 8), (20, .load 2 8 8), (21, .load 2 16 8)]

/-- **From the entry**: the tag of `ground` is zero, then with four scalars waiting the call of
`duplex` (`afterDuplex`), else `join`; the scalar's limbs read into R14, R15 and R12. -/
theorem entry_spec (hp : Placed code k) {c : Call} (he : Entry c) (hD : DuplexSpec)
    (hR : ReserveSpec c.rt c.S) : Eventually (step1 Host.exe) (Done c) ⟨c.m0, Host.addrOf k⟩ := by
  let g := fixedG c.m0 frameSize
  have hfix : Fixed c.m0 frameSize g := ⟨fixedG_reg _ _, rfl, BitVec.sub_add_cancel _ _⟩
  have h5 : g 5 = c.ps := fixedG_reg _ _ .rdi
  have h4 : g 4 = reg c.m0 .rsi := fixedG_reg _ _ .rsi
  have hxl : c.x.toBytes.length = scalarSize := length_toBytes c.x
  have hF : frameSize = 360 := rfl
  have hDS : duplexStack = 296 := rfl
  have hSS : stateSize = 240 := rfl
  have hXS : scalarSize = 24 := rfl
  have hRS : rcSize = 192 := rfl
  have hPS : psSize = 288 := rfl
  obtain ⟨nS, nX, nP, aSR, aSX, aSP, aRP, aXP, nR, aRX, -⟩ := he.geo
  have ⟨fs1, fs2⟩ := he.frame_stk hfix
  have nwF : NoWrap (g 17) (frameSize + 8) := by unfold NoWrap at nS ⊢; omega
  have aFP : Apart (g 17) (frameSize + 8) c.ps psSize := Apart.sub aSP fs1 fs2
  have aFX : Apart (g 17) (frameSize + 8) (reg c.m0 .rsi) scalarSize := Apart.sub aSX fs1 fs2
  have aFR : Apart (g 17) (frameSize + 8) Statement.TranscriptTier.rcAddr rcSize :=
    Apart.sub aSR fs1 fs2
  have hfs : FsAt c.m0.dmem (g 5) c.sponge := h5 ▸ he.ps.1
  have hx : BytesAt c.m0.dmem (g 4) c.x.toBytes := h4 ▸ he.x
  have nw1 : NoWrap (g 5) psSize := h5 ▸ nP
  have nwS5 : NoWrap (g 5) stateSize := by unfold NoWrap at nw1 ⊢; omega
  have hwf : (entry.envAt k g c.m0).WF := by
    refine Env.wf_of ?_ ?_
    · show AllOf _ [(g 17, frameSize + 8), (g 5, psSize), (g 4, scalarSize)]
      refine ⟨⟨fun i hi => he.stk_mapped (he.frame_in hfix (le_refl _) (inRange_add _ hi)), nwF⟩,
        ⟨h5 ▸ he.psMap, nw1⟩, ⟨hxl ▸ BytesAt.mapped hx, h4 ▸ nX⟩, trivial⟩
    · show List.Pairwise _ [(g 17, frameSize + 8), (g 5, psSize), (g 4, scalarSize)]
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
        false_imp_iff, implies_true, List.Pairwise.nil, and_true]
      rw [h5, h4]
      exact ⟨⟨aFP, aFX⟩, Apart.symm aXP⟩
  replace hwf := hwf.toWFRo
  have hA : At k c.m0 frameSize entry (X c) (fun _ _ => True) g ⟨c.m0, Host.addrOf k⟩ :=
    At.entry hwf trivial
  have hfsE : FsAt (entry.envAt k g c.m0).mem0 ((entry.envAt k g c.m0).base 1) c.sponge := hfs
  have hxE : BytesAt (entry.envAt k g c.m0).mem0 ((entry.envAt k g c.m0).base 2) c.x.toBytes := hx
  have htag := load_tag hfsE he.ground
  have hcount := load_count hfsE
  have hc4 := FsAt.count_le hfs
  have hcN : (BitVec.ofNat 64 c.sponge.pending.length).toNat = c.sponge.pending.length := by
    rw [BitVec.toNat_ofNat]
    omega
  -- Writes in the frame keep the state (region 1) and the round constants.
  have keepFs : ∀ {d d' : DataMem}, FsAt d (g 5) c.sponge →
      SameOutside d d' (InLim (entry.envAt k g c.m0) [(0, 0, frameSize)]) → FsAt d' (g 5) c.sponge :=
    fun h hs => FsAt.keep h hs fun i hi =>
      not_inLim hwf (r' := 1) rfl (by decide) (by decide +kernel) (Nat.zero_le _) hi
  have lim0 : ∀ {a : BitVec 64} {hi : Nat}, hi ≤ frameSize →
      InLim (entry.envAt k g c.m0) [(0, 0, hi)] a → InRange (g 17) frameSize a :=
    fun hhi h => InRange.mono (inLim_single rfl (by unfold NoWrap at *; omega) h) hhi
  have lim1 : ∀ {a : BitVec 64}, InLim (entry.envAt k g c.m0) [(1, 0, stateSize)] a →
      InRange c.ps stateSize a := fun h => h5 ▸ inLim_single rfl nwS5 h
  have fine : ∀ {a : BitVec 64}, InRange (g 17) frameSize a → X c g a := fun h =>
    .inr (.inl (he.frame_scratch hfix (le_refl _) h))
  refine At.walk hp hA wEntry (by simp [AllOf, Stop.RetOk]; rfl)
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- A grind's challenge waits: unreachable.
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, htag] at hc
    exact absurd hc.1 (by decide)
  · -- Fewer than four scalars wait: `join`.
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hcount] at hc
    have hne : c.sponge.pending.length ≠ 4 := fun h => by
      rw [h] at hc
      exact absurd hc.1 (by decide)
    have hsame := (hA.leaf hm (lim := [(0, 0, frameSize)]) (by decide +kernel)).2
    refine join_spec hp he hR (hA.next (B := join) hm hpc (σ := (18, .load 1 232 8) :: σLimbs)
      (p := 3) (lim := [(0, 0, frameSize)]) (by decide +kernel) (fresh_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim id fun h => fine (lim0 (le_refl _) h))
      ⟨⟨c.sponge, keepFs hfs hsame, ?_, rfl⟩, ?_, limbs_of hxE rfl rfl rfl,
        hsame.mono fun a h => .inl (lim0 (le_refl _) h)⟩)
    · show _ = ((entry.envAt k g c.m0).load 1 232 8).toNat
      rw [hcount, hcN]
    · show ((entry.envAt k g c.m0).load 1 232 8).toNat < 4
      rw [hcount, hcN]
      omega
  · -- Four scalars wait: `duplex`, its output in the frame at 304.
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hcount] at hc
    have h4 : c.sponge.pending.length = 4 := by
      have := hc.1
      simp only [Bool.not_eq_false', beq_iff_eq] at this
      have := congrArg BitVec.toNat this
      rw [hcN] at this
      exact this
    have ⟨hk1, hs1⟩ := hA.leaf hm (lim := [(0, 0, frameSize)]) (by decide +kernel)
    have hrsp1 : rspOf st1.data = g 17 + BitVec.ofNat 64 296 :=
      (hm.regs .rsp (.ptr 0 296) rfl).trans (eval_ptr (sz := frameSize + 8) rfl 296)
    have hrdi1 : reg st1.data .rdi = g 17 + BitVec.ofNat 64 304 :=
      (hm.regs .rdi (.ptr 0 304) rfl).trans (eval_ptr (sz := frameSize + 8) rfl 304)
    have hrsi1 : reg st1.data .rsi = g 5 :=
      (hm.regs .rsi (.ptr 1 0) rfl).trans
        ((eval_ptr (sz := psSize) rfl 0).trans (BitVec.add_zero _))
    have hbase1 : rspOf st1.data - BitVec.ofNat 64 duplexStack = g 17 := by
      rw [hrsp1, BitVec.add_sub_cancel]
    have hS : (g 17).toNat + (frameSize + 8) ≤ 2 ^ 64 := nwF
    have hQ : ∀ d2, DuplexPost c.sponge st1.data d2 →
        SameOutside st1.data.dmem d2.dmem
          (InLim (entry.envAt k g c.m0) [(0, 0, 328), (1, 0, stateSize)]) ∧ Saved st1.data d2 := by
      intro d2 ⟨_, _, hso, hsv⟩
      refine ⟨hso.mono fun a h => ?_, hsv⟩
      rw [hrsi1, hrdi1] at h
      rcases h with h | h | h
      · exact inLim_of_mem (q := (1, 0, stateSize)) (by simp) (inLim_of_inRange rfl nwS5 h)
      · exact inLim_of_mem (q := (0, 0, 328)) (by simp)
          (inLim_of_inRange_off rfl (by unfold NoWrap; omega) (by decide) h)
      · unfold scratch at h
        rw [hbase1] at h
        exact inLim_of_mem (q := (0, 0, 328)) (by simp)
          (inLim_of_inRange rfl (by unfold NoWrap; omega) (InRange.mono h (by decide)))
    refine Eventually.bind (At.call (B := afterDuplex) (X' := X c) (P' := Pd c) hA hm hpc
      (hD c.sponge) ?pre hQ rfl (σ := σLimbs) (res := []) (p := 3) (lim := [(0, 0, frameSize)])
      (by decide +kernel) fun st2 hq => ⟨fresh_none (by decide), (fun q hq => by cases hq),
        (fun q hq => by cases hq), fun a h => ?_, ?_⟩) fun st2 hA2 => afterDuplex_spec hp he hR hA2 h4
    case pre =>
      have hfs1 := keepFs hfs hs1
      refine ⟨⟨?_, ?_, ?_⟩, ?_, hrsi1 ▸ hfs1, ?_, ?_⟩
      · rw [hrsp1, toNat_add_ofNat _ _ (by omega)]
        omega
      · rw [hrsp1, toNat_add_ofNat _ _ (by omega)]
        omega
      · rw [hbase1]
        exact fun i hi => hk1 _ (hwf.mapped 0 (g 17) _ rfl i (by omega))
      · exact BytesAt.keep he.rc hs1 fun i hi =>
          not_inLim_of_apart (hi := frameSize) rfl (by omega) nwF (Apart.symm aFR) nR hi
      · show Mapped _ (reg st1.data .rdi) _
        rw [hrdi1]
        intro i hi
        rw [addr_add]
        exact hk1 _ (hwf.mapped 0 (g 17) _ rfl (304 + i) (by omega))
      · have hoN : (g 17 + BitVec.ofNat 64 304).toNat = (g 17).toNat + 304 :=
          toNat_add_ofNat _ _ (by omega)
        have hsr : stackRegion st1.data duplexStack = (g 17, 304) := by
          unfold stackRegion
          rw [hbase1]
        rw [hrsi1, hrdi1, hsr, h5]
        generalize g 17 + BitVec.ofNat 64 304 = out at hoN ⊢
        refine disjoint4_iff.mpr ⟨⟨?_, nR, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          unfold NoWrap Apart at * <;> omega
    · rcases h with h | h | h
      · exact h
      · exact fine (lim0 (le_refl _) h)
      · rcases inLim_cons h with h | h
        · exact fine (lim0 (by decide) h)
        · exact .inr (.inr (.inl (.inl (InRange.mono (lim1 h) (by decide)))))
    · obtain ⟨_, hfs2, hso, _⟩ := hq
      exact ⟨show FsAt st2.data.dmem (g 5) (duplexed c.sponge) from hrsi1 ▸ hfs2,
        limbs_of hxE rfl rfl rfl,
        (hs1.trans (hQ _ ⟨‹_›, hfs2, hso, ‹_›⟩).1).mono fun a h => h.elim
          (fun h => .inl (lim0 (le_refl _) h)) fun h => by
            rcases inLim_cons h with h | h
            · exact .inl (lim0 (by decide) h)
            · exact .inr (show InRange (g 5) stateSize a from h5 ▸ lim1 h)⟩
end

/-- **`add_scalar` meets its contract** given `duplex`'s and `do_reserve_and_handle`'s, on an
entry whose return address is not the runtime's (`RetFree`). -/
theorem add_scalar_spec [Host] {k : Nat} (hp : Placed code k) (rt : Runtime) (S : Nat)
    (hD : DuplexSpec) (hR : ReserveSpec rt S) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (x : E) :
    SpecOrStop (Kraken.label! addScalarSym)
      (fun m => AddScalarPre rt S σ sponge proof openings h x m ∧ RetFree σ m)
      (AddScalarPost rt S σ sponge proof openings h x) := by
  intro m0 ⟨⟨⟨⟨hstack, hinv, hla, hscr⟩, hps, hdisj, hno⟩, hrc, hg, hx⟩, hret⟩
  have hl : Kraken.label! addScalarSym = Host.addrOf k := hp.label (j := 0) rfl
  rw [hl]
  exact entry_spec hp (c := ⟨⟨rt, S, σ, sponge, proof, openings, h, m0⟩, x⟩)
    ⟨hstack, hinv, hla, hscr, hret, hps, hdisj, hno, hrc, hg, hx⟩ hD hR

end

end ProverAsm.Transcript.X64Tier.AddScalar
