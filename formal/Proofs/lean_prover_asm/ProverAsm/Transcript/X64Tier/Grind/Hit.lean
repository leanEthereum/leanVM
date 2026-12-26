module

public import ProverAsm.Transcript.X64Tier.Grind.Loop
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Transcript.X64Tier.Grind.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind

/-!
# `grind`'s hit

After the hit batch's `first_nonce` (`afterBatch`, 275) the tag is `1`, so the walk goes to the hit
(`hit`, 391) with the nonce `x` in RDX: `grindFound` is `x` (`found_of_pb`). From the hit on,
`IN_TASK` is no region of the cuts: it is cleared, and its byte is the heap part `HIt`.
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Keccak
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverAsm.Statement.Commit.X64 (DispatchRt)
open NativeRustcX64.Hasher NativeProver.Transcript
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)
open ProverAsm.Commit.X64 (Apart.symm InRange.exists)

set_option Elab.async false

sym_walk wBatch := run code (jumpTable code) cuts afterBatch.i afterBatch.S
sym_walk wHit := run code (jumpTable code) cuts hit.i hit.S
sym_walk wDup1 := run code (jumpTable code) cuts afterDup1.i afterDup1.S

@[expose] public section

/-- **The search finds the hit batch's nonce**: no batch before window `n` hit, the window's first
hitting task `i`, that batch's first passing nonce `x`. -/
theorem found_of_pb [Kraken.Labels] {c : Call} {n i : Nat} {x : UInt64}
    (hpend : c.sponge.pending.length ≤ 4) (hn : n < 1024)
    (hno : ∀ b < 512 * n, batchHits (tmplOf c.sponge) (posOf c.sponge)
      (grindMask Whir.queryGrindingBits) b = false)
    (hf : (List.range 512).find? (winPred c n) = some i)
    (hx : firstPassing (tmplOf c.sponge) (posOf c.sponge) ⟨BitVec.ofNat 64 ((512 * n + i) * 64)⟩
      ⟨BitVec.ofNat 64 ((512 * n + i) * 64 + 64)⟩ (grindMask Whir.queryGrindingBits) = some x) :
    grindFound c.sponge = some (LeanVM.Prover.nonceOf x.toNat) := by
  rw [grindFound_eq hpend]
  obtain ⟨hpi, hmem, hbefore⟩ := List.find?_range_eq_some.mp hf
  have hi := List.mem_range.mp hmem
  have hb : (List.range ProverAsm.Model.Transcript.batches).find? (fun b ↦ batchHits (tmplOf c.sponge) (posOf c.sponge)
      (grindMask Whir.queryGrindingBits) b) = some (512 * n + i) := by
    rw [List.find?_range_eq_some]
    refine ⟨hpi, List.mem_range.mpr (by rw [ProverAsm.Runtime.batches_eq]; omega), fun j hj => ?_⟩
    by_cases hj' : j < 512 * n
    · simp [hno j hj']
    · have := hbefore (j - 512 * n) (by omega)
      unfold winPred windowPred at this
      rwa [show 512 * n + (j - 512 * n) = j by omega] at this
  rw [hb, Option.bind_some]
  show Option.map (fun x => LeanVM.Prover.nonceOf x.toNat) (firstPassing _ _ ⟨BitVec.ofNat 64 ((512 * n + i) * 64)⟩
    ⟨BitVec.ofNat 64 ((512 * n + i) * 64 + 64)⟩ _) = _
  rw [hx]
  rfl

/-- `IN_TASK`'s byte, the hit path's heap part. -/
abbrev HIt [Kraken.Labels] (c : Call) : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ a => a = c.it

/-- **On the hit path**, the nonce `x` (ghost 38): the direction flag clear, the round constants,
the proof's old block as at the entry, `IN_TASK` clear, the search's nonce `x`, the `ProverState`
past its `FiatShamirState` as at the entry, and the runtime and the pool after calls that
dispatch. -/
def Qh [Kraken.Labels] (c : Call) (x : UInt64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ RcAt d.dmem ∧ OldAt c d ∧ WordAt d.dmem c.it 1 0 ∧
    grindFound c.sponge = some (LeanVM.Prover.nonceOf x.toNat) ∧ g 38 = x.toBitVec ∧ TailAt c d ∧
    ∃ σ' lines', DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc [] lines' c.m0 d

/-- **At the hit** (`hit`): `Qh`, the state as at the entry. -/
def Ph [Kraken.Labels] (c : Call) (x : UInt64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FsAt d.dmem (g 5) c.sponge ∧ Qh c x g d

/-- The sponge at `join1`: four scalars waiting, the `duplexed` one. -/
def sH (c : Call) : Sponge := if c.sponge.pending.length = 4 then duplexed c.sponge else c.sponge

/-- After a `duplex` of the sponge `s` on the hit path: `Qh`, the state `duplexed`, its challenge
at the frame's offset 40. -/
def Pdup [Kraken.Labels] (c : Call) (x : UInt64) (s : Sponge) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Qh c x g d ∧ FsAt d.dmem (g 5) (duplexed s) ∧
    BytesAt d.dmem (g 17 + BitVec.ofNat 64 40) (challengeOf (duplexed s).state).toBytes

/-- After the state's `duplex` (`afterDup1`): `Pdup` of the state's sponge, four scalars waited. -/
def Pd1 [Kraken.Labels] (c : Call) (x : UInt64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Pdup c x c.sponge g d ∧ c.sponge.pending.length = 4

/-- What the hit path's walks before a `duplex` write: the frame, the `FiatShamirState`. -/
abbrev limH : List (Nat × Nat × Nat) := [(0, 0, 672), (1, 0, 240)]

/-- What a `duplex` on the hit path writes in the regions: its output at the frame's offset 40,
the state. -/
abbrev climH : List (Nat × Nat × Nat) := [(0, 40, 64), (1, 0, 240)]

/-- At `join1`: `Qh`, the state `sH`'s, its count `p < 4` (ghost 39). -/
def Pj1 [Kraken.Labels] (c : Call) (x : UInt64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Qh c x g d ∧ FsAt d.dmem (g 5) (sH c) ∧ (g 39).toNat = (sH c).pending.length

section
variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

/-- `first_nonce`'s tables are apart from the state. -/
theorem tables_ps {r : Region} (hr : r ∈ tableRegions firstNonceTables) : Apart r.1 r.2 c.ps psSize :=
  (List.pairwise_append.mp (List.pairwise_cons.mp he.disj.2).2).2.2 r hr _ (List.mem_cons_self ..)

/-- **A byte of the `ProverState`**: off the stack, not `IN_TASK`, no outer memory, mapped at the
entry. -/
theorem ps_off {i : Nat} (hi : i < psSize) :
    ¬InRange c.stk.1 c.stk.2 (c.ps + BitVec.ofNat 64 i) ∧ ¬InRange c.it 1 (c.ps + BitVec.ofNat 64 i) ∧
      ¬Out c (c.ps + BitVec.ofNat 64 i) ∧ (c.m0.dmem.get? (c.ps + BitVec.ofNat 64 i)).isSome := by
  have hstk : ¬InRange c.stk.1 c.stk.2 (c.ps + BitVec.ofNat 64 i) :=
    not_inRange_of_apart (Apart.symm he.stk_ps) he.ps_nw he.stk_nw hi
  refine ⟨hstk, fun h => ?_, he.not_out (.inr (inRange_add _ hi))
    fun h' => hstk (InRange.mono h' (show c.n - 672 ≤ c.n + 8 by omega)), he.psMap i hi⟩
  have hgi : GrindShared c.p c.wp c.T c.tb c.cell c.m0.dmem c.it := by
    refine .inr (.inr ?_)
    show ((c.tb + addrOf inTaskDtpoffLabel) - (c.tb + addrOf inTaskDtpoffLabel)).toNat < 1
    rw [BitVec.sub_self]; decide
  obtain ⟨j, hj, e⟩ := InRange.exists h
  obtain rfl : j = 0 := by omega
  rw [BitVec.add_zero] at e
  exact (he.shared _ hgi).1 ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_cons_self ..))), e ▸ inRange_add c.ps hi⟩

/-- **`Qh` across writes** to the stack or the `FiatShamirState`, ghost 38 kept. -/
theorem Qh.keep {x : UInt64} {g g' : Nat → BitVec 64} {d d' : MachineData} (hQ : Qh c x g d)
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ q, W q → InRange c.stk.1 c.stk.2 q ∨ InRange c.ps stateSize q) (h38 : g' 38 = g 38) :
    Qh c x g' d' := by
  obtain ⟨hdf0, hrc, hold, hit, hfd, hx, htail, σ', lines', hrt⟩ := hQ
  have hgi : GrindShared c.p c.wp c.T c.tb c.cell c.m0.dmem c.it := by
    refine .inr (.inr ?_)
    show ((c.tb + addrOf inTaskDtpoffLabel) - (c.tb + addrOf inTaskDtpoffLabel)).toNat < 1
    rw [BitVec.sub_self]; decide
  have hrcm := rc_tables
  have hrcnw : NoWrap Statement.TranscriptTier.rcAddr rcSize :=
    Disjoint.noWrap he.disj _ (List.mem_cons_of_mem _ (rc_rest (c := c)))
  refine ⟨hdf.trans hdf0, BytesAt.keep hrc hs fun i hi h => ?_, fun q hq => ?_,
    hit.of_agree fun i hi => ?_, hfd, h38.trans hx, fun i h1 h2 => ?_, σ', lines',
    hrt.keep hk hs (fun q h => ?_) fun l hl i hi h => ?_⟩
  · rw [rcBytes_length] at hi
    rcases hW _ h with h | h
    · exact not_inRange_of_apart (Apart.symm (he.stk_apart _ (rc_rest (c := c)))) hrcnw he.stk_nw hi h
    · exact not_inRange_of_apart (tables_ps he hrcm) hrcnw he.ps_nw hi (InRange.mono (m := psSize) h (by decide))
  · obtain ⟨hs0, hp0, -⟩ := he.old_off hq
    exact (hs q fun h => (hW q h).elim hs0 fun h => hp0 (InRange.mono (m := psSize) h (by decide))).trans
      (hold q hq)
  · obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero]
    refine hs _ fun h => (hW _ h).elim (it_off he).1 fun h => (he.shared _ hgi).1
      ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_self ..))), InRange.mono (m := psSize) h (by decide)⟩
  · refine (hs _ fun h => (hW _ h).elim
      (not_inRange_of_apart (Apart.symm he.stk_ps) he.ps_nw he.stk_nw h2) fun h => ?_).trans
      (htail i h1 h2)
    exact not_inRange_off (o := 0) (n := stateSize) he.ps_nw h2 (by decide) (.inr h1)
      (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
  · rcases hW q h with h | h
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      exact stk_rt he h hrt (he.stack.2.2 j hj)
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      exact ps_rt he (Nat.lt_of_lt_of_le hj (by decide)) hrt
  · rcases hW _ h with h | h
    · exact he.gotOff l hl i hi h
    · exact he.gotPs l hl i hi (InRange.mono (m := psSize) h (by decide))

end

section
variable [Host] {k : Nat} {c : Call} (he : Entry c)
include he

/-- **The hit**: after the hit batch's `first_nonce` the tag is `1`, to `hit` with its nonce. -/
theorem batch_hit (hp : Placed code k) {n i : Nat} {x : UInt64} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 672 (Out c) NoH afterBatch (Pb c n i x) g st (rtRel c.R0))
    {R : MachineState → Prop}
    (kH : ∀ g st, At2 k c.m0 672 (Out c) (HIt c) hit (Ph c x) g st (rtRel c.R0) → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hP, hf, hx, h37, h38⟩ := hA.p
  have hP' := hP
  obtain ⟨hfs, hdf, htm, hpos, h34, hn, h32, h33, hno, hold, hrt⟩ := hP'
  have tag : ∀ {st' : MachineState} {S : SState} {s : Stop} {b : SBool} {v : Bool},
      Leaf.Holds (afterBatch.envAt k g st.data) k ⟨[(b, v),
        (.cmp .eq .W8 (.bin .and .W8 (.var 37) (.lit 1)) (.lit 0), true)], S, s⟩ st' → False :=
    fun hl => by
      have hc := hl.2.1.2.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, beq_iff_eq] at hc
      change low .W8 (BinOp.apply .and .W8 (g 37) 1#64) = low .W8 0#64 at hc
      rw [h37] at hc
      exact absurd hc (by decide)
  refine At2.walk hp hA wBatch (by simp [AllOf, Stop.RetOk])
    ⟨fun st' hl => (tag hl).elim, fun st' hl => (tag hl).elim, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hB := base_toNat he
  have h1 := he.stack.1
  have hb3 : (afterBatch.envAt k g st.data).regions[3]? = some (g 34, 1) := rfl
  have hs := hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)
  obtain ⟨σ', lines', hrt⟩ := hrt
  have hg5 : g 5 = c.ps := hA.fixed.regs .rdi
  -- The state, writable from the hit on: a region new there.
  have hfr : Fresh2 c.m0 st'.data (Out c) hit (gOf [] (afterBatch.envAt k g st.data)) 1 := by
    intro r hr b n hb
    have hL : hit.regions (gOf [] (afterBatch.envAt k g st.data)) = [(g 17, 680), (g 5, 288)] := rfl
    rw [hL] at hb
    match r, hb with
    | 1, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [hg5]
      refine ⟨fun i hi => ps_kept he (hA.kept.trans (hm.kept_ro hA.wf)) (inRange_add c.ps (n := psSize) hi), he.ps_nw,
        fun r2 b2 n2 hne hb2 _ => ?_, fun _ i hi h => ?_, fun h => by cases h⟩
      · rw [hL] at hb2
        match r2, hb2 with
        | 0, hb2 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          rw [hg17]
          exact Apart.symm (frame_ps he)
        | 1, _ => exact absurd rfl hne
        | r2 + 2, hb2 => simp at hb2
      · exact he.not_out (.inr (inRange_add _ hi)) (fun h' => not_inRange_of_apart
          (Apart.symm he.stk_ps) he.ps_nw he.stk_nw hi
          (InRange.mono h' (show c.n - 672 ≤ c.n + 8 by omega))) h
    | r + 2, hb => simp at hb
  refine kH _ _ (hA.next (B := hit) (H' := HIt c) hm hpc (σ := []) (p := 1) (lim := [])
    (by decide +kernel) hfr (fun q hq => by cases hq)
    (fun q hq => by cases hq) (fun a h => ?_)
    ⟨FsAt.keep hfs hs fun _ _ h => absurd h not_inLim_nil, hm.df.trans hdf,
      fun i hi => by
        rw [hs _ not_inLim_nil]
        exact (tables_keep he hA (fun a h => dirtyW he rfl rfl hg17 h34 h)
          ⟨_, rc_tables, inRange_add (Statement.TranscriptTier.rcAddr) (n := rcSize)
            (by rw [rcBytes_length] at hi; exact hi)⟩).trans (he.rc i hi),
      fun q hq => (hs q not_inLim_nil).trans (hold q hq), ?_,
      found_of_pb (FsAt.count_le he.fs) hn hno hf hx, h38,
      fun i _ h2 => by
        obtain ⟨t1, t2, t3, t4⟩ := ps_off he h2
        refine (hs _ not_inLim_nil).trans (hA.frame _ fun h => ?_)
        rcases h with h | h | h | h
        · exact (dirtyW he rfl rfl hg17 h34 h).elim t1 t2
        · exact h
        · exact t3 h
        · unfold Unm at h
          rw [Option.isNone_iff_eq_none] at h
          rw [h] at t4
          exact absurd t4 (by decide), σ', lines',
      hrt.keep (hm.kept_ro hA.wf) hs (fun _ h => absurd h not_inLim_nil)
        fun _ _ _ _ h => absurd h not_inLim_nil⟩)
  · rcases h with h | h
    · rw [List.append_nil] at h
      rcases inLim_cons h with h | h
      · exact .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)
      · have h' := inLim_single (r := 3) (lo := 0) (hi := 1) hb3 (by
          unfold NoWrap; have := (g 34).isLt; omega) h
        obtain ⟨j, hj, rfl⟩ := InRange.exists h'
        obtain rfl : j = 0 := by omega
        exact .inr (by rw [BitVec.add_zero, h34])
    · exact h.elim
  · -- `IN_TASK` as at `afterBatch`, cleared there.
    have hfw : findWrite 3 0 wBatch.S2.mem = none := by decide +kernel
    have hk := hA.m.known ⟨3, 0, 1, .lit 0⟩ (by decide +kernel) 0 (by decide)
    refine ProverAsm.Runtime.wordAt_of_digits (by decide) fun i hi => ?_
    obtain rfl : i = 0 := by omega
    have e : (afterBatch.envAt k g st.data).base 3 = c.it := h34
    have := hm.mem 3 (g 34) 1 rfl 0 (by decide)
    rw [show g 34 = (afterBatch.envAt k g st.data).base 3 from rfl] at this
    rw [← e, this]
    unfold memByte
    rw [hfw]
    exact hk

/-- **A `duplex` on the hit path**, from a cut `A` with the hit path's regions to `B`, of the
sponge `s` the state holds at the call: RSP the frame's base, its output at the frame's offset 40,
its stack below the frame, the walk's writes in the frame and the state (`limH`); then `B`, the
state `duplexed`, its challenge at the frame's offset 40 (`Pdup`). -/
theorem dup_call (hD : DuplexSpec) {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {x : UInt64} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) (HIt c) A P g st (rtRel c.R0)) (hAr : A.rs = rsH) (hBr : B.rs = rsH)
    (hBal : B.aliases = []) (hBbd : B.bounds = []) (hQ : Qh c x g st.data) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call duplexSym i)) (hi : B.i = i)
    (hlimS : writesWithin S limH = true) (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hrsi : S.reg .rsi = some (.ptr 1 0)) (hrdi : S.reg .rdi = some (.ptr 0 40))
    (hok : callOk2 [] [] [] A B 2 S limH climH [] = true)
    (hcov : (A.dirty ++ limH ++ climH).all (covered [] (exOf [] []) A B) = true)
    {s : Sponge} (hps1 : FsAt st1.data.dmem c.ps s) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', At2 k c.m0 672 (Out c) (HIt c) B (Pdup c x s) g' st2 (rtRel c.R0)) st1 := by
  have hg5 : g 5 = c.ps := hA.fixed.regs .rdi
  have hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  generalize hBdef : rspOf c.m0 - BitVec.ofNat 64 672 = B0 at hg17
  have hB : B0.toNat = (rspOf c.m0).toNat - 672 := hBdef ▸ base_toNat he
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
  have hrcps := tables_ps he rc_tables
  have hrcnw : NoWrap Statement.TranscriptTier.rcAddr rcSize :=
    Disjoint.noWrap he.disj _ (List.mem_cons_of_mem _ (rc_rest (c := c)))
  have hRS : rcSize = 192 := rfl
  have hPS : psSize = 288 := rfl
  have hSS : scalarSize = 24 := rfl
  have hStS : stateSize = 240 := rfl
  have hrc' : Apart c.stk.1 (c.n + 8) Statement.TranscriptTier.rcAddr 192 := hrc
  have hrcps' : Apart Statement.TranscriptTier.rcAddr 192 c.ps 288 := hrcps
  have hrcnw' : NoWrap Statement.TranscriptTier.rcAddr 192 := hrcnw
  have hBnw : NoWrap B0 680 := by unfold NoWrap; omega
  have t40 : (B0 + BitVec.ofNat 64 40).toNat = B0.toNat + 40 := toNat_add_ofNat _ _ (by omega)
  have t296 : (B0 - BitVec.ofNat 64 296).toNat = B0.toNat - 296 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hL : (A.envAt k g st.data).regions = [(g 17, 680), (g 5, 288)] := by
    show A.regions g = _
    rw [Cut.regions, hAr]
    rfl
  have hb0 : (A.envAt k g st.data).regions[0]? = some (B0, 680) := by rw [hL, hg17]; rfl
  have hb1 : (A.envAt k g st.data).regions[1]? = some (c.ps, 288) := by rw [hL, hg5]; rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hkR := hA.kept.trans hk1
  have hs1 := hm.sameOutside_within hA.wf hlimS
  have hrsp1 : rspOf st1.data = B0 := by
    rw [show rspOf st1.data = _ from (hm.regs .rsp (.ptr 0 0) hrsp).trans (eval_ptr (sz := 680) hb0 0)]
    exact BitVec.add_zero _
  have hrsi1 : reg st1.data .rsi = c.ps := by
    rw [show reg st1.data .rsi = _ from (hm.regs .rsi (.ptr 1 0) hrsi).trans
      (eval_ptr (sz := 288) hb1 0), BitVec.add_zero]
  have hrdi1 : reg st1.data .rdi = B0 + BitVec.ofNat 64 40 :=
    (hm.regs .rdi (.ptr 0 40) hrdi).trans (eval_ptr (sz := 680) hb0 40)
  have hfr : ∀ {a : BitVec 64}, InRange B0 672 a → InRange c.stk.1 c.stk.2 a := fun h =>
    (frame_in he (hBdef ▸ InRange.mono h (by decide))).1
  have hlimW : ∀ {a : BitVec 64}, InLim (A.envAt k g st.data) limH a →
      InRange c.stk.1 c.stk.2 a ∨ InRange c.ps stateSize a := fun h => by
    rcases inLim_cons h with h | h
    · exact .inl (hfr (inLim_single (r := 0) (sz := 680) hb0 (by unfold NoWrap; omega) h))
    · exact .inr (inLim_single (r := 1) (sz := 288) hb1 (by unfold NoWrap at hpnw ⊢; omega) h)
  have hQ1 : Qh c x g st1.data := Qh.keep he hQ hk1 hm.df hs1 (fun q h => hlimW h) rfl
  have hpre : DuplexPre s st1.data := by
    refine ⟨hQ1.1, ⟨by rw [hrsp1]; omega, by rw [hrsp1]; omega, fun i hi => ?_⟩, hQ1.2.1,
      by rw [hrsi1]; exact hps1, ?_, ?_⟩
    · have := hst.2.2 (c.n - 968 + i) (by omega)
      have e : rspOf c.m0 - BitVec.ofNat 64 c.n + BitVec.ofNat 64 (c.n - 968 + i) =
          rspOf st1.data - BitVec.ofNat 64 duplexStack + BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        have hs' : (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = (rspOf c.m0).toNat - c.n := hs
        rw [hrsp1, hDS, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), hs', t296]
        omega
      have hin : InRange c.stk.1 c.stk.2
          (rspOf st1.data - BitVec.ofNat 64 duplexStack + BitVec.ofNat 64 i) := by
        rw [← e]
        exact inRange_add c.stk.1 (n := c.stk.2) (show c.n - 968 + i < c.stk.2 by
          have hh : c.stk.2 = c.n + 8 := rfl
          omega)
      exact stk_kept he hkR hin
    · rw [hrdi1]
      intro i hi
      rw [addr_add]
      exact frame_kept he hkR (q := B0 + BitVec.ofNat 64 (40 + i))
        (hBdef ▸ inRange_add B0 (n := 680) (show 40 + i < 680 by omega))
        ((hBdef ▸ frame_mapped he : Mapped c.m0.dmem B0 680) (40 + i) (by omega))
    · have hsr : stackRegion st1.data duplexStack = (B0 - BitVec.ofNat 64 296, 304) := by
        unfold stackRegion
        rw [hrsp1]
      rw [hrsi1, hrdi1, hsr]
      have hrc2 := hrc'
      unfold Apart at hrc2
      rw [hs] at hrc2
      have hsp2 := hsp
      unfold Apart at hsp2
      rw [hstk2, hs] at hsp2
      refine disjoint4_iff.mpr ⟨⟨?_, hrcnw, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [NoWrap, Apart, hRS, hStS, hSS, hPS, hDS] at * <;> omega
  -- The callee's writes: the state, its output (in the frame), its stack (outer memory).
  have hsc : ∀ a, scratch st1.data duplexStack a → InRange (B0 - BitVec.ofNat 64 296) 296 a :=
    fun a h => by unfold scratch at h; rwa [hrsp1, hDS] at h
  have hout : ∀ a, scratch st1.data duplexStack a → Out c a := fun a h =>
    .inl (inRange_sub (hsc a h) (by rw [t296, hs]; omega) (by rw [t296, hs]; omega))
  refine At2.call (B := B) (H' := HIt c) (P' := Pdup c x s) hA hm hpc (hD s) hpre hi
    (σ := []) (res := []) (resM := []) (p := 2) (lim := limH)
    (clim := climH) (cp := []) (Rc := scratch st1.data duplexStack)
    hok (fun st2 hq => ?_) |>.mono fun st2 h => ⟨_, h⟩
  obtain ⟨hch, hfs2, hso, hsv, hdf2⟩ := hq
  rw [hrsi1, hrdi1] at hso
  rw [hrsi1] at hfs2
  rw [hrdi1] at hch
  have hclim : ∀ a, InRange c.ps stateSize a ∨ InRange (B0 + BitVec.ofNat 64 40) scalarSize a →
      InLim (A.envAt k g st.data) climH a := fun a h => by
    rcases h with h | h
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), c.ps, 288, hb1, ?_, ?_⟩ <;>
        simp only [toNat_add_ofNat _ _ (show c.ps.toNat + j < 2 ^ 64 by unfold NoWrap at hpnw; omega)] <;>
        omega
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      refine ⟨_, List.mem_cons_self .., B0, 680, hb0, ?_, ?_⟩ <;>
        simp only [addr_add, toNat_add_ofNat _ _ (show B0.toNat + (40 + j) < 2 ^ 64 by omega)] <;>
        omega
  have hg' : ∀ j, gC [] [] [] (A.envAt k g st.data) st2.data j = g j :=
    fun j => (gC_gok [] [] [] _ _ j (by simp [exOf])).trans rfl
  refine ⟨⟨hso.mono fun a h => ?_, fun a h => .inl (hout a h), fun r b n hr i hi h => ?_, Kept.toRel hsv.2,
      hsv.1⟩,
    (fun cc hc => by cases hc), fresh2_none (by rw [hBr]; decide),
    (fun q hq => by rw [hBal] at hq; cases hq), (fun q hq => by rw [hBbd] at hq; cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _)
      hcov h)) fun h => .inr (.inl h), ?_, ?_, ?_⟩
  · rcases h with h | h | h
    · exact .inl (hclim a (.inl h))
    · exact .inl (hclim a (.inr h))
    · exact .inr (.inl h)
  · -- The callee's stack is apart from the frame and the state.
    rw [hL] at hr
    have h' := hsc _ h
    match r, hr with
    | 0, hr =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hg17] at h'
      exact not_inRange_of_apart (show Apart B0 680 (B0 - BitVec.ofNat 64 296) 296 by
        unfold Apart; omega) (by unfold NoWrap; omega) (by unfold NoWrap; omega) hi h'
    | 1, hr =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hg5] at h'
      exact not_inRange_of_apart (show Apart c.ps 288 (B0 - BitVec.ofNat 64 296) 296 by
        unfold Apart at hsp ⊢; rw [hstk2, hs] at hsp; omega) hpnw (by unfold NoWrap; omega) hi h'
    | r + 2, hr => simp at hr
  · refine Qh.keep he hQ1 hsv.2 (hdf2.trans hQ1.1.symm) hso (fun q h => ?_) (hg' 38)
    rcases h with h | h | h
    · exact .inr h
    · exact .inl (hfr (inRange_sub h (by rw [t40]; omega) (by rw [t40]; omega)))
    · have := hsc _ h
      exact .inl (inRange_sub this (by rw [t296, hs]; omega) (by rw [t296, hs, hstk2]; omega))
  · show FsAt st2.data.dmem (gC [] [] [] _ st2.data 5) (duplexed s)
    rw [hg' 5, hg5]
    exact hfs2
  · show BytesAt st2.data.dmem (gC [] [] [] _ st2.data 17 + BitVec.ofNat 64 40) _
    rw [hg' 17, hg17]
    exact hch

/-- **After the state's `duplex`, to `join1`**: the count reloaded, zero. -/
theorem dup1_join (hp : Placed code k) {x : UInt64} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) (HIt c) afterDup1 (Pd1 c x) g st (rtRel c.R0)) {R : MachineState → Prop}
    (kJ : ∀ g st, At2 k c.m0 672 (Out c) (HIt c) join1 (Pj1 c x) g st (rtRel c.R0) →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨hQ, hfs, -⟩, h4⟩ := hA.p
  have hcnt : (afterDup1.envAt k g st.data).load 1 232 8 = BitVec.ofNat 64 0 :=
    load_count (s := duplexed c.sponge) hfs
  have hsH : sH c = duplexed c.sponge := by simp [sH, h4]
  refine At2.walk hp hA wDup1 (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hsame := hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)
  refine kJ _ _ (hA.next (B := join1) hm hpc (σ := [(39, .load 1 232 8)]) (p := 2) (lim := [])
    (by decide +kernel) (fresh2_none (by decide : join1.rs.length ≤ 2)) (fun q hq => by cases hq)
    (fun q hq => ?_) (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl)
      (by decide +kernel) h)) .inr)
    ⟨Qh.keep he hQ (hm.kept_ro hA.wf) hm.df hsame (fun q h => absurd h not_inLim_nil) rfl,
      by rw [hsH]; exact FsAt.keep hfs hsame fun _ _ h => absurd h not_inLim_nil, ?_⟩)
  · simp only [join1, List.mem_singleton] at hq
    subst hq
    show ((afterDup1.envAt k g st.data).load 1 232 8).toNat < 4
    rw [hcnt]; decide
  · show ((afterDup1.envAt k g st.data).load 1 232 8).toNat = _
    rw [hcnt, hsH]; rfl

/-- **From the hit to `join1`**: the ground is empty, so no panic; with four scalars waiting the
state's `duplex` (`hit_dup`), then `dup1_join`. -/
theorem hit_join (hp : Placed code k) (hD : DuplexSpec) {x : UInt64} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 672 (Out c) (HIt c) hit (Ph c x) g st (rtRel c.R0))
    {R : MachineState → Prop}
    (kJ : ∀ g st, At2 k c.m0 672 (Out c) (HIt c) join1 (Pj1 c x) g st (rtRel c.R0) →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hfs, hQ⟩ := hA.p
  have htag := load_tag (env := hit.envAt k g st.data) (r := 1) hfs he.ground
  have hcount := load_count (env := hit.envAt k g st.data) (r := 1) hfs
  have hle := FsAt.count_le he.fs
  have hcN : (BitVec.ofNat 64 c.sponge.pending.length).toNat = c.sponge.pending.length := by
    rw [BitVec.toNat_ofNat]; omega
  refine At2.walk hp hA wHit (by simp [AllOf, Stop.RetOk]; rfl)
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- The ground taken: unreachable.
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, htag] at hc
    exact absurd hc.1 (by decide)
  · -- Fewer than four scalars wait: `join1`.
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, htag, hcount] at hc
    have hlt : c.sponge.pending.length < 4 := by
      rcases Nat.lt_or_ge c.sponge.pending.length 4 with h | h
      · exact h
      · exfalso
        have h' : c.sponge.pending.length = 4 := by omega
        rw [h'] at hc
        exact absurd hc (by decide)
    have hsH : sH c = c.sponge := by simp [sH, show c.sponge.pending.length ≠ 4 by omega]
    have hsame := hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)
    refine kJ _ _ (hA.next (B := join1) hm hpc (σ := [(39, .load 1 232 8)]) (p := 2) (lim := [])
      (by decide +kernel) (fresh2_none (by decide : join1.rs.length ≤ 2)) (fun q hq => by cases hq)
      (fun q hq => ?_) (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl)
        (by decide +kernel) h)) .inr)
      ⟨Qh.keep he hQ (hm.kept_ro hA.wf) hm.df hsame (fun q h => absurd h not_inLim_nil) rfl,
        by rw [hsH]; exact FsAt.keep hfs hsame fun _ _ h => absurd h not_inLim_nil, ?_⟩)
    · simp only [join1, List.mem_singleton] at hq
      subst hq
      show ((hit.envAt k g st.data).load 1 232 8).toNat < 4
      rw [hcount, hcN]; exact hlt
    · show ((hit.envAt k g st.data).load 1 232 8).toNat = _
      rw [hcount, hcN, hsH]
  · -- Four scalars wait: the state's `duplex`, then `join1`.
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, htag, hcount] at hc
    have h4 : c.sponge.pending.length = 4 := by
      have e := hc.1
      simp only [Bool.not_eq_false', beq_iff_eq] at e
      have := congrArg BitVec.toNat e
      rwa [hcN] at this
    have hg5 : g 5 = c.ps := hA.fixed.regs .rdi
    have hfs1 : FsAt st1.data.dmem c.ps c.sponge := by
      rw [← hg5]
      exact FsAt.keep hfs (hm.sameOutside_within hA.wf (lim := [(0, 0, 672)]) (by decide +kernel))
        fun i hi => not_inLim hA.wf (r' := 1) rfl (by decide) (by decide +kernel) (Nat.zero_le _) hi
    exact Eventually.bind (dup_call he hD hA rfl rfl rfl rfl hQ hm hpc rfl (by decide +kernel) rfl rfl
      rfl (by decide +kernel) (by decide +kernel) hfs1)
      fun st2 ⟨_, hA2⟩ => dup1_join he hp { hA2 with p := ⟨hA2.p, h4⟩ } kJ

end

end

end ProverAsm.Transcript.X64Tier.Grind
