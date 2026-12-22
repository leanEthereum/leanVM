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
the proof's old block as at the entry, `IN_TASK` clear, the search's nonce `x`, and the runtime and
the pool after calls that dispatch. -/
def Qh [Kraken.Labels] (c : Call) (x : UInt64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ RcAt d.dmem ∧ OldAt c d ∧ WordAt d.dmem c.it 1 0 ∧
    grindFound c.sponge = some (LeanVM.Prover.nonceOf x.toNat) ∧ g 38 = x.toBitVec ∧
    ∃ σ' lines', DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc [] lines' c.m0 d

/-- **At the hit** (`hit`): `Qh`, the state as at the entry. -/
def Ph [Kraken.Labels] (c : Call) (x : UInt64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FsAt d.dmem (g 5) c.sponge ∧ Qh c x g d

/-- The sponge at `join1`: four scalars waiting, the `duplexed` one. -/
def sH (c : Call) : Sponge := if c.sponge.pending.length = 4 then duplexed c.sponge else c.sponge

/-- After the state's `duplex` (`afterDup1`): `Qh`, four scalars waited, the state `duplexed`. -/
def Pd1 [Kraken.Labels] (c : Call) (x : UInt64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Qh c x g d ∧ FsAt d.dmem (g 5) (duplexed c.sponge) ∧ c.sponge.pending.length = 4

/-- At `join1`: `Qh`, the state `sH`'s, its count `p < 4` (ghost 39). -/
def Pj1 [Kraken.Labels] (c : Call) (x : UInt64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Qh c x g d ∧ FsAt d.dmem (g 5) (sH c) ∧ (g 39).toNat = (sH c).pending.length

section
variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

/-- `first_nonce`'s tables are apart from the state. -/
theorem tables_ps {r : Region} (hr : r ∈ tableRegions firstNonceTables) : Apart r.1 r.2 c.ps psSize :=
  (List.pairwise_append.mp (List.pairwise_cons.mp he.disj.2).2).2.2 r hr _ (List.mem_cons_self ..)

/-- **`Qh` across writes** to the stack or the state, ghost 38 kept. -/
theorem Qh.keep {x : UInt64} {g g' : Nat → BitVec 64} {d d' : MachineData} (hQ : Qh c x g d)
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ q, W q → InRange c.stk.1 c.stk.2 q ∨ InRange c.ps psSize q) (h38 : g' 38 = g 38) :
    Qh c x g' d' := by
  obtain ⟨hdf0, hrc, hold, hit, hfd, hx, σ', lines', hrt⟩ := hQ
  have hgi : GrindShared c.p c.wp c.T c.tb c.cell c.tlsIndex c.dtpoff c.m0.dmem c.it := by
    refine .inr (.inr (.inr (.inr ?_)))
    show ((c.tb + c.dtpoff) - (c.tb + c.dtpoff)).toNat < 1
    rw [BitVec.sub_self]; decide
  have hrcm := rc_tables
  have hrcnw : NoWrap Statement.TranscriptTier.rcAddr rcSize :=
    Disjoint.noWrap he.disj _ (List.mem_cons_of_mem _ (rc_rest (c := c)))
  refine ⟨hdf.trans hdf0, BytesAt.keep hrc hs fun i hi h => ?_, fun q hq => ?_,
    hit.of_agree fun i hi => ?_, hfd, h38.trans hx, σ', lines', hrt.keep hk hs (fun q h => ?_)
      fun l hl i hi h => ?_⟩
  · rw [rcBytes_length] at hi
    rcases hW _ h with h | h
    · exact not_inRange_of_apart (Apart.symm (he.stk_apart _ (rc_rest (c := c)))) hrcnw he.stk_nw hi h
    · exact not_inRange_of_apart (tables_ps he hrcm) hrcnw he.ps_nw hi h
  · obtain ⟨hs0, hp0, -⟩ := he.old_off hq
    exact (hs q fun h => (hW q h).elim hs0 hp0).trans (hold q hq)
  · obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero]
    refine hs _ fun h => (hW _ h).elim (it_off he).1 fun h => (he.shared _ hgi).1
      ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_self ..))), h⟩
  · rcases hW q h with h | h
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      exact stk_rt he h hrt (he.stack.2.2 j hj)
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      exact ps_rt he hj hrt
  · rcases hW _ h with h | h
    · exact he.gotOff l hl i hi h
    · exact he.gotPs l hl i hi h

end

section
variable [Host] {k : Nat} {c : Call} (he : Entry c)
include he

/-- **The hit**: after the hit batch's `first_nonce` the tag is `1`, to `hit` with its nonce. -/
theorem batch_hit (hp : Placed code k) {n i : Nat} {x : UInt64} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 672 (Out c) NoH afterBatch (Pb c n i x) g st)
    {R : MachineState → Prop}
    (kH : ∀ g st, At2 k c.m0 672 (Out c) (HIt c) hit (Ph c x) g st → Eventually (step1 Host.exe) R st) :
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
      refine ⟨fun i hi => (hA.kept.trans (hm.kept_ro hA.wf)) _ (he.psMap i hi), he.ps_nw,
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
      found_of_pb (FsAt.count_le he.fs) hn hno hf hx, h38, σ', lines',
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

/-- **The state's `duplex`** at the hit, four scalars waiting: its output at the frame's offset 40,
its stack below the frame; then `afterDup1`, the state `duplexed`. -/
theorem hit_dup (hD : DuplexSpec) {x : UInt64} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) (HIt c) hit (Ph c x) g st) (h4 : c.sponge.pending.length = 4)
    {st1 : MachineState} (hm : Match (hit.envAt k g st.data) wHit.S2 st1.data)
    (hpc : Stop.Ok (hit.envAt k g st.data) k st1 (.call duplexSym 402)) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', At2 k c.m0 672 (Out c) (HIt c) afterDup1 (Pd1 c x) g' st2) st1 := by
  obtain ⟨hfs, hQ⟩ := hA.p
  have hg5 : g 5 = c.ps := hA.fixed.regs .rdi
  have hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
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
  have hBnw : NoWrap B 680 := by unfold NoWrap; omega
  have t40 : (B + BitVec.ofNat 64 40).toNat = B.toNat + 40 := toNat_add_ofNat _ _ (by omega)
  have t296 : (B - BitVec.ofNat 64 296).toNat = B.toNat - 296 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hb0 : (hit.envAt k g st.data).regions[0]? = some (B, 680) := by rw [← hg17]; rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 672)]) (by decide +kernel)
  have hrsp1 : rspOf st1.data = B := by
    rw [show rspOf st1.data = _ from (hm.regs .rsp (.ptr 0 0) rfl).trans (eval_ptr (sz := 680) hb0 0)]
    exact BitVec.add_zero _
  have hrsi1 : reg st1.data .rsi = c.ps := by
    rw [show reg st1.data .rsi = _ from (hm.regs .rsi (.ptr 1 0) rfl).trans
      (eval_ptr (sz := 288) rfl 0), BitVec.add_zero]
    exact hg5
  have hrdi1 : reg st1.data .rdi = B + BitVec.ofNat 64 40 :=
    (hm.regs .rdi (.ptr 0 40) rfl).trans (eval_ptr (sz := 680) hb0 40)
  have hlim : ∀ {a : BitVec 64}, InLim (hit.envAt k g st.data) [(0, 0, 672)] a → InRange B 672 a :=
    fun h => inLim_single (r := 0) (sz := 680) hb0 (by unfold NoWrap; omega) h
  have hfr : ∀ {a : BitVec 64}, InRange B 672 a → InRange c.stk.1 c.stk.2 a := fun h =>
    (frame_in he (hBdef ▸ InRange.mono h (by decide))).1
  have hps1 : FsAt st1.data.dmem c.ps c.sponge := FsAt.keep (hg5 ▸ hfs) hs1 fun i hi h =>
    not_inRange_of_apart (Apart.symm hfp) hpnw hBnw
      (Nat.lt_of_lt_of_le hi (by decide)) (InRange.mono (m := 680) (hlim h) (by decide))
  have hQ1 : Qh c x g st1.data := Qh.keep he hQ hk1 hm.df hs1 (fun q h => .inl (hfr (hlim h))) rfl
  have hpre : DuplexPre c.sponge st1.data := by
    refine ⟨hQ1.1, ⟨by rw [hrsp1]; omega, by rw [hrsp1]; omega, fun i hi => ?_⟩, hQ1.2.1,
      by rw [hrsi1]; exact hps1, ?_, ?_⟩
    · have := hst.2.2 (c.n - 968 + i) (by omega)
      have e : rspOf c.m0 - BitVec.ofNat 64 c.n + BitVec.ofNat 64 (c.n - 968 + i) =
          rspOf st1.data - BitVec.ofNat 64 duplexStack + BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        have hs' : (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = (rspOf c.m0).toNat - c.n := hs
        rw [hrsp1, hDS, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), hs', t296]
        omega
      exact (hA.kept.trans hk1) _ (e ▸ this)
    · rw [hrdi1]
      intro i hi
      rw [addr_add]
      exact (hA.kept.trans hk1) _ ((hBdef ▸ frame_mapped he : Mapped c.m0.dmem B 680) (40 + i)
        (by omega))
    · have hsr : stackRegion st1.data duplexStack = (B - BitVec.ofNat 64 296, 304) := by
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
  have hsc : ∀ a, scratch st1.data duplexStack a → InRange (B - BitVec.ofNat 64 296) 296 a :=
    fun a h => by unfold scratch at h; rwa [hrsp1, hDS] at h
  have hout : ∀ a, scratch st1.data duplexStack a → Out c a := fun a h =>
    .inl (inRange_sub (hsc a h) (by rw [t296, hs]; omega) (by rw [t296, hs]; omega))
  refine At2.call (B := afterDup1) (H' := HIt c) (P' := Pd1 c x) hA hm hpc (hD c.sponge) hpre rfl
    (σ := []) (res := []) (resM := []) (p := 2) (lim := [(0, 0, 672)])
    (clim := [(0, 40, 64), (1, 0, 240)]) (cp := []) (Rc := scratch st1.data duplexStack)
    (by decide +kernel) (fun st2 hq => ?_) |>.mono fun st2 h => ⟨_, h⟩
  obtain ⟨-, hfs2, hso, hsv, hdf2⟩ := hq
  rw [hrsi1, hrdi1] at hso
  rw [hrsi1] at hfs2
  have hclim : ∀ a, InRange c.ps stateSize a ∨ InRange (B + BitVec.ofNat 64 40) scalarSize a →
      InLim (hit.envAt k g st.data) [(0, 40, 64), (1, 0, 240)] a := fun a h => by
    rcases h with h | h
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      have hp1 : (hit.envAt k g st.data).regions[1]? = some (c.ps, 288) := by rw [← hg5]; rfl
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), c.ps, 288, hp1, ?_, ?_⟩ <;>
        simp only [toNat_add_ofNat _ _ (show c.ps.toNat + j < 2 ^ 64 by unfold NoWrap at hpnw; omega)] <;>
        omega
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      refine ⟨_, List.mem_cons_self .., B, 680, hb0, ?_, ?_⟩ <;>
        simp only [addr_add, toNat_add_ofNat _ _ (show B.toNat + (40 + j) < 2 ^ 64 by omega)] <;>
        omega
  have hg' : ∀ j, gC [] [] [] (hit.envAt k g st.data) st2.data j = g j :=
    fun j => (gC_gok [] [] [] _ _ j (by simp [exOf])).trans rfl
  refine ⟨⟨hso.mono fun a h => ?_, fun a h => .inl (hout a h), fun r b n hr i hi h => ?_, hsv.2,
      hsv.1⟩,
    (fun cc hc => by cases hc), fresh2_none (by decide : afterDup1.rs.length ≤ 2),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) fun h => .inr (.inl h), ⟨?_, ?_, h4⟩⟩
  · rcases h with h | h | h
    · exact .inl (hclim a (.inl h))
    · exact .inl (hclim a (.inr h))
    · exact .inr (.inl h)
  · -- The callee's stack is apart from the frame and the state.
    have hL : (hit.envAt k g st.data).regions = [(g 17, 680), (g 5, 288)] := rfl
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
    | r + 2, hr => simp at hr
  · refine Qh.keep he hQ1 hsv.2 (hdf2.trans hQ1.1.symm) hso (fun q h => ?_) (hg' 38)
    rcases h with h | h | h
    · exact .inr (InRange.mono h (by decide))
    · exact .inl (hfr (inRange_sub h (by rw [t40]; omega) (by rw [t40]; omega)))
    · have := hsc _ h
      exact .inl (inRange_sub this (by rw [t296, hs]; omega) (by rw [t296, hs, hstk2]; omega))
  · show FsAt st2.data.dmem (gC [] [] [] _ st2.data 5) (duplexed c.sponge)
    rw [hg' 5, hg5]
    exact hfs2

/-- **After the state's `duplex`, to `join1`**: the count reloaded, zero. -/
theorem dup1_join (hp : Placed code k) {x : UInt64} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) (HIt c) afterDup1 (Pd1 c x) g st) {R : MachineState → Prop}
    (kJ : ∀ g st, At2 k c.m0 672 (Out c) (HIt c) join1 (Pj1 c x) g st →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hQ, hfs, h4⟩ := hA.p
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
    {st : MachineState} (hA : At2 k c.m0 672 (Out c) (HIt c) hit (Ph c x) g st)
    {R : MachineState → Prop}
    (kJ : ∀ g st, At2 k c.m0 672 (Out c) (HIt c) join1 (Pj1 c x) g st →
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
    exact Eventually.bind (hit_dup he hD hA h4 hm hpc) fun st2 ⟨_, hA2⟩ => dup1_join he hp hA2 kJ

end

end

end ProverAsm.Transcript.X64Tier.Grind
