module

public import ProverAsm.Transcript.X64Tier.Grind.Head
public import ProverAsm.Commit.X64.LeafHash.Basic
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Transcript.X64Tier.Grind.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind

/-!
# `grind`'s window head

From the window head (`win`, `n` windows searched, `IN_TASK` clear: `Pw`) the walk (`wWin`) stores
the window's environment on the frame, `best` (`usize::MAX`), sets `IN_TASK` and reads `TOPOLOGY`:
`IN_TASK` set (446) and `TOPOLOGY`'s initialization (310) are infeasible; with fewer than two
threads the scan (`scan`, 117), else the dispatch (`disp`, 153), both with `Pl` and `IN_TASK` set.
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Commit.X64 (DispatchRt)
open ProverAsm.Commit.X64 (Apart.symm InRange.exists)
open NativeRustcX64.Hasher NativeProver.Transcript
open ProverAsm.Statement.Keccak (firstNonceTables firstNonceStack)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wWin := run ProverX64V3Clmul.Transcript.ProverStateGrind.code
  (jumpTable ProverX64V3Clmul.Transcript.ProverStateGrind.code) cuts win.i win.S

@[expose] public section

section
variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

/-- **The thread's `IN_TASK` byte, after calls that dispatch** and may hand back some of the proof's
old block: none of the runtime's, none of the bytes `PoolReady` reads. -/
theorem it_rt {σ' : RtState} {f : List Region} {lines' : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc f lines' c.m0 d)
    (hf : ∀ b ∈ f, b ∈ c.old := by simp) :
    ¬σ'.own c.it ∧ ¬PoolReads c.p c.wp c.T c.cell c.sc.tbs c.sc.off d.dmem c.it := by
  have hg : GrindShared c.p c.wp c.T c.tb c.cell c.m0.dmem c.it := by
    refine .inr (.inr ?_)
    show ((c.tb + addrOf inTaskDtpoffLabel) - (c.tb + addrOf inTaskDtpoffLabel)).toNat < 1
    rw [BitVec.sub_self]; decide
  refine ⟨fun ho => ?_, fun hr => he.itReads ?_⟩
  · rcases disp_owns hrt ho with h | h | ⟨r, hr, h⟩
    · exact (it_off he).2.1 h
    · have := he.inTask.1 0 (by decide)
      rw [show c.it + BitVec.ofNat 64 0 = c.it from BitVec.add_zero _] at this
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at this
      exact absurd this (by decide)
    · rcases List.mem_append.mp hr with hr | hr
      · exact (he.old_off ⟨r, hf r hr, h⟩).2.2.1 (by
          show (c.it - c.it).toNat < 1
          rw [BitVec.sub_self]; decide)
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      exact (he.shared _ hg).1 ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi,
        List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩), h⟩
  · rcases hr with (h | h) | h
    · exact (he.pool_it (.of_later hrt h)).elim
    · exact .inl (.inr h)
    · exact .inr h

end

section
variable [Host] {k : Nat} {c : Call} (he : Entry c)
include he

/-- **The window's facts across writes** to the stack but the template, or to `IN_TASK`, with the
ghosts below `36` kept. -/
theorem pl_frame {n : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (hP : Pl c n g d)
    (hg5 : g 5 = c.ps) (hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ q, W q → (InRange c.stk.1 c.stk.2 q ∧ ¬InRange (g 17 + BitVec.ofNat 64 424) 200 q) ∨
      q = c.it)
    (hg : ∀ j, j < 36 → g' j = g j) : Pl c n g' d' := by
  obtain ⟨hfs, hdf0, htm, hpos, h34, hn, h32, h33, hno, hold, σ', lines', hrt⟩ := hP
  have hito := it_off he
  have hgi : GrindShared c.p c.wp c.T c.tb c.cell c.m0.dmem c.it := by
    refine .inr (.inr ?_)
    show ((c.tb + addrOf inTaskDtpoffLabel) - (c.tb + addrOf inTaskDtpoffLabel)).toNat < 1
    rw [BitVec.sub_self]; decide
  refine ⟨?_, hdf.trans hdf0, ?_, ?_, ?_, hn, ?_, ?_, hno, fun q hq => (hs q fun h => (hW q h).elim
    (fun h' => (he.old_off hq).1 h'.1) fun e => (he.old_off hq).2.2.1 (by
      rw [e]; show (_ - _ : BitVec 64).toNat < 1; rw [BitVec.sub_self]; decide)).trans (hold q hq),
    σ', lines', ?_⟩
  · rw [hg 5 (by decide), hg5]
    rw [hg5] at hfs
    refine FsAt.keep hfs hs fun i hi h => ?_
    have hi' : i < psSize := Nat.lt_of_lt_of_le hi (by decide)
    rcases hW _ h with ⟨hst, -⟩ | e
    · exact not_inRange_of_apart (Apart.symm he.stk_ps) he.ps_nw he.stk_nw hi' hst
    · refine (he.shared _ hgi).1 ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_self ..))), ?_⟩
      rw [← e]
      exact inRange_add _ hi'
  · rw [hg 17 (by decide)]
    have hl := length_lanesBytes (tmplOf c.sponge)
    unfold lanesSize at hl
    refine BytesAt.keep htm hs fun i hi h => ?_
    rcases hW _ h with ⟨-, ht⟩ | e
    · exact ht (inRange_add _ (by omega))
    · refine hito.1 ?_
      rw [← e]
      have h' : InRange (g 17) 680 (g 17 + BitVec.ofNat 64 424 + BitVec.ofNat 64 i) := by
        rw [addr_add]; exact inRange_add _ (by omega)
      rw [hg17] at h' ⊢
      exact (frame_in he h').1
  · rw [hg 30 (by decide)]; exact hpos
  · rw [hg 34 (by decide)]; exact h34
  · rw [hg 32 (by decide)]; exact h32
  · rw [hg 33 (by decide)]; exact h33
  · refine hrt.keep hk hs (fun q h => ?_) fun l hl i hi h => ?_
    · rcases hW q h with ⟨hst, -⟩ | rfl
      · obtain ⟨j, hj, rfl⟩ := InRange.exists hst
        exact stk_rt he hst hrt (he.stack.2.2 j hj)
      · exact it_rt he hrt
    · rcases hW _ h with ⟨hst, -⟩ | e
      · exact he.gotOff l hl i hi hst
      · refine he.itGot l hl i hi ?_
        rw [← e]
        show (_ - _ : BitVec 64).toNat < 1
        rw [BitVec.sub_self]; decide

/-- **A window cut's dirty bytes**: the frame and `IN_TASK`. -/
theorem dirtyW {A : Cut2} (hrs : A.rs = rsW) (hd : A.dirty = [(0, 0, 672), (3, 0, 1)])
    {g : Nat → BitVec 64} {d : MachineData} (hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672)
    (h34 : g 34 = c.it) {a : BitVec 64} (h : InLim (A.envAt k g d) A.dirty a) :
    InRange c.stk.1 c.stk.2 a ∨ InRange c.it 1 a := by
  have hb0 : (A.envAt k g d).regions[0]? = some (g 17, 680) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hrs]; rfl
  have hb3 : (A.envAt k g d).regions[3]? = some (g 34, 1) := by
    show (A.regions g)[3]? = _
    rw [Cut.regions_get, hrs]; rfl
  have hB := base_toNat he
  rw [hd] at h
  rcases inLim_cons h with h | h
  · have h' := inLim_single (r := 0) (lo := 0) (hi := 672) hb0
      (by rw [hg17]; unfold NoWrap; omega) h
    rw [hg17] at h'
    exact .inl (frame_in he (InRange.mono h' (by decide))).1
  · rw [← h34]
    exact .inr (inLim_single (r := 3) (lo := 0) (hi := 1) hb3 (by
      unfold NoWrap; have := (g 34).isLt; omega) h)

/-- **`first_nonce`'s tables at a cut** whose dirty bytes are the frame and `IN_TASK` are as at the
entry. -/
theorem tables_keep {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 672 (Out c) NoH A P g st (rtRel c.R0))
    (hdirty : ∀ a, InLim (A.envAt k g st.data) A.dirty a →
      InRange c.stk.1 c.stk.2 a ∨ InRange c.it 1 a)
    {q : BitVec 64} (hq : InRegions (tableRegions firstNonceTables) q) :
    st.data.dmem.get? q = c.m0.dmem.get? q :=
  hA.frame q fun h => by
    have ho := he.tables_off hq
    rcases h with h | h | h | h
    · exact (hdirty q h).elim ho.2.1 ho.2.2.1
    · exact h
    · exact ho.2.2.2 h
    · have := ho.1
      unfold Unm at h
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at this
      exact absurd this (by decide)

/-- **The window's facts after the window head's stores** (the frame's 72 to 160, `IN_TASK`). -/
theorem pl_keep {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) NoH win (Pw c n) g st (rtRel c.R0)) {S : SState} {st' : MachineState}
    (hm : Match (win.envAt k g st.data) S st'.data)
    (hlim : writesWithin S [(0, 72, 160), (3, 0, 1)] = true) {g' : Nat → BitVec 64}
    (hg : ∀ j, j ≠ 36 → g' j = g j) : Pl c n g' st'.data := by
  have hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hB := base_toNat he
  have h1 := he.stack.1
  have h2 := he.stack.2.1
  have hb0 : (win.envAt k g st.data).regions[0]? = some (g 17, 680) := rfl
  have hb3 : (win.envAt k g st.data).regions[3]? = some (g 34, 1) := rfl
  have hnw0 : NoWrap (g 17) 680 := by rw [hg17]; unfold NoWrap; omega
  refine pl_frame he hA.p.1 (hA.fixed.regs .rdi) hg17 (hm.kept_ro hA.wf) hm.df
    (hm.sameOutside_within hA.wf hlim) (fun q h => ?_) fun j hj => hg j (by omega)
  rcases inLim_cons h with h | h
  · have h' := inLim_single (r := 0) (lo := 72) (hi := 160) hb0
      (by unfold NoWrap at hnw0 ⊢; omega) h
    refine .inl ⟨(frame_in he (by rw [← hg17]; exact InRange.mono h' (by decide))).1, ?_⟩
    obtain ⟨j, hj, rfl⟩ := InRange.exists h'
    exact not_inRange_of_apart (by unfold Apart; rw [toNat_add_ofNat _ _ (by unfold NoWrap at hnw0; omega)]; omega)
      (by unfold NoWrap at hnw0 ⊢; omega) (by unfold NoWrap at hnw0 ⊢; rw [toNat_add_ofNat _ _ (by omega)]; omega) hj
  · have h' := inLim_single (r := 3) (lo := 0) (hi := 1) hb3 (by
      unfold NoWrap; have := (g 34).isLt; omega) h
    obtain ⟨j, hj, rfl⟩ := InRange.exists h'
    obtain rfl : j = 0 := by omega
    exact .inr (by rw [show g 34 + BitVec.ofNat 64 0 = g 34 from BitVec.add_zero _]; exact hA.p.1.2.2.2.2.1)

/-- **The window head**: `IN_TASK` clear and `TOPOLOGY` initialized, so to the scan (fewer than two
threads) or the dispatch (two or more), `IN_TASK` set. -/
theorem win_spec (hp : Placed ProverX64V3Clmul.Transcript.ProverStateGrind.code k) {n : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 672 (Out c) NoH win (Pw c n) g st (rtRel c.R0))
    {R : MachineState → Prop}
    (kS : ∀ g st, At2 k c.m0 672 (Out c) NoH scan (fun g d => Pl c n g d ∧ g 36 = 0#64) g st (rtRel c.R0) →
      Eventually (step1 Host.exe) R st)
    (kD : ∀ g st, At2 k c.m0 672 (Out c) NoH disp (fun g d => Pl c n g d ∧ 2 ≤ c.T) g st (rtRel c.R0) →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hl, hit⟩ := hA.p
  obtain ⟨hfs, hdf, htm, hpos, h34, hn, h32, h33, hno, -, σ', lines', hrt⟩ := hl
  obtain ⟨perf, eff, hw0, hw8, hw16, hT, -⟩ := hrt.2.2.1.1.1
  have hb2 : (win.envAt k g st.data).base 2 = addrOf topologyLabel := hA.m.labels topologyLabel 2 rfl
  have hb3 : (win.envAt k g st.data).base 3 = c.it :=
    (Env.base_eq (env := win.envAt k g st.data) (r := 3) (b := g 34) (n := 1) rfl).trans h34
  have hl3 : (win.envAt k g st.data).load 3 0 1 = BitVec.ofNat 64 0 :=
    ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (by
      rw [hb3, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hit)
  have hl16 : (win.envAt k g st.data).load 2 16 4 = BitVec.ofNat 64 0 :=
    ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (by rw [hb2]; exact hw16)
  have hl0 : (win.envAt k g st.data).load 2 0 8 = BitVec.ofNat 64 perf :=
    ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (by
      rw [hb2, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hw0)
  have hl8 : (win.envAt k g st.data).load 2 8 8 = BitVec.ofNat 64 eff :=
    ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (by rw [hb2]; exact hw8)
  refine At2.walk hp hA wWin (by simp [AllOf, Stop.RetOk])
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `IN_TASK` set: unreachable.
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, hl3] at hc
    exact absurd hc.1 (by decide)
  · -- `TOPOLOGY` not initialized: unreachable.
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, hl16, hl3] at hc
    exact absurd hc.1 (by decide)
  · -- Two threads or more: the dispatch.
    have h2 : 2 ≤ c.T := by
      have hpe := hrt.2.2.1.1.1
      by_contra hlt
      have hs : eff + perf < 2 := by omega
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, hl0, hl8] at hc
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
          (eff = 0 ∧ perf = 0) ∨ (eff = 0 ∧ perf = 1) ∨ (eff = 1 ∧ perf = 0) := by omega
      all_goals exact absurd hc.1 (by decide)
    exact kD _ _ (hA.next (B := disp) hm hpc (σ := []) (p := 4) (lim := [(0, 72, 160), (3, 0, 1)])
      (by decide +kernel) (fresh2_none (by decide : disp.rs.length ≤ 4)) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel)
        (h.elim id False.elim)))
      ⟨pl_keep he hA hm (by decide +kernel) fun _ _ => rfl, h2⟩)
  · -- Fewer than two threads: the scan.
    exact kS _ _ (hA.next (B := scan) hm hpc (σ := [(36, .lit 0)]) (p := 4)
      (lim := [(0, 72, 160), (3, 0, 1)]) (by decide +kernel)
      (fresh2_none (by decide : scan.rs.length ≤ 4)) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel)
        (h.elim id False.elim)))
      ⟨pl_keep he hA hm (by decide +kernel) fun j hj => by
        simp [gOf, sv, List.lookup, show (j == 36) = false from by simpa using hj]; rfl, rfl⟩)

end

end

end ProverAsm.Transcript.X64Tier.Grind
