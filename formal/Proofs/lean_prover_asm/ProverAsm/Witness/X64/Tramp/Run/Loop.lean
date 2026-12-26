module

public import ProverAsm.Witness.X64.Tramp.Run.Block
public meta import ProverAsm.Witness.X64.Tramp.Run.Walks

/-!
# `run`'s trampoline: the loop of a block's rounds

- `c586_step`: a round by its contract (`RoundSpec`): the state and `u` after the round
  (`states`), the ghosts `40` and `41` the round's quotient and remainder by `depth`;
- `c718_step`: the round's end; `depth` is not `0` and the round and `depth` fit in 32 bits, so the
  32-bit `div` is taken (`step_div`); then the next round, or at a segment's start the `lanes`
  call;
- `c747_step`: after a segment's `lanes` call, the next round or, after the last, the frees;
- `rounds_step`: the loop, from round `1` to the frees, every segment of the block committed.
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Lanes
open ProverAsm.Model.KeccakGkr.Witness (states blockInputs linearB_congr chi_congr iota_congr)
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- The ghosts after a round: `40` and `41` the round's quotient and remainder by `depth`. -/
def gRound (x : Ctx) (g : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 40 then BitVec.ofNat 64 (rnd g / x.depth) else
    if j = 41 then BitVec.ofNat 64 (rnd g % x.depth) else g j

omit [Host] in
theorem gRound_of {g : Nat → BitVec 64} {j : Nat} (h40 : j ≠ 40) (h41 : j ≠ 41) :
    gRound x g j = g j := by
  simp [gRound, h40, h41]

omit [Host] in
/-- A word of a buffer, as `bufOf` reads it. -/
theorem bufOf_eq {d : DataMem} {a : BitVec 64} {f : ProverAsm.Model.KeccakGkr.Witness.Buf}
    (h : BufIs d a 12800 f) : ∀ j < 12800, bufOf d a j = f j := by
  intro j hj
  unfold bufOf
  rw [(h j hj).2, UInt64.ofNat_toNat]

/-- **A round by its contract**: from a round's start, `RoundSpec` takes the machine to the round's
end with the state and `u` after the round, or to a stop entry. -/
theorem c586_step (hx : Ok x) (hspec : RoundSpec k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) c586 (P586 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 48 x.Out (Hh x) c718 (P718 x) g' st' (rtRel x.σ0.own) ∧ LowEq g g' ∧ rnd g' = rnd g) ∨
        AtStop st') st := by
  obtain ⟨⟨hb0, h32, h38, hrt, h42⟩, h43, hr1, hrl, hstu, hseg⟩ := hA.p
  have hB := hb0.1
  have ht := hb0.2.1
  have hbg := hb0.2.2.1
  have hcol := hb0.2.2.2.1
  have hdf := hb0.2.2.2.2
  obtain ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ := hB
  have hd0 := hx.depth_pos
  have hd24 := hx.depth_le
  have tlt : (g 25).toNat < x.nBlocks := by have := ht.2.1; have := hx.stopLe; omega
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hr0 := x.rsp0.isLt
  have hrs0 : roundStack ≤ x.S' + 8 := by
    have := hx.linStack; show ProverAsm.Statement.Keccak.linearStack + 8 ≤ _; omega
  -- the registers and the frame's words
  have hrsp : rspOf st.data = x.fr := rsp_cut hA rfl rfl f20
  have hrbx : reg st.data .rbx = g 39 := hA.m.regs .rbx (.var 39) rfl
  have hr12 : reg st.data .r12 = g 38 + 32#64 := (hA.m.regs .r12 _ rfl).trans (by
    show BinOp.apply .add .W64 (g 38) (BitVec.ofNat 64 32) = g 38 + 32#64
    simp only [BinOp.apply, low_W64, ext_W64])
  have hr14 : reg st.data .r14 = 0#64 := hA.m.regs .r14 (.lit 0) rfl
  have fw0 : frameWord st.data 0 = (g 32).toNat :=
    frameWord_of hA rfl hrsp f20 (o := 0) (v := .var 32) (by simp [c586, base, roundWords, blockWords])
  have fw8 : frameWord st.data 8 = (g 38).toNat :=
    frameWord_of hA rfl hrsp f20 (o := 8) (v := .var 38) (by simp [c586, base, roundWords, blockWords])
  have fw40 : frameWord st.data 40 = 2 ^ 64 - 1 :=
    frameWord_of hA rfl hrsp f20 (o := 40) (v := .lit noCap)
      (by simp [c586, base, roundWords, blockWords, taskWords])
  have fw64 : frameWord st.data 64 = (g 43).toNat :=
    frameWord_of hA rfl hrsp f20 (o := 64) (v := .var 43) (by simp [c586, base, roundWords])
  have hst0 : BitVec.ofNat 64 (frameWord st.data 0) = g 32 := by
    rw [fw0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hu0 : BitVec.ofNat 64 (frameWord st.data 8) = g 38 := by
    rw [fw8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- the state and `u`, live blocks
  obtain ⟨σ, hrtσ, -, hlive, -, -⟩ := id hrt
  have hstL : (g 32, blockBytes) ∈ σ.live := by rw [hlive]; simp
  have huL : (g 38, blockBytes) ∈ σ.live := by rw [hlive]; simp
  obtain ⟨hstM, hstW, -⟩ := hrtσ.2.1.2.2 _ hstL
  obtain ⟨huM, huW, -⟩ := hrtσ.2.1.2.2 _ huL
  have hsu : Apart (g 38) blockBytes (g 32) blockBytes := by
    have hp := hrtσ.2.1.2.1
    unfold LiveDisjoint at hp
    rw [hlive] at hp
    exact (List.pairwise_cons.mp hp).1 (g 32, blockBytes) (by simp)
  have hblk : ∀ p, InRange (g 32) stateBytes p ∨ InRange (g 38) stateBytes p →
      (x.σ0.own p ∨ Unm x.m0 p) ∧ ¬ scratchRet x.m0 x.S p ∧
        ¬ InRange x.col (8 * (x.slots * x.n)) p := by
    rintro p (h | h)
    · exact hx.blockByte hrt (b := (g 32, blockBytes)) (by simp) h
    · exact hx.blockByte hrt (b := (g 38, blockBytes)) (by simp) h
  have fab : ∀ p, FrameAndBelow st.data roundStack p → scratchRet x.m0 x.S p := fun p h ↦ by
    simp only [FrameAndBelow, frameBytes, hrsp] at h
    exact hx.fabS hrs0 h
  have notBlk : ∀ p, ¬ x.σ0.own p → (x.m0.dmem.get? p).isSome →
      ¬ InRange (g 32) stateBytes p ∧ ¬ InRange (g 38) stateBytes p := fun p h1 h2 ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · rcases (hblk p (by first | exact .inl h | exact .inr h)).1 with h' | h'
      · exact h1 h'
      · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at h2; cases h2
  -- the constants
  have htabs : ∀ t ∈ ProverAsm.Statement.Keccak.linearTables ++
      [(ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes)],
      TableOff st.data.dmem t (fun p ↦ InRange (g 32) stateBytes p ∨ InRange (g 38) stateBytes p ∨
        FrameAndBelow st.data roundStack p) := by
    intro t ht'
    have hmem : (t.1, t.2, ProverAsm.Statement.tableAlign t.1) ∈ rdTables :=
      List.mem_append_right _ (List.mem_map.mpr ⟨t, ht', rfl⟩)
    obtain ⟨hby, hnw, hal⟩ := hx.tablesAt hA rfl rfl f20 (Nat.le_of_lt ht.2.1) _ hmem
    refine ⟨hby, hnw, hal, fun i hi hw ↦ ?_⟩
    have ho := hx.tabOff _ ⟨_, hmem, inRange_add hi⟩
    have hmap : (x.m0.dmem.get? (tableAddr (t.1, t.2, ProverAsm.Statement.tableAlign t.1) +
        BitVec.ofNat 64 i)).isSome := by
      rw [(hx.tables _ hmem).1 i hi]; rfl
    have hnb := notBlk _ ho.2.1.1 hmap
    rcases hw with h | h | h
    · exact hnb.1 h
    · exact hnb.2 h
    · exact ho.1 (fab _ h)
  have hpre : RoundPre st.data := by
    simp only [RoundPre, hst0, hu0, stateBytes]
    refine ⟨⟨by rw [hrsp]; exact hfr.1, by
        rw [hrsp]; exact fun i hi ↦ hA.kept.getRt (hx.stackOff (hx.frS hi)).1 (hx.stackMapped (hx.frS hi)),
        by rw [hrsp]; unfold NoWrap frameBytes; omega⟩,
      ⟨by rw [hrsp]; omega, fun i hi ↦ ?_⟩,
      by rw [hrbx]; exact hr1, by rw [hrbx]; unfold rnd at hrl; omega, fw40,
      by rw [fw64, h43], hr12, hr14, hstM, hstW, huM, huW, hsu.symm,
      fun p h ↦ ?_, fun t ht' ↦ htabs t (List.mem_append_left _ ht'),
      htabs _ (List.mem_append_right _ (List.mem_singleton_self _)), hdf⟩
    · rw [hrsp]
      have key : ∀ {p}, scratchRet x.m0 x.S p → (st.data.dmem.get? p).isSome := fun hs ↦
        hA.kept.getRt (hx.stackOff hs).1 (hx.stackMapped hs)
      refine key (hx.fabS hrs0 ?_)
      exact inRange_add (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
    · have := hx.stackOff (fab p h)
      exact notBlk p this.1 (by
        have h2 := this.2.1
        unfold Unm at h2
        cases h0 : x.m0.dmem.get? p
        · rw [h0] at h2; exact absurd rfl h2
        · rfl)
  have hst : st = ⟨st.data, Host.addrOf (k + 586)⟩ := by
    obtain ⟨d, pc⟩ := st
    exact congrArg (fun q ↦ (⟨d, q⟩ : MachineState)) hA.pc
  rw [hst]
  refine (hspec st.data hpre).mono fun st' h ↦ h.imp (fun ⟨hpc, hpost⟩ ↦ ?_) id
  simp only [RoundPost, hst0, hu0, hrsp, hrbx, stateBytes] at hpost
  obtain ⟨hrsp', hrbp', hr12', hr14', hr13', hrbx', hdf', hbu, hbs, hso, hkept⟩ := hpost
  -- the bytes the round writes
  let W : BitVec 64 → Prop := fun p ↦ InRange (g 32) 102400 p ∨ InRange (g 38) 102400 p ∨
    InRange (x.fr - BitVec.ofNat 64 roundStack) roundStack p
  have hbelow : ∀ p, InRange (x.fr - BitVec.ofNat 64 roundStack) roundStack p →
      scratchRet x.m0 x.S p ∧ (InRange x.lo (x.fr - 8#64 - x.lo).toNat p ∨
        InRange (g 20 + BitVec.ofNat 64 0) (8 - 0) p) := by
    intro p h
    have hR0 := hrs0
    generalize roundStack = R at h hR0 ⊢
    have e1 : (x.fr - BitVec.ofNat 64 R).toNat = x.fr.toNat - R := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hnw : (x.fr - BitVec.ofNat 64 R).toNat + R ≤ 2 ^ 64 := by
      rw [e1]; omega
    have h' := (inRange_iff hnw).mp h
    rw [e1] at h'
    have hnw2 : (x.fr - BitVec.ofNat 64 R).toNat + (R + 1312) ≤ 2 ^ 64 := by
      rw [e1]; omega
    have hin2 : InRange (x.fr - BitVec.ofNat 64 R) (R + 1312) p := by
      rw [inRange_iff hnw2, e1]; omega
    refine ⟨hx.fabS hR0 hin2, ?_⟩
    · have e2 : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
        rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have e3 : (g 20 + BitVec.ofNat 64 0).toNat = x.fr.toNat - 8 := by
        rw [f20, BitVec.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      by_cases hlt : p.toNat < x.fr.toNat - 8
      · left
        rw [inRange_iff (by rw [e2]; omega), e2]
        omega
      · right
        rw [inRange_iff (by rw [e3]; omega), e3]
        omega
  have hWsub : ∀ p, W p → x.Out p ∨ Unm x.m0 p ∨ InRange (g 20 + BitVec.ofNat 64 0) (8 - 0) p := by
    rintro p (h | h | h)
    · rcases (hblk p (.inl h)).1 with h' | h'
      · exact .inl (.inr (.inl h'))
      · exact .inr (.inl h')
    · rcases (hblk p (.inr h)).1 with h' | h'
      · exact .inl (.inr (.inl h'))
      · exact .inr (.inl h')
    · rcases (hbelow p h).2 with h' | h'
      · exact .inl (.inl h')
      · exact .inr (.inr h')
  have hWoff : ∀ p, W p → ¬ InRange x.col (8 * (x.slots * x.n)) p := by
    rintro p (h | h | h) hc
    · exact (hblk p (.inl h)).2.2 hc
    · exact (hblk p (.inr h)).2.2 hc
    · exact (hx.colOff p hc).1 (hbelow p h).1
  -- the ghosts after the round
  let g' := gRound x g
  have hrs40 : ∀ q ∈ c586.rs, q.1 ≠ 40 ∧ q.1 ≠ 41 := by decide
  have hgj : ∀ j, j ≠ 40 → j ≠ 41 → g' j = g j := fun j h1 h2 ↦ gRound_of h1 h2
  have he : LowEq g g' := fun j hj ↦ hgj j (by omega) (by omega)
  have hr' : rnd g' = rnd g := by unfold rnd; rw [hgj 39 (by decide) (by decide)]
  have hbase : ∀ r, (c718.envAt k g' st'.data).base r = (c586.envAt k g st.data).base r := fun r ↦ by
    show (((c718.regions g')[r]?).map (·.1)).getD 0 = (((c586.regions g)[r]?).map (·.1)).getD 0
    rw [regions_same (A := c586) (B := c718) rfl fun q hq ↦ hgj _ (hrs40 q hq).1 (hrs40 q hq).2]
  have hav : ∀ v : Sym, symAvoids [40, 41] v = true →
      v.eval (c718.envAt k g' st'.data) = v.eval (c586.envAt k g st.data) :=
    eval_avoids fun j hj ↦ hgj j (fun h ↦ hj (by simp [h])) (fun h ↦ hj (by simp [h]))
  have hchk : ∀ w ∈ c586.words, w.off + w.n ≤ sizeAt c586.toCut w.r ∧
      (w.r = 4 → w.off + w.n ≤ 0 ∨ 8 ≤ w.off) ∧ symAvoids [40, 41] w.v = true := by decide
  -- the state and `u` after the round
  obtain ⟨n, hn⟩ : ∃ n, rnd g = n + 1 := ⟨rnd g - 1, by omega⟩
  have hS := bufOf_eq hstu.1
  have hU0 := bufOf_eq hstu.2
  have hu' : ∀ j < 12800, ProverAsm.Model.KeccakGkr.Witness.linearB (bufOf st.data.dmem (g 32))
      (bufOf st.data.dmem (g 38)) j = (states (blk x g) (n + 1)).2 j := fun j hj ↦ by
    rw [hn] at hS
    simp only [Nat.add_sub_cancel] at hS
    exact linearB_congr (fun i hi ↦ hS i hi) _ _ hj
  have hstu' : StU x g (rnd g) st'.data.dmem := by
    rw [hn]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have := hbs j hj
      rw [show (g 39).toNat = n + 1 from hn,
        iota_congr (fun i hi ↦ chi_congr hu' _ ((states (blk x g) n).1) hi) _ hj] at this
      exact this
    · rw [← hu' j hj]; exact hbu j hj
  refine ⟨g', ?_, he, hr'⟩
  refine At2.ofPieceG (B := c718) (g' := g') (H' := Hh x) (P' := P718 x) (W := W) hA hpc rfl rfl rfl
    (fun q hq ↦ hgj _ (hrs40 q hq).1 (hrs40 q hq).2) (fun j hj ↦ hgj j (by omega) (by omega))
    (fun q hq ↦ hq) (fun a h ↦ by unfold Hh at h ⊢; rwa [hgj 25 (by decide) (by decide)]) hkept hso
    (fun a ha ↦ ?_) (fun p hp ↦ ?_)
    (fun w hw ↦ ⟨hw, hav w.v (hchk w hw).2.2,
      hx.wordsMiss hA rfl rfl rfl (by decide) ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ (by decide)
        hWsub (hchk w hw).1 (hchk w hw).2.1⟩)
    (fun p hp ↦ by
      simp only [c718, base, labs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl)
    (baseAliases_ok rfl rfl (by rw [hgj 26 (by decide) (by decide), hgj 21 (by decide) (by decide),
      f26, f21]))
    (frameAlign_ok hx rfl rfl (by rw [hgj 20 (by decide) (by decide), f20])) rfl ?_
  · -- the round's writes
    rcases hWsub a ha with h | h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · have hnw := hx.frameNoWrap
      unfold NoWrap at hnw
      rw [← f20] at hnw
      have h' := (inRange_iff (x := g 20 + BitVec.ofNat 64 0) (n := 8 - 0)
        (by rw [BitVec.add_zero]; omega)).mp h
      rw [BitVec.add_zero] at h'
      refine .inl ⟨(4, 0, 1320), by decide, g' 20, 1320, ?_, ?_, ?_⟩
      · show (c718.regions g')[4]? = _
        rw [Cut.regions_get]; rfl
      · rw [hgj 20 (by decide) (by decide)]; simp only; omega
      · rw [hgj 20 (by decide) (by decide)]; simp only; omega
  · -- the registers
    simp only [c718, base, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf st'.data = (c718.envAt k g' st'.data).base 4 + BitVec.ofInt 64 8
      rw [hbase, hrsp', ← hrsp]
      exact hA.m.regs .rsp _ rfl
    · show reg st'.data .rbp = (c718.envAt k g' st'.data).base 0 + BitVec.ofInt 64 40
      rw [hbase, hrbp']
      exact hA.m.regs .rbp _ rfl
    · show reg st'.data .rbx = _
      rw [hrbx', eval_inc]
      show g 39 + 1#64 = g' 39 + 1#64
      rw [hgj 39 (by decide) (by decide)]
    · exact hr12'.trans ((hA.m.regs .r12 _ rfl).trans (hav _ rfl).symm)
    · show reg st'.data .r13 = g' 39
      rw [hr13', hgj 39 (by decide) (by decide)]
    · show reg st'.data .r14 = _
      rw [hr14']; rfl
  · -- the facts
    have hcol' : ColDone x x.start (g 25).toNat st'.data.dmem :=
      hcol.frame hx (by omega) hso fun a h hc ↦ hWoff a h hc
    have hrt' : RtNow x [(g 38, blockBytes), (g 32, blockBytes)] st'.data.dmem :=
      hrt.frameBs hx.tls hkept hso fun p hp ↦ by
        rcases hp with h | h | h
        · exact .inr ⟨(g 32, blockBytes), by simp, h⟩
        · exact .inr ⟨(g 38, blockBytes), by simp, h⟩
        · exact .inl (hx.stackOff (hbelow p h).1)
    refine ⟨⟨PR.congr he (hgj 42 (by decide) (by decide))
        ⟨⟨⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩, ht, hbg, hcol', hdf'⟩, h32, h38, hrt', h42⟩,
      by rw [hgj 43 (by decide) (by decide), hgj 32 (by decide) (by decide)]; exact h43,
      by rw [hr']; exact hr1, by rw [hr']; exact hrl, ?_, ?_⟩, ?_, ?_⟩
    · rw [hr']; exact StU.congr he hstu'
    · rw [hr', show (g' 25) = g 25 from hgj 25 (by decide) (by decide)]
      exact hseg.frame hx tlt (hx.segs_le (r := rnd g - 1) (by omega)) hso fun a h ↦ hWoff a h
    · rw [hr']; simp [g', gRound]
    · rw [hr']; simp [g', gRound]

/-- The ghosts of a call that sets none. -/
theorem lowEq_gC0 {env : Env} {d : MachineData} : LowEq env.vars (gC [] [] [] env d) :=
  fun _ _ ↦ rfl

/-- **A round's end**: the round's quotient and remainder by `depth` (the 32-bit `div`); then the
next round, or at a segment's start the `lanes` call for it. `depth = 0` and the 64-bit `div` are
contradictions. -/
theorem c718_step (hp : Placed code k) (hx : Ok x) (hls : LanesSpec x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) c718 (P718 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 48 x.Out (Hh x) c586 (P586 x) g' st' (rtRel x.σ0.own) ∧ LowEq g g' ∧ rnd g' = rnd g + 1) ∨
        ∃ g', At2 k x.m0 48 x.Out (Hh x) c747 (P747 x) g' st' (rtRel x.σ0.own) ∧ LowEq g g' ∧ rnd g' = rnd g) st := by
  obtain ⟨hpl, h40, h41⟩ := hA.p
  have hpl' := hpl
  obtain ⟨⟨hb0, h32, h38, hrt, h42⟩, h43, hr1, hrl, hstu, hseg⟩ := hpl
  have hB := hb0.1
  have ht := hb0.2.1
  have hbg := hb0.2.2.1
  obtain ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ := hB
  have hd0 := hx.depth_pos
  have hd24 := hx.depth_le
  have e35 : g 35 = BitVec.ofNat 64 x.depth := hbg.2.2.2.1
  have hr39 : (g 39).toNat = rnd g := rfl
  have hdep32 : (g 35).toNat = x.depth := by rw [e35, BitVec.toNat_ofNat]; omega
  -- `depth = 0` is a contradiction
  have hz : ∀ {env : Env}, env.vars 35 = g 35 →
      (SBool.cmp .eq .W64 (.var 35) (.lit 0)).eval env = true → False := fun he h ↦
    depth_ne hx e35 (he.symm.trans ((cond_eq h).mpr rfl))
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w718
    ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ (hz rfl hc.2.1).elim,
      fun st' ⟨_, hc, _⟩ ↦ (hz rfl hc.2.1).elim, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨_, hc, _⟩ ↦ absurd ((cond_eq hc.1).mp (shr_or_zero (a := g 39) (b := g 35)
        (by unfold rnd at hrl; omega) (by omega))) (by decide), trivial⟩
  -- the 32-bit `div`
  obtain ⟨d0, pc0⟩ := st1
  simp only [Stop.Ok] at hpc
  subst hpc
  have hrax : (low .W32 (d0.regs.get64 .rax)).toNat = rnd g := by
    rw [hm.regs .rax _ chk_718.1]
    show (low .W32 (ext .W32 (low .W32 (g 39)))).toNat = _
    simp only [low, ext, BitVec.toNat_setWidth, show Width.W32.bits = 32 from rfl]
    unfold rnd at hrl ⊢
    omega
  have hrcx : (low .W32 (d0.regs.get64 .rcx)).toNat = x.depth := by
    rw [hm.regs .rcx _ chk_718.2.1]
    show (low .W32 (g 35)).toNat = _
    rw [low_toNat', hdep32, show Width.W32.bits = 32 from rfl]
    omega
  refine Eventually.bind (step_div (Or.inl rfl) (r := .rcx) (i := 40) (j := 41)
    (infix_one hp.1 code_735) hm ?_ ?_ ?_ ?_) fun s hs ↦ ?_
  · rw [hm.regs .rdx _ chk_718.2.2]; rfl
  · intro h0
    have := congrArg BitVec.toNat h0
    rw [hrcx] at this
    simp at this
    omega
  · show g 40 = _
    rw [h40]
    simp only [udivW]
    rw [hrax, hrcx]
  · show g 41 = _
    rw [h41]
    simp only [umodW]
    rw [hrax, hrcx]
  obtain ⟨hps, hms⟩ := hs
  let env := c718.envAt k g st.data
  refine walk_then hp wDiv32 hA.wf ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩
    (by rw [hps, Nat.add_assoc]) hms ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · -- round `24`: past the last round
    intro st' ⟨_, hc, _⟩
    have : g 39 = BitVec.ofNat 64 24 := (cond_eq hc.2.1).mpr rfl
    have h24 : rnd g = 24 := by
      unfold rnd; rw [this]; rfl
    omega
  · intro st' ⟨_, hc, _⟩
    have : g 39 = BitVec.ofNat 64 24 := (cond_eq hc.2.1).mpr rfl
    have h24 : rnd g = 24 := by
      unfold rnd; rw [this]; rfl
    omega
  · -- the last round, its remainder not `0`
    intro st' ⟨_, hc, _⟩
    have hlast : rnd g = 24 - x.depth := by
      have : g 39 = g 42 := (cond_eq hc.1).mpr rfl
      unfold rnd; rw [this, h42, BitVec.toNat_ofNat]; omega
    have hrem : g 41 ≠ 0#64 := by
      have h := hc.2.1
      simp only [SBool.eval, Bool.not_eq_true'] at h
      intro h0
      have := (cond_eq h).mp (by
        show BinOp.apply .and .W64 (g 41) (g 41) = BitVec.ofNat 64 0
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, h0])
      exact absurd this (by decide)
    exact absurd (by rw [h41, hlast, hx.last_mod] : g 41 = 0#64) hrem
  · -- the next round
    intro st' ⟨hm', hc, hpc'⟩
    have hne : rnd g ≠ 24 - x.depth := by
      intro he
      have := (cond_eq hc.1).mp (by
        show g 39 = g 42
        rw [h42]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact he)
      exact absurd this (by decide)
    have hrem : rnd g % x.depth ≠ 0 := by
      intro h0
      have h := hc.2.1
      simp only [SBool.eval, Bool.not_eq_true'] at h
      have := (cond_eq h).mp (by
        show BinOp.apply .and .W64 (g 41) (g 41) = BitVec.ofNat 64 0
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, h41, h0])
      exact absurd this (by decide)
    have hseg' : (rnd g - 1) / x.depth = rnd g / x.depth := by
      have h1 := Nat.div_add_mod (rnd g) x.depth
      have h2 := Nat.mod_lt (rnd g) hd0
      rw [show rnd g - 1 = x.depth * (rnd g / x.depth) + (rnd g % x.depth - 1) by omega,
        Nat.mul_add_div hd0, Nat.div_eq_of_lt (a := rnd g % x.depth - 1) (by omega), Nat.add_zero]
    rw [hseg'] at hpl'
    refine .done _ (.inl (next_round hx hA rfl hm' hpc' chk_div32.1 chk_div32.2.1
      (by decide +kernel) hpl' (by omega)))
  · -- a segment's start: the `lanes` call
    intro st1 ⟨hm1, hc, hpc1⟩
    have hrem : rnd g % x.depth = 0 := by
      have h := hc.1
      simp only [SBool.eval, Bool.not_eq_false'] at h
      have h' : BinOp.apply .and .W64 (g 41) (g 41) = BitVec.ofNat 64 0 := (cond_eq h).mpr rfl
      rw [show BinOp.apply .and .W64 (g 41) (g 41) = g 41 by
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self], h41] at h'
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        have := Nat.mod_lt (rnd g) hd0; omega)] at this
      exact this
    have hmmr : rnd g = x.depth * (rnd g / x.depth) := by
      have := Nat.div_add_mod (rnd g) x.depth; omega
    have hsegM : (rnd g - 1) / x.depth + 1 = rnd g / x.depth := by
      obtain ⟨q, hq⟩ : ∃ q, rnd g = x.depth * q := ⟨rnd g / x.depth, hmmr⟩
      rw [hq, Nat.mul_div_cancel_left _ hd0]
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by
        rcases Nat.eq_zero_or_pos q with h | h
        · rw [h, Nat.mul_zero] at hq; omega
        · omega⟩
      rw [show x.depth * (q' + 1) - 1 = x.depth * q' + (x.depth - 1) by rw [Nat.mul_succ]; omega,
        Nat.mul_add_div hd0, Nat.div_eq_of_lt (a := x.depth - 1) (by omega), Nat.add_zero]
    have hmm := hx.segs_le hrl
    have hrdx : (reg st1.data .rdx).toNat = rnd g / x.depth := by
      rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ chk_div32.2.2.2.2.2.2.1]
      show (g 40).toNat = _
      rw [h40, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
        (by omega))]
    have hstu0 : StU x g (x.depth * (rnd g / x.depth)) st.data.dmem := by rw [← hmmr]; exact hstu
    rw [hsegM] at hseg
    obtain ⟨hr, hk1, hpre, hrt1, hcol1, hstu1, hseg1, hdf1⟩ := hx.lanesLeaf hA rfl rfl hb0.1 ht hbg
      hm1 chk_div32.2.2.1 (by decide) (by decide) chk_div32.2.2.2.1 chk_div32.2.2.2.2.1
      chk_div32.2.2.2.2.2.1 chk_div32.2.2.2.2.2.2.2.1 hrdx hmm hrt hb0.2.2.2.1 hb0.2.2.2.2 hstu0
      hseg
    refine (At2.call hA hm1 hpc1 (B := c747)
      (hls x.cp (x.fr + 136#64) x.col (g 32) x.n (g 25).toNat (rnd g / x.depth)) hpre rfl
      (σ := []) (res := []) (resM := []) (p := 9) (lim := [(4, 0, 8)]) (clim := []) (cp := [])
      (Rc := fun a ↦ LanesDsts x.col x.n (g 25).toNat (rnd g / x.depth) a ∨ scratch st1.data x.S' a)
      chk_div32.2.2.2.2.2.2.2.2 fun st2 hpost ↦ ?_).mono
      fun st2 h ↦ .inr ⟨_, h, lowEq_gC0, rfl⟩
    obtain ⟨heff, hrt2, hcol2, hstu2, hseg2, hdf2⟩ :=
      hx.lanesRet hA rfl rfl rfl hb0.1 ht hm1 hr hmm hrt1 hcol1 hstu1 hseg1 hpost
    refine ⟨heff, (fun c hc ↦ by cases hc), fresh2_none (by decide),
      baseAliases_ok rfl rfl (by show g 26 = g 21; rw [f26, f21]), frameAlign_ok hx rfl rfl f20,
      (fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) (by decide +kernel)
        (H' := Hh x (gC [] [] [] env st2.data)) (fun a h ↦ h) a h).elim .inl
          fun h ↦ .inr (.inl h)), ?_⟩
    rw [← hmmr] at hstu2
    exact ⟨⟨⟨hb0.1, ht, hbg, hcol2, hdf2⟩, h32, h38, hrt2, h42⟩, h43, hr1, hrl, hstu2, hseg2⟩

/-- **After a segment's `lanes` call**: the frees after the last round, every segment committed and
so block `t` done; else the next round. -/
theorem c747_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) c747 (P747 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 48 x.Out (Hh x) c586 (P586 x) g' st' (rtRel x.σ0.own) ∧ LowEq g g' ∧ rnd g' = rnd g + 1) ∨
        ∃ g', At2 k x.m0 48 x.Out (Hh x) c26 (P26 x) g' st' (rtRel x.σ0.own) ∧ g' 25 = g 25) st := by
  have hpl' := hA.p
  obtain ⟨⟨hb0, h32, h38, hrt, h42⟩, h43, hr1, hrl, hstu, hseg⟩ := hA.p
  obtain ⟨hB, ht, hbg, hcol, hdf⟩ := hb0
  have hB' := hB
  obtain ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ := hB
  have hd0 := hx.depth_pos
  have hd24 := hx.depth_le
  have tlt : (g 25).toNat < x.nBlocks := by have := ht.2.1; have := hx.stopLe; omega
  have hlast : (g 39 = g 42) ↔ rnd g = 24 - x.depth := by
    rw [h42]
    constructor
    · intro h; unfold rnd; rw [h, BitVec.toNat_ofNat]; omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact h
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w747 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the last round: the frees
    have hl := hlast.mp ((cond_eq hc.1).mpr rfl)
    obtain ⟨hpr', hW⟩ := PR.leaf hx hA rfl hm chk_747.1
      ⟨⟨hB', ht, hbg, hcol, hdf⟩, h32, h38, hrt, h42⟩
    have hseg' := hseg.frame hx tlt (hx.segs_le hrl) hW fun a h ↦ h.2.2.2
    rw [hl, hx.last_div] at hseg'
    refine .done _ (.inr ⟨_, hA.next hm hpc (B := c26) (σ := []) (p := 9) (lim := [(4, 0, 1320)])
      chk_747.2.1 (fresh2_none (by decide))
      (baseAliases_ok rfl rfl (by show g 26 = g 21; rw [f26, f21])) (frameAlign_ok hx rfl rfl f20)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel)
        (H' := Hh x (gOf [] (c747.envAt k g st.data))) fun _ h ↦ h)
      ⟨⟨hB', ht, hbg, hpr'.1.2.2.2.1.succ hx hseg', hpr'.1.2.2.2.2, h32, h38⟩, hpr'.2.2.2.1⟩, rfl⟩)
  · -- the next round
    have hne : rnd g ≠ 24 - x.depth := fun h ↦ absurd ((cond_eq hc.1).mp (hlast.mpr h)) (by decide)
    exact .done _ (.inl (next_round hx hA rfl hm hpc chk_747.1 chk_747.2.2 (by decide +kernel) hpl'
      (by omega)))

/-- **One round of the loop**: from a round's start, the next round's start, or the frees with the
block done, or a stop entry. -/
theorem round_iter (hp : Placed code k) (hx : Ok x) (hls : LanesSpec x.S') (hspec : RoundSpec k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) c586 (P586 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 48 x.Out (Hh x) c586 (P586 x) g' st' (rtRel x.σ0.own) ∧ g' 25 = g 25 ∧
        rnd g' = rnd g + 1) ∨
      (∃ g', At2 k x.m0 48 x.Out (Hh x) c26 (P26 x) g' st' (rtRel x.σ0.own) ∧ g' 25 = g 25) ∨ AtStop st') st := by
  refine (c586_step hx hspec hA).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨g1, hA1, he1, hr1⟩ | hstop
  · refine (c718_step hp hx hls hA1).bind fun st2 h2 ↦ ?_
    rcases h2 with ⟨g2, hA2, he2, hr2⟩ | ⟨g2, hA2, he2, hr2⟩
    · exact .done _ (.inl ⟨g2, hA2, by rw [he2 25 (by decide), he1 25 (by decide)], by omega⟩)
    · refine (c747_step hp hx hA2).mono fun st3 h3 ↦ ?_
      rcases h3 with ⟨g3, hA3, he3, hr3⟩ | ⟨g3, hA3, h25⟩
      · exact .inl ⟨g3, hA3, by rw [he3 25 (by decide), he2 25 (by decide), he1 25 (by decide)],
          by omega⟩
      · exact .inr (.inl ⟨g3, hA3, by rw [h25, he2 25 (by decide), he1 25 (by decide)]⟩)
  · exact .done _ (.inr (.inr hstop))

/-- **The loop of rounds**: from a round's start, the frees with block `t` done, or a stop
entry. -/
theorem rounds_step (hp : Placed code k) (hx : Ok x) (hls : LanesSpec x.S') (hspec : RoundSpec k) :
    ∀ n (g : Nat → BitVec 64) (st : MachineState),
      At2 k x.m0 48 x.Out (Hh x) c586 (P586 x) g st (rtRel x.σ0.own) → 24 - x.depth - rnd g ≤ n →
      Eventually (step1 Host.exe) (fun st' ↦
        (∃ g', At2 k x.m0 48 x.Out (Hh x) c26 (P26 x) g' st' (rtRel x.σ0.own) ∧ g' 25 = g 25) ∨ AtStop st') st
  | n, g, st, hA, hn => by
    refine (round_iter hp hx hls hspec hA).bind fun st1 h1 ↦ ?_
    rcases h1 with ⟨g1, hA1, h25, hr⟩ | h | h
    · have hle : rnd g1 ≤ 24 - x.depth := hA1.p.2.2.2.1
      cases n with
      | zero => omega
      | succ n =>
        exact (rounds_step hp hx hls hspec n g1 st1 hA1 (by omega)).mono fun _ h ↦
          h.imp (fun ⟨g', h1, h2⟩ ↦ ⟨g', h1, h2.trans h25⟩) id
    · exact .done _ (.inl h)
    · exact .done _ (.inr h)

end

end

end ProverAsm.Witness.X64.Tramp.Run
