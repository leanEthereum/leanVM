module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsDone

/-!
# `step_sums`' sums dispatch: `P1153` and the cut `c1153` (x86-64)

- `done_P1153`: at the dispatch's end, `P1153` of the ghosts `gS`: the sums in the buffer (the
  call's `Val2`, bytes off the dispatch's own writes), `FK`'s facts from the head's `P883` across
  the dispatch (the run's blocks off the buffer kept, `done_block`; `mu` in the frame), the folds'
  headers, the run with its blocks reordered (`blk1153_perm`);
- `done_enter`: `At2` at `c1153` (`Away.enter`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement (SliceAt F192At)
open ProverAsm.Statement.Commit (UsizeAt off)

public section

variable [Host] {k : Nat} {c : Call} {g : Nat → BitVec 64} {st0 st : MachineState}
  {lines lines' : Nat → BitVec 64 × Nat} {σc σ' : RtState} {tns : List (BitVec 64 × BitVec 64)}

/-- **`P1153` at the dispatch's end.** -/
theorem done_P1153 (he : Entry c) (hA : At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g st0)
    (hf : FoldsT c g tns st0.data) (hr0 : MidRun c (sumsBl c g :: blkF c g tns) st0.data)
    (hw0 : Away k c c1018 (P1018 c) g st0 (fun _ ↦ False) lines (sumsBl c g :: blkF c g tns) σc
      st0.data)
    (h : AtDone K2 k c c1018 (P1018 c) g st0 (fun _ ↦ False) lines (sumsBl c g :: blkF c g tns)
      σc (Bf2 c g) (Val2 c g) st0.data σ' lines' st) : P1153 c (gS c g) st.data := by
  obtain ⟨⟨⟨hp883, hnle, -, hal, -⟩, -⟩, -, -⟩ := hA.p
  have hr := hw0.run
  have hdj := hr0.2.2
  have e : ∀ j, badS j = false → gS c g j = g j := fun j h ↦ gS_eq h
  have hlt := nM_lt he
  have hn58 : nM c < 2 ^ 58 := by have := nMax_eq; omega
  have hbuf : sumsBl c g ∈ sumsBl c g :: blkF c g tns := List.mem_cons_self
  -- The blocks off the buffer kept their bytes.
  have hag : AgreeBl (blkF c g tns) st0.data.dmem st.data.dmem := fun b hb ↦
    done_block he hw0 hdj h hb
  have h702 : AgreeBl (blk702 c g) st0.data.dmem st.data.dmem := hag.of_sub fun b hb ↦ by
    simp [blkF, hb]
  have hkept : AgreeBl (keptBl c g) st0.data.dmem st.data.dmem := h702.of_sub fun b hb ↦ by
    simp [blk702, hb]
  -- `mu`, in the frame.
  have hmu : AgreeOn st0.data.dmem st.data.dmem (BitVec.ofNat 64 (fr c 1560))
      (24 * (firstM c).mu.length) := fun i hi ↦ by
    obtain ⟨ea, hlt'⟩ := mu_addr he hi
    rw [ea]
    exact h.frame_get he hw0 (fun q hq ↦ ⟨_, hbuf, hq⟩) (by omega) (by omega)
      (fun s hs ↦ by
        simp only [K2, List.mem_singleton] at hs
        subst hs
        exact offSlot_of he (by omega) (by decide) (.inr (by dsimp only; omega))) (fun h ↦ h)
  -- The sums, from the call's result.
  obtain ⟨m, m', hv, hst⟩ := h.val
  have hsize : (atM c).sums.size = 2 * nM c := by
    show (ProverAsm.Model.KeccakGkr.stepSums _ _ _).size = _
    rw [ProverAsm.Model.KeccakGkr.size_stepSums]
    exact Nat.mul_comm _ _
  have hsums : PairsAt (fun _ ↦ True) st.data.dmem (g 82).toNat (atM c).sums := by
    refine pairsAt_keep (d := m') (d' := st.data) hv fun i hi ↦ ?_
    rw [toNat_ofNat_eq] at *
    have hin : InRange (sumsBl c g).1 (sumsBl c g).2 (g 82 + BitVec.ofNat 64 i) :=
      inRange_of_lt _ (show i < 48 * nM c by omega)
    have hsh : ¬c.X.Shared lines st0.data.dmem (g 82 + BitVec.ofNat 64 i) :=
      (hr.blOff _ hbuf _ hin).1
    have hstk := he.block_not_stack hr hbuf hin
    refine hst _ fun hx ↦ ?_
    rcases hx with hx | hx | ⟨s, hs, hx⟩ | ⟨hT, hx⟩ | hx
    · exact hsh (shared_it hx)
    · obtain ⟨j, hj, e'⟩ := eq_add_of_inRange hx
      exact hstk (e' ▸ he.frame_stack (by omega))
    · simp only [K2, List.mem_singleton] at hs
      subst hs
      obtain ⟨j, hj, e'⟩ := eq_add_of_inRange hx
      rw [add_add_ofNat] at e'
      exact hstk (e' ▸ he.frame_stack (by dsimp only at hj; omega))
    · exact hsh (.inl (.inl ⟨hT, hx⟩))
    · exact hstk (he.out_stack hx).1
  -- The folds at the end.
  obtain ⟨hl, h107, hfbuf, hfold⟩ := hf.keep (d' := st.data) hag
  have hrun := (h.away [] fun _ hb ↦ absurd hb List.not_mem_nil).run
  have hcw : SliceAt 24 8 (F192At (fun _ ↦ True)) st.data.dmem (gS c g 61).toNat (cwM c).toList := by
    rw [e 61 rfl]
    exact sliceE_keepCap hp883.cw (by simpa using hp883.cwLen.2.1) (h702 (g 61, 24 * (g 60).toNat) (by simp [blk702]))
  have hbwLen : gS c g 55 = BitVec.ofNat 64 c.output.blockWeights.size ∧
      0 < c.output.blockWeights.size := by
    rw [e 55 rfl]
    exact ⟨hp883.bwLen, by rw [hp883.bws]; exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)⟩
  refine ⟨⟨(hp883.k.keep hkept hmu h.df).congrS e, by rw [e 82 rfl]; exact hsums,
    ⟨hsize, gS_83, rfl, hn58⟩, hcw, by rw [e 62 rfl, e 60 rfl]; exact hp883.cwLen,
    by rw [e 54 rfl]; exact hp883.bw, hbwLen,
    ⟨(e 112 rfl).trans hp883.tls.1, (e 113 rfl).trans hp883.tls.2⟩, by rw [e 82 rfl]; exact hal⟩, tns,
    ⟨hl, (e 102 rfl).trans hp883.groupsLen.1, (e 107 rfl).trans h107, by rw [e 108 rfl]; exact hfbuf,
      fun i hi ↦ ?_⟩, ?_⟩
  · have hi' : i < tns.length := by rw [hl]; exact hi
    have hgi : (groupsM c).getD i (0, []) = (groupsM c)[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    have hti : tns.getD i (0, 0) = tns[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
    obtain ⟨f0, f1, -, f3, f4, -⟩ := hfold i hi hi'
    rw [e 108 rfl, hti]
    unfold ncM
    rw [hgi]
    exact ⟨f0, f1, f3, f4⟩
  · exact MidRun.perm1 ⟨⟨lines', σ', by simpa using hrun⟩, hr0.2.1, hr0.2.2⟩ (blk1153_perm hn58)

/-- **Back at the cut `c1153`** from the dispatch's end. -/
theorem done_enter (he : Entry c) (hA : At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g st0)
    (hf : FoldsT c g tns st0.data) (hr0 : MidRun c (sumsBl c g :: blkF c g tns) st0.data)
    (hw0 : Away k c c1018 (P1018 c) g st0 (fun _ ↦ False) lines (sumsBl c g :: blkF c g tns) σc
      st0.data)
    (h : AtDone K2 k c c1018 (P1018 c) g st0 (fun _ ↦ False) lines (sumsBl c g :: blkF c g tns)
      σc (Bf2 c g) (Val2 c g) st0.data σ' lines' st) :
    At2 k c.m0 2008 (Out c) NoH c1153 (P1153 c) (gS c g) st := by
  have hb0 := region0 hA (A := c1018) rfl
  have hreg := regions_1153 (k := k) (c := c) (g := g) st.data st0.data
  have hb0' : (c1153.envAt k (gS c g) st.data).base 0 = c.base := by
    unfold Env.base; rw [hreg]; exact (Env.base_eq hb0)
  have hw16 : WordAt st0.data.dmem (c.base + BitVec.ofNat 64 16) 8 (g 105).toNat := by
    refine ProverX64V3Clmul.Trace.wordAt_of_bytesAt fun i hi ↦ ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    rw [add_add_ofNat]
    have := hA.m.known _ c1018_word16 i hi
    rwa [Env.base_eq hb0] at this
  refine Away.enter he (h.away [] fun _ hb ↦ absurd hb List.not_mem_nil) h.pc rfl rfl rfl rfl
    (by decide) (fun p hp ↦ ?_) (fun j hj ↦ gS_eq (by simp [badS]; omega)) rfl rfl rfl
    ⟨by decide, by decide⟩ (fun p hp ↦ ?_) (done_word he hA hw0 h) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) (fun p hp ↦ ?_) (done_P1153 he hA hf hr0 hw0 h)
  · rw [show c1018.rs = rs0 from rfl, rs0_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact gS_eq (by decide)
  · simp only [c1153, base, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show reg st.data .rsp = (c1153.envAt k (gS c g) st.data).base 0 + BitVec.ofInt 64 16
      rw [hb0']
      exact h.rsp
    · have hr := h.regs (.rbp, .word 16) (by simp [K2])
      show reg st.data .rbp = gS c g 105
      rw [hr, gS_eq rfl]
      exact ProverX64V3Clmul.Pool.GPowers.ofNat_wordOf hw16
  · simp only [c1153, base, List.mem_singleton] at hp
    subst hp
    exact align0 he (by unfold Cut.envAt Cut.env at *; rw [hreg]; exact hb0)

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.done_P1153
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.done_enter

end ProverX64V3Clmul.KeccakGkr.Prove
