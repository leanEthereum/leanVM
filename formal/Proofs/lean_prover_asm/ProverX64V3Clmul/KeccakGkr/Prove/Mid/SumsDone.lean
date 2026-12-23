module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsJob
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FreeState
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FreeCuts
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FreeCuts
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsCuts
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import ProverAsm.Model.KeccakGkr.Open.Prove

/-!
# `step_sums`' sums dispatch: back at a cut, `IN_TASK` cleared (x86-64)

From the dispatch's end (`AtDone`, directive `1153`) to the cut `c1153` with `P1153`, the state
`Mid.FreeState` starts from:

- `gS`: the head's ghosts, with `sums`' capacity (`81`) and length (`83`) both `n`;
- `done_word`: every word of `c1153` holds: a word of the head's cut `c1018` whose bytes the
  dispatch kept (`c1153_words`, `c1153_where`), or one of `n`'s three (`nWords`);
- `done_block`: a byte of a block of the run off the sums buffer kept its value;
- `blk1153_perm`: the run's blocks at the head are `P1153`'s;
- `done_P1153`, `done_enter`: from `AtDone` to `At2 … c1153 (P1153 c)`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement (SliceAt F192At)
open ProverX64V3Clmul.Mle.FillTab (Disp)

@[expose] public section

/-- The value reads only the ghosts off `bad` and the regions' bases (and labels). -/
def Sym.ghostOff (bad : Nat → Bool) : Sym → Bool
  | .lit _ => true
  | .var i => !bad i
  | .ptr _ _ => true
  | .label _ => true
  | .bin _ _ a b => a.ghostOff bad && b.ghostOff bad
  | .un _ _ a => a.ghostOff bad
  | _ => false

/-- `sums`' capacity's and length's ghosts. -/
def badS (j : Nat) : Bool := j == 81 || j == 83

variable [Kraken.Labels]

/-- The ghosts at `c1153`: the head's, `sums`' capacity (`81`) and length (`83`) both `n`. -/
def gS (c : Call) (g : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  if badS j then BitVec.ofNat 64 (nM c) else g j

end

/-- `c1153`'s words that are no ghost-only word of `c1018` off `81` and `83`: `sums`' capacity,
`n`, `n >> 32`. -/
@[expose] public def nWords : List Write :=
  [⟨0, 72, 8, .var 81⟩, ⟨0, 320, 8, .var 83⟩, ⟨0, 544, 8, .bin .shr .W64 (.var 83) (.lit 32)⟩]

/-! ## The words -/

public section

/-- A ghost-only value off `bad` has the same value in two environments that agree on the ghosts
off `bad` and on the regions. -/
theorem Sym.eval_ghostOff [Kraken.Labels] {bad : Nat → Bool} {env env' : Env}
    (hv : ∀ i, bad i = false → env.vars i = env'.vars i) (hr : env.regions = env'.regions) :
    ∀ s : Sym, s.ghostOff bad = true → s.eval env = s.eval env'
  | .lit _, _ => rfl
  | .var i, h => by
    simp only [Sym.ghostOff, Bool.not_eq_true'] at h
    simp only [Sym.eval, hv i h]
  | .ptr r o, _ => by simp only [Sym.eval, Env.base, hr]
  | .label _, _ => rfl
  | .bin op w a b, h => by
    simp only [Sym.ghostOff, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_ghostOff hv hr a h.1, eval_ghostOff hv hr b h.2]
  | .un op w a, h => by
    simp only [Sym.ghostOff] at h
    simp only [Sym.eval, eval_ghostOff hv hr a h]
  | .reg _, h => Bool.noConfusion h
  | .load .., h => Bool.noConfusion h
  | .loadx .., h => Bool.noConfusion h
  | .retAddr, h => Bool.noConfusion h
  | .vreg .., h => Bool.noConfusion h
  | .tern .., h => Bool.noConfusion h
  | .ite .., h => Bool.noConfusion h

theorem c1153_words : c1153.words.filter (fun w ↦
    !(decide (w ∈ c1018.words) && w.v.ghostOnly && w.v.ghostOff badS)) = nWords := by
  heavy_decide

theorem c1153_where : c1153.words.all (fun w ↦ (w.r == 0 && decide (16 ≤ w.off) &&
    decide (w.off + w.n ≤ 2016) && (decide (w.off + w.n ≤ 312) || decide (320 ≤ w.off))) ||
    (decide (w.r ∈ [5, 6, 7]) && decide (w.off + w.n ≤ 8))) = true := by
  heavy_decide

theorem nWords_c1018 : (⟨0, 72, 8, nS⟩ : Write) ∈ c1018.words ∧
    (⟨0, 320, 8, nS⟩ : Write) ∈ c1018.words ∧
    (⟨0, 544, 8, .bin .shr .W64 nS (.lit 32)⟩ : Write) ∈ c1018.words := by
  heavy_decide

theorem c1018_word16 : (⟨0, 16, 8, .var 105⟩ : Write) ∈ c1018.words := by heavy_decide

end

/-! ## The ghosts -/

public section

variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64}

omit [Kraken.Labels] in
theorem gS_eq {j : Nat} (h : badS j = false) : gS c g j = g j := by
  simp only [gS, h, Bool.false_eq_true, ↓reduceIte]

omit [Kraken.Labels] in
theorem gS_81 : gS c g 81 = BitVec.ofNat 64 (nM c) := rfl
omit [Kraken.Labels] in
theorem gS_83 : gS c g 83 = BitVec.ofNat 64 (nM c) := rfl

omit [Kraken.Labels] in
/-- `MidK` reads only ghosts off `81` and `83`. -/
theorem MidK.congrS [Kraken.Labels] {g' : Nat → BitVec 64} {d : MachineData} (h : MidK c g d)
    (e : ∀ i, badS i = false → g' i = g i) : MidK c g' d := by
  have e30 := e 30 rfl; have e31 := e 31 rfl; have e56 := e 56 rfl
  have e35 := e 35 rfl; have e36 := e 36 rfl; have e37 := e 37 rfl
  have e38 := e 38 rfl; have e39 := e 39 rfl; have e43 := e 43 rfl
  have e51 := e 51 rfl; have e52 := e 52 rfl; have e53 := e 53 rfl
  exact ⟨h.df, e30.trans h.g30, e31.trans h.g31, e56.trans h.g56, by rw [e36]; exact h.seg,
    e37.trans h.segLen, by rw [e35]; exact h.segCap, fun h0 ↦ e35.trans (h.segCap0 h0),
    by rw [e38]; exact h.point, by rw [e39]; exact h.pointLen, by rw [e43]; exact h.clone,
    h.weightsLen, h.mu, by rw [e52]; exact h.eq, by rw [e53, e51]; exact h.eqLen, h.value⟩

/-- **The run's blocks at the head are `P1153`'s**, up to order. -/
theorem blk1153_perm {tns : List (BitVec 64 × BitVec 64)} (hn : nM c < 2 ^ 58) :
    (sumsBl c g :: blkF c g tns).Perm (foldsFrom c tns 0 ++ bl1178 c (gS c g)) := by
  have e : ∀ j, badS j = false → gS c g j = g j := fun j h ↦ gS_eq h
  have hs : capBl (gS c g 82) (gS c g 81) 48 = [sumsBl c g] := by
    rw [capBl_sums (c := c) (g := gS c g) rfl rfl hn, e 82 rfl]
    rfl
  have hk : keptBl c (gS c g) = keptBl c g := by
    simp only [keptBl, segBl, e 35 rfl, e 36 rfl, e 38 rfl, e 43 rfl, e 51 rfl, e 52 rfl]
  have hb : bl1178 c (gS c g) = capBl (g 108) (g 107) 56 ++ (capBl (g 103) (g 104) 8 ++
      (capBl (g 105) (g 106) 8 ++ (capBl (g 101) (g 100) 24 ++
        (keptBl c g ++ (g 61, 24 * (g 60).toNat) :: [sumsBl c g])))) := by
    simp only [bl1178, bl1184, bl1191, bl1197, baseBlF, hk, hs, e 108 rfl, e 107 rfl, e 103 rfl,
      e 104 rfl, e 105 rfl, e 106 rfl, e 101 rfl, e 100 rfl, e 61 rfl, e 60 rfl]
  rw [hb]
  refine List.perm_iff_count.mpr fun a ↦ ?_
  simp only [blkF, blk702, foldsFrom, List.drop_zero, List.count_append, List.count_cons,
    List.count_nil]
  omega

end

/-! ## Back at the cut -/

public section

variable [Host] {k : Nat} {c : Call} {g : Nat → BitVec 64} {st0 st : MachineState}
  {lines lines' : Nat → BitVec 64 × Nat} {σc σ' : RtState} {tns : List (BitVec 64 × BitVec 64)}

/-- `c1153`'s regions are `c1018`'s. -/
theorem regions_1153 (d d' : MachineData) :
    (c1153.envAt k (gS c g) d).regions = (c1018.envAt k g d').regions :=
  regions_congr rfl fun p hp ↦ by
    rw [show c1018.rs = rs0 from rfl, rs0_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact gS_eq (by decide)

/-- **A byte of a block of the run off the sums buffer** kept its value through the dispatch. -/
theorem done_block (he : Entry c)
    (hw0 : Away k c c1018 (P1018 c) g st0 (fun _ ↦ False) lines (sumsBl c g :: blkF c g tns) σc
      st0.data)
    (hdj : (sumsBl c g :: blkF c g tns).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    (h : AtDone K2 k c c1018 (P1018 c) g st0 (fun _ ↦ False) lines (sumsBl c g :: blkF c g tns)
      σc (Bf2 c g) (Val2 c g) st0.data σ' lines' st)
    {b : Region} (hb : b ∈ blkF c g tns) : AgreeOn st0.data.dmem st.data.dmem b.1 b.2 :=
  fun i hi ↦ by
  have hr := hw0.run
  have hb' : b ∈ sumsBl c g :: blkF c g tns := List.mem_cons_of_mem _ hb
  have hin := inRange_of_lt b.1 hi
  have hsh : ¬c.X.Shared lines st0.data.dmem (b.1 + BitVec.ofNat 64 i) := (hr.blOff b hb' _ hin).1
  have hst := he.block_not_stack hr hb' hin
  refine h.same.2 _ fun hx ↦ ?_
  rcases hx with (hx | hx | ⟨s, hs, hx⟩ | ⟨hT, hx⟩ | hx) | hx | hx | hx | ⟨j, hj, hx⟩
  · exact hsh (shared_it hx)
  · obtain ⟨j, hj, e⟩ := eq_add_of_inRange hx
    exact hst (e ▸ he.frame_stack (by omega))
  · simp only [K2, List.mem_singleton] at hs
    subst hs
    obtain ⟨j, hj, e⟩ := eq_add_of_inRange hx
    rw [add_add_ofNat] at e
    exact hst (e ▸ he.frame_stack (by dsimp only at hj; omega))
  · exact hsh (.inl (.inl ⟨hT, hx⟩))
  · exact hst (he.out_stack hx).1
  · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart ((List.pairwise_cons.mp hdj).1 b hb)
      (hr.blockNw List.mem_cons_self) (hr.blockNw hb') hin hx
  · exact (hr.block_off hb' hin).1 hx
  · exact not_isNone_of_isSome (hr.block_off hb' hin).2 hx
  · exact hsh (.inl (.inr (.inr ⟨j, hj, hx⟩)))

/-- **A word of `c1153`** holds after the dispatch. -/
theorem done_word (he : Entry c) (hA : At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g st0)
    (hw0 : Away k c c1018 (P1018 c) g st0 (fun _ ↦ False) lines (sumsBl c g :: blkF c g tns) σc
      st0.data)
    (h : AtDone K2 k c c1018 (P1018 c) g st0 (fun _ ↦ False) lines (sumsBl c g :: blkF c g tns)
      σc (Bf2 c g) (Val2 c g) st0.data σ' lines' st) :
    ∀ w ∈ c1153.words, ∀ i < w.n,
      st.data.dmem.get? ((c1153.envAt k (gS c g) st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (c1153.envAt k (gS c g) st.data)) i) := by
  intro w hw
  have hb0 := region0 hA (A := c1018) rfl
  have hreg : (c1153.envAt k (gS c g) st.data).regions = (c1018.envAt k g st0.data).regions :=
    regions_1153 _ _
  have hregG : (c1153.envAt k g st.data).regions = (c1018.envAt k g st0.data).regions :=
    regions_congr rfl fun _ _ ↦ rfl
  have hbase : (c1153.envAt k (gS c g) st.data).base w.r = (c1018.envAt k g st0.data).base w.r := by
    unfold Env.base; rw [hreg]
  have hbaseG : (c1153.envAt k (gS c g) st.data).base w.r = (c1153.envAt k g st.data).base w.r := by
    unfold Env.base; rw [hreg, hregG]
  have hBf : ∀ q, Bf2 c g q → ∃ b ∈ sumsBl c g :: blkF c g tns, InRange b.1 b.2 q :=
    fun q hq ↦ ⟨_, List.mem_cons_self, hq⟩
  -- The word's bytes did not change since the head.
  have hag : ∀ i < w.n,
      st.data.dmem.get? ((c1018.envAt k g st0.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        st0.data.dmem.get? ((c1018.envAt k g st0.data).base w.r + BitVec.ofNat 64 (w.off + i)) := by
    have hf := List.all_eq_true.mp c1153_where w hw
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
    intro i hi
    rcases hf with ⟨⟨⟨hr0, h16⟩, h2016⟩, hsl⟩ | ⟨hgot, h8⟩
    · rw [hr0, Env.base_eq hb0]
      refine h.frame_get he hw0 hBf (by omega) (by omega) (fun s hs ↦ ?_) (fun h ↦ h)
      simp only [K2, List.mem_singleton] at hs
      subst hs
      exact offSlot_of he (by omega) (by decide) (by dsimp only; omega)
    · have hregs := regions_onEntry hA ⟨rfl, rfl⟩
      obtain ⟨l, hl, hbl⟩ : ∃ l ∈ runtimeSyms,
          (c1018.envAt k g st0.data).regions[w.r]? = some (gotAddr l, 8) := by
        rw [hregs, entry_regions]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hgot
        rcases hgot with e | e | e <;> rw [e]
        · exact ⟨"malloc", by simp [runtimeSyms], rfl⟩
        · exact ⟨"memcpy", by simp [runtimeSyms], rfl⟩
        · exact ⟨"free", by simp [runtimeSyms], rfl⟩
      rw [Env.base_eq hbl]
      have hcl := he.got_clean hl
      refine h.out_get (fun h ↦ h) (fun hx ↦ ?_) (hcl.2.2 _ (by omega))
        (not_unm_of_isSome (hcl.2.1 _ (by omega)))
      obtain ⟨j, hj, e⟩ := eq_add_of_inRange hx
      exact he.rt.2.2.2.2.2 l hl (w.off + i) (by omega) (e ▸ he.frame_stack (by omega))
  intro i hi
  by_cases hgen : decide (w ∈ c1018.words) && w.v.ghostOnly && w.v.ghostOff badS
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hgen
    obtain ⟨⟨hwA, hgo⟩, hgf⟩ := hgen
    have := hA.word_again (B := c1153) rfl hwA hgo (d := st.data) hag i hi
    rw [hbaseG, this, Sym.eval_ghostOff (bad := badS) (fun j hj ↦ (gS_eq hj).symm)
      (hreg.trans hregG.symm) w.v hgf]
  · have hn : w ∈ nWords := by
      rw [← c1153_words]
      exact List.mem_filter.mpr ⟨hw, by simpa using hgen⟩
    obtain ⟨h72, h320, h544⟩ := nWords_c1018
    have hnS : nS.eval (c1153.envAt k g st.data) = BitVec.ofNat 64 (nM c) :=
      nS_eval he hA.p.p.1.p.k.g31
    have h83 : (Sym.var 83).eval (c1153.envAt k (gS c g) st.data) = BitVec.ofNat 64 (nM c) := gS_83
    simp only [nWords, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · have := hA.word_again (B := c1153) rfl h72 rfl (d := st.data) hag i hi
      rw [hbaseG, this, hnS]
      rfl
    · have := hA.word_again (B := c1153) rfl h320 rfl (d := st.data) hag i hi
      rw [hbaseG, this, hnS]
      rfl
    · have := hA.word_again (B := c1153) rfl h544 rfl (d := st.data) hag i hi
      rw [hbaseG, this]
      show some (Sym.byteOf (BinOp.apply .shr .W64 (nS.eval _) _) i) =
        some (Sym.byteOf (BinOp.apply .shr .W64 ((Sym.var 83).eval _) _) i)
      rw [hnS, h83]

end

end ProverX64V3Clmul.KeccakGkr.Prove
