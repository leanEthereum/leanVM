import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA8b
import Rv64mcFaithful.ProofF.Whir.SampleQueriesFrame
import Rv64mcFaithful.ProofF.Shared.Lemmas.Block
import Rv64mcFaithful.ProofF.Shared.Lemmas.Layout

/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA8c

  **A8c** (labels 683 to 733, with the `Err` exits to 1503 and 1508): `sample_queries`, the queries stored at
  `0x38`, `0x148`, `0x140`, `lambda` sampled inline (the waiting challenge, or `duplex`), `query_weights =
  powers(lambda, |queries|)` at `0x2e8`, `merkle`, the reads stored, to C6.

  ## Main definitions

  * `afterQ8`, `afterQ8Fail`: `nonFinalBody`'s rest and panic after the queries

  ## Main results

  * `a8c_proof`
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Shared.Contracts (powersP PowersPost)
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)

/-! ## The Model after the queries -/

/-- `afterGrind` after the queries: `lambda`, the weights, `merkle`, then `afterReads`. -/
def afterQ8 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (root : List (BitVec 8)) (high z : List E)
    (v : E) (qs : List Word) : Model.TM Unit := do
  let lambda ← Model.TM.sample
  let queryWeights := (Model.powersM (Model.limbs lambda) qs.length).map Model.ofLimbsW
  let words ← Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) qs (leafWordsOf ℓ (foldOf cfg ℓ))
  afterReads X.logN cfg (basisRust X.cs sc) ℓ ((pairsOf cfg).drop (ℓ + 1)) s c al rs (X.logN - al.length) sub root
    high z v qs lambda queryWeights words

/-- `afterQ8`'s panic. -/
def afterQ8Fail (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (root : List (BitVec 8)) (high z : List E)
    (v : E) (qs : List Word) : Model.TState → Prop :=
  Then Model.TM.sample (fun _ => False) fun lambda =>
  let queryWeights := (Model.powersM (Model.limbs lambda) qs.length).map Model.ofLimbsW
  Then (Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) qs (leafWordsOf ℓ (foldOf cfg ℓ)))
    (fun _ => False) fun words =>
  afterReadsFail (nextOf X cfg sc ℓ) ℓ s c al rs (X.logN - al.length) sub root high z v qs lambda queryWeights
    words

section
variable {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
  {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {root : List (BitVec 8)} {high z : List E} {v : E}

theorem rest_q8 {t t1 : Model.TState} {qs : List Word}
    (h1 : (Model.sampleQueriesRust (blOf X.logN (rateOf cfg ℓ) al) (cfg.queries.getD ℓ 0)).run t = some (qs, t1))
    (h : Rest X (afterGrind X cfg sc ℓ s c al rs sub root high z v) t) :
    Rest X (afterQ8 X cfg sc ℓ s c al rs sub root high z v qs) t1 := by
  unfold Rest at *
  rw [h]
  unfold afterGrind
  rw [StateT.run_bind, h1]
  rfl

theorem prest_q8 {t t1 : Model.TState} {qs : List Word}
    (h1 : (Model.sampleQueriesRust (blOf X.logN (rateOf cfg ℓ) al) (cfg.queries.getD ℓ 0)).run t = some (qs, t1))
    (h : PRest X (afterGrindFail X cfg sc ℓ s c al rs sub root high z v) t) :
    PRest X (afterQ8Fail X cfg sc ℓ s c al rs sub root high z v qs) t1 := by
  unfold PRest at *
  rw [h]
  unfold afterGrindFail
  rw [then_some h1 id]
  rfl

theorem run_none_q8 {t : Model.TState}
    (h1 : (Model.sampleQueriesRust (blOf X.logN (rateOf cfg ℓ) al) (cfg.queries.getD ℓ 0)).run t = none)
    (h : Rest X (afterGrind X cfg sc ℓ s c al rs sub root high z v) t) : X.run = none := by
  unfold Rest at h
  rw [h]
  unfold afterGrind
  rw [StateT.run_bind, h1]
  rfl

theorem nofail_q8 {t : Model.TState}
    (h1 : (Model.sampleQueriesRust (blOf X.logN (rateOf cfg ℓ) al) (cfg.queries.getD ℓ 0)).run t = none)
    (h : PRest X (afterGrindFail X cfg sc ℓ s c al rs sub root high z v) t) : ¬ vsoFail X.t X.d X.cs X.regs := by
  unfold PRest at h
  rw [h]
  unfold afterGrindFail
  rintro (h' | ⟨a, t', ha, -⟩)
  · exact h'
  · rw [h1] at ha; cases ha

end

/-- **`sample_queries`' arguments on the caller's transcript's sponge**, with the slot at `0x2c0`. -/
theorem sq_pre {X : Ctx} {top : Word} {m M : MachineState} {t : Model.TState} {lv : List Hole}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hW : WindowsH X.env top m)
    (hx2 : X.regs .x2 = top) (hsp : X.sp.toNat = top.toNat - 896)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hT : Tr X M t) (hlv : ∀ b ∈ X.live, b ∈ lv) :
    Rv64mc.Spec.Transcript.SpongeAt M (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge) t.sponge ∧
      ReadOk X.env X.sp (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge)
        GenF.Layouts.Sponge.byteSize ∧
      DstOk X.env X.sp (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge) GenF.Layouts.Sponge.byteSize ∧
      ProtH X.env lv X.sp (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge)
        GenF.Layouts.Sponge.byteSize ∧
      Apart (X.sp + 704#64) GenF.Layouts.ResultVecU64.byteSize
        (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge) GenF.Layouts.Sponge.byteSize := by
  have e0 : X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge = X.regs .x10 := by
    simp [GenF.Layouts.Transcript.sponge]
  rw [e0]
  have hA := tr_win hP hW hx2
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hx := congrArg BitVec.toNat hx2
  obtain ⟨-, -, hOT, -⟩ := id hP
  obtain ⟨hs, hD⟩ := dx_pre hP hW hx2 (by omega) hT
  have e7 := Ctx.at_toNat hlo (by omega) (o := 704) (by decide)
  rw [show X.sp + 704#64 = X.at_ 704 from rfl]
  have h8 : (X.regs .x10).toNat / 8 * 8 = (X.regs .x10).toNat := by omega
  simp only [GenF.Layouts.Sponge.byteSize, GenF.Layouts.ResultVecU64.byteSize]
  refine ⟨hs, .inr ⟨?_, ?_⟩, hD, ⟨by omega, fun x h1 h2 => ⟨by omega, by omega, fun hb ht => ?_⟩⟩, ?_⟩
  · rw [inWindow_iff, h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · omega
  · unfold OffFree at hOT
    simp only [GenF.Layouts.Transcript.byteSize] at hOT
    rcases hOT with h | h | ⟨b, hb, hb1, hb2⟩
    · omega
    · omega
    · exact ⟨b, hlv b hb, by simp only [Hole.Mem, Hole.stop]; omega⟩
  · unfold Apart
    omega

theorem blOf_ne (logN rate : Nat) (al : List E) : blOf logN rate al ≠ 0 := by
  unfold blOf
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#64 : Word).toNat = 1 from rfl, Nat.one_mul,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide)))] at this
  exact absurd this (Nat.two_pow_pos _).ne'

/-- **`sample_queries`' write set**, from the frame: a step's at the entry's top, or the caller's sponge. -/
theorem sqW {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M : MachineState} {a : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2c0) (h11 : regs .x11 = X.regs .x10)
    (hw : HeapW X.env lv [] QueriesOut regs M a) :
    StepW X.env lv (X.regs .x2) a ∨ ((X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Sponge.byteSize) := by
  have e := Ctx.at_toNat hlo hhi (o := 0x2c0) (by omega)
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  unfold HeapW MayWriteH QueriesOut SretOut spongeAddr at hw
  rw [h2, h10, h11, show X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge = X.regs .x10 by
    simp [GenF.Layouts.Transcript.sponge]] at hw
  simp only [GenF.Layouts.ResultVecU64.byteSize] at hw
  rcases hw with h | (h | h) | h | h
  · exact .inl (.inl ⟨h.1, by omega⟩)
  · exact .inl (.inl ⟨by omega, by omega⟩)
  · exact .inr h
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))

/-- **`sample_queries`' frame as `call_post` takes it** (slot or transcript). -/
theorem sq_hk {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M m1 : MachineState}
    (hk : ∀ a, ¬ HeapW X.env lv [] QueriesOut regs M a → m1.getMem a = M.getMem a) :
    ∀ a, ¬ HeapW X.env lv [] (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecU64.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) regs M a →
      m1.getMem a = M.getMem a := fun a ha => hk a fun hw => ha (by
  unfold HeapW MayWriteH QueriesOut SretOut spongeAddr at *
  rw [show regs .x11 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge = regs .x11 by
    simp [GenF.Layouts.Transcript.sponge]] at hw
  rcases hw with h | (h | h) | h | h
  · exact .inl h
  · exact .inr (.inl (.inl h))
  · exact .inr (.inl (.inr ⟨h.1, by
      have := h.2; simp only [GenF.Layouts.Sponge.byteSize, GenF.Layouts.Transcript.byteSize] at this ⊢; omega⟩))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h)))

/-- **The caller's transcript after a sponge-only write** (`sample_queries`): the sponge `s`, the rest kept. -/
theorem tr_sq {X : Ctx} {g : LHeap} {lv : List Hole} {M m1 : MachineState} {t : Model.TState}
    {s : Model.SpongeRust} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hae : X.env.alloc = AllocEnv.image) (hAt : AllocAt X.env.alloc M g lv) (hlv : ∀ b ∈ X.live, b ∈ lv)
    (hlo : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat) (hT : Tr X M t)
    (hs : Rv64mc.Spec.Transcript.SpongeAt m1 (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge) s)
    (hf : FrameW (fun a => StepW X.env lv (X.regs .x2) a ∨ ((X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Sponge.byteSize)) M m1) :
    Tr X m1 { t with sponge := s } := by
  have hg := hAt.1
  have hn := hT.1.nowrap
  have hsa := (TranscriptStep.sponge0 hT.1).aligned
  have hD := hP.1.2.1
  obtain ⟨-, hbsl, hOT, hOP, -⟩ := id hP
  have hR := hP.1.2.2.1
  rw [← hT.2] at hR hOP
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have trW : ∀ x : Word, (X.regs .x10).toNat + 328 ≤ x.toNat → x.toNat < (X.regs .x10).toNat + 360 →
      m1.getMem x = M.getMem x := fun x h1 h2 => hf x (by
    rintro (h | h)
    · exact region_nWG hg hlo hlv (by decide) hsa hD hOT (by omega)
        (by simp only [GenF.Layouts.Transcript.byteSize]; omega) h
    · simp only [GenF.Layouts.Sponge.byteSize] at h; omega)
  have e328 : (X.regs .x10 + BitVec.ofNat 64 328).toNat = (X.regs .x10).toNat + 328 := toNat_add_ofNat (by omega)
  have e336 : (X.regs .x10 + BitVec.ofNat 64 336).toNat = (X.regs .x10).toNat + 336 := toNat_add_ofNat (by omega)
  have hpa : proofAddr m1 (X.regs .x10) = proofAddr M (X.regs .x10) := trW _ (by
    simp only [GenF.Layouts.Transcript.proof]; omega) (by simp only [GenF.Layouts.Transcript.proof]; omega)
  have h1 := hT.1.of_sponge hs ((trW _ (by simp only [GenF.Layouts.Transcript.stream_offset]; omega)
    (by simp only [GenF.Layouts.Transcript.stream_offset]; omega)).trans hT.1.streamOffset) hf
    (fun x h1 h2 hw => by
      rcases hw with h | h
      · exact region_nWG hg hlo hlv (by decide) hsa hD hOT (by simp only [GenF.Layouts.Transcript.proof] at h1; omega)
          h2 h
      · simp only [GenF.Layouts.Sponge.byteSize, GenF.Layouts.Transcript.proof] at h h1; omega)
    (fun x h1 h2 hw => by
      rcases hw with h | h
      · exact proof_nW hAt hlo hlv hae (by decide) hR hOP h1 h2 h
      · have hq1 := hT.1.proof_apart
        have hq2 := hT.1.proof.aligned
        simp only [GenF.Layouts.Proof.byteSize, GenF.Layouts.Transcript.byteSize, GenF.Layouts.Sponge.byteSize]
          at hq1 hq2 h h2
        omega)
    (fun b hb x h1 h2 hw => by
      have hbl := hlv b (hbsl b hb)
      have h8 := (hg.2.2.1.block b hbl).2.1
      rcases hw with h | h
      · exact nW_ofG hg hlo (.inr (.inl ⟨b, hbl, by simp only [Hole.Mem, Hole.stop]; omega⟩)) h
      · have := tr_bs hP hT b hb
        simp only [GenF.Layouts.Sponge.byteSize, GenF.Layouts.Transcript.byteSize] at this h
        omega)
    hT.1.stream_le
  refine ⟨?_, hpa.trans hT.2⟩
  have e : { t with sponge := s, streamOffset := t.streamOffset } = { t with sponge := s } := by cases t; rfl
  rw [e] at h1
  exact h1

/-! ## The Model's lengths (as A15's `PA15L`) -/

theorem qc8_le (w : BitVec 128) (bl : BitVec 64) (d count : Nat) :
    ∀ fuel s (res : List (BitVec 64)), res.length ≤ count →
      (Model.queryChunks w bl d count fuel s res).length ≤ count
  | 0, _, _, h => h
  | fuel + 1, s, res, h => by
    simp only [Model.queryChunks]
    split_ifs with hc
    · exact qc8_le w bl d count fuel _ _ (by simp only [List.length_append, List.length_singleton]; omega)
    · exact h

theorem qc8_ge (w : BitVec 128) (bl : BitVec 64) (d count : Nat) :
    ∀ fuel s (res : List (BitVec 64)), res.length ≤ (Model.queryChunks w bl d count fuel s res).length
  | 0, _, _ => le_refl _
  | fuel + 1, s, res => by
    simp only [Model.queryChunks]
    split_ifs with hc
    · have := qc8_ge w bl d count fuel (s + d) (res ++ [(w >>> (s % 128)).setWidth 64 &&& (bl - 1#64)])
      simp only [List.length_append, List.length_singleton] at this
      omega
    · exact le_refl _

theorem qc8_step (w : BitVec 128) (bl : BitVec 64) {d count fuel : Nat} {res : List (BitVec 64)} (hd : d ≤ 128)
    (h : res.length < count) (hf : 0 < fuel) : res.length < (Model.queryChunks w bl d count fuel 0 res).length := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  simp only [Model.queryChunks]
  rw [ite_eq_left (show 0 + d ≤ 128 ∧ res.length < count from ⟨by omega, h⟩)]
  have := qc8_ge w bl d count f (0 + d) (res ++ [(w >>> (0 % 128)).setWidth 64 &&& (bl - 1#64)])
  simp only [List.length_append, List.length_singleton] at this
  omega

theorem sql8_len (bl : BitVec 64) {d count : Nat} (hd : d ≤ 128) :
    ∀ fuel (res : List (BitVec 64)) (t : Model.TState) qs t', res.length ≤ count → count - res.length ≤ fuel →
      (Model.sampleQueriesLoop bl d count fuel res).run t = some (qs, t') → qs.length = count
  | 0, res, t, qs, t', h1, h2, h => by
    simp only [Model.sampleQueriesLoop] at h
    cases h
    omega
  | fuel + 1, res, t, qs, t', h1, h2, h => by
    simp only [Model.sampleQueriesLoop] at h
    split at h
    · rename_i hlt
      have e1 := qc8_le (Model.sampleWord t.sponge.sample.1) bl d count count 0 res h1
      have e2 := qc8_step (Model.sampleWord t.sponge.sample.1) bl hd hlt (fuel := count) (by omega)
      exact sql8_len bl hd fuel _ { t with sponge := t.sponge.sample.2 } qs t' e1 (by omega) h
    · cases h
      omega

/-- **`sample_queries` returns `count` queries.** -/
theorem sq8_len {bl : BitVec 64} {count : Nat} {t t' : Model.TState} {qs : List (BitVec 64)}
    (h : (Model.sampleQueriesRust bl count).run t = some (qs, t')) : qs.length = count := by
  unfold Model.sampleQueriesRust at h
  cases hd : Model.log2StrictRust bl with
  | none =>
    simp only [hd, Model.TM.ofOption, StateT.run, bind, StateT.bind] at h
    exact absurd h (by intro h; cases h)
  | some d =>
    simp only [hd, Model.TM.ofOption, StateT.run, bind, StateT.bind] at h
    have hd' : d ≤ 128 := by
      rw [Model.log2StrictRust_eq] at hd
      unfold LeanVM.Protocol.Verifier.log2Strict at hd
      split_ifs at hd with hc
      cases hd
      unfold LeanVM.Protocol.Verifier.bitLength
      rw [ite_eq_right (show ¬ bl.toNat = 0 by omega)]
      have := (Nat.log2_lt (by omega)).2 (bl.isLt)
      omega
    exact sql8_len bl hd' count [] t qs t' (by simp) (by simp) h

/-- **`merkle` returns one row per query, each of `leafWords` words.** -/
theorem mk8_len {root : List (BitVec 8)} {bl : BitVec 64} {qs : List (BitVec 64)} {lw : Nat}
    {t t' : Model.TState} {rows : List (List (BitVec 64))}
    (h : (Model.TM.merkle root bl qs lw).run t = some (rows, t')) :
    rows.length = qs.length ∧ ∀ w ∈ rows, w.length = lw := by
  change Model.TM.merkle root bl qs lw t = _ at h
  unfold Model.TM.merkle at h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  cases h
  refine ⟨by rw [← h2]; simp, fun w hw => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
  have := List.all_eq_true.1 h1 p hp
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.1

/-! ## `sample_queries` (labels 683 to 687) -/

theorem q8_window : ∀ logN < 31, ∀ r < 5, (match LeanVM.Parameters.Whir.ladder logN r with
    | none => true
    | some ls => ls.all fun l => decide (l.queries < 2 ^ 32)) = true := by
  decide +kernel

/-- **Every level's query count is below `2^32`** (as A15's `queries_lt`). -/
theorem q8_lt {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} (hOk : LvOk X cfg ℓ) :
    cfg.queries.getD ℓ 0 < 2 ^ 32 := by
  obtain ⟨hd, -, -, hl⟩ := hOk
  rw [Model.deriveConfigRust_eq] at hd
  obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.1 hd
  have hA : LeanVM.Parameters.Whir.Admissible X.logN X.rate := by
    by_contra hA
    rw [LeanVM.Parameters.Whir.ladder, ite_eq_right hA] at hls
    cases hls
  have hA' := hA
  unfold LeanVM.Parameters.Whir.Admissible LeanVM.Parameters.Whir.maxLogStack at hA'
  have hb := q8_window X.logN (by omega) X.rate (by omega)
  rw [hls] at hb
  simp only [List.all_eq_true, decide_eq_true_eq] at hb
  simp only [Model.configOf, List.getD_eq_getElem?_getD, List.getElem?_map] at hl ⊢
  rcases h : ls[ℓ]? with _ | l
  · simp
  · simpa using hb l (List.mem_of_getElem? h)

/-- The budget after the queries' buffer. -/
abbrev qP (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (al : List E) : Nat :=
  highP X cfg ℓ al + readOodP (X.logN - al.length) + allocP (8 * cfg.queries.getD ℓ 0)

/-- **After `sample_queries`' `Ok`** (label 688): the queries at `0x2c0` owning `bQ`, the transcript at `t3`, the
rest after the queries. -/
def N688 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t3 hv high z v bO qs bQ, K8 X cfg sc ℓ s c al rs sub hv high (bO ++ bQ) (qP X cfg ℓ al) r M ∧ Tr X M t3 ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) z bO ∧ z.length = X.logN - al.length ∧
    EReg r .x27 .x19 v ∧ U64VecAtH M (X.at_ 0x2c0) qs bQ ∧ qs.length = cfg.queries.getD ℓ 0 ∧
    Rest X (afterQ8 X cfg sc ℓ s c al rs sub (rootOf hv) high z v qs) t3 ∧
    PRest X (afterQ8Fail X cfg sc ℓ s c al rs sub (rootOf hv) high z v qs) t3

/-- **After `sample_queries`' `Err`** (label 688): the word at `0x2c8`, the niche at `0x2c0`, `K8` with the OOD
point's blocks. -/
def N688e (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ErrW X (M.getMem (X.at_ 0x2c8)) ∧ M.getMem (X.at_ 0x2c0) = 0xffffffffffffffff#64 ∧
    ∃ cfg sc ℓ s c al rs sub hv high z bO δ, K8 X cfg sc ℓ s c al rs sub hv high bO δ r M ∧
      SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) z bO

/-- **After `sample_queries`' call** (label 688): `N688` on `Ok`, `N688e` on `Err`. -/
theorem n688_post {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t : Model.TState} {hv high z : List E} {v : E}
    {r r' regs rr : Reg → Word} {M m1 : MachineState} {bV bS bR bF bA bG bRd bSub bH bHi bO lv : List Hole}
    {g : LHeap} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image)
    (hOk : LvOk X cfg ℓ) (hG : ∀ g ∈ s.glued, GluedFits X cfg ℓ al g)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al s.glued s.currentRoot bA bG)
    (hAt : AllocAt X.env.alloc M g lv)
    (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bH ++ bHi ++ bO) ++ X.live))
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bH ++ bHi ++ bO), b ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (highP X cfg ℓ al + readOodP (X.logN - al.length) + grownP al.length s.glued.length))
    (hr : K8r X cfg ℓ s c al rs sub hv high bRd bSub bH bHi r M) (hTr : Tr X M t)
    (hZ : SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) z bO) (hzl : z.length = X.logN - al.length)
    (hRs : Rest X (afterGrind X cfg sc ℓ s c al rs sub (rootOf hv) high z v) t)
    (hPRs : PRest X (afterGrindFail X cfg sc ℓ s c al rs sub (rootOf hv) high z v) t)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2c0) (h11 : regs .x11 = X.regs .x10)
    (h12 : regs .x12 = blOf X.logN (rateOf cfg ℓ) al) (h13 : regs .x13 = BitVec.ofNat 64 (cfg.queries.getD ℓ 0))
    (hk : ∀ a, ¬ HeapW X.env lv [] QueriesOut regs M a → m1.getMem a = M.getMem a)
    (hc : m1.code = M.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + (highP X cfg ℓ al + readOodP (X.logN - al.length) + grownP al.length s.glued.length))
        (queriesP regs M) live' ∧
      QueriesPost t lv [] (X.τ + (highP X cfg ℓ al + readOodP (X.logN - al.length) +
        grownP al.length s.glued.length)) regs M rr m1 live')
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9) (r18 : r' .x18 = r .x18)
    (r20 : r' .x20 = r .x20) (r21 : r' .x21 = r .x21) (r23 : r' .x23 = r .x23) (r24 : r' .x24 = r .x24)
    (r25 : r' .x25 = r .x25) (r27 : r' .x27 = (Model.limbs v).1) (r19 : r' .x19 = (Model.limbs v).2) :
    N688 X cfg sc ℓ s c al rs sub r' m1 ∨ N688e X r' m1 := by
  obtain ⟨h', live', hA', hpr, hm⟩ := hpost
  have hq := q8_lt hOk
  have hqp : queriesP regs M = allocP (8 * cfg.queries.getD ℓ 0) := by
    simp only [queriesP, h13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show cfg.queries.getD ℓ 0 < 2 ^ 64 by omega)]
    rfl
  rw [hqp] at hpr
  unfold QueriesPost at hm
  rw [h12, h13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show cfg.queries.getD ℓ 0 < 2 ^ 64 by omega)] at hm
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have kr : (∀ q, q + 8 ≤ 0x380 → (q + 8 ≤ 0x2c0 ∨ 0x2c0 + 24 ≤ q) →
      m1.getMem (X.at_ q) = M.getMem (X.at_ q)) →
      (∀ b ∈ bRd ++ bSub ++ bH ++ bHi ++ bO, Agree M m1 (b.addr / 8 * 8) (b.addr + b.size)) →
      K8r X cfg ℓ s c al rs sub hv high bRd bSub bH bHi r' m1 ∧
        SlotsVecH GenF.Layouts.E.byteSize EEl X m1 0x70 0xc8 (some 0x68) z bO := fun hsl hag =>
    ⟨k8r_move hr (fun b hb => hag b (List.mem_append_left _ hb))
      (fun o ho => hsl o (by have := k8_lt o ho; omega) (.inl (k8_lt o ho))) r8 r9 r18 r20 r21 r23 r24 r25,
     sv_agree hZ (hsl _ (by decide) (.inl (by decide))) (hsl _ (by decide) (.inl (by decide)))
      (fun o ho => by cases ho; exact hsl _ (by decide) (.inl (by decide)))
      (fun b hb => hag b (List.mem_append_right _ hb))⟩
  rcases hrun : (Model.sampleQueriesRust (blOf X.logN (rateOf cfg ℓ) al) (cfg.queries.getD ℓ 0)).run t with
    _ | ⟨qs, t3⟩ <;> simp only [hrun] at hm
  · obtain ⟨htag, hf0, hp'⟩ := hm
    subst hp'
    obtain ⟨hN, hsl, hag⟩ := call_post (bufs := []) (n := GenF.Layouts.ResultVecU64.byteSize) hP hlo hhi (by decide)
      (by decide) (by decide) hOk hG hV hLc hAt hperm hfr hhi' h2 h10 h11 (sq_hk hk) hc r2 hA' hpr
      (by simp) (by simp)
    rw [h10, X.at_add] at hf0 htag
    obtain ⟨k1, k2⟩ := kr hsl hag
    right
    exact ⟨⟨run_none_q8 hrun hRs, nofail_q8 hrun hPRs, hf0.ne_ok⟩, htag, cfg, sc, ℓ, s, c, al, rs, sub, hv,
      high, z, bO, _, ⟨bRd, bSub, bH, bHi, by simpa only [List.append_nil] using hN, k1⟩, k2⟩
  · obtain ⟨⟨bufs, hev, hp', hfrs⟩, hsp⟩ := hm
    obtain ⟨hN, hsl, hag⟩ := call_post (n := GenF.Layouts.ResultVecU64.byteSize) hP hlo hhi (by decide)
      (by decide) (by decide) hOk hG hV hLc hAt hperm hfr hhi' h2 h10 h11 (sq_hk hk) hc r2 hA' hpr hp' hfrs
    rw [h10, X.at_add] at hev
    rw [spongeAddr, h11] at hsp
    obtain ⟨k1, k2⟩ := kr hsl hag
    have hT3 := tr_sq hP hae hAt hlv (by omega) hTr hsp (fun a ha => hk a fun hw => ha (sqW hlo hhi h2 h10 h11 hw))
    rw [← sampleQueries_frame hrun] at hT3
    left
    exact ⟨t3, hv, high, z, v, bO, qs, bufs, ⟨bRd, bSub, bH, bHi, by simpa only [List.append_assoc] using hN, k1⟩,
      hT3, k2, hzl, ⟨r27, r19⟩, by simpa using hev, sq8_len hrun, rest_q8 hrun hRs, prest_q8 hrun hPRs⟩

/-- **`sample_queries` out of room: no room for `vsoP`.** -/
theorem a8_roomQ {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E} {gl : List Model.GluedClaimRust}
    (hOk : LvOk X cfg ℓ) (hne : ℓ ≠ cfg.folds.length - 1) (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ)
    (hgl : gl.length = 2 * ℓ)
    (h : ¬ Room X.env.alloc (X.τ + (highP X cfg ℓ al + readOodP (X.logN - al.length) + grownP al.length gl.length))
      (allocP (8 * cfg.queries.getD ℓ 0))) :
    ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  have hb := a8_budget hOk hne hal (a8_na hOk hal) (a3_ng hOk hgl)
  refine room_of ?_ h
  simp only [readsP] at hb
  simp only [highP]
  omega

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
theorem a8c_r1 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k688 : ∀ r M, N688 X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 1376 r M)
    (k688e : ∀ r M, N688e X r M → AtV p i Q ret top rest 1376 r M) (r : Reg → Word)
    (M : MachineState) (hC : S8c X cfg sc ℓ s c al rs sub r M) : AtV p i Q ret top rest 1366 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t, root, high, z, v, bO, hH8, hZ, hzl, ⟨e27, e19⟩, e13, hRs, hPRs⟩ := hC
  obtain ⟨hv, rfl, hK, hTr⟩ := k8_of_h8 hH8
  obtain ⟨bRd, bSub, bH, bHi, ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, hfr, hhi⟩⟩, hr⟩ := hK
  obtain ⟨-, -, -, -, -, -, -, e8, -, -, hF8, ⟨k23, k24, k25⟩, e9, e18, e20, e21⟩ := id hr
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hroom := F.room
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have h2 : r .x2 = X.sp := hFr.1
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hal16 := F.al
  have hts := tslot_of (o := 0x2c0) (n := 24) hP hTr (fun b hb => hperm.symm.subset (List.mem_append_right _ hb))
    (by rw [hx2]; omega) (by rw [hx2]; omega) (by rw [hx2]; omega) (by decide) (by decide) (by decide)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e9 (And.intro e18
    (And.intro e20 (And.intro e21 (And.intro e8 (And.intro e27 (And.intro e19 e13))))))))))
  have hSq := F.hSq t lv [] (X.τ + (highP X cfg ℓ al + readOodP (X.logN - al.length) + grownP al.length
    s.glued.length))
  have hsq := sq_pre (lv := lv) hP hW hx2 hsp hlo hTr (fun b hb => hperm.symm.subset (List.mem_append_right _ hb))
  have hK' := Hid.mk andI[hFr, hP, hr, hTr, hRs, hPRs, hOk, hG, hV, hLc, hAt, hperm, hfr, hhi, hF8, hZ, hzl]
  clear * - hp hL hW hae hroom hal16 hx2 hsp hlo hhi2 hsq hR hK' hS hSq k688 k688e
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1376] with [hL] using [hSq]
  all_goals obtain ⟨hFr, hP, hr, hTr, hRs, hPRs, hOk, hG, hV, hLc, hAt, hperm, hfr, hhi, hF8, hZ, hzl⟩ := hK'.get
  · exact hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact blOf_ne _ _ _
  · simpa only [spongeAddr, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] using hsq.1
  · rcases hsq.2.1 with h | h
    · exact absurd h (by decide)
    · simpa only [spongeAddr, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] using Or.inr (a := False) h
  · rcases hsq.2.2.1 with h | h
    · exact absurd h (by decide)
    · simpa only [spongeAddr, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] using Or.inr (a := False) h
  · simpa only [spongeAddr, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] using hsq.2.2.2.1.1
  · simpa only [spongeAddr, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] using hsq.2.2.2.1.2
  · have h := hsq.2.2.2.2
    unfold Apart at h
    simpa only [spongeAddr, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] using h
  · exact ⟨g, hAt, by simp, hhi⟩
  · exact (hW.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).callee (by show X.sp.toNat ≤ top.toNat; omega)
  · intro fr st r' m' ⟨h10, hs⟩ ha
    have hq := q8_lt hOk
    simp only [queriesP, updReg_apply, reduceCtorEq, ite_false, Tactic.rf, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show cfg.queries.getD ℓ 0 < 2 ^ 64 by omega)] at hs
    exact hS fr st r' m' ⟨h10, .inl (a8_roomQ hOk hF8.2.1 hF8.2.2.2.2.2.2.2.2.1 hF8.2.2.2.2.2.2.2.2.2 hs)⟩ ha
  · rcases n688_post hP hlo hhi2 hae hOk hG hV hLc hAt hperm hfr hhi hr hTr hZ hzl hRs hPRs rfl rfl rfl rfl rfl
      hret1_14 hret1_17 hret1_16 (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x8 ..).trans hR_9.symm)
      ((Tactic.rf_get_x9 ..).trans hR_5.symm) ((Tactic.rf_get_x18 ..).trans hR_6.symm)
      ((Tactic.rf_get_x20 ..).trans hR_7.symm) ((Tactic.rf_get_x21 ..).trans hR_8.symm)
      ((Tactic.rf_get_x23 ..).trans hR_2.symm) ((Tactic.rf_get_x24 ..).trans hR_3.symm)
      ((Tactic.rf_get_x25 ..).trans hR_4.symm) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x19 ..) with h | h
    · exact k688 _ _ h
    · exact k688e _ _ h

/-! ## `sample_queries`' `Err` (labels 688 to 692): to 1503 -/

/-- The slots labels 690 to 696 store to are outside `LvN`'s, `K8`'s and the OOD point's. -/
theorem k8c_off : ∀ o ∈ lvSlots ++ k8Slots ++ [0x70, 0xc8, 0x68], o + 8 ≤ 0x380 ∧ o ≠ 0x148 ∧ o ≠ 0x28 ∧
    o ≠ 0x140 ∧ o ≠ 0x38 ∧ o ≠ 0x30 := by decide

/-- **1503 after the store of label 690.** -/
theorem e1503_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {hv high z : List E} {bO : List Hole} {δ : Nat}
    {r r' : Reg → Word} {M M2 : MachineState} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hK : K8 X cfg sc ℓ s c al rs sub hv high bO δ r M)
    (hZ : SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) z bO)
    (hk : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M M2)
    (hsl : ∀ o ∈ lvSlots ++ k8Slots ++ [0x70, 0xc8, 0x68], M2.getMem (X.at_ o) = M.getMem (X.at_ o))
    (hc : M2.code = M.code) (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9)
    (r18 : r' .x18 = r .x18) (r20 : r' .x20 = r .x20) (r21 : r' .x21 = r .x21) (r23 : r' .x23 = r .x23)
    (r24 : r' .x24 = r .x24) (r25 : r' .x25 = r .x25) (hw : ErrW X (M2.getMem (X.at_ 0x148))) :
    E1503 X r' M2 := by
  obtain ⟨hK2, hag⟩ := k8_stores hlo hP hK hk (fun o ho => hsl o (List.mem_append_left _ ho)) hc r2 r8 r9 r18 r20
    r21 r23 r24 r25
  obtain ⟨bHi, hB, hHi⟩ := b8_of_k8 hK2
  exact ⟨high, z, bHi, bO, hB, hHi, sv_agree hZ (hsl _ (by decide)) (hsl _ (by decide))
    (fun o ho => by cases ho; exact hsl _ (by decide)) hag, hw⟩

set_option rv_sym.heap true in
/-- **`sample_queries`' `Err` exit** (labels 688 to 692): to 1503. -/
theorem a8c_r1e (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k1503 : ∀ r M, E1503 X r M → AtV p i Q ret top rest 3006 r M) (r : Reg → Word) (M : MachineState)
    (hC : N688e X r M) : AtV p i Q ret top rest 1376 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨hw, htag, cfg, sc, ℓ, s, c, al, rs, sub, hv, high, z, bO, δ, hK, hZ⟩ := hC
  obtain ⟨bRd, bSub, bH, bHi, ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨-, k24, -⟩,
    -⟩⟩ := id hK
  have hp := F.hp
  have hL := F.hL
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have h2 : r .x2 = X.sp := hV.1.1
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := F.win.after hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hal16 := F.al
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hR := And.intro h2 k24
  have hK' := Hid.mk andI[hw, hP, hK, hZ]
  clear * - hp hL hWM hroom hal16 hx2 hsp hlo hhi2 hR hK' hS htag k1503
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3006, 1386]
  all_goals obtain ⟨hw, hP, hK, hZ⟩ := hK'.get
  · refine k1503 _ _ (e1503_of hlo hP hK hZ
      (fw_store (fun _ _ => rfl) (at_stack hlo hhi2 (o := 0x148) (by decide)))
      (fun o ho => by
        obtain ⟨h1, h3, -⟩ := k8c_off o ho
        unfold Ctx.at_
        rw [sm_off (by omega) (by omega) (by omega)])
      (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x23 ..)
      ((Tactic.rf_get_x24 ..).trans hR_2.symm) (Tactic.rf_get_x25 ..) ?_)
    unfold Ctx.at_
    rw [MachineState.getMem_setMem_eq]
    exact hw
  · exact absurd htag hc


/-! ## The queries stored (labels 688 to 696) -/

theorem uvec_facts {M : MachineState} {a : Word} {ws : List Word} {bs : List Hole} (hu : U64VecAtH M a ws bs) :
    ∃ cap, M.getMem a = BitVec.ofNat 64 cap ∧ M.getMem (a + BitVec.ofNat 64 16) = BitVec.ofNat 64 ws.length ∧
      BodyAtH 8 WEl M cap (M.getMem (a + BitVec.ofNat 64 8)) ws bs := by
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, hlen, hle, hlt, hw, hbuf, hebl, he, rfl⟩ := hu
  have hnil : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl' => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
    exact (he k (by rw [hebl] at hk; exact hk) hk).2
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero] at hcap hptr hlen
  rw [hnil, List.append_nil]
  simp only [GenF.Layouts.K.byteSize] at hw hbuf ⊢
  refine ⟨cap, hcap, hlen, ⟨by omega, hlt, by rw [hptr]; exact hw, by rw [hptr]; exact hbuf, fun k hk => ?_⟩⟩
  have := (he k hk (by rw [hebl]; exact hk)).1
  rw [hptr]
  simpa [WEl, GenF.Layouts.K.byteSize] using this

theorem wv_agree {X : Ctx} {M M' : MachineState} {cs q : Nat} {l : Option Nat} {xs : List Word} {bs : List Hole}
    (h : SlotsVecH 8 WEl X M cs q l xs bs)
    (hc : M'.getMem (X.at_ cs) = M.getMem (X.at_ cs)) (hq : M'.getMem (X.at_ q) = M.getMem (X.at_ q))
    (hl : ∀ o, l = some o → M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) :
    SlotsVecH 8 WEl X M' cs q l xs bs :=
  SlotsVecH.agree h (by decide) hc hq hl hb fun p x hp ha he => by
    simp only [WEl] at he ⊢
    have := agree_word ha (k := 0) (by omega) (by omega) (by omega)
    rw [BitVec.add_zero] at this
    exact this.trans he

/-- **The queries' frame**: `K8` with the OOD point's and the queries' blocks before `more`, the OOD point at `0x70`,
`0xc8`, `0x68`, the queries at `0x38`, `0x148`, `0x140`, the OOD value in `x27` and `0x28`, `next_root`'s last word at
`0x30`. -/
def Q8 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (hv high z : List E) (v : E) (qs : List Word)
    (more : List Hole) (δ : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bO bQ, K8 X cfg sc ℓ s c al rs sub hv high (bO ++ bQ ++ more) δ r M ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) z bO ∧ z.length = X.logN - al.length ∧
    SlotsVecH 8 WEl X M 0x38 0x148 (some 0x140) qs bQ ∧ qs.length = cfg.queries.getD ℓ 0 ∧
    r .x27 = (Model.limbs v).1 ∧ M.getMem (X.at_ 0x28) = (Model.limbs v).2 ∧
    M.getMem (X.at_ 0x30) = (Model.limbs (hv.getD 1 0)).2

/-- **The waiting challenge's test** (label 697): `Q8`, the transcript at `t3`, the rest after the queries. -/
def N697 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t3 hv high z v qs, Q8 X cfg sc ℓ s c al rs sub hv high z v qs [] (qP X cfg ℓ al) r M ∧ Tr X M t3 ∧
    Rest X (afterQ8 X cfg sc ℓ s c al rs sub (rootOf hv) high z v qs) t3 ∧
    PRest X (afterQ8Fail X cfg sc ℓ s c al rs sub (rootOf hv) high z v qs) t3

/-- **`N697` from the state after the stores** of labels 690 and 693 to 696. -/
theorem n697_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t3 : Model.TState} {hv high z : List E} {v : E}
    {qs : List Word} {bO bQ : List Hole} {r r' : Reg → Word} {M M2 : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hK : K8 X cfg sc ℓ s c al rs sub hv high (bO ++ bQ) (qP X cfg ℓ al) r M) (hTr : Tr X M t3)
    (hZ : SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) z bO) (hzl : z.length = X.logN - al.length)
    (hu : U64VecAtH M (X.at_ 0x2c0) qs bQ) (hql : qs.length = cfg.queries.getD ℓ 0)
    (hRs : Rest X (afterQ8 X cfg sc ℓ s c al rs sub (rootOf hv) high z v qs) t3)
    (hPRs : PRest X (afterQ8Fail X cfg sc ℓ s c al rs sub (rootOf hv) high z v qs) t3)
    (hk : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M M2)
    (hsl : ∀ o ∈ lvSlots ++ k8Slots ++ [0x70, 0xc8, 0x68], M2.getMem (X.at_ o) = M.getMem (X.at_ o))
    (hc : M2.code = M.code)
    (w38 : M2.getMem (X.at_ 0x38) = M.getMem (X.at_ 0x2c0)) (w148 : M2.getMem (X.at_ 0x148) = M.getMem (X.at_ 0x2c8))
    (w140 : M2.getMem (X.at_ 0x140) = M.getMem (X.at_ 0x2d0)) (w28 : M2.getMem (X.at_ 0x28) = (Model.limbs v).2)
    (w30 : M2.getMem (X.at_ 0x30) = (Model.limbs (hv.getD 1 0)).2)
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9) (r18 : r' .x18 = r .x18)
    (r20 : r' .x20 = r .x20) (r21 : r' .x21 = r .x21) (r23 : r' .x23 = r .x23) (r24 : r' .x24 = r .x24)
    (r25 : r' .x25 = r .x25) (r27 : r' .x27 = (Model.limbs v).1) :
    N697 X cfg sc ℓ s c al rs sub r' M2 := by
  obtain ⟨hK2, hag⟩ := k8_stores hlo hP hK hk (fun o ho => hsl o (List.mem_append_left _ ho)) hc r2 r8 r9 r18 r20
    r21 r23 r24 r25
  obtain ⟨bRd, bSub, bH, bHi, hN, -⟩ := hK
  obtain ⟨-, hT2, -⟩ := lvN_stores hlo hae hP hN hTr hk
    (fun o ho => hsl o (List.mem_append_left _ (List.mem_append_left _ ho))) r2 hc
  obtain ⟨cap, hcap, hlen, hbody⟩ := uvec_facts hu
  rw [X.at_add, show 0x2c0 + 16 = 0x2d0 from rfl] at hlen
  rw [X.at_add, show 0x2c0 + 8 = 0x2c8 from rfl] at hbody
  exact ⟨t3, hv, high, z, v, qs, ⟨bO, bQ, by simpa only [List.append_nil] using hK2,
    sv_agree hZ (hsl _ (by decide)) (hsl _ (by decide)) (fun o ho => by cases ho; exact hsl _ (by decide))
      (fun b hb => hag b (List.mem_append_left _ hb)), hzl,
    ⟨cap, w38.trans hcap, w140.trans hlen, by
      rw [w148]
      exact BodyAtH.agree hbody (by decide) (fun b hb => hag b (List.mem_append_right _ hb)) fun p x hp ha he => by
        simp only [WEl] at he ⊢
        have := agree_word ha (k := 0) (by omega) (by omega) (by omega)
        rw [BitVec.add_zero] at this
        exact this.trans he⟩, hql, r27, w28, w30⟩, hT2, hRs, hPRs⟩

set_option rv_sym.heap true in
/-- **The queries stored** (labels 688 to 696): to `N697`; the `Err` branch at 692 is dead (the queries' capacity is
not the niche). -/
theorem a8c_r2a (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k697 : ∀ r M, N697 X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 1394 r M) (r : Reg → Word)
    (M : MachineState) (hC : N688 X cfg sc ℓ s c al rs sub r M) : AtV p i Q ret top rest 1376 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t3, hv, high, z, v, bO, qs, bQ, hK, hTr, hZ, hzl, ⟨e27, e19⟩, hu, hql, hRs, hPRs⟩ := hC
  obtain ⟨bRd, bSub, bH, bHi, ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩, ⟨-, -, -, -, -, -, -, e8, -, -, -,
    ⟨k23, k24, k25⟩, e9, e18, e20, e21⟩⟩ := id hK
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have h2 : r .x2 = X.sp := hV.1.1
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := F.win.after hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hal16 := F.al
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  obtain ⟨cap, hcap, -, hbody⟩ := uvec_facts hu
  have hcb : cap < 2 ^ 64 := hbody.2.1
  have hcb2 := hbody.2.2.1
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e9 (And.intro e18
    (And.intro e20 (And.intro e21 (And.intro e8 (And.intro e27 e19)))))))))
  have hK' := Hid.mk andI[hP, hK, hTr, hZ, hzl, hu, hql, hRs, hPRs]
  clear * - hp hL hWM hae hroom hal16 hx2 hsp hlo hhi2 hR hK' hcap hcb hcb2 k697
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1394, 3006]
  all_goals obtain ⟨hP, hK, hTr, hZ, hzl, hu, hql, hRs, hPRs⟩ := hK'.get
  · exfalso
    rw [show X.sp + 704#64 = X.at_ 704 from rfl, hcap] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcb,
      show (18446744073709551615#64 : Word).toNat = 18446744073709551615 from rfl] at this
    omega
  · refine k697 _ _ (n697_of hlo hae hP hK hTr hZ hzl hu hql hRs hPRs
      (fw_store (fw_store (fw_store (fw_store (fw_store (fun _ _ => rfl)
        (at_stack hlo hhi2 (o := 0x148) (by decide))) (at_stack hlo hhi2 (o := 0x28) (by decide)))
        (at_stack hlo hhi2 (o := 0x140) (by decide))) (at_stack hlo hhi2 (o := 0x38) (by decide)))
        (at_stack hlo hhi2 (o := 0x30) (by decide)))
      (fun o ho => by
        obtain ⟨h1, h3, h4, h5, h6, h7⟩ := k8c_off o ho
        unfold Ctx.at_
        rw [sm_off (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega),
          sm_off (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega),
          sm_off (by omega) (by omega) (by omega)])
      (by simp only [MachineState.code_setMem]) ?_ ?_ ?_ ?_ ?_ (Tactic.rf_get_x2 ..)
      ((Tactic.rf_get_x8 ..).trans hR_9.symm) ((Tactic.rf_get_x9 ..).trans hR_5.symm)
      ((Tactic.rf_get_x18 ..).trans hR_6.symm) ((Tactic.rf_get_x20 ..).trans hR_7.symm)
      ((Tactic.rf_get_x21 ..).trans hR_8.symm) ((Tactic.rf_get_x23 ..).trans hR_2.symm)
      ((Tactic.rf_get_x24 ..).trans hR_3.symm) ((Tactic.rf_get_x25 ..).trans hR_4.symm) (Tactic.rf_get_x27 ..))
    all_goals simp (disch := first | decide | omega) only [Ctx.at_, sm_off, MachineState.getMem_setMem_eq]

/-! ## `lambda` (labels 697 to 707) -/

/-- `afterQ8` after `lambda`: the weights, `merkle`, then `afterReads`. -/
def afterL8 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (root : List (BitVec 8)) (high z : List E)
    (v : E) (qs : List Word) (lambda : E) : Model.TM Unit := do
  let queryWeights := (Model.powersM (Model.limbs lambda) qs.length).map Model.ofLimbsW
  let words ← Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) qs (leafWordsOf ℓ (foldOf cfg ℓ))
  afterReads X.logN cfg (basisRust X.cs sc) ℓ ((pairsOf cfg).drop (ℓ + 1)) s c al rs (X.logN - al.length) sub root
    high z v qs lambda queryWeights words

/-- `afterL8`'s panic. -/
def afterL8Fail (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (root : List (BitVec 8)) (high z : List E)
    (v : E) (qs : List Word) (lambda : E) : Model.TState → Prop :=
  let queryWeights := (Model.powersM (Model.limbs lambda) qs.length).map Model.ofLimbsW
  Then (Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) qs (leafWordsOf ℓ (foldOf cfg ℓ)))
    (fun _ => False) fun words =>
  afterReadsFail (nextOf X cfg sc ℓ) ℓ s c al rs (X.logN - al.length) sub root high z v qs lambda queryWeights
    words

section
variable {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
  {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {root : List (BitVec 8)} {high z : List E} {v : E}
  {qs : List Word}

theorem rest_l8 {t : Model.TState} (h : Rest X (afterQ8 X cfg sc ℓ s c al rs sub root high z v qs) t) :
    Rest X (afterL8 X cfg sc ℓ s c al rs sub root high z v qs t.sponge.sample.1) (smp t) := by
  unfold Rest at *
  rw [h]
  rfl

theorem prest_l8 {t : Model.TState} (h : PRest X (afterQ8Fail X cfg sc ℓ s c al rs sub root high z v qs) t) :
    PRest X (afterL8Fail X cfg sc ℓ s c al rs sub root high z v qs t.sponge.sample.1) (smp t) := by
  unfold PRest at *
  rw [h]
  unfold afterQ8Fail
  rw [then_some rfl id]
  rfl

end

/-- **`Q8` kept by a call that writes only its stack and the caller's transcript.** -/
theorem q8_callW {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {hv high z : List E} {v : E} {qs : List Word}
    {more : List Hole} {δ : Nat} {r r' : Reg → Word} {M M' : MachineState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hQ : Q8 X cfg sc ℓ s c al rs sub hv high z v qs more δ r M)
    (hk : FrameW (fun a => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
      ((X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M M')
    (hc : M'.code = M.code) (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9)
    (r18 : r' .x18 = r .x18) (r20 : r' .x20 = r .x20) (r21 : r' .x21 = r .x21) (r23 : r' .x23 = r .x23)
    (r24 : r' .x24 = r .x24) (r25 : r' .x25 = r .x25) (r27 : r' .x27 = r .x27) :
    Q8 X cfg sc ℓ s c al rs sub hv high z v qs more δ r' M' := by
  obtain ⟨bO, bQ, hK, hZ, hzl, hQv, hql, e27, w28, w30⟩ := hQ
  obtain ⟨hK2, hag, sl⟩ := k8_callW hP hlo hhi hK hk hc r2 r8 r9 r18 r20 r21 r23 r24 r25
  exact ⟨bO, bQ, hK2, sv_agree hZ (sl _ (by decide)) (sl _ (by decide))
    (fun o ho => by cases ho; exact sl _ (by decide))
    (fun b hb => hag b (List.mem_append_left _ (List.mem_append_left _ hb))), hzl,
    wv_agree hQv (sl _ (by decide)) (sl _ (by decide)) (fun o ho => by cases ho; exact sl _ (by decide))
    (fun b hb => hag b (List.mem_append_left _ (List.mem_append_right _ hb))), hql, r27.trans e27,
    (sl _ (by decide)).trans w28, (sl _ (by decide)).trans w30⟩

/-- **No challenge waiting** (label 703): `Q8`, the transcript at `t3` with no ground. -/
def N703 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t3 hv high z v qs, Q8 X cfg sc ℓ s c al rs sub hv high z v qs [] (qP X cfg ℓ al) r M ∧ Tr X M t3 ∧
    t3.sponge.ground = none ∧
    Rest X (afterQ8 X cfg sc ℓ s c al rs sub (rootOf hv) high z v qs) t3 ∧
    PRest X (afterQ8Fail X cfg sc ℓ s c al rs sub (rootOf hv) high z v qs) t3

/-- **`lambda` in `x26`, `x22`** (label 708): `Q8`, the transcript at `t4`, the rest after `lambda`. -/
def N708 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t4 hv high z v qs lam, Q8 X cfg sc ℓ s c al rs sub hv high z v qs [] (qP X cfg ℓ al) r M ∧ Tr X M t4 ∧
    EReg r .x26 .x22 lam ∧ Rest X (afterL8 X cfg sc ℓ s c al rs sub (rootOf hv) high z v qs lam) t4 ∧
    PRest X (afterL8Fail X cfg sc ℓ s c al rs sub (rootOf hv) high z v qs lam) t4

set_option rv_sym.heap true in
/-- **`lambda`'s tag** (labels 697 to 702): to `N703` without a challenge waiting, `N708` with one. -/
theorem a8c_r2b (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k703 : ∀ r M, N703 X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 1406 r M)
    (k708 : ∀ r M, N708 X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 1416 r M) (r : Reg → Word)
    (M : MachineState) (hC : N697 X cfg sc ℓ s c al rs sub r M) : AtV p i Q ret top rest 1394 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t3, hv, high, z, v, qs, hQ, hTr, hRs, hPRs⟩ := hC
  obtain ⟨bO, bQ, ⟨bRd, bSub, bH, bHi, ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩, ⟨-, -, -, -, -, -, -, e8, -, -, -,
    ⟨k23, k24, k25⟩, e9, e18, e20, e21⟩⟩, -, -, -, -, e27, -⟩ := id hQ
  have hp := F.hp
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have h2 : r .x2 = X.sp := hV.1.1
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := F.win.after hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hA := tr_win hP hW hx2
  have hbs := tr_bs hP hTr
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hal16 := F.al
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e9 (And.intro e18
    (And.intro e20 (And.intro e21 (And.intro e8 e27))))))))
  have hK' := Hid.mk andI[hQ, hRs, hPRs]
  clear * - hp hP hWM hroom hal16 hx2 hsp hlo hhi2 hR hK' hA hbs hTr k703 k708
  unfold AtV
  rcases hTr.1.ground_cases with ⟨hg, g0⟩ | ⟨e, hg, g0, g8, g16⟩
  · rv_introT hR
    rv_symTH hp stop [1406, 1416]
    all_goals obtain ⟨hQ, hRs, hPRs⟩ := hK'.get
    · rw [g0] at hc; exact absurd hc (by decide)
    · exact k703 _ _ ⟨t3, hv, high, z, v, qs, (q8_callW hP hlo hhi2 hQ fw_tr
        (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x8 ..).trans hR_9.symm)
        ((Tactic.rf_get_x9 ..).trans hR_5.symm) ((Tactic.rf_get_x18 ..).trans hR_6.symm)
        ((Tactic.rf_get_x20 ..).trans hR_7.symm) ((Tactic.rf_get_x21 ..).trans hR_8.symm)
        ((Tactic.rf_get_x23 ..).trans hR_2.symm) ((Tactic.rf_get_x24 ..).trans hR_3.symm)
        ((Tactic.rf_get_x25 ..).trans hR_4.symm) ((Tactic.rf_get_x27 ..).trans hR_10.symm)), tr_clear hP hTr hg, hg,
        hRs, hPRs⟩
  · rv_introT hR
    rv_symTH hp stop [1406, 1416]
    all_goals obtain ⟨hQ, hRs, hPRs⟩ := hK'.get
    · obtain ⟨t8, t16, hT', -⟩ := tr_take hP hTr hg
      exact k708 _ _ ⟨smp t3, hv, high, z, v, qs, t3.sponge.sample.1, (q8_callW hP hlo hhi2 hQ fw_tr
        (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x8 ..).trans hR_9.symm)
        ((Tactic.rf_get_x9 ..).trans hR_5.symm) ((Tactic.rf_get_x18 ..).trans hR_6.symm)
        ((Tactic.rf_get_x20 ..).trans hR_7.symm) ((Tactic.rf_get_x21 ..).trans hR_8.symm)
        ((Tactic.rf_get_x23 ..).trans hR_2.symm) ((Tactic.rf_get_x24 ..).trans hR_3.symm)
        ((Tactic.rf_get_x25 ..).trans hR_4.symm) ((Tactic.rf_get_x27 ..).trans hR_10.symm)), hT',
        ⟨(Tactic.rf_get_x26 ..).trans t8, (Tactic.rf_get_x22 ..).trans t16⟩, rest_l8 hRs, prest_l8 hPRs⟩
    · rw [g0] at hc; exact absurd hc (by decide)

set_option rv_sym.heap true in
/-- **`lambda`'s `duplex`** (labels 703 to 707): to `N708`. -/
theorem a8c_r3 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k708 : ∀ r M, N708 X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 1416 r M) (r : Reg → Word)
    (M : MachineState) (hC : N703 X cfg sc ℓ s c al rs sub r M) : AtV p i Q ret top rest 1406 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t3, hv, high, z, v, qs, hQ, hTr, hg, hRs, hPRs⟩ := hC
  obtain ⟨bO, bQ, ⟨bRd, bSub, bH, bHi, ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩, ⟨-, -, -, -, -, -, -, e8, -, -, -,
    ⟨k23, k24, k25⟩, e9, e18, e20, e21⟩⟩, -, -, -, -, e27, -⟩ := id hQ
  have hp := F.hp
  have hL := F.hL
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hFr := hV.1
  have h2 : r .x2 = X.sp := hFr.1
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hA := tr_win hP hW hx2
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hal16 := F.al
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hpre := dx_pre hP hW hx2 (by omega) hTr
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e9 (And.intro e18
    (And.intro e20 (And.intro e21 (And.intro e8 e27))))))))
  have hDx := F.hDx t3.sponge
  have hK' := Hid.mk andI[hQ, hRs, hPRs]
  clear * - hp hL hP hW hFr hroom hal16 hx2 hsp hlo hhi2 hR hK' hA hTr hg hpre hDx k708
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1416] with [hL] using [hDx]
  all_goals obtain ⟨hQ, hRs, hPRs⟩ := hK'.get
  · exact hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hpre.1
  · exact (hW.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).callee (by show X.sp.toNat ≤ top.toNat; omega)
  · obtain ⟨l24, l32, hT'⟩ := tr_duplex hP hW hx2 (by omega) hTr hg hret1_16 hret1_14
    exact k708 _ _ ⟨smp t3, hv, high, z, v, qs, t3.sponge.sample.1, q8_callW hP hlo hhi2 hQ (dx_frame hret1_14)
      hret1_17 (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x8 ..).trans hR_9.symm)
      ((Tactic.rf_get_x9 ..).trans hR_5.symm) ((Tactic.rf_get_x18 ..).trans hR_6.symm)
      ((Tactic.rf_get_x20 ..).trans hR_7.symm) ((Tactic.rf_get_x21 ..).trans hR_8.symm)
      ((Tactic.rf_get_x23 ..).trans hR_2.symm) ((Tactic.rf_get_x24 ..).trans hR_3.symm)
      ((Tactic.rf_get_x25 ..).trans hR_4.symm) ((Tactic.rf_get_x27 ..).trans hR_10.symm), hT',
      ⟨(Tactic.rf_get_x26 ..).trans l24, (Tactic.rf_get_x22 ..).trans l32⟩, rest_l8 hRs, prest_l8 hPRs⟩

/-! ## `query_weights = powers(lambda, |queries|)` (labels 708 to 714) -/

/-- **`powers`' write set**, from the frame: a step's at the entry's top. -/
theorem pwW {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M : MachineState} {a : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2e8)
    (hw : HeapW X.env lv [] (SlotOut GenF.Layouts.Vec.byteSize) regs M a) : StepW X.env lv (X.regs .x2) a := by
  have e := Ctx.at_toNat hlo hhi (o := 0x2e8) (by omega)
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  unfold HeapW MayWriteH SlotOut at hw
  rw [h2, h10] at hw
  simp only [GenF.Layouts.Vec.byteSize] at hw
  rcases hw with h | h | h | h
  · exact .inl ⟨h.1, by omega⟩
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **`powers`' frame as `call_post` takes it**, with the transcript put in `x11`. -/
theorem pw_hk {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M m1 : MachineState}
    (hk : ∀ a, ¬ HeapW X.env lv [] (SlotOut GenF.Layouts.Vec.byteSize) regs M a → m1.getMem a = M.getMem a) :
    ∀ a, ¬ HeapW X.env lv [] (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Vec.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
      (Function.update regs .x11 (X.regs .x10)) M a → m1.getMem a = M.getMem a := fun a ha => hk a fun hw => ha (by
  unfold HeapW MayWriteH SlotOut at *
  have e2 : Function.update regs .x11 (X.regs .x10) .x2 = regs .x2 := Function.update_of_ne (by decide) _ _
  have e10 : Function.update regs .x11 (X.regs .x10) .x10 = regs .x10 := Function.update_of_ne (by decide) _ _
  rw [e2]
  rcases hw with h | h | h | h
  · exact .inl h
  · exact .inr (.inl (.inl (by rw [e10]; exact h)))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h)))

/-- The budget after the weights. -/
abbrev wP (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (al : List E) : Nat :=
  qP X cfg ℓ al + powersP (cfg.queries.getD ℓ 0)

/-- **`powers` out of room: no room for `vsoP`.** -/
theorem a8_roomW {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E} {gl : List Model.GluedClaimRust}
    (hOk : LvOk X cfg ℓ) (hne : ℓ ≠ cfg.folds.length - 1) (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ)
    (hgl : gl.length = 2 * ℓ)
    (h : ¬ Room X.env.alloc (X.τ + (qP X cfg ℓ al + grownP al.length gl.length)) (powersP (cfg.queries.getD ℓ 0))) :
    ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  have hb := a8_budget hOk hne hal (a8_na hOk hal) (a3_ng hOk hgl)
  refine room_of ?_ h
  simp only [readsP] at hb
  simp only [qP, highP]
  omega

/-- **After `powers`** (label 715): `Q8` with the weights' blocks, the weights at `0x2e8`, `lambda` in `x26`, `x22`,
`|queries|` in `x19`, the transcript at `t4`, the rest after `lambda`. -/
def N715 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t4 hv high z v qs lam bW, Q8 X cfg sc ℓ s c al rs sub hv high z v qs bW (wP X cfg ℓ al) r M ∧ Tr X M t4 ∧
    EReg r .x26 .x22 lam ∧ EVecAtH M (X.at_ 0x2e8) (Model.powersM (Model.limbs lam) qs.length) bW ∧
    r .x19 = BitVec.ofNat 64 qs.length ∧
    Rest X (afterL8 X cfg sc ℓ s c al rs sub (rootOf hv) high z v qs lam) t4 ∧
    PRest X (afterL8Fail X cfg sc ℓ s c al rs sub (rootOf hv) high z v qs lam) t4

/-- **After `powers`' call** (label 715): `N715`. -/
theorem n715_post {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t : Model.TState} {hv high z : List E} {v lam : E}
    {qs : List Word} {r r' regs rr : Reg → Word} {M m1 : MachineState}
    {bV bS bR bF bA bG bRd bSub bH bHi bO bQ lv : List Hole} {g : LHeap}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image)
    (hOk : LvOk X cfg ℓ) (hG : ∀ g ∈ s.glued, GluedFits X cfg ℓ al g)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al s.glued s.currentRoot bA bG)
    (hAt : AllocAt X.env.alloc M g lv)
    (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bH ++ bHi ++ (bO ++ bQ ++ [])) ++ X.live))
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bH ++ bHi ++ (bO ++ bQ ++ [])), b ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (qP X cfg ℓ al + grownP al.length s.glued.length))
    (hr : K8r X cfg ℓ s c al rs sub hv high bRd bSub bH bHi r M) (hTr : Tr X M t)
    (hZ : SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) z bO) (hzl : z.length = X.logN - al.length)
    (hQv : SlotsVecH 8 WEl X M 0x38 0x148 (some 0x140) qs bQ) (hql : qs.length = cfg.queries.getD ℓ 0)
    (w28 : M.getMem (X.at_ 0x28) = (Model.limbs v).2) (w30 : M.getMem (X.at_ 0x30) = (Model.limbs (hv.getD 1 0)).2)
    (hRs : Rest X (afterL8 X cfg sc ℓ s c al rs sub (rootOf hv) high z v qs lam) t)
    (hPRs : PRest X (afterL8Fail X cfg sc ℓ s c al rs sub (rootOf hv) high z v qs lam) t)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2e8) (h11 : regs .x11 = (Model.limbs lam).1)
    (h12 : regs .x12 = (Model.limbs lam).2) (h13 : regs .x13 = M.getMem (X.at_ 0x140))
    (hk : ∀ a, ¬ HeapW X.env lv [] (SlotOut GenF.Layouts.Vec.byteSize) regs M a → m1.getMem a = M.getMem a)
    (hc : m1.code = M.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + (qP X cfg ℓ al + grownP al.length s.glued.length)) (powersP (regs .x13).toNat) live' ∧
      PowersPost lv [] (X.τ + (qP X cfg ℓ al + grownP al.length s.glued.length)) regs M rr m1 live')
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r9 : r' .x9 = r .x9) (r18 : r' .x18 = r .x18)
    (r20 : r' .x20 = r .x20) (r21 : r' .x21 = r .x21) (r23 : r' .x23 = r .x23) (r24 : r' .x24 = r .x24)
    (r25 : r' .x25 = r .x25) (r27 : r' .x27 = (Model.limbs v).1) (r26 : r' .x26 = (Model.limbs lam).1)
    (r22 : r' .x22 = (Model.limbs lam).2) (r19 : r' .x19 = M.getMem (X.at_ 0x140)) :
    N715 X cfg sc ℓ s c al rs sub r' m1 := by
  obtain ⟨h', live', hA', hpr, bufs, ⟨hp', hfb⟩, hev⟩ := hpost
  have hq := q8_lt hOk
  obtain ⟨cq, hcq, hlq, hbq⟩ := id hQv
  have hlq' : M.getMem (X.at_ 0x140) = BitVec.ofNat 64 qs.length := hlq
  have hnt : (BitVec.ofNat 64 qs.length).toNat = qs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [h13, hlq', hnt, hql] at hpr
  rw [h10, h11, h12, h13, hlq', hnt] at hev
  rw [List.diff_nil] at hp'
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  obtain ⟨hN, hsl, hag⟩ := call_post (o := 0x2e8) (n := 24)
    (regs := Function.update regs .x11 (X.regs .x10)) hP hlo hhi (by decide) (by decide) (by decide) hOk hG hV hLc
    hAt hperm hfr hhi' (by simp [h2]) (by simp [h10]) (by simp) (pw_hk hk) hc r2 hA' hpr hp'
    (fun b hb => (hfb b hb).elim id (fun h => absurd h List.not_mem_nil))
  have hkey : ∀ q ∈ lvSlots, q + 8 ≤ 0x380 ∧ (q + 8 ≤ 0x2a0 ∨ 0x318 ≤ q) := by decide
  have hT2 := (lvParts_keep hlo hae hP hAt (fun b hb => hperm.symm.subset (by
      rcases List.mem_append.1 hb with hb | hb
      · exact List.mem_append_left _ (List.mem_append_left _ hb)
      · exact List.mem_append_right _ hb)) hV hLc hTr
    (fun a ha => hk a fun hw => ha (pwW hlo hhi h2 h10 hw))
    (fun q hq => hsl q (hkey q hq).1 (by have := hkey q hq; omega)) r2 hc).2.2
  have sl : ∀ q, q + 8 ≤ 0x2e8 → m1.getMem (X.at_ q) = M.getMem (X.at_ q) := fun q hq => hsl q (by omega) (.inl hq)
  refine ⟨t, hv, high, z, v, qs, lam, bufs, ⟨bO, bQ, ⟨bRd, bSub, bH, bHi,
    by simpa only [List.append_assoc, List.nil_append] using hN,
    k8r_move hr (fun b hb => hag b (List.mem_append_left _ hb))
      (fun o ho => sl o (by have := k8_lt o ho; omega)) r8 r9 r18 r20 r21 r23 r24 r25⟩,
    sv_agree hZ (sl _ (by decide)) (sl _ (by decide)) (fun o ho => by cases ho; exact sl _ (by decide))
      (fun b hb => hag b (by simp [hb])), hzl,
    wv_agree hQv (sl _ (by decide)) (sl _ (by decide)) (fun o ho => by cases ho; exact sl _ (by decide))
      (fun b hb => hag b (by simp [hb])), hql, r27, (sl _ (by decide)).trans w28, (sl _ (by decide)).trans w30⟩,
    hT2, ⟨r26, r22⟩, by simpa using hev, r19.trans hlq', hRs, hPRs⟩

set_option rv_sym.heap true in
/-- **The weights** (labels 708 to 714): `powers(lambda, |queries|)` into `0x2e8`, to `N715`. -/
theorem a8c_r4 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k715 : ∀ r M, N715 X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 1430 r M) (r : Reg → Word)
    (M : MachineState) (hC : N708 X cfg sc ℓ s c al rs sub r M) : AtV p i Q ret top rest 1416 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t4, hv, high, z, v, qs, lam, hQ, hTr, ⟨e26, e22⟩, hRs, hPRs⟩ := hC
  obtain ⟨bO, bQ, ⟨bRd, bSub, bH, bHi, ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, hfr, hhi⟩⟩,
    hr⟩, hZ, hzl, hQv, hql, e27, w28, w30⟩ := hQ
  obtain ⟨-, -, -, -, -, -, -, e8, -, -, hF8, ⟨k23, k24, k25⟩, e9, e18, e20, e21⟩ := id hr
  obtain ⟨cq, hcq, hlq, hbq⟩ := id hQv
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hroom := F.room
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have h2 : r .x2 = X.sp := hFr.1
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hal16 := F.al
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e9 (And.intro e18
    (And.intro e20 (And.intro e21 (And.intro e8 (And.intro e27 (And.intro e26 e22))))))))))
  have hPw := F.hPw lv [] (X.τ + (qP X cfg ℓ al + grownP al.length s.glued.length))
  have hlq' : M.getMem (X.at_ 0x140) = BitVec.ofNat 64 qs.length := hlq
  have hnt : (BitVec.ofNat 64 qs.length).toNat = cfg.queries.getD ℓ 0 := by
    have := q8_lt hOk
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hql]
  have hne := hF8.2.1
  have hal := hF8.2.2.2.2.2.2.2.2.1
  have hgl := hF8.2.2.2.2.2.2.2.2.2
  have hK' := Hid.mk andI[hP, hr, hTr, hRs, hPRs, hG, hV, hLc, hAt, hperm, hfr, hF8, hZ, hzl, hQv, hql,
    w28, w30]
  clear * - hp hL hW hFr hae hroom hal16 hx2 hsp hlo hhi2 hR hK' hS hPw hlq' hnt hOk hne hal hgl hAt hhi k715
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1430] with [hL] using [hPw]
  all_goals obtain ⟨hP, hr, hTr, hRs, hPRs, hG, hV, hLc, -, hperm, hfr, hF8, hZ, hzl, hQv, hql, w28, w30⟩ :=
    hK'.get
  · exact hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · have e := Ctx.at_toNat hlo hhi2 (o := 744) (by omega)
    have hsp' : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
    unfold Ctx.at_ at e
    simp only [GenF.Layouts.Vec.byteSize]
    exact .inl ⟨by omega, by omega⟩
  · exact ⟨g, hAt, by simp, hhi⟩
  · exact (hW.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).callee (by show X.sp.toNat ≤ top.toNat; omega)
  · intro fr st r' m' ⟨h10, hs⟩ ha
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hs
    rw [show X.sp + 320#64 = X.at_ 0x140 from rfl, hlq', hnt] at hs
    exact hS fr st r' m' ⟨h10, .inl (a8_roomW hOk hne hal hgl hs)⟩ ha
  · exact k715 _ _ (n715_post hP hlo hhi2 hae hOk hG hV hLc hAt hperm hfr hhi hr hTr hZ hzl hQv hql w28 w30 hRs
      hPRs rfl rfl rfl rfl rfl hret1_14 hret1_17 hret1_16 (Tactic.rf_get_x2 ..)
      ((Tactic.rf_get_x8 ..).trans hR_9.symm) ((Tactic.rf_get_x9 ..).trans hR_5.symm)
      ((Tactic.rf_get_x18 ..).trans hR_6.symm) ((Tactic.rf_get_x20 ..).trans hR_7.symm)
      ((Tactic.rf_get_x21 ..).trans hR_8.symm) ((Tactic.rf_get_x23 ..).trans hR_2.symm)
      ((Tactic.rf_get_x24 ..).trans hR_3.symm) ((Tactic.rf_get_x25 ..).trans hR_4.symm) (Tactic.rf_get_x27 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x19 ..))

/-! ## `merkle` (labels 715 to 733): its arguments (as A15's `PA15m`) -/

theorem lw8_lt {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} (hOk : LvOk X cfg ℓ) :
    (BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ))).toNat = leafWordsOf ℓ (foldOf cfg ℓ) := by
  have hf := (foldOf_mem hOk).2
  have h : 2 ^ (foldOf cfg ℓ % 64) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  unfold leafWordsOf
  split <;> omega

/-- **The root as `merkle`'s input**: `VsoPre`'s facts on `a1`. -/
theorem root8_in {X : Ctx} {lv : List Hole} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlv : ∀ b ∈ X.live, b ∈ lv) (hsp : X.sp.toNat ≤ (X.regs .x2).toNat) :
    InputOk X.env lv X.sp (X.regs .x10) (X.regs .x11) GenF.Layouts.Digest.byteSize :=
  ⟨hP.2.2.2.2.2.2.1.of_sp_le hsp, hP.2.2.2.2.2.2.2.2.1.mono hlv, .inr hP.2.2.2.2.2.2.2.2.2.1⟩

/-- **The queries as `merkle`'s input** (a buffer in a block in use apart from the caller's): their words,
aligned, readable, in a block in use, apart from the transcript. -/
theorem mk8_in {X : Ctx} {M : MachineState} {g : LHeap} {lv bQ : List Hole} {qc : Nat} {ptr : Word}
    {qs : List Word} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hwin : 0x10000000 ≤ X.env.alloc.bottom ∧ X.env.alloc.top ≤ 0x78000000)
    (htop : X.env.alloc.top ≤ X.env.stackLimit.toNat)
    (hB : BodyAtH 8 WEl M qc ptr qs bQ) (hAt : AllocAt X.env.alloc M g lv)
    (hsub : ∀ b ∈ bQ, b ∈ lv) (hbn : ∀ b ∈ bQ, b ∉ X.live) (hlvX : ∀ b ∈ X.live, b ∈ lv) :
    WordsAt M ptr qs ∧ (qs = [] ∨ ptr.toNat % 8 = 0) ∧
      InputOk X.env lv X.sp (X.regs .x10) ptr (GenF.Layouts.K.byteSize * qs.length) := by
  obtain ⟨hle, hlt, hend, hbuf, hel⟩ := hB
  simp only [GenF.Layouts.K.byteSize]
  refine ⟨⟨by omega, fun k hk => hel k hk⟩, ?_, ?_⟩
  all_goals rcases Nat.eq_zero_or_pos qs.length with h0 | hpos
  · exact .inl (List.eq_nil_of_length_eq_zero h0)
  · rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · omega
    have hb := allocAt_block hAt (hsub b (by simp))
    exact .inr (by omega)
  · exact ⟨.inl (by rw [h0]), .inl (by rw [h0]), .inl (by rw [h0])⟩
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  have hbl := hsub b (by simp)
  obtain ⟨hb1, hb2, hb3⟩ := allocAt_block hAt hbl
  have hsz := le_alignSize (8 * qc)
  rw [← hbs] at hsz
  have hpl : ptr.toNat / 8 * 8 = ptr.toNat := by omega
  refine ⟨.inr ⟨inWindow_iff.2 (.inl ⟨?_, ?_⟩), .inl (by omega)⟩,
    .inr (.inr ⟨b, hbl, by omega, by omega⟩), .inr ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · unfold Rv64mc.Spec.Transcript.Apart
    have hOT := hP.2.2.1
    unfold OffFree at hOT
    simp only [GenF.Layouts.Transcript.byteSize] at hOT ⊢
    rcases hOT with h | ⟨h, -⟩ | ⟨b', hb', h1, h2⟩
    · omega
    · omega
    · have hd := Rv64mc.ProofF.Layout.live_disj hAt hbl (hlvX b' hb') (fun e => hbn b (by simp) (e ▸ hb'))
      unfold Disj Hole.stop at hd
      omega

/-- **A `&[K]` row kept** where its 16 bytes agree and every block of `bs` does. -/
theorem kslice8_agree {bs : List Hole} {M M' : MachineState} {p : Word} {row : List Word}
    (h1 : p.toNat + 16 < 2 ^ 64) (h2 : Agree M M' (p.toNat / 8 * 8) (p.toNat + 16))
    (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size))
    (he : KSliceAtH bs M p row) : KSliceAtH bs M' p row := by
  simp only [KSliceAtH, GenF.Layouts.SliceE.len, GenF.Layouts.SliceE.ptr, GenF.Layouts.K.byteSize] at he ⊢
  have w8 : M'.getMem (p + BitVec.ofNat 64 8) = M.getMem (p + BitVec.ofNat 64 8) :=
    h2 _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have w0 : M'.getMem (p + BitVec.ofNat 64 0) = M.getMem (p + BitVec.ofNat 64 0) :=
    h2 _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  rw [w8, w0]
  obtain ⟨hl, ⟨hw1, hw2⟩, hr⟩ := he
  refine ⟨hl, ⟨hw1, fun k hk => ?_⟩, hr⟩
  rcases hr with h0 | ⟨b, hb', hba, hbs⟩
  · simp [h0] at hk
  · refine ((hb b hb') _ ?_ ?_).trans (hw2 k hk) <;> rw [toNat_add_ofNat (by omega)] <;> omega

/-- **A stack store keeps the proof's blocks** (heap blocks in use). -/
theorem bs8_agree {X : Ctx} {M M1 M' : MachineState} {g : LHeap} {lv : List Hole}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hAt : AllocAt X.env.alloc M g lv)
    (hlvX : ∀ b ∈ X.live, b ∈ lv) (htop : X.env.alloc.top ≤ X.env.stackLimit.toNat)
    (hk : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M1 M') :
    ∀ b ∈ X.bs, Agree M1 M' (b.addr / 8 * 8) (b.addr + b.size) := fun b hb x _ h2 =>
  hk x fun h3 => by
    have := allocAt_block hAt (hlvX b (hP.2.1 b hb))
    omega

/-- **A word's bytes at an aligned address.** -/
theorem word_le_bytes {M : MachineState} {a w : Word} (ha : a.toNat % 8 = 0) (hn : a.toNat + 8 < 2 ^ 64)
    (h : M.getMem a = w) : BytesAt M a (Model.toLeBytes w) := by
  refine ⟨by rw [Model.length_toLeBytes]; exact hn, fun k hk => ?_⟩
  rw [Model.length_toLeBytes] at hk
  rw [getByte_aligned ha hk, h]
  simp [Model.toLeBytes, extractByte, Nat.mul_comm]

/-- **`next_root`'s words make its bytes** at `0x48`, `0x50`, `0x58`, `0x30`. -/
theorem root_words {X : Ctx} {M : MachineState} {h0 h1 : E}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hal : (X.regs .x2).toNat % 16 = 0)
    (w48 : M.getMem (X.at_ 0x48) = (Model.limbs h0).1) (w50 : M.getMem (X.at_ 0x50) = (Model.limbs h0).2)
    (w58 : M.getMem (X.at_ 0x58) = (Model.limbs h1).1) (w30 : M.getMem (X.at_ 0x30) = (Model.limbs h1).2) :
    RootWordsAt X M (Model.digestFromHalvesRust (Model.limbs h0) (Model.limbs h1)) := by
  have hw : ∀ o, o + 8 ≤ 0x380 → o % 8 = 0 → ∀ w, M.getMem (X.at_ o) = w →
      BytesAt M (X.at_ o) (Model.toLeBytes w) := fun o ho h8 w h => by
      have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
      exact word_le_bytes (by omega) (by omega) h
  have l := Model.length_toLeBytes
  simp only [Model.digestFromHalvesRust, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine ⟨by simp only [List.length_append, l, GenF.Layouts.Digest.byteSize], ?_, ?_, ?_, ?_⟩
  · rw [List.take_left' (l _)]; exact hw _ (by decide) (by decide) _ w48
  · rw [List.drop_left' (l _), List.take_left' (l _)]; exact hw _ (by decide) (by decide) _ w50
  · rw [show 16 = 8 + 8 from rfl, ← List.drop_drop, List.drop_left' (l _), List.drop_left' (l _),
      List.take_left' (l _)]
    exact hw _ (by decide) (by decide) _ w58
  · rw [show 24 = 8 + 8 + 8 from rfl, ← List.drop_drop, ← List.drop_drop, List.drop_left' (l _),
      List.drop_left' (l _), List.drop_left' (l _)]
    exact hw _ (by decide) (by decide) _ w30

/-! ## `merkle`: the Model and the post -/

section
variable {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
  {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {root : List (BitVec 8)} {high z : List E} {v : E}
  {qs : List Word} {lam : E}

theorem rest_m8 {t t' : Model.TState} {ws : List (List Word)}
    (h1 : (Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) qs (leafWordsOf ℓ (foldOf cfg ℓ))).run t =
      some (ws, t'))
    (h : Rest X (afterL8 X cfg sc ℓ s c al rs sub root high z v qs lam) t) :
    Rest X (afterReads X.logN cfg (basisRust X.cs sc) ℓ ((pairsOf cfg).drop (ℓ + 1)) s c al rs (X.logN - al.length)
      sub root high z v qs lam ((Model.powersM (Model.limbs lam) qs.length).map Model.ofLimbsW) ws) t' := by
  unfold Rest at *
  rw [h]
  unfold afterL8
  rw [StateT.run_bind, h1]
  rfl

theorem prest_m8 {t t' : Model.TState} {ws : List (List Word)}
    (h1 : (Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) qs (leafWordsOf ℓ (foldOf cfg ℓ))).run t =
      some (ws, t'))
    (h : PRest X (afterL8Fail X cfg sc ℓ s c al rs sub root high z v qs lam) t) :
    PRest X (afterReadsFail (nextOf X cfg sc ℓ) ℓ s c al rs (X.logN - al.length) sub root high z v qs lam
      ((Model.powersM (Model.limbs lam) qs.length).map Model.ofLimbsW) ws) t' := by
  unfold PRest at *
  rw [h]
  unfold afterL8Fail
  rw [then_some h1 id]

theorem none_m8 {t : Model.TState}
    (h1 : (Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) qs (leafWordsOf ℓ (foldOf cfg ℓ))).run t =
      none)
    (h : Rest X (afterL8 X cfg sc ℓ s c al rs sub root high z v qs lam) t)
    (hp : PRest X (afterL8Fail X cfg sc ℓ s c al rs sub root high z v qs lam) t) :
    X.run = none ∧ ¬ vsoFail X.t X.d X.cs X.regs := by
  refine ⟨?_, ?_⟩
  · unfold Rest at h
    rw [h]
    unfold afterL8
    rw [StateT.run_bind, h1]
    rfl
  · unfold PRest at hp
    rw [hp]
    unfold afterL8Fail
    rintro (h' | ⟨a, t', ha, -⟩)
    · exact h'
    · rw [h1] at ha; cases ha

end

theorem pvec8_facts {α : Type} {sz : Nat} {El : MachineState → Word → α → Prop} {M : MachineState} {a : Word}
    {xs : List α} {bs : List Hole} (hv : PVecAtH sz El M a xs bs) :
    ∃ cap, M.getMem a = BitVec.ofNat 64 cap ∧ M.getMem (a + BitVec.ofNat 64 16) = BitVec.ofNat 64 xs.length ∧
      BodyAtH sz El M cap (M.getMem (a + BitVec.ofNat 64 8)) xs bs := by
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, hlen, hle, hlt, hw, hbuf, hebl, he, rfl⟩ := hv
  have hnil : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl' => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
    exact (he k (by rw [hebl] at hk; exact hk) hk).2
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero] at hcap hptr hlen
  rw [hnil, List.append_nil]
  refine ⟨cap, hcap, hlen, ⟨hle, hlt, by rw [hptr]; exact hw, by rw [hptr]; exact hbuf, fun k hk => ?_⟩⟩
  rw [hptr]
  exact (he k hk (by rw [hebl]; exact hk)).1

theorem lvN8_mono {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {more : List Hole} {δ δ' : Nat} {r : Reg → Word}
    {M : MachineState} (h : LvN X cfg sc ℓ al gl root more δ r M) (hd : δ ≤ δ') :
    LvN X cfg sc ℓ al gl root more δ' r M := by
  obtain ⟨h1, h2, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hA, hperm, hfr, hhi⟩⟩ := h
  exact ⟨h1, h2, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hA, hperm, hfr, by omega⟩⟩

theorem e8_2c8 (X : Ctx) : X.sp + 704#64 + BitVec.ofNat 64 8 = X.sp + 712#64 := by rw [BitVec.add_assoc]; rfl

theorem e8_2d0 (X : Ctx) : X.sp + 704#64 + BitVec.ofNat 64 16 = X.sp + 720#64 := by rw [BitVec.add_assoc]; rfl

/-- **The weights kept** by a memory keeping their header at `0x2e8` and their blocks. -/
theorem wts_agree {X : Ctx} {M M' : MachineState} {ws : List (Word × Word)} {bW : List Hole}
    (h : EVecAtH M (X.at_ 0x2e8) ws bW)
    (hs : ∀ q ∈ [0x2e8, 0x2f0, 0x2f8], M'.getMem (X.at_ q) = M.getMem (X.at_ q))
    (hb : ∀ b ∈ bW, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) : EVecAtH M' (X.at_ 0x2e8) ws bW := by
  refine EVecAtH.agree h ?_ ?_ ?_ hb <;>
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, X.at_add] <;>
    exact hs _ (by decide)

/-- The slots labels 726, 728 and 731 to 733 store to. -/
abbrev mkSlots : List Nat := [0x118, 0x20, 0x8, 0x10, 0x18]

/-- **`merkle`'s `Ok`** (labels 724 to 733, the capacity not `-1`): C6. -/
theorem mk8_ok {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t : Model.TState} {hv high z : List E}
    {v lam : E} {qs : List Word} {r r' regs : Reg → Word} {M m1 M2 : MachineState}
    {bV bS bR bF bA bG bRd bSub bH bHi bO bQ bW lv : List Hole} {g : LHeap}
    (hae : X.env.alloc = AllocEnv.image) (htop : X.env.alloc.top ≤ X.env.stackLimit.toNat)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hal : (X.regs .x2).toNat % 16 = 0)
    (hOk : LvOk X cfg ℓ) (hG : ∀ g ∈ s.glued, GluedFits X cfg ℓ al g)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al s.glued s.currentRoot bA bG)
    (hAt : AllocAt X.env.alloc M g lv)
    (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bH ++ bHi ++ (bO ++ bQ ++ bW)) ++ X.live))
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bH ++ bHi ++ (bO ++ bQ ++ bW)), b ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (wP X cfg ℓ al + grownP al.length s.glued.length))
    (hr : K8r X cfg ℓ s c al rs sub hv high bRd bSub bH bHi r M) (hTr : Tr X M t)
    (hZ : SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) z bO) (hzl : z.length = X.logN - al.length)
    (hQv : SlotsVecH 8 WEl X M 0x38 0x148 (some 0x140) qs bQ) (hql : qs.length = cfg.queries.getD ℓ 0)
    (w28 : M.getMem (X.at_ 0x28) = (Model.limbs v).2) (w30 : M.getMem (X.at_ 0x30) = (Model.limbs (hv.getD 1 0)).2)
    (hev : EVecAtH M (X.at_ 0x2e8) (Model.powersM (Model.limbs lam) qs.length) bW)
    (hRs : Rest X (afterL8 X cfg sc ℓ s c al rs sub (rootOf hv) high z v qs lam) t)
    (hPRs : PRest X (afterL8Fail X cfg sc ℓ s c al rs sub (rootOf hv) high z v qs lam) t)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2c0) (h11 : regs .x11 = X.regs .x10)
    (hk : ∀ a, ¬ HeapW X.env lv [] (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) regs M a →
      m1.getMem a = M.getMem a)
    (hc : m1.code = M.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + (wP X cfg ℓ al + grownP al.length s.glued.length))
        (merkleD (BitVec.ofNat 64 qs.length).toNat) live' ∧
      match StateT.run (Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) qs
        (BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ))).toNat) t with
      | some (rows, t') => ∃ bufs, live'.Perm (bufs ++ lv) ∧ (∀ b ∈ bufs, b ∉ lv) ∧
          PVecAtH GenF.Layouts.SliceE.byteSize (KSliceAtH X.bs) m1 (X.sp + 704#64) rows bufs ∧
          TranscriptAtH X.env m1 (X.regs .x10) t' X.bs ∧ proofAddr m1 (X.regs .x10) = proofAddr M (X.regs .x10)
      | none => live'.Perm lv ∧ m1.getMem (X.sp + 704#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.tagOffset) =
          BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.tag ∧
          ErrWordOk m1 (X.sp + 704#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0))
    (hk2 : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) m1 M2)
    (hsl2 : ∀ o, o + 8 ≤ 0x380 → o ∉ mkSlots → M2.getMem (X.at_ o) = m1.getMem (X.at_ o))
    (hc2 : M2.code = m1.code) (hne : ¬ m1.getMem (X.sp + 704#64) = 0xffffffffffffffff#64)
    (w118 : M2.getMem (X.at_ 0x118) = m1.getMem (X.sp + 712#64))
    (w20 : M2.getMem (X.at_ 0x20) = m1.getMem (X.sp + 704#64)) (w8 : M2.getMem (X.at_ 0x8) = (Model.limbs v).1)
    (w10 : M2.getMem (X.at_ 0x10) = (Model.limbs lam).1) (w18 : M2.getMem (X.at_ 0x18) = (Model.limbs lam).2)
    (r2 : r' .x2 = X.sp) (r9 : r' .x9 = r .x9) (r19 : r' .x19 = BitVec.ofNat 64 qs.length)
    (r23 : r' .x23 = r .x23) (r24 : r' .x24 = r .x24) (r28 : r' .x28 = r .x23)
    (r25 : r' .x25 = m1.getMem (X.sp + 720#64)) :
    ∃ R t', C6At X cfg sc ℓ s c al rs sub R t' r' M2 := by
  obtain ⟨h', live', hA', hpr, hm⟩ := hpost
  have hq := q8_lt hOk
  have hnt : (BitVec.ofNat 64 qs.length).toNat = cfg.queries.getD ℓ 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hql]
  rw [hnt] at hpr
  rw [lw8_lt hOk] at hm
  rcases hrun : StateT.run (Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) qs
    (leafWordsOf ℓ (foldOf cfg ℓ))) t with _ | ⟨ws, t'⟩ <;> rw [hrun] at hm
  · exfalso
    obtain ⟨-, htag, -⟩ := hm
    rw [show X.sp + 704#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.tagOffset = X.sp + 704#64 from
      BitVec.add_zero _] at htag
    exact hne htag
  obtain ⟨bufs, hlv', hfrs, hpv, hT1, hq1⟩ := hm
  obtain ⟨hlen, hwl⟩ := mk8_len hrun
  obtain ⟨hN1, hsl1, hag1⟩ := call_post (n := GenF.Layouts.ResultVecE.byteSize) hP hlo hhi (by decide) (by decide)
    (by decide) hOk hG hV hLc hAt hperm hfr hhi' h2 h10 h11 hk hc r2 hA' hpr hlv' hfrs
  have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 ∧ o ∉ mkSlots := by decide
  obtain ⟨hN2, hT2, hag2⟩ := lvN_stores hlo hae hP hN1 ⟨hT1, hq1.trans hTr.2⟩ hk2
    (fun o ho => hsl2 o (hkey o ho).1 (hkey o ho).2) r2 hc2
  have sl : ∀ q, q + 8 ≤ 0x2c0 → q ∉ mkSlots → M2.getMem (X.at_ q) = M.getMem (X.at_ q) := fun q h1 h2' =>
    (hsl2 q (by omega) h2').trans (hsl1 q (by omega) (.inl h1))
  have ag : ∀ b ∈ bRd ++ bSub ++ bH ++ bHi ++ (bO ++ bQ ++ bW), Agree M M2 (b.addr / 8 * 8) (b.addr + b.size) :=
    fun b hb x h1 h2' => (hag2 b (List.mem_append_left _ hb) x h1 h2').trans (hag1 b hb x h1 h2')
  have hk8 : ∀ o ∈ k8Slots, o + 8 ≤ 0x2c0 ∧ o ∉ mkSlots := by decide
  obtain ⟨hRd, hSb, htl, hHv, w48, w50, w58, -, hHi, hfl, hF8, ⟨k23, k24, -⟩, e9, -, -, -⟩ :=
    k8r_move (r' := r) hr (fun b hb => ag b (List.mem_append_left _ hb))
      (fun o ho => sl o (hk8 o ho).1 (hk8 o ho).2) rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨cap, hcap, hlenw, hbody⟩ := pvec8_facts hpv
  rw [e8_2d0] at hlenw
  rw [e8_2c8] at hbody
  have hlvX : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hbw : BodyAtH GenF.Layouts.SliceE.byteSize (KSliceAtH X.bs) M2 cap (M2.getMem (X.at_ 0x118)) ws bufs := by
    rw [w118]
    exact BodyAtH.agree hbody (by decide) (fun b hb => hag2 b (List.mem_append_right _ hb))
      fun p x hp ha he => kslice8_agree hp ha (bs8_agree hP hAt hlvX htop hk2) he
  have hmd : merkleD (cfg.queries.getD ℓ 0) ≤ merkleP (leafWordsOf ℓ (foldOf cfg ℓ)) (cfg.queries.getD ℓ 0) :=
    le_max_right _ _
  have hN3 := lvN8_mono hN2 (δ' := readsP X cfg ℓ al) (by simp only [readsP, wP, qP, highP]; omega)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hF8
  have hev2 := wts_agree hev (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;>
        exact (hsl2 _ (by decide) (by decide)).trans (hsl1 _ (by decide) (.inr (by decide))))
    (fun b hb => ag b (by simp [hb]))
  refine ⟨⟨rootOf hv, high, z, v, qs, lam, ws⟩, t', ⟨f1, f2, ⟨bRd, bSub, bH, bHi, bO, bQ, bW, bufs,
    lv_of (by simpa only [List.append_assoc, List.append_nil] using hN3) hT2, hRd, hSb,
    ⟨hv, htl, hHv⟩, root_words hlo hhi hal w48 w50 w58 ((sl _ (by decide) (by decide)).trans w30), hHi,
    sv_agree hZ (sl _ (by decide) (by decide)) (sl _ (by decide) (by decide))
      (fun o ho => by cases ho; exact sl _ (by decide) (by decide)) (fun b hb => ag b (by simp [hb])),
    ⟨w8, (sl _ (by decide) (by decide)).trans w28⟩, ⟨w10, w18⟩,
    wv_agree hQv (sl _ (by decide) (by decide)) (sl _ (by decide) (by decide))
      (fun o ho => by cases ho; exact sl _ (by decide) (by decide)) (fun b hb => ag b (by simp [hb])),
    by simpa [Reads.qw, List.map_map, Function.comp_def, Model.limbs_ofLimbsW] using hev2,
    ⟨cap, w20.trans hcap, trivial, hbw⟩⟩, f3, f4, f5, f6, f7, f8, f9, f10, hql, hfl, hzl, hlen, hwl⟩,
    r23.trans k23, r24.trans k24, r28.trans k23, r19, r25.trans hlenw, r9.trans e9, rest_m8 hrun hRs,
    prest_m8 hrun hPRs⟩

/-- **`merkle`'s `Err`** (labels 724 to 729): to 1508. -/
theorem mk8_err {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t : Model.TState} {hv high z : List E}
    {v lam : E} {qs : List Word} {r r' regs : Reg → Word} {M m1 M2 : MachineState}
    {bV bS bR bF bA bG bRd bSub bH bHi bO bQ bW lv : List Hole} {g : LHeap}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hOk : LvOk X cfg ℓ) (hG : ∀ g ∈ s.glued, GluedFits X cfg ℓ al g)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al s.glued s.currentRoot bA bG)
    (hAt : AllocAt X.env.alloc M g lv)
    (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bH ++ bHi ++ (bO ++ bQ ++ bW)) ++ X.live))
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bH ++ bHi ++ (bO ++ bQ ++ bW)), b ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (wP X cfg ℓ al + grownP al.length s.glued.length))
    (hr : K8r X cfg ℓ s c al rs sub hv high bRd bSub bH bHi r M)
    (hZ : SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) z bO)
    (hQv : SlotsVecH 8 WEl X M 0x38 0x148 (some 0x140) qs bQ) (hql : qs.length = cfg.queries.getD ℓ 0)
    (hev : EVecAtH M (X.at_ 0x2e8) (Model.powersM (Model.limbs lam) qs.length) bW)
    (hRs : Rest X (afterL8 X cfg sc ℓ s c al rs sub (rootOf hv) high z v qs lam) t)
    (hPRs : PRest X (afterL8Fail X cfg sc ℓ s c al rs sub (rootOf hv) high z v qs lam) t)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2c0) (h11 : regs .x11 = X.regs .x10)
    (hk : ∀ a, ¬ HeapW X.env lv [] (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) regs M a →
      m1.getMem a = M.getMem a)
    (hc : m1.code = M.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + (wP X cfg ℓ al + grownP al.length s.glued.length))
        (merkleD (BitVec.ofNat 64 qs.length).toNat) live' ∧
      match StateT.run (Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) qs
        (BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ))).toNat) t with
      | some (rows, t') => ∃ bufs, live'.Perm (bufs ++ lv) ∧ (∀ b ∈ bufs, b ∉ lv) ∧
          PVecAtH GenF.Layouts.SliceE.byteSize (KSliceAtH X.bs) m1 (X.sp + 704#64) rows bufs ∧
          TranscriptAtH X.env m1 (X.regs .x10) t' X.bs ∧ proofAddr m1 (X.regs .x10) = proofAddr M (X.regs .x10)
      | none => live'.Perm lv ∧ m1.getMem (X.sp + 704#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.tagOffset) =
          BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.tag ∧
          ErrWordOk m1 (X.sp + 704#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0))
    (hk2 : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) m1 M2)
    (hsl2 : ∀ o, o + 8 ≤ 0x380 → o ∉ mkSlots → M2.getMem (X.at_ o) = m1.getMem (X.at_ o))
    (hc2 : M2.code = m1.code) (heq : m1.getMem (X.sp + 704#64) = 0xffffffffffffffff#64)
    (w118 : M2.getMem (X.at_ 0x118) = m1.getMem (X.sp + 712#64))
    (r2 : r' .x2 = X.sp) (r21 : r' .x21 = r .x21) (r23 : r' .x23 = r .x23) :
    E1508 X r' M2 := by
  obtain ⟨h', live', hA', hpr, hm⟩ := hpost
  have hq := q8_lt hOk
  have hnt : (BitVec.ofNat 64 qs.length).toNat = cfg.queries.getD ℓ 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hql]
  rw [hnt] at hpr
  rw [lw8_lt hOk] at hm
  rcases hrun : StateT.run (Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) qs
    (leafWordsOf ℓ (foldOf cfg ℓ))) t with _ | ⟨ws, t'⟩ <;> rw [hrun] at hm
  · obtain ⟨hlv', -, hew⟩ := hm
    obtain ⟨hN1, hsl1, hag1⟩ := call_post (bufs := []) (n := GenF.Layouts.ResultVecE.byteSize) hP hlo hhi
      (by decide) (by decide) (by decide) hOk hG hV hLc hAt hperm hfr hhi' h2 h10 h11 hk hc r2 hA' hpr
      (by simpa using hlv') (by simp)
    have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 ∧ o ∉ mkSlots := by decide
    obtain ⟨hN2, hag2⟩ := lvN_storesT hlo hP hN1 hk2 (fun o ho => hsl2 o (hkey o ho).1 (hkey o ho).2) r2 hc2
    have sl : ∀ q, q + 8 ≤ 0x2c0 → q ∉ mkSlots → M2.getMem (X.at_ q) = M.getMem (X.at_ q) := fun q h1 h2' =>
      (hsl2 q (by omega) h2').trans (hsl1 q (by omega) (.inl h1))
    have ag : ∀ b ∈ bRd ++ bSub ++ bH ++ bHi ++ (bO ++ bQ ++ bW), Agree M M2 (b.addr / 8 * 8) (b.addr + b.size) :=
      fun b hb x h1 h2' => (hag2 b (List.mem_append_left _ hb) x h1 h2').trans (hag1 b hb x h1 h2')
    have hk8 : ∀ o ∈ k8Slots, o + 8 ≤ 0x2c0 ∧ o ∉ mkSlots := by decide
    obtain ⟨hRd, hSb, -, hHv, -, -, -, -, hHi, -, hF8, ⟨k23, -, -⟩, -, -, -, e21⟩ :=
      k8r_move (r' := r) hr (fun b hb => ag b (List.mem_append_left _ hb))
        (fun o ho => sl o (hk8 o ho).1 (hk8 o ho).2) rfl rfl rfl rfl rfl rfl rfl rfl
    obtain ⟨-, -, -, -, -, -, ⟨j1, j2, j3⟩, -, -, -⟩ := hF8
    obtain ⟨hnone, hnf⟩ := none_m8 hrun hRs hPRs
    rw [e8_2c8] at hew
    have hev2 := wts_agree hev (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;>
          exact (hsl2 _ (by decide) (by decide)).trans (hsl1 _ (by decide) (.inr (by decide))))
      (fun b hb => ag b (by simp [hb]))
    exact ⟨high, z, qs, _, bHi, bO, bQ, bW, ⟨cfg, sc, ℓ, al, s.glued, s.currentRoot, _, _, rs, sub, bRd, bSub, bH, hv,
      lvE_of (by simpa only [List.append_assoc, List.append_nil] using hN2) r2, hRd, hSb, hHv, ⟨j1, j2, j3⟩,
      r21.trans e21, r23.trans k23⟩, hHi,
      sv_agree hZ (sl _ (by decide) (by decide)) (sl _ (by decide) (by decide))
        (fun o ho => by cases ho; exact sl _ (by decide) (by decide)) (fun b hb => ag b (by simp [hb])),
      wv_agree hQv (sl _ (by decide) (by decide)) (sl _ (by decide) (by decide))
        (fun o ho => by cases ho; exact sl _ (by decide) (by decide)) (fun b hb => ag b (by simp [hb])),
      hev2, hnone, hnf, by rw [w118]; exact hew.ne_ok⟩
  · exfalso
    obtain ⟨bufs, -, -, hpv, -⟩ := hm
    obtain ⟨cap, hcap, -, hbody⟩ := pvec8_facts hpv
    rw [hcap] at heq
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbody.2.1,
      show (18446744073709551615#64 : Word).toNat = 18446744073709551615 from rfl] at this
    have := hbody.2.2.1
    simp only [GenF.Layouts.SliceE.byteSize] at this
    omega

/-- **`merkle` out of room: no room for `vsoP`.** -/
theorem a8_roomM {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E} {gl : List Model.GluedClaimRust}
    (hOk : LvOk X cfg ℓ) (hne : ℓ ≠ cfg.folds.length - 1) (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ)
    (hgl : gl.length = 2 * ℓ)
    (h : ¬ Room X.env.alloc (X.τ + (wP X cfg ℓ al + grownP al.length gl.length))
      (merkleP (leafWordsOf ℓ (foldOf cfg ℓ)) (cfg.queries.getD ℓ 0))) :
    ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  have hb := a8_budget hOk hne hal (a8_na hOk hal) (a3_ng hOk hgl)
  refine room_of ?_ h
  simp only [readsP] at hb
  simp only [wP, qP, highP]
  omega

set_option rv_sym.heap true in
/-- **`merkle` and the reads stored** (labels 715 to 733): to C6 on `Ok`, to 1508 on `Err`. -/
theorem a8c_r5 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k734 : ∀ R t' r M, C6At X cfg sc ℓ s c al rs sub R t' r M → AtV p i Q ret top rest 1468 r M)
    (k1508 : ∀ r M, E1508 X r M → AtV p i Q ret top rest 3016 r M) (r : Reg → Word)
    (M : MachineState) (hC : N715 X cfg sc ℓ s c al rs sub r M) : AtV p i Q ret top rest 1430 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t, hv, high, z, v, qs, lam, bW, hQ, hTr, ⟨e26, e22⟩, hev, e19, hRs, hPRs⟩ := hC
  obtain ⟨bO, bQ, ⟨bRd, bSub, bH, bHi, ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, hfr, hhi⟩⟩,
    hr⟩, hZ, hzl, hQv, hql, e27, w28, w30⟩ := hQ
  obtain ⟨-, -, -, -, -, -, -, e8, -, -, hF8, ⟨k23, k24, k25⟩, e9, e18, e20, e21⟩ := id hr
  obtain ⟨cq, -, -, hbq⟩ := id hQv
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hroom := F.room
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have h2 : r .x2 = X.sp := hFr.1
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hal16 := F.al
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hal : (X.regs .x2).toNat % 16 = 0 := by rw [hx2]; exact hal16
  have htop : X.env.alloc.top ≤ X.env.stackLimit.toNat := by have := hwf; omega
  have hlvX : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hts := tslot_of (o := 0x2c0) (n := 24) hP hTr hlvX (by rw [hx2]; omega) (by rw [hx2]; omega)
    (by rw [hx2]; omega) (by decide) (by decide) (by decide)
  have hrt := root8_in hP hlvX (lv := lv) (by rw [hx2]; omega)
  have hin := mk8_in hP (by have := hwf; constructor <;> omega) htop hbq hAt
    (fun b hb => hperm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (by simp [hb]))))
    (fun b hb => hfr b (List.mem_append_right _ (by simp [hb]))) hlvX
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e9 (And.intro e18
    (And.intro e20 (And.intro e21 (And.intro e8 (And.intro e27 (And.intro e26 (And.intro e22 e19)))))))))))
  have hMk := F.hMk t X.bs s.currentRoot qs lv [] (X.τ + (wP X cfg ℓ al + grownP al.length s.glued.length))
  have hne := hF8.2.1
  have hal' := hF8.2.2.2.2.2.2.2.2.1
  have hgl := hF8.2.2.2.2.2.2.2.2.2
  have hnt : (BitVec.ofNat 64 qs.length).toNat = cfg.queries.getD ℓ 0 := by
    have := q8_lt hOk
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hql]
  have hlw := lw8_lt hOk
  have nc : ∀ (m' : MachineState) (o : Nat), m'.code = M.code → o + 8 ≤ 0x380 →
      noCodeAt m' (X.sp + BitVec.ofNat 64 o) 8 = true := fun m' o hcode ho =>
    hW.noCodeAt_of_code (hcode.trans hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      (hW.stackObj (at_stack hlo hhi2 (o := o) ho).1
        (by have e := Ctx.at_toNat hlo hhi2 (o := o) (by omega); unfold Ctx.at_ at e; omega)) (by decide)
  have hK' := Hid.mk andI[hP, hr, hTr, hRs, hPRs, hOk, hG, hV, hLc, hAt, hperm, hfr, hhi, hZ, hzl, hQv, hql, w28,
    w30, hev, hts, hrt, hin, htop, hal]
  clear * - hp hL hW hFr hae hroom hal16 hx2 hsp hlo hhi2 hR hK' hS hMk hne hal' hgl hnt hlw nc k734 k1508
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1468, 3016] with [hL] using [hMk]
  all_goals obtain ⟨hP, hr, hTr, hRs, hPRs, hOk, hG, hV, hLc, hAt, hperm, hfr, hhi, hZ, hzl, hQv, hql, w28, w30, hev,
    hts, hrt, hin, htop, hal⟩ := hK'.get
  · exact hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hts.1
  · exact hts.2.1.1
  · exact hts.2.1.2.1
  · exact hts.2.1.2.2.1
  · exact hts.2.1.2.2.2
  · exact hts.2.2.1
  · exact hts.2.2.2.1
  · exact hts.2.2.2.2.2.2.1
  · exact hts.2.2.2.2.2.2.2.1
  · exact hts.2.2.2.2.2.2.2.2.1
  · exact hts.2.2.2.2.2.2.2.2.2
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [show X.sp + 224#64 = X.at_ 0xe0 from rfl, hV.2.1.1.1]
    exact hLc.2.2.2.2.2
  · rw [show X.sp + 224#64 = X.at_ 0xe0 from rfl, hV.2.1.1.1]
    exact hrt.1
  · rw [show X.sp + 224#64 = X.at_ 0xe0 from rfl, hV.2.1.1.1]
    exact hrt.2.1
  · rw [show X.sp + 224#64 = X.at_ 0xe0 from rfl, hV.2.1.1.1]
    exact hrt.2.2
  · exact hin.1
  · exact hin.2.1
  · exact hin.2.2.1
  · exact hin.2.2.2.1
  · exact hin.2.2.2.2
  · exact blOf_ne _ _ _
  · exact ⟨g, hAt, by simp, hhi⟩
  · exact (hW.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).callee (by show X.sp.toNat ≤ top.toNat; omega)
  · intro fr st r' m' ⟨h10, hs⟩ ha
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, or_false] at hs
    rw [hlw, hnt] at hs
    exact hS fr st r' m' ⟨h10, .inl (a8_roomM hOk hne hal' hgl hs)⟩ ha
  · exact nc _ 0x118 hret1_17 (by decide)
  · exact nc _ 0x20 (by simp only [MachineState.code_setMem]; exact hret1_17) (by decide)
  · refine k1508 _ _ (mk8_err hP hlo hhi2 hOk hG hV hLc hAt hperm hfr hhi hr hZ hQv hql hev hRs hPRs rfl rfl rfl
      hret1_14 hret1_17 hret1_16 (fw_store (fw_store (fun _ _ => rfl) (at_stack hlo hhi2 (o := 0x118) (by decide)))
        (at_stack hlo hhi2 (o := 0x20) (by decide)))
      (fun o ho hn => by
        simp only [mkSlots, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
        unfold Ctx.at_
        rw [sm_off (by omega) (by omega) hn.2.1, sm_off (by omega) (by omega) hn.1])
      (by simp only [MachineState.code_setMem]) hc ?_ (Tactic.rf_get_x2 ..)
      ((Tactic.rf_get_x21 ..).trans hR_8.symm) ((Tactic.rf_get_x23 ..).trans hR_2.symm))
    simp (disch := first | decide | omega) only [Ctx.at_, sm_off, MachineState.getMem_setMem_eq]
  · exact nc _ 0x8 (by simp only [MachineState.code_setMem]; exact hret1_17) (by decide)
  · exact nc _ 0x10 (by simp only [MachineState.code_setMem]; exact hret1_17) (by decide)
  · exact nc _ 0x18 (by simp only [MachineState.code_setMem]; exact hret1_17) (by decide)
  · refine (mk8_ok hae htop hP hlo hhi2 hal hOk hG hV hLc hAt hperm hfr hhi hr hTr hZ hzl hQv hql w28
      w30 hev hRs hPRs rfl rfl rfl hret1_14 hret1_17 hret1_16
      (fw_store (fw_store (fw_store (fw_store (fw_store (fun _ _ => rfl)
        (at_stack hlo hhi2 (o := 0x118) (by decide))) (at_stack hlo hhi2 (o := 0x20) (by decide)))
        (at_stack hlo hhi2 (o := 0x8) (by decide))) (at_stack hlo hhi2 (o := 0x10) (by decide)))
        (at_stack hlo hhi2 (o := 0x18) (by decide)))
      (fun o ho hn => by
        simp only [mkSlots, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
        unfold Ctx.at_
        rw [sm_off (by omega) (by omega) hn.2.2.2.2, sm_off (by omega) (by omega) hn.2.2.2.1,
          sm_off (by omega) (by omega) hn.2.2.1, sm_off (by omega) (by omega) hn.2.1,
          sm_off (by omega) (by omega) hn.1])
      (by simp only [MachineState.code_setMem]) hc ?_ ?_ ?_ ?_ ?_ (Tactic.rf_get_x2 ..)
      ((Tactic.rf_get_x9 ..).trans hR_5.symm) (Tactic.rf_get_x19 ..) ((Tactic.rf_get_x23 ..).trans hR_2.symm)
      ((Tactic.rf_get_x24 ..).trans hR_3.symm) ((Tactic.rf_get_x28 ..).trans hR_2.symm)
      (Tactic.rf_get_x25 ..)).elim fun R h => h.elim fun t' h => k734 _ _ _ _ h
    all_goals simp (disch := first | decide | omega) only [Ctx.at_, sm_off, MachineState.getMem_setMem_eq]

/-! ## A8c -/

/-- **A8c** (labels 683 to 733): from `S8c` to C6, or on a read's `Err` to 1503 or 1508. -/
theorem a8c_proof (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k734 : ∀ R t' r M, C6At X cfg sc ℓ s c al rs sub R t' r M → AtV p i Q ret top rest 1468 r M)
    (k1503 : ∀ r M, E1503 X r M → AtV p i Q ret top rest 3006 r M)
    (k1508 : ∀ r M, E1508 X r M → AtV p i Q ret top rest 3016 r M) (r : Reg → Word) (M : MachineState)
    (hC : S8c X cfg sc ℓ s c al rs sub r M) : AtV p i Q ret top rest 1366 r M :=
  have k715 := a8c_r5 X Q ret top rest cfg sc ℓ s c al rs sub hH k734 k1508
  have k708 := a8c_r4 X Q ret top rest cfg sc ℓ s c al rs sub hH k715
  a8c_r1 X Q ret top rest cfg sc ℓ s c al rs sub hH
    (a8c_r2a X Q ret top rest cfg sc ℓ s c al rs sub hH
      (a8c_r2b X Q ret top rest cfg sc ℓ s c al rs sub hH (a8c_r3 X Q ret top rest cfg sc ℓ s c al rs sub hH k708)
        k708))
    (a8c_r1e X Q ret top rest hH k1503) r M hC

end Rv64mc.ProofF.Whir.StackedOpening

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a8c_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.StackedOpening.a8c_proof
