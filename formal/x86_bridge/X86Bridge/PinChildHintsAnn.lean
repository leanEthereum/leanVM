module

public import X86Bridge.PinChildReplaySpine
public import X86Bridge.PinLayout
public import LeanVM.Protocol.Verifier.Phases
public import LeanVM.Protocol.Compile.Prog

/-!
# `gen_verify`'s layout: the sizes the replay read are the stream's announced layout

`gen_verify` builds `layout_of(kbc, summary.log_memory, rows)` at the sizes `replay` read; `formal/`'s `childHints`
and `fitsGuestCaps` read the layout the stream announces (`announcedLayoutAndRate`, `readAnnouncedSizes` run without
a permutation). `announced_take`: on a stream of eight scalars or more it is `sizesOf` of the first eight.
`buildLayout_of_sizes`: where `layout::sizes` returns, `build_layout` returns, with the same `stack_log`. `ann_of_rpl`:
where the model's replay returns a summary, `build_layout` at its sizes is the stream's announced layout, at its rate.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.FvEntry.Replay
open X86Bridge.Hash (toSponge eOf)
open X86.Pilot.NewCall0CModel (CP Sz Sm annLo)
open X86.Pilot.RVKc (c0 c1)

/-! ## `announcedLayoutAndRate` -/

/-- The run without a permutation (`runPure`'s). -/
abbrev runP {α : Type} (p : VerifierProgram α) (s : VerifierProgramState) : Option (α × VerifierProgramState) :=
  Id.run (run (m := Id) (fun _ => default) p s)

/-- `absorb` without a permutation. -/
abbrev absP (sp : Sponge) (x : E) : Sponge := Id.run (absorb (m := Id) (fun _ => default) sp x dsObserve)

theorem runP_read {α : Type} (k : E → VerifierProgram α) (sp : Sponge) (x : E) (xs : List E)
    (o : List (List Opening)) (r : List (LeanVM.Protocol.Digest × ℕ × ℕ)) (hg : sp.ground = none) :
    runP (.read k) ⟨sp, x :: xs, o, r⟩ = runP (k x) ⟨absP sp x, xs, o, r⟩ := by
  simp only [runP, run, hg]
  rfl

theorem absP_ground (sp : Sponge) (x : E) : (absP sp x).ground = sp.ground := by
  unfold absP absorb duplex
  split <;> rfl

theorem readScalars_succ_bind {α : Type} (f : List E → VerifierProgram α) (n : ℕ) :
    (VerifierProgram.readScalars (n + 1) >>= f) =
      .read fun x => VerifierProgram.readScalars n >>= fun xs => f (x :: xs) := by
  simp only [VerifierProgram.readScalars, VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
  rfl

theorem runP_readScalars {α : Type} (f : List E → VerifierProgram α) : ∀ (n : ℕ) (s : VerifierProgramState),
    s.sponge.ground = none → n ≤ s.stream.length →
    ∃ s' : VerifierProgramState, runP (VerifierProgram.readScalars n >>= f) s = runP (f (s.stream.take n)) s'
  | 0, s, _, _ => ⟨s, rfl⟩
  | n + 1, s, hg, hl => by
    obtain ⟨sp, st, o, r⟩ := s
    cases st with
    | nil => simp at hl
    | cons x xs =>
      simp only at hg hl
      rw [readScalars_succ_bind, runP_read _ _ _ _ _ _ hg]
      exact runP_readScalars (fun xs => f (x :: xs)) n ⟨absP sp x, xs, o, r⟩ (by rw [absP_ground]; exact hg)
        (by simp at hl ⊢; omega)

theorem runP_liftOption {α : Type} (o : Option α) (s : VerifierProgramState) :
    runP (liftOption o) s = o.map (·, s) := by
  cases o <;> rfl

/-- **The announced layout and rate** of a stream of eight scalars or more: `sizesOf` of its first eight. -/
theorem announced_take (bytecode : List K) (S : List E) (h8 : 8 ≤ S.length) :
    announcedLayoutAndRate bytecode S = sizesOf bytecode (S.take 8) := by
  unfold announcedLayoutAndRate runPure
  rw [readAnnouncedSizes_eq]
  obtain ⟨s', e⟩ := runP_readScalars (fun a => liftOption (sizesOf bytecode a)) 8
    ⟨⟨default, [], none⟩, S, [], []⟩ rfl h8
  rw [show 2 + tables.length = 8 from rfl]
  show (runP (VerifierProgram.readScalars 8 >>= fun a => liftOption (sizesOf bytecode a)) _).map (·.1) = _
  rw [e, runP_liftOption]
  cases sizesOf bytecode (S.take 8) <;> rfl

/-! ## `build_layout` where `layout::sizes` returns -/

/-- **Where `layout::sizes` returns, `build_layout` returns**: the same log sizes, heights and `stack_log`. -/
theorem buildLayout_of_sizes {bytecode : List K} {lm r0 r1 r2 r3 r4 r5 : ℕ} {sz : Sizes}
    (h : LeanVM.FvEntry.Replay.sizes bytecode.length lm [r0, r1, r2, r3, r4, r5] = .ok sz) :
    ∃ L, buildLayout bytecode lm [r0, r1, r2, r3, r4, r5] = some L ∧ L.stackLog = sz.stackLog ∧
      L.tableLogHeights = sz.tableLogHeights ∧ L.logMemory = lm ∧ L.logBytecode = sz.logBytecode := by
  unfold LeanVM.FvEntry.Replay.sizes at h
  cases hl : log2Strict bytecode.length with
  | none => rw [hl] at h; exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw])
  | some lb =>
    rw [hl] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · rename_i hc
      have hc' : busBits ≤ lb ∧ 1 ≤ lm ∧ lm ≤ 30 ∧ ([r0, r1, r2, r3, r4, r5].all fun x => decide (x ≤ 2 ^ 30)) ∧
          lb - busBits ≤ 30 ∧ [r0, r1, r2, r3, r4, r5].length = tables.length := by
        refine ⟨hc.2.2.2.1, hc.1, hc.2.1, hc.2.2.1, ?_, rfl⟩
        have := hc.2.2.2.2
        simp only [busBits] at this ⊢
        omega
      have hb : ∃ L, buildLayout bytecode lm [r0, r1, r2, r3, r4, r5] = some L := by
        unfold buildLayout
        rw [hl]
        simp only [hc', and_self, ↓reduceIte]
        exact ⟨_, rfl⟩
      obtain ⟨L, hb⟩ := hb
      obtain rfl := (Except.ok.inj h)
      obtain ⟨q0, q1, q2, q3, q4, q5, hq, -, -, -, -, h1, h2, h3, h4⟩ := buildLayout_some (lb := lb - 4)
        (by rw [hl]; simp only [busBits] at hc'; congr 1; omega) hb
      simp only [List.cons.injEq, and_true] at hq
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hq
      refine ⟨L, hb, ?_, ?_, h1, ?_⟩
      · rw [h4]
        show _ = max Whir.minLogStack (log2Ceil _)
        congr 2
        rw [show opKeccak = 5 from rfl]
        simp only [sizeS, stackedWidths_eq, tableLogFloors_eq, qkeccakSlotBits_eq, List.zipWith_cons_cons,
          List.zipWith_nil_left, List.getD_cons_succ, List.getD_cons_zero, List.sum_cons, List.sum_nil,
          Nat.max_zero, busBits]
        ring
      · rw [h3]
        simp [tableLogFloors_eq]
      · rw [h2]
        rfl
    · exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw])

/-! ## The replay's sizes are the announced layout's -/

theorem limb1_eOf_zero (a : BitVec 64) : (eOf a 0).limb 1 = 0 := by
  have := limb1_beq a 0
  simpa using this

/-- **Where the model's replay head returns**, the stream holds the eight announced scalars and `build_layout` at the
announced sizes is the stream's announced layout, at the announced rate, with the head's `stack_log`. -/
theorem ann_of_hd {z : X86.Pilot.RVKc.Strm} {S : List E} (hz : ZRel z S) {s0 : X86.Model.Sponge.Sponge}
    (hg : s0.ground = none) {bytecode : List K} {a : WS × Sz} (h : hdX z bytecode.length s0 = some a) :
    ∃ L, buildLayout bytecode (annLo z 0) (rowsX z) = some L ∧ L.stackLog = a.2.sl ∧
      announcedLayoutAndRate bytecode S = some (L, annLo z 7) := by
  unfold hdX at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  have h8 : 8 ≤ S.length := by
    have e := nsN_agr (O := []) hz 8 (x := (s0, 0, 0)) (t := ⟨toSponge s0, S, 0, []⟩)
      ⟨rfl, rfl, Nat.zero_le _, rfl, Nat.zero_le _, rfl⟩ hg
    rw [hx] at e
    revert e
    cases (nextScalars 8).run (⟨toSponge s0, S, 0, []⟩ : Transcript) with
    | error _ => exact False.elim
    | ok b =>
      rintro ⟨-, hr, -, hy⟩
      have := hr.le
      rw [hy] at this
      exact this
  by_cases hc : ∀ k ∈ List.range 8, c1 z k = 0
  · rw [ite_eq_right (not_not_intro hc)] at h
    by_cases hra : 1 ≤ annLo z 7 ∧ annLo z 7 ≤ 4
    · rw [ite_eq_right (not_not_intro hra)] at h
      obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
      by_cases hsl : 16 ≤ s.sl ∧ s.sl ≤ 30
      · rw [ite_eq_right (not_not_intro hsl)] at h
        obtain rfl := (Option.some.inj h).symm
        have e := sizes_agr bytecode.length (annLo z 0) (annLo z 1) (annLo z 2) (annLo z 3) (annLo z 4)
          (annLo z 5) (annLo z 6)
        rw [show [annLo z 1, annLo z 2, annLo z 3, annLo z 4, annLo z 5, annLo z 6] = rowsX z from rfl, hs] at e
        revert e
        cases hsz : LeanVM.FvEntry.Replay.sizes bytecode.length (annLo z 0) (rowsX z) with
        | error _ => exact False.elim
        | ok sz =>
          rintro ⟨hrel, -⟩
          obtain ⟨L, hL, hst, -, -, -⟩ := buildLayout_of_sizes hsz
          replace hL : buildLayout bytecode (annLo z 0) (rowsX z) = some L := hL
          refine ⟨L, hL, hst.trans hrel.sl.symm, ?_⟩
          rw [announced_take bytecode S h8, show S.take 8 = (S.drop 0).take 8 by rw [List.drop_zero],
            announced_eq hz h8]
          have hc' : ∀ k < 8, c1 z k = 0 := fun k hk => hc k (List.mem_range.mpr hk)
          rw [hc' 0 (by decide), hc' 1 (by decide), hc' 2 (by decide), hc' 3 (by decide), hc' 4 (by decide),
            hc' 5 (by decide), hc' 6 (by decide), hc' 7 (by decide)]
          unfold sizesOf
          simp only [List.all_cons, List.all_nil, limb1_eOf_zero, decide_true, Bool.and_true, ↓reduceIte]
          have hlm : kToNat ((eOf (c0 z 0) 0).limb 0) = annLo z 0 := rfl
          have hr7 : kToNat ((eOf (c0 z 7) 0).limb 0) = annLo z 7 := rfl
          simp only [List.headD_cons, List.getLastD_cons, List.getLastD_nil, hlm, hr7, hra, and_self,
            ↓reduceIte]
          rw [show (List.map (fun value => kToNat (value.limb 0)) (List.take tables.length (List.drop 1
            [eOf (c0 z 0) 0, eOf (c0 z 1) 0, eOf (c0 z 2) 0, eOf (c0 z 3) 0, eOf (c0 z 4) 0, eOf (c0 z 5) 0,
              eOf (c0 z 6) 0, eOf (c0 z 7) 0]))) = rowsX z from rfl, hL, Option.bind_some]
          have hsl' : Whir.minLogStack ≤ L.stackLog ∧ L.stackLog ≤ Whir.maxLogStack := by
            rw [hst, ← hrel.sl]
            exact hsl
          simp only [hsl', and_self, ↓reduceIte]
      · rw [ite_eq_left hsl] at h
        exact absurd h (by simp)
    · rw [ite_eq_left hra] at h
      exact absurd h (by simp)
  · rw [ite_eq_left hc] at h
    exact absurd h (by simp)

/-- **Where the model's replay returns a summary**, its sizes and rate are the announced ones, and `build_layout` at
them is the stream's announced layout, with the head's `stack_log` 16 to 30. -/
theorem ann_of_rpl {hV : X86.XHostV} {P : CP} {S : List E} (hz : ZRel P.z S) {s0 : X86.Model.Sponge.Sponge}
    (hg : s0.ground = none) {bytecode : List K} (hbl : P.bl = bytecode.length) {sm : Sm}
    (h : X86.Pilot.NewCall0CModel.rpl P s0 = some sm) :
    sm.lm = annLo P.z 0 ∧ sm.rows = rowsX P.z ∧ sm.rate = annLo P.z 7 ∧
      ∃ L, buildLayout bytecode sm.lm sm.rows = some L ∧ announcedLayoutAndRate bytecode S = some (L, sm.rate) := by
  rw [rpl_eq] at h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨-, -, h⟩ := Option.map_eq_some_iff.mp h
  subst h
  rw [hbl] at ha
  obtain ⟨L, hL, -, he⟩ := ann_of_hd hz hg ha
  exact ⟨rfl, rfl, rfl, L, hL, he⟩

end X86Bridge.Pin

end
