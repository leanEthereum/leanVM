/-
  LeanVM.Compiler.Check.Complete.Frame.Final

  An accepted function has its frame.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Blocks
public import LeanVM.Compiler.Complete.Fn
public import LeanVM.Compiler.Complete.Program

/-!
# From the walk to the frame

The function level: the walk's initial state, and what is asked of the emitted program (`Emitted`, `emitted_of_placedAs`
for a compiled one) and of what `checkC` is given (`GivenOk`). **`consistent_of_check`**: a function `checkC` accepts
has a frame family with the frame side's clauses and words, from which the body's meaning is read.
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

/-! ## Conclusions -/

/-- Every returning path has its words, on a frame the walk fixes. -/
def WalkWords {κ₀ : ℕ} (W : World κ₀) (tf : TracedFn) (pf : Placed) (fp : ℕ) (kfps : List ℕ) (hdr : E × E) : Prop :=
  ∀ (σ : Val) (es : List Ev) (vs : List V), walk σ tf.core.body = .ret es vs →
    (∀ q ∈ addrs es, σ q.1 = ofK (addressOfIndex (fp + (cellP pf.locs q.2).getD 0))) →
    (∃ rd, (instOf W tf pf fp hdr σ es).Rd rd) →
    ∃ (Ψ : ℕ → E) (kh : ℕ → E × E), ∀ σ', (instOf W tf pf fp hdr σ es).Same σ' →
      (∀ rd : Reader, (∀ e ∈ es, e.Holds rd σ') →
        FrameClauses (loopTable W.p) tf pf fp σ' es vs hdr ⟨patchT (instOf W tf pf fp hdr σ es) Ψ σ', kh⟩) ∧
      (kfps.length = (calls es).length →
        (isLoopName tf.name = true → ∀ kfp, kfps.getLast? = some kfp → kfp = fp + pf.fn.frameSize) →
        (tf.core.id ≠ 1 → IsInK hdr.1 ∧ IsInK hdr.2) →
        (∃ rd : Reader, ∀ e ∈ es, e.Holds rd σ') →
        PathWords W tf pf fp σ' es kfps hdr ⟨patchT (instOf W tf pf fp hdr σ es) Ψ σ', kh⟩)

/-- A frame family with the frame side's clauses and the words of every returning path. -/
def FrameFamily {κ₀ : ℕ} (W : World κ₀) (tf : TracedFn) (pf : Placed) (fp : ℕ) (kfps : List ℕ) (hdr : E × E) : Prop :=
  ∃ FS : Val → FrameSpec, FrameCongr tf pf FS ∧
    ∀ (σ : Val) (es : List Ev) (vs : List V), walk σ tf.core.body = .ret es vs →
      (∀ q ∈ addrs es, σ q.1 = ofK (addressOfIndex (fp + (cellP pf.locs q.2).getD 0))) →
      (∀ rd : Reader, (∀ e ∈ es, e.Holds rd σ) → FrameClauses (loopTable W.p) tf pf fp σ es vs hdr (FS σ)) ∧
      (kfps.length = (calls es).length →
        (isLoopName tf.name = true → ∀ kfp, kfps.getLast? = some kfp → kfp = fp + pf.fn.frameSize) →
        (tf.core.id ≠ 1 → IsInK hdr.1 ∧ IsInK hdr.2) →
        (∃ rd : Reader, ∀ e ∈ es, e.Holds rd σ) →
        PathWords W tf pf fp σ es kfps hdr (FS σ))

/-! ## From the walk's words to a frame family -/

/-- The instructions of an instance with its words are true of the frame's memory. -/
theorem opOK_check {κ₀ : ℕ} {W : World κ₀} {tf : TracedFn} {pf : Placed} {fp : ℕ} {hdr : E × E}
    {σ : Val} {es : List Ev} {vs : List V} (kfps : List ℕ)
    (hok : (instOf W tf pf fp hdr σ es).Ok) (hta : TmpsApart tf pf)
    (hw : walk σ tf.core.body = .ret es vs)
    (hbelow : OpsBelow pf.fn.frameSize (blockOps pf.fn.body 0))
    (hin : ∀ v ∈ Stmt.tmpsList tf.core.body, ∀ n, cellP pf.locs v = some n → 2 ≤ n)
    (tptr : ∀ o ∈ blockOps pf.fn.body 0, ∀ p off d, o = .deref p off d .cell →
      (instOf W tf pf fp hdr σ es).tc d → ¬ (instOf W tf pf fp hdr σ es).tc p)
    (tinj : ∀ t ∈ Stmt.tmpsList tf.core.body, ∀ t' ∈ Stmt.tmpsList tf.core.body, ∀ n,
      cellP pf.locs t = some n → cellP pf.locs t' = some n → t = t') :
    OpOK (World.cplSite W tf.core.id) (instOf W tf pf fp hdr σ es)
      (fun σ' Ψ kh => AgOf W tf fp σ' es kfps hdr ⟨patchT (instOf W tf pf fp hdr σ es) Ψ σ', kh⟩
        pf.fn.frameSize) (calls es) := by
  set I := instOf W tf pf fp hdr σ es with hI
  intro Ψ σ' hS kh h o pos cs ks next kj kret khalt ho hwo hn
  set FS : FrameSpec := ⟨patchT I Ψ σ', kh⟩ with hFS
  set Ag := AgOf W tf fp σ' es kfps hdr FS pf.fn.frameSize with hAg
  have hfresh := hta.fresh
  have hR : Rds Ag fp pf.fn.frameSize (fwd hdr FS) := fun κ L hA => hA.1
  have huses : ∀ e ∈ es, ∀ v ∈ e.uses, σ' v = I.σ v := by
    have hwi := walk_within (σ := σ) tf.core.body
    rw [hw] at hwi
    intro e he v hv
    exact hS v fun ht => (hfresh.2 v ht).1 (hwi.1 e he v hv)
  have hRd : ∀ (κ : ℕ) (L : MemoryImage κ), Ag κ L → FrameRd I Ψ L.read ∧ I.Rd L.read :=
    fun κ L hA => ⟨⟨hA.2.1.hdr0, hA.2.1.hdr1, fun n h2 hs ht => by
      have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      have hfw : fw I Ψ n = Ψ n := by simp [fw, h0, h1]
      show L.read (addressOfIndex (fp + n)) = some (Ψ n)
      rw [hA.1 n hs]
      exact congrArg some ((fwd_patch ht).trans hfw)⟩,
      fun e he => evNT_of_holds (huses e he) (hA.2.2.2.1 e he)⟩
  have hlt : ∀ c ∈ opCells o, c < pf.fn.frameSize := hbelow o ho
  have hnt : ∀ c ∈ opCells o, I.tc c → ∃ p, o = .deref p 0 c .cell :=
    fun c hc ht => (hok.tops c ht o ho hc).imp fun _ h => h.1
  have hw' : ∀ c ∈ opCells o, ¬ I.tc c → fwd hdr FS c = fw I Ψ c := fun _ _ ht => fwd_patch ht
  cases o with
  | set c k =>
      have hc : ¬ I.tc c := fun ht => by
        obtain ⟨p, hp⟩ := hnt c (by simp [opCells]) ht
        cases hp
      simp only [wS]
      refine ⟨set_hw hR (hlt c (by simp [opCells])) ?_, hn⟩
      rw [hw' c (by simp [opCells]) hc]
      exact hwo
  | xor a b c =>
      have hc : ∀ x ∈ opCells (.xor a b c), ¬ I.tc x := fun x hx ht => by
        obtain ⟨p, hp⟩ := hnt x hx ht
        cases hp
      simp only [wS]
      refine ⟨xor_hw hR (hlt a (by simp [opCells])) (hlt b (by simp [opCells]))
        (hlt c (by simp [opCells])) ?_, hn⟩
      rw [hw' a (by simp [opCells]) (hc a (by simp [opCells])),
        hw' b (by simp [opCells]) (hc b (by simp [opCells])),
        hw' c (by simp [opCells]) (hc c (by simp [opCells]))]
      exact hwo
  | mul a b c =>
      have hc : ∀ x ∈ opCells (.mul a b c), ¬ I.tc x := fun x hx ht => by
        obtain ⟨p, hp⟩ := hnt x hx ht
        cases hp
      simp only [wS]
      refine ⟨mul_hw hR (hlt a (by simp [opCells])) (hlt b (by simp [opCells]))
        (hlt c (by simp [opCells])) ?_, hn⟩
      rw [hw' a (by simp [opCells]) (hc a (by simp [opCells])),
        hw' b (by simp [opCells]) (hc b (by simp [opCells])),
        hw' c (by simp [opCells]) (hc c (by simp [opCells]))]
      exact hwo
  | deref p off d mode =>
      have hpl := hlt p (by simp [opCells])
      have hdl := hlt d (by simp [opCells])
      cases mode with
      | cell =>
          have hp : ¬ I.tc p := fun ht => by
            obtain ⟨q, hq⟩ := hnt p (by simp [opCells]) ht
            cases hq
            exact tptr _ ho _ _ _ rfl ht ht
          simp only [wS]
          refine ⟨?_, hn⟩
          by_cases hd : I.tc d
          · obtain ⟨t, ht, hcell, rfl, hK, hrd⟩ := hwo.2.1 hd
            refine deref_hw hR hpl hdl (by rw [hw' p (by simp [opCells]) hp]; exact hK)
              fun κ L hA => ?_
            rw [hw' p (by simp [opCells]) hp, hrd σ' L.read hS hA.2.2.2.1]
            have htm : t ∈ Stmt.tmpsList tf.core.body := by
              have hwi := walk_within (σ := σ) tf.core.body
              rw [hw] at hwi
              exact hwi.2.1.subset ht
            have h2 : 2 ≤ d := hin t htm d hcell
            have hch := Classical.choose_spec hd
            have heq : Classical.choose hd = t := tinj _ hch.1 t htm d hch.2 hcell
            have h0 : d ≠ 0 := by simp only [Cell] at *; omega
            have h1 : d ≠ 1 := by simp only [Cell] at *; omega
            show some (σ' t) = some (fwd hdr FS d)
            simp [hFS, fwd, h0, h1, patchT, hd, heq]
          · refine deref_hw hR hpl hdl (by rw [hw' p (by simp [opCells]) hp]; exact hwo.1)
              fun κ L hA => ?_
            rw [hw' p (by simp [opCells]) hp, hw' d (by simp [opCells]) hd]
            exact hwo.2.2 hd L.read (hRd κ L hA).1 (hRd κ L hA).2
      | fp =>
          have hp : ¬ I.tc p := fun ht => by
            obtain ⟨q, hq⟩ := hnt p (by simp [opCells]) ht
            cases hq
          simp only [wS]
          refine ⟨deref_hw hR hpl hdl (by rw [hw' p (by simp [opCells]) hp]; exact hwo.1)
            fun κ L hA => ?_, fun κ L hA => ?_, hn⟩
          · rw [hw' p (by simp [opCells]) hp]
            exact hwo.2.2 L.read (hRd κ L hA).1 (hRd κ L hA).2
          · show L.read (addressOfIndex (fp + p)) = some (ofK (addressOfIndex (fp + (p + 1))))
            rw [hR κ L hA p hpl, hw' p (by simp [opCells]) hp, hwo.2.1]
            rfl
      | pc => exact hwo.elim
  | jump oc od of =>
      have hc : ∀ x ∈ opCells (.jump oc od of), ¬ I.tc x := fun x hx ht => by
        obtain ⟨p, hp⟩ := hnt x hx ht
        cases hp
      simp only [wS]
      obtain ⟨h0, hd, hf⟩ := hwo
      have h0' : fwd hdr FS oc = 0 :=
        (hw' oc (by simp [opCells]) (hc oc (by simp [opCells]))).trans h0
      have hd' : IsInK (fwd hdr FS od) := by
        rw [hw' od (by simp [opCells]) (hc od (by simp [opCells]))]; exact hd
      have hf' : IsInK (fwd hdr FS of) := by
        rw [hw' of (by simp [opCells]) (hc of (by simp [opCells]))]; exact hf
      exact jw_of hR (hlt oc (by simp [opCells])) (hlt od (by simp [opCells]))
        (hlt of (by simp [opCells])) (by rw [h0']; exact (isInK_iff _).mpr ⟨0, by simp⟩) hd' hf'
        (fun _ => hn) (fun h' => absurd h0' h')
  | keccak m0 m1 m2 m3 tail b8 cap out x0 x1 f =>
      have hc : ∀ x ∈ opCells (.keccak m0 m1 m2 m3 tail b8 cap out x0 x1 f), ¬ I.tc x :=
        fun x hx ht => by
          obtain ⟨p, hp⟩ := hnt x hx ht
          cases hp
      have e1 : ((List.range 17).map fun c => fwd hdr FS (keccakInOff m0 m1 m2 m3 tail b8 cap x0 x1 c)) =
          (List.range 17).map fun c => fw I Ψ (keccakInOff m0 m1 m2 m3 tail b8 cap x0 x1 c) :=
        List.map_congr_left fun c h =>
          hw' _ (keccakIn_mem (List.mem_range.mp h)) (hc _ (keccakIn_mem (List.mem_range.mp h)))
      simp only [wS]
      refine ⟨keccak_hw (os := (List.range (keccakOutCount f)).map fun k => fw I Ψ (out + k)) hR
        (fun _ h => hlt _ (keccakIn_mem h)) (by simp) (fun k hk => ⟨hlt _ (keccakOut_mem hk), ?_⟩)
        (by rw [e1]; exact hwo), hn⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some,
        Option.getD_some]
      exact (hw' _ (keccakOut_mem hk) (hc _ (keccakOut_mem hk))).symm
  | slot => exact hwo.elim
  | mulNextFrame => exact hwo.elim
  | setNextFrame => exact hwo.elim


/-- One frame for each class of valuations agreeing off the temporaries, from the walk's words
(`hWW`). -/
theorem family_of_walk {κ₀ : ℕ} (W : World κ₀) (tf : TracedFn) (pf : Placed) (hta : TmpsApart tf pf) (fp : ℕ)
    (kfps : List ℕ) (hdr : E × E) (hWW : WalkWords W tf pf fp kfps hdr) : FrameFamily W tf pf fp kfps hdr := by
  classical
  set T := Stmt.tmpsList tf.core.body with hT
  have hfresh := hta.fresh
  have hX : ∀ σ₀ : Val, ∃ p : (ℕ → E) × (ℕ → E × E), ∀ es vs,
      walk σ₀ tf.core.body = .ret es vs →
      (∀ q ∈ addrs es, σ₀ q.1 = ofK (addressOfIndex (fp + (cellP pf.locs q.2).getD 0))) →
      (∃ rd, (instOf W tf pf fp hdr σ₀ es).Rd rd) →
      ∀ σ', (instOf W tf pf fp hdr σ₀ es).Same σ' →
        (∀ rd : Reader, (∀ e ∈ es, e.Holds rd σ') →
          FrameClauses (loopTable W.p) tf pf fp σ' es vs hdr
            ⟨patchT (instOf W tf pf fp hdr σ₀ es) p.1 σ', p.2⟩) ∧
        (kfps.length = (calls es).length →
          (isLoopName tf.name = true → ∀ kfp, kfps.getLast? = some kfp →
            kfp = fp + pf.fn.frameSize) →
          (tf.core.id ≠ 1 → IsInK hdr.1 ∧ IsInK hdr.2) →
          (∃ rd : Reader, ∀ e ∈ es, e.Holds rd σ') →
          PathWords W tf pf fp σ' es kfps hdr ⟨patchT (instOf W tf pf fp hdr σ₀ es) p.1 σ', p.2⟩) := by
    intro σ₀
    rcases hwk : walk σ₀ tf.core.body with es | ⟨es, vs⟩ | _
    · exact ⟨(fun _ => 0, fun _ => (0, 0)), fun _ _ h => nomatch h⟩
    · by_cases hpre : (∀ q ∈ addrs es, σ₀ q.1 = ofK (addressOfIndex (fp + (cellP pf.locs q.2).getD 0)))
          ∧ ∃ rd, (instOf W tf pf fp hdr σ₀ es).Rd rd
      · obtain ⟨Ψ, kh, h⟩ :=
          hWW σ₀ es vs hwk hpre.1 hpre.2
        refine ⟨(Ψ, kh), fun es' vs' h' _ _ => ?_⟩
        simp only [Out.ret.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact h
      · refine ⟨(fun _ => 0, fun _ => (0, 0)), fun es' vs' h' ha hr => ?_⟩
        simp only [Out.ret.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact absurd ⟨ha, hr⟩ hpre
    · exact ⟨(fun _ => 0, fun _ => (0, 0)), fun _ _ h => nomatch h⟩
  let pick : Val → (ℕ → E) × (ℕ → E × E) := fun σ₀ => Classical.choose (hX σ₀)
  refine ⟨fun σ => ⟨patchT (instOf W tf pf fp hdr σ []) (pick (zeroTmps T σ)).1 σ,
    (pick (zeroTmps T σ)).2⟩, ?_, ?_⟩
  · intro σ σ' hσ
    have hz : zeroTmps T σ' = zeroTmps T σ := zeroTmps_congr hσ
    refine ⟨fun n hn => ?_, by simp only [hz]⟩
    have hnt : ¬ (instOf W tf pf fp hdr σ' []).tc n := fun ⟨t, ht, hc'⟩ => hn t ht hc'
    have hnt' : ¬ (instOf W tf pf fp hdr σ []).tc n := fun ⟨t, ht, hc'⟩ => hn t ht hc'
    simp [patchT, hnt, hnt', hz]
  · intro σ es vs hw ha
    set σ₀ := zeroTmps T σ with hσ₀
    have hwi := walk_within (σ := σ) tf.core.body
    rw [hw] at hwi
    have huse : ∀ e ∈ es, ∀ v ∈ e.uses, σ v = σ₀ v := fun e he v hv =>
      (zeroTmps_off fun ht => (hfresh.2 v ht).1 (hwi.1 e he v hv)).symm
    have hw₀ : walk σ₀ tf.core.body = .ret es vs := by
      rw [← hw]
      exact walk_congr tf.core.body fun v hv => zeroTmps_off fun ht => (hfresh.2 v ht).1 hv
    have ha₀ : ∀ q ∈ addrs es, σ₀ q.1 = ofK (addressOfIndex (fp + (cellP pf.locs q.2).getD 0)) := by
      intro q hq
      rw [← ha q hq]
      obtain ⟨e, he, hq'⟩ : ∃ e ∈ es, Ev.addr? e = some q := by
        simpa [addrs, List.mem_filterMap] using hq
      have hu : q.1 ∈ e.uses := by
        match e, hq' with
        | .atom (.frameAddr p (r :: rs)), hq' =>
          simp only [Ev.addr?, Option.some.injEq] at hq'
          subst hq'
          simp [Ev.uses, atomUses]
      exact (huse e he q.1 hu).symm
    have hSame : (instOf W tf pf fp hdr σ₀ es).Same σ := fun v hv => by
      have hv' : v ∉ T := hv
      show σ v = zeroTmps T σ₀ v
      rw [hσ₀, zeroTmps_zeroTmps, zeroTmps_off hv']
    have hRd : ∀ rd : Reader, (∀ e ∈ es, e.Holds rd σ) → (instOf W tf pf fp hdr σ₀ es).Rd rd :=
      fun rd hrd e he => by
        show evNT rd (zeroTmps T σ₀) e
        rw [hσ₀, zeroTmps_zeroTmps]
        exact evNT_of_holds (huse e he) (hrd e he)
    have hp := Classical.choose_spec (hX σ₀)
    refine ⟨fun rd hrd => (hp es vs hw₀ ha₀ ⟨rd, hRd rd hrd⟩ σ hSame).1 rd hrd,
      fun hl htl hhk ⟨rd, hrd⟩ =>
        (hp es vs hw₀ ha₀ ⟨rd, hRd rd hrd⟩ σ hSame).2 hl htl hhk ⟨rd, hrd⟩⟩

/-! ## The initial state -/

section Init

variable {e : Env} {I : Inst}

theorem tmpSet_ok : ∀ (ts : List V) (W W1 : ℕ), tmpSet e ts W = some W1 →
    (∀ t ∈ ts, ∃ c, cellV e t = some c ∧ 2 ≤ c ∧ c < e.size ∧ W1.testBit c = true) ∧
      ∀ n, W.testBit n = true → W1.testBit n = true
  | [], W, W1, h => by cases h; exact ⟨fun _ h => (nomatch h), fun _ h => h⟩
  | t :: ts, W, W1, h => by
    unfold tmpSet at h
    split at h
    · next c hc =>
      rw [Bool.cond_eq_ite] at h
      split at h
      · next hb =>
        rw [Bool.and_eq_true] at hb
        obtain ⟨h1, h2⟩ := tmpSet_ok ts _ _ h
        refine ⟨fun x hx => ?_, fun n hn => h2 n (by rw [testBit_set, hn]; rfl)⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨c, hc, Nat.le_of_ble_eq_true hb.1, Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
            (Nat.le_of_ble_eq_true hb.2),
            h2 c (by rw [testBit_set]; simp)⟩
        · exact h1 x hx
      · cases h
    · cases h

theorem cellP_loc {locs : VMap Loc} {v : V} {n : ℕ} (h : cellP locs v = some n) : locs[v]? = some (.cell n) := by
  unfold cellP at h
  split at h
  · next hl => cases h; exact hl
  · cases h

theorem cellP_of (hE : EnvOK e I) {v : V} {n : ℕ} (h : cellV e v = some n) : cellP I.locs v = some n := by
  unfold cellP; rw [cellV_loc hE h]

/-- Nothing is fixed before the parameters; the temporaries' cells are taken. -/
theorem init_inv (hE : EnvOK e I) {W : ℕ} (h : tmpSet e I.tmps 3 = some W) : Inv I ⟨W, 0, 0, {}, {}⟩ fun _ => none := by
  obtain ⟨h1, h2⟩ := tmpSet_ok _ _ _ h
  refine ⟨fun _ _ h => (nomatch h), fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, fun n x hx => ?_, fun n x hx => ?_⟩
  · rcases hn with hn | ⟨t, ht, hc⟩
    · refine h2 n ?_
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · rfl
      · rfl
    · obtain ⟨c, a1, -, -, a4⟩ := h1 t ht
      rw [cellP_of hE a1] at hc
      cases hc
      exact a4
  · have hn1 : (0 : ℕ).testBit n = true := hn
    rw [Nat.zero_testBit] at hn1; cases hn1
  · have hn1 : (0 : ℕ).testBit n = true := hn
    rw [Nat.zero_testBit] at hn1; cases hn1
  · have hx1 : ({} : NMap Def).get? n = some x := hx
    simp at hx1
  · have hx1 : ({} : NMap (List (ℕ × ℕ))).get? n = some x := hx
    simp at hx1

/-- The parameters, in the argument cells. -/
theorem initP_ok (hE : EnvOK e I) : ∀ (vs : List V) (c : ℕ) (st st1 : CSt) (Φ : PF), Inv I st Φ →
    initP e vs c st = some st1 → ∃ Φ1, Le Φ Φ1 ∧ Inv I st1 Φ1 ∧ ∀ v ∈ vs, Good I Φ1 v
  | [], _, st, _, Φ, h, hi => by cases hi; exact ⟨Φ, Le.refl _, h, fun _ h => nomatch h⟩
  | v :: vs, c, st, st1, Φ, h, hi => by
    unfold initP at hi
    split at hi
    · next n hn =>
      rw [Bool.cond_eq_ite] at hi
      split at hi
      · next hb =>
        simp only [Bool.and_eq_true, Nat.beq_eq] at hb
        obtain ⟨rfl, hc, hf⟩ := hb
        obtain ⟨Φ1, a1, a2, a3⟩ := h.wr hE hf (I.σ v)
        have hg : Good I Φ1 v := .of_cell (cellV_loc hE hn) a3
        obtain ⟨Φ2, b1, b2, b3⟩ := initP_ok hE vs _ _ _ Φ1 (a2.know hc hg) hi
        exact ⟨Φ2, a1.trans b1, b2, fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hg.mono b1) (b3 w)⟩
      · cases hi
    · cases hi

/-- A registered loop helper's own pointer. -/
theorem initSelf_ok (hE : EnvOK e I) {st st1 : CSt} {Φ : PF} (h : Inv I st Φ) (hi : initSelf e st = some st1) :
    ∃ Φ1, Le Φ Φ1 ∧ Inv I st1 Φ1 ∧ (e.reg e.id = true → Φ1 (2 + e.nargs) = some I.fpw) := by
  unfold initSelf at hi
  rw [Bool.cond_eq_ite] at hi
  split at hi
  · rw [Bool.cond_eq_ite] at hi
    split at hi
    · next hf =>
      cases hi
      obtain ⟨Φ1, a1, a2, a3⟩ := h.wr hE hf I.fpw
      exact ⟨Φ1, a1, a2.df (x := .fpw) a3, fun _ => a3⟩
    · cases hi
  · next hr => cases hi; exact ⟨Φ, Le.refl _, h, fun h => absurd h hr⟩

theorem allB_iff {α : Type} (p : α → Bool) : ∀ l : List α, allB p l = true ↔ ∀ a ∈ l, p a = true
  | [] => by simp [allB]
  | a :: as => by simp [allB, allB_iff p as]

theorem belowB_ok {size : ℕ} {ops : List LOp} (h : belowB size ops = true) : OpsBelow size ops := fun o ho c hc => by
  have := (allB_iff _ _).mp ((allB_iff _ _).mp h o ho) c hc
  exact Nat.le_of_ble_eq_true this

end Init

/-! ## The function -/

/-- **What the frame side takes of the emitted program around the function**: its jump table slots, the sizes of the
code and of a registered loop helper's frame. Nothing of how the cells were chosen. -/
structure Emitted {κ₀ : ℕ} (W : World κ₀) (tf : TracedFn) (pf : Placed) : Prop where
  /-- The jump table slots of the function's `match`es hold its arms' positions. -/
  fills : Compiler.FillsIn W.slots (blockFills tf.core.id pf.fn.body 0)
  /-- The entries are exponents the immediates hold. -/
  entLt : ∀ g, W.ent g < u128Bound
  /-- So are the function's own positions. -/
  codeLt : W.ent tf.core.id + blockSize pf.fn.body < u128Bound
  /-- The sentinel `main` jumps to is an address. -/
  sentinelLt : W.layout.sentinel < u128Bound
  /-- A registered loop helper's frame size in the layout is its placement's. -/
  loopFrame : registered (loopTable W.p) tf.core.id →
    (World.cplSite W tf.core.id).frame = pf.fn.frameSize ∧ pf.fn.frameSize < u128Bound
  /-- A registered loop helper has a loop helper's name. -/
  loopName : registered (loopTable W.p) tf.core.id → isLoopName tf.name = true

/-- `checkC`'s result, in parts. -/
theorem checkC_parts {G : Given} {fn : Core.Fn} {pf : PFn}
    (h : checkC G fn pf = true) : 2 ≤ pf.frameSize ∧ OpsBelow pf.frameSize (blockOps pf.body 0) ∧
    ∃ W st st1, tmpSet (envOf G fn pf) (Stmt.tmpsList fn.body) 3 = some W ∧
      initP (envOf G fn pf) fn.params 2 ⟨W, 0, 0, {}, {}⟩ = some st ∧ initSelf (envOf G fn pf) st = some st1 ∧
      ckL (envOf G fn pf) fn.body st1 pf.body = some .ret := by
  unfold checkC at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, -, h3⟩ := h
  refine ⟨Nat.le_of_ble_eq_true h1, belowB_ok h2, ?_⟩
  split at h3
  · next W hW =>
    split at h3
    · next st hst =>
      split at h3
      · next st1 hst1 =>
        split at h3
        · next hr => exact ⟨W, st, st1, hW, hst, hst1, hr⟩
        · cases h3
      · cases h3
    · cases h3
  · cases h3

section Function

/-- **What `checkC` is given of a function is right**: places of its placed function, registered loop helpers of the
loop table (the function itself, if it is one), shared tables of the program and constant parameters of the function. -/
structure GivenOk (loops : Loops) (tables : Tables) (tf : TracedFn) (pf : Placed) (G : Given) : Prop where
  places : ∀ v l, G.P v = some l → pf.locs[v]? = some l
  reg : ∀ f, G.reg f = true → (loops[f]?).any (·.registered) = true
  self : (loops[tf.core.id]?).any (·.registered) = true → G.reg tf.core.id = true
  shared : ∀ p ∈ G.shared, p ∈ tables.shared
  consts : ∀ x ∈ G.kcs, x ∈ (constsOf loops tf.core.id).map fun y => (y.1, limbsOf y.2)

variable {κ₀ : ℕ} {W : World κ₀} {tf : TracedFn} {pf : Placed} {G : Given} {tables : Tables}

theorem Emitted.ok (hEm : Emitted W tf pf) (hta : TmpsApart tf pf) {fp : ℕ} {hdr : E × E} {σ : Val} {es : List Ev}
    (kfps : List ℕ) (hrd : ∃ rd, (instOf W tf pf fp hdr σ es).Rd rd) : (instK W tf pf fp hdr σ es kfps).Ok where
  rd := hrd
  kconst := fun _ _ _ => rfl
  ksize := fun hreg => by
    obtain ⟨hfr, hlt⟩ := hEm.loopFrame hreg
    have hp : W.layout.PowOk := layout_gpow _ _
    show OffsetInstruction.immediateWord (W.layout.pow (World.cplSite W tf.core.id).frame) 0 0 =
      ofK (addressOfIndex pf.fn.frameSize)
    rw [hfr]
    exact Layout.immediateWord_pow hp hlt
  tsep := instOf_tsep (W := W) (fp := fp) (hdr := hdr) (σ := σ) (es := es) hta
  tops := instOf_tops (W := W) (fp := fp) (hdr := hdr) (σ := σ) (es := es) hta
  kend := by
    have hp : W.layout.PowOk := layout_gpow _ _
    show IsInK (OffsetInstruction.immediateWord (W.layout.pow W.layout.sentinel) 0 0)
    rw [Layout.immediateWord_pow hp hEm.sentinelLt]
    exact (isInK_iff _).mpr ⟨_, rfl⟩
  hsh := hta.noShift0

/-- The words of the function's positions. -/
theorem Emitted.tgt (hEm : Emitted W tf pf) {q : ℕ} (hq : q ≤ blockSize pf.fn.body) :
    OffsetInstruction.immediateWord (W.layout.pow (W.layout.entry.getD tf.core.id 0 + q)) 0 0 =
      (World.cplSite W tf.core.id).tgt q := by
  have hp : W.layout.PowOk := layout_gpow _ _
  have h1 := hEm.codeLt
  have hlt : W.ent tf.core.id + q < u128Bound := by omega
  exact Layout.immediateWord_pow hp hlt

theorem Emitted.fillsIn (hEm : Emitted W tf pf) {fp : ℕ} {hdr : E × E} {es : List Ev} {kfps : List ℕ} {I : Inst} :
    Complete.FillsIn (World.cplSite W tf.core.id) (agK W tf pf fp hdr es kfps I) 0 pf.fn.body := by
  refine FillsIn.of_name tf.core.id fun k i hm σ' Ψ kh κ L hA => ?_
  have hi : i ≤ blockSize pf.fn.body := by have := blockFills_lt _ _ 0 k i hm; omega
  have hsw : SlotWord W.layout (KVal.at tf.core.id i) = some ((World.cplSite W tf.core.id).tgt i) := by
    simp only [SlotWord]
    exact congrArg some (hEm.tgt hi)
  exact hA.2.2.2.2 _ _ _ (hEm.fills _ hm) hsw

/-- The site of the walk. -/
theorem site_ok (hEm : Emitted W tf pf) (hta : TmpsApart tf pf) (hG : GivenOk (loopTable W.p) tables tf pf G)
    (hsh : SharedIn W.slots tables) (hck : checkC G tf.core pf.fn = true) {fp : ℕ} (hfp : tf.core.id = 1 → fp = 0)
    {hdr : E × E} {σ : Val} {es : List Ev} {vs : List V} (kfps : List ℕ)
    (hw : walk σ tf.core.body = .ret es vs)
    (hadr : ∀ q ∈ addrs es, σ q.1 = ofK (addressOfIndex (fp + (cellP pf.locs q.2).getD 0)))
    (hrd : ∃ rd, (instOf W tf pf fp hdr σ es).Rd rd) :
    SiteOK (World.cplSite W tf.core.id) (agK W tf pf fp hdr es kfps (instK W tf pf fp hdr σ es kfps)) (calls es)
      (ctxOf (loopTable W.p) (sigTable W.p) tf) (envOf G tf.core pf.fn) (instK W tf pf fp hdr σ es kfps) := by
  obtain ⟨h2, hbelow, T, -, -, hT, -⟩ := checkC_parts hck
  have hE : EnvOK (envOf G tf.core pf.fn) (instK W tf pf fp hdr σ es kfps) := ⟨hG.places, rfl, h2, hfp⟩
  have hin : ∀ v ∈ Stmt.tmpsList tf.core.body, ∀ n, cellP pf.locs v = some n → 2 ≤ n := fun v hv n hn => by
    obtain ⟨c, a1, a2, -⟩ := (tmpSet_ok _ _ _ hT).1 v hv
    have := cellP_of hE a1
    rw [show (instK W tf pf fp hdr σ es kfps).locs = pf.locs from rfl, hn] at this
    cases this
    exact a2
  have hOk := hEm.ok hta (fp := fp) (hdr := hdr) (σ := σ) (es := es) [] hrd
  refine
  { toEnvOK := hE, kconst := (fun _ _ _ => rfl), rd := hrd, hRd := (fun _ h => h), haddr := (fun q hq => ?_),
    hok := ?_, hI := hEm.ok hta kfps hrd,
    hAg := agOwn_K, hKid := agKids_K, hkw := (fun _ => rfl), hent := (fun g => ?_), hlocB := (fun q hq => ?_),
    hreg := hG.reg, hid := rfl, hmain := rfl,
    hframe := (fun h => ⟨(hEm.loopFrame (hG.reg _ h)).1, hG.reg _ h⟩),
    hkcs := (fun x hx => let ⟨y, hy, e⟩ := List.mem_map.mp (hG.consts x hx); ⟨y, hy, e.symm⟩),
    hshared := (fun p hp σ' Ψ kh κ L hA j hj => ?_) }
  · have hwi := walk_within (σ := σ) tf.core.body
    rw [hw] at hwi
    obtain ⟨ev, he, hq1⟩ : ∃ ev ∈ es, Ev.addr? ev = some q := List.mem_filterMap.mp hq
    have hu : q.1 ∈ ev.uses := by
      match ev, hq1 with
      | .atom (.frameAddr p (r :: rs)), hq1 =>
        simp only [Ev.addr?, Option.some.injEq] at hq1
        subst hq1
        simp [Ev.uses, atomUses]
    refine (zeroTmps_off fun ht => ?_).trans (hadr q hq)
    exact (hta.fresh.2 _ ht).1 (hwi.1 ev he _ hu)
  · exact opOK_check kfps hOk hta hw hbelow hin (instOf_tptr hta) hta.inj
  · have hp : W.layout.PowOk := layout_gpow _ _
    exact Layout.immediateWord_pow hp (hEm.entLt g)
  · have hlen : (instK W tf pf fp hdr σ es kfps).ops.length = blockSize pf.fn.body := blockOps_length _ _
    exact hEm.tgt (hlen ▸ hq)
  · have hp1 : W.layout.PowOk := layout_gpow _ _
    refine hA.2.2.2.2 _ _ _ (hsh p (hG.shared p hp) j hj) ?_
    simp only [SlotWord]
    exact congrArg some (Layout.immediateWord_pow hp1 (hEm.entLt _))

/-- **An accepted function's walk**: the frame words, from `checkC` alone. -/
theorem walkWords_of_check (hEm : Emitted W tf pf) (hta : TmpsApart tf pf)
    (hG : GivenOk (loopTable W.p) tables tf pf G) (hsh : SharedIn W.slots tables)
    (hck : checkC G tf.core pf.fn = true) {fp : ℕ} (hfp : tf.core.id = 1 → fp = 0) (kfps : List ℕ) (hdr : E × E) :
    WalkWords W tf pf fp kfps hdr := by
  intro σ es vs hw hadr hrd
  have hS := site_ok hEm hta hG hsh hck hfp kfps hw hadr hrd
  have hE := hS.toEnvOK
  have hfresh := hta.fresh
  set I := instK W tf pf fp hdr σ es kfps with hI
  obtain ⟨-, -, T, st, st1, hT, hin, hself, hwk⟩ := checkC_parts hck
  have i0 := init_inv (I := I) hE hT
  obtain ⟨Φ1, l1, i1, g1⟩ := initP_ok hE _ _ _ _ _ i0 hin
  obtain ⟨Φ2, l2, i2, g2⟩ := initSelf_ok hE i1 hself
  have hwI : walk I.σ tf.core.body = .ret es vs := by
    show walk (zeroTmps (Stmt.tmpsList tf.core.body) σ) tf.core.body = _
    rw [← hw]
    exact walk_congr _ fun v hv => zeroTmps_off fun ht => (hfresh.2 v ht).1 hv
  have hpost := blockOK hS tf.core.body st1 pf.fn.body .ret Φ2 [] 0 0 hwk i2 (by
    rw [hwI]
    exact ⟨fun v hv ht => (hfresh.2 v ht).1 hv, fun _ h => h, by simp, fun _ h => h, fun j _ => by simp [outEs],
      fun i hi => by
        show (blockOps pf.fn.body 0)[0 + i]? = _
        rw [Nat.zero_add, List.getElem?_eq_getElem hi], hEm.fillsIn⟩)
  rw [hwI] at hpost
  obtain ⟨Φ3, l3, ⟨hs, hlen, hhs, hW⟩, g3, -, -, hbd⟩ := hpost.whole rfl (by simp)
  have hΨ : Ext Φ3 fun n => (Φ3 n).getD 0 := fun n w hn => by simp [hn]
  refine ⟨fun n => (Φ3 n).getD 0, fun i => hs.getD i (0, 0), fun σ' hσ => ⟨fun _ _ => ?_, ?_⟩⟩
  · -- the clauses
    have hwi := walk_within (σ := σ) tf.core.body
    rw [hw] at hwi
    have hSv : ∀ v, v ∉ Stmt.tmpsList tf.core.body → σ' v = I.σ v := fun v hv => hσ v hv
    have hsels : pathSels σ' tf.core.body = pathSels I.σ tf.core.body :=
      pathSels_congr _ fun v hv => hSv v fun ht => (hfresh.2 v ht).1 hv
    have hword : ∀ n w, Φ3 n = some w → 2 ≤ n ∧ n < pf.fn.frameSize ∧
        patchT I (fun n => (Φ3 n).getD 0) σ' n = w := fun n w h2 => by
      obtain ⟨b1, b2, b3⟩ := hbd n _ h2
      exact ⟨b1, b2, by simp [patchT, b3, h2]⟩
    have htmp : ∀ t ∈ Stmt.tmpsList tf.core.body, ∀ n, cellP pf.locs t = some n → 2 ≤ n ∧ n < pf.fn.frameSize ∧
        patchT I (fun n => (Φ3 n).getD 0) σ' n = σ' t := fun t ht n hn => by
      obtain ⟨c, a1, a2, a3, -⟩ := (tmpSet_ok _ _ _ hT).1 t ht
      have hc := cellP_of hE a1
      rw [show I.locs = pf.locs from rfl, hn] at hc
      cases hc
      have htc : I.tc n := ⟨t, ht, hn⟩
      have hch := Classical.choose_spec htc
      have heq : Classical.choose htc = t := hta.inj _ hch.1 t ht n hch.2 hn
      exact ⟨a2, a3, by simp [patchT, htc, heq]⟩
    have hread : ∀ v ∈ readsP tf.core.params tf.core.body σ' es vs, v ∈ Stmt.tmpsList tf.core.body ∨
        (v ∉ Stmt.tmpsList tf.core.body ∧ Good I Φ3 v) := by
      intro v hv
      simp only [readsP, List.mem_append, List.mem_flatMap] at hv
      rcases hv with (((hv | ⟨ev, he, hv⟩) | hv) | ⟨ev, he, hv⟩) | hv
      · exact Or.inr ⟨fun ht => (hfresh.2 v ht).2 hv, ((g1 v hv).mono l2).mono l3⟩
      · exact Or.inr ⟨fun ht => (hfresh.2 v ht).1 (hwi.1 ev he v hv), g3 v (by
          simp only [pathVals, outEs, List.mem_append, List.mem_flatMap]
          exact Or.inl (Or.inl ⟨ev, he, hv⟩))⟩
      · exact Or.inr ⟨fun ht => (hfresh.2 v ht).1 (hwi.2.2 v hv), g3 v (by
          simp only [pathVals, retVals, List.mem_append]
          exact Or.inl (Or.inr hv))⟩
      · exact Or.inl (hwi.2.1.subset (List.mem_flatMap.mpr ⟨ev, he, hv⟩))
      · rw [hsels] at hv
        exact Or.inr ⟨fun ht => (hfresh.2 v ht).1 (pathSels_sub _ v hv), g3 v (by
          simp only [pathVals, List.mem_append]
          exact Or.inr hv)⟩
    refine ⟨fun v hv n hn => ?_, fun v hv n x hl => ?_, fun _ t ht n hn => htmp t ht n hn, fun hr => ?_,
      fun i c hc hk => ?_, fun i c hc hf => ?_⟩
    · rcases hread v hv with ht | ⟨ht, hg⟩
      · exact htmp v ht n hn
      · rw [hSv v ht]
        exact hword n _ (hg.held (l := .cell n) (cellP_loc hn))
    · rcases hread v hv with ht | ⟨ht, hg⟩
      · obtain ⟨m, hm⟩ := hta.cell ht
        unfold cellP at hm
        rw [hl] at hm
        cases hm
      · obtain ⟨w, h1, h2⟩ := hg.held hl
        rw [hSv v ht, h2]
        exact congrArg (· * _) (hword n w h1).2.2.symm
    · have hg := l3 _ _ (g2 (hG.self hr))
      have hnt := (hbd _ _ hg).2.2
      have hg1 : Φ3 (2 + tf.core.params.length) = some (ofK (addressOfIndex fp)) := hg
      show patchT I (fun n => (Φ3 n).getD 0) σ' (2 + tf.core.params.length) = _
      have hnt1 : ¬ I.tc (2 + tf.core.params.length) := hnt
      simp [patchT, hnt1, hg1]
    · have hi : i < hs.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hc).1
      show IsInK (hs.getD i (0, 0)).1 ∧ IsInK (hs.getD i (0, 0)).2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hhs.1 (fun hm => hk (by simpa [ctxOf] using hm)) _ (List.getElem_mem hi)
    · have hi : i < hs.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hc).1
      show hs.getD i (0, 0) = hdr
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hhs.2 i hi c hc (by simpa [ctxOf] using hf)
  · -- the path's words
    intro hl htl hhk _
    have hprem : PremW I (ctxOf (loopTable W.p) (sigTable W.p) tf) :=
      ⟨fun hm => hhk (by simpa [ctxOf] using hm), fun hreg kfp hk => htl (hEm.loopName hreg) kfp hk⟩
    have hks : KsAt (calls es) kfps (fun i => hs.getD i (0, 0)) 0 (calls (outEs (.ret es vs))) hs
        ((List.range kfps.length).zip kfps) := by
      refine ⟨hlen, fun j hj => ⟨?_, by simp [outEs], by simp⟩⟩
      have hj' : j < kfps.length := by rw [hl]; simpa [outEs] using hj
      refine ⟨kfps[j], ?_, by simp [hj']⟩
      rw [List.getElem?_eq_getElem (by simp [hj'])]
      simp
    have hk : OutK (.ret es vs) [] (fun _ _ => False)
        (if (ctxOf (loopTable W.p) (sigTable W.p) tf).isMain then tf.core.id = 1
          else tf.core.id ≠ 1) ((List.range kfps.length).zip kfps) := by
      by_cases h : tf.core.id = 1 <;> simp [OutK, ctxOf, h]
    have hkl : KLast I (.ret es vs) 0 := by
      intro es' vs' he
      simp only [Out.ret.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      show 0 + _ = kfps.length
      rw [Nat.zero_add]
      exact hl.symm
    unfold PathWords
    rw [wL_eq_wLc]
    exact hW hprem hkl _ hΨ σ' hσ _ _ _ _ _ _ _ (fun _ h => h) (by rw [List.append_nil]) hks hk

/-- The path's words give the instructions' meaning. -/
theorem pathRun_one {fp : ℕ} {σ : Val} {es : List Ev} {kfps : List ℕ} {hdr : E × E} {FS : FrameSpec}
    (hw : PathWords W tf pf fp σ es kfps hdr FS) {κ : ℕ} (L : MemoryImage κ) (ck : List (Opcode → ℕ))
    (hok : FrameOK L (loopTable W.p) tf pf.fn.frameSize fp FS σ es kfps hdr) (hev : ∀ e ∈ es, e.Holds L.read σ)
    (hjt : JTHolds L W.layout W.slots) (hkr : World.KidsRunP (World.withL W L) σ es kfps ck) :
    World.CplBody (World.withL W L) tf pf fp σ (kfps.zip ck) := by
  have hlen : ck.length = kfps.length := hkr.1.trans hok.len.symm
  have hA : AgOf W tf fp σ es kfps hdr FS pf.fn.frameSize κ L := by
    refine ⟨fun n hn => ?_, hok, fun i c kfp h1 h2 h3 => (hkr.2 i c kfp h1 h2 h3).2, hev, hjt⟩
    rcases n with _ | _ | n
    · simpa [fwd] using hok.hdr0
    · simpa [fwd] using hok.hdr1
    · simpa [fwd] using hok.own (n + 2) (by omega) hn
  have hx : RunCtx (World.withL W L).prog (World.cplSite W tf.core.id) L fp hdr FS
      (AgOf W tf fp σ es kfps hdr FS pf.fn.frameSize) (calls es) (KRof kfps ck) := by
    refine ⟨hA, retRegs_of hok.hdr0 hok.hdr1, ?_⟩
    rintro i kfp ks kids ⟨m, hks, rfl⟩
    have hm : m < ((List.range kfps.length).zip kfps).length := by
      by_contra hc
      rw [List.drop_eq_nil_of_le (by omega)] at hks
      exact List.cons_ne_nil _ _ hks
    have hm' : m < kfps.length := by simpa using hm
    rw [List.drop_eq_getElem_cons hm] at hks
    simp only [List.getElem_zip, List.getElem_range, List.cons.injEq, Prod.mk.injEq] at hks
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hks
    have hz : i < (kfps.zip ck).length := by simp [hlen, hm']
    obtain ⟨c, hc⟩ : ∃ c, (calls es)[i]? = some c :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hok.len]; exact hm')⟩
    have hkf : kfps[i]? = some kfps[i] := List.getElem?_eq_getElem hm'
    obtain ⟨hk0, hk1, -, -⟩ := hok.kid i c _ hc hkf
    refine ⟨ck[i]'(by omega), _, ?_, ⟨i + 1, rfl, rfl⟩, retRegs_of hk0 hk1,
      fun callee ⟨c', hc', hf, ht⟩ => ?_⟩
    · rw [List.drop_eq_getElem_cons hz]
      simp
    obtain ⟨⟨r, hr⟩, -⟩ := hkr.2 i c' _ hc' hkf ht
    subst hf
    have e : ck.getD i 0 = ck[i]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < ck.length by omega)]
    rw [e] at hr
    exact ⟨r, hr⟩
  exact block_w hx pf.fn.body tf.core.body 0 _ _ _ _ _ _ _ _ ⟨0, rfl, rfl⟩ (fun _ _ _ h => h)
    (fun _ _ _ _ _ h => h) hw

/-- **An accepted function's frame is consistent**: the run side reads the body's meaning (`CplBody`) off it. -/
theorem consistent_of_check (hEm : Emitted W tf pf) (hta : TmpsApart tf pf)
    (hG : GivenOk (loopTable W.p) tables tf pf G) (hsh : SharedIn W.slots tables)
    (hck : checkC G tf.core pf.fn = true) (fp : ℕ) (hfp : tf.core.id = 1 → fp = 0) (kfps : List ℕ) (hdr : E × E) :
    ∃ FS, FSOk W tf pf fp kfps hdr FS := by
  obtain ⟨FS, hcg, h⟩ := family_of_walk W tf pf hta fp kfps hdr (walkWords_of_check hEm hta hG hsh hck hfp kfps hdr)
  exact ⟨FS, hcg, fun σ es vs hw ha => ⟨(h σ es vs hw ha).1, fun L ck hok hev hjt hk =>
    pathRun_one ((h σ es vs hw ha).2 hok.len hok.tail hok.hdrK ⟨L.read, hev⟩) L ck hok hev hjt hk⟩⟩

/-- **A compiled program has its placed functions** (`Emitted`). -/
theorem emitted_of_placedAs (hc : W.Compiled) (htf : tf ∈ W.p) (hpl : World.PlacedAs W tf pf) : Emitted W tf pf := by
  obtain ⟨pre, post, f, hat⟩ := fnAt_of_placedAs hc htf hpl
  obtain ⟨hent, hfit, hsize⟩ := hat.entry hc
  have h30 := W.logSize_le
  refine ⟨hat.fills, fun g => ?_, ?_, ?_, fun hreg => ⟨frame_of_loopH hc htf hpl hreg, ?_⟩,
    fun hreg => isLoopName_of_registered hc.nodup htf hreg⟩
  · have := World.ent_lt hc g
    unfold u128Bound; omega
  · unfold u128Bound; omega
  · have h2 := hc.size
    rw [assemble_def, assembleAt_size] at h2
    rw [World.layout, layoutOf, layout_sentinel, h2]
    unfold u128Bound; omega
  · have := (hc.fn tf htf pf hpl).frameLt
    unfold u128Bound; omega

end Function

end
end LeanVM.Compiler.CheckC
