/-
  LeanVM.Guest.Emit.Cpl.Atom

  An atom's emitted code runs on the honest frame.
-/

module

public import LeanVM.Guest.Emit.Cpl.Seg
import LeanVM.Guest.CheckSound
import LeanVM.Parameters.Field
import LeanVM.Guest.TrieFacts
import LeanVM.Core.Value.Tower

/-!
# Atoms

`seg_atom`: on a frame where each value the atom names holds its word at its cell (`hv`, for the
values `CplK`'s `atomOk` places in the frame), each range check temporary too (`ht`), the
atom's relation holds (`Atom.Holds`) and a frame address is its run's (`ha`), the atom's emitted
code is a segment of the run. Its filed facts and frame addresses keep the scope's claims.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.B2C LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Emit.CplK

@[expose] public section

section

variable {κ : ℕ} {X : Ctx} {L : MemoryImage κ} {fp : ℕ} {E : List EInstr} {code : List OffsetInstruction}

theorem sfx_of {st st' fin : St} (h : Grows st st') (hg : Grows st' fin) (hfin : Sfx E fin) : Sfx E st :=
  Sfx.of_grows h (Sfx.of_grows hg hfin)

theorem rd_add (fp o : ℕ) : L.read (addressOfIndex fp * addressOfIndex o) = L.read (addressOfIndex (fp + o)) := by
  rw [gmul]

/-- The words of an atom's frame: the values and temporaries at their cells, the relation, a frame
address its run's. -/
structure AtomEnv (cl : V → ℕ) (q : Q) (σ : Val) (a : Core.Atom) : Prop where
  hv : ∀ v ∈ atomUses a, vOk cl q v = true → L.read (addressOfIndex fp * addressOfIndex (cl v)) = some (σ v)
  ht : ∀ t ∈ atomTmps a, inF q (cl t) = true →
    L.read (addressOfIndex fp * addressOfIndex (cl t)) = some (σ t)
  rel : a.Holds L.read σ
  addr : ∀ p r rs, a = .frameAddr p (r :: rs) → σ p = ofK (addressOfIndex (fp + cl r))

theorem vsOk_mem {cl : V → ℕ} {q : Q} {vs : List V} (h : vsOk cl q vs = true) {v : V} (hv : v ∈ vs) :
    vOk cl q v = true := by
  induction vs with
  | nil => cases hv
  | cons w ws ih =>
      simp only [CplK.vsOk, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h.1
      · exact ih h.2 hv

theorem noJump_set {o : ℕ} {k : Imm} : ∀ a b c, EInstr.set o k ≠ .jump a b c := by intro _ _ _ h; cases h
theorem noJump_xor {x y z : ℕ} : ∀ a b c, EInstr.xor x y z ≠ .jump a b c := by intro _ _ _ h; cases h
theorem noJump_mul {x y z : ℕ} : ∀ a b c, EInstr.mul x y z ≠ .jump a b c := by intro _ _ _ h; cases h
theorem noJump_deref {x y z : ℕ} {m : DerefMode} : ∀ a b c, EInstr.deref x y z m ≠ .jump a b c := by
  intro _ _ _ h; cases h

theorem seg_putArith (hc : CodeOk X E code) {u : Bool} {d : ℕ} {i : EInstr} {st : St}
    (hs : Sfx E (putArith u d i st)) (hj : ∀ a b c, i ≠ .jump a b c) (hi : ∀ o k, i ≠ .set o k)
    (he : ScOk X L fp st.sc → EHolds X L st.pc (addressOfIndex fp) i) : Seg X L fp st (putArith u d i st) 0 := by
  unfold putArith at hs ⊢
  cases hb : (bit st.must d && !idemNew st.sc d i) <;> simp only [hb, Bool.cond_true, Bool.cond_false] at hs ⊢
  · exact seg_fileUnless u (seg_put hc (Sfx.of_grows (keeps_fileUnless _ _ _ _).grows hs) hj he)
      fun _ o k h ↦ absurd h (hi o k)
  · exact seg_put hc hs hj he

theorem hintW_keeps (cl : V → ℕ) (h : Hint) (st : St) : Keeps st (hintWK cl h st) ∧ (hintWK cl h st).sc = st.sc := by
  have hd : ∀ (d : Dest) (st : St), Keeps st (destWK cl d st) ∧ (destWK cl d st).sc = st.sc := by
    intro d st
    cases d
    · exact ⟨keeps_freshL _ _, freshL_sc _ _⟩
    · exact ⟨Keeps.refl _, rfl⟩
  cases h <;> simp only [hintWK] <;>
    first | exact hd _ _ | exact ⟨keeps_freshL _ _, freshL_sc _ _⟩ | exact ⟨keeps_freshW _ _, freshW_sc _ _⟩

/-- A `JUMP` on a cell holding `0` falls through, its other cells in `K`. -/
theorem seg_jumpFall (hc : CodeOk X E code) {oc od of : ℕ} {st : St} (hs : Sfx E (put (.jump oc od of) st))
    (he : ScOk X L fp st.sc → ∃ d f, L.read (addressOfIndex fp * addressOfIndex oc) = some 0 ∧
      L.read (addressOfIndex fp * addressOfIndex od) = some d ∧ L.read (addressOfIndex fp * addressOfIndex of) = some f ∧
      IsInK d ∧ IsInK f) :
    Seg X L fp st (put (.jump oc od of) st) 0 := by
  intro hsc
  obtain ⟨hE, -⟩ := Sfx.of_put hs
  refine ⟨?_, hsc.put _⟩
  obtain ⟨d, f, h0, hd, hf, hdK, hfK⟩ := he hsc
  have r := runC_emittedJump (L := L) hc.lock hc.fetch hE (fp := addressOfIndex fp)
    (r := ⟨addressOfIndex (X.entry + st.pc + 1), addressOfIndex fp⟩)
    ⟨0, d, f, h0, hd, hf, by rw [← ofK_zero]; exact Value.ofK_isInK 0, hdK, hfK, by simp⟩
  unfold reg
  rw [put_pc, ← Nat.add_assoc]
  convert r using 1
  funext op
  rw [spanC_put, Pi.zero_apply, Nat.add_zero]

/-- The cell of a value of `vs` holds its word. -/
theorem read_cellsOfK {cl : V → ℕ} {σ : Val} {vs : List V}
    (hv : ∀ v ∈ vs, L.read (addressOfIndex fp * addressOfIndex (cl v)) = some (σ v)) {k : ℕ} (hk : k < vs.length) :
    L.read (addressOfIndex fp * addressOfIndex ((cellsOfK cl vs).getD k 0)) = some ((vs.map σ).getD k 0) := by
  simp only [cellsOfK, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
    Option.getD_some]
  exact hv _ (List.getElem_mem hk)

theorem mapM_eq_some_map {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (by simp), mapM_eq_some_map f g l fun x hx ↦ h x (by simp [hx])]
    rfl

/-- The cells `0` to `n - 1` read in order are `os`, each holding its word. -/
theorem mapM_range_getD {α : Type} (f : ℕ → Option α) (os : List α) (d : α)
    (h : ∀ k < os.length, f k = some (os.getD k d)) : (List.range os.length).mapM f = some os := by
  rw [mapM_eq_some_map f (fun k ↦ os.getD k d) _ fun k hk ↦ h k (List.mem_range.mp hk)]
  refine congrArg some (List.ext_getElem (by simp) fun i h1 h2 ↦ ?_)
  simp [List.getD_eq_getElem?_getD, h2]

/-- **A `KECCAK` on cells holding its words holds**: its read cells hold `ws`, its output run `os`, and
`ws` and `os` are in its relation (`Core.KeccakHolds`); a placed write reads its `placedCells` output cells. -/
theorem holds_keccak_of {pc m0 m1 m2 m3 t b8 cap out x0 x1 : ℕ} {f : KeccakFlags} {ws os : List Parameters.E}
    (hi : ∀ c < 17, L.read (addressOfIndex fp * addressOfIndex (keccakInOff m0 m1 m2 m3 t b8 cap x0 x1 c)) =
      some (ws.getD c 0))
    (hl : os.length = Core.keccakOutCount f)
    (ho : ∀ k < Core.keccakOutCount f, L.read (addressOfIndex fp * addressOfIndex (out + k)) = some (os.getD k 0))
    (h : Core.KeccakHolds f ws os) : Holds L pc (addressOfIndex fp) (.keccak m0 m1 m2 m3 t b8 cap out x0 x1 f) := by
  obtain ⟨input, hin, hw⟩ := h
  refine ⟨Core.cellsOf ws, fun c ↦ hi c.val c.isLt, input, hin, ?_⟩
  unfold KeccakWritesAt
  unfold Core.KeccakWrites at hw
  cases hp : f.place with
  | some c =>
    rw [hp] at hw
    refine ⟨os, ?_, hw⟩
    have hlp : os.length = placedCells c := by simpa [Core.keccakOutCount, KeccakFlagBits.written, hp] using hl
    rw [← hlp]
    exact mapM_range_getD _ os 0 fun k hk ↦ ho k (by rw [← hl]; exact hk)
  | none =>
    rw [hp] at hw
    intro c hc
    rw [ho c.val hc, hw c hc]

/-- **A `KECCAK`'s code runs**: on read and written cells holding their values, in its relation. -/
theorem seg_keccak (hc : CodeOk X E code) {fin : St} (hfin : Sfx E fin) (hnf : NoFail fin) {cl : V → ℕ}
    {σ : Val} {ins outs : List V} {f : KeccakFlags}
    (hvi : ∀ v ∈ ins, L.read (addressOfIndex fp * addressOfIndex (cl v)) = some (σ v))
    (hvo : ∀ v ∈ outs, L.read (addressOfIndex fp * addressOfIndex (cl v)) = some (σ v))
    (hrel : Core.KeccakHolds f (ins.map σ) (outs.map σ))
    {st : St} (hg : Grows (emitKeccak (cellsOfK cl ins) (cellsOfK cl outs) f st) fin) :
    Seg X L fp st (emitKeccak (cellsOfK cl ins) (cellsOfK cl outs) f st) 0 := by
  unfold emitKeccak at hg ⊢
  generalize hI : cellsOfK cl ins = I at hg ⊢
  generalize hO : cellsOfK cl outs = O at hg ⊢
  split at hg
  · rename_i m0 m1 m2 m3 t q1 q2 q3 b8 c q4 q5 q6 x0 q7 x1 q8 o os
    cases hb : (beqN [m0, m1, m2, m3, t, q1, q2, q3, b8, c, q4, q5, q6, x0, q7, x1, q8]
        (kIns m0 m1 m2 m3 t b8 c x0 x1) && beqN (o :: os) (kOuts o (Nat.succ os.length)) &&
        Nat.beq (Nat.succ os.length) (keccakCount f)) <;>
      simp only [hb, Bool.cond_false, Bool.cond_true] at hg ⊢
    · exact (push_fail_false hg hnf).elim
    · simp only [Bool.and_eq_true, beqN_eq, beq_iff_eq, kIns_eq, kOuts_eq] at hb
      obtain ⟨⟨hi, ho⟩, hn⟩ := hb
      have hn' : Nat.succ os.length = Core.keccakOutCount f := by
        rw [← keccakCount_eq]; exact Nat.eq_of_beq_eq_true hn
      have hlI : ins.length = 17 := by simpa [cellsOfK] using congrArg List.length hI
      have hlO : outs.length = Nat.succ os.length := by simpa [cellsOfK] using congrArg List.length hO
      refine seg_put hc (Sfx.of_grows hg hfin) (by intro _ _ _ h; cases h) fun _ ↦ ?_
      refine holds_keccak_of (pc := X.entry + st.pc) (fun k hk ↦ ?_) (by rw [List.length_map, hlO]; exact hn') (fun k hk ↦ ?_) hrel
      · have h1 := read_cellsOfK hvi (k := k) (by omega)
        rwa [hI, hi, keccakIns_getD _ _ _ _ _ _ _ _ _ hk] at h1
      · have h1 := read_cellsOfK hvo (k := k) (by omega)
        rwa [hO, ho, keccakOuts_getD _ _ (by omega)] at h1
  · exact (push_fail_false hg hnf).elim

/-- **An atom's code runs.** -/
theorem seg_atom (hc : CodeOk X E code) {fin : St} (hfin : Sfx E fin) (hnf : NoFail fin) (hm : X.main = true → fp = 0)
    {cl : V → ℕ} {q : Q} {σ : Val} {s : Site} {a : Core.Atom} (hpk : atomOk cl q s a = true)
    (env : AtomEnv (L := L) (fp := fp) cl q σ a) {st : St} (hg : Grows (emitAtomK X cl s a st) fin) :
    Seg X L fp st (emitAtomK X cl s a st) 0 := by
  cases a with
  | const d x =>
      simp only [emitAtomK, atConst] at hg ⊢
      cases hf : Nat.beq s.form 1 <;> simp only [hf, Bool.cond_true, Bool.cond_false] at hg ⊢
      · simp only [CplK.atomOk, hf, Bool.cond_false] at hpk
        have hd := env.hv d (by simp [atomUses]) hpk
        have hx : σ d = x := env.rel
        have hval : L.read (addressOfIndex fp * addressOfIndex (cl d)) =
            some (immVal X (.lit (limbNat x 0) (limbNat x 1) (limbNat x 2))) := by
          rw [hd, hx]; exact congrArg some (eq_imm_of_limbs rfl rfl rfl)
        refine seg_fileUnless _ (seg_put hc (sfx_of (keeps_fileUnless _ _ _ _).grows hg hfin) noJump_set fun _ ↦ hval) ?_
        intro _ o k hi
        cases hi
        rw [← rd_add]; exact hval
      · exact seg_need hg hnf
  | add d a b =>
      simp only [emitAtomK, atAdd] at hg ⊢
      cases hf : Nat.beq s.form 1 <;> simp only [hf, Bool.cond_true, Bool.cond_false] at hg ⊢
      · simp only [CplK.atomOk, hf, Bool.cond_false] at hpk
        have hd := env.hv d (by simp [atomUses]) (vsOk_mem hpk (by simp))
        have ha := env.hv a (by simp [atomUses]) (vsOk_mem hpk (by simp))
        have hb := env.hv b (by simp [atomUses]) (vsOk_mem hpk (by simp))
        have hr : σ d = σ a + σ b := env.rel
        exact seg_putArith hc (Sfx.of_grows hg hfin) noJump_xor (by intro _ _ h; cases h)
          fun _ ↦ ⟨_, _, ha, hb, by rw [hd, hr]⟩
      · exact seg_need hg hnf
  | mul d a b =>
      simp only [emitAtomK, atMul] at hg ⊢
      cases hf : Nat.beq s.form 1 <;> simp only [hf, Bool.cond_true, Bool.cond_false] at hg ⊢
      · simp only [CplK.atomOk, hf, Bool.cond_false] at hpk
        have hd := env.hv d (by simp [atomUses]) (vsOk_mem hpk (by simp))
        have ha := env.hv a (by simp [atomUses]) (vsOk_mem hpk (by simp))
        have hb := env.hv b (by simp [atomUses]) (vsOk_mem hpk (by simp))
        have hr : σ d = σ a * σ b := env.rel
        exact seg_putArith hc (Sfx.of_grows hg hfin) noJump_mul (by intro _ _ h; cases h)
          fun _ ↦ ⟨_, _, ha, hb, by rw [hd, hr]⟩
      · exact seg_need hg hnf
  | copy d s' =>
      simp only [emitAtomK, atCopy] at hg ⊢
      cases hf : Nat.beq (cl d) (cl s') <;> simp only [hf, Bool.cond_true, Bool.cond_false] at hg ⊢
      · simp only [CplK.atomOk, hf, Bool.cond_false] at hpk
        have hd := env.hv d (by simp [atomUses]) (vsOk_mem hpk (by simp))
        have hs' := env.hv s' (by simp [atomUses]) (vsOk_mem hpk (by simp))
        have hr : σ d = σ s' := env.rel
        have hg := (keeps_copyBnd _ _ _).grows.trans hg
        cases h2 : Nat.beq s.form 2 <;> simp only [h2, Bool.cond_true, Bool.cond_false] at hg ⊢
        · have hn := need_true ((grows_put _ _).trans hg) hnf
          have hq := need_eq ((grows_put _ _).trans hg) hnf
          rw [hq] at hg ⊢
          exact seg_copyBnd (seg_put hc (Sfx.of_grows hg hfin) noJump_mul fun hsc ↦
            ⟨_, _, hs', by rw [rd_add]; exact holds_sound hsc hn, by rw [hd, hr, imm_one, mul_one]⟩)
        · -- a `DEREF` through a cell holding the frame pointer reads frame cell `s'`
          have hn := need_true ((grows_put _ _).trans hg) hnf
          have hq := need_eq ((grows_put _ _).trans hg) hnf
          rw [hq] at hg ⊢
          exact seg_copyBnd (seg_put hc (Sfx.of_grows hg hfin) noJump_deref fun hsc ↦
            ⟨_, _, by rw [rd_add]; exact fpOk_sound hsc hm hn, Value.ofK_isInK _, hd,
              by rw [limb_ofK0, hs', hr]; rfl⟩)
      · exact Seg.refl st
  | load d p off =>
      simp only [emitAtomK, atLoad] at hg ⊢
      have hr : LoadHolds L.read (σ p) off (σ d) := env.rel
      cases hf1 : Nat.beq s.form 1 <;> simp only [hf1, Bool.cond_true, Bool.cond_false] at hg ⊢
      · simp only [CplK.atomOk, hf1, Bool.cond_false] at hpk
        have hd := env.hv d (by simp [atomUses]) (vsOk_mem hpk (by simp))
        have hp := env.hv p (by simp [atomUses]) (vsOk_mem hpk (by simp))
        cases hf2 : Nat.beq s.form 2 <;> simp only [hf2, Bool.cond_true, Bool.cond_false] at hg ⊢
        · exact seg_put hc (Sfx.of_grows hg hfin) noJump_deref fun _ ↦ ⟨_, _, hp, hr.1, hd, hr.2⟩
        · rcases hfa : getF st.sc.fa (cl p) with _ | ⟨b, e, w⟩ <;> simp only [hfa] at hg ⊢
          · exact (push_fail_false hg hnf).elim
          · refine seg_put hc (Sfx.of_grows hg hfin) noJump_deref fun hsc ↦ ?_
            obtain ⟨hpc, -, hb⟩ := hsc.addr _ b e w hfa
            have hσp : σ p = ofK (addressOfIndex (fp + e)) := by
              rw [← rd_add, hp] at hpc; exact Option.some.inj hpc
            refine ⟨_, _, by rw [rd_add]; exact hb, Value.ofK_isInK _, hd, ?_⟩
            have := hr.2
            rw [hσp, limb_ofK0, ← gmul] at this
            rw [limb_ofK0, show e.add off = e + off from rfl, ← gmul, ← mul_assoc]
            exact this
      · exact seg_need hg hnf
  | assertEq a b =>
      simp only [emitAtomK, atAssertEq] at hg ⊢
      simp only [CplK.atomOk] at hpk
      have ha := env.hv a (by simp [atomUses]) (vsOk_mem hpk (by simp))
      have hb := env.hv b (by simp [atomUses]) (vsOk_mem hpk (by simp))
      have hr : σ a + σ b = 0 := env.rel
      have hn := need_true ((grows_put _ _).trans hg) hnf
      have hq := need_eq ((grows_put _ _).trans hg) hnf
      rw [hq] at hg ⊢
      have hab : σ b = σ a := by
        have := char2 (σ a) (σ b)
        rw [hr, add_zero] at this
        exact this.symm
      exact seg_put hc (Sfx.of_grows hg hfin) noJump_mul fun hsc ↦
        ⟨_, _, ha, by rw [rd_add]; exact holds_sound hsc hn, by rw [hb, imm_one, mul_one, hab]⟩
  | assertNe x i p =>
      simp only [emitAtomK, atAssertNe] at hg ⊢
      simp only [CplK.atomOk] at hpk
      have hx := env.hv x (by simp [atomUses]) (vsOk_mem hpk (by simp))
      have hi := env.hv i (by simp [atomUses]) (vsOk_mem hpk (by simp))
      have hp := env.hv p (by simp [atomUses]) (vsOk_mem hpk (by simp))
      have hr : σ p = σ x * σ i ∧ σ p = 1 := env.rel
      have hset : L.read (addressOfIndex fp * addressOfIndex (cl p)) = some (immVal X (.lit 1 0 0)) := by
        rw [hp, hr.2]; exact congrArg some imm_one.symm
      have hmul : EHolds X L 0 (addressOfIndex fp) (.mul (cl x) (cl i) (cl p)) :=
        ⟨_, _, hx, hi, by rw [hp, hr.1]⟩
      have hg' := (keeps_setAvail _ _ _).grows.trans hg
      refine seg_setAvail ?_ fun _ o k h ↦ by cases h; rw [← rd_add]; exact hset
      cases hf : Nat.beq s.form 1 <;> simp only [hf, Bool.cond_true, Bool.cond_false] at hg' ⊢
      · exact seg_trans0 (grows_put _ _) (grows_push _ _)
          (seg_put hc (sfx_of (grows_push _ _) hg' hfin) noJump_mul fun _ ↦ hmul)
          (seg_push hc (Sfx.of_grows hg' hfin) noJump_set fun _ ↦ hset)
      · exact seg_trans0 (grows_put _ _) (grows_put _ _)
          (seg_put hc (sfx_of (grows_put _ _) hg' hfin) noJump_set fun _ ↦ hset)
          (seg_put hc (Sfx.of_grows hg' hfin) noJump_mul fun _ ↦ hmul)
  | rangeCheck x y t1 t2 k =>
      simp only [emitAtomK, atRangeCheck] at hg ⊢
      simp only [CplK.atomOk, Bool.and_eq_true] at hpk
      obtain ⟨⟨hvs, h1⟩, h2⟩ := hpk
      have hx := env.hv x (by simp [atomUses]) (vsOk_mem hvs (by simp))
      have hy := env.hv y (by simp [atomUses]) (vsOk_mem hvs (by simp))
      have hk := env.hv k (by simp [atomUses]) (vsOk_mem hvs (by simp))
      have ht1 := env.ht t1 (by simp [atomTmps]) h1
      have ht2 := env.ht t2 (by simp [atomTmps]) h2
      have hr : LoadHolds L.read (σ x) 0 (σ t1) ∧ σ k = σ x * σ y ∧ LoadHolds L.read (σ y) 0 (σ t2) := env.rel
      have hg' := (keeps_setAvail _ _ _).grows.trans ((keeps_fileRange _ _ _ _).grows.trans hg)
      refine seg_fileRange (seg_setAvail (seg_trans0 ((grows_put _ _).trans (grows_put _ _)) (grows_put _ _) (seg_trans0 (grows_put _ _)
        (grows_put _ _) (seg_put hc (sfx_of ((grows_put _ _).trans (grows_put _ _)) hg' hfin) noJump_deref fun _ ↦
          ⟨_, _, hx, hr.1.1, ht1, hr.1.2⟩)
        (seg_put hc (sfx_of (grows_put _ _) hg' hfin) noJump_mul fun _ ↦
          ⟨_, _, hy, hx, by rw [hk, hr.2.1, mul_comm]⟩))
        (seg_put hc (Sfx.of_grows hg' hfin) noJump_deref fun _ ↦ ⟨_, _, hy, hr.2.2.1, ht2, hr.2.2.2⟩))
        fun _ o k h ↦ by cases h)
  | assertInK a b =>
      simp only [emitAtomK, atAssertInK] at hg ⊢
      simp only [CplK.atomOk] at hpk
      have ha := env.hv a (by simp [atomUses]) (vsOk_mem hpk (by simp))
      have hb := env.hv b (by simp [atomUses]) (vsOk_mem hpk (by simp))
      have hr : IsInK (σ a) ∧ IsInK (σ b) := env.rel
      have hn := need_true ((grows_put _ _).trans hg) hnf
      have hq := need_eq ((grows_put _ _).trans hg) hnf
      rw [hq] at hg ⊢
      exact seg_jumpFall hc (Sfx.of_grows hg hfin) fun hsc ↦
        ⟨_, _, by rw [rd_add, holds_sound hsc hn, imm_zero], ha, hb, hr.1, hr.2⟩
  | keccak ins outs f =>
      simp only [emitAtomK, atKeccak] at hg ⊢
      simp only [CplK.atomOk, Bool.and_eq_true] at hpk
      obtain ⟨-, -, hrel⟩ := (env.rel : (Core.Atom.keccak ins outs f).Holds L.read σ)
      exact seg_keccak hc hfin hnf
        (fun v hv ↦ env.hv v (by simp [atomUses, hv]) (vsOk_mem hpk.1 hv))
        (fun v hv ↦ env.hv v (by simp [atomUses, hv]) (vsOk_mem hpk.2 hv)) hrel hg
  | frameAddr p run =>
      simp only [emitAtomK, atFrameAddr] at hg ⊢
      simp only [CplK.atomOk] at hpk
      have hp := env.hv p (by simp [atomUses]) hpk
      cases run with
      | nil => simp only [cellsOfK, List.map_nil] at hg; exact (push_fail_false hg hnf).elim
      | cons r rs =>
          simp only [cellsOfK, List.map_cons] at hg ⊢
          cases hb : (fpOk X st.sc (cell0 s) && runCells (cl r) (cl r :: List.map (cl) rs))
          · simp only [hb, Bool.cond_false] at hg; exact (push_fail_false hg hnf).elim
          · simp only [hb, Bool.cond_true] at hg ⊢
            have hfp : fpOk X st.sc (cell0 s) = true := (Bool.and_eq_true _ _).mp hb |>.1
            have hσ := env.addr p r rs rfl
            unfold fileFa at hg ⊢
            rcases hfa : getF st.sc.fa (cl p) with _ | ⟨b0, e0, w0⟩ <;> simp only [hfa] at hg ⊢
            · refine Seg.keeps ⟨rfl, rfl⟩ fun hsc ↦ ⟨hsc.self, hsc.av, fun c b e w hc ↦ ?_⟩
              rcases Check.getF_setF (show getF (setF (cell0 s, cl r, false) indexDepth st.sc.fa (cl p)) c =
                some (b, e, w) from hc) with ⟨rfl, he⟩ | hc
              · cases he
                refine ⟨by rw [← rd_add, hp, hσ], ?_, fpOk_sound hsc hm hfp⟩
                simp only [fpOk, Bool.and_eq_true] at hfp; exact hfp.1
              · exact hsc.addr c b e w hc
            · exact seg_need hg hnf
  | hint h =>
      simp only [emitAtomK, atHint] at hg ⊢
      exact Seg.keeps (hintW_keeps _ _ _).1 fun hsc ↦ by rw [(hintW_keeps _ _ _).2]; exact hsc
  | touch t p =>
      simp only [emitAtomK, atTouch] at hg ⊢
      simp only [CplK.atomOk, Bool.and_eq_true] at hpk
      have hp := env.hv p (by simp [atomUses]) hpk.1
      have ht := env.ht t (by simp [atomTmps]) hpk.2
      have hr : LoadHolds L.read (σ p) 0 (σ t) := env.rel
      exact seg_put hc (Sfx.of_grows hg hfin) noJump_deref fun _ ↦ ⟨_, _, hp, hr.1, ht, hr.2⟩

end

end
end LeanVM.Guest.Emit
