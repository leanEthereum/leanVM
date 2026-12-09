/-
  LeanVM.Guest.Emit.Cpl.Atom

  An atom's emitted code runs on the honest frame.
-/

module

public import LeanVM.Guest.Emit.Cpl.Seg
public import LeanVM.Guest.B2C.CplSpecT
import LeanVM.Guest.CheckSound
import LeanVM.Parameters.Field

/-!
# Atoms

`seg_atom`: on a frame where each value the atom names holds its word at its cell (`hv`, for the
values `CplK`'s `atomOk` places in the frame), each range check temporary too (`ht`), the
atom's relation holds (`Atom.Holds`) and a frame address is its run's (`ha`), the atom's emitted
code is a segment of the run. Its filed facts and frame addresses keep the scope's claims.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.B2C LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Emit.CplK

@[expose] public section

section

variable {κ : ℕ} {X : Ctx} {L : MemoryImage κ} {fp : ℕ} {E : List EInstr} {code : List OffsetInstruction}
  {P : Registers K → Prop}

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
  rel : a.Holds (Reader.freeOf L.read) σ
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
    (he : ScOk X L fp st.sc → EHolds X L st.pc (addressOfIndex fp) i) (hk : NotK i := by trivial) :
    Seg X L fp P st (putArith u d i st) 0 := by
  unfold putArith at hs ⊢
  cases hb : (bit st.must d && !idemNew st.sc d i) <;> simp only [hb, Bool.cond_true, Bool.cond_false] at hs ⊢
  · exact seg_fileUnless u (seg_put hc (Sfx.of_grows (keeps_fileUnless _ _ _ _).grows hs) hj he hk)
      fun _ o k h ↦ absurd h (hi o k)
  · exact seg_put hc hs hj he hk

theorem hintW_keeps (cl : V → ℕ) (h : Hint) (st : St) : Keeps st (hintWK cl h st) ∧ (hintWK cl h st).sc = st.sc := by
  have hd : ∀ (d : Dest) (st : St), Keeps st (destWK cl d st) ∧ (destWK cl d st).sc = st.sc := by
    intro d st
    cases d
    · exact ⟨keeps_freshL _ _, freshL_sc _ _⟩
    · exact ⟨Keeps.refl _, rfl⟩
  cases h <;> simp only [hintWK] <;>
    first
    | exact hd _ _
    | exact ⟨keeps_freshL _ _, freshL_sc _ _⟩
    | exact ⟨keeps_freshW _ _, freshW_sc _ _⟩
    | exact ⟨Keeps.refl _, trivial⟩

/-- A `JUMP` on a cell holding `0` falls through, its other cells in `K`. -/
theorem seg_jumpFall (hc : CodeOk X E code) {oc od of : ℕ} {st : St} (hs : Sfx E (put (.jump oc od of) st))
    (he : ScOk X L fp st.sc → ∃ d f, L.read (addressOfIndex fp * addressOfIndex oc) = some 0 ∧
      L.read (addressOfIndex fp * addressOfIndex od) = some d ∧ L.read (addressOfIndex fp * addressOfIndex of) = some f ∧
      IsInK d ∧ IsInK f) :
    Seg X L fp P st (put (.jump oc od of) st) 0 := by
  intro hsc ho
  obtain ⟨hE, -⟩ := Sfx.of_put hs
  refine ⟨?_, hsc.put _⟩
  obtain ⟨d, f, h0, hd, hf, hdK, hfK⟩ := he hsc
  have r := runT_emittedJump (L := L) hc.lock hc.fetch hE (fp := addressOfIndex fp)
    (r := ⟨addressOfIndex (X.entry + st.pc + 1), addressOfIndex fp⟩)
    ⟨0, d, f, h0, hd, hf, by rw [← ofK_zero]; exact inK_ofK 0, hdK, hfK, by simp⟩
    (ho st.pc le_rfl (by rw [put_pc]; omega))
  unfold reg
  rw [put_pc, ← Nat.add_assoc]
  convert r using 1
  funext op
  rw [spanC_put, Pi.zero_apply, Nat.add_zero]

/-- **The emitted `KECCAK` of an atom at offset `p` of `E`**, on its values' cells `cl`. -/
def KeccakAtE (cl : V → ℕ) (E : List EInstr) (p : ℕ) (msgs : List V) (tok : V) (outs : List V) (imm : ℕ)
    (f : KeccakFlags) : Prop :=
  ∃ m0 m1 m2 m3 m4 m5 r b8 o, E[p]? = some (.keccak m0 m1 m2 m3 m4 m5 r b8 (cl tok) o imm f) ∧
    cellsOfK cl msgs = kMsgs m0 m1 m2 m3 m4 m5 r b8 ∧ cellsOfK cl outs = kOuts o outs.length ∧
    writesFit outs.length f = true

/-- **A `KECCAK` atom's code is its `KECCAK`**, at the offset it starts from. -/
theorem keccakAtE_of {fin : St} (hfin : Sfx E fin) (hnf : NoFail fin) {cl : V → ℕ} {s : Site} {msgs : List V}
    {tok : V} {outs : List V} {imm : ℕ} {f : KeccakFlags} {st : St}
    (hg : Grows (emitAtomK X cl s (.keccak msgs tok outs imm f) st) fin) :
    KeccakAtE cl E st.pc msgs tok outs imm f := by
  simp only [emitAtomK, atKeccak] at hg
  unfold emitKeccak at hg
  split at hg
  · rename_i m0 m1 m2 m3 m4 m5 r m7 b8 o os hm ho
    cases hcond : (beqN (cellsOfK cl msgs) (kMsgs m0 m1 m2 m3 m4 m5 r b8) &&
        beqN (cellsOfK cl outs) (kOuts o (Nat.succ os.length)) && Nat.ble os.length 2 &&
        writesFit (Nat.succ os.length) f)
    · rw [hcond, Bool.cond_false] at hg
      exact (push_fail_false hg hnf).elim
    · rw [hcond, Bool.cond_true] at hg
      simp only [Bool.and_eq_true, beqN_eq, beq_iff_eq] at hcond
      obtain ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ := hcond
      have hlen : outs.length = Nat.succ os.length := by
        have := congrArg List.length h2
        simp only [cellsOfK, List.length_map] at this
        rw [this, kOuts_eq, List.length_map, List.length_range]
      exact ⟨m0, m1, m2, m3, m4, m5, r, b8, o, (Sfx.of_put (Sfx.of_grows hg hfin)).1, h1, by rw [hlen]; exact h2,
        by rw [hlen]; exact h3⟩
  · exact (push_fail_false hg hnf).elim

/-- A compiled instruction matching an emitted `KECCAK` is that `KECCAK`, its token cell the emitted one's
when linked. -/
theorem instrOk_keccakE {ins : OffsetInstruction} {m0 m1 m2 m3 m4 m5 r b8 t o imm : ℕ} {f : KeccakFlags}
    (h : instrOk X ins (.keccak m0 m1 m2 m3 m4 m5 r b8 t o imm f) = true) :
    ∃ t', ins = .keccak m0 m1 m2 m3 m4 m5 r b8 t' o imm f ∧ (f.linked = true → t' = t) := by
  cases ins with
  | keccak n0 n1 n2 n3 n4 n5 r' b8' t' o' i' f' =>
    simp only [instrOk, Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ht⟩, rfl⟩, rfl⟩, hf⟩ := h
    obtain rfl : f' = f := beq_iff_eq.mp hf
    refine ⟨t', rfl, fun hl ↦ ?_⟩
    rcases ht with ht | ht
    · rw [hl] at ht; cases ht
    · exact ht
  | _ => simp [instrOk] at h

/-- **The code's instruction for an emitted `KECCAK` atom** is the atom's (`KeccakOf`), `cl` function
`j`'s cells. -/
theorem keccakOf_of (hc : CodeOk X E code) {j : ℕ} {cl : V → ℕ} (hcl : ∀ v, cl v = cellJ j v) {p : ℕ}
    {msgs : List V} {tok : V} {outs : List V} {imm : ℕ} {f : KeccakFlags}
    (h : KeccakAtE cl E p msgs tok outs imm f) : ∃ ins, code[p]? = some ins ∧ KeccakOf j msgs tok outs imm f ins := by
  obtain ⟨m0, m1, m2, m3, m4, m5, r, b8, o, hE, hm, ho, hw⟩ := h
  obtain ⟨ins, hins, hok⟩ := lockstep_get hc.lock hE
  obtain ⟨t', rfl, ht⟩ := instrOk_keccakE hok
  have hfit : ∀ (a b c : Bool) (n : ℕ), ((!a || Nat.ble 1 n) && (!b || Nat.ble 2 n) && (!c || Nat.ble 3 n)) = true →
      (a = true → 1 ≤ n) ∧ (b = true → 2 ≤ n) ∧ (c = true → 3 ≤ n) := by
    intro a b c n h
    cases a <;> cases b <;> cases c <;> simp_all
  obtain ⟨w0, w1, w2⟩ := hfit _ _ _ _ hw
  have h9 : msgs.length = 9 := by simpa [cellsOfK, kMsgs] using congrArg List.length hm
  refine ⟨_, hins, m0, m1, m2, m3, m4, m5, r, b8, t', o, rfl, h9, fun c ↦ ?_, fun hl ↦ by rw [ht hl, hcl],
    fun n hn ↦ ?_, w0, w1, w2⟩
  · have h9 := congrArg (fun l ↦ l[(c : ℕ)]?) hm
    simp only [cellsOfK, List.getElem?_map, kMsgs_eq, keccakMsgs, List.getElem?_range c.isLt,
      Option.map_some] at h9
    obtain ⟨v, hv, hcv⟩ := Option.map_eq_some_iff.mp h9
    rw [List.getD_eq_getElem?_getD, hv, Option.getD_some, ← hcl, hcv]
  · have h9 := congrArg (fun l ↦ l[n]?) ho
    simp only [cellsOfK, List.getElem?_map, kOuts_eq, List.getElem?_range hn, Option.map_some] at h9
    obtain ⟨v, hv, hcv⟩ := Option.map_eq_some_iff.mp h9
    rw [List.getD_eq_getElem?_getD, hv, Option.getD_some, ← hcl, hcv]

/-- The demands an atom's code meets: a `KECCAK` atom's, its state. -/
def atomD (X : Ctx) (fp : ℕ) (st : St) : Core.Atom → List (Registers K → Prop)
  | .keccak .. => [(· = reg X fp st.pc)]
  | _ => []

/-- **An atom's code runs**, a `KECCAK` atom's demanding its state. -/
theorem seg_atom (hc : CodeOk X E code) {fin : St} (hfin : Sfx E fin) (hnf : NoFail fin) (hm : X.main = true → fp = 0)
    {cl : V → ℕ} {q : Q} {σ : Val} {s : Site} {a : Core.Atom} (hpk : atomOk cl q s a = true)
    (env : AtomEnv (L := L) (fp := fp) cl q σ a) {st : St} (hg : Grows (emitAtomK X cl s a st) fin) :
    Seg X L fp P st (emitAtomK X cl s a st) 0 (atomD X fp st a) := by
  cases a with
  | const d x =>
      simp only [emitAtomK, atConst] at hg ⊢
      cases hf : Nat.beq s.form 1 <;> simp only [hf, Bool.cond_true, Bool.cond_false] at hg ⊢
      · simp only [CplK.atomOk, hf, Bool.cond_false] at hpk
        have hd := env.hv d (by simp [atomUses]) hpk
        have hx : σ d = x := env.rel
        have hval : L.read (addressOfIndex fp * addressOfIndex (cl d)) =
            some (immVal X (.lit (limbNat x 0) (limbNat x 1))) := by
          rw [hd, hx]; exact congrArg some (eq_imm_of_limbs rfl rfl)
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
        have hn := need_true ((grows_put _ _).trans hg) hnf
        have hq := need_eq ((grows_put _ _).trans hg) hnf
        rw [hq] at hg ⊢
        exact seg_copyBnd (seg_put hc (Sfx.of_grows hg hfin) noJump_mul fun hsc ↦
          ⟨_, _, hs', by rw [rd_add]; exact holds_sound hsc hn, by rw [hd, hr, imm_one, mul_one]⟩)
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
            refine ⟨_, _, by rw [rd_add]; exact hb, inK_ofK _, hd, ?_⟩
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
      have hset : L.read (addressOfIndex fp * addressOfIndex (cl p)) = some (immVal X (.lit 1 0)) := by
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
  | keccak msgs tok outs imm f =>
      simp only [emitAtomK, atKeccak] at hg ⊢
      unfold emitKeccak at hg ⊢
      generalize cellsOfK cl msgs = I at hg ⊢
      generalize cellsOfK cl outs = O at hg ⊢
      revert hg
      split
      · simp only [Bool.cond_eq_ite]
        split
        · intro hg
          exact seg_putD hc (Sfx.of_grows hg hfin) (by intro _ _ _ h; cases h) (fun _ ↦ trivial)
            (.inr ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩, rfl⟩)
        · intro hg
          exact (push_fail_false hg hnf).elim
      · intro hg
        exact (push_fail_false hg hnf).elim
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
              rcases getF_setF_or (show getF (setF (cell0 s, cl r, false) indexDepth st.sc.fa (cl p)) c =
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
