/-
  LeanVM.Compiler.Check.Sound.PiecesSound

  The soundness check of a function in pieces is sound.
-/

module

public import LeanVM.Compiler.Check.Sound.Fn
public import LeanVM.Compiler.Check.Sound.Kernel
public import LeanVM.Core.Renumber
import all LeanVM.Compiler.Check.Sound.Parts
import all LeanVM.Compiler.Check.Sound.Check
import all LeanVM.Compiler.Check.Sound.Pieces

/-!
# The soundness check of a function in pieces is sound

* The places are the function's `PlaceTable`. A check reads them in windows (`Win`), a few of the table's leaves side
  by side in one `Nat`: `winOk` compares the leaves whole, and `rRec_ok` is what the check asks of its lookup.
* The facts between two pieces are a literal list (`Known`): the piece before it shows that its facts have them
  (`hasFacts`), the pieces after it start from them, so no check waits for another.
* `ArmsSeg` is a run of arms of one stage, `ChainSeg` a chain from one stage on, `Seg` a run of the body's statements.
  Each has a theorem from an evaluation of the check's kernel copy and a gluing theorem. `SoundFn.of_seg` ends.
-/

namespace LeanVM.Compiler.CheckT

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Compiler LeanVM.Compiler.CheckS

@[expose] public section

-- a leaf of the table is 2560 bits
set_option exponentiation.threshold 2560

/-! ## Places -/

theorem leavesOk_get {tab : PlaceTable} {t j : ℕ} : ∀ {n : ℕ}, leavesOk tab t j n = true → ∀ i < n,
    leafAt tab (j + i) = (t >>> (2560 * i)) % 2 ^ 2560
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    rw [leavesOk, Bool.and_eq_true, Nat.beq_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact leavesOk_get h.2 i hi
    · exact h.1

/-- **A window's codes are the table's.** -/
theorem winOk_code {tab : PlaceTable} {w : Win} (h : winOk tab w = true) {k c : ℕ} (hk : w.lo ≤ k)
    (hc : Nat.land (Nat.shiftRight w.t (Nat.mul 40 (Nat.sub k w.lo))) 1099511627775 = c) (h1 : 1 ≤ c) :
    tab.code k = c := by
  obtain ⟨lo, n, t⟩ := w
  simp only [winOk, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨ha, hb, hl⟩ := h
  dsimp only at hk hc
  have ha : 64 * (lo / 64) = lo := ha
  have hb : t < 2 ^ (2560 * n) := hb
  have hc : (t >>> (40 * (k - lo))) &&& (2 ^ 40 - 1) = c := hc
  rw [Nat.and_two_pow_sub_one_eq_mod] at hc
  have hd : k - lo < 64 * n := by
    by_contra hd
    have : t >>> (40 * (k - lo)) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [this, Nat.zero_mod] at hc
    omega
  have hi : (k - lo) / 64 < n := by omega
  have hg := leavesOk_get hl _ hi
  rw [show Nat.div lo 64 + (k - lo) / 64 = k / 64 by show lo / 64 + _ = _; omega] at hg
  have key : (leafAt tab (k / 64) >>> (40 * (k % 64))) % 2 ^ 40 = c := by
    rw [hg, ← hc]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hi : i < 40
    · have e : 40 * (k % 64) + i < 2560 := by omega
      simp only [hi, e, decide_true, Bool.true_and]
      congr 1
      omega
    · simp [hi]
  unfold PlaceTable.code
  unfold leafAt at key
  rw [show Nat.div k 64 = k / 64 from rfl]
  cases hv : tab.get (k / 64) with
  | none => rw [hv] at key; simp at key; omega
  | some x =>
    rw [hv] at key
    show (x >>> (40 * (k % 64))) &&& (2 ^ 40 - 1) = c
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact key

/-- **The lookup by windows agrees with the table's places.** -/
theorem rRec_ok {tab : PlaceTable} {ws : List Win} (h : ws.all (winOk tab) = true) (v : V) (n : ℕ)
    (hv : rRec ws v = n) (h1 : 1 ≤ n) (h2 : n ≤ 1048575) : tab.locs[v]? = some (.cell n) := by
  obtain ⟨path, tag, k⟩ := v
  have zero : 0 = n → tab.locs[(⟨path, tag, k⟩ : V)]? = some (.cell n) := fun e => absurd h1 (by omega)
  cases path with
  | cons => exact zero hv
  | nil => cases tag with
    | succ => exact zero hv
    | zero =>
      have hc : tab.code k = n := by
        have hv : winD ws k = n := hv
        clear zero
        induction ws with
        | nil => exact absurd (show 0 = n from hv) (by omega)
        | cons w ws ih =>
          rw [List.all_cons, Bool.and_eq_true] at h
          cases hb : Nat.ble w.lo k with
          | false =>
            have hv : Bool.rec (motive := fun _ => Nat) (winD ws k) _ (Nat.ble w.lo k) = n := hv
            rw [hb] at hv
            exact ih h.2 hv hv
          | true =>
            have hv : Bool.rec (motive := fun _ => Nat) (winD ws k)
              (Nat.land (Nat.shiftRight w.t (Nat.mul 40 (Nat.sub k w.lo))) 1099511627775) (Nat.ble w.lo k) = n := hv
            rw [hb] at hv
            exact winOk_code h.1 (Nat.ble_eq.mp hb) hv h1
      rw [PlaceTable.locs_get]
      show tab.find k = _
      rw [PlaceTable.find_eq, hc]
      unfold unpackLoc
      have e : Nat.shiftRight n 20 = 0 := by
        show n >>> 20 = 0
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_eq_of_lt (by omega)
      rw [e]
      cases n with
      | zero => omega
      | succ n => rfl

/-! ## Facts -/

theorem factEq_eq {x y : Fact} (h : factEq x y = true) : x = y := by
  cases x <;> cases y <;> simp_all [factEq]

theorem hasFacts_ok {κ : ℕ} {Γ : Site κ} {fp : K} {f : Facts} {k : Known} (h : hasFacts f k = true)
    (hf : Ok Γ fp f) : Ok Γ fp k.facts := by
  rw [hasFacts, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have d : ∀ x ∈ k.defs, x.2.Sem Γ fp x.1 := fun x hx => by
    have := h1 x hx
    split at this
    · next y hy => rw [factEq_eq this]; exact hf.defs _ _ hy
    · cases this
  have l : ∀ x ∈ k.loads, LoadSem Γ fp x.1 x.2.1 x.2.2 := fun x hx => by
    have := h2 x hx
    split at this
    · next t ht =>
      split at this
      · next o ho => rw [← Nat.eq_of_beq_eq_true this]; exact hf.loads _ _ _ _ ht ho
      · cases this
    · cases this
  constructor
  · show ∀ o x, (defsF k.defs).get o = some x → _
    generalize k.defs = xs at d
    induction xs with
    | nil => intro o x h; simp [defsF] at h
    | cons y ys ih =>
      intro o x h
      rw [defsF, Trie.get_set] at h
      split at h
      · next he => cases h; exact he ▸ d y List.mem_cons_self
      · exact ih (fun x hx => d x (List.mem_cons_of_mem _ hx)) o x h
  · show ∀ p t off o, (loadsF k.loads).get p = some t → t.get off = some o → _
    generalize k.loads = xs at l
    induction xs with
    | nil => intro p t off o h; simp [loadsF] at h
    | cons y ys ih =>
      obtain ⟨p', off', o'⟩ := y
      have ih := ih fun x hx => l x (List.mem_cons_of_mem _ hx)
      intro p t off o h h'
      rw [loadsF, Trie.get_set] at h
      split at h
      · next he =>
        rw [← Option.some.inj h, Trie.get_set] at h'
        rw [he]
        split at h'
        · next he =>
          rw [← Option.some.inj h', he]
          exact l (p', off', o') List.mem_cons_self
        · cases hg : (loadsF ys).get p' with
          | none => rw [hg] at h'; simp at h'
          | some t => rw [hg] at h'; exact ih _ _ _ _ hg h'
      · exact ih _ _ _ _ h h'

/-! ## Pieces of a body -/

section
variable {ctx : Ctx} {shared : List (List FnId × Nat)} {G : VMap Loc} {F : Places} {R : V → Nat} {W : Nat}

/-- **A piece, from the evaluation of its check.** -/
theorem Seg.of_kc {f : Facts} {k : Known} {ss : List Stmt} {b : List PStmt}
    (hP : ∀ v l, F v = some l → G[v]? = some l)
    (hR : ∀ v n, R v = n → 1 ≤ n → n ≤ 1048575 → G[v]? = some (.cell n))
    (h : chkBT.kc ctx shared R F W ss none b f (pieceEnd.kc W k) = true) :
    Seg ctx shared G f k.facts ss b := by
  rw [chkBT.kc_eq, pieceEnd.kc_eq] at h
  intro κ Γ fp C U slots B env hsh
  obtain ⟨ps', f', hk, qs, rfl, hm⟩ := (chkBT_ok hP hR env hsh ss).1 _ _ _ h
  obtain ⟨ps2, f2, hk2, qs2, rfl, hs⟩ := skipT_ok (Γ := Γ) (fp := fp) env.pow env.frameLt _ _ _ hk
  rw [Bool.and_eq_true] at hk2
  obtain rfl : ps2 = [] := by
    cases ps2 with
    | nil => rfl
    | cons => cases hk2.1
  rw [List.append_nil]
  intro pos N kj kretP khalt g next kret hf hB hfill hsem hG hnext hret
  rw [semList_append] at hsem
  rw [blockFills_append] at hfill
  rw [blockSize_append] at hB
  exact hm pos _ kj kretP khalt g next kret hf (by omega) hfill.left hsem hG
    (fun h1 hN hg => let ⟨h2, _, hN⟩ := hs.2 _ _ _ _ _ h1 hN; hnext (hasFacts_ok hk2.2 h2) hN hg) hret

/-- **Pieces glue**: `n` statements from statement `a`, then the statements after them. -/
theorem Seg.glue {f f' f'' : Facts} {ss : List Stmt} {b b' : List PStmt} {a : ℕ} (n : ℕ)
    (h : Seg ctx shared G f f' ((ss.drop a).take n) b) (h' : Seg ctx shared G f' f'' (ss.drop (a + n)) b') :
    Seg ctx shared G f f'' (ss.drop a) (b ++ b') := by
  rw [← List.take_append_drop n (ss.drop a), List.drop_drop]
  exact h.append h'

/-- `Seg.glue`, the pieces joined by `flatR`. -/
theorem Seg.glueR {f f' f'' : Facts} {ss : List Stmt} {b : List PStmt} {bs : List (List PStmt)} {a : ℕ} (n : ℕ)
    (h : Seg ctx shared G f f' ((ss.drop a).take n) b) (h' : Seg ctx shared G f' f'' (ss.drop (a + n)) (flatR bs)) :
    Seg ctx shared G f f'' (ss.drop a) (flatR (b :: bs)) := by
  rw [show flatR (b :: bs) = b ++ flatR bs from appR_eq _ _]
  exact h.glue n h'

theorem flatR_one {α : Type} (b : List α) : flatR [b] = b := (appR_eq _ _).trans (List.append_nil b)

theorem Seg.oneR {f f' : Facts} {ss : List Stmt} {b : List PStmt} (h : Seg ctx shared G f f' ss b) :
    Seg ctx shared G f f' ss (flatR [b]) := (flatR_one b).symm ▸ h

/-- The arms `as` of one stage, all but the last leaving by `ex`, the last by `exL`, from the facts `f`. -/
def ArmsSeg (ctx : Ctx) (shared : List (List FnId × Nat)) (G : VMap Loc) (f : Facts) (ex exL : Exit)
    (as : List (List Stmt)) (bs : List (List PStmt)) : Prop :=
  ∀ {κ : ℕ} (Γ : Site κ) (fp : K) (C : CallRel) (U : FnId → List E → Prop) (slots : Array KVal) (B : ℕ),
    PlaceEnv Γ fp ctx C U slots B →
    (∀ p ∈ shared, ∀ j (h : j < p.1.length), slots[p.2 + j]? = some (.entry p.1[j])) →
    Ok Γ fp f → ArmsP Γ fp G ctx C U slots B ex exL as bs

/-- **A run of arms, from the evaluation of its check.** -/
theorem ArmsSeg.of_kc {f : Facts} {ex exL : Exit} {as : List (List Stmt)} {bs : List (List PStmt)}
    (hP : ∀ v l, F v = some l → G[v]? = some l)
    (hR : ∀ v n, R v = n → 1 ≤ n → n ≤ 1048575 → G[v]? = some (.cell n))
    (h : chkArmsT.kc ctx shared R F W as bs f ex exL = true) :
    ArmsSeg ctx shared G f ex exL as bs := by
  rw [chkArmsT.kc_eq] at h
  exact fun _ _ _ _ _ _ env hsh hf => arms_ok hf as bs (chkArmsT_ok hP hR env hsh as) h

/-- **Runs of arms glue**: `m` arms from arm `a`, then the arms after them. -/
theorem ArmsSeg.glue {f : Facts} {ex exL : Exit} {as : List (List Stmt)} {b bs : List (List PStmt)} {a : ℕ} (m : ℕ)
    (h : ArmsSeg ctx shared G f ex ex ((as.drop a).take m) b) (hne : (as.drop (a + m)).isEmpty = false)
    (h' : ArmsSeg ctx shared G f ex exL (as.drop (a + m)) bs) :
    ArmsSeg ctx shared G f ex exL (as.drop a) (b ++ bs) := by
  intro κ Γ fp C U slots B env hsh hf
  rw [← List.take_append_drop m (as.drop a), List.drop_drop]
  exact ArmsP.append (by intro he; rw [he] at hne; cases hne) (h Γ fp C U slots B env hsh hf)
    (h' Γ fp C U slots B env hsh hf)

/-- `ArmsSeg.glue`, the runs joined by `flatR`. -/
theorem ArmsSeg.glueR {f : Facts} {ex exL : Exit} {as : List (List Stmt)} {b : List (List PStmt)}
    {bs : List (List (List PStmt))} {a : ℕ} (m : ℕ) (h : ArmsSeg ctx shared G f ex ex ((as.drop a).take m) b)
    (hne : (as.drop (a + m)).isEmpty = false) (h' : ArmsSeg ctx shared G f ex exL (as.drop (a + m)) (flatR bs)) :
    ArmsSeg ctx shared G f ex exL (as.drop a) (flatR (b :: bs)) := by
  rw [show flatR (b :: bs) = b ++ flatR bs from appR_eq _ _]
  exact h.glue m hne h'

theorem ArmsSeg.oneR {f : Facts} {ex exL : Exit} {as : List (List Stmt)} {b : List (List PStmt)}
    (h : ArmsSeg ctx shared G f ex exL as b) : ArmsSeg ctx shared G f ex exL as (flatR [b]) := (flatR_one b).symm ▸ h

/-- The chain `match x arms` and the `match`es `ms` after it, placed as `o`. -/
def ChainSeg (ctx : Ctx) (shared : List (List FnId × Nat)) (G : VMap Loc) (f : Facts) (x : V)
    (arms : List (List Stmt)) (ms : List Stmt) (o : Open) : Prop :=
  ∀ {κ : ℕ} (Γ : Site κ) (fp : K) (C : CallRel) (U : FnId → List E → Prop) (slots : Array KVal) (B : ℕ),
    PlaceEnv Γ fp ctx C U slots B →
    (∀ p ∈ shared, ∀ j (h : j < p.1.length), slots[p.2 + j]? = some (.entry p.1[j])) →
    ChainT Γ fp G ctx C U slots B x arms ms f o

variable {f : Facts} {x : V} {arms : List (List Stmt)} {blocks : List (List PStmt)} {join one sfp : Cell}

/-- **The last stage.** -/
theorem ChainSeg.last {nf : ℕ} (h : ArmsSeg ctx shared G f (.join join one sfp) .last arms blocks) :
    ChainSeg ctx shared G f x arms [] ⟨join, one, sfp, [nf], [blocks]⟩ :=
  fun Γ fp C U slots B env hsh => chain_last (h Γ fp C U slots B env hsh)

/-- **A stage, then the rest of its chain.** -/
theorem ChainSeg.cons {x' : V} {arms' : List (List Stmt)} {ms : List Stmt} {lx : Cell} {nf0 nf : ℕ} {fs : List ℕ}
    {stages : List (List (List PStmt))} (hP : ∀ v l, F v = some l → G[v]? = some l) (hx : isAt F x' lx = true)
    (h : ArmsSeg ctx shared G f (.next lx nf one sfp) (.next lx nf one sfp) arms blocks)
    (h' : ChainSeg ctx shared G f x' arms' ms ⟨join, one, sfp, nf :: fs, stages⟩) :
    ChainSeg ctx shared G f x arms (.match_ x' arms' :: ms) ⟨join, one, sfp, nf0 :: nf :: fs, blocks :: stages⟩ :=
  fun Γ fp C U slots B env hsh => chain_cons env (isAt_ok hP hx)
    (h Γ fp C U slots B env hsh) (h' Γ fp C U slots B env hsh)

/-- **A chain is a piece of the body.** -/
theorem Seg.of_chain {ms : List Stmt} {firsts : List ℕ} {stages : List (List (List PStmt))} {hints : List LHint}
    {lx entry : Cell} (hP : ∀ v l, F v = some l → G[v]? = some l) (hd : headOk ctx F f x lx one sfp = true)
    (h : ChainSeg ctx shared G f x arms ms ⟨join, one, sfp, firsts, stages⟩) :
    Seg ctx shared G f f (.match_ x arms :: ms) [.chain hints join lx entry one sfp firsts stages] := by
  intro κ Γ fp C U slots B env hsh
  simp only [headOk, Bool.and_eq_true] at hd
  refine MeansF.of_block fun hf => ?_
  have hone := isOne_ok hd.2.2 hf
  have hsfp := isSelf_ok env.main hd.2.1 hf
  obtain ⟨nf, F', blocks, Sg, h1, h2, ht⟩ := h Γ fp C U slots B env hsh hf hone hsfp
  dsimp only at h1 h2 ht
  subst h1 h2
  exact chain_sem hone hsfp env (cellIs_ok hP hd.1 hf) ht

end

/-- `SoundFn` is `PlacedSound`, whatever trace the function has. -/
theorem SoundFn.placed {loops : Loops} {sigs : FMap (Nat × Nat)} {shared : List (List FnId × Nat)} {G : VMap Loc}
    {tf : TracedFn} {body : List PStmt} (h : SoundFn loops sigs shared G tf.core (sigOf tf).2 body)
    {κ : ℕ} (Γ : Site κ) (fp : K) (C : CallRel) (U : FnId → List E → Prop)
    (slots : Array KVal) (N : Prop) (kj : E → E → Prop) (kretP : Prop) (khalt : E → E → Prop)
    (kret : List E → Prop) (env : PlaceEnv Γ fp (ctxOf loops sigs tf) C U slots (blockSize body))
    (hfill : FillsIn slots (blockFills tf.core.id body 0))
    (hsh : ∀ p ∈ shared, ∀ j (h : j < p.1.length), slots[p.2 + j]? = some (.entry p.1[j]))
    (hself : (loops[tf.core.id]?).any (·.registered) = true → wd Γ.L fp (2 + (sigOf tf).1) = ofK fp)
    (hsem : PStmt.SemList Γ fp body 0 N kj kretP khalt)
    (hobl : OblList C U Γ.L.read (valP Γ.L fp G) tf.core.body True)
    (hret : tf.core.id = 1 ∨ kretP → kret (frameWords Γ.L fp (2 + (sigOf tf).1) (sigOf tf).2)) :
    tf.core.params.map (valP Γ.L fp G) = frameWords Γ.L fp 2 (sigOf tf).1 ∧
      Stmt.HoldsList C Γ.L.read (valP Γ.L fp G) tf.core.body True kret :=
  h Γ fp C U slots N kj kretP khalt kret
    ⟨env.pow, env.jt, env.self, env.pcLt, env.frameLt, env.main, env.entLt, env.pre, env.post, env.consts⟩
    hfill hsh hself hsem hobl hret

end
end LeanVM.Compiler.CheckT
