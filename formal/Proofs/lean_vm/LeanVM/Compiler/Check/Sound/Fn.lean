/-
  LeanVM.Compiler.Check.Sound.Fn

  The soundness check is sound.
-/

module

public import LeanVM.Compiler.Check.Sound.Stmts
public import LeanVM.Compiler.Check.Sound.Check
import all LeanVM.Compiler.Check.Sound.Parts
import all LeanVM.Compiler.Check.Sound.Check

/-!
# The soundness check is sound

`chkBT_ok`: a block the check accepts means its statements. The only hypotheses on the lookups are `hP` and `hR`: they
agree with the places. The arms of a `match` go through `ArmsP`, whose runs glue (`ArmsP.append`), as do stages
(`chain_last`, `chain_cons`) and pieces of a body (`Seg.append`): `Sound/PiecesSound.lean` checks each in its own
declaration.
-/

namespace LeanVM.Compiler.CheckT

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Compiler LeanVM.Compiler.CheckS

@[expose] public section

/-! ## The lookup and the learning -/

section
variable {κ : ℕ} {Γ : Site κ} {fp : K} {G : VMap Loc} {R : V → Nat} {F : Places} {W : Nat}

theorem learnW_ok {f : Facts} {o : LOp} {k : Facts → Bool} (h : learnW W f o k = true) :
    ∃ f', k f' = true ∧ (Ok Γ fp f → OpRel Γ fp o → Ok Γ fp f') := by
  have triv : k f = true → ∃ f', k f' = true ∧ (Ok Γ fp f → OpRel Γ fp o → Ok Γ fp f') :=
    fun h => ⟨f, h, fun h _ => h⟩
  have bi : ∀ b, (bif b then CheckS.learn f o k else k f) = true →
      ∃ f', k f' = true ∧ (Ok Γ fp f → OpRel Γ fp o → Ok Γ fp f') := fun b h => by
    cases b
    · exact triv h
    · exact learn_ok h
  cases o with
  | set => exact bi _ h
  | xor => exact bi _ h
  | mul => exact bi _ h
  | deref => exact bi _ h
  | _ => exact triv h

/-- `R` as a lookup. -/
def ofR (R : V → Nat) : Places := fun v =>
  bif Nat.ble 1 (R v) && Nat.ble (R v) 1048575 then some (.cell (R v)) else none

theorem ofR_ok (hR : ∀ v n, R v = n → 1 ≤ n → n ≤ 1048575 → G[v]? = some (.cell n)) (v : V) (l : Loc)
    (h : ofR R v = some l) : G[v]? = some l := by
  unfold ofR at h
  cases hb : (Nat.ble 1 (R v) && Nat.ble (R v) 1048575) <;> rw [hb] at h
  · cases h
  · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hb
    cases h
    exact hR _ _ rfl hb.1 hb.2

theorem rAt_ofR {v : V} {x : Cell} (h : rAt R v x = true) : ofR R v = some (.cell x) := by
  simp only [rAt, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨rfl, h1, h2⟩ := h
  simp [ofR, h1, h2]

theorem rAt_isAt {v : V} {x : Cell} (h : rAt R v x = true) : isAt (ofR R) v x = true := by
  simp [isAt, rAt_ofR h]

theorem rAt_cellIs {f : Facts} {v : V} {x : Cell} (h : rAt R v x = true) : cellIs (ofR R) f v x = true := by
  simp [cellIs, offs, rAt_ofR h]

theorem rAt_offs {f : Facts} {v : V} {x : Cell} (h : rAt R v x = true) : offs (ofR R) f v x = some 0 := by
  simp [offs, rAt_ofR h]

theorem rAre_cellsAre {f : Facts} : ∀ {vs : List V} {cs : List Cell}, rAre R vs cs = true →
    cellsAre (ofR R) f vs cs = true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [rAre] at h
  | _ :: _, [], h => by simp [rAre] at h
  | v :: vs, c :: cs, h => by
    simp only [rAre, Bool.and_eq_true] at h
    rw [cellsAre, Bool.and_eq_true]
    exact ⟨rAt_cellIs h.1, rAre_cellsAre h.2⟩

theorem rAre_areAt : ∀ {vs : List V} {cs : List Cell}, rAre R vs cs = true → areAt (ofR R) vs cs = true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [rAre] at h
  | _ :: _, [], h => by simp [rAre] at h
  | v :: vs, c :: cs, h => by
    simp only [rAre, Bool.and_eq_true] at h
    rw [areAt, Bool.and_eq_true]
    exact ⟨rAt_isAt h.1, rAre_areAt h.2⟩

theorem rRun_runAt : ∀ {vs : List V} {b : ℕ}, rRun R vs b = true → runAt (ofR R) vs b = true
  | [], _, _ => rfl
  | v :: vs, b, h => by
    simp only [rRun, Bool.and_eq_true] at h
    rw [runAt, Bool.and_eq_true, natSeqK_eq]
    exact ⟨rAt_isAt h.1, rRun_runAt h.2⟩

/-- The fast comparison is the general one, on the lookup by `R`. -/
theorem fastOp_miOp {f : Facts} {m : Mi} {o : LOp} (h : fastOp R f m o = true) : miOp (ofR R) f m o = true := by
  unfold fastOp at h
  split at h
  · split at h
    · split at h
      · simp only [Bool.and_eq_true] at h
        simp only [miOp, Bool.and_eq_true]
        exact ⟨rAt_cellIs h.1, h.2⟩
      · cases h
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      simp only [miOp, Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨rAt_cellIs h.1, .inl ⟨rAt_cellIs h.2.1, rAt_cellIs h.2.2⟩⟩
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      simp [miOp, rAt_offs h.1, rAt_offs h.2.1, rAt_offs h.2.2, sumIs]
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨h1, rfl, h2⟩ := h
      simp [miOp, rAt_offs h1, rAt_cellIs h2, sumIs]
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      simp only [miOp, Bool.and_eq_true]
      exact ⟨h.2.2, rAt_cellIs h.1, rAt_cellIs h.2.1⟩
    · cases h
  · cases h
  · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      simp only [miOp, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨sameFlags_eq h3, rAre_cellsAre h2, h4, rRun_runAt h1⟩
    · cases h

section
variable (hP : ∀ v l, F v = some l → G[v]? = some l)
  (hR : ∀ v n, R v = n → 1 ≤ n → n ≤ 1048575 → G[v]? = some (.cell n))
include hP hR

theorem cellT_ok {f : Facts} {v : V} {x : Cell} (h : cellT R F f v x = true) (hf : Ok Γ fp f) :
    wd Γ.L fp x = valP Γ.L fp G v := by
  rcases cond_elim h with ⟨h, -⟩ | ⟨-, h⟩
  · exact cellIs_ok (ofR_ok hR) (rAt_cellIs h) hf
  · exact cellIs_ok hP h hf

theorem cellsT_ok {f : Facts} (hf : Ok Γ fp f) {vs : List V} {cs : List Cell} (h : cellsT R F f vs cs = true) :
    List.Forall₂ (fun v n => wd Γ.L fp n = valP Γ.L fp G v) vs cs := by
  rcases cond_elim h with ⟨h, -⟩ | ⟨-, h⟩
  · exact cellsAre_ok (ofR_ok hR) hf (rAre_cellsAre h)
  · exact cellsAre_ok hP hf h

theorem areT_ok {vs : List V} {cs : List Cell} (h : areT R F vs cs = true) :
    List.Forall₂ (fun v n => G[v]? = some (.cell n)) vs cs := by
  rcases cond_elim h with ⟨h, -⟩ | ⟨-, h⟩
  · exact areAt_ok (ofR_ok hR) (rAre_areAt h)
  · exact areAt_ok hP h

theorem runT_map {vs : List V} {base : ℕ} (h : runT R F vs base = true) :
    vs.map (valP Γ.L fp G) = frameWords Γ.L fp base vs.length := by
  rcases cond_elim h with ⟨h, -⟩ | ⟨-, h⟩
  · exact runAt_map (ofR_ok hR) (rRun_runAt h)
  · exact runAt_map hP h

end

/-! ## Instructions -/

section
variable (hP : ∀ v l, F v = some l → G[v]? = some l)
  (hR : ∀ v n, R v = n → 1 ≤ n → n ≤ 1048575 → G[v]? = some (.cell n))
  (hpow : Γ.l.PowOk) (hfr : Γ.frame < 2 ^ 128)

include hpow hfr in
theorem passW_ok {h : List LHint} {o : LOp} {f : Facts} {k : Facts → Bool} (hp : plain o = true)
    (hl : learnW W f o k = true) : ∃ f', k f' = true ∧ StepF Γ fp f f' [.op h o] True := by
  obtain ⟨f', hk, hf'⟩ := learnW_ok (Γ := Γ) (fp := fp) hl
  refine ⟨f', hk, fun s hs => ⟨h, o, List.mem_singleton.mp hs⟩, fun pos N kj kretP khalt hf hs => ?_⟩
  obtain ⟨hr, hN⟩ := opSem_plain hpow hfr hp (show OpSem Γ fp o N kj from hs)
  exact ⟨hf' hf hr, trivial, hN⟩

include hP hR hpow hfr in
theorem miStepT_ok {main : Bool} (hm : main = true → fp = 1) {m : Mi} : ∀ (ps : List PStmt)
    (f : Facts) (k : Cont), miStepT R F W main m ps f k = true →
    ∃ ps' f', k ps' f' = true ∧ ∃ qs, ps = qs ++ ps' ∧
      StepF Γ fp f f' qs (m.Holds Γ.L.read (valP Γ.L fp G)) := by
  have pool : ∀ ps f (k : Cont), miPool F main f m = true → k ps f = true →
      ∃ ps' f', k ps' f' = true ∧ ∃ qs, ps = qs ++ ps' ∧
        StepF Γ fp f f' qs (m.Holds Γ.L.read (valP Γ.L fp G)) := fun ps f k h hk =>
    ⟨ps, f, hk, [], rfl, opsOnly_nil, fun _ _ _ _ _ hf hs => ⟨hf, miPool_ok hP hm h hf, hs⟩⟩
  have take : ∀ {F' : Places}, (∀ v l, F' v = some l → G[v]? = some l) → ∀ hh o ps f (k : Cont),
      miOp F' f m o = true → (learnW W f o fun f => k ps f) = true →
      ∃ ps' f', k ps' f' = true ∧ ∃ qs, PStmt.op hh o :: ps = qs ++ ps' ∧
        StepF Γ fp f f' qs (m.Holds Γ.L.read (valP Γ.L fp G)) := by
    intro F' hP' hh o ps f k hc h
    obtain ⟨f', hk, hf'⟩ := learnW_ok (Γ := Γ) (fp := fp) h
    refine ⟨ps, f', hk, [.op hh o], rfl, fun s hs => ⟨hh, o, List.mem_singleton.mp hs⟩,
      fun pos N kj kretP khalt hf hs => ?_⟩
    obtain ⟨hr, hN⟩ := opSem_mi hpow hfr hc hf (show OpSem Γ fp o N kj from hs)
    exact ⟨hf' hf hr, miOp_ok hP' hc hf hr, hN⟩
  intro ps
  induction ps with
  | nil =>
    intro f k h
    rw [miStepT, Bool.and_eq_true] at h
    exact pool _ _ _ h.1 h.2
  | cons s ps ih =>
    intro f k h
    unfold miStepT at h
    split at h
    · next hh o =>
      rcases cond_elim h with ⟨hc, h⟩ | ⟨-, h⟩
      · exact take (ofR_ok hR) _ _ _ _ _ (fastOp_miOp hc) h
      · rcases cond_elim h with ⟨hc, h⟩ | ⟨-, h⟩
        · exact take hP _ _ _ _ _ hc h
        · rcases cond_elim h with ⟨hc, h⟩ | ⟨-, h⟩
          · exact pool _ _ _ hc h
          · rw [Bool.and_eq_true] at h
            obtain ⟨f1, hk, h1⟩ := passW_ok (fp := fp) (h := hh) hpow hfr h.1 h.2
            obtain ⟨ps', f', hk', qs, rfl, h2⟩ := ih _ _ hk
            exact ⟨ps', f', hk', _, rfl, (h1.trans h2).imp fun h => h.2⟩
    · rw [Bool.and_eq_true] at h
      exact pool _ _ _ h.1 h.2

include hP hR hpow hfr in
theorem miStepsT_ok {main : Bool} (hm : main = true → fp = 1) : ∀ (ms : List Mi) (ps : List PStmt)
    (f : Facts) (k : Cont), miStepsT R F W main ms ps f k = true →
    ∃ ps' f', k ps' f' = true ∧ ∃ qs, ps = qs ++ ps' ∧
      StepF Γ fp f f' qs (∀ m ∈ ms, m.Holds Γ.L.read (valP Γ.L fp G))
  | [], ps, f, k, h => ⟨ps, f, h, [], rfl, StepF.nil.imp fun _ _ h => nomatch h⟩
  | m :: ms, ps, f, k, h => by
    obtain ⟨ps1, f1, hk1, q1, rfl, h1⟩ := miStepT_ok hP hR hpow hfr hm _ _ _ h
    obtain ⟨ps2, f2, hk2, q2, rfl, h2⟩ := miStepsT_ok hm ms _ _ _ hk1
    refine ⟨ps2, f2, hk2, q1 ++ q2, by rw [List.append_assoc], (h1.trans h2).imp fun h => ?_⟩
    rw [List.forall_mem_cons]
    exact h

include hpow hfr in
theorem skipT_ok : ∀ (ps : List PStmt) (f : Facts) (k : Cont), skipT W ps f k = true →
    ∃ ps' f', k ps' f' = true ∧ ∃ qs, ps = qs ++ ps' ∧ StepF Γ fp f f' qs True := by
  intro ps
  induction ps with
  | nil => exact fun f k h => ⟨[], f, h, [], rfl, StepF.nil⟩
  | cons s ps ih =>
    intro f k h
    unfold skipT at h
    split at h
    · next hh o =>
      rw [Bool.and_eq_true] at h
      obtain ⟨f1, hk, h1⟩ := passW_ok (fp := fp) (h := hh) hpow hfr h.1 h.2
      obtain ⟨ps', f', hk', qs, rfl, h2⟩ := ih _ _ hk
      exact ⟨ps', f', hk', _, rfl, (h1.trans h2).imp fun h => h.2⟩
    · exact ⟨_, f, h, [], rfl, StepF.nil⟩

end
end

/-! ## Blocks -/

section

variable {κ : ℕ} (Γ : Site κ) (fp : K) (G : VMap Loc) (ctx : Ctx) (C : CallRel)
  (U : FnId → List E → Prop) (slots : Array KVal) (B : ℕ)
variable (shared : List (List FnId × Nat)) (R : V → Nat) (F : Places) (W : Nat)

/-- The check of a block is sound. -/
def BlockOK (ss : List Stmt) : Prop :=
  ∀ ps f k, chkBT ctx shared R F W ss none ps f k = true → RunP Γ fp G ctx C U slots B ss ps f k

/-- What the checks inside a statement give. -/
def SubOK : Stmt → Prop
  | .ite _ z nz => BlockOK Γ fp G ctx C U slots B shared R F W z ∧ BlockOK Γ fp G ctx C U slots B shared R F W nz
  | .match_ _ arms => ∀ arm ∈ arms, BlockOK Γ fp G ctx C U slots B shared R F W arm
  | _ => True

/-- The stages of `o` are those of `match x arms` and of the `match`es `ms` after it. -/
def ChainT (x : V) (arms : List (List Stmt)) (ms : List Stmt) (f : Facts) (o : Open) : Prop :=
  Ok Γ fp f → wd Γ.L fp o.one = 1 → wd Γ.L fp o.sfp = ofK fp →
    ∃ nf F' blocks Sg, o.firsts = nf :: F' ∧ o.stages = blocks :: Sg ∧
      TailOK Γ fp G ctx C U slots B o.join nf x arms ms F' blocks Sg

/-- The check of a block that goes on with the chain `o`: its first `match`es are the chain's. -/
def OpenP (ss : List Stmt) (ps : List PStmt) (f : Facts) (k : Cont) (o : Open) : Prop :=
  ∃ x arms ms rest, ss = .match_ x arms :: (ms ++ rest) ∧
    ChainT Γ fp G ctx C U slots B x arms ms f o ∧ RunP Γ fp G ctx C U slots B rest ps f k

def OpenOK (ss : List Stmt) : Prop :=
  ∀ o ps f k, chkBT ctx shared R F W ss (some o) ps f k = true → OpenP Γ fp G ctx C U slots B ss ps f k o

end

variable {κ : ℕ} {Γ : Site κ} {fp : K} {G : VMap Loc} {ctx : Ctx} {C : CallRel}
  {U : FnId → List E → Prop} {slots : Array KVal} {B : ℕ}

variable {shared : List (List FnId × Nat)} {R : V → Nat} {F : Places} {W : Nat}

/-! ## Arms -/

theorem arms_ok {f : Facts} {ex exL : Exit} (hf : Ok Γ fp f) :
    ∀ (arms : List (List Stmt)) (bs : List (List PStmt)),
    (∀ arm ∈ arms, BlockOK Γ fp G ctx C U slots B shared R F W arm) →
    chkArmsT ctx shared R F W arms bs f ex exL = true → ArmsP Γ fp G ctx C U slots B ex exL arms bs
  | [], bs, _, h => by
    unfold chkArmsT at h
    split at h
    · trivial
    · cases h
  | a :: as, bs, ih, h => by
    unfold chkArmsT at h
    split at h
    · cases h
    · next b bs =>
      rw [Bool.and_eq_true] at h
      exact ⟨(ih a List.mem_cons_self _ _ _ h.1).block hf,
        arms_ok hf as bs (fun a ha => ih a (List.mem_cons_of_mem _ ha)) h.2⟩

/-- **The last stage of a chain**, from its arms. -/
theorem chain_last {x : V} {arms : List (List Stmt)} {f : Facts} {join one sfp : Cell} {nf : ℕ}
    {blocks : List (List PStmt)}
    (h : Ok Γ fp f → ArmsP Γ fp G ctx C U slots B (.join join one sfp) .last arms blocks) :
    ChainT Γ fp G ctx C U slots B x arms [] f ⟨join, one, sfp, [nf], [blocks]⟩ :=
  fun hf hone hsfp => ⟨nf, [], blocks, [], rfl, rfl,
    tail_closed hone hsfp (h hf)⟩

/-- **A stage before the rest of its chain.** -/
theorem chain_cons (env : PlaceEnv Γ fp ctx C U slots B) {x x' : V} {arms arms' : List (List Stmt)}
    {ms : List Stmt} {f : Facts} {join one sfp lx : Cell} {nf0 nf : ℕ} {fs : List ℕ}
    {blocks : List (List PStmt)} {stages : List (List (List PStmt))} (hx : G[x']? = some (.cell lx))
    (h : Ok Γ fp f → ArmsP Γ fp G ctx C U slots B (.next lx nf one sfp) (.next lx nf one sfp) arms blocks)
    (hc : ChainT Γ fp G ctx C U slots B x' arms' ms f ⟨join, one, sfp, nf :: fs, stages⟩) :
    ChainT Γ fp G ctx C U slots B x arms (.match_ x' arms' :: ms) f
      ⟨join, one, sfp, nf0 :: nf :: fs, blocks :: stages⟩ := by
  intro hf hone hsfp
  obtain ⟨nf', F', blocks', Sg, h1, h2, ht⟩ := hc hf hone hsfp
  dsimp only at h1 h2 ht
  cases h1
  subst h2
  exact ⟨nf0, nf :: fs, blocks, blocks' :: Sg, rfl, rfl,
    tail_open hone hsfp env (valP_of_cell hx).symm (h hf) ht⟩

section

variable (hP : ∀ v l, F v = some l → G[v]? = some l)
  (hR : ∀ v n, R v = n → 1 ≤ n → n ≤ 1048575 → G[v]? = some (.cell n))
  (env : PlaceEnv Γ fp ctx C U slots B)

include hP env in
/-- One stage of a chain, then the block after it. -/
theorem stage_ok {x : V} {arms : List (List Stmt)} {ss : List Stmt} {ps : List PStmt} {f : Facts}
    {k : Cont} {o : Open} (ih : ∀ arm ∈ arms, BlockOK Γ fp G ctx C U slots B shared R F W arm)
    (ihB : BlockOK Γ fp G ctx C U slots B shared R F W ss)
    (ihO : OpenOK Γ fp G ctx C U slots B shared R F W ss)
    (h : stageOk F (nextSel ss) (fun e e' bs => chkArmsT ctx shared R F W arms bs f e e')
      (fun o => chkBT ctx shared R F W ss o ps f k) o = true) :
    OpenP Γ fp G ctx C U slots B (.match_ x arms :: ss) ps f k o := by
  obtain ⟨join, one, sfp, firsts, stages⟩ := o
  unfold stageOk at h
  dsimp only at h
  split at h
  · next nf blocks =>
    rw [Bool.and_eq_true] at h
    exact ⟨x, arms, [], ss, rfl, chain_last fun hf => arms_ok hf arms blocks ih h.1, ihB _ _ _ h.2⟩
  · next nf0 nf fs blocks b' stages =>
    split at h
    · next x' hx' =>
      split at h
      · next lx hlx =>
        rw [Bool.and_eq_true] at h
        obtain ⟨x'', arms'', ms, rest, rfl, hc, hr⟩ := ihO _ _ _ _ h.2
        obtain rfl : x'' = x' := by simpa [nextSel] using hx'
        exact ⟨x, arms, .match_ x'' arms'' :: ms, rest, rfl,
          chain_cons env (hP _ _ hlx) (fun hf => arms_ok hf arms blocks ih h.1) hc, hr⟩
      · cases h
    · cases h
  · cases h

/-! ## Statements -/

include env in
/-- After the instructions before a statement, one placed statement. -/
theorem node_of {s : Stmt} {ss : List Stmt} {ps : List PStmt} {f : Facts} {K k : Cont}
    (h : skipT W ps f k = true)
    (hk : ∀ ps f, k ps f = true → ∃ st ps', ps = st :: ps' ∧ K ps' f = true ∧
      MeansF Γ fp ctx slots B f f [st] (Obl C U Γ.L.read (valP Γ.L fp G) s)
        (StmtS C Γ.L.read (valP Γ.L fp G) s ss)) :
    NodeP Γ fp G ctx C U slots B s ss ps f K := by
  obtain ⟨ps1, f1, h1, qs, rfl, hs⟩ := skipT_ok (Γ := Γ) (fp := fp) env.pow env.frameLt _ _ _ h
  obtain ⟨st, ps', rfl, h2, hm⟩ := hk _ _ h1
  exact ⟨ps', f1, h2, qs ++ [st], by simp, hs.means fun _ => hm⟩

variable {bare : Bool} {nx : Option V} {K : Option Open → Cont} {ss : List Stmt}
  {ps : List PStmt} {f : Facts}

include hP hR env in
theorem atom_ok {a : Atom} (h : chkST ctx shared R F W (.atom a) bare nx none ps f K = true) :
    NodeP Γ fp G ctx C U slots B (.atom a) ss ps f (K none) := by
  unfold chkST at h
  obtain ⟨ps', f', hk, qs, rfl, hs⟩ := miStepsT_ok hP hR env.pow env.frameLt env.main _ _ _ _ h
  refine ⟨ps', f', hk, qs, rfl, ?_⟩
  intro pos N kj kretP khalt g next kret hf _ _ hsem hG hnext _ _
  obtain ⟨hf', ha, hN⟩ := hs.2 _ _ _ _ _ hf hsem
  have ha := atomMi_ok a ha
  exact ⟨ha, hnext hf' hN (hG ha)⟩

include hP hR env in
theorem ite_ok {c : V} {z nz : List Stmt} (ih : SubOK Γ fp G ctx C U slots B shared R F W (.ite c z nz))
    (h : chkST ctx shared R F W (.ite c z nz) bare nx none ps f K = true) :
    NodeP Γ fp G ctx C U slots B (.ite c z nz) ss ps f (K none) := by
  unfold chkST at h
  refine node_of env h fun ps f h => ?_
  split at h
  · next hints lc bdest sfp zero hasElse edest one nonzero ps =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hs, hz, hn, hk⟩ := h
    refine ⟨_, ps, rfl, hk, MeansF.of_block fun hf => ?_⟩
    have hc := cellT_ok hP hR hc hf
    have hs := isSelfFp_ok env.main hs hf
    obtain ⟨b1, t1, h1, ht1, hb1⟩ := (ih.1 _ _ _ hz).block hf
    obtain rfl : t1 = [] := ht1
    rw [List.append_nil] at h1
    subst h1
    cases hasElse with
    | true =>
      rw [Bool.and_eq_true] at hn
      obtain ⟨b2, t2, h2, ht2, hb2⟩ := (ih.2 _ _ _ hn.2).block hf
      obtain rfl : t2 = [] := ht2
      rw [List.append_nil] at h2
      subst h2
      exact ite_sem_else env hc hs (isOne_ok hn.1 hf) hb1 hb2
    | false =>
      obtain rfl : nz = [] := List.isEmpty_iff.mp hn
      exact ite_sem env hc hs hb1
  · cases h

include hP hR env in
theorem call_ok {g : FnId} {args rets : List V}
    (h : chkST ctx shared R F W (.call g args rets) bare nx none ps f K = true) :
    NodeP Γ fp G ctx C U slots B (.call g args rets) ss ps f (K none) := by
  unfold chkST at h
  refine node_of env h fun ps f h => ?_
  split at h
  · next hints c ps =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, ht, hs, ho, ha, hr, hk⟩ := h
    obtain ⟨rfl, hcal⟩ := callOk_ok hc
    refine ⟨_, ps, rfl, hk, ?_⟩
    intro pos N kj kretP khalt g next kret hf hB _ hsem hG hnext _ _
    have ha := cellsT_ok hP hR hf ha
    have hr := areT_ok hP hR hr
    have ht : c.tail = false := by simpa using ht
    rw [forall₂_len ha, forall₂_len hr] at hcal
    have hnode := call_node env (by simpa [blockSize] using hB) hcal (fun h => by rw [ht] at h; cases h)
      (fun _ => isSelfFp_ok env.main hs hf) hsem
    have ha := forall₂_cells ha
    have hr := map_valP_cells (L := Γ.L) (fp := fp) hr
    obtain ⟨hU, hg⟩ : U c.callee (args.map (valP Γ.L fp G)) ∧
      (C c.callee (args.map (valP Γ.L fp G)) (rets.map (valP Γ.L fp G)) → g) := hG
    obtain ⟨hC, hN⟩ := hnode.2.2 (by rw [isOne_ok ho hf]; exact one_ne_zero) (ha ▸ hU)
    rw [ha, ← hr] at hC
    rw [ht] at hN
    exact ⟨hC, hnext hf hN (hg hC)⟩
  · cases h

include hP hR env in
theorem callIf_ok {c : V} {g : FnId} {args : List V} (hb : bare = bareRet ss)
    (h : chkST ctx shared R F W (.callIf c g args) bare nx none ps f K = true) :
    NodeP Γ fp G ctx C U slots B (.callIf c g args) ss ps f (K none) := by
  unfold chkST at h
  refine node_of env h fun ps f h => ?_
  split at h
  · next hints cs ps =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, ht, hr, ho, ha, hk⟩ := h
    obtain ⟨rfl, hcal⟩ := callOk_ok hc
    refine ⟨_, ps, rfl, hk, ?_⟩
    intro pos N kj kretP khalt g next kret hf hB _ hsem hG hnext hret hesc
    have ha := cellsT_ok hP hR hf ha
    have hr : cs.rets = [] := List.isEmpty_iff.mp hr
    rw [forall₂_len ha] at hcal
    have htl : cs.tail = true → bare = true ∧ ctx.retCells = 0 ∧ cs.sfp = 1 ∧ cs.back = 0 := fun h => by
      simpa only [h, Bool.cond_true, Bool.and_eq_true, Nat.beq_eq] using ht
    have hnode := call_node env (by simpa [blockSize] using hB) (by rw [hr]; exact hcal) (fun h => ⟨hr, (htl h).2.2⟩)
      (fun h => by rw [h] at ht; exact isSelfFp_ok env.main ht hf) hsem
    refine callIf_finish (cellT_ok hP hR ho hf) (forall₂_cells ha) (by rw [hr] at hnode; exact hnode) hG
      (fun hN hg => hnext hf hN hg) fun h hkr => ?_
    obtain ⟨hbare, hrc, -⟩ := htl h
    have := hret (Or.inr hkr)
    rw [retWords, hrc] at this
    exact hesc (bareRet_ok (hb ▸ hbare)) this
  · next hints callee nfp entry oc one las consts ps =>
    simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, hid, hcal, ⟨hbr, hrc⟩, ho, hn, hoc, ha, rfl, hk⟩ := h
    refine ⟨_, ps, rfl, hk, ?_⟩
    intro pos N kj kretP khalt g next kret hf _ _ hsem hG hnext hret hesc
    have ha := cellsT_ok hP hR hf ha
    rw [forall₂_len ha] at hcal
    have hcs := env.consts.imp_left fun h =>
      nextConsts_words (las := las) (consts := constsOf ctx.loops callee) (by rw [hid]; exact h)
    have hnode := loopNext_node env hcal (isOne_ok ho hf) (isNext_ok env hn hf) hcs hsem
    refine callIf_finish (tail := true) (cellT_ok hP hR hoc hf) (forall₂_cells ha) hnode hG
      (fun hN hg => hnext hf hN hg) fun _ hkr => ?_
    have := hret (Or.inr hkr)
    rw [retWords, hrc] at this
    exact hesc (bareRet_ok (hb ▸ hbr)) this
  · cases h

include hP hR env in
theorem dispatch_ok (hsh : ∀ p ∈ shared, ∀ j (h : j < p.1.length),
      slots[p.2 + j]? = some (.entry p.1[j])) {x : V} {fs : List FnId} {args rets : List V}
    (h : chkST ctx shared R F W (.dispatch x fs args rets) bare nx none ps f K = true) :
    NodeP Γ fp G ctx C U slots B (.dispatch x fs args rets) ss ps f (K none) := by
  unfold chkST at h
  refine node_of env h fun ps f h => ?_
  split at h
  · next hints cs nfp back lx entry one sfp first las lrs ps =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨rfl, hmem, hcal, ho, hs, hx, ha, hr, hk⟩ := h
    refine ⟨_, ps, rfl, hk, ?_⟩
    intro pos N kj kretP khalt g next kret hf hB _ hsem hG hnext _ _
    have ha := cellsT_ok hP hR hf ha
    have hr := areT_ok hP hR hr
    have hB' : pos + (las.length + 6 + lrs.length) ≤ B := by simpa [blockSize, stmtSize] using hB
    obtain ⟨⟨j, hj, hxj⟩, hU, hg⟩ := hG
    have hae := forall₂_cells ha
    have hre := map_valP_cells (L := Γ.L) (fp := fp) hr
    obtain ⟨hC, hN⟩ := dispatch_node env hB'
      (fun f hf' => by rw [← forall₂_len ha, ← forall₂_len hr]; exact hcal f hf')
      (isOne_ok ho hf) (isSelfFp_ok env.main hs hf) hj
      ((cellT_ok hP hR hx hf).trans hxj) (hsh _ hmem j hj) (hae ▸ hU j hj hxj) hsem
    rw [hae, ← hre] at hC
    exact ⟨⟨j, hj, hxj, hC⟩, hnext hf hN (hg ⟨j, hj, hxj, hC⟩)⟩
  · cases h

include hP hR in
theorem retT_ok {vs : List V} (h : retT ctx R F vs = true) :
    vs.map (valP Γ.L fp G) = retWords Γ fp ctx := by
  rw [retT, Bool.and_eq_true, Nat.beq_eq] at h
  rw [runT_map hP hR h.2, h.1, retWords]

include hP hR env in
theorem ret_ok {vs : List V} (h : chkST ctx shared R F W (.ret vs) bare nx none ps f K = true) :
    NodeP Γ fp G ctx C U slots B (.ret vs) ss ps f (K none) := by
  unfold chkST at h
  refine node_of env h fun ps f h => ?_
  split at h
  · next hints one ps =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨-, ho, hr, hk⟩ := h
    refine ⟨_, ps, rfl, hk, ?_⟩
    intro pos N kj kretP khalt g next kret hf _ _ hsem _ _ hret _
    obtain ⟨c, hc', hkr⟩ := hsem
    have hne : c ≠ 0 := by
      rw [← wd_of_read hc', isOne_ok ho hf]
      exact one_ne_zero
    show kret (vs.map (valP Γ.L fp G))
    rw [retT_ok hP hR hr]
    exact hret (Or.inr (hkr hne))
  · next hints one dest ps =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hm, hr, hk⟩ := h
    refine ⟨_, ps, rfl, hk, ?_⟩
    intro pos N kj kretP khalt g next kret _ _ _ _ _ _ hret _
    show kret (vs.map (valP Γ.L fp G))
    rw [retT_ok hP hR hr]
    exact hret (Or.inl hm)
  · cases h

/-! ## Blocks -/

theorem nodeRun {s : Stmt} {k : Cont} (h : NodeP Γ fp G ctx C U slots B s ss ps f
      (fun ps f => chkBT ctx shared R F W ss none ps f k))
    (ih : BlockOK Γ fp G ctx C U slots B shared R F W ss) :
    RunP Γ fp G ctx C U slots B (s :: ss) ps f k := by
  obtain ⟨ps1, f1, h1, q1, rfl, m1⟩ := h
  obtain ⟨ps2, f2, h2, q2, rfl, m2⟩ := ih _ _ _ h1
  exact ⟨ps2, f2, h2, q1 ++ q2, by rw [List.append_assoc], m1.cons m2⟩

include hP hR env in
theorem match_ok {x : V} {arms : List (List Stmt)} {k : Cont}
    (ih : ∀ arm ∈ arms, BlockOK Γ fp G ctx C U slots B shared R F W arm)
    (ihB : BlockOK Γ fp G ctx C U slots B shared R F W ss)
    (ihO : OpenOK Γ fp G ctx C U slots B shared R F W ss)
    (h : chkST ctx shared R F W (.match_ x arms) bare (nextSel ss) none ps f
      (fun o ps f => chkBT ctx shared R F W ss o ps f k) = true) :
    RunP Γ fp G ctx C U slots B (.match_ x arms :: ss) ps f k := by
  unfold chkST at h
  obtain ⟨ps1, f1, h1, qs, rfl, hs⟩ := skipT_ok (Γ := Γ) (fp := fp) env.pow env.frameLt _ _ _ h
  split at h1
  · next hints join lx entry one sfp firsts stages ps1 =>
    simp only [Bool.and_eq_true] at h1
    obtain ⟨hx, hsf, ho, hst⟩ := h1
    obtain ⟨x', arms', ms, rest, he, hc, ps2, f2, h2, q2, rfl, m2⟩ :=
      stage_ok (x := x) hP env ih ihB ihO hst
    obtain ⟨he, rfl⟩ := List.cons.inj he
    cases he
    refine ⟨ps2, f2, h2, qs ++ ([.chain hints join lx entry one sfp firsts stages] ++ q2),
      by simp, hs.means fun _ => ?_⟩
    refine MeansF.append (xs := .match_ x arms :: ms) (ys := rest) (MeansF.of_block fun hf => ?_) m2
    have hone := isOne_ok ho hf
    have hsfp := isSelfFp_ok env.main hsf hf
    obtain ⟨nf, F', blocks, Sg, h1, h2, ht⟩ := hc hf hone hsfp
    dsimp only at h1 h2 ht
    subst h1 h2
    exact chain_sem hone hsfp env (cellT_ok hP hR hx hf) ht
  · cases h1

/-- Nothing but a `match` goes on with a chain. -/
theorem chkST_some {s : Stmt} {o : Open} (h : chkST ctx shared R F W s bare nx (some o) ps f K = true) :
    ∃ x arms, s = .match_ x arms ∧
      stageOk F nx (fun e e' bs => chkArmsT ctx shared R F W arms bs f e e') (fun o => K o ps f) o = true := by
  cases s <;> unfold chkST at h
  case match_ x arms => exact ⟨x, arms, rfl, h⟩
  all_goals cases h

end

mutual
/-- **The check of a block is sound.** -/
theorem chkBT_ok (hP : ∀ v l, F v = some l → G[v]? = some l)
    (hR : ∀ v n, R v = n → 1 ≤ n → n ≤ 1048575 → G[v]? = some (.cell n))
    (env : PlaceEnv Γ fp ctx C U slots B)
    (hsh : ∀ p ∈ shared, ∀ j (h : j < p.1.length), slots[p.2 + j]? = some (.entry p.1[j])) :
    ∀ ss : List Stmt, BlockOK Γ fp G ctx C U slots B shared R F W ss ∧
      OpenOK Γ fp G ctx C U slots B shared R F W ss
  | [] => by
    refine ⟨fun ps f k h => ?_, fun o ps f k h => ?_⟩
    · exact ⟨ps, f, h, [], rfl, fun pos N kj kretP khalt g next kret hf _ _ hs hg hn _ => hn hf hs hg⟩
    · unfold chkBT at h
      cases h
  | s :: ss => by
    have ihs := chkST_ok hP hR env hsh s
    obtain ⟨ihB, ihO⟩ := chkBT_ok hP hR env hsh ss
    refine ⟨fun ps f k h => ?_, fun o ps f k h => ?_⟩ <;> unfold chkBT at h
    · cases s with
      | atom a => exact nodeRun (atom_ok hP hR env h) ihB
      | ite c z nz => exact nodeRun (ite_ok hP hR env ihs h) ihB
      | match_ x arms => exact match_ok hP hR env ihs ihB ihO h
      | call g args rets => exact nodeRun (call_ok hP hR env h) ihB
      | callIf c g args => exact nodeRun (callIf_ok hP hR env rfl h) ihB
      | dispatch x fs args rets => exact nodeRun (dispatch_ok hP hR env hsh h) ihB
      | ret vs => exact nodeRun (ret_ok hP hR env h) ihB
    · obtain ⟨x, arms, rfl, h⟩ := chkST_some h
      exact stage_ok hP env ihs ihB ihO h

theorem chkST_ok (hP : ∀ v l, F v = some l → G[v]? = some l)
    (hR : ∀ v n, R v = n → 1 ≤ n → n ≤ 1048575 → G[v]? = some (.cell n))
    (env : PlaceEnv Γ fp ctx C U slots B)
    (hsh : ∀ p ∈ shared, ∀ j (h : j < p.1.length), slots[p.2 + j]? = some (.entry p.1[j])) :
    ∀ s : Stmt, SubOK Γ fp G ctx C U slots B shared R F W s
  | .atom _ => trivial
  | .ite _ z nz => ⟨(chkBT_ok hP hR env hsh z).1, (chkBT_ok hP hR env hsh nz).1⟩
  | .match_ _ arms => chkArmsT_ok hP hR env hsh arms
  | .call _ _ _ => trivial
  | .callIf _ _ _ => trivial
  | .dispatch _ _ _ _ => trivial
  | .ret _ => trivial

theorem chkArmsT_ok (hP : ∀ v l, F v = some l → G[v]? = some l)
    (hR : ∀ v n, R v = n → 1 ≤ n → n ≤ 1048575 → G[v]? = some (.cell n))
    (env : PlaceEnv Γ fp ctx C U slots B)
    (hsh : ∀ p ∈ shared, ∀ j (h : j < p.1.length), slots[p.2 + j]? = some (.entry p.1[j])) :
    ∀ arms : List (List Stmt), ∀ arm ∈ arms,
    BlockOK Γ fp G ctx C U slots B shared R F W arm
  | [], _, h => nomatch h
  | a :: as, arm, h => by
    have h1 := (chkBT_ok hP hR env hsh a).1
    have h2 := chkArmsT_ok hP hR env hsh as
    rcases List.mem_cons.mp h with rfl | h
    · exact h1
    · exact h2 arm h
end

/-! ## The function -/

/-- **What a check of a placed function gives**: `PlacedSound` for the core function `fn` with `rets`
return cells, placed as `body`, the values where `G` says. -/
def SoundFn (loops : Loops) (sigs : FMap (Nat × Nat)) (shared : List (List FnId × Nat)) (G : VMap Loc)
    (fn : Core.Fn) (rets : Nat) (body : List PStmt) : Prop :=
  ∀ {κ : ℕ} (Γ : Site κ) (fp : K) (C : CallRel) (U : FnId → List E → Prop)
    (slots : Array KVal) (N : Prop) (kj : E → E → Prop) (kretP : Prop) (khalt : E → E → Prop)
    (kret : List E → Prop),
    PlaceEnv Γ fp (ctxT loops sigs fn.id fn.params.length rets) C U slots (blockSize body) →
    FillsIn slots (blockFills fn.id body 0) →
    (∀ p ∈ shared, ∀ j (h : j < p.1.length), slots[p.2 + j]? = some (.entry p.1[j])) →
    (fn.id ≠ 1 → wd Γ.L fp 2 = ofK fp) →
    PStmt.SemList Γ fp body 0 N kj kretP khalt →
    OblList C U Γ.L.read (valP Γ.L fp G) fn.body True →
    (fn.id = 1 ∨ kretP → kret (frameWords Γ.L fp (3 + fn.params.length) rets)) →
    fn.params.map (valP Γ.L fp G) = frameWords Γ.L fp 3 fn.params.length ∧
      Stmt.HoldsList C Γ.L.read (valP Γ.L fp G) fn.body True kret

/-- The pieces of a function: `body` from the facts `f` to `f'` means `ss`, wherever it is. -/
def Seg (ctx : Ctx) (shared : List (List FnId × Nat)) (G : VMap Loc) (f f' : Facts) (ss : List Stmt)
    (body : List PStmt) : Prop :=
  ∀ {κ : ℕ} (Γ : Site κ) (fp : K) (C : CallRel) (U : FnId → List E → Prop) (slots : Array KVal) (B : ℕ),
    PlaceEnv Γ fp ctx C U slots B →
    (∀ p ∈ shared, ∀ j (h : j < p.1.length), slots[p.2 + j]? = some (.entry p.1[j])) →
    MeansF Γ fp ctx slots B f f' body (OB Γ fp G C U ss) (HB Γ fp G C ss)

/-- **The pieces glue.** -/
theorem Seg.append {ctx : Ctx} {shared : List (List FnId × Nat)} {G : VMap Loc} {f f' f'' : Facts}
    {ss ss' : List Stmt} {b b' : List PStmt} (h : Seg ctx shared G f f' ss b) (h' : Seg ctx shared G f' f'' ss' b') :
    Seg ctx shared G f f'' (ss ++ ss') (b ++ b') :=
  fun Γ fp C U slots B env hsh => (h Γ fp C U slots B env hsh).append (h' Γ fp C U slots B env hsh)

/-- **A function from its body**, one piece of it or many glued. -/
theorem SoundFn.of_seg {loops : Loops} {sigs : FMap (Nat × Nat)} {shared : List (List FnId × Nat)} {G : VMap Loc}
    {fn : Core.Fn} {rets : Nat} {body : List PStmt} {f' : Facts} {F : Places}
    (hP : ∀ v l, F v = some l → G[v]? = some l) (hp : runAt F fn.params 3 = true)
    (h : Seg (ctxT loops sigs fn.id fn.params.length rets) shared G
      (initFacts (ctxT loops sigs fn.id fn.params.length rets)) f' fn.body body) :
    SoundFn loops sigs shared G fn rets body := by
  intro κ Γ fp C U slots N kj kretP khalt kret env hfill hsh hself hsem hobl hret
  exact ⟨runAt_map hP hp, h Γ fp C U slots _ env hsh 0 _ kj kretP khalt True True kret
    (initFacts_ok fun hm => hself (ne_of_beq_false hm))
    (by omega) hfill hsem hobl (fun _ _ _ => trivial) fun hk => hret (hk.imp (fun hm => eq_of_beq hm) id)⟩

end
end LeanVM.Compiler.CheckT
