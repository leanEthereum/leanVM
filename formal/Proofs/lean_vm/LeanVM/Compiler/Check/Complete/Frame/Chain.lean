/-
  LeanVM.Compiler.Check.Complete.Frame.Chain

  The check of a chain of two stages or more is right.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Branch

/-!
# Chains of two stages or more

`OpenOK`: the walk lemma of a block entered by an open chain. Its state is the one between two stages: every arm of the
stage before left by the jump through the table of the first stage left, at its selector. `stage_ok` proves one stage
from its arms' blocks and either the block after the chain or the open chain left; `head_ok` closes a chain at its head.
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

variable {κ₀ : ℕ}

/-! ## The arms of a stage -/

section Arms

variable {e : Env} {I : Inst} {st : CSt} {Φ : PF}

/-- The state of a summary, with the facts on cells of the state `s`. -/
def SmOK (I : Inst) (s : CSt) (m : Sm) (Φ : PF) : Prop := ∃ W L K, m = .fall W L K ∧ Inv I ⟨W, L, K, s.D, s.R⟩ Φ

/-- The state an arm ends in, with the facts on cells of the state it starts from. -/
theorem Inv.sm (h0 : Inv I st Φ) {a : CSt} {Φ1 : PF} (hl : Le Φ Φ1) (h : Inv I a Φ1) : SmOK I st a.sm Φ1 :=
  ⟨a.W, a.L, a.K, rfl, h.dom, h.occ, h.lv, h.k, fun n x hx => (h0.d n x hx).mono hl,
    fun n l hx q hq => (h0.r n l hx q hq).mono hl⟩

theorem SmOK.left {s : CSt} {m : Sm} (h : SmOK I s m Φ) (m1 : Sm) : SmOK I s (m.join m1) Φ := by
  obtain ⟨W, L, K, rfl, h⟩ := h
  cases m1 with
  | ret => exact ⟨W, L, K, rfl, h⟩
  | fall W1 L1 K1 =>
    refine ⟨_, _, _, rfl, fun n w hn => ⟨?_, (h.dom n w hn).2⟩, fun n hn => ?_, fun n hn => h.lv n ?_,
      fun i hn => h.k i ?_, h.d, h.r⟩
    · have := (h.dom n w hn).1
      simp only at this ⊢
      rw [Nat.testBit_or, this]; rfl
    · have := h.occ n hn
      simp only at this ⊢
      rw [Nat.testBit_or, this]; rfl
    · simp only at hn ⊢
      rw [Nat.testBit_and, Bool.and_eq_true] at hn; exact hn.1
    · simp only at hn ⊢
      rw [Nat.testBit_and, Bool.and_eq_true] at hn; exact hn.1

theorem Sm.join_comm (m m1 : Sm) : m.join m1 = m1.join m := by
  cases m <;> cases m1 <;> simp [Sm.join, Nat.lor_comm, Nat.land_comm]

theorem SmOK.right {s : CSt} {m : Sm} (h : SmOK I s m Φ) (m1 : Sm) : SmOK I s (m1.join m) Φ := by
  rw [Sm.join_comm]; exact h.left m1

/-- **An arm of an accepted run**: its walk from the state at the stage's head, how it leaves, and its summary in the
run's. -/
theorem ckRun_arm {ex exl : Leave} : ∀ (arms : List (List Stmt)) (blocks : List (List PStmt)) (m : Sm),
    ckRun e ex exl arms blocks st = some m → arms.length = blocks.length ∧
    ∀ j (hj : j < arms.length) (hjb : j < blocks.length), ∃ ra ma, ckL e arms[j] st blocks[j] = some ra ∧
      (if j + 1 = blocks.length then exl else ex).out e ra = some ma ∧
      ∀ s Φ, SmOK I s ma Φ → SmOK I s m Φ
  | [], [], _, _ => ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | [], _ :: _, _, h => by simp [ckRun] at h
  | _ :: _, [], _, h => by simp [ckRun] at h
  | a :: as, b :: bs, m, h => by
    rw [ckRun] at h
    split at h
    · next ra hra =>
      split at h
      · next ma hma =>
        split at h
        · next m1 hm1 =>
          cases h
          obtain ⟨hl, ih⟩ := ckRun_arm as bs m1 hm1
          refine ⟨by simp [hl], fun j hj hjb => ?_⟩
          cases j with
          | zero =>
            refine ⟨ra, ma, hra, ?_, fun _ _ h => h.left _⟩
            rw [isNil_iff, Bool.cond_eq_ite] at hma
            simpa using hma
          | succ j =>
            obtain ⟨rb, mb, h1, h2, h3⟩ := ih j (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hjb)
            exact ⟨rb, mb, h1, by simpa using h2, fun s Φ h => (h3 s Φ h).right _⟩
        · cases h
      · cases h
    · cases h

/-- What an arm that falls through leaves by, and its summary. -/
theorem out_join {jn one sfp : ℕ} {ps : List PStmt} {m : Sm} {c : Prop} [Decidable c]
    (h : (if c then Leave.fall else .join jn one sfp).out e (.fall st ps) = some m) :
    ps = (if c then [] else [.op [] (.jump one jn sfp)]) ∧ m = st.sm := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, Leave.out] at h ⊢
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · simp only [hc, ↓reduceIte, Leave.out] at h ⊢
    split at h
    · rw [Bool.cond_eq_ite] at h
      split at h
      · next hb =>
        cases h
        simp only [Bool.and_eq_true, Nat.beq_eq] at hb
        obtain ⟨rfl, rfl, rfl⟩ := hb
        exact ⟨rfl, rfl⟩
      · cases h
    · cases h

theorem out_next {x : V} {nf one sfp : ℕ} {ps : List PStmt} {m : Sm}
    (h : (Leave.next x nf one sfp).out e (.fall st ps) = some m) :
    ∃ lx c, ps = [.op [] (.slot lx nf c), .op [] (.jump one c sfp)] ∧ atCell e st x lx = true ∧ fr e st c = true ∧
      m = (st.wr c).sm := by
  simp only [Leave.out] at h
  split at h
  · next lx n c o d s =>
    rw [Bool.cond_eq_ite] at h
    split at h
    · next hb =>
      cases h
      simp only [Bool.and_eq_true, Nat.beq_eq] at hb
      obtain ⟨rfl, rfl, rfl, rfl, h1, h2⟩ := hb
      exact ⟨lx, d, rfl, h1, h2, rfl⟩
    · cases h
  · cases h

end Arms

section

variable {Γ : Site κ₀} {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
  {ctx : Compiler.Ctx} {e : Env} {I : Inst}

/-- The words of a stage whose picked arm returns, whatever the stages after it. -/
theorem stagesW_ret {C : (ℕ → E) → Prop} {blocks : List (List PStmt)} {stagesN : List (List (List PStmt))} {x : V}
    {arms : List (List Stmt)} {rest tl : List Stmt} {es : List Ev} {vs : List V} {i₀ q j : ℕ} {blk : List PStmt}
    (hj : j < blocks.length) (ha : j < arms.length) (hx : I.σ x = ofK (addressOfIndex j))
    (hne : ∀ i < j, I.σ x ≠ ofK (addressOfIndex i)) (hxS : ∀ σ', I.Same σ' → σ' x = I.σ x)
    (hB : BlkW Γ I ctx Ag cl C blocks[j] arms[j] [] (.ret es vs) i₀ (q + armsSize (blocks.take j))) :
    StagesW (Γ := Γ) (Ag := Ag) (cl := cl) (ctx := ctx) (I := I) C (blocks :: stagesN) blk
      (.match_ x arms :: rest) tl (.ret es vs) i₀ q (q + armsSize (blocks.take j)) := by
  obtain ⟨hs, hl, hh, hW⟩ := hB
  refine ⟨hs, hl, hh, fun hP hK Ψ hΨ σ' hσ kh ks next kj kret khalt hops hks hk => ?_⟩
  simp only [List.length_cons, List.take_succ_cons, wStages]
  refine wArms_pick blocks arms 0 q j hj ha (by rw [hxS σ' hσ]; simpa using hx)
    (fun i hi => by rw [hxS σ' hσ]; simpa using hne i hi) (by simp) rfl ?_
  rw [wL_eq_wLc]
  refine hW hP hK Ψ hΨ σ' hσ kh arms[j] ks _ _ kret khalt (fun o' ho' => hops o' ?_) (by simp) hks hk
  have h2 := armsOps_mem blocks q j hj o' ho'
  simp only [stagesOps, List.mem_append]
  exact Or.inl (Or.inl h2)

/-! ## The open chain -/

/-- The arm the selector `x` picks. -/
def Pick (I : Inst) (x : V) (j : ℕ) : Prop :=
  I.σ x = ofK (addressOfIndex j) ∧ ∀ i < j, I.σ x ≠ ofK (addressOfIndex i)

/-- The first instruction of the arm `j` of the first stage left, the stages from `q` on. -/
def Och.at (o : Och) (q j : ℕ) : ℕ := q + armsSize ((o.stages.headD []).take j)

/-- The chain's cells hold the join past the stages left, `1` and the frame pointer. -/
structure Cells (I : Inst) (Φ : PF) (o : Och) (q : ℕ) : Prop where
  join : Φ o.join = some (I.kw (.local (q + stagesSize o.stages)))
  one : Φ o.one = some 1
  sfp : Φ o.sfp = some I.fpw

theorem Cells.mono {Φ Φ1 : PF} {o : Och} {q : ℕ} (hl : Le Φ Φ1) (h : Cells I Φ o q) : Cells I Φ1 o q :=
  ⟨hl _ _ h.join, hl _ _ h.one, hl _ _ h.sfp⟩

/-- What the walk of `ss` from the open chain `o` at `q` asks of where they are: the stages left in the final placement,
their tables' slots filled, no more of them than statements, then `ps` for `Pre`. -/
structure OPre (Γ : Site κ₀) (Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop) (cl : List Call)
    (I : Inst) (o : Och) (ps : List PStmt) (ss : List Stmt) (out : Out) (i₀ q : ℕ) : Prop extends
    Pre Γ Ag cl I ps ss out i₀ (q + stagesSize o.stages) where
  sops : OpsIn I q (stagesOps o.stages q)
  sfills : ∀ f k i, (k, KVal.at f i) ∈ stagesFills f o.firsts o.stages q → ∀ σ' Ψ kh κ (L : MemoryImage κ),
    Ag σ' Ψ kh κ L → L.read (addressOfIndex (Γ.l.tablesBase + k)) = some (Γ.tgt i)
  len : o.stages.length ≤ ss.length
  le : q + stagesSize o.stages ≤ I.ops.length

/-- The result of the walk of `ss` from the open chain `o` at `q`, entered at the arm `j` of its first stage. -/
def OPost (Γ : Site κ₀) (Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop) (cl : List Call)
    (ctx : Compiler.Ctx) (e : Env) (I : Inst) (Φ : PF) (o : Och) (ps : List PStmt) (r : Res) (ss tl : List Stmt)
    (out : Out) (i₀ q j : ℕ) : Prop :=
  j < (o.stages.headD []).length ∧ ∃ blk ps1 Φ1, ps = blk ++ ps1 ∧ Le Φ Φ1 ∧
    StagesW (Γ := Γ) (Ag := Ag) (cl := cl) (ctx := ctx) (I := I) (Ext Φ1) o.stages blk ss tl out i₀ q (o.at q j) ∧
    (∀ v ∈ pathVals I.σ ss out, Good I Φ1 v) ∧ (∀ es, out = .fall es → ∃ st1, r = .fall st1 ps1 ∧ Inv I st1 Φ1) ∧
    RetCells e I out ∧ Bd I Φ1

variable (Γ Ag cl ctx e I) in
/-- **The statement of the walk lemma for a block entered by an open chain**, at the arm its first selector picks, the
selector in its cell. -/
def OpenOK (ss : List Stmt) : Prop := ∀ o st ps r Φ tl i₀ q x arms rest j, ss = .match_ x arms :: rest →
  ckO e ss o st ps = some r → Inv I st Φ → Cells I Φ o q → OPre Γ Ag cl I o ps ss (walk I.σ ss) i₀ q →
  Good I Φ x → Pick I x j → OPost Γ Ag cl ctx e I Φ o ps r ss tl (walk I.σ ss) i₀ q j

/-- The words a chain's cells give on the patched frames. -/
theorem fixed_fwd {st : CSt} {Φ Φ1 : PF} (h : Inv I st Φ) (hl : Le Φ Φ1) {n : ℕ} {w : E} (hn : Φ n = some w)
    {Ψ : ℕ → E} (hΨ : Ext Φ1 Ψ) (σ' : Val) (kh : ℕ → E × E) :
    n < I.size ∧ fwd I.hdr ⟨patchT I Ψ σ', kh⟩ n = w :=
  ⟨(h.dom n w hn).2.2.1, h.fwd hn (hΨ.mono hl) σ' kh⟩

/-- **One stage of an open chain**, from its arms' blocks, the block after it (`hB`, its last stage) and the open chain
left (`hO`). -/
theorem stage_ok (hS : SiteOK Γ Ag cl ctx e I) {x : V} {arms : List (List Stmt)} {ss : List Stmt}
    (ha : ∀ a ∈ arms, BlockOK Γ Ag cl ctx e I a) (hB : BlockOK Γ Ag cl ctx e I ss) (hO : OpenOK Γ Ag cl ctx e I ss) :
    OpenOK Γ Ag cl ctx e I (.match_ x arms :: ss) := by
  have hE := hS.toEnvOK
  intro o st ps r Φ tl i₀ q x0 arms0 rest0 j hss hc hi hcs hp hgx hpk
  cases hss
  obtain ⟨hxj, hne⟩ := hpk
  rw [ckO] at hc
  -- the walk of the statement is that of its picked arm
  have hns := hp.ns
  have hns1 : walk1 I.σ (.match_ x arms) ≠ .stuck := fun h => hns (by rw [walk, h]; rfl)
  obtain ⟨j1, hj, hxj1, hne1, hwj, hsel⟩ := walkArms_pick arms 0 (fun h => hns1 (by rw [walk1, h]))
  simp only [Nat.zero_add] at hxj1 hne1
  obtain rfl : j1 = j := pick_unique hxj1 hne1 hxj hne
  have hwo : walk1 I.σ (.match_ x arms) = walk I.σ arms[j1] := by rw [← hwj, walk1]
  have hu : x ∉ I.tmps := hp.uses x (by simp [Stmt.usesList, Stmt.uses])
  have hxS : ∀ σ', I.Same σ' → σ' x = I.σ x := fun σ' h => h x hu
  have hnsa : walk I.σ arms[j1] ≠ .stuck := hwo ▸ hns1
  have hw : walk I.σ (.match_ x arms :: ss) = (walk I.σ arms[j1]).seq (walk I.σ ss) := by rw [walk, hwo]
  have husa : ∀ v ∈ Stmt.usesList arms[j1], v ∉ I.tmps := fun v hv => hp.uses v (by
    simp only [Stmt.usesList, Stmt.uses, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inr (usesArms_get arms j1 hj v hv)))
  have htsa : ∀ v ∈ Stmt.tmpsList arms[j1], v ∈ I.tmps := fun v hv => hp.tmps v (by
    simp only [Stmt.tmpsList, Stmt.tmps, List.mem_append]
    exact Or.inl (tmpsArms_get arms j1 hj v hv))
  have huss : ∀ v ∈ Stmt.usesList ss, v ∉ I.tmps := fun v hv => hp.uses v (by
    simp only [Stmt.usesList, List.mem_append]; exact Or.inr hv)
  have htss : ∀ v ∈ Stmt.tmpsList ss, v ∈ I.tmps := fun v hv => hp.tmps v (by
    simp only [Stmt.tmpsList, List.mem_append]; exact Or.inr hv)
  obtain ⟨jn, one, sfp, firsts, stages⟩ := o
  obtain ⟨hcj, hco, hcf⟩ := hcs
  simp only at hcj hco hcf
  -- the picked arm, whatever the stage leaves by
  have arm : ∀ (blocks : List (List PStmt)) (Sg : List (List (List PStmt))) (ex exl : Leave) (m : Sm),
      stages = blocks :: Sg → ckRun e ex exl arms blocks st = some m →
      ∃ (hjb : j1 < blocks.length) (ra : Res) (ma : Sm),
        (if j1 + 1 = blocks.length then exl else ex).out e ra = some ma ∧
        (∀ s Φ, SmOK I s ma Φ → SmOK I s m Φ) ∧
        Post Γ Ag cl ctx e I Φ blocks[j1] ra arms[j1] [] (walk I.σ arms[j1]) i₀ (q + armsSize (blocks.take j1)) := by
    intro blocks Sg ex exl m hst hrun
    subst hst
    obtain ⟨hlen, hall⟩ := ckRun_arm (I := I) arms blocks m hrun
    have hjb : j1 < blocks.length := hlen ▸ hj
    obtain ⟨ra, ma, hra, hout, hsm⟩ := hall j1 hj hjb
    have hAo : OpsIn I q (armsOps blocks q) := by
      have := hp.sops; simp only [stagesOps] at this; exact this.left
    refine ⟨hjb, ra, ma, hout, hsm, ha _ (List.getElem_mem hj) _ _ _ Φ [] i₀ _ hra hi
      ⟨husa, htsa, hnsa, fun ev h => hp.es ev ?_, fun k hk => ?_, armsOps_in blocks q j1 hjb hAo, fun f k i hm =>
        hp.sfills f k i ?_⟩⟩
    · rw [hw]
      cases ho : walk I.σ arms[j1] with
      | stuck => exact absurd ho hnsa
      | ret es vs => rw [ho] at h; exact h
      | fall es =>
        rw [ho] at h
        have : walk I.σ ss ≠ .stuck := fun hs => hns (by rw [hw, ho, hs]; rfl)
        show ev ∈ outEs ((walk I.σ ss).pre es)
        rw [outEs_pre this]; exact List.mem_append_left _ h
    · have hcl := hp.cl k
      rw [hw] at hcl
      cases ho : walk I.σ arms[j1] with
      | stuck => exact absurd ho hnsa
      | ret es vs => rw [ho] at hcl hk; exact hcl hk
      | fall es =>
        rw [ho] at hcl hk
        have hs : walk I.σ ss ≠ .stuck := fun hs => hns (by rw [hw, ho, hs]; rfl)
        have hk1 : k < (calls es).length := hk
        have h1 : calls (outEs ((walk I.σ ss).pre es)) = calls es ++ calls (outEs (walk I.σ ss)) := calls_pre hs
        have h2 := hcl (by show k < (calls (outEs ((walk I.σ ss).pre es))).length; rw [h1, List.length_append]; omega)
        rw [h2]
        show (calls (outEs ((walk I.σ ss).pre es)))[k]? = _
        rw [h1, List.getElem?_append_left hk1]; rfl
    · simp only [stagesFills, List.mem_append]
      exact Or.inl (armsFills_blk f _ blocks 0 q j1 hjb hm)
  -- a path that returns in the arm
  have hret : ∀ (blocks : List (List PStmt)) (Sg : List (List (List PStmt))) (ra : Res) (hjb : j1 < blocks.length)
      (es : List Ev) (vs : List V), stages = blocks :: Sg → walk I.σ arms[j1] = .ret es vs →
      Post Γ Ag cl ctx e I Φ blocks[j1] ra arms[j1] [] (walk I.σ arms[j1]) i₀ (q + armsSize (blocks.take j1)) →
      OPost Γ Ag cl ctx e I Φ ⟨jn, one, sfp, firsts, stages⟩ ps r (.match_ x arms :: ss) tl
        (walk I.σ (.match_ x arms :: ss)) i₀ q j1 := by
    intro blocks Sg ra hjb es vs hst ho hpost
    subst hst
    obtain ⟨blk, ps2, Φ2, hbs, l2, b2, g2, -, c2, d2⟩ := hpost
    rw [ho] at b2 g2 c2
    have hwr : walk I.σ (.match_ x arms :: ss) = .ret es vs := by rw [hw, ho]; rfl
    have b3 := b2.append_ret (blk₂ := ps2) (ss₂ := [])
    rw [List.append_nil, ← hbs] at b3
    rw [hwr]
    refine ⟨hjb, [], ps, Φ2, rfl, l2, stagesW_ret hjb hj hxj hne hxS b3, fun v hv => ?_, fun _ h => (nomatch h), c2, d2⟩
    rw [pathVals_cons_ret (hwo.trans ho)] at hv
    rcases List.mem_cons.mp (pathVals_match hj hsel v hv) with rfl | hv
    · exact hgx.mono l2
    · exact g2 v hv
  -- the values read when the arm falls through
  have hread : ∀ (es : List Ev) (Φ2 Φ3 : PF), walk I.σ arms[j1] = .fall es → Le Φ Φ3 → Le Φ2 Φ3 →
      (∀ v ∈ pathVals I.σ arms[j1] (.fall es), Good I Φ2 v) → (∀ v ∈ pathVals I.σ ss (walk I.σ ss), Good I Φ3 v) →
      ∀ v ∈ pathVals I.σ (.match_ x arms :: ss) ((walk I.σ ss).pre es), Good I Φ3 v := by
    intro es Φ2 Φ3 ho l3 l23 g2 g3 v hv
    have hs : walk I.σ ss ≠ .stuck := fun hs => hns (by rw [hw, ho, hs]; rfl)
    rcases pathVals_cons (hwo.trans ho) hs v hv with hv | hv
    · rcases List.mem_cons.mp (pathVals_match hj hsel v hv) with rfl | hv
      · exact hgx.mono l3
      · exact (g2 v hv).mono l23
    · exact g3 v hv
  -- the walk after the stage
  have hrest : ∀ es, walk I.σ arms[j1] = .fall es → walk I.σ (.match_ x arms :: ss) = (walk I.σ ss).pre es ∧
      walk I.σ ss ≠ .stuck ∧ (∀ ev ∈ outEs (walk I.σ ss), ev ∈ I.es) ∧
      ∀ k < (calls (outEs (walk I.σ ss))).length,
        cl[i₀ + (calls es).length + k]? = (calls (outEs (walk I.σ ss)))[k]? := by
    intro es ho
    have hs : walk I.σ ss ≠ .stuck := fun hs => hns (by rw [hw, ho, hs]; rfl)
    have hw1 : walk I.σ (.match_ x arms :: ss) = (walk I.σ ss).pre es := by rw [hw, ho]; rfl
    have hC : calls (outEs (walk I.σ (.match_ x arms :: ss))) = calls es ++ calls (outEs (walk I.σ ss)) := by
      rw [hw1]; exact calls_pre hs
    refine ⟨hw1, hs, fun ev h => hp.es ev (by rw [hw1, outEs_pre hs]; exact List.mem_append_right _ h), fun k hk => ?_⟩
    rw [Nat.add_assoc, hp.cl _ (by rw [hC, List.length_append]; omega), hC, List.getElem?_append_right (by omega)]
    simp
  have hfall : ∀ {es : List Ev} {ps1 : List PStmt} {Φ3 : PF},
      (∀ es2, walk I.σ ss = .fall es2 → ∃ st1, r = .fall st1 ps1 ∧ Inv I st1 Φ3) →
      ∀ es1, (walk I.σ ss).pre es = .fall es1 → ∃ st1, r = .fall st1 ps1 ∧ Inv I st1 Φ3 := by
    intro es ps1 Φ3 h es1 he
    cases ho : walk I.σ ss with
    | fall es2 => exact h es2 ho
    | ret _ _ => rw [ho] at he; cases he
    | stuck => rw [ho] at he; cases he
  have hrets : ∀ {es : List Ev}, RetCells e I (walk I.σ ss) → RetCells e I ((walk I.σ ss).pre es) := by
    intro es h es1 vs1 he
    cases ho : walk I.σ ss with
    | fall _ => rw [ho] at he; cases he
    | stuck => rw [ho] at he; cases he
    | ret es2 vs2 => rw [ho] at he; cases he; exact h es2 vs1 ho
  have h2 := hE.two
  unfold stageC at hc
  dsimp only at hc
  split at hc
  · cases hc
  · -- the last stage
    next blocks =>
    cases hrun : ckRun e (.join jn one sfp) .fall arms blocks st with
    | none => rw [ckM, hrun] at hc; cases hc
    | some m =>
    rw [ckM, hrun] at hc
    obtain ⟨hjb, ra, ma, hout, hsm, hpost⟩ := arm blocks [] _ _ m rfl hrun
    cases ho : walk I.σ arms[j1] with
    | stuck => exact absurd ho hnsa
    | ret es vs => exact hret blocks [] ra hjb es vs rfl ho hpost
    | fall es =>
      obtain ⟨blk, ps2, Φ2, hbs, l2, b2, g2, f2, -, -⟩ := hpost
      obtain ⟨st2, rfl, i2⟩ := f2 es ho
      rw [ho] at b2 g2
      obtain ⟨hps2, rfl⟩ := out_join hout
      obtain ⟨W, L, K, rfl, i3⟩ := hsm _ _ (hi.sm l2 i2)
      obtain ⟨hw1, hs, hes1, hcl1⟩ := hrest es ho
      have hsz : q + stagesSize [blocks] = q + armsSize blocks := by simp [stagesSize]
      obtain ⟨blk2, ps1, Φ3, e3, l3, b3, g3, f3, c3, d3⟩ := hB _ _ _ Φ2 tl (i₀ + (calls es).length)
        (q + armsSize blocks) hc i3 ⟨huss, htss, hs, hes1, hcl1, hsz ▸ hp.ops, hsz ▸ hp.fills⟩
      have l03 := l2.trans l3
      have hbj : blocks[j1] = blk ++
          (if j1 + 1 != blocks.length then [PStmt.op [] (.jump one jn sfp)] else []) := by
        rw [hbs, hps2]
        by_cases hl : j1 + 1 = blocks.length <;> simp [hl]
      rw [hw1]
      refine ⟨hjb, blk2, ps1, Φ3, e3, l03, ?_, hread es Φ2 Φ3 ho l03 l3 g2 g3, hfall f3, hrets c3, d3⟩
      refine stagesW_join hjb hj hbj hxj hne hxS (o₁ := .fall es) rfl (b2.mono (ext_le l3))
        (fun es1 h => by cases h; exact b3) fun _ Ψ hΨ σ' _ kh _ => ?_
      have hfj := fixed_fwd hi l03 hcj hΨ σ' kh
      have hfo := fixed_fwd hi l03 hco hΨ σ' kh
      have hfs := fixed_fwd hi l03 hcf hΨ σ' kh
      exact jumpTo_of (hS.rds Ψ σ' kh) hfo.1 hfj.1 hfs.1 hfo.2
        (hfj.2.trans ((hS.hkw _).trans ((hS.hlocB _ hp.le).trans (by rw [← hsz])))) hfs.2
  · -- a stage that dispatches into the next
    next blocks b Sg =>
    split at hc
    · next f0 nf fs x' hnx =>
      cases ss with
      | nil => cases hnx
      | cons s ss' =>
      cases s with
      | match_ x1 arms' =>
        obtain rfl : x1 = x' := by simpa [nextSel] using hnx
        cases hrun : ckRun e (.next x1 nf one sfp) (.next x1 nf one sfp) arms blocks st with
        | none => rw [ckM, hrun] at hc; cases hc
        | some m =>
        rw [ckM, hrun] at hc
        obtain ⟨hjb, ra, ma, hout, hsm, hpost⟩ := arm blocks (b :: Sg) _ _ m rfl hrun
        rw [ite_self] at hout
        cases ho : walk I.σ arms[j1] with
        | stuck => exact absurd ho hnsa
        | ret es vs => exact hret blocks (b :: Sg) ra hjb es vs rfl ho hpost
        | fall es =>
          obtain ⟨blk, ps2, Φ2, hbs, l2, b2, g2, f2, -, -⟩ := hpost
          obtain ⟨st2, rfl, i2⟩ := f2 es ho
          rw [ho] at b2 g2
          obtain ⟨lx, c, rfl, hlx, hfc, rfl⟩ := out_next hout
          obtain ⟨hw1, hs, hes1, hcl1⟩ := hrest es ho
          -- the arm the next selector picks, whose first instruction the arm's entry cell holds
          have hs1 : walkArms I.σ x1 0 arms' ≠ .stuck := fun h => hs (by rw [walk, walk1, h]; rfl)
          obtain ⟨j2, -, hxj2, hne2, -, -⟩ := walkArms_pick arms' 0 hs1
          simp only [Nat.zero_add] at hxj2 hne2
          set o1 : Och := ⟨jn, one, sfp, nf :: fs, b :: Sg⟩ with ho1
          obtain ⟨Φ3, l3, i3, hc3⟩ := i2.wr hE hfc (Γ.tgt (o1.at (q + armsSize blocks) j2))
          have hlx2 := atCell_ok hE i2 hlx
          obtain ⟨W, L, K, rfl, i4⟩ := hsm _ _ (hi.sm (l2.trans l3) i3)
          have hsz : q + armsSize blocks + stagesSize (b :: Sg) = q + stagesSize (blocks :: b :: Sg) := by
            simp only [stagesSize]; omega
          have hso := hp.sops
          simp only [stagesOps] at hso
          have hso1 := hso.right
          rw [armsOps_length] at hso1
          obtain ⟨hlenb, blk2, ps1, Φ4, e4, l4, b4, g4, f4, c4, d4⟩ := hO o1 _ _ _ Φ3 tl (i₀ + (calls es).length)
            (q + armsSize blocks) x1 arms' ss' j2 rfl hc i4
            ((show Cells I Φ o1 (q + armsSize blocks) from ⟨by rw [ho1]; simp only; rw [hsz]; exact hcj, hco, hcf⟩).mono
              (l2.trans l3))
            { uses := huss, tmps := htss, ns := hs, es := hes1, cl := hcl1
              ops := by rw [ho1]; simp only; rw [hsz]; exact hp.ops
              fills := by rw [ho1]; simp only; rw [hsz]; exact hp.fills
              sops := hso1
              sfills := fun f k i hm => hp.sfills f k i (by
                rw [stagesFills]
                exact List.mem_append_right _ hm)
              len := Nat.le_of_succ_le_succ hp.len
              le := by rw [ho1]; simp only; rw [hsz]; exact hp.le }
            (hlx2.1.mono l3) ⟨hxj2, hne2⟩
          have l24 := l3.trans l4
          have l04 := l2.trans l24
          have hslot : ∀ σ' Ψ kh κ (M : MemoryImage κ), Ag σ' Ψ kh κ M →
              M.read (addressOfIndex (Γ.l.tablesBase + (nf + j2))) =
                some (Γ.tgt (o1.at (q + armsSize blocks) j2)) := hp.sfills 0 _ _ (by
            have := (armsFills_mem 0 nf b 0 (q + armsSize blocks) j2 hlenb).1
            simp only [Nat.zero_add] at this
            simp only [stagesFills, List.tail_cons, List.headD_cons, List.mem_append]
            exact Or.inr (Or.inl this))
          rw [hw1]
          refine ⟨hjb, blk2, ps1, Φ4, e4, l04, ?_, hread es Φ2 Φ4 ho l04 l24 g2 g4, hfall f4, hrets c4, d4⟩
          refine stagesW_next hjb hj hbs hxj hne hxS (o₁ := .fall es) rfl (b2.mono (ext_le l24))
            (fun es1 h => by cases h; exact b4) fun _ _ _ Ψ hΨ σ' _ kh => ?_
          have hfo := fixed_fwd hi l04 hco hΨ σ' kh
          have hfs := fixed_fwd hi l04 hcf hΨ σ' kh
          have hfx := fixed_fwd i2 l24 hlx2.2 hΨ σ' kh
          have hfc3 := fixed_fwd i3 l4 hc3 hΨ σ' kh
          have hrd := hS.rds Ψ σ' kh
          exact ⟨slot_hw hrd hfx.1 hfc3.1 (hfx.2.trans hxj2) (fun κ M hM => by rw [hfc3.2]; exact hslot σ' Ψ kh κ M hM),
            jumpTo_of hrd hfo.1 hfc3.1 hfs.1 hfo.2 hfc3.2 hfs.2⟩
      | _ => cases hnx
    · cases hc

theorem leLen_ok {α β : Type} : ∀ (as : List α) (bs : List β), leLen as bs = true → as.length ≤ bs.length
  | [], _, _ => Nat.zero_le _
  | _ :: as, _ :: bs, h => Nat.succ_le_succ (leLen_ok as bs h)
  | _ :: _, [], h => by cases h

variable (Γ Ag cl ctx e I) in
/-- The arms of a `match` have their words. -/
def ArmsOK : Stmt → Prop
  | .match_ _ arms => ∀ a ∈ arms, BlockOK Γ Ag cl ctx e I a
  | _ => True

/-- **A block entered by an open chain**, from its first statement's arms and the statements after it. -/
theorem open_cons (hS : SiteOK Γ Ag cl ctx e I) {s : Stmt} {ss : List Stmt} (ha : ArmsOK Γ Ag cl ctx e I s)
    (hB : BlockOK Γ Ag cl ctx e I ss) (hO : OpenOK Γ Ag cl ctx e I ss) : OpenOK Γ Ag cl ctx e I (s :: ss) := by
  cases s with
  | match_ x arms => exact stage_ok hS ha hB hO
  | _ => exact fun _ _ _ _ _ _ _ _ _ _ _ _ h => nomatch h

/-- What the head of a chain checks. -/
theorem openAt_ok {s : Stmt} {ss : List Stmt} {st st1 : CSt} {ps ps1 : List PStmt} {o : Och}
    (h : openAt e s ss st ps = some (o, st1, ps1)) : ∃ x arms hs lx entry b Sg, s = .match_ x arms ∧
      ps = .chain hs o.join lx entry o.one o.sfp o.firsts o.stages :: ps1 ∧ o.stages = b :: Sg ∧
      st1 = (st.wr o.join).wr entry ∧ atCell e st x lx = true ∧ isOne st o.one = true ∧ isFp e st o.sfp = true ∧
      fr e st o.join = true ∧ fr e (st.wr o.join) entry = true ∧ o.stages.length ≤ (s :: ss).length := by
  unfold openAt at h
  split at h
  · next x arms =>
    split at h
    · next hs join lx entry one sfp firsts b b1 Sg ps2 =>
      rw [Bool.cond_eq_ite] at h
      split at h
      · next hb =>
        cases h
        simp only [Bool.and_eq_true] at hb
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb
        exact ⟨x, arms, hs, lx, entry, b, b1 :: Sg, rfl, rfl, rfl, rfl, h1, h2, h3, h4, h5,
          Nat.succ_le_succ (leLen_ok _ _ h6)⟩
      · cases h
    · cases h
  · cases h

/-- **A block that starts with a chain of two stages or more**, from the open chain at its first stage. -/
theorem head_ok (hS : SiteOK Γ Ag cl ctx e I) {s : Stmt} {ss : List Stmt} (hO : OpenOK Γ Ag cl ctx e I (s :: ss)) :
    HeadOK Γ Ag cl ctx e I s ss := by
  have hE := hS.toEnvOK
  intro st ps o st1 ps1 r Φ tl i₀ pos hop hc hi hp
  obtain ⟨x, arms, hs, lx, entry, b, Sg, rfl, rfl, hst, rfl, hlx, hone, hsf, hfj, hfe, hlen⟩ := openAt_ok hop
  obtain ⟨hOp, hF⟩ := hp.first
  obtain ⟨hset, hslo, hjmp, hAo, hle⟩ := opsIn_chain hOp
  have hns1 : walkArms I.σ x 0 arms ≠ .stuck := fun h => hp.ns (by rw [walk, walk1, h]; rfl)
  obtain ⟨j, -, hxj, hne, -, -⟩ := walkArms_pick arms 0 hns1
  simp only [Nat.zero_add] at hxj hne
  obtain ⟨Φ1, l1, i1, hj1⟩ := hi.wr hE hfj (I.kw (.local (pos + 3 + stagesSize o.stages)))
  obtain ⟨Φ2, l2, i2, he2⟩ := i1.wr hE hfe (Γ.tgt (o.at (pos + 3) j))
  have hj2 := l2 _ _ hj1
  have l02 := l1.trans l2
  have hlx0 := atCell_ok hE hi hlx
  have hx2 := l02 _ _ hlx0.2
  have ho2 := l02 _ _ (isOne_ok hi hone)
  have hs2 := l02 _ _ (isFp_ok hE hi hsf)
  have hsz : pos + blockSize [PStmt.chain hs o.join lx entry o.one o.sfp o.firsts o.stages] =
      pos + 3 + stagesSize o.stages := by simp [blockSize, stmtSize]; omega
  have hp1 : Pre Γ Ag cl I ps1 (.match_ x arms :: ss) (walk I.σ (.match_ x arms :: ss)) i₀
      (pos + 3 + stagesSize o.stages) := by
    have := Pre.drained (ops := [PStmt.chain hs o.join lx entry o.one o.sfp o.firsts o.stages]) hp
    rwa [hsz] at this
  have hfl : ∀ f k i, (k, KVal.at f i) ∈ stagesFills f o.firsts o.stages (pos + 3) → ∀ σ' Ψ kh κ
      (L : MemoryImage κ), Ag σ' Ψ kh κ L → L.read (addressOfIndex (Γ.l.tablesBase + k)) = some (Γ.tgt i) :=
    fun f k i hm => hF f k i (by simpa [blockFills, stmtFills] using hm)
  obtain ⟨hjb, blk, ps2, Φ3, rfl, l3, b3, g3, f3, c3, d3⟩ := hO o _ _ _ Φ2 tl i₀ (pos + 3) x arms ss j rfl hc i2
    ⟨hj2, ho2, hs2⟩ { hp1 with sops := hAo, sfills := hfl, len := hlen, le := hle } (hlx0.1.mono l02) ⟨hxj, hne⟩
  refine ⟨[PStmt.chain hs o.join lx entry o.one o.sfp o.firsts o.stages] ++ blk, ps2, Φ3, rfl, l02.trans l3,
    blkW_chainS hlen b3 fun _ Ψ hΨ σ' _ kh _ => ?_, g3, f3, c3, d3⟩
  have hf : ∀ {n w}, Φ2 n = some w → n < I.size ∧ fwd I.hdr ⟨patchT I Ψ σ', kh⟩ n = w := fun hn =>
    fixed_fwd i2 l3 hn hΨ σ' kh
  have hrd := hS.rds Ψ σ' kh
  refine ⟨set_hw hrd (hf hj2).1 ((hf hj2).2.trans (hS.hkw _)),
    slot_hw hrd (hf hx2).1 (hf he2).1 ((hf hx2).2.trans hxj) (fun κ L hL => ?_),
    jumpTo_of hrd (hf ho2).1 (hf he2).1 (hf hs2).1 (hf ho2).2 (hf he2).2 (hf hs2).2⟩
  rw [(hf he2).2]
  refine hfl 0 _ _ ?_ σ' Ψ kh κ L hL
  rw [hst] at hjb
  have := (armsFills_mem 0 (o.firsts.headD 0) b 0 (pos + 3) j hjb).1
  simp only [Nat.zero_add] at this
  rw [Och.at, hst, stagesFills]
  exact List.mem_append_left _ this

end

end
end LeanVM.Compiler.CheckC
