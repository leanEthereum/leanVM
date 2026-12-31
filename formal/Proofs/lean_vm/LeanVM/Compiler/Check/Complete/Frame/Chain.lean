/-
  LeanVM.Compiler.Check.Complete.Frame.Chain

  An accepted chain has its words.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Branch

/-!
# Chains

`Runs`: the arms of a stage, each accepted from the state before the stage. `WalksO`: a block entered by an open chain.
Its state is the one between two stages: every arm of the stage before left by the jump through the table of the first
stage left, at its selector. `WalksO.stage` takes one stage, then either the block after the chain or the open chain
left; `Walks.chain` closes a chain at its head.
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Compiler.Kernel LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

/-! ## The arms of a stage -/

/-- **The arms `arms` of a stage, placed as `blocks`, are accepted** from the state `st` at its head, all but the last
leaving by `ex`, the last by `exl`; the summary `m` is true of every one of them. -/
def Runs (e : Env) (ex exl : Leave) (arms : List (List Stmt)) (blocks : List (List PStmt)) (st : CSt) (m : Sm) : Prop :=
  arms.length = blocks.length ∧ ∀ j (hj : j < arms.length) (hjb : j < blocks.length), ∃ ra ma,
    Walks e arms[j] st blocks[j] ra ∧ (if j + 1 = blocks.length then exl else ex).out e ra = some ma ∧
      ∀ I s Φ, SmOK e I s ma Φ → SmOK e I s m Φ

section Arms

variable {e : Env} {st : CSt} {ex exl : Leave} {a a2 : List (List Stmt)} {b b2 : List (List PStmt)} {m m1 m2 : Sm}

theorem Runs.nil : Runs e ex exl [] [] st m := ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

theorem Runs.imp (h : Runs e ex exl a b st m) (hm : ∀ I s Φ, SmOK e I s m Φ → SmOK e I s m1 Φ) :
    Runs e ex exl a b st m1 := ⟨h.1, fun j hj hjb =>
  let ⟨ra, ma, h1, h2, h3⟩ := h.2 j hj hjb
  ⟨ra, ma, h1, h2, fun I s Φ h => hm I s Φ (h3 I s Φ h)⟩⟩

/-- **Two runs of arms of one stage**, the first with none of the stage's last arm. -/
theorem Runs.append (h1 : Runs e ex ex a b st m1) (hne : b2 ≠ []) (h2 : Runs e ex exl a2 b2 st m2) :
    Runs e ex exl (a ++ a2) (b ++ b2) st (m1.join m2) := by
  obtain ⟨l1, h1⟩ := h1
  obtain ⟨l2, h2⟩ := h2
  have hp := List.length_pos_iff.mpr hne
  refine ⟨by rw [List.length_append, List.length_append, l1, l2], fun j hj hjb => ?_⟩
  rw [List.length_append] at hj hjb
  by_cases hlt : j < b.length
  · obtain ⟨ra, ma, g1, g2, g3⟩ := h1 j (l1 ▸ hlt) hlt
    rw [ite_self] at g2
    refine ⟨ra, ma, by rwa [List.getElem_append_left (l1 ▸ hlt), List.getElem_append_left hlt], ?_,
      fun I s Φ h => (g3 I s Φ h).left _⟩
    rw [List.length_append, ite_eq_right (by omega)]; exact g2
  · obtain ⟨ra, ma, g1, g2, g3⟩ := h2 (j - b.length) (by omega) (by omega)
    refine ⟨ra, ma, ?_, ?_, fun I s Φ h => (g3 I s Φ h).right _⟩
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have : ∀ i (h : i < a2.length), i = j - b.length → Walks e a2[i] st b2[j - b.length] ra := by
        rintro i h rfl; exact g1
      exact this (j - a.length) (by omega) (by rw [l1])
    · rw [← g2, List.length_append]
      congr 1
      exact if_congr (by omega) rfl rfl

/-- One arm. -/
theorem Runs.one {a : List Stmt} {b : List PStmt} {r : Res} (h : Walks e a st b r) (hm : exl.out e r = some m) :
    Runs e ex exl [a] [b] st m := ⟨rfl, fun j hj hjb => by
  obtain rfl : j = 0 := by simpa using hj
  exact ⟨r, m, h, hm, fun _ _ _ h => h⟩⟩

theorem usesArms_get : ∀ (arms : List (List Stmt)) (j : ℕ) (hj : j < arms.length),
    ∀ v ∈ Stmt.usesList arms[j], v ∈ Stmt.usesArms arms
  | [], _, hj => absurd hj (Nat.not_lt_zero _)
  | a :: as, 0, _ => fun v hv => by simpa [Stmt.usesArms] using Or.inl hv
  | a :: as, j + 1, hj => fun v hv => by
    simpa [Stmt.usesArms] using Or.inr (usesArms_get as j (Nat.lt_of_succ_lt_succ hj) v hv)

theorem tmpsArms_get : ∀ (arms : List (List Stmt)) (j : ℕ) (hj : j < arms.length),
    ∀ v ∈ Stmt.tmpsList arms[j], v ∈ Stmt.tmpsArms arms
  | [], _, hj => absurd hj (Nat.not_lt_zero _)
  | a :: as, 0, _ => fun v hv => by simpa [Stmt.tmpsArms] using Or.inl hv
  | a :: as, j + 1, hj => fun v hv => by
    simpa [Stmt.tmpsArms] using Or.inr (tmpsArms_get as j (Nat.lt_of_succ_lt_succ hj) v hv)

/-- What an arm that falls through leaves by, and its summary. -/
theorem out_join {jn one sfp : ℕ} {ps : List PStmt} {c : Prop} [Decidable c]
    (h : (if c then Leave.fall else .join jn one sfp).out e (.fall st ps) = some m) :
    ps = (if c then [] else [.op [] (.jump one jn sfp)]) ∧ m = st.sm := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢
    exact out_fall h
  · simp only [hc, ↓reduceIte, Leave.out] at h ⊢
    split at h
    · obtain ⟨hb, h⟩ := ife_some h
      cases h
      simp only [band_iff, Nat.beq_eq] at hb
      obtain ⟨rfl, rfl, rfl⟩ := hb
      exact ⟨rfl, rfl⟩
    · cases h

theorem out_next {x : V} {nf one sfp : ℕ} {ps : List PStmt}
    (h : (Leave.next x nf one sfp).out e (.fall st ps) = some m) :
    ∃ lx c, ps = [.op [] (.slot lx nf c), .op [] (.jump one c sfp)] ∧ atCell e st x lx = true ∧ fr e st c = true ∧
      m = (st.wr c).sm := by
  simp only [Leave.out] at h
  split at h
  · next lx n c o d s =>
    obtain ⟨hb, h⟩ := ife_some h
    cases h
    simp only [band_iff, Nat.beq_eq] at hb
    obtain ⟨rfl, rfl, rfl, rfl, h1, h2⟩ := hb
    exact ⟨lx, d, rfl, h1, h2, rfl⟩
  · cases h

end Arms

section

variable {κ₀ : ℕ} {Γ : Site κ₀} {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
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
    (∀ v ∈ pathVals I.σ ss out, Good I Φ1 v) ∧ (∀ es, out = .fall es → ∃ st1, r = .fall st1 ps1 ∧ Inv e I st1 Φ1) ∧
    RetCells e I out ∧ Bd I Φ1

/-- The words a chain's cells give on the patched frames. -/
theorem fixed_fwd {st : CSt} {Φ Φ1 : PF} (h : Inv e I st Φ) (hl : Le Φ Φ1) {n : ℕ} {w : E} (hn : Φ n = some w)
    {Ψ : ℕ → E} (hΨ : Ext Φ1 Ψ) (σ' : Val) (kh : ℕ → E × E) :
    n < I.size ∧ fwd I.hdr ⟨patchT I Ψ σ', kh⟩ n = w :=
  ⟨(h.dom n w hn).2.2.1, h.fwd hn (hΨ.mono hl) σ' kh⟩

end

/-- **The block `ss` entered by the open chain `o` is accepted** from the state `st`, at the arm its first selector
picks, the selector in its place; `ps` is placed after the chain. -/
def WalksO (e : Env) (ss : List Stmt) (o : Och) (st : CSt) (ps : List PStmt) (r : Res) : Prop :=
  ∀ ⦃κ₀ : ℕ⦄ ⦃Γ : Site κ₀⦄ ⦃Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop⦄ ⦃cl : List Call⦄
    ⦃ctx : Compiler.Ctx⦄ ⦃I : Inst⦄, SiteOK Γ Ag cl ctx e I → ∀ ⦃Φ : PF⦄ (tl : List Stmt) (i₀ q : ℕ) ⦃x : V⦄
    ⦃arms : List (List Stmt)⦄ ⦃rest : List Stmt⦄ ⦃j : ℕ⦄, ss = .match_ x arms :: rest → Inv e I st Φ → Cells I Φ o q →
      OPre Γ Ag cl I o ps ss (walk I.σ ss) i₀ q → Good I Φ x → Pick I x j →
      OPost Γ Ag cl ctx e I Φ o ps r ss tl (walk I.σ ss) i₀ q j

variable {e : Env} {st st1 : CSt} {ps : List PStmt} {r : Res} {ss : List Stmt} {x : V} {arms : List (List Stmt)}
  {jn one sfp : ℕ} {firsts : List ℕ} {blocks : List (List PStmt)} {Sg : List (List (List PStmt))} {ex exl : Leave}
  {m : Sm}

/-- What follows a stage: the block after the chain, or the open chain left, from the state the arms leave. -/
def After (e : Env) (ex exl : Leave) (m : Sm) (jn one sfp : ℕ) (firsts : List ℕ) (Sg : List (List (List PStmt)))
    (ss : List Stmt) (st : CSt) (ps : List PStmt) (r : Res) : Prop :=
  match Sg with
  | [] => ex = .join jn one sfp ∧ exl = .fall ∧
      ∀ W L K, m = .fall W L K → Walks e ss ⟨W, L, K, st.F, st.D⟩ ps r
  | b :: Sg => ∃ x1 c0 nf fs, nextSel ss = some x1 ∧ firsts = c0 :: nf :: fs ∧ ex = .next x1 nf one sfp ∧ exl = ex ∧
      ∀ W L K, m = .fall W L K → WalksO e ss ⟨jn, one, sfp, nf :: fs, b :: Sg⟩ ⟨W, L, K, st.F, st.D⟩ ps r

/-- **One stage of an open chain**, from its arms and what follows it. -/
theorem WalksO.stage (hR : Runs e ex exl arms blocks st m) (hA : After e ex exl m jn one sfp firsts Sg ss st ps r) :
    WalksO e (.match_ x arms :: ss) ⟨jn, one, sfp, firsts, blocks :: Sg⟩ st ps r := by
  intro κ₀ Γ Ag cl ctx I hS Φ tl i₀ q x0 arms0 rest0 j hss hi hcs hp hgx hpk
  have hE := hS.toEnvOK
  cases hss
  obtain ⟨hxj, hne⟩ := hpk
  -- the walk of the statement is that of its picked arm
  obtain ⟨hpl, hth⟩ := Pre.left (a := [.match_ x arms]) hp.toPre
  have hpr := fun es h => Pre.right (a := [.match_ x arms]) (es := es) hp.toPre h
  have hw : walk I.σ (.match_ x arms :: ss) = (walk I.σ [.match_ x arms]).seq (walk I.σ ss) :=
    walk_append [.match_ x arms] ss
  rw [walk_singleC] at hpl hth hpr hw
  obtain ⟨j1, hj, hxj1, hne1, hwj, hsel⟩ := walkArms_pick arms 0 (fun h => hpl.ns (by rw [walk1, h]))
  simp only [Nat.zero_add] at hxj1 hne1
  obtain rfl : j1 = j := pick_unique hxj1 hne1 hxj hne
  have hwo : walk1 I.σ (.match_ x arms) = walk I.σ arms[j1] := by rw [← hwj, walk1]
  have hws : walk I.σ [.match_ x arms] = walk I.σ arms[j1] := by rw [walk_singleC, hwo]
  rw [hwo] at hpl hth hpr hw
  have hxS : ∀ σ', I.Same σ' → σ' x = I.σ x := fun σ' h => h x (hp.uses x (by simp [Stmt.usesList, Stmt.uses]))
  obtain ⟨hcj, hco, hcf⟩ := hcs
  simp only at hcj hco hcf
  -- the picked arm
  obtain ⟨hlen, hall⟩ := hR
  have hjb : j1 < blocks.length := hlen ▸ hj
  obtain ⟨ra, ma, hra, hout, hsm⟩ := hall j1 hj hjb
  have hAo : OpsIn I q (armsOps blocks q) := by
    have := hp.sops; simp only [stagesOps] at this; exact this.left
  obtain ⟨blk, ps2, Φ2, hbs, l2, b2, g2, f2, c2, d2⟩ := hra hS [] i₀ (q + armsSize (blocks.take j1)) hi
    (fun _ _ => Through.nil _) ⟨fun v hv => hpl.uses v (by
        simpa [Stmt.usesList, Stmt.uses] using Or.inr (usesArms_get arms j1 hj v hv)),
      fun v hv => hpl.tmps v (by simpa [Stmt.tmpsList, Stmt.tmps] using tmpsArms_get arms j1 hj v hv),
      hpl.ns, hpl.es, hpl.cl, armsOps_in blocks q j1 hjb hAo, fun f k i hm => hp.sfills f k i (by
        simp only [stagesFills, List.mem_append]
        exact Or.inl (armsFills_blk f _ blocks 0 q j1 hjb hm))⟩
  rw [hw]
  cases ho : walk I.σ arms[j1] with
  | stuck => exact absurd ho hpl.ns
  | ret es vs =>
    rw [ho] at b2 g2 c2
    have b3 := b2.append_ret (blk₂ := ps2) (ss₂ := [])
    rw [List.append_nil, ← hbs] at b3
    refine ⟨hjb, [], ps, Φ2, rfl, l2, stagesW_ret hjb hj hxj hne hxS b3, fun v hv => ?_, fun _ h => (nomatch h), c2, d2⟩
    rcases List.mem_cons.mp (pathVals_match hj hsel v
      (pathVals_append_ret (a := [.match_ x arms]) (hws.trans ho) v hv)) with rfl | hv
    · exact hgx.mono l2
    · exact g2 v hv
  | fall es =>
  obtain ⟨st2, rfl, i2⟩ := f2 es ho
  rw [ho] at b2 g2
  have hprs := hpr es ho
  have hns := hprs.ns
  -- the result, from that of the walk after the stage
  have fin : ∀ {blk2 ps1 : List PStmt} {Φ3 : PF}, ps = blk2 ++ ps1 → Le Φ2 Φ3 →
      StagesW (Γ := Γ) (Ag := Ag) (cl := cl) (ctx := ctx) (I := I) (Ext Φ3) (blocks :: Sg) blk2
        (.match_ x arms :: ss) tl ((walk I.σ ss).pre es) i₀ q (q + armsSize (blocks.take j1)) →
      (∀ v ∈ pathVals I.σ ss (walk I.σ ss), Good I Φ3 v) →
      (∀ es, walk I.σ ss = .fall es → ∃ st1, r = .fall st1 ps1 ∧ Inv e I st1 Φ3) → RetCells e I (walk I.σ ss) →
      Bd I Φ3 → OPost Γ Ag cl ctx e I Φ ⟨jn, one, sfp, firsts, blocks :: Sg⟩ ps r (.match_ x arms :: ss) tl
        ((Out.fall es).seq (walk I.σ ss)) i₀ q j1 := by
    intro blk2 ps1 Φ3 e3 l3 b3 g3 f3 c3 d3
    refine ⟨hjb, blk2, ps1, Φ3, e3, l2.trans l3, b3, fun v hv => ?_, fun es1 he => ?_, c3.pre, d3⟩
    · rcases pathVals_append (a := [.match_ x arms]) hns v hv with hv | hv
      · rcases List.mem_cons.mp (pathVals_match hj hsel v hv) with rfl | hv
        · exact hgx.mono (l2.trans l3)
        · exact (g2 v hv).mono l3
      · exact g3 v hv
    · obtain ⟨_, es2, -, ho2, -⟩ := Out.seq_eq_fall he
      exact f3 es2 ho2
  cases Sg with
  | nil =>
    -- the last stage
    obtain ⟨rfl, rfl, hA⟩ := hA
    obtain ⟨hps2, rfl⟩ := out_join hout
    obtain ⟨W, L, K, rfl, i3⟩ := hsm _ _ _ (hi.sm l2 i2)
    have hsz : q + stagesSize [blocks] = q + armsSize blocks := by simp [stagesSize]
    obtain ⟨blk2, ps1, Φ3, e3, l3, b3, g3, f3, c3, d3⟩ := hA W L K rfl hS tl (i₀ + (calls es).length)
      (q + armsSize blocks) i3 (fun _ _ => Through.nil _) (hsz ▸ hprs)
    have hbj : blocks[j1] = blk ++ (if j1 + 1 != blocks.length then [PStmt.op [] (.jump one jn sfp)] else []) := by
      rw [hbs, hps2]
      by_cases hl : j1 + 1 = blocks.length <;> simp [hl]
    refine fin e3 l3 ?_ g3 f3 c3 d3
    refine stagesW_join hjb hj hbj hxj hne hxS (o₁ := .fall es) rfl (b2.mono (ext_le l3))
      (fun es1 h => by cases h; exact b3) fun _ Ψ hΨ σ' _ kh _ => ?_
    have hfj := fixed_fwd hi (l2.trans l3) hcj hΨ σ' kh
    have hfo := fixed_fwd hi (l2.trans l3) hco hΨ σ' kh
    have hfs := fixed_fwd hi (l2.trans l3) hcf hΨ σ' kh
    exact jumpTo_of (hS.rds Ψ σ' kh) hfo.1 hfj.1 hfs.1 hfo.2
      (hfj.2.trans ((hS.hkw _).trans ((hS.hlocB _ hp.le).trans (by rw [← hsz])))) hfs.2
  | cons b Sg =>
    -- a stage that dispatches into the next
    obtain ⟨x1, c0, nf, fs, hnx, rfl, rfl, rfl, hA⟩ := hA
    rw [ite_self] at hout
    obtain ⟨lx, c, rfl, hlx, hfc, rfl⟩ := out_next hout
    obtain ⟨arms', ss', rfl⟩ : ∃ arms' ss', ss = .match_ x1 arms' :: ss' := by
      unfold nextSel at hnx
      split at hnx
      · cases hnx; exact ⟨_, _, rfl⟩
      · cases hnx
    -- the arm the next selector picks, whose first instruction the arm's entry cell holds
    obtain ⟨j2, -, hxj2, hne2, -, -⟩ := walkArms_pick (x := x1) arms' 0 fun h => hns (by rw [walk, walk1, h]; rfl)
    simp only [Nat.zero_add] at hxj2 hne2
    set o1 : Och := ⟨jn, one, sfp, nf :: fs, b :: Sg⟩ with ho1
    obtain ⟨Φ3, l3, i3, hc3⟩ := i2.wr hE hfc (Γ.tgt (o1.at (q + armsSize blocks) j2))
    obtain ⟨gx1, hlx2⟩ := atCell_ok hE i2 hlx
    obtain ⟨W, L, K, rfl, i4⟩ := hsm _ _ _ (hi.sm (l2.trans l3) i3)
    have hsz : q + armsSize blocks + stagesSize o1.stages = q + stagesSize (blocks :: b :: Sg) := by
      simp only [ho1, stagesSize]; omega
    have hso1 := hp.sops
    simp only [stagesOps] at hso1
    replace hso1 := hso1.right
    rw [armsOps_length] at hso1
    obtain ⟨hlenb, blk2, ps1, Φ4, e4, l4, b4, g4, f4, c4, d4⟩ := hA W L K rfl hS tl (i₀ + (calls es).length)
      (q + armsSize blocks) rfl i4
      ((show Cells I Φ o1 (q + armsSize blocks) from ⟨by rw [hsz]; exact hcj, hco, hcf⟩).mono (l2.trans l3))
      { hsz.symm ▸ hprs with
        sops := hso1
        sfills := fun f k i hm => hp.sfills f k i (by rw [stagesFills]; exact List.mem_append_right _ hm)
        len := Nat.le_of_succ_le_succ hp.len
        le := by rw [hsz]; exact hp.le }
      (gx1.mono l3) ⟨hxj2, hne2⟩
    have l24 := l3.trans l4
    have l04 := l2.trans l24
    have hslot : ∀ σ' Ψ kh κ (M : MemoryImage κ), Ag σ' Ψ kh κ M →
        M.read (addressOfIndex (Γ.l.tablesBase + (nf + j2))) =
          some (Γ.tgt (o1.at (q + armsSize blocks) j2)) := hp.sfills 0 _ _ (by
      have := (armsFills_mem 0 nf b 0 (q + armsSize blocks) j2 hlenb).1
      simp only [Nat.zero_add] at this
      simp only [stagesFills, List.tail_cons, List.headD_cons, List.mem_append]
      exact Or.inr (Or.inl this))
    refine fin e4 l24 ?_ g4 f4 c4 d4
    refine stagesW_next hjb hj hbs hxj hne hxS (o₁ := .fall es) rfl (b2.mono (ext_le l24))
      (fun es1 h => by cases h; exact b4) fun _ _ _ Ψ hΨ σ' _ kh => ?_
    have hfo := fixed_fwd hi l04 hco hΨ σ' kh
    have hfs := fixed_fwd hi l04 hcf hΨ σ' kh
    have hfx := fixed_fwd i2 l24 hlx2 hΨ σ' kh
    have hfc3 := fixed_fwd i3 l4 hc3 hΨ σ' kh
    have hrd := hS.rds Ψ σ' kh
    exact ⟨slot_hw hrd hfx.1 hfc3.1 (hfx.2.trans hxj2) (fun κ M hM => by rw [hfc3.2]; exact hslot σ' Ψ kh κ M hM),
      jumpTo_of hrd hfo.1 hfc3.1 hfs.1 hfo.2 hfc3.2 hfs.2⟩

theorem leLen_ok {α β : Type} : ∀ {as : List α} {bs : List β}, leLen as bs = true → as.length ≤ bs.length
  | [], _, _ => Nat.zero_le _
  | _ :: _, _ :: _, h => Nat.succ_le_succ (leLen_ok h)

/-- What the head of a chain checks. -/
theorem headC_ok {lx entry : ℕ} (h : headC e x st jn lx entry one sfp = some st1) : atCell e st x lx = true ∧
    isOne e st one = true ∧ isSelfFp e st sfp = true ∧ news e [jn, entry] st = some st1 := by
  obtain ⟨h1, h2⟩ := ife_some h
  simp only [band_iff] at h1
  exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩

/-- **A block that starts with a chain**, from the open chain at its first stage. -/
theorem Walks.chain {hs : List LHint} {lx entry : ℕ} {b : List (List PStmt)} {rest : List Stmt}
    (hb : headC e x st jn lx entry one sfp = some st1) (hlen : leLen Sg ss = true)
    (hO : WalksO e (.match_ x arms :: ss) ⟨jn, one, sfp, firsts, b :: Sg⟩ st1 ps r) :
    Walks e (.match_ x arms :: ss) st (.chain hs jn lx entry one sfp firsts (b :: Sg) :: ps) r rest := by
  intro κ₀ Γ Ag cl ctx I hS Φ tl i₀ pos hi _ hp
  have hE := hS.toEnvOK
  obtain ⟨hlx, hone, hsf, hn⟩ := headC_ok hb
  obtain ⟨hOp, hF⟩ := hp.first
  obtain ⟨hset, hslo, hjmp, hAo, hle⟩ := opsIn_chain hOp
  obtain ⟨j, -, hxj, hne, -, -⟩ := walkArms_pick (x := x) arms 0 fun h => hp.ns (by rw [walk, walk1, h]; rfl)
  simp only [Nat.zero_add] at hxj hne
  set o : Och := ⟨jn, one, sfp, firsts, b :: Sg⟩ with ho
  obtain ⟨Φ2, l2, i2, e2⟩ := news_ok hE [I.kw (.local (pos + 3 + stagesSize o.stages)), Γ.tgt (o.at (pos + 3) j)] rfl
    hi hn
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e2
  obtain ⟨hj2, he2⟩ := e2
  obtain ⟨gx, hx0⟩ := atCell_ok hE hi hlx
  have hx2 := l2 _ _ hx0
  have ho2 := l2 _ _ (isOne_ok hi hone)
  have hs2 := l2 _ _ (isSelfFp_ok hE hi hsf)
  have hsz : pos + blockSize [PStmt.chain hs jn lx entry one sfp firsts (b :: Sg)] =
      pos + 3 + stagesSize o.stages := by simp [blockSize, stmtSize, ho]; omega
  have hp1 := Pre.drained (ops := [PStmt.chain hs jn lx entry one sfp firsts (b :: Sg)]) hp
  rw [hsz] at hp1
  have hfl : ∀ f k i, (k, KVal.at f i) ∈ stagesFills f o.firsts o.stages (pos + 3) → ∀ σ' Ψ kh κ
      (L : MemoryImage κ), Ag σ' Ψ kh κ L → L.read (addressOfIndex (Γ.l.tablesBase + k)) = some (Γ.tgt i) :=
    fun f k i hm => hF f k i (by simpa [blockFills, stmtFills] using hm)
  obtain ⟨hjb, blk, ps2, Φ3, rfl, l3, b3, g3, f3, c3, d3⟩ := hO hS tl i₀ (pos + 3) rfl i2 ⟨hj2, ho2, hs2⟩
    { hp1 with sops := hAo, sfills := hfl, len := Nat.succ_le_succ (leLen_ok hlen), le := hle } (gx.mono l2) ⟨hxj, hne⟩
  refine ⟨[PStmt.chain hs jn lx entry one sfp firsts (b :: Sg)] ++ blk, ps2, Φ3, rfl, l2.trans l3,
    blkW_chainS (Nat.succ_le_succ (leLen_ok hlen)) b3 fun _ Ψ hΨ σ' _ kh _ => ?_, g3, f3, c3, d3⟩
  have hf : ∀ {n w}, Φ2 n = some w → n < I.size ∧ Complete.fwd I.hdr ⟨patchT I Ψ σ', kh⟩ n = w := fun hn =>
    fixed_fwd i2 l3 hn hΨ σ' kh
  have hrd := hS.rds Ψ σ' kh
  refine ⟨set_hw hrd (hf hj2).1 ((hf hj2).2.trans (hS.hkw _)),
    slot_hw hrd (hf hx2).1 (hf he2).1 ((hf hx2).2.trans hxj) (fun κ L hL => ?_),
    jumpTo_of hrd (hf ho2).1 (hf he2).1 (hf hs2).1 (hf ho2).2 (hf he2).2 (hf hs2).2⟩
  rw [(hf he2).2]
  refine hfl 0 _ _ ?_ σ' Ψ kh κ L hL
  have := (armsFills_mem 0 (firsts.headD 0) b 0 (pos + 3) j hjb).1
  simp only [Nat.zero_add] at this
  exact List.mem_append_left _ this

end
end LeanVM.Compiler.CheckC
