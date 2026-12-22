/-
  LeanVM.Compiler.Check.Complete.Frame.Branch

  The checks of `ite` and of a one-stage `match` are right.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Stmts

/-!
# The branches

`stmt_ite` and `stmt_match`, from the blocks of their branches.
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

variable {κ₀ : ℕ}

section

variable {Γ : Site κ₀} {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
  {ctx : Compiler.Ctx} {e : Env} {I : Inst} {st : CSt} {Φ : PF}

theorem Inv.slot (h : Inv I st Φ) {n : ℕ} {w : E} (hn : Φ n = some w) {Φ1 : PF} (hl : Le Φ Φ1) :
    2 ≤ n ∧ n < I.size ∧ ∀ Ψ, Ext Φ1 Ψ → Ψ n = w :=
  ⟨(h.dom n w hn).2.1, (h.dom n w hn).2.2.1, fun _ hΨ => hΨ n w (hl _ _ hn)⟩

/-- The walk of a whole branch. -/
theorem Post.whole {ps : List PStmt} {r : Res} {ss : List Stmt} {o : Out} {i₀ pos : ℕ}
    (h : Post Γ Ag cl ctx e I Φ ps r ss [] o i₀ pos) (hd : r.done = true) (hns : o ≠ .stuck) :
    ∃ Φ1, Le Φ Φ1 ∧ BlkW Γ I ctx Ag cl (Ext Φ1) ps ss [] o i₀ pos ∧ (∀ v ∈ pathVals I.σ ss o, Good I Φ1 v) ∧
      (∀ es, o = .fall es → ∃ st1, r = .fall st1 [] ∧ Inv I st1 Φ1) ∧ RetCells e I o ∧ Bd I Φ1 := by
  obtain ⟨blk, ps1, Φ1, rfl, a2, a3, a4, a5, a6, a7⟩ := h
  cases o with
  | stuck => exact absurd rfl hns
  | fall es =>
    obtain ⟨st1, hr, i1⟩ := a5 es rfl
    obtain rfl := done_fall hd hr
    exact ⟨Φ1, a2, by rwa [List.append_nil], a4, fun _ _ => ⟨st1, hr, i1⟩, a6, a7⟩
  | ret es vs =>
    refine ⟨Φ1, a2, ?_, a4, fun _ h => (nomatch h), a6, a7⟩
    have := a3.append_ret (blk₂ := ps1) (ss₂ := [])
    rwa [List.append_nil ss] at this

theorem Pre.first {X : PStmt} {ps1 : List PStmt} {ss : List Stmt} {o : Out} {i₀ pos : ℕ}
    (h : Pre Γ Ag cl I (X :: ps1) ss o i₀ pos) :
    OpsIn I pos (stmtOps X pos) ∧ Complete.FillsIn Γ Ag pos [X] := by
  have ho := h.ops
  rw [← List.singleton_append, bops_append] at ho
  have hf := h.fills
  rw [← List.singleton_append] at hf
  exact ⟨by simpa [blockOps] using ho.left, hf.left⟩

theorem inK_of (hS : SiteOK Γ Ag cl ctx e I) {c : V} (h : Ev.inK c ∈ I.es) : IsInK (I.σ c) := by
  obtain ⟨rd, hrd⟩ := hS.rd
  simpa [evNT, Ev.Holds] using hS.hRd rd hrd (.inK c) h

theorem RetCells.pre {o : Out} {es : List Ev} (h : RetCells e I o) : RetCells e I (o.pre es) := by
  intro es1 vs he
  cases o with
  | ret es2 vs2 => cases he; exact h es2 vs rfl
  | fall _ => cases he
  | stuck => cases he

theorem stmt_ite (hS : SiteOK Γ Ag cl ctx e I) {c : V} {z n : List Stmt} (hz : BlockOK Γ Ag cl ctx e I z)
    (hn : BlockOK Γ Ag cl ctx e I n) : StmtOK Γ Ag cl ctx e I (.ite c z n) := by
  have hE := hS.toEnvOK
  intro st ps r Φ tl i₀ pos hc hi hp
  have hw : walk1 I.σ (.ite c z n) = (if I.σ c = 0 then walk I.σ z else walk I.σ n).pre [.inK c] := rfl
  rw [ckS.eq_def] at hc; dsimp only at hc
  split at hc
  · next h lc bd sfp zb he ed one nb ps1 =>
    rw [Bool.cond_eq_ite] at hc
    split at hc
    · next hb =>
      simp only [Bool.and_eq_true] at hb
      obtain ⟨hlc, hbd, hsf⟩ := hb
      obtain ⟨hO, hF⟩ := hp.first
      obtain ⟨-, -, hOz, hOn⟩ := opsIn_ite hO
      obtain ⟨hFz, hFn⟩ := fillsIn_ite hF
      have hlc0 := (atCell_ok hE hi hlc).2
      have hsf0 := isFp_ok hE hi hsf
      obtain ⟨Φ1, l1, i1, hbd1⟩ := hi.wr hE hbd (setW I pos)
      have hu : c ∉ I.tmps := hp.uses c (by simp [Stmt.usesList, Stmt.uses])
      have huz : ∀ v ∈ Stmt.usesList z, v ∉ I.tmps := fun v hv => hp.uses v (by
        simp [Stmt.usesList, Stmt.uses, hv])
      have hun : ∀ v ∈ Stmt.usesList n, v ∉ I.tmps := fun v hv => hp.uses v (by
        simp [Stmt.usesList, Stmt.uses, hv])
      have htz : ∀ v ∈ Stmt.tmpsList z, v ∈ I.tmps := fun v hv => hp.tmps v (by
        simp [Stmt.tmpsList, Stmt.tmps, hv])
      have htn : ∀ v ∈ Stmt.tmpsList n, v ∈ I.tmps := fun v hv => hp.tmps v (by
        simp [Stmt.tmpsList, Stmt.tmps, hv])
      have hnsb : (if I.σ c = 0 then walk I.σ z else walk I.σ n) ≠ .stuck := fun h => hp.ns (by rw [hw, h]; rfl)
      have hes := hp.es
      have hcl := hp.cl
      rw [hw, outEs_pre hnsb] at hes
      rw [hw, calls_inK hnsb] at hcl
      have hcK := inK_of hS (hes _ (List.mem_append_left _ (List.mem_singleton_self _)))
      have hpv := pathVals_ite (σ := I.σ) (c := c) (z := z) (nz := n) hnsb
      rw [hw]
      split at hc
      · next rz hcz =>
        rw [Bool.cond_eq_ite] at hc
        split at hc
        · next hdz =>
          by_cases hσ : I.σ c = 0
          · -- the `zero` block
            simp only [hσ, ↓reduceIte] at hnsb hes hcl hpv ⊢
            obtain ⟨Φ2, l2, b2, g2, f2, c2, d2⟩ := (hz _ _ _ Φ1 [] i₀ (pos + 2) hcz i1
              ⟨huz, htz, hnsb, fun ev h => hes ev (List.mem_append_right _ h), hcl, hOz, hFz⟩).whole hdz hnsb
            have l02 := l1.trans l2
            have key : ∀ Φ3, Le Φ2 Φ3 → Bd I Φ3 →
                ((∃ es, walk I.σ z = .fall es) → he = true → (2 ≤ ed ∧ ed < I.size ∧
                  ∀ Ψ, Ext Φ3 Ψ → Ψ ed = setW I (pos + 2 + blockSize zb)) ∧
                  (2 ≤ one ∧ one < I.size ∧ ∀ Ψ, Ext Φ3 Ψ → Ψ one = 1)) →
                (∀ es, walk I.σ z = .fall es → ∃ st1, r = .fall st1 ps1 ∧ Inv I st1 Φ3) →
                Post Γ Ag cl ctx e I Φ (.ite h lc bd sfp zb he ed one nb :: ps1) r [.ite c z n] tl
                  ((walk I.σ z).pre [.inK c]) i₀ pos := fun Φ3 l3 d3 hel hfl => by
              have l03 := l02.trans l3
              refine ⟨[_], ps1, Φ3, rfl, l03, blkW_iteZ1 (rest := []) hS.hI hS.hAg hS.hkw hS.hlocB hσ hu hcK hnsb
                (b2.mono (ext_le l3)) hO (hi.slot hlc0 l03) (i1.slot hbd1 (l2.trans l3)) (hi.slot hsf0 l03) hel,
                fun v hv => ?_, fun es hes1 => ?_, c2.pre, d3⟩
              · rcases List.mem_append.mp (hpv v hv) with hv | hv
                · rw [List.mem_singleton.mp hv]
                  exact (atCell_ok hE hi hlc).1.mono l03
                · exact (g2 v hv).mono l3
              · cases ho : walk I.σ z with
                | fall es2 => exact hfl es2 ho
                | ret _ _ => rw [ho] at hes1; cases hes1
                | stuck => exact absurd ho hnsb
            cases he with
            | true =>
              dsimp only at hc
              rw [Bool.cond_eq_ite] at hc
              split at hc
              · next hone =>
                have hone0 := isOne_ok hi hone
                split at hc
                · next rz1 rn hwf hcn =>
                  rw [Bool.cond_eq_ite] at hc
                  split at hc
                  · cases hc
                    cases ho : walk I.σ z with
                    | stuck => exact absurd ho hnsb
                    | ret es vs =>
                      rw [← ho]
                      exact key Φ2 (Le.refl _) d2 (fun ⟨es1, h1⟩ => by rw [ho] at h1; cases h1)
                        fun es1 h1 => by rw [ho] at h1; cases h1
                    | fall es =>
                      rw [← ho]
                      obtain ⟨st1, rfl, i2⟩ := f2 es ho
                      rw [Res.wrF, Bool.cond_eq_ite] at hwf
                      split at hwf
                      · next hfe =>
                        cases hwf
                        obtain ⟨Φ3, l3, i3, he3⟩ := i2.wr hE hfe (setW I (pos + 2 + blockSize zb))
                        exact key Φ3 l3 i3.bd (fun _ _ => ⟨i3.slot he3 (Le.refl _), hi.slot hone0 (l02.trans l3)⟩)
                          fun _ _ => joinR_left hi (l02.trans l3) i3 _ _ _
                      · cases hwf
                  · cases hc
                · cases hc
              · cases hc
            | false =>
              dsimp only at hc
              rw [Bool.cond_eq_ite] at hc
              split at hc
              · cases hc
                refine key Φ2 (Le.refl _) d2 (fun _ h => nomatch h) fun es h1 => ?_
                obtain ⟨st1, rfl, i2⟩ := f2 es h1
                exact joinR_left hi l02 i2 _ _ _
              · cases hc
          · -- the other block
            simp only [hσ, ↓reduceIte] at hnsb hes hcl hpv ⊢
            cases he with
            | true =>
              dsimp only at hc
              rw [Bool.cond_eq_ite] at hc
              split at hc
              · split at hc
                · next rz1 rn hwf hcn =>
                  rw [Bool.cond_eq_ite] at hc
                  split at hc
                  · next hdn =>
                    cases hc
                    obtain ⟨-, -, hOnb⟩ := hOn rfl
                    obtain ⟨Φ2, l2, b2, g2, f2, c2, d2⟩ := (hn _ _ _ Φ1 [] i₀ _ hcn i1
                      ⟨hun, htn, hnsb, fun ev h => hes ev (List.mem_append_right _ h), hcl, hOnb,
                        hFn rfl⟩).whole hdn hnsb
                    have l02 := l1.trans l2
                    refine ⟨[_], ps1, Φ2, rfl, l02, blkW_iteN (rest := []) hS.hI hS.hAg hS.hkw hS.hlocB hσ hu hcK
                      hnsb (fun _ => b2) (fun h => nomatch h) hO (hi.slot hlc0 l02) (i1.slot hbd1 l2)
                      (hi.slot hsf0 l02), fun v hv => ?_, fun es hes1 => ?_, c2.pre, d2⟩
                    · rcases List.mem_append.mp (hpv v hv) with hv | hv
                      · rw [List.mem_singleton.mp hv]
                        exact (atCell_ok hE hi hlc).1.mono l02
                      · exact g2 v hv
                    · cases ho : walk I.σ n with
                      | fall es2 =>
                        obtain ⟨st1, rfl, i2⟩ := f2 es2 ho
                        exact joinR_right hi l02 i2 _ _ _
                      | ret _ _ => rw [ho] at hes1; cases hes1
                      | stuck => exact absurd ho hnsb
                  · cases hc
                · cases hc
              · cases hc
            | false =>
              dsimp only at hc
              rw [Bool.cond_eq_ite] at hc
              split at hc
              · next hnil =>
                cases hc
                obtain rfl : n = [] := by cases n with
                  | nil => rfl
                  | cons _ _ => cases hnil
                refine ⟨[_], ps1, Φ1, rfl, l1, blkW_iteN (rest := []) hS.hI hS.hAg hS.hkw hS.hlocB hσ hu hcK
                  hnsb (fun h => nomatch h) (fun _ => rfl) hO (hi.slot hlc0 l1) (i1.slot hbd1 (Le.refl _))
                  (hi.slot hsf0 l1), fun v hv => ?_, fun es hes1 => joinR_right hi l1 i1 _ _ _,
                  fun _ _ h => (nomatch h), i1.bd⟩
                rcases List.mem_append.mp (hpv v hv) with hv | hv
                · rw [List.mem_singleton.mp hv]
                  exact (atCell_ok hE hi hlc).1.mono l1
                · simp [walk, pathVals, outEs, retVals, pathSels] at hv
              · cases hc
        · cases hc
      · cases hc
    · cases hc
  · cases hc

/-! ## `match` -/

theorem armDone_fall {last : Bool} {join one sfp : ℕ} {r : Res} {st1 : CSt} {ps : List PStmt}
    (h : r.armDone last join one sfp = true) (hr : r = .fall st1 ps) :
    ps = if last then [] else [.op [] (.jump one join sfp)] := by
  subst hr
  unfold Res.armDone at h
  split at h
  · next heq => cases heq
  · next heq => cases heq; rw [h]; rfl
  · next heq =>
    cases heq
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at h
    obtain ⟨h1, rfl, rfl, rfl⟩ := h
    simp [h1]
  · cases h

theorem isNil_iff {α : Type} (l : List α) : isNil l = decide (l.length = 0) := by cases l <;> simp [isNil]

/-- Each arm is walked from the state at the head, and its state after gives the state after the join. -/
theorem ckArms_arm {join one sfp : ℕ} {ps1 : List PStmt} : ∀ (arms : List (List Stmt)) (blocks : List (List PStmt))
    (r : Res), ckArms e arms blocks st join one sfp ps1 = some r → arms.length = blocks.length ∧
    ∀ j (hj : j < arms.length) (hjb : j < blocks.length), ∃ ra, ckL e arms[j] st blocks[j] = some ra ∧
      ra.armDone (decide (j + 1 = blocks.length)) join one sfp = true ∧
      ∀ a p Φ Φ1, ra = .fall a p → Inv I st Φ → Le Φ Φ1 → Inv I a Φ1 → ∃ b, r = .fall b ps1 ∧ Inv I b Φ1
  | [], [], _, _ => ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | [], _ :: _, _, h => by simp [ckArms] at h
  | _ :: _, [], _, h => by simp [ckArms] at h
  | a :: as, b :: bs, r, h => by
    rw [ckArms] at h
    split at h
    · next ra hra =>
      rw [Bool.cond_eq_ite] at h
      split at h
      · next hd =>
        split at h
        · next r1 hr1 =>
          cases h
          obtain ⟨hl, ih⟩ := ckArms_arm as bs r1 hr1
          refine ⟨by simp [hl], fun j hj hjb => ?_⟩
          cases j with
          | zero =>
            refine ⟨ra, hra, by rw [isNil_iff] at hd; simpa only [List.length_cons, Nat.zero_add, Nat.right_eq_add,
              Nat.add_eq_right] using hd, ?_⟩
            rintro a p Φ Φ1 rfl h0 hle h1
            exact joinR_left h0 hle h1 _ _ _
          | succ j =>
            obtain ⟨rb, h1, h2, h3⟩ := ih j (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hjb)
            refine ⟨rb, h1, by simpa using h2, fun a p Φ Φ1 he h0 hle hi => ?_⟩
            obtain ⟨b, rfl, hb⟩ := h3 a p Φ Φ1 he h0 hle hi
            exact joinR_right h0 hle hb _ _ _
        · cases h
      · cases h
    · cases h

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

theorem stmt_match (hS : SiteOK Γ Ag cl ctx e I) {x : V} {arms : List (List Stmt)}
    (ha : ∀ a ∈ arms, BlockOK Γ Ag cl ctx e I a) : StmtOK Γ Ag cl ctx e I (.match_ x arms) := by
  have hE := hS.toEnvOK
  intro st ps r Φ tl i₀ pos hc hi hp
  rw [ckS.eq_def] at hc; dsimp only at hc
  split at hc
  · next h join lx entry one sfp first blocks ps1 =>
    rw [Bool.cond_eq_ite] at hc
    split at hc
    · next hb =>
      simp only [Bool.and_eq_true] at hb
      obtain ⟨hlx, hone, hsf, hfj, hfe⟩ := hb
      obtain ⟨hO, hF⟩ := hp.first
      obtain ⟨hset, hslo, hjmp, hAo, hle⟩ := opsIn_chain1 hO
      have hns' : walkArms I.σ x 0 arms ≠ .stuck := fun h => hp.ns (by rw [walk1, h])
      obtain ⟨j, hj, hxj, hne, hwj, hsel⟩ := walkArms_pick arms 0 hns'
      simp only [Nat.zero_add] at hxj hne
      have hwo : walk1 I.σ (.match_ x arms) = walk I.σ arms[j] := by rw [← hwj, walk1]
      rw [hwo] at hp ⊢
      obtain ⟨Φ1, l1, i1, hj1⟩ := hi.wr hE hfj (I.kw (.local (pos + 3 + armsSize blocks)))
      obtain ⟨Φ2, l2, i2, he2⟩ := i1.wr hE hfe (Γ.tgt (pos + 3 + armsSize (blocks.take j)))
      have hj2 := l2 _ _ hj1
      have l02 := l1.trans l2
      have hx2 := l02 _ _ (atCell_ok hE hi hlx).2
      have ho2 := l02 _ _ (isOne_ok hi hone)
      have hs2 := l02 _ _ (isFp_ok hE hi hsf)
      obtain ⟨hlen, hall⟩ := ckArms_arm (I := I) arms blocks r hc
      have hjb : j < blocks.length := hlen ▸ hj
      obtain ⟨ra, hra, hdone, hjoin⟩ := hall j hj hjb
      obtain ⟨blk, ps2, Φ3, hbs, l3, b3, g3, f3, c3, d3⟩ := ha _ (List.getElem_mem hj) _ _ _ Φ2 [] i₀ _ hra i2
        ⟨fun v hv => hp.uses v (by simpa [Stmt.usesList, Stmt.uses] using Or.inr (usesArms_get arms j hj v hv)),
          fun v hv => hp.tmps v (by simpa [Stmt.tmpsList, Stmt.tmps] using tmpsArms_get arms j hj v hv),
          hp.ns, hp.es, hp.cl, armsOps_in blocks (pos + 3) j hjb hAo, fills_arm hF hjb⟩
      have hxS : ∀ σ', I.Same σ' → σ' x = I.σ x := fun σ' h => h x (hp.uses x (by simp [Stmt.usesList, Stmt.uses]))
      have hhead : ∀ Ψ, Ext Φ3 Ψ → ∀ σ' (kh : ℕ → E × E), _ := fun Ψ hΨ σ' kh =>
        have hf : ∀ {n w}, Φ2 n = some w → n < I.size ∧ fwd I.hdr ⟨patchT I Ψ σ', kh⟩ n = w := fun hn =>
          ⟨(i2.dom _ _ hn).2.2.1, i2.fwd hn (hΨ.mono l3) σ' kh⟩
        head_words (first := first) (hS.rds Ψ σ' kh) (hf hj2).1 (hf hx2).1 (hf he2).1 (hf ho2).1 (hf hs2).1
          ((hf hj2).2.trans (hS.hkw _)) ((hf hj2).2.trans ((hS.hkw _).trans (hS.hlocB _ hle)))
          ((hf hx2).2.trans hxj) (hf he2).2 (fun κ L hL => slot_chain1 hF hjb σ' Ψ kh κ L hL) (hf ho2).2 (hf hs2).2
      have hpvs : ∀ v ∈ pathVals I.σ [.match_ x arms] (walk I.σ arms[j]), Good I Φ3 v := fun v hv => by
        rcases List.mem_cons.mp (pathVals_match hj hsel v hv) with rfl | hv
        · exact ((atCell_ok hE hi hlx).1.mono l02).mono l3
        · exact g3 v hv
      cases ho : walk I.σ arms[j] with
      | stuck => exact absurd ho hp.ns
      | ret es vs =>
        rw [ho] at b3 hpvs c3
        have b4 := b3.append_ret (blk₂ := ps2) (ss₂ := [])
        rw [List.append_nil, ← hbs] at b4
        exact ⟨[_], ps1, Φ3, rfl, l02.trans l3, blkW_chain1_ret hjb hj hxj hne hxS b4
          (fun _ Ψ hΨ σ' _ kh _ => hhead Ψ hΨ σ' kh), hpvs, fun _ h => (nomatch h), c3, d3⟩
      | fall es =>
        obtain ⟨st3, hr3, i3⟩ := f3 es ho
        rw [ho] at b3 hpvs c3
        have hps2 := armDone_fall hdone hr3
        have hbj : blocks[j] = blk ++ (if j + 1 != blocks.length then [PStmt.op [] (.jump one join sfp)] else []) := by
          rw [hbs, hps2]
          by_cases hl : j + 1 = blocks.length <;> simp [hl]
        exact ⟨[_], ps1, Φ3, rfl, l02.trans l3, blkW_chain1 hjb hj hbj hxj hne hxS b3
          (fun _ Ψ hΨ σ' _ kh _ => hhead Ψ hΨ σ' kh), hpvs, fun _ _ => hjoin _ _ _ _ hr3 i2 l3 i3, c3, d3⟩
    · cases hc
  · cases hc

end

end
end LeanVM.Compiler.CheckC
