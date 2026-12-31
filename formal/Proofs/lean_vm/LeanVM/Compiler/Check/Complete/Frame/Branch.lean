/-
  LeanVM.Compiler.Check.Complete.Frame.Branch

  An accepted branch has its words.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Stmts

/-!
# Branches

`Walks.ite`: a branch, from its two blocks. Each leaves a summary (`Sm`), a set of cells or values each: what is true
of the path through one block is true of the summary of both (`SmOK.left`, `SmOK.right`).
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Compiler.Kernel LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

/-! ## Summaries -/

section

variable {e : Env} {I : Inst} {st s : CSt} {Φ : PF} {m : Sm}

/-- The state of a summary, with the definitions of the state `s`. -/
def SmOK (e : Env) (I : Inst) (s : CSt) (m : Sm) (Φ : PF) : Prop :=
  ∃ W L K, m = .fall W L K ∧ Inv e I ⟨W, L, K, s.F, s.D⟩ Φ

/-- **A state is true if it says less**: more cells written on some path, fewer on every path, fewer values known. The
definitions are those of a state true before. -/
theorem Inv.less {a b : CSt} {Φ1 : PF} (h0 : Inv e I st Φ) (hl : Le Φ Φ1) (h : Inv e I a Φ1)
    (hW : ∀ n, bit a.W n = true → bit b.W n = true) (hL : ∀ n, bit b.L n = true → bit a.L n = true)
    (hK : ∀ n, bit b.K n = true → bit a.K n = true) (hF : b.F = st.F) (hD : b.D = st.D) : Inv e I b Φ1 where
  dom n w hn := ⟨hW n (h.dom n w hn).1, (h.dom n w hn).2⟩
  occ n hn := hW n (h.occ n hn)
  lv n hn := h.lv n (hL n hn)
  k n hn := h.k n (hK n hn)
  f n x hn hx := (h0.f n x (hF ▸ hn) hx).mono hl
  d p hp := (h0.d p (hD ▸ hp)).mono hl

/-- The state an arm ends in, with the definitions of the state it starts from. -/
theorem Inv.sm (h0 : Inv e I st Φ) {a : CSt} {Φ1 : PF} (hl : Le Φ Φ1) (h : Inv e I a Φ1) : SmOK e I st a.sm Φ1 :=
  ⟨a.W, a.L, a.K, rfl, h0.less hl h (fun _ h => h) (fun _ h => h) (fun _ h => h) rfl rfl⟩

theorem SmOK.left (h : SmOK e I s m Φ) (m1 : Sm) : SmOK e I s (m.join m1) Φ := by
  obtain ⟨W, L, K, rfl, h⟩ := h
  cases m1 with
  | ret => exact ⟨W, L, K, rfl, h⟩
  | fall W1 L1 K1 =>
    refine ⟨un W W1, it L L1, it K K1, by simp only [Sm.join, natSeqK_eq], h.less (Le.refl _) h (fun n hn => ?_)
      (fun n hn => ?_) (fun n hn => ?_) rfl rfl⟩
    · rw [bit_un, Bool.or_eq_true]; exact Or.inl hn
    all_goals rw [bit_it, Bool.and_eq_true] at hn; exact hn.1

theorem SmOK.right (h : SmOK e I s m Φ) (m1 : Sm) : SmOK e I s (m1.join m) Φ := by
  cases m1 with
  | ret => exact h
  | fall W1 L1 K1 =>
    obtain ⟨W, L, K, rfl, h⟩ := h
    refine ⟨un W1 W, it L1 L, it K1 K, by simp only [Sm.join, natSeqK_eq], h.less (Le.refl _) h (fun n hn => ?_)
      (fun n hn => ?_) (fun n hn => ?_) rfl rfl⟩
    · rw [bit_un, Bool.or_eq_true]; exact Or.inr hn
    all_goals rw [bit_it, Bool.and_eq_true] at hn; exact hn.2

/-- What the walk does after a run of arms. -/
theorem go_some {k : CSt → Option Res} {r : Res} (h : Sm.go s k (some m) = some r) :
    ∀ W L K, m = .fall W L K → k ⟨W, L, K, s.F, s.D⟩ = some r := by
  rintro W L K rfl
  simpa only [Sm.go, natSeqK_eq] using h

/-- What a block that falls through leaves by, and its summary. -/
theorem out_fall {ps : List PStmt} (h : Leave.fall.out e (.fall st ps) = some m) : ps = [] ∧ m = st.sm := by
  simp only [Leave.out] at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

theorem out_exit {ed : ℕ} {ps : List PStmt} (h : (Leave.exit ed).out e (.fall st ps) = some m) :
    ps = [] ∧ fr e st ed = true ∧ m = (st.wr ed).sm := by
  simp only [Leave.out] at h
  split at h
  · obtain ⟨h1, h⟩ := ife_some h
    cases h; exact ⟨rfl, h1, rfl⟩
  · cases h

end

/-! ## The words of a branch -/

section

variable {κ₀ : ℕ} {Γ : Site κ₀}
  {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
  {ctx : Compiler.Ctx} {I : Inst}

/-- What follows the picked block of a branch, asked only if it falls through. -/
theorem outK_ite1 {ob : Out} {c : V} {tl : List Stmt} {next : List Stmt → List (ℕ × ℕ) → Prop}
    {K : Prop} {ks : List (ℕ × ℕ)} {Q : List (ℕ × ℕ) → Prop} (hns : ob ≠ .stuck)
    (h : OutK (ob.pre [.inK c]) tl next K ks) (hQ : (∃ es, ob = .fall es) → ∀ ks', next tl ks' → Q ks') :
    OutK ob [] (fun _ ks' => Q ks') K ks := by
  cases ob with
  | fall es => exact outK_ite hns h (hQ ⟨es, rfl⟩)
  | ret es vs => exact h
  | stuck => exact absurd rfl hns

/-- **The words of a branch whose condition is `0`**: the `SET` of the `else` target, the `JUMP`
falling through into the `zero` block's words, then (with an `else` block) the exit's `SET` and
`JUMP` past the `else` block. The exit's cells are asked only when the
block falls through. -/
theorem blkW_iteZ1 (hI : I.Ok) (hAg : AgOwn I Ag) (hkw : ∀ k, I.kw k = kwOf Γ k)
    (hlocB : ∀ q, q ≤ I.ops.length → kwOf Γ (.local q) = Γ.tgt q)
    {C : (ℕ → E) → Prop} {c : V} {z nz rest tl : List Stmt} {i₀ pos : ℕ}
    {h : List LHint} {lc bdest sfp edest one : ℕ} {zb nb : List PStmt} {e : Bool}
    (hσ0 : I.σ c = 0) (hu : c ∉ I.tmps) (hcK : IsInK (I.σ c)) (hns : walk I.σ z ≠ .stuck)
    (hbz : BlkW Γ I ctx Ag cl C zb z [] (walk I.σ z) i₀ (pos + 2))
    (hO : OpsIn I pos (stmtOps (.ite h lc bdest sfp zb e edest one nb) pos))
    (hlc : 2 ≤ lc ∧ lc < I.size ∧ ∀ Ψ, C Ψ → Ψ lc = I.σ c)
    (hbd : 2 ≤ bdest ∧ bdest < I.size ∧ ∀ Ψ, C Ψ → Ψ bdest = setW I pos)
    (hsf : 2 ≤ sfp ∧ sfp < I.size ∧ ∀ Ψ, C Ψ → Ψ sfp = I.fpw)
    (hel : (∃ es, walk I.σ z = .fall es) → e = true → (2 ≤ edest ∧ edest < I.size ∧
      ∀ Ψ, C Ψ → Ψ edest = setW I (pos + 2 + blockSize zb)) ∧
      (2 ≤ one ∧ one < I.size ∧ ∀ Ψ, C Ψ → Ψ one = 1)) :
    BlkW Γ I ctx Ag cl C [.ite h lc bdest sfp zb e edest one nb] [.ite c z nz] (rest ++ tl)
      ((walk I.σ z).pre [.inK c]) i₀ pos := by
  obtain ⟨hset, hjmp, -, hOe⟩ := opsIn_ite hO
  obtain ⟨hs, hl, hh, hW⟩ := hbz
  have hcalls := calls_inK (c := c) hns
  refine ⟨hs, by rw [hcalls]; exact hl, by rw [hcalls]; exact hh,
    fun hp hK Ψ hΨ σ' hσ kh cs ks next kj kret khalt hbo hcs hks hk => ?_⟩
  have hcs' : ctrlSplit cs = some (.ite c z nz, rest ++ tl) := by rw [hcs]; rfl
  have hr : Rds (Ag σ' Ψ kh) I.fp I.size (fwd I.hdr ⟨patchT I Ψ σ', kh⟩) :=
    fun κ L hL n hn => hAg σ' Ψ kh κ L hL n hn
  obtain ⟨hfc, hfb, hfs⟩ := ite_fwd hI hkw hΨ σ' kh hjmp hset hlc hbd hsf
  have hlen : pos + stmtSize (.ite h lc bdest sfp zb e edest one nb) ≤ I.ops.length := by
    have := hO.len (by simp [stmtOps])
    rwa [stmtOps_length] at this
  have hloc₀ := hlocB (elseAt pos zb e) (by
    unfold elseAt
    unfold stmtSize at hlen
    cases e <;> simp at hlen ⊢ <;> omega)
  simp only [wLc, wS, hcs']
  refine ⟨set_hw hr hbd.2.1 hfb, jw_of hr hlc.2.1 hbd.2.1 hsf.2.1
    (by rw [hfc]; exact hcK) (by rw [hfb, hloc₀]; exact isInK_ofK _)
    (by rw [hfs]; exact isInK_ofK _) (fun _ => ⟨by rw [hσ c hu, hσ0], ?_⟩)
    (fun h0 => absurd (hfc.trans hσ0) h0)⟩
  rw [wL_eq_wLc]
  refine hW hp (klast_inK hK) Ψ hΨ σ' hσ kh z ks _ _ kret khalt (fun o' ho => hbo o' ?_)
    (by rw [List.append_nil]) (by rw [hcalls] at hks; exact hks) (outK_ite1 hns hk fun hfl ks' hn => ?_)
  · simp [blockOps, stmtOps, ho]
  · cases e with
    | false => simpa using hn
    | true =>
      obtain ⟨hset', hjmp', -⟩ := hOe rfl
      obtain ⟨⟨he2, helt, hew⟩, ⟨ho2, holt, how⟩⟩ := hel hfl rfl
      have hfe : fwd I.hdr ⟨patchT I Ψ σ', kh⟩ edest =
          kwOf Γ (.local (elseAt pos zb true + blockSize nb)) :=
        (fwd_patchT he2 (not_tc_of hI hjmp' (by simp [opCells]) fun _ h => nomatch h)).trans
          ((hew Ψ hΨ).trans ((setW_of hset').trans (hkw _)))
      have hfo : fwd I.hdr ⟨patchT I Ψ σ', kh⟩ one = 1 :=
        (fwd_patchT ho2 (not_tc_of hI hjmp' (by simp [opCells]) fun _ h => nomatch h)).trans
          (how Ψ hΨ)
      have hloc' := hlocB (elseAt pos zb true + blockSize nb) (by
        unfold elseAt
        unfold stmtSize at hlen
        simp at hlen ⊢
        omega)
      simp only [↓reduceIte]
      exact ⟨set_hw hr helt hfe, jw_of hr holt helt hsf.2.1
        (by rw [hfo]; exact (isInK_iff 1).mpr ⟨1, ofK_one.symm⟩)
        (by rw [hfe, hloc']; exact isInK_ofK _) (by rw [hfs]; exact isInK_ofK _)
        (fun h0 => absurd (hfo.symm.trans h0) one_ne_zero)
        fun _ => ⟨by rw [hfe, hloc'], hfs, hn⟩⟩

end

/-- The walk of a whole branch: what is left of its placed statements is after a return. -/
theorem Post.whole {κ₀ : ℕ} {Γ : Site κ₀} {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop}
    {cl : List Call} {ctx : Compiler.Ctx} {e : Env} {I : Inst} {Φ : PF} {ps : List PStmt} {r : Res} {ss : List Stmt}
    {o : Out} {i₀ pos : ℕ} (h : Post Γ Ag cl ctx e I Φ ps r ss [] o i₀ pos)
    (hd : ∀ st1 ps1, r = .fall st1 ps1 → ps1 = []) (hns : o ≠ .stuck) :
    ∃ Φ1, Le Φ Φ1 ∧ BlkW Γ I ctx Ag cl (Ext Φ1) ps ss [] o i₀ pos ∧ (∀ v ∈ pathVals I.σ ss o, Good I Φ1 v) ∧
      (∀ es, o = .fall es → ∃ st1, r = .fall st1 [] ∧ Inv e I st1 Φ1) ∧ RetCells e I o ∧ Bd I Φ1 := by
  obtain ⟨blk, ps1, Φ1, rfl, a2, a3, a4, a5, a6, a7⟩ := h
  cases o with
  | stuck => exact absurd rfl hns
  | fall es =>
    obtain ⟨st1, hr, i1⟩ := a5 es rfl
    obtain rfl := hd _ _ hr
    exact ⟨Φ1, a2, by rwa [List.append_nil], a4, fun _ _ => ⟨st1, hr, i1⟩, a6, a7⟩
  | ret es vs =>
    refine ⟨Φ1, a2, ?_, a4, fun _ h => (nomatch h), a6, a7⟩
    have := a3.append_ret (blk₂ := ps1) (ss₂ := [])
    rwa [List.append_nil ss] at this

/-- **A branch**, from its two blocks, each from the state with the target's cell written. Without an `else` block
(`he` false) the other block is empty. -/
theorem Walks.ite {e : Env} {st : CSt} {c : V} {z n : List Stmt} {h : List LHint} {lc bd sfp ed one : ℕ} {he : Bool}
    {zb nb ps : List PStmt} {rz rn r : Res} {m m1 : Sm} {rest : List Stmt} (hlc : atCell e st c lc = true)
    (hbd : fr e st bd = true) (hsf : isSelfFp e st sfp = true) (hone : he = true → isOne e st one = true)
    (hnil : he = false → n = []) (hz : Walks e z (st.wr bd) zb rz)
    (hm : (if he = true then Leave.exit ed else .fall).out e rz = some m)
    (hn : Walks e n (st.wr bd) (if he = true then nb else []) rn) (hm1 : Leave.fall.out e rn = some m1)
    (hr : ∀ W L K, m.join m1 = .fall W L K → r = .fall ⟨W, L, K, st.F, st.D⟩ ps) :
    Walks e [.ite c z n] st (.ite h lc bd sfp zb he ed one nb :: ps) r rest := by
  refine Walks.single fun {κ₀ Γ Ag cl ctx I} hS {Φ} tl i₀ pos hi _ hp => ?_
  have hE := hS.toEnvOK
  have hw : walk1 I.σ (.ite c z n) = (if I.σ c = 0 then walk I.σ z else walk I.σ n).pre [.inK c] := rfl
  obtain ⟨hO, hF⟩ := hp.first
  obtain ⟨-, -, hOz, hOn⟩ := opsIn_ite hO
  obtain ⟨hFz, hFn⟩ := fillsIn_ite hF
  obtain ⟨gc, hlc0⟩ := atCell_ok hE hi hlc
  have hsf0 := isSelfFp_ok hE hi hsf
  obtain ⟨Φ1, l1, i1, hbd1⟩ := hi.wr hE hbd (setW I pos)
  have hu : c ∉ I.tmps := hp.uses c (by simp [Stmt.usesList, Stmt.uses])
  have hnsb : (if I.σ c = 0 then walk I.σ z else walk I.σ n) ≠ .stuck := fun h => hp.ns (by rw [hw, h]; rfl)
  have hes := hp.es
  have hcl := hp.cl
  rw [hw, outEs_pre hnsb] at hes
  rw [hw, calls_inK hnsb] at hcl
  have hcK := inK_of hS (hes _ (List.mem_append_left _ (List.mem_singleton_self _)))
  have hpv := pathVals_ite (σ := I.σ) (c := c) (z := z) (nz := n) hnsb
  -- a block of the branch, from what it leaves by
  have fin : ∀ {Φ3 : PF} {b : List Stmt}, Le Φ Φ3 → SmOK e I st (m.join m1) Φ3 → ∃ st1, r = .fall st1 ps ∧
      Inv e I st1 Φ3 := fun _ ⟨W, L, K, h, h1⟩ => ⟨_, hr W L K h, h1⟩
  rw [hw]
  by_cases hσ : I.σ c = 0
  · -- the `zero` block
    simp only [hσ, ↓reduceIte] at hnsb hes hcl hpv ⊢
    have hdz : ∀ st1 ps1, rz = .fall st1 ps1 → ps1 = [] := by
      rintro st1 ps1 rfl
      cases he
      · exact (out_fall hm).1
      · exact (out_exit hm).1
    obtain ⟨Φ2, l2, b2, g2, f2, c2, d2⟩ := (hz hS [] i₀ (pos + 2) i1 (fun _ _ => Through.nil _)
      ⟨fun v hv => hp.uses v (by simp [Stmt.usesList, Stmt.uses, hv]),
        fun v hv => hp.tmps v (by simp [Stmt.tmpsList, Stmt.tmps, hv]), hnsb,
        fun ev h => hes ev (List.mem_append_right _ h), hcl, hOz, hFz⟩).whole hdz hnsb
    have l02 := l1.trans l2
    -- the exit's cell, if the block falls through into an exit
    obtain ⟨Φ3, l3, d3, hel, hfl⟩ : ∃ Φ3, Le Φ2 Φ3 ∧ Bd I Φ3 ∧
        ((∃ es, walk I.σ z = .fall es) → he = true → (2 ≤ ed ∧ ed < I.size ∧
          ∀ Ψ, Ext Φ3 Ψ → Ψ ed = setW I (pos + 2 + blockSize zb)) ∧
          (2 ≤ one ∧ one < I.size ∧ ∀ Ψ, Ext Φ3 Ψ → Ψ one = 1)) ∧
        ∀ es, walk I.σ z = .fall es → SmOK e I st m Φ3 := by
      cases ho : walk I.σ z with
      | stuck => exact absurd ho hnsb
      | ret es vs => exact ⟨Φ2, Le.refl _, d2, fun ⟨_, h⟩ => (nomatch h), fun _ h => (nomatch h)⟩
      | fall es =>
        obtain ⟨st1, rfl, i2⟩ := f2 es ho
        cases he with
        | false =>
          obtain ⟨-, rfl⟩ := out_fall hm
          exact ⟨Φ2, Le.refl _, d2, fun _ h => (nomatch h), fun _ _ => hi.sm l02 i2⟩
        | true =>
          obtain ⟨-, hfe, rfl⟩ := out_exit hm
          obtain ⟨Φ3, l3, i3, he3⟩ := i2.wr hE hfe (setW I (pos + 2 + blockSize zb))
          exact ⟨Φ3, l3, i3.bd, fun _ _ => ⟨i3.slot he3 (Le.refl _), hi.slot (isOne_ok hi (hone rfl)) (l02.trans l3)⟩,
            fun _ _ => hi.sm (l02.trans l3) i3⟩
    have l03 := l02.trans l3
    refine ⟨[_], ps, Φ3, rfl, l03, blkW_iteZ1 (rest := []) hS.hI hS.hAg hS.hkw hS.hlocB hσ hu hcK hnsb
      (b2.mono (ext_le l3)) hO (hi.slot hlc0 l03) (i1.slot hbd1 (l2.trans l3)) (hi.slot hsf0 l03) hel,
      fun v hv => ?_, fun es hes1 => ?_, c2.pre, d3⟩
    · rcases List.mem_append.mp (hpv v hv) with hv | hv
      · rw [List.mem_singleton.mp hv]; exact gc.mono l03
      · exact (g2 v hv).mono l3
    · obtain ⟨_, es2, -, ho, -⟩ := Out.seq_eq_fall (o := .fall [.inK c]) hes1
      exact fin (b := z) l03 ((hfl es2 ho).left m1)
  · -- the other block
    simp only [hσ, ↓reduceIte] at hnsb hes hcl hpv ⊢
    have hdn : ∀ st1 ps1, rn = .fall st1 ps1 → ps1 = [] := by rintro st1 ps1 rfl; exact (out_fall hm1).1
    obtain ⟨Φ2, l2, b2, g2, f2, c2, d2⟩ := (hn hS [] i₀ (elseAt pos zb he) i1 (fun _ _ => Through.nil _)
      ⟨fun v hv => hp.uses v (by simp [Stmt.usesList, Stmt.uses, hv]),
        fun v hv => hp.tmps v (by simp [Stmt.tmpsList, Stmt.tmps, hv]), hnsb,
        fun ev h => hes ev (List.mem_append_right _ h), hcl, (by
          cases he
          · exact fun k hk => absurd hk (Nat.not_lt_zero _)
          · exact (hOn rfl).2.2), (by
          cases he
          · exact fun _ _ _ h => by simp [blockFills] at h
          · exact hFn rfl)⟩).whole hdn hnsb
    have l02 := l1.trans l2
    refine ⟨[_], ps, Φ2, rfl, l02, blkW_iteN (rest := []) hS.hI hS.hAg hS.hkw hS.hlocB hσ hu hcK hnsb
      (fun h => by simpa [h] using b2) hnil hO (hi.slot hlc0 l02) (i1.slot hbd1 l2) (hi.slot hsf0 l02),
      fun v hv => ?_, fun es hes1 => ?_, c2.pre, d2⟩
    · rcases List.mem_append.mp (hpv v hv) with hv | hv
      · rw [List.mem_singleton.mp hv]; exact gc.mono l02
      · exact g2 v hv
    · obtain ⟨_, es2, -, ho, -⟩ := Out.seq_eq_fall (o := .fall [.inK c]) hes1
      obtain ⟨st1, rfl, i2⟩ := f2 es2 ho
      obtain ⟨-, rfl⟩ := out_fall hm1
      exact fin (b := n) l02 ((hi.sm l02 i2).right m)

end
end LeanVM.Compiler.CheckC
