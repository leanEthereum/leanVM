/-
  LeanVM.Compiler.Check.Complete.Frame.Ctl

  The words of the control statements.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Atoms

/-!
# The words of the control statements

The branch and `match` lemmas of `Complete.BranchW` for a block that may return on the path: only one that falls through
needs its exit.
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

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

/-- **The words of a one-stage chain whose picked arm returns**, whatever its placed statements end with. -/
theorem blkW_chain1_ret {C : (ℕ → E) → Prop} {h : List LHint} {join lx entry one sfp first : ℕ}
    {blocks : List (List PStmt)} {x : V} {arms : List (List Stmt)} {tl : List Stmt} {es : List Ev} {vs : List V}
    {i₀ pos j : ℕ} (hj : j < blocks.length) (ha : j < arms.length)
    (hx : I.σ x = ofK (addressOfIndex j)) (hne : ∀ i < j, I.σ x ≠ ofK (addressOfIndex i))
    (hxS : ∀ σ', I.Same σ' → σ' x = I.σ x)
    (hB : BlkW Γ I ctx Ag cl C blocks[j] arms[j] [] (.ret es vs) i₀ (pos + 3 + armsSize (blocks.take j)))
    (hhead : PremW I ctx → ∀ Ψ, C Ψ → ∀ σ', I.Same σ' → ∀ kh : ℕ → E × E,
      (∀ o' ∈ blockOps [PStmt.chain h join lx entry one sfp [first] [blocks]] pos, o' ∈ I.ops) →
      HW Γ I.fp (Ag σ' Ψ kh) (Γ.pc0 + pos) (.set join (.local (pos + 3 + armsSize blocks))) ∧
      HW Γ I.fp (Ag σ' Ψ kh) (Γ.pc0 + pos + 1) (.slot lx first entry) ∧
      JumpTo Γ I.fp I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) one entry sfp
        (pos + 3 + armsSize (blocks.take j)) ∧
      (j + 1 ≠ blocks.length → JumpTo Γ I.fp I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) one join sfp
        (pos + 3 + armsSize blocks))) :
    BlkW Γ I ctx Ag cl C [PStmt.chain h join lx entry one sfp [first] [blocks]] [.match_ x arms]
      tl (.ret es vs) i₀ pos := by
  obtain ⟨hs, hl, hok, hW⟩ := hB
  refine ⟨hs, hl, hok, fun hP hK Ψ hΨ σ' hσ kh cs ks next kj kret khalt hops hcs hks hout => ?_⟩
  obtain ⟨hset, hslot, hhd, -⟩ := hhead hP Ψ hΨ σ' hσ kh hops
  have hcs' : ctrlSplit cs = some (.match_ x arms, tl) := by rw [hcs]; rfl
  simp only [wLc, List.isEmpty_nil, ite_true]
  refine wS_chain1 hcs' hset hslot j hj ha (by rw [hxS σ' hσ]; exact hx)
    (fun i hi => by rw [hxS σ' hσ]; exact hne i hi) hhd ?_
  rw [wL_eq_wLc]
  refine hW hP hK Ψ hΨ σ' hσ kh arms[j] ks _ _ kret khalt (fun o' ho' => hops o' ?_) (by simp) hks hout
  have h2 := armsOps_mem blocks (pos + 3) j hj o' ho'
  simp only [blockOps, stmtOps, stagesOps, List.mem_append, List.append_nil]
  exact Or.inr h2

end

end
end LeanVM.Compiler.CheckC
