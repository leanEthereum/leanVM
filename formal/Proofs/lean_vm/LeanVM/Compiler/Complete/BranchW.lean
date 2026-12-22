/-
  LeanVM.Compiler.Complete.BranchW

  The words of placed branches and chains.
-/

module

public import LeanVM.Compiler.Complete.BlkW

/-!
# The words of placed branches

An `ite` (`blkW_iteN`), a `match` of one stage (`blkW_chain1`) and a chain of stages (`StagesW`, `stagesW_join`,
`stagesW_next`, `blkW_chainS`), from the words of the arm the path takes.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

section

variable {κ₀ : ℕ} {Γ : Site κ₀}
  {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
  {ctx : Compiler.Ctx} {I : Inst}

theorem FillsIn.drop {p₀ : ℕ} {a b : List PStmt} (h : FillsIn Γ Ag p₀ (a ++ b)) :
    FillsIn Γ Ag (p₀ + blockSize a) b :=
  fun f k i hm => h f k i (by rw [blockFills_append]; exact List.mem_append_right _ hm)

end

section

variable {κ₀ : ℕ} {Γ : Site κ₀}
  {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
  {ctx : Compiler.Ctx} {I : Inst}

/-- Instructions at a position of the final placement end within it. -/
theorem OpsIn.len {p : ℕ} {ops : List LOp} (h : OpsIn I p ops) (hne : ops ≠ []) :
    p + ops.length ≤ I.ops.length := by
  have hl : ops.length - 1 < ops.length := by
    cases ops with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have h2 := (List.getElem?_eq_some_iff.mp (h _ hl)).1
  omega

/-- The word of the `SET` the final placement has at the absolute position `pos`. -/
def setW (I : Inst) (pos : ℕ) : E :=
  match I.ops[pos]? with
  | some (.set _ k) => I.kw k
  | _ => 0

theorem setW_of {pos o : ℕ} {k : KVal} (h : I.ops[pos]? = some (.set o k)) :
    setW I pos = I.kw k := by
  unfold setW
  rw [h]

/-- A branch's instructions: the `SET` of the `else` target, the `JUMP`, the `zero` block, and
with an `else` block its exit's `SET` and `JUMP` and the block. -/
theorem opsIn_ite {pos : ℕ} {h : List LHint} {lc bdest sfp edest one : ℕ} {zb nb : List PStmt}
    {e : Bool} (hO : OpsIn I pos (stmtOps (.ite h lc bdest sfp zb e edest one nb) pos)) :
    I.ops[pos]? = some (.set bdest (.local (elseAt pos zb e))) ∧ LOp.jump lc bdest sfp ∈ I.ops ∧
    OpsIn I (pos + 2) (blockOps zb (pos + 2)) ∧
    (e = true → I.ops[pos + 2 + blockSize zb]? =
        some (.set edest (.local (elseAt pos zb e + blockSize nb))) ∧
      LOp.jump one edest sfp ∈ I.ops ∧ OpsIn I (elseAt pos zb e) (blockOps nb (elseAt pos zb e))) := by
  simp only [stmtOps] at hO
  have hL := hO.left
  have h0 := hO 0 (by simp)
  refine ⟨by simpa using h0, hO.mem _ (by simp), ?_, fun he => ?_⟩
  · have := hL.right
    simpa using this
  · subst he
    have hR := hO.right
    simp only [↓reduceIte, List.length_append, blockOps_length, List.length_cons,
      List.length_nil] at hR
    have e1 : pos + (0 + 1 + 1 + blockSize zb) = pos + 2 + blockSize zb := by omega
    rw [e1] at hR
    have hR0 := hR 0 (by simp)
    have hRr := hR.right
    have e2 : pos + 2 + blockSize zb + [LOp.set edest (.local (elseAt pos zb true + blockSize nb)),
        LOp.jump one edest sfp].length = elseAt pos zb true := by simp [elseAt]
    rw [e2] at hRr
    exact ⟨by simpa using hR0, hR.mem _ (by simp), hRr⟩

theorem fillsIn_ite {pos : ℕ} {h : List LHint} {lc bdest sfp edest one : ℕ} {zb nb : List PStmt}
    {e : Bool} (hF : FillsIn Γ Ag pos [.ite h lc bdest sfp zb e edest one nb]) :
    FillsIn Γ Ag (pos + 2) zb ∧ (e = true → FillsIn Γ Ag (elseAt pos zb e) nb) :=
  ⟨fun f k i hm => hF f k i (by simp [blockFills, stmtFills, hm]),
    fun he f k i hm => hF f k i (by subst he; simp [blockFills, stmtFills, hm])⟩

/-- A branch's events make no call but the picked block's. -/
theorem calls_inK {ob : Out} {c : V} (hns : ob ≠ .stuck) :
    calls (outEs (ob.pre [.inK c])) = calls (outEs ob) := by
  rw [outEs_pre hns, calls_append']
  simp [calls, Ev.call?]

/-- What follows the picked block of a branch is what follows the branch. -/
theorem outK_ite {ob : Out} {c : V} {tl : List Stmt} {next : List Stmt → List (ℕ × ℕ) → Prop}
    {K : Prop} {ks : List (ℕ × ℕ)} {Q : List (ℕ × ℕ) → Prop} (hns : ob ≠ .stuck)
    (h : OutK (ob.pre [.inK c]) tl next K ks) (hQ : ∀ ks', next tl ks' → Q ks') :
    OutK ob [] (fun _ ks' => Q ks') K ks := by
  cases ob with
  | fall es =>
    intro cs' _
    have h' : next tl (ks.drop (calls ([Ev.inK c] ++ es)).length) := h tl rfl
    have hc : calls ([Ev.inK c] ++ es) = calls es := rfl
    rw [hc] at h'
    exact hQ _ h'
  | ret es vs => exact h
  | stuck => exact absurd rfl hns

/-- A branch's events past its condition's end where the picked block's do. -/
theorem klast_inK {ob : Out} {c : V} {i₀ : ℕ} (h : KLast I (ob.pre [.inK c]) i₀) :
    KLast I ob i₀ := fun es vs he => by
  subst he
  have := h (.inK c :: es) vs rfl
  rwa [show calls (Ev.inK c :: es) = calls es from rfl] at this

/-- The values a branch's path reads: its condition and the picked block's. -/
theorem pathVals_ite {σ : Val} {c : V} {z nz : List Stmt} {ob : Out} (hns : ob ≠ .stuck) :
    ∀ v ∈ pathVals σ [.ite c z nz] (ob.pre [.inK c]),
      v ∈ [c] ++ pathVals σ (if σ c = 0 then z else nz) ob := by
  intro v hv
  have hsel : pathSels σ [Stmt.ite c z nz] = sels1 σ (.ite c z nz) := by
    simp only [pathSels]
    split <;> simp
  have hr : retVals (ob.pre [.inK c]) = retVals ob := by
    cases ob <;> simp [Out.pre, retVals]
  simp only [pathVals, outEs_pre hns, hsel, hr, sels1] at hv ⊢
  by_cases h : σ c = 0 <;> simp_all [Ev.uses]

/-- The frame words of a branch's condition, `else` target and frame pointer cells. -/
theorem ite_fwd (hI : I.Ok) (hkw : ∀ k, I.kw k = kwOf Γ k) {C : (ℕ → E) → Prop}
    {Ψ : ℕ → E} (hΨ : C Ψ) (σ' : Val) (kh : ℕ → E × E) {c : V} {lc bdest sfp pos q : ℕ}
    (hjmp : LOp.jump lc bdest sfp ∈ I.ops) (hset : I.ops[pos]? = some (.set bdest (.local q)))
    (hlc : 2 ≤ lc ∧ lc < I.size ∧ ∀ Ψ, C Ψ → Ψ lc = I.σ c)
    (hbd : 2 ≤ bdest ∧ bdest < I.size ∧ ∀ Ψ, C Ψ → Ψ bdest = setW I pos)
    (hsf : 2 ≤ sfp ∧ sfp < I.size ∧ ∀ Ψ, C Ψ → Ψ sfp = I.fpw) :
    fwd I.hdr ⟨patchT I Ψ σ', kh⟩ lc = I.σ c ∧
      fwd I.hdr ⟨patchT I Ψ σ', kh⟩ bdest = kwOf Γ (.local q) ∧
      fwd I.hdr ⟨patchT I Ψ σ', kh⟩ sfp = ofK (addressOfIndex I.fp) :=
  ⟨(fwd_patchT hlc.1 (not_tc_of hI hjmp (by simp [opCells]) fun _ h => nomatch h)).trans
      (hlc.2.2 Ψ hΨ),
    (fwd_patchT hbd.1 (not_tc_of hI hjmp (by simp [opCells]) fun _ h => nomatch h)).trans
      ((hbd.2.2 Ψ hΨ).trans ((setW_of hset).trans (hkw _))),
    (fwd_patchT hsf.1 (not_tc_of hI hjmp (by simp [opCells]) fun _ h => nomatch h)).trans
      (hsf.2.2 Ψ hΨ)⟩

/-- **The words of a branch whose condition is not `0`**: the `SET` of the `else` target, the
`JUMP` to it, the `else` block's words there (or the join, without one). -/
theorem blkW_iteN (hI : I.Ok) (hAg : AgOwn I Ag) (hkw : ∀ k, I.kw k = kwOf Γ k)
    (hlocB : ∀ q, q ≤ I.ops.length → kwOf Γ (.local q) = Γ.tgt q)
    {C : (ℕ → E) → Prop} {c : V} {z nz rest tl : List Stmt} {i₀ pos : ℕ}
    {h : List LHint} {lc bdest sfp edest one : ℕ} {zb nb : List PStmt} {e : Bool}
    (hσ0 : I.σ c ≠ 0) (hu : c ∉ I.tmps) (hcK : IsInK (I.σ c)) (hns : walk I.σ nz ≠ .stuck)
    (hbn : e = true → BlkW Γ I ctx Ag cl C nb nz [] (walk I.σ nz) i₀ (elseAt pos zb e))
    (hne : e = false → nz = [])
    (hO : OpsIn I pos (stmtOps (.ite h lc bdest sfp zb e edest one nb) pos))
    (hlc : 2 ≤ lc ∧ lc < I.size ∧ ∀ Ψ, C Ψ → Ψ lc = I.σ c)
    (hbd : 2 ≤ bdest ∧ bdest < I.size ∧ ∀ Ψ, C Ψ → Ψ bdest = setW I pos)
    (hsf : 2 ≤ sfp ∧ sfp < I.size ∧ ∀ Ψ, C Ψ → Ψ sfp = I.fpw) :
    BlkW Γ I ctx Ag cl C [.ite h lc bdest sfp zb e edest one nb] [.ite c z nz] (rest ++ tl)
      ((walk I.σ nz).pre [.inK c]) i₀ pos := by
  obtain ⟨hset, hjmp, -, -⟩ := opsIn_ite hO
  have hcalls := calls_inK (c := c) hns
  have hlen : pos + stmtSize (.ite h lc bdest sfp zb e edest one nb) ≤ I.ops.length := by
    have := hO.len (by simp [stmtOps])
    rwa [stmtOps_length] at this
  have hloc₀ := hlocB (elseAt pos zb e) (by
    unfold elseAt
    unfold stmtSize at hlen
    cases e <;> simp at hlen ⊢ <;> omega)
  cases e with
  | true =>
    obtain ⟨hs, hl, hh, hW⟩ := hbn rfl
    refine ⟨hs, by rw [hcalls]; exact hl, by rw [hcalls]; exact hh,
      fun hp hK Ψ hΨ σ' hσ kh cs ks next kj kret khalt hbo hcs hks hk => ?_⟩
    have hcs' : ctrlSplit cs = some (.ite c z nz, rest ++ tl) := by rw [hcs]; rfl
    have hr : Rds (Ag σ' Ψ kh) I.fp I.size (fwd I.hdr ⟨patchT I Ψ σ', kh⟩) :=
      fun κ L hL n hn => hAg σ' Ψ kh κ L hL n hn
    obtain ⟨hfc, hfb, hfs⟩ := ite_fwd hI hkw hΨ σ' kh hjmp hset hlc hbd hsf
    simp only [wLc, wS, hcs']
    refine ⟨set_hw hr hbd.2.1 hfb, jw_of hr hlc.2.1 hbd.2.1 hsf.2.1
      (by rw [hfc]; exact hcK) (by rw [hfb, hloc₀]; exact isInK_ofK _)
      (by rw [hfs]; exact isInK_ofK _) (fun h0 => absurd (hfc.symm.trans h0) hσ0)
      fun _ => ⟨by rw [hσ c hu]; exact hσ0, by rw [hfb, hloc₀], hfs, ?_⟩⟩
    simp only [↓reduceIte]
    rw [wL_eq_wLc]
    exact hW hp (klast_inK hK) Ψ hΨ σ' hσ kh nz ks _ _ kret khalt
      (fun o' ho => hbo o' (by simp [blockOps, stmtOps, ho])) (by rw [List.append_nil])
      (by rw [hcalls] at hks; exact hks) (outK_ite hns hk fun ks' hn => hn)
  | false =>
    obtain rfl := hne rfl
    refine ⟨[], by rw [hcalls]; rfl, HsOk.nil _ _ _,
      fun hp hK Ψ hΨ σ' hσ kh cs ks next kj kret khalt hbo hcs hks hk => ?_⟩
    have hcs' : ctrlSplit cs = some (.ite c z [], rest ++ tl) := by rw [hcs]; rfl
    have hr : Rds (Ag σ' Ψ kh) I.fp I.size (fwd I.hdr ⟨patchT I Ψ σ', kh⟩) :=
      fun κ L hL n hn => hAg σ' Ψ kh κ L hL n hn
    obtain ⟨hfc, hfb, hfs⟩ := ite_fwd hI hkw hΨ σ' kh hjmp hset hlc hbd hsf
    simp only [wLc, wS, hcs']
    refine ⟨set_hw hr hbd.2.1 hfb, jw_of hr hlc.2.1 hbd.2.1 hsf.2.1
      (by rw [hfc]; exact hcK) (by rw [hfb, hloc₀]; exact isInK_ofK _)
      (by rw [hfs]; exact isInK_ofK _) (fun h0 => absurd (hfc.symm.trans h0) hσ0)
      fun _ => ⟨by rw [hσ c hu]; exact hσ0, by rw [hfb, hloc₀], hfs, ?_⟩⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hk (rest ++ tl) rfl

end

/-- **The arm `walkArms` runs**: the first arm `j` whose index the selector's word is. -/
theorem walkArms_pick {σ : Val} {x : V} : ∀ (arms : List (List Stmt)) (j₀ : ℕ),
    walkArms σ x j₀ arms ≠ .stuck → ∃ j, ∃ hj : j < arms.length,
      σ x = ofK (addressOfIndex (j₀ + j)) ∧ (∀ i < j, σ x ≠ ofK (addressOfIndex (j₀ + i))) ∧
      walkArms σ x j₀ arms = walk σ arms[j] ∧ armSels σ x j₀ arms = pathSels σ arms[j]
  | [], _, h => absurd (by simp [walkArms]) h
  | a :: as, j₀, h => by
    by_cases hx : σ x = ofK (addressOfIndex j₀)
    · exact ⟨0, by simp, by simpa using hx, fun _ h => absurd h (Nat.not_lt_zero _),
        by simp [walkArms, hx], by simp [armSels, hx]⟩
    · have h' : walkArms σ x (j₀ + 1) as ≠ .stuck := by simpa [walkArms, hx] using h
      obtain ⟨j, hj, h1, h2, h3, h4⟩ := walkArms_pick as (j₀ + 1) h'
      refine ⟨j + 1, by simp; omega, by rw [h1]; congr 2; omega, fun i hi => ?_,
        by simpa [walkArms, hx] using h3, by simpa [armSels, hx] using h4⟩
      cases i with
      | zero => simpa using hx
      | succ i =>
        have := h2 i (by omega)
        rwa [show j₀ + 1 + i = j₀ + (i + 1) by omega] at this

section

variable {κ₀ : ℕ} {Γ : Site κ₀} {fp : ℕ} {σ : Val} {hdr : E × E} {FS : FrameSpec}
  {Ag : (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}

/-- **Into the arm a stage's selector picks**: the jump lands on arm `j`'s first instruction, the
frame pointer kept, and the arm's words hold, its fall through jumping on past it. -/
theorem wArms_pick {xv : V} {kj : List (ℕ × ℕ) → E → E → Prop} {kret khalt : Prop}
    {ks : List (ℕ × ℕ)} {d f : E} : ∀ (pas : List (List PStmt)) (arms : List (List Stmt))
    (j₀ pos j : ℕ) (hj : j < pas.length) (ha : j < arms.length),
    σ xv = ofK (addressOfIndex (j₀ + j)) → (∀ i < j, σ xv ≠ ofK (addressOfIndex (j₀ + i))) →
    d = Γ.tgt (pos + armsSize (pas.take j)) → f = ofK (addressOfIndex fp) →
    wL Γ fp σ hdr FS Ag cl pas[j] arms[j] (pos + armsSize (pas.take j)) ks
      (fun ks' => kj ks' (Γ.tgt (pos + armsSize (pas.take j) + blockSize pas[j]))
        (ofK (addressOfIndex fp))) kj kret khalt →
    wArms Γ fp σ hdr FS Ag cl xv pas arms j₀ pos kj kret khalt ks d f
  | [], _, _, _, _, hj, _, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, _, ha, _, _, _, _, _ => absurd ha (Nat.not_lt_zero _)
  | pa :: pas, a :: as, j₀, pos, 0, _, _, hx, _, hd, hf, hw => by
    simp only [Nat.add_zero] at hx
    simp only [List.take_zero, armsSize, Nat.add_zero] at hd hw
    rw [wArms]
    simp only [hx, ite_true]
    exact ⟨hd, hf, hw⟩
  | pa :: pas, a :: as, j₀, pos, j + 1, hj, ha, hx, hne, hd, hf, hw => by
    rw [wArms]
    have h0 : σ xv ≠ ofK (addressOfIndex j₀) := by simpa using hne 0 (Nat.succ_pos _)
    simp only [h0, ite_false]
    have e : pos + armsSize ((pa :: pas).take (j + 1)) =
        pos + blockSize pa + armsSize (pas.take j) := by
      simp only [List.take_succ_cons, armsSize]; omega
    refine wArms_pick pas as (j₀ + 1) (pos + blockSize pa) j (by simpa using hj)
      (by simpa using ha) (by rw [hx]; congr 2; omega) (fun i hi => ?_) (by rw [hd, e])
      hf (by rw [e] at hw; simpa using hw)
    have := hne (i + 1) (by omega)
    rwa [show j₀ + (i + 1) = j₀ + 1 + i by omega] at this

variable (Γ fp hdr FS Ag) in
/-- A `JUMP` to the instruction `t` of the function, the frame kept, whatever it falls into. -/
def JumpTo (oc od of t : ℕ) : Prop :=
  ∀ (fall : Prop) (taken : E → E → Prop), taken (Γ.tgt t) (ofK (addressOfIndex fp)) →
    JW fp hdr FS Ag oc od of fall taken

/-- **The words of a one-stage chain** (a `match` whose arms jump to the join): the join's `SET`,
the table read at the selector and the jump into the picked arm `j`, whose words (`wL`) end by
going on at the join with the statements after the `match`. -/
theorem wS_chain1 {h : List LHint} {join lx entry one sfp first : ℕ}
    {blocks : List (List PStmt)} {cs rest : List Stmt} {xv : V} {arms : List (List Stmt)}
    {pos : ℕ} {ks : List (ℕ × ℕ)} {next : List Stmt → List (ℕ × ℕ) → Prop}
    {kj : List (ℕ × ℕ) → E → E → Prop} {kret khalt : Prop}
    (hcs : ctrlSplit cs = some (.match_ xv arms, rest))
    (hset : HW Γ fp Ag (Γ.pc0 + pos) (.set join (.local (pos + 3 + armsSize blocks))))
    (hslot : HW Γ fp Ag (Γ.pc0 + pos + 1) (.slot lx first entry))
    (j : ℕ) (hj : j < blocks.length) (ha : j < arms.length)
    (hx : σ xv = ofK (addressOfIndex j)) (hne : ∀ i < j, σ xv ≠ ofK (addressOfIndex i))
    (hhead : JumpTo Γ fp hdr FS Ag one entry sfp (pos + 3 + armsSize (blocks.take j)))
    (harm : wL Γ fp σ hdr FS Ag cl blocks[j] arms[j] (pos + 3 + armsSize (blocks.take j)) ks
      (fun ks' => Γ.tgt (pos + 3 + armsSize (blocks.take j) + blockSize blocks[j]) =
          Γ.tgt (pos + 3 + armsSize blocks) ∧ next rest ks')
      (fun ks' d f => d = Γ.tgt (pos + 3 + armsSize blocks) ∧ f = ofK (addressOfIndex fp) ∧
        next rest ks') kret khalt) :
    wS Γ fp σ hdr FS Ag cl (.chain h join lx entry one sfp [first] [blocks]) cs pos ks next kj
      kret khalt := by
  simp only [wS, hcs, stagesSize, Nat.add_zero, List.headD_cons]
  refine ⟨hset, hslot, hhead _ _ ?_⟩
  simp only [List.length_singleton, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, wStages]
  refine wArms_pick blocks arms 0 (pos + 3) j hj ha (by simpa using hx)
    (fun i hi => by simpa using hne i hi) rfl rfl ?_
  simp only [true_and]
  exact harm

/-- **The words of the picked arm of a last stage**: its block's words given how its path ends,
then the jump to the join (an arm but the last) or the fall into it (the last arm). -/
theorem wL_arm_join {o : Out} {blk : List PStmt} {a : List Stmt} {p T j n join one sfp : ℕ}
    {ks : List (ℕ × ℕ)} {N : List (ℕ × ℕ) → Prop} {K kret khalt : Prop}
    (hblk : ∀ (next : List Stmt → List (ℕ × ℕ) → Prop) (kj : List (ℕ × ℕ) → E → E → Prop),
      OutK o [] next K ks → wLc Γ fp σ hdr FS Ag cl blk a p ks next kj kret khalt)
    (hout : OutK o [] (fun _ ks' => N ks') K ks)
    (hlast : j + 1 = n → p + blockSize blk = T)
    (hjump : j + 1 ≠ n → JumpTo Γ fp hdr FS Ag one join sfp T) :
    wL Γ fp σ hdr FS Ag cl (blk ++ (if j + 1 != n then [PStmt.op [] (.jump one join sfp)] else []))
      a p ks (fun ks' => Γ.tgt (p + blockSize (blk ++
        (if j + 1 != n then [PStmt.op [] (.jump one join sfp)] else []))) = Γ.tgt T ∧ N ks')
      (fun ks' d f => d = Γ.tgt T ∧ f = ofK (addressOfIndex fp) ∧ N ks') kret khalt := by
  rw [wL_eq_wLc]
  by_cases hl : j + 1 = n
  · have e : (j + 1 != n) = false := by simp [hl]
    simp only [e, Bool.false_eq_true, ite_false, List.append_nil]
    refine hblk _ _ ?_
    cases o with
    | fall es => exact fun cs' hc => ⟨by rw [hlast hl], hout cs' hc⟩
    | ret es vs => exact hout
    | stuck => exact hout.elim
  · have e : (j + 1 != n) = true := by simp [hl]
    simp only [e, ite_true]
    rw [wLc_append Γ fp σ hdr FS Ag cl _ _ (List.cons_ne_nil _ _)]
    refine hblk _ _ ?_
    cases o with
    | fall es =>
      intro cs' hc
      simp only [wLc, wS, List.isEmpty_nil, ite_true]
      exact hjump hl _ _ ⟨rfl, rfl, hout cs' hc⟩
    | ret es vs => exact hout
    | stuck => exact hout.elim

/-- **The words of the picked arm of a stage that dispatches into the next**: its block's words
given how its path ends, then the read of the next stage's table and the jump to the arm `T` it
names, where the next stage's words `kj` hold. -/
theorem wL_arm_next {o : Out} {blk : List PStmt} {a : List Stmt} {p T lx nf e one sfp : ℕ}
    {ks : List (ℕ × ℕ)} {Nf : List (ℕ × ℕ) → Prop} {kj : List (ℕ × ℕ) → E → E → Prop}
    {K kret khalt : Prop}
    (hblk : ∀ (next : List Stmt → List (ℕ × ℕ) → Prop) (kj : List (ℕ × ℕ) → E → E → Prop),
      OutK o [] next K ks → wLc Γ fp σ hdr FS Ag cl blk a p ks next kj kret khalt)
    (hout : OutK o [] (fun _ ks' => kj ks' (Γ.tgt T) (ofK (addressOfIndex fp))) K ks)
    (hslot : HW Γ fp Ag (Γ.pc0 + (p + blockSize blk)) (.slot lx nf e))
    (hjump : JumpTo Γ fp hdr FS Ag one e sfp T) :
    wL Γ fp σ hdr FS Ag cl (blk ++ [PStmt.op [] (.slot lx nf e), .op [] (.jump one e sfp)])
      a p ks Nf kj kret khalt := by
  rw [wL_eq_wLc, wLc_append Γ fp σ hdr FS Ag cl _ _ (List.cons_ne_nil _ _)]
  refine hblk _ _ ?_
  cases o with
  | fall es =>
    intro cs' hc
    simp only [wLc, wS, List.isEmpty_nil, ite_true]
    exact ⟨hslot, hjump _ _ (hout cs' hc)⟩
  | ret es vs => exact hout
  | stuck => exact hout.elim

/-- **The words of a chain** from its head (the join's `SET`, the first table read, the jump into
the arm `T` the first selector names) and its stages' words from there. -/
theorem wS_chain {h : List LHint} {join lx entry one sfp : ℕ} {firsts : List ℕ}
    {stages : List (List (List PStmt))} {cs rest : List Stmt} {s : Stmt} {pos T : ℕ}
    {ks : List (ℕ × ℕ)} {next : List Stmt → List (ℕ × ℕ) → Prop}
    {kj : List (ℕ × ℕ) → E → E → Prop} {kret khalt : Prop}
    (hcs : ctrlSplit cs = some (s, rest))
    (hset : HW Γ fp Ag (Γ.pc0 + pos) (.set join (.local (pos + 3 + stagesSize stages))))
    (hslot : HW Γ fp Ag (Γ.pc0 + pos + 1) (.slot lx (firsts.headD 0) entry))
    (hhead : JumpTo Γ fp hdr FS Ag one entry sfp T)
    (hst : wStages Γ fp σ hdr FS Ag cl stages ((s :: rest).take stages.length) (pos + 3)
      (next ((s :: rest).drop stages.length)) kret khalt ks (Γ.tgt T) (ofK (addressOfIndex fp))) :
    wS Γ fp σ hdr FS Ag cl (.chain h join lx entry one sfp firsts stages) cs pos ks next kj
      kret khalt := by
  simp only [wS, hcs]
  exact ⟨hset, hslot, hhead _ _ hst⟩

/-- **A `JumpTo` from its cells' words**: the condition `1`, the destination the pc word of `t`,
the frame pointer this frame's. -/
theorem jumpTo_of {size : ℕ} (hr : Rds Ag fp size (fwd hdr FS)) {oc od of t : ℕ} (hc : oc < size)
    (hd : od < size) (hf : of < size) (hoc : fwd hdr FS oc = 1) (hod : fwd hdr FS od = Γ.tgt t)
    (hof : fwd hdr FS of = ofK (addressOfIndex fp)) : JumpTo Γ fp hdr FS Ag oc od of t :=
  fun _ _ ht => jw_of hr hc hd hf (by rw [hoc]; exact (isInK_iff 1).mpr ⟨1, ofK_one.symm⟩)
    (by rw [hod]; exact isInK_ofK _) (by rw [hof]; exact isInK_ofK _)
    (fun h0 => absurd (hoc ▸ h0) one_ne_zero) fun _ => by rw [hod, hof]; exact ht

/-- **A one-stage chain's table holds its arms' targets**, from the jump table fills of the chain
node at its position. -/
theorem slot_chain1 {Ag' : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop}
    {h : List LHint} {join lx entry one sfp first pos j : ℕ} {blocks : List (List PStmt)}
    (hF : FillsIn Γ Ag' pos [PStmt.chain h join lx entry one sfp [first] [blocks]])
    (hj : j < blocks.length) : ∀ σ' Ψ kh κ (L : MemoryImage κ), Ag' σ' Ψ kh κ L →
      L.read (addressOfIndex (Γ.l.tablesBase + (first + j))) =
        some (Γ.tgt (pos + 3 + armsSize (blocks.take j))) :=
  hF 0 _ _ (by
    have := (armsFills_mem 0 first blocks 0 (pos + 3) j hj).1
    simp only [Nat.zero_add] at this
    simpa [blockFills, stmtFills, stagesFills] using this)

/-- **A one-stage chain's head words** (`blkW_chain1`'s `hhead`) from its cells' words: the join
holds the `SET`'s immediate, the selector `g^j`, the entry the picked arm's target, which the
table slot holds, `1`, and this frame. -/
theorem head_words {size : ℕ} (hr : Rds Ag fp size (fwd hdr FS))
    {join lx entry one sfp first pos j : ℕ} {blocks : List (List PStmt)}
    (hjoin : join < size) (hlx : lx < size) (hent : entry < size) (hone : one < size)
    (hsfp : sfp < size)
    (hfj : fwd hdr FS join = kwOf Γ (.local (pos + 3 + armsSize blocks)))
    (hfjt : fwd hdr FS join = Γ.tgt (pos + 3 + armsSize blocks))
    (hfx : fwd hdr FS lx = ofK (addressOfIndex j))
    (hfe : fwd hdr FS entry = Γ.tgt (pos + 3 + armsSize (blocks.take j)))
    (hslot : ∀ (κ : ℕ) (L : MemoryImage κ), Ag κ L →
      L.read (addressOfIndex (Γ.l.tablesBase + (first + j))) =
        some (Γ.tgt (pos + 3 + armsSize (blocks.take j))))
    (hfo : fwd hdr FS one = 1) (hfs : fwd hdr FS sfp = ofK (addressOfIndex fp)) :
    HW Γ fp Ag (Γ.pc0 + pos) (.set join (.local (pos + 3 + armsSize blocks))) ∧
      HW Γ fp Ag (Γ.pc0 + pos + 1) (.slot lx first entry) ∧
      JumpTo Γ fp hdr FS Ag one entry sfp (pos + 3 + armsSize (blocks.take j)) ∧
      (j + 1 ≠ blocks.length → JumpTo Γ fp hdr FS Ag one join sfp (pos + 3 + armsSize blocks)) :=
  ⟨set_hw hr hjoin hfj, slot_hw hr hlx hent hfx fun κ L hA => by rw [hfe]; exact hslot κ L hA,
    jumpTo_of hr hone hent hsfp hfo hfe hfs, fun _ => jumpTo_of hr hone hjoin hsfp hfo hfjt hfs⟩

end

theorem armsOps_mem : ∀ (blocks : List (List PStmt)) (pos j : ℕ) (hj : j < blocks.length),
    ∀ o ∈ blockOps blocks[j] (pos + armsSize (blocks.take j)), o ∈ armsOps blocks pos
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | b :: bs, pos, 0, _ => fun o ho => by
    simp only [armsOps, List.mem_append]
    exact Or.inl (by simpa [armsSize] using ho)
  | b :: bs, pos, j + 1, hj => fun o ho => by
    simp only [armsOps, List.mem_append]
    refine Or.inr (armsOps_mem bs (pos + blockSize b) j (by simpa using hj) o ?_)
    simpa [armsSize, List.take_succ_cons, Nat.add_assoc] using ho

section

variable {κ₀ : ℕ} {Γ : Site κ₀}
  {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
  {ctx : Compiler.Ctx} {I : Inst}

/-- **The words of a one-stage chain** (an unchained `match`) from those of the block of the arm
its selector picks, the join's `SET`, the table read and the jumps (`hhead`, from the cells'
words). -/
theorem blkW_chain1 {C : (ℕ → E) → Prop} {h : List LHint} {join lx entry one sfp first : ℕ}
    {blocks : List (List PStmt)} {x : V} {arms : List (List Stmt)} {tl : List Stmt} {o : Out}
    {i₀ pos j : ℕ} {blk : List PStmt} (hj : j < blocks.length) (ha : j < arms.length)
    (hbj : blocks[j] = blk ++
      (if j + 1 != blocks.length then [PStmt.op [] (.jump one join sfp)] else []))
    (hx : I.σ x = ofK (addressOfIndex j)) (hne : ∀ i < j, I.σ x ≠ ofK (addressOfIndex i))
    (hxS : ∀ σ', I.Same σ' → σ' x = I.σ x)
    (hB : BlkW Γ I ctx Ag cl C blk arms[j] [] o i₀ (pos + 3 + armsSize (blocks.take j)))
    (hhead : PremW I ctx → ∀ Ψ, C Ψ → ∀ σ', I.Same σ' → ∀ kh : ℕ → E × E,
      (∀ o' ∈ blockOps [PStmt.chain h join lx entry one sfp [first] [blocks]] pos, o' ∈ I.ops) →
      HW Γ I.fp (Ag σ' Ψ kh) (Γ.pc0 + pos) (.set join (.local (pos + 3 + armsSize blocks))) ∧
      HW Γ I.fp (Ag σ' Ψ kh) (Γ.pc0 + pos + 1) (.slot lx first entry) ∧
      JumpTo Γ I.fp I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) one entry sfp
        (pos + 3 + armsSize (blocks.take j)) ∧
      (j + 1 ≠ blocks.length → JumpTo Γ I.fp I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) one join sfp
        (pos + 3 + armsSize blocks))) :
    BlkW Γ I ctx Ag cl C [PStmt.chain h join lx entry one sfp [first] [blocks]] [.match_ x arms]
      tl o i₀ pos := by
  obtain ⟨hs, hl, hok, hW⟩ := hB
  refine ⟨hs, hl, hok, fun hP hK Ψ hΨ σ' hσ kh cs ks next kj kret khalt hops hcs hks hout => ?_⟩
  obtain ⟨hset, hslot, hhd, hjn⟩ := hhead hP Ψ hΨ σ' hσ kh hops
  have hcs' : ctrlSplit cs = some (.match_ x arms, tl) := by rw [hcs]; rfl
  simp only [wLc, List.isEmpty_nil, ite_true]
  refine wS_chain1 hcs' hset hslot j hj ha (by rw [hxS σ' hσ]; exact hx)
    (fun i hi => by rw [hxS σ' hσ]; exact hne i hi) hhd ?_
  rw [hbj]
  refine wL_arm_join (N := fun ks' => next tl ks')
    (fun nx kx hk => hW hP hK Ψ hΨ σ' hσ kh arms[j] ks nx kx kret khalt (fun o' ho' => hops o' ?_)
      (by simp) hks hk) ?_ (fun hlast => ?_) hjn
  · have h1 : o' ∈ blockOps blocks[j] (pos + 3 + armsSize (blocks.take j)) := by
      rw [hbj, bops_append]
      exact List.mem_append_left _ ho'
    have h2 := armsOps_mem blocks (pos + 3) j hj o' h1
    simp only [blockOps, stmtOps, stagesOps, List.mem_append, List.append_nil]
    exact Or.inr h2
  · cases o with
    | fall es => exact fun _ _ => hout tl rfl
    | ret es vs => exact hout
    | stuck => exact hout.elim
  · have hb0 : blocks[j] = blk := by
      rw [hbj]
      simp [hlast]
    have := armsSize_take_succ blocks j hj
    rw [hlast, List.take_length, hb0] at this
    omega

end

section

variable {I : Inst}

theorem armsOps_in : ∀ (bs : List (List PStmt)) (q j : ℕ) (hj : j < bs.length),
    OpsIn I q (armsOps bs q) →
    OpsIn I (q + armsSize (bs.take j)) (blockOps bs[j] (q + armsSize (bs.take j)))
  | [], _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | b :: bs, q, 0, _, h => by simpa [armsOps, armsSize] using h.left
  | b :: bs, q, j + 1, hj, h => by
    have h' := h.right
    rw [blockOps_length] at h'
    have := armsOps_in bs (q + blockSize b) j (by simpa using hj) h'
    simpa [armsSize, List.take_succ_cons, Nat.add_assoc] using this

theorem armsFills_blk (f : FnId) (first : ℕ) {y : Fill} :
    ∀ (bs : List (List PStmt)) (j₀ q i : ℕ) (hi : i < bs.length),
    y ∈ blockFills f bs[i] (q + armsSize (bs.take i)) → y ∈ armsFills f first bs j₀ q
  | [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | b :: bs, j₀, q, 0, _, h => by
    simp only [armsFills, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl (by simpa [armsSize] using h))
  | b :: bs, j₀, q, i + 1, hi, h => by
    simp only [armsFills, List.mem_cons, List.mem_append]
    refine Or.inr (Or.inr (armsFills_blk f first bs (j₀ + 1) (q + blockSize b) i
      (by simpa using hi) ?_))
    simpa [armsSize, List.take_succ_cons, Nat.add_assoc] using h

end

section

variable {κ₀ : ℕ} {Γ : Site κ₀}
  {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
  {ctx : Compiler.Ctx} {I : Inst}

theorem fills_arm {h : List LHint} {join lx entry one sfp first pos j : ℕ}
    {bs : List (List PStmt)} (hF : FillsIn Γ Ag pos [PStmt.chain h join lx entry one sfp [first] [bs]])
    (hj : j < bs.length) : FillsIn Γ Ag (pos + 3 + armsSize (bs.take j)) bs[j] :=
  fun f k i hm => hF f k i (by
    have := armsFills_blk f first bs 0 (pos + 3) j hj hm
    simpa [blockFills, stmtFills, stagesFills] using this)

/-- The values a `match`'s path reads: its selector and the picked arm's. -/
theorem pathVals_match {σ : Val} {x : V} {arms : List (List Stmt)} {j : ℕ} (hj : j < arms.length)
    {o : Out} (hsel : armSels σ x 0 arms = pathSels σ arms[j]) :
    ∀ v ∈ pathVals σ [.match_ x arms] o, v ∈ x :: pathVals σ arms[j] o := by
  intro v hv
  have hs : pathSels σ [Stmt.match_ x arms] = sels1 σ (.match_ x arms) := by
    simp only [pathSels]
    split <;> simp
  simp only [pathVals, hs, sels1, hsel] at hv ⊢
  simp only [List.mem_append, List.mem_cons] at hv ⊢
  tauto

/-- A one-stage chain's instructions: the join's `SET`, the `SLOT`, the `JUMP`, the arms, all in
the final placement. -/
theorem opsIn_chain1 {h : List LHint} {join lx entry one sfp first pos : ℕ}
    {bs : List (List PStmt)}
    (hO : OpsIn I pos (stmtOps (.chain h join lx entry one sfp [first] [bs]) pos)) :
    I.ops[pos]? = some (.set join (.local (pos + 3 + armsSize bs))) ∧
      LOp.slot lx first entry ∈ I.ops ∧ LOp.jump one entry sfp ∈ I.ops ∧
      OpsIn I (pos + 3) (armsOps bs (pos + 3)) ∧ pos + 3 + armsSize bs ≤ I.ops.length := by
  simp only [stmtOps, stagesOps, stagesSize, List.append_nil, Nat.add_zero, List.headD_cons]
    at hO
  have hR := hO.right
  simp only [List.length_cons, List.length_nil] at hR
  have hlen := hO (2 + armsSize bs) (by simp [armsOps_length]; omega)
  refine ⟨by simpa using hO 0 (by simp), hO.mem _ (by simp), hO.mem _ (by simp), by simpa using hR,
    ?_⟩
  have := (List.getElem?_eq_some_iff.mp hlen).1
  omega

/-- **The words of the stages a block adds to an open chain**, then the block after the chain:
`stagesN` from the absolute position `q`, the first stage entered at its arm `T`, the block `blk`
placed after the chain node, for the core statements `ss` (the stages' `match`es, then the rest)
followed by `tl`, with path `o` and calls from `i₀`. -/
def StagesW (C : (ℕ → E) → Prop) (stagesN : List (List (List PStmt))) (blk : List PStmt)
    (ss tl : List Stmt) (o : Out) (i₀ q T : ℕ) : Prop :=
  ∃ hs : List (E × E), hs.length = (calls (outEs o)).length ∧ HsOk I ctx (calls (outEs o)) hs ∧
  (PremW I ctx → KLast I o i₀ → ∀ Ψ, C Ψ → ∀ σ', I.Same σ' → ∀ (kh : ℕ → E × E)
    (ks : List (ℕ × ℕ)) (next : List Stmt → List (ℕ × ℕ) → Prop)
    (kj : List (ℕ × ℕ) → E → E → Prop) (kret khalt : Prop),
    (∀ o' ∈ stagesOps stagesN q ++ blockOps blk (q + stagesSize stagesN), o' ∈ I.ops) →
    KsAt cl I.kf kh i₀ (calls (outEs o)) hs ks →
    OutK o tl next (if ctx.isMain then khalt else kret) ks →
    wStages Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl stagesN (ss.take stagesN.length) q
      (fun ks' => wLc Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl blk
        (ss.drop stagesN.length ++ tl) (q + stagesSize stagesN) ks' next kj kret khalt)
      kret khalt ks (Γ.tgt T) (ofK (addressOfIndex I.fp)))

end



section

variable {κ₀ : ℕ} {Γ : Site κ₀}
  {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
  {ctx : Compiler.Ctx} {I : Inst}

theorem ksAt_left {kf : List ℕ} {kh : ℕ → E × E} {i₀ : ℕ} {bc₁ bc₂ : List Call}
    {hs₁ hs₂ : List (E × E)} {ks : List (ℕ × ℕ)} (hl₁ : hs₁.length = bc₁.length)
    (h : KsAt cl kf kh i₀ (bc₁ ++ bc₂) (hs₁ ++ hs₂) ks) : KsAt cl kf kh i₀ bc₁ hs₁ ks := by
  obtain ⟨-, hks⟩ := h
  refine ⟨hl₁, fun j hj => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hks j (by rw [List.length_append]; omega)
  refine ⟨h1, by rw [h2, List.getElem?_append_left hj], ?_⟩
  rw [h3, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [hl₁]; exact hj)]

theorem ksAt_right {kf : List ℕ} {kh : ℕ → E × E} {i₀ : ℕ} {bc₁ bc₂ : List Call}
    {hs₁ hs₂ : List (E × E)} {ks : List (ℕ × ℕ)} (hl₁ : hs₁.length = bc₁.length)
    (hl₂ : hs₂.length = bc₂.length)
    (h : KsAt cl kf kh i₀ (bc₁ ++ bc₂) (hs₁ ++ hs₂) ks) :
    KsAt cl kf kh (i₀ + bc₁.length) bc₂ hs₂ (ks.drop bc₁.length) := by
  obtain ⟨-, hks⟩ := h
  refine ⟨hl₂, fun j hj => ?_⟩
  obtain ⟨⟨kfp, h1, h1'⟩, h2, h3⟩ := hks (bc₁.length + j) (by rw [List.length_append]; omega)
  refine ⟨⟨kfp, by rw [List.getElem?_drop, h1, Nat.add_assoc], by rw [Nat.add_assoc]; exact h1'⟩,
    ?_, ?_⟩
  · rw [Nat.add_assoc, h2, List.getElem?_append_right (by omega)]
    simp
  · rw [Nat.add_assoc, h3, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hl₁]
    simp

theorem outK_pre {es₁ : List Ev} {o₂ : Out} {tl : List Stmt}
    {next : List Stmt → List (ℕ × ℕ) → Prop} {K : Prop} {ks : List (ℕ × ℕ)}
    (h : OutK (o₂.pre es₁) tl next K ks) : OutK o₂ tl next K (ks.drop (calls es₁).length) := by
  cases o₂ with
  | stuck => exact h.elim
  | ret es₂ vs => exact h
  | fall es₂ =>
    intro cs' hcs'
    have := h cs' hcs'
    rwa [calls_append', List.length_append, ← List.drop_drop] at this

theorem kLast_pre {es₁ : List Ev} {o₂ : Out} {i₀ : ℕ} (h : KLast I (o₂.pre es₁) i₀) :
    KLast I o₂ (i₀ + (calls es₁).length) := by
  intro es vs he
  subst he
  have := h (es₁ ++ es) vs rfl
  rw [calls_append', List.length_append] at this
  omega

theorem calls_pre {es₁ : List Ev} {o₂ : Out} (h : o₂ ≠ .stuck) :
    calls (outEs (o₂.pre es₁)) = calls es₁ ++ calls (outEs o₂) := by
  cases o₂ with
  | stuck => exact absurd rfl h
  | fall es₂ => simp [outEs, Out.pre, calls_append']
  | ret es₂ vs => simp [outEs, Out.pre, calls_append']

/-- **The words of a last stage** (its arms jumping to the join): the picked arm's block, then the
jump to the join (or the fall into it), then the block after the chain. -/
theorem stagesW_join {C : (ℕ → E) → Prop} {blocks : List (List PStmt)} {x : V}
    {arms : List (List Stmt)} {rest tl : List Stmt} {o o₁ o₂ : Out} {i₀ q j : ℕ}
    {blk blkj : List PStmt} {join one sfp : ℕ} (hj : j < blocks.length) (ha : j < arms.length)
    (hbj : blocks[j] = blkj ++
      (if j + 1 != blocks.length then [PStmt.op [] (.jump one join sfp)] else []))
    (hx : I.σ x = ofK (addressOfIndex j)) (hne : ∀ i < j, I.σ x ≠ ofK (addressOfIndex i))
    (hxS : ∀ σ', I.Same σ' → σ' x = I.σ x) (ho : o = o₁.seq o₂)
    (hB₁ : BlkW Γ I ctx Ag cl C blkj arms[j] [] o₁ i₀ (q + armsSize (blocks.take j)))
    (hB₂ : ∀ es₁, o₁ = .fall es₁ →
      BlkW Γ I ctx Ag cl C blk rest tl o₂ (i₀ + (calls es₁).length) (q + armsSize blocks))
    (hjn : PremW I ctx → ∀ Ψ, C Ψ → ∀ σ', I.Same σ' → ∀ kh : ℕ → E × E,
      j + 1 ≠ blocks.length → JumpTo Γ I.fp I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) one join sfp
        (q + armsSize blocks)) :
    StagesW (Γ := Γ) (Ag := Ag) (cl := cl) (ctx := ctx) (I := I) C [blocks] blk
      (.match_ x arms :: rest) tl o i₀ q (q + armsSize (blocks.take j)) := by
  have hops_arm : ∀ (hs : List PStmt), (∀ o' ∈ stagesOps [blocks] q ++ blockOps hs (q + stagesSize [blocks]),
      o' ∈ I.ops) → ∀ o' ∈ blockOps blkj (q + armsSize (blocks.take j)), o' ∈ I.ops :=
    fun _ hops o' ho' => hops o' (by
      have h1 : o' ∈ blockOps blocks[j] (q + armsSize (blocks.take j)) := by
        rw [hbj, bops_append]; exact List.mem_append_left _ ho'
      have h2 := armsOps_mem blocks q j hj o' h1
      simp only [stagesOps, List.append_nil, List.mem_append]
      exact Or.inl h2)
  have hfin : j + 1 = blocks.length →
      q + armsSize (blocks.take j) + blockSize blkj = q + armsSize blocks := fun hlast => by
    have hb0 : blocks[j] = blkj := by rw [hbj]; simp [hlast]
    have := armsSize_take_succ blocks j hj
    rw [hlast, List.take_length, hb0] at this
    omega
  have hpos : q + stagesSize [blocks] = q + armsSize blocks := by simp [stagesSize]
  -- the words, given the arm's continuation
  have hwords : ∀ (hs₁ : List (E × E)) (Ψ : ℕ → E) (σ' : Val) (kh : ℕ → E × E)
      (ks : List (ℕ × ℕ)) (next : List Stmt → List (ℕ × ℕ) → Prop)
      (kj : List (ℕ × ℕ) → E → E → Prop) (kret khalt : Prop) (N : List (ℕ × ℕ) → Prop),
      PremW I ctx → C Ψ → I.Same σ' →
      (∀ nx kx, OutK o₁ [] nx (if ctx.isMain then khalt else kret) ks →
        wLc Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl blkj arms[j]
          (q + armsSize (blocks.take j)) ks nx kx kret khalt) →
      OutK o₁ [] (fun _ ks' => N ks') (if ctx.isMain then khalt else kret) ks →
      N = (fun ks' => wLc Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl blk
        (rest ++ tl) (q + stagesSize [blocks]) ks' next kj kret khalt) →
      wStages Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl [blocks]
        ((Stmt.match_ x arms :: rest).take [blocks].length) q
        (fun ks' => wLc Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl blk
          ((Stmt.match_ x arms :: rest).drop [blocks].length ++ tl) (q + stagesSize [blocks]) ks'
          next kj kret khalt)
        kret khalt ks (Γ.tgt (q + armsSize (blocks.take j))) (ofK (addressOfIndex I.fp)) := by
    intro _ Ψ σ' kh ks next kj kret khalt N hP hΨ hσ hblk hout hN
    subst hN
    simp only [List.length_singleton, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero, wStages]
    refine wArms_pick blocks arms 0 q j hj ha (by rw [hxS σ' hσ]; simpa using hx)
      (fun i hi => by rw [hxS σ' hσ]; simpa using hne i hi) (by simp) rfl ?_
    simp only [true_and]
    rw [hbj]
    rw [hpos] at hout
    exact wL_arm_join hblk hout hfin (hjn hP Ψ hΨ σ' hσ kh)
  obtain ⟨hs₁, hl₁, hh₁, hW₁⟩ := hB₁
  cases o₁ with
  | stuck =>
    subst ho
    exact ⟨[], by simp [outEs, Out.seq, calls], HsOk.nil _ _ _,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk => by simp [Out.seq, OutK] at hk⟩
  | ret es vs =>
    subst ho
    refine ⟨hs₁, by simpa [Out.seq] using hl₁, by simpa [Out.seq] using hh₁, ?_⟩
    intro hP hK Ψ hΨ σ' hσ kh ks next kj kret khalt hops hks hk
    exact hwords hs₁ Ψ σ' kh ks next kj kret khalt _ hP hΨ hσ
      (fun nx kx hk' => hW₁ hP hK Ψ hΨ σ' hσ kh arms[j] ks nx kx kret khalt (hops_arm blk hops)
        (by simp) hks hk') hk rfl
  | fall es₁ =>
    obtain ⟨hs₂, hl₂, hh₂, hW₂⟩ := hB₂ es₁ rfl
    simp only [Out.seq] at ho
    subst ho
    by_cases hst : o₂ = .stuck
    · subst hst
      exact ⟨[], by simp [outEs, Out.pre, calls], HsOk.nil _ _ _,
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk => by simp [Out.pre, OutK] at hk⟩
    have hc := calls_pre (es₁ := es₁) hst
    simp only [outEs] at hl₁ hh₁
    refine ⟨hs₁ ++ hs₂, by rw [List.length_append, hl₁, hl₂, hc, List.length_append],
      by rw [hc]; exact hh₁.append hh₂ hl₁, ?_⟩
    intro hP hK Ψ hΨ σ' hσ kh ks next kj kret khalt hops hks hk
    rw [hc] at hks
    refine hwords hs₁ Ψ σ' kh ks next kj kret khalt _ hP hΨ hσ
      (fun nx kx hk' => hW₁ hP (fun _ _ h => by cases h) Ψ hΨ σ' hσ kh arms[j] ks nx kx kret khalt
        (hops_arm blk hops) (by simp) (ksAt_left hl₁ hks) hk') ?_ rfl
    intro cs' _
    have hops₂ : ∀ o' ∈ blockOps blk (q + armsSize blocks), o' ∈ I.ops := fun o' ho' =>
      hops o' (List.mem_append_right _ (by rw [hpos]; exact ho'))
    rw [hpos]
    exact hW₂ hP (kLast_pre hK) Ψ hΨ σ' hσ kh (rest ++ tl) _ next kj kret khalt hops₂ rfl
      (ksAt_right hl₁ hl₂ hks) (outK_pre hk)

/-- **The words of a stage dispatching into the next**: the picked arm's block, then the read of
the next stage's table and the jump to its picked arm `T'`, where the next stages' words hold. -/
theorem stagesW_next {C : (ℕ → E) → Prop} {blocks : List (List PStmt)}
    {stagesN : List (List (List PStmt))} {x : V} {arms : List (List Stmt)} {rest tl : List Stmt}
    {o o₁ o₂ : Out} {i₀ q j T' : ℕ} {blk blkj : List PStmt} {lx' nf e one sfp : ℕ}
    (hj : j < blocks.length) (ha : j < arms.length)
    (hbj : blocks[j] = blkj ++ [PStmt.op [] (.slot lx' nf e), .op [] (.jump one e sfp)])
    (hx : I.σ x = ofK (addressOfIndex j)) (hne : ∀ i < j, I.σ x ≠ ofK (addressOfIndex i))
    (hxS : ∀ σ', I.Same σ' → σ' x = I.σ x) (ho : o = o₁.seq o₂)
    (hB₁ : BlkW Γ I ctx Ag cl C blkj arms[j] [] o₁ i₀ (q + armsSize (blocks.take j)))
    (hS₂ : ∀ es₁, o₁ = .fall es₁ →
      StagesW (Γ := Γ) (Ag := Ag) (cl := cl) (ctx := ctx) (I := I) C stagesN blk rest tl o₂
        (i₀ + (calls es₁).length) (q + armsSize blocks) T')
    (hsl : ∀ es₁, o₁ = .fall es₁ → PremW I ctx → ∀ Ψ, C Ψ → ∀ σ', I.Same σ' →
      ∀ kh : ℕ → E × E,
      HW Γ I.fp (Ag σ' Ψ kh) (Γ.pc0 + (q + armsSize (blocks.take j) + blockSize blkj))
        (.slot lx' nf e) ∧
      JumpTo Γ I.fp I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) one e sfp T') :
    StagesW (Γ := Γ) (Ag := Ag) (cl := cl) (ctx := ctx) (I := I) C (blocks :: stagesN) blk
      (.match_ x arms :: rest) tl o i₀ q (q + armsSize (blocks.take j)) := by
  have hpos : q + stagesSize (blocks :: stagesN) = q + armsSize blocks + stagesSize stagesN := by
    simp [stagesSize, Nat.add_assoc]
  have hops_arm : ∀ (hs : List PStmt), (∀ o' ∈ stagesOps (blocks :: stagesN) q ++
      blockOps hs (q + stagesSize (blocks :: stagesN)), o' ∈ I.ops) →
      ∀ o' ∈ blockOps blocks[j] (q + armsSize (blocks.take j)), o' ∈ I.ops :=
    fun _ hops o' ho' => hops o' (by
      have h2 := armsOps_mem blocks q j hj o' ho'
      simp only [stagesOps, List.mem_append]
      exact Or.inl (Or.inl h2))
  have hops_rest : ∀ (hs : List PStmt), (∀ o' ∈ stagesOps (blocks :: stagesN) q ++
      blockOps hs (q + stagesSize (blocks :: stagesN)), o' ∈ I.ops) →
      ∀ o' ∈ stagesOps stagesN (q + armsSize blocks) ++
        blockOps hs (q + armsSize blocks + stagesSize stagesN), o' ∈ I.ops :=
    fun _ hops o' ho' => hops o' (by
      rw [hpos]
      simp only [stagesOps, List.mem_append] at ho' ⊢
      tauto)
  have hblkj : ∀ (hs : List PStmt), (∀ o' ∈ stagesOps (blocks :: stagesN) q ++
      blockOps hs (q + stagesSize (blocks :: stagesN)), o' ∈ I.ops) →
      ∀ o' ∈ blockOps blkj (q + armsSize (blocks.take j)), o' ∈ I.ops :=
    fun hs hops o' ho' => hops_arm hs hops o' (by rw [hbj, bops_append]; exact List.mem_append_left _ ho')
  have hpick : ∀ (Ψ : ℕ → E) (σ' : Val) (kh : ℕ → E × E) (ks : List (ℕ × ℕ))
      (N : List (ℕ × ℕ) → Prop) (kret khalt : Prop), I.Same σ' →
      wL Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl blocks[j] arms[j]
        (q + armsSize (blocks.take j)) ks
        (fun ks' => wStages Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl stagesN
          (rest.take stagesN.length) (q + armsSize blocks) N kret khalt ks'
          (Γ.tgt (q + armsSize (blocks.take j) + blockSize blocks[j])) (ofK (addressOfIndex I.fp)))
        (wStages Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl stagesN
          (rest.take stagesN.length) (q + armsSize blocks) N kret khalt) kret khalt →
      wStages Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl (blocks :: stagesN)
        ((Stmt.match_ x arms :: rest).take (blocks :: stagesN).length) q N kret khalt ks
        (Γ.tgt (q + armsSize (blocks.take j))) (ofK (addressOfIndex I.fp)) := by
    intro Ψ σ' kh ks N kret khalt hσ hw
    simp only [List.length_cons, List.take_succ_cons, wStages]
    exact wArms_pick blocks arms 0 q j hj ha (by rw [hxS σ' hσ]; simpa using hx)
      (fun i hi => by rw [hxS σ' hσ]; simpa using hne i hi) (by simp) rfl hw
  obtain ⟨hs₁, hl₁, hh₁, hW₁⟩ := hB₁
  cases o₁ with
  | stuck =>
    subst ho
    exact ⟨[], by simp [outEs, Out.seq, calls], HsOk.nil _ _ _,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk => by simp [Out.seq, OutK] at hk⟩
  | ret es vs =>
    subst ho
    refine ⟨hs₁, by simpa [Out.seq] using hl₁, by simpa [Out.seq] using hh₁, ?_⟩
    intro hP hK Ψ hΨ σ' hσ kh ks next kj kret khalt hops hks hk
    refine hpick Ψ σ' kh ks _ kret khalt hσ ?_
    rw [hbj, wL_eq_wLc, wLc_append Γ _ σ' _ _ _ cl _ _ (List.cons_ne_nil _ _)]
    exact hW₁ hP hK Ψ hΨ σ' hσ kh arms[j] ks _ _ kret khalt (hblkj blk hops) (by simp) hks hk
  | fall es₁ =>
    obtain ⟨hs₂, hl₂, hh₂, hW₂⟩ := hS₂ es₁ rfl
    simp only [Out.seq] at ho
    subst ho
    by_cases hst : o₂ = .stuck
    · subst hst
      exact ⟨[], by simp [outEs, Out.pre, calls], HsOk.nil _ _ _,
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk => by simp [Out.pre, OutK] at hk⟩
    have hc := calls_pre (es₁ := es₁) hst
    simp only [outEs] at hl₁ hh₁
    refine ⟨hs₁ ++ hs₂, by rw [List.length_append, hl₁, hl₂, hc, List.length_append],
      by rw [hc]; exact hh₁.append hh₂ hl₁, ?_⟩
    intro hP hK Ψ hΨ σ' hσ kh ks next kj kret khalt hops hks hk
    rw [hc] at hks
    obtain ⟨hsl₁, hjp⟩ := hsl es₁ rfl hP Ψ hΨ σ' hσ kh
    refine hpick Ψ σ' kh ks _ kret khalt hσ ?_
    rw [hbj]
    refine wL_arm_next (fun nx kx hk' => hW₁ hP (fun _ _ h => by cases h) Ψ hΨ σ' hσ kh arms[j] ks
      nx kx kret khalt (hblkj blk hops) (by simp) (ksAt_left hl₁ hks) hk') ?_ hsl₁ hjp
    intro cs' _
    have := hW₂ hP (kLast_pre hK) Ψ hΨ σ' hσ kh _ next kj kret khalt (hops_rest blk hops)
      (ksAt_right hl₁ hl₂ hks) (outK_pre hk)
    simp only [List.length_cons, List.drop_succ_cons] at this ⊢
    rw [hpos]
    exact this

end

section

variable {κ₀ : ℕ} {Γ : Site κ₀}
  {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
  {ctx : Compiler.Ctx} {I : Inst}

/-- The first arm a selector's word names is unique. -/
theorem pick_unique {σ : Val} {x : V} {j j' : ℕ} (h : σ x = ofK (addressOfIndex j))
    (hm : ∀ i < j, σ x ≠ ofK (addressOfIndex i)) (h' : σ x = ofK (addressOfIndex j'))
    (hm' : ∀ i < j', σ x ≠ ofK (addressOfIndex i)) : j = j' := by
  rcases lt_trichotomy j j' with hl | hl | hl
  · exact absurd h (hm' j hl)
  · exact hl
  · exact absurd h' (hm j' hl)

/-- A chain's instructions: the join's `SET`, the `SLOT`, the `JUMP`, the stages, all in the
final placement. -/
theorem opsIn_chain {h : List LHint} {join lx entry one sfp pos : ℕ} {firsts : List ℕ}
    {stages : List (List (List PStmt))}
    (hO : OpsIn I pos (stmtOps (.chain h join lx entry one sfp firsts stages) pos)) :
    I.ops[pos]? = some (.set join (.local (pos + 3 + stagesSize stages))) ∧
      LOp.slot lx (firsts.headD 0) entry ∈ I.ops ∧ LOp.jump one entry sfp ∈ I.ops ∧
      OpsIn I (pos + 3) (stagesOps stages (pos + 3)) ∧
      pos + 3 + stagesSize stages ≤ I.ops.length := by
  simp only [stmtOps] at hO
  have hR := hO.right
  simp only [List.length_cons, List.length_nil] at hR
  have hlen := hO (2 + stagesSize stages) (by simp [stagesOps_length]; omega)
  refine ⟨by simpa using hO 0 (by simp), hO.mem _ (by simp), hO.mem _ (by simp),
    by simpa using hR, ?_⟩
  have := (List.getElem?_eq_some_iff.mp hlen).1
  omega

/-- **A chain's words from its stages' words** (`StagesW` from its start `pos + 3`): its head's
words, the join's `SET`, the first table read and the jump into the first stage's picked arm. -/
theorem blkW_chainS {C : (ℕ → E) → Prop} {h : List LHint} {join lx entry one sfp : ℕ}
    {firsts : List ℕ} {stages : List (List (List PStmt))} {blk : List PStmt} {x : V}
    {arms : List (List Stmt)} {rest tl : List Stmt} {o : Out} {i₀ pos T : ℕ}
    (hlen : stages.length ≤ (Stmt.match_ x arms :: rest).length)
    (hS : StagesW (Γ := Γ) (Ag := Ag) (cl := cl) (ctx := ctx) (I := I) C stages blk
      (.match_ x arms :: rest) tl o i₀ (pos + 3) T)
    (hhead : PremW I ctx → ∀ Ψ, C Ψ → ∀ σ', I.Same σ' → ∀ kh : ℕ → E × E,
      (∀ o' ∈ blockOps [PStmt.chain h join lx entry one sfp firsts stages] pos, o' ∈ I.ops) →
      HW Γ I.fp (Ag σ' Ψ kh) (Γ.pc0 + pos) (.set join (.local (pos + 3 + stagesSize stages))) ∧
      HW Γ I.fp (Ag σ' Ψ kh) (Γ.pc0 + pos + 1) (.slot lx (firsts.headD 0) entry) ∧
      JumpTo Γ I.fp I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) one entry sfp T) :
    BlkW Γ I ctx Ag cl C ([PStmt.chain h join lx entry one sfp firsts stages] ++ blk)
      (.match_ x arms :: rest) tl o i₀ pos := by
  obtain ⟨hs, hl, hh, hW⟩ := hS
  refine ⟨hs, hl, hh, fun hP hK Ψ hΨ σ' hσ kh cs ks next kj kret khalt hops hcs hks hk => ?_⟩
  have hpX : pos + blockSize [PStmt.chain h join lx entry one sfp firsts stages] =
      pos + 3 + stagesSize stages := by simp [blockSize, stmtSize]; omega
  have hops₀ : ∀ o' ∈ blockOps [PStmt.chain h join lx entry one sfp firsts stages] pos,
      o' ∈ I.ops := fun o' ho => hops o' (by rw [bops_append]; exact List.mem_append_left _ ho)
  have hopsS : ∀ o' ∈ stagesOps stages (pos + 3) ++ blockOps blk (pos + 3 + stagesSize stages),
      o' ∈ I.ops := fun o' ho => hops o' (by
    rw [bops_append, hpX]
    rcases List.mem_append.mp ho with h' | h'
    · refine List.mem_append_left _ ?_
      simp only [blockOps, stmtOps, List.append_nil, List.mem_append]
      exact Or.inr h'
    · exact List.mem_append_right _ h')
  obtain ⟨hset, hslot, hhd⟩ := hhead hP Ψ hΨ σ' hσ kh hops₀
  have hcs' : ctrlSplit cs = some (.match_ x arms, rest ++ tl) := by rw [hcs]; rfl
  have := hW hP hK Ψ hΨ σ' hσ kh ks next kj kret khalt hopsS hks hk
  rw [List.singleton_append]
  simp only [wLc]
  refine wS_chain hcs' hset hslot hhd ?_
  rw [← List.cons_append, List.take_append_of_le_length hlen,
    List.drop_append_of_le_length hlen]
  have hpX' : pos + stmtSize (PStmt.chain h join lx entry one sfp firsts stages) =
      pos + 3 + stagesSize stages := by simp [stmtSize]; omega
  rw [hpX']
  exact this

end

end
end LeanVM.Compiler.Complete
