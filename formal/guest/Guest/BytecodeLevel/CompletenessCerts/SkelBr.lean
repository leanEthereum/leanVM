/-
  Guest.BytecodeLevel.CompletenessCerts.SkelBr

  The run along the completeness skeleton's branches: an `ite`'s branch, a `match`'s table jump
  (its own, or the last arms' chained one), and an arm's end at the join.
-/

module

public import Guest.BytecodeLevel.CompletenessCerts.SkelRun
public import Guest.JumpTable

/-!
# Branches along the skeleton

`ite_run`: an `ite`'s segment branches on its condition's cell, into the zero arm's segment or to
the nonzero arm's target. `match_run`: a `match`'s segment jumps through its target cell, which
holds the jump table's word at the selector's slot (`FrameHolds.arm`), to the arm the selector
picks; `chain_run`: after a chained `match`, the last arms' table jump went there. `arm_end_run`:
an arm's current segment leaves to the join, or the run is at it already.
-/

namespace LeanVM.Guest.BytecodeLevel.CompletenessCerts

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec LeanVM.Guest.Memory
open LeanVM.Guest.Check

@[expose] public section

/-! ## The jump table -/

/-- A slot of the jump table is one of `main`'s table cells. -/
theorem jt_mem {s t : ℕ} (h : glob.jt.get s = some t) : ∃ w, (s, w) ∈ tableCells := by
  have he := JumpTable.allEntries_get JumpTable.jtOk (show Data.jtTrie.get s = some t from h)
  rw [Nat.one_mul, Nat.add_zero] at he
  unfold JumpTable.entryOk at he
  rw [Bool.and_eq_true] at he
  obtain ⟨hlt, he⟩ := he
  have hlen : s - Data.mainCells < Data.f0.instructionCount := by simpa using hlt
  obtain ⟨o, k0, k1, hins, hmem⟩ := End.f0_instr hlen
  rw [hins] at he
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨rfl, -⟩, -⟩ := he
  exact ⟨_, hmem⟩

/-- **Slot `s` of the jump table**, holding `g^e`: the table cell found there. -/
theorem jt_slot {κ : ℕ} {L : MemoryImage κ} (hjt : JTHolds glob L)
    (htab : ∀ q ∈ tableCells, L.read (addressOfIndex q.1) = some q.2) {s e : ℕ} (h : glob.jt.get s = some e) :
    (tableCells.find? fun q ↦ q.1 == s) = some (s, ofK (addressOfIndex e)) ∧ s < Data.mainCells + Data.jtSlots := by
  obtain ⟨w, hw⟩ := jt_mem h
  have hs := tableCells_off hw
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := fun q : ℕ × E ↦ q.1 == s)).mpr ⟨_, hw, by simp⟩)
  have hq1 : q.1 = s := beq_iff_eq.mp (List.find?_some (p := fun q : ℕ × E ↦ q.1 == s) hq)
  have hr := htab q (List.mem_of_find?_eq_some hq)
  rw [hq1, hjt s e h] at hr
  refine ⟨?_, hs.2⟩
  rw [hq]
  exact congrArg some (Prod.ext hq1 (Option.some.inj hr).symm)

/-- The table word `armWord` at the selector `g^k` is slot `base + k`'s. -/
theorem armWord_slot {σ : Val} {x base k e : ℕ} (hk : σ (V.n x) = ofK (addressOfIndex k))
    (hf : (tableCells.find? fun q ↦ q.1 == base + k) = some (base + k, ofK (addressOfIndex e)))
    (hlt : base + k < Data.mainCells + Data.jtSlots) : armWord σ x base = ofK (addressOfIndex e) := by
  simp only [Data.mainCells, Data.jtSlots] at hlt
  unfold armWord
  split
  case isFalse hn => exact absurd ⟨k, by omega, hk⟩ hn
  rename_i h
  have hle : Nat.find h ≤ k := Nat.find_min' h ⟨by omega, hk⟩
  have hsp := (Nat.find_spec h).2
  have he : Nat.find h = k := gpow_injOn (by simp only [Set.mem_Iio]; omega)
    (by simp only [Set.mem_Iio]; omega) (ofK_injective (hsp.symm.trans hk))
  rw [he, hf]
  rfl

/-! ## Branches -/

section Br

variable {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} {fp : ℕ} {D : CD} {fs x r oc od of : ℕ}

theorem exitRun_br (h : ExitRun prog L fp D fs x r true oc od of) (hx : sExit x = Local.exBr) :
    oc = cSel r ∧ ∀ c, rd L fp oc = some c → IsInK c →
      RunC prog L (sReg D fp (sStop x)) (if c = 0 then sReg D fp (sStop x + 1) else sReg D fp (sTgt x)) jOne := by
  rcases h with ⟨hk, -⟩ | ⟨-, -, -, -, h1, h⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩
  all_goals first
    | exact ⟨h1, h⟩
    | exact absurd (hx.symm.trans hk) (by decide)

theorem exitRun_tbl (h : ExitRun prog L fp D fs x r true oc od of) (hx : sExit x = Local.exTbl) :
    ∃ d, rd L fp (cTgt r) = some d ∧ IsInK d ∧ RunC prog L (sReg D fp (sStop x)) ⟨d.limb 0, addressOfIndex fp⟩ jOne := by
  rcases h with ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨-, -, -, -, -, rfl, h⟩ | ⟨-, hu, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩
  all_goals first
    | exact h
    | cases hu
    | exact absurd (hx.symm.trans hk) (by decide)

variable {X : SX} {f : CompiledFunction} {j : ℕ} {σ : Val} {es : List Ev}
  {vs : List V} {kfps : List ℕ} {hdr : E × E} {ck : List (Opcode → ℕ)}

/-- **An `ite`**: its segment branches on its condition's cell, into the next segment (the zero arm's,
the arms opened from the counts after the branch) or to its target (the nonzero arm's). -/
theorem ite_run (H : RunH L X f j fp σ es vs kfps hdr ck) {st st' : SkSt} {q : ℕ} {cv : V} {z m : List Stmt}
    (h : ctlStep X st q (.ite cv z m) = some st') (hT : Taken X.D.L σ (coreOf j).body st.B)
    (hsn : st.si < X.D.T.nseg) (hm : Ev.inK cv ∈ es) {x : Opcode → ℕ} {n : ℕ}
    (hp : AtSt L X fp st (bnd ck st.c x n)) :
    (σ cv = 0 → AtSt L X fp st' (bnd ck st'.c x n)) ∧
      (σ cv ≠ 0 → Reach L X fp (sReg X.D fp (sTgt (segR X.D st.si))) (bnd ck st'.c x n)) := by
  obtain ⟨-, hsk⟩ := ctlStep_spec h
  obtain ⟨x0, r, c0, hx, hc, h1, h7, h8, ho⟩ := ite_spec hsk
  obtain ⟨-, -, -, -, -, -, rfl⟩ := openArms_spec ho
  obtain ⟨rfl, rfl, hex, -, hTx, hu⟩ := H.used hx hT hsn (by decide) (by decide) (by decide)
  have hch := (exitAt_spec hx).2.2.2.2.2.2.2.1
  obtain ⟨cr, oc, od, of, hrun, hcnt, hex'⟩ := seg_used H hsn hTx hu
  obtain ⟨rfl, hbr⟩ := exitRun_br hex' hex
  have hcv := H.val_rd (v := cv) (uses_named hm (by simp [Ev.uses]))
    (by rw [← h7]; exact inFr_mem h8 _ List.mem_cons_self)
  rw [← h7] at hcv
  have hb := hbr _ hcv (H.hev _ hm)
  have hbd : ∀ op, (bnd ck st.c x n + cr + jOne) op ≤ bnd ck c0 x n op := fun op ↦ by
    simp only [Pi.add_apply, bnd]
    rw [cnt_cAdd hc]
    have := hcnt op
    omega
  refine ⟨fun h0 ↦ atSt_of rfl ?_, fun h0 ↦ ?_⟩
  · simp only [h0, ↓reduceIte] at hb
    rw [h1]
    exact (((hp.1 hch).step hrun).step hb).mono hbd
  · simp only [h0, ↓reduceIte] at hb
    exact (((hp.1 hch).step hrun).step hb).mono hbd

/-- **A `match` through its own table jump**: its segment jumps through its target cell, which holds
the jump table's word at the slot of the arm the selector picks; the run arrives where that slot
says. The arms open from the counts after the jump (`cj`), from the table at `base`. -/
theorem match_run (H : RunH L X f j fp σ es vs kfps hdr ck) {st st' : SkSt} {q : ℕ} {v : V} {arms : List (List Stmt)}
    (h : ctlStep X st q (.match_ v arms) = some st') (hch : st.ch = false) (hT : Taken X.D.L σ (coreOf j).body st.B)
    (hsn : st.si < X.D.T.nseg) {x : Opcode → ℕ} {n : ℕ} (hp : AtSt L X fp st (bnd ck st.c x n)) :
    ∃ base c0, (∀ P ∈ st'.stk.head?, P.base = base + 1 ∧ P.cj = c0) ∧
      ∀ k s, σ v = ofK (addressOfIndex k) → X.G.jt.get (base + k) = some (X.entry + s) →
        Reach L X fp (sReg X.D fp s) (bnd ck c0 x n) := by
  obtain ⟨-, hsk⟩ := ctlStep_spec h
  obtain ⟨hpe, htg, -, -, ct, chn, -, hc⟩ := match_spec hsk
  rcases hc with ⟨hc1, -⟩ | ⟨-, x0, r, c0, hx, hc, h7, h8, harm, ho⟩
  · rw [hch] at hc1; cases hc1
  obtain ⟨-, -, -, -, -, -, rfl⟩ := openArms_spec ho
  obtain ⟨rfl, rfl, hex, -, hTx, hu⟩ := H.used hx hT hsn (by decide) (by decide) (by decide)
  obtain ⟨cr, oc, od, of, hrun, hcnt, hex'⟩ := seg_used H hsn hTx hu
  obtain ⟨d, hd, -, hjmp⟩ := exitRun_tbl hex' hex
  set rr := gv Local.ctlW X.D.T.ctls st.ci
  refine ⟨cBase rr, c0, fun P hP ↦ by cases hP; exact ⟨rfl, rfl⟩, fun k s hk hs ↦ ?_⟩
  obtain ⟨a, ha, hav⟩ := List.any_eq_true.mp harm
  simp only [Bool.and_eq_true, Nat.beq_eq] at hav
  obtain ⟨⟨ha1, ha2⟩, ha3⟩ := hav
  have hfr := inFr_mem h8 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hw := H.frame.arm a (H.pins.P ▸ ha) (by rw [ha2]; exact hfr.1) (by rw [ha2, ← H.pins.fs]; exact hfr.2)
  rw [gpow_addC, ha2, ha1, ha3] at hw
  have hvn : v = V.n v.idx := by
    obtain ⟨vp, vt, vi⟩ := v
    simp only [List.isEmpty_iff] at hpe htg
    subst hpe htg
    rfl
  rw [H.pins.G, Glob.restrict_jt] at hs
  obtain ⟨hf, hlt⟩ := jt_slot H.jt H.tab hs
  have hwv := armWord_slot (σ := σ) (x := v.idx) (by rw [← hvn]; exact hk) hf hlt
  rw [hwv] at hw
  have hd' : L.read (addressOfIndex fp * addressOfIndex (cTgt rr)) = some d := hd
  rw [hd'] at hw
  cases hw
  rw [limb0] at hjmp
  have hR : (⟨addressOfIndex (X.entry + s), addressOfIndex fp⟩ : Registers K) = sReg X.D fp s := by
    unfold sReg; rw [(pin_spec H.pin).2.1]
  rw [← hR]
  refine (((hp.1 hch).step hrun).step hjmp).mono fun op ↦ ?_
  simp only [Pi.add_apply, bnd]
  rw [cnt_cAdd hc]
  have := hcnt op
  omega

/-- **A `match` after a chained one**: the last arms' table jump, through the selector cell, went to
the slot of the arm the selector, a value the path names, picks. -/
theorem chain_run (H : RunH L X f j fp σ es vs kfps hdr ck) {st st' : SkSt} {q : ℕ} {v : V} {arms : List (List Stmt)}
    (h : ctlStep X st q (.match_ v arms) = some st') (hch : st.ch = true)
    (hv : v ∈ namedOf (coreOf j).params es vs) (hin : 2 ≤ vcell X v ∧ vcell X v < X.fs) {b : Opcode → ℕ}
    (hp : AtSt L X fp st b) :
    st'.c = ((armKey X.acs v).map fun _ ↦ 0).getD st.c ∧ (∀ P ∈ st'.stk.head?, P.base = (st.cn >>> 16) + 1 ∧ P.cj = st.c) ∧
      ∀ k s, σ v = ofK (addressOfIndex k) → X.G.jt.get ((st.cn >>> 16) + k) = some (X.entry + s) →
        Reach L X fp (sReg X.D fp s) b := by
  obtain ⟨-, hsk⟩ := ctlStep_spec h
  obtain ⟨-, -, -, -, ct, chn, -, hc⟩ := match_spec hsk
  rcases hc with ⟨-, -, -, hcell, ho⟩ | ⟨hc1, -⟩
  swap
  · rw [hch] at hc1; cases hc1
  obtain ⟨-, -, -, -, -, -, rfl⟩ := openArms_spec ho
  refine ⟨rfl, fun P hP ↦ by cases hP; exact ⟨rfl, rfl⟩, fun k s hk hs ↦ ?_⟩
  obtain ⟨p, w, hpr, -, hw, hR⟩ := hp.2 hch
  have hval := H.val_rd hv hin
  rw [hcell, hpr, hk] at hval
  cases hval
  rw [H.pins.G, Glob.restrict_jt] at hs
  have hb : bits st.cn 16 32 = st.cn >>> 16 := by
    have hlt := (jt_slot H.jt H.tab hs).2
    simp only [Data.mainCells, Data.jtSlots] at hlt
    rw [bits_eq, ← Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  rw [hb, limb0, ← gpow_addC, Nat.add_comm] at hw
  rw [H.jt _ _ hs] at hw
  cases hw
  rw [limb0] at hR
  have hR' : (⟨addressOfIndex (X.entry + s), addressOfIndex fp⟩ : Registers K) = sReg X.D fp s := by
    unfold sReg; rw [(pin_spec H.pin).2.1]
  rw [← hR']
  exact hR

/-- **An arm ends at the join**: its current segment, of the arm's block, leaves to the join `J - 1`
(a jump or a fall), or, of a block outside the arm, starts there already; within the arm's counts
`ca` as `closeArmB` adds them. -/
theorem arm_end_run (H : RunH L X f j fp σ es vs kfps hdr ck) {Z : SkSt} (hT : Taken X.D.L σ (coreOf j).body Z.B)
    (hsn : Z.si < X.D.T.nseg) (hZch : Z.ch = false) {x : Opcode → ℕ} {n : ℕ} (hp : AtSt L X fp Z (bnd ck Z.c x n))
    {ca J : ℕ}
    (hca : (bif Nat.beq (sBlk (segR X.D Z.si)) Z.B then cAdd Z.c (sCnt (segR X.D Z.si)) else some Z.c) = some ca)
    (hJ : J = (bif Nat.beq (sBlk (segR X.D Z.si)) Z.B then
      (bif Nat.beq (sExit (segR X.D Z.si)) Local.exTbl then 0 else sJoin (segR X.D Z.si)) else sStart (segR X.D Z.si) + 1))
    (hJ0 : J ≠ 0) : Reach L X fp (sReg X.D fp (J - 1)) (bnd ck ca x n) := by
  cases hown : Nat.beq (sBlk (segR X.D Z.si)) Z.B
  · rw [hown, Bool.cond_false] at hca hJ
    cases hca
    rw [hJ, Nat.add_sub_cancel]
    exact hp.1 hZch
  · rw [hown, Bool.cond_true] at hca hJ
    have hb : sBlk (segR X.D Z.si) = Z.B := Nat.eq_of_beq_eq_true hown
    cases htb : Nat.beq (sExit (segR X.D Z.si)) Local.exTbl
    · rw [htb, Bool.cond_false] at hJ
      obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
      obtain ⟨cr, hr, hc⟩ := seg_join H hsn (by rw [hb]; exact hT) hJ.symm
      rw [Nat.add_sub_cancel]
      refine ((hp.1 hZch).step hr).mono fun op ↦ ?_
      simp only [Pi.add_apply, bnd]
      rw [cnt_cAdd hca]
      have := hc op
      omega
    · rw [htb, Bool.cond_true] at hJ
      exact absurd hJ hJ0

/-- **An arm ends in its chained table jump**: its own segment, left by its block's chained read
(`sUsed` clear), jumps through the next selector's slot of the chained table, within the arm's
counts `ca`; the arm's row the pend's targets `ct` and next selector `chn`. -/
theorem arm_chain_run (H : RunH L X f j fp σ es vs kfps hdr ck) {Z st' : SkSt} {P : Pend} {ps : List Pend}
    (hT : Taken X.D.L σ (coreOf j).body Z.B) (hBnb : Z.B < Z.nb) (hsn : Z.si < X.D.T.nseg) (hZch : Z.ch = false)
    {x : Opcode → ℕ} {n : ℕ} (hp : AtSt L X fp Z (bnd ck Z.c x n))
    (h : closeArmB X Z P ps (segR X.D Z.si) true = some st') (hown : sBlk (segR X.D Z.si) = Z.B)
    (hex : sExit (segR X.D Z.si) = Local.exTbl) (hrow : chainRowOk X Z.B P.ct P.chn = true)
    (hct : P.ct.headD 0 < 2 ^ 16) :
    ∃ ca, cAdd Z.c (sCnt (segR X.D Z.si)) = some ca ∧ ∃ p w, rd L fp (bits P.chn 0 16) = some p ∧ IsInK p ∧
      L.read (p.limb 0 * addressOfIndex (bits P.chn 16 32)) = some w ∧
      Reach L X fp ⟨w.limb 0, addressOfIndex fp⟩ (bnd ck ca x n) := by
  obtain ⟨ca, J, ch, hca, -, rfl, hb, -⟩ := closeArmB_spec h
  have hch : (true && Nat.beq (sExit (segR X.D Z.si)) Local.exTbl) = true := by rw [hex]; rfl
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨-, hE⟩, hhi⟩ := hb
  rw [hch] at hE
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hE
  have hchn := beq_f hE.1
  have hused := beq_t hE.2
  rw [Bool.cond_true] at hca
  refine ⟨ca, hca, ?_⟩
  have hTx : Taken X.D.L σ (coreOf j).body (sBlk (segR X.D Z.si)) := by rw [hown]; exact hT
  have hF := H.force _ hTx
  obtain ⟨hrun, -, hX⟩ := seg_run H.fetch (H.segs.seg _ hsn) H.len H.just hF H.main0
  rcases hX with ⟨⟨hf, -⟩, -⟩ | ⟨hcnt, r, used, oc, od, of, hE, -⟩
  · rw [hex] at hf; exact absurd hf (by decide)
  rcases hE with ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨-, -, hu, -⟩ | ⟨-, -, -, hr0, hod, d, hd, -, hjmp⟩ |
    ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩
  all_goals try exact absurd (hex.symm.trans hk) (by decide)
  · exact absurd hused hu
  -- the arm's chained read, in force at its block
  have hanc : anc X.D Z.B Z.B = true := by
    unfold anc
    rw [beq_t hhi]
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
    exact ⟨⟨hT.1, le_rfl⟩, hBnb⟩
  rw [hown] at hr0 hod hF
  have hci : chainIn X.D Z.B Z.B = gv wChain X.D.chain Z.B := by unfold chainIn; rw [hanc]; rfl
  obtain ⟨p, w, hp1, hpK, hw1, -, hrd⟩ := hF.chain Z.B (by rw [hci]; exact hr0)
  rw [hci] at hp1 hw1 hrd
  rw [← hod, hd] at hw1
  obtain rfl := Option.some.inj hw1
  -- the row's fields
  unfold chainRowOk at hrow
  rw [Nat.beq_eq] at hrow
  have hc0 : Nat.beq P.chn 0 = false := Bool.eq_false_iff.mpr fun e ↦ hchn (Nat.eq_of_beq_eq_true e)
  rw [hc0, Bool.cond_false, lor_shift hct] at hrow
  have e1 : bits (P.ct.headD 0 + 2 ^ 16 * P.chn) 16 16 = bits P.chn 0 16 := bits_split (o := 0) hct
  have e2 : bits (P.ct.headD 0 + 2 ^ 16 * P.chn) 32 32 = bits P.chn 16 32 := bits_split (o := 16) hct
  rw [hrow, e1] at hp1
  rw [hrow, e2] at hrd
  refine ⟨p, _, hp1, hpK, hrd, (((hp.1 hZch).step hrun).step hjmp).mono fun op ↦ ?_⟩
  simp only [Pi.add_apply, bnd]
  rw [cnt_cAdd hca, cnt_sCnt]
  have := hcnt op
  omega

end Br

end
end LeanVM.Guest.BytecodeLevel.CompletenessCerts
