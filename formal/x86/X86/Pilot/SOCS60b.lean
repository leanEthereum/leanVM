module

public import X86.Pilot.SOCS60a

/-!
# `stack_open::commit`: `eq_sums`' precondition at its call (`S60`)

The point's elements (in its new block), the column header at frame 160, the stack's words, the output at frame 64.
-/

namespace X86.Pilot.SOCS60

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.SOCKeep X86.Pilot.StackOpenPs X86.Cfg
open X86.Pilot.StackOpenDefs (at' PsBytes psOf vecE)
open X86.Pilot.LeafBalanceCallees (RdC OutC)
open X86.Pilot.LeafBalanceCallees.EqSums (outOf pOf kOf cP cN colP colN)

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
theorem e48 (d : DataMem) (m : MachineData) : word d (B m + BitVec.ofNat 64 48) = ptrAt d (at' (B m) 40) := by
  unfold ptrAt; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

omit [XHostV] [AllocModel] in
theorem e56 (d : DataMem) (m : MachineData) : (word d (B m + BitVec.ofNat 64 56)).toNat = lenAt d (at' (B m) 40) := by
  unfold lenAt; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- A stack word is outside the stream's block at the entry. -/
theorem s_notB {K : Nat} {m : MachineData} (hpre : Pre K m) {q : BitVec 64} (hq : InRange (stP m) (8 * stN m) q) :
    ¬PsBlk m q := fun hb => by
  obtain ⟨hc, e1, e2, hv⟩ := sblk hpre hb
  have ha := hpre.sB hc
  rw [e1, e2] at ha
  exact not_both ha hpre.sN hv hq hb

/-- A range of the stack below the frame's word 24, in `eq_sums`' terms. -/
theorem lowR {K KE : Nat} {m : MachineData} (hpre : Pre K m) (hKE : KE ≤ K + 16) {d : MachineData}
    (hsp : rspOf d = B m + BitVec.ofNat 64 16) :
    (W KE d).toNat = (rspOf m).toNat - 224 + 16 - (stack + KE) ∧
      (rspOf m).toNat - (stack + 224 + K) ≤ (W KE d).toNat ∧
      (W KE d).toNat + (stack + KE + 8) ≤ (rspOf m).toNat - 224 + 24 := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have e16 : (rspOf d).toNat = (rspOf m).toNat - 224 + 16 := by rw [hsp]; exact bN hpre (by decide)
  have hW : (W KE d).toNat = (rspOf m).toNat - 224 + 16 - (stack + KE) := by
    unfold W; rw [toNat_below (by omega), e16]
  exact ⟨hW, by omega, by omega⟩

/-- **The point's elements** at the call. -/
theorem pre60p {K KE k : Nat} {m : MachineData} (hpre : Pre K m) (hKE : KE ≤ K + 16) {st : MachineState}
    (a60 : A60 K k m st) {d : MachineData} (c : C60 m st d) :
    RdC KE d (outOf d) 24 (pOf d) (16 * kOf d) ∧ kOf d = lnOf m := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨hW, hW1, hW2⟩ := lowR hpre hKE c.rsp
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  have hp : pOf d = ptrAt st.data.dmem (at' (B m) 40) := c.rsi.trans (e48 _ _)
  have hk : kOf d = lnOf m := by unfold kOf; rw [c.rdx, e56, a60.ptN]
  have ho : outOf d = B m + BitVec.ofNat 64 64 := c.rdi
  have l7 := hpre.ln7
  have hle := a60.pt.vec.le
  rw [a60.ptN] at hle
  have hc : capAt st.data.dmem (at' (B m) 40) ≠ 0 := by omega
  obtain ⟨-, -, hM, hN, hG, -⟩ := a60.pt.vec.own hc
  have h16 : 16 * lnOf m ≤ capAt st.data.dmem (at' (B m) 40) * 16 := by omega
  obtain ⟨-, wN, -⟩ := stackPart hpre (b := W KE d) (n := stack + KE + 8) hW1 (by omega)
  obtain ⟨-, oN, -⟩ := stackPart hpre (b := B m + BitVec.ofNat 64 64) (n := 24) (by rw [eB 64 (by decide)]; omega)
    (by rw [eB 64 (by decide)]; omega)
  have stkR : ∀ {b : BitVec 64} {n : Nat}, (rspOf m).toNat - (stack + 224 + K) ≤ b.toNat →
      b.toNat + n ≤ (rspOf m).toNat + 8 → ∀ q, InRange b n q → (m.dmem.get? q).isSome ∧ ¬PsBlk m q :=
    fun h1 h2 q hq => ⟨stk_m hpre (stack_in hpre h1 h2 hq), stk_notB hpre (stack_in hpre h1 h2 hq)⟩
  rw [hp, hk, ho]
  refine ⟨⟨(hM.mono h16).of_kept c.cf.kept, hN.mono h16, ?_, hG.mono h16 (Nat.le_refl _), ?_⟩, rfl⟩
  · exact (newv_apart a60.pt hc wN (by omega) (stkR hW1 (by omega))).mono h16 (Nat.le_refl _)
  · exact (newv_apart a60.pt hc oN (by decide) (stkR (by rw [eB 64 (by decide)]; omega)
      (by rw [eB 64 (by decide)]; omega))).mono h16 (Nat.le_refl _)

/-- **The column header and the stack's words** at the call. -/
theorem pre60s {K KE k : Nat} {m : MachineData} (hpre : Pre K m) (hKE : KE ≤ K + 16) {st : MachineState}
    (a60 : A60 K k m st) {d : MachineData} (c : C60 m st d) :
    RdC KE d (outOf d) 24 (cP d) (16 * cN d) ∧ (∀ i < cN d, RdC KE d (outOf d) 24 (colP d i) (8 * colN d i)) ∧
      cN d = 1 ∧ colP d 0 = stP m ∧ colN d 0 = stN m := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨hW, hW1, hW2⟩ := lowR hpre hKE c.rsp
  have bd := a60.bd
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  have ho : outOf d = B m + BitVec.ofNat 64 64 := c.rdi
  have hn : cN d = 1 := by unfold cN; rw [c.r8]; rfl
  have hcp : colP d 0 = stP m := by
    unfold colP cP; rw [c.rcx, Nat.mul_zero, at', BitVec.add_zero]; exact c.w160
  have hcn : colN d 0 = stN m := by
    unfold colN cP stN; rw [c.rcx, Nat.mul_zero, Nat.zero_add, at', BitVec.add_assoc, BitVec.ofNat_add_ofNat, c.w168]
  obtain ⟨-, hN, hG⟩ := stackPart hpre (b := B m + BitVec.ofNat 64 160) (n := 16)
    (by rw [eB 160 (by decide)]; omega) (by rw [eB 160 (by decide)]; omega)
  have h64 := eB 64 (by decide)
  have h160 := eB 160 (by decide)
  refine ⟨?_, ?_, hn, hcp, hcn⟩
  · unfold cP; rw [ho, c.rcx, hn]
    refine ⟨fun i hi => c.cf.kept _ (stk_data hpre bd.cf (stack_in hpre (n := 16) (by rw [h160]; omega)
      (by rw [h160]; omega) (inR hi))), hN, ?_, hG, ?_⟩
    · unfold Apart; rw [h160, hW]; omega
    · unfold Apart; rw [h160, h64]; omega
  · intro i hi
    rw [hn] at hi
    obtain rfl : i = 0 := by omega
    rw [hcp, hcn, ho]
    refine ⟨fun i hi => c.cf.kept _ (bd.cf.kept _ (s_notB hpre (inR hi)) (hpre.sM i hi)), hpre.sN,
      apart_part hpre hpre.sS hW1 (by omega), hpre.sG, apart_part hpre hpre.sS (by rw [h64]; omega)
        (by rw [h64]; omega)⟩

/-- **`eq_sums`' precondition at the call.** -/
theorem pre60 {K KE k : Nat} {m : MachineData} (hpre : Pre K m) (hKE : KE ≤ K + 16) {st : MachineState}
    (a60 : A60 K k m st) {d : MachineData} (c : C60 m st d) : LeafBalanceCallees.EqSums.Pre KE d := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨hW, hW1, hW2⟩ := lowR hpre hKE c.rsp
  have bd := a60.bd
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  have ho : outOf d = B m + BitVec.ofNat 64 64 := c.rdi
  have h64 := eB 64 (by decide)
  obtain ⟨-, oN, oG⟩ := stackPart hpre (b := B m + BitVec.ofNat 64 64) (n := 24) (by rw [h64]; omega)
    (by rw [h64]; omega)
  have hsd : ∀ q, InRange (Stack K m).1 (Stack K m).2 q → (d.dmem.get? q).isSome := fun q hq =>
    c.cf.kept q (stk_data hpre bd.cf hq)
  have hfm : SameOutside m.dmem d.dmem (Wr K m) := (bd.fr.trans c.fr).mono fun q h => by
    rcases h with h | h | h
    · exact h
    · exact .inr (.inr (.inl (stack_wr hpre (n := 8) (by rw [eB 16 (by decide)]; omega)
        (by rw [eB 16 (by decide)]; omega) h)))
    · exact .inr (.inr (.inl (stack_wr hpre (n := 16) (by rw [eB 160 (by decide)]; omega)
        (by rw [eB 160 (by decide)]; omega) h)))
  obtain ⟨hp, hk⟩ := pre60p hpre hKE a60 c
  obtain ⟨hs, hcs, -⟩ := pre60s hpre hKE a60 c
  refine ⟨stk_call hpre c.rsp (by decide) hKE hsd (c.cf.df.trans bd.cf.df), ?_, SOCImg.img_keep hpre hfm,
    by rw [hk]; exact hpre.ln40, ?_, hp, hs, hcs⟩
  · rw [c.rsp, eB 16 (by decide)]; have := hpre.al; omega
  · rw [ho]
    refine ⟨fun i hi => hsd _ (stack_in hpre (n := 24) (by rw [h64]; omega) (by rw [h64]; omega) (inR hi)), oN,
      ?_, oG⟩
    unfold Apart; rw [h64, hW]; omega

end

end

end X86.Pilot.SOCS60
