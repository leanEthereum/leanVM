module

public import X86.Pilot.SOCS60d

/-!
# `stack_open::commit`: back from `eq_sums`, `A70`, and the step `S60`
-/

namespace X86.Pilot.SOCS60

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.SOCKeep X86.Pilot.StackOpenPs X86.Cfg X86.Code.F.Stack_open_commit
open X86.Pilot.StackOpenDefs (at' PsBytes psOf vecE wsAt esAt)
open X86.Pilot.LeafBalanceCallees.EqSums (outOf pOf kOf cP cN colP colN colsOf)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Back from `eq_sums`**: `A70`. -/
theorem post60 {K KE k : Nat} {m : MachineData} (hpre : Pre K m) (hKE : KE ≤ K + 16) {st : MachineState}
    (a60 : A60 K k m st) {st1 : MachineState} (c : C60 m st st1.data) {st2 : MachineState}
    (hpc2 : st2.pc = Host.addrOf (k + 70)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hq : LeafBalanceCallees.EqSums.Post KE st1.data st2.data) (hcf2 : CallFrame st.data (B m) (ws m) st2.data)
    (hcs2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) : A70 K k m st2 := by
  have bd := a60.bd
  have ho : outOf st1.data = at' (B m) 64 := c.rdi
  have hfx := c.fr.trans (fr60 hq)
  have hq' := hq
  obtain ⟨hvec, hval, ⟨hF, hA⟩, -, hsv⟩ := hq'
  have hk : Kept st.data.dmem st2.data.dmem := c.cf.kept.trans hsv.2.1
  rw [ho] at hvec hval hF hA
  obtain ⟨hp, hkn⟩ := pre60p hpre hKE a60 c
  obtain ⟨-, -, hn1, hcp, hcn⟩ := pre60s hpre hKE a60 c
  have hlen1 : lenAt st2.data.dmem (at' (B m) 64) = 1 := by
    have := congrArg List.length hval
    simp only [vecE, esAt, LeafBalanceModel.eqSumsV, List.length_map, List.length_range, colsOf] at this
    rw [this, hn1]
  have hc0 : capAt st2.data.dmem (at' (B m) 64) ≠ 0 := by have := hvec.le; omega
  have hb0 : blkAt st2.data.dmem (at' (B m) 64) 16 ≠ 0 := by unfold blkAt; simp only [hc0, ite_false]; omega
  have hnone : ∀ q, VBlk m st2.data.dmem 64 q → st1.data.dmem.get? q = none := fun q hq2 => by
    have e := add_sub_q (ptrAt st2.data.dmem (at' (B m) 64)) q
    have := hF.2.1 _ hq2
    rwa [e] at this
  have hnd : ∀ q, VBlk m st2.data.dmem 64 q → (st.data.dmem.get? q).isSome → False := fun q hq2 h => by
    have := c.cf.kept q h
    rw [hnone q hq2] at this
    exact absurd this (by decide)
  have hlv0 : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q h => by
    rw [← c.lv q]
    exact (hA hb0).2 q fun he => hnd q (by rw [he]; exact inR0 (Nat.pos_of_ne_zero hb0)) h
  have kr : ∀ r ∈ [Reg64.rbx, .r9, .r10, .r11, .r12, .r14, .r15], calleeSaved r = true →
      reg st2.data r = reg st.data r := fun r hr hc => (hcs2 r hc).trans (c.kr r hr)
  have bd2 := Body.keep hpre bd (cf_back bd.cf hcf2) hfx (fun q h => shape60 hpre (cls60 hpre hKE c h)) hlv0 hk
    (kr .r12 (by simp) rfl) (kr .r14 (by simp) rfl) (kr .r15 (by simp) rfl) (kr .rbx (by simp) rfl)
  obtain ⟨pt2, hptr, hblk, hlen, hve, hps, h280⟩ := keep60 hpre hKE a60 c hq hlv0
  have hdr := hdr_in (a := strV m) (o := 0) (by decide) fun q h => h280 q (strV_in h)
  have hcw := word_in (a := strV m) (o := 0) (by decide) fun q h => h280 q (strV_in h)
  simp only [at', BitVec.add_zero] at hdr hcw
  have hcap : capAt st2.data.dmem (strV m) = capAt st.data.dmem (strV m) := by unfold capAt; rw [hcw]
  have hSB : ∀ q, SBlk m st2.data.dmem q → SBlk m st.data.dmem q := fun q h => by
    unfold SBlk blkAt at h ⊢; rwa [hdr.1, hcap] at h
  have hVB : ∀ q, VBlk m st2.data.dmem 40 q → VBlk m st.data.dmem 40 q := fun q h => by
    unfold VBlk at h ⊢; rwa [hptr, hblk] at h
  have l7 := hpre.ln7
  have hle := a60.pt.vec.le
  rw [a60.ptN] at hle
  have hc : capAt st.data.dmem (at' (B m) 40) ≠ 0 := by omega
  have hbk : blkAt st.data.dmem (at' (B m) 40) 16 = capAt st.data.dmem (at' (B m) 40) * 16 := by
    unfold blkAt; simp only [hc, ite_false]
  have hpp : pOf st1.data = ptrAt st.data.dmem (at' (B m) 40) := c.rsi.trans (e48 _ _)
  have hz : esAt st1.data.dmem (pOf st1.data) (kOf st1.data) = vecE st2.data.dmem (at' (B m) 40) := by
    rw [hve, hpp, hkn]
    unfold vecE
    rw [a60.ptN]
    refine StackOpenHead.esAt_congr fun o ho2 => c.fr.word fun j hj h => ?_
    have hq2 : VBlk m st.data.dmem 40
        (ptrAt st.data.dmem (at' (B m) 40) + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      unfold VBlk
      rw [hbk]
      exact inR (by omega)
    have hs : InRange (Stack K m).1 (Stack K m).2
        (ptrAt st.data.dmem (at' (B m) 40) + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
      rcases h with h | h
      · exact frame_stk hpre (by decide) (by decide) h
      · exact frame_stk hpre (by decide) (by decide) h
    exact freshO_not a60.pt.fresh hq2 (stk_m hpre hs) (stk_notB hpre hs)
  have hcols : colsOf st1.data = [stackOf m] := by
    unfold colsOf
    rw [hn1]
    show [wsAt st1.data.dmem (colP st1.data 0) (colN st1.data 0)] = _
    rw [hcp, hcn, stk60 hpre a60 c]
  refine ⟨hpc2, by rw [hsp2, c.rsp, BitVec.add_assoc]; rfl, bd2, (hcs2 .r13 rfl).trans c.r13,
    (hcs2 .rbp rfl).trans c.rbp, pt2, by rw [hlen]; exact a60.ptN, ?_, by rw [hps, hve]; exact a60.run,
    by rw [hdr.2]; exact a60.ln, fun q h hb => a60.ptS q (hVB q h) (hSB q hb), by rw [hps]; exact a60.n0,
    ⟨hvec, ⟨hF.1, fun i hi => SOCS55.fo bd ?_, hF.2.2.1, hF.2.2.2⟩⟩, by rw [hval, hz, hcols],
    fun q h hb => hnd q h (sb_info hpre bd (hSB q hb)).1,
    fun q h hb => hnd q h (newv_data a60.pt (hVB q hb)),
    fun q h hb => hnd q h (pdb_byte bd.pd ((pdb_keep hpre bd hfx (fun q h => shape60 hpre (cls60 hpre hKE c h))
      hlv0 hk q).mp hb)).2.1⟩
  · have := word_in (a := psA m) (o := 0) (by decide) h280
    simp only [at', BitVec.add_zero] at this
    rw [this]; exact a60.g0
  · cases e : st.data.dmem.get? (ptrAt st2.data.dmem (at' (B m) 64) + BitVec.ofNat 64 i) with
    | none => rfl
    | some v => exact (hnd _ (inR hi) (by rw [e]; rfl)).elim

/-- **`eq_sums(&low_point, &[stack])`**, its contract as a hypothesis. -/
theorem s60 {K KE k : Nat} (hp : Placed code k) (hKE : KE ≤ K + 16)
    (hes : Spec (Labels.label esL) (LeafBalanceCallees.EqSums.Pre KE) (LeafBalanceCallees.EqSums.Post KE)) :
    S60 K k := by
  intro m hpre st a60
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  refine walk60 hp hpre a60 fun st1 c hpc1 => ?_
  refine CallFrame.step (env := Env.ofMachine st1.data [] (fun _ => 0) 0) c.cf hpc1 hes (pre60 hpre hKE a60 c)
    (X := X60 KE st1.data) (fun _ hq => ⟨fr60 hq, hq.2.2.2.2⟩) ?_ fun st2 hpc2 hsp2 hq hcf2 hcs2 =>
      .done _ (post60 hpre hKE a60 c hpc2 hsp2 hq hcf2 hcs2)
  intro p hp j hj hx
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨o1, o2⟩ : 176 ≤ p.1 ∧ p.1 ≤ 224 := by
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hq : InRange (at' (B m) (p.1 + j)) 1 (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact SOCFresh.inR0 (by decide)
  have hs := frame_stk hpre (o := p.1 + j) (n := 1) (by omega) (by decide) hq
  rcases cls60 hpre hKE c (st := st) (.inr hx) with ⟨-, hl⟩ | hg | hn
  · exact notLo hpre (o := p.1 + j) (n := 1) (by omega) (by decide) (.inr (.inr (by omega))) hq hl
  · exact stk_notG hpre hs hg
  · have := stk_data hpre a60.bd.cf hs
    rw [hn] at this
    exact absurd this (by decide)

end

end

end X86.Pilot.SOCS60
