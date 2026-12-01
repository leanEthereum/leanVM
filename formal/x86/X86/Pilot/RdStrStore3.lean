module

public import X86.Pilot.RdStrStore2

/-!
# `bytes::Reader::string`: the store's leaves

`storeHead`: bytes left, the head after `i + 1` bytes. `storeRet`: the last byte, the header copied to `out`, `Some`'s
return. `storeStep`: the store's walk.
-/

namespace X86.Pilot.RdStr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.RdStrWalks X86.Code.F.String_078c388f

@[expose] public section

variable [AllocModel] [XHostV]

/-- The length after the store. -/
theorem st_len {k : Nat} {m : MachineData} {i : Nat} {st : MachineState} (hS : St k m i st)
    {S : SState} {d : MachineData} (hm : Match (ES m st.data i) S d) (hwf : (ES m st.data i).WF)
    (hrg : S.regions = [88, 24, 1]) (hl : loadSym S.mem 0 24 8 = .bin .add .W64 (.reg .r14) (.lit 1)) :
    word d.dmem (hv m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (i + 1) ∧ lenAt d.dmem (hv m) = i + 1 := by
  have hi := hS.lp.lt
  have := nOf_lt m
  have hw : word d.dmem (hv m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (i + 1) := by
    rw [show hv m + BitVec.ofNat 64 16 = B m + BitVec.ofNat 64 24 by
        unfold hv; rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      hm.word hwf (r := 0) (sz := 88) (by rw [hrg]; rfl) rfl (by decide), hl]
    show BinOp.apply .add .W64 (reg st.data .r14) (BitVec.ofNat 64 1) = _
    rw [hS.lp.r14, addN]
  refine ⟨hw, ?_⟩
  unfold lenAt
  rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **Bytes left**: the head after `i + 1` bytes. -/
theorem storeHead {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st st' : MachineState} (hS : St k m i st)
    (hm' : Match (ES m st.data i) wS.S0 st'.data) (hpc' : st'.pc = Host.addrOf (k + 29)) (hne : nOf m ≠ i + 1) :
    H k m (i + 1) st' := by
  obtain ⟨hwf, -⟩ := ES_ok hpre hS
  have hM := hS.lp.mem
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  obtain ⟨hBm0, -⟩ := B_ok hpre (Kept.refl m.dmem)
  ok_split wS_ok with s0st s0ww s0r14 s0kp s0r15 s0sp s1st s1ww s1pop s1sp s1o0 s1o8 s1o16
  simp only [stOk, Bool.and_eq_true, beq_iff_eq] at s0st
  obtain ⟨⟨l24, lb⟩, rg⟩ := s0st
  have hf := es_fr hpre hS hm' hwf s0ww (Z := fun _ => False) (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> simp)
  obtain ⟨-, hlen⟩ := st_len hS hm' hwf rg l24
  obtain ⟨hvr, hbyt, hasc, hs0, hs8, hfr, hc0, hp⟩ := storeMem hpre hM hS.room hS.asc (Z := fun _ => False)
    (fun _ h => h.elim) hf (hm'.kept hwf) hlen (slot_byte hpre hS hm' lb)
  have hblk : ∀ {q : BitVec 64}, (m.dmem.get? q).isSome →
      ¬InRange (ptrAt st.data.dmem (hv m)) (capAt st.data.dmem (hv m) * 1) q := blk_not hM
  obtain ⟨-, slN, -, -, hs, hpN⟩ := sl_ok hpre hM hS.room
  have hi := hS.lp.lt
  refine ⟨hpc', ⟨by omega, hS.lp.le, (reg_of hm' s0sp).trans (eval_ptr rfl 8),
    (reg_of hm' s0r15).trans (eval_ptr rfl 8), (reg_all hm' s0kp (by simp)).trans hS.lp.rbx,
    (reg_all hm' s0kp (by simp)).trans hS.lp.r12, (reg_all hm' s0kp (by simp)).trans hS.lp.r13, ?_,
    hS.lp.words.keep hf fun p hp j hj h => ?_, hm'.df.trans hS.lp.df,
    ⟨hvr, hlen, hbyt, hasc, hs0.trans hM.s0, hs8.trans hM.s8, hfr.mono fun q h => h.elim id False.elim⟩⟩,
    (reg_all hm' s0kp (by simp)).trans (hS.rax.trans hp.symm)⟩
  · refine (reg_of hm' s0r14).trans ?_
    show BinOp.apply .add .W64 (reg st.data .r14) (BitVec.ofNat 64 1) = _
    rw [hS.lp.r14, addN]
  · have hp' : 32 ≤ p.1 ∧ p.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases h with h | h | h
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [hB, h0, w0, hW])]; omega_only [hB, h0, w0, hW]),
        toNat_add_ofNat _ _ (by omega_only [hB, h0, w0, hW]),
        toNat_add_ofNat _ _ (by omega_only [hB, h0, w0, hW, hp', hj])] at h
      omega_only [h, hp', hj]
    · exact h
    · refine hblk (hBm0 (p.1 + j) (by omega_only [hp', hj])) ?_
      rw [inRange_iff slN, hs] at h
      rw [inRange_iff hpN]
      omega_only [h, hS.room]

/-- **The last byte**: `Some`'s return. -/
theorem storeRet {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st st' : MachineState} (hS : St k m i st)
    (hm' : Match (ES m st.data i) wS.S1 st'.data)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 80 8).eval (ES m st.data i))) (hlast : nOf m = i + 1) :
    Ret m st' := by
  obtain ⟨hwf, -⟩ := ES_ok hpre hS
  have hM := hS.lp.mem
  obtain ⟨hBm, -⟩ := B_ok hpre hM.kept
  ok_split wS_ok with s0st s0ww s0r14 s0kp s0r15 s0sp s1st s1ww s1pop s1sp s1o0 s1o8 s1o16
  simp only [stOk, Bool.and_eq_true, beq_iff_eq] at s1st
  obtain ⟨⟨l24, lb⟩, rg⟩ := s1st
  have hf := es_fr hpre hS hm' hwf s1ww (Z := InRange (outOf m) 24) (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp)
  obtain ⟨hw16, hlen⟩ := st_len hS hm' hwf rg l24
  obtain ⟨hvr, hbyt, hasc, hs0, hs8, hfr, hc0, hp⟩ := storeMem hpre hM hS.room hS.asc (Z := InRange (outOf m) 24)
    (fun _ h => h) hf (hm'.kept hwf) hlen (slot_byte hpre hS hm' lb)
  have hwo : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wS.S1.mem 1 o 8).eval (ES m st.data i) :=
    fun o ho => hm'.word hwf (r := 1) (sz := 24) (by rw [rg]; rfl) rfl ho
  have hlB : ∀ o, o + 8 ≤ 88 → (ES m st.data i).load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hBm ho
  have hwc : word st'.data.dmem (outOf m) = word st'.data.dmem (hv m) := by
    have := hwo 0 (by decide)
    rw [add_ofNat_zero, s1o0] at this
    rw [this, hc0]
    exact hlB 8 (by decide)
  have hwp : ptrAt st'.data.dmem (outOf m) = ptrAt st'.data.dmem (hv m) := by
    rw [hp]
    show word st'.data.dmem (outOf m + BitVec.ofNat 64 8) = word st.data.dmem (hv m + BitVec.ofNat 64 8)
    rw [hwo 8 (by decide), s1o8, show hv m + BitVec.ofNat 64 8 = B m + BitVec.ofNat 64 16 by
      unfold hv; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact hlB 16 (by decide)
  have hwl : lenAt st'.data.dmem (outOf m) = lenAt st'.data.dmem (hv m) := by
    unfold lenAt
    rw [hw16, hwo 16 (by decide), s1o16]
    show (BinOp.apply .add .W64 (reg st.data .r14) (BitVec.ofNat 64 1)).toNat = _
    rw [hS.lp.r14, addN]
  have hA : capAt st'.data.dmem (hv m) ≠ 0 →
      Apart (ptrAt st'.data.dmem (hv m)) (capAt st'.data.dmem (hv m) * 1) (outOf m) 24 := fun hc => by
    obtain ⟨-, -, -, o4, -, -⟩ := hvr.vec.own hc
    exact apart_of_out o4 (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide)) (by decide) fun j hj hin => by
      obtain ⟨j', hj', e⟩ := in_split hin
      have := hpre.oM j hj
      rw [e, hvr.nb j' hj' not_in0] at this
      exact absurd this (by decide)
  have hok : okM m := ⟨hS.lp.le, fun b hb => by unfold bs at hb; rw [hlast] at hb; exact hasc b hb⟩
  obtain ⟨r1, r2, r3⟩ := retRegs (R := [(B m, 88), (outOf m, 24), (sl st.data.dmem m i, 1)]) rfl hBm
    hS.lp.words hm' s1sp s1pop hpc'
  refine ⟨r1, r2, fun _ => ⟨hs0.trans hM.s0, hs8.trans hM.s8⟩, fun h => absurd h (by have := hS.lp.le; omega),
    fun _ => ⟨DigH.VecRel.move hvr hwc hwp hwl hA, by rw [hwp, hwl, hlen, hbyt]; unfold bs; rw [hlast]⟩,
    fun h => absurd hok h, hfr.mono fun q h => ?_, r3, hM.kept.trans (hm'.kept hwf), hm'.df.trans hS.lp.df⟩
  rcases h with (h | h | h | h) | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inl h

/-- **The store**: the head after `i + 1` bytes, or `Some`'s return. -/
theorem storeStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState}
    (hS : St k m i st) : Eventually stepX (fun st' => Ret m st' ∨ H k m (i + 1) st') st := by
  obtain ⟨hwf, hm⟩ := ES_ok hpre hS
  have e := last_cmp hS
  refine walk_then hp wS hwf (by walk_ret) hS.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · have c1 : (SBool.not (.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.reg .r14) (.lit 1)))).eval
      (ES m st.data i) = true := hc.1
    rw [e] at c1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c1
    exact .done _ (.inr (storeHead hpre hS hm' hpc' c1))
  · have c1 : (SBool.not (.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.reg .r14) (.lit 1)))).eval
      (ES m st.data i) = false := hc.1
    rw [e] at c1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c1
    exact .done _ (.inl (storeRet hpre hS hm' hpc' c1))

end

end X86.Pilot.RdStr
