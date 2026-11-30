module

public import X86.Pilot.FvPGOpStore2

/-!
# `leanvm_fv_prove`'s guest: an instruction pushed (119 to 49 or 157)

`stLeaf`: after `w119`, the instructions' vector one longer (`elemOk` for the new slot, the others kept), the model
one record further (`opsPre_succ`), the frame and the reader kept, RBP, R12, R13 advanced (`SL`). `opStore`: to 49
(`IOp (i + 1)`) or, past the last instruction, 157 (`IH0`).
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPGOpWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- **The error path's pending `free`**, from a vector whose block is fresh since the entry. -/
theorem own_ops' (hpre : Pre K Kn M m) {ops : List (List Nat)} {d : MachineData}
    (hops : OpsAt d.dmem (fa m 480) ops)
    (hfr : capAt d.dmem (fa m 480) ≠ 0 → ∀ j < capAt d.dmem (fa m 480) * 40,
      m.dmem.get? (ptrAt d.dmem (fa m 480) + BitVec.ofNat 64 j) = none)
    (hk : Kept m.dmem d.dmem) (hdf : d.df = false) : Own K m d (opsDrop m d.dmem) := by
  unfold opsDrop
  by_cases hc : word d.dmem (fa m 480) = 0
  · rw [hc]; exact Own.nil K m d
  · have hc' : capAt d.dmem (fa m 480) ≠ 0 := fun e => hc (by
      unfold capAt at e; exact BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have hp : ptrAt d.dmem (fa m 480) = word d.dmem (fa m 488) := by
      unfold ptrAt; rw [FvPNode.fa_add]
    obtain ⟨o1, o2, o3, o4, o5, -⟩ := hops.vec.own hc'
    have hpos : 0 < capAt d.dmem (fa m 480) * 40 := Nat.mul_pos (Nat.pos_of_ne_zero hc') (by decide)
    rw [hp] at o1 o2 o3 o4 o5
    have hfr' := hfr hc'
    rw [hp] at hfr'
    have hpd := FvPHd.frP_ok hpre hk hdf o1 o2 hpos hfr' o3 o4 o5
    show Own K m d (if word d.dmem (fa m 480) = 0 then [] else [frP (word d.dmem (fa m 488))])
    simp only [hc, ↓reduceIte]
    exact ⟨fun p hp => by rw [List.mem_singleton.mp hp]; exact hpd, List.pairwise_singleton _ _⟩

/-- **After the store.** -/
structure SL (K : Nat) (m : MachineData) (i : Nat) (hd : List Nat) (ops : List (List Nat)) (rest : List UInt8)
    (st : MachineState) : Prop where
  bd : Body K m st
  run : (opsPre (i + 1)).run (guestOf m) = some ((hd, ops ++ [(opW rest).take (opLen (opW rest))]), rest.drop 48)
  rd : RdAt m st.data.dmem (rest.drop 48)
  hd : HdAt m st.data.dmem hd
  ops : OpsAt st.data.dmem (fa m 480) (ops ++ [(opW rest).take (opLen (opW rest))])
  own : Own K m st.data (opsDrop m st.data.dmem)
  rbp : reg st.data .rbp = word st.data.dmem (fa m 488)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (32 + 40 * (i + 1))
  r13 : reg st.data .r13 = BitVec.ofNat 64 (i + 1)

/-- **After the store**, from `w119`'s leaf. -/
theorem stLeaf (hpre : Pre K Kn M m) {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8}
    {st : MachineState} (hA : A119 k K m i hd ops rest st) {st1 : MachineState}
    (hm1 : Match (E2 m st.data i 0) w119.S0 st1.data) : SL K m i hd ops rest st1 := by
  have hB := hA.bd
  have hk := hB.kept
  have hls := hA.ls
  have hlt := hA.slt
  have hwf := E2_wf hpre hls hk hlt 0
  obtain ⟨sm, snw, sfr, sbase⟩ := slot_ok hls hlt
  ok_split (by have h := f119; unfold stOk at h; exact h) with
    sp rg r12 r13 bp ww l512 b0 b1 b2 b3 l4 q8 q16 u8 u12 u16 u20 u24 u28 u32
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have g := g16_nat hpre
  have hb := base_nw (self := ‹AllocModel›)
  rw [NoWrap] at hb
  have snw' := snw
  unfold NoWrap at snw'
  -- The writes: the length word, the slot.
  have hs : SameOutside st.data.dmem st1.data.dmem
      (fun q => FW m [(0, 512, 520)] q ∨ InRange (slot (m := m) st.data i) 40 q) :=
    (hm1.sameOutside_within hwf ww).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · have e : (E2 m st.data i 0).regions[0]? = some (G m - 16#64, 19680) := rfl
        rw [e, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, -⟩ := hb'
        exact .inl ⟨(0, 512, 520), .head _, h1, h2⟩
      · have e : (E2 m st.data i 0).regions[1]? = some (slot (m := m) st.data i, 40) := rfl
        rw [e, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, -⟩ := hb'
        dsimp only at h1 h2
        exact .inr (by rw [inRange_iff snw]; omega)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = G m := (hm1.regs .rsp _ sp).trans ((E2_base _ _ _ _ 16).trans (by bv_omega))
  have hB1 := bodyX hB st1.pc hsp1 hm1.df hs (fun q hq => by
    rcases hq with ⟨p, hp, a, b⟩ | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact win_q hpre (by dsimp only at a; omega) (by dsimp only at b; omega)
    · obtain ⟨j, hj, rfl⟩ := ByteVecKit.of_inRange h
      exact none_wr hpre (sfr j hj)) hk1
  -- Frame bytes off the length word.
  have hfo : ∀ o, o < 19608 → (o + 16 < 512 ∨ 520 ≤ o + 16) →
      ¬(FW m [(0, 512, 520)] (fa m o) ∨ InRange (slot (m := m) st.data i) 40 (fa m o)) := fun o h1 h2 hq => by
    have fo := FvPNode.fa_nat hpre (o := o) (by omega)
    rcases hq with ⟨p, hp, a, b⟩ | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at a b
      rw [fo] at a b
      omega
    · exact ByteVecKit.fresh_not sfr (win_data hpre (by rw [fo, n4]; omega)) h
  have wk : ∀ o, o + 8 ≤ 19608 → (o + 8 ≤ 496 ∨ 504 ≤ o) → word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) :=
    fun o h1 h2 => hs.word fun j hj => by rw [FvPNode.fa_add]; exact hfo _ (by omega) (by omega)
  have wkN : ∀ o n, o + n ≤ 19608 → (o + n ≤ 496 ∨ 504 ≤ o) →
      wordN st1.data.dmem (fa m o) n = wordN st.data.dmem (fa m o) n :=
    fun o n h1 h2 => wordN_congr fun j hj => hs _ (by rw [FvPNode.fa_add]; exact hfo _ (by omega) (by omega))
  -- The vector's header: the capacity and buffer kept, the length `i + 1`.
  have hc1 := wk 480 (by decide) (by decide)
  have hp1 := wk 488 (by decide) (by decide)
  have hcap : capAt st1.data.dmem (fa m 480) = capAt st.data.dmem (fa m 480) := by unfold capAt; rw [hc1]
  have hptr : ptrAt st1.data.dmem (fa m 480) = ptrAt st.data.dmem (fa m 480) := by
    show word _ (fa m 480 + BitVec.ofNat 64 8) = word _ (fa m 480 + BitVec.ofNat 64 8)
    rw [FvPNode.fa_add]
    exact hp1
  obtain ⟨hli, hi⟩ := len_i hls
  have hol : ops.length = i := ops_len hls.run
  have h496 : word st1.data.dmem (fa m 496) = BitVec.ofNat 64 (i + 1) := by
    rw [← fa_ptr]
    show word st1.data.dmem (G m - 16#64 + BitVec.ofNat 64 512) = _
    rw [Sym.Match.word hm1 hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l512]
    show BinOp.apply .add .W64 (reg st.data .r13) (BitVec.ofNat 64 1) = _
    rw [hA.r13]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  have hlen : lenAt st1.data.dmem (fa m 480) = i + 1 := by
    unfold lenAt
    rw [FvPNode.fa_add, h496, BitVec.toNat_ofNat]
    omega
  have hlive : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    congrFun (live_congr fun j hj => hs _ fun hq => hq.elim
      (fun h => (fw_data hpre h (by decide)).2 j hj rfl)
      (fun h => not_inRange_of_apart sbase.symm base_nw snw hj h))
  have hops1 : OpsAt st1.data.dmem (fa m 480) (ops ++ [(opW rest).take (opLen (opW rest))]) := by
    refine ⟨⟨by rw [hlen, hcap]; omega, by rw [hcap]; exact hls.ops.vec.capOk, fun h0 => ?_⟩,
      by rw [hlen, List.length_append, hol]; rfl, fun j hj => ?_, by rw [hcap, hptr]; exact hls.ops.al⟩
    · rw [hcap] at h0 ⊢
      rw [hptr]
      obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hls.ops.vec.own h0
      exact ⟨o1, by rw [hlive]; exact o2, o3.of_kept hk1, o4, o5, o6⟩
    · rw [hptr]
      by_cases hji : j < ops.length
      · rw [List.getElem_append_left hji]
        refine OpM.shift (hls.ops.op j hji) fun t ht => hs _ fun hq => ?_
        have hc0 : capAt st.data.dmem (fa m 480) ≠ 0 := by omega
        obtain ⟨-, -, -, o4, -, -⟩ := hls.ops.vec.own hc0
        have o4' := o4
        unfold NoWrap at o4'
        rcases hq with h | h
        · have hd0 := (fw_data hpre h (by decide)).1
          rw [← add_ofNat_add, hls.fr hc0 _ (by omega)] at hd0
          cases hd0
        · rw [inRange_iff snw] at h
          unfold slot at h
          rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h
          omega
      · have hj' : j = ops.length := by simp at hj; omega
        subst hj'
        have e := elemOk hpre hA hm1
        unfold slot at e
        rw [← hol] at e
        simpa using e
  have hfr1 : capAt st1.data.dmem (fa m 480) ≠ 0 → ∀ j < capAt st1.data.dmem (fa m 480) * 40,
      m.dmem.get? (ptrAt st1.data.dmem (fa m 480) + BitVec.ofNat 64 j) = none := by
    rw [hcap, hptr]; exact hls.fr
  obtain ⟨hw, h112, h104⟩ := hls.hd
  refine ⟨hB1, opsPre_succ hls.run (by rw [opR_run hA.len, iteT hA.ok]), ⟨hA.rd.ws.keep hs fun p hp j hj hq => ?_,
    hA.rd.le, hA.rd.sfx⟩, ⟨hw.keep hs fun p hp j hj hq => ?_, by rw [wkN 112 4 (by decide) (by decide)]; exact h112,
    by rw [wkN 104 4 (by decide) (by decide)]; exact h104⟩, hops1,
    own_ops' hpre hops1 hfr1 (hk.trans hk1) (by rw [hm1.df]; exact hB.df.trans hpre.stk.df), ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hfo (10608 + j) (by omega) (by omega) (by rw [← fa_eq]; exact hq)
    · exact hfo (10616 + j) (by omega) (by omega) (by rw [← fa_eq]; exact hq)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hfo (32 + j) (by omega) (by omega) (by rw [← fa_eq]; exact hq)
    · exact hfo (48 + j) (by omega) (by omega) (by rw [← fa_eq]; exact hq)
    · exact hfo (88 + j) (by omega) (by omega) (by rw [← fa_eq]; exact hq)
    · exact hfo (256 + j) (by omega) (by omega) (by rw [← fa_eq]; exact hq)
    · exact hfo (264 + j) (by omega) (by omega) (by rw [← fa_eq]; exact hq)
  · rw [show reg st1.data .rbp = reg st.data .rbp from hm1.regs .rbp _ bp, hA.rbp, hp1]
    unfold ptrAt
    rw [FvPNode.fa_add]
  · rw [show reg st1.data .r12 = _ from hm1.regs .r12 _ r12]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 40) (reg st.data .r12) = _
    rw [hA.r12]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
    congr 1
    omega
  · rw [show reg st1.data .r13 = _ from hm1.regs .r13 _ r13]
    show BinOp.apply .add .W64 (reg st.data .r13) (BitVec.ofNat 64 1) = _
    rw [hA.r13]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]

end

end

end X86.Pilot.FvPG
