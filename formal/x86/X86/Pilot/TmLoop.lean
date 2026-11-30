module

public import X86.Pilot.TmKit
public meta import X86.Code.F.Try_map
public meta import X86.Sym

/-!
# `Try_map`: the temporary filled, `stack_offsets` called

`allocStep`: back from `__rust_alloc` to the copy loop's head. `loopStep`: one word copied, to the next head or the
call. `msoStep`: the call to `stack_offsets` and back.
-/

namespace X86.Pilot.TryMap

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Try_map X86.Pilot.TmWalks

@[expose] public section

/-- A frame word outside a walk's writes. -/
theorem word_off {B : BitVec 64} {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (fun q => ∃ p ∈ lim, B.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < B.toNat + p.2.2)) {o : Nat}
    (hB : B.toNat + o + 8 ≤ 2 ^ 64) (hav : lim.all (fun p => decide (o + 8 ≤ p.2.1) || decide (p.2.2 ≤ o)) = true) :
    word d' (B + BitVec.ofNat 64 o) = word d (B + BitVec.ofNat 64 o) :=
  hf.word fun j hj ⟨p, hp, h1, h2⟩ => by
    have := List.all_eq_true.mp hav p hp
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega

theorem add_lit (a : BitVec 64) (x y : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 x) (a + BitVec.ofNat 64 y) = a + BitVec.ofNat 64 (y + x) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

variable [AllocModel] [Host]

/-- **The call to `stack_offsets`** and back. -/
theorem msoStep {k : Nat} (hp : Placed code k) (hmso : Spec (Labels.label msoL) Mso.Pre Mso.Post) {m : MachineData}
    (hpre : Pre m) {i : Nat} (st : MachineState) (hM : MP k m i st) : Eventually (step1 Host.exe) (MS k m i) st := by
  have hk := hM.inv.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  let E := Env.ofMachine st.data [(B m, 216)] (fun _ => 0) (Host.addrOf (k + 57)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E S52 st.data := by match_with using [S52] [hM.rsp, hM.rbx] []
  ok_split w52_ok with hkp hdx hsi hdi hsp hra hww hr
  walk_open hp w52 hwf hM.pc hm [] [] as st1 hm1 hc1 hpc1
  obtain ⟨hI1, hf1⟩ := Inv.walk hpre (by have := hM.lt; omega) hM.inv hm1 hwf hww rfl (by decide)
    (by simp [wordsAvoid, ws]) (by simp)
  have hfw := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have h24 : word st1.data.dmem (B m + BitVec.ofNat 64 24) = word st.data.dmem (B m + BitVec.ofNat 64 24) :=
    word_off hfw (by omega_only [hBn']) (by decide)
  refine msoCall hpre hmso hpc1 hM.lt hI1 ((reg_of hm1 hsp).trans (ptr0 rfl))
    ((reg_of hm1 hdi).trans (eval_ptr rfl 32)) (p := st.data.regs.get64 .r13) (reg_of hm1 hsi)
    (reg_all hm1 hkp (by simp)) ((reg_of hm1 hdx).trans hM.r12) ((reg_all hm1 hkp (by simp)).trans hM.rbp)
    ((reg_all hm1 hkp (by simp)).trans hM.r14) ?_ fun hn t ht => ?_
  · rcases hM.cap with ⟨hz, hc⟩ | ⟨hn, hc, ht⟩
    · exact .inl ⟨hz, h24.trans hc⟩
    · exact .inr ⟨hn, h24.trans hc, ht.walk hpre hf1 hk1⟩
  · rcases hM.cap with ⟨hz, -⟩ | ⟨-, -, htm⟩
    · exact absurd hz hn
    · rw [htm.word_fr hpre hf1 (by omega)]
      exact hM.cp hn t ht

omit [AllocModel] [Host] in
theorem add_lit0 (a : BitVec 64) (x : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 x) a = a + BitVec.ofNat 64 x := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm]

/-- **Back from `__rust_alloc`**: the capacity saved, the copy loop's head. -/
theorem allocStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hA : AL k m i st) : Eventually (step1 Host.exe) (CL k m i 0) st := by
  have hk := hA.inv.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  let E := Env.ofMachine st.data [(B m, 216)] (fun _ => 0) (Host.addrOf (k + 57)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E S28 st.data := by match_with using [S28] [hA.rsp, hA.rbx] []
  have hax : 0 < (st.data.regs.get64 .rax).toNat := by
    have := hA.ax
    rcases Nat.eq_zero_or_pos (st.data.regs.get64 .rax).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) this
    · exact h
  have hn12 : 0 < (st.data.regs.get64 .r12).toNat := by rw [hA.r12]; exact Nat.pos_of_ne_zero hA.n0
  ok_split w28_ok with hr0 hr1 hkp hax0 hbx hsp h13 h15 h24 hww hr
  walk_open hp w28 hwf hA.pc hm [] [hax, hn12] as st1 hm1 hc1 hpc1
  obtain ⟨hI1, hf1⟩ := Inv.walk hpre (by have := hA.lt; omega) hA.inv hm1 hwf hww rfl (by decide)
    (by simp [wordsAvoid, ws]) (by simp)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hr13 : st1.data.regs.get64 .r13 = st.data.regs.get64 .rax := reg_of hm1 h13
  have hr15 : st1.data.regs.get64 .r15 = bpT m i + BitVec.ofNat 64 (80 * 0 + 64) := by
    rw [reg_of hm1 h15]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (st.data.regs.get64 .r15) = _
    rw [hA.r15, add_lit0]
  refine .done _ ⟨hpc1, hA.lt, Nat.pos_of_ne_zero hA.n0, hI1, (reg_of hm1 hsp).trans (eval_ptr rfl 8),
    (reg_all hm1 hkp (by simp)).trans hA.rbp, (reg_all hm1 hkp (by simp)).trans hA.r14,
    (reg_of hm1 hbx).trans (eval_ptr rfl 32), (reg_all hm1 hkp (by simp)).trans hA.r12, reg_of hm1 hax0,
    hr15, ?_, by rw [hr13]; exact hA.tmp.walk hpre hf1 hk1, fun t ht => absurd ht (by omega)⟩
  refine (hm1.word hwf (r := 0) (sz := 216) (by rw [hr]; rfl) rfl (by decide)).trans ?_
  rw [h24]
  exact hA.r12

/-- **A turn of the copy loop**: word `j` copied, to the next head or the call to `stack_offsets`. -/
theorem loopStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (st : MachineState)
    (hC : CL k m i j st) :
    Eventually (step1 Host.exe) (fun st' => CL k m i (j + 1) st' ∨ MP k m i st') st := by
  have hk := hC.inv.cf.kept
  have hlt := hC.lt
  have hjn := hC.jl
  have hn0 : nT m i ≠ 0 := by omega
  have hn8 := hpre.n8 i hlt
  obtain ⟨hB, hW, h0, w0, wG, b0, -, -, -, -, -, -⟩ := geo hpre
  have hBW := B_W hpre
  obtain ⟨hBm, hBn⟩ := frame_ok hpre hk
  have hBm0 : Mapped m.dmem (B m) 216 := (frame_ok hpre (Kept.refl _)).1
  have ht := hC.tmp
  have bM := hpre.bMap i hlt
  have bN := hpre.bNw i hlt
  have bW := hpre.bW i hlt hn0
  have bG := hpre.bG i hlt hn0
  have tN := ht.nw
  have tG := ht.g
  have tB : Apart (st.data.regs.get64 .r13) (8 * nT m i) (B m) 216 :=
    freshApart ht.fresh ht.nw hBm0 (by omega) (by decide)
  have tK : Apart (st.data.regs.get64 .r13) (8 * nT m i) (bpT m i) (80 * nT m i) :=
    freshApart ht.fresh ht.nw bM (by omega) (by omega)
  have hBn' := hBn
  unfold NoWrap at hBn' bN tN
  unfold Apart at bW bG tG tB tK
  have e1 : (bpT m i + BitVec.ofNat 64 (80 * j + 64)).toNat = (bpT m i).toNat + (80 * j + 64) :=
    toNat_add_ofNat _ _ (by omega_only [bN, hjn])
  have e2 : (st.data.regs.get64 .r13 + BitVec.ofNat 64 (8 * j)).toNat =
      (st.data.regs.get64 .r13).toNat + 8 * j := toNat_add_ofNat _ _ (by omega_only [tN, hjn])
  have b1M : Mapped st.data.dmem (bpT m i + BitVec.ofNat 64 (80 * j + 64)) 8 :=
    (bM.shift (by omega)).of_kept hk
  have b1N : NoWrap (bpT m i + BitVec.ofNat 64 (80 * j + 64)) 8 := by
    unfold NoWrap; omega_only [e1, bN, hjn]
  have t2M : Mapped st.data.dmem (st.data.regs.get64 .r13 + BitVec.ofNat 64 (8 * j)) 8 := ht.map.shift (by omega)
  have t2N : NoWrap (st.data.regs.get64 .r13 + BitVec.ofNat 64 (8 * j)) 8 := by
    unfold NoWrap; omega_only [e2, tN, hjn]
  have b1N' := b1N
  have t2N' := t2N
  unfold NoWrap at b1N' t2N'
  let E := Env.ofMachine st.data [(B m, 216), (bpT m i + BitVec.ofNat 64 (80 * j + 64), 8),
    (st.data.regs.get64 .r13 + BitVec.ofNat 64 (8 * j), 8)] (fun _ => 0) (Host.addrOf (k + 57)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hBm, hBn⟩, ⟨b1M, b1N⟩, ⟨t2M, t2N⟩] [hBn', b1N', t2N', e1, e2, hB, hW, h0, hBW, bW, tB, tK, hjn]
  have hm : Match E S42 st.data := by
    match_with using [S42] [hC.rsp, hC.rbx] []
    · refine alias_nat (o := 0) rfl ?_
      show (st.data.regs.get64 .r15).toNat = _
      rw [hC.r15]
      have h := BitVec.isLt (bpT m i + BitVec.ofNat 64 (80 * j + 64))
      omega_only [h]
    · refine alias_nat (o := 0) rfl ?_
      show (BinOp.apply .add .W64 (st.data.regs.get64 .r13)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 8))).toNat = _
      rw [hC.rax, mulN, Nat.mul_comm]
      simp only [BinOp.apply, low_W64, ext_W64, Nat.add_zero]
      exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
  ok_split w42_ok with hkp hax hbx hsp h15 hw2 hww hr
  have hj64 : j + 1 < 2 ^ 64 := by unfold K at hn8; omega
  -- the block's word `j`
  have hkap : E.load 1 0 8 = kap m i j := by
    rw [load_eq (r := 1) rfl b1M (by decide), BitVec.add_zero]
    refine hC.inv.fr.word fun u hu hx => ?_
    have e3 : (bpT m i + BitVec.ofNat 64 (80 * j + 64) + BitVec.ofNat 64 u).toNat =
        (bpT m i).toNat + (80 * j + 64) + u := by
      rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega_only [bN, hjn, hu])]; omega
    rcases hx with h | h | h
    · rw [inW hpre (by omega_only []), e3] at h; omega_only [h, bW, hjn, hu]
    · rw [inRange_iff (by omega_only [b0]), e3] at h; omega_only [h, bG, hjn, hu]
    · have := bM (80 * j + 64 + u) (by omega_only [hjn, hu])
      rw [show bpT m i + BitVec.ofNat 64 (80 * j + 64 + u) =
        bpT m i + BitVec.ofNat 64 (80 * j + 64) + BitVec.ofNat 64 u from add_ofNat_add _ _ _, h] at this
      exact absurd this (by decide)
  -- a byte of the frame is not in the temporary
  have hfrT : ∀ q, (B m).toNat ≤ q.toNat → q.toNat < (B m).toNat + 216 →
      ¬InRange (st.data.regs.get64 .r13 + BitVec.ofNat 64 (8 * j)) 8 q := fun q h1 h2 h => by
    rw [inRange_iff t2N', e2] at h
    omega_only [h, h1, h2, tB, hjn]
  have common : ∀ st1 : MachineState, Match E w42.S0 st1.data →
      Inv m i st1.data ∧ rspOf st1.data = B m + BitVec.ofNat 64 8 ∧
      st1.data.regs.get64 .rbp = BitVec.ofNat 64 i ∧
      st1.data.regs.get64 .r14 = arrOf m + BitVec.ofNat 64 (16 * i) ∧
      st1.data.regs.get64 .rbx = B m + BitVec.ofNat 64 32 ∧ st1.data.regs.get64 .r12 = nW m i ∧
      st1.data.regs.get64 .r13 = st.data.regs.get64 .r13 ∧
      st1.data.regs.get64 .rax = BitVec.ofNat 64 (j + 1) ∧
      st1.data.regs.get64 .r15 = bpT m i + BitVec.ofNat 64 (80 * (j + 1) + 64) ∧
      word st1.data.dmem (B m + BitVec.ofNat 64 24) = nW m i ∧
      Tmp m i st1.data.dmem (st.data.regs.get64 .r13) (nT m i) ∧
      ∀ t < j + 1, word st1.data.dmem (st.data.regs.get64 .r13 + BitVec.ofNat 64 (8 * t)) = kap m i t := by
    intro st1 hm1
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf : SameOutside st.data.dmem st1.data.dmem
        (InRange (st.data.regs.get64 .r13 + BitVec.ofNat 64 (8 * j)) 8) :=
      (hm1.sameOutside_within hwf hww).mono fun q ⟨pp, hpp, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpp
        subst hpp
        simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only at h1 h2
        rw [inRange_iff t2N']
        omega
    have hXm : ∀ q, InRange (st.data.regs.get64 .r13 + BitVec.ofNat 64 (8 * j)) 8 q → m.dmem.get? q = none :=
      fun q h => by
        obtain ⟨u, hu, rfl⟩ := inR_ex h
        rw [← add_ofNat_add]
        exact ht.fresh _ (by omega)
    have hS : ∀ t < i, ∀ u < 32, ¬InRange (st.data.regs.get64 .r13 + BitVec.ofNat 64 (8 * j)) 8
        (slot m t + BitVec.ofNat 64 u) := fun t ht' u hu h => by
      have e := ws_nat hpre (o := 64 + 32 * t) (j := u) (by omega)
      exact hfrT _ (by unfold slot; omega) (by unfold slot; omega) h
    have hlive : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf fun u hu h => by
      have e4 : (base + BitVec.ofNat 64 u).toNat = base.toNat + u := toNat_add_ofNat _ _ (by omega_only [b0, hu])
      rw [inRange_iff t2N', e2, e4] at h
      omega_only [h, tG, hjn, hu]
    have hcf1 : CallFrame m (B m) (ws m) st1.data :=
      CallFrame.walk hC.inv.cf hm1 hwf hww (r := 0) rfl (by simp [wordsAvoid, ws]) fun q hq hne b sz hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        unfold Apart
        omega_only [e2, tB, hjn]
    refine ⟨hC.inv.keep hcf1 hf (fun q h => .inr (.inr (hXm q h))) hS (fun t ht' hn u hu h => ?_) hk1,
      (reg_of hm1 hsp).trans (eval_ptr rfl 8), (reg_all hm1 hkp (by simp)).trans hC.rbp,
      (reg_all hm1 hkp (by simp)).trans hC.r14, (reg_of hm1 hbx).trans (eval_ptr rfl 32),
      (reg_all hm1 hkp (by simp)).trans hC.r12, reg_all hm1 hkp (by simp), ?_, ?_,
      (hf.word fun u hu => ?_).trans hC.cap, ht.keep hf hS hk1 (hlive _), fun t htj => ?_⟩
    · have hl := hC.inv.lay t ht'
      obtain ⟨-, -, pN, -, -, -⟩ := hl.2.2.2.2.1 hn
      exact (ht.ap t ht' hn).notIn0 ht.nw pN (Nat.le_refl _) hu (h.widen (by omega) ht.nw (by decide))
    · rw [reg_of hm1 hax]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1) = _
      rw [hC.rax, addN]
    · rw [reg_of hm1 h15]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 80) (st.data.regs.get64 .r15) = _
      rw [hC.r15, add_lit, show 80 * j + 64 + 80 = 80 * (j + 1) + 64 by omega]
    · have e := ws_nat hpre (o := 24) (j := u) (by omega)
      exact hfrT _ (by omega) (by omega)
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ htj) with hlt' | rfl
      · rw [hf.word fun u hu h => ?_]
        · exact hC.cp t hlt'
        · rw [← add_ofNat_add, inRange_iff t2N', e2,
            toNat_add_ofNat _ _ (by omega_only [tN, hjn, hlt', hu])] at h
          omega_only [h, hlt', hu]
      · have hw := hm1.word hwf (r := 2) (o := 0) (sz := 8) (by rw [hr]; rfl) rfl (by decide)
        rw [BitVec.add_zero] at hw
        rw [hw, hw2]
        exact hkap
  walk_open hp w42 hwf hC.pc hm [] [] as st1 hm1 hc1 hpc1
  · obtain ⟨hI1, hsp1, hbp1, h141, hbx1, h121, h131, hax1, h151, hcap1, ht1, hcp1⟩ := common st1 hm1
    have hne : (nW m i).toNat ≠ j + 1 := by leaf_only hc1 [hC.r12, hC.rax, addN] [hj64]
    have enT : nT m i = (nW m i).toNat := rfl
    refine .done _ (.inl ⟨hpc1, hlt, by omega_only [hjn, hne, enT], hI1, hsp1, hbp1, h141, hbx1, h121, hax1, h151,
      hcap1,
      by rw [h131]; exact ht1, by rw [h131]; exact hcp1⟩)
  · obtain ⟨hI1, hsp1, hbp1, h141, hbx1, h121, h131, -, -, hcap1, ht1, hcp1⟩ := common st1 hm1
    have heq : (nW m i).toNat = j + 1 := by leaf_only hc1 [hC.r12, hC.rax, addN] [hj64]
    refine .done _ (.inr ⟨hpc1, hlt, hI1, hsp1, hbp1, h141, hbx1, h121, by rw [h131]; exact .inr ⟨hn0, hcap1, ht1⟩,
      fun _ t htn => by
        rw [h131]
        have enT : nT m i = (nW m i).toNat := rfl
        exact hcp1 t (by omega_only [htn, heq, enT])⟩)

end

end X86.Pilot.TryMap
