module

public import X86.Pilot.CoarsenStore

/-!
# `gkr::coarsen`: the turn's leaves to the next head

The range's words (`sv`, `ev`) as the head's environment reads them (`vals`), the leaves' conditions as numbers
(`c1_eval`, `c2_eval`, `c3_eval`), and the two leaves back to the head: no push (`noPushHead`) and a push
(`pushHead`, by `CM.store`).
-/

namespace X86.Pilot.Coarsen

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.PushKit
  X86.Pilot.PushLoopKit
open X86.Pilot.CoarsenWalks X86.Code.F.Gkr_coarsen_2f593fe4

@[expose] public section

/-- Range `j`'s start and end. -/
def sv (m : MachineData) (j : Nat) : BitVec 64 := word m.dmem (rj m j)
def ev (m : MachineData) (j : Nat) : BitVec 64 := word m.dmem (rj m j + BitVec.ofNat 64 8)

theorem elem_j (m : MachineData) (j : Nat) : elem m.dmem (srcOf m) 2 j = [sv m j, ev m j] := by
  rw [PushSiteKit.elem2]; rfl

theorem crs_j (m : MachineData) (j : Nat) : crs (byOf m) (elem m.dmem (srcOf m) 2 j) =
    if cdiv (sv m j).toNat (byOf m) < (ev m j).toNat / byOf m then
      [[BitVec.ofNat 64 (cdiv (sv m j).toNat (byOf m)), BitVec.ofNat 64 ((ev m j).toNat / byOf m)]] else [] := by
  rw [elem_j]; rfl

theorem add16 (s : BitVec 64) (j : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 16) (s + BitVec.ofNat 64 (16 * j)) = s + BitVec.ofNat 64 (16 * (j + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 16), BitVec.add_assoc]

theorem hhv (m : MachineData) (o : Nat) : hv m + BitVec.ofNat 64 o = B m + BitVec.ofNat 64 (16 + o) := by
  unfold hv; rw [BitVec.add_assoc, ← BitVec.ofNat_add]


variable [AllocModel]

variable [XHostV]

/-- The head environment's reads: the range's words, `by`. -/
theorem vals {k : Nat} {m : MachineData} (hpre : Pre m) {j : Nat} {st : MachineState} (hH : H k m j st) :
    (EH k m st.data j).load 1 0 8 = sv m j ∧ (EH k m st.data j).load 1 8 8 = ev m j ∧
      ((EH k m st.data j).regs .r14).toNat = byOf m := by
  have hM := hH.mem
  have hj := hH.lt
  have hn : nOf m ≠ 0 := by omega
  have rM : Mapped st.data.dmem (rj m j) 16 := (hpre.sM.shift (o := 16 * j) (n' := 16) (by omega)).of_kept hM.kept
  refine ⟨?_, ?_, by show (reg st.data .r14).toNat = _; rw [hH.r14]; rfl⟩
  · rw [load_eq (r := 1) rfl rM (by decide), add_ofNat_zero]
    exact src_word hpre hn hM (o := 16 * j) (by omega)
  · rw [load_eq (r := 1) rfl rM (by decide)]
    unfold ev rj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact src_word hpre hn hM (o := 16 * j + 8) (by omega)

/-- The loop's end test. -/
theorem c1_eval {k : Nat} {m : MachineData} (hpre : Pre m) {j : Nat} {st : MachineState} (hH : H k m j st) :
    (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 16) (.reg .r15)) (.reg .r12))).eval (EH k m st.data j) =
      !decide (j + 1 = nOf m) := by
  have hj := hH.lt
  have sN := hpre.sN
  unfold NoWrap at sN
  show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .r15)) (reg st.data .r12)) = _
  have h63 := hpre.n63
  rw [hH.r15, hH.r12, add16]
  simp only [CmpOp.apply, low_W64]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.add_right_inj]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  · intro h
    rw [h]

/-- The push test: the coarse range nonempty. -/
theorem c2_eval {k : Nat} {m : MachineData} (hpre : Pre m) {j : Nat} {st : MachineState} (hH : H k m j st) :
    (SBool.not (.cmp .ult .W64 cS eS)).eval (EH k m st.data j) =
      !decide (cdiv (sv m j).toNat (byOf m) < (ev m j).toNat / byOf m) := by
  obtain ⟨h1, h2, hb⟩ := vals hpre hH
  show (!CmpOp.apply .ult .W64 (cS.eval (EH k m st.data j)) (eS.eval (EH k m st.data j))) = _
  rw [cS_eval _ hpre.b0 hb h1, eS_eval _ hb h2, ultN, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (cdiv_lt (sv m j).isLt hpre.b0),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (ev m j).isLt)]

/-- The full test. -/
theorem c3_eval {k : Nat} {m : MachineData} (hpre : Pre m) {j : Nat} {st : MachineState} (hH : H k m j st) :
    (SBool.not (.cmp .eq .W64 (.reg .r13) (.load 0 16 8))).eval (EH k m st.data j) =
      !decide (lenAt st.data.dmem (hv m) = nOf m) := by
  obtain ⟨hBm, -⟩ := B_ok hpre hH.mem.kept
  have hL := hH.mem.len_le
  have hj := hH.lt
  have h63 := hpre.n63
  show (!CmpOp.apply .eq .W64 (reg st.data .r13) ((EH k m st.data j).load 0 16 8)) = _
  rw [hH.r13, load_eq (r := 0) rfl hBm (by decide), eqN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have : (word st.data.dmem (B m + BitVec.ofNat 64 16)).toNat = nOf m := hH.mem.cap
  rw [this]

/-- **No push, the loop on**. -/
theorem noPushHead {k : Nat} {m : MachineData} (hpre : Pre m) {j : Nat} {st st' : MachineState} (hH : H k m j st)
    (hm' : Match (EH k m st.data j) wD2.S0 st'.data) (hpc' : st'.pc = Host.addrOf (k + 29)) (h1 : j + 1 ≠ nOf m)
    (h2 : crs (byOf m) (elem m.dmem (srcOf m) 2 j) = []) : H k m (j + 1) st' := by
  obtain ⟨hwf, -⟩ := EH_ok hpre hH
  have hj := hH.lt
  ok_split wD2_ok with d0sp d0r15 d0kp d0mem d1ret d1ww d2sp d2r15 d2bx d2r13 d2kp d2push d2ww d2rg d3ret d3push
    d3ww
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf d0mem
  have hM := hH.mem
  refine ⟨hpc', by omega, (reg_of hm' d0sp).trans (eval_ptr rfl 8), ?_, (reg_all hm' d0kp (q := .r12) (by simp)).trans
    hH.r12, (reg_all hm' d0kp (q := .r14) (by simp)).trans hH.r14,
    (reg_all hm' d0kp (q := .r13) (by simp)).trans (by rw [hd]; exact hH.r13),
    (reg_all hm' d0kp (q := .rcx) (by simp)).trans (by rw [hd]; exact hH.rcx), by rw [hd]; exact hH.words,
    hm'.df.trans hH.df, ?_⟩
  · refine (reg_of hm' d0r15).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .r15) = _
    rw [hH.r15, add16]
  · rw [hd]
    exact ⟨hM.vr, hM.cap, by rw [hM.els, pre_succ, h2, List.append_nil], hM.fr⟩

/-- **A push, the loop on**. -/
theorem pushHead {k : Nat} {m : MachineData} (hpre : Pre m) {j : Nat} {st st' : MachineState} (hH : H k m j st)
    (hm' : Match (EH k m st.data j) wD2.S2 st'.data) (hpc' : st'.pc = Host.addrOf (k + 29)) (h1 : j + 1 ≠ nOf m)
    (h2 : cdiv (sv m j).toNat (byOf m) < (ev m j).toNat / byOf m) : H k m (j + 1) st' := by
  obtain ⟨hwf, -⟩ := EH_ok hpre hH
  have hj := hH.lt
  have hM := hH.mem
  have hL := hM.len_le
  have h63 := hpre.n63
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := B_ok hpre hM.kept
  have hBn' := hBn
  unfold NoWrap at hBn'
  obtain ⟨slM, slN, hs, hpN, hr⟩ := sl_ok hM hj
  have hc : capAt st.data.dmem (hv m) ≠ 0 := by omega
  have hcB := cur_apart hM hc (a := B m) (n := 104) (by decide) (mapped_sub (wMap hpre) (wNw hpre) (by omega)
    (by omega))
  unfold Apart at hcB
  obtain ⟨l1, l2, hb⟩ := vals hpre hH
  ok_split wD2_ok with d0sp d0r15 d0kp d0mem d1ret d1ww d2sp d2r15 d2bx d2r13 d2kp d2push d2ww d2rg d3ret d3push
    d3ww
  simp only [pushOk, Bool.and_eq_true, beq_iff_eq] at d2push
  obtain ⟨⟨p32, p30⟩, p38⟩ := d2push
  have hk : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  have hvn := hv_nat hpre
  have hf : SameOutside st.data.dmem st'.data.dmem fun q => InRange (hv m + BitVec.ofNat 64 16) 8 q ∨
      InRange (sl st.data.dmem m) 16 q ∨ False := by
    refine (hm'.sameOutside_within hwf d2ww).mono fun a ⟨p, hp, b, sz, hb', q1, q2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      simp only at q1 q2
      refine .inl ?_
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
    · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      simp only at q1 q2
      refine .inr (.inl ?_)
      rw [inRange_iff slN]
      omega
  have hw0 : ∀ o, o + 8 ≤ 104 → word st'.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym wD2.S2.mem 0 o 8).eval (EH k m st.data j) :=
    fun o ho => hm'.word hwf (r := 0) (sz := 104) (by rw [d2rg]; rfl) rfl ho
  have hw3 : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (sl st.data.dmem m + BitVec.ofNat 64 o) =
      (loadSym wD2.S2.mem 3 o 8).eval (EH k m st.data j) :=
    fun o ho => hm'.word hwf (r := 3) (sz := 16) (by rw [d2rg]; rfl) rfl ho
  have hlen : lenAt st'.data.dmem (hv m) = lenAt st.data.dmem (hv m) + 1 := by
    unfold lenAt
    rw [hhv, hw0 32 (by decide), p32]
    show (BinOp.apply .add .W64 (reg st.data .r13) (BitVec.ofNat 64 1)).toNat = _
    rw [hH.r13, addN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ← hhv]
    rfl
  have hel : elem st'.data.dmem (ptrAt st.data.dmem (hv m)) 2 (lenAt st.data.dmem (hv m)) =
      [BitVec.ofNat 64 (cdiv (sv m j).toNat (byOf m)), BitVec.ofNat 64 ((ev m j).toNat / byOf m)] := by
    rw [PushSiteKit.elem2, show ptrAt st.data.dmem (hv m) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (hv m)) =
      sl st.data.dmem m from rfl]
    have e0 := hw3 0 (by decide)
    rw [add_ofNat_zero, p30, cS_eval _ hpre.b0 hb l1] at e0
    rw [e0, hw3 8 (by decide), p38, eS_eval _ hb l2]
  have hx : crs (byOf m) (elem m.dmem (srcOf m) 2 j) =
      [[BitVec.ofNat 64 (cdiv (sv m j).toNat (byOf m)), BitVec.ofNat 64 ((ev m j).toNat / byOf m)]] := by
    rw [crs_j]; simp only [h2, ↓reduceIte]
  obtain ⟨hvr, hcap, hels, hfr, hc0, hp⟩ := hM.store hpre hj (Z := fun _ => False) (fun _ h => h.elim) hf hk hlen hel hx
  refine ⟨hpc', by omega, (reg_of hm' d2sp).trans (eval_ptr rfl 8), ?_, (reg_all hm' d2kp (q := .r12) (by simp)).trans
    hH.r12, (reg_all hm' d2kp (q := .r14) (by simp)).trans hH.r14, ?_,
    (reg_all hm' d2kp (q := .rcx) (by simp)).trans (by rw [hp]; exact hH.rcx),
    ws_keep hH.words hf fun o o1 o2 hq => ?_, hm'.df.trans hH.df, ⟨hvr, hcap, hels, hfr.mono fun q hq => ?_⟩⟩
  · refine (reg_of hm' d2r15).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .r15) = _
    rw [hH.r15, add16]
  · refine (reg_of hm' d2r13).trans ?_
    show BinOp.apply .add .W64 (reg st.data .r13) (BitVec.ofNat 64 1) = _
    rw [hH.r13, addN, hlen]
  · have e : (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := toNat_add_ofNat _ _ (by omega)
    rcases hq with hq | hq | hq
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega), e] at hq
      omega
    · rw [inRange_iff slN, hs, e] at hq
      omega
    · exact hq
  · rcases hq with hq | hq
    · exact hq
    · exact hq.elim

end

end X86.Pilot.Coarsen
