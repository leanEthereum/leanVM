module

public import X86.Pilot.SpecExtendFin
public meta import X86.Sym

/-!
# `Vec<u8>::spec_extend` from a slice: from `.LSpec_extend_0f894c1a_4`

`At17`: the machine at the copy's block (`n ≠ 0`, room made), reached from the entry or from `grow_amortized`'s
return. `fromAt17`: the walk to `memcpy`'s call (`wM`), then `fromMc`. Also the branch conditions as numbers.
-/

namespace X86.Pilot.SpecExtend

open X86.Sym X86.Code.F.Spec_extend_0f894c1a X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit

@[expose] public section

theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := BitVec.eq_of_toNat_eq (by simp)

theorem nS_eval [Labels] {m : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} :
    nS.eval (Env.ofMachine m R vars ret) = nB m := by
  show BinOp.apply .sub .W64 (reg m .rdx) (reg m .rsi) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rfl

theorem eq_eval [Labels] {m : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {b : Bool} (h : (SBool.cmp .eq .W64 (.reg .rdx) (.reg .rsi)).eval (Env.ofMachine m R vars ret) = b) :
    b = true ↔ nOf m = 0 := by
  rw [← h]
  show (CmpOp.apply .eq .W64 (reg m .rdx) (reg m .rsi)) = true ↔ _
  simp only [CmpOp.apply, low_W64, beq_iff_eq]
  unfold nOf nB
  constructor
  · intro e; rw [e, BitVec.sub_self]; rfl
  · intro e
    have : reg m .rdx - reg m .rsi = 0 := BitVec.eq_of_toNat_eq e
    rw [← BitVec.sub_add_cancel (reg m .rdx) (reg m .rsi), this]
    simp

section
variable [AllocModel]

theorem grC_eval [Labels] {m : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} (h : Pre m) (hR : R[1]? = some (selfOf m, 24)) {b : Bool}
    (hb : grC.eval (Env.ofMachine m R vars ret) = b) : b = true ↔ capOf m - lenOf m < nOf m := by
  have h0 := load_eq (m := m) (vars := vars) (ret := ret) (r := 1) (off := 0) hR h.hdr.sMap (by decide)
  have h16 := load_eq (m := m) (vars := vars) (ret := ret) (r := 1) (off := 16) hR h.hdr.sMap (by decide)
  rw [BitVec.add_zero] at h0
  rw [← hb]
  show (!(CmpOp.apply .ult .W64 (nS.eval (Env.ofMachine m R vars ret)) (dS.eval (Env.ofMachine m R vars ret))) &&
    !(CmpOp.apply .eq .W64 (nS.eval (Env.ofMachine m R vars ret)) (dS.eval (Env.ofMachine m R vars ret)))) = true ↔ _
  simp only [CmpOp.apply, low_W64]
  rw [FinishGrow.gt_iff, nS_eval]
  show decide ((BinOp.apply .sub .W64 ((Env.ofMachine m R vars ret).load 1 0 8)
    ((Env.ofMachine m R vars ret).load 1 16 8)).toNat < (nB m).toNat) = true ↔ _
  rw [h0, h16]
  simp only [BinOp.apply, low_W64, ext_W64, decide_eq_true_eq]
  have hle := h.hdr.lenle
  unfold lenW capW at hle
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  rfl

/-- The buffer's numbers after room is made for `n ≠ 0`. -/
theorem roomGeo {m : MachineData} (h : Pre m) {d : DataMem} (hr : Room 1 (nOf m) m.dmem d (selfOf m))
    (hn : nOf m ≠ 0) : McGeo m d := by
  have hr' := hr.room
  have hc : capW d (selfOf m) ≠ 0 := by intro h0; rw [h0] at hr'; omega
  obtain ⟨-, hnw, hmp, hg, -⟩ := hr.buf hc
  have hpos : 0 < capW d (selfOf m) * 1 := by omega
  refine ⟨by omega, by unfold lenOf; omega, hnw, hmp, hg,
    hr.apart h.bMap h.bNw (by omega) hpos (not_old h h.bNw h.bO),
    hr.apart h.wMap h.wNw (by omega) hpos (win_not_old h (Nat.le_refl _) (Nat.le_refl _)),
    hr.apart h.hdr.sMap h.hdr.sNw (by omega) hpos (not_old h h.hdr.sNw fun hc => ?_)⟩
  obtain ⟨-, -, -, -, -, -, hap⟩ := h.hdr.own hc
  exact hap.symm

/-- The frame and the header data memory at a later point. -/
theorem fsMapped {m : MachineData} (h : Pre m) {d : DataMem}
    (hd : ∀ q, ¬Old m q → (m.dmem.get? q).isSome → (d.get? q).isSome) :
    Mapped d (F m) 56 ∧ Mapped d (selfOf m) 24 := by
  obtain ⟨hZ, hW, hF, hE, hsp⟩ := fz h
  have hFW1 : (WS m).toNat ≤ (F m).toNat := by omega
  have hFW2 : (F m).toNat + 56 ≤ (WS m).toNat + (stack + 256) := by omega
  refine ⟨fun i hi => hd _ (win_not_old h hFW1 hFW2 i hi) (mapped_sub h.wMap h.wNw hFW1 hFW2 i hi),
    fun i hi => hd _ (not_old h h.hdr.sNw (fun hc => ?_) i hi) (h.hdr.sMap i hi)⟩
  obtain ⟨-, -, -, -, -, -, hap⟩ := h.hdr.own hc
  exact hap.symm

variable [XHostV]

/-- At `.LSpec_extend_0f894c1a_4`: `n ≠ 0`, room made. -/
structure At17 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 17)
  n0 : nOf m ≠ 0
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = selfOf m
  r12 : reg st.data .r12 = word m.dmem (selfOf m + BitVec.ofNat 64 16)
  r14 : reg st.data .r14 = nB m
  r15 : reg st.data .r15 = srcOf m
  rbp : reg st.data .rbp = reg m .rbp
  r13 : reg st.data .r13 = reg m .r13
  room : Room 1 (nOf m) m.dmem st.data.dmem (selfOf m)
  len : word st.data.dmem (selfOf m + BitVec.ofNat 64 16) = word m.dmem (selfOf m + BitVec.ofNat 64 16)
  frame : SameOutside m.dmem st.data.dmem (Chg m st.data.dmem)
  words : WordsAt st.data.dmem (F m) (ws m)
  data : ∀ q, ¬Old m q → (m.dmem.get? q).isSome → (st.data.dmem.get? q).isSome
  df : st.data.df = false

/-- **From `.LSpec_extend_0f894c1a_4`** to the return. -/
theorem fromAt17 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (h : Pre m) (st : MachineState) (hA : At17 k m st) :
    Eventually (stepX) (Ret m) st := by
  obtain ⟨hZ, hW, hF, hE, hsp⟩ := fz h
  have g := roomGeo h hA.room hA.n0
  obtain ⟨hFm, hSm⟩ := fsMapped h hA.data
  have hFW1 : (WS m).toNat ≤ (F m).toNat := by omega
  have hFW2 : (F m).toNat + 56 ≤ (WS m).toNat + (stack + 256) := by omega
  have hFn : NoWrap (F m) 56 := nw_in h.wNw hFW2
  have aFS : Apart (F m) 56 (selfOf m) 24 := apart_in h.hdr.sW.symm hFW1 hFW2
  let EM := Env.ofMachine st.data [(F m, 56), (selfOf m, 24)] (fun _ => 0) (Host.addrOf (k + 23)).toBitVec
  have hwf : EM.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hSm, h.hdr.sNw⟩, trivial⟩ (List.pairwise_pair.mpr aFS)
  have hm : Match EM SB st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 8).symm, hA.rbx.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wM_ok with hdi hsi hdx hspM hbx h12 h14 h15 hkk hww hrg
  refine walk_then hp wM hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => fromMc hp hmc h st1 ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m) 8) := by
    have h' := hm1.sameOutside_range hwf hww (r := 0) (sz := 56) (lo := 0) (hi := 8) rfl (hFn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have sN := h.hdr.sNw
  have sW := h.hdr.sW
  have pW := g.pW
  have pN := g.pNw
  unfold NoWrap at sN pN
  unfold Apart at sW pW
  have hsx : ∀ i < 24, ¬InRange (F m) 8 (selfOf m + BitVec.ofNat 64 i) := fun i hi hx => by
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx; omega
  have hp1 : ptrW st1.data.dmem (selfOf m) = ptrW st.data.dmem (selfOf m) := by
    unfold ptrW
    refine hf1.word fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hsx _ (by omega)
  have hc1 : capW st1.data.dmem (selfOf m) = capW st.data.dmem (selfOf m) := by
    unfold capW; rw [hf1.word fun j hj => hsx j (by omega)]
  have hl1 : word st1.data.dmem (selfOf m + BitVec.ofNat 64 16) = word m.dmem (selfOf m + BitVec.ofNat 64 16) := by
    rw [hf1.word fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hsx _ (by omega)]
    exact hA.len
  have hreg : ∀ q s, wM.S0.reg q = some s → reg st1.data q = s.eval EM := fun q s hq => hm1.regs q s hq
  refine ⟨hpc1.1, hpc1.2, hA.n0, (hreg _ _ hspM).trans (ptr0 rfl), ?_,
    (hreg _ _ hsi).trans hA.r15, (hreg _ _ hdx).trans hA.r14,
    (hreg _ _ hbx).trans (ptr0 rfl), (hreg _ _ h12).trans hA.r12,
    (hreg _ _ h14).trans hA.r14,
    (hreg _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk .rbp (by simp [kept2])))).trans hA.rbp,
    (hreg _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk .r13 (by simp [kept2])))).trans hA.r13, ?_, hl1, ?_,
    hA.words.keep hf1 fun p hp i hi hx => ?_, fun q hq hs => hk1 _ (hA.data q hq hs), ?_⟩
  · rw [hreg _ _ hdi, hp1]
    show reg st.data .r12 + EM.load 1 8 8 = _
    rw [load_eq (r := 1) rfl hSm (by decide), hA.r12, BitVec.add_comm]
    unfold ptrW lenOf lenW
    rw [ofNat_toNat64]
  · refine hA.room.post hf1 hk1 (fun i hi => hsx i (by omega)) (fun i hi hx => ?_) (fun i hi hx => ?_)
    · have : i < capW st.data.dmem (selfOf m) * 1 := by have := g.le; unfold lenOf at this; omega
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx; omega
    · have wG := h.wG
      have b0 := base_nw (self := ‹AllocModel›)
      unfold Apart at wG
      unfold NoWrap at b0
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx; omega
  · refine (hA.frame.trans hf1).mono fun q hq => ?_
    unfold Chg at hq ⊢
    rw [hp1, hc1]
    rcases hq with hq | hq
    · exact hq
    · refine .inr (.inr (.inr (.inr ?_)))
      rw [inRange_iff (by omega)] at hq
      rw [inRange_iff (h.wNw.mono (Nat.add_le_add_left (by decide) _))]
      omega
  · obtain ⟨h1, h2⟩ := fw hp
    have e1 : (F m + BitVec.ofNat 64 p.1).toNat = (F m).toNat + p.1 := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), e1] at hx
    omega
  · rw [hm1.df]
    exact hA.df

end

end

end X86.Pilot.SpecExtend
