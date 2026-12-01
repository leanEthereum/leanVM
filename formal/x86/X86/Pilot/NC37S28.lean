module

public import X86.Pilot.NC37Alloc

/-!
# `induce_basis`' tables task: from the query head to `what`'s block

`w28` from the head: the bounds check `i < queries.len()` and `log_msg_cols < 64` (both excluded by `Pre`),
`queries[i]` into R14, then `__rust_alloc(8 (mu + 1), 8)`; `toAlloc` ends back from it (`C40`).
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.New_call_ccde8afd X86.Pilot.NC37Walks

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **Query `i`'s `what` block**: from the head to `__rust_alloc`'s return. -/
theorem toAlloc {k : Nat} (hp : Placed code k)
    (hal : Spec (Labels.label allocL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre m)
    {i : Nat} (st : MachineState) (hH : H28 k m i st) : Eventually (stepX) (C40 k m i) st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hk := hH.bs.cf.kept
  have h1 := hH.si
  have h2 := hH.ie
  have hq := hpre.eq
  have hm64 := hpre.mu64
  have hiL : i < 2 ^ 64 := Nat.lt_trans h2 (reg m .rdx).isLt
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  have qn := hpre.qR.nw
  unfold NoWrap at qn
  have eq8 : (qP m + BitVec.ofNat 64 (8 * i)).toNat = (qP m).toNat + 8 * i :=
    toNat_add_ofNat _ _ (by omega_only [qn, h2])
  have qM : Mapped st.data.dmem (qP m + BitVec.ofNat 64 (8 * i)) 8 :=
    (hpre.qR.map.shift (by omega_only [h2])).of_kept hk
  have qN : NoWrap (qP m + BitVec.ofNat 64 (8 * i)) 8 := NoWrap.shift hpre.qR.nw (by omega_only [h2]) (by decide)
  have muM : Mapped st.data.dmem (muP m) 8 := hpre.muR.map.of_kept hk
  let E := Env.ofMachine st.data [(B m, 384), (muP m, 8), (qP m + BitVec.ofNat 64 (8 * i), 8)]
    (fun _ => 0) (Host.addrOf (k + 40)).toBitVec
  have hwf : E.WF := by
    have a1 := hpre.muR.w
    have a2 := hpre.qR.w
    have a3 := hpre.mq
    unfold Apart at a1 a2 a3
    rw [g1] at a1 a2
    env_with [⟨hFm, hFn⟩, ⟨muM, hpre.muR.nw⟩, ⟨qM, qN⟩] [g0, g2, g3, eq8, a1, a2, a3, h2]
  have hmuW : word st.data.dmem (muP m) = BitVec.ofNat 64 (mu m) := by
    have h : word st.data.dmem (muP m) = word m.dmem (muP m) := by
      have := ro_word hpre (Nat.le_of_lt h2) hH.bs.fr hpre.muR (o := 0) (by decide)
      simpa only [add_ofNat_zero] using this
    rw [h]
    unfold mu
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hld1 : E.load 1 0 8 = BitVec.ofNat 64 (mu m) := by
    rw [load_eq (r := 1) rfl muM (by decide), BitVec.add_zero]
    exact hmuW
  have hld2 : E.load 2 0 8 = qv m i := by
    rw [load_eq (r := 2) rfl qM (by decide), BitVec.add_zero]
    exact ro_word hpre (Nat.le_of_lt h2) hH.bs.fr hpre.qR (by omega_only [h2])
  have hal0 : (E.base 0).toNat % 2 ^ 4 = 0 := by
    rw [Env.base_eq (b := B m) (n := 384) rfl, g2]
    have := hpre.al
    omega_only [this, g0]
  have h0 : Match E (init [384, 8, 8] [(.r12, .ptr 0 288), (.rsp, .ptr 0 16)]) st.data := match_ofMachine
    ⟨rfl, rfl, rfl, trivial⟩
    ⟨hH.r12.trans (eval_ptr rfl 288).symm, hH.rsp.trans (eval_ptr rfl 16).symm, trivial⟩
    trivial trivial trivial
  have hm : Match E S28 st.data := by
    refine ((h0.withAlign hal0).withAlias ?_).withAlias ?_
    · show E.load 0 40 8 = _
      rw [Env.base_eq (b := muP m) (n := 8) rfl, BitVec.ofInt_ofNat, BitVec.add_zero,
        load_eq (r := 0) rfl hFm (by decide)]
      exact hH.bs.fw (40, muP m) (by simp [fw])
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rcx)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 8)) = _
      rw [Env.base_eq (b := qP m + BitVec.ofNat 64 (8 * i)) (n := 8) rfl, BitVec.ofInt_ofNat, BitVec.add_zero,
        show st.data.regs.get64 .rcx = qP m from hH.rcx,
        show st.data.regs.get64 .rsi = BitVec.ofNat 64 i from hH.rsi, mulN]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [Nat.mul_comm]
  refine walk_then hp w28 hwf ?_ hH.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  refine ⟨fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_⟩
  · exfalso
    have h : CmpOp.apply .eq .W64 (E.regs .rsi) (E.regs .rbx) = true := hl.2.1.1
    rw [show E.regs .rsi = BitVec.ofNat 64 i from hH.rsi, show E.regs .rbx = cw m 16 from hH.rbx, eqN,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiL, decide_eq_true_eq] at h
    unfold nQ at hq
    omega
  · exfalso
    have h : (SBool.not (.cmp .ult .W64 (.load 1 0 8) (.lit 64))).eval E = true := hl.2.1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, hld1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show mu m < 2 ^ 64 by omega_only [hm64])] at h
    revert h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    intro h
    have h64 : (64 : Nat) % 2 ^ Width.W64.bits = 64 := by decide
    omega
  have hm1 : Match E w28.S2 st1.data := hl.1
  have hpc1 := hl.2.2
  ok_split w28_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) 8) := by
    have h := hm1.sameOutside_range hwf o23 (r := 0) (sz := 384) (lo := 8) (hi := 16) rfl (hFn.mono (by decide))
      (by decide)
    exact h
  have hcf1 : CallFrame m (B m) (ws m) st1.data :=
    CallFrame.walk hH.bs.cf hm1 hwf o23 (r := 0) (sz := 384) rfl (by simp [wordsAvoid, ws]) (by simp)
  have hbs1 : Bs m i st1.data :=
    hH.bs.frame hpre (Nat.le_of_lt h2) hcf1 hk1 (by decide) hf1 fun p hp => .inl (by have := (fw_le p hp).1; omega)
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (hm1.regs .rsp _ o18).trans (eval_ptr rfl 8)
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 8 := hm1.regs .rsi _ o16
  have hdi1 : reg st1.data .rdi = BitVec.ofNat 64 (8 * (mu m + 1)) := by
    refine (hm1.regs .rdi _ o17).trans ?_
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E.load 1 0 8) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 8) = _
    rw [hld1, mulN, addN]
    congr 1
    omega
  have hdf1 : st1.data.df = false := hm1.df.trans (hH.bs.cf.df.trans hpre.stk.df)
  have hP := preAlloc hpre hcf1.kept hsp1 hdf1 hsi1
  have hsz : RustAlloc.sizeOf st1.data = 8 * (mu m + 1) := by
    unfold RustAlloc.sizeOf
    rw [hdi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hm64])]
  refine CallFrame.step hcf1 hpc1 hal hP (X := fun q => st1.data.dmem.get? q = none ∨ InRange base size q ∨
    InRange (RustAlloc.W st1.data) (stack + 32) q) (fun d' hq => ?_) (fun p hp j hj hx => ?_)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
    obtain ⟨hF, -, -, hfr⟩ := hok h0
    refine ⟨hfr.mono fun q h => ?_, hsv⟩
    rcases h with h | h | h
    · obtain ⟨j, hj, rfl⟩ := in_rep h
      exact .inl (hF.2.1 j hj)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · have hpl := ws_le p hp
    have hin := fb_in hpre (p := p.1) (j := j) (by omega)
    obtain ⟨fm1, -⟩ := frame_ok hpre hcf1.kept
    rcases hx with h | h | h
    · have := mapped_at fm1 hin
      rw [h] at this
      exact absurd this (by decide)
    · exact not_both (apartRG hpre) hFn base_nw hin h
    · have e := allocW_nat hpre hsp1
      have e2 : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + (p.1 + j) := by
        rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega_only [g0, g2, g3, hpl.2, hj])]
      rw [inRange_iff (show NoWrap (RustAlloc.W st1.data) (stack + 32) by
        unfold NoWrap; rw [e]; omega_only [g0, g3]), e, e2, g2] at h
      omega_only [h, g0, hpl.1]
  · obtain ⟨hbs2, hblk, hbk, hap⟩ := afterAlloc hpre hbs1 (Nat.le_of_lt h2) hsp1 hcf2 hq (by rw [hsz]; omega)
    rw [hsz] at hblk hap
    have hcs : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := hcs2
    refine ⟨hpc2, ⟨h1, h2, hbs2, by rw [hsp2, hsp1, BitVec.add_assoc]; rfl,
      (hcs .r12 rfl).trans ((hm1.regs .r12 _ o19).trans (eval_ptr rfl 288)), hblk, fun i' h1' h2' x hx => ?_⟩,
      (hcs .rbx rfl).trans ((hm1.regs .rbx _ o15).trans hH.rsi),
      (hcs .r14 rfl).trans ((hm1.regs .r14 _ o20).trans hld2),
      (hcs .r15 rfl).trans ((hm1.regs .r15 _ o21).trans hld1)⟩
    rw [hbk i' h1' h2'] at hx
    have hs := hbs1.done.slot i' h1' h2'
    simp only [bk, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hap hs.lblk.map hs.lblk.nw (by have := hs.lcap; have := L8_ge m; omega)
    · exact hap hs.hblk.map hs.hblk.nw (by have := nH_pos m; omega)

end

end

end X86.Pilot.NC37Model
