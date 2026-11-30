module

public import X86.Pilot.FoldDispPro

/-!
# `Lanes::fold`: the length read to the join

`w31` reads `len` (the variant's index `RCX < 2`), computes `stride` and the size, and goes to the join (a zero size,
the dangling 8), to `__rust_alloc` (`allocPath`, then `w56` to the join) or to the capacity trap the precondition
excludes (`toJoin`).
-/

namespace X86.Pilot.FoldDisp

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldDispWalks X86.Pilot.FoldDispVal
open X86.Pilot.TransposeProg (nat_mask shlK shrK ofNatT gtF fresh_none)
open X86.Code.F.Fold

@[expose] public section

section
variable [AllocModel] [XHost]

/-- The environment of `w31`. -/
abbrev E31 (m : MachineData) (st : MachineState) (r : BitVec 64) : Env :=
  Env.ofMachine st.data [(B m, 384), (selfE m, 40)] (fun _ => 0) r

/-- The values `w31` computes, at the length read. -/
structure V31 (m : MachineData) (st : MachineState) (r : BitVec 64) : Prop where
  vln : lnS.eval (E31 m st r) = BitVec.ofNat 64 (ln m)
  vstr : strS.eval (E31 m st r) = BitVec.ofNat 64 (strd m)
  vtot : totS.eval (E31 m st r) = BitVec.ofNat 64 (tot m)
  vby : byS.eval (E31 m st r) = BitVec.ofNat 64 (16 * tot m)
  vch : chS.eval (E31 m st r) = BitVec.ofNat 64 (chunks m)

theorem v31 {D k : Nat} {m : MachineData} (h : Pre D m) {st : MachineState} (hA : At31 D k m st) (r : BitVec 64) :
    V31 m st r := by
  have hN := nums h
  have tb := hN.tb
  have ct := hN.ct
  have lnb := hN.lnb
  have hK := hA.f.mono fun _ hq ↦ rK h hq
  have htg : tg m ≤ 1 := by unfold tg; split <;> omega
  have hl : lnS.eval (E31 m st r) = BitVec.ofNat 64 (ln m) := by
    show (E31 m st r).load 1 (24 + (BinOp.apply .mul .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 8)).toNat) 8 = _
    rw [show st.data.regs.get64 .rcx = _ from hA.rcx, mulN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      load_eq (r := 1) rfl (h.lMap.of_kept hA.cfF.kept) (by omega), keepK h hK h.lW h.lNw (by omega)]
    unfold ln tg
    split
    · exact ofNatT _
    · exact ofNatT _
  have hs : strS.eval (E31 m st r) = BitVec.ofNat 64 (strd m) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .and .W64 (lnS.eval _)
      (BitVec.ofNat 64 18446744073709551608)) = _
    rw [hl]
    have ha : BinOp.apply .and .W64 (BitVec.ofNat 64 (ln m)) (BitVec.ofNat 64 18446744073709551608) =
        BitVec.ofNat 64 (8 * (ln m / 8)) := by
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [and_mask _ (k := 3) (by decide) (by decide), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show ln m < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 8 * (ln m / 8) < 2 ^ 64 by omega)]
    rw [ha, addN]
    unfold strd
    congr 1
    omega
  have ht : totS.eval (E31 m st r) = BitVec.ofNat 64 (tot m) := by
    show BinOp.apply .mul .W64 (strS.eval _) (st.data.regs.get64 .rax) = _
    rw [hs, show st.data.regs.get64 .rax = _ from hA.rax, mulN]
    rfl
  refine ⟨hl, hs, ht, ?_, ?_⟩
  · show BinOp.apply .shl .W64 (totS.eval _) (BitVec.ofNat 64 4) = _
    rw [ht, shlK _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  · show BinOp.apply .shr .W64 (totS.eval _) (BitVec.ofNat 64 3) = _
    rw [ht, shrK _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl

/-- The registry is apart from the stack: its liveness kept by stack writes. -/
theorem lvK {D : Nat} {m : MachineData} (h : Pre D m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (K D m) (Z D))) : ∀ q, live d q = live m.dmem q :=
  live_eq hf fun i hi hx ↦ by
    have hg := h.wG
    have hw := h.wNw
    have bg := base_nw (self := ‹AllocModel›)
    unfold Apart at hg
    unfold NoWrap at hw bg
    have := (inRange_iff (x := K D m) (n := Z D) (by omega)).mp hx
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega


theorem rB {D : Nat} {m : MachineData} (h : Pre D m) : R (fr m) m = B m + BitVec.ofNat 64 24 := by
  have hN := nums h
  have := hN.bHi
  have := hN.r8
  apply BitVec.eq_of_toNat_eq
  rw [rN h, toNat_add_ofNat _ _ (by omega)]

/-- `stride` and the frame's words at a leaf of `w31` whose writes miss them. -/
theorem cfB_of {D k : Nat} {m : MachineData} (h : Pre D m) {st : MachineState} (hA : At31 D k m st) {r : BitVec 64}
    {S : SState} {st' : MachineState} (hm : Match (E31 m st r) S st'.data) (hwf : (E31 m st r).WF)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hav : wordsAvoid (wsA m) 0 384 lim = true)
    (hl : lim.all (fun q ↦ q.1 == 0) = true) (h48 : loadSym S.mem 0 48 8 = strS) (hr : S.regions = [384, 40]) :
    CallFrame m (B m) (wsB m) st'.data := by
  have cA := hA.cfF.walk hm hwf hw (r := 0) (sz := 384) rfl hav fun q hq hne ↦ by
    have := List.all_eq_true.mp hl q hq
    simp only [beq_iff_eq] at this
    exact absurd this hne
  refine ⟨fun w hw' ↦ ?_, cA.df, cA.kept⟩
  rcases List.mem_cons.mp hw' with rfl | hw'
  · rw [hm.word hwf (r := 0) (o := 48) (sz := 384) (by rw [hr]; rfl) rfl (by decide), h48]
    exact (v31 h hA r).vstr
  · exact cA.words w hw'

/-- **`__rust_alloc(16 n_pairs stride, 8)`** (a nonzero size), the null test, to the join. -/
theorem allocPath {D k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (h : Pre D m)
    {st : MachineState} (hA : At31 D k m st) {st3 : MachineState}
    (hm3 : Match (E31 m st (Host.addrOf (k + 56)).toBitVec) w31.S1 st3.data)
    (hwf : (E31 m st (Host.addrOf (k + 56)).toBitVec).WF)
    (hpc3 : Stop.Ok (E31 m st (Host.addrOf (k + 56)).toBitVec) k st3 (.call raL 56)) (htot : tot m ≠ 0) :
    Eventually (stepX) (fun st ↦ ∃ p, At63 D k m p st) st3 := by
  have hN := nums h
  have tb := hN.tb
  have zR := hN.zR
  have kN := hN.kN
  have saN := hN.saN
  have bL := hN.bLo
  have bH := hN.bHi
  have frN := hN.frN
  have b32 := hN.b32
  unfold Z at zR kN
  have hV := v31 h hA (Host.addrOf (k + 56)).toBitVec
  obtain ⟨b0m, b0n, b0g, -, -, -, -, -, -⟩ := reg0 h
  obtain ⟨sm, sn, sg, -, -, -, -, -, -⟩ := regS h
  have b0nw := b0n
  have snw := sn
  unfold NoWrap at b0nw snw
  ok_split w31_ok with z_ax z_bx z_12 z_13 z_15 z_14 z_sp z_k z48 z_ww z_rg a_di a_si a_bx a_12 a_13 a_14 a_sp a_k
    a48 a_ww a_rg
  have hs := stk h
  have hsp3 : rspOf st3.data = R (fr m) m := (hm3.regs .rsp _ a_sp).trans ((eval_ptr rfl 24).trans (rB h).symm)
  have hk3 : Kept m.dmem st3.data.dmem := hA.cfF.kept.trans (hm3.kept hwf)
  have hb24 : (B m + BitVec.ofNat 64 24).toNat = (B m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have hww3 : SameOutside st.data.dmem st3.data.dmem (InRange (B m + BitVec.ofNat 64 24) 32) :=
    hm3.sameOutside_range hwf a_ww (r := 0) (sz := 384) (lo := 24) (hi := 56) rfl (b0n.mono (by decide))
      (by decide)
  have hf3 : SameOutside m.dmem st3.data.dmem (InRange (R (fr m) m) (fr m)) :=
    (hA.f.trans hww3).mono fun q hq ↦ hq.elim id fun hq ↦ inR h (Nat.le_of_eq hb24.symm) (by rw [hb24]; omega) hq
  have hal : RustAlloc.alignOf st3.data = 2 ^ (RustAlloc.alignOf st3.data).log2 := by
    unfold RustAlloc.alignOf
    rw [show reg st3.data .rsi = _ from hm3.regs .rsi _ a_si]
    show (BitVec.ofNat 64 8).toNat = 2 ^ (BitVec.ofNat 64 8).toNat.log2
    decide +kernel
  have hpre1 := rustAllocPre hs hsp3 hk3 (hm3.df.trans hA.cfF.df) hal
  have cB3 := cfB_of h hA hm3 hwf a_ww rfl rfl a48 a_rg
  have cS3 := cf_keep hA.cfS sn wsS_le hww3 (fun q hq hx ↦ by
    have := (inRange_iff (x := B m + BitVec.ofNat 64 24) (n := 32) (by rw [hb24]; omega)).mp hq
    have := (inRange_iff (x := SA m) (n := 56) snw).mp hx
    rw [hb24] at *
    omega) hm3.df (hm3.kept hwf)
  refine call_leaf hpc3 hra hpre1 fun st4 hpc4 hsp4 hq ↦ ?_
  obtain ⟨hp0, hF, -, hadd, hfr, hfr1, hsv⟩ := afterRustAlloc hs hsp3 hk3 hf3 hq
  have hdi : (reg st3.data .rdi).toNat = 16 * tot m := by
    rw [show reg st3.data .rdi = _ from hm3.regs .rdi _ a_di, hV.vby, BitVec.toNat_ofNat]
    omega
  rw [hdi] at hF hadd hfr hfr1
  have hWR : (WR (fr m) m).toNat = (rspOf m).toNat - (stack + 32 + fr m) := toNat_below (by omega)
  have hX : ∀ (b : BitVec 64) (n o j : Nat), Mapped m.dmem b n → NoWrap b n → Apart b n base size →
      (B m).toNat + 48 ≤ b.toNat + o → o + j < n → ¬ (InRange (reg st4.data .rax) (16 * tot m)
        (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨ InRange base size (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
        InRange (WR (fr m) m) (stack + 32) (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := by
    intro b n o j hbm hbn hbg h48 hoj hx
    have hbn' := hbn
    unfold NoWrap at hbn'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hbm _ hoj) hx
    · exact not_inRange_of_apart hbg hbn base_nw hoj hx
    · have hb : (b + BitVec.ofNat 64 (o + j)).toNat = b.toNat + (o + j) := toNat_add_ofNat _ _ (by omega)
      have := (inRange_iff (x := WR (fr m) m) (n := stack + 32) (by rw [hWR]; omega)).mp hx
      rw [hb, hWR] at this
      omega
  have cB4 : CallFrame m (B m) (wsB m) st4.data := cB3.call hsv hfr1 fun w hw j hj ↦
    hX (B m) 384 w.1 j b0m b0n b0g (by have := (wsB_le w hw).1; omega) (by have := (wsB_le w hw).2; omega)
  have cS4 : CallFrame m (SA m) (wsS m) st4.data := cS3.call hsv hfr1 fun w hw j hj ↦
    hX (SA m) 56 w.1 j sm sn sg (by omega) (by have := wsS_le w hw; omega)
  have hd4 : rspOf st4.data = B m + BitVec.ofNat 64 32 := by
    rw [hsp4, hsp3, rB h, BitVec.add_assoc]
    rfl
  let E4 := Env.ofMachine st4.data [(B m, 384)] (fun _ => 0) 0
  have hwf4 : E4.WF := Env.wf_of ⟨⟨b0m.of_kept cB4.kept, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm4 : Match E4 S56 st4.data := by
    have h0 : Match E4 (init [384] [(.rsp, .ptr 0 32)]) st4.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hd4.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := B m) (n := 384) rfl]; omega)
  ok_split w56_ok with e_15 e_sp e_k e_mem e_rg
  refine walk_then hp w56 hwf4 (by walk_ret) hpc4 hm4
    ⟨fun st5 ⟨_, hc, _⟩ ↦ ?_, fun st5 ⟨hm5, _, hpc5⟩ ↦ .done _ ?_, trivial⟩
  · exfalso
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st4.data .rax) (reg st4.data .rax))
      (BitVec.ofNat 64 0) = true := hc.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h1
    exact hp0 h1
  have hd : st5.data.dmem = st4.data.dmem := Match.dmem_eq hm5 hwf4 e_mem
  have hcs : ∀ q, calleeSaved q = true → reg st4.data q = reg st3.data q := hsv.1
  have k5 : ∀ q ∈ [Reg64.rax, .rbx, .r12, .r13, .r14, .rbp], reg st5.data q = reg st4.data q :=
    fun q hq ↦ keepR hm5 e_k hq
  have hcp : cp m = chunks m := by simp only [cp, htot, ↓reduceIte]
  refine ⟨reg st4.data .rax, hpc5, (hm5.regs .rsp _ e_sp).trans (eval_ptr rfl 32), k5 .rax (by simp),
    ((k5 .rbx (by simp)).trans (hcs .rbx rfl)).trans ((hm3.regs .rbx _ a_bx).trans hV.vln),
    ((k5 .r12 (by simp)).trans (hcs .r12 rfl)).trans ((hm3.regs .r12 _ a_12).trans hV.vch),
    ((k5 .r13 (by simp)).trans (hcs .r13 rfl)).trans ((hm3.regs .r13 _ a_13).trans hV.vtot),
    ((k5 .r14 (by simp)).trans (hcs .r14 rfl)).trans ((hm3.regs .r14 _ a_14).trans (ptr0 rfl)),
    ((hm5.regs .r15 _ e_15).trans (hcs .r12 rfl)).trans ((hm3.regs .r12 _ a_12).trans (hV.vch.trans (by rw [hcp]))),
    ((k5 .rbp (by simp)).trans (hcs .rbp rfl)).trans ((keepR hm3 a_k (by simp)).trans hA.rbp),
    ⟨fun w hw ↦ hd ▸ cS4.words w hw, hm5.df.trans cS4.df, hd ▸ cS4.kept⟩,
    ⟨fun w hw ↦ hd ▸ cB4.words w hw, hm5.df.trans cB4.df, hd ▸ cB4.kept⟩,
    fun _ ↦ ⟨hp0, hd ▸ hF, hd ▸ hadd.1⟩, fun h0 ↦ absurd h0 htot, fun q hq ↦ hd ▸ hadd.2 q hq,
    fun q hq ↦ (hd ▸ hfr) q fun hx ↦ ?_⟩
  rcases hx with hx | hx | hx
  · exact hq (.inr (.inr (fresh_none hF hx)))
  · exact hq (.inl hx)
  · refine hq (.inr (.inl ?_))
    have kz : NoWrap (K D m) (Z D) := h.wNw.mono (by omega)
    have := (inRange_iff (hs.wNw.mono (by omega))).mp hx
    rw [hWR] at this
    refine (inRange_iff kz).mpr ?_
    rw [kN]
    unfold Z
    omega



/-- **The length read to the join**: the zero size, `__rust_alloc`, or the capacity trap. -/
theorem toJoin {D k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (h : Pre D m)
    {st : MachineState} (hA : At31 D k m st) : Eventually stepX (fun st ↦ ∃ p, At63 D k m p st) st := by
  have hN := nums h
  have tb := hN.tb
  have ct := hN.ct
  have bH := hN.bHi
  have b32 := hN.b32
  obtain ⟨b0m, b0n, -, -, b0l, -, -, -, -⟩ := reg0 h
  obtain ⟨sm, sn, -, -, -, -, -, -, -⟩ := regS h
  have b0nw := b0n
  have snw := sn
  unfold NoWrap at b0nw snw
  have hsa := hN.saN
  let r := (Host.addrOf (k + 56)).toBitVec
  have hwf : (E31 m st r).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hA.cfF.kept, b0n⟩, ⟨h.lMap.of_kept hA.cfF.kept, h.lNw⟩, trivial⟩ (by simp [E31, b0l])
  have htg : tg m ≤ 1 := by unfold tg; split <;> omega
  have hm : Match (E31 m st r) S31 st.data := by
    have h0 : Match (E31 m st r) (init [384, 40] [(.rsp, .ptr 0 32), (.r14, .ptr 1 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 32).symm, hA.r14.trans (ptr0 rfl).symm, trivial⟩
        trivial trivial trivial
    have h1 := h0.withBound (x := .reg .rcx) (B := 2) (by
      show (st.data.regs.get64 .rcx).toNat < 2
      rw [show st.data.regs.get64 .rcx = _ from hA.rcx, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega))
    exact h1.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := B m) (n := 384) rfl]; omega)
  have hV := v31 h hA r
  ok_split w31_ok with z_ax z_bx z_12 z_13 z_15 z_14 z_sp z_k z48 z_ww z_rg a_di a_si a_bx a_12 a_13 a_14 a_sp a_k
    a48 a_ww a_rg
  refine walk_then hp w31 hwf (by walk_ret) hA.pc hm ⟨fun st3 ⟨hm3, hc, hpc3⟩ ↦ .done _ ?_,
    fun st3 ⟨hm3, hc, hpc3⟩ ↦ ?_, fun st3 ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · -- The zero size: the dangling buffer.
    have hz : tot m = 0 := by
      have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (byS.eval (E31 m st r)) (byS.eval (E31 m st r)))
        (BitVec.ofNat 64 0) = true := hc.1
      rw [hV.vby] at h1
      simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h1
      have h2 := congrArg BitVec.toNat h1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
      omega
    have hb48 : (B m + BitVec.ofNat 64 48).toNat = (B m).toNat + 48 := toNat_add_ofNat _ _ (by omega)
    have hww : SameOutside st.data.dmem st3.data.dmem (InRange (B m + BitVec.ofNat 64 48) 8) :=
      hm3.sameOutside_range hwf z_ww (r := 0) (sz := 384) (lo := 48) (hi := 56) rfl (b0n.mono (by decide))
        (by decide)
    have hf : SameOutside m.dmem st3.data.dmem (InRange (K D m) (Z D)) :=
      (hA.f.trans hww).mono fun q hq ↦ hq.elim (rK h) fun hq ↦
        rK h (inR h (by rw [hb48]; omega) (by rw [hb48]; omega) hq)
    refine ⟨8#64, hpc3, (hm3.regs .rsp _ z_sp).trans (eval_ptr rfl 32), hm3.regs .rax _ z_ax,
      (hm3.regs .rbx _ z_bx).trans hV.vln, (hm3.regs .r12 _ z_12).trans hV.vch,
      (hm3.regs .r13 _ z_13).trans hV.vtot, (hm3.regs .r14 _ z_14).trans (ptr0 rfl),
      (hm3.regs .r15 _ z_15).trans (by rw [show cp m = 0 by simp [cp, hz]]; rfl),
      (keepR hm3 z_k (by simp)).trans hA.rbp,
      cf_keep hA.cfS sn wsS_le hww (fun q hq hx ↦ by
        have := (inRange_iff (x := B m + BitVec.ofNat 64 48) (n := 8) (by rw [hb48]; omega)).mp hq
        have := (inRange_iff (x := SA m) (n := 56) snw).mp hx
        rw [hb48] at *
        omega) hm3.df (hm3.kept hwf),
      cfB_of h hA hm3 hwf z_ww rfl rfl z48 z_rg, fun h0 ↦ absurd hz h0, fun _ ↦ rfl,
      fun q _ ↦ lvK h hf q, hf.mono fun q hq ↦ .inr (.inl hq)⟩
  · -- `__rust_alloc`.
    have hz : tot m ≠ 0 := by
      have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (byS.eval (E31 m st r)) (byS.eval (E31 m st r)))
        (BitVec.ofNat 64 0) = false := hc.1
      rw [hV.vby] at h1
      simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne] at h1
      intro h0
      apply h1
      rw [h0]
    exact allocPath hp hra h hA hm3 hwf hpc3 hz
  · -- The capacity trap: excluded.
    exfalso
    have g1 : (gtC byS 9223372036854775800).eval (E31 m st r) = false := by
      simp only [gtC, SBool.eval, Sym.eval, hV.vby]
      exact gtF (by omega) (by decide)
    have g2 : (gtC totS 1152921504606846968).eval (E31 m st r) = false := by
      simp only [gtC, SBool.eval, Sym.eval, hV.vtot]
      exact gtF (by omega) (by decide)
    have h1 : capC.eval (E31 m st r) = false := hc.1
    have h2 : capC.eval (E31 m st r) = true := by
      simp only [capC, SBool.eval, Sym.eval, g1, g2, Bool.false_eq_true, ↓reduceIte]
      decide +kernel
    rw [h2] at h1
    exact absurd h1 (by decide)

end
end


end X86.Pilot.FoldDisp
