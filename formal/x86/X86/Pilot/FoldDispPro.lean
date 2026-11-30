module

public import X86.Pilot.FoldDispDefs

/-!
# `Lanes::fold`: the prologue to the length read

`wE` pushes and aligns; `wP` broadcasts `alpha` and `beta` into the frame and calls `Lanes::count`; `w25` computes
`n_pairs` and the variant's index, up to the length read at 31 (`At31`).
-/

namespace X86.Pilot.FoldDisp

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldDispWalks X86.Pilot.FoldDispVal
open X86.Pilot.TransposeProg (nat_mask shlK shrK ofNatT)
open X86.Code.F.Fold

@[expose] public section

theorem bcS_eval [Labels] (E : Env) (o k : Nat) (hk : k < 4) :
    (bcS o k).eval E = if k % 2 = 0 then E.load 1 o 8 else E.load 1 (o + 8) 8 := by
  show (VUn.apply .low .W256 (VUn.apply .broadcast128 .W256 ((((Sym.lit 0).eval E ++ (Sym.lit 0).eval E) ++
    (E.load 1 (o + 8) 8 ++ E.load 1 o 8)).zeroExtend 512))).extractLsb' (64 * k) 64 = _
  simp only [VUn.apply]
  rw [lane_vext, lane_vlow _ _ _ (by show 64 * k + 64 ≤ 256; omega), lane_vext,
    BitVec.extractLsb'_ofLanes128_at _ _ (by omega) (by show 64 * k + 64 ≤ 256; omega) (by decide),
    lane_vlow _ _ _ (by show 64 * k % 128 + 64 ≤ 128; omega)]
  rcases k with _ | _ | _ | _ | k
  · exact BitVec.extractLsb'_lanes4_0 _ _ _ _
  · exact BitVec.extractLsb'_lanes4_64 _ _ _ _
  · exact BitVec.extractLsb'_lanes4_0 _ _ _ _
  · exact BitVec.extractLsb'_lanes4_64 _ _ _ _
  · omega

theorem keepR [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) : d.regs.get64 q = E.regs q :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

/-- The variant's index: 1 for `Stack`. -/
def tg (m : MachineData) : Nat := if stkv (lwE m) then 1 else 0

section
variable [AllocModel] [XHost]

/-- At the length read (31). -/
structure At31 (D k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 31)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 32
  rax : reg st.data .rax = BitVec.ofNat 64 (np m)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (tg m)
  r14 : reg st.data .r14 = selfE m
  rbp : reg st.data .rbp = SA m + BitVec.ofNat 64 40
  cfS : CallFrame m (SA m) (wsS m) st.data
  cfF : CallFrame m (B m) (wsA m) st.data
  f : SameOutside m.dmem st.data.dmem (InRange (R (fr m) m) (fr m))

/-- A range inside the stack. -/
theorem inK {D : Nat} {m : MachineData} (h : Pre D m) {a p : BitVec 64} {n : Nat} (h1 : (K D m).toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ (K D m).toNat + Z D) (hp : InRange a n p) : InRange (K D m) (Z D) p := by
  have hw := h.wNw
  unfold NoWrap at hw
  have := (inRange_iff (x := a) (n := n) (by omega)).mp hp
  exact (inRange_iff (x := K D m) (n := Z D) (by omega)).mpr (by omega)

/-- A word apart from the stack, kept by stack writes. -/
theorem keepK {D : Nat} {m : MachineData} (h : Pre D m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (K D m) (Z D))) {a : BitVec 64} {n o : Nat} (hA : Apart a n (K D m) (Z D + 8))
    (hn : NoWrap a n) (ho : o + 8 ≤ n) : word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  word_of_agree hn ho fun p hp ↦ hf p fun hk ↦ by
    have hw := h.wNw
    have hn' := hn
    unfold NoWrap at hw hn'
    unfold Apart at hA
    have := (inRange_iff (x := a) (n := n) (by omega)).mp hp
    have := (inRange_iff (x := K D m) (n := Z D) (by omega)).mp hk
    omega

theorem rN {D : Nat} {m : MachineData} (h : Pre D m) : (R (fr m) m).toNat = (B m).toNat + 24 := by
  have hN := nums h
  have := hN.bHi
  unfold R
  rw [toNat_below (by rw [hN.frN]; omega), hN.frN]
  omega

/-- A range inside the frame below the return address. -/
theorem inR {D : Nat} {m : MachineData} (h : Pre D m) {a p : BitVec 64} {n : Nat} (h1 : (B m).toNat + 24 ≤ a.toNat)
    (h2 : a.toNat + n ≤ (rspOf m).toNat) (hp : InRange a n p) : InRange (R (fr m) m) (fr m) p := by
  have hN := nums h
  have := hN.r8
  have := hN.bHi
  have e := rN h
  have frN := hN.frN
  have := (inRange_iff (x := a) (n := n) (by omega)).mp hp
  exact (inRange_iff (x := R (fr m) m) (n := fr m) (by rw [e]; omega)).mpr (by rw [e]; omega)

theorem rK {D : Nat} {m : MachineData} (h : Pre D m) {p : BitVec 64} (hp : InRange (R (fr m) m) (fr m) p) :
    InRange (K D m) (Z D) p := by
  have hN := nums h
  have := hN.bHi
  have := hN.bLo
  have := hN.zR
  have kN := hN.kN
  have frN := hN.frN
  refine inK h (by rw [rN h, kN]; unfold Z at *; omega) (by rw [rN h, kN]; unfold Z at *; omega) hp

theorem keepK0 {D : Nat} {m : MachineData} (h : Pre D m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (K D m) (Z D))) {a : BitVec 64} {n : Nat} (hA : Apart a n (K D m) (Z D + 8))
    (hn : NoWrap a n) (ho : 8 ≤ n) : word d a = word m.dmem a := by
  have := keepK h hf hA hn (o := 0) ho
  rwa [BitVec.add_zero] at this

/-- **The prologue, the broadcast, `Lanes::count`, `n_pairs`.** -/
theorem toA31 {D k : Nat} (hp : Placed code k)
    (hc : Spec (Labels.label countL) LanesCount.Pre LanesCount.Post) {m : MachineData} (h : Pre D m) :
    Eventually stepX (At31 D k m) ⟨m, Host.addrOf k⟩ := by
  have hN := nums h
  have zR := hN.zR
  have kN := hN.kN
  have saN := hN.saN
  have bN := hN.bN
  have bL := hN.bLo
  have bH := hN.bHi
  have b32 := hN.b32
  unfold Z at zR kN
  obtain ⟨sm, sn, -, -, -, sc, -, -, -⟩ := regS h
  obtain ⟨b0m, b0n, -, -, b0l, b0c, -, -, -⟩ := reg0 h
  have snw := sn
  have b0nw := b0n
  unfold NoWrap at snw b0nw
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨⟨sm, sn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with e_sp e_bp e_k e_sv e_ww e_rg
  refine walk_then hp wE hwf0 (by walk_ret) (by rw [Nat.add_zero]) hm0 ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (SA m) 48) := by
    have h' := hm1.sameOutside_range hwf0 e_ww (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (sn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hK1 : SameOutside m.dmem st1.data.dmem (InRange (K D m) (Z D)) :=
    hf1.mono fun q hq ↦ inK h (by rw [kN, saN]; omega) (by rw [kN, saN]; unfold Z; omega) hq
  have hrsp1 : rspOf st1.data = B m + BitVec.ofNat 64 32 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ e_sp]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 352) = _
    rw [show (Sym.ptr 0 0).eval E0 = SA m from ptr0 rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold B
    apply BitVec.eq_of_toNat_eq
    have ha := and_m32 (SA m)
    rw [saN] at ha
    rw [toNat_add_ofNat _ _ (by rw [toNat_below (by rw [ha]; omega)]; omega), toNat_below (by rw [ha]; omega),
      toNat_below (by rw [ha]; omega), ha]
    omega
  have hkr : ∀ q ∈ [Reg64.rdi, .rsi, .rdx, .rbx, .r12, .r13, .r14, .r15], reg st1.data q = reg m q :=
    fun q hq ↦ keepR hm1 e_k hq
  have hrbp1 : reg st1.data .rbp = SA m + BitVec.ofNat 64 40 := (hm1.regs .rbp _ e_bp).trans (eval_ptr rfl 40)
  have hcfS1 : CallFrame m (SA m) (wsS m) st1.data := by
    refine ⟨fun w hw ↦ ?_, hm1.df, hk1⟩
    simp only [wsS, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hs : ∀ i < 6, word st1.data.dmem (SA m + BitVec.ofNat 64 (8 * i)) =
        reg m ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) := fun i hi ↦ by
      rw [hm1.word hwf0 (r := 0) (o := 8 * i) (sz := 56) (by rw [e_rg]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp e_sv i (by simp; omega))]
      rfl
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs 0 (by decide)
    · exact hs 1 (by decide)
    · exact hs 2 (by decide)
    · exact hs 3 (by decide)
    · exact hs 4 (by decide)
    · exact hs 5 (by decide)
    · show word st1.data.dmem (SA m + BitVec.ofNat 64 48) = _
      rw [hf1.word fun j hj hx ↦ by
        rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat _ _ (by omega)] at hx
        omega, sa48]
  have hdx1 : reg st1.data .rdx = chE m := hkr .rdx (by simp)
  have hsi1 : reg st1.data .rsi = selfE m := hkr .rsi (by simp)
  have hdi1 : reg st1.data .rdi = outS m := hkr .rdi (by simp)
  let E1 := Env.ofMachine st1.data [(B m, 384), (chE m, 32)] (fun _ => 0) (Host.addrOf (k + 25)).toBitVec
  have hwf1 : E1.WF := Env.wf_of ⟨⟨b0m.of_kept hk1, b0n⟩, ⟨h.cMap.of_kept hk1, h.cNw⟩, trivial⟩ (by simp [E1, b0c])
  have hm1' : Match E1 SP st1.data := by
    have h0 : Match E1 (init [384, 32] [(.rsp, .ptr 0 32), (.rdx, .ptr 1 0)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 32).symm, hdx1.trans (ptr0 rfl).symm, trivial⟩
        trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := B m) (n := 384) rfl]; omega)
  ok_split wP_ok with p_di p_14 p_sp p_k p56 p_ab p_ww p_rg
  refine walk_then hp wP hwf1 (by walk_ret) hpc1 hm1' ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
  have hww2 : SameOutside st1.data.dmem st2.data.dmem (InRange (B m + BitVec.ofNat 64 24) 296) :=
    hm2.sameOutside_range hwf1 p_ww (r := 0) (sz := 384) (lo := 24) (hi := 320) rfl (b0n.mono (by decide))
      (by decide)
  have hk2 : Kept st1.data.dmem st2.data.dmem := hm2.kept hwf1
  have hb24 : (B m + BitVec.ofNat 64 24).toNat = (B m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have hK2 : SameOutside m.dmem st2.data.dmem (InRange (K D m) (Z D)) :=
    (hK1.trans hww2).mono fun q hq ↦ hq.elim id fun hq ↦
      inK h (by rw [kN, hb24]; omega) (by rw [kN, hb24]; unfold Z; omega) hq
  have hW2 : ∀ o, o + 8 ≤ 384 → word st2.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym wP.S0.mem 0 o 8).eval E1 := fun o ho ↦ hm2.word hwf1 (r := 0) (sz := 384) (by rw [p_rg]; rfl) rfl ho
  have hch : ∀ o, o + 8 ≤ 32 → E1.load 1 o 8 = word m.dmem (chE m + BitVec.ofNat 64 o) := fun o ho ↦ by
    rw [load_eq (r := 1) rfl (h.cMap.of_kept hk1) ho]
    exact keepK h hK1 h.cW h.cNw ho
  have hab : ∀ j < 16, ∀ o, o = 0 ∨ o = 16 → word st2.data.dmem (B m + BitVec.ofNat 64 (64 + 128 * (o / 16) + 8 * j)) =
      if j % 2 = 0 then word m.dmem (chE m + BitVec.ofNat 64 o) else word m.dmem (chE m + BitVec.ofNat 64 (o + 8)) := by
    intro j hj o ho
    have hl := List.all_eq_true.mp p_ab j (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true, beq_iff_eq] at hl
    have hm4 : j % 4 % 2 = j % 2 := Nat.mod_mod_of_dvd _ (by decide)
    rcases ho with rfl | rfl
    · rw [hW2 _ (by omega), show 64 + 128 * (0 / 16) + 8 * j = 64 + 8 * j by omega, hl.1,
        bcS_eval _ _ _ (Nat.mod_lt _ (by decide)), hm4]
      split
      · exact hch 0 (by decide)
      · exact hch 8 (by decide)
    · rw [hW2 _ (by omega), show 64 + 128 * (16 / 16) + 8 * j = 192 + 8 * j by omega, hl.2,
        bcS_eval _ _ _ (Nat.mod_lt _ (by decide)), hm4]
      split
      · exact hch 16 (by decide)
      · exact hch 24 (by decide)
  have hcfA2 : CallFrame m (B m) (wsA m) st2.data := by
    refine ⟨fun w hw ↦ ?_, hm2.df.trans hm1.df, hk1.trans hk2⟩
    simp only [wsA, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hw
    rcases hw with (rfl | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
    · rw [hW2 56 (by decide), p56]; exact hdi1
    · have := hab j hj 0 (.inl rfl)
      rw [show 64 + 128 * (0 / 16) + 8 * j = 64 + 8 * j by omega, BitVec.add_zero] at this
      rw [this]
      unfold alE
      split <;> rfl
    · have := hab j hj 16 (.inr rfl)
      rw [show 64 + 128 * (16 / 16) + 8 * j = 192 + 8 * j by omega] at this
      rw [this]
      unfold beE
      split <;> rfl
  have hcfS2 : CallFrame m (SA m) (wsS m) st2.data :=
    cf_keep hcfS1 sn wsS_le hww2 (fun q hq hs ↦ by
      have := (inRange_iff (x := B m + BitVec.ofNat 64 24) (n := 296) (by rw [hb24]; omega)).mp hq
      have := (inRange_iff (x := SA m) (n := 56) snw).mp hs
      rw [hb24] at *
      omega) hm2.df hk2
  have hsp2 : rspOf st2.data = B m + BitVec.ofNat 64 24 := (hm2.regs .rsp _ p_sp).trans (eval_ptr rfl 24)
  have hdi2 : st2.data.regs.get64 .rdi = selfE m := (hm2.regs .rdi _ p_di).trans hsi1
  have hk12 := hk1.trans hk2
  have hsW : ∀ o, o + 8 ≤ 40 → LanesCount.wOf st2.data o = lwE m o := fun o ho ↦ by
    unfold LanesCount.wOf LanesCount.selfOf
    rw [hdi2]
    exact keepK h hK2 h.lW h.lNw ho
  have hpre : LanesCount.Pre st2.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold LanesCount.selfOf; rw [hdi2]; exact h.lMap.of_kept hk12
    · unfold LanesCount.selfOf; rw [hdi2]; exact h.lNw
    · rw [hsp2]; exact (b0m.shift (o := 24) (n' := 8) (by decide)).of_kept hk12
    · rw [hsp2]; exact b0n.shift (by decide) (by decide)
    · unfold LanesCount.selfOf; rw [hsp2, hdi2]; exact frame_apart_out b0l b0n (by decide) (by decide)
    · rw [hsW 32 (by decide)]; exact h.nz
  refine call_leaf hpc2 hc hpre fun st3 hpc3 hsp3 hq ↦ ?_
  obtain ⟨hax3, hd3, hsv3⟩ := hq
  have hax3' : st3.data.regs.get64 .rax = cntV m := by
    rw [hax3, hsW 0 (by decide), hsW 24 (by decide), hsW 16 (by decide), hsW 32 (by decide)]
    rfl
  have hk3 : Kept m.dmem st3.data.dmem := hd3 ▸ hk12
  have hsp3' : rspOf st3.data = B m + BitVec.ofNat 64 32 := by
    rw [hsp3, hsp2, BitVec.add_assoc]
    rfl
  have h143 : st3.data.regs.get64 .r14 = selfE m := (hsv3.1 .r14 rfl).trans ((hm2.regs .r14 _ p_14).trans hsi1)
  have hbp3 : st3.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 :=
    (hsv3.1 .rbp rfl).trans ((keepR hm2 p_k (by simp)).trans hrbp1)
  let E3 := Env.ofMachine st3.data [(B m, 384), (selfE m, 40)] (fun _ => 0) 0
  have hwf3 : E3.WF := Env.wf_of ⟨⟨b0m.of_kept hk3, b0n⟩, ⟨h.lMap.of_kept hk3, h.lNw⟩, trivial⟩ (by simp [E3, b0l])
  have hm3 : Match E3 S25 st3.data := by
    have h0 : Match E3 (init [384, 40] [(.rsp, .ptr 0 32), (.r14, .ptr 1 0)]) st3.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp3'.trans (eval_ptr rfl 32).symm, h143.trans (ptr0 rfl).symm, trivial⟩
        trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := B m) (n := 384) rfl]; omega)
  ok_split w25_ok with q_ax q_cx q_sp q_14 q_k q_mem q_rg
  refine walk_then hp w25 hwf3 (by walk_ret) hpc3 hm3 ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ .done _ ?_, trivial⟩
  have hd4 : st4.data.dmem = st3.data.dmem := Match.dmem_eq hm4 hwf3 q_mem
  have hR4 : SameOutside m.dmem st4.data.dmem (InRange (R (fr m) m) (fr m)) := by
    rw [hd4, hd3]
    refine (hf1.trans hww2).mono fun q hq ↦ hq.elim (fun hq ↦ inR h (by omega) (by omega) hq) fun hq ↦
      inR h (Nat.le_of_eq hb24.symm) (by rw [hb24]; omega) hq
  have hl0 : E3.load 1 0 8 = lwE m 0 := by
    rw [load_eq (r := 1) rfl (h.lMap.of_kept hk3) (by decide), hd3]
    exact keepK h hK2 h.lW h.lNw (by decide)
  refine ⟨hpc4, (hm4.regs .rsp _ q_sp).trans (eval_ptr rfl 32), ?_, ?_, (hm4.regs .r14 _ q_14).trans (ptr0 rfl),
    (keepR hm4 q_k (by simp)).trans hbp3,
    ⟨fun w hw ↦ by rw [hd4, hd3]; exact hcfS2.words w hw, hm4.df.trans (hsv3.2.2.trans hcfS2.df), hd4 ▸ hk3⟩,
    ⟨fun w hw ↦ by rw [hd4, hd3]; exact hcfA2.words w hw, hm4.df.trans (hsv3.2.2.trans hcfA2.df), hd4 ▸ hk3⟩,
    hR4⟩
  · refine (hm4.regs .rax _ q_ax).trans ?_
    show BinOp.apply .sub .W64 (st3.data.regs.get64 .rax)
      (BinOp.apply .shr .W64 (st3.data.regs.get64 .rax) (BitVec.ofNat 64 1)) = _
    rw [hax3', ofNatT (cntV m), shrK _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cntV m).isLt,
      Nat.pow_one, subN (Nat.div_le_self _ _)]
    rfl
  · refine (hm4.regs .rcx _ q_cx).trans ?_
    show BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if CmpOp.apply .eq .W64 (E3.load 1 0 8)
      (BitVec.ofNat 64 18446744073709551615) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
    rw [hl0]
    unfold tg stkv
    simp only [CmpOp.apply, low_W64]
    split <;> decide

end

end

end X86.Pilot.FoldDisp
