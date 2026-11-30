module

public import X86.Pilot.ConstraintsProveFoldHDefs
public import X86.Pilot.ConstraintsProveBind1
public import X86.Pilot.NC38Model
import all X86.Pilot.ConstraintsProveWalksH
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: a joined table's fold up to `dispatch` (656 to 702)

Walk `wFa` (656 to the division; `tau ≤ m` and the panic refuted), the division (`div_ok`), walk `wFb` (687 to
`dispatch`'s call): `K701` at the call, so `PreOk` and `PostOk` give `FoldHeadOk`.
-/

namespace X86.Pilot.ConstraintsProveFoldH

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveBindDefs X86.Pilot.ConstraintsProveFoldDefs X86.Pilot.ConstraintsProveFoldHDefs
open X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveWalksH (wFa wFb wFa_ok wFb_ok lFa SF Ja J hS cS nS splat)
open X86.Pilot.ConstraintsProveBind1 (getD_bt)
open X86.Pilot.ConstraintsProveMax (toN)
open X86.Pilot.NC38 (shrB shlB)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-! ## The chunk and the tasks, evaluated -/

section
variable [Labels] {E : Env} {w : BitVec 64}

theorem hS_ev (hl : (Sym.load 1 16 8).eval E = w) : hS.eval E = BitVec.ofNat 64 (w.toNat / 2) := by
  show BinOp.apply .shr .W64 ((Sym.load 1 16 8).eval E) (BitVec.ofNat 64 1) = _
  rw [hl, shrB _ (by decide), Nat.pow_one]

theorem cS_ev (hl : (Sym.load 1 16 8).eval E = w) : cS.eval E = BitVec.ofNat 64 (chF w.toNat) := by
  have h1 := hS_ev hl
  have hw := w.isLt
  show (if (!(CmpOp.apply .ult .W64 ((Sym.load 1 16 8).eval E) (BitVec.ofNat 64 2048))) = true then
    BitVec.ofNat 64 128 else BinOp.apply .add .W64 (hS.eval E)
      (if CmpOp.apply .ult .W64 (hS.eval E) (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else
        BitVec.ofNat 64 0)) = _
  rw [hl, h1, ultN, ultN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : w.toNat / 2 < 2 ^ 64)]
  unfold chF
  rcases Nat.lt_or_ge w.toNat 2048 with hc | hc
  · have e1 : (!decide (w.toNat < 2048)) = false := by simp only [hc, decide_true, Bool.not_true]
    have e2 : ¬2048 ≤ w.toNat := by omega
    simp only [e1, e2, Bool.false_eq_true, ↓reduceIte]
    rcases Nat.lt_or_ge (w.toNat / 2) 1 with h0 | h0
    · simp only [decide_eq_true h0, ↓reduceIte, addN]
      congr 1
      omega
    · simp only [decide_eq_false (Nat.not_lt.mpr h0), Bool.false_eq_true, ↓reduceIte, addN]
      congr 1
      omega
  · have e1 : (!decide (w.toNat < 2048)) = true := by simp only [Nat.not_lt.mpr hc, decide_false, Bool.not_false]
    simp only [e1, hc, ↓reduceIte]

theorem nS_ev (hl : (Sym.load 1 16 8).eval E = w) : nS.eval E = BitVec.ofNat 64 (tkF w.toNat) := by
  have hw := w.isLt
  have c0 := chF_pos w.toNat
  have c1 := chF_le w.toNat
  show BinOp.apply .udiv .W64 (BinOp.apply .sub .W64 (BinOp.apply .add .W64 (cS.eval E) (hS.eval E))
    (BitVec.ofNat 64 1)) (cS.eval E) = _
  rw [cS_ev hl, hS_ev hl, addN, subN (by omega), udivN (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : chF w.toNat < 2 ^ 64)]
  rfl

end

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- The frame at the call: the closure, the chunk, `r`'s splat. -/
theorem ws701 {k : Nat} {tp : BitVec 64} {j : Nat} {s : RS} {r : V} {t : Nat}
    {st : MachineState} (h : C656 k K m tp j s r t st) {E : Env} {d3 : MachineData} {S : SState}
    (hl16 : (Sym.load 1 16 8).eval E = word st.data.dmem (at' (tabA tp t) 16))
    (hl8 : (Sym.load 1 8 8).eval E = word st.data.dmem (at' (tabA tp t) 8))
    (hl0 : ∀ o, o + 8 ≤ 832 → (Sym.load 0 o 8).eval E = word st.data.dmem (R0 m + BitVec.ofNat 64 o))
    (hw3 : ∀ o, o + 8 ≤ 832 → word d3.dmem (R0 m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval E)
    (hpt : ∀ o, o ≤ 832 → (Sym.ptr 0 (o : Nat)).eval E = R0 m + BitVec.ofNat 64 o)
    (m232 : loadSym S.mem 0 232 8 = .bin .add .W64 (.load 1 8 8) (.bin .shl .W64 hS (.lit 7)))
    (m240 : loadSym S.mem 0 240 8 = .bin .sub .W64 (.load 1 16 8) hS)
    (m248 : loadSym S.mem 0 248 8 = .ptr 0 528) (m256 : loadSym S.mem 0 256 8 = .ptr 0 352)
    (m264 : loadSym S.mem 0 264 8 = .load 1 8 8) (m272 : loadSym S.mem 0 272 8 = cS)
    (m280 : loadSym S.mem 0 280 8 = hS) (m288 : loadSym S.mem 0 288 8 = nS) (spl : splat S = true)
    (m528 : loadSym S.mem 0 528 8 = cS) :
    WordsAt d3.dmem (G m) (clW m (ptrAt st.data.dmem (tabA tp t)) (lenAt st.data.dmem (tabA tp t)) r) := by
  have hfw : ∀ o, o + 40 ≤ 832 → word d3.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 (o + 32) 8).eval E := fun o ho => by
    rw [← hw3 (o + 32) (by omega)]
    exact congrArg _ (r0_add m o).symm
  have hw := (word st.data.dmem (at' (tabA tp t) 16)).isLt
  have hL : lenAt st.data.dmem (tabA tp t) = (word st.data.dmem (at' (tabA tp t) 16)).toNat := rfl
  have hP : ptrAt st.data.dmem (tabA tp t) = word st.data.dmem (at' (tabA tp t) 8) := rfl
  rw [hL, hP]
  intro p hp
  unfold clW splatW at hp
  simp only [List.cons_append, List.mem_cons, List.mem_map, List.mem_range, List.nil_append] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, hi, rfl⟩
  · show word d3.dmem (G m + BitVec.ofNat 64 200) = _
    rw [hfw 200 (by decide), show (200 + 32 : Nat) = 232 from rfl, m232]
    show BinOp.apply .add .W64 ((Sym.load 1 8 8).eval E) (BinOp.apply .shl .W64 (hS.eval E) (BitVec.ofNat 64 7)) = _
    rw [hl8, hS_ev hl16, shlB _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 2
    omega
  · show word d3.dmem (G m + BitVec.ofNat 64 208) = _
    rw [hfw 208 (by decide), show (208 + 32 : Nat) = 240 from rfl, m240]
    show BinOp.apply .sub .W64 ((Sym.load 1 16 8).eval E) (hS.eval E) = _
    rw [hl16, hS_ev hl16, toN (word st.data.dmem _), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, subN (by omega)]
  · show word d3.dmem (G m + BitVec.ofNat 64 216) = _
    rw [hfw 216 (by decide), show (216 + 32 : Nat) = 248 from rfl, m248]
    exact (hpt 528 (by decide)).trans (r0_add m 496)
  · show word d3.dmem (G m + BitVec.ofNat 64 224) = _
    rw [hfw 224 (by decide), show (224 + 32 : Nat) = 256 from rfl, m256]
    exact (hpt 352 (by decide)).trans (r0_add m 320)
  · show word d3.dmem (G m + BitVec.ofNat 64 232) = _
    rw [hfw 232 (by decide), show (232 + 32 : Nat) = 264 from rfl, m264, hl8]
  · show word d3.dmem (G m + BitVec.ofNat 64 240) = _
    rw [hfw 240 (by decide), show (240 + 32 : Nat) = 272 from rfl, m272, cS_ev hl16]
  · show word d3.dmem (G m + BitVec.ofNat 64 248) = _
    rw [hfw 248 (by decide), show (248 + 32 : Nat) = 280 from rfl, m280, hS_ev hl16]
  · show word d3.dmem (G m + BitVec.ofNat 64 256) = _
    rw [hfw 256 (by decide), show (256 + 32 : Nat) = 288 from rfl, m288, nS_ev hl16]
  · show word d3.dmem (G m + BitVec.ofNat 64 496) = _
    rw [hfw 496 (by decide), show (496 + 32 : Nat) = 528 from rfl, m528, cS_ev hl16]
  · have hs := beq_iff_eq.mp (List.all_eq_true.mp spl i (List.mem_range.mpr hi))
    show word d3.dmem (G m + BitVec.ofNat 64 (320 + 8 * i)) = _
    rw [hfw (320 + 8 * i) (by omega), show 320 + 8 * i + 32 = 352 + 8 * i by omega, hs, hl0 _ (by omega)]
    have hr : ∀ o, word st.data.dmem (R0 m + BitVec.ofNat 64 (o + 32)) = word st.data.dmem (fa m o) := fun o =>
      congrArg _ (r0_add m o)
    have w0 := h.ws (736, FieldPowers.lo r) (by simp [eW])
    have w1 := h.ws (744, FieldPowers.hi r) (by simp [eW])
    have w2 := h.ws (752, FieldPowers.lo r) (by simp [eW])
    have w3 := h.ws (760, FieldPowers.hi r) (by simp [eW])
    have h4 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases h4 with h4 | h4 | h4 | h4 <;> rw [h4]
    · rw [hr 736]; simp only [show i % 2 = 0 by omega, ↓reduceIte]; exact w0
    · rw [hr 744]; simp only [show ¬i % 2 = 0 by omega, ↓reduceIte]; exact w1
    · rw [hr 752]; simp only [show i % 2 = 0 by omega, ↓reduceIte]; exact w2
    · rw [hr 760]; simp only [show ¬i % 2 = 0 by omega, ↓reduceIte]; exact w3

/-- **`FoldHeadOk` from `dispatch`'s precondition and its return.** -/
theorem foldHeadOk_of {k : Nat} (hP : PreOk k K Kc D) (hQ : PostOk k K Kc D) : FoldHeadOk k K Kc D := by
  intro hp hc m hpre tp j s r t st h hj
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  have hR := h.rd
  have hn32 := hpre.n32
  have htl := h.tl
  have h40 := ConstraintsProveSetupPre.n40 hpre
  have hlt := h.lt
  have hT : (tp, 72 * nA m) ∈ blks m st.data.dmem tp := by simp [blks]
  have htn : tp.toNat + 72 * nA m ≤ 2 ^ 64 := (hR.hp.map _ hT).2
  have e2 : (tabA tp t).toNat = tp.toNat + 72 * t := toNat_add_ofNat _ _ (by omega)
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  obtain ⟨m1, n1⟩ := part_ok (B := tp) (N := 72 * nA m) (b := tabA tp t) (n := 72) (hR.hp.map _ hT).1 htn
    (Kept.refl _) (by omega) (by omega)
  have hS2 : Apart tp (72 * nA m) (W K m) (stack + K + 8) :=
    blk_wr hR.hp hT (w := Stack K m) (by simp [wrL]) (by show 72 * nA m ≠ 0; omega)
      (by show stack + K + 8 ≠ 0; omega)
  have a01 : Apart (R0 m) 832 (tabA tp t) 72 := by unfold Apart at hS2 ⊢; rw [e2]; omega
  let E := Env.ofMachine st.data [(R0 m, 832), (tabA tp t, 72)] (fun _ => 0) (Host.addrOf (k + 702)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, trivial⟩
    (List.Pairwise.cons (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact a01)
      (List.pairwise_singleton _ _))
  have hm : Match E SF st.data := by
    have h0 : Match E (init [832, 72] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans ((eval_ptr rfl 32).trans (r0_32 m)).symm, trivial⟩
        trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
    · rw [Env.base_eq (b := tabA tp t) (n := 72) rfl]; exact h.r13.trans (BitVec.add_zero _).symm
  have hld : ∀ o, o + 8 ≤ 72 → (Sym.load 1 o 8).eval E = word st.data.dmem (at' (tabA tp t) o) := fun o ho =>
    load_eq (m := st.data) (r := 1) (off := o) (vars := fun _ => 0) (ret := (Host.addrOf (k + 702)).toBitVec)
      rfl m1 ho
  have hl0 : ∀ o, o + 8 ≤ 832 → (Sym.load 0 o 8).eval E = word st.data.dmem (R0 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (m := st.data) (r := 0) (off := o) (vars := fun _ => 0)
      (ret := (Host.addrOf (k + 702)).toBitVec) rfl m0 ho
  -- Table `t`: `tau` above `m`, a state.
  have hgt := getD_bt m j s r htl h.sl
  have hTt := hR.tabs.tab t htl
  rw [hgt] at hTt
  have htb : (tbOf m j s t).air.tau < 2 ^ 64 := by
    unfold tbOf; rw [hTt.air]; exact BitVec.isLt _
  have htau : word st.data.dmem (at' (tabA tp t) 48) = BitVec.ofNat 64 (tbOf m j s t).air.tau := by
    unfold tbOf; rw [hTt.air, hTt.tau]; exact toN _
  have hult : CmpOp.apply .ult .W64 (reg st.data .r15) ((Sym.load 1 48 8).eval E) = true := by
    rw [hld 48 (by decide), htau, h.r15, ultNN (by unfold mOf; omega) htb]
    exact decide_eq_true hj
  have hjn := (hR.tabs.joined t htl).mpr (by rw [hgt]; exact hj)
  rw [hgt] at hjn
  have hne : word st.data.dmem (tabA tp t) ≠ BitVec.allOnes 64 := by
    have hs := hTt.state
    revert hs
    rcases hst : ((tabsAt m j s (nA m)).getD t tab0).state with _ | st0
    · rw [hst] at hjn; exact absurd hjn (by simp)
    · exact fun hs => hs.1
  have hld0 : (Sym.load 1 0 8).eval E = word st.data.dmem (tabA tp t) := by
    rw [hld 0 (by decide)]; exact congrArg _ (add_ofNat_zero _)
  ok_split wFa_ok with dx2 r82 dv2
  refine walk_then hp wFa hwf (by walk_ret) h.pc hm ⟨fun _ ⟨_, hc1, _⟩ => ?_, fun _ ⟨_, hc1, _⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · have hc : (!(CmpOp.apply .ult .W64 (reg st.data .r15) ((Sym.load 1 48 8).eval E))) = true := hc1.1
    rw [hult] at hc
    exact absurd hc (by decide)
  · have hc : CmpOp.apply .eq .W64 ((Sym.load 1 0 8).eval E) (BitVec.ofNat 64 18446744073709551615) = true :=
      hc1.1
    rw [hld0, eqN] at hc
    refine absurd (BitVec.eq_of_toNat_eq (of_decide_eq_true hc)) ?_
    exact hne
  -- The division.
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp dv2
  simp only [Stop.Ok] at hpc1
  subst hpc1
  have hdp : (divD .W64 .r8 :: code.drop 687).IsInfixAt Host.prog (k + 686) :=
    List.IsInfixAt.trans (show (divD .W64 .r8 :: code.drop 687).IsInfixAt code 686 from ⟨[], by decide +kernel⟩) hp.1
      (List.cons_ne_nil _ _)
  have hl16 : (Sym.load 1 16 8).eval E = word st.data.dmem (at' (tabA tp t) 16) := hld 16 (by decide)
  have hc0 := chF_pos (word st.data.dmem (at' (tabA tp t) 16)).toNat
  have hw16 := (word st.data.dmem (at' (tabA tp t) 16)).isLt
  have hcl : chF (word st.data.dmem (at' (tabA tp t) 16)).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (chF_le' _) (by omega)
  refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
  · rw [hm1.getR (show wFa.S2.getR (.low .rdx .W64) = some (.lit 0) from dx2)]
    rfl
  · rw [get_low, hm1.regs .r8 _ r82, low_W64, cS_ev hl16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl]
    exact Nat.pos_iff_ne_zero.mp hc0
  have hst : (divState .W64 .r8 (leafState (run code jumps Ja 656 SF) 2 SF)).getD SF = S' := by
    rw [lFa, hS']
    rfl
  ok_split wFb_ok with kp3 dx3 si3 di3 sp3 r123 r143 r153 _ra3 m232 m240 m248 m256 m264 m272 m280 m288 spl3
    m528 ww3 rg3
  refine walk_then hp wFb hwf (by walk_ret) hpc2 (hst ▸ hm2) ⟨fun ⟨d3, pc3⟩ ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  have kp : ∀ q ∈ [Reg64.rbx, .rbp, .r13], reg d3 q = reg st.data q :=
    fun q hq => hm3.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp3 q hq))
  have hw3 : ∀ o, o + 8 ≤ 832 → word d3.dmem (R0 m + BitVec.ofNat 64 o) = (loadSym wFb.S0.mem 0 o 8).eval E :=
    fun o ho => hm3.word hwf (r := 0) (sz := 832) (by rw [rg3]; rfl) rfl ho
  have hfa : ∀ o, word d3.dmem (fa m o) = word d3.dmem (R0 m + BitVec.ofNat 64 (o + 32)) := fun o => by
    rw [r0_add]
  have hK : K701 k K m tp j s r t st d3 := by
    refine ⟨h, hj, (hm3.regs .rsp _ sp3).trans (eval_ptr rfl 24), ?_, ?_,
      (hm3.regs .rdx _ dx3).trans ((eval_ptr rfl 232).trans (r0_add m 200)), kp .rbx (by simp), kp .rbp (by simp),
      kp .r13 (by simp), (hm3.regs .r12 _ r123).trans h.rcx, ?_, (hm3.regs .r15 _ r153).trans hl16, ?_,
      frR hm3 hwf ww3 (r := 0) rfl (by decide), hm3.kept hwf, hm3.df⟩
    · exact (hm3.regs .rdi _ di3).trans (nS_ev hl16)
    · unfold DispatchKit.callOf
      rw [show reg d3 .rsi = _ from hm3.regs .rsi _ si3]
      have hz := hpre.z12
      have e : (Sym.un .trunc .W32 (.label X86.Code.F.New_call_12.sym)).eval E =
          (Labels.label X86.Code.F.New_call_12.sym).toBitVec := by
        apply BitVec.eq_of_toNat_eq
        show (UnOp.apply .trunc .W32 (Labels.label X86.Code.F.New_call_12.sym).toBitVec).toNat = _
        simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
        omega
      rw [e]
      rfl
    · exact (hm3.regs .r14 _ r143).trans (hS_ev hl16)
    · exact ws701 h hl16 (hld 8 (by decide)) hl0 hw3 (fun o _ => eval_ptr rfl o) m232 m240 m248 m256 m264 m272
        m280 m288 spl3 m528
  exact call_leaf hpc3 (hc.dsp ConstraintsProveFoldFam.fsF) (hP hc m hpre tp j s r t st _ hK)
    fun st4 hpc4 hsp4 hq4 => .done _ (hQ hc m hpre tp j s r t st _ st4 hK hpc4 hsp4 hq4)

end

end

end X86.Pilot.ConstraintsProveFoldH
