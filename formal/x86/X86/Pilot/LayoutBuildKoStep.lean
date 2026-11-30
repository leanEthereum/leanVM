module

public import X86.Pilot.LayoutBuildKoPre
public import X86.Pilot.LayoutBuildGenWalks

/-!
# `cpu::layout::build`: the outputs' dispatch (`PermOk`)

`w281` from 281 to `dispatch(ceil(nrows / 64), New_call_9, &(O, 64, nrows, n))` (the closure at frame offset 264, `O`
at 40), what the dispatch entry knows (`koD`), `dispatch`'s contract over `koF`, and on the join every state of `O`
Keccak-f[1600] of its inputs' lanes.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildGenWalks
open X86.Cfg
open X86.Code.F.Layout_build (code jumps)
open X86.End (stackWin dispatchLabel)
open X86.Pilot.KeccakOutputs (Rg rg_of)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- A table byte is as at the entry. -/
theorem koKeep {D : Nat} {m : MachineData} (hk : KOut D m) {d : DataMem} (kp : Keep D m d)
    {p : BitVec 64} (hp : koRo p) : d.get? p = m.dmem.get? p := by
  obtain ⟨hs, hw, hb⟩ := hk.ro p hp
  refine kp.fr p fun hx => ?_
  rcases hx with hx | hx | hx
  · exact hw (inMono hx (by omega))
  · exact hb hx
  · rw [hx] at hs
    exact absurd hs (by decide)

/-- **The outputs' dispatch** (281 to 293), `dispatch`'s and `New_call_9`'s contracts, `KOut` from `TP`. -/
theorem permOk {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k)
    (hd : DispatchKit.DispatchSpec D)
    (h9 : Spec (Labels.label X86.Code.F.New_call_9.sym) KeccakOutputs.Pre KeccakOutputs.Post)
    (htp : ∀ m, TP m → KOut D m) : PermOk D TP V k := by
  intro m G Q Wp P cap I O st h hA
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hk := htp m h.tp
  have hT := hA.tk
  have hk0 := hT.kk.cf.kept
  have hb200 : 200 * nrows m < 2 ^ 64 := by have := h.ck.inSz; omega
  have hwf : (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 293)).toBitVec).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hm : Match (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 293)).toBitVec)
      S281 st.data := by
    match_with using [S281] [hrsp] []
  ok_split w281_ok with a_k a_ax a_bx a_dx a_si a_di a_sp a_ret a_296 a_288 a_280 a_272 a_ww a_rg
  walk_open hp w281 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hrg : w281.S0.regions[0]? = some 760 := by rw [a_rg]; rfl
  have hk01 := hm1.kept hwf
  have hk1 : Kept m.dmem st1.data.dmem := hk0.trans hk01
  have hsp1 : rspOf st1.data = B0 m := (hm1.regs .rsp _ a_sp).trans (ptr0 rfl)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
    have h' := hm1.sameOutside_range hwf a_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
      (b0n.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have cfx : CallFrame m (F m) (ws m ++ (LV m G Q Wp P cap ++ LO m I O)) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hT.kk.cf.words p) (hT.fw p), hT.kk.cf.df, hT.kk.cf.kept⟩
  have cf1 := cfW cfx hm1 hwf a_ww rfl (by simp [wordsAvoid, sh, ws, LV, L14w, LOw, LSw, LPw, LO]) (by decide)
  have fw0 : ∀ o v, (o, v) ∈ LO m I O → o + 16 ≤ 760 →
      (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 293)).toBitVec).load 0 (o + 8) 8 = v := by
    intro o v hov ho
    rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by omega), ← f_b0]
    exact hT.fw _ (List.mem_append_right _ hov)
  have wd : ∀ o, o + 16 ≤ 760 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym w281.S0.mem 0 (o + 8) 8).eval
        (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 293)).toBitVec) :=
    fun o ho => fword hm1 hwf rfl hrg ho
  have hT1 := TK.step h hT ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1
    fun p hp => cf1.words p (List.mem_append_right _ hp)
  have inp1 := inAt_keep hA.inp (TK.stepBuf h hT hf1 (by simp))
  have cp1 := inAt_keep hA.cp (TK.stepBuf h hT hf1 (by simp))
  have iO := hT1.kk.own (I, 200 * nrows m) (by simp)
  have oO := hT1.kk.own (O, 200 * nrows m) (by simp)
  -- What the dispatch entry knows.
  have hdx : DispatchKit.dataOf st1.data = F m + BitVec.ofNat 64 264 :=
    (hm1.regs .rdx _ a_dx).trans ((eval_ptr rfl 272).trans (f_b0 m 264).symm)
  have cw : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (DispatchKit.dataOf st1.data + BitVec.ofNat 64 o) =
      word st1.data.dmem (F m + BitVec.ofNat 64 (264 + o)) := fun o _ => by rw [hdx, addr_add]
  have hO : (Sym.load 0 48 8).eval
      (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 293)).toBitVec) = O :=
    fw0 40 O (by simp [LO]) (by decide)
  have c0 : word st1.data.dmem (DispatchKit.dataOf st1.data) = O := by
    have := cw 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this, wd 264 (by decide), a_272]
    exact hO
  have hf := hN.f
  have r0 := hN.r0
  have top := hN.top
  have cM : Mapped m.dmem (F m + BitVec.ofNat 64 264) 24 := by rw [f_b0]; exact b0m.shift (by decide)
  have cN : NoWrap (F m + BitVec.ofNat 64 264) 24 := by
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by rw [hf]; omega), hf]
    omega
  have oMN : Mapped st1.data.dmem O (200 * nrows m) ∧ NoWrap O (200 * nrows m) := by
    by_cases hn : 200 * nrows m = 0
    · rw [hn]; exact ⟨fun i hi => absurd hi (by omega), by unfold NoWrap; have := O.isLt; omega⟩
    · exact ⟨(oO.2 hn).2.2.1, (oO.2 hn).2.2.2.1⟩
  have hD : KoD D V m st1.data O := by
    refine ⟨c0, ?_, ?_, ?_, h.ck.inSz, by rw [hdx]; exact cM.of_kept hk1, by rw [hdx]; exact cN,
      fun p hp => by rw [hdx] at hp; exact mapAt cM hp, fun p hp => koKeep hk hT1.kk.kp hp, oMN.1, oMN.2,
      fun p hp => oO.none hp, cp1, hk, ?_⟩
    · rw [cw 8 (by decide), wd 272 (by decide), a_280]; rfl
    · rw [cw 16 (by decide), wd 280 (by decide), a_288]; exact hA.r15
    · unfold DispatchKit.nOf
      have hr15 : (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 293)).toBitVec).regs .r15 =
          BitVec.ofNat 64 (nrows m) := hA.r15
      rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ a_di]
      simp only [Sym.eval, hr15, BinOp.apply, low_W64, ext_W64,
        show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl]
      have hsr : ∀ (x : BitVec 64) (s : Nat), (x.ushiftRight s).toNat = x.toNat / 2 ^ s := fun x s => by
        rw [show x.ushiftRight s = x >>> s from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      simp only [hsr, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
      omega_only [hb200]
    · unfold DispatchKit.callOf
      rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ a_si]
      have hz := hk.lab
      have e : (Sym.un .trunc .W32 (.label X86.Code.F.New_call_9.sym)).eval
          (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 293)).toBitVec) =
            (Labels.label X86.Code.F.New_call_9.sym).toBitVec := by
        apply BitVec.eq_of_toNat_eq
        show (UnOp.apply .trunc .W32 (Labels.label X86.Code.F.New_call_9.sym).toBitVec).toNat = _
        simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
        omega
      rw [e]
      rfl
  -- `dispatch`'s precondition.
  obtain ⟨wStk, wAl, wIn, wWin, wFr⟩ := dwin h hsp1 hk1 (S := 2160) (by decide)
  have hout : ∀ s e p, DispatchKit.Family.out (koF m V O) st1.data s e p → s < e →
      InRange O (200 * nrows m) p ∧ 200 * (s * 64) ≤ (p - O).toNat ∧
        (p - O).toNat < 200 * min (e * 64) (nrows m) := fun s e p ho _ => by
    obtain ⟨-, hp⟩ := ho
    have := ko_idx hb200 hp
    exact ⟨by unfold InRange; omega, this⟩
  have outNone : ∀ s e p, DispatchKit.Family.out (koF m V O) st1.data s e p → m.dmem.get? p = none :=
    fun s e p ho => by
      by_cases hse : s < e
      · exact oO.none (hout s e p ho hse).1
      · obtain ⟨-, hp⟩ := ho
        have := ko_idx hb200 hp
        omega
  have hPre : DispatchKit.Pre D (koF m V O) st1.data := by
    refine ⟨wStk, wAl, hm1.df.trans (hT.kk.cf.df.trans h.df), fun p hp hx => ?_, fun s e p hs he ho => ?_,
      fun s1 e1 s2 e2 p h1 hle h2 he ho1 ho2 => ?_, koTasks h9 hD⟩
    · obtain ⟨hW, hmp, hlt⟩ := wIn p hp
      rcases hx with (hc | hro) | ho
      · rw [hdx] at hc
        have := (inRange_iff cN).mp hc
        rw [toNat_add_ofNat _ _ (by rw [hf]; omega)] at this
        omega
      · exact (hk.ro p hro).2.1 hW
      · rw [outNone _ _ p ho] at hmp
        exact absurd hmp (by decide)
    · obtain ⟨hI, h1, h2⟩ := hout s e p ho hs
      have hn := hD.nn
      refine ⟨⟨Nat.le_refl _, ?_⟩, fun hx => ?_⟩
      · have hnw : NoWrap O (200 * nrows m) := hD.oNw
        have he' := ho.1
        rw [hn] at he'
        unfold Rg
        rw [Nat.zero_mul, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, hn]
        unfold InRange
        omega
      · have h0 := oO.none hI
        rcases hx with hc | hro
        · have := hD.cEnt p hc
          rw [h0] at this
          exact absurd this (by decide)
        · have := (hk.ro p hro).1
          rw [h0] at this
          exact absurd this (by decide)
    · obtain ⟨-, a1, a2⟩ := hout s1 e1 p ho1 h1
      obtain ⟨-, b1, b2⟩ := hout s2 e2 p ho2 h2
      have : e1 * 64 ≤ s2 * 64 := Nat.mul_le_mul_right _ hle
      omega
  have offs : ∀ p ∈ ws m ++ (LV m G Q Wp P cap ++ LO m I O), 16 ≤ p.1 ∧ p.1 ≤ 744 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact wsx_off p (List.mem_append_left _ hp)
    · rcases List.mem_append.mp hp with hp | hp
      · exact lv_off p hp
      · simp only [LO, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> simp
  have cf1' : CallFrame m (F m) (ws m ++ (LV m G Q Wp P cap ++ LO m I O)) st1.data := cf1
  refine DispatchKit.dispatch_step hd (koF m V O) cf1' hpc1 hPre (fun p hp j hj hx => ?_)
    fun st2 hpc2 hsp2 hpost hcf2 hcs => ?_
  · obtain ⟨hs, -, -⟩ := frameByteR h (offs p hp) hj
    rcases hx with ho | hw
    · rw [outNone _ _ _ ho] at hs
      exact absurd hs (by decide)
    · exact wFr p.1 j (offs p hp).1 (offs p hp).2 hj hw
  -- Back at 293.
  obtain ⟨hj, hfr2, hsv2⟩ := hpost
  have hX : ∀ a, (DispatchKit.Family.out (koF m V O) st1.data 0 (DispatchKit.nOf st1.data) a ∨
      DispatchKit.Win D (koF m V O) st1.data a) →
      InRange O (200 * nrows m) a ∨ (InRange (W D m) (wN D) a ∧ (m.dmem.get? a).isSome) := fun a ha => by
    rcases ha with ho | hw
    · by_cases hn0 : DispatchKit.nOf st1.data = 0
      · obtain ⟨-, hp'⟩ := ho
        have := ko_idx hb200 hp'
        rw [hn0] at this
        omega
      · exact .inl (hout 0 _ _ ho (by omega)).1
    · exact .inr ⟨wWin a hw, (wIn a (inMono hw (by show D + 2160 ≤ D + 2160 + 8; omega))).2.1⟩
  have hT2 := TK.write h hT1 ⟨fun p hp => hcf2.words p (List.mem_append_left _ hp), hcf2.df, hcf2.kept⟩
    (fun p hp => hcf2.words p (List.mem_append_right _ hp)) hsv2.2.1 hfr2 (b := O) (nb := 200 * nrows m) (by simp)
    hX
  have inp2 := inAt_keep inp1 (fun i hi => by
    have hnz : 200 * nrows m ≠ 0 := by omega
    obtain ⟨-, -, -, inw, -, -⟩ := iO.2 hnz
    obtain ⟨-, -, -, onw, -, -⟩ := oO.2 hnz
    have hIO : Apart I (200 * nrows m) O (200 * nrows m) := by
      have p2 := (List.pairwise_append.mp hT1.kk.dj).2.1
      exact (List.pairwise_cons.mp p2).1 (O, 200 * nrows m) (by simp) hnz hnz
    exact bufKeep inw hfr2 (fun a hx hin => by
      rcases hX a hx with hx | ⟨-, hs⟩
      · exact apX hIO inw onw hin hx
      · rw [iO.none hin] at hs
        exact absurd hs (by decide)) i hi)
  have c12 : ∀ q ∈ [Reg64.r12, .r13, .r15], reg st2.data q = reg st.data q := fun q hq =>
    (hcs q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> rfl)).trans (keepR' hm1 a_k (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> simp))
  refine .done _ ⟨hpc2, hsp2.trans (by rw [hsp1]; exact fB hN), (c12 .r12 (by simp)).trans hA.r12,
    (c12 .r13 (by simp)).trans hA.r13, (c12 .r15 (by simp)).trans hA.r15,
    (hcs .rbx rfl).trans ((hm1.regs .rbx _ a_bx).trans rfl), hT2, inp2, koJoin hD hj⟩

end

end

end X86.Pilot.LayoutBuild
