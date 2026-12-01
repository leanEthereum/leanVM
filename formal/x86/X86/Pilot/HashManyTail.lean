module

public import X86.Pilot.HashManyBlock
public import X86.Cfg.Tac

/-!
# Pilot: `hash_many_from_state_uninit`, the tail's whole words (setup)

Past the blocks (`tstart`), and a word turn's environment, frame and lanes for any block index (`xwf`, `xld`, `xxt`,
`xpost`), the tail's turns using block `nb` (`ew_match`, its start state `SW`: lane `i` at RDI).
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a

@[expose] public section

section
variable [XHostV]

/-- **Past the blocks**: the tail's first word, or past the tail's words when `w = 0`. -/
theorem tstart {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState)
    (hC : C107 k m g st) : Eventually (stepX) (fun st' => W117 k m g 0 st' ∨ B147 k m g st') st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hC.gc
  have hk : Kept m.dmem st.data.dmem := hgc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2112) (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  let E := Env.ofMachine st.data [(G m, 2112), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by simp only [E]; env_wf
  have hm0 : Match E (init [2112, 56] [(.rsp, .ptr 0 1024)]) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hgc.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm), trivial⟩ trivial trivial trivial
  have hm : Match E SF st.data := hm0.withAlign (r := 0) (k := 5) (by align_omega)
  have hcs : ∀ o v, (o, v) ∈ cs m ++ gw m g → o + 8 ≤ 2112 → E.load 0 o 8 = v :=
    fun o v h ho => (load_eq (r := 0) rfl hmG ho).trans (hgc.cc.word_at h)
  have hw : E.load 0 1176 8 = BitVec.ofNat 64 (32 * wOf m) := hcs _ _ (by simp [cs, gw]) (by decide)
  have h88 : (Sym.load 0 1088 8).eval E = F m + BitVec.ofNat 64 (1088 + 32 * wOf m) :=
    hcs _ _ (by simp [cs, gw]) (by decide)
  have hwl : wOf m < 17 := by unfold wOf; omega
  refine walk_then hp wC hwf (by walk_ret) hC.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · ok_split wC_0 with hmem hsp h14 hkp hv1
    have hw0 : wOf m = 0 := by leaf_nat hc [hw]
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
    refine ⟨hpc', GC.step hpre hgc ⟨hd ▸ hgc.cf.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩
      ⟨hd ▸ hgc.cc.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩
      ((hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024)) (hkq .rbp (by simp)) (hkq .r12 (by simp))
      (hkq .r13 (by simp)) (hkq .rbx (by simp)) (SameOutside.of_eq hd (fun _ => False)) (fun _ h => h.elim),
      ⟨hd ▸ hC.c2.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩, (hkq .r15 (by simp)).trans hC.r15,
      (hm'.regs .r14 _ h14).trans h88, (hm'.vregs _ _ hv1).trans eval_zeroLanes, ?_⟩
    rw [hd, hw0]
    intro j hj s hs
    rw [hC.st j hj s hs]
    simp [stK]
  · ok_split wC_1 with hmem hsp h14 hax hcx hdx hdi hkp hv1
    have hw0 : 0 < wOf m := by leaf_nat hc [hw]
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
    refine ⟨hpc', GC.step hpre hgc ⟨hd ▸ hgc.cf.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩
      ⟨hd ▸ hgc.cc.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩
      ((hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024)) (hkq .rbp (by simp)) (hkq .r12 (by simp))
      (hkq .r13 (by simp)) (hkq .rbx (by simp)) (SameOutside.of_eq hd (fun _ => False)) (fun _ h => h.elim),
      ⟨hd ▸ hC.c2.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩, (hkq .r15 (by simp)).trans hC.r15, hw0,
      (hm'.regs .rax _ hax).trans ?_, (hm'.regs .rcx _ hcx).trans ?_, (hm'.regs .rdx _ hdx).trans ?_,
      (hm'.regs .rdi _ hdi).trans ?_, (hm'.regs .r14 _ h14).trans h88, (hm'.vregs _ _ hv1).trans eval_zeroLanes, ?_⟩
    · exact hcs _ _ (by simp [cs, gw]) (by decide)
    · exact hcs _ _ (by simp [cs, gw]) (by decide)
    · exact hcs _ _ (by simp [cs, gw]) (by decide)
    · exact (eval_ptr rfl 2112).trans (by rw [fo])
    · rw [hd]
      intro j hj s hs
      rw [hC.st j hj s hs]
      simp [stK]

/-- A word turn's places, for any block index whose word `i` lies in the inputs. -/
theorem xplaces {m : MachineData} (hpre : Pre m) {g b i : Nat} {st : MachineState} (hgc : GC m g st)
    (hlim : 136 * b + 8 * i + 8 ≤ lenOf m) : 4 * (g * lenOf m) + 4 * lenOf m ≤ dlenOf m ∧ 4 * lenOf m < 2 ^ 64 ∧
      (∀ s < 4, (lw m g b i s).toNat = (datOf m).toNat + 4 * (g * lenOf m) + s * lenOf m + (136 * b + 8 * i)) ∧
      (∀ s < 4, Mapped st.data.dmem (lw m g b i s) 8) := by
  have P := pn hpre
  have hlt := hgc.lt
  have hgl : (4 * g + 4) * lenOf m ≤ dlenOf m := by rw [P.dl]; exact Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.mul_assoc] at hgl
  have := P.d1
  exact ⟨hgl, by omega, fun s hs => inpG_nat hpre hlt hs (by omega),
    fun s hs => (mapIn hpre hgc.cf.kept (i := 4 * g + s) (by omega) hlim).1⟩

theorem xwf (k : Nat) {m : MachineData} (hpre : Pre m) {g b i : Nat} {st : MachineState} (hgc : GC m g st)
    (hil : i < 17) (hlim : 136 * b + 8 * i + 8 ≤ lenOf m) : (EK k m st.data g b i).WF := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  obtain ⟨hgl, h4L, he, hmL⟩ := xplaces hpre hgc hlim
  have hk := hgc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2944) (by decide)
  have hmG2 : Mapped st.data.dmem (G m) 2112 := hmG.mono (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have g0 := hnG
  unfold NoWrap at g0
  have hmI : Mapped st.data.dmem (G m + BitVec.ofNat 64 (2112 + 32 * i)) 32 := hmG.shift (by omega)
  have eI : (G m + BitVec.ofNat 64 (2112 + 32 * i)).toNat = (G m).toNat + (2112 + 32 * i) :=
    toNat_add_ofNat _ _ (by omega)
  have hm0 := hmL 0 (by decide)
  have hm1 := hmL 1 (by decide)
  have hm2 := hmL 2 (by decide)
  have hm3 := hmL 3 (by decide)
  have e0 := he 0 (by decide)
  have e1 := he 1 (by decide)
  have e2 := he 2 (by decide)
  have e3 := he 3 (by decide)
  have d1 := P.d1
  have dT := P.dT
  simp only [EK]
  env_wf

/-- The inputs' words of the turn, as the entry's. -/
theorem xld (k : Nat) {m : MachineData} (hpre : Pre m) {g b i : Nat} {st : MachineState} (hgc : GC m g st)
    (hlim : 136 * b + 8 * i + 8 ≤ lenOf m) :
    ∀ s < 4, (EK k m st.data g b i).load (3 + s) 0 8 = Bk m (4 * g + s) b i := by
  obtain ⟨hgl, h4L, he, hmL⟩ := xplaces hpre hgc hlim
  have hlt := hgc.lt
  intro s hs
  have key : ([(G m, 2112), (SA m, 56), (G m + BitVec.ofNat 64 (2112 + 32 * i), 32), (lw m g b i 0, 8),
      (lw m g b i 1, 8), (lw m g b i 2, 8), (lw m g b i 3, 8)][3 + s]? = some (lw m g b i s, 8)) →
      (EK k m st.data g b i).load (3 + s) 0 8 = Bk m (4 * g + s) b i := fun hr => by
    rw [EK, load_eq (r := 3 + s) hr (hmL s hs) (by decide), BitVec.add_zero]
    exact datW hpre hgc.frame (by omega) (i := 4 * g + s) (by omega) hlim
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl
  · exact key rfl
  · exact key rfl
  · exact key rfl
  · exact key rfl

/-- A turn's writes, in the scratch words and lane `i`. -/
theorem xxt {k : Nat} {m : MachineData} (hpre : Pre m) {g b i : Nat} {st : MachineState} (hgc : GC m g st)
    (hil : i < 17) (hlim : 136 * b + 8 * i + 8 ≤ lenOf m)
    {S : SState} {st' : MachineState} (hm' : Match (EK k m st.data g b i) S st'.data) {lim : List (Nat × Nat × Nat)}
    (hww : writesWithin S lim = true)
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ 1016 ≤ q.2.1 ∧ q.2.2 ≤ 1376) ∨ (q.1 = 2 ∧ q.2.2 ≤ 32)) :
    SameOutside st.data.dmem st'.data.dmem (Xt m i) := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hnG := (mapG hpre hgc.cf.kept (n := 2944) (by decide)).2
  unfold NoWrap at hnG
  have eI : (G m + BitVec.ofNat 64 (2112 + 32 * i)).toNat = (G m).toNat + (2112 + 32 * i) :=
    toNat_add_ofNat _ _ (by omega)
  refine ((hm'.sameOutside_within (xwf k hpre hgc hil hlim) hww).mono fun a ⟨q, hq, b', sz, hb, h1, h2⟩ => ?_)
  rcases hl q hq with ⟨h0, hlo, hhi⟩ | ⟨h0, hhi⟩
  · rw [h0] at hb
    simp only [EK, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    left
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [h0] at hb
    simp only [EK, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    right
    rw [inRange_iff (by rw [eI]; omega), eI]
    rw [eI] at h1 h2
    omega

/-- The states' lanes after a turn: lane `i` XORed with the inputs' words. -/
theorem xpost {k : Nat} {m : MachineData} (hpre : Pre m) {g b i : Nat} {st : MachineState} (hgc : GC m g st)
    (hil : i < 17) (hlim : 136 * b + 8 * i + 8 ≤ lenOf m)
    (hst : StAt m st.data.dmem fun s j => stK m (4 * g + s) b i j)
    {S : SState} {st' : MachineState} (hm' : Match (EK k m st.data g b i) S st'.data) (hx : xorOk S = true)
    (hr : S.regions = [2112, 56, 32, 8, 8, 8, 8]) (hf : SameOutside st.data.dmem st'.data.dmem (Xt m i)) :
    StAt m st'.data.dmem fun s j => stK m (4 * g + s) b (i + 1) j := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  obtain ⟨hmG, hnG⟩ := mapG hpre hgc.cf.kept (n := 2944) (by decide)
  have g0 := hnG
  unfold NoWrap at g0
  have hmI : Mapped st.data.dmem (G m + BitVec.ofNat 64 (2112 + 32 * i)) 32 := hmG.shift (by omega)
  have eI : (G m + BitVec.ofNat 64 (2112 + 32 * i)).toNat = (G m).toNat + (2112 + 32 * i) :=
    toNat_add_ofNat _ _ (by omega)
  have hwf := xwf k hpre hgc hil hlim
  intro j hj s hs
  by_cases hji : j = i
  · subst hji
    rw [fo, show 1024 + (1088 + 32 * j + 8 * s) = 2112 + 32 * j + 8 * s by omega, add_ofNat_add,
      hm'.word hwf (r := 2) (sz := 32) (by rw [hr]; rfl) rfl (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp hx s (List.mem_range.mpr hs))]
    show BinOp.apply .xor .W64 ((EK k m st.data g b j).load 2 (8 * s) 8) ((EK k m st.data g b j).load (3 + s) 0 8) = _
    rw [xld k hpre hgc hlim s hs,
      show (EK k m st.data g b j).load 2 (8 * s) 8 = _ from load_eq (r := 2) rfl hmI (by omega)]
    have hw := hst j hj s hs
    rw [fo, show 1024 + (1088 + 32 * j + 8 * s) = 2112 + 32 * j + 8 * s by omega, add_ofNat_add] at hw
    rw [hw]
    simp only [stK, BinOp.apply, low_W64, ext_W64, Nat.lt_irrefl, ite_false, Nat.lt_succ_self, ite_true]
  · rw [hf.word fun t ht hin => ?_, hst j hj s hs]
    · unfold stK
      by_cases hlt : j < i
      · simp [hlt, show j < i + 1 by omega]
      · simp [hlt, show ¬j < i + 1 by omega]
    · rw [fo, ← add_ofNat_add] at hin
      rcases hin with h | h
      · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at h
        omega
      · rw [inRange_iff (by rw [eI]; omega), eI, toNat_add_ofNat _ _ (by omega)] at h
        omega

/-- The tail's word `i` lies in the inputs. -/
theorem wlim {k : Nat} {m : MachineData} {g i : Nat} {st : MachineState} (hW : W117 k m g i st) :
    136 * nbOf m + 8 * i + 8 ≤ lenOf m ∧ i < 17 := by
  have := hW.il
  unfold nbOf wOf at *
  omega

/-- A tail word's starting `Match`: lane `i` at RDI. -/
theorem ew_match {k : Nat} {m : MachineData} (hpre : Pre m) {g i : Nat} {st : MachineState}
    (hW : W117 k m g i st) : Match (EK k m st.data g (nbOf m) i) SW st.data := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  obtain ⟨hlim, hil⟩ := wlim hW
  obtain ⟨hgl, h4L, he, hmL⟩ := xplaces hpre hW.gc hlim
  have hnG := (mapG hpre hW.gc.cf.kept (n := 2944) (by decide)).2
  unfold NoWrap at hnG
  have eI : (G m + BitVec.ofNat 64 (2112 + 32 * i)).toNat = (G m).toNat + (2112 + 32 * i) :=
    toNat_add_ofNat _ _ (by omega)
  have e0 := he 0 (by decide)
  have e1 := he 1 (by decide)
  have e2 := he 2 (by decide)
  have e3 := he 3 (by decide)
  have hdxN : (st.data.regs.get64 .rdx).toNat =
      (datOf m).toNat + 4 * (g * lenOf m) + (136 * nbOf m + 8 * i) := by
    rw [hW.rdx]
    have := e0
    unfold lw at this
    simpa using this
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (lenOf m) := hW.gc.r12.trans (toN _)
  have hz0 : BitVec.ofInt 64 0 = 0#64 := by decide
  have hal : AllOf (fun p : Sym × Nat × Int =>
      p.1.eval (EK k m st.data g (nbOf m) i) = (EK k m st.data g (nbOf m) i).base p.2.1 + BitVec.ofInt 64 p.2.2)
      laneAs := by
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · show st.data.regs.get64 .rdx = (EK k m st.data g (nbOf m) i).base 3 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := lw m g (nbOf m) i 0) (n := 8) rfl, hz0, BitVec.add_zero]; exact hW.rdx
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .r12) =
        (EK k m st.data g (nbOf m) i).base 4 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := lw m g (nbOf m) i 1) (n := 8) rfl, hz0, BitVec.add_zero]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, hdxN, h12, BitVec.toNat_ofNat, e1]
      omega
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BinOp.apply .add .W64 (st.data.regs.get64 .r12)
        (st.data.regs.get64 .r12)) = (EK k m st.data g (nbOf m) i).base 5 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := lw m g (nbOf m) i 2) (n := 8) rfl, hz0, BitVec.add_zero]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, hdxN, h12, BitVec.toNat_ofNat, e2]
      omega
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BinOp.apply .add .W64 (st.data.regs.get64 .r12)
        (BinOp.apply .add .W64 (st.data.regs.get64 .r12) (st.data.regs.get64 .r12))) =
        (EK k m st.data g (nbOf m) i).base 6 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := lw m g (nbOf m) i 3) (n := 8) rfl, hz0, BitVec.add_zero]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, hdxN, h12, BitVec.toNat_ofNat, e3]
      omega
  have hdi : st.data.regs.get64 .rdi = (Sym.ptr 2 0).eval (EK k m st.data g (nbOf m) i) := by
    rw [hW.rdi, fo, show 1024 + (1088 + 32 * i) = 2112 + 32 * i by omega]
    exact (ptr0 rfl).symm
  have h0 : Match (EK k m st.data g (nbOf m) i) (init [2112, 56, 32, 8, 8, 8, 8] [(.rsp, .ptr 0 1024),
      (.rdi, .ptr 2 0)] [] [] laneAs) st.data := match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    ⟨hW.gc.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm), hdi, trivial⟩ trivial trivial hal
  exact ((h0.withAlign (r := 0) (k := 5) (by align_omega)).withAlign (r := 2) (k := 5) (by align_omega)).withVReg
    .mm1 (by rw [hW.z1]; exact eval_zeroLanes.symm)

end

end

end X86.Pilot.HashMany
