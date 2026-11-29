module

public import X86.Pilot.HashManyGroup

/-!
# Pilot: `hash_many_from_state_uninit`, a block's absorption

A word turn (`wK`): word `i` of block `b` of the four inputs XORed into lane `i` of the four states, its bounds checks
refuted; after word 16 `lanes::permute::<Avx2>` (`kturn`). Back from it, the next block's first word or past the
blocks (`knext`).
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.HashFromState (xorBlock)

@[expose] public section

theorem bvAdd (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]

theorem bvSub {a b : Nat} (h : b ≤ a) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]; exact ofNat_sub' a b h

theorem ultN {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem eqN {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact h this

theorem stA_eq (G : BitVec 64) (i : Nat) :
    BinOp.apply .add .W64 (G + BitVec.ofNat 64 1024) (BitVec.ofNat 64 (32 * i)) =
      G + BitVec.ofNat 64 (2112 + 32 * i) + BitVec.ofInt 64 (-1088) := by
  have h : BitVec.ofInt 64 (-1088) = -BitVec.ofNat 64 1088 := by decide
  rw [h, ← BitVec.sub_eq_add_neg, BitVec.eq_sub_iff_add_eq]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

/-- Input `4 g + s`'s place as a number. -/
theorem inpG_nat {m : MachineData} [Host] (hpre : Pre m) {g s o : Nat} (hg : 4 * g + 4 ≤ nOf m) (hs : s < 4)
    (ho : o ≤ lenOf m) :
    (inp m (4 * g + s) + BitVec.ofNat 64 o).toNat = (datOf m).toNat + 4 * (g * lenOf m) + s * lenOf m + o := by
  rw [inpo_nat hpre (by omega) ho, Nat.add_mul, Nat.mul_assoc]
  omega

/-- A trap's test `X > Y`, false. -/
theorem gtFalse [Labels] {E : Env} {X Y : Sym} {a b : Nat} (hX : X.eval E = BitVec.ofNat 64 a)
    (hY : Y.eval E = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≤ b) :
    (SBool.and (SBool.not (SBool.cmp .ult .W64 X Y)) (SBool.not (SBool.cmp .eq .W64 X Y))).eval E = false := by
  simp only [SBool.eval, hX, hY, ultN ha hb, eqN ha hb]
  by_cases h' : a = b
  · simp [h']
  · simp [show a < b by omega]

/-- A trap's test `X < c`, false. -/
theorem ltFalse [Labels] {E : Env} {X : Sym} {a c : Nat} (hX : X.eval E = BitVec.ofNat 64 a) (ha : a < 2 ^ 64)
    (hc : c < 2 ^ 64) (h : c ≤ a) : (SBool.cmp .ult .W64 X (.lit c)).eval E = false := by
  simp only [SBool.eval, Sym.eval, hX, ultN ha hc, decide_eq_false_iff_not]
  omega

/-- The data words of block `b`'s word `i`, region `3 + s`. -/
def lw (m : MachineData) (g b i s : Nat) : BitVec 64 := inp m (4 * g + s) + BitVec.ofNat 64 (136 * b + 8 * i)

section
variable [Host]

/-- The block loop's words at 192, 16 and 48. -/
def kw (m : MachineData) (b : Nat) : List (Nat × BitVec 64) :=
  [(1216, BitVec.ofNat 64 (b + 1)), (1040, BitVec.ofNat 64 (136 * b)), (1072, BitVec.ofNat 64 (5 * lenOf m - 136 * b))]

/-- What a word turn writes: the scratch words, lane `i` of the states. -/
def Xt (m : MachineData) (i : Nat) (p : BitVec 64) : Prop :=
  InRange (G m + BitVec.ofNat 64 1016) 360 p ∨ InRange (G m + BitVec.ofNat 64 (2112 + 32 * i)) 32 p

theorem xt_T {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < 25) {p : BitVec 64} (h : Xt m i p) :
    InRange (T m) 3024 p := h.elim (gT hpre (by omega)) (gT hpre (by omega))

/-- A block's word turn's environment: the frame, the pushes, lane `i` of the states, the four inputs' words. -/
def EK (k : Nat) (m d : MachineData) (g b i : Nat) : Env :=
  Env.ofMachine d [(G m, 2112), (SA m, 56), (G m + BitVec.ofNat 64 (2112 + 32 * i), 32), (lw m g b i 0, 8),
    (lw m g b i 1, 8), (lw m g b i 2, 8), (lw m g b i 3, 8)] (fun _ => 0) (Host.addrOf (k + 240)).toBitVec

theorem kplaces {k : Nat} {m : MachineData} (hpre : Pre m) {g b i : Nat} {st : MachineState}
    (hK : K207 k m g b i st) : 136 * b + 8 * i + 8 ≤ lenOf m ∧ 4 * (g * lenOf m) + 4 * lenOf m ≤ dlenOf m ∧
      4 * lenOf m < 2 ^ 64 ∧
      (∀ s < 4, (lw m g b i s).toNat = (datOf m).toNat + 4 * (g * lenOf m) + s * lenOf m + (136 * b + 8 * i)) ∧
      (∀ s < 4, Mapped st.data.dmem (lw m g b i s) 8) := by
  have P := pn hpre
  have hlt := hK.gc.lt
  have hbl := hK.bl
  have hil := hK.il
  have hb17 : 136 * b + 8 * i + 8 ≤ lenOf m := by unfold nbOf at hbl; omega
  have hgl : (4 * g + 4) * lenOf m ≤ dlenOf m := by rw [P.dl]; exact Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.mul_assoc] at hgl
  have := P.d1
  exact ⟨hb17, hgl, by omega, fun s hs => inpG_nat hpre hlt hs (by omega),
    fun s hs => (mapIn hpre hK.gc.cf.kept (i := 4 * g + s) (by omega) hb17).1⟩

theorem ek_wf {k : Nat} {m : MachineData} (hpre : Pre m) {g b i : Nat} {st : MachineState}
    (hK : K207 k m g b i st) : (EK k m st.data g b i).WF := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  obtain ⟨hb17, hgl, h4L, he, hmL⟩ := kplaces hpre hK
  have hk := hK.gc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2944) (by decide)
  have hmG2 : Mapped st.data.dmem (G m) 2112 := hmG.mono (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have g0 := hnG
  unfold NoWrap at g0
  have hil := hK.il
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

theorem ek_match {k : Nat} {m : MachineData} (hpre : Pre m) {g b i : Nat} {st : MachineState}
    (hK : K207 k m g b i st) : Match (EK k m st.data g b i) SK st.data := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  obtain ⟨hb17, hgl, h4L, he, hmL⟩ := kplaces hpre hK
  have hil := hK.il
  have hnG := (mapG hpre hK.gc.cf.kept (n := 2944) (by decide)).2
  unfold NoWrap at hnG
  have eI : (G m + BitVec.ofNat 64 (2112 + 32 * i)).toNat = (G m).toNat + (2112 + 32 * i) :=
    toNat_add_ofNat _ _ (by omega)
  have e0 := he 0 (by decide)
  have e1 := he 1 (by decide)
  have e2 := he 2 (by decide)
  have e3 := he 3 (by decide)
  have hdxN : (st.data.regs.get64 .rdx).toNat = (datOf m).toNat + 4 * (g * lenOf m) + (136 * b + 8 * i) := by
    rw [hK.rdx]
    have := e0
    unfold lw at this
    simpa using this
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (lenOf m) := hK.gc.r12.trans (toN _)
  have hz0 : BitVec.ofInt 64 0 = 0#64 := by decide
  have hal : AllOf (fun p : Sym × Nat × Int =>
      p.1.eval (EK k m st.data g b i) = (EK k m st.data g b i).base p.2.1 + BitVec.ofInt 64 p.2.2)
      ((stA, 2, -1088) :: laneAs) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
    · show BinOp.apply .add .W64 ((Sym.ptr 0 1024).eval (EK k m st.data g b i)) (st.data.regs.get64 .rdi) =
        (EK k m st.data g b i).base 2 + BitVec.ofInt 64 (-1088)
      rw [show (Sym.ptr 0 1024).eval (EK k m st.data g b i) = G m + BitVec.ofNat 64 1024 from eval_ptr rfl 1024,
        Env.base_eq (b := G m + BitVec.ofNat 64 (2112 + 32 * i)) (n := 32) rfl, hK.rdi]
      exact stA_eq _ _
    · show st.data.regs.get64 .rdx = (EK k m st.data g b i).base 3 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := lw m g b i 0) (n := 8) rfl, hz0, BitVec.add_zero]; exact hK.rdx
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .r12) =
        (EK k m st.data g b i).base 4 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := lw m g b i 1) (n := 8) rfl, hz0, BitVec.add_zero]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, hdxN, h12, BitVec.toNat_ofNat, e1]
      omega
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BinOp.apply .add .W64 (st.data.regs.get64 .r12)
        (st.data.regs.get64 .r12)) = (EK k m st.data g b i).base 5 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := lw m g b i 2) (n := 8) rfl, hz0, BitVec.add_zero]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, hdxN, h12, BitVec.toNat_ofNat, e2]
      omega
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BinOp.apply .add .W64 (st.data.regs.get64 .r12)
        (BinOp.apply .add .W64 (st.data.regs.get64 .r12) (st.data.regs.get64 .r12))) =
        (EK k m st.data g b i).base 6 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := lw m g b i 3) (n := 8) rfl, hz0, BitVec.add_zero]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, hdxN, h12, BitVec.toNat_ofNat, e3]
      omega
  have h0 : Match (EK k m st.data g b i) (init [2112, 56, 32, 8, 8, 8, 8] [(.rsp, .ptr 0 1024)] [] []
      ((stA, 2, -1088) :: laneAs)) st.data := match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    ⟨hK.gc.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm), trivial⟩ trivial trivial hal
  exact ((h0.withAlign (r := 0) (k := 5) (by align_omega)).withAlign (r := 2) (k := 5) (by align_omega)).withVReg
    .mm1 (by rw [hK.z1]; exact eval_zeroLanes.symm)

/-- The inputs' words of the turn, as the entry's. -/
theorem ek_ld {k : Nat} {m : MachineData} (hpre : Pre m) {g b i : Nat} {st : MachineState} (hK : K207 k m g b i st) :
    ∀ s < 4, (EK k m st.data g b i).load (3 + s) 0 8 = Bk m (4 * g + s) b i := by
  obtain ⟨hb17, hgl, h4L, he, hmL⟩ := kplaces hpre hK
  have hlt := hK.gc.lt
  intro s hs
  have key : ([(G m, 2112), (SA m, 56), (G m + BitVec.ofNat 64 (2112 + 32 * i), 32), (lw m g b i 0, 8),
      (lw m g b i 1, 8), (lw m g b i 2, 8), (lw m g b i 3, 8)][3 + s]? = some (lw m g b i s, 8)) →
      (EK k m st.data g b i).load (3 + s) 0 8 = Bk m (4 * g + s) b i := fun hr => by
    rw [EK, load_eq (r := 3 + s) hr (hmL s hs) (by decide), BitVec.add_zero]
    exact datW hpre hK.gc.frame (by omega) (i := 4 * g + s) (by omega) hb17
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl
  · exact key rfl
  · exact key rfl
  · exact key rfl
  · exact key rfl

/-- A turn's writes, in the scratch words and lane `i`. -/
theorem ek_xt {k : Nat} {m : MachineData} (hpre : Pre m) {g b i : Nat} {st : MachineState} (hK : K207 k m g b i st)
    {S : SState} {st' : MachineState} (hm' : Match (EK k m st.data g b i) S st'.data) {lim : List (Nat × Nat × Nat)}
    (hww : writesWithin S lim = true)
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ 1016 ≤ q.2.1 ∧ q.2.2 ≤ 1376) ∨ (q.1 = 2 ∧ q.2.2 ≤ 32)) :
    SameOutside st.data.dmem st'.data.dmem (Xt m i) := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hil := hK.il
  have hnG := (mapG hpre hK.gc.cf.kept (n := 2944) (by decide)).2
  unfold NoWrap at hnG
  have eI : (G m + BitVec.ofNat 64 (2112 + 32 * i)).toNat = (G m).toNat + (2112 + 32 * i) :=
    toNat_add_ofNat _ _ (by omega)
  refine ((hm'.sameOutside_within (ek_wf hpre hK) hww).mono fun a ⟨q, hq, b', sz, hb, h1, h2⟩ => ?_)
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
theorem ek_post {k : Nat} {m : MachineData} (hpre : Pre m) {g b i : Nat} {st : MachineState} (hK : K207 k m g b i st)
    {S : SState} {st' : MachineState} (hm' : Match (EK k m st.data g b i) S st'.data) (hx : xorOk S = true)
    (hr : S.regions = [2112, 56, 32, 8, 8, 8, 8]) (hf : SameOutside st.data.dmem st'.data.dmem (Xt m i)) :
    StAt m st'.data.dmem fun s j => stK m (4 * g + s) b (i + 1) j := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hil := hK.il
  obtain ⟨hmG, hnG⟩ := mapG hpre hK.gc.cf.kept (n := 2944) (by decide)
  have g0 := hnG
  unfold NoWrap at g0
  have hmI : Mapped st.data.dmem (G m + BitVec.ofNat 64 (2112 + 32 * i)) 32 := hmG.shift (by omega)
  have eI : (G m + BitVec.ofNat 64 (2112 + 32 * i)).toNat = (G m).toNat + (2112 + 32 * i) :=
    toNat_add_ofNat _ _ (by omega)
  have hwf := ek_wf hpre hK
  intro j hj s hs
  by_cases hji : j = i
  · subst hji
    rw [fo, show 1024 + (1088 + 32 * j + 8 * s) = 2112 + 32 * j + 8 * s by omega, add_ofNat_add,
      hm'.word hwf (r := 2) (sz := 32) (by rw [hr]; rfl) rfl (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp hx s (List.mem_range.mpr hs))]
    show BinOp.apply .xor .W64 ((EK k m st.data g b j).load 2 (8 * s) 8) ((EK k m st.data g b j).load (3 + s) 0 8) = _
    rw [ek_ld hpre hK s hs, show (EK k m st.data g b j).load 2 (8 * s) 8 = _ from load_eq (r := 2) rfl hmI (by omega)]
    have hw := hK.st j hj s hs
    rw [fo, show 1024 + (1088 + 32 * j + 8 * s) = 2112 + 32 * j + 8 * s by omega, add_ofNat_add] at hw
    rw [hw]
    simp only [stK, BinOp.apply, low_W64, ext_W64, Nat.lt_irrefl, ite_false, Nat.lt_succ_self, ite_true]
  · rw [hf.word fun t ht hin => ?_, hK.st j hj s hs]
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

theorem kwCF {k : Nat} {m : MachineData} {g b i : Nat} {st : MachineState} (hK : K207 k m g b i st) :
    CallFrame m (G m) (kw m b) st.data := by
  refine ⟨fun p hp => ?_, hK.gc.cf.df, hK.gc.cf.kept⟩
  simp only [kw, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact hK.w192
  · exact hK.w16
  · exact hK.w48

/-- Back at the head, word `i + 1`. -/
theorem kloop {k : Nat} {m : MachineData} (hpre : Pre m) {g b i : Nat} {st : MachineState} (hK : K207 k m g b i st)
    (hi16 : i + 1 < 17) {st' : MachineState} (hm' : Match (EK k m st.data g b i) wK.S8 st'.data)
    (hpc' : st'.pc = Host.addrOf (k + 207)) : K207 k m g b (i + 1) st' := by
  have hgc := hK.gc
  have hwf := ek_wf hpre hK
  obtain ⟨hb17, hgl, h4L, he, hmL⟩ := kplaces hpre hK
  ok_split wK_8 with hax' hcx' hdx' hdi' hsp hkp hv1 hxor hww hr
  have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf := ek_xt hpre hK hm' hww (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ⟨rfl, by decide, by decide⟩
    · exact .inr ⟨rfl, by decide⟩)
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hil := hK.il
  have g0 := (mapG hpre hgc.cf.kept (n := 2944) (by decide)).2
  unfold NoWrap at g0
  have eI : (G m + BitVec.ofNat 64 (2112 + 32 * i)).toNat = (G m).toNat + (2112 + 32 * i) :=
    toNat_add_ofNat _ _ (by omega)
  have hkw' : CallFrame m (G m) (kw m b) st'.data :=
    (kwCF hK).walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap)
  refine ⟨hpc', GC.step hpre hgc (hgc.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap))
    (hgc.cc.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap))
    ((hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024)) (hkq .rbp (by simp)) (hkq .r12 (by simp))
    (hkq .r13 (by simp)) (hkq .rbx (by simp)) hf (fun p h => xt_T hpre (by omega) h),
    hK.c2.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap), (hkq .r15 (by simp)).trans hK.r15, hK.bl, hi16,
    (hm'.regs .rax _ hax').trans ?_, (hm'.regs .rcx _ hcx').trans ?_, (hm'.regs .rdx _ hdx').trans ?_,
    (hm'.regs .rdi _ hdi').trans ?_, (hkq .r14 (by simp)).trans hK.r14, (hm'.vregs _ _ hv1).trans eval_zeroLanes,
    hkw'.word_at (by simp [kw]), hkw'.word_at (by simp [kw]), hkw'.word_at (by simp [kw]),
    ek_post hpre hK hm' hxor hr hf⟩
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .rax) = _
    rw [hK.rax, bvAdd]; congr 1; omega
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (st.data.regs.get64 .rcx) = _
    rw [hK.rcx]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .rdx) = _
    rw [hK.rdx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  · show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BitVec.ofNat 64 32) = _
    rw [hK.rdi, bvAdd]
    congr 1

omit [Host] in
theorem mask_len (k : Nat) : (maskBytes k).length = 32 := by
  simp [maskBytes, X86.Pilot.KeccakF.leBytes]
  rfl

omit [Host] in
/-- The permutation's input: lane `j` of state `s` block `b`'s words XORed into the rate. -/
theorem at_xor {d : MachineData} {m : MachineData} {i' b : Nat} {s : Nat}
    (h : ∀ j < 25, word d.dmem (X86.Pilot.KeccakF.a d + BitVec.ofNat 64 (32 * j + 8 * s)) = stK m i' b 17 j) :
    PermuteAvx2.At d s = xorBlock (Ab m i' b) (Bk m i' b) := by
  apply Vector.ext
  intro j hj
  simp [PermuteAvx2.At, xorBlock, Vector.getElem_ofFn, h j hj, stK]

/-- **Block `b`'s permutation**: from word 16's turn, `permute::<Avx2>`; the states are block `b + 1`'s. -/
theorem kcall {k : Nat} (hpm : Spec (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Post)
    {m : MachineData} (hpre : Pre m) {g b i : Nat} {st : MachineState} (hK : K207 k m g b i st) (hi : i = 16)
    {st1 : MachineState} (hm1 : Match (EK k m st.data g b i) wK.S9 st1.data)
    (hpc1 : Stop.Ok (EK k m st.data g b i) k st1 (.call permL 240)) :
    Eventually (step1 Host.exe) (A240 k m g b) st1 := by
  subst hi
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hK.gc
  have hk := hgc.cf.kept
  have hwf := ek_wf hpre hK
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2944) (by decide)
  have g0 := hnG
  unfold NoWrap at g0
  have eI : (G m + BitVec.ofNat 64 (2112 + 32 * 16)).toNat = (G m).toNat + (2112 + 32 * 16) :=
    toNat_add_ofNat _ _ (by omega)
  ok_split wK_9 with hdi hsp hkp hxor hww hr
  have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := ek_xt hpre hK hm1 hww (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl ⟨rfl, by decide, by decide⟩
    · exact .inl ⟨rfl, by decide, by decide⟩
    · exact .inr ⟨rfl, by decide⟩)
  have hst1 := ek_post hpre hK hm1 hxor hr hf1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 := hgc.cf.walk hm1 hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap)
  have hcc1 := hgc.cc.walk hm1 hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap)
  have hc21 := hK.c2.walk hm1 hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap)
  have hkw1 := (kwCF hK).walk hm1 hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 1016 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 1016)
  have ha : X86.Pilot.KeccakF.a st1.data = G m + BitVec.ofNat 64 2112 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 2112)
  have hG1 : PermuteAvx2.G st1.data = G m + BitVec.ofNat 64 176 := by
    unfold PermuteAvx2.G
    rw [hsp1, show BitVec.ofNat 64 1016 = BitVec.ofNat 64 176 + BitVec.ofNat 64 840 by decide, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hfr1 : SameOutside m.dmem st1.data.dmem (Wr m (4 * g)) := wrK hgc.frame hf1 (fun p h => xt_T hpre (by omega) h)
  have hc4 : 4 * g ≤ nOf m := by have := hgc.lt; omega
  have rN := hpre.rcNw
  have m0N := hpre.m0Nw
  have m1N := hpre.m1Nw
  have rK := hpre.rcK
  have m0K := hpre.m0K
  have m1K := hpre.m1K
  unfold NoWrap at rN m0N m1N
  unfold Apart at rK m0K m1K
  have hP : PermuteAvx2.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, ?_, hpre.m0Nw, hpre.m0Al, ?_, hpre.m1Nw, hpre.m1Al, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, hpre.rcM0, hpre.rcM1, hpre.m0M1⟩ <;> try simp only [ha, hG1]
    · exact (hmG.shift (by omega)).of_kept hk1
    · exact hnG.shift (by omega) (by omega)
    · rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
    · exact (hmG.shift (by omega)).of_kept hk1
    · exact hnG.shift (by omega) (by omega)
    · exact tblK hpre hfr1 hc4 hpre.rcAt (by rw [X86.Pilot.KeccakF.rcBytes_length]; exact hpre.rcNw)
        (by rw [X86.Pilot.KeccakF.rcBytes_length]; exact hpre.rcK)
        (by rw [X86.Pilot.KeccakF.rcBytes_length]; exact hpre.rcO)
    · exact tblK hpre hfr1 hc4 hpre.m0At (by rw [mask_len]; exact hpre.m0Nw) (by rw [mask_len]; exact hpre.m0K)
        (by rw [mask_len]; exact hpre.m0O)
    · exact tblK hpre hfr1 hc4 hpre.m1At (by rw [mask_len]; exact hpre.m1Nw) (by rw [mask_len]; exact hpre.m1K)
        (by rw [mask_len]; exact hpre.m1O)
    · exact frame_apart hnG (by omega) (by omega) (by omega) (by omega) (by omega)
    all_goals (unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega)
  refine CallFrame.step hcf1 hpc1 hpm hP
    (X := fun p => InRange (G m + BitVec.ofNat 64 2112) 800 p ∨ InRange (G m + BitVec.ofNat 64 176) 840 p)
    (fun d' hq => by obtain ⟨-, hf, hsv⟩ := hq; rw [ha, hG1] at hf; exact ⟨hf, hsv⟩)
    (fun p hp j hj hin => hin.elim (saNot hpre (by omega) p hp j hj) (saNot hpre (by omega) p hp j hj))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hlanes, hf2, hsv2⟩ := hq
  rw [ha, hG1] at hf2
  have hreg : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st2.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => (hcs2 q (by simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)).trans (hkq q hq)
  have hkw2 := hkw1.call hsv2 hf2 (words_off2 hnG (by omega) (by omega) rfl rfl)
  refine ⟨hpc2, GC.step hpre hgc hcf2 (hcc1.call hsv2 hf2 (words_off2 hnG (by omega) (by omega) rfl rfl))
    (by rw [rsp_back hsp1 hsp2, fG]) (hreg .rbp (by simp)) (hreg .r12 (by simp)) (hreg .r13 (by simp))
    (hreg .rbx (by simp)) (hf1.trans hf2) ?_, hc21.call hsv2 hf2 (words_off2 hnG (by omega) (by omega) rfl rfl),
    (hreg .r15 (by simp)).trans hK.r15, hK.bl, (hreg .r14 (by simp)).trans hK.r14, hkw2.word_at (by simp [kw]),
    hkw2.word_at (by simp [kw]), hkw2.word_at (by simp [kw]), fun j hj s hs => ?_⟩
  · rintro p (h | h | h)
    · exact xt_T hpre (by omega) h
    · exact gT hpre (by omega) h
    · exact gT hpre (by omega) h
  · rw [show F m + BitVec.ofNat 64 (1088 + 32 * j + 8 * s) = G m + BitVec.ofNat 64 2112 +
      BitVec.ofNat 64 (32 * j + 8 * s) by
        rw [fo, ← add_ofNat_add, show 1024 + (1088 + 32 * j + 8 * s) = 2112 + (32 * j + 8 * s) by omega],
      ← ha, hlanes s hs j hj, at_xor (m := m) (i' := 4 * g + s) (b := b) (s := s) fun j' hj' => ?_]
    · rfl
    · rw [ha, ← add_ofNat_add, show 2112 + (32 * j' + 8 * s) = 1024 + (1088 + 32 * j' + 8 * s) by omega, ← fo]
      exact hst1 j' hj' s hs

/-- **A block's word**: word `i` of block `b` of the four inputs into lane `i`; to the next word, or after word 16
the permutation. -/
theorem kturn {k : Nat} (hp : Placed code k)
    {m : MachineData} (hpre : Pre m) {g b i : Nat} (st : MachineState) (hK : K207 k m g b i st)
    (hcall : ∀ st1, i = 16 → Match (EK k m st.data g b i) wK.S9 st1.data →
      Stop.Ok (EK k m st.data g b i) k st1 (.call permL 240) → Eventually (step1 Host.exe) (A240 k m g b) st1) :
    Eventually (step1 Host.exe) (fun st' => K207 k m g b (i + 1) st' ∨ A240 k m g b st') st := by
  obtain ⟨hb17, hgl, h4L, he, hmL⟩ := kplaces hpre hK
  have hil := hK.il
  have hax : (Sym.reg .rax).eval (EK k m st.data g b i) = BitVec.ofNat 64 (136 * b + 8 * i) := hK.rax
  have h12 : (Sym.reg .r12).eval (EK k m st.data g b i) = BitVec.ofNat 64 (lenOf m) := hK.gc.r12.trans (toN _)
  have h13 : (Sym.reg .r13).eval (EK k m st.data g b i) = BitVec.ofNat 64 (4 * lenOf m) := hK.gc.r13
  have hcx : (Sym.reg .rcx).eval (EK k m st.data g b i) = BitVec.ofNat 64 (5 * lenOf m - 136 * b - 8 * i) := hK.rcx
  have hX1 : (Sym.bin .add .W64 (.reg .rax) (.reg .r12)).eval (EK k m st.data g b i) =
      BitVec.ofNat 64 (136 * b + 8 * i + lenOf m) := by
    show BinOp.apply .add .W64 _ _ = _; rw [hax, h12, bvAdd]
  have hX2 : (Sym.bin .add .W64 (.reg .rax) (.bin .add .W64 (.reg .r12) (.reg .r12))).eval (EK k m st.data g b i) =
      BitVec.ofNat 64 (136 * b + 8 * i + (lenOf m + lenOf m)) := by
    show BinOp.apply .add .W64 _ (BinOp.apply .add .W64 _ _) = _; rw [hax, h12, bvAdd, bvAdd]
  have hX3 : (Sym.bin .add .W64 (.reg .rax) (.bin .add .W64 (.reg .r12) (.bin .add .W64 (.reg .r12) (.reg .r12)))).eval
      (EK k m st.data g b i) = BitVec.ofNat 64 (136 * b + 8 * i + (lenOf m + (lenOf m + lenOf m))) := by
    show BinOp.apply .add .W64 _ (BinOp.apply .add .W64 _ (BinOp.apply .add .W64 _ _)) = _
    rw [hax, h12, bvAdd, bvAdd, bvAdd]
  have hZ1 : (Sym.bin .sub .W64 (.reg .rcx) (.reg .r12)).eval (EK k m st.data g b i) =
      BitVec.ofNat 64 (5 * lenOf m - 136 * b - 8 * i - lenOf m) := by
    show BinOp.apply .sub .W64 _ _ = _; rw [hcx, h12, bvSub (by omega)]
  have hZ2 : (Sym.bin .sub .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r12)) (.reg .r12)).eval (EK k m st.data g b i) =
      BitVec.ofNat 64 (5 * lenOf m - 136 * b - 8 * i - lenOf m - lenOf m) := by
    show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 _ _) _ = _; rw [hcx, h12, bvSub (by omega), bvSub (by omega)]
  have hZ3 : (Sym.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r12)) (.reg .r12)) (.reg .r12)).eval
      (EK k m st.data g b i) = BitVec.ofNat 64 (5 * lenOf m - 136 * b - 8 * i - lenOf m - lenOf m - lenOf m) := by
    show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 _ _) _) _ = _
    rw [hcx, h12, bvSub (by omega), bvSub (by omega), bvSub (by omega)]
  have hZ4 : (Sym.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r12)) (.reg .r12))
      (.reg .r12)) (.reg .r12)).eval (EK k m st.data g b i) =
      BitVec.ofNat 64 (5 * lenOf m - 136 * b - 8 * i - lenOf m - lenOf m - lenOf m - lenOf m) := by
    show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 _ _) _) _) _ = _
    rw [hcx, h12, bvSub (by omega), bvSub (by omega), bvSub (by omega), bvSub (by omega)]
  refine walk_then hp wK (ek_wf hpre hK) (by walk_ret) hK.pc (ek_match hpre hK)
    ⟨fun _ ⟨_, hc, _⟩ =>
      absurd ((gtFalse hax h13 (by omega) (by omega) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ => absurd ((ltFalse hZ1 (by omega) (by decide) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ =>
      absurd ((gtFalse hX1 h13 (by omega) (by omega) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ => absurd ((ltFalse hZ2 (by omega) (by decide) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ =>
      absurd ((gtFalse hX2 h13 (by omega) (by omega) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ => absurd ((ltFalse hZ3 (by omega) (by decide) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ =>
      absurd ((gtFalse hX3 h13 (by omega) (by omega) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ => absurd ((ltFalse hZ4 (by omega) (by decide) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl (kloop hpre hK ?_ hm' hpc')),
    fun st1 ⟨hm1, hc, hpc1⟩ => Eventually.mono (hcall st1 ?_ hm1 hpc1) fun _ h => .inr h, trivial⟩
  · have hc1 := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, show
      (EK k m st.data g b i).regs .rdi = _ from hK.rdi, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
      ← BitVec.ofNat_add] at hc1
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc1
    omega
  · have hc1 := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, show
      (EK k m st.data g b i).regs .rdi = _ from hK.rdi, Bool.not_eq_false', beq_iff_eq, ← BitVec.ofNat_add] at hc1
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc1
    omega

/-- A block's words and permutation. -/
theorem kstep {k : Nat} (hp : Placed code k) (hpm : Spec (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Post)
    {m : MachineData} (hpre : Pre m) {g b i : Nat} (st : MachineState) (hK : K207 k m g b i st) :
    Eventually (step1 Host.exe) (fun st' => K207 k m g b (i + 1) st' ∨ A240 k m g b st') st :=
  kturn hp hpre st hK fun _ hi hm1 hpc1 => kcall hpm hpre hK hi hm1 hpc1

/-- **Back from a block's permutation**: the next block's first word, or past the blocks. -/
theorem knext {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g b : Nat} (st : MachineState)
    (hA : A240 k m g b st) :
    Eventually (step1 Host.exe) (fun st' => K207 k m g (b + 1) 0 st' ∨ C107 k m g st') st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hA.gc
  have hk : Kept m.dmem st.data.dmem := hgc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2112) (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  let E := Env.ofMachine st.data [(G m, 2112), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by simp only [E]; env_wf
  have hm0 : Match E (init [2112, 56] [(.rsp, .ptr 0 1024)]) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hgc.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm), trivial⟩ trivial trivial trivial
  have hm : Match E SF st.data := hm0.withAlign (r := 0) (k := 5) (by align_omega)
  have hbl := hA.bl
  have hL := (m.regs.get64 .rdx).isLt
  have hnb : nbOf m < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hL
  have h1216 : E.load 0 1216 8 = BitVec.ofNat 64 (b + 1) := (load_eq (r := 0) rfl hmG (by decide)).trans hA.w192
  have h1208 : E.load 0 1208 8 = BitVec.ofNat 64 (nbOf m) := (load_eq (r := 0) rfl hmG (by decide)).trans
    (hgc.cc.word_at (by simp [cs, gw]))
  have h1040 : E.load 0 1040 8 = BitVec.ofNat 64 (136 * b) := (load_eq (r := 0) rfl hmG (by decide)).trans hA.w16
  have h1072 : E.load 0 1072 8 = BitVec.ofNat 64 (5 * lenOf m - 136 * b) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans hA.w48
  have hb1 : 136 * (b + 1) ≤ lenOf m := by unfold nbOf at hbl; omega
  refine walk_then hp wK2 hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · ok_split wK2_0 with hax hcx hdx hdi h14 hsp hkp hv1 h48 h16 h192 hww hr
    have hc1 := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, h1216, h1208, Bool.not_eq_true', beq_eq_false_iff_ne,
      ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at hc1
    have hb2 : b + 1 < nbOf m := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hnb] at hc1; omega
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (G m) 2112) := frameW hm' hwf hww (by decide)
    have hW : ∀ o, o + 8 ≤ 2112 →
        word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wK2.S0.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2112) (by rw [hr]; rfl) rfl ho
    have hrcx : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551480) (E.load 0 1072 8) =
        BitVec.ofNat 64 (5 * lenOf m - 136 * (b + 1) - 8 * 0) := by
      rw [h1072]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hr14 : BinOp.apply .add .W64 (BitVec.ofNat 64 136) (E.regs .r14) =
        inp m (4 * g) + BitVec.ofNat 64 (136 * (b + 1) + 8 * 0) := by
      rw [show E.regs .r14 = _ from hA.r14, show 136 * (b + 1) + 8 * 0 = 136 * b + 136 by omega]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrax : BinOp.apply .add .W64 (BitVec.ofNat 64 136) (E.load 0 1040 8) =
        BitVec.ofNat 64 (136 * (b + 1) + 8 * 0) := by
      rw [h1040, bvAdd, show 136 * (b + 1) + 8 * 0 = 136 + 136 * b by omega]
    have h192' : word st'.data.dmem (G m + BitVec.ofNat 64 1216) = BitVec.ofNat 64 (b + 1 + 1) := by
      rw [hW 1216 (by decide), h192]
      show BinOp.apply .add .W64 (E.load 0 1216 8) (BitVec.ofNat 64 1) = _
      rw [h1216, bvAdd]
    have h16' : word st'.data.dmem (G m + BitVec.ofNat 64 1040) = BitVec.ofNat 64 (136 * (b + 1)) := by
      rw [hW 1040 (by decide), h16]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 136) (E.load 0 1040 8) = _
      rw [h1040, bvAdd, show 136 * (b + 1) = 136 + 136 * b by omega]
    have h48' : word st'.data.dmem (G m + BitVec.ofNat 64 1072) = BitVec.ofNat 64 (5 * lenOf m - 136 * (b + 1)) := by
      rw [hW 1072 (by decide), h48]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551480) (E.load 0 1072 8) = _
      rw [hrcx, Nat.mul_zero, Nat.sub_zero]
    refine ⟨hpc', GC.step hpre hgc (hgc.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap))
      (hgc.cc.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap))
      ((hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024)) (hkq .rbp (by simp)) (hkq .r12 (by simp))
      (hkq .r13 (by simp)) (hkq .rbx (by simp)) hf (fun p h => gT0 hpre (by decide) h),
      hA.c2.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap), (hkq .r15 (by simp)).trans hA.r15, hb2,
      by decide, (hm'.regs .rax _ hax).trans hrax, (hm'.regs .rcx _ hcx).trans hrcx, (hm'.regs .rdx _ hdx).trans hr14,
      (hm'.regs .rdi _ hdi).trans rfl, (hm'.regs .r14 _ h14).trans (hr14.trans (by simp)),
      (hm'.vregs _ _ hv1).trans eval_zeroLanes, h192', h16', h48', ?_⟩
    · intro j hj s hs
      rw [stAtK hA.st hf (fun j hj s hs t ht => stLo hpre hj hs ht) j hj s hs]
      simp [stK]
  · ok_split wK2_1 with hmem hsp hkp
    have hc1 := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, h1216, h1208, Bool.not_eq_false', beq_iff_eq,
      ← BitVec.toNat_inj, BitVec.toNat_ofNat] at hc1
    have hb2 : b + 1 = nbOf m := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hnb] at hc1; omega
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
    refine ⟨hpc', GC.step hpre hgc ⟨hd ▸ hgc.cf.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩
      ⟨hd ▸ hgc.cc.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩
      ((hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024)) (hkq .rbp (by simp)) (hkq .r12 (by simp))
      (hkq .r13 (by simp)) (hkq .rbx (by simp)) (SameOutside.of_eq hd (fun _ => False)) (fun _ h => h.elim),
      ⟨hd ▸ hA.c2.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩, (hkq .r15 (by simp)).trans hA.r15, ?_⟩
    rw [hd, ← hb2]
    exact hA.st

/-- **Block `b`'s seventeen words and its permutation.** -/
theorem words {k : Nat} (hp : Placed code k) (hpm : Spec (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Post)
    {m : MachineData} (hpre : Pre m) {g b : Nat} (st : MachineState) (hK : K207 k m g b 0 st) :
    Eventually (step1 Host.exe) (A240 k m g b) st :=
  Sym.loop (Q := A240 k m g b) (fun j st => ∃ i, j = 17 - i ∧ K207 k m g b i st)
    (fun _ st ⟨i, hj, hK⟩ => Eventually.mono (kstep hp hpm hpre st hK) fun st' h =>
      h.elim (fun hK' => .inr ⟨17 - (i + 1), by have := hK.il; omega, i + 1, rfl, hK'⟩) .inl)
    ⟨0, rfl, hK⟩

/-- **Every whole block absorbed** into the four states. -/
theorem blocks {k : Nat} (hp : Placed code k) (hpm : Spec (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Post)
    {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState) (hK : K207 k m g 0 0 st) :
    Eventually (step1 Host.exe) (C107 k m g) st :=
  Sym.loop (Q := C107 k m g) (fun j st => ∃ b, j = nbOf m - b ∧ K207 k m g b 0 st)
    (fun _ st ⟨b, hj, hK⟩ => Eventually.bind (words hp hpm hpre st hK) fun st1 hA =>
      Eventually.mono (knext hp hpre st1 hA) fun st' h =>
        h.elim (fun hK' => .inr ⟨nbOf m - (b + 1), by have := hK.bl; omega, b + 1, rfl, hK'⟩) .inl)
    ⟨0, rfl, hK⟩

end

end

end X86.Pilot.HashMany
