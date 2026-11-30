module

public import X86.Pilot.WitPH240

/-!
# `Witness::prove`'s head: the copy's loop (walk `w250c`, cut 250 to 250 or 259)

Turn `t` copies `slot_weights`' entry `64 t` to the block's entry `t` (`ck250`), then loops while entries are left
(R12, the bytes left less 16, above 1008), else goes to 259.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept)

@[expose] public section

/-- R12 less 1024. -/
theorem y250 {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 40) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709550592) (BitVec.ofNat 64 (1024 * n + 1008)) =
      BitVec.ofNat 64 (1024 * (n - 1) + 1008) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.ofNat_add_ofNat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show 18446744073709550592 + (1024 * n + 1008) = (1024 * (n - 1) + 1008) + 2 ^ 64 by omega, Nat.add_mod_right]

/-- The loop's test on R12 less 1024. -/
theorem t250 {j : Nat} (h : j < 2 ^ 40) :
    (BitVec.ofNat 64 (1024 * j + 1008)).ult (BitVec.ofNat 64 1008) = false ∧
      (BitVec.ofNat 64 (1024 * j + 1008) = BitVec.ofNat 64 1008 ↔ j = 0) := by
  have e : (BitVec.ofNat 64 (1024 * j + 1008)).toNat = 1024 * j + 1008 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e2 : (BitVec.ofNat 64 1008).toNat = 1008 := rfl
  refine ⟨?_, ⟨fun he => ?_, fun he => by subst he; rfl⟩⟩
  · unfold BitVec.ult; rw [e, e2]; simp
  · have := congrArg BitVec.toNat he; rw [e, e2] at this; omega

/-- Two entries of a block, distinct, are apart. -/
theorem elAp {p : BitVec 64} {N : Nat} (hn : NoWrap p N) {i j : Nat} (hi : 16 * i + 16 ≤ N) (hj : 16 * j + 16 ≤ N)
    (hij : i ≠ j) : Apart (p + BitVec.ofNat 64 (16 * i)) 16 (p + BitVec.ofNat 64 (16 * j)) 16 := by
  unfold NoWrap at hn
  unfold Apart
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

section
variable [XHost] [AllocModel]

/-- **One turn's copy**: `CK`, the entries up to `t`, frame words 128 and 8232. -/
theorem ck250 {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {p : BitVec 64} {t : Nat} {st st1 : MachineState} (a : L250 C R K k m seg rl p t st)
    (h : BW m (p + BitVec.ofNat 64 (16 * t)) 16 st st1)
    (hr : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 r = st.data.regs.get64 r)
    (w0 : word st1.data.dmem (p + BitVec.ofNat 64 (16 * t)) =
      word st.data.dmem (fw m st.data.dmem 8232 + BitVec.ofNat 64 (1024 * t)))
    (w8 : word st1.data.dmem (p + BitVec.ofNat 64 (16 * t + 8)) =
      word st.data.dmem (fw m st.data.dmem 8232 + BitVec.ofNat 64 (1024 * t + 8))) :
    CK C R K m seg rl p st1 ∧ (∀ i < t + 1, eAt st1.data.dmem p i = (wwL m seg rl).getD i 0) ∧
      fw m st1.data.dmem 128 = p ∧ fw m st1.data.dmem 8232 = fw m st.data.dmem 8232 := by
  have ck := a.ck
  have hlt := a.lt
  have bN := ck.blk.nw
  have kf : ∀ x, x + 40 ≤ 87936 → fw m st1.data.dmem x = fw m st.data.dmem x := fun x hx => bwFw hK hpre h (by omega)
  refine ⟨ckBW hK hpre ck (by decide) (by omega) h hr, fun i hi => ?_, (kf 128 (by decide)).trans a.w128,
    kf 8232 (by decide)⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
  · rw [← a.wr i hi']
    unfold eAt
    have hA := elAp bN (i := i) (j := t) (by omega) (by omega) (by omega)
    have hw : ∀ o, o ≤ 8 → word st1.data.dmem (p + BitVec.ofNat 64 (16 * i + o)) =
        word st.data.dmem (p + BitVec.ofNat 64 (16 * i + o)) := fun o ho =>
      word_congr fun t' ht => bwOut h fun hx => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        have := not_inRange_of_apart (i := o + t') hA (bN.shift (by omega) (by decide)) h.nw (by omega)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc] at this
        exact this hx
    have h0 := hw 0 (by decide)
    rw [Nat.add_zero] at h0
    rw [hw 8 (by decide), h0]
  · rw [wwL_getD hlt, ← swEl ck (by omega)]
    unfold eAt
    rw [w8, w0, show 16 * (64 * i) + 8 = 1024 * i + 8 by omega, show 16 * (64 * i) = 1024 * i by omega]

/-- **The copy's loop, one turn** (250 to 250 or 259). -/
theorem s250 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {p : BitVec 64} {t : Nat} {st : MachineState}
    (a : L250 C R K k m seg rl p t st) :
    Eventually stepX (fun st' => (t + 1 < cn m ∧ L250 C R K k m seg rl p (t + 1) st') ∨
      (t + 1 = cn m ∧ M259 C R K k m seg rl p st')) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have ck := a.ck
  have bd := ck.hk.bd
  have hlt := a.lt
  obtain ⟨hsl, hc⟩ := cn_le hpre
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  obtain ⟨sM, sN, pM, pN, sG, pG, sP⟩ := ckReg hK hpre ck (o1 := 1024 * t) (o2 := 16 * t) (by omega) (by omega)
  have sN' := sN
  have pN' := pN
  unfold NoWrap at sN' pN'
  unfold Apart at sG pG sP
  let E := Env.ofMachine st.data [(G m, 87936), (fw m st.data.dmem 8232 + BitVec.ofNat 64 (1024 * t), 16),
    (p + BitVec.ofNat 64 (16 * t), 16)] (fun _ => 0) (Host.addrOf (k + 250)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩, ⟨sM, sN⟩, ⟨pM, pN⟩] [hg, h0, h8, a1, a2, sN', pN', sG, pG, sP]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hrcx : st.data.regs.get64 .rcx = fw m st.data.dmem 8232 + BitVec.ofNat 64 (1024 * t) + BitVec.ofNat 64 8 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact a.rcx
  have hrax : st.data.regs.get64 .rax = p + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 8 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact a.rax
  have hm : Match E S250c st.data := by match_with using [S250c] [hrsp, hrcx, hrax] [hg, h0, h8, a1, a2, hga]
  have hr12 : E.regs .r12 = BitVec.ofNat 64 (1024 * (cn m - t) + 1008) := a.r12
  have hY : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709550592) (E.regs .r12) =
      BitVec.ofNat 64 (1024 * (cn m - t - 1) + 1008) := by
    rw [hr12, y250 (by omega) (by omega)]
  have hT := t250 (j := cn m - t - 1) (by omega)
  have hld1 : ∀ o, o + 8 ≤ 16 → E.load 1 o 8 =
      word st.data.dmem (fw m st.data.dmem 8232 + BitVec.ofNat 64 (1024 * t) + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 1) rfl sM ho
  -- what both leaves share
  have post : ∀ {st1 : MachineState}, Match E w250c.S0 st1.data →
      CK C R K m seg rl p st1 ∧ (∀ i < t + 1, eAt st1.data.dmem p i = (wwL m seg rl).getD i 0) ∧
        fw m st1.data.dmem 128 = p ∧ fw m st1.data.dmem 8232 = fw m st.data.dmem 8232 ∧
        st1.data.regs.get64 .rax = p + BitVec.ofNat 64 (16 * (t + 1) + 8) ∧
        st1.data.regs.get64 .rcx = fw m st.data.dmem 8232 + BitVec.ofNat 64 (1024 * (t + 1) + 8) ∧
        st1.data.regs.get64 .rdx = BitVec.ofNat 64 (t + 1) ∧
        st1.data.regs.get64 .r12 = BitVec.ofNat 64 (1024 * (cn m - t - 1) + 1008) := by
    intro st1 hm1
    ok_split w250c_ok with kp rax rcx rdx sp r12 m0 m8 ww rg
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (p + BitVec.ofNat 64 (16 * t)) 16) := by
      have := hm1.sameOutside_range hwf ww (r := 2) (b := p + BitVec.ofNat 64 (16 * t)) (sz := 16) (lo := 0)
        (hi := 16) rfl pN (by decide)
      rwa [show p + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 0 = p + BitVec.ofNat 64 (16 * t) from
        BitVec.add_zero _] at this
    have hrs : rspOf st1.data = rspOf st.data :=
      ((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hrsp.symm
    have hBW := bwOf ck (o := 16 * t) (n := 16) (by decide) (by omega) hrs (hm1.kept hwf) hf1 hm1.df
    have hr : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 r = st.data.regs.get64 r :=
      fun r hr => reg_all hm1 kp (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)
    have w0 : word st1.data.dmem (p + BitVec.ofNat 64 (16 * t)) =
        word st.data.dmem (fw m st.data.dmem 8232 + BitVec.ofNat 64 (1024 * t)) := by
      have := hm1.word hwf (r := 2) (by rw [rg]; rfl) rfl (o := 0) (by decide)
      rw [m0, BitVec.add_zero] at this
      refine this.trans ?_
      show E.load 1 0 8 = _
      rw [hld1 0 (by decide), BitVec.add_zero]
    have w8 : word st1.data.dmem (p + BitVec.ofNat 64 (16 * t + 8)) =
        word st.data.dmem (fw m st.data.dmem 8232 + BitVec.ofNat 64 (1024 * t + 8)) := by
      have := hm1.word hwf (r := 2) (by rw [rg]; rfl) rfl (o := 8) (by decide)
      rw [m8, BitVec.add_assoc, ← BitVec.ofNat_add] at this
      refine this.trans ?_
      show E.load 1 8 8 = _
      rw [hld1 8 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨c1, c2, c3, c4⟩ := ck250 hK hpre a hBW hr w0 w8
    refine ⟨c1, c2, c3, c4, ?_, ?_, ?_, ?_⟩
    · refine (reg_of hm1 rax).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rax) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show st.data.regs.get64 .rax = _ from a.rax, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    · refine (reg_of hm1 rcx).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 1024) (st.data.regs.get64 .rcx) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show st.data.regs.get64 .rcx = _ from a.rcx, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    · refine (reg_of hm1 rdx).trans ?_
      show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show st.data.regs.get64 .rdx = _ from a.rdx, BitVec.ofNat_add_ofNat]
    · exact (reg_of hm1 r12).trans hY
  walk_keep hp w250c hwf a.pc hm as st1 hm1 hc1 hpc1
  · -- back to the loop's head
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply] at hc1
    rw [hY] at hc1
    have hj : cn m - t - 1 ≠ 0 := fun he => hc1.2 (hT.2.mpr he)
    obtain ⟨c1, c2, c3, c4, rax, rcx, rdx, r12⟩ := post hm1
    refine .done _ (.inl ⟨by omega, hpc1, c1, by omega, by omega, c2, c3, rax, by rw [c4]; exact rcx, rdx, ?_⟩)
    exact r12.trans (by rw [show cn m - t - 1 = cn m - (t + 1) by omega])
  · -- to 259
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply] at hc1
    rw [hY] at hc1
    have hj : cn m - t - 1 = 0 := hT.2.mp (hc1 hT.1)
    obtain ⟨c1, c2, c3, -, -, -, rdx, -⟩ := post hm1
    refine .done _ (.inr ⟨by omega, hpc1, c1, fun i hi => c2 i (by omega), c3, ?_⟩)
    exact rdx.trans (by rw [show t + 1 = cn m by omega])

end

end

end X86.Pilot.WitPHead
