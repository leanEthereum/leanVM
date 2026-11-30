module

public import X86.Pilot.WitPH287

/-!
# `Witness::prove`'s head: the slices' loop (walk `w308c`, cut 308 to 308 or 317)

Turn `t` writes slice `t` (chunk `t`'s address, `2 ^ n_log`) to the block (`sl308`), then loops while a chunk is
left (`2 ^ n_log` at most the words left past this one), else goes to 317.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept)

@[expose] public section

/-- The words left after a chunk. -/
theorem sub308 {a k : Nat} (ha : a < 2 ^ 64) (hk : 1 ≤ k) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 (a * k)) (BitVec.ofNat 64 a) = BitVec.ofNat 64 (a * (k - 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.ofNat_sub_ofNat_of_le _ _ ha (Nat.le_mul_of_pos_right _ hk), Nat.mul_sub_one]

section
variable [XHost] [AllocModel]

omit [XHost] in
/-- **The slices before turn `t`** kept through its write. -/
theorem sl308 {m : MachineData} {p : BitVec 64} {N t : Nat} {st st1 : MachineState} (hN : NoWrap p N)
    (ht : 16 * t + 16 ≤ N) (h : BW m (p + BitVec.ofNat 64 (16 * t)) 16 st st1) {i : Nat} (hi : i < t)
    (hs : SlAt m st.data.dmem p i) : SlAt m st1.data.dmem p i := by
  have hA := elAp hN (i := i) (j := t) (by omega) ht (by omega)
  have hw : ∀ o, o ≤ 8 → word st1.data.dmem (p + BitVec.ofNat 64 (16 * i + o)) =
      word st.data.dmem (p + BitVec.ofNat 64 (16 * i + o)) := fun o ho =>
    word_congr fun t' ht' => bwOut h fun hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      have := not_inRange_of_apart (i := o + t') hA (hN.shift (by omega) (by decide)) h.nw (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc] at this
      exact this hx
  have h0 := hw 0 (by decide)
  rw [Nat.add_zero] at h0
  exact ⟨h0.trans hs.1, (hw 8 (by decide)).trans hs.2⟩

/-- **The slices' loop, one turn** (308 to 308 or 317). -/
theorem s308 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {p : BitVec 64} {t : Nat} {st : MachineState}
    (a : L308 C R K k m seg rl p t st) :
    Eventually stepX (fun st' => (t + 1 < cn m ∧ L308 C R K k m seg rl p (t + 1) st') ∨
      (t + 1 = cn m ∧ M317 C R K k m seg rl p st')) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.sb.hk.bd
  have blk := a.blk
  have hlt := a.lt
  obtain ⟨hb1, hb2, hb3, hnn⟩ := nvBounds hpre
  have hon : 16 * t + 16 ≤ cn m * 16 := by omega
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  have pM := blk.map.shift (o := 16 * t) (n' := 16) hon
  have pN := blk.nw.shift (o := 16 * t) (n' := 16) hon (by decide)
  have pG : Apart (p + BitVec.ofNat 64 (16 * t)) 16 (G m) 87936 := by
    refine freshApart hK hpre (by decide) (by decide) (fun i hi => ?_) (by omega) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact blk.fr _ (by omega)
  have pN' := pN
  unfold NoWrap at pN'
  unfold Apart at pG
  let E := Env.ofMachine st.data [(G m, 87936), (p + BitVec.ofNat 64 (16 * t), 16)] (fun _ => 0)
    (Host.addrOf (k + 308)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩, ⟨pM, pN⟩] [hg, h0, h8, a1, a2, pN', pG]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hrax : st.data.regs.get64 .rax = p + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 8 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact a.rax
  have hm : Match E S308c st.data := by match_with using [S308c] [hrsp, hrax] [hg, h0, h8, a1, a2, hga]
  have hk1 : 1 ≤ cn m - t := by omega
  have hY : BinOp.apply .sub .W64 (E.regs .r15) (E.regs .rbx) = BitVec.ofNat 64 (nv m * (cn m - t - 1)) := by
    show BinOp.apply .sub .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .rbx) = _
    rw [show st.data.regs.get64 .r15 = _ from a.r15, show st.data.regs.get64 .rbx = _ from a.rbx, hnn,
      sub308 (Nat.lt_of_le_of_lt hb2 hb1) hk1]
  have hle : nv m * (cn m - t - 1) ≤ nv m * cn m := Nat.mul_le_mul_left _ (by omega)
  have hc := leB (a := nv m) (b := nv m * (cn m - t - 1)) (Nat.lt_of_le_of_lt hb2 hb1)
    (Nat.lt_of_le_of_lt hle hb1)
  have hrbx : E.regs .rbx = BitVec.ofNat 64 (nv m) := a.rbx.trans hnn
  have hY2 : BinOp.apply .sub .W64 (E.regs .r15) (BitVec.ofNat 64 (nv m)) =
      BitVec.ofNat 64 (nv m * (cn m - t - 1)) := by rw [← hrbx]; exact hY
  -- what both leaves share
  have post : ∀ {st1 : MachineState}, Match E w308c.S0 st1.data →
      SB C R K m seg rl [(p, cn m * 16)] st1 ∧ NB m st1.data.dmem p (cn m * 16) ∧
        fw m st1.data.dmem 416 = cnt m ∧ fw m st1.data.dmem 120 = nn m ∧ fw m st1.data.dmem 424 = cnt m ∧
        (∀ i < t + 1, SlAt m st1.data.dmem p i) ∧
        st1.data.regs.get64 .rax = p + BitVec.ofNat 64 (16 * (t + 1) + 8) ∧
        st1.data.regs.get64 .rbx = nn m ∧ st1.data.regs.get64 .rcx = BitVec.ofNat 64 (nv m * 8) ∧
        st1.data.regs.get64 .rdx = cmP m + BitVec.ofNat 64 (8 * nv m * (t + 1)) ∧
        st1.data.regs.get64 .r8 = BitVec.ofNat 64 (t + 1) ∧ st1.data.regs.get64 .r12 = cnt m ∧
        st1.data.regs.get64 .r13 = p ∧
        st1.data.regs.get64 .r15 = BitVec.ofNat 64 (nv m * (cn m - t - 1)) := by
    intro st1 hm1
    ok_split w308c_ok with kp ax dx sp r8 r15 m0 m8 ww rg
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (p + BitVec.ofNat 64 (16 * t)) 16) := by
      have := hm1.sameOutside_range hwf ww (r := 1) (b := p + BitVec.ofNat 64 (16 * t)) (sz := 16) (lo := 0)
        (hi := 16) rfl pN (by decide)
      rwa [show p + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 0 = p + BitVec.ofNat 64 (16 * t) from
        BitVec.add_zero _] at this
    have hrs : rspOf st1.data = rspOf st.data :=
      ((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hrsp.symm
    have hBW := bwSB a.sb blk (o := 16 * t) (n := 16) (by decide) hon hrs (hm1.kept hwf) hf1 hm1.df
    have hr : ∀ r ∈ [Reg64.rbx, .rcx, .rbp, .r12, .r13], st1.data.regs.get64 r = st.data.regs.get64 r :=
      fun r hr => reg_all hm1 kp (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)
    have kf : ∀ x, x + 40 ≤ 87936 → fw m st1.data.dmem x = fw m st.data.dmem x := fun x hx =>
      bwFw hK hpre hBW (by omega)
    refine ⟨sbBW hK hpre a.sb blk (by decide) hon hBW (hr .rbp (by simp)), blk.keep hBW.k1 (bwLive hBW _),
      (kf 416 (by decide)).trans a.w416, (kf 120 (by decide)).trans a.w120, (kf 424 (by decide)).trans a.w424,
      fun i hi => ?_, ?_, (hr .rbx (by simp)).trans a.rbx, (hr .rcx (by simp)).trans a.rcx, ?_, ?_,
      (hr .r12 (by simp)).trans a.r12, (hr .r13 (by simp)).trans a.r13, (reg_of hm1 r15).trans hY⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · exact sl308 blk.nw hon hBW hi' (a.wr i hi')
      · refine ⟨?_, ?_⟩
        · have := hm1.word hwf (r := 1) (by rw [rg]; rfl) rfl (o := 0) (by decide)
          rw [m0, BitVec.add_zero] at this
          exact this.trans a.rdx
        · have := hm1.word hwf (r := 1) (by rw [rg]; rfl) rfl (o := 8) (by decide)
          rw [m8, BitVec.add_assoc, ← BitVec.ofNat_add] at this
          exact this.trans a.rbx
    · refine (reg_of hm1 ax).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rax) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show st.data.regs.get64 .rax = _ from a.rax, BitVec.add_comm, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      congr 2
    · refine (reg_of hm1 dx).trans ?_
      show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (st.data.regs.get64 .rdx) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show st.data.regs.get64 .rcx = _ from a.rcx, show st.data.regs.get64 .rdx = _ from a.rdx,
        BitVec.add_comm, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      congr 2
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (nv m) 8]
    · refine (reg_of hm1 r8).trans ?_
      show BinOp.apply .add .W64 (st.data.regs.get64 .r8) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show st.data.regs.get64 .r8 = _ from a.r8, BitVec.ofNat_add_ofNat]
  walk_keep hp w308c hwf a.pc hm as st1 hm1 hc1 hpc1
  · -- back to the loop's head
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, hrbx, hY2, hc.1, hc.2] at hc1
    have hj : 1 ≤ cn m - t - 1 := by
      rcases Nat.eq_zero_or_pos (cn m - t - 1) with h0' | h0'
      · rw [h0', Nat.mul_zero] at hc1; omega
      · exact h0'
    obtain ⟨c1, c2, c3, c4, c5, c6, rax, rbx, rcx, rdx, r8, r12, r13, r15⟩ := post hm1
    refine .done _ (.inl ⟨by omega, hpc1, c1, c2, c3, c4, c5, by omega, c6, rax, rbx, rcx, rdx, r8, r12, r13, ?_⟩)
    exact r15.trans (by rw [show cn m - t - 1 = cn m - (t + 1) by omega])
  · -- to 317
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, hrbx, hY2, hc.1, hc.2] at hc1
    have hj : cn m - t - 1 = 0 := by
      rcases Nat.eq_zero_or_pos (cn m - t - 1) with h0' | h0'
      · exact h0'
      · have := Nat.le_mul_of_pos_right (nv m) h0'
        omega
    obtain ⟨c1, c2, c3, c4, c5, c6, -, rbx, -, -, r8, r12, r13, -⟩ := post hm1
    refine .done _ (.inr ⟨by omega, hpc1, c1, c2, c3, c4, c5, fun i hi => c6 i (by omega), rbx, ?_, r12, r13⟩)
    exact r8.trans (by rw [show t + 1 = cn m by omega])

end

end

end X86.Pilot.WitPHead
