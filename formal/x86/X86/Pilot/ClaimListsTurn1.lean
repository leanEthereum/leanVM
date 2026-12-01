module

public import X86.Pilot.ClaimListsDefs

/-!
# `statement::claim_lists`'s first copy loop

A turn from `Head1 i` (`wT1`): element `i` copied, then the head of `i + 1` or, after the last, `Mid`.
-/

namespace X86.Pilot.ClaimLists

open X86.Sym X86.Code.F.Statement_claim_lists_04e726e0 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.ClaimListsOk X86.Cfg

@[expose] public section

/-- A loop counter's test `r - 1 != 0`, `r = v ≥ 1`. -/
theorem dec_test [Labels] {E : Env} (r : Reg64) {v : Nat} (hv : E.regs r = BitVec.ofNat 64 v) (h1 : 1 ≤ v)
    (h2 : v < 2 ^ 64) {b : Bool}
    (h : (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg r) (.lit 1)) (.lit 0))).eval E = b) :
    b = true ↔ v ≠ 1 := by
  simp only [SBool.eval, Sym.eval, eqN, BinOp.apply, low_W64, ext_W64, hv] at h
  rw [← h, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- `reg_auto` on a goal written with `reg`. -/
macro "ra" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [reg]; reg_auto [$ts,*]))

section
variable [AllocModel] [XHostV]

/-- A turn's environment: the frame, `out`, the header, the source's element `i`, the block's. -/
abbrev E1 (m : MachineData) (p : BitVec 64) (i : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(G m, 192), (outOf m, 48), (cl m, 48), (src1 m + BitVec.ofNat 64 (64 * i), 64),
    (p + BitVec.ofNat 64 (64 * i), 64)] (fun _ => 0) 0

/-- The numbers a turn needs. -/
structure N1 (m : MachineData) (p : BitVec 64) (i : Nat) : Prop where
  geo : Geo m
  lt : i < n1 m
  b1 : 64 * n1 m < 2 ^ 63
  src : Src m (src1 m) (n1 m)
  pnw : p.toNat + 64 * n1 m ≤ 2 ^ 64
  si : (src1 m + BitVec.ofNat 64 (64 * i)).toNat = (src1 m).toNat + 64 * i
  pi : (p + BitVec.ofNat 64 (64 * i)).toNat = p.toNat + 64 * i
  pW : Apart p (64 * n1 m) (WR 176 m) (stack + 216)
  pG : Apart p (64 * n1 m) base size
  po : Apart p (64 * n1 m) (outOf m) 48
  pc : Apart p (64 * n1 m) (cl m) 48
  ps : Apart p (64 * n1 m) (src1 m) (64 * n1 m)

theorem Head1.nums {k : Nat} {m : MachineData} (hpre : Pre m) {p : BitVec 64} {i : Nat} {st : MachineState}
    (hH : Head1 k m p i st) : N1 m p i := by
  have hlt := hH.lt
  have hb := hpre.b1
  have hS := hpre.s1 (by omega)
  have hF := hH.fresh
  have hn : 0 < 64 * n1 m := by omega
  have h1 := hF.1
  have h2 := hS.nw
  unfold NoWrap at h1 h2
  exact ⟨hpre.geo, hlt, hb, hS, h1, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega),
    AllocZeroed.fresh_apart hF hn hpre.stk.wMap (by omega) hpre.stk.wNw, hF.2.2.2,
    AllocZeroed.fresh_apart hF hn hpre.oMap (by decide) hpre.oNw,
    AllocZeroed.fresh_apart hF hn hpre.cMap (by decide) hpre.cNw,
    AllocZeroed.fresh_apart hF hn hS.map hn hS.nw⟩

theorem E1_wf {k : Nat} {m : MachineData} (hpre : Pre m) {p : BitVec 64} {i : Nat} {st : MachineState}
    (hH : Head1 k m p i st) : (E1 m p i st.data).WF := by
  obtain ⟨⟨gg, gw, -, glo, gtop, -⟩, hlt, -, hS, pnw, si, pi, pW, -, po, pc, ps⟩ := hH.nums hpre
  have hk := hH.cf.kept
  have sW := hS.sW
  have so := hS.so
  have sc := hS.sc
  have snw := hS.nw
  have oW := hpre.oW
  have cW := hpre.cW
  have oc := hpre.oc
  have onw := hpre.oNw
  have cnw := hpre.cNw
  unfold Apart at sW so sc oW cW oc pW po pc ps
  unfold NoWrap at snw onw cnw
  have m0 := (stk hpre hk (b := G m) (n := 192) (by omega) (by omega)).1
  have m1 := hpre.oMap.of_kept hk
  have m2 := hpre.cMap.of_kept hk
  have m3 := (part_ok hS.map hS.nw hk (b := src1 m + BitVec.ofNat 64 (64 * i)) (n := 64) (by omega)
    (by omega)).1
  have m4 := (part_ok hH.fresh.2.2.1 hH.fresh.1 (Kept.refl _) (b := p + BitVec.ofNat 64 (64 * i)) (n := 64)
    (by omega) (by omega)).1
  env_auto

theorem E1_match {k : Nat} {m : MachineData} (hpre : Pre m) {p : BitVec 64} {i : Nat} {st : MachineState}
    (hH : Head1 k m p i st) : Match (E1 m p i st.data) ST1 st.data := by
  obtain ⟨⟨gg, gw, -, glo, gtop, gal⟩, hlt, -, hS, pnw, si, pi, -, -, -, -, -⟩ := hH.nums hpre
  have snw := hS.nw
  unfold NoWrap at snw
  match_auto using [ST1] [hH.rsp, hH.rbx, hH.r14, hH.rdx, hH.rsi, hH.r12, hH.rdi, hH.rax]

/-- **After a turn's writes**: the registers, the frame, element `i` copied, the block and registry kept. -/
theorem after1 {k : Nat} {m : MachineData} (hpre : Pre m) {p : BitVec 64} {i : Nat} {st : MachineState}
    (hH : Head1 k m p i st) {d : MachineData} (hm' : Match (E1 m p i st.data) wT1.S0 d) :
    reg d .rdi = BitVec.ofNat 64 (64 * (i + 1)) ∧ reg d .r8 = BitVec.ofNat 64 (n1 m - i) - 1#64 ∧
      reg d .r12 = src1 m + BitVec.ofNat 64 32 ∧ reg d .rax = p ∧ reg d .rdx = G m + BitVec.ofNat 64 112 ∧
      reg d .rsi = G m + BitVec.ofNat 64 64 ∧ reg d .rbx = outOf m ∧ reg d .r14 = cl m ∧ reg d .r15 = l1 m ∧
      reg d .rcx = 288230376151711743#64 ∧ rspOf d = G m + BitVec.ofNat 64 16 ∧
      (∀ q ∈ kept2, reg d q = reg m q) ∧ CallFrame m (G m) (ws m) d ∧
      word d.dmem (G m + BitVec.ofNat 64 24) = l1 m ∧ word d.dmem (G m + BitVec.ofNat 64 32) = p ∧
      Fresh m.dmem d.dmem p (64 * n1 m) ∧ Adds m.dmem d.dmem p (64 * n1 m) ∧
      Copied m d.dmem p (src1 m) (i + 1) ∧ SameOutside m.dmem d.dmem (F1 m p) := by
  have N := hH.nums hpre
  obtain ⟨⟨gg, gw, -, glo, gtop, -⟩, hlt, -, hS, pnw, si, pi, pW, pG, -, -, ps⟩ := N
  have hwf := E1_wf hpre hH
  ok_split wT1_ok with hbx hdx hsi hdi hsp hr8 hr14 hax hcx hr12 hr15 hks hel h24 h32 hww hrg
  have hk := hH.cf.kept
  have hF := hH.fresh
  have sW := hS.sW
  have sG := hS.sG
  have snw := hS.nw
  have kG := hpre.stk.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at sW sG pW pG ps kG
  unfold NoWrap at snw b0
  have hf : SameOutside st.data.dmem d.dmem (fun q => ((G m).toNat + 48 ≤ q.toNat ∧ q.toNat < (G m).toNat + 144) ∨
      (p.toNat + 64 * i ≤ q.toNat ∧ q.toNat < p.toNat + 64 * i + 64)) :=
    (hm'.sameOutside_within hwf hww).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      · exact .inl ⟨h1, h2⟩
      · dsimp only at h1 h2
        rw [pi] at h1 h2
        exact .inr ⟨h1, h2⟩
  have hk' := hm'.kept hwf
  have hm0 := (stk hpre hk (b := G m) (n := 192) (by omega) (by omega)).1
  have hW : ∀ o, o + 8 ≤ 48 → word d.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => by
      rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hm3 := (part_ok hS.map hS.nw hk (b := src1 m + BitVec.ofNat 64 (64 * i)) (n := 64) (by omega) (by omega)).1
  refine ⟨by ra [hH.rdi], by ra [hH.r8], by ra [hH.r12], by ra [hH.rax], by ra [], by ra [], by ra [], by ra [],
    by ra [hH.r15], by ra [hH.rcx], by reg_auto [], fun q hq => (reg_all hm' hks hq).trans (hH.ks q hq),
    hH.cf.walk (st := ⟨d, 0⟩) hm' hwf hww (r := 0) (sz := 192) rfl rfl fun q hq hne b sz' hb => ?_,
    (hW 24 (by decide)).trans hH.l24, (hW 32 (by decide)).trans hH.l32,
    ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩, ?_, copied_succ hH.done hf (by omega) ?_ ?_,
    (hH.frame.trans hf).mono fun q hq => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact absurd rfl hne
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      unfold Apart
      dsimp only
      rw [pi]
      omega
  · have hlv : ∀ q, live d.dmem q = live st.data.dmem q := live_eq hf fun j hj hx => by
      rw [toNat_add_ofNat _ _ (by omega)] at hx
      omega
    exact ⟨by rw [hlv]; exact hH.adds.1, fun q hq => (hlv q).trans (hH.adds.2 q hq), hH.adds.3⟩
  · intro q h1 h2 hx
    omega
  · intro j hj
    have hx : loadSym wT1.S0.mem 4 (8 * j) 8 = .load 3 (8 * j) 8 :=
      beq_iff_eq.mp (List.all_eq_true.mp hel j (List.mem_range.mpr hj))
    rw [hm'.word hwf (r := 4) (sz := 64) (by rw [hrg]; rfl) rfl (o := 8 * j) (by omega), hx]
    show (E1 m p i st.data).load 3 (8 * j) 8 = _
    rw [load_eq (r := 3) rfl hm3 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    refine hH.frame.word fun b hb hx => ?_
    have ha : (src1 m + BitVec.ofNat 64 (64 * i + 8 * j) + BitVec.ofNat 64 b).toNat =
        (src1 m).toNat + 64 * i + 8 * j + b := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
    rcases hx with hx | hx | hx
    · rw [inRange_iff hF.1, ha] at hx; omega
    · rw [inRange_iff base_nw, ha] at hx; omega
    · rw [inRange_iff (hpre.stk.wNw.mono (by omega)), ha] at hx; omega
  · rcases hq with hq | hq
    · exact hq
    · rcases hq with hq | hq
      · exact .inr (.inr ((inRange_iff (hpre.stk.wNw.mono (by omega))).mpr ⟨by omega, by omega⟩))
      · exact .inl ((inRange_iff hF.1).mpr ⟨by omega, by omega⟩)

/-- **A turn of the first loop**: the next head, or `Mid` after the last element. -/
theorem turn1 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {p : BitVec 64} {i : Nat}
    (st : MachineState) (hH : Head1 k m p i st) :
    Eventually (stepX) (fun st' => Head1 k m p (i + 1) st' ∨ Mid k m p st') st := by
  have hwf := E1_wf hpre hH
  have hm := E1_match hpre hH
  have hlt := hH.lt
  have hb := hpre.b1
  have ht : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r8) (.lit 1)) (.lit 0))).eval
      (E1 m p i st.data) = b → (b = true ↔ n1 m - i ≠ 1) := fun b h =>
    dec_test .r8 hH.r8 (by omega) (by omega) h
  walk_leaves hp wT1 hwf hH.pc hm []
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := after1 hpre hH hm'
    have hne := (ht _ hc.1).mp rfl
    refine .done _ (.inl ⟨hpc', by omega, h1, h2.trans ?_, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      hH.p0, h16, h17, h18, h19⟩)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Nat.reducePow]
    omega
  · obtain ⟨-, -, -, -, -, -, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := after1 hpre hH hm'
    have hl : i + 1 = n1 m := by
      have := (ht _ hc.1)
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      omega
    refine .done _ (.inr ⟨hpc', h7, h8, h9, h10, h11, h12, h13, h14, h15,
      ⟨fun h => absurd h (by omega), fun _ => ⟨hH.p0, h16, hl ▸ h18⟩⟩, fun _ => h17.1,
      fun q hq => h17.2 q (hq.resolve_left (by omega)), h19⟩)

end

end

end X86.Pilot.ClaimLists
