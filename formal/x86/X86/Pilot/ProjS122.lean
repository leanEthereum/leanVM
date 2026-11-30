module

public import X86.Pilot.ProjS106
public import X86.Pilot.ProjRows
public meta import X86.Code.F.Project
public meta import X86.Sym

/-!
# `Terms::project`: the inner loop

`w122`: element `i` of task `t`'s part added into its sequence's row; the next element, the next task, or after the
last task the rows moved to the result and the frees' head (`step122`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Project X86.Pilot.ProjWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)
open X86.Pilot.DispatchKit (apart_of_notIn)

@[expose] public section

theorem add16 (x : BitVec 64) (y : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 16) (x + BitVec.ofNat 64 y) = x + BitVec.ofNat 64 (y + 16) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem xorE [Labels] (E : Env) (a b : Nat) :
    (Sym.bin .xor .W64 (.load 2 a 8) (.load 1 b 8)).eval E = E.load 2 a 8 ^^^ E.load 1 b 8 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

section
variable [AllocModel] [XHost]

/-- **The inner loop**: the next element, the next task, or the frees. -/
theorem step122 {D k : Nat} {X : PIx} (hp : Placed code k) {m : MachineData} (h : Pre D X m) {p c q : BitVec 64}
    {d0 : DataMem} (hP : Parts X m d0 p) (hR : RowsB m p c q d0) {t i : Nat} {st : MachineState}
    (hA : I122 k X m p c q d0 t i st) :
    Eventually stepX (fun st' => I122 k X m p c q d0 t (i + 1) st' ∨ H99 k X m p c q d0 (t + 1) st' ∨
      F144 D k X m p c q d0 0 st') st := by
  obtain ⟨b0m, b0n, b0g, b0r, -⟩ := reg0 h
  have b0m' := b0m.of_kept hA.lm.cf.kept
  have rM := h.rMap.of_kept hA.lm.cf.kept
  have ht := hA.lt
  have hi := hA.il
  have sr := seq_row ht
  have rC := h.rowC
  have ps := hP.each t ht
  have hcp : pcap d0 p t ≠ 0 := fun e => by
    have := ps.cap
    have h0 : (pcap d0 p t).toNat = 0 := by rw [e]; rfl
    omega
  obtain ⟨-, hF, -⟩ := ps.blk hcp
  have pnw := hF.1
  unfold NoWrap at pnw
  have hcap := ps.cap
  have hc : c ≠ 0 := fun e => by
    have := hR.cap
    have h0 : c.toNat = 0 := by rw [e]; rfl
    omega
  obtain ⟨-, hFr, -⟩ := hR.blk hc
  have qnw := hFr.1
  unfold NoWrap at qnw
  have hrc := hR.cap
  have qn2 : q.toNat + 16 * (nSeq m * row m) ≤ 2 ^ 64 := by omega
  -- The part's element and the rows' element.
  have eP : (pptr d0 p t + BitVec.ofNat 64 (16 * i)).toNat = (pptr d0 p t).toNat + 16 * i :=
    toNat_add_ofNat _ _ (by omega)
  have eR : (q + BitVec.ofNat 64 (16 * (t / nR m * row m + i))).toNat = q.toNat + 16 * (t / nR m * row m + i) :=
    toNat_add_ofNat _ _ (by omega)
  have pM : Mapped st.data.dmem (pptr d0 p t + BitVec.ofNat 64 (16 * i)) 16 :=
    (hF.2.2.1.shift (by omega)).of_kept hA.lm.kept
  have pN : NoWrap (pptr d0 p t + BitVec.ofNat 64 (16 * i)) 16 := by unfold NoWrap; omega
  have qM : Mapped st.data.dmem (q + BitVec.ofNat 64 (16 * (t / nR m * row m + i))) 16 :=
    (hFr.2.2.1.shift (by omega)).of_kept hA.lm.kept
  have qN : NoWrap (q + BitVec.ofNat 64 (16 * (t / nR m * row m + i))) 16 := by unfold NoWrap; omega
  have p0 : ∀ j < 16, m.dmem.get? (pptr d0 p t + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j) = none :=
    fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hF.2.1 _ (by omega)
  have q0 : ∀ j < 16, m.dmem.get? (q + BitVec.ofNat 64 (16 * (t / nR m * row m + i)) + BitVec.ofNat 64 j) = none :=
    fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hFr.2.1 _ (by omega)
  have pPB : ∀ x, InRange (pptr d0 p t + BitVec.ofNat 64 (16 * i)) 16 x → PB m d0 p x := fun x hx => by
    have := inN pN hx
    exact .inr ⟨t, ht, hcp, (inRange_iff hF.1).mpr (by omega)⟩
  have a12 : Apart (pptr d0 p t + BitVec.ofNat 64 (16 * i)) 16 (q + BitVec.ofNat 64 (16 * (t / nR m * row m + i))) 16 :=
    apart_of_notIn (by decide) (by decide) fun x hx hx' => hR.npb hc x (pPB x hx) ((inRange_iff hFr.1).mpr (by
      have := inN qN hx'
      omega))
  let E := Env.ofMachine st.data [(B m, 168), (pptr d0 p t + BitVec.ofNat 64 (16 * i), 16),
    (q + BitVec.ofNat 64 (16 * (t / nR m * row m + i)), 16), (resP m, 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨b0m', b0n⟩, ⟨pM, pN⟩, ⟨qM, qN⟩, ⟨rM, h.rNw⟩, trivial⟩ (by
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, List.pairwise_cons.2 ⟨fun y hy => ?_,
      List.pairwise_pair.2 (apart_ns (n := 16) (k := 24) (by decide) (by decide) q0 h.rMap)⟩⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact (apart_ns (n := 16) (k := 168) (by decide) (by decide) p0 b0m).symm
      · exact (apart_ns (n := 16) (k := 168) (by decide) (by decide) q0 b0m).symm
      · exact b0r
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl
      · exact a12
      · exact apart_ns (n := 16) (k := 24) (by decide) (by decide) p0 h.rMap)
  have hl : ∀ w ∈ ws5 m c q, E.load 0 w.1 8 = w.2 := fun w hw =>
    (load_eq (r := 0) rfl b0m' (ws5_le w hw).2).trans (hA.lm.cf.words w hw)
  have hm : Match E S122 st.data := by
    have h0 : Match E (init [168, 16, 16, 24] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hA.lm.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial
        trivial trivial
    refine ((h0.withAlias (x := .reg .r9) (r := 1) (o := 8) ?_).withAlias (r := 2) (o := 0) ?_).withAlias
      (x := .load 0 16 8) (r := 3) (o := 0) ?_
    · rw [Env.base_eq (b := pptr d0 p t + BitVec.ofNat 64 (16 * i)) (n := 16) rfl]
      show st.data.regs.get64 .r9 = _
      rw [hA.r9, BitVec.add_assoc, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    · rw [Env.base_eq (b := q + BitVec.ofNat 64 (16 * (t / nR m * row m + i))) (n := 16) rfl]
      simp only [Sym.eval]
      rw [show E.regs .rax = _ from hA.rax, show E.regs .r10 = _ from hA.r10, shl4, BitVec.add_assoc,
        ← BitVec.ofNat_add, show 16 * (t / nR m * row m) + 16 * i = 16 * (t / nR m * row m + i) by omega]
      simp
    · rw [Env.base_eq (b := resP m) (n := 24) rfl, evLoad]
      exact (hl (16, resP m) mem16).trans (by simp)
  -- The words read.
  have lp : ∀ o, o + 8 ≤ 16 → E.load 1 o 8 = word d0 (pptr d0 p t + BitVec.ofNat 64 (16 * i + o)) :=
    fun o ho => by
    refine (load_eq (r := 1) rfl pM ho).trans ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine word_congr fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine lm_pb hR hA.lm (.inr ⟨t, ht, hcp, (inRange_iff hF.1).mpr ?_⟩)
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have v0 : E.load 1 0 8 = X.val m t (2 * i) := by
    rw [lp 0 (by decide), ← ps.val (2 * i) (by omega), show 16 * i + 0 = 8 * (2 * i) by omega]
  have v1 : E.load 1 8 8 = X.val m t (2 * i + 1) := by
    rw [lp 8 (by decide), ← ps.val (2 * i + 1) (by omega), show 16 * i + 8 = 8 * (2 * i + 1) by omega]
  have lr0 : E.load 2 0 8 = word st.data.dmem (q + BitVec.ofNat 64 (16 * (t / nR m * row m + i))) := by
    rw [load_eq (r := 2) rfl qM (by decide), BitVec.add_zero]
  have lr8 : E.load 2 8 8 = word st.data.dmem (q + BitVec.ofNat 64 (16 * (t / nR m * row m + i) + 8)) := by
    rw [load_eq (r := 2) rfl qM (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
  have hdx : E.regs .rdx = BitVec.ofNat 64 (row m - i) := hA.rdx
  have hdec : BinOp.apply .sub .W64 (E.regs .rdx) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (row m - (i + 1)) := by
    rw [hdx, subN (by omega) (by omega), show row m - i - 1 = row m - (i + 1) by omega]
  have pnw' : p.toNat + 24 * tot m ≤ 2 ^ 64 := (hP.arr (by omega)).2.1.1
  have nx : (CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (E.regs .r8)) (E.regs .r12)) =
      decide (t + 1 = tot m) := by rw [show E.regs .r8 = _ from hA.lr.r8, show E.regs .r12 = _ from hA.lr.r12,
        eq24 pnw' ht]
  have z64 : row m - (i + 1) < 2 ^ 64 := by omega
  /- What the element's write gives: the rows after element `i`, only the rows written since `d0`. -/
  have post : ∀ {S : SState} {st1 : MachineState} {Y : BitVec 64 → Prop}, Match E S st1.data →
      (∀ x, Y x → ¬InRange q (16 * (nSeq m * row m)) x) →
      SameOutside st.data.dmem st1.data.dmem
        (fun x => InRange (q + BitVec.ofNat 64 (16 * (t / nR m * row m + i))) 16 x ∨ Y x) →
      symsAt S 2 16 xS = true → S.regions = [168, 16, 16, 24] →
      RowsAt X m q t (i + 1) st1.data.dmem := fun {S st1 Y} hm1 hY hs hx hrg => by
    have hW := words_walk hm1 hwf (r := 2) (sz' := 16) (by rw [hrg]; rfl) rfl hx
    refine rows_el hA.rows ht hi qn2 hY hs ?_ ?_
    · have := wAt (o := 0) (s := .bin .xor .W64 (.load 2 0 8) (.load 1 0 8)) hW (by simp [xS])
      rw [xorE, lr0, v0, BitVec.add_zero] at this
      exact this
    · have := wAt (o := 8) (s := .bin .xor .W64 (.load 2 8 8) (.load 1 8 8)) hW (by simp [xS])
      rw [xorE, lr8, v1, BitVec.add_assoc, ← BitVec.ofNat_add] at this
      exact this
  have qin : ∀ x, InRange (q + BitVec.ofNat 64 (16 * (t / nR m * row m + i))) 16 x →
      InRange q (16 * (nSeq m * row m)) x := fun x hx => by
    have := inN qN hx
    exact (inRange_iff qn2).mpr (by omega)
  have reg2 : ∀ j < size,
      ¬InRange (q + BitVec.ofNat 64 (16 * (t / nR m * row m + i))) 16 (base + BitVec.ofNat 64 j) :=
    fun j hj hx => rows_reg hR hj (qin _ hx)
  ok_split w122_ok with a_k a_bx a_dx a_sp a_9 a_10 a_11 a_13 a_l8 a_l0 a_ww a_rg b_k b_bx b_cx b_dx b_sp b_8 b_9
    b_10 b_11 b_13 b_l8 b_l0 b_ww b_rg c_k c_ax c_bx c_cx c_dx c_sp c_8 c_9 c_10 c_11 c_13 c_l38 c_l30 c_l316 c_l8
    c_l0 c_ww c_rg
  ok_split s122_ok with x0 x1 x2 x3
  refine walk_then hp w122 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  all_goals simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hc1
  · -- The next element.
    rw [hdec, eqV z64 (by decide)] at hc1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc1
    have hws : SameOutside st.data.dmem st1.data.dmem
        (InRange (q + BitVec.ofNat 64 (16 * (t / nR m * row m + i)) + BitVec.ofNat 64 0) (16 - 0)) :=
      hm1.sameOutside_range hwf a_ww (r := 2) (sz := 16) (lo := 0) (hi := 16) rfl qN (by decide)
    rw [BitVec.add_zero, Nat.sub_zero] at hws
    refine .done _ (.inl ⟨hpc1, ⟨(reg_of hm1 a_sp).trans (eval_ptr rfl 8),
      CallFrame.walk hA.lm.cf hm1 hwf a_ww (r := 0) (sz := 168) rfl rfl fun w hw hne b sz hb => ?_,
      (hA.lm.same.trans hws).mono fun x hx => hx.elim id (qin x), fun x hx => hm1.kept hwf x (hA.lm.kept x hx)⟩,
      ⟨(reg_all hm1 a_k (by simp)).trans hA.lr.rcx, (reg_all hm1 a_k (by simp)).trans hA.lr.r8,
        (reg_all hm1 a_k (by simp)).trans hA.lr.r12, (reg_all hm1 a_k (by simp)).trans hA.lr.rsi,
        (reg_all hm1 a_k (by simp)).trans hA.lr.rdi, (reg_all hm1 a_k (by simp)).trans hA.lr.rbp,
        (reg_all hm1 a_k (by simp)).trans hA.lr.r14, (reg_all hm1 a_k (by simp)).trans hA.lr.r15⟩,
      post hm1 (Y := fun _ => False) (fun _ h => h.elim) (hws.mono fun x hx => .inl hx) x0 a_rg, ht, by omega,
      (reg_all hm1 a_k (by simp)).trans hA.rax,
      (reg_of hm1 a_10).trans (by simp only [Sym.eval]; rw [show E.regs .r10 = _ from hA.r10, incV]),
      (reg_of hm1 a_9).trans (by
        simp only [Sym.eval]
        rw [show E.regs .r9 = _ from hA.r9, add16, show 16 * i + 8 + 16 = 16 * (i + 1) + 8 by omega]),
      (reg_of hm1 a_dx).trans (by simp only [Sym.eval]; rw [hdec])⟩)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    subst hw
    cases hb
    exact apart_ns (n := 16) (k := 168) (by decide) (by decide) q0 b0m
  · -- The task's last element: the next task.
    obtain ⟨c1, c2⟩ := hc1
    rw [nx] at c1
    rw [hdec, eqV z64 (by decide)] at c2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c2
    have hws : SameOutside st.data.dmem st1.data.dmem
        (InRange (q + BitVec.ofNat 64 (16 * (t / nR m * row m + i)) + BitVec.ofNat 64 0) (16 - 0)) :=
      hm1.sameOutside_range hwf b_ww (r := 2) (sz := 16) (lo := 0) (hi := 16) rfl qN (by decide)
    rw [BitVec.add_zero, Nat.sub_zero] at hws
    have hrow := post hm1 (Y := fun _ => False) (fun _ h => h.elim) (hws.mono fun x hx => .inl hx) x1 b_rg
    rw [show i + 1 = row m by omega] at hrow
    refine .done _ (.inr (.inl ⟨hpc1, ⟨(reg_of hm1 b_sp).trans (eval_ptr rfl 8),
      CallFrame.walk hA.lm.cf hm1 hwf b_ww (r := 0) (sz := 168) rfl rfl fun w hw hne b sz hb => ?_,
      (hA.lm.same.trans hws).mono fun x hx => hx.elim id (qin x), fun x hx => hm1.kept hwf x (hA.lm.kept x hx)⟩,
      ⟨(reg_of hm1 b_cx).trans (by simp only [Sym.eval]; rw [show E.regs .rcx = _ from hA.lr.rcx, incV]),
        (reg_of hm1 b_8).trans (by simp only [Sym.eval]; rw [show E.regs .r8 = _ from hA.lr.r8, nxt24]),
        (reg_all hm1 b_k (by simp)).trans hA.lr.r12, (reg_all hm1 b_k (by simp)).trans hA.lr.rsi,
        (reg_all hm1 b_k (by simp)).trans hA.lr.rdi, (reg_all hm1 b_k (by simp)).trans hA.lr.rbp,
        (reg_all hm1 b_k (by simp)).trans hA.lr.r14, (reg_all hm1 b_k (by simp)).trans hA.lr.r15⟩,
      rows_next hrow, by omega⟩))
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    subst hw
    cases hb
    exact apart_ns (n := 16) (k := 168) (by decide) (by decide) q0 b0m
  · -- The last task's last element: the result, to the frees.
    obtain ⟨c1, c2⟩ := hc1
    rw [nx] at c1
    rw [hdec, eqV z64 (by decide)] at c2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c1 c2
    have hws : SameOutside st.data.dmem st1.data.dmem
        (fun x => InRange (q + BitVec.ofNat 64 (16 * (t / nR m * row m + i))) 16 x ∨ InRange (resP m) 24 x) := by
      refine (hm1.sameOutside_within hwf c_ww).mono fun x ⟨w, hw, b, sz, hb, h1, h2⟩ => ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
      rcases hw with rfl | rfl
      · cases hb
        exact .inl ((inRange_iff qN).mpr ⟨by omega, by omega⟩)
      · cases hb
        exact .inr ((inRange_iff h.rNw).mpr ⟨by omega, by omega⟩)
    have hrow := post hm1 (Y := InRange (resP m) 24) (fun x hx hq => by
      have h1 := mapped_in h.rMap hx
      rw [fresh_none hFr (InRange.mono hq (by omega))] at h1
      exact absurd h1 (by decide)) hws x2 c_rg
    rw [show i + 1 = row m by omega] at hrow
    have hrows := rows_next hrow
    rw [show t + 1 = tot m by omega] at hrows
    have hW := words_walk hm1 hwf (r := 3) (sz' := 24) (by rw [c_rg]; rfl) rfl x3
    refine .done _ (.inr (.inr ⟨hpc1, ⟨(reg_of hm1 c_sp).trans (eval_ptr rfl 8),
      CallFrame.walk hA.lm.cf hm1 hwf c_ww (r := 0) (sz := 168) rfl rfl fun w hw hne b sz hb => ?_,
      (hA.lm.same.trans hws).mono fun x hx => hx.elim .inl fun h' => h'.elim (fun h'' => .inl (qin x h''))
        fun h'' => .inr (.inl h''),
      fun x hx _ => hm1.kept hwf x (hA.lm.kept x hx),
      fun x _ => (live_eq hws (fun j hj hx => hx.elim (reg2 j hj)
        fun h' => not_inRange_of_apart h.rG.symm base_nw h.rNw hj h') x).trans (lm_live hR hA.lm x),
      hrows, ?_, ?_, ?_⟩, by omega,
      (reg_of hm1 c_bx).trans (by
        simp only [Sym.eval]
        rw [show E.regs .r15 = p from hA.lr.r15]
        simp [BinOp.apply, low_W64, ext_W64]),
      (reg_all hm1 c_k (by simp)).trans hA.lr.r14, (reg_all hm1 c_k (by simp)).trans hA.lr.r15⟩))
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
      rcases hw with rfl | rfl
      · cases hb
        exact apart_ns (n := 16) (k := 168) (by decide) (by decide) q0 b0m
      · cases hb
        exact b0r.symm
    · have := wAt (o := 0) (s := .load 0 56 8) hW (by simp [resS])
      rw [BitVec.add_zero, evLoad] at this
      exact this.trans (hl (56, c) mem56)
    · exact ((wAt (o := 8) (s := .load 0 64 8) hW (by simp [resS])).trans (evLoad _ _ _ _)).trans
        (hl (64, q) mem64)
    · exact ((wAt (o := 16) (s := .load 0 72 8) hW (by simp [resS])).trans (evLoad _ _ _ _)).trans
        (hl (72, BitVec.ofNat 64 (nSeq m * row m)) mem72)

end

end

end X86.Pilot.Proj
