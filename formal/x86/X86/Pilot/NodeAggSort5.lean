module

public import X86.Pilot.NodeAggSort4
import all X86.Pilot.NodeAggWalksSort
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the sort check's loops, and 174 with a child left

`from198` (the byte loop, by `33 h + b`), `from187` (the pair loop), `from180` (both lists, back at 174 with child
`j + 1`); `env174` (walk `wT174`'s environment: the frame, the raw leanXMSS header); `step174` (a child left: to 180).
-/

namespace X86.Pilot.NodeAggSort

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc : Nat} {m : MachineData}

section
variable (hp : Placed code k) (hpre : Pre K Kc F m) {j : Nat} {d0 : MachineData}
include hp hpre

/-- **The byte loop**: pair `t`'s compare ends at 187 with pair `t + 1` next. -/
theorem from198 {s t h b : Nat} {st : MachineState} (hA : A198 k K m j d0 s t h b st) :
    Eventually stepX (A187 k K m j d0 s (t + 1)) st :=
  loopTo (C := fun c st => ∃ h b, 33 * h + b = c ∧ A198 k K m j d0 s t h b st) 65
    (fun _ _ ⟨_, _, e, hA⟩ => by have := hA.hl; have := hA.bl; omega)
    (fun _ _ ⟨h, b, e, hA⟩ => Eventually.mono (step198 hp hpre hA) fun _ hq => by
      rcases hq with hq | ⟨rfl, rfl, hq⟩ | hq
      · exact .inl ⟨h, b + 1, by omega, hq⟩
      · exact .inl ⟨1, 0, by omega, hq⟩
      · exact .inr hq)
    ⟨h, b, rfl, hA⟩

/-- **The pair loop**: list `s` done, list `s + 24` next. -/
theorem from187 {s t : Nat} {st : MachineState} (hA : A187 k K m j d0 s t st) :
    Eventually stepX (A180 k K m j d0 (s + 24)) st :=
  loopTo (C := fun t st => A187 k K m j d0 s t st) (cN m d0 j s) (fun _ _ hA => by have := hA.tl; omega)
    (fun _ _ hA => Eventually.bind (step187 hp hpre hA) fun _ hq => hq.elim (fun h => .done _ (.inr h))
      fun h => Eventually.mono (from198 hp hpre h) fun _ h => .inl h) hA

/-- **Both lists**: from list 0 to 174 with child `j + 1` next. -/
theorem from180 {st : MachineState} (hA : A180 k K m j d0 0 st) :
    Eventually stepX (At k K m 174 (ISort m (j + 1))) st :=
  Eventually.bind (step180 hp hpre hA (.inl rfl)) fun _ h => Eventually.bind (from187 hp hpre h) fun _ h =>
    Eventually.bind (step180 hp hpre h (.inr rfl)) fun _ h => Eventually.bind (from187 hp hpre h) fun _ h =>
      step180e hp hpre h

end

omit [XHost] [AllocModel] in
theorem rdx_eq [Labels] {E : Env} (h : (SBool.cmp .eq .W64 (.reg .rdx) (.reg .rax)).eval E = true) :
    E.regs .rdx = E.regs .rax := by
  simp only [SBool.eval, Sym.eval, eqN, decide_eq_true_eq] at h
  exact BitVec.eq_of_toNat_eq h

/-- Walk `wT174`'s environment: the frame, the raw leanXMSS vector's header. -/
abbrev E174 (k : Nat) (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(R0 m, 1424), (rxH m, 24)] (fun _ => 0) (Host.addrOf (k + 252)).toBitVec

theorem env174 (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) : (E174 k m st).WF := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hR := r0_map hpre hB.ko
  have hx : (rxH m, 24) ∈ roL m := by simp [roL]
  have hX : Mapped st.data.dmem (rxH m) 24 ∧ NoWrap (rxH m) 24 := ⟨ro_kept hpre hB hx, (hpre.roMap _ hx).2⟩
  have aX := (ro_ap hpre hx (by simp)).2.1
  have aY := (ro_ap hpre hx (by simp)).2.2
  unfold Apart at aX aY
  env_with [hR, hX] [h1, h2, h3, hw, hr, h8, aX, aY]

theorem match174 (hpre : Pre K Kc F m) {j : Nat} {st : MachineState} (hA : At k K m 174 (ISort m j) st) :
    Match (E174 k m st) T174 st.data := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hal := hpre.al
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hA.bd.rsp.trans (r0_g m).symm
  have h15 := hA.inv.2.2.r15
  match_with using [T174] [hrsp, h15] [hr, hal, h1, h2]

/-- **A child left** (`wT174`, `j < n`): to 180, list 0 of child `j` next. -/
theorem step174 (hp : Placed code k) (hpre : Pre K Kc F m) {j : Nat} {st : MachineState}
    (hA : At k K m 174 (ISort m j) st) (hj : j < nCh m) : Eventually stepX (A180 k K m j st.data 0) st := by
  have hB := hA.bd
  have hI := hA.inv
  have hL := hI.2.2
  have hn16 := nch_le hpre
  have hl : Blk m st.data.dmem (Lp m st.data) (48 * nCh m) := hL.blk (by omega)
  have hln := hl.nw
  unfold NoWrap at hln
  have hwf := env174 (k := k) hpre hB
  have hm := match174 hpre hA
  have hdx : st.data.regs.get64 .rdx = Lp m st.data + BitVec.ofNat 64 (48 * j) := hL.rdx
  have hax : st.data.regs.get64 .rax = Lp m st.data + BitVec.ofNat 64 (48 * nCh m) := hL.rax
  have hne : st.data.regs.get64 .rdx ≠ st.data.regs.get64 .rax := by
    rw [hdx, hax]
    intro e
    have e' := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp e)
    simp only [BitVec.toNat_ofNat] at e'
    rw [Nat.mod_eq_of_lt (by omega_only [hj, hn16]), Nat.mod_eq_of_lt (by omega_only [hn16])] at e'
    omega_only [e', hj]
  ok_split wT174_ok with k3 cx3 dx3 r83 sp3 m3 rg3 k1 ax1 dx1 di1 sp1 r151 l64 ww1 rg1 k2 ax2 bx2 dx2 si2 di2 sp2
    r152 l24' l64' ww2 rg2
  -- `walk_open` without its leaf refutation (its `leaf_only` is slow on the overflow test's conditions)
  refine walk_then hp wT174 hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  repeat' apply And.intro
  all_goals
    intro st1 hl
    have hm1 := hl.1
    have hc1 := hl.2.1
    have hpc1 := hl.2.2
    clear hl
    dsimp -failIfUnchanged only at hm1 hc1 hpc1
  · exact absurd (rdx_eq hc1.2.1) hne
  · exact absurd (rdx_eq hc1.2.2.1) hne
  · exact absurd (rdx_eq hc1.2.2.1) hne
  have hsp1 : rspOf st1.data = rspOf st.data :=
    (reg_of hm1 sp3).trans ((eval_ptr rfl 32).trans (hB.rsp.trans (r0_g m).symm).symm)
  have hk : ∀ q ∈ [Reg64.rax, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 k3 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp)
  refine .done _ ⟨hpc1, ⟨body_same hB (hm1.dmem_eq hwf m3) hsp1 hm1.df, hm1.dmem_eq hwf m3, hI, hj,
    hk _ (by simp), hk _ (by simp), hk _ (by simp), hk _ (by simp), hk _ (by simp), ?_, ?_⟩, .inl rfl, ?_⟩
  · rw [reg_of hm1 cx3]
    show st.data.regs.get64 .rdx = _
    rw [hdx, lvA, Nat.add_zero]
  · rw [reg_of hm1 dx3]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 48) = _
    rw [hdx]
    simp only [BinOp.apply, low_W64, ext_W64, lvA]
    rw [addr_eq _ (by omega_only [] : 48 * j + 48 = 48 * (j + 1) + 0)]
  · rw [reg_of hm1 r83]; rfl

/-- **A child's lists sorted** (174 to 174). -/
theorem sortOk {D : Nat} : SortOk F k K Kc D := fun hp _ m hpre j st hA hj =>
  Eventually.bind (step174 hp hpre hA (lt_of_lt_of_eq hj (nC_eq m)))
    fun _ (h : A180 k K m j st.data 0 _) => from180 hp hpre h

end

end X86.Pilot.NodeAggSort
