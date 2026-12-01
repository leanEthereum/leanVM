module

public import X86.Pilot.Drop2Steps

/-!
# `<Vec<Result<(F128, Hints), AggregateError>> as Drop>::drop`: the contract

`entry`: the pushes, to the return (no elements) or the head. `ustep`: the next element or the return. `spec`: the
loop by `Sym.loop`, `Drop5`'s contract and `free`'s assumed.
-/

namespace X86.Pilot.Drop2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall X86.Code.F.Drop_f81826c4
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB SameB same_off mem_buf)
open X86.Pilot.Drop5 (eAt vv pM nM nw az_eval)

@[expose] public section

theorem cntB_eval [Labels] {E : Env} {n j : Nat} (hr : E.regs .rbx = BitVec.ofNat 64 (n - j)) (hj : j < n)
    (hn : n < 2 ^ 64) :
    (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .rbx) (.lit 1)) (.lit 0))).eval E = !decide (j + 1 = n) := by
  show (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (E.regs .rbx) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = _
  rw [hr]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  have h1 : BitVec.ofNat 64 (n - j) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (n - (j + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [h1]
  by_cases h : j + 1 = n
  · simp [h]
  · have : BitVec.ofNat 64 (n - (j + 1)) ≠ 0 := by
      intro h'
      have h2 : (BitVec.ofNat 64 (n - (j + 1))).toNat = 0 := by rw [h']; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
      omega
    simpa [h] using this

theorem F_ret (m : MachineData) : F m + BitVec.ofNat 64 32 = rspOf m := BitVec.sub_add_cancel _ _

theorem F_ret8 (m : MachineData) : F m + BitVec.ofNat 64 40 = rspOf m + 8#64 := by
  rw [show BitVec.ofNat 64 40 = BitVec.ofNat 64 32 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc, F_ret]

section
variable [AllocModel] {m : MachineData}

def Ret [XHostV] (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- **The entry**: the pushes, then the return (no elements) or element 0's head. -/
theorem entry [XHostV] {k : Nat} (hp : Placed code k) (hpre : Pre m) :
    Eventually (stepX) (fun st => Ret m st ∨ Hd k m 0 st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have hsp := hpre.sp; have w0 := hpre.wNw; have t0 := hpre.tNw; have tW := hpre.tW
  unfold NoWrap at w0 t0; unfold Apart at tW
  have hF : Mapped m.dmem (F m) 40 := by rw [F_eq hpre]; exact hpre.wMap.shift (by omega)
  have hwf : (Env.ofMachine m [(F m, 40)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨hF, nw (a := F m) (n := 40) (by omega)⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (Env.ofMachine m [(F m, 40)] (fun _ => 0) 0) eS m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 32).trans (F_ret m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with sp0 mem0 pop0 c1 sp1 rbx1 r141 ww1 sv1 rg0 rg1
  obtain ⟨cb, c12, c13, c15⟩ := com_spec c1
  have hn := az_eval (Env.ofMachine m [(F m, 40)] (fun _ => 0) 0) (.reg .rsi)
  have hret : word m.dmem (F m + BitVec.ofNat 64 32) = word m.dmem (rspOf m) := by rw [F_ret]
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hd : st'.data.dmem = m.dmem := hm'.dmem_eq hwf mem0
    have hn0 : nM m = 0 := by have := hcd.1; dsimp only at this; rw [hn] at this; exact of_decide_eq_true this
    refine ⟨exit_ret (r := 0) rfl hF (o := 32) (by decide) hret hpc', exit_rsp hm' rfl sp0 (k := 40) (F_ret8 m), ?_,
      exit_saved hm' (r := 0) rfl hF pop0 (fun p hp => nomatch hp) fun q _ _ => rfl⟩
    show Eff m st'.data (blks m.dmem (pM m) (nM m)) (W m) K
    rw [hn0]
    exact Eff.none (hpre.wNw.mono (by omega)) (hpre.wG.mono (by omega) (Nat.le_refl _)) (SameOutside.of_eq hd _)
      (fun p hp => by rw [hd]; exact hp) hm'.df
  · have hn0 : nM m ≠ 0 := by have := hcd.1; dsimp only at this; rw [hn] at this; exact of_decide_eq_false this
    have hs := hm'.sameOutside_range hwf ww1 (r := 0) (sz := 40) (lo := 8) (hi := 32) rfl
      (nw (a := F m) (n := 32) (by omega)) (by decide)
    refine ⟨hpc', ⟨(hm'.regs .rsp _ sp1).trans (eval_ptr rfl 8), ⟨hm'.regs .rbp _ cb, hm'.regs .r12 _ c12,
      hm'.regs .r13 _ c13, hm'.regs .r15 _ c15, fun q hq => ?_, fun i hi => hs _ ?_, fun i hi => hs _ ?_⟩,
      ⟨blkM m, rfl⟩,
      Eff.none (hpre.wNw.mono (by omega)) (hpre.wG.mono (by omega) (Nat.le_refl _)) (hs.mono fun q h => ?_)
        (hm'.kept hwf) hm'.df⟩, by omega, ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := saves_off q hq
      rw [hm'.word hwf (r := 0) (sz := 40) (by rw [rg1]; rfl) rfl (by omega), savesOk_spec sv1 q hq]
      rfl
    · range_omega
    · range_omega
    · revert h; range_omega
    · refine (hm'.regs .r14 _ r141).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 40) (reg m .rdi) = _
      simp only [BinOp.apply, low_W64, ext_W64, el, eAt, Nat.mul_zero, BitVec.add_zero]
      exact BitVec.add_comm _ _
    · refine (hm'.regs .rbx _ rbx1).trans ?_
      show reg m .rsi = _
      rw [Nat.sub_zero]
      unfold nM
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The element's end**: the next element's head, or the return. -/
theorem ustep [XHostV] {k : Nat} (hp : Placed code k) (hpre : Pre m) {i : Nat} {st : MachineState} (h : Ud k m i st) :
    Eventually (stepX) (fun st' => Hd k m (i + 1) st' ∨ Ret m st') st := by
  obtain ⟨hwf, -, -⟩ := env1 hpre h.pt h.lt (vars := fun _ => 0) (ret := 0)
  obtain ⟨r0, hL0⟩ := h.pt.pfx
  have hF := fmap hpre hL0 h.pt.eff
  have hm : Match (Env.ofMachine st.data [(F m, 40), (el m i, 48)] (fun _ => 0) 0) hS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm, h.r14.trans (ptr10 rfl 40).symm,
      trivial⟩ trivial trivial trivial
  ok_split wU_ok with c0 sp0 mem0 r140 rbx0 sp1 mem1 pop1 rg0 rg1
  have hlt : nM m < 2 ^ 64 := (reg m .rsi).isLt
  have hcnt := cntB_eval (E := Env.ofMachine st.data [(F m, 40), (el m i, 48)] (fun _ => 0) 0) h.rbx h.lt hlt
  refine walk_then hp wU hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hne : i + 1 ≠ nM m := by
      have := hcd.1; dsimp only at this; rw [hcnt] at this
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this
    have hww : writesWithin wU.S0 [(0, 0, 8)] = true := by simp [writesWithin, mem0]
    obtain ⟨hc', hs'⟩ := com_walk hpre h.pt.com hwf hm' hww c0
    refine ⟨hpc', ⟨(hm'.regs .rsp _ sp0).trans (eval_ptr rfl 8), hc', h.pt.pfx,
      eff_walk hpre hL0 h.pt.eff hs' (hm'.kept hwf) hm'.df⟩, by have := h.lt; omega, ?_, ?_⟩
    · refine (hm'.regs .r14 _ r140).trans ((ptr10 rfl 88).trans ?_)
      unfold el eAt
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show 48 * i + 88 = 48 * (i + 1) + 40 by omega]
    · refine (hm'.regs .rbx _ rbx0).trans ?_
      show BinOp.apply .sub .W64 (reg st.data .rbx) (BitVec.ofNat 64 1) = _
      have := h.lt
      have h1 : BitVec.ofNat 64 (nM m - i) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (nM m - (i + 1)) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      rw [h.rbx]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact h1
  · have heq : i + 1 = nM m := by
      have := hcd.1; dsimp only at this; rw [hcnt] at this
      simp only [Bool.not_eq_false', decide_eq_true_eq] at this
      exact this
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf mem1
    have hret : word st.data.dmem (F m + BitVec.ofNat 64 32) = word m.dmem (rspOf m) := by
      rw [F_ret]; exact word_congr h.pt.com.ret
    refine ⟨exit_ret (r := 0) rfl hF (o := 32) (by decide) hret hpc', exit_rsp hm' rfl sp1 (k := 40) (F_ret8 m), ?_,
      exit_saved hm' (r := 0) rfl hF pop1 (fun p hp => ⟨by have := saves_off p hp; omega, h.pt.com.sv p hp⟩)
        fun q hq hn => ?_⟩
    · show Eff m st'.data (blks m.dmem (pM m) (nM m)) (W m) K
      rw [← heq]
      exact eff_walk hpre hL0 h.pt.eff (SameOutside.of_eq hd _) (fun p hp => by rw [hd]; exact hp) hm'.df
    · have hm6 := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm6
      rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (by simp [saves]) hn
      · exact h.pt.com.rbp
      · exact h.pt.com.r12
      · exact h.pt.com.r13
      · exact absurd (by simp [saves]) hn
      · exact h.pt.com.r15

theorem elem [XHostV] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hd5 : Spec (Labels.label X86.Code.F.Drop_01ade6b1.sym) Drop5.Pre Drop5.Post) (hpre : Pre m) {i : Nat}
    {st : MachineState} (h : Hd k m i st) : Eventually (stepX) (Ud k m i) st :=
  Eventually.bind (head hp hfree hpre h) fun _ h1 => h1.elim (fun hu => .done _ hu) fun hs =>
    Eventually.bind (sstep hp hpre hd5 hs) fun _ h2 => cstep hp hfree hpre h2

/-- **The contract of `<Vec<Result<(F128, Hints), AggregateError>> as Drop>::drop`**: placed anywhere, given
`free`'s contract and `Drop5`'s at its label, it frees every block of the elements (`blkM`), its stack `K` the only
other change. -/
theorem spec [XHostV] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hd5 : Spec (Labels.label X86.Code.F.Drop_01ade6b1.sym) Drop5.Pre Drop5.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h0 => ?_
  rcases h0 with hr | hh
  · exact .done _ hr
  · refine Sym.loop (Q := Ret m) (fun n st => (∃ i, n = 2 * (nM m - i) ∧ Hd k m i st) ∨
      (∃ i, n + 1 = 2 * (nM m - i) ∧ Ud k m i st)) (fun n st hI => ?_) (.inl ⟨0, rfl, hh⟩)
    rcases hI with ⟨i, rfl, hH⟩ | ⟨i, hi, hU⟩
    · exact Eventually.mono (elem hp hfree hd5 hpre hH) fun s' hu =>
        .inr ⟨2 * (nM m - i) - 1, by have := hH.lt; omega, .inr ⟨i, by have := hH.lt; omega, hu⟩⟩
    · exact Eventually.mono (ustep hp hpre hU) fun s' h => h.elim
        (fun hh => .inr ⟨2 * (nM m - (i + 1)), by have := hh.lt; omega, .inl ⟨i + 1, rfl, hh⟩⟩) .inl

end

end

end X86.Pilot.Drop2
