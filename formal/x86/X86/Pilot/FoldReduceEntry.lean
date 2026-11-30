module

public import X86.Pilot.FoldReduceJoin
public import X86.Pilot.FoldReduceWalksR

/-!
# `fold_reduce`: the entry to `__rust_alloc`'s return

`wA` pushes, stores `n`, the captures' pointer and `blocks`, and calls `__rust_alloc(16 blocks, 8)`; its contract (a
nonnull block) gives the buffer (`At17`).
-/

namespace X86.Pilot.FoldReduce

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)
open X86.Code.F.Stable_parallel_fold_reduce

@[expose] public section

theorem keepR [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) : d.regs.get64 q = E.regs q :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

/-- `min(n, 128)`, as `cmovb` computes it. -/
theorem blS_eval [Labels] (E : Env) : blS.eval E = BitVec.ofNat 64 (min (E.regs .rdi).toNat 128) := by
  have hx := (E.regs .rdi).isLt
  have e : blS.eval E =
      if (E.regs .rdi).ult (BitVec.ofNat 64 128) = true then E.regs .rdi else BitVec.ofNat 64 128 := by
    simp only [blS, Sym.eval, SBool.eval, CmpOp.apply, low_W64]
  have hc : (E.regs .rdi).ult (BitVec.ofNat 64 128) = decide ((E.regs .rdi).toNat < 128) := rfl
  rw [e, hc]
  by_cases h : (E.regs .rdi).toNat < 128
  · simp only [h, decide_true, ↓reduceIte]
    rw [Nat.min_eq_left (by omega)]
    exact ofNatT _
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.min_eq_right (by omega)]

theorem sz_tab : ∀ v : Fin 129, BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 v.val))
    (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * v.val) := by decide +kernel

/-- `16 blocks`, in 32 bits. -/
theorem szS_eval [Labels] (E : Env) : szS.eval E = BitVec.ofNat 64 (16 * min (E.regs .rdi).toNat 128) := by
  have e : szS.eval E = BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (blS.eval E)) (BitVec.ofNat 64 4) := by
    simp only [szS, Sym.eval]
  rw [e, blS_eval]
  exact sz_tab ⟨_, by omega⟩

section
variable [AllocModel] [XHost]

/-- After `__rust_alloc` (17): the buffer at RAX, fresh and live; `blocks` in R15, `16 blocks` in RBX. -/
structure At17 (D k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 17)
  rsp : rspOf st.data = B0 m + BitVec.ofNat 64 8
  rax : reg st.data .rax ≠ 0
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nb m)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (16 * nb m)
  cf : CallFrame m (B0 m) (wsA m) st.data
  own : Fresh m.dmem st.data.dmem (reg st.data .rax) (16 * nb m)
  lvp : live st.data.dmem (reg st.data .rax) = some (16 * nb m)
  lv : ∀ q, q ≠ reg st.data .rax → live st.data.dmem q = live m.dmem q
  f : SameOutside m.dmem st.data.dmem (Fr D m)
  cs : reg st.data .rbp = reg m .rbp ∧ reg st.data .r13 = reg m .r13

omit [AllocModel] [XHost] in
theorem wsA_le {m : MachineData} : ∀ w ∈ wsA m, 16 ≤ w.1 ∧ w.1 + 8 ≤ 120 := by
  have h : (wsA m).all (fun w ↦ decide (16 ≤ w.1 ∧ w.1 + 8 ≤ 120)) = true := rfl
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp h w hw)

/-- **The entry to `__rust_alloc`'s return.** -/
theorem toA17 {D k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (h : Pre D m) :
    Eventually stepX (At17 D k m) ⟨m, Host.addrOf k⟩ := by
  have hN := nums h
  have zR := hN.zR
  have r8 := hN.r8
  have kN := hN.kN
  have bN := hN.bN
  have nb128 := hN.nb128
  have n64 := hN.n64
  unfold Z at zR kN
  obtain ⟨b0m, b0n, b0g, -⟩ := reg0 h
  have b0nw := b0n
  unfold NoWrap at b0nw
  let E := Env.ofMachine m [(B0 m, 120)] (fun _ ↦ 0) (Host.addrOf (k + 17)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨(b112 m).symm.trans (eval_ptr rfl 112).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with a_di a_bx a_si a_15 a_sp a_k a16 a24 a32 a_push a_ww a_rg
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  have hs := stk h
  have hsp3 : rspOf st3.data = R 112 m := (hm3.regs .rsp _ a_sp).trans ((ptr0 rfl).trans (r112 m).symm)
  have hk3 : Kept m.dmem st3.data.dmem := hm3.kept hwf
  have hww3 : SameOutside m.dmem st3.data.dmem (InRange (B0 m + BitVec.ofNat 64 0) (112 - 0)) :=
    hm3.sameOutside_range hwf a_ww (r := 0) (sz := 120) (lo := 0) (hi := 112) rfl (b0n.mono (by decide))
      (by decide)
  rw [BitVec.add_zero, Nat.sub_zero] at hww3
  have hf3 : SameOutside m.dmem st3.data.dmem (InRange (R 112 m) 112) := by rw [r112]; exact hww3
  have hal : RustAlloc.alignOf st3.data = 2 ^ (RustAlloc.alignOf st3.data).log2 := by
    unfold RustAlloc.alignOf
    rw [show reg st3.data .rsi = _ from hm3.regs .rsi _ a_si]
    show (BitVec.ofNat 64 8).toNat = 2 ^ (BitVec.ofNat 64 8).toNat.log2
    decide +kernel
  have hpre1 := rustAllocPre hs hsp3 hk3 (hm3.df.trans rfl) hal
  have hbl : blS.eval E = BitVec.ofNat 64 (nb m) := blS_eval E
  have hsz : szS.eval E = BitVec.ofNat 64 (16 * nb m) := szS_eval E
  -- The frame's words at the call.
  have hW : ∀ o, o + 8 ≤ 120 → word st3.data.dmem (B0 m + BitVec.ofNat 64 o) = (loadSym wA.S0.mem 0 o 8).eval E :=
    fun o ho ↦ hm3.word hwf (r := 0) (sz := 120) (by rw [a_rg]; rfl) rfl ho
  have hpush : ∀ q o, (q, o) ∈ pushL → word st3.data.dmem (B0 m + BitVec.ofNat 64 o) = reg m q := fun q o hq ↦ by
    have e := beq_iff_eq.mp (List.all_eq_true.mp a_push (q, o) hq)
    have ho : o + 8 ≤ 120 := by
      simp only [pushL, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hq
      rcases hq with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
    exact (hW o ho).trans (congrArg (Sym.eval E) e)
  have cf3 : CallFrame m (B0 m) (wsA m) st3.data := by
    refine ⟨fun w hw ↦ ?_, hm3.df, hk3⟩
    simp only [wsA, wsS, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW 16 (by decide)).trans (congrArg (Sym.eval E) a16)
    · exact (hW 24 (by decide)).trans (congrArg (Sym.eval E) a24)
    · exact (hW 32 (by decide)).trans ((congrArg (Sym.eval E) a32).trans hbl)
    · exact hpush .rbx 80 (by simp [pushL])
    · exact hpush .r12 88 (by simp [pushL])
    · exact hpush .r14 96 (by simp [pushL])
    · exact hpush .r15 104 (by simp [pushL])
    · have e := hww3.word (a := B0 m + BitVec.ofNat 64 112) fun i hi hx ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        have := inN (b0n.mono (by decide)) hx
        rw [toNat_add_ofNat _ _ (by omega)] at this
        omega
      exact e.trans (by rw [b112])
  refine call_leaf hpc3 hra hpre1 fun st4 hpc4 hsp4 hq ↦ .done _ ?_
  obtain ⟨hp0, hF, -, hadd, hfr, hfr1, hsv⟩ := afterRustAlloc hs hsp3 hk3 hf3 hq
  have hdi : (reg st3.data .rdi).toNat = 16 * nb m := by
    rw [show reg st3.data .rdi = _ from hm3.regs .rdi _ a_di, hsz, BitVec.toNat_ofNat]
    omega
  rw [hdi] at hF hadd hfr hfr1
  have hWR : (WR 112 m).toNat = (rspOf m).toNat - (stack + 32 + 112) := toNat_below (by omega)
  have cf4 : CallFrame m (B0 m) (wsA m) st4.data := cf3.call hsv hfr1 fun w hw j hj hx ↦ by
    have ho := wsA_le w hw
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (b0m _ (by omega)) hx
    · exact not_inRange_of_apart b0g b0n base_nw (by omega) hx
    · have hb : (B0 m + BitVec.ofNat 64 (w.1 + j)).toNat = (B0 m).toNat + (w.1 + j) :=
        toNat_add_ofNat _ _ (by omega)
      have := (inRange_iff (x := WR 112 m) (n := stack + 32) (by rw [hWR]; omega)).mp hx
      rw [hb, hWR] at this
      omega
  refine ⟨hpc4, ?_, hp0, ?_, ?_, cf4, hF, hadd.1, hadd.2, hfr.mono fun q hq ↦ ?_,
    (hsv.1 .rbp rfl).trans (keepR hm3 a_k (by simp)), (hsv.1 .r13 rfl).trans (keepR hm3 wA_r13 (by simp))⟩
  · rw [hsp4, hsp3, r112]
  · exact (hsv.1 .r15 rfl).trans ((hm3.regs .r15 _ a_15).trans hbl)
  · exact (hsv.1 .rbx rfl).trans ((hm3.regs .rbx _ a_bx).trans hsz)
  · rcases hq with hq | hq | hq
    · exact .inr (.inr (fresh_none hF hq))
    · exact .inr (.inl hq)
    · refine .inl ?_
      have hw := h.wNw
      unfold NoWrap at hw
      have := (inRange_iff (hs.wNw.mono (by omega))).mp hq
      rw [hWR] at this
      refine (inRange_iff (x := K D m) (n := Z D) (by omega)).mpr ?_
      rw [kN]
      unfold Z at *
      omega

end

end

end X86.Pilot.FoldReduce
