module

public import X86.Pilot.MlFoldEntry
public import X86.Pilot.Block

/-!
# `multilinear::fold`: from 29 to 48, the `DIV`

The vector's words go to the frame; `n % (2 width)` by a 64-bit `DIV`, or a 32-bit one when both operands fit.
-/

namespace X86.Pilot.MlFold

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Multilinear_fold

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **At 48** from a state matching a leaf whose facts are those of both `DIV`s' continuations. -/
theorem at48_of {k : Nat} {m : MachineData} {blk : BitVec 64} {st st' : MachineState} (hpre : Pre m)
    (hA : At29 k m blk st) {S : SState} (hm : Match (EF m st.data 0) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + 48)) (hk : keeps S [.rcx, .rbp, .r8, .r11, .r12, .r13, .r15] = true)
    (h14 : S.reg .r14 = some twoW) (hsp : S.reg .rsp = some (.ptr 0 8)) (h8 : loadSym S.mem 0 8 8 = .reg .r11)
    (h16 : loadSym S.mem 0 16 8 = .reg .r8) (h24 : loadSym S.mem 0 24 8 = .lit 0)
    (hww : writesWithin S [(0, 8, 32)] = true) (hr : S.regions = [152])
    (hdx : reg st'.data .rdx = BitVec.ofNat 64 (nOf m % (2 * wOf m))) : At48 k m blk st' := by
  have hs := hpre.stk
  have hwf := wf_F hs hA.cf.kept 0
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨hcx, hbp, h8r, h11, h12, h13, h15⟩ := hk
  have hw : ∀ o (v : Sym), o + 8 ≤ 152 → loadSym S.mem 0 o 8 = v →
      word st'.data.dmem (B m + BitVec.ofNat 64 o) = v.eval (EF m st.data 0) := fun o v ho hv => by
    rw [← hv]
    exact hm.word hwf (r := 0) (sz := 152) (by rw [hr]; rfl) rfl ho
  have hf := frame144 hs hA.cf.kept hm hww (by decide)
  refine ⟨hpc, (hm.regs .rsp _ hsp).trans (eval_ptr rfl 8), (hm.regs .r8 _ h8r).trans hA.r8,
    (hm.regs .r11 _ h11).trans hA.r11, (hm.regs .rcx _ hcx).trans hA.rcx, (hm.regs .r12 _ h12).trans hA.r12,
    (hm.regs .r13 _ h13).trans hA.r13, (hm.regs .rbp _ hbp).trans hA.rbp, (hm.regs .r15 _ h15).trans hA.r15, hdx,
    ?_, hA.cf.walk hm hwf hww (r := 0) (sz := 152) rfl (avoid_ws m (by decide)) (by
      intro q hq hne
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact absurd rfl hne), fun p hp => ?_, Body.step hs hA.body hf (fun _ h => .inl h) (hm.kept hwf)⟩
  · refine (hm.regs .r14 _ h14).trans ?_
    show BinOp.apply .add .W64 (reg st.data .rcx) (reg st.data .rcx) = _
    rw [add_eval, hA.rcx, two_eval]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact (hw 8 _ (by decide) h8).trans hA.r11
    · exact (hw 16 _ (by decide) h16).trans hA.r8
    · exact hw 24 _ (by decide) h24

/-- **From 29 to 48**. -/
theorem mid29 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {blk : BitVec 64} {st : MachineState}
    (hA : At29 k m blk st) : Eventually (stepX) (At48 k m blk) st := by
  have hs := hpre.stk
  have hw1 := hpre.w1
  have hwl := hpre.wLt
  let E := EF m st.data 0
  have hwf : E.WF := wf_F hs hA.cf.kept 0
  have hm : Match E SB st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩
    trivial trivial trivial
  have h2 : (Sym.bin .add .W64 (.reg .rcx) (.reg .rcx)).eval E = BitVec.ofNat 64 (2 * wOf m) := by
    show BinOp.apply .add .W64 (reg st.data .rcx) (reg st.data .rcx) = _
    rw [add_eval, hA.rcx, two_eval]
    rfl
  have h2n : (BitVec.ofNat 64 (2 * wOf m)).toNat = 2 * wOf m := by
    rw [BitVec.toNat_ofNat]; omega
  ok_split wJ_ok with hk1 hsp1 h81 h161 h241 hww1 hk2 hsp2 h82 h162 h242 hww2 hr2 hr1
  ok_split wJ_dx with hdx1 hdx2 h141 h142
  refine walk_then hp wJ hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨_, hc, _⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- `2 width = 0`: excluded.
    exfalso
    have h : CmpOp.apply .eq .W64 ((Sym.bin .add .W64 (.reg .rcx) (.reg .rcx)).eval E) (BitVec.ofNat 64 0) = true :=
      hc.1
    rw [h2] at h
    simp only [CmpOp.apply, low_W64, beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [h2n] at this
    simp at this
    omega
  · -- Both below `2 ^ 32`: `DIV` at 32 bits.
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (reg st.data .r15)
      ((Sym.bin .add .W64 (.reg .rcx) (.reg .rcx)).eval E)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true :=
      hc1.1
    simp only [CmpOp.apply, low_W64, beq_iff_eq] at h1
    obtain ⟨hx, hy⟩ := Block.lt32 h1
    rw [h2, h2n] at hy
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wJ_d32
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdp : (divD .W32 .r14 :: code.drop 48).IsInfixAt Host.prog (k + 47) :=
      List.IsInfixAt.trans (show (divD .W32 .r14 :: code.drop 48).IsInfixAt code 47 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    have h14 : d1.regs.get64 .r14 = BitVec.ofNat 64 (2 * wOf m) := (hm1.regs .r14 _ h141).trans h2
    refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR hdx1]
      rfl
    · rw [get_low, h14]
      simp only [low, BitVec.toNat_setWidth, Width.bits, BitVec.toNat_ofNat]
      omega
    have hst : S47 = S' := by rw [S47, lJ1, hS']; rfl
    subst hst
    ok_split s47_ok with hk hr14 hdx hsp h8 h16 h24 hww hr
    refine .done _ (at48_of hpre hA hm2 hpc2 hk hr14 hsp h8 h16 h24 hww hr ?_)
    refine (hm2.regs .rdx _ hdx).trans ?_
    show BinOp.apply .umod .W32 (UnOp.apply .trunc .W32 (reg st.data .r15))
      ((Sym.bin .add .W64 (.reg .rcx) (.reg .rcx)).eval E) = _
    rw [h2, umod32_eval _ _ hx (by rw [h2n]; exact hy), h2n, hA.r15]
    rfl
  · -- `DIV` at 64 bits.
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wJ_d64
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdp : (divD .W64 .r14 :: code.drop 43).IsInfixAt Host.prog (k + 42) :=
      List.IsInfixAt.trans (show (divD .W64 .r14 :: code.drop 43).IsInfixAt code 42 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    have h14 : d1.regs.get64 .r14 = BitVec.ofNat 64 (2 * wOf m) := (hm1.regs .r14 _ h142).trans h2
    refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR hdx2]
      rfl
    · rw [get_low, h14, low_W64, h2n]
      omega
    have hst : S43 = S' := by rw [S43, lJ2, hS']; rfl
    subst hst
    ok_split wJ43_ok with hk hr14 hdx hsp h8 h16 h24 hww hr
    refine walk_then hp wJ43 hwf (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _
      (at48_of hpre hA hm3 hpc3 hk hr14 hsp h8 h16 h24 hww hr ?_), trivial⟩
    refine (hm3.regs .rdx _ hdx).trans ?_
    show BinOp.apply .umod .W64 (reg st.data .r15) ((Sym.bin .add .W64 (.reg .rcx) (.reg .rcx)).eval E) = _
    rw [h2, umod64_eval, h2n, hA.r15]
    rfl

end

end

end X86.Pilot.MlFold
