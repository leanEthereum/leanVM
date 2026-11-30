module

public import X86.Pilot.EqTabDispPre

/-!
# `multilinear::eq_table`: from `malloc`'s return to `dispatch`'s call

`wM`: the null check (refuted, the block is nonnull), the output's capacity `1 << n` and pointer, the closure
`[&high, &low, out]` at `B + 32`, the call (`AtD`).
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks
open X86.Code.F.Multilinear_eq_table
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt outOf rP nOf rV lenOf szOf blk shlB ofNatTo)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **To `dispatch`'s call**: from `malloc`'s return, through `wM`. -/
theorem toD {D k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre D m)
    {q h o : BitVec 64} {R : MachineState → Prop} (st : MachineState) (hA : At102 D k m q h o st)
    (cont : ∀ st1, AtD D m q h o st1.data → st1.pc = Labels.label X86.End.dispatchLabel →
      retOf st1.data = Host.addrOf (k + 116) → Eventually (stepX) R st1) : Eventually (stepX) R st := by
  obtain ⟨hBN, hBm, hBn, hBG, hBo, -⟩ := frame hpre
  have hM := hA.mid
  have hk := hM.cf.kept
  have hn58 := hpre.n58
  have hBo' := hBo
  have hBG' := hBG
  have oG' := hpre.oG
  have hBn' := hBn
  have oN' := hpre.oNw
  have bg := base_nw (self := ‹AllocModel›)
  unfold Apart at hBo' hBG' oG'
  unfold NoWrap at hBn' oN' bg
  let E := Env.ofMachine st.data [(B m, 120), (outOf m, 16)] (fun _ => 0) (Host.addrOf (k + 116)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hBm.of_kept hk, hBn⟩, ⟨(hpre.oMap.mono (by decide)).of_kept hk, hpre.oNw.mono (by decide)⟩] [hBo']
  have h0 : Match E (init [120, 16] [(.rsp, .ptr 0 8)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hm : Match E SM st.data := h0.withAlias (by
    show st.data.regs.get64 .r15 = _
    rw [Env.base_eq (b := outOf m) (n := 16) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    exact hA.r15)
  refine walk_then hp wM hwf (by walk_ret) hA.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · have hc0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .rax) (E.regs .rax)) (BitVec.ofNat 64 0) = true :=
      hc.1
    rw [show E.regs .rax = o from hA.rax] at hc0
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at hc0
    exact absurd hc0 hA.o0
  ok_split wM_ok with c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
  have hf1 : SameOutside st.data.dmem st1.data.dmem (fun a => ((B m).toNat ≤ a.toNat ∧ a.toNat < (B m).toNat + 8) ∨
      ((B m).toNat + 32 ≤ a.toNat ∧ a.toNat < (B m).toNat + 56) ∨
      ((outOf m).toNat ≤ a.toNat ∧ a.toNat < (outOf m).toNat + 16)) :=
    (hm1.sameOutside_within hwf c7).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · have hb' : ([(B m, 120), (outOf m, 16)] : List (BitVec 64 × Nat))[0]? = some (b, sz) := hb
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact .inl ⟨by omega, h2⟩
      · have hb' : ([(B m, 120), (outOf m, 16)] : List (BitVec 64 × Nat))[0]? = some (b, sz) := hb
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact .inr (.inl ⟨h1, h2⟩)
      · have hb' : ([(B m, 120), (outOf m, 16)] : List (BitVec 64 × Nat))[1]? = some (b, sz) := hb
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact .inr (.inr ⟨by omega, h2⟩)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hlv1 : ∀ p, live st1.data.dmem p = live st.data.dmem p := live_eq hf1 fun j hj hx => by
    rw [toNat_add_ofNat _ _ (by omega_only [bg, hj])] at hx
    omega_only [hx, hj, hBG', oG']
  have kr : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], reg st1.data r = reg st.data r := fun r hr =>
    hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp c14 r hr))
  have hcs1 : ∀ r ∈ [Reg64.rbp, .r13], reg st1.data r = reg st.data r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact kr _ (by simp)
    · exact kr _ (by simp)
  have hM1 : Mid D m q h st1.data := hM.keep hpre (hf1.mono fun a ha => by
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inr (.inl ((inRange_iff (hBn.mono (by decide))).mpr ⟨h1, by omega⟩))
      · exact .inr (.inl ((inRange_iff (hBn.mono (by decide))).mpr ⟨by omega, h2⟩))
      · exact .inr (.inr ((inRange_iff hpre.oNw).mpr ⟨h1, by omega⟩)))
    hk1 hm1.df (fun p _ => hlv1 p) hcs1
  have hW1 : ∀ c, c + 8 ≤ 120 → word st1.data.dmem (B m + BitVec.ofNat 64 c) =
      (loadSym wM.S1.mem 0 c 8).eval E := fun c hc => hm1.word hwf (r := 0) (sz := 120) (by rw [c8]; rfl) rfl hc
  have hO1 : ∀ c, c + 8 ≤ 16 → word st1.data.dmem (outOf m + BitVec.ofNat 64 c) =
      (loadSym wM.S1.mem 1 c 8).eval E := fun c hc => hm1.word hwf (r := 1) (sz := 16) (by rw [c8]; rfl) rfl hc
  have kw : ∀ c, 8 ≤ c → c + 8 ≤ 32 → word st1.data.dmem (B m + BitVec.ofNat 64 c) =
      word st.data.dmem (B m + BitVec.ofNat 64 c) := fun c h1 h2 => hf1.word fun j hj hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hBn', h2, hj])] at hx
    omega_only [hx, hBo', h1, h2, hj]
  have hsh : (Sym.bin .shl .W64 (.lit 1) (.reg .rbx)).eval E = BitVec.ofNat 64 (lenOf m) := by
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (E.regs .rbx) = _
    rw [show E.regs .rbx = reg m .rdx from hA.rbx, ofNatTo (reg m .rdx), shlB _ (by unfold nOf at hn58; omega)]
    unfold lenOf nOf
    rw [show (BitVec.ofNat 64 1).toNat = 1 from rfl, Nat.one_mul]
  have hcall : DispatchKit.callOf st1.data = Labels.label taskL := by
    unfold DispatchKit.callOf
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ c11]
    have hz := hpre.z32
    have e : (Sym.un .trunc .W32 (.label taskL)).eval E = (Labels.label taskL).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      show (UnOp.apply .trunc .W32 (Labels.label taskL).toBitVec).toNat = _
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
      omega
    rw [e]
    rfl
  have w0 := hO1 0 (by decide)
  rw [BitVec.add_zero] at w0
  refine cont st1
    { rsp := (hm1.regs .rsp _ c9).trans (ptr0 rfl)
      rdi := (hm1.regs .rdi _ c10).trans hsh
      rdx := (hm1.regs .rdx _ c12).trans (eval_ptr rfl 32)
      rbx := (hm1.regs .rbx _ c13).trans hsh
      r15 := (kr .r15 (by simp)).trans hA.r15
      call := hcall
      c0 := ?_
      c8 := ?_
      c16 := ?_
      l8 := (kw 8 (by decide) (by decide)).trans hA.l8
      l16 := (kw 16 (by decide) (by decide)).trans hA.l16
      l24 := (kw 24 (by decide) (by decide)).trans hA.l24
      mid := hM1
      o0 := hA.o0
      oF := ⟨hA.oF.1, hA.oF.2.1, hA.oF.2.2.1.of_kept hk1, hA.oF.2.2.2⟩
      lo := by rw [hlv1]; exact hA.lo
      oq := hA.oq
      oh := hA.oh
      oal := hA.oal
      w0 := by rw [w0, c1]; exact hsh
      w8 := by rw [hO1 8 (by decide), c2]; exact hA.rax } hpc1.1 hpc1.2
  · rw [hW1 32 (by decide), c3]
    exact hA.r14
  · rw [hW1 40 (by decide), c4]
    exact eval_ptr rfl 8
  · rw [hW1 48 (by decide), c5]
    exact hA.rax

end

end

end X86.Pilot.EqTab
