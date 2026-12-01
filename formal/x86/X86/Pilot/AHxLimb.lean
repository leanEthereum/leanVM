module

public import X86.Pilot.AHxLimbS480

/-!
# `cpu::execute::apply_hint`, arm 13 (`FieldLimbs`)

`stepW` (`word_at`), `step480` (its box, the `Fault::OutOfMemory` tail, or the first limb's `put`), then back from the
first `put` (`stepB`: the `Ok` return at `len = 1`, else the second limb's `put`) and the second (`stepC`: the `Ok`
return). A `put`'s error return is refuted: the precondition asks the run to succeed. `body`: the arm's `BodyOk`,
given its callees' contracts.
-/

namespace X86.Pilot.AHxLimb

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv X86.Pilot.PushKit
open X86.Pilot.PBits (MemAt WinN putsF putsF_le putsF_succ winN_call memEff_trans cstk8 effOf putOk)

@[expose] public section

theorem len_eq (m : MachineData) {c : Nat} (hc : c < 2 ^ 64) :
    CmpOp.apply .eq .W64 (lenW m) (BitVec.ofNat 64 c) = decide (lenOf m = c) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h : lenOf m = c
  · rw [decide_eq_true h, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    unfold lenOf at h
    omega
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro he
    apply h
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat] at this
    unfold lenOf
    omega

theorem rax_ne [Labels] {E : Env} (h : E.regs .rax = 0) :
    (SBool.not (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0))).eval E = false := by
  simp only [SBool.eval, Sym.eval, h, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  decide

variable [AllocModel] [XHostV]

/-- **The `Ok` return** after all `len` `put`s. -/
theorem retOk {k : Nat} {m : MachineData} (hb : BP m) {st : MachineState} {j : Nat} (hA : A502 k m st j)
    (hj : j = lenOf m) {r : BitVec 64} {S : SState} {st1 : MachineState}
    (hwf : (Env.ofMachine st.data [(R 208 m, 216)] (fun _ => 0) r).WF)
    (hm1 : Match (Env.ofMachine st.data [(R 208 m, 216)] (fun _ => 0) r) S st1.data)
    (hax : S.reg .rax = some (.lit 0)) (hsp : S.reg .rsp = some (.ptr 0 216)) (hpop : popsOk S 0 pushes = true)
    (hww : writesWithin S [] = true)
    (hpc : st1.pc = Int64.ofBitVec ((Sym.load 0 208 8).eval (Env.ofMachine st.data [(R 208 m, 216)] (fun _ => 0) r))) :
    Ret m st1 := by
  obtain ⟨mw, hmw, he⟩ := hA.eff
  have mF := fr_map hb.mem he.kept
  have hfw : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
    (hm1.sameOutside_within hwf hww).mono fun q ⟨p, hp, _⟩ => by simp at hp
  obtain ⟨hpops, hkeep⟩ := exit_regsW hA.words
  refine ⟨exit_ret (r := 0) rfl mF.1 (o := 208) (by decide)
      (hA.words (208, word m.dmem (rspOf m)) (by simp [ApplyHint.ws])) hpc,
    exit_rsp hm1 rfl hsp (k := 216) (by rw [← r_add 208 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
    fun h => absurd hA.ok1 (Nat.not_lt.mpr h), fun _ h => absurd hA.ok2 (Nat.not_le.mpr h), fun _ _ mw' h => ?_,
    exit_saved hm1 rfl mF.1 hpop hpops hkeep, hm1.df.trans hA.df⟩
  unfold R0 at h
  rw [← hj, hmw] at h
  cases h
  exact ⟨(hm1.regs .rax _ hax).trans rfl, hb.mem.walk he hfw (fun _ h => h.elim) (hm1.kept hwf)⟩

theorem stepB {k : Nat} (hp : Placed code k) (hput : PutSpec) {m : MachineData} (hb : BP m) {st : MachineState}
    (hA : A502 k m st 1) : Eventually (stepX) (fun s => Ret m s ∨ A502 k m s 2) st := by
  obtain ⟨mw, hmw, he⟩ := hA.eff
  have mF := fr_map hb.mem he.kept
  have hBn' := mF.2
  unfold NoWrap at hBn'
  let E := Env.ofMachine st.data [(R 208 m, 216)] (fun _ => 0) (Host.addrOf (k + 502)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨mF, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SB st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 8).symm, hA.r14.trans rfl, trivial⟩ trivial trivial trivial
  ok_split wB_ok with ax1 sp1 pop1 ww1 rg1 di2 si2 dx2 cx2 sp2 r142 r152 bx2 bp2 r122 r132 ra2 ww2 rg2
  have hax : E.regs .rax = 0 := hA.rax
  walk_open hp wB hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exact absurd ((rax_ne hax).symm.trans hc1.1) (by decide)
  · have hc : CmpOp.apply .eq .W64 (lenW m) (BitVec.ofNat 64 1) = true := by rw [← hA.rbx]; exact hc1.1
    rw [len_eq m (by decide)] at hc
    exact .done _ (.inl (retOk hb hA (of_decide_eq_true hc).symm hwf hm1 ax1 sp1 pop1 ww1 hpc1))
  have hc : CmpOp.apply .eq .W64 (lenW m) (BitVec.ofNat 64 1) = false := by rw [← hA.rbx]; exact hc1.1
  rw [len_eq m (by decide)] at hc
  have hne := of_decide_eq_false hc
  have hl2 := hb.len2
  have hl1 := hb.len1
  have hf8 : SameOutside st.data.dmem st1.data.dmem (InRange (R 208 m) 8) :=
    (hm1.sameOutside_within hwf ww2).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      cases hb'
      dsimp only at h1 h2
      rw [X86.Sym.inRange_iff (by omega)]
      omega
  have hkp : ∀ t, 8 ≤ t → t < 216 → st1.data.dmem.get? (R 208 m + BitVec.ofNat 64 t) =
      st.data.dmem.get? (R 208 m + BitVec.ofNat 64 t) := fun t h1 h2 =>
    hf8 (R 208 m + BitVec.ofNat 64 t) fun h => by
      rw [X86.Sym.inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
      omega
  have hw1 : WordsAt st1.data.dmem (R 208 m) (ApplyHint.ws m) := fun p hp => by
    have hp1 : 160 ≤ p.1 ∧ p.1 ≤ 208 := by
      simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine (word_congr fun i hi => ?_).trans (hA.words p hp)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hkp _ (by omega) (by omega)
  have h152 : word st1.data.dmem (R 208 m + BitVec.ofNat 64 152) = (vE m).2 := by
    refine (word_congr fun i hi => ?_).trans hA.w152
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hkp _ (by omega) (by omega)
  have hl152 : (Sym.load 0 152 8).eval E = (vE m).2 := (load_eq (r := 0) rfl mF.1 (by decide)).trans hA.w152
  have hl1' : limb m 1 = (vE m).2 := by unfold limb; simp
  have hcB : cB m + 1 < 2 ^ 32 := by have := hA.ok2; unfold runE at this; unfold cB; omega
  have he1 := hb.mem.walk he hf8 (fun q h => by
    obtain ⟨hk', he'⟩ := inRange_eq h
    rw [← he']
    exact fr_win hb.mem (by omega)) (hm1.kept hwf)
  refine (callPut (j := 1) hput hb hpc1 ((hm1.regs .rsp _ sp2).trans (ptr0 rfl))
    ((hm1.regs .rdi _ di2).trans hA.rbp) ((hm1.regs .rsi _ si2).trans (add_lit_eval hA.r15 hcB))
    ((hm1.regs .rdx _ dx2).trans (hl152.trans hl1'.symm)) ((hm1.regs .rcx _ cx2).trans rfl)
    ((hm1.regs .r14 _ r142).trans rfl) ((hm1.regs .rbx _ bx2).trans hA.rbx) ((hm1.regs .r15 _ r152).trans hA.r15)
    ((hm1.regs .rbp _ bp2).trans hA.rbp) hw1 h152 (hm1.df.trans hA.df) (by omega) hA.ok1 hA.ok2
    ⟨mw, hmw, he1⟩).mono fun _ h => .inr h

theorem stepC {k : Nat} (hp : Placed code k) {m : MachineData} (hb : BP m) {st : MachineState}
    (hA : A502 k m st 2) : Eventually (stepX) (Ret m) st := by
  obtain ⟨mw, hmw, he⟩ := hA.eff
  have mF := fr_map hb.mem he.kept
  let E := Env.ofMachine st.data [(R 208 m, 216)] (fun _ => 0) (Host.addrOf (k + 502)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨mF, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SC st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 8).symm, hA.r14.trans rfl, trivial⟩ trivial trivial trivial
  ok_split wC_ok with ax1 sp1 pop1 ww1 rg1
  have hax : E.regs .rax = 0 := hA.rax
  have hle := hA.le
  have hl2 := hb.len2
  walk_open hp wC hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exact absurd ((rax_ne hax).symm.trans hc1.1) (by decide)
  · exact .done _ (retOk hb hA (by omega) hwf hm1 ax1 sp1 pop1 ww1 hpc1)
  have hc : CmpOp.apply .eq .W64 (lenW m) (BitVec.ofNat 64 2) = false := by rw [← hA.rbx]; exact hc1.1
  rw [len_eq m (by decide)] at hc
  exact absurd (by omega) (of_decide_eq_false hc)

/-- **Arm 13**: `FieldLimbs` puts the word's limbs, low first, into `len` cells from `fp + base`. -/
theorem body {k : Nat} (hp : Placed code k) (hwa : Spec (Labels.label KWordAt.waL) WordAt.Pre WordAt.Post)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) (hput : PutSpec) :
    BodyOk k 13 BP Q :=
  fun _ hpre hb _ ha => (stepW hp hwa hpre hb ha).bind fun _ hA =>
    (step480 hp hfault hput hpre hb hA).bind fun _ h => h.elim (fun h => .done _ h) fun hA1 =>
      (stepB hp hput hb hA1).bind fun _ h => h.elim (fun h => .done _ h) fun hA2 => stepC hp hb hA2

end

end X86.Pilot.AHxLimb
