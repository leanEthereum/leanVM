module

public import X86.Pilot.AHxAaL
public import X86.Pilot.AHxArT
public import X86.Pilot.ExecLogAtKit

/-!
# `apply_hint`, arm 4: after `log_below`

`step166`: from `H166`, `w166`: no power, or `k` past `sizes.len()`: the `Fault::NotAGPower` tail (`nag`, against the
machine with `log_below`'s memory); else `w172` reads `sizes[k]` through an alias and the arm jumps to `alloc`
(`AHxAr.tail343`, its precondition from `BP.pre` by `AHxAr.tailPre`). `body`: the arm's `BodyOk`.
-/

namespace X86.Pilot.AHxAa

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Cfg X86.Pilot.ExecPages
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (withMem)
open X86.Pilot.AHxAr (ptW tmA allocL)

@[expose] public section

theorem le_eval [Labels] {E : Env} {L : BitVec 64} {K : Nat} (hK : K < 2 ^ 64) (hl : (Sym.load 1 32 8).eval E = L)
    (hk : (Sym.un .trunc .W32 (.reg .rdx)).eval E = BitVec.ofNat 64 K) :
    (SBool.or (SBool.cmp .ult .W64 (.load 1 32 8) (.un .trunc .W32 (.reg .rdx)))
      (SBool.cmp .eq .W64 (.load 1 32 8) (.un .trunc .W32 (.reg .rdx)))).eval E = decide (L.toNat ≤ K) := by
  show (CmpOp.apply .ult .W64 ((Sym.load 1 32 8).eval E) ((Sym.un .trunc .W32 (.reg .rdx)).eval E) ||
    CmpOp.apply .eq .W64 ((Sym.load 1 32 8).eval E) ((Sym.un .trunc .W32 (.reg .rdx)).eval E)) = _
  rw [hl, hk]
  have eK : (BitVec.ofNat 64 K).toNat = K := by simp [Nat.mod_eq_of_lt hK]
  simp only [CmpOp.apply, low_W64, BitVec.ult]
  rw [eK]
  have hiff : L = BitVec.ofNat 64 K ↔ L.toNat = K :=
    ⟨fun e => by rw [e, eK], fun e => BitVec.eq_of_toNat_eq (by rw [e, eK])⟩
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, hiff]
  omega

variable [AllocModel] [XHostV]

theorem step166 {k : Nat} (hp : Placed code k)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post)
    (halloc : Spec (Labels.label allocL) AHxAl.Pre AHxAl.Post) {m : MachineData} (hpre : ApplyHint.Pre m)
    (hb : BP m) {st : MachineState} (hH : H166 k m st) :
    Eventually (stepX) (fun s => s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Q m s.data) st := by
  obtain ⟨d0, d1, d2, hKC, hq, t0, hLB, hq2, h15⟩ := hH.call
  have hs := hpre.stk
  have hM := hb.mem
  obtain ⟨g1, g2, g3, g4⟩ := AHxLimb.geo hM
  have hc : N = 4296 := rfl
  obtain ⟨hR, hW, h0, w0⟩ := nats hs
  obtain ⟨hBm0, hBn⟩ := frame_ok hs
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hFm : Mapped st.data.dmem (R 208 m) 216 :=
    mapped_sub hH.wmp hs.wNw (by rw [hW, hR]; omega) (by rw [hW, hR]; omega)
  have hHm : Mapped st.data.dmem (reg m .rdi) 40 := fun i hi => by rw [hH.hint i hi]; exact hb.hMap i hi
  let E := Env.ofMachine st.data [(R 208 m, 216), (reg m .rdi, 40)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hBn⟩, ⟨hHm, hb.hNw⟩, trivial⟩
    (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hb.fh)
      (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil))
  have hm : Match E S166 st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hH.rsp.trans (eval_ptr rfl 8).symm, hH.r13.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split w166_ok with sp0 ww0 rg0 k0 sp1 ww1 rg1 k1 sp2 ax2 cx2 k2 ww2 rg2
  have hret : word st.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
    have h := hH.ws (208, word m.dmem (rspOf m)) (by simp [ApplyHint.ws])
    rwa [r_add 208 m] at h
  have hS0 : Stk 224 (withMem m st.data.dmem) := ⟨hs.sp, hH.wmp, hs.wNw, hs.wG, hs.df⟩
  have hl8 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval E = word m.dmem (reg m .rdi + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 1) rfl hHm ho).trans (word_congr fun i hi => by
      rw [← add_ofNat_add]; exact hH.hint _ (by omega))
  have hdf0 : m.df = false := hs.df
  -- the frame at a later machine with no writes since `st`
  have cfAt : ∀ s : MachineData, SameOutside st.data.dmem s.dmem (fun _ => False) → Kept st.data.dmem s.dmem →
      s.df = false → CallFrame (withMem m st.data.dmem) (R 208 m) (ApplyHint.ws (withMem m st.data.dmem)) s :=
    fun s hf hk hd => by
      refine ⟨fun p hp => ?_, hd.trans hdf0.symm, hk⟩
      rw [hf.word fun _ _ h => h]
      simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hH.ws (160, reg m .rbx) (by simp [ApplyHint.ws])
      · exact hH.ws (168, reg m .r12) (by simp [ApplyHint.ws])
      · exact hH.ws (176, reg m .r13) (by simp [ApplyHint.ws])
      · exact hH.ws (184, reg m .r14) (by simp [ApplyHint.ws])
      · exact hH.ws (192, reg m .r15) (by simp [ApplyHint.ws])
      · exact hH.ws (200, reg m .rbp) (by simp [ApplyHint.ws])
      · show word st.data.dmem (R 208 m + BitVec.ofNat 64 208) = word st.data.dmem (rspOf m)
        rw [r_add 208 m]
  -- the `Fault::NotAGPower` tail from a machine at 660
  have nagG : ∀ st1 : MachineState, st1.pc = Host.addrOf (k + 660) → rspOf st1.data = R 208 m + BitVec.ofNat 64 8 →
      SameOutside st.data.dmem st1.data.dmem (fun _ => False) → Kept st.data.dmem st1.data.dmem →
      reg st1.data .r15 = reg st.data .r15 → st1.data.df = false →
      Eventually (stepX) (fun s => s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧
        Nag (withMem m st.data.dmem) st.data.dmem s.data (reg d1 .rdx) ∧ Regs m s.data) st1 :=
    fun st1 hpc1 hsp1 hf1 hk1 h151 hd1 =>
      (nag hp hfault hS0 (.inl hpc1) hsp1 (cfAt _ hf1 hk1 hd1) (hf1.mono fun _ h => h.elim) hk1).mono
        fun s ⟨h1, h2, h3⟩ => ⟨by
          rw [h1]
          show Int64.ofBitVec (word st.data.dmem (rspOf m)) = Int64.ofBitVec (word m.dmem (rspOf m))
          rw [hret], h2, by rw [← h15, ← h151]; exact h3, h3.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2⟩
  have hrax := hq2.1
  have hrdx := hq2.2.1
  have hbnd : (LogBelow.bndL d2).toNat = 2 ^ 28 := by unfold LogBelow.bndL; rw [hLB.rdx]; rfl
  have mkQ : ∀ s : MachineData, (LogBelow.resM d2 = none → Nag (withMem m st.data.dmem) st.data.dmem s (reg d1 .rdx)) →
      (∀ K, LogBelow.resM d2 = some K → (lenW m).toNat ≤ K →
        Nag (withMem m st.data.dmem) st.data.dmem s (reg d1 .rdx)) →
      (∀ K, LogBelow.resM d2 = some K → K < (lenW m).toNat → AHxAr.AQ (withMem m st.data.dmem) (ptW m) (szAt m K) s) →
      Regs m s → Q m s := fun s h1 h2 h3 hr =>
    ⟨⟨d0, d1, hKC, hq, fun t1 => absurd (t0.symm.trans t1) (by decide), fun _ => ⟨d2, st.data, hLB, hq2, h1, h2, h3⟩⟩,
      hr⟩
  have someK : (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0)).eval E = false →
      ∃ K, LogBelow.resM d2 = some K := fun h => by
    rcases hres : LogBelow.resM d2 with _ | K
    · have h0' : reg st.data .rax = BitVec.ofNat 64 0 := by rw [hrax, hres]; rfl
      have := (al1_eval (E := E) (by decide) h0').symm.trans h
      exact absurd this (by decide)
    · exact ⟨K, rfl⟩
  have kOf : ∀ K, LogBelow.resM d2 = some K → K < 2 ^ 28 ∧
      (Sym.un .trunc .W32 (.reg .rdx)).eval E = BitVec.ofNat 64 K := fun K hK => by
    have hK28 : K < 2 ^ 28 := by have := ExecLogAt.resM_lt hK; rwa [hbnd] at this
    refine ⟨hK28, ?_⟩
    show UnOp.apply .trunc .W32 (reg st.data .rdx) = _
    rw [hrdx K hK, GPowN.trunc_ofNat (by omega)]
  walk_open hp w166 hwf hH.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- no power
    have hnone : LogBelow.resM d2 = none := by
      rcases hres : LogBelow.resM d2 with _ | K
      · rfl
      · have h1 : reg st.data .rax = BitVec.ofNat 64 1 := by rw [hrax, hres]; rfl
        have := (al1_eval (E := E) (by decide) h1).symm.trans hc1.1
        exact absurd this (by decide)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    refine (nagG st1 hpc1 ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 8)) hf1 (hm1.kept hwf)
      (reg_all hm1 k0 (q := .r15) (by simp)) (hm1.df.trans hH.df)).mono fun s ⟨h1, h2, h3, h4⟩ =>
        ⟨h1, h2, mkQ _ (fun _ => h3) (fun K hK => absurd (hnone.symm.trans hK) (by simp))
          (fun K hK => absurd (hnone.symm.trans hK) (by simp)) h4⟩
  · -- `k` past `sizes`
    obtain ⟨K, hK⟩ := someK hc1.2.1
    obtain ⟨hK28, hkE⟩ := kOf K hK
    have hle := le_eval (E := E) (L := lenW m) (by omega) (hl8 32 (by decide)) hkE
    have hlen : (lenW m).toNat ≤ K := by
      have := hle.symm.trans hc1.1
      simpa using this
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, _⟩ => by simp at hp
    refine (nagG st1 hpc1 ((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 8)) hf1 (hm1.kept hwf)
      (reg_all hm1 k1 (q := .r15) (by simp)) (hm1.df.trans hH.df)).mono fun s ⟨h1, h2, h3, h4⟩ =>
        ⟨h1, h2, mkQ _ (fun h => absurd (hK.symm.trans h) (by simp)) (fun _ _ _ => h3)
          (fun K' hK' hlt => absurd hlen (by rw [hK] at hK'; cases hK'; omega)) h4⟩
  · -- `sizes[k]`, then the tail jump to `alloc`
    obtain ⟨K, hK⟩ := someK hc1.2.1
    obtain ⟨hK28, hkE⟩ := kOf K hK
    have hle := le_eval (E := E) (L := lenW m) (by omega) (hl8 32 (by decide)) hkE
    have hlt : K < (lenW m).toNat := by
      have := hle.symm.trans hc1.1
      have : ¬(lenW m).toNat ≤ K := by simpa using this
      omega
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww2).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have aN := hb.aNw
    unfold NoWrap at aN
    have esl : (spW m + BitVec.ofNat 64 (4 * K)).toNat = (spW m).toNat + 4 * K := toNat_add_ofNat _ _ (by omega)
    have slN : NoWrap (spW m + BitVec.ofNat 64 (4 * K)) 4 := by unfold NoWrap; rw [esl]; omega
    have slK : ∀ i < 4, st1.data.dmem.get? (spW m + BitVec.ofNat 64 (4 * K) + BitVec.ofNat 64 i) =
        m.dmem.get? (spW m + BitVec.ofNat 64 (4 * K + i)) := fun i hi => by
      rw [hf1 _ fun h => h, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hH.arr _ (by omega)
    have slM : Mapped st1.data.dmem (spW m + BitVec.ofNat 64 (4 * K)) 4 := fun i hi => by
      rw [slK i hi]; exact hb.aMap _ (by omega)
    have A1 : Apart (spW m) (4 * (lenW m).toNat) (R 208 m) 216 :=
      LogBelow.apart_in hb.aW (by rw [g1, g2]; omega_only [g3, hc]) (by rw [g1, g2]; omega_only [g3, hc])
    have A2 : Apart (R 208 m) 216 (spW m + BitVec.ofNat 64 (4 * K)) 4 :=
      LogBelow.apart_in (apart_symm A1) (by rw [esl]; omega) (by rw [esl]; omega)
    have hFm1 : Mapped st1.data.dmem (R 208 m) 216 := hFm.of_kept hk1
    let E2 := Env.ofMachine st1.data [(R 208 m, 216), (spW m + BitVec.ofNat 64 (4 * K), 4)] (fun _ => 0) 0
    have hwf2 : E2.WF := Env.wf_of ⟨⟨hFm1, hBn⟩, ⟨slM, slN⟩, trivial⟩
      (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact A2)
        (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil))
    have hcx1 : reg st1.data .rcx = spW m := (hm1.regs .rcx _ cx2).trans (hl8 24 (by decide))
    have hax1 : reg st1.data .rax = BitVec.ofNat 64 K := (hm1.regs .rax _ ax2).trans hkE
    have hpS : pS.eval E2 = spW m + BitVec.ofNat 64 (4 * K) := by
      show BinOp.apply .add .W64 (reg st1.data .rcx) (BinOp.apply .mul .W64 (reg st1.data .rax) (BitVec.ofNat 64 4))
        = _
      rw [hcx1, hax1]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      omega
    have hsp1 : rspOf st1.data = R 208 m + BitVec.ofNat 64 8 := (hm1.regs .rsp _ sp2).trans (eval_ptr rfl 8)
    have hm2 : Match E2 S172 st1.data := by
      have h0 : Match E2 (init [216, 4] [(.rsp, .ptr 0 8)]) st1.data := match_ofMachine ⟨rfl, rfl, trivial⟩
        ⟨hsp1.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
      exact h0.withAlias (hpS.trans (by
        rw [Env.base_eq (b := spW m + BitVec.ofNat 64 (4 * K)) (n := 4) rfl]; exact (BitVec.add_zero _).symm))
    ok_split w172_ok with cx3 dx3 si3 di3 sp3 r83 r93 ww3 rg3
    walk_open hp w172 hwf2 hpc1 hm2 [] [] as st2 hm3 hc3 hpc2
    have hf2 : SameOutside st1.data.dmem st2.data.dmem (fun _ => False) :=
      (hm3.sameOutside_within hwf2 ww3).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hk2 : Kept st1.data.dmem st2.data.dmem := hm3.kept hwf2
    have hf12 : SameOutside st.data.dmem st2.data.dmem (fun _ => False) :=
      (hf1.trans hf2).mono fun q h => h.elim id id
    have hsp2 : rspOf st2.data = R 208 m + BitVec.ofNat 64 8 := (hm3.regs .rsp _ sp3).trans (eval_ptr rfl 8)
    have hd2 : st2.data.df = false := hm3.df.trans (hm1.df.trans hH.df)
    have h8 : reg st2.data .r8 = ptW m := by
      refine (hm3.regs .r8 _ r83).trans ?_
      show E2.load 0 56 4 = _
      rw [load_eqN (r := 0) rfl hFm1 (by decide), hf1.wordN fun _ _ h => h]
      exact hH.w56
    have h9 : reg st2.data .r9 = szAt m K := by
      refine (hm3.regs .r9 _ r93).trans ?_
      show E2.load 1 0 4 = _
      rw [load_eqN (r := 1) rfl slM (by decide), BitVec.add_zero]
      exact wordN_congr fun i hi => by rw [slK i hi, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hT := fun t (ht : AHxAr.At (withMem m st.data.dmem) st2.data t) =>
      AHxAr.tailPre (m := withMem m st.data.dmem) (hb.pre d0 d1 d2 st.data K hKC hq t0 hLB hq2 hK hlt) h8 h9
        ((hm3.regs .rdi _ di3).trans ((reg_all hm1 k2 (q := .rbp) (by simp)).trans hH.rbp))
        ((hm3.regs .rsi _ si3).trans ((reg_all hm1 k2 (q := .rbx) (by simp)).trans hH.rbx))
        ((hm3.regs .rdx _ dx3).trans (by
          show BinOp.apply .add .W64 _ (reg st1.data .r12) = _
          rw [show reg st1.data .r12 = reg m .r8 from (reg_all hm1 k2 (q := .r12) (by simp)).trans hH.r12]; rfl))
        ((hm3.regs .rcx _ cx3).trans (by
          show UnOp.apply .trunc .W32 (reg st1.data .r14) = _
          rw [show reg st1.data .r14 = UnOp.apply .trunc .W32 (reg m .rsi) from
            (reg_all hm1 k2 (q := .r14) (by simp)).trans hH.r14]; rfl))
        (hf12.mono fun _ h => h.elim) (hk1.trans hk2) ht
    refine (AHxAr.tail343 hp halloc hS0 hpc2 hsp2 (cfAt _ hf12 (hk1.trans hk2) hd2) fun t ht => (hT t ht).1).mono
      fun s ⟨h1, h2, ⟨t, ht, hq3⟩, hr⟩ => ⟨?_, h2, mkQ _ (fun h => absurd (hK.symm.trans h) (by simp))
        (fun K' hK' hle' => absurd hle' (by rw [hK] at hK'; cases hK'; omega))
        (fun K' hK' _ => by
          rw [hK] at hK'
          cases hK'
          exact ⟨t, (hT t ht).2.1, (hT t ht).2.2.1, (hT t ht).2.2.2, hq3⟩) hr⟩
    rw [h1]
    show Int64.ofBitVec (word st.data.dmem (rspOf m)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hret]

/-- **Arm 4 (`AllocArm`)**: `sizes[g.log(x)]` cells for the arm `x = m[fp + sel]` selects, then `alloc` as a tail
call. -/
theorem body {k : Nat} (hp : Placed code k) (hkw : Spec (Labels.label kwL) KWordAt.Pre KWordAt.Post)
    (hlb : Spec (Labels.label lbL) LogBelow.Pre LogBelow.Post)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post)
    (halloc : Spec (Labels.label allocL) AHxAl.Pre AHxAl.Post) : BodyOk k 4 BP Q := fun _ hpre hb _ ha =>
  (step148 hp hkw hpre hb ha).bind fun _ hH => (step159 hp hlb hpre hb hH).bind fun _ h => h.elim
    (fun h => .done _ h) fun h => step166 hp hfault halloc hpre hb h

end

end X86.Pilot.AHxAa
