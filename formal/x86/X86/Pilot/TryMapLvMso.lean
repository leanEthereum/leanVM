module

public import X86.Pilot.MsoBody

/-!
# `multilinear::stack_offsets` with the registry kept for `n = 0`

`Post` gives the new block's registry entry for `n ≠ 0` (`Adds`), nothing for `n = 0`, where `vec![0; 0]` allocates
nothing (`FromElemU64.Post`'s `Same`) and the walks write the frame and `out` only. `PostLv`: `Post`, and for `n = 0`
the registry as at the entry. `specLv`: `spec` for `n ≠ 0`; for `n = 0` its path (`toCall`, the call, `wB`'s first
leaf, `wH`'s return) again, carrying `Same`.
-/

namespace X86.Pilot.Mso

open X86.Sym X86.Cfg X86.Code.F.Multilinear_stack_offsets_1bbfae70 X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.ZeroedKit

@[expose] public section

variable [AllocModel]

/-- `Post`, and for `n = 0` every registry entry as at the entry. -/
def PostLv [XHostV] (m m' : MachineData) : Prop := Post m m' ∧ (nOf m = 0 → Same m.dmem m'.dmem)

variable [XHostV]

/-- To `vec![0; 0]` and back: `AtB`, the registry as at the entry. -/
theorem toBLv {k : Nat} (hp : Placed code k) (hfe : Spec (Labels.label feL) FromElemU64.Pre FromElemU64.Post)
    {m : MachineData} (h : Pre m) (h0 : nOf m = 0) :
    Eventually (stepX) (fun st => ∃ q, AtB k m q st ∧ Same m.dmem st.data.dmem) ⟨m, Host.addrOf k⟩ :=
  toCall hp h fun st1 hpc ha => call_leaf hpc hfe (preFE h ha) fun st2 hpc2 hsp2 hq => .done _ <| by
    obtain ⟨hfx, h15, hz⟩ := afterFE h ha hsp2 hq
    refine ⟨_, ⟨hpc2, hfx, h15, hz⟩, fun q => ?_⟩
    obtain ⟨eW, eZ, eF, h1, h2, hE, hal⟩ := nums h
    have hs := h.stk
    have w0 := hs.wNw
    have wG := hs.wG
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at w0 b0
    unfold Apart at wG
    have hl : ∀ a, live st1.data.dmem a = live m.dmem a := live_eq ha.frame fun i hi hx => by revert hx; range_omega
    have hn : FromElemU64.nOf st1.data = 0 := by
      show (reg st1.data .rsi).toNat = 0
      rw [ha.rsi]
      exact h0
    exact ((hq.2.2.1 hn).2 q).trans (hl q)

/-- `wB`'s first leaf for `n = 0`, the registry carried. -/
theorem fromBLv {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) (h0 : nOf m = 0) {q : BitVec 64}
    {st : MachineState} (hB : AtB k m q st) (hS : Same m.dmem st.data.dmem) :
    Eventually (stepX) (fun st' => IH k m q 0 0 44 st' ∧ Same m.dmem st'.data.dmem) st := by
  have hx := hB.fix
  obtain ⟨hFm, -, -⟩ := fixMap h hx
  have hFn := (frameMap h).2
  let E := Env.ofMachine st.data [(F m, 72)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SB st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hx.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hl : ∀ o, o + 8 ≤ 72 → E.load 0 o 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl hFm ho
  ok_split wB0_ok with ax cx dx si di sp r8 r9 r10 r12 kk ww
  refine walk_then hp wB hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · have hn' : nOf m = 0 := h0
    have hreg : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14], reg st'.data r = reg st.data r := fun r hr => reg_all hm' kk hr
    obtain ⟨hfx', hf⟩ := hx.walk0 h hm' hwf ww ((reg_of hm' sp).trans (by rw [hx.rsp]; exact eval_ptr rfl 8))
      (hreg .rbx (by simp)) (hreg .r14 (by simp)) fun r hr => hreg r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp)
    refine ⟨ih0 hpc' hfx' ((reg_of hm' ax).trans (by rw [hn']; rfl)) (reg_of hm' cx) ?_ ((reg_of hm' si).trans
      ((hl 16 (by decide)).trans hx.w16)) ((reg_of hm' di).trans ((hl 24 (by decide)).trans hx.w24))
      (reg_of hm' r8) ((reg_of hm' r9).trans (by rw [hn']; rfl)) (reg_of hm' r10) ((reg_of hm' r12).trans hx.r14)
      fun t ht => absurd ht (by omega), fun a => (live_eq hf (fun _ _ h => h) a).trans (hS a)⟩
    refine (reg_of hm' dx).trans ?_
    show BinOp.apply .add .W64 (reg st.data .r14) (BinOp.apply .mul .W64 (reg st.data .r15) (BitVec.ofNat 64 8)) = _
    rw [endEq _ _ (c := nOf m) (by rw [hB.r15]; rfl), hx.r14]
  · have : (reg m .rdx).toNat ≠ 0 := by leaf_nat hc [hB.r15]
    exact absurd h0 this

/-- `wH` for `n = 0`: the return, the registry carried. -/
theorem hturnLv {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) (h0 : nOf m = 0) {q : BitVec 64}
    {kk j : Nat} {st : MachineState} (hI : IH k m q kk j 44 st) (hS : Same m.dmem st.data.dmem) :
    Eventually (stepX) (fun st' => Ret m st' ∧ Same m.dmem st'.data.dmem) st := by
  have hx := hI.fix
  have hkk := hI.kle
  have hjn := hI.jn
  have hmx : mxOf m = 0 := by simp [mxOf, mxN, h0, maxTo]
  obtain ⟨hFm, hOm, -⟩ := fixMap h hx
  have hFn := (frameMap h).2
  obtain ⟨eW, eZ, eF, h1, h2, hE, hal⟩ := nums h
  have sN := h.sNw
  have oN := h.oNw
  have oW := h.oW
  have oG := h.oG
  have n8 := h.n8
  have fN' := hFn
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at sN oN fN' b0
  unfold Apart at oW oG
  have aFO : Apart (F m) 72 (outOf m) 32 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(F m, 72), (outOf m, 32)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hOm, h.oNw⟩, trivial⟩ (List.pairwise_pair.mpr aFO)
  have hm : Match E SH st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hx.rsp.trans (eval_ptr rfl 8).symm, hx.rbx.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  have hl : ∀ o, o + 8 ≤ 72 → E.load 0 o 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl hFm ho
  have hlv : (lvOf m kk).toNat = mxOf m - kk := by
    unfold lvOf
    rw [BitVec.toNat_ofNat]
    have : mxOf m < 2 ^ 64 := (maxTo (sOf m) (nOf m)).isLt
    omega
  have hend : ∀ b : Bool, (SBool.cmp .eq .W64 (.reg .r12) (.reg .rdx)).eval E = b → (b = true ↔ j = nOf m) := by
    intro b hb
    rw [← hb]
    show (reg st.data .r12 == reg st.data .rdx) = true ↔ _
    rw [hI.r12, hI.rdx]
    exact endIff hjn n8
  have hlev : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rax) (.lit 1))).eval E = b →
      (b = true ↔ kk < mxOf m) := by
    intro b hb
    rw [← hb]
    show (!(CmpOp.apply .ult .W64 (reg st.data .rax) (BitVec.ofNat 64 1))) = true ↔ _
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not, hI.rax, hlv]
    simp only [BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  ok_split wH1_ok with sp1 pop1 kk1 o0 o8 o16 o24 ww1 rg1
  refine walk_then hp wH hwf (by walk_ret) hI.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · have hlt := (hlev _ hc.1).mp rfl
    exact absurd hlt (by omega)
  · have hlt : ¬kk < mxOf m := fun h' => absurd ((hlev _ hc.1).mpr h') (by decide)
    have hkm : kk = mxOf m := by omega
    have hje := (hend _ hc.2.1).mp rfl
    subst hje hkm
    have hcur : cur m (mxOf m) (nOf m) = stackOffsets (sOf m) (nOf m) := rfl
    have hfo : SameOutside st.data.dmem st'.data.dmem (InRange (outOf m) 32) := by
      have hr := hm'.sameOutside_range hwf ww1 (r := 1) (sz := 32) (lo := 0) (hi := 32) rfl h.oNw (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at hr
      exact hr
    have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have hW : ∀ o, o + 8 ≤ 32 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wH.S1.mem 1 o 8).eval E := fun o ho => hm'.word hwf (r := 1) (sz := 32) (by rw [rg1]; rfl) rfl ho
    have hbq : blk m st'.data = q := by
      unfold blk
      rw [hW 8 (by decide), o8]
      exact (hl 16 (by decide)).trans hx.w16
    have hcw := hx.cf.words
    refine ⟨⟨exit_ret (r := 0) rfl hFm (o := 64) (by decide) (hcw (64, word m.dmem (rspOf m)) (by simp [ws])) hpc',
      exit_rsp hm' rfl sp1 (k := 72) (by rw [← f64 m, ← add_ofNat_add]), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun a => (live_eq hfo (fun i hi hx' => by revert hx'; range_omega) a).trans (hS a)⟩
    · have e := hW 0 (by decide)
      rw [BitVec.add_zero] at e
      rw [e, o0]
      exact (hl 8 (by decide)).trans hx.w8
    · rw [hW 16 (by decide), o16]
      exact (hl 24 (by decide)).trans hx.w24
    · rw [hW 24 (by decide), o24, ← hcur]
      exact logS_eval hI.rcx
    · rw [hbq]
      exact blkKeep hx.blk hfo hk' fun i hi hx' => by revert hx'; range_omega
    · intro t ht
      exact absurd ht (by omega)
    · rw [hbq]
      exact (hx.frame.trans hfo).mono fun a ha => ha.elim .inr .inl
    · refine ⟨exit_saved hm' rfl hFm pop1 (fun p hp => ?_) (fun r hr hn => ?_), hx.cf.kept.trans hk',
        hm'.df.trans hx.cf.df⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨by decide, hcw (32, reg m .rbx) (by simp [ws])⟩
        · exact ⟨by decide, hcw (40, reg m .r12) (by simp [ws])⟩
        · exact ⟨by decide, hcw (48, reg m .r14) (by simp [ws])⟩
        · exact ⟨by decide, hcw (56, reg m .r15) (by simp [ws])⟩
      · have : r = .rbp ∨ r = .r13 := by cases r <;> simp_all [calleeSaved]
        rcases this with rfl | rfl
        · exact hx.cs .rbp (by simp)
        · exact hx.cs .r13 (by simp)
  · have hjn' : j ≠ nOf m := fun e => absurd ((hend _ hc.1).mpr e) (by decide)
    omega

/-- **The contract with the registry kept for `n = 0`**, given `vec![0; n]`'s. -/
theorem specLv {k : Nat} (hp : Placed code k) (hfe : Spec (Labels.label feL) FromElemU64.Pre FromElemU64.Post) :
    Spec (Host.addrOf k) Pre PostLv := fun m h => by
  by_cases h0 : nOf m = 0
  · refine Eventually.bind (toBLv hp hfe h h0) fun _ ⟨_, hB, hS⟩ => ?_
    refine Eventually.bind (fromBLv hp h h0 hB hS) fun _ ⟨hI, hS'⟩ => ?_
    exact Eventually.mono (hturnLv hp h h0 hI hS') fun _ ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, fun _ => d⟩
  · exact Eventually.mono (spec hp hfe m h) fun _ ⟨a, b, c⟩ => ⟨a, b, c, fun e => absurd e h0⟩

end

end X86.Pilot.Mso
