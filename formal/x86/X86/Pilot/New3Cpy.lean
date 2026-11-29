module

public import X86.Pilot.New3Turn
public import X86.Pilot.Memcpy

/-!
# `BitFold::new`: a chunk's table copied out

`memcpy(ptr + 4096 t, table, 4096)`, then the next chunk's head, or `out` written and the return.
-/

namespace X86.Pilot.New3

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.New3Model X86.Pilot.New3Walks
open X86.Code.F.New_3

@[expose] public section

/-- The chunk loop's test. -/
theorem cT_iff [Labels] {E : Env} {b : Bool} {t c : Nat} (ht : t < c) (hc : c < 2 ^ 63)
    (h14 : E.regs .r14 = BitVec.ofNat 64 t) (hbp : E.regs .rbp = BitVec.ofNat 64 c)
    (h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.reg .r14) (.lit 1)) (.reg .rbp))).eval E = b) :
    b = true ↔ t + 1 ≠ c := by
  simp only [SBool.eval, Sym.eval, h14, hbp, eqC, BinOp.apply, low_W64, ext_W64] at h
  rw [← h]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

section
variable [AllocModel] [Host]

omit [Host] in
theorem b4200 {m : MachineData} (hpre : Pre m) : B m + BitVec.ofNat 64 4200 = rspOf m + 8#64 := by
  obtain ⟨hW, hB, hs0, hr8⟩ := hpre.nat
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [hB]
  omega_only [hs0, hr8]

/-- **`memcpy`'s call**: the table to chunk `t` of the block. -/
theorem cpyCall {m : MachineData} (hpre : Pre m) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {k t : Nat} {p : BitVec 64} {st : MachineState} (hA : AtCpy k m t p st) :
    Eventually (step1 Host.exe) (AfterCpy k m t p) st := by
  have hc := hA.core
  have hk := hc.cf.kept
  have hb := hc.blk
  have hlt := hc.lt
  obtain ⟨hW, hB, hs0, hr8⟩ := hpre.nat
  obtain ⟨hFm, hFn, hFg⟩ := hpre.frame
  have hFn' := hFn
  unfold NoWrap at hFn'
  have w0 := hpre.stk.wNw
  unfold NoWrap at w0
  obtain ⟨hn8, hc63⟩ := hpre.c
  have bN := hb.nw
  unfold NoWrap at bN
  have hpe : (p + BitVec.ofNat 64 (4096 * t)).toNat = p.toNat + 4096 * t := toNat_add_ofNat _ _ (by omega)
  have hBn : (B m + BitVec.ofNat 64 40).toNat = (B m).toNat + 40 := hpre.at (by decide)
  have hc0 : 0 < 4096 * cOf m := by omega
  have aPB : Apart p (4096 * cOf m) (B m) 4200 := born_apart hb.born hb.nw hFm hc0 (by decide)
  have aPW : Apart p (4096 * cOf m) (W 4232 m) (stack + 4240) := born_apart hb.born hb.nw hpre.stk.wMap hc0
    (by omega)
  unfold Apart at aPB aPW
  have hdst : Memcpy.dst st.data = p + BitVec.ofNat 64 (4096 * t) := hA.rdi
  have hsrc : Memcpy.src st.data = B m + BitVec.ofNat 64 40 := hA.rsi
  have hlen : Memcpy.len st.data = 4096 := by unfold Memcpy.len; rw [hA.rdx]; rfl
  have hzN : (Memcpy.zone st.data).toNat = (B m).toNat - 40 := by
    unfold Memcpy.zone; rw [hA.rsp, toNat_below (by omega_only [hB, hs0])]
  have hzone : Memcpy.zone st.data = W 4232 m + BitVec.ofNat 64 stack := by
    apply BitVec.eq_of_toNat_eq
    rw [hzN, toNat_add_ofNat _ _ (by omega_only [w0]), hW, hB]
    omega_only [hs0]
  have hsM : Mapped st.data.dmem (B m + BitVec.ofNat 64 40) 4096 := (hFm.shift (by decide)).of_kept hk
  have hdM : Mapped st.data.dmem (p + BitVec.ofNat 64 (4096 * t)) 4096 := fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hb.map _ (by omega)
  have hPre : Memcpy.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlen, hdst]; exact hdM
    · rw [hlen, hdst]; unfold NoWrap; rw [hpe]; omega_only [bN, hlt]
    · rw [hlen, hsrc]; exact hsM
    · rw [hlen, hsrc]; exact hFn.shift (by decide) (by decide)
    · rw [hlen, hdst, hsrc]; unfold Apart; rw [hpe, hBn]; omega_only [aPB, hlt, hpe]
    · rw [hzone]; exact (hpre.stk.wMap.shift (by omega)).of_kept hk
    · unfold NoWrap; rw [hzN]; omega_only [hFn', hB, hs0]
    · rw [hlen, hdst]; unfold Apart; rw [hpe, hzN]; omega_only [aPW, hlt, hW, hB, hs0]
    · rw [hlen, hsrc]; unfold Apart; rw [hBn, hzN]; omega_only [hB, hs0]
    · rw [hA.rsp]; have := hpre.al; omega_only [this, hB, hs0]
    · exact hc.cf.df.trans hpre.stk.df
  have hXZ : ∀ q, (InRange (Memcpy.dst st.data) (Memcpy.len st.data) q ∨ InRange (Memcpy.zone st.data) 40 q) →
      Z m q ∨ InRange (p + BitVec.ofNat 64 (4096 * t)) 4096 q := fun q hq => by
    rw [hdst, hlen] at hq
    rcases hq with hq | hq
    · exact .inr hq
    · refine .inl (.inl ?_)
      rw [inRange_iff (by rw [hzN]; omega_only [hFn', hB, hs0]), hzN] at hq
      rw [inRange_iff (by omega_only [w0])]
      omega_only [hq, hW, hB, hs0]
  refine CallFrame.step (env := Env.ofMachine st.data [] (fun _ => 0) 0) (k := k) (i := 81) hc.cf ⟨hA.pc, hA.ret⟩
    hmc hPre (X := fun q => InRange (Memcpy.dst st.data) (Memcpy.len st.data) q ∨
      InRange (Memcpy.zone st.data) 40 q) (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (fun q hq j hj hx => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · have ho : 4144 ≤ q.1 ∧ q.1 ≤ 4192 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have e := hpre.at (o := q.1 + j) (by omega)
    rcases hXZ _ hx with h | h
    · have h' := Z_num hpre h
      rw [e] at h'
      omega_only [h', ho, hj, hW, hB, hs0]
    · exact born_not hb.born (hFm _ (by omega)) (chunk_in hb hlt h)
  obtain ⟨hby, -, hf2, hsv2⟩ := hq
  have hc2 : Core m t p st2.data := hc.keep hpre hf2 hXZ hsv2.2.2 hsv2.2.1
  have hr : ∀ q, calleeSaved q = true → reg st2.data q = reg st.data q := fun q h => hcs2 q h
  refine ⟨hpc2, hc2, ⟨(hr .r12 rfl).trans hA.rg.r12, (hr .r13 rfl).trans hA.rg.r13, (hr .r14 rfl).trans hA.rg.r14,
    (hr .r15 rfl).trans hA.rg.r15, (hr .rbp rfl).trans hA.rg.rbp⟩, hsp2.trans (by rw [hA.rsp]), fun v hv l hl => ?_⟩
  rw [hdst, hsrc, hlen] at hby
  have h := word_of_bytesOf hby hsM (hdM.of_kept hsv2.2.1) (o := 16 * v + 8 * l) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc,
    ← Nat.add_assoc] at h
  rw [h]
  exact hA.tb v hv l hl

/-- **Back from `memcpy`**: the next chunk's head, or `out` written and the return. -/
theorem cpyBack {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} {p : BitVec 64}
    {st : MachineState} (hA : AfterCpy k m t p st) :
    Eventually (step1 Host.exe) (fun s => Hd k m (t + 1) p s ∨ Ret m s) st := by
  have hc := hA.core
  have hk := hc.cf.kept
  have hb := hc.blk
  have hlt := hc.lt
  obtain ⟨hW, hB, hs0, hr8⟩ := hpre.nat
  obtain ⟨hFm, hFn, hFg⟩ := hpre.frame
  obtain ⟨hn8, hc63⟩ := hpre.c
  have oW := hpre.oW
  have oN := hpre.oNw
  have w0 := hpre.stk.wNw
  unfold NoWrap at oN w0
  unfold Apart at oW
  have hRm : Mapped st.data.dmem (B m) 4200 := hFm.of_kept hk
  let E := Env.ofMachine st.data [(B m, 4200), (outOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨hRm, hFn⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩] [oW, hW, hB, hs0]
  have hm : Match E S81 st.data := by
    have h0 : Match E (init [4200, 24] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show E.load 0 24 8 = E.base 1 + BitVec.ofInt 64 0
    rw [load_eq (r := 0) rfl hRm (by decide), hc.w24, Env.base_eq (b := outOf m) (n := 24) rfl,
      show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  ok_split w81_ok with hsp0 h140 hkp0 hmem0 hr0 hsp1 hpops1 hO0 hO8 hO16 hww1 hr1
  have hcT : ∀ b, (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.reg .r14) (.lit 1)) (.reg .rbp))).eval E = b →
      (b = true ↔ t + 1 ≠ cOf m) := fun b h => cT_iff hlt (by omega) hA.rg.r14 hA.rg.rbp h
  refine walk_then hp w81 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · -- The next chunk.
    have hne : t + 1 ≠ cOf m := (hcT _ hc1.1).mp rfl
    have hw0 : writesWithin w81.S0 [] = true := by unfold writesWithin; rw [hmem0]; rfl
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf (lim := []) hw0).mono fun q ⟨_, hq, _⟩ => by simp at hq
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hc1' : Core m t p st1.data := hc.keep hpre hf1 (fun _ h => h.elim) hm1.df hk1
    have hr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], reg st1.data q = reg st.data q := fun q hq =>
      hm1.regs q _ (keeps_reg hkp0 hq)
    refine ⟨hpc1, ⟨by omega, hc1'.cf, hc1'.w16, hc1'.w24, hc1'.w32, hc1'.blk, fun t' ht' v hv l hl => ?_, hc1'.fr⟩,
      ⟨(hr .r12 (by simp)).trans hA.rg.r12, (hr .r13 (by simp)).trans hA.rg.r13, ?_,
        (hr .r15 (by simp)).trans hA.rg.r15, (hr .rbp (by simp)).trans hA.rg.rbp⟩,
      (hm1.regs .rsp _ hsp0).trans (eval_ptr rfl 8)⟩
    · rcases Nat.lt_or_ge t' t with h | h
      · exact hc1'.done t' h v hv l hl
      · obtain rfl : t' = t := by omega
        exact (hf1.word fun _ _ h => h).trans (hA.cur v hv l hl)
    · rw [show reg st1.data .r14 = _ from hm1.regs .r14 _ h140]
      show BinOp.apply .add .W64 (reg st.data .r14) (BitVec.ofNat 64 1) = _
      rw [hA.rg.r14]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add]
  · -- The return.
    have hlast : t + 1 = cOf m := by
      have h := hcT _ hc1.1
      simp only [Bool.false_eq_true, false_iff, Classical.not_not] at h
      exact h
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (outOf m) 24) := by
      have h := hm1.sameOutside_range hwf hww1 (r := 1) (b := outOf m) (sz := 24) (lo := 0) (hi := 24) rfl
        hpre.oNw (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hWo : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym w81.S1.mem 1 o 8).eval E := fun o ho => hm1.word hwf (r := 1) (sz := 24) (by rw [hr1]; rfl) rfl ho
    have hptr : ptrO m st1.data = p := (hWo 8 (by decide)).trans (by rw [hO8]; exact hA.rg.r15)
    have hc0 : 0 < 4096 * cOf m := by omega
    have aPo : Apart p (4096 * cOf m) (outOf m) 24 := born_apart hb.born hb.nw hpre.oMap hc0 (by decide)
    have bN := hb.nw
    unfold NoWrap at bN
    unfold Apart at aPo
    have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_keep hf1 fun i hi hx => by
      have oG := hpre.oG
      have b0 := base_nw (self := ‹AllocModel›)
      unfold Apart at oG
      unfold NoWrap at b0
      rw [inRange_iff hpre.oNw, toNat_add_ofNat _ _ (by omega)] at hx
      omega
    refine ⟨exit_ret (r := 0) rfl hRm (o := 4192) (by decide)
        (hc.cf.words (4192, word m.dmem (rspOf m)) (by simp [ws])) hpc1,
      exit_rsp hm1 rfl hsp1 (k := 4200) (b4200 hpre), ?_, ?_, fun h => absurd h (by omega), fun _ => ?_, ?_,
      (hc.fr.trans hf1).mono fun q hq => hq.elim .inr .inl, ⟨exit_saved hm1 (r := 0) rfl hRm hpops1
        (fun pr hpr => ?_) (fun q hq hn' => ?_), hk.trans hk1, hm1.df.trans hc.cf.df⟩⟩
    · have h := hWo 0 (by decide)
      rw [BitVec.add_zero, hO0] at h
      rw [h]
      show E.load 0 16 8 = _
      rw [load_eq (r := 0) rfl hRm (by decide)]
      exact hc.w16
    · rw [hWo 16 (by decide), hO16]
      exact hA.rg.rbp
    · rw [hptr]; exact hb.keep hl1 hk1
    · intro t' ht' v hv l hl
      rw [hptr, hf1.word (a := p + BitVec.ofNat 64 (4096 * t' + 16 * v + 8 * l)) fun j hj hx => ?_]
      · rcases Nat.lt_or_ge t' t with h | h
        · exact hc.done t' h v hv l hl
        · obtain rfl : t' = t := by omega
          exact hA.cur v hv l hl
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff hpre.oNw, toNat_add_ofNat _ _ (by omega)] at hx
        omega
    · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, hc.cf.words (4144, reg m .rbx) (by simp [ws])⟩
      · exact ⟨by decide, hc.cf.words (4152, reg m .r12) (by simp [ws])⟩
      · exact ⟨by decide, hc.cf.words (4160, reg m .r13) (by simp [ws])⟩
      · exact ⟨by decide, hc.cf.words (4168, reg m .r14) (by simp [ws])⟩
      · exact ⟨by decide, hc.cf.words (4176, reg m .r15) (by simp [ws])⟩
      · exact ⟨by decide, hc.cf.words (4184, reg m .rbp) (by simp [ws])⟩
    · cases q <;> simp [calleeSaved, pops] at hq hn'

end

end

end X86.Pilot.New3
