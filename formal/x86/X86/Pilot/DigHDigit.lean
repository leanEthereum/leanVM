module

public import X86.Pilot.DigHInner

/-!
# `hints::digit_hints`: a digit, and `g_pow`

`inner`: from the digits' head, the digit at `rax + rcx - 1` read (region 1, the codeword's byte), `index * 4 + digit`;
to the head, or after the group's first digit `g_pow(index)` (`gPre`, `DigM.below`), to `P32`.
-/

namespace X86.Pilot.DigH

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.DigHWalks X86.Code.F.Hints_digit_hints_05ea7afd

@[expose] public section

theorem apart_in' {a b c : BitVec 64} {n N k : Nat} (hA : Apart a n b N) (h1 : b.toNat ≤ c.toNat)
    (h2 : c.toNat + k ≤ b.toNat + N) : Apart a n c k := by
  unfold Apart at *
  omega

variable [AllocModel] [XHostV]

/-- **Writes below the frame** keep the memory and the caller's words. -/
theorem DigM.below {m : MachineData} (hpre : Pre m) {g : Nat} {d d' : DataMem} (h : DigM m g d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ q, X q → InRange (W m) (stack + 216) q)
    (hk : Kept d d') (hw : WordsAt d (B m) (ws m)) : DigM m g d' ∧ WordsAt d' (B m) (ws m) := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have hout : ∀ o, o < 96 → ¬X (B m + BitVec.ofNat 64 o) := fun o ho hq => by
    have := hX _ hq
    rw [inRange_iff (by omega_only [hW, h0, w0]), toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0, ho])] at this
    omega_only [this, hB, hW, h0]
  have hhw : ∀ o, o + 8 ≤ 24 → X86.word d' (hv m + BitVec.ofNat 64 o) = X86.word d (hv m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun i hi => by
      unfold hv
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact hout _ (by omega)
  have hc : X86.word d' (hv m) = X86.word d (hv m) := by
    have := hhw 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hp : ptrAt d' (hv m) = ptrAt d (hv m) := hhw 8 (by decide)
  have hl : lenAt d' (hv m) = lenAt d (hv m) := by unfold lenAt; rw [hhw 16 (by decide)]
  have hcap : capAt d' (hv m) = capAt d (hv m) := by unfold capAt; rw [hc]
  have hlv : ∀ q, live d' q = live d q := MallocKit.live_eq hf fun i hi hq =>
    nin0' (n := size) base_nw (wNw hpre) (wG hpre).symm (by omega_only []) hi (hX _ hq)
  refine ⟨⟨h.vr.keep hc hp (by rw [hl]; exact h.vr.vec.le) hlv hk, ?_, (h.fr.trans hf).mono fun q hq => ?_⟩,
    hw.keep hf fun p hp i hi => ?_⟩
  · rw [hp, hl, elems_keep hf fun i hi hq => ?_]
    · exact h.els
    have hle := h.vr.vec.le
    have hc0 : capAt d (hv m) ≠ 0 := by omega
    obtain ⟨-, -, -, o4, -, -⟩ := h.vr.vec.own hc0
    obtain ⟨j, hj, hj'⟩ := in_split (hX _ hq)
    have hs : (m.dmem.get? (ptrAt d (hv m) + BitVec.ofNat 64 i)).isSome := by
      rw [hj']; exact wMap hpre j (by omega)
    exact cur_not h hs (inRange_add o4 (by omega))
  · rcases hq with (hq | hq | hq) | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (by rw [hp, hcap]; exact hq))
    · exact .inr (.inl (by have := hX q hq; unfold InRange at *; omega))
  · have hle : 32 ≤ p.1 ∧ p.1 ≤ 96 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    intro hq
    have := hX _ hq
    rw [inRange_iff (by omega_only [hW, h0, w0]), BitVec.add_assoc, ← BitVec.ofNat_add,
      toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0, hle, hi])] at this
    omega_only [this, hB, hW, h0, hle]

omit [AllocModel] [XHostV] in
/-- The header's pointer through writes that miss the header. -/
theorem ptr_keep {m : MachineData} {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ o, 8 ≤ o → o < 32 → ¬X (B m + BitVec.ofNat 64 o)) : ptrAt d' (hv m) = ptrAt d (hv m) :=
  hf.word fun i hi => by
    unfold hv
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact hX _ (by omega) (by omega)

/-- **`g_pow`'s precondition** at its call from the frame's base. -/
theorem gPre {m d1 : MachineData} (hpre : Pre m) {g : Nat} (hM : DigM m g d1.dmem) (hsp : rspOf d1 = B m) :
    GPow.Pre d1 := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have hk := hM.kept
  have hF : (GPow.F d1).toNat = (rspOf m).toNat - 96 - 104 := by
    unfold GPow.F; rw [hsp, toNat_below (by omega), hB]
  obtain ⟨fM, fN⟩ := part_ok (wMap hpre) (wNw hpre) hk (b := GPow.F d1) (n := 112) (by omega) (by omega)
  refine ⟨by rw [hsp, hB]; omega, by have := hpre.al; rw [hsp, hB]; omega, fM, fN, hpre.lMap.of_kept hk, hpre.lNw,
    hpre.hMap.of_kept hk, hpre.hNw, fun i hi => ?_, hpre.mNw, apart_in' hpre.lW (by omega) (by omega),
    apart_in' hpre.hW (by omega) (by omega), apart_in' hpre.mW (by omega) (by omega), hpre.lh⟩
  rw [(ro_m hpre).get hpre hM i (by simpa [GPow.mBytes] using hi)]
  exact hpre.mAt i hi

/-- The digits' environment: the frame, the digit's byte. -/
abbrev EI (m d : MachineData) (g j : Nat) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(B m, 104), (gs m g + BitVec.ofNat 64 (gl m g - 1 - j), 1)] (fun _ => 0) ret

omit [AllocModel] [XHostV] in
theorem dig_test [Labels] (E : Env) {n : Nat} (hn : 1 ≤ n) (hlt : n < 2 ^ 64) (h : E.regs .rcx = BitVec.ofNat 64 n) :
    (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rcx) (.lit 1)) (.lit 0))).eval E = !decide (n - 1 = 0) ∧
      (Sym.bin .sub .W64 (.reg .rcx) (.lit 1)).eval E = BitVec.ofNat 64 (n - 1) := by
  constructor
  · show (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (E.regs .rcx) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = _
    rw [h, subN hn, eqN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  · show BinOp.apply .sub .W64 (E.regs .rcx) (BitVec.ofNat 64 1) = _
    rw [h, subN hn]

/-- **A digit**: to the head, or `g_pow` after the group's first digit. -/
theorem inner {k : Nat} (hp : Placed code k) (hg : Spec (Labels.label gpL) GPow.Pre GPow.Post) {m : MachineData}
    (hpre : Pre m) {g j : Nat} {st : MachineState} (hI : IH k m g j st) :
    Eventually stepX (fun st' => IH k m g (j + 1) st' ∨ P32 k m g st') st := by
  have hP := hI.pt
  have hk := hP.mem.kept
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := B_ok hpre hk
  have hlt := hI.lt
  have hgs := (ng_iff hpre.s1 g).mp hP.lt
  have hgl := gl_le (m := m) g
  have cN := hpre.cN
  have cW := hpre.cW
  unfold NoWrap at cN
  unfold Apart at cW
  have hi0 : g * szOf m + (gl m g - 1 - j) < lenOf m := by omega
  have ha : gs m g + BitVec.ofNat 64 (gl m g - 1 - j) = cwOf m + BitVec.ofNat 64 (g * szOf m + (gl m g - 1 - j)) := by
    unfold gs; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have haN : (gs m g + BitVec.ofNat 64 (gl m g - 1 - j)).toNat = (cwOf m).toNat + (g * szOf m + (gl m g - 1 - j)) := by
    rw [ha, toNat_add_ofNat _ _ (by omega)]
  have haM : Mapped st.data.dmem (gs m g + BitVec.ofNat 64 (gl m g - 1 - j)) 1 := fun i hi => by
    rw [show i = 0 by omega, BitVec.add_zero, ha]
    exact hk _ ((ro_cw hpre).M _ hi0)
  have hBa : Apart (B m) 104 (gs m g + BitVec.ofNat 64 (gl m g - 1 - j)) 1 := by
    unfold Apart; rw [haN]; omega
  have hwf : (EI m st.data g j (Host.addrOf (k + 32)).toBitVec).WF :=
    Env.wf_of ⟨⟨hBm, hBn⟩, ⟨haM, by unfold NoWrap; rw [haN]; omega⟩, trivial⟩ (by simp [hBa])
  have hrsp := hP.rsp
  have hrax := hI.rax
  have hrcx := hI.rcx
  have hm : Match (EI m st.data g j (Host.addrOf (k + 32)).toBitVec) SI st.data := by
    match_with using [SI, dgS] [hrsp] []
    show BinOp.apply .add .W64 (reg st.data .rax) (reg st.data .rcx) = _ + BitVec.ofInt 64 1
    rw [hrax, hrcx, Env.base_eq (r := 1) rfl, show BitVec.ofInt 64 1 = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc,
      ← BitVec.ofNat_add, show gl m g - 1 - j + 1 = gl m g - j by omega]
    simp only [BinOp.apply, low_W64, ext_W64]
  ok_split wI_ok with i0 ssp smem i1 ssp1 sret sww srg
  obtain ⟨hct, hdec⟩ := dig_test (EI m st.data g j (Host.addrOf (k + 32)).toBitVec) (n := gl m g - j) (by omega)
    (by have := len_lt m; omega) hrcx
  -- the digit
  have hbyte : (EI m st.data g j (Host.addrOf (k + 32)).toBitVec).load 1 0 1 =
      BitVec.ofNat 64 ((m.dmem.get? (gs m g + BitVec.ofNat 64 (gl m g - 1 - j))).getD 0).toNat := by
    rw [load1, Env.base_eq (r := 1) rfl, BitVec.add_zero, Env.ofMachine_mem0, ha,
      (ro_cw hpre).get hpre hP.mem _ hi0]
  have hdig : ∀ S : SState, iOk S = true → ∀ d : MachineData,
      Match (EI m st.data g j (Host.addrOf (k + 32)).toBitVec) S d →
      reg d .rdi = BitVec.ofNat 64 (digN m.dmem (gs m g) (gl m g) (j + 1)) := fun S hS d hm' => by
    simp only [iOk, Bool.and_eq_true, beq_iff_eq] at hS
    rw [show reg d .rdi = _ from reg_of hm' hS.2]
    show BinOp.apply .add .W64 (UnOp.apply (.zext .W8) .W32 ((EI m st.data g j _).load 1 0 1))
      (BinOp.apply .mul .W64 (reg st.data .rdi) (BitVec.ofNat 64 4)) = _
    rw [hbyte, hI.rdi, dig_step _ _ (UInt8.toNat_lt _)]
    rfl
  refine walk_then hp wI hwf (by walk_ret) hI.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have h1 := hc'.1
    dsimp only at h1
    rw [hct] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf smem
    have hks := i0
    simp only [iOk, Bool.and_eq_true, beq_iff_eq] at hks
    have hkp := hks.1.1
    have h12 : reg st'.data .r12 = ptrAt st'.data.dmem (hv m) := by
      rw [hd]; exact (reg_all hm' hkp (by simp)).trans hP.r12
    refine ⟨hpc', ⟨hP.lt, (reg_all hm' hkp (by simp)).trans hP.rbx, h12,
      (reg_all hm' hkp (by simp)).trans hP.r15, (reg_of hm' ssp).trans (eval_ptr rfl 8),
      by rw [hd]; exact hP.words, hm'.df.trans hP.df, by rw [hd]; exact hP.mem⟩, by omega,
      (reg_all hm' hkp (by simp)).trans hrax, ?_, hdig _ i0 _ hm', (reg_all hm' hkp (by simp)).trans hI.r14,
      (reg_all hm' hkp (by simp)).trans hI.r13⟩
    rw [show reg st'.data .rcx = _ from reg_of hm' hks.1.2, hdec, show gl m g - j - 1 = gl m g - (j + 1) by omega]
  · have h1 := hc1.1
    dsimp only at h1
    rw [hct] at h1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h1
    have hks := i1
    simp only [iOk, Bool.and_eq_true, beq_iff_eq] at hks
    have hkp := hks.1.1
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) := by
      have h := hm1.sameOutside_range hwf sww (r := 0) (sz := 104) (lo := 0) (hi := 8) rfl (hBn.mono (by decide))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hM1 := hP.mem.slot hpre hf1 (hm1.kept hwf)
    have hw1 : WordsAt st1.data.dmem (B m) (ws m) := hP.words.keep hf1 fun p hp i hi hq => by
      have hle : 32 ≤ p.1 ∧ p.1 ≤ 96 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have hBn' := hBn
      unfold NoWrap at hBn'
      rw [inRange_iff (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at hq
      omega
    have hsp1 : rspOf st1.data = B m := (reg_of hm1 ssp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hdi : reg st1.data .rdi = BitVec.ofNat 64 (idx m g) := by
      rw [hdig _ i1 _ hm1, show j + 1 = gl m g by omega]
      rfl
    refine call_leaf hpc1 hg (gPre hpre hM1 hsp1) fun st2 hpc2 hsp2 hq => .done _ (.inr ?_)
    obtain ⟨hax, hfr, hsv⟩ := hq
    have hF : (GPow.F st1.data).toNat = (rspOf m).toNat - 96 - 104 := by
      unfold GPow.F; rw [hsp1, toNat_below (by omega), hB]
    obtain ⟨hM2, hw2⟩ := hM1.below hpre hfr (fun q hq => by
      unfold InRange at hq ⊢
      rw [BitVec.toNat_sub] at hq ⊢
      rw [hF] at hq
      have := q.isLt
      omega_only [hq, hW, h0, w0, this]) hsv.2.1 hw1
    have hp1 : ptrAt st1.data.dmem (hv m) = ptrAt st.data.dmem (hv m) := ptr_keep hf1 fun o h1 h2 hq => by
      have hBn' := hBn
      unfold NoWrap at hBn'
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hq
      omega
    have hp2 : ptrAt st2.data.dmem (hv m) = ptrAt st1.data.dmem (hv m) := ptr_keep hfr fun o h1 h2 hq => by
      unfold InRange at hq
      rw [BitVec.toNat_sub, hF, toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0, h2])] at hq
      omega_only [hq, hB, hW, h0, w0, h1, h2]
    refine ⟨hpc2, ⟨hP.lt, (hsv.1 .rbx rfl).trans ((reg_all hm1 hkp (by simp)).trans hP.rbx), ?_,
      (hsv.1 .r15 rfl).trans ((reg_all hm1 hkp (by simp)).trans hP.r15), by rw [hsp2, hsp1],
      hw2, hsv.2.2.trans (hm1.df.trans hP.df), hM2⟩, ?_, (hsv.1 .r14 rfl).trans ((reg_all hm1 hkp (by simp)).trans
      hI.r14), (hsv.1 .r13 rfl).trans ((reg_all hm1 hkp (by simp)).trans hI.r13)⟩
    · exact (hsv.1 .r12 rfl).trans ((reg_all hm1 hkp (by simp)).trans (hP.r12.trans (hp2.trans hp1).symm))
    · refine hax.trans ?_
      rw [gpowM_eq, gpE_at hpre hM1, hdi]

end

end X86.Pilot.DigH
