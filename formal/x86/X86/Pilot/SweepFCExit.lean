module

public import X86.Pilot.SweepFCPiTurn
public import X86.Pilot.SweepFCVec
public meta import X86.Code.F.Cpu_finish_claims_232c408a
public meta import X86.Sym

/-!
# `cpu::finish_claims`: the exit

`piExit`: after the second public-input claim, `w106b` moves the vector to `out` (region 1), pops the frame, and jumps
to `free(pi)` (the capacity test's other side refuted: `pi` holds `n_vars ≥ 1` elements); `free`'s contract gives the
postcondition.
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ColKappa
  X86.Pilot.SweepFCWalks X86.Code.F.Cpu_finish_claims_232c408a

@[expose] public section

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
/-- A byte of a range apart from another is not in it. -/
theorem not_inRange_of_apart' {a b x : BitVec 64} {n n' : Nat} (h : Apart a n b n') (ha : NoWrap a n)
    (hb : NoWrap b n') (hx : InRange a n x) (hx' : InRange b n' x) : False := by
  obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange hx
  rw [e] at hx'
  exact not_inRange_of_apart h ha hb hj hx'

/-- The exit's environment: the frame, `out`. -/
abbrev EX (m0 d : MachineData) : Env := Env.ofMachine d [(B m0, 192), (outOf m0, 24)] (fun _ => 0) 0

/-- **The exit**: `out`, the pops, `free(pi)`, the postcondition. -/
theorem piExit {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m0 : MachineData} (hpre : Pre m0) {st : MachineState} (hA : At106 k m0 1 st) :
    Eventually (stepX) (Ret m0) st := by
  obtain ⟨hW, hB, h0, w0, wG, b0⟩ := geo hpre
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre
  obtain ⟨ps, hps, hM, hcp⟩ := hA.mem
  have hk := hA.cf.kept
  have hpi := hA.pi
  have nv1 := hpre.nv1
  have hcv := hpi.cap
  have oW := hpre.oW
  have oN := hpre.oN
  have fN' := fN
  unfold NoWrap at fN' oN
  unfold Apart at oW
  have hwf : (EX m0 st.data).WF := by
    env_with [⟨fM.of_kept hk, fN⟩, ⟨hpre.oM.of_kept hk, hpre.oN⟩] [oW, oN, fN', hB, hW, h0, w0]
  have hrsp := hA.rsp
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 2 := hA.rbp
  have hl : ∀ o, o + 8 ≤ 192 → (EX m0 st.data).load 0 o 8 = word st.data.dmem (B m0 + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (fM.of_kept hk) ho
  have hout : word st.data.dmem (B m0 + BitVec.ofNat 64 64) = outOf m0 := hA.cf.words (64, outOf m0) (by simp [wsC])
  have hm : Match (EX m0 st.data) S106b st.data := by
    match_with using [S106b] [hrsp, hrbp] []
    show (EX m0 st.data).load 0 64 8 = _
    rw [hl 64 (by decide), hout, Env.base_eq (show (EX m0 st.data).regions[1]? = some (outOf m0, 24) from rfl),
      show BitVec.ofInt 64 0 = 0 from rfl]
    exact (BitVec.add_zero _).symm
  have hcw : word st.data.dmem (B m0 + BitVec.ofNat 64 16) ≠ 0 := fun h => by
    rw [h] at hcv
    exact absurd hcv (by simp; omega)
  ok_split w106b_ok with a1 a2 b1 b2 b3
  refine walk_then hp w106b hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · exfalso
    have h : (SBool.cmp .eq .W64 (.load 0 16 8) (.lit 0)).eval (EX m0 st.data) = true := hc1.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, beq_iff_eq] at h
    rw [show (EX m0 st.data).load 0 16 8 = _ from hl 16 (by decide)] at h
    exact hcw h
  · simp only [outOk, Bool.and_eq_true] at b1
    obtain ⟨⟨⟨b1s, b1w⟩, b1p⟩, b1r⟩ := b1
    have hk1 := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (outOf m0) 24) := by
      have h' := hm1.sameOutside_range hwf b1w (r := 1) (sz := 24) (lo := 0) (hi := 24) rfl hpre.oN (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    have oG := hpre.oG
    unfold Apart at oG
    have hb0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at hb0
    have fG' := fG
    unfold Apart at fG'
    have hwN := hpre.wN
    unfold NoWrap at hwN
    -- `out`'s bytes: the entry's data memory, apart from the frame and the registry
    have hoM : ∀ a, InRange (outOf m0) 24 a → (m0.dmem.get? a).isSome := fun a h => by
      obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange h
      rw [e]
      exact hpre.oM j hj
    have hfw : ∀ o, o + 8 ≤ 192 → word st1.data.dmem (B m0 + BitVec.ofNat 64 o) =
        word st.data.dmem (B m0 + BitVec.ofNat 64 o) := fun o ho => hf1.word fun i hi hx => by
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)] at hx
      omega_only [hx, oW, hB, hW, h0, ho, hi]
    have hlv1 : ∀ a, live st1.data.dmem a = live st.data.dmem a := MallocKit.live_eq hf1 fun i hi hx => by
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx
      omega
    obtain ⟨hmb, hmc⟩ := miss_of hM (X := InRange (outOf m0) 24) fun a h => .inl (hoM a h)
    have hV1 := vecOk_frame hM.ok hf1 (fun a _ h => hk1 a h) (fun a _ _ => hlv1 a) (fun i hi hx => by
      unfold hv at hx
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)] at hx
      omega_only [hx, oW, hB, hW, h0, hi]) hmb hmc
    have hWo := words_walk hm1 hwf (r := 1) (B := outOf m0)
      (by show w106b.S1.regions[1]? = some 24; rw [beq_iff_eq.mp b1r]; rfl) rfl b1s
    have hwo : ∀ o ∈ [0, 8, 16], word st1.data.dmem (outOf m0 + BitVec.ofNat 64 o) =
        word st1.data.dmem (hv m0 + BitVec.ofNat 64 o) := fun o ho => by
      have hm' : (o, Sym.load 0 (24 + o) 8) ∈
          [((0 : Nat), Sym.load 0 24 8), (8, .load 0 32 8), (16, .load 0 40 8)] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl <;> decide
      have ho' : o ≤ 16 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      have e := hWo (o, (Sym.load 0 (24 + o) 8).eval (EX m0 st.data)) (List.mem_map.mpr ⟨_, hm', rfl⟩)
      rw [e, show (Sym.load 0 (24 + o) 8).eval (EX m0 st.data) = _ from hl (24 + o) (by omega),
        ← hfw (24 + o) (by omega)]
      unfold hv
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hcE : word st1.data.dmem (outOf m0) = word st1.data.dmem (hv m0) := by
      have := hwo 0 (by simp)
      rwa [BitVec.add_zero, BitVec.add_zero] at this
    have hVo : VecOk m0 ps st1.data.dmem (outOf m0) := vecOk_at hV1 hcE (hwo 8 (by simp))
      (by unfold lenAt; rw [hwo 16 (by simp)]) fun hz => by
        obtain ⟨-, -, -, o4, -, -⟩ := hV1.vec.own hz
        exact apart_none (hV1.blk hz) o4 hpre.oM (by omega) (by decide)
    -- `free(pi)`
    have hrsp1 : rspOf st1.data = rspOf m0 :=
      (hm1.regs .rsp _ b2).trans ((eval_ptr rfl 176).trans (below_add _ _))
    have hrdi : reg st1.data .rdi = reg st.data .rbx := hm1.regs .rdi _ b3
    have hk01 : Kept m0.dmem st1.data.dmem := hk.trans hk1
    have hwin : (win st1.data).toNat = (rspOf m0).toNat - stack := by
      unfold win
      rw [hrsp1, toNat_below (by omega)]
    obtain ⟨wiM, wiN, wiG⟩ := win_part hpre hk01 (b := win st1.data) (n := stack + 8) (by omega_only [hwin, hW, h0])
      (by omega_only [hwin, hW, h0, w0])
    have wiM0 : Mapped m0.dmem (win st1.data) (stack + 8) :=
      mapped_sub hpre.wM hpre.wN (by omega_only [hwin, hW, h0]) (by omega_only [hwin, hW, h0, w0])
    have hcw0 : 0 < (word st.data.dmem (B m0 + BitVec.ofNat 64 16)).toNat * 16 := by omega
    have hlp1 : live st1.data.dmem (reg st.data .rbx) =
        some ((word st.data.dmem (B m0 + BitVec.ofNat 64 16)).toNat * 16) := by rw [hlv1]; exact hpi.lv
    have hFP : FreePre st1.data := ⟨⟨by rw [hrsp1]; omega, wiM, wiN, wiG, hm1.df.trans (hA.cf.df.trans hpre.df)⟩,
      .inr ⟨_, by rw [hrdi]; exact ⟨hlp1, hpi.mp.of_kept hk1, hpi.nw, hpi.g,
        apart_none hpi.fresh hpi.nw wiM0 hcw0 (by omega)⟩⟩⟩
    have hPo : ptrAt st1.data.dmem (outOf m0) = ptrAt st.data.dmem (hv m0) := by
      rw [show ptrAt st1.data.dmem (outOf m0) = _ from hwo 8 (by simp)]
      unfold ptrAt hv
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hfw 32 (by decide)
    have hCo : capAt st1.data.dmem (outOf m0) = capAt st.data.dmem (hv m0) := by
      unfold capAt
      rw [hcE]
      have := hfw 24 (by decide)
      unfold hv
      rw [this]
    have hst1 : st1 = ⟨st1.data, Labels.label "free"⟩ := by
      obtain ⟨d, pc⟩ := st1
      change pc = _ at hpc1
      rw [hpc1]
    rw [hst1]
    refine Eventually.bind (hfree st1.data hFP) fun st3 ⟨hpc3, hsp3, hq⟩ => .done _ ?_
    obtain ⟨-, hq2⟩ := hq
    rw [hrdi] at hq2
    obtain ⟨-, -, hlq, hafr, hsv⟩ := hq2 _ hlp1 hpi.nz
    have hnp : ∀ a, (m0.dmem.get? a).isSome →
        ¬InRange (reg st.data .rbx) ((word st.data.dmem (B m0 + BitVec.ofNat 64 16)).toNat * 16) a :=
      fun a ha hin => by
        obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange hin
        rw [e, hpi.fresh j hj] at ha
        exact absurd ha (by decide)
    have hwinIn : ∀ a, InRange (win st1.data) stack a → InRange (W0 m0) (stack + 472) a := fun a h => by
      rw [inRange_iff (by omega_only [hwin, hW, h0, w0])] at h
      rw [inRange_iff (by omega_only [w0])]
      omega_only [h, hwin, hW, h0]
    have hwinM : ∀ a, InRange (win st1.data) stack a → (m0.dmem.get? a).isSome := fun a h => by
      obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange h
      rw [e]
      exact wiM0 j (by omega)
    have hpin : ∀ a, InRange (reg st.data .rbx) ((word st.data.dmem (B m0 + BitVec.ofNat 64 16)).toNat * 16) a →
        ∀ (b : BitVec 64) (n : Nat), Apart (reg st.data .rbx)
          ((word st.data.dmem (B m0 + BitVec.ofNat 64 16)).toNat * 16) b n → NoWrap b n → ¬InRange b n a :=
      fun a hin b n hab hbn hb' => by
        obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange hin
        rw [e] at hb'
        exact not_inRange_of_apart hab hpi.nw hbn hj hb'
    refine ⟨?_, by rw [hsp3, hrsp1], ps, hps, ?_, fun a h8 ha => ?_, fun a ha => ?_, ?_⟩
    · rw [hpc3]
      show Int64.ofBitVec (word st1.data.dmem (rspOf st1.data)) = Int64.ofBitVec (word m0.dmem (rspOf m0))
      have e1 := hfw 176 (by decide)
      have e2 : word st.data.dmem (B m0 + BitVec.ofNat 64 176) = word m0.dmem (rspOf m0) :=
        hA.cf.words (176, word m0.dmem (rspOf m0)) (by simp [wsC])
      rw [show B m0 + BitVec.ofNat 64 176 = rspOf m0 from below_add _ _] at e1 e2
      rw [hrsp1, e1, e2]
    · refine vecOk_frame hVo hafr (fun a hx h => hsv.2.1 a (fun hin => hx (.inl hin)) h)
        (fun a hx h => hlq a fun he => hx (.inl (by rw [he]; unfold InRange; rw [BitVec.sub_self]; simp; omega)))
        (fun i hi hx => ?_) (fun a hx hin => ?_) (fun a hx c hc hn hin => ?_)
      · have hoi : InRange (outOf m0) 24 (outOf m0 + BitVec.ofNat 64 i) := by
          unfold InRange
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
          omega
        rcases hx with h | h | h
        · exact hnp _ (hoM _ hoi) h
        · rw [inRange_iff hb0, toNat_add_ofNat _ _ (by omega)] at h
          omega
        · have := hwinIn _ h
          rw [inRange_iff (by omega_only [w0]), toNat_add_ofNat _ _ (by omega)] at this
          omega_only [this, oW, hi]
      · unfold blkAt at hin
        split at hin
        · unfold InRange at hin; omega
        · rename_i hz
          obtain ⟨-, -, -, o4, o5, -⟩ := hVo.vec.own hz
          rcases hx with h | h | h
          · have hz' : capAt st.data.dmem (hv m0) ≠ 0 := by rw [← hCo]; exact hz
            have hav := hpi.av hz'
            rw [← hPo, ← hCo] at hav
            exact hpin a h _ _ hav o4 hin
          · exact not_inRange_of_apart' o5 o4 hb0 hin h
          · obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange hin
            have := hwinM a h
            rw [e, hVo.blk hz j hj] at this
            exact absurd this (by decide)
      · obtain ⟨f0, -, fN', fG'', -⟩ := (hVo.cps c hc).2 hn
        rcases hx with h | h | h
        · rw [hPo] at *
          exact hpin a h _ _ (hcp c hc hn) fN' hin
        · exact not_inRange_of_apart' fG'' fN' hb0 hin h
        · obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange hin
          have := hwinM a h
          rw [e, f0 j hj] at this
          exact absurd this (by decide)
    · rw [hlq a fun he => hnp a ha (by rw [he]; unfold InRange; rw [BitVec.sub_self]; simp; omega), hlv1]
      exact hM.lv a h8 ha
    · have hY : ¬Y m0 a := fun hy => ha (.inr hy)
      have hm0 : (m0.dmem.get? a).isSome := by
        cases hx : m0.dmem.get? a with
        | none => exact absurd (.inr (.inr hx)) hY
        | some _ => rfl
      rw [hafr a fun hx => by
        rcases hx with h | h | h
        · exact hnp a hm0 h
        · exact hY (.inr (.inl h))
        · exact hY (.inl (hwinIn a h)), hf1 a fun h => ha (.inl h)]
      exact hM.fr a hY
    · refine ⟨fun r hr => (hsv.1 r hr).trans (exit_saved hm1 (r := 0) rfl (fM.of_kept hk) b1p (fun q hq => ?_)
        (fun q hq hn => ?_) r hr), fun a ha => hsv.2.1 a (hnp a ha) (hk01 a ha),
        hsv.2.2.trans (hm1.df.trans hA.cf.df)⟩
      · simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, hA.cf.words (128, reg m0 .rbx) (by simp [wsC])⟩
        · exact ⟨by decide, hA.cf.words (136, reg m0 .r12) (by simp [wsC])⟩
        · exact ⟨by decide, hA.cf.words (144, reg m0 .r13) (by simp [wsC])⟩
        · exact ⟨by decide, hA.cf.words (152, reg m0 .r14) (by simp [wsC])⟩
        · exact ⟨by decide, hA.cf.words (160, reg m0 .r15) (by simp [wsC])⟩
        · exact ⟨by decide, hA.cf.words (168, reg m0 .rbp) (by simp [wsC])⟩
      · have hm6 := calleeSaved_mem hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm6
        exact absurd (by rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pushes]) hn

end

end X86.Pilot.SweepFC
