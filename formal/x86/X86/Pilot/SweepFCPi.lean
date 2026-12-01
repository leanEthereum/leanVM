module

public import X86.Pilot.SweepFCFe
public import X86.Pilot.SweepFCPiPt
public meta import X86.Code.F.Cpu_finish_claims_232c408a
public meta import X86.Sym

/-!
# `cpu::finish_claims`: `pi_point`

`piStart`: `w83` from `from_elem`'s return: the length test (a trap the precondition excludes), `point[0] = r_pi`
(region 1 the block's first `F128`), the columns `[MEMORY_0, MEMORY_1]` in the frame, to the first public-input
claim (`At97` at 0).
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ColKappa
  X86.Pilot.SweepFCWalks X86.Code.F.Cpu_finish_claims_232c408a

@[expose] public section

variable [AllocModel] [XHostV]

/-- `w83`'s environment: the frame, `pi`'s first element. -/
abbrev E83 (m0 d : MachineData) : Env :=
  Env.ofMachine d [(B m0, 192), (word d.dmem (B m0 + BitVec.ofNat 64 104), 16)] (fun _ => 0) 0

/-- **`point[0] = r_pi`**: to the first public-input claim. -/
theorem piStart {k : Nat} (hp : Placed code k) {m0 : MachineData} (hpre : Pre m0) {st : MachineState}
    (hA : At83 k m0 st) : Eventually (stepX) (At97 k m0 0) st := by
  obtain ⟨hW, hB, h0, w0, wG, b0⟩ := geo hpre
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre
  obtain ⟨ps, hps, hM, hcp⟩ := hA.mem
  have hk := hA.cf.kept
  have nv1 := hpre.nv1
  have hcap := hA.cap
  have hcapOk := hA.capOk
  have fN' := fN
  unfold NoWrap at fN'
  have pN := hA.nw
  unfold NoWrap at pN
  have hpf : Apart (word st.data.dmem (B m0 + BitVec.ofNat 64 104)) 16 (B m0) 192 :=
    apart_none (fun i hi => hA.fr0 i (by omega)) (hA.nw.mono (by omega)) fM (by decide) (by decide)
  have hpf' := hpf
  unfold Apart at hpf'
  have hwf : (E83 m0 st.data).WF := by
    env_with [⟨fM.of_kept hk, fN⟩, ⟨hA.mp.mono (by omega), hA.nw.mono (by omega)⟩] [hpf', pN, fN', hcap, nv1]
  have hrsp := hA.rsp
  have hrbx : st.data.regs.get64 .rbx = B m0 + BitVec.ofNat 64 96 := hA.rbx
  have hm : Match (E83 m0 st.data) S83 st.data := by
    match_with using [S83] [hrsp, hrbx] []
    show (E83 m0 st.data).load 0 104 8 = _
    rw [load_eq (r := 0) rfl (fM.of_kept hk) (by decide), Env.base_eq (show (E83 m0 st.data).regions[1]? =
      some (word st.data.dmem (B m0 + BitVec.ofNat 64 104), 16) from rfl), show BitVec.ofInt 64 0 = 0 from rfl]
    exact (BitVec.add_zero _).symm
  have hl : ∀ o, o + 8 ≤ 192 → (E83 m0 st.data).load 0 o 8 = word st.data.dmem (B m0 + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (fM.of_kept hk) ho
  ok_split w83_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  refine walk_then hp w83 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    trivial⟩
  · exfalso
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 112 8) (.load 0 112 8)) (.lit 0)).eval (E83 m0 st.data) =
      true := hc1.1
    have h0' := (tz h).mp rfl
    rw [show (Sym.load 0 112 8).eval (E83 m0 st.data) = _ from hl 112 (by decide), hA.len] at h0'
    have := congrArg BitVec.toNat h0'
    unfold nvOf at nv1
    rw [this] at nv1
    exact absurd nv1 (by decide)
  · -- the names
    have hk1 := hm1.kept hwf
    have ep : (word st.data.dmem (B m0 + BitVec.ofNat 64 104)).toNat + (word st.data.dmem
        (B m0 + BitVec.ofNat 64 96)).toNat * 16 ≤ 2 ^ 64 := pN
    have hfw : SameOutside st.data.dmem st1.data.dmem (fun a =>
        ((B m0).toNat + 16 ≤ a.toNat ∧ a.toNat < (B m0).toNat + 24) ∨
        ((B m0).toNat + 112 ≤ a.toNat ∧ a.toNat < (B m0).toNat + 128) ∨
        InRange (word st.data.dmem (B m0 + BitVec.ofNat 64 104)) 16 a) := by
      refine (hm1.sameOutside_within hwf a9).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      · exact .inl ⟨h1, h2⟩
      · exact .inr (.inl ⟨h1, h2⟩)
      · exact .inr (.inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩))
    have hWs0 := words_walk hm1 hwf (r := 0) (B := B m0) (by rw [a10]; rfl) rfl a7
    have hWs1 := words_walk hm1 hwf (r := 1) (B := word st.data.dmem (B m0 + BitVec.ofNat 64 104))
      (by rw [a10]; rfl) rfl a8
    have hnf : ∀ o, o + 8 ≤ 192 → (o + 8 ≤ 16 ∨ (24 ≤ o ∧ o + 8 ≤ 112) ∨ 128 ≤ o) →
        word st1.data.dmem (B m0 + BitVec.ofNat 64 o) = word st.data.dmem (B m0 + BitVec.ofNat 64 o) :=
      fun o ho ho' => hfw.word fun i hi hx => by
        have e : (B m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (B m0).toNat + o + i := by
          rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
        · rw [e] at h1 h2; omega
        · rw [e] at h1 h2; omega
        · rw [inRange_iff (by omega), e] at h
          omega
    have hrb : reg st1.data .rbx = word st.data.dmem (B m0 + BitVec.ofNat 64 104) :=
      (hm1.regs .rbx _ a1).trans (hl 104 (by decide))
    have hcw : word st1.data.dmem (B m0 + BitVec.ofNat 64 16) = word st.data.dmem (B m0 + BitVec.ofNat 64 96) :=
      (hWs0 (16, (Sym.load 0 96 8).eval (E83 m0 st.data)) (List.mem_map.mpr ⟨(16, .load 0 96 8), by decide,
        rfl⟩)).trans (hl 96 (by decide))
    have hlv : ∀ a, live st1.data.dmem a = live st.data.dmem a := MallocKit.live_eq hfw fun i hi hx => by
      have fG' := fG
      have hg := hA.g
      unfold Apart at fG' hg
      have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
      · rw [e] at h1 h2; omega
      · rw [e] at h1 h2; omega
      · rw [inRange_iff (by omega), e] at h
        omega
    have hhd : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (hv m0 + BitVec.ofNat 64 o) =
        word st.data.dmem (hv m0 + BitVec.ofNat 64 o) := fun o ho => by
      unfold hv
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hnf (24 + o) (by omega) (by omega)
    have hcapE : capAt st1.data.dmem (hv m0) = capAt st.data.dmem (hv m0) := by
      unfold capAt
      have := hhd 0 (by decide)
      rw [BitVec.add_zero] at this
      rw [this]
    have hptrE : ptrAt st1.data.dmem (hv m0) = ptrAt st.data.dmem (hv m0) := hhd 8 (by decide)
    -- the point's bytes
    have hz : ∀ t, 1 ≤ t → t < nvOf m0 →
        word st1.data.dmem (word st.data.dmem (B m0 + BitVec.ofNat 64 104) + BitVec.ofNat 64 (16 * t)) = 0 ∧
        word st1.data.dmem (word st.data.dmem (B m0 + BitVec.ofNat 64 104) + BitVec.ofNat 64 (16 * t + 8)) = 0 := by
      intro t ht1 ht2
      obtain ⟨z0, z8⟩ := hA.zero t ht2
      have hpf2 : Apart (word st.data.dmem (B m0 + BitVec.ofNat 64 104))
          ((word st.data.dmem (B m0 + BitVec.ofNat 64 96)).toNat * 16) (B m0) 192 :=
        apart_none hA.fr0 hA.nw fM (by omega) (by decide)
      unfold Apart at hpf2
      have hout : ∀ o, 16 ≤ o → o + 8 ≤ (word st.data.dmem (B m0 + BitVec.ofNat 64 96)).toNat * 16 →
          word st1.data.dmem (word st.data.dmem (B m0 + BitVec.ofNat 64 104) + BitVec.ofNat 64 o) =
          word st.data.dmem (word st.data.dmem (B m0 + BitVec.ofNat 64 104) + BitVec.ofNat 64 o) :=
        fun o ho ho' => hfw.word fun i hi hx => by
          have e : (word st.data.dmem (B m0 + BitVec.ofNat 64 104) + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat =
              (word st.data.dmem (B m0 + BitVec.ofNat 64 104)).toNat + o + i := by
            rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
          · rw [e] at h1 h2; omega_only [h1, h2, hpf2, ho, ho', hi]
          · rw [e] at h1 h2; omega_only [h1, h2, hpf2, ho, ho', hi]
          · rw [inRange_iff (by omega), e] at h
            omega
      exact ⟨(hout (16 * t) (by omega) (by omega)).trans z0, (hout (16 * t + 8) (by omega) (by omega)).trans z8⟩
    have h0w : word st1.data.dmem (word st.data.dmem (B m0 + BitVec.ofNat 64 104)) = c0Of m0 := by
      have := hWs1 (0, (Sym.load 0 56 8).eval (E83 m0 st.data))
        (List.mem_map.mpr ⟨(0, .load 0 56 8), by decide, rfl⟩)
      rw [BitVec.add_zero] at this
      rw [this, show (Sym.load 0 56 8).eval (E83 m0 st.data) = _ from hl 56 (by decide)]
      exact hA.cf.words (56, c0Of m0) (by simp [wsC])
    have h1w : word st1.data.dmem (word st.data.dmem (B m0 + BitVec.ofNat 64 104) + BitVec.ofNat 64 8) =
        c1Of m0 := by
      rw [hWs1 (8, (Sym.load 0 48 8).eval (E83 m0 st.data)) (List.mem_map.mpr ⟨(8, .load 0 48 8), by decide, rfl⟩),
        show (Sym.load 0 48 8).eval (E83 m0 st.data) = _ from hl 48 (by decide)]
      exact hA.cf.words (48, c1Of m0) (by simp [wsC])
    have hmp1 : Mapped st1.data.dmem (word st.data.dmem (B m0 + BitVec.ofNat 64 104))
        ((word st.data.dmem (B m0 + BitVec.ofNat 64 96)).toNat * 16) := hA.mp.of_kept hk1
    have hpt := piPt_of (n := nvOf m0) (hmp1.mono (by omega)) h0w h1w hz
    -- the memory
    have hX : ∀ a, (((B m0).toNat + 16 ≤ a.toNat ∧ a.toNat < (B m0).toNat + 24) ∨
        ((B m0).toNat + 112 ≤ a.toNat ∧ a.toNat < (B m0).toNat + 128) ∨
        InRange (word st.data.dmem (B m0 + BitVec.ofNat 64 104)) 16 a) →
        ((B m0).toNat + 16 ≤ a.toNat ∧ a.toNat < (B m0).toNat + 128 ∧
          (a.toNat < (B m0).toNat + 24 ∨ (B m0).toNat + 112 ≤ a.toNat)) ∨
        (m0.dmem.get? a = none ∧ InRange (word st.data.dmem (B m0 + BitVec.ofNat 64 104))
          ((word st.data.dmem (B m0 + BitVec.ofNat 64 96)).toNat * 16) a) := fun a h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
      · exact .inl ⟨h1, by omega, .inl h2⟩
      · exact .inl ⟨by omega, h2, .inr h1⟩
      · obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange h
        refine .inr ⟨by rw [e]; exact hA.fr0 j (by omega), ?_⟩
        rw [e]
        unfold InRange
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        omega
    have hfm : ∀ a, (B m0).toNat ≤ a.toNat → a.toNat < (B m0).toNat + 192 → (m0.dmem.get? a).isSome :=
      fun a h1 h2 => by
        have e : a = B m0 + BitVec.ofNat 64 (a.toNat - (B m0).toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_ofNat _ _ (by omega)]
          omega
        rw [e]
        exact fM _ (by omega)
    have hM1 : Mem m0 ps st1.data.dmem := by
      refine mem_frame hM hk hk1 hfw (fun a _ => hlv a) (fun a hx => ?_) (fun a hx hin => ?_) (fun a hx hin => ?_)
        (fun a hx c hc hn hin => ?_)
      · rcases hX a hx with ⟨h1, h2, -⟩ | ⟨h0', -⟩
        · refine .inl ?_
          rw [inRange_iff (by omega_only [w0])]
          omega_only [h1, h2, hB, hW, h0]
        · exact .inr (.inr h0')
      · have ehv : (hv m0).toNat = (B m0).toNat + 24 := toNat_add_ofNat _ _ (by omega)
        rw [inRange_iff (by omega), ehv] at hin
        rcases hX a hx with ⟨h1, h2, h3⟩ | ⟨h0', -⟩
        · omega
        · have := hfm a (by omega) (by omega)
          rw [h0'] at this
          exact absurd this (by decide)
      · rcases hX a hx with ⟨h1, h2, -⟩ | ⟨-, hp'⟩
        · have := hfm a (by omega) (by omega)
          rw [old_none hM.ok hin] at this
          exact absurd this (by decide)
        · unfold blkAt at hin
          split at hin
          · unfold InRange at hin; omega
          · rename_i hz0
            obtain ⟨-, -, -, o4, -, -⟩ := hM.ok.vec.own hz0
            obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange hin
            exact not_inRange_of_apart (hA.av hz0).symm o4 hA.nw hj (by rw [← e]; exact hp')
      · obtain ⟨f0, -, fN', -⟩ := (hM.ok.cps c hc).2 hn
        rcases hX a hx with ⟨h1, h2, -⟩ | ⟨-, hp'⟩
        · obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange hin
          have := hfm a (by omega) (by omega)
          rw [e, f0 j hj] at this
          exact absurd this (by decide)
        · obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange hin
          exact not_inRange_of_apart (hcp c hc hn).symm fN' hA.nw hj (by rw [← e]; exact hp')
    refine .done _ ⟨hpc1, (hm1.regs .rsp _ a5).trans (eval_ptr rfl 8), hm1.regs .rbp _ a2,
      (hm1.regs .r12 _ a3).trans ((hl 112 (by decide)).trans hA.len), (hm1.regs .r13 _ a4).trans (eval_ptr rfl 24),
      (reg_all hm1 a6 (q := .r14) (by simp)).trans hA.r14, (reg_all hm1 a6 (q := .r15) (by simp)).trans hA.r15,
      by decide, CallFrame.walk hA.cf hm1 hwf a9 (r := 0) rfl (by simp [wordsAvoid, wsC]) fun q hq hne b sz' hb => ?_,
      fun q hq => ?_, ?_, ⟨ps, by rw [hps]; simp [piL], hM1, ?_⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact absurd rfl hne
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact hpf
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · rfl
      · rw [hnf 104 (by decide) (by decide), hrb]
      · exact hWs0 (112, (Sym.lit 0).eval (E83 m0 st.data)) (List.mem_map.mpr ⟨(112, .lit 0), by decide, rfl⟩)
      · exact hWs0 (120, (Sym.lit 1).eval (E83 m0 st.data)) (List.mem_map.mpr ⟨(120, .lit 1), by decide, rfl⟩)
    · rw [hrb, hcw]
      exact ⟨hcap, hcapOk, hA.nz, hA.fr0, hmp1, hA.nw, hA.g, by rw [hlv]; exact hA.lv, hpt,
        fun hz0 => by rw [hcapE, hptrE] at *; exact hA.av hz0⟩
    · rw [hrb, hcw]
      exact hcp

end

end X86.Pilot.SweepFC
