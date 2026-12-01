module

public import X86.Pilot.SweepFCNext
public import X86.Pilot.SweepFCFrame
public import X86.Pilot.FromElemLv

/-!
# `cpu::finish_claims`: `vec![F128::ZERO; n_vars]`

`feCall`: from the call of `from_elem` (`AtFE`), its contract (`FromElemF128.PostLv`: the registry kept at data memory
but the new buffer), to `At83`: the vector `pi` in the frame at 96, `n_vars` zeros in a fresh block apart from the
claims' block and copies.
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ColKappa

@[expose] public section

variable [AllocModel] [XHostV]

/-- Back from `from_elem`: `pi`'s capacity `cw`, its block `p` (at 96 and 104 in the frame), `n_vars` zeros. -/
structure At83 (k : Nat) (m0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 83)
  rsp : rspOf st.data = B m0 + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = B m0 + BitVec.ofNat 64 96
  r14 : reg st.data .r14 = plOf m0
  r15 : reg st.data .r15 = plW m0
  cf : CallFrame m0 (B m0) (wsC m0) st.data
  len : word st.data.dmem (B m0 + BitVec.ofNat 64 112) = nvW m0
  cap : nvOf m0 ≤ (word st.data.dmem (B m0 + BitVec.ofNat 64 96)).toNat
  capOk : (word st.data.dmem (B m0 + BitVec.ofNat 64 96)).toNat * 16 < 2 ^ 63
  nz : word st.data.dmem (B m0 + BitVec.ofNat 64 104) ≠ 0
  fr0 : ∀ i < (word st.data.dmem (B m0 + BitVec.ofNat 64 96)).toNat * 16,
    m0.dmem.get? (word st.data.dmem (B m0 + BitVec.ofNat 64 104) + BitVec.ofNat 64 i) = none
  mp : Mapped st.data.dmem (word st.data.dmem (B m0 + BitVec.ofNat 64 104))
    ((word st.data.dmem (B m0 + BitVec.ofNat 64 96)).toNat * 16)
  nw : NoWrap (word st.data.dmem (B m0 + BitVec.ofNat 64 104))
    ((word st.data.dmem (B m0 + BitVec.ofNat 64 96)).toNat * 16)
  g : Apart (word st.data.dmem (B m0 + BitVec.ofNat 64 104))
    ((word st.data.dmem (B m0 + BitVec.ofNat 64 96)).toNat * 16) base size
  lv : live st.data.dmem (word st.data.dmem (B m0 + BitVec.ofNat 64 104)) =
    some ((word st.data.dmem (B m0 + BitVec.ofNat 64 96)).toNat * 16)
  zero : ∀ t < nvOf m0, word st.data.dmem (word st.data.dmem (B m0 + BitVec.ofNat 64 104) +
    BitVec.ofNat 64 (16 * t)) = 0 ∧ word st.data.dmem (word st.data.dmem (B m0 + BitVec.ofNat 64 104) +
    BitVec.ofNat 64 (16 * t + 8)) = 0
  av : capAt st.data.dmem (hv m0) ≠ 0 → Apart (word st.data.dmem (B m0 + BitVec.ofNat 64 104))
    ((word st.data.dmem (B m0 + BitVec.ofNat 64 96)).toNat * 16) (ptrAt st.data.dmem (hv m0))
    (capAt st.data.dmem (hv m0) * 32)
  mem : ∃ ps : List (CE × BitVec 64), ps.map Prod.fst = busL m0 (bnOf m0) ++ tabL m0 6 ∧ Mem m0 ps st.data.dmem ∧
    ∀ c ∈ ps, c.1.n ≠ 0 → Apart (word st.data.dmem (B m0 + BitVec.ofNat 64 104))
      ((word st.data.dmem (B m0 + BitVec.ofNat 64 96)).toNat * 16) c.2 (16 * c.1.n)

omit [XHostV] in
/-- Writes in the entry's data memory, the registry, or bytes that were not data memory miss the block and the
copies. -/
theorem miss_of {m0 : MachineData} {ps : List (CE × BitVec 64)} {d : DataMem} (hM : Mem m0 ps d)
    {X : BitVec 64 → Prop} (hX : ∀ a, X a → (m0.dmem.get? a).isSome ∨ InRange base size a ∨ d.get? a = none) :
    (∀ a, X a → ¬InRange (ptrAt d (hv m0)) (blkAt d (hv m0) 32) a) ∧
      (∀ a, X a → ∀ c ∈ ps, c.1.n ≠ 0 → ¬InRange c.2 (16 * c.1.n) a) := by
  have hb0 := base_nw (self := ‹AllocModel›)
  refine ⟨fun a hx hin => ?_, fun a hx c hc hn hin => ?_⟩
  · unfold blkAt at hin
    split at hin
    · unfold InRange at hin; omega
    · rename_i hz
      obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hM.ok.vec.own hz
      obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange hin
      rcases hX a hx with h | h | h
      · rw [e, hM.ok.blk hz j hj] at h; exact absurd h (by decide)
      · exact not_inRange_of_apart o5 o4 hb0 hj (by rw [← e]; exact h)
      · have := o3 j hj; rw [← e, h] at this; exact absurd this (by decide)
  · obtain ⟨f0, fM, fN, fG, -⟩ := (hM.ok.cps c hc).2 hn
    obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange hin
    rcases hX a hx with h | h | h
    · rw [e, f0 j hj] at h; exact absurd h (by decide)
    · exact not_inRange_of_apart fG fN hb0 hj (by rw [← e]; exact h)
    · have := fM j hj; rw [← e, h] at this; exact absurd this (by decide)

/-- `from_elem`'s precondition at its call. -/
theorem fePre {k : Nat} {m0 : MachineData} (hpre : Pre m0) {st : MachineState} (hA : AtFE k m0 st) :
    FromElemF128.Pre st.data ∧ FromElemF128.W st.data = W0 m0 := by
  obtain ⟨hW, hB, h0, w0, wG, b0⟩ := geo hpre
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre
  have hk := hA.cf.kept
  have hsp := hA.rsp
  have hal := hpre.al
  have eW : FromElemF128.W st.data = W0 m0 := by
    apply BitVec.eq_of_toNat_eq
    unfold FromElemF128.W
    rw [hsp, toNat_below (by rw [hB]; omega_only [h0]), hB, hW]
    omega_only [h0]
  have eO : FromElemF128.outOf st.data = B m0 + BitVec.ofNat 64 96 := hA.rdi
  have fN' := fN
  unfold NoWrap at fN'
  have fG' := fG
  unfold Apart at fG'
  have eo : (B m0 + BitVec.ofNat 64 96).toNat = (B m0).toNat + 96 := toNat_add_ofNat _ _ (by omega)
  have hwin := win_part hpre hk (b := W0 m0) (n := stack + 304) (Nat.le_refl _) (by omega_only [w0])
  refine ⟨{ sp := by rw [hsp, hB]; omega_only [h0]
            al := by rw [hsp, hB]; omega_only [hal, h0]
            wMap := by rw [eW]; exact hwin.1
            wNw := by rw [eW]; exact hwin.2.1
            wG := by rw [eW]; exact hwin.2.2
            oMap := by rw [eO]; exact (fM.of_kept hk).shift (by decide)
            oNw := by rw [eO]; exact fN.shift (by decide) (by decide)
            oW := by rw [eO, eW]; unfold Apart; rw [eo]; omega_only [hB, hW, h0]
            oG := by rw [eO]; unfold Apart; rw [eo]; omega_only [fG']
            n16 := by
              unfold FromElemF128.nOf
              rw [show reg st.data .rsi = _ from hA.rsi]
              exact hpre.nv16
            df := hA.cf.df.trans hpre.df }, eW⟩

/-- `from_elem`'s frame as its caller sees it: `pi` in the frame, the registry, the stack below the frame, bytes that
were not data memory. -/
def FX (m0 : MachineData) (d : DataMem) (a : BitVec 64) : Prop :=
  InRange (B m0 + BitVec.ofNat 64 96) 24 a ∨ InRange base size a ∨ InRange (W0 m0) (stack + 296) a ∨ d.get? a = none

/-- `FX`'s facts: in `Y`, outside the header, the entry's data memory or the registry or not data memory. -/
theorem fx_facts {m0 : MachineData} (hpre : Pre m0) {d : DataMem} (hk : Kept m0.dmem d) {a : BitVec 64}
    (h : FX m0 d a) : Y m0 a ∧ ¬InRange (hv m0) 24 a ∧
      ((m0.dmem.get? a).isSome ∨ InRange base size a ∨ d.get? a = none) := by
  obtain ⟨hW, hB, h0, w0, wG, b0⟩ := geo hpre
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre
  have fN' := fN
  unfold NoWrap at fN'
  have fG' := fG
  unfold Apart at fG'
  have hwN := hpre.wN
  unfold NoWrap at hwN
  have eo : (B m0 + BitVec.ofNat 64 96).toNat = (B m0).toNat + 96 := toNat_add_ofNat _ _ (by omega)
  have ehv : (hv m0).toNat = (B m0).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have hm : ∀ a, (B m0).toNat ≤ a.toNat → a.toNat < (B m0).toNat + 192 → (m0.dmem.get? a).isSome := fun a h1 h2 => by
    have e : a = B m0 + BitVec.ofNat 64 (a.toNat - (B m0).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    rw [e]
    exact fM _ (by omega)
  have hmw : ∀ a, (W0 m0).toNat ≤ a.toNat → a.toNat < (W0 m0).toNat + (stack + 488) →
      (m0.dmem.get? a).isSome := fun a h1 h2 => by
    have e : a = W0 m0 + BitVec.ofNat 64 (a.toNat - (W0 m0).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    rw [e]
    exact hpre.wM _ (by omega)
  rcases h with h | h | h | h
  · rw [inRange_iff (by omega), eo] at h
    refine ⟨.inl ?_, fun hx => ?_, .inl (hm a (by omega) (by omega))⟩
    · rw [inRange_iff (by omega_only [w0])]
      omega_only [h, hB, hW, h0]
    · rw [inRange_iff (by omega), ehv] at hx
      omega
  · refine ⟨.inr (.inl h), fun hx => ?_, .inr (.inl h)⟩
    rw [inRange_iff b0] at h
    rw [inRange_iff (by omega), ehv] at hx
    omega
  · rw [inRange_iff (by omega_only [w0])] at h
    refine ⟨.inl ?_, fun hx => ?_, .inl (hmw a (by omega_only [h]) (by omega_only [h]))⟩
    · rw [inRange_iff (by omega_only [w0])]
      omega_only [h]
    · rw [inRange_iff (by omega), ehv] at hx
      omega_only [h, hx, hB, hW, h0]
  · refine ⟨.inr (.inr ?_), fun hx => ?_, .inr (.inr h)⟩
    · cases hx : m0.dmem.get? a with
      | none => rfl
      | some x =>
        have := hk a (by rw [hx]; rfl)
        rw [h] at this
        exact absurd this (by decide)
    · rw [inRange_iff (by omega), ehv] at hx
      have := hk a (hm a (by omega) (by omega))
      rw [h] at this
      exact absurd this (by decide)

/-- **The call of `from_elem`**: to `At83`. -/
theorem feCall {k : Nat} (hfe : Spec (Labels.label feL) FromElemF128.Pre FromElemF128.PostLv) {m0 : MachineData}
    (hpre : Pre m0) {st : MachineState} (hA : AtFE k m0 st) : Eventually (stepX) (At83 k m0) st := by
  obtain ⟨hW, hB, h0, w0, wG, b0⟩ := geo hpre
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre
  obtain ⟨hP, eW⟩ := fePre hpre hA
  have eO : FromElemF128.outOf st.data = B m0 + BitVec.ofNat 64 96 := hA.rdi
  have hk := hA.cf.kept
  have fN' := fN
  unfold NoWrap at fN'
  have hX : ∀ p ∈ wsC m0, ∀ j < 8, ¬FX m0 st.data.dmem (B m0 + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
    intro p hp j hj hx
    obtain ⟨p1, p2⟩ := wsC_off m0 p hp
    have hm : p.1 ∈ [48, 56, 64, 128, 136, 144, 152, 160, 168, 176] := by
      rw [show [48, 56, 64, 128, 136, 144, 152, 160, 168, 176] = (wsC m0).map Prod.fst from rfl]
      exact List.mem_map_of_mem hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    have e : B m0 + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j = B m0 + BitVec.ofNat 64 (p.1 + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e] at hx
    have ea : (B m0 + BitVec.ofNat 64 (p.1 + j)).toNat = (B m0).toNat + (p.1 + j) := toNat_add_ofNat _ _ (by omega)
    have eo : (B m0 + BitVec.ofNat 64 96).toNat = (B m0).toNat + 96 := toNat_add_ofNat _ _ (by omega)
    have fG' := fG
    unfold Apart at fG'
    rcases hx with h | h | h | h
    · rw [inRange_iff (by omega), ea, eo] at h
      omega
    · rw [inRange_iff b0, ea] at h
      omega
    · rw [inRange_iff (by omega_only [w0]), ea] at h
      omega_only [h, hB, hW, h0]
    · have := hk _ (fM (p.1 + j) (by omega))
      rw [h] at this
      exact absurd this (by decide)
  obtain ⟨ps, hps, hM⟩ := hA.mem
  refine CallFrame.step hA.cf (env := Env.ofMachine st.data [] (fun _ => 0) 0) (k := k) (i := 83) ⟨hA.pc, hA.ret⟩ hfe
    hP (X := FX m0 st.data.dmem) (fun d' hq => ⟨?_, hq.1.2.2.2.2.2.2.2⟩) hX fun st2 hpc2 hsp2 hq hcf2 hcs => ?_
  · have h := hq.1.2.2.2.2.2.2.1
    rw [eO, eW] at h
    exact h
  obtain ⟨⟨hlen, hcap, hcapOk, hown, hel, -, hfr, hsv⟩, hlvL⟩ := hq
  rw [eO, eW] at hfr
  have hn : FromElemF128.nOf st.data = nvOf m0 := by
    unfold FromElemF128.nOf nvOf
    rw [show reg st.data .rsi = _ from hA.rsi]
  have ecap : FromElemF128.capO st.data st2.data = (word st2.data.dmem (B m0 + BitVec.ofNat 64 96)).toNat := by
    unfold FromElemF128.capO ExtKit.capW
    rw [eO]
  have eptr : FromElemF128.ptrO st.data st2.data = word st2.data.dmem (B m0 + BitVec.ofNat 64 104) := by
    unfold FromElemF128.ptrO ExtKit.ptrW
    rw [eO, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hn, ecap] at hcap
  rw [ecap] at hcapOk
  have nv1 := hpre.nv1
  have hc0 : FromElemF128.capO st.data st2.data ≠ 0 := by rw [ecap]; omega
  obtain ⟨pnz, hF, hlp⟩ := hown hc0
  rw [eptr] at pnz
  rw [eptr, ecap] at hF hlp
  rw [hn, eptr] at hel
  have hnp : ∀ a, (st.data.dmem.get? a).isSome → a ≠ word st2.data.dmem (B m0 + BitVec.ofNat 64 104) :=
    fun a ha he => by
      have := hF.2.1 0 (by omega)
      rw [BitVec.add_zero, ← he] at this
      rw [this] at ha
      exact absurd ha (by decide)
  have hlv : ∀ a, (st.data.dmem.get? a).isSome → live st2.data.dmem a = live st.data.dmem a := fun a ha =>
    hlvL a (fun _ => by rw [eptr]; exact hnp a ha) ha
  obtain ⟨hmb, hmc⟩ := miss_of hM fun a hx => (fx_facts hpre hk hx).2.2
  have hM2 := mem_frame hM hk hsv.2.1 hfr hlv (fun a hx => (fx_facts hpre hk hx).1)
    (fun a hx => (fx_facts hpre hk hx).2.1) hmb hmc
  have hhd : ∀ o, o + 8 ≤ 24 → word st2.data.dmem (hv m0 + BitVec.ofNat 64 o) =
      word st.data.dmem (hv m0 + BitVec.ofNat 64 o) := fun o ho => hfr.word fun i hi hx =>
    (fx_facts hpre hk hx).2.1 (by
      unfold InRange
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega)
  have hcapE : capAt st2.data.dmem (hv m0) = capAt st.data.dmem (hv m0) := by
    unfold capAt
    have := hhd 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this]
  have hptrE : ptrAt st2.data.dmem (hv m0) = ptrAt st.data.dmem (hv m0) := hhd 8 (by decide)
  have hcs' : ∀ r, calleeSaved r = true → reg st2.data r = reg st.data r := hcs
  refine .done _ ⟨hpc2, by rw [hsp2, hA.rsp], (hcs' .rbx rfl).trans hA.rbx, (hcs' .r14 rfl).trans hA.r14,
    (hcs' .r15 rfl).trans hA.r15, hcf2, ?_, hcap, hcapOk, pnz, fun i hi => ?_, hF.2.2.1, hF.1, hF.2.2.2, hlp,
    fun t ht => hel t ht, fun hz => ?_, ⟨ps, hps, hM2, fun c hc hcn => ?_⟩⟩
  · rw [show B m0 + BitVec.ofNat 64 112 = B m0 + BitVec.ofNat 64 96 + BitVec.ofNat 64 16 by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add], ← eO, hlen]
    exact hA.rsi
  · cases hx : m0.dmem.get? (word st2.data.dmem (B m0 + BitVec.ofNat 64 104) + BitVec.ofNat 64 i) with
    | none => rfl
    | some x =>
      have := hk _ (by rw [hx]; rfl)
      rw [hF.2.1 i hi] at this
      exact absurd this (by decide)
  · rw [hcapE] at hz ⊢
    rw [hptrE]
    obtain ⟨-, -, o3, o4, -, -⟩ := hM.ok.vec.own hz
    exact apart_none hF.2.1 hF.1 o3 (by omega) (by omega)
  · obtain ⟨-, fM', -⟩ := (hM.ok.cps c hc).2 hcn
    exact apart_none hF.2.1 hF.1 fM' (by omega) (by omega)

end

end X86.Pilot.SweepFC
