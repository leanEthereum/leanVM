module

public import X86.Pilot.SweepFCPushVec
public import X86.Code.F.Cpu_push_claim_48e1f77e

/-!
# `cpu::finish_claims`: a call of `push_claim`

`pushStep`: at a walk's call leaf of `push_claim` from the frame's base, the callee's contract (`specQ`'s `PostQ`)
applied, the frame's words carried, `Mem` with the claim `ceOf m0 d1` and its copy appended (`pushMem`).
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ColKappa

@[expose] public section

/-- `push_claim`'s label. -/
def pcL : Label := X86.Code.F.Cpu_push_claim_48e1f77e.sym

variable [AllocModel] [XHostV]

/-- A byte of the frame from offset 8, outside the header, is not in `Zp`. -/
theorem frameZ {m0 : MachineData} (hpre : Pre m0) {ps : List (CE × BitVec 64)} {d : DataMem}
    (hk : Kept m0.dmem d) (hM : Mem m0 ps d) {o : Nat} (h1 : 8 ≤ o) (h2 : o < 192) (h3 : o < 24 ∨ 48 ≤ o) :
    ¬Zp m0 d (B m0 + BitVec.ofNat 64 o) := by
  obtain ⟨hW, hB, h0, w0, wG, b0⟩ := geo hpre
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre
  have fN' := fN
  unfold NoWrap at fN'
  have e : (B m0 + BitVec.ofNat 64 o).toNat = (B m0).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hv1 : (hv m0).toNat = (B m0).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have hd : (m0.dmem.get? (B m0 + BitVec.ofNat 64 o)).isSome := fM o h2
  intro h
  rcases h with h | h | h | h | h
  · rw [inRange_iff (by omega), e, hv1] at h
    omega
  · rw [inRange_iff (by omega_only [w0]), e] at h
    omega_only [h, hB, hW, h0]
  · rw [inRange_iff b0, e] at h
    unfold Apart at fG
    omega
  · have := hk _ hd
    rw [h] at this
    exact absurd this (by decide)
  · rw [old_none hM.ok h] at hd
    exact absurd hd (by decide)

omit [AllocModel] [XHostV] in
theorem wsC_off (m0 : MachineData) : ∀ p ∈ wsC m0, 48 ≤ p.1 ∧ p.1 ≤ 176 := by
  intro p hp
  have hm : p.1 ∈ [48, 56, 64, 128, 136, 144, 152, 160, 168, 176] := by
    rw [show [48, 56, 64, 128, 136, 144, 152, 160, 168, 176] = (wsC m0).map Prod.fst from rfl]
    exact List.mem_map_of_mem hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  omega

/-- **A call of `push_claim`** from the frame's base: its contract, then the continuation with the claim appended. -/
theorem pushStep {k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m0 : MachineData}
    (hspec : Spec (Labels.label pcL) PushClaim.Pre PostQ) (hpre : Pre m0) {ps : List (CE × BitVec 64)}
    (hcf : CallFrame m0 (B m0) (wsC m0) st.data) (hM : Mem m0 ps st.data.dmem)
    (hpc : Stop.Ok env k st (.call pcL i)) (hsp : rspOf st.data = B m0) (hdi : reg st.data .rdi = hv m0)
    (hsi : reg st.data .rsi = plOf m0) (hdx : reg st.data .rdx = plW m0) (hlen : ps.length ≤ 2 ^ 41)
    (hinb : PushClaim.slotOf (reg st.data .rcx) = none → (reg st.data .rcx).toNat < plenOf m0)
    (hptM : Mapped st.data.dmem (reg st.data .r8) (16 * (reg st.data .r9).toNat))
    (hptN : NoWrap (reg st.data .r8) (16 * (reg st.data .r9).toNat))
    (hptW : Apart (reg st.data .r8) (16 * (reg st.data .r9).toNat) (W0 m0) (stack + 488))
    (hptG : Apart (reg st.data .r8) (16 * (reg st.data .r9).toNat) base size)
    (hn16 : 16 * (reg st.data .r9).toNat < 2 ^ 63)
    (cont : ∀ st' q, st'.pc = Host.addrOf (k + i) → rspOf st'.data = B m0 + 8#64 →
      CallFrame m0 (B m0) (wsC m0) st'.data → Mem m0 (ps ++ [(ceOf m0 st.data, q)]) st'.data.dmem →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      SameOutside st.data.dmem st'.data.dmem (Zp m0 st.data.dmem) →
      (∀ a, (st.data.dmem.get? a).isSome →
        ¬InRange (ptrAt st.data.dmem (hv m0)) (blkAt st.data.dmem (hv m0) 32) a →
        (st'.data.dmem.get? a).isSome ∧ live st'.data.dmem a = live st.data.dmem a) →
      (∀ a, InRange (ptrAt st'.data.dmem (hv m0)) (capAt st'.data.dmem (hv m0) * 32) a →
        ¬InRange (ptrAt st.data.dmem (hv m0)) (blkAt st.data.dmem (hv m0) 32) a → st.data.dmem.get? a = none) →
      ((reg st.data .r9).toNat ≠ 0 → ∀ i < 16 * (reg st.data .r9).toNat,
        st.data.dmem.get? (q + BitVec.ofNat 64 i) = none) →
      Eventually (stepX) R st') : Eventually (stepX) R st := by
  have hP := pushPre hpre hcf hM hsp hdi hsi hdx hlen hinb hptM hptN hptW hptG hn16
  refine CallFrame.free hcf hpc hspec hP (X := Zp m0 st.data.dmem)
    (Rf := InRange (ptrAt st.data.dmem (hv m0)) (blkAt st.data.dmem (hv m0) 32)) (fun d' hq => ?_)
    (fun p hp j hj => ?_) (fun st' hpc' hsp' hq hcfo hcs => ?_)
  · obtain ⟨q, -, hZ, hsv, -⟩ := pushMem hpre hcf.kept hM hdi hsi hsp hinb hq
    exact ⟨hZ, hsv⟩
  · obtain ⟨p1, p2⟩ := wsC_off m0 p hp
    have := frameZ hpre hcf.kept hM (o := p.1 + j) (by omega) (by omega) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · obtain ⟨q, hM', hZ, hsv, hlv, hnb, hqf⟩ := pushMem hpre hcf.kept hM hdi hsi hsp hinb hq
    refine cont st' q hpc' (by rw [hsp', hsp]) ⟨hcfo.words, hcfo.df, fun a ha => hcfo.kept a (fun ho => ?_) ha⟩
      hM' hcs hZ (fun a ha ho => ⟨hsv.2.1 a ho ha, hlv a ha ho⟩) (fun a ha ho => ?_) hqf
    · rw [old_none hM.ok ho] at ha
      exact absurd ha (by decide)
    obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange ha
    rw [e] at ho ⊢
    exact hnb j hj ho

end

end X86.Pilot.SweepFC
