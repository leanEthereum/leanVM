module

public import X86.Pilot.WitPHCat
public import X86.Pilot.WitPHBytes
public import X86.Pilot.WitPHEqt

/-!
# `Witness::prove`'s head: back from `concat`

`catCall`: `concat` by its contract from a call site; the continuation gets the frame (`CX m o 24 (stack + 136)`),
the registry at data bytes, the caller's words and registers, the Post. `catVec`: of two slices, the result's slot
holds their elements concatenated, its block the call's and not data memory at the call.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt vecE)
open X86.Pilot.WitPChal (G geo stackPart stack_in bd_stk bd_gone none_of_kept)

@[expose] public section

theorem concat_two (d : DataMem) (s : BitVec 64) :
    Concat.concat d s 2 = Concat.sliceBytes d s 0 ++ Concat.sliceBytes d s 1 := by
  rw [show (2 : Nat) = 0 + 1 + 1 from rfl, Concat.concat_succ, Concat.concat_succ]
  simp [Concat.concat]

section
variable [XHostV] [AllocModel]

/-- **`concat` from a call site**, by its contract. -/
theorem catCall {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K)
    (hcat : Spec (Labels.label catL) Concat.Pre Concat.Post) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (bd : Body K m st) {L : Nat} (h : CS m L st st1) {o : Nat} (ho1 : 32 ≤ o)
    (ho2 : o + 24 ≤ 87936) (hdi : Concat.outOf st1.data = G m + BitVec.ofNat 64 o) (hP : Concat.Pre st1.data)
    {env : Env} {i : Nat} (hpc1 : Stop.Ok env k st1 (.call catL i)) {Q : MachineState → Prop}
    (cont : ∀ st2, st2.pc = Host.addrOf (k + i) → rspOf st2.data = rspOf st1.data + 8#64 →
      SameOutside st1.data.dmem st2.data.dmem (CX m o 24 (stack + 136) st1.data) →
      Kept st1.data.dmem st2.data.dmem →
      (∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q) →
      CallFrame st.data (PB m) (svWs m) st2.data →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) →
      Concat.Post st1.data st2.data → Eventually stepX Q st2) :
    Eventually stepX Q st1 := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hsp := h.sp
  have e24 : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have eW : (W 96 st1.data).toNat = (G m).toNat + 24 - (stack + 96) := by
    unfold W; rw [hsp, toNat_below (by rw [e24]; omega), e24]
  have eZ : (Concat.Zc st1.data).toNat = (G m).toNat + 24 - 136 := by
    unfold Concat.Zc; rw [hsp, toNat_below (by rw [e24]; omega), e24]
  have eX := cx_w hK hpre (w := stack + 136) (by omega)
  have hX : ∀ d', Concat.Post st1.data d' → ∀ q, (InRange (Concat.outOf st1.data) 24 q ∨
      Concat.Out st1.data (Concat.blk st1.data d') q) → CX m o 24 (stack + 136) st1.data q := fun d' hq q hc => by
    rcases hc with h' | h' | h' | h' | h'
    · rw [hdi] at h'; exact .inl h'
    · by_cases hT : Concat.T st1.data = 0
      · rw [hT] at h'; exact (inRange_zero h').elim
      · obtain ⟨-, -, hF, -⟩ := hq.2.2.1.nz hT
        exact .inr (.inl (fresh_none hF h'))
    · exact .inr (.inr (.inl h'))
    · refine .inr (.inr (.inr ?_))
      rw [inRange_iff (by rw [eW]; omega), eW] at h'
      rw [inRange_iff (by rw [eX]; omega), eX]
      omega
    · refine .inr (.inr (.inr ?_))
      rw [inRange_iff (by rw [eZ]; omega), eZ] at h'
      rw [inRange_iff (by rw [eX]; omega), eX]
      omega
  refine CallFrame.step (hcCf hK hpre bd h) hpc1 hcat hP (X := CX m o 24 (stack + 136) st1.data)
    (fun d' hq => ⟨hq.2.2.2.2.1.mono (hX d' hq), hq.2.2.2.2.2⟩) (hcWs hK hpre bd h ⟨ho1, ho2, by omega⟩)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => cont st2 hpc2 hsp2 (hq.2.2.2.2.1.mono (hX st2.data hq)) hq.2.2.2.2.2.2.1 ?_
      hcf2 hcs2 hq
  intro q hq1
  by_cases hT : Concat.T st1.data = 0
  · exact (hq.2.2.1.z hT).2 q
  · obtain ⟨-, -, hF, -, hA⟩ := hq.2.2.1.nz hT
    refine hA q fun he => ?_
    rw [he, fresh_none hF (q := Concat.blk st1.data st2.data)
      (by have := inRange_add (i := 0) hF.1 (by omega); rwa [BitVec.add_zero] at this)] at hq1
    exact absurd hq1 (by decide)

/-- **Two slices concatenated**: the slot holds their elements, its block the call's, not data memory at the
call. -/
theorem catVec {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) {L : Nat} (h : CS m L st st1) {o : Nat} (ho1 : 32 ≤ o)
    (ho2 : o + 24 ≤ 87936) (hdi : Concat.outOf st1.data = G m + BitVec.ofNat 64 o) (hdx : Concat.nOf st1.data = 2)
    (hT : Concat.T st1.data ≠ 0) (htot : 16 * Concat.T st1.data ≤ 9223372036854775800)
    (hsl : ∀ i < 2, Mapped st1.data.dmem (Concat.ptrAt st1.data.dmem (Concat.srcOf st1.data) i)
      (16 * Concat.lenAt st1.data.dmem (Concat.srcOf st1.data) i))
    (hq : Concat.Post st1.data st2.data) :
    OwnV m st2.data.dmem (G m + BitVec.ofNat 64 o)
      (esAt st1.data.dmem (Concat.ptrAt st1.data.dmem (Concat.srcOf st1.data) 0)
          (Concat.lenAt st1.data.dmem (Concat.srcOf st1.data) 0) ++
        esAt st1.data.dmem (Concat.ptrAt st1.data.dmem (Concat.srcOf st1.data) 1)
          (Concat.lenAt st1.data.dmem (Concat.srcOf st1.data) 1)) ∧
    (∀ i < capAt st2.data.dmem (G m + BitVec.ofNat 64 o) * 16,
      st1.data.dmem.get? (ptrAt st2.data.dmem (G m + BitVec.ofNat 64 o) + BitVec.ofNat 64 i) = none) := by
  obtain ⟨hw0, hw16, hb, hby, -, -⟩ := hq
  obtain ⟨hne, -, hF, hAd⟩ := hb.nz hT
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have eo : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := toNat_add_ofNat _ _ (by omega)
  obtain ⟨oM, oN, -⟩ := bd_stk hpre (by omega) bd (b := G m + BitVec.ofNat 64 o) (n := 24)
    (by rw [eo]; omega) (by rw [eo]; omega)
  rw [hdi] at hw0 hw16
  have hTe : Concat.T st1.data = Concat.lenAt st1.data.dmem (Concat.srcOf st1.data) 0 +
      Concat.lenAt st1.data.dmem (Concat.srcOf st1.data) 1 := by
    unfold Concat.T; rw [hdx]; simp [Concat.pre]
  have hcap : capAt st2.data.dmem (G m + BitVec.ofNat 64 o) = Concat.T st1.data := by
    unfold capAt; rw [hw0, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hlen : lenAt st2.data.dmem (G m + BitVec.ofNat 64 o) = Concat.T st1.data := by
    unfold lenAt; rw [hw16, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hp : ptrAt st2.data.dmem (G m + BitVec.ofNat 64 o) = Concat.blk st1.data st2.data := by
    unfold ptrAt Concat.blk; rw [hdi]
  have hfr : ∀ i < capAt st2.data.dmem (G m + BitVec.ofNat 64 o) * 16,
      st1.data.dmem.get? (ptrAt st2.data.dmem (G m + BitVec.ofNat 64 o) + BitVec.ofNat 64 i) = none := by
    intro i hi
    rw [hcap] at hi
    rw [hp]
    exact hF.2.1 i (by omega)
  refine ⟨⟨⟨by rw [hlen, hcap]; exact Nat.le_refl _, by rw [hcap]; omega, fun _ => ?_⟩, ?_, fun _ i hi => ?_⟩, hfr⟩
  · rw [hp, hcap, Nat.mul_comm]
    refine ⟨hne, hAd.1, hF.2.2.1, hF.1, hF.2.2.2, apart_fresh hF.2.1 (oM.of_kept h.k1) oN (by omega) (by decide)⟩
  · unfold vecE
    rw [hp, hlen, hTe, esAt_append]
    have hby' := hby
    rw [hdx, concat_two] at hby'
    rw [hTe, Nat.mul_add, Concat.bytesOf_append] at hby'
    obtain ⟨b0, b1⟩ := List.append_inj hby' (by simp [bytesOf, Concat.sliceBytes])
    unfold Concat.sliceBytes at b0 b1
    have hM : Mapped st2.data.dmem (Concat.blk st1.data st2.data) (16 * Concat.T st1.data) := hF.2.2.1
    rw [hTe] at hM
    have hM1 : Mapped st2.data.dmem (Concat.blk st1.data st2.data +
        BitVec.ofNat 64 (16 * Concat.lenAt st1.data.dmem (Concat.srcOf st1.data) 0))
        (16 * Concat.lenAt st1.data.dmem (Concat.srcOf st1.data) 1) := fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hM _ (by omega)
    rw [esAt_bytes b0 (hM.mono (by omega)) (hsl 0 (by decide)), esAt_bytes b1 hM1 (hsl 1 (by decide))]
  · rw [hcap] at hi
    exact bd_gone bd (none_of_kept h.k1 (hfr i (by rw [hcap]; exact hi)))

end

end

end X86.Pilot.WitPHead
