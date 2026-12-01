module

public import X86.Pilot.WitPGrK
public import X86.Pilot.GFrGrind

/-!
# `Witness::prove`'s grind at nonzero bits (segments 12 and 24): the precondition

At the grind's call (`At73`): the prover state as at the entry (`ps73`, `hdr73`), the windows below the call inside
the stack (`ap_stk`, `stk73`), and `grind`'s precondition with `grind_from`'s extras (`preN`): `dispatch`'s `D` bytes
within the callee's `KG`, the passing nonce, no registry entry off data memory, the tables from the image and the
precondition.
-/

namespace X86.Pilot.WitPChal

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' PsBytes psOf PSOk)
open X86.Pilot.StackOpenModel (Runs Mv)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- A range apart from the stack is apart from a part of it. -/
theorem ap_stk {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 32 ≤ K)
    {a b : BitVec 64} {n k : Nat} (ha : Apart a n (Stack K m).1 (Stack K m).2)
    (h1 : (rspOf m).toNat - (stack + 87976 + K) ≤ b.toNat) (h2 : b.toNat + k ≤ (rspOf m).toNat + 8) :
    Apart a n b k := by
  have gm := geo hpre hK
  have hs1 := gm.s1
  have hs2 := gm.s2
  unfold Apart at *
  rw [hs1, hs2] at ha
  omega

/-- The prover state's 280 bytes at the grind's call are the entry's. -/
theorem ps73 {C : Callees} {R : Rep C} {K k : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 32 ≤ K)
    {st : MachineState} (a : At73 k m st) : ∀ q, InRange (psP m) 280 q → st.data.dmem.get? q = m.dmem.get? q :=
  fun q hq => a73_same hpre hK a q (nb2 hpre.psS hpre.psN (stkR hpre hK).2.1 hq)

/-- The stream's header at the grind's call is the entry's. -/
theorem hdr73 {C : Callees} {R : Rep C} {K k : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 32 ≤ K)
    {st : MachineState} (a : At73 k m st) :
    ptrAt st.data.dmem (at' (psP m) 232) = ptrAt m.dmem (at' (psP m) 232) ∧
      capAt st.data.dmem (at' (psP m) 232) = capAt m.dmem (at' (psP m) 232) ∧
      lenAt st.data.dmem (at' (psP m) 232) = lenAt m.dmem (at' (psP m) 232) := by
  have h280 := ps73 hpre hK a
  have hw := StackOpenPs.word_in (a := psP m) (o := 232) (by decide) h280
  obtain ⟨hp, hl⟩ := StackOpenPs.hdr_in (a := psP m) (o := 232) (by decide) h280
  exact ⟨hp, by unfold capAt; rw [hw], hl⟩

/-- The prover state at the grind's call is the entry's. -/
theorem psd73 {C : Callees} {R : Rep C} {K k : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 32 ≤ K)
    {st : MachineState} (a : At73 k m st) : psOf st.data.dmem (psP m) = psOf m.dmem (psP m) :=
  StackOpenPs.psOf_congr fun q hq => a73_same hpre hK a q (hpre.psR q hq).2.1

omit [AllocModel] in
theorem v73 {k : Nat} {m : MachineData} {st : MachineState} (a : At73 k m st) :
    AddScalar.vOf st.data = at' (psP m) 232 := by
  unfold AddScalar.vOf AddScalar.selfOf; rw [a.rdi]

/-- A byte of the stream's block at the grind's call lies in the prover state's blocks at the entry. -/
theorem blk73 {C : Callees} {R : Rep C} {K k : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 32 ≤ K)
    {st : MachineState} (a : At73 k m st) {q : BitVec 64}
    (h : InRange (AddScalar.ptrM st.data) (AddScalar.capM st.data * 16) q) : PsBlocks m q := by
  obtain ⟨hp, hc, -⟩ := hdr73 hpre hK a
  unfold AddScalar.ptrM AddScalar.capM at h
  rw [v73 a, hp, hc, Nat.mul_comm] at h
  exact .inl h

/-- `grind`'s stacks below the call, as numbers. -/
theorem stk73 {C : Callees} {R : Rep C} {K k KG : Nat} {m : MachineData} (hpre : Pre C R K m) (hKG : KG + 64 ≤ K)
    {st : MachineState} (a : At73 k m st) :
    (rspOf st.data).toNat = (G m).toNat + 24 ∧
      (W (KG + 32) st.data).toNat = (G m).toNat + 24 - (stack + (KG + 32)) ∧
      (rspOf m).toNat - (stack + 87976 + K) ≤ (G m).toNat + 24 - (stack + (KG + 32)) ∧
      stack + (KG + 32) ≤ (G m).toNat + 24 ∧ (G m).toNat + 32 ≤ (rspOf m).toNat + 8 := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hr : (rspOf st.data).toNat = (G m).toNat + 24 := by rw [a.rsp, toNat_add_ofNat _ _ (by omega)]
  refine ⟨hr, ?_, by omega, by omega, by omega⟩
  unfold W
  rw [toNat_below (by omega), hr]

/-- **`grind`'s precondition with `grind_from`'s extras** at its call, the FS base the entry's: the single-thread
ambient state from the entry's (`Amb.frame`: the statics outside the stack, the registry kept). -/
theorem preN {C : Callees} {R : Rep C} {K k KG D : Nat} {m : MachineData} (hpre : Pre C R K m) (hKG : KG + 64 ≤ K)
    (hD : D + 3696 ≤ KG) {st : MachineState} (a : At73 k m st) (hfs : st.data.regs.fsBase = m.regs.fsBase)
    (hb : Prove2Model.grindBits ((shapeOf m).segLog + laneBits) = 1) : GrindN.Pre' KG D st.data := by
  have hK : 32 ≤ K := by omega
  obtain ⟨hr, hW, w1, w2, w3⟩ := stk73 hpre hKG a
  have hS := a73_same hpre hK a
  have hk : Kept m.dmem st.data.dmem := a.cf.kept
  have hsel : AddScalar.selfOf st.data = psP m := a.rdi
  have hv := v73 a
  obtain ⟨hpt, hcap, hln⟩ := hdr73 hpre hK a
  have h280 := ps73 hpre hK a
  obtain ⟨wM, wN, wG⟩ := stackPart hpre (b := W (KG + 32) st.data) (n := stack + (KG + 32) + 8) (by rw [hW]; omega)
    (by rw [hW]; omega)
  have wS : ∀ q, InRange (W (KG + 32) st.data) (stack + KG + 40) q → InRange (Stack K m).1 (Stack K m).2 q :=
    fun q h => stack_in hpre hK (by rw [hW]; omega) (by rw [hW]; omega) h
  have hbits : GrindN.bitsOf st.data = 1 := by unfold GrindN.bitsOf; rw [a.bits, hb]
  have htIn : GrindN.tIn st.data = (psOf m.dmem (psP m)).t := by
    unfold GrindN.tIn
    rw [hsel, ← StackOpenHead.psOf_t, psd73 hpre hK a]
  have w0 : word st.data.dmem (psP m) = word m.dmem (psP m) := by
    have := StackOpenPs.word_in (a := psP m) (o := 0) (by decide) h280
    simpa only [at', BitVec.add_zero] using this
  have bA : ∀ {b : BitVec 64} {n : Nat}, 0 < n → (∀ q, InRange b n q → ¬PsBlocks m q) →
      AddScalar.capM st.data ≠ 0 → Apart (AddScalar.ptrM st.data) (AddScalar.capM st.data * 16) b n :=
    fun hn h hc => DispatchKit.apart_of_notIn (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide)) hn
      fun q h1 h2 => h q h2 (blk73 hpre hK a h1)
  have tk : ∀ {a' : BitVec 64} {n : Nat} {bs : List UInt8}, bs.length = n → RO K m a' n → BytesAt m.dmem a' bs →
      BytesAt st.data.dmem a' bs := fun hl hro hb' =>
    hb'.of_sameOutside hS fun i hi => nb2 hro.2.2.1 hro.2.1 (stkR hpre hK).2.1 (inRange_add hro.2.1 (hl ▸ hi))
  have hpre0 : GrindN.Pre KG st.data := by
    refine ⟨by rw [hbits]; decide, by rw [hbits]; decide, by omega,
      ⟨by rw [hr]; omega, wM.of_kept hk, wN, wG, a.cf.df.trans hpre.stk.df⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, hpre.rc.2.1, ?_, ?_, ?_⟩
    · rw [hr]
      have := (geo hpre hK).ga
      omega
    · rw [hsel, w0]; exact hpre.ground
    · rw [htIn]; exact hpre.n4
    · rw [hsel]; exact ((hpre.psM.mono (by decide)).of_kept hk)
    · rw [hsel]; exact hpre.psN.mono (by decide)
    · rw [hsel]; exact hpre.psG.mono (by decide) (Nat.le_refl _)
    · rw [hsel]
      exact ap_stk hpre hK (hpre.psS.mono (by decide) (Nat.le_refl _)) (by rw [hW]; omega) (by rw [hW]; omega)
    · rw [hv]
      exact (StackOpenHead.psOk_keep2 hpre.psOk (fun q hq => h280 q (StackOpenPs.inR_shift (o := 232) hq
        (by decide))) hk fun q _ => live_stk hpre hK hS q).stream
    · exact bA (by omega) fun q hq => hpre.stkB q (wS q hq)
    · rw [hsel]
      exact bA (by decide) fun q hq => hpre.psB q (Nat.lt_of_lt_of_le hq (by decide))
    · exact tk KeccakF.rcBytes_length hpre.rc (ImageFacts.keccakF_tables hpre.img).1
    · rw [hsel]; exact hpre.rc.2.2.2.2.2.mono (Nat.le_refl _) (by decide)
    · exact ap_stk hpre hK hpre.rc.2.2.1 (by rw [hW]; omega) (by rw [hW]; omega)
    · intro he
      unfold AddScalar.lenM AddScalar.capM at he
      rw [hv, hln, hcap] at he
      unfold AddScalar.capM
      rw [hv, hcap]
      exact hpre.fit he
  obtain ⟨hm0, hm1⟩ := ImageFacts.permute_masks hpre.img
  obtain ⟨n, hn, hpn⟩ := hpre.ex
  rw [hb] at hpn
  refine ⟨hpre0, hD, ⟨n, hn, by rw [htIn, hbits]; exact hpn⟩, fun q hq => ?_, hpre.rc.2.2.2.1,
    tk (by decide) hpre.m0 hm0, hpre.m0.2.1, hpre.m0Al, tk (by decide) hpre.m1 hm1, hpre.m1.2.1,
    hpre.m1Al, ap_stk hpre hK hpre.m0.2.2.1 (by rw [hW]; omega) (by rw [hW]; omega),
    ap_stk hpre hK hpre.m1.2.2.1 (by rw [hW]; omega) (by rw [hW]; omega), hpre.m0.2.2.2.1, hpre.m1.2.2.2.1,
    hpre.rcM0, hpre.rcM1, hpre.m0M1, ?amb⟩
  case amb =>
    have gm := geo hpre hK
    have hs1 := gm.s1
    have hs2 := gm.s2
    have hw0 := hpre.stk.wNw
    unfold NoWrap at hw0
    have hS0 : (End.stackWin (stack + (FR + K)) m).toNat = (Stack K m).1.toNat := rfl
    have hS1 : (End.stackWin (stack + (KG + 32)) st.data).toNat = (W (KG + 32) st.data).toNat := rfl
    have hW0 : (W (FR + K) m).toNat = (Stack K m).1.toNat := rfl
    have hF : FR = 87976 := rfl
    have hsp0 := hpre.stk.sp
    exact hpre.amb.frame hfs hS (fun q h => .inl (by rw [hs2] at h; exact inRange_mono h (by omega_only [hF])))
      (fun q n hq => .inl (by rw [← live_stk hpre hK hS q]; exact hq)) (by omega_only [hS0, hW0, hw0])
      (by omega_only [hS0, hS1, hs1, hW, w1, hF]) (by omega_only [hS0, hS1, hs1, hW, w2, w3, hF, hsp0])
  rw [live_stk hpre hK hS q]
  exact hpre.reg0 q (none_of_kept hk hq)

end

end

end X86.Pilot.WitPChal
