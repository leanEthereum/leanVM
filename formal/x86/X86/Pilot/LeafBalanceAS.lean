module

public import X86.Pilot.LeafBalanceFree
public import X86.Pilot.StackOpenHeadPs

/-!
# `prove_balance`: a call to `add_scalar` from the body, its precondition

`add_scalar(ps, x)` from the frame's base (RSP `B - 8`) after a walk that wrote `FW m lim` in the frame: its
precondition (`asPre`), the stream below `2^58` elements from the transcript (`cont_len`).
-/

namespace X86.Pilot.LeafBalanceAS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes PSOk)
open X86.Pilot.StackOpenHead (MkBytes StBytes)
open X86.Pilot.StackOpenModel.Mv (sendE)
open X86.Pilot.StackOpenSpec (Runs.bind)

@[expose] public section

/-- A run's stream only grows. -/
theorem runs_stream {α : Type} {P : Mv α} {σ σ' : PS} {a : α} (h : Runs P σ a σ') :
    σ.stream.length ≤ σ'.stream.length := by
  induction h with
  | ret => exact Nat.le_refl _
  | send _ _ ih => exact Nat.le_trans (by simp only [PS.send, List.length_append]; omega) ih
  | sampleHeld _ _ ih => exact ih
  | sampleNew _ _ ih => exact ih
  | grind0 _ ih => exact ih
  | grindN _ _ _ _ _ ih => exact Nat.le_trans (by simp only [PS.grind, List.length_append]; omega) ih
  | hint _ ih => exact ih

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

/-- **The stream below `2^58` elements** at a cut whose rest starts with a send. -/
theorem cont_len (hpre : Pre C I K m) {d : DataMem} {x : V} {f : Unit → Mv Out}
    (hc : CT0 C I m ((sendE x).bind f) d) : (psOf d (psR m)).stream.length + 1 < 2 ^ 58 := by
  obtain ⟨⟨r, s', hr⟩, hall⟩ := hc
  have hw := hpre.fit r s' (hall r s' hr)
  obtain ⟨u, s1, h1, h2⟩ := Runs.bind hr
  have h3 := runs_stream h2
  cases h1 with
  | send _ h =>
    cases h
    simp only [PS.send, List.length_append, List.length_singleton] at h3
    omega_only [hw, h3]

/-- The prover state's 280 bytes kept through a walk in the frame. -/
theorem ps_walk (hpre : Pre C I K m) (hK : 32 ≤ K) {lim : List (Nat × Nat × Nat)} (hlim : limFix lim = true)
    {d d1 : DataMem} (hf1 : SameOutside d d1 (FW m lim)) : ∀ q, InRange (psR m) 280 q → d1.get? q = d.get? q :=
  fun q hq => hf1 q fun hx => ps_notStack hpre hq (fwF_stack hpre hK hlim hx)

omit [XHost] [AllocModel] in
/-- The stream's length is its header's. -/
theorem len_stream (d : DataMem) (p : BitVec 64) : lenAt d (at' p 232) = (psOf d p).stream.length := by
  simp only [psOf, elems, List.length_map, List.length_range]

/-- **`add_scalar`'s precondition** at a call from the frame's base after a walk in the frame. -/
theorem asPre (hpre : Pre C I K m) (hK : 392 ≤ K) {st : MachineState} (hbd : Body K m st)
    {lim : List (Nat × Nat × Nat)} (hlim : limFix lim = true) {d1 : MachineData}
    (hf1 : SameOutside st.data.dmem d1.dmem (FW m lim)) (hk1 : Kept st.data.dmem d1.dmem)
    (hs1 : (rspOf d1).toNat = (B m).toNat - 8) (hdi : reg d1 .rdi = psR m) (hdf : d1.df = st.data.df)
    (hlen : (psOf st.data.dmem (psR m)).stream.length < 2 ^ 58) : AddScalar.Pre d1 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hself : AddScalar.selfOf d1 = psR m := hdi
  have hv : AddScalar.vOf d1 = at' (psR m) 232 := by unfold AddScalar.vOf; rw [hself]
  have h280 := ps_walk hpre (by omega_only [hK]) hlim hf1
  have hW : (W 384 d1).toNat = (B m).toNat - 8 - (stack + 384) := by
    have h0 : stack + 384 ≤ (rspOf d1).toNat := by rw [hs1]; omega_only [g1, g2, hK]
    unfold W
    rw [toNat_below h0]
    omega_only [hs1]
  obtain ⟨wM, wN⟩ := stack_part hpre hbd (b := W 384 d1) (n := stack + 384 + 8)
    (by rw [hW, g4]; omega_only [g1, g2, hK])
    (by rw [hW, g4, g5]; omega_only [g1, g2, hK])
  have e392 : stack + 384 + 8 = stack + 392 := by omega_only []
  have wN' : NoWrap (W 384 d1) (stack + 392) := e392 ▸ wN
  have hWS : ∀ q, InRange (W 384 d1) (stack + 392) q → InRange (Stack K m).1 (Stack K m).2 q := fun q hq => by
    rw [X86.Sym.inRange_iff wN', hW] at hq
    rw [inStack_iff hpre, g4, g5]
    omega_only [hq, g1, g2, hK]
  have hpM : Mapped st.data.dmem (psR m) 280 := fun i hi =>
    (hbd.psS _ ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inl (inRange_add hpre.psN hi)))).1
  have hl1 : ∀ q, live d1.dmem q = live st.data.dmem q := live_eq hf1 fun i hi hx =>
    LeafBalanceStepKit.stack_notBase hpre (fwF_stack hpre (by omega) hlim hx) (inRange_add base_nw hi)
  have c0 : word d1.dmem (at' (psR m) 232) = word st.data.dmem (at' (psR m) 232) :=
    StackOpenPs.word_in (o := 232) (by decide) h280
  obtain ⟨p0, l0⟩ := StackOpenPs.hdr_in (o := 232) (by decide) h280
  have hcap : capAt d1.dmem (at' (psR m) 232) = capAt st.data.dmem (at' (psR m) 232) := by unfold capAt; rw [c0]
  have hvec : VecAt d1.dmem (at' (psR m) 232) 16 := VecAt.keep hbd.psOk.stream c0 p0 l0 hl1 hk1
  -- the stream's block: the cut's, apart from the stack and the state
  have hblk : ∀ q, InRange (ptrAt d1.dmem (at' (psR m) 232)) (capAt d1.dmem (at' (psR m) 232) * 16) q →
      ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange (psR m) 280 q := fun q hq => by
    rw [p0, hcap, Nat.mul_comm] at hq
    exact ⟨(hbd.pc q (.inl hq)).1, (hbd.pc q (.inl hq)).2.1⟩
  have bA : ∀ {a : BitVec 64} {n : Nat}, 0 < n →
      (∀ i < n, InRange (Stack K m).1 (Stack K m).2 (a + BitVec.ofNat 64 i) ∨
        InRange (psR m) 280 (a + BitVec.ofNat 64 i)) → AddScalar.capM d1 ≠ 0 →
      Apart (AddScalar.ptrM d1) (AddScalar.capM d1 * 16) a n := fun hn h hc => by
    unfold AddScalar.capM AddScalar.ptrM at *
    rw [hv] at *
    obtain ⟨-, -, -, nw, -, -⟩ := hvec.own hc
    refine apart_of_out nw (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide)) hn fun i hi hin => ?_
    rcases h i hi with h' | h'
    · exact (hblk _ hin).1 h'
    · exact (hblk _ hin).2 h'
  have hrd := hpre.rc.2
  refine ⟨⟨by rw [hs1]; omega, e392 ▸ wM.of_kept hk1, wN, ?_, hdf.trans (hbd.df.trans hpre.stk.df)⟩, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, by rw [hv]; exact hvec, ?_, ?_, ?_, hpre.rc.1, ?_, ?_, ?_⟩
  · exact (LeafBalanceLayer.apart_in (LeafBalanceStepKit.stack_ok hpre).2.symm (by rw [hW, g4]; omega_only [g1, g2, hK])
      (by rw [hW, g4, g5]; omega_only [g1, g2, hK])).symm
  · rw [hs1]; omega_only [g1, g2, hK]
  · rw [hself, ← hbd.ground]
    exact word_congr fun i hi => h280 _ (inRange_add hpre.psN (by omega_only [hi]))
  · have h4 : (word d1.dmem (at' (psR m) 224)).toNat ≤ 4 := by
      rw [StackOpenPs.word_in (o := 224) (by decide) h280]; exact hbd.n4
    show (word d1.dmem (FsAbsorb.selfOf d1 + BitVec.ofNat 64 224)).toNat ≤ 5
    rw [show FsAbsorb.selfOf d1 = psR m from hdi]
    exact Nat.le_succ_of_le h4
  · rw [hself]; exact (hpM.mono (by decide)).of_kept hk1
  · rw [hself]; exact hpre.psN.mono (by decide)
  · rw [hself]; exact hpre.psG.mono (by decide) (Nat.le_refl _)
  · rw [hself]
    have hpS := hpre.psS
    have hpN := hpre.psN
    unfold Apart at hpS ⊢
    unfold NoWrap at hpN
    rw [g4, g5] at hpS
    rw [hW]
    omega_only [hpS, hpN, g1, g2, hK]
  · exact bA (by omega_only []) fun i hi => .inl (hWS _ (inRange_add wN' hi))
  · rw [hself]
    exact bA (by decide) fun i hi => .inr (inRange_add hpre.psN (by omega_only [hi]))
  · intro i hi
    rw [← rc_at hpre hbd i hi]
    refine hf1 _ fun hx => ?_
    have hl : KeccakF.rcBytes.length = 192 := by decide +kernel
    exact (hrd i (hl ▸ hi)).2.1 (fwF_stack hpre (by omega) hlim hx)
  · rw [hself]
    exact (apart_of_out (hpre.psN.mono (by decide)) (by decide) (by decide) fun i hi h =>
      (hrd i hi).2.2.2.2.1 (in232 h)).symm
  · exact (apart_of_out wN' (by omega_only []) (by decide) fun i hi h => (hrd i hi).2.1 (hWS _ h)).symm
  · intro he
    unfold AddScalar.lenM AddScalar.capM at he
    rw [hv, l0, hcap, len_stream] at he
    unfold AddScalar.capM ncap GrowAmortized.minNZ
    rw [hv, hcap, ← he]
    simp only [show ¬(16 = 1) by decide, show 16 < 1025 by decide, ite_true, ite_false]
    omega_only [he, hlen]

end

end

end X86.Pilot.LeafBalanceAS
