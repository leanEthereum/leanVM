module

public import X86.Pilot.ADCallPre
public import X86.Pilot.ADWalks
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s entry: the pushes and `hash_from_state`

What the entry's points keep (`EB`: what every cut keeps, the frame words, the count in R14, `sums`' vector), built at
the first return (`body_entry`, `heap_m`) and carried through writes below the saves (`eb_step`); the pushes and
`hash_from_state(label, 31, iv)` into the frame at 488 (`entry20`).
-/

namespace X86.Pilot.ADEntry

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit X86.Pilot.ADKit2
open X86.Pilot.ADCallPre X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
open X86.Pilot.SampleVecModel

@[expose] public section

variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- A byte between `R0 - 4000` and the saves is below the saves. -/
theorem lo_nat (hpre : Pre K Kc m) {q : BitVec 64} (h1 : (R0 m).toNat ≤ q.toNat + 4000)
    (h2 : q.toNat < (R0 m).toNat + 960) : Lo K m q := by
  obtain ⟨-, -, -, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, -, -, -, hs, hr, -⟩ := geo hpre
  exact ⟨by omega, by omega⟩

/-- `sums`' vector at the entry. -/
theorem heap_m (hpre : Pre K Kc m) : Heap K m m.dmem [sv m] [] := by
  refine ⟨fun v hv => ?_, ?_, ?_, fun r hr => by simp at hr⟩
  · rw [List.mem_singleton] at hv
    rw [hv]
    exact hpre.sVec
  · exact (List.Perm.pairwise_iff (fun h h1 h2 => Or.symm (h h2 h1))
      (List.perm_middle (l₁ := [(outOf m, 64), (W K m, stack + K + 8), (rspOf m + 8#64, 16), (sv m, 24)])
        (a := sBlk m) (l₂ := [(base, size)]))).mp hpre.wSep
  · intro r hr i hi hn
    simp only [List.map_cons, List.map_nil, List.append_nil, List.mem_singleton] at hr
    subst hr
    refine absurd ?_ hn
    have hc := hpre.sVec.capOk
    have hb : (blkR m.dmem (sv m) 16).2 ≤ capAt m.dmem (sv m) * 16 := by
      show blkAt m.dmem (sv m) 16 ≤ _
      unfold blkAt
      split <;> omega
    have he : (sBlk m).2 = (blkR m.dmem (sv m) 16).2 := rfl
    show ((blkR m.dmem (sv m) 16).1 + BitVec.ofNat 64 i - (blkR m.dmem (sv m) 16).1).toNat < _
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega

/-- **What every cut keeps, at the first return**: the saves written, the frame's writes in the window. -/
theorem body_entry (hpre : Pre K Kc m) {d' : MachineData} {pc : Int64} {X : BitVec 64 → Prop}
    (hf : SameOutside m.dmem d'.dmem X) (hX : ∀ q, X q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat)
    (hsv : ∀ p ∈ svWs m, p.1 < 48 → word d'.dmem (SA m + BitVec.ofNat 64 p.1) = p.2)
    (hk : Kept m.dmem d'.dmem) (hdf : d'.df = m.df) (hsp : rspOf d' = G m) : Body K m ⟨d', pc⟩ := by
  obtain ⟨h1, -, h3, hw, -, hs, -, h8⟩ := geo hpre
  have h16 : (rspOf m + 16#64).toNat = (rspOf m).toNat + 16 := toNat_add_ofNat _ _ (by omega)
  refine ⟨hsp, fun p hp => ?_, ⟨?_, ?_⟩, hdf,
    hf.mono fun q hq => .inl ⟨(W K m, stack + K + 8), by simp [wrL], ?_⟩,
    KeptOut.of_kept hk _, fun q _ _ => live_eq hf (fun i hi hx => win_reg hpre (hX _ hx).1
      (by have := (hX _ hx).2; omega) i hi rfl) q⟩
  · by_cases h48 : p.1 < 48
    · exact hsv p hp h48
    · have hp' : p = (48, word m.dmem (rspOf m)) := by
        simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; simp at h48)
      subst hp'
      show word d'.dmem (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m)
      rw [show SA m + BitVec.ofNat 64 48 = rspOf m from BitVec.sub_add_cancel _ _]
      exact keepW hf (by omega) fun q h => .inl (by have := (hX q h).2; omega)
  · exact keepW hf (by rw [h8]; omega) fun q h => .inl (by rw [h8]; have := (hX q h).2; omega)
  · exact keepW hf (by rw [h16]; omega) fun q h => .inl (by rw [h16]; have := (hX q h).2; omega)
  · obtain ⟨a, b⟩ := hX q hq
    show InRange (W K m) (stack + K + 8) q
    rw [inRange_iff (by omega)]
    omega

/-- **What the entry's points keep.** -/
structure EB (K : Nat) (m : MachineData) (st : MachineState) : Prop where
  bd : Body K m st
  ws : WordsAt st.data.dmem (G m) ((16, piP m) :: wsT m)
  r14 : st.data.regs.get64 .r14 = reg m .r8
  hp : Heap K m st.data.dmem [sv m] []
  sm : SumsAt m st.data.dmem

/-- `sums`' header misses the window. -/
theorem sv_win (hpre : Pre K Kc m) {q : BitVec 64} (hq : (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8) :
    ∀ i < 24, sv m + BitVec.ofNat 64 i ≠ q := by
  obtain ⟨h1, -, h3, hw, -⟩ := geo hpre
  have hA : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
    (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
  have hn := hpre.sNw
  unfold Apart at hA
  unfold NoWrap at hn
  intro i hi he
  rw [← he, toNat_add_ofNat _ _ (by omega)] at hq
  omega

/-- **The entry's points, through writes below the saves** that miss the frame words. -/
theorem eb_step (hpre : Pre K Kc m) {st : MachineState} (hE : EB K m st) {d' : MachineData} {pc : Int64}
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d'.dmem X) (hX : ∀ q, X q → Lo K m q)
    (hX2 : ∀ q, X q → q.toNat < (G m).toNat + 16 ∨ (G m).toNat + 176 ≤ q.toNat) (hk : Kept st.data.dmem d'.dmem)
    (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m) (h14 : d'.regs.get64 .r14 = st.data.regs.get64 .r14) :
    EB K m ⟨d', pc⟩ := by
  obtain ⟨-, -, -, -, -, hs, -⟩ := geo hpre
  have hX3 : ∀ q, X q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := fun q h => by
    have := hX q h; exact ⟨this.1, by have := this.2; omega⟩
  exact ⟨body_lo hpre hE.bd hf hX hk hdf hsp, ws_keep hpre hE.ws hf hX2 (by simp [wsT]), h14.trans hE.r14,
    heap_lo hpre hE.hp hf hX3 (fun v hv i hi hx => by
      rw [List.mem_singleton] at hv; subst hv; exact sv_win hpre (hX3 _ hx) i hi rfl) hk, sums_lo hpre hE.sm hf hX⟩

/-! ## The pushes and `hash_from_state` -/

/-- After `hash_from_state` (20): the label's hash lanes at 488. -/
structure A20 (k K : Nat) (m : MachineData) (st : MachineState) : Prop extends EB K m st where
  pc : st.pc = Host.addrOf (k + 20)
  r13 : st.data.regs.get64 .r13 = fa m 488
  hs : ∀ j < 4, word st.data.dmem (fa m 488 + BitVec.ofNat 64 (8 * j)) = labH m j

omit [XHostV] [AllocModel] in
theorem r0_fa (m : MachineData) {o o' : Nat} (h : o + 8 = o') : R0 m + BitVec.ofNat 64 o' = fa m o := by
  subst h; exact r0_add m o

theorem rsp_entry (hpre : Pre K Kc m) : rspOf m = R0 m + BitVec.ofNat 64 1008 := by
  obtain ⟨h1, -, h3, -, -, -, hr, -⟩ := geo hpre
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega), hr]
  have := w_le hpre
  omega

end

end X86.Pilot.ADEntry
