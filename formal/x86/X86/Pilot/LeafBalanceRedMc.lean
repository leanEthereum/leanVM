module

public import X86.Pilot.LeafBalanceRed1140

/-!
# `prove_balance`: the reduce's `memcpy` calls of 192 bytes into the frame

`mcPre`: `memcpy`'s precondition for a frame destination and a source apart from it and the red zone. `mcPost`: what
the call leaves (only `XR` written, the words copied). `xr_fw`: a walk's frame writes in `XR`. `parBlk`: the partials'
block from `Sh` (mapped, not wrapping, apart from the stack).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE eAt)

@[expose] public section

/-- A walk's write ranges inside `XR` (region 0 from `B - 32`): the return slot, the accumulator, the copies, the
messages. -/
def limXR (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun p => p.1 == 0 && ((decide (24 ≤ p.2.1) && decide (p.2.2 ≤ 32)) ||
    (decide (192 ≤ p.2.1) && decide (p.2.2 ≤ 384)) || (decide (704 ≤ p.2.1) && decide (p.2.2 ≤ 1088)) ||
    (decide (1248 ≤ p.2.1) && decide (p.2.2 ≤ 1440)))

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

theorem xr_fw (hpre : Pre C I K m) (hK : 64 ≤ K) {lim : List (Nat × Nat × Nat)} (hl : limXR lim = true)
    {q : BitVec 64} (hq : FW m lim q) : XR K m q := by
  obtain ⟨w, hw, a1, a2⟩ := hq
  have l := List.all_eq_true.mp hl w hw
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at l
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  rcases l.2 with ((h | h) | h) | h
  · exact xr_low hpre hK (by omega_only [a1, a2, h, e0, eB]) (by omega_only [a1, a2, h, e0, eB])
  · exact .inl (by rw [inF_iff hpre (by decide)]; omega_only [a1, a2, h, e0, eB])
  · exact .inr (.inl (by rw [inF_iff hpre (by decide)]; omega_only [a1, a2, h, e0, eB]))
  · exact .inr (.inr (.inl (by rw [inF_iff hpre (by decide)]; omega_only [a1, a2, h, e0, eB])))

/-- **`memcpy`'s precondition** for 192 bytes into frame `a` from `s`, called from the frame's base. -/
theorem mcPre (hpre : Pre C I K m) (hK : 64 ≤ K) {sq st1 : MachineState} (hbd : Body K m sq)
    (hk : Kept sq.data.dmem st1.data.dmem) (hs1 : (rspOf st1.data).toNat = (B m).toNat - 8) {a : Nat}
    (ha : a + 192 ≤ 2368) (hdst : Memcpy.dst st1.data = fa m a) {s : BitVec 64} (hsrc : Memcpy.src st1.data = s)
    (hlen : Memcpy.len st1.data = 192) (hsM : Mapped st1.data.dmem s 192) (hsN : NoWrap s 192)
    (hsd : s.toNat + 192 ≤ (B m).toNat + a ∨ (B m).toNat + a + 192 ≤ s.toNat)
    (hsz : s.toNat + 192 ≤ (B m).toNat - 48 ∨ (B m).toNat ≤ s.toNat) (hdf : st1.data.df = false) :
    Memcpy.Pre st1.data := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have hz : (Memcpy.zone st1.data).toNat = (B m).toNat - 48 := by
    unfold Memcpy.zone; rw [toNat_below (by omega), hs1]; omega
  have fa' := fa_toNat hpre (m := m) (o := a) (by omega)
  obtain ⟨dM, dN⟩ := part_ok fM fN hk (b := fa m a) (n := 192) (by omega) (by omega)
  obtain ⟨zM, zN⟩ := part_ok (stack_mapped hpre hbd) (LeafBalanceStepKit.stack_ok hpre).1 hk
    (b := Memcpy.zone st1.data) (n := 48) (by rw [hz, g4]; omega) (by rw [hz, g4, g5]; omega)
  refine ⟨by rw [hdst, hlen]; exact dM, by rw [hdst, hlen]; exact dN, by rw [hsrc, hlen]; exact hsM,
    by rw [hsrc, hlen]; exact hsN, by rw [hdst, hsrc, hlen]; unfold Apart; omega, zM, zN,
    by rw [hdst, hlen]; unfold Apart; rw [hz]; omega, by rw [hsrc, hlen]; unfold Apart; rw [hz]; omega,
    by omega, hdf⟩

/-- What a `memcpy` of 192 bytes into frame `a` writes: the destination and below the frame. -/
def MW (K : Nat) (m : MachineData) (a : Nat) (q : BitVec 64) : Prop := InRange (fa m a) 192 q ∨ BW K m q

theorem mw_xr {a : Nat} (ha : a = 160 ∨ a = 672 ∨ a = 864 ∨ a = 1216) (hpre : Pre C I K m) {q : BitVec 64}
    (h : MW K m a q) : XR K m q := by
  rcases h with hq | hq
  · rw [inF_iff hpre (by omega)] at hq
    rcases ha with rfl | rfl | rfl | rfl
    · exact .inl (by rw [inF_iff hpre (by decide)]; omega)
    · exact .inr (.inl (by rw [inF_iff hpre (by decide)]; omega))
    · exact .inr (.inl (by rw [inF_iff hpre (by decide)]; omega))
    · exact .inr (.inr (.inl (by rw [inF_iff hpre (by decide)]; omega)))
  · exact .inr (.inr (.inr hq))

/-- A frame word apart from `MW`'s destination is kept. -/
theorem mw_word (hpre : Pre C I K m) {d d' : DataMem} {a : Nat} (ha : a + 192 ≤ 2400)
    (hf : SameOutside d d' (MW K m a)) {o : Nat} (ho : o + 8 ≤ 2400) (hd : o + 8 ≤ a ∨ a + 192 ≤ o) :
    word d' (fa m o) = word d (fa m o) := hf.word fun i hi hx => by
  rw [fa_add] at hx
  have e := fa_toNat hpre (m := m) (o := o + i) (by omega)
  rcases hx with hx | ⟨-, hx⟩
  · rw [inF_iff hpre ha] at hx; omega
  · omega

/-- **What `memcpy` leaves**: only `MW` written (the frame destination, the red zone), the words copied. -/
theorem mcPost (hpre : Pre C I K m) (hK : 64 ≤ K) {st1 st2 : MachineState}
    (hs1 : (rspOf st1.data).toNat = (B m).toNat - 8) {a : Nat}
    (hdst : Memcpy.dst st1.data = fa m a) {s : BitVec 64} (hsrc : Memcpy.src st1.data = s)
    (hlen : Memcpy.len st1.data = 192) (hsM : Mapped st1.data.dmem s 192) (hdM : Mapped st1.data.dmem (fa m a) 192)
    (hq : Memcpy.Post st1.data st2.data) :
    SameOutside st1.data.dmem st2.data.dmem (MW K m a) ∧ Kept st1.data.dmem st2.data.dmem ∧
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) ∧ st2.data.df = st1.data.df ∧
      ∀ o, o + 8 ≤ 192 → word st2.data.dmem (fa m (a + o)) = word st1.data.dmem (s + BitVec.ofNat 64 o) := by
  obtain ⟨g1, g2, g3, -⟩ := geo hpre
  obtain ⟨hbytes, -, hf2, hsv2⟩ := hq
  rw [hdst, hlen] at hf2
  rw [hdst, hsrc, hlen] at hbytes
  have hz : (Memcpy.zone st1.data).toNat = (B m).toNat - 48 := by
    unfold Memcpy.zone; rw [toNat_below (by omega), hs1]; omega
  have hzN : NoWrap (Memcpy.zone st1.data) 40 := by unfold NoWrap; rw [hz]; omega
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv2.2.1
  refine ⟨hf2.mono fun q hq => ?_, hk2, hsv2.1, hsv2.2.2, fun o ho => ?_⟩
  · rcases hq with hq | hq
    · exact .inl hq
    · rw [X86.Sym.inRange_iff hzN, hz] at hq
      have := xr_low hpre hK (q := q) (by omega) (by omega)
      rcases this with h | h | h | h
      · rw [inF_iff hpre (by decide)] at h; omega
      · rw [inF_iff hpre (by decide)] at h; omega
      · rw [inF_iff hpre (by decide)] at h; omega
      · exact .inr h
  · rw [← fa_add]
    exact word_of_bytesOf hbytes hsM (hdM.of_kept hk2) ho

omit [XHost] in
/-- **The partials' block** while it lives: mapped, not wrapping, apart from the stack. -/
theorem parBlk {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat}
    {r : Option V} {L : LSt} {chi : List V} {p : BitVec 64} {st : MachineState}
    (hsh : Sh C I K m al be point ls lam j r L chi (parB L p) st) (hm : mxN L ≠ 0) :
    Mapped st.data.dmem p (192 * blkN L) ∧ NoWrap p (192 * blkN L) ∧
      Apart p (192 * blkN L) (Stack K m).1 (Stack K m).2 ∧ 0 < blkN L := by
  have hb : 0 < blkN L := by unfold blkN; omega
  have hmem : (p, 192 * blkN L) ∈ rcBlks st.data.dmem m ++
      (spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j) ++ parB L p) :=
    List.mem_append_right _ (List.mem_append_right _ (by simp [parB, hm]))
  have h0 : 192 * blkN L ≠ 0 := by omega
  obtain ⟨-, o2, o3⟩ := hsh.own.live _ hmem h0
  exact ⟨o2, o3, Own.apart hsh.own hmem h0 (b := Stack K m) (by simp) (by simp only [Stack]; omega), hb⟩

end

end

end X86.Pilot.LeafBalanceRound
