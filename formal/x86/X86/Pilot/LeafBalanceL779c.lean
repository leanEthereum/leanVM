module

public import X86.Pilot.LeafBalanceL779a

/-!
# `prove_balance`: the tops popped, through `memcpy` (`copyDone`)

From the words the walk leaves (in its state's terms, as the entry's words) and `memcpy`'s contract (the frame's 144
bytes at 672 copied to 400, the red zone below the return slot): `popped`'s hypotheses, so `A835`.
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

/-- The walk's write ranges. -/
def limW : List (Nat × Nat × Nat) :=
  [(0, 24, 32), (0, 120, 128), (0, 160, 176), (0, 192, 216), (0, 704, 848), (0, 1776, 1784), (0, 1800, 1808),
    (0, 1824, 1832)]

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat}

theorem limW_prot {m : MachineData} (hpre : Pre C I K m) (hK : 32 ≤ K) {q : BitVec 64} (hq : FW m limW q) :
    ¬InRange (fa m 2080) 264 q ∧ (¬InRange (fa m 80) 8 q ∧ ¬InRange (fa m 96) 8 q) ∧
      ∀ t < 3, ¬InRange (fa m (1728 + 24 * t)) 16 q := by
  obtain ⟨w, hw, h1, h2⟩ := hq
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  rw [inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide)]
  refine ⟨?_, ⟨?_, ?_⟩, fun t ht => ?_⟩
  all_goals try rw [inF_iff hpre (by omega)]
  all_goals simp only [limW, List.mem_cons, List.not_mem_nil, or_false] at hw
  all_goals rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [] at h1 h2 <;> omega

/-- **Through `memcpy`**: `A835`. -/
theorem copyDone {m : MachineData} (hpre : Pre C I K m) (hK : 656 ≤ K) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {st st1 st2 : MachineState} (a : CG C I k K m al be point ls st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (FW m limW)) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hs1 : (rspOf st1.data).toNat = (B m).toNat - 8) (hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24)
    (hrbp1 : reg st1.data .rbp = reg st.data .rbp) (hr121 : reg st1.data .r12 = reg st.data .r12)
    (hr141 : reg st1.data .r14 = reg st.data .r14) (hdf1 : st1.data.df = st.data.df)
    (hdst : Memcpy.dst st1.data = fa m 400)
    (hsrc : Memcpy.src st1.data = fa m 672) (hlen : Memcpy.len st1.data = 144)
    (hpc2 : st2.pc = Host.addrOf (k + 835)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hq : Memcpy.Post st1.data st2.data)
    (v88 : word st1.data.dmem (fa m 88) = word st.data.dmem (fa m 16))
    (v128 : word st1.data.dmem (fa m 128) = reg st.data .r13)
    (v136 : word st1.data.dmem (fa m 136) = BitVec.ofNat 64 (stepOf (muP I al be) point))
    (vlen : ∀ t < 3, word st1.data.dmem (fa m (1744 + 24 * t)) = word st.data.dmem (fa m (1744 + 24 * t)) - 1#64)
    (vrow : ∀ t < 3, ∀ o < 6, word st1.data.dmem (fa m (672 + 48 * t + 8 * o)) =
      word st.data.dmem (at' (topA st.data.dmem m t) (8 * o))) :
    A835 C I k K m al be point ls st2 := by
  have hbd := a.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  obtain ⟨hbytes, -, hf2, hsv2⟩ := hq
  rw [hdst, hlen] at hf2
  rw [hdst, hsrc, hlen] at hbytes
  have hz : (Memcpy.zone st1.data).toNat = (B m).toNat - 48 := by
    unfold Memcpy.zone; rw [toNat_below (by omega), hs1]; omega
  have hzN : NoWrap (Memcpy.zone st1.data) 40 := by unfold NoWrap; rw [hz]; omega
  have hlimF : limFix limW = true := by decide
  have hdS : ∀ q, InRange (fa m 400) 144 q → (B m).toNat + 400 ≤ q.toNat ∧ q.toNat < (B m).toNat + 544 :=
    fun q h => by rw [inF_iff hpre (by decide)] at h; omega
  have hzS : ∀ q, InRange (Memcpy.zone st1.data) 40 q →
      q.toNat + 8 ≤ (B m).toNat ∧ (B m).toNat ≤ q.toNat + 48 :=
    fun q h => by rw [X86.Sym.inRange_iff hzN, hz] at h; omega
  have hXS : ∀ q, (FW m limW q ∨ InRange (fa m 400) 144 q ∨ InRange (Memcpy.zone st1.data) 40 q) →
      InRange (Stack K m).1 (Stack K m).2 q := fun q h => by
    rcases h with h | h | h
    · exact fwF_stack hpre (by omega) hlimF h
    · have := hdS q h; rw [inStack_iff hpre, g4, g5]; omega
    · have := hzS q h; rw [inStack_iff hpre, g4, g5]; omega
  have kw : ∀ o, (o + 8 ≤ 400 ∨ 544 ≤ o) → o + 8 ≤ 2400 →
      word st2.data.dmem (fa m o) = word st1.data.dmem (fa m o) := fun o h1 h2 => hf2.word fun j hj h => by
    rw [fa_add] at h
    have e := fa_toNat hpre (m := m) (o := o + j) (by omega)
    rcases h with h | h
    · have := hdS _ h; omega
    · have := hzS _ h; omega
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv2.2.1
  have hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hsv2.1
  refine popped hpre a hpc2 (hf1.trans hf2) (hk1.trans hk2) hXS (fun q h => ?_) (fun p hp i hi h => ?_)
    (fun p hp i hi h => ?_) (by rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, b0_add])
    ((hcs .rbp rfl).trans hrbp1) (hsv2.2.2.trans hdf1) ((hcs .r12 rfl).trans hr121) ((hcs .r14 rfl).trans hr141)
    ((kw 88 (by decide) (by decide)).trans v88) ((kw 128 (by decide) (by decide)).trans v128)
    ((kw 136 (by decide) (by decide)).trans v136)
    (fun t ht => (kw _ (by omega) (by omega)).trans (vlen t ht)) (fun t ht o ho => ?_)
  · rcases h with h | h | h
    · exact limW_prot hpre (by omega) h
    · have := hdS q h
      rw [inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide)]
      refine ⟨by omega, ⟨by omega, by omega⟩, fun t ht => ?_⟩
      rw [inF_iff hpre (by omega)]; omega
    · have := hzS q h
      rw [inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide)]
      refine ⟨by omega, ⟨by omega, by omega⟩, fun t ht => ?_⟩
      rw [inF_iff hpre (by omega)]; omega
  · rcases h with h | h | h
    · exact fwF_sv hpre (by omega) hlimF p hp i hi h
    · have ho : p.1 ≤ 48 := by
        simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have := hdS _ h
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, sa_toNat hpre (by omega)] at this
      omega
    · have ho : p.1 ≤ 48 := by
        simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have := hzS _ h
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, sa_toNat hpre (by omega)] at this
      omega
  · rcases h with h | h | h
    · exact fwF_fix hpre (by omega) hlimF p hp i hi h
    · have ho : p.1 = 48 ∨ p.1 = 144 ∨ p.1 = 152 ∨ p.1 = 368 ∨ p.1 = 624 := by
        simp only [fixW, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
      have := hdS _ h
      rw [b_add, fa_toNat hpre (by omega)] at this
      omega
    · have ho : p.1 ≤ 624 := by
        simp only [fixW, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
      have := hzS _ h
      rw [b_add, fa_toNat hpre (by omega)] at this
      omega
  · have f400 := fa_toNat hpre (m := m) (o := 400) (by decide)
    have f672 := fa_toNat hpre (m := m) (o := 672) (by decide)
    obtain ⟨dM, -⟩ := part_ok fM fN (hk1.trans hk2) (b := fa m 400) (n := 144) (by omega) (by omega)
    obtain ⟨sM, -⟩ := part_ok fM fN hk1 (b := fa m 672) (n := 144) (by omega) (by omega)
    have h := word_of_bytesOf hbytes sM dM (o := 48 * t + 8 * o) (by omega)
    rw [fa_add, fa_add] at h
    rw [show 400 + 48 * t + 8 * o = 400 + (48 * t + 8 * o) by omega, h,
      show 672 + (48 * t + 8 * o) = 672 + 48 * t + 8 * o by omega]
    exact vrow t ht o ho

end

end

end X86.Pilot.LeafBalanceLayer
