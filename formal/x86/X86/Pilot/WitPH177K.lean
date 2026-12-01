module

public import X86.Pilot.WitPH177L
public import X86.Pilot.WitPHOwnMove

/-!
# `Witness::prove`'s head: the claim's assembly, its parts

`muAt` (`mu` copied word by word), `wtOwn` (the weights' vector from its header's words and the block), `clOb` (the
claim's blocks owned), `lanesApart` (`lanes`' block apart from the loop's other blocks), `hkFree` (`HK` through a
walk and a `free`, the kept words given).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt PsBytes)
open X86.Pilot.WitPChal (G aG)
open X86.Pilot.WitPWalks (keep96)

@[expose] public section

/-- **`mu` copied**: sixteen elements from their words. -/
theorem muAt {d2 d : DataMem} {a b : BitVec 64}
    (hw : ∀ t < 32, word d2 (a + BitVec.ofNat 64 (8 * t)) = word d (b + BitVec.ofNat 64 (8 * t))) :
    esAt d2 a 16 = esAt d b 16 := by
  unfold esAt
  refine List.map_congr_left fun i hi' => ?_
  have hi2 : i < 16 := List.mem_range.mp hi'
  unfold eAt
  have h1 := hw (2 * i + 1) (by omega)
  have h2 := hw (2 * i) (by omega)
  rw [show 8 * (2 * i + 1) = 16 * i + 8 by omega] at h1
  rw [show 8 * (2 * i) = 16 * i by omega] at h2
  rw [h1, h2]

section
variable [AllocModel]

/-- **The weights' vector** from its header's words `(1600, p, 1600)` and the block's bytes. -/
theorem wtOwn {m : MachineData} {d2 d : DataMem} {v p : BitVec 64} {rl : List V}
    (h0 : word d2 v = BitVec.ofNat 64 1600) (h8 : word d2 (v + BitVec.ofNat 64 8) = p)
    (h16 : word d2 (v + BitVec.ofNat 64 16) = BitVec.ofNat 64 1600) (hp0 : p ≠ 0)
    (hlv : live d2 p = some 25600) (hM : Mapped d p 25600) (hN : NoWrap p 25600) (hG : Apart p 25600 base size)
    (hA : Apart p 25600 v 24) (hF : FreshB m p 25600)
    (hb : ∀ i < 25600, d2.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i))
    (hw : ∀ i < 1600, eAt d p i = wgt rl i) (inst seg : List V) :
    OwnV m d2 v (firstM inst seg rl).weights := by
  have e : (25600 : Nat) = 1600 * 16 := rfl
  rw [e] at hlv hM hN hG hA hF hb
  have hM2 : Mapped d2 p (1600 * 16) := fun i hi => by rw [hb i hi]; exact hM i hi
  have h63 : 1600 * 16 < 2 ^ 63 := Nat.lt_of_lt_of_le (show 1600 * 16 < 2 ^ 15 by decide)
    (Nat.pow_le_pow_right (by decide) (by decide))
  refine ownOf (n := 1600) h0 h8 h16 h63 hp0 hlv hM2 hN hG hA hF ?_
  simp only [firstM]
  unfold esAt
  refine List.map_congr_left fun i hi' => ?_
  have hi2 : i < 1600 := List.mem_range.mp hi'
  rw [blkSame (n := 1600) (fun i hi => hb i hi) i hi2]
  exact (hw i hi2).trans rfl

omit [AllocModel] in
/-- **The claim's blocks owned**: the point's and the weights', out of the loop's three. -/
theorem clOb {m : MachineData} {d d2 : DataMem} {o1 o2 : List (BitVec 64 × Nat)} {P : BitVec 64}
    {a b A Lr : BitVec 64 × Nat} (ob : OwnB m d o1 [(P, 25600), A, Lr]) (ha : a = A) (hb : b = (P, 25600))
    (ho : o2 = o1) (hps : ∀ q, PsBytes d (psP m) q → d2.get? q = d.get? q) : OwnB m d2 o2 [a, b] := by
  rw [ha, hb, ho]
  exact ((ob.perm (List.Perm.swap A (P, 25600) [Lr])).sub (List.sublist_append_left _ [Lr])).keep hps

end

section
variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
/-- **`lanes`' block apart** from the weights', the point's and the challenges' blocks. -/
theorem lanesApart {m : MachineData} {d : DataMem} {P : BitVec 64} {A Lr : BitVec 64 × Nat}
    (ob : OwnB m d (old m d) [(P, 25600), A, Lr]) (hl0 : Lr.2 ≠ 0) :
    ∀ r ∈ [(P, 25600), A] ++ old m d, r.2 ≠ 0 → Apart r.1 r.2 Lr.1 Lr.2 := by
  obtain ⟨obS, obO, -⟩ := ob
  intro r hr hr0
  simp only [old, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact (List.pairwise_cons.mp obS).1 _ (by simp) hr0 hl0
  · exact (List.pairwise_cons.mp (List.pairwise_cons.mp obS).2).1 _ (by simp) hr0 hl0
  · exact (obO _ (by simp) _ (by simp [old]) hl0 hr0).symm
  · exact (obO _ (by simp) _ (by simp [old]) hl0 hr0).symm

/-- **`HK` through a walk and `free`**, the kept frame words given (offsets from region 0). -/
theorem hkFree {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 st2 : MachineState} (a : HK K m seg rl st) {L : Nat} (h : CS m L st st1)
    {p : BitVec 64} {n : Nat} (hn : 0 < n) (hN : NoWrap p n)
    (hf : SameOutside st1.data.dmem st2.data.dmem (FX p n st1.data))
    (hlvO : ∀ q, q ≠ p → live st2.data.dmem q = live st1.data.dmem q) (bd2 : Body K m st2)
    (sep2 : ∃ dg, Sep K m dg st2.data.dmem)
    (hps : ∀ q, PsBytes st.data.dmem (psP m) q → st2.data.dmem.get? q = st.data.dmem.get? q)
    (kw : ∀ x ∈ keep96, word st2.data.dmem (G m + BitVec.ofNat 64 x) = word st.data.dmem (G m + BitVec.ofNat 64 x))
    (hA : ∀ o ∈ old m st.data.dmem, o.2 ≠ 0 → Apart o.1 o.2 p n)
    (hrbp : st2.data.regs.get64 .rbp = st.data.regs.get64 .rbp) : HK K m seg rl st2 := by
  have kf : ∀ o, 32 + o ∈ keep96 → fw m st2.data.dmem o = fw m st.data.dmem o := fun o ho => by
    unfold fw; rw [aG]; exact kw _ ho
  have own : ∀ v xs, (∀ x, x = 0 ∨ x = 8 ∨ x = 16 → v + x ∈ keep96) →
      vb st.data.dmem (G m + BitVec.ofNat 64 v) ∈ old m st.data.dmem →
      OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs → OwnV m st2.data.dmem (G m + BitVec.ofNat 64 v) xs :=
    fun v xs hk hv hO => hfOwn hK hpre h hn hN hf hlvO hO (fun x hx => kw _ (hk x hx))
      fun hc0 => hA _ hv (by simp only [vb]; omega)
  have sg := a.seg
  have rlv := a.rl
  rw [aG] at sg rlv
  refine ⟨bd2, sep2, a.sgL, a.rlL, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hrbp.trans a.rbp,
    FsZ.keep hps a.fz,
    onp_keep hps (fun o ho => by rcases ho with rfl | rfl | rfl | rfl <;> exact kf _ (by decide)) a.onp⟩
  · rw [aG]; exact own _ _ (by intro x hx; rcases hx with rfl | rfl | rfl <;> decide) (by simp [old, aG]) sg
  · rw [aG]; exact own _ _ (by intro x hx; rcases hx with rfl | rfl | rfl <;> decide) (by simp [old, aG]) rlv
  · exact (kf 32 (by decide)).trans a.sg
  · exact (kf 552 (by decide)).trans a.sl
  · exact (kf 80 (by decide)).trans a.args.ps
  · exact (kf 336 (by decide)).trans a.args.self
  · exact (kf 184 (by decide)).trans a.args.depth
  · exact (kf 136 (by decide)).trans a.args.seg
  · exact (kf 160 (by decide)).trans a.args.inst
  · exact (kf 208 (by decide)).trans a.args.cmp
  · exact (kf 192 (by decide)).trans a.args.cmn

end

end

end X86.Pilot.WitPHead
