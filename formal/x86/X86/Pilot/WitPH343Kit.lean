module

public import X86.Pilot.WitPH333M
public import X86.Pilot.WitPWalksKit
public import X86.Code.F.Prove_a5ef7a26
public import X86.Sym
public import X86.Pilot.WitPH343Cuts

/-!
# `Witness::prove`'s head from 343: what the cuts keep, through a walk, a call and a block's write

`ktKeep`: `KT` from its words, the claim's vectors, `mu` and the two owned vectors kept; `ktWS`, `ktCall`, `ktBW`
through a walk writing a frame range, a walk and a call, a write of a block apart from the owned ones. `hkWSy`:
`HK` through a walk writing a frame range off its words. `ob343_eq`: the owned blocks by their frame words.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept)

@[expose] public section

theorem ab_add (m : MachineData) (a b : Nat) : at' (ab m a) b = ab m (a + b) := by
  unfold ab at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [AllocModel]

/-- **`KT` kept** from its words, the claim's vectors, `mu` and the two owned vectors. -/
theorem ktKeep [XHostV] {m : MachineData} {seg rl : List V} {d d' : DataMem} (a : KT m seg rl d)
    (kf : ∀ x, x = 544 ∨ x = 536 ∨ x = 416 ∨ x = 128 ∨ x = 424 ∨ x = 120 ∨ x = 408 ∨ x = 400 ∨ x = 528 →
      fw m d' x = fw m d x)
    (own : ∀ v xs, v = 1440 ∨ v = 1464 → OwnV m d (ab m v) xs → OwnV m d' (ab m v) xs)
    (mu : esAt d' (ab m 1488) 16 = esAt d (ab m 1488) 16)
    (sk : ∀ c p n xs, (p, c.toNat * 16) ∈ ob343 m d → OwnS m d c p n xs → OwnS m d' c p n xs) :
    KT m seg rl d' := by
  obtain ⟨cp, cw, cmu⟩ := a.kp.claim
  have cw' : OwnV m d (ab m 1464) (firstM (instOf m) seg rl).weights := by
    have e : at' (ab m 1440) 24 = ab m 1464 := ab_add m 1440 24
    rw [← e]; exact cw
  have cmu' : esAt d (ab m 1488) 16 = (firstM (instOf m) seg rl).mu := by
    have e : at' (ab m 1440) 48 = ab m 1488 := ab_add m 1440 48
    rw [← e]; exact cmu
  refine ⟨⟨(kf 544 (by simp)).trans a.kp.o544, (kf 536 (by simp)).trans a.kp.t536,
    own _ _ (.inl rfl) cp, by rw [ab_add]; exact own _ _ (.inr rfl) cw', by rw [ab_add, mu]; exact cmu'⟩, ?_,
    (kf 120 (by simp)).trans a.n120, ?_⟩
  · rw [kf 416 (by simp), kf 128 (by simp), kf 424 (by simp)]
    exact sk _ _ _ _ (by simp [ob343]) a.wws
  · rw [kf 408 (by simp), kf 400 (by simp), kf 528 (by simp)]
    exact sk _ _ _ _ (by simp [ob343]) a.words

omit [AllocModel] in
/-- The owned blocks by their frame words. -/
theorem ob343_eq [XHostV] {m : MachineData} {d d' : DataMem}
    (kf : ∀ x, x = 400 ∨ x = 408 ∨ x = 128 ∨ x = 416 ∨ x = 1440 ∨ x = 1448 ∨ x = 1464 ∨ x = 1472 →
      fw m d' x = fw m d x) : ob343 m d' = ob343 m d := by
  unfold ob343
  rw [kf 400 (by simp), kf 408 (by simp), kf 128 (by simp), kf 416 (by simp),
    vb_fw (kf 1440 (by simp)) (kf 1448 (by simp)), vb_fw (kf 1464 (by simp)) (kf 1472 (by simp))]

end

section
variable [XHostV] [AllocModel]

/-- **`HK` through a walk writing a frame range** off its words. -/
theorem hkWSy {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 : MachineState} (a : HK K m seg rl st) {lo n : Nat} (h : WS m lo n st st1)
    (hlo : lo + n ≤ 64 ∨ (248 ≤ lo ∧ lo + n ≤ 368) ∨ (376 ≤ lo ∧ lo + n ≤ 584) ∨ 864 ≤ lo)
    (hrbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp) : HK K m seg rl st1 := by
  have hh := h.lhi
  have kf : ∀ x, x = 32 ∨ x = 552 ∨ x = 80 ∨ x = 336 ∨ x = 184 ∨ x = 136 ∨ x = 160 ∨ x = 208 ∨ x = 192 ∨
      x = 784 ∨ x = 792 ∨ x = 808 ∨ x = 816 → fw m st1.data.dmem x = fw m st.data.dmem x := fun x hx =>
    hwFw hK hpre h (by omega) (by omega)
  have sg := a.seg
  have rlv := a.rl
  rw [aG] at sg rlv
  refine ⟨hwBody hK hpre a.bd h, hwSep hK hpre h a.sep, a.sgL, a.rlL, ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hrbp.trans a.rbp, FsZ.keep (hwPs hK hpre a.sep h) a.fz,
    onp_keep (hwPs hK hpre a.sep h) (fun o ho => kf o (by omega)) a.onp⟩
  · rw [aG]; exact hwOwn hK hpre h (by decide) (by omega) sg
  · rw [aG]; exact hwOwn hK hpre h (by decide) (by omega) rlv
  · exact (kf 32 (by simp)).trans a.sg
  · exact (kf 552 (by simp)).trans a.sl
  · exact (kf 80 (by simp)).trans a.args.ps
  · exact (kf 336 (by simp)).trans a.args.self
  · exact (kf 184 (by simp)).trans a.args.depth
  · exact (kf 136 (by simp)).trans a.args.seg
  · exact (kf 160 (by simp)).trans a.args.inst
  · exact (kf 208 (by simp)).trans a.args.cmp
  · exact (kf 192 (by simp)).trans a.args.cmn

/-- **`KT` through a walk writing a frame range** off its words and the claim. -/
theorem ktWS {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 : MachineState} (a : KT m seg rl st.data.dmem) {lo n : Nat} (h : WS m lo n st st1)
    (hlo : lo + n ≤ 152 ∨ (168 ≤ lo ∧ lo + n ≤ 432) ∨ (464 ≤ lo ∧ lo + n ≤ 560) ∨ 1776 ≤ lo) :
    KT m seg rl st1.data.dmem := by
  have hh := h.lhi
  refine ktKeep a (fun x hx => hwFw hK hpre h (by omega) (by omega)) (fun v xs hv hO => ?_) ?_ fun c p k xs _ hs => ?_
  · unfold ab at hO ⊢
    rw [aG] at hO ⊢
    exact hwOwn hK hpre h (by omega) (by omega) hO
  · unfold ab
    rw [aG]
    refine StackOpenHead.esAt_congr fun x hx => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hwWord hK hpre h (by omega) (by omega)
  · exact ownS_keep hs (fun i hi => hwHeap hK hpre h (fresh_stk hK hpre (hs.2 (by omega) i hi)))
      fun _ => hwLive hK hpre h _

/-- **`KT` through a walk to a call site and a call** whose slot misses its words and the claim. -/
theorem ktCall {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 st2 : MachineState} (bd : Body K m st) (a : KT m seg rl st.data.dmem)
    (h : CS m 8 st st1) {o n w : Nat} (hx : CXOk K o n w) (ho : (n = 0 ∧ o = 32) ∨ (864 ≤ o ∧ o + n ≤ 1472))
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m o n w st1.data)) (hk : Kept st1.data.dmem st2.data.dmem)
    (hlv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q) :
    KT m seg rl st2.data.dmem := by
  refine ktKeep a (fun x hx' => hcFw hK hpre bd h hx hf (by omega) (by omega) (by omega))
    (fun v xs hv hO => ?_) ?_ fun c p k xs _ hs => ?_
  · unfold ab at hO ⊢
    rw [aG] at hO ⊢
    exact hcOwn hK hpre bd h hx hf hk hlv (by omega) (by omega) (by omega) hO
  · unfold ab
    rw [aG]
    refine StackOpenHead.esAt_congr fun x hx' => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hcWord hK hpre bd h hx hf (by omega) (by omega) (by omega)
  · refine ownS_keep hs (fun i hi => ?_) fun h0' => ?_
    · have hc0 : c.toNat ≠ 0 := by omega
      obtain ⟨-, -, wM, wN, wG⟩ := hs.1.own hc0
      exact hcFresh hK hpre h hx hf (h.k1 _ (wM i hi)) (hs.2 hc0 i hi) (not_inRange_of_apart wG wN base_nw hi)
    · obtain ⟨-, -, wM, -, -⟩ := hs.1.own h0'
      have hp0 := wM 0 (by omega)
      rw [BitVec.add_zero] at hp0
      rw [hlv _ (h.k1 _ hp0), hcWalkLive hK hpre h]

/-- **`KT` through a write of a block** apart from the owned ones. -/
theorem ktBW {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {p : BitVec 64} {n : Nat} {st st1 : MachineState} (a : KT m seg rl st.data.dmem)
    (h : BW m p n st st1) (hA : ∀ r ∈ ob343 m st.data.dmem, n ≠ 0 → r.2 ≠ 0 → Apart r.1 r.2 p n) :
    KT m seg rl st1.data.dmem := by
  refine ktKeep a (fun x hx => bwFw hK hpre h (by omega)) (fun v xs hv hO => ?_) ?_ fun c q k xs hm hs => ?_
  · unfold ab at hO ⊢
    rw [aG] at hO ⊢
    refine bwOwn hK hpre h (by omega) hO fun hc hn => ?_
    have := hA (vb st.data.dmem (G m + BitVec.ofNat 64 (32 + v))) (by
      rcases hv with rfl | rfl <;> simp [ob343, ab, aG]) hn (by simp only [vb]; omega)
    exact this
  · unfold ab
    rw [aG]
    refine StackOpenHead.esAt_congr fun x hx => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact bwWord hK hpre h (by omega)
  · refine ownS_keep hs (fun i hi => h.f1 _ fun hx => ?_) fun _ => bwLive h _
    have hc0 : c.toNat ≠ 0 := by omega
    have hn : n ≠ 0 := fun h0 => by subst h0; exact inRange_zero hx
    obtain ⟨-, -, -, wN, -⟩ := hs.1.own hc0
    exact not_inRange_of_apart (hA _ hm hn (by simp only; omega)) wN h.nw hi hx

end

end

end X86.Pilot.WitPHead
