module

public import X86.Pilot.FvPPgOk
import all Kraken.Mem

/-!
# `leanvm_fv_prove`'s guest: the program's drop at 556, the kit

What the steps from 512 to 556 change, bytes data memory before kept (`FzW`, `fzw_from`); a safe byte data memory is
outside it (`safe_keep`); the facts of a pending `free` or `Drop4` (`fd_foot`, `fd_blk`); a fresh block's `free`
pending (`frP_ok`), appended (`Own.snoc`); `w554`'s first nine bytes (`b554`).
-/

namespace X86.Pilot.FvPHd

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPHdWalks X86.Pilot.FvPOut
open X86.Pilot.DropCoord (szOf)

@[expose] public section

/-- Words read through equal bytes. -/
theorem word_shift {d d' : DataMem} {a a' : BitVec 64}
    (h : ∀ i < 8, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : word d' a' = word d a := by
  unfold word Mem.loadInt Mem.loadBytes
  rw [List.map_congr_left fun i hi => h i (List.mem_range.mp hi)]

theorem wordN_shift {d d' : DataMem} {a a' : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    wordN d' a' n = wordN d a n := by
  unfold wordN Mem.loadInt Mem.loadBytes
  rw [List.map_congr_left fun i hi => h i (List.mem_range.mp hi)]

theorem byteOf_b01 (y : BitVec 64) : byteOf (Sym.bytesOf y 0 1) 0 = byteOf y 0 := by
  rw [byteOf_mod, byteOf_mod]
  unfold Sym.bytesOf
  simp [BitVec.toNat_ofNat]

section
variable [XHost] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- `Fz` but the bytes not data memory at the entry. -/
def FzW (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (W K m) (stack + K - frame) q ∨ InRange (fa m 1920) 120 q ∨ InRange (fa m 11792) 232 q ∨
    InRange (fa m 6152) 232 q ∨ InRange base size q

omit [XHost] in
theorem fzw_of {q : BitVec 64} (h : Fz K m q) (hs : (m.dmem.get? q).isSome) : FzW K m q := by
  rcases h with h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))
  · rw [h] at hs; cases hs

theorem fzw_lo (hpre : Pre K Kn M m) {q : BitVec 64} (h1 : (rspOf m).toNat - (stack + K) ≤ q.toNat)
    (h2 : q.toNat < (rspOf m).toNat - 19656) : FzW K m q := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  exact .inl (by rw [inRange_iff (by unfold frame; rw [n4]; omega), n4]; unfold frame; omega)

theorem fzw_in (hpre : Pre K Kn M m) {o n : Nat} (ho : 1920 ≤ o ∧ o + n ≤ 2040 ∨ 6152 ≤ o ∧ o + n ≤ 6384 ∨
    11792 ≤ o ∧ o + n ≤ 12024) {q : BitVec 64} (h : InRange (fa m o) n q) : FzW K m q := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hf := FvPNode.fa_nat hpre (o := o) (by omega)
  have f1 := FvPNode.fa_nat hpre (o := 1920) (by omega)
  have f2 := FvPNode.fa_nat hpre (o := 6152) (by omega)
  have f3 := FvPNode.fa_nat hpre (o := 11792) (by omega)
  rw [inRange_iff (by rw [hf]; omega), hf] at h
  rcases ho with ho | ho | ho
  · exact .inr (.inl (by rw [inRange_iff (by rw [f1]; omega), f1]; omega))
  · exact .inr (.inr (.inr (.inl (by rw [inRange_iff (by rw [f2]; omega), f2]; omega))))
  · exact .inr (.inr (.inl (by rw [inRange_iff (by rw [f3]; omega), f3]; omega)))

/-- **The walk's and `Program::from`'s writes**: `FzW` or bytes not data memory before. -/
theorem fzw_from (hpre : Pre K Kn M m) {d : DataMem} {mc d' : MachineData}
    (ha : AtFrom m d mc) (hso : SameOutside mc.dmem d'.dmem (fun q => InRange (IsaFrom.outOf mc) 160 q ∨
      InRange (IsaFrom.outOf mc + BitVec.ofNat 64 224) 4 q ∨ InRange (IsaFrom.K mc) (stack + 1800) q ∨
      InRange base size q ∨ mc.dmem.get? q = none)) :
    SameOutside d d'.dmem (fun q => FzW K m q ∨ d.get? q = none) := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  unfold frame at hkl
  have h8 := FvPNode.g8_nat hpre
  have hkk := k_nat hpre ha.rsp
  refine (ha.wr.trans hso).mono fun q hq => ?_
  rcases hq with (h | h) | h | h | h | h | h
  · rw [inRange_iff (by rw [h8]; omega_only [n2, n3, hkl, hkn]), h8] at h
    exact .inl (fzw_lo hpre (by omega_only [h, n2, hkl, hkn]) (by omega_only [h, n2, hkl, hkn]))
  · exact .inl (fzw_in hpre (o := 1920) (n := 120) (.inl ⟨Nat.le_refl _, Nat.le_refl _⟩) h)
  · rw [show IsaFrom.outOf mc = fa m 11792 from ha.rdi] at h
    exact .inl (fzw_in hpre (o := 11792) (n := 160) (.inr (.inr ⟨Nat.le_refl _, by decide⟩)) h)
  · rw [show IsaFrom.outOf mc = fa m 11792 from ha.rdi, FvPNode.fa_add] at h
    exact .inl (fzw_in hpre (o := 11792 + 224) (n := 4) (.inr (.inr ⟨by decide, by decide⟩)) h)
  · rw [inRange_iff (by rw [hkk]; omega_only [n2, n3, hkl, hkn]), hkk] at h
    exact .inl (fzw_lo hpre (by omega_only [h, n2, hkl, hkn]) (by omega_only [h, n2, hkl, hkn]))
  · exact .inl (.inr (.inr (.inr (.inr h))))
  · exact .inr (ByteVecKit.none_of_kept ha.kept h)

/-- A safe byte outside its frame part, data memory at `d`, is outside `FzW` and data memory. -/
theorem safe_keep (hpre : Pre K Kn M m) {lo n : Nat} {q : BitVec 64} (hs : Safe K m lo n q)
    (hlo : ¬InRange (fa m lo) n q) {d : DataMem} (hq : (d.get? q).isSome) : ¬(FzW K m q ∨ d.get? q = none) := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have f1 := FvPNode.fa_nat hpre (o := 1920) (by omega)
  have f2 := FvPNode.fa_nat hpre (o := 6152) (by omega)
  have f3 := FvPNode.fa_nat hpre (o := 11792) (by omega)
  rintro (h | h)
  · rcases h with h | h | h | h | h
    · exact FvPPg.safe_out hpre hs hlo (Nat.le_refl _) (by unfold frame; rw [n4]; omega) h
    · exact FvPPg.safe_out hpre hs hlo (by rw [f1, n4]; omega) (by rw [f1]; omega) h
    · exact FvPPg.safe_out hpre hs hlo (by rw [f3, n4]; omega) (by rw [f3]; omega) h
    · exact FvPPg.safe_out hpre hs hlo (by rw [f2, n4]; omega) (by rw [f2]; omega) h
    · exact hs.2 h
  · rw [h] at hq; cases hq

/-- A pending `free` or `Drop4`'s bytes: data memory, safe. -/
theorem fd_foot {d : MachineData} {p : Pd} (hp : (∃ a, p = frP a) ∨ ∃ a n, p = d4P a n) (ho : PdOk K m d p) :
    ∀ x ∈ p.C.foot (vm m d p), ∀ i < x.2, (d.dmem.get? (x.1 + BitVec.ofNat 64 i)).isSome ∧
      Safe K m 0 0 (x.1 + BitVec.ofNat 64 i) := by
  intro x hx i hi
  rcases hp with ⟨a, rfl⟩ | ⟨a, n, rfl⟩
  · refine ⟨?_, ho.foot x hx i hi⟩
    rw [free_foot, List.mem_singleton] at hx
    subst hx
    exact (FvPPg.free_own ho).2.2.1 i hi
  · refine ⟨?_, ho.foot x hx i hi⟩
    have hq : Drop4.Pre (vm m d (d4P a n)) := ho.q
    rw [d4_foot] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have := hq.core.tMap
      unfold DropSeq.pM Drop4.N DropSeq.nM at this
      rw [vm_rdi, vm_rsi] at this
      exact this i hi
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hq.jMap i hi
      · exact (FvPPg.d4_own ho hx).2.2.1 i hi

/-- A pending `free` or `Drop4`'s blocks: owned. -/
theorem fd_blk {d : MachineData} {p : Pd} (hp : (∃ a, p = frP a) ∨ ∃ a n, p = d4P a n) (ho : PdOk K m d p) :
    ∀ b ∈ p.C.blk (vm m d p), b.1 ≠ 0 ∧ live d.dmem b.1 = some b.2 ∧ Mapped d.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧
      Apart b.1 b.2 base size := by
  intro b hb
  rcases hp with ⟨a, rfl⟩ | ⟨a, n, rfl⟩
  · rw [FvPNode.free_blk, List.mem_singleton] at hb
    subst hb
    exact FvPPg.free_own ho
  · rw [d4_blk] at hb
    exact FvPPg.d4_own ho hb

/-- **A fresh block's `free` pending**: live, not data memory at the entry, data memory now. -/
theorem frP_ok (hpre : Pre K Kn M m) {d : MachineData} (hk : Kept m.dmem d.dmem) (hdf : d.df = false)
    {a : BitVec 64} {n : Nat} (ha0 : a ≠ 0) (hlv : live d.dmem a = some n) (hn : 0 < n)
    (hfr : ∀ i < n, m.dmem.get? (a + BitVec.ofNat 64 i) = none) (hmp : Mapped d.dmem a n) (hnw : NoWrap a n)
    (hg : Apart a n base size) : PdOk K m d (frP a) := by
  obtain ⟨n1, n2, n3, n4, n5, -, -, n8, -⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  unfold frame at hkl
  have hsz : szOf d.dmem a = n := by unfold szOf; rw [hlv]; rfl
  have g8 := FvPNode.g8_nat hpre
  have e1 : reg (vm m d (frP a)) .rdi = a := vm_rdi _ _ _
  have hw : (Alloc.win (vm m d (frP a))).toNat = (rspOf m).toNat - 19664 - stack := by
    unfold Alloc.win; rw [vm_rsp, toNat_below (by rw [g8]; omega), g8]
  have sw := FvPPg.sub_win hpre hk (w := Alloc.win (vm m d (frP a))) (k := stack + 8) (by rw [hw, n4]; omega)
    (by rw [hw]; omega)
  have swe := FvPPg.sub_win hpre (Kept.refl _) (w := Alloc.win (vm m d (frP a))) (k := stack + 8)
    (by rw [hw, n4]; omega) (by rw [hw]; omega)
  have hq : freeQ (vm m d (frP a)) := by
    refine ⟨⟨by rw [vm_rsp, g8]; omega, by rw [vm_dmem]; exact sw.1, sw.2.1, sw.2.2, by rw [vm_df]; exact hdf⟩, ?_⟩
    rw [e1, vm_dmem, hsz]
    exact ⟨ha0, hlv, hmp, hnw, hg, ByteVecKit.fresh_apart hfr hnw swe.1 hn (by omega)⟩
  refine ⟨hq, fun r hr => ?_, ?_, .inl rfl, Nat.zero_le _, fun x hx i hi => ?_, fun b hb i hi => ?_⟩
  · have : r ∈ [Reg64.rdi] := hr
    exact .inl (List.mem_singleton.mp this)
  · show stack + frame + 16 ≤ stack + K
    unfold frame; omega
  · rw [free_foot, List.mem_singleton] at hx
    subst hx
    dsimp only at hi
    rw [hsz] at hi
    refine ⟨.inr (.inl (hfr i hi)), fun h => ?_⟩
    have hai : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat a i (by unfold NoWrap at hnw; omega)
    rw [inRange_iff n8, hai] at h
    unfold Apart at hg
    omega
  · rw [FvPNode.free_blk, List.mem_singleton] at hb
    subst hb
    dsimp only at hi
    rw [hsz] at hi
    exact hfr i hi

omit [XHost] in
/-- A pending drop appended. -/
theorem Own.snoc {d : MachineData} {L : List Pd} {q : Pd} (h : Own K m d L) (hq : PdOk K m d q)
    (hs : ∀ p ∈ L, PSep m d p q) : Own K m d (L ++ [q]) := by
  refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨h.sep, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact h.ok p hp
    · rw [List.mem_singleton.mp hp]; exact hq
  · rw [List.mem_singleton.mp hb]; exact hs a ha

/-- **`w554`'s first nine bytes**: R14's eight, RBP's low byte. -/
theorem b554 (hpre : Pre K Kn M m) {d2 d3 : MachineData} (hk2 : Kept m.dmem d2.dmem)
    (hm3 : Match (E m d2 0) w554.S0 d3) {d' : DataMem}
    (h14 : ∀ t < 8, byteOf (reg d2 .r14) t = (d'.get? (fa m (11792 + t))).getD 0)
    (hbp : byteOf (reg d2 .rbp) 0 = (d'.get? (fa m 11800)).getD 0) (hmp : Mapped d' (fa m 11792) 9) :
    ∀ t < 9, d3.dmem.get? (fa m (6152 + t)) = d'.get? (fa m (11792 + t)) := by
  have hwf := E_wf hpre hk2 (0 : BitVec 64)
  ok_split f554 with _sp _rg _ww l1 l2
  have hb0 : (E m d2 0).regions[0]? = some (G m - 16#64, 19680) := rfl
  have hd : ∀ t < 9, d'.get? (fa m (11792 + t)) = some ((d'.get? (fa m (11792 + t))).getD 0) := fun t ht => by
    have := hmp t ht
    rw [FvPNode.fa_add] at this
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp this
    rw [hy]; rfl
  have hg : ∀ t < 9, d3.dmem.get? (fa m (6152 + t)) = some (memByteD (E m d2 0) w554.S0.mem 0 (G m - 16#64)
      (6168 + t)) := fun t ht => by
    rw [← fa_ptr, show 6152 + t + 16 = 6168 + t by omega, hm3.mem 0 _ 19680 hb0 _ (by omega),
      memByte_eq hwf hb0 (by omega)]
  intro t ht
  rw [hg t ht, hd t ht]
  by_cases h8 : t < 8
  · rw [← Match.byteOf_loadSym hm3 hwf hb0 (o := 6168) (n := 8) (by omega) (by omega) h8, l1, ← h14 t h8]
    rfl
  · obtain rfl : t = 8 := by omega
    rw [show 6168 + 8 = 6176 + 0 from rfl, ← Match.byteOf_loadSym hm3 hwf hb0 (o := 6176) (n := 1) (by omega)
      (by omega) (by omega), l2, show 11792 + 8 = 11800 from rfl, ← hbp]
    show some (byteOf (Sym.bytesOf (ext .W8 (low .W8 (reg d2 .rbp))) 0 1) 0) = _
    rw [byteOf_b01, byteOf_trunc _ _ (by decide)]

end

end

end X86.Pilot.FvPHd
