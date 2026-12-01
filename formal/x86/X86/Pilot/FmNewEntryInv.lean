module

public import X86.Pilot.FmNewEntryKit

/-!
# `leaf::Formula::new`: the invariant before the first turn

`Inv` after no coordinate: the empty vector (`inv0Z`, no allocation: capacity 0, the dangling pointer), or the fresh
block of `40 len` bytes `__rust_alloc` returned (`inv0A`); the constant `beta`. Also the caller's words (`wsP_of`).
-/

namespace X86.Pilot.FmNew

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg X86.Pilot.RustAllocKit
open X86.Pilot.LeafBalanceModel (Tm Blk Fm)

@[expose] public section

/-- The caller's words from the pushes and the return address. -/
theorem wsP_of {m : MachineData} {d : DataMem}
    (hpu : ∀ q o, (q, o) ∈ pushesN → word d (F m + BitVec.ofNat 64 o) = reg m q)
    (hr : word d (F m + BitVec.ofNat 64 128) = word m.dmem (rspOf m)) : WordsAt d (F m) (wsP m) := by
  intro p hp
  simp only [wsP, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpu .rbx 80 (by simp [pushesN])
  · exact hpu .r12 88 (by simp [pushesN])
  · exact hpu .r13 96 (by simp [pushesN])
  · exact hpu .r14 104 (by simp [pushesN])
  · exact hpu .r15 112 (by simp [pushesN])
  · exact hpu .rbp 120 (by simp [pushesN])
  · exact hr

/-- A pushed register's word, from a walk's frame. -/
theorem pushes_at [Labels] {m : MachineData} {d : DataMem} {E : Env} {S : SState}
    (hw : ∀ o, o + 8 ≤ 152 → word d (F m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval E)
    (hreg : ∀ q, (Sym.reg q).eval E = reg m q) (hpu : pushedN S = true) :
    ∀ q o, (q, o) ∈ pushesN → word d (F m + BitVec.ofNat 64 o) = reg m q := by
  intro q o hp
  have ho : o + 8 ≤ 152 := by
    simp only [pushesN, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have e : loadSym S.mem 0 o 8 = .reg q := beq_iff_eq.mp (List.all_eq_true.mp hpu (q, o) hp)
  rw [hw o ho, e]
  exact hreg q

variable [XHostV] [AllocModel] {K : Nat} {b : Blk}

/-- **No coordinate**: the empty vector, capacity 0. -/
theorem inv0Z {m : MachineData} (hpre : Pre K b m) {d : DataMem}
    (hf : SameOutside m.dmem d fun q => (F m).toNat ≤ q.toNat ∧ q.toNat < (F m).toNat + 128) (hk : Kept m.dmem d)
    (hc : word d (F m + BitVec.ofNat 64 48) = BitVec.ofNat 64 0)
    (hl : word d (F m + BitVec.ofNat 64 64) = BitVec.ofNat 64 0)
    (hkk : FmAdd.kAt d (F m + BitVec.ofNat 64 32) = betaOf m) : Inv K b m 0 d := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geoN hpre
  have hwG := hpre.stk.wG
  have hbN := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbN
  unfold Apart at hwG
  have hcap : capAt d (F m + BitVec.ofNat 64 48) = 0 := by unfold capAt; rw [hc]; rfl
  have hlen : lenAt d (F m + BitVec.ofNat 64 48) = 0 := by
    unfold lenAt; rw [← add_ofNat_add, show 48 + 16 = 64 from rfl, hl]; rfl
  have hblk : blkAt d (F m + BitVec.ofNat 64 48) 40 = 0 := by unfold blkAt; rw [hcap]; rfl
  have hlive : ∀ q, live d q = live m.dmem q := live_eq hf fun j hj h => by
    rw [toNat_add_ofNat _ _ (by omega)] at h
    omega
  refine ⟨⟨by omega, by rw [hcap]; decide, fun h0 => absurd hcap h0⟩, fun t ht => absurd ht (by omega),
    by rw [hlen]; rfl, hkk, ⟨fun i hi => absurd hi (by rw [hblk]; exact Nat.not_lt_zero _), fun h0 => absurd rfl h0,
      fun q _ _ => .inl (hlive q)⟩, hf.mono fun q h => .inl (frame_win hpre h.1 h.2), hk, ?_⟩
  rw [hlen, List.drop_zero]
  have := hpre.cnt
  omega

/-- **No coordinate**, after `__rust_alloc`: the fresh block of `40 len` bytes, length 0. -/
theorem inv0A {m : MachineData} (hpre : Pre K b m) {d2 d3 : DataMem} {p : BitVec 64} (hp0 : p ≠ 0)
    (hn : b.coords.length ≠ 0) (hF : Fresh m.dmem d2 p (40 * b.coords.length))
    (hadd : Adds m.dmem d2 p (40 * b.coords.length))
    (hfr : SameOutside m.dmem d2 fun q => InRange p (40 * b.coords.length) q ∨ InRange base size q ∨
      InRange (WR 128 m) (stack + 32 + 128) q) (hk2 : Kept m.dmem d2)
    (h3 : SameOutside d2 d3 fun q => (F m).toNat ≤ q.toNat ∧ q.toNat < (F m).toNat + 128) (hk3 : Kept d2 d3)
    (hc : word d3 (F m + BitVec.ofNat 64 48) = BitVec.ofNat 64 b.coords.length)
    (hp : word d3 (F m + BitVec.ofNat 64 56) = p) (hl : word d3 (F m + BitVec.ofNat 64 64) = BitVec.ofNat 64 0)
    (hkk : FmAdd.kAt d3 (F m + BitVec.ofNat 64 32) = betaOf m) : Inv K b m 0 d3 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geoN hpre
  have hwG := hpre.stk.wG
  have hbN := base_nw (self := ‹AllocModel›)
  have hlen := hpre.len
  unfold NoWrap at hbN
  unfold Apart at hwG
  have hW : (WR 128 m).toNat = (rspOf m).toNat - (stack + 32 + 128) := toNat_below (by omega)
  have hcap : capAt d3 (F m + BitVec.ofNat 64 48) = b.coords.length := by
    unfold capAt; rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hptr : ptrAt d3 (F m + BitVec.ofNat 64 48) = p := by
    unfold ptrAt; rw [← add_ofNat_add, show 48 + 8 = 56 from rfl, hp]
  have hln : lenAt d3 (F m + BitVec.ofNat 64 48) = 0 := by
    unfold lenAt; rw [← add_ofNat_add, show 48 + 16 = 64 from rfl, hl]; rfl
  have hblk : blkAt d3 (F m + BitVec.ofNat 64 48) 40 = 40 * b.coords.length := by
    unfold blkAt; rw [hcap]; simp only [hn, ↓reduceIte]; omega
  have hlive3 : ∀ q, live d3 q = live d2 q := live_eq h3 fun j hj h => by
    rw [toNat_add_ofNat _ _ (by omega)] at h
    omega
  have hpN := hF.1
  unfold NoWrap at hpN
  have hc40 : b.coords.length * 40 = 40 * b.coords.length := Nat.mul_comm _ _
  refine ⟨⟨by omega, by rw [hcap]; omega, fun h0 => ?_⟩, fun t ht => absurd ht (by omega), by rw [hln]; rfl, hkk,
    ⟨fun i hi _ => ?_, fun h0 => absurd rfl h0, fun q hq _ => ?_⟩, (hfr.trans h3).mono fun q h => ?_, hk2.trans hk3,
    ?_⟩
  · rw [hcap, hptr, hc40]
    refine ⟨hp0, by rw [hlive3, hadd.1], hF.2.2.1.of_kept hk3, hF.1, hF.2.2.2, ?_⟩
    exact apart_of_out hF.1 (by omega) (by decide) fun j hj hin =>
      RustAlloc.not_fresh hF (by rw [← add_ofNat_add]; exact frameN hpre (Kept.refl _) _ (by omega)) hin
  · rw [hptr]
    rw [hblk] at hi
    exact hF.2.1 i hi
  · left
    rw [hlive3]
    exact hadd.2 q (by rw [← hptr]; exact hq (by rw [hblk]; omega))
  · rcases h with (h | h | h) | h
    · exact .inr (.inr (fresh_none hF h))
    · exact .inr (.inl h)
    · left
      rw [inRange_iff (by omega)] at h ⊢
      omega
    · exact .inl (frame_win hpre h.1 h.2)
  · rw [hln, List.drop_zero]
    have := hpre.cnt
    omega

end

end X86.Pilot.FmNew
