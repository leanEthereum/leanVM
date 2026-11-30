module

public import X86.Pilot.NC15Steps7
public import X86.Sym.LaneSimp

/-!
# `combine_rows`' fold block task: a slot turn's kit

A turn's products and slot words as values (`cS0`, `cS1`, `slot0`, `slot1`); a block allocated since the entry apart
from data memory at the entry (`blk_apartM`); a row point through writes in the frame and in slot `t` of the vector
(`rw_keepS`).
-/

namespace X86.Pilot.NC15Steps8

open X86.Sym X86.Cfg X86.Code.F.New_call_28e09140 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Pilot.NC15Steps1
open X86.Pilot.NC15Steps2 X86.Pilot.NC15Steps3 X86.Pilot.NC15Steps5 X86.Pilot.NC15Steps7 X86.Alloc X86.AllocModel

@[expose] public section

theorem cS0 [Labels] (E : Env) (a : Sym) :
    (Sym.vlane (cS a) 0).eval E = (BitVec.clmul (a.eval E) ((Sym.load 1 0 8).eval E)).extractLsb' 0 64 := by
  simp (disch := decide) only [cS, Sym.eval, VSym.eval, VBin.apply, VUn.apply, vlow_vext, lane_vext,
    BitVec.extractLsb'_clmulLanes_at, BitVec.lane_eq_extractLsb', lane_vlow, BitVec.getLsbD_ofNat8_toNat,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd]
  repeat (first | rw [BitVec.extractLsb'_lanes4_0] | rw [BitVec.extractLsb'_lanes4_64])

theorem cS1 [Labels] (E : Env) (a : Sym) :
    (Sym.vlane (cS a) 1).eval E = (BitVec.clmul (a.eval E) ((Sym.load 1 0 8).eval E)).extractLsb' 64 64 := by
  simp (disch := decide) only [cS, Sym.eval, VSym.eval, VBin.apply, VUn.apply, vlow_vext, lane_vext,
    BitVec.extractLsb'_clmulLanes_at, BitVec.lane_eq_extractLsb', lane_vlow, BitVec.getLsbD_ofNat8_toNat,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd]
  repeat (first | rw [BitVec.extractLsb'_lanes4_0] | rw [BitVec.extractLsb'_lanes4_64])

theorem slot0 [Labels] (E : Env) (a : Sym) (o : Nat) :
    (slotS a o 0).eval E = (Sym.vlane (cS a) 0).eval E ^^^ (Sym.load 2 o 8).eval E := by
  simp (disch := decide) only [slotS, Sym.eval, VSym.eval, VBin.apply, VUn.apply, vlow_vext, lane_vext,
    lane_vlow, BitVec.extractLsb'_xor, Nat.reduceMul]
  repeat (first | rw [BitVec.extractLsb'_lanes4_0] | rw [BitVec.extractLsb'_lanes4_64])

theorem slot1 [Labels] (E : Env) (a : Sym) (o : Nat) :
    (slotS a o 1).eval E = (Sym.vlane (cS a) 1).eval E ^^^ (Sym.load 2 (o + 8) 8).eval E := by
  simp (disch := decide) only [slotS, Sym.eval, VSym.eval, VBin.apply, VUn.apply, vlow_vext, lane_vext,
    lane_vlow, BitVec.extractLsb'_xor, Nat.reduceMul]
  repeat (first | rw [BitVec.extractLsb'_lanes4_0] | rw [BitVec.extractLsb'_lanes4_64])

variable [AllocModel]

/-- A block allocated since the entry is apart from a range of data memory at the entry. -/
theorem blk_apartM {m : MachineData} {d : DataMem} {p a : BitVec 64} {n k : Nat} (hB : Blk m d p n) (hn : 0 < n)
    (hm : Mapped m.dmem a k) (hk : 0 < k) (ha : NoWrap a k) : Apart p n a k := by
  have hp := hB.nw
  unfold NoWrap at hp ha
  unfold Apart
  rcases Nat.lt_or_ge (p.toNat + n) (a.toNat + 1) with h1 | h1
  · exact .inl (by omega)
  rcases Nat.lt_or_ge (a.toNat + k) (p.toNat + 1) with h2 | h2
  · exact .inr (by omega)
  exfalso
  rcases Nat.lt_or_ge a.toNat p.toNat with h | h
  · refine blk_notM hB (hm (p.toNat - a.toNat) (by omega)) ?_
    rw [inRange_iff hp, toNat_add_ofNat _ _ (by omega)]
    omega
  · refine blk_notM hB (hm 0 (by omega)) ?_
    rw [inRange_iff hp, BitVec.add_zero]
    omega

/-- A frame byte at `o` is not in a range `avoidL` says the word at `o` misses. -/
theorem notFrL {m : MachineData} (hg : (G m).toNat + 240 ≤ 2 ^ 64) {lim : List (Nat × Nat)} {o : Nat}
    (hav : avoidL [o] lim = true) (ho : o + 8 ≤ 240) {j : Nat} (hj : j < 8) :
    ¬FrL m lim (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  rintro ⟨q, hq, h1, h2⟩
  have hq' := List.all_eq_true.mp (List.all_eq_true.mp hav o (List.mem_singleton_self _)) q hq
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hq'
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h1 h2
  omega

/-- A frame byte is not in a block allocated since the entry. -/
theorem notBlkG {m : MachineData} (hpre : Pre m) {d : DataMem} {p : BitVec 64} {n : Nat} (hB : Blk m d p n)
    {o : Nat} (ho : o < 240) : ¬InRange p n (G m + BitVec.ofNat 64 o) :=
  blk_notM hB ((mapG hpre (Kept.refl m.dmem)).1 o ho)

omit [AllocModel] in
/-- Slot `t` of a block of `32 w` bytes lies in it. -/
theorem slot_in {p q : BitVec 64} {w t : Nat} (hn : NoWrap p (32 * w)) (ht : t < w)
    (h : InRange (p + BitVec.ofNat 64 (32 * t)) 32 q) : InRange p (32 * w) q :=
  h.widen (by omega) hn (by omega)

/-- A frame word through writes in the frame and in slot `t`. -/
theorem wordG_keepS {m : MachineData} (hpre : Pre m) {d d' : DataMem} {p : BitVec 64} (hB : Blk m d p (32 * wA m))
    {t : Nat} (ht : t < wA m) {lim : List (Nat × Nat)}
    (hf : SameOutside d d' (fun q => FrL m lim q ∨ InRange (p + BitVec.ofNat 64 (32 * t)) 32 q)) {o : Nat}
    (hav : avoidL [o] lim = true) (ho : o + 8 ≤ 240) :
    word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) := by
  obtain ⟨_, _, _, hg⟩ := gp hpre
  refine hf.word fun j hj hx => hx.elim (notFrL hg hav ho hj) fun h => ?_
  rw [add_off] at h
  exact notBlkG hpre hB (o := o + j) (by omega) (slot_in hB.nw ht h)

/-- **A row point, through writes in the frame and in slot `t`** that miss the point's words. -/
theorem rw_keepS {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64} {d d' : MachineData} (h : Rw m b p d)
    {t : Nat} (ht : t < wA m) {lim : List (Nat × Nat)}
    (hf : SameOutside d.dmem d'.dmem (fun q => FrL m lim q ∨ InRange (p + BitVec.ofNat 64 (32 * t)) 32 q))
    (hin : inFr lim = true) (hav : avoidL wsO lim = true) (hav2 : avoidL [88, 96, 104, 64, 72, 80] lim = true)
    (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem) (hrg : Rg m d') (hsi : d'.regs.get64 .rsi = d.regs.get64 .rsi)
    (hdi : d'.regs.get64 .rdi = d.regs.get64 .rdi) : Rw m b p d' := by
  have hBk := h.bk
  have hw : wA m ≠ 0 := by omega
  have hB := hBk.acc.blk hw
  have hs := hBk.ge
  have hb := hBk.lt
  have hkm := hBk.bs.cf.kept
  have hav1 : ∀ o ∈ [88, 96, 104, 64, 72, 80], avoidL [o] lim = true := fun o ho => by
    simp only [avoidL, List.all_cons, List.all_nil, Bool.and_true]
    exact List.all_eq_true.mp hav2 o ho
  have hWk : ∀ o ∈ [88, 96, 104, 64, 72, 80],
      word d'.dmem (G m + BitVec.ofNat 64 o) = word d.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    wordG_keepS hpre hB ht hf (hav1 o ho) (by simp at ho; omega)
  have hX : ∀ q, (FrL m lim q ∨ InRange (p + BitVec.ofNat 64 (32 * t)) 32 q) → WOk m d.dmem b q := fun q hq =>
    hq.elim (fun h => .inl (frL_T hpre hin h))
      fun h => .inr (.inr (.inr (.inr ⟨p, hw, slot_in hB.nw ht h, hB, fun b' h1 h2 => hBk.acc.ap b' h1 h2 hw⟩)))
  have hlv : ∀ q, live d'.dmem q = live d.dmem q := MallocKit.live_eq hf fun i hi hq => by
    have b0 := base_nw (self := ‹AllocModel›)
    have kG := hpre.kG
    have k0 := hpre.kNw
    have rg := hB.rg
    have hn := hB.nw
    unfold NoWrap at b0 k0 hn
    unfold Apart at kG rg
    simp only [← Nat.add_assoc] at kG k0
    rcases hq with hq | hq
    · have h1 := frL_T hpre hin hq
      rw [inRange_iff (show (T m).toNat + (stack + 304) ≤ 2 ^ 64 by rw [← Nat.add_assoc]; omega),
        toNat_add_ofNat _ _ (by omega)] at h1
      omega
    · have h1 := slot_in hB.nw ht hq
      rw [inRange_iff hn, toNat_add_ofNat _ _ (by omega)] at h1
      omega
  have hcf : CallFrame m (G m) (ws m) d' := hBk.bs.cf.keep hf (fun q hq j hj hx => by
    have hq8 := ws_le q hq
    have hqo : q.1 ∈ wsO := by rw [← ws_fst]; exact List.mem_map.mpr ⟨q, hq, rfl⟩
    have hav' : avoidL [q.1] lim = true := by
      simp only [avoidL, List.all_cons, List.all_nil, Bool.and_true]
      exact List.all_eq_true.mp hav q.1 hqo
    obtain ⟨_, _, _, hg⟩ := gp hpre
    refine hx.elim (notFrL hg hav' hq8 hj) fun h => ?_
    rw [add_off] at h
    exact notBlkG hpre hB (o := q.1 + j) (by omega) (slot_in hB.nw ht h)) hdf hk
  have hP : ∀ b', sOf m ≤ b' → b' < b → slotP m d'.dmem b' = slotP m d.dmem b' := fun b' h1 h2 =>
    out_keep hpre hkm h1 h2 hb hf hX (o := 8) (by decide)
  refine ⟨⟨hs, hb, ⟨hcf, done_keep hpre hs hb hkm hBk.bs.done hf hX hk (fun b' _ _ _ => hlv _),
    xt_keep hkm hBk.bs.frame hf (fun q hq => ?_), fun q hq => (hlv q).trans (hBk.bs.lv q hq)⟩, hrg,
    ⟨?_, ?_, ?_, hBk.acc.z, fun _ => Blk.keep hB hk (hlv p), fun b' h1 h2 hw' => ?_⟩, ?_⟩, h.lohi, ?_, ?_,
    hsi.trans h.rsi, hdi.trans h.rdi⟩
  · exact hq.elim (fun h => .inl (frL_T hpre hin h))
      fun h => .inr (.inr (.inr ⟨p, hw, slot_in hB.nw ht h, hB, fun b' h1 h2 => hBk.acc.ap b' h1 h2 hw⟩))
  · exact (hWk 88 (by simp)).trans hBk.acc.cap
  · exact (hWk 96 (by simp)).trans hBk.acc.ptr
  · exact (hWk 104 (by simp)).trans hBk.acc.len
  · rw [hP b' h1 h2]; exact hBk.acc.ap b' h1 h2 hw'
  · exact (hWk 64 (by simp)).trans hBk.w64
  · exact (hWk 72 (by simp)).trans h.w72
  · exact (hWk 80 (by simp)).trans h.w80

end

end X86.Pilot.NC15Steps8
