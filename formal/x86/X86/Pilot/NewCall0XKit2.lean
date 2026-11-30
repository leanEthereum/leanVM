module

public import X86.Pilot.NewCall0XKit
public import X86.Pilot.STHKeep
public import X86.Pilot.NewCall0XCopy

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's tables through walks

The hints (`HAt`) through any change of bytes that were data memory at the head, missing their header (`hat_move`);
the frame's word tables at `SP m` (`ws_walk`), the hints at `SP m + 176` (`hat_walk`) through a walk writing the frame;
a walk's byte copies inside the frame (`cw_copy`, `bytes_copy`, decided by `copyX`); a one-byte load (`load1`).
-/

namespace X86.Pilot.NewCall0XKit2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XCopy

@[expose] public section

/-- A one-byte load of the environment. -/
theorem load1 [Labels] (E : Env) (r off : Nat) :
    E.load r off 1 = BitVec.ofNat 64 ((E.mem0.get? (E.base r + BitVec.ofNat 64 off)).getD 0).toNat := by
  show BitVec.ofInt 64 (Int.ofBytes [(E.mem0.get? (E.base r + BitVec.ofNat 64 (off + 0))).getD 0]) = _
  rw [ofBytes_natCast, BitVec.ofInt_natCast, Nat.add_zero]
  show BitVec.ofNat 64 (Nat.ofBytes [] * 256 + _) = _
  rw [show Nat.ofBytes [] = 0 from rfl, Nat.zero_mul, Nat.zero_add]

/-- **A byte copy** of a walk, from region 0 to region 0, decided by `copyX`. -/
theorem copy0 [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {b : BitVec 64} {sz : Nat}
    (hb : E.regions[0]? = some (b, sz)) {dO sO n : Nat} (h : copyX S.mem 0 dO 0 sO n = true) (hd : dO + n ≤ sz)
    {j : Nat} (hj : j < n) :
    d.dmem.get? (b + BitVec.ofNat 64 dO + BitVec.ofNat 64 j) =
      some ((E.mem0.get? (b + BitVec.ofNat 64 sO + BitVec.ofNat 64 j)).getD 0) := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact NewCall0XCopy.Match.copyX hm h hb hd hb hj

/-- A codeword segment through a walk's copy. -/
theorem cw_copy [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {b : BitVec 64} {sz : Nat}
    (hb : E.regions[0]? = some (b, sz)) {dO sO s n : Nat} (h : copyX S.mem 0 dO 0 sO n = true) (hd : dO + n ≤ sz)
    {x : BitVec 128} (hc : CwSeg E.mem0 (b + BitVec.ofNat 64 sO) x s n) :
    CwSeg d.dmem (b + BitVec.ofNat 64 dO) x s n := fun j hj => by
  rw [copy0 hm hb h hd hj, hc j hj]
  rfl

/-- Bytes through a walk's copy. -/
theorem bytes_copy [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {b : BitVec 64} {sz : Nat}
    (hb : E.regions[0]? = some (b, sz)) {dO sO n : Nat} (h : copyX S.mem 0 dO 0 sO n = true) (hd : dO + n ≤ sz) :
    bytesOf d.dmem (b + BitVec.ofNat 64 dO) n = bytesOf E.mem0 (b + BitVec.ofNat 64 sO) n := by
  unfold bytesOf
  refine List.map_congr_left fun j hj => ?_
  rw [copy0 hm hb h hd (List.mem_range.mp hj)]
  rfl

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **The hints through a change of bytes that were data memory at the head**, missing their header. -/
theorem hat_move {d d' : DataMem} {v : BitVec 64} {hs : List Strm} (h : HAt d0 d v hs) {Y : BitVec 64 → Prop}
    (hf : SameOutside d d' Y) (hv : ∀ k < 24, ¬Y (v + BitVec.ofNat 64 k)) (hY : ∀ q, Y q → (d0.get? q).isSome)
    (hlv : ∀ q, d0.get? q = none → live d' q = live d q) : HAt d0 d' v hs := by
  obtain ⟨hH, hS, hF⟩ := h
  have hsep : Sep (hBlksOf d v hs) := (List.pairwise_cons.mp hS).2
  have hbk : ∀ r ∈ hBlksOf d v hs, STHPush.BK d d' r := fun r hr hne => by
    have fb := hF r hr hne
    refine ⟨fun k hk => hf _ fun hy => ?_, hlv _ (by have := fb.fresh 0 fb.pos; rwa [BitVec.add_zero] at this)⟩
    have := hY _ hy
    rw [fb.fresh k hk] at this
    exact absurd this (by decide)
  obtain ⟨hH', he⟩ := STHPush.hints_keep hH hsep (fun k hk => hf _ (hv k hk)) hbk
  refine ⟨hH', by rw [he]; exact hS, fun x hx hne => ?_⟩
  rw [he] at hx
  have fb := hF x hx hne
  have hk := hbk x hx hne
  exact ⟨fb.pos, fb.nw, fun j hj => by rw [hk.1 j hj]; exact fb.map j hj, fb.rg, fb.fresh,
    by rw [hk.2]; exact fb.lv⟩

/-- A walk's ranges in region 0: inside the frame. -/
def inF (lim : List (Nat × Nat × Nat)) : Bool := lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ 3392)

/-- A walk's ranges miss the words of a table at `SP m` (offset 16 in the frame). -/
def tblLim (tbl : List (Nat × BitVec 64)) (lim : List (Nat × Nat × Nat)) : Bool :=
  tbl.all fun p => decide (p.1 + 24 ≤ 3392) &&
    lim.all fun q => decide (q.2.2 ≤ 16 + p.1) || decide (24 + p.1 ≤ q.2.1)

/-- The registry through a walk's writes in the frame. -/
theorem live_walk (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' fun q => ∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hl : inF lim = true) : live d' = live d :=
  live_congr fun j hj => hf _ fun ⟨p, hp, h1, h2⟩ => by
    have := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by omega) j hj rfl

/-- **A table at `SP m` through a walk's writes**. -/
theorem ws_walk (hpre : Pre m) {d d' : DataMem} {tbl : List (Nat × BitVec 64)} (h : WordsAt d (SP m) tbl)
    {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' fun q => ∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hl : tblLim tbl lim = true) : WordsAt d' (SP m) tbl := fun p hp => by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  have hq := List.all_eq_true.mp hl p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hq
  have hw := h p hp
  rw [sp_r] at hw ⊢
  refine (keepW hf (by rw [r_off hpre (by omega)]; omega) fun q ⟨l, hl', h1, h2⟩ => ?_).trans hw
  rw [r_off hpre (by omega)]
  have := hq.2 l hl'
  omega

/-- **The hints at `SP m + 176` through a walk's writes** in the frame, missing the header. -/
theorem hat_walk (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {d' : DataMem} {hs : List Strm}
    (h : HAt d0 st.data.dmem (SP m + BitVec.ofNat 64 176) hs) {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside st.data.dmem d' fun q =>
      ∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hl : lim.all (fun q => decide (q.2.2 ≤ 3392) && (decide (q.2.2 ≤ 192) || decide (216 ≤ q.2.1))) = true)
    (hlv : live d' = live st.data.dmem) : HAt d0 d' (SP m + BitVec.ofNat 64 176) hs := by
  obtain ⟨g0, -, g2, g3, g4, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hl' : ∀ q ∈ lim, q.2.2 ≤ 3392 ∧ (q.2.2 ≤ 192 ∨ 216 ≤ q.2.1) := fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at this
    exact this
  have hM := part_ok (z_d0 hpre hB) hpre.kNw (Kept.refl _) (b := R m) (n := 3392) (by omega) (by omega)
  refine hat_move h hf (fun k hk ⟨l, hl'', h1, h2⟩ => ?_) (fun q ⟨l, hl'', h1, h2⟩ => ?_) fun q _ => by rw [hlv]
  · rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add, r_off hpre (by omega)] at h1 h2
    have := hl' l hl''
    omega
  · have := hl' l hl''
    have e := inRange_at (R m) q
    have hq : (q - R m).toNat < 3392 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
      omega
    rw [← e]
    exact hM.1 _ hq

end

end X86.Pilot.NewCall0XKit2
