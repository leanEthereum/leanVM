module

public import X86.Pilot.NodeAggSortEnd2
import all X86.Pilot.NodeAggWalksSort
public meta import X86.Code.F.Node_aggregate_with_457a6d33
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: no raw leanXMSS claim (257 to 273)

The raw header's words at a cut (`rx_word`), `64 nX` as the code computes it (`shl6`, `z_iff`), the frame writes of
the walks to 273 (`safe_lim`, `live_lim`, `w32_keep`); `from257`: with `nX = 0`, walk `wT257` (the empty vector, the
words at 48 and 80) to `reserve`'s call, then 273.
-/

namespace X86.Pilot.NodeAggSortEnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggWalks
open X86.Code.F.Node_aggregate_with_457a6d33

@[expose] public section

theorem shl6 (x : BitVec 64) (hx : x.toNat < 2 ^ 57) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, sc6, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem z_iff (n : Nat) (hn : 64 * n < 2 ^ 63) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 (64 * n)) (BitVec.ofNat 64 0) = decide (n = 0) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  omega

section
variable [XHostV] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

omit [XHostV] in
theorem m174_of {j : Nat} {d : MachineData} (h : L174 m j d) : M174 m d.dmem := ⟨h.ws, h.ne, h.da, h.ls, h.blk⟩

/-- A word of the raw leanXMSS header at a cut is the entry's. -/
theorem rx_word (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {o : Nat} (ho : o + 8 ≤ 24) :
    word st.data.dmem (rxH m + BitVec.ofNat 64 o) = word m.dmem (rxH m + BitVec.ofNat 64 o) :=
  word_congr fun j hj => by
    have h := ro_same hpre hB (r := (rxH m, 24)) (by simp [roL]) (i := o + j) (by dsimp only; omega)
    dsimp only at h
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem rx_n (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) :
    word st.data.dmem (rxH m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nRx m) := by
  rw [rx_word hpre hB (by omega)]
  unfold nRx PushKit.lenAt
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem rx_p (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) :
    word st.data.dmem (rxH m + BitVec.ofNat 64 8) = PushKit.ptrAt m.dmem (rxH m) :=
  rx_word hpre hB (by omega)

/-- The frame a walk to 273 writes is safe. -/
theorem safe_lim (hpre : Pre K Kc F m) {d : DataMem} {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun p => (decide (24 ≤ p.2.1) && decide (p.2.2 ≤ 32)) || (decide (64 ≤ p.2.1) &&
      decide (p.2.2 ≤ 72)) || (decide (80 ≤ p.2.1) && decide (p.2.2 ≤ 88)) || (decide (112 ≤ p.2.1) &&
      decide (p.2.2 ≤ 120)) || (decide (960 ≤ p.2.1) && decide (p.2.2 ≤ 1408))) = true) :
    Safe m d (InLim m lim) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  intro q hx
  obtain ⟨p, hp, a, b⟩ := hx
  have hq := List.all_eq_true.mp hl p hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq
  refine .inl ⟨win_some hpre (by omega) (by omega), ?_⟩
  unfold OkW
  omega

theorem live_lim (hpre : Pre K Kc F m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (InLim m lim)) (hl : lim.all (fun p => decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 1408)) = true) :
    ∀ q, live d' q = live d q := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  exact live_eq hf fun i hi hx =>
    win_reg hpre (by have := (inLim_le hl hx).1; omega) (by have := (inLim_le hl hx).2; omega) i hi rfl

theorem w32_keep (hpre : Pre K Kc F m) {d d' : DataMem} (hf : SameOutside d d' (InLim m limR))
    (h : word d (fa m 32) = rxH m) : word d' (fa m 32) = rxH m := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  refine (keepW hf (by rw [fa_nat hpre (by omega)]; omega) fun q hx => ?_).trans h
  obtain ⟨p, hp, a, b⟩ := hx
  simp only [limR, List.mem_cons, List.not_mem_nil, or_false] at hp
  rw [fa_nat hpre (by omega)]
  rcases hp with rfl | rfl | rfl | rfl <;> (dsimp only at a b; omega)

end

end

end X86.Pilot.NodeAggSortEnd
