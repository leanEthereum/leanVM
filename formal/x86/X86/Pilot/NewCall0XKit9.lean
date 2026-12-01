module

public import X86.Pilot.NewCall0XKit8
public import X86.Pilot.PushLoopKit

/-!
# `__aggregate_with`'s witness task (`New_call`): `digit_hints`' vector

`digHs_of`: the vector `digit_hints(codeword, 4)` returns over a 58-digit codeword holds `digHs`. `vr_live`,
`vat_new`, `dsep_new`: the registry at data memory kept through `digit_hints` (`VecRel` from no block), its vector a
`VAt` (its block fresh), apart from the hints' blocks. `hat_move2`: the hints `HAt` through a change missing their
header and blocks, their blocks' registry entries kept.
-/

namespace X86.Pilot.NewCall0XKit9

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit8
  X86.Pilot.PushLoopKit

@[expose] public section

theorem digit_lt (x : BitVec 128) (i : Nat) : WotsCodeword.digit x i < 4 := by
  unfold WotsCodeword.digit
  rw [BitVec.toNat_and]
  have := Nat.and_le_right (n := (x >>> (2 * i)).toNat) (m := (BitVec.ofNat 128 3).toNat)
  have h3 : (BitVec.ofNat 128 3).toNat = 3 := rfl
  omega

/-- **`digit_hints`' vector** over a 58-digit codeword in groups of 4 holds `digHs`. -/
theorem digHs_of [XHostV] {mc : MachineData} {d' : DataMem} {v : BitVec 64} {x : BitVec 128} {dm : DataMem}
    (hc : CwAt mc.dmem (DigH.cwOf mc) x) (hl : DigH.lenOf mc = 58) (hs : DigH.szOf mc = 4)
    (hg : ∀ y, DigH.gpE mc.dmem y = DigH.gpE dm y)
    (he : elems d' (ptrAt d' v) 2 (lenAt d' v) = DigH.pre mc (DigH.nG mc)) :
    lenAt d' v = 15 ∧ vecV d' v = digHs dm x := by
  have hn : DigH.nG mc = 15 := by unfold DigH.nG; rw [hl, hs]
  rw [hn] at he
  have hlen : lenAt d' v = 15 := by
    have := congrArg List.length he
    rwa [STPush.elems_len, DigH.pre, List.length_map, List.length_range] at this
  refine ⟨hlen, ?_⟩
  rw [hlen] at he
  unfold vecV
  rw [hlen, elV_of (lo := fun t => DigH.gpE mc.dmem (BitVec.ofNat 64 (DigH.idx mc t))) fun t ht => by
    have := congrArg (·[t]?) he
    simp only [elems, DigH.pre, List.getElem?_map, List.getElem?_range ht, Option.map_some,
      Option.some.injEq] at this
    exact this]
  unfold digHs
  refine List.map_congr_left fun g hg' => ?_
  have hg15 := List.mem_range.mp hg'
  unfold cnt
  rw [hg]
  congr 3
  have hgl : DigH.gl mc g = min 4 (58 - 4 * g) := by unfold DigH.gl; rw [hl, hs, Nat.mul_comm]
  unfold DigH.idx
  rw [hgl]
  have hd := digN_eq (d := mc.dmem) (p := DigH.gs mc g) (n := min 4 (58 - 4 * g))
    (f := fun j => WotsCodeword.digit x (4 * g + j)) (by omega) (fun j hj => by
      have := hc (4 * g + j) (by omega)
      unfold DigH.gs
      rw [hs, BitVec.add_assoc, ← BitVec.ofNat_add, show g * 4 + j = 4 * g + j by omega, this, Option.getD_some,
        UInt8.toNat_ofNat']
      rw [Nat.zero_add]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (digit_lt x _) (by decide)))
    (fun j _ => digit_lt x _) _ (Nat.le_refl _)
  rw [hd.1]
  simp only [Nat.sub_self, Nat.zero_add]

variable [AllocModel] {d0 : DataMem}

/-- **The registry at data memory** kept through a vector's change from no block. -/
theorem vr_live {d d' : DataMem} {v p0 : BitVec 64} {e : Nat} (hr : VecRel d d' v e p0 0) (he : 0 < e) {q : BitVec 64}
    (hq : (d.get? q).isSome) : live d' q = live d q := by
  rcases hr.lv q (fun h => absurd rfl h) (fun hc heq => by
      have := hr.nb 0 (Nat.mul_pos (Nat.pos_of_ne_zero hc) he) not_in0
      rw [BitVec.add_zero, ← heq] at this
      rw [this] at hq
      exact absurd hq (by decide)) with h | ⟨-, h⟩
  · exact h
  · rcases h with h | h
    · rw [h] at hq; exact absurd hq (by decide)
    · exact absurd h not_in0

/-- **The vector from no block** a `VAt`: its block fresh. -/
theorem vat_new {d d' : DataMem} {v p0 : BitVec 64} {es : List V} (hr : VecRel d d' v 16 p0 0) (hk : Kept d0 d)
    (hes : vecV d' v = es) : VAt d0 d' v es :=
  ⟨hr.vec, hes, fun h0 => by
    obtain ⟨-, o2, o3, o4, o5, -⟩ := hr.vec.own h0
    exact ⟨Nat.mul_pos (Nat.pos_of_ne_zero h0) (by decide), o4, o3, o5,
      fun j hj => STPush.none_of_kept hk (hr.nb j hj not_in0), o2⟩⟩

/-- **The vector from no block** apart from the hints' blocks (data memory before). -/
theorem dsep_new {d1 d d' : DataMem} {v e p0 : BitVec 64} {hs : List Strm} (H : HAt d0 d1 v hs) (hk : Kept d1 d)
    (hbl : hBlksOf d' v hs = hBlksOf d1 v hs) (hr : VecRel d d' e 16 p0 0) : DSep d' v e hs := fun x hx hne hc => by
  rw [hbl] at hx
  have fb := H.2.2 x hx hne
  obtain ⟨-, -, -, o4, -, -⟩ := hr.vec.own hc
  exact apart_fresh (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide)) fb.pos o4 (fun j hj => hr.nb j hj not_in0)
    (fb.map.of_kept hk)

/-- **The hints** through a change missing their header and blocks, their blocks' registry entries kept. -/
theorem hat_move2 {d d' : DataMem} {v : BitVec 64} {hs : List Strm} (h : HAt d0 d v hs) {Y : BitVec 64 → Prop}
    (hf : SameOutside d d' Y) (hv : ∀ k < 24, ¬Y (v + BitVec.ofNat 64 k))
    (hB : ∀ r ∈ hBlksOf d v hs, r.2 ≠ 0 → ∀ k < r.2, ¬Y (r.1 + BitVec.ofNat 64 k))
    (hlv : ∀ r ∈ hBlksOf d v hs, r.2 ≠ 0 → live d' r.1 = live d r.1) :
    HAt d0 d' v hs ∧ hBlksOf d' v hs = hBlksOf d v hs := by
  obtain ⟨hH, hS, hF⟩ := h
  have hsep : Sep (hBlksOf d v hs) := (List.pairwise_cons.mp hS).2
  have hbk : ∀ r ∈ hBlksOf d v hs, STHPush.BK d d' r := fun r hr hne =>
    ⟨fun k hk => hf _ (hB r hr hne k hk), hlv r hr hne⟩
  obtain ⟨hH', he⟩ := STHPush.hints_keep hH hsep (fun k hk => hf _ (hv k hk)) hbk
  refine ⟨⟨hH', by rw [he]; exact hS, fun x hx hne => ?_⟩, he⟩
  rw [he] at hx
  have fb := hF x hx hne
  have hk := hbk x hx hne
  exact ⟨fb.pos, fb.nw, fun j hj => by rw [hk.1 j hj]; exact fb.map j hj, fb.rg, fb.fresh,
    by rw [hk.2]; exact fb.lv⟩

end

end X86.Pilot.NewCall0XKit9
