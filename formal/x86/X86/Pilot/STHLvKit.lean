module

public import X86.Pilot.STHPost5
public import X86.Code.F.Push_e369d0fd

/-!
# `Hints::push` with liveness: the contract, the kit

`Post`: `HPush.Post` with the new hints' blocks live (not wrapping, data memory, apart from the registry, in it with
their sizes) and every registry entry at data memory outside the old blocks kept. `blks_live`: a hints' blocks are
live (`VecAt.own`); `vp_live`, `pp_live`: a registry entry at data memory outside the old block survives a push
onto a vector (`STPush.VPush`) and `Hints::stream`'s push (`PPq`); `pp_cap0`: the stream that push adds is empty.
`PH K`: the contract at `Hints::push`'s label, a window of `K` bytes.
-/

namespace X86.Pilot.STHLv

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush

@[expose] public section

variable [AllocModel]

/-- **`Hints::push`'s postcondition with liveness.** -/
def Post (K : Nat) (hs : List Strm) (m m' : MachineData) : Prop :=
  HPush.Post K hs m m' ∧
    (∀ r ∈ hBlksOf m'.dmem (HPush.hOf m) (hPush hs (HPush.nameOf m) (vecV m.dmem (HPush.eOf m))), r.2 ≠ 0 →
      NoWrap r.1 r.2 ∧ Mapped m'.dmem r.1 r.2 ∧ Apart r.1 r.2 base size ∧ live m'.dmem r.1 = some r.2) ∧
    (∀ q, (m.dmem.get? q).isSome → ¬InAny (hBlksOf m.dmem (HPush.hOf m) hs) q → live m'.dmem q = live m.dmem q)

/-- **`Hints::push` on the streams with liveness**, at its label. -/
def PH [XHostV] (K : Nat) : Prop := ∀ hs, Spec (Labels.label X86.Code.F.Push_e369d0fd.sym) (HPush.Pre K hs) (Post K hs)

/-- A vector's block, live. -/
theorem own_lv {d : DataMem} {x : BitVec 64} {e : Nat} (h : VecAt d x e) (h0 : (blkR d x e).2 ≠ 0) :
    NoWrap (blkR d x e).1 (blkR d x e).2 ∧ Mapped d (blkR d x e).1 (blkR d x e).2 ∧
      Apart (blkR d x e).1 (blkR d x e).2 base size ∧ live d (blkR d x e).1 = some (blkR d x e).2 := by
  have hc : capAt d x ≠ 0 := fun hc => h0 (by simp only [blkR, blkAt, hc, ↓reduceIte])
  obtain ⟨-, o2, o3, o4, o5, -⟩ := h.own hc
  rw [blk_of hc]
  exact ⟨o4, o3, o5, o2⟩

/-- **The hints' blocks are live.** -/
theorem blks_live {d : DataMem} {v : BitVec 64} {hs : List Strm} (h : HintsAt d v hs) :
    ∀ r ∈ hBlksOf d v hs, r.2 ≠ 0 →
      NoWrap r.1 r.2 ∧ Mapped d r.1 r.2 ∧ Apart r.1 r.2 base size ∧ live d r.1 = some r.2 := by
  obtain ⟨hv, -, he⟩ := hintsAt_iff.mp h
  intro r hr h0
  rw [hBlksOf_eq] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact own_lv hv h0
  obtain ⟨j, hj, hr⟩ := List.mem_flatMap.mp hr
  have hj' := List.mem_range.mp hj
  obtain ⟨n1, -, s1, -, s3⟩ := he j hj'
  rw [cnt_of hj'] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact own_lv n1 h0
  rcases List.mem_cons.mp hr with rfl | hr
  · exact own_lv s1 h0
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
  exact own_lv (s3 k (List.mem_range.mp hk)).1 h0

/-- **A registry entry through a push onto a vector**: at data memory outside the old block. -/
theorem vp_live {r : BitVec 64} {ws : List (BitVec 64)} {d d' : DataMem} {X : BitVec 64 → Prop}
    (vp : STPush.VPush r ws d d' X) {a : BitVec 64} (ha : (d.get? a).isSome)
    (hO : ¬InRange (ptrAt d r) (blkAt d r 24) a) : live d' a = live d a := by
  obtain ⟨vV, vL, -, vNb, -, lv, -⟩ := vp
  have hle := vV.le
  have hc : capAt d' r ≠ 0 := by omega
  refine lv a (fun h0 h => hO ?_) fun h => ?_
  · rw [h]
    unfold InRange
    rw [BitVec.sub_self]
    exact Nat.pos_of_ne_zero h0
  · by_cases ho : InRange (ptrAt d r) (blkAt d r 24) (ptrAt d' r + BitVec.ofNat 64 0)
    · rw [BitVec.add_zero, ← h] at ho
      exact hO ho
    · have := vNb 0 (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide)) ho
      rw [BitVec.add_zero, ← h] at this
      rw [this] at ha
      exact absurd ha (by decide)

/-- **A registry entry through `Hints::stream`'s push**: at data memory outside the old block. -/
theorem pp_live {m1 mS : MachineData} {q : BitVec 64} (pp : PPq m1 mS q) {a : BitVec 64}
    (ha : (m1.dmem.get? a).isSome) (hO : ¬InRange (STStream.ptrM m1) (STStream.blkM m1) a) :
    live mS.dmem a = live m1.dmem a := by
  obtain ⟨-, hq1, hV, hel, nb, -, lv, -, -⟩ := pp
  have hL : lenAt mS.dmem (STStream.vOf m1) = STStream.lenM m1 + 1 := by
    have := congrArg List.length hel
    rw [STPush.elems_len, List.length_append, STStream.xsOf, STPush.elems_len] at this
    simpa using this
  have hle := hV.le
  refine lv a (fun h0 h => hO ?_) (fun h => ?_) fun hn h => ?_
  · rw [h]
    unfold InRange
    rw [BitVec.sub_self]
    exact Nat.pos_of_ne_zero h0
  · by_cases ho : InRange (STStream.ptrM m1) (STStream.blkM m1)
        (ptrAt mS.dmem (STStream.vOf m1) + BitVec.ofNat 64 0)
    · rw [BitVec.add_zero, ← h] at ho
      exact hO ho
    · have := nb 0 (by omega) ho
      rw [BitVec.add_zero, ← h] at this
      rw [this] at ha
      exact absurd ha (by decide)
  · have := (hq1 hn).1.2.1 0 (by omega)
    rw [BitVec.add_zero, ← h] at this
    rw [this] at ha
    exact absurd ha (by decide)

/-- **The stream `Hints::stream`'s push adds has no block.** -/
theorem pp_cap0 {m1 mS : MachineData} {q : BitVec 64} (pp : PPq m1 mS q) :
    blkAt mS.dmem (reg mS .rax) 24 = 0 := by
  obtain ⟨-, -, -, hel, -, -, -, -, hrax⟩ := pp
  have hL : lenAt mS.dmem (STStream.vOf m1) = STStream.lenM m1 + 1 := by
    have := congrArg List.length hel
    rw [STPush.elems_len, List.length_append, STStream.xsOf, STPush.elems_len] at this
    simpa using this
  rw [hL] at hel
  have hj1 := elem_of hel (Nat.lt_succ_self _)
  rw [List.getElem?_append_right (by simp [STStream.xsOf, elems]), show STStream.lenM m1 -
    (STStream.xsOf m1).length = 0 by simp [STStream.xsOf, elems], List.getElem?_cons_zero] at hj1
  obtain ⟨-, -, -, c2, -, -⟩ := ent6v (Option.some.inj hj1)
  rw [hrax, show BitVec.ofNat 64 (48 * STStream.lenM m1 + 24) =
    BitVec.ofNat 64 (48 * STStream.lenM m1) + BitVec.ofNat 64 24 from BitVec.ofNat_add _ _, ← BitVec.add_assoc]
  unfold blkAt capAt
  rw [c2]
  simp

end

end X86.Pilot.STHLv
