module

public import X86.Pilot.LeafBalanceL779Kit
public import X86.Pilot.LeafBalanceLayerChi
public import X86.Pilot.LeafBalanceLayerPs

/-!
# `prove_balance`: a call to `free` from the body

An owned block `(p, n)` freed by a call from the frame's base (RSP `B - 8`) after a walk that wrote `FW m lim` in the
frame: `free`'s precondition (`freePre`), and after it (`afterFree`) what every cut keeps (`Body`), the bytes written
(`FrX`: the walk's, the block, the registry, `free`'s window below the frame), the registry kept at every other
byte (`LiveK`), the other owned blocks kept (`Own.erase`). `Own.sub`: `Own` of a sublist.
-/

namespace X86.Pilot.LeafBalanceFree

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes PSOk)

@[expose] public section

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

omit [XHostV] in
/-- **`Own` of a sublist.** -/
theorem Own.sub {d : DataMem} {rs rs' : List (BitVec 64 × Nat)} (h : Own K m d rs) (hs : rs'.Sublist rs) :
    Own K m d rs' :=
  ⟨fun r hr => h.live r (hs.subset hr), fun r hr => h.new r (hs.subset hr),
    h.sep.sublist (hs.append_right _), fun r hr => h.ps r (hs.subset hr), fun r hr => h.pc r (hs.subset hr)⟩

omit [XHostV] in
/-- The owned blocks around one are apart from it. -/
theorem Own.around {d : DataMem} {A B' : List (BitVec 64 × Nat)} {p : BitVec 64} {n : Nat}
    (h : Own K m d (A ++ (p, n) :: B')) : ∀ r ∈ A ++ B', SepR r (p, n) := by
  have hs := h.sep
  rw [List.append_assoc, List.pairwise_append, List.cons_append, List.pairwise_cons] at hs
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact hs.2.2 r hr (p, n) (List.mem_cons_self ..)
  · exact sepR_symm (hs.2.1.1 r (List.mem_append_left _ hr))

omit [XHostV] [AllocModel] in
/-- A byte of a range is the range's base plus its offset. -/
theorem at_off {p q : BitVec 64} : p + BitVec.ofNat 64 (q - p).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- The bytes a free's step writes: the walk's in the frame, the block, the registry, `free`'s window. -/
def FrX (m : MachineData) (lim : List (Nat × Nat × Nat)) (p : BitVec 64) (n : Nat) (d1 : MachineData)
    (q : BitVec 64) : Prop :=
  FW m lim q ∨ InRange p n q ∨ InRange base size q ∨ InRange (win d1) stack q

omit [XHostV] in
/-- A vector's block's entry kept from the registry kept at data memory, its block agreeing. -/
theorem vecLive {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e) (he : 0 < e)
    (hb : Ag d d' (ptrAt d v) (capAt d v * e)) (hl : LiveK d d') :
    capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v) := fun hc => by
  obtain ⟨-, o2, o3, -⟩ := h.own hc
  have hn : 0 < capAt d v * e := Nat.mul_pos (Nat.pos_of_ne_zero hc) he
  have hs : (d.get? (ptrAt d v)).isSome := by have := o3 0 hn; rwa [BitVec.add_zero] at this
  have hs' : (d'.get? (ptrAt d v)).isSome := by have := hb.mapped o3 0 hn; rwa [BitVec.add_zero] at this
  exact hl _ hs hs' (by rw [o2]; simp)

omit [XHostV] in
/-- **The prover state's vectors** through a change keeping their headers, their blocks and the registry. -/
theorem psOk_ag {d d' : DataMem} {p : BitVec 64} (h : PSOk d p)
    (hh : ∀ q, InRange (at' p 232) 48 q → d'.get? q = d.get? q) (hb : ∀ q, PsCap d p q → d'.get? q = d.get? q)
    (hl : LiveK d d') : PSOk d' p := by
  have e : at' (at' p 232) 24 = at' p 256 := by simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have c1 := StackOpenPs.word_in (o := 0) (by decide) hh
  have c2 := StackOpenPs.word_in (o := 24) (by decide) hh
  obtain ⟨p1, l1⟩ := StackOpenPs.hdr_in (o := 0) (by decide) hh
  obtain ⟨p2, l2⟩ := StackOpenPs.hdr_in (o := 24) (by decide) hh
  rw [LeafBalancePsKit.at_zero'] at c1 p1 l1
  rw [e] at c2 p2 l2
  have b1 : Ag d d' (ptrAt d (at' p 232)) (capAt d (at' p 232) * 16) := fun q hq => hb q (.inl (by
    rw [Nat.mul_comm]; exact hq))
  have b2 : Ag d d' (ptrAt d (at' p 256)) (capAt d (at' p 256) * 24) := fun q hq => hb q (.inr (by
    rw [Nat.mul_comm]; exact hq))
  exact ⟨vecAt_move h.stream (by decide) c1 p1 (Nat.le_of_eq l1) (vecLive h.stream (by decide) b1 hl) b1
      fun hc => (h.stream.own hc).2.2.2.2.2,
    vecAt_move h.merkle (by decide) c2 p2 (Nat.le_of_eq l2) (vecLive h.merkle (by decide) b2 hl) b2
      fun hc => (h.merkle.own hc).2.2.2.2.2⟩

omit [XHostV] [AllocModel] in
/-- A byte apart from a nonempty range. -/
theorem notIn_of_sep {r b : BitVec 64 × Nat} (h : SepR r b) (hr : NoWrap r.1 r.2) (hb : NoWrap b.1 b.2)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) (hb0 : b.2 ≠ 0) : ¬InRange b.1 b.2 q := by
  have h0 : r.2 ≠ 0 := by unfold InRange at hq; omega
  exact LeafBalanceStepKit.apart_notIn (h h0 hb0) hr hb hq

end

end

end X86.Pilot.LeafBalanceFree
