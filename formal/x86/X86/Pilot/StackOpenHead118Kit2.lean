module

public import X86.Pilot.StackOpenHead118g
public import X86.Pilot.ConstraintsProvePs

/-!
# `stack_open::open`'s head: what `grind`'s frame keeps

`grind` may move the stream's block: its frame (`X118`) is the state's 256 bytes, the old block, the registry, its
window and bytes that were not data memory (`fr118`). Data memory survives outside the old block only (`SavedOut`), so
the head's objects that hold blocks fresh since the entry move by `Kept` over those bytes (`KeptF`): `blk_keepF`,
`CfgAt.moveF`, `ClV.keepF`; a vector whose block misses the old one by `vecAt_keepO`. The hints' bytes by `mk_congr`.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec

@[expose] public section

/-- **The hints' bytes**, the memories agreeing on them. -/
theorem mk_congr {d d' : DataMem} {p : BitVec 64} (h : ∀ q, MkBytes d p q → d'.get? q = d.get? q) (q : BitVec 64) :
    MkBytes d' p q ↔ MkBytes d p q := by
  have h24 : ∀ q, InRange (at' p 256) 24 q → d'.get? q = d.get? q := fun q hq => h q (.inl hq)
  obtain ⟨mp, ml⟩ := hdr_in (a := at' p 256) (o := 0) (by decide) h24
  simp only [at', BitVec.add_zero] at mp ml
  have hv : ∀ q, InRange (ptrAt d (at' p 256)) (24 * lenAt d (at' p 256)) q → d'.get? q = d.get? q :=
    fun q hq => h q (.inr (.inl hq))
  unfold MkBytes
  simp only []
  rw [mp, ml]
  refine or_congr Iff.rfl (or_congr Iff.rfl (exists_congr fun i => and_congr_right fun hi => ?_))
  obtain ⟨vp, vl⟩ := hdr_in (o := 24 * i) (by have hi' : i < lenAt d (at' p 256) := hi; omega) hv
  rw [vp, vl]
  refine or_congr Iff.rfl (exists_congr fun j => and_congr_right fun hj => ?_)
  have ha : ∀ q, InRange (ptrAt d (at' (ptrAt d (at' p 256)) (24 * i)))
      (56 * lenAt d (at' (ptrAt d (at' p 256)) (24 * i))) q → d'.get? q = d.get? q :=
    fun q hq => h q (.inr (.inr ⟨i, hi, .inl hq⟩))
  obtain ⟨ap, al⟩ := hdr_in (o := 56 * j) (by omega) ha
  obtain ⟨bp, bl⟩ := hdr_in (o := 56 * j + 24) (by omega) ha
  rw [ConstraintsProvePs.at_at', ap, al, bp, bl]

theorem mk_sub {d : DataMem} {p q : BitVec 64} (h : MkBytes d p q) : PsBytes d p q := by
  rcases h with h | h | h
  · exact .inl (inR_shift h (by decide))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

section
variable [XHostV] [AllocModel]

/-- Data memory kept at the bytes that were not data memory at the entry. -/
def KeptF (m : MachineData) (d d' : DataMem) : Prop :=
  ∀ q, m.dmem.get? q = none → (d.get? q).isSome → (d'.get? q).isSome

omit [XHostV] in
theorem blk_keepF {m : MachineData} {d d' : DataMem} {p : BitVec 64} {c : Nat} (hb : WdcModel.Blk m d p c)
    (hk : KeptF m d d') (hl : live d' p = live d p) : WdcModel.Blk m d' p c :=
  ⟨hb.nz, hl.trans hb.live, fun i hi => hk _ (hb.fr i hi) (hb.map i hi), hb.nw, hb.ag, hb.fr⟩

omit [XHostV] in
theorem blk_fr0 {m : MachineData} {d : DataMem} {p : BitVec 64} {c : Nat} (hb : WdcModel.Blk m d p c) (hc : 0 < c) :
    m.dmem.get? p = none := by
  have := hb.fr 0 (by omega)
  rwa [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero _] at this

/-- **The config through a step** that keeps the bytes fresh since the entry and their registry entries. -/
theorem CfgAt.moveF {m : MachineData} {d d' : DataMem}
    {rc rp rl fc fp fl qp ql rc' rp' rl' fc' fp' fl' qp' ql' : BitVec 64} (h : CfgAt m d rc rp rl fc fp fl qp ql)
    (hf : SameOutside d d' (Wb m d)) (hk : KeptF m d d')
    (hl : ∀ q, m.dmem.get? q = none → (d.get? q).isSome → live d' q = live d q)
    (e1 : word d' rc' = word d rc) (e2 : word d' rp' = word d rp) (e3 : word d' rl' = word d rl)
    (e4 : word d' fc' = word d fc) (e5 : word d' fp' = word d fp) (e6 : word d' fl' = word d fl)
    (e7 : word d' qp' = word d qp) (e8 : word d' ql' = word d ql) : CfgAt m d' rc' rp' rl' fc' fp' fl' qp' ql' := by
  have hr0 := h.rCap
  have hf0 := h.fCap
  refine ⟨by rw [e3]; exact h.rLen, by rw [e1]; exact h.rCap,
    by rw [e2, e1]; exact blk_keepF h.rBlk hk (hl _ (blk_fr0 h.rBlk (by omega)) (blk0 h.rBlk (by omega))),
    fun i hi => ?_, by rw [e6]; exact h.fLen, by rw [e4]; exact h.fCap,
    by rw [e5, e4]; exact blk_keepF h.fBlk hk (hl _ (blk_fr0 h.fBlk (by omega)) (blk0 h.fBlk (by omega))),
    fun i hi => ?_, by rw [e7]; exact h.qPtr, by rw [e8]; exact h.qLen⟩
  · rw [e2, blk_word h.rBlk hf (by omega)]; exact h.rVal i hi
  · rw [e5, blk_word h.fBlk hf (by omega)]; exact h.fVal i hi

omit [XHostV] in
/-- **The claims' `Vec`** through such a step, its three frame words kept. -/
theorem ClV.keepF {m : MachineData} {d d' : DataMem} (h : ClV m d) (hf : SameOutside d d' (Wb m d))
    (hk : KeptF m d d') (hl : ∀ q, m.dmem.get? q = none → (d.get? q).isSome → live d' q = live d q)
    (e1 : word d' (at' (B m) 296) = word d (at' (B m) 296)) (e2 : word d' (at' (B m) 936) = word d (at' (B m) 936))
    (e3 : word d' (at' (B m) 168) = word d (at' (B m) 168)) : ClV m d' := by
  refine ⟨by rw [e1]; exact blk_keepF h.blk hk (hl _ (blk_fr0 h.blk (by omega)) (blk0 h.blk (by omega))),
    by rw [e2]; exact h.cap, by rw [e3]; exact h.len, fun j hj => ?_, ?_⟩
  · rw [e1, blk_word h.blk hf (by omega)]; exact h.el j hj
  · rw [e1, blk_word h.blk hf (by omega)]; exact h.ood

omit [XHostV] in
/-- A vector through a change keeping its header, its block's entry, and data memory outside `R`, which its block
misses. -/
theorem vecAt_keepO {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e)
    (h24 : ∀ q, InRange v 24 q → d'.get? q = d.get? q) {R : BitVec 64 → Prop}
    (hk : ∀ q, ¬R q → (d.get? q).isSome → (d'.get? q).isSome)
    (hR : capAt d v ≠ 0 → ∀ q, InRange (ptrAt d v) (capAt d v * e) q → ¬R q)
    (hl : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v)) : VecAt d' v e := by
  obtain ⟨hp, hlen⟩ := hdr_in (a := v) (o := 0) (by decide) h24
  have hw := word_in (a := v) (o := 0) (by decide) h24
  rw [show at' v 0 = v from BitVec.add_zero _] at hp hlen hw
  have hc' : capAt d' v = capAt d v := by unfold capAt; rw [hw]
  refine ⟨by rw [hlen, hc']; exact h.le, by rw [hc']; exact h.capOk, fun h0 => ?_⟩
  rw [hc'] at h0 ⊢
  rw [hp]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.own h0
  exact ⟨o1, by rw [hl h0]; exact o2, fun i hi => hk _ (hR h0 _ (inRange_add o4 hi)) (o3 i hi), o4, o5, o6⟩

/-- `grind`'s frame without its new block, whose bytes outside the old one were not data memory. -/
def X118 (KG : Nat) (d : MachineData) (q : BitVec 64) : Prop :=
  InRange (AddScalar.selfOf d) 256 q ∨ InRange (AddScalar.ptrM d) (AddScalar.blkM d) q ∨ InRange base size q ∨
    InRange (W (KG + 32) d) (stack + KG + 32) q ∨ d.dmem.get? q = none

omit [XHostV] in
theorem fr118 {KG : Nat} {d d' : MachineData} (hq : GrindN.Post KG d d') :
    SameOutside d.dmem d'.dmem (X118 KG d) := by
  obtain ⟨n, -, -, -, -, hre, hfr, -⟩ := hq
  refine hfr.mono fun q h => ?_
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · by_cases ho : InRange (AddScalar.ptrM d) (AddScalar.blkM d) q
    · exact .inr (.inl ho)
    · refine .inr (.inr (.inr (.inr ?_)))
      have e : ptrAt d'.dmem (AddScalar.vOf d) + BitVec.ofNat 64 (q - ptrAt d'.dmem (AddScalar.vOf d)).toNat = q := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have := hre.1 _ h (by rw [e]; exact ho)
      rwa [e] at this
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))

end

end

end X86.Pilot.StackOpenHead
