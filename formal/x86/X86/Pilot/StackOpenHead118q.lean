module

public import X86.Pilot.StackOpenHead118Kit2

/-!
# `stack_open::open`'s head: `grind(13)`'s frame at its call, in the cut's terms

At the call (`C118`): the old stream block is one of `PsBlocks` and data memory at the entry (`old118`); the frame
(`X118 KG`) is in `Wr` and `Wb` (`x118_wr`, `x118_wb`) and misses the body's frame (`x118_frame`); the registry is
kept at every data byte outside the old block (`live118`).
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec

@[expose] public section

theorem inR0' {p : BitVec 64} {n : Nat} (h : 0 < n) : InRange p n p := by
  have := inR (a := p) h
  rwa [BitVec.add_zero] at this

theorem add_sub' (p q : BitVec 64) : p + BitVec.ofNat 64 (q - p).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

section
variable [XHostV] [AllocModel]

/-- **The old stream block**: one of `PsBlocks`, data memory at the entry. -/
theorem old118 {C : Callees} {K k : Nat} {m : MachineData} (hpre : Pre C K m) {st : MachineState}
    (a : At118 C K k m (clN m + 1) st) {d : MachineData} (c : C118 K m st d) {q : BitVec 64}
    (h : InRange (AddScalar.ptrM d) (AddScalar.blkM d) q) : PsBlocks m q ∧ (m.dmem.get? q).isSome := by
  obtain ⟨ep, -, ec⟩ := hdr118 hpre a c
  have hv := vOf118 c
  unfold AddScalar.blkM AddScalar.ptrM blkAt at h
  rw [hv, ec, ep] at h
  split at h
  · exact absurd h (by unfold InRange; omega)
  · rename_i h0
    refine ⟨.inl (by rwa [Nat.mul_comm] at h), ?_⟩
    obtain ⟨-, -, o3, -, -, -⟩ := hpre.psOk.stream.own h0
    have := o3 _ h
    rwa [add_sub'] at this

/-- The old stream block in the entry's terms. -/
theorem old118m {C : Callees} {K k : Nat} {m : MachineData} (hpre : Pre C K m) {st : MachineState}
    (a : At118 C K k m (clN m + 1) st) {d : MachineData} (c : C118 K m st d) {q : BitVec 64}
    (h : InRange (AddScalar.ptrM d) (AddScalar.blkM d) q) : capAt m.dmem (at' (psP m) 232) ≠ 0 ∧
      InRange (ptrAt m.dmem (at' (psP m) 232)) (capAt m.dmem (at' (psP m) 232) * 16) q := by
  obtain ⟨ep, -, ec⟩ := hdr118 hpre a c
  have hv := vOf118 c
  unfold AddScalar.blkM AddScalar.ptrM blkAt at h
  rw [hv, ec, ep] at h
  split at h
  · exact absurd h (by unfold InRange; omega)
  · exact ⟨by assumption, h⟩

/-- `grind`'s window inside the precondition's stack. -/
theorem w118 {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {KG : Nat} (hK : KG ≤ K + 8)
    {st : MachineState}
    {d : MachineData} (c : C118 K m st d) {q : BitVec 64} (h : InRange (W (KG + 32) d) (stack + KG + 32) q) :
    InRange (Stack K m).1 (Stack K m).2 q := by
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  have hd : (rspOf d).toNat = (rspOf m).toNat - 5424 := by
    rw [c.rsp, toNat_add_ofNat _ _ (by omega), hG]; omega
  have hW : (W (KG + 32) d).toNat = (rspOf m).toNat - 5424 - (stack + (KG + 32)) := by
    unfold W; rw [toNat_below (by omega), hd]
  exact stack_in hpre (b := W (KG + 32) d) (n := stack + KG + 32) (by omega) (by omega) h

/-- A byte of the body's frame is not in `grind`'s frame. -/
theorem x118_frame {C : Callees} {K k : Nat} {m : MachineData} (hpre : Pre C K m) {KG : Nat} (hK : KG ≤ K + 8)
    {st : MachineState}
    (a : At118 C K k m (clN m + 1) st) {d : MachineData} (c : C118 K m st d) {o i : Nat} (ho : o + 8 ≤ 5424)
    (hi : i < 8) : ¬X118 KG d (at' (B m) o + BitVec.ofNat 64 i) := by
  have hs := inStk_frame hpre ho hi
  obtain ⟨hB, hG, -, -, h0, h8⟩ := geo hpre
  rintro (h | h | h | h | h)
  · rw [show AddScalar.selfOf d = psP m from c.rdi] at h
    exact inStk_ps hpre hs (inR_shift (o := 0) (m := 256) (by rwa [BitVec.add_zero]) (by decide))
  · exact (hpre.stkX _ (inStk_stack hpre hs)).2 (old118 hpre a c h).1
  · exact inStk_base hpre hs h
  · have hd : (rspOf d).toNat = (rspOf m).toNat - 5424 := by
      rw [c.rsp, toNat_add_ofNat _ _ (by omega), hG]; omega
    have hW : (W (KG + 32) d).toNat = (rspOf m).toNat - 5424 - (stack + (KG + 32)) := by
      unfold W; rw [toNat_below (by omega_only [hd, h0, hK]), hd]
    have e2 : (at' (B m) o + BitVec.ofNat 64 i).toNat = (B m).toNat + o + i := by
      simp only [at']
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
      omega
    rw [inRange_iff (by rw [hW]; omega), hW, e2] at h
    omega
  · have h1 := inStk_some hpre hs
    have hx : ¬OutX m (at' (B m) o + BitVec.ofNat 64 i) := fun hx => by
      have := hpre.stkX _ (inStk_stack hpre hs)
      exact hx.elim this.1 this.2
    rw [← mE_out hx] at h1
    have := c.cf.kept _ h1
    rw [h] at this
    exact absurd this (by decide)

/-- `grind`'s frame is in `Wr`. -/
theorem x118_wr {C : Callees} {K k : Nat} {m : MachineData} (hpre : Pre C K m) {KG : Nat} (hK : KG ≤ K + 8)
    {st : MachineState}
    (a : At118 C K k m (clN m + 1) st) {d : MachineData} (c : C118 K m st d) {q : BitVec 64} (h : X118 KG d q) :
    Wr K m q := by
  rcases h with h | h | h | h | h
  · rw [show AddScalar.selfOf d = psP m from c.rdi] at h
    exact .inl (inR_shift (o := 0) (m := 256) (by rwa [BitVec.add_zero]) (by decide))
  · exact .inr (.inr (.inr (.inr (.inr (old118 hpre a c h).1))))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inl (w118 hpre hK c h))
  · exact cls_wrE c.cf.kept (.inr (.inr h))

/-- `grind`'s frame is in `Wb`. -/
theorem x118_wb {C : Callees} {K k : Nat} {m : MachineData} (hpre : Pre C K m) {KG : Nat} (hK : KG ≤ K + 8)
    {st : MachineState}
    (a : At118 C K k m (clN m + 1) st) {d : MachineData} (c : C118 K m st d) {q : BitVec 64} (h : X118 KG d q) :
    Wb m d.dmem q := by
  rcases h with h | h | h | h | h
  · rw [show AddScalar.selfOf d = psP m from c.rdi] at h
    exact .inr (.inr (psByte_some hpre (inR_shift (o := 0) (m := 256) (by rwa [BitVec.add_zero]) (by decide))))
  · exact .inr (.inr (old118 hpre a c h).2)
  · exact .inl h
  · exact .inr (.inr (stack_some hpre (w118 hpre hK c h)))
  · exact .inr (.inl h)

omit [XHostV] in
/-- The stream's length after `grind`'s push. -/
theorem len118 {KG : Nat} {d d' : MachineData} (hq : GrindN.Post KG d d') :
    lenAt d'.dmem (AddScalar.vOf d) = AddScalar.lenM d + 1 := by
  obtain ⟨n, -, -, -, hel, -⟩ := hq
  have := congrArg List.length hel
  simp only [elems, List.length_map, List.length_range, List.length_append, List.length_cons,
    List.length_nil] at this
  unfold AddScalar.xsOf at this
  simp only [elems, List.length_map, List.length_range] at this
  exact this

omit [XHostV] in
/-- **The registry after `grind`** at a data byte outside the old block. -/
theorem live118 {KG : Nat} {d d' : MachineData} (hq : GrindN.Post KG d d') {q : BitVec 64}
    (hs : (d.dmem.get? q).isSome) (hb : ¬InRange (AddScalar.ptrM d) (AddScalar.blkM d) q) :
    live d'.dmem q = live d.dmem q := by
  have hl := len118 hq
  obtain ⟨n, -, -, hvec, -, hre, -, -⟩ := hq
  have hc : 0 < capAt d'.dmem (AddScalar.vOf d) * 16 := by
    have := hvec.le
    rw [hl] at this
    omega
  refine hre.2.2 q (fun hn0 he => hb (he ▸ inR0' (Nat.pos_of_ne_zero hn0))) fun he => ?_
  subst he
  have := hre.1 0 hc (by rw [BitVec.add_zero]; exact hb)
  rw [BitVec.add_zero] at this
  rw [this] at hs
  exact absurd hs (by decide)

end

end

end X86.Pilot.StackOpenHead
