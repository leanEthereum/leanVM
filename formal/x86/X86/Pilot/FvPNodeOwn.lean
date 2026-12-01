module

public import X86.Pilot.FvPNodePre3

/-!
# `leanvm_fv_prove`: the pending drops through the node

`OwnX.stable`: `OwnX` kept by a change that keeps each pending drop's bytes and blocks' registry entries (`pd_key`,
`Own.stable`'s argument per drop). `ownE_walk`: through `w1480`'s writes (`Wr`), which miss every pending drop's
bytes. `ownE_node`: the children, their buffer and the program through `__aggregate_with`, whose writes miss them (the
frame's parts by numbers, the raw blocks by the earlier `free`s' separation) and which keeps their blocks' registry
entries.
-/

namespace X86.Pilot.FvPNode

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem X86.Pilot.FvPCuts
open X86.Pilot.FvPOwn
open X86.Pilot.DropCoord (szOf)

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- A pending drop through a change keeping its bytes and blocks' entries: its precondition, blocks and bytes. -/
theorem pd_key (hpre : Pre K Kn M m) {d d' : MachineData} {p : Pd} (ho : PdOk K m d p)
    (hf : ∀ x ∈ p.C.foot (vm m d p), ∀ i < x.2,
      d'.dmem.get? (x.1 + BitVec.ofNat 64 i) = d.dmem.get? (x.1 + BitVec.ofNat 64 i))
    (hl : ∀ b ∈ p.C.blk (vm m d p), live d'.dmem b.1 = live d.dmem b.1) (hk : Kept m.dmem d'.dmem)
    (hdf : d'.df = d.df) :
    p.C.Q (vm m d' p) ∧ p.C.blk (vm m d' p) = p.C.blk (vm m d p) ∧ p.C.foot (vm m d' p) = p.C.foot (vm m d p) := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkd := ho.kd
  unfold frame at hkd
  refine p.C.stable ho.q (by rw [vm_rsp, vm_rsp]) (fun r hr => ?_) (by rw [vm_df, vm_df, hdf])
    (fun x hx i hi => by rw [vm_dmem, vm_dmem]; exact hf x hx i hi)
    (fun b hb => by rw [vm_dmem, vm_dmem]; exact hl b hb) ?_
  · rcases ho.args r hr with rfl | rfl
    · rw [vm_rdi, vm_rdi]
    · rw [vm_rsi, vm_rsi]
  · rw [vm_rsp, vm_dmem]
    have h8 : (G m - 8#64).toNat = (rspOf m).toNat - 19664 := by
      rw [BitVec.toNat_sub, n5]; simp only [BitVec.toNat_ofNat]; omega
    have hK : (G m - 8#64 - BitVec.ofNat 64 p.C.K).toNat = (rspOf m).toNat - 19664 - p.C.K := by
      rw [toNat_below (by rw [h8]; omega), h8]
    exact (part_ok hpre.stk.wMap hpre.stk.wNw hk (by rw [hK, n4]; omega) (by rw [hK, n4]; omega)).1

/-- **`OwnX` kept** by a change keeping each pending drop's bytes and blocks' registry entries. -/
theorem OwnX.stable (hpre : Pre K Kn M m) {d d' : MachineData} {ps : List Pd} (h : FvPCuts.OwnX K m d ps)
    (hf : ∀ p ∈ ps, ∀ x ∈ p.C.foot (vm m d p), ∀ i < x.2,
      d'.dmem.get? (x.1 + BitVec.ofNat 64 i) = d.dmem.get? (x.1 + BitVec.ofNat 64 i))
    (hl : ∀ p ∈ ps, ∀ b ∈ p.C.blk (vm m d p), live d'.dmem b.1 = live d.dmem b.1) (hk : Kept m.dmem d'.dmem)
    (hdf : d'.df = d.df) : FvPCuts.OwnX K m d' ps := by
  refine ⟨h.own.stable hpre hf hl hk hdf, fun p hp x hx i hi => ?_, fun p hp b hb => ?_⟩
  · have key := pd_key hpre (h.own.ok p hp) (hf p hp) (hl p hp) hk hdf
    rw [key.2.2] at hx
    rw [hf p hp x hx i hi]
    exact h.fm p hp x hx i hi
  · have key := pd_key hpre (h.own.ok p hp) (hf p hp) (hl p hp) hk hdf
    rw [key.2.1] at hb
    obtain ⟨x, hx, i, hi, he⟩ := h.bf p hp b hb
    exact ⟨x, by rw [key.2.2]; exact hx, i, hi, he⟩

omit [XHostV] in
/-- `OwnX` of a suffix. -/
theorem OwnX.suffix {d : MachineData} {L1 L2 : List Pd} (h : FvPCuts.OwnX K m d (L1 ++ L2)) :
    FvPCuts.OwnX K m d L2 :=
  ⟨⟨fun p hp => h.own.ok p (List.mem_append_right _ hp), (List.pairwise_append.mp h.own.sep).2.1⟩,
    fun p hp => h.fm p (List.mem_append_right _ hp), fun p hp => h.bf p (List.mem_append_right _ hp)⟩

/-- The pending drops at 1480 own no frame bytes but the program's. -/
theorem dropsE_lo {cs ps cx px a n c : BitVec 64} :
    ∀ p ∈ dropsE m cs ps cx px a n c, p.n = 0 ∨ p.lo = 6152 ∧ p.n = 232 := by
  intro p hp
  simp only [dropsE, optF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((h | h) | h | h) | h
  · split at h
    · cases h
    · simp only [List.mem_singleton] at h; subst h; exact .inl rfl
  · split at h
    · cases h
    · simp only [List.mem_singleton] at h; subst h; exact .inl rfl
  · subst h; exact .inl rfl
  · split at h
    · cases h
    · simp only [List.mem_singleton] at h; subst h; exact .inl rfl
  · subst h; exact .inr ⟨rfl, rfl⟩

/-- A byte of a pending drop at 1480 in the stack, off the program, is not data memory at the entry. -/
theorem safe_low (hpre : Pre K Kn M m) {lo n : Nat} {q : BitVec 64} (hs : Safe K m lo n q)
    (hlo : n = 0 ∨ lo = 6152 ∧ n = 232) (hd : (m.dmem.get? q).isSome)
    (hq : (MallocKit.W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8)
    (hp : q.toNat < (rspOf m).toNat - 19656 + 6152 ∨ (rspOf m).toNat - 19656 + 6384 ≤ q.toNat) : False := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  rcases hs.1 with h | h | ⟨h1, -⟩
  · rcases hlo with h0 | ⟨rfl, rfl⟩
    · rw [h0] at h; exact absurd h (by simp [InRange])
    · rw [show fa m 6152 = G m + BitVec.ofNat 64 6152 from rfl, inRange_add_iff (by rw [n5]; omega), n5] at h
      omega
  · rw [h] at hd; cases hd
  · rw [inRange_iff (by rw [n4]; omega), n4] at h1
    omega

/-- **Through `w1480`'s writes.** -/
theorem ownE_walk (hpre : Pre K Kn M m) {d d' : MachineData} {cs ps cx px a n c : BitVec 64}
    (h : FvPCuts.OwnX K m d (dropsE m cs ps cx px a n c)) (hs : SameOutside d.dmem d'.dmem (Wr m))
    (hk : Kept m.dmem d'.dmem) (hdf : d'.df = d.df) : FvPCuts.OwnX K m d' (dropsE m cs ps cx px a n c) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  refine OwnX.stable hpre h (fun p hp x hx i hi => hs _ fun hw => ?_)
    (fun p _ b _ => congrFun (live_congr fun i hi => hs _ fun hw => ?_) b.1) hk hdf
  · have ho := h.own.ok p hp
    have := wr_nat hpre hw
    exact safe_low hpre (ho.foot x hx i hi) (dropsE_lo p hp) (wr_data hpre hw) ⟨by rw [n4]; omega, by omega⟩
      (.inl (by omega))
  · have := wr_nat hpre hw
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega

omit [XHostV] in
/-- The free of a buffer: its block. -/
theorem free_blk {d : MachineData} (a : BitVec 64) : (frP a).C.blk (vm m d (frP a)) = [(a, szOf d.dmem a)] := by
  show [(reg (vm m d (frP a)) .rdi, szOf (vm m d (frP a)).dmem (reg (vm m d (frP a)) .rdi))] = _
  rw [vm_rdi, vm_dmem]
  rfl

omit [XHostV] in
theorem optF_mem {c a : BitVec 64} (h : c ≠ 0) : frP a ∈ optF c a := by
  unfold optF
  split
  · exact absurd ‹_› h
  · exact List.mem_singleton_self _

/-- **Through `__aggregate_with`**: the children, their buffer and the program, the node writing within the stack
below the program's frame part, its slot at 11792, the raw blocks (each empty or a pending `free`'s), the registry
and bytes not data memory, keeping the registry's other entries. -/
theorem ownE_node (hpre : Pre K Kn M m) {d1 d' : MachineData} {cs ps cx px a n c : BitVec 64}
    (h : FvPCuts.OwnX K m d1 (dropsE m cs ps cx px a n c)) {rb : List (BitVec 64 × Nat)}
    (hrb : ∀ q, InAny rb q → (cs ≠ 0 ∧ InRange ps (szOf d1.dmem ps) q) ∨ (cx ≠ 0 ∧ InRange px (szOf d1.dmem px) q))
    {X : BitVec 64 → Prop} (hs : SameOutside d1.dmem d'.dmem X)
    (hX : ∀ q, X q → ((MallocKit.W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 19656 + 6152) ∨
      InRange (fa m 11792) 232 q ∨ InAny rb q ∨ InRange base size q ∨ d1.dmem.get? q = none)
    (hlive : ∀ q, (d1.dmem.get? q).isSome → ¬InAny rb q → live d'.dmem q = live d1.dmem q)
    (hk : Kept m.dmem d'.dmem) (hdf : d'.df = d1.df) :
    FvPCuts.OwnX K m d' (chP a n :: optF c a ++ [pgP m]) := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have he : dropsE m cs ps cx px a n c = (optF cs ps ++ optF cx px) ++ (chP a n :: optF c a ++ [pgP m]) := by
    unfold dropsE; simp only [List.append_assoc, List.cons_append]
  rw [he] at h
  have hsep := (List.pairwise_append.mp h.own.sep).2.2
  have ht := OwnX.suffix h
  -- a pending drop's byte is in no raw block
  have hraw : ∀ p ∈ chP a n :: optF c a ++ [pgP m], ∀ x ∈ p.C.foot (vm m d1 p), ∀ i < x.2,
      ¬InAny rb (x.1 + BitVec.ofNat 64 i) := fun p hp x hx i hi hin => by
    rcases hrb _ hin with ⟨h0, hq⟩ | ⟨h0, hq⟩
    · have hm : frP ps ∈ optF cs ps ++ optF cx px := List.mem_append_left _ (optF_mem h0)
      exact (hsep _ hm p hp).1 _ (by rw [free_blk]; exact List.mem_singleton_self _) x hx i hi hq
    · have hm : frP px ∈ optF cs ps ++ optF cx px := List.mem_append_right _ (optF_mem h0)
      exact (hsep _ hm p hp).1 _ (by rw [free_blk]; exact List.mem_singleton_self _) x hx i hi hq
  have hlo : ∀ p ∈ chP a n :: optF c a ++ [pgP m], p.n = 0 ∨ p.lo = 6152 ∧ p.n = 232 := fun p hp =>
    dropsE_lo (cs := cs) (ps := ps) (cx := cx) (px := px) p (by rw [he]; exact List.mem_append_right _ hp)
  refine OwnX.stable hpre ht (fun p hp x hx i hi => hs _ fun hq => ?_) (fun p hp b hb => ?_) hk hdf
  · have ho := ht.own.ok p hp
    have hsf := ho.foot x hx i hi
    have hdm := ht.fm p hp x hx i hi
    rcases hX _ hq with hq | hq | hq | hq | hq
    · have hwd := win_data hpre (q := x.1 + BitVec.ofNat 64 i) ⟨hq.1, by omega⟩
      exact safe_low hpre hsf (hlo p hp) hwd ⟨hq.1, by omega⟩ (.inl hq.2)
    · have hf := fa_nat hpre (o := 11792) (by omega)
      rw [inRange_iff (by rw [hf]; omega), hf] at hq
      have hwd := win_data hpre (q := x.1 + BitVec.ofNat 64 i) ⟨by rw [n4]; omega, by omega⟩
      exact safe_low hpre hsf (hlo p hp) hwd ⟨by rw [n4]; omega, by omega⟩ (.inr (by omega))
    · exact hraw p hp x hx i hi hq
    · exact hsf.2 hq
    · rw [hq] at hdm; cases hdm
  · obtain ⟨x, hx, i, hi, hbe⟩ := ht.bf p hp b hb
    rw [← hbe]
    exact hlive _ (ht.fm p hp x hx i hi) (hraw p hp x hx i hi)

end

end

end X86.Pilot.FvPNode
