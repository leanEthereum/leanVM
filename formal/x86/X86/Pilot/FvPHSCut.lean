module

public import X86.Pilot.FvPHStore
public import X86.Pilot.FvPHPush2
public import X86.Pilot.FvPHSWalks
public import X86.Pilot.FvPHRv

/-!
# `leanvm_fv_prove`'s guest: the store into the last group, its cut and environments

`own_sub`: a part of an owned block. `last_g`: the last group's element in the groups' owned block, its vector's block
owned and apart from it. `A250`: at the store (250), the push point's facts, RAX the last group's buffer, RCX five
times its length, R15 the element's end, RDX the tag. `E213` (the frame, the last element) and `E250` (and the
slot) with their `WF`.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf)
open X86.Pilot.Drop4 (eAt vv rAt)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn

@[expose] public section

section
variable [AllocModel] {m : MachineData}

/-- **A part of an owned block**: mapped, not wrapping, not data memory at the entry, apart from the registry. -/
theorem own_sub {d : DataMem} {b : BitVec 64 × Nat} (h : OwnF m d b) {o w : Nat} (hw : o + w ≤ b.2) (hw0 : 0 < w) :
    Mapped d (b.1 + BitVec.ofNat 64 o) w ∧ NoWrap (b.1 + BitVec.ofNat 64 o) w ∧
      (∀ i < w, m.dmem.get? (b.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = none) ∧
      Apart (b.1 + BitVec.ofNat 64 o) w base size := by
  obtain ⟨-, -, h3, h4, h5, -, h7⟩ := h
  refine ⟨h3.shift hw, h4.shift hw hw0, fun i hi => by rw [← add_ofNat_add]; exact h7 _ (by omega), ?_⟩
  unfold NoWrap at h4
  unfold Apart at h5 ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The last group**: its element in the groups' owned block; its vector's block, if any, owned and apart from
the groups'. -/
theorem last_g {d : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} {n' : Nat}
    (hS : HS m d F) (hh : HintsAt d (fa m 6384) hs) (hn : hs.length = n' + 1) :
    OwnF m d (ptrAt d (fa m 6384), capAt d (fa m 6384) * 32) ∧ 32 * n' + 32 ≤ capAt d (fa m 6384) * 32 ∧
      (capAt d (lastV m d n') ≠ 0 → OwnF m d (ptrAt d (lastV m d n'), capAt d (lastV m d n') * 40) ∧
        FvPPg.DistR (ptrAt d (lastV m d n'), capAt d (lastV m d n') * 40)
          (ptrAt d (fa m 6384), capAt d (fa m 6384) * 32)) := by
  have hle := hh.vec.le
  rw [hh.len, hn] at hle
  have hcap0 : capAt d (fa m 6384) ≠ 0 := by omega
  obtain ⟨hHb, hE⟩ := hints_own hS hh hcap0
  refine ⟨hE, by omega, fun hc => ?_⟩
  have hiv : VecAt d (lastV m d n') 40 := (hh.inner n' (by omega)).1
  have hlv := (hiv.own hc).2.1
  have hc' : capOf d (lastV m d n') ≠ 0 := fun e => hc (by unfold capAt; rw [show word d _ = 0 from e]; rfl)
  have hsz : szOf d (ptrOf d (lastV m d n')) = capAt d (lastV m d n') * 40 := by
    show (live d (ptrAt d (lastV m d n'))).getD 0 = _
    rw [hlv]; rfl
  have hmem : (ptrAt d (lastV m d n'), szOf d (ptrOf d (lastV m d n'))) ∈
      Drop4.blks d (ptrAt d (fa m 6384)) (n' + 1) :=
    Drop4.mem_blks (d := d) (p := ptrAt d (fa m 6384)) (Nat.lt_succ_self n') (List.mem_append_right _ (mem_buf hc'))
  rw [hsz] at hmem
  have hbl_d : hbl m d = Drop4.blks d (ptrAt d (fa m 6384)) (n' + 1) ++ bufB d (fa m 6384) ++ bufB d (fa m 480) := by
    unfold hbl; rw [← hn, ← hh.len, len_fa, ptr_fa]
  have hown := hS.own
  have hdist := hS.dist
  rw [hbl_d, hHb] at hown hdist
  refine ⟨hown _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hmem))), ?_⟩
  have hdA := (List.pairwise_append.mp hdist).1
  have hdB := (List.pairwise_append.mp hdA).1
  exact (List.pairwise_append.mp hdB).2.2 _ hmem _ (List.mem_singleton_self _)

end

section
variable [XHost] [AllocModel] (k K : Nat) (m : MachineData)

/-- **At the store** (250) into the last group (`n' + 1` groups) with room: the push point's facts, RAX the last
group's buffer, RCX five times its length, R14 the length, R15 the element's end, RDX the tag; the record. -/
structure A250 (j : Nat) (hd : List Nat) (ops : List (List Nat)) (l : Nat) (hs : List (Nat × List HintV))
    (rest : List UInt8) (pc : Nat) (h : HintV) (rest2 : List UInt8) (n' : Nat) (st : MachineState) : Prop where
  pc' : st.pc = Host.addrOf (k + 250)
  bd : Body K m st
  hl : HL m j hd ops l hs rest st.data.dmem
  step : (hStep (hd.getD 1 0) l hs).run rest = some ((pc, pushHint hs pc h), rest2)
  rd : RdAt m st.data.dmem rest2
  p24 : word st.data.dmem (fa m 24) = word st.data.dmem (fa m 6392)
  edi : lo32 (reg st.data .rdi) = pc
  s56 : wordN st.data.dmem (fa m 56) 4 = BitVec.ofNat 64 j
  t16 : h.w.getD 0 0 < 16
  vec : ∃ cap ptr, VR st.data (h.w.getD 0 0) cap ptr ∧ HS m st.data.dmem (vb st.data.dmem cap ptr)
  hn : hs.length = n' + 1
  hpc : (hs.getLast (List.ne_nil_of_length_eq_add_one hn)).1 = pc
  room : lenAt st.data.dmem (lastV m st.data.dmem n') < capAt st.data.dmem (lastV m st.data.dmem n')
  rax : reg st.data .rax = ptrAt st.data.dmem (lastV m st.data.dmem n')
  rcx : reg st.data .rcx = BitVec.ofNat 64 (5 * lenAt st.data.dmem (lastV m st.data.dmem n'))
  r14 : reg st.data .r14 = BitVec.ofNat 64 (lenAt st.data.dmem (lastV m st.data.dmem n'))
  r15 : reg st.data .r15 = eAt (ptrAt st.data.dmem (fa m 6384)) n' + BitVec.ofNat 64 32
  rdx : reg st.data .rdx = BitVec.ofNat 64 (h.w.getD 0 0)
  rcd : RecOk st.data.dmem (rvOf m st.data.dmem st.data (h.w.getD 0 0)) h

end

section
variable [XHost] [AllocModel]

/-- The environment from 213: the frame, the last element. -/
def E213 (m d : MachineData) (n' : Nat) (ret : BitVec 64) : Sym.Env :=
  Sym.Env.ofMachine d [(G m - 16#64, 19680), (eAt (ptrAt d.dmem (fa m 6384)) n', 32)] (fun _ => 0) ret

/-- The store's slot: the last group's `RHint` at its length. -/
def slotH (m : MachineData) (d : DataMem) (n' : Nat) : BitVec 64 :=
  ptrAt d (lastV m d n') + BitVec.ofNat 64 (40 * lenAt d (lastV m d n'))

/-- The environment from 250: the frame, the last element, the slot. -/
def E250 (m d : MachineData) (n' : Nat) (ret : BitVec 64) : Sym.Env :=
  Sym.Env.ofMachine d [(G m - 16#64, 19680), (eAt (ptrAt d.dmem (fa m 6384)) n', 32), (slotH m d.dmem n', 40)]
    (fun _ => 0) ret

variable {K Kn : Nat} {M : Ms} {m : MachineData}

omit [XHost] in
/-- The last element: mapped, not wrapping, not data memory at the entry. -/
theorem el_ok {d : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} {n' : Nat}
    (hS : HS m d F) (hh : HintsAt d (fa m 6384) hs) (hn : hs.length = n' + 1) :
    Mapped d (eAt (ptrAt d (fa m 6384)) n') 32 ∧ NoWrap (eAt (ptrAt d (fa m 6384)) n') 32 ∧
      (∀ i < 32, m.dmem.get? (eAt (ptrAt d (fa m 6384)) n' + BitVec.ofNat 64 i) = none) ∧
      Apart (eAt (ptrAt d (fa m 6384)) n') 32 base size := by
  obtain ⟨hE, hle, -⟩ := last_g hS hh hn
  exact own_sub hE (o := 32 * n') (w := 32) hle (by decide)

omit [XHost] in
/-- The slot: mapped, not wrapping, not data memory at the entry, apart from the last element. -/
theorem slot_okH {d : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} {n' : Nat}
    (hS : HS m d F) (hh : HintsAt d (fa m 6384) hs) (hn : hs.length = n' + 1)
    (hroom : lenAt d (lastV m d n') < capAt d (lastV m d n')) :
    Mapped d (slotH m d n') 40 ∧ NoWrap (slotH m d n') 40 ∧
      (∀ i < 40, m.dmem.get? (slotH m d n' + BitVec.ofNat 64 i) = none) ∧ Apart (slotH m d n') 40 base size ∧
      Apart (eAt (ptrAt d (fa m 6384)) n') 32 (slotH m d n') 40 := by
  obtain ⟨hE, hle, hQ⟩ := last_g hS hh hn
  obtain ⟨hQo, hD⟩ := hQ (by omega)
  have hs := own_sub hQo (o := 40 * lenAt d (lastV m d n')) (w := 40) (by dsimp only; omega) (by decide)
  refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, ?_⟩
  have := Apart.shift hD.2 hQo.2.2.2.1 hE.2.2.2.1 (o := 40 * lenAt d (lastV m d n')) (m := 40) (o' := 32 * n')
    (m' := 32) (by dsimp only; omega) (by dsimp only; omega) (by decide) (by decide)
  dsimp only at this
  unfold Apart at this ⊢
  unfold slotH eAt
  omega

theorem E213_wf (hpre : Pre K Kn M m) {d : MachineData} (hk : Kept m.dmem d.dmem) {F : List (BitVec 64 × Nat)}
    {hs : List (Nat × List HintV)} {n' : Nat} (hS : HS m d.dmem F) (hh : HintsAt d.dmem (fa m 6384) hs)
    (hn : hs.length = n' + 1) (ret : BitVec 64) : (E213 m d n' ret).WF := by
  obtain ⟨h1, h2, h3, -⟩ := el_ok hS hh hn
  have r0 := reg0 hpre (Kept.refl m.dmem)
  refine Env.wf_of ⟨reg0 hpre hk, ⟨h1, h2⟩, trivial⟩
    (List.Pairwise.cons (fun e he => ?_) (List.pairwise_singleton _ _))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact (ByteVecKit.fresh_apart h3 h2 r0.1 (by decide) (by decide)).symm

theorem E250_wf (hpre : Pre K Kn M m) {d : MachineData} (hk : Kept m.dmem d.dmem) {F : List (BitVec 64 × Nat)}
    {hs : List (Nat × List HintV)} {n' : Nat} (hS : HS m d.dmem F) (hh : HintsAt d.dmem (fa m 6384) hs)
    (hn : hs.length = n' + 1) (hroom : lenAt d.dmem (lastV m d.dmem n') < capAt d.dmem (lastV m d.dmem n'))
    (ret : BitVec 64) : (E250 m d n' ret).WF := by
  obtain ⟨h1, h2, h3, -⟩ := el_ok hS hh hn
  obtain ⟨s1, s2, s3, -, s5⟩ := slot_okH hS hh hn hroom
  have r0 := reg0 hpre (Kept.refl m.dmem)
  refine Env.wf_of ⟨reg0 hpre hk, ⟨h1, h2⟩, ⟨s1, s2⟩, trivial⟩ (List.Pairwise.cons (fun e he => ?_)
    (List.Pairwise.cons (fun e he => ?_) (List.pairwise_singleton _ _)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact (ByteVecKit.fresh_apart h3 h2 r0.1 (by decide) (by decide)).symm
    · exact (ByteVecKit.fresh_apart s3 s2 r0.1 (by decide) (by decide)).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact s5

end

end

end X86.Pilot.FvPH
