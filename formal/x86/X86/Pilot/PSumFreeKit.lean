module

public import X86.Pilot.PSumSmp

/-!
# `sumcheck::product_sumcheck`: what a cut keeps through a `free`

`free` of a live vector's block, after a walk below the body's RSP (`Blw`), writes its block, the registry and its
window below the return slot. Every header the folds' cuts read (`hd5`), the other blocks, the frame's words and the
prover state miss those (`afterFree`); the hints' vector stays well formed by `Pre.mkB` (`mk_vec`).
-/

namespace X86.Pilot.PSumFreeKit

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumStep X86.Pilot.PSumSmp
open X86.Pilot.StackOpenDefs (psOf PSOk at')
open X86.Pilot.StackOpenHead (MkBytes)
open X86.Pilot.ADCallees (InAny blkR)

@[expose] public section

section
variable [AllocModel]

/-- Below the body's RSP. -/
def Blw (m : MachineData) (q : BitVec 64) : Prop := InRange (W KS m) (stack + 656) q

/-- The headers the cuts after the push read. -/
def hd5 (m : MachineData) : List (BitVec 64) := vs0 m ++ [oV m]

omit [AllocModel] in
theorem inRange_back {p q : BitVec 64} : p + BitVec.ofNat 64 (q - p).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

variable [XHostV]

theorem inStk_blw {m : MachineData} (hpre : Pre m) : InStk m (Blw m) 0 :=
  ⟨fun _ h => .inl (scr_stack hpre (.inl h)), Nat.zero_le _, fun _ ho h => scr_fr hpre ho (.inl h)⟩

/-- A range of `wrL` misses a live vector's block. -/
theorem wrL_out {m : MachineData} (hpre : Pre m) {d : DataMem} {vs : List (BitVec 64)} (hm : Mem m d vs)
    {r : BitVec 64 × Nat} (hr : r ∈ wrL m) {q : BitVec 64} (hq : InRange r.1 r.2 q) {v : BitVec 64} (hv : v ∈ vs) :
    ¬InRange (blkR d v 16).1 (blkR d v 16).2 q :=
  notIn_of_apart ((List.pairwise_append.mp hm.sep).2.2 r hr _ (List.mem_map_of_mem hv)) (wr_nw hpre r hr)
    (blk_nw (hm.vec v hv)) hq

/-- A header's byte lies in a range of `wrL` before the registry. -/
theorem hdr_wrL {m : MachineData} (hpre : Pre m) {v : BitVec 64} (hv : v ∈ hd5 m) {i : Nat} (hi : i < 24) :
    ∃ j < 5, ∃ r, (wrL m)[j]? = some r ∧ InRange r.1 r.2 (v + BitVec.ofNat 64 i) := by
  have hnw := wr_nw hpre
  simp only [hd5, vs0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  have hps := ps_nw hpre
  unfold NoWrap at hps
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact ⟨3, by decide, _, rfl, inRange_add (hnw (aV m, 24) (by simp [wrL])) hi⟩
  · exact ⟨4, by decide, _, rfl, inRange_add (hnw (bV m, 24) (by simp [wrL])) hi⟩
  · refine ⟨2, by decide, _, rfl, ?_⟩
    rw [sV, at_add]; exact inRange_add (ps_nw hpre) (by omega)
  · refine ⟨0, by decide, _, rfl, ?_⟩
    rw [pV, fa, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fa_stack hpre (by omega)
  · refine ⟨0, by decide, _, rfl, ?_⟩
    rw [oV, fa, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fa_stack hpre (by omega)

/-- A range of `wrL` before the registry misses the registry. -/
theorem wrL_reg {m : MachineData} (hpre : Pre m) {j : Nat} (hj : j < 5) {r : BitVec 64 × Nat}
    (hr : (wrL m)[j]? = some r) {q : BitVec 64} (hq : InRange r.1 r.2 q) : ¬InRange base size q := by
  have hs := (List.pairwise_append.mp hpre.sep).1
  have hnw := wr_nw hpre r (List.mem_of_getElem? hr)
  exact notIn_of_apart (PSumHead.sep_at hs hj hr rfl) hnw base_nw hq

/-- A frame byte is not below the body's RSP. -/
theorem blw_fa {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 216) : ¬Blw m (B m + BitVec.ofNat 64 o) := by
  obtain ⟨hsp, hhi, -, -, hs, -, -⟩ := geo hpre
  have hk : KS = 856 := rfl
  have hw : (W KS m).toNat = (rspOf m).toNat - (stack + KS) := hs
  rw [Blw, inRange_iff (by rw [hw]; omega), fa_nat hpre ho, hw]
  omega

/-- A header's byte is not below the body's RSP. -/
theorem hdr_blw {m : MachineData} (hpre : Pre m) {v : BitVec 64} (hv : v ∈ hd5 m) {i : Nat} (hi : i < 24) :
    ¬Blw m (v + BitVec.ofNat 64 i) := by
  simp only [hd5, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv | rfl
  · exact (inStk_blw hpre).hdr hpre v hv i hi
  · rw [oV, fa, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact blw_fa hpre (by omega)

omit [XHostV] in
theorem vec_keep' {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e) (hc : word d' v = word d v)
    (hp : ptrAt d' v = ptrAt d v) (hl : lenAt d' v = lenAt d v) (hlive : capAt d v ≠ 0 → live d' (ptrAt d v) =
      live d (ptrAt d v)) (hM : capAt d v ≠ 0 → Mapped d' (ptrAt d v) (capAt d v * e)) : VecAt d' v e := by
  have hc' : capAt d' v = capAt d v := by unfold capAt; rw [hc]
  refine ⟨by rw [hl, hc']; exact h.le, by rw [hc']; exact h.capOk, fun h0 => ?_⟩
  rw [hc'] at h0 ⊢
  rw [hp]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.own h0
  exact ⟨o1, by rw [hlive h0]; exact o2, hM h0, o4, o5, o6⟩

/-- **The hints' vector, well formed** at every state the frame and the registry keep as the contract does. -/
theorem mk_vec {m : MachineData} (hpre : Pre m) {d : DataMem} (hfr : SameOutside m.dmem d (Wr m))
    (hko : KeptOut m.dmem d (Blk0 m)) (hlv : LiveK m d) : VecAt d (at' (psP m) 256) 24 := by
  have nw : ∀ q, (m.dmem.get? q).isSome → ¬InAny (wrL m ++ blk0L m) q → ¬Wr m q := fun q hs hn hw => by
    rcases hw with hw | hw | hw
    · exact hn (inAny_append.mpr (.inl hw))
    · exact hn (inAny_append.mpr (.inr hw))
    · rw [hw] at hs; exact absurd hs (by simp)
  have hp : NoWrap (psP m) 280 := (hpre.wMap (psP m, 280) (by simp)).2
  unfold NoWrap at hp
  have hh : ∀ i < 24, ¬Wr m (at' (psP m) 256 + BitVec.ofNat 64 i) := fun i hi => by
    have hq : MkBytes m.dmem (psP m) (at' (psP m) 256 + BitVec.ofNat 64 i) := .inl (inRange_add (by
      unfold NoWrap; simp only [at']; rw [toNat_add_ofNat _ _ (by omega)]; omega) hi)
    exact nw _ (hpre.hk _ hq).1 (hpre.hk _ hq).2
  obtain ⟨h0, h8, h16⟩ := hdr_keep hfr hh
  have hv := hpre.psOk.merkle
  have hin : ∀ i < capAt m.dmem (at' (psP m) 256) * 24, capAt m.dmem (at' (psP m) 256) ≠ 0 →
      (m.dmem.get? (ptrAt m.dmem (at' (psP m) 256) + BitVec.ofNat 64 i)).isSome ∧
        ¬Blk0 m (ptrAt m.dmem (at' (psP m) 256) + BitVec.ofNat 64 i) := fun i hi hc => by
    obtain ⟨-, -, -, o4, -, -⟩ := hv.own hc
    have h := hpre.mkB _ (by
      simp only [blkR, blkAt, hc, ↓reduceIte]; exact inRange_add o4 hi)
    exact ⟨h.1, fun hb => h.2 (inAny_append.mpr (.inr hb))⟩
  refine vec_keep' hv h0 h8 h16 (fun hc => ?_) (fun hc i hi => ?_)
  · have h := hin 0 (by have := hv.capOk; omega) hc
    rw [BitVec.add_zero] at h
    exact hlv _ h.1 h.2
  · have h := hin i hi hc
    exact hko _ h.2 h.1

omit [AllocModel] [XHostV] in
/-- The prover state's 256 bytes as at a cut, given a change that misses them. -/
theorem ps_word {m : MachineData} {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ i < 256, ¬X (psP m + BitVec.ofNat 64 i)) {o : Nat} (ho : o + 8 ≤ 256) :
    word d' (psP m + BitVec.ofNat 64 o) = word d (psP m + BitVec.ofNat 64 o) :=
  hf.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hX _ (by omega)

omit [XHostV] in
/-- **`Mem` through a change** that misses the kept vectors' headers and blocks, the registry entries at their
blocks, the prover state's first words; the hints' vector well formed after. -/
theorem _root_.X86.Pilot.PSumCuts.Mem.keepG {m : MachineData} {d d' : DataMem}
    {vs vs' : List (BitVec 64)} (hm : Mem m d vs) (hs : vs'.Sublist vs) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hh : ∀ v ∈ vs', ∀ i < 24, ¬X (v + BitVec.ofNat 64 i))
    (hb : ∀ v ∈ vs', ∀ q, InRange (blkR d v 16).1 (blkR d v 16).2 q → ¬X q)
    (hl : ∀ v ∈ vs', capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v))
    (hps : ∀ i < 256, ¬X (psP m + BitVec.ofNat 64 i)) (hsv : sV m ∈ vs')
    (hmk : VecAt d' (at' (psP m) 256) 24) : Mem m d' vs' := by
  have hbl : vs'.map (fun v => blkR d' v 16) = vs'.map (fun v => blkR d v 16) :=
    List.map_congr_left fun v hv => blkR_keep hf (hh v hv) 16
  have vk : ∀ v ∈ vs', VecAt d' v 16 := fun v hv => by
    have h := hm.vec v (hs.subset hv)
    obtain ⟨e0, e8, e16⟩ := hdr_keep hf (hh v hv)
    refine vec_keep' h e0 e8 e16 (hl v hv) fun hc i hi => ?_
    obtain ⟨-, -, o3, o4, -, -⟩ := h.own hc
    rw [show (d'.get? _).isSome = (d.get? _).isSome by
      rw [hf _ (hb v hv _ (by simp only [blkR, blkAt, hc, ↓reduceIte]; exact inRange_add o4 hi))]]
    exact o3 i hi
  refine ⟨vk, ⟨vk _ hsv, hmk⟩, ?_, fun v hv => by rw [blkR_keep hf (hh v hv)]; exact hm.nb v (hs.subset hv), ?_, ?_⟩
  · rw [hbl]
    exact hm.sep.sublist ((hs.map _).append_left _)
  · rw [← BitVec.add_zero (psP m), ps_word hf hps (o := 0) (by decide), BitVec.add_zero]; exact hm.ground
  · show (word d' (psP m + BitVec.ofNat 64 224)).toNat ≤ 4
    rw [ps_word hf hps (o := 224) (by decide)]; exact hm.n4

/-- What a change through a `free` gives. -/
structure FreeOut (m : MachineData) (d d' : DataMem) (vs : List (BitVec 64)) : Prop where
  fr : SameOutside m.dmem d' (Wr m)
  ko : KeptOut m.dmem d' (Blk0 m)
  lv : LiveK m d'
  ws : WordsAt d' (B m) (svWs m ++ rWs m)
  mem : Mem m d' vs
  vec : ∀ v ∈ vs, vecP d' v = vecP d v ∧ word d' v = word d v
  ps : psAt m d' = psAt m d
  lp : word d' (B m) = word d (B m)

/-- **Through a `free` of `v0`'s block** after a walk below the body's RSP: the other vectors, the frame, the
prover state as before. -/
theorem afterFree {m : MachineData} (hpre : Pre m) {st : MachineState} {d' : DataMem} {v0 : BitVec 64}
    {vs : List (BitVec 64)} (bd : Body m st) (hmem : Mem m st.data.dmem (v0 :: vs)) (hvs : ∀ v ∈ vs, v ∈ hd5 m)
    (hsv : sV m ∈ vs)
    (hf : SameOutside st.data.dmem d' (fun q => Blw m q ∨
      InRange (blkR st.data.dmem v0 16).1 (blkR st.data.dmem v0 16).2 q ∨ InRange base size q))
    (hl : ∀ q, ((blkR st.data.dmem v0 16).2 ≠ 0 → q ≠ ptrAt st.data.dmem v0) → live d' q = live st.data.dmem q)
    (hko : KeptOut st.data.dmem d' (InRange (blkR st.data.dmem v0 16).1 (blkR st.data.dmem v0 16).2)) :
    FreeOut m st.data.dmem d' vs := by
  let R0 := blkR st.data.dmem v0 16
  have hnb := hmem.nb v0 (List.mem_cons_self ..)
  have r0nw : NoWrap R0.1 R0.2 := blk_nw (hmem.vec v0 (List.mem_cons_self ..))
  have outR0 : ∀ q, (m.dmem.get? q).isSome → ¬Blk0 m q → ¬InRange R0.1 R0.2 q := fun q hs hn hq => by
    rcases hnb _ hq with h | h
    · rw [inRange_back] at h; exact hn h
    · rw [inRange_back] at h; rw [h] at hs; exact absurd hs (by simp)
  have p0 : R0.2 ≠ 0 → InRange R0.1 R0.2 (ptrAt st.data.dmem v0) := fun h => by
    have := inRange_add r0nw (i := 0) (by omega)
    rwa [BitVec.add_zero] at this
  -- the frame
  have hfr : SameOutside m.dmem d' (Wr m) := (bd.fr.trans hf).mono fun q h => by
    rcases h with h | h | h | h
    · exact h
    · exact .inl ⟨Stack m, by simp [wrL], scr_stack hpre (.inl h)⟩
    · rcases hnb _ h with h' | h'
      · rw [inRange_back] at h'; exact .inr (.inl h')
      · rw [inRange_back] at h'; exact .inr (.inr h')
    · exact .inl ⟨(base, size), by simp [wrL], h⟩
  have hkom : KeptOut m.dmem d' (Blk0 m) := fun q hn hs =>
    hko q (outR0 q hs hn) (bd.ko q hn hs)
  have hlv : LiveK m d' := fun q hs hn =>
    (hl q fun h0 he => outR0 q hs hn (he ▸ p0 h0)).trans (bd.lv q hs hn)
  -- what misses the change
  have hs0 := hmem.sep
  have stR0 : ∀ q, InRange (Stack m).1 (Stack m).2 q → ¬InRange R0.1 R0.2 q := fun q hq =>
    wrL_out hpre hmem (r := Stack m) (by simp [wrL]) hq (List.mem_cons_self ..)
  have stReg : ∀ q, InRange (Stack m).1 (Stack m).2 q → ¬InRange base size q := fun q hq =>
    wrL_reg hpre (j := 0) (by decide) rfl hq
  have hdr : ∀ v ∈ vs, ∀ i < 24, ¬(Blw m (v + BitVec.ofNat 64 i) ∨ InRange R0.1 R0.2 (v + BitVec.ofNat 64 i) ∨
      InRange base size (v + BitVec.ofNat 64 i)) := fun v hv i hi => by
    obtain ⟨j, hj, r, hr, hq⟩ := hdr_wrL hpre (hvs v hv) hi
    rintro (h | h | h)
    · exact hdr_blw hpre (hvs v hv) hi h
    · exact wrL_out hpre hmem (List.mem_of_getElem? hr) hq (List.mem_cons_self ..) h
    · exact wrL_reg hpre hj hr hq h
  have hblk : ∀ v ∈ vs, ∀ q, InRange (blkR st.data.dmem v 16).1 (blkR st.data.dmem v 16).2 q →
      ¬(Blw m q ∨ InRange R0.1 R0.2 q ∨ InRange base size q) := fun v hv q hq => by
    have hv' : v ∈ v0 :: vs := List.mem_cons_of_mem _ hv
    have hnw := blk_nw (hmem.vec v hv')
    rintro (h | h | h)
    · exact (inStk_blw hpre).blk hpre hmem hv' q hq h
    · have hp := List.pairwise_append.mp hs0
      have hc := (List.pairwise_cons.mp hp.2.1).1 _ (List.mem_map_of_mem hv)
      exact notIn_of_apart hc r0nw hnw h hq
    · exact wrL_out hpre hmem (r := (base, size)) (by simp [wrL]) h hv' hq
  have hpsX : ∀ i < 256, ¬(Blw m (psP m + BitVec.ofNat 64 i) ∨ InRange R0.1 R0.2 (psP m + BitVec.ofNat 64 i) ∨
      InRange base size (psP m + BitVec.ofNat 64 i)) := fun i hi => by
    have hq := inRange_add (ps_nw hpre) hi
    rintro (h | h | h)
    · exact ps_out hpre hi (scr_stack hpre (.inl h))
    · exact wrL_out hpre hmem (r := (psP m, 256)) (by simp [wrL]) hq (List.mem_cons_self ..) h
    · exact wrL_reg hpre (j := 2) (by decide) rfl hq h
  have hfrX : ∀ o, o < 216 → ¬(Blw m (B m + BitVec.ofNat 64 o) ∨ InRange R0.1 R0.2 (B m + BitVec.ofNat 64 o) ∨
      InRange base size (B m + BitVec.ofNat 64 o)) := fun o ho => by
    have hq := fa_stack hpre ho
    rintro (h | h | h)
    · exact blw_fa hpre ho h
    · exact stR0 _ hq h
    · exact stReg _ hq h
  have hlv' : ∀ v ∈ vs, capAt st.data.dmem v ≠ 0 →
      live d' (ptrAt st.data.dmem v) = live st.data.dmem (ptrAt st.data.dmem v) := fun v hv hc => by
    refine hl _ fun h0 he => ?_
    have hv' : v ∈ v0 :: vs := List.mem_cons_of_mem _ hv
    have hq : InRange (blkR st.data.dmem v 16).1 (blkR st.data.dmem v 16).2 (ptrAt st.data.dmem v) := by
      have := inRange_add (blk_nw (hmem.vec v hv')) (i := 0) (by
        simp only [blkR, blkAt, hc, ↓reduceIte]; have := (hmem.vec v hv').capOk; omega)
      rwa [BitVec.add_zero] at this
    exact hblk v hv _ hq (.inr (.inl (he ▸ p0 h0)))
  have hmk := mk_vec hpre hfr hkom hlv
  refine ⟨hfr, hkom, hlv, bd.ws.keep hf fun p hp i hi => ?_, hmem.keepG (List.sublist_cons_self _ _) hf hdr hblk
    hlv' hpsX hsv hmk, fun v hv => ⟨vecP_keep hf (hmem.vec v (List.mem_cons_of_mem _ hv)) (hdr v hv) (hblk v hv),
      (hdr_keep hf (hdr v hv)).1⟩, ?_, hf.word fun i hi => hfrX i (by omega)⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine hfrX _ ?_
    simp only [svWs, rWs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only <;> omega
  · refine StackOpenHead.psOf_eq (fun q hq => hf q ?_) ?_ ((mk_fr hpre hfr).trans (mk_fr hpre bd.fr).symm)
    · have h := hpsX (q - psP m).toNat (by unfold InRange at hq; omega)
      rwa [inRange_back] at h
    · have hsv' : sV m ∈ v0 :: vs := List.mem_cons_of_mem _ hsv
      exact stream_keep hf (hmem.vec _ hsv') (hdr _ hsv) (hblk _ hsv)

end

end

end X86.Pilot.PSumFreeKit
