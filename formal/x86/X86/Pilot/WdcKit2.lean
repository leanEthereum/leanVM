module

public import X86.Pilot.WdcEntryKit

/-!
# `derive_config`: back from a `malloc` of one word at the frame's base
-/

namespace X86.Pilot.WdcKit2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Pilot.WdcModel X86.Pilot.WdcKit
open X86.Pilot.WdcEntryKit

@[expose] public section

/-- A byte of a range that was not data memory was not. -/
theorem fresh_byte {d : DataMem} {a q : BitVec 64} {n : Nat} (hf : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = none)
    (h : InRange a n q) : d.get? q = none := by
  have e : a + BitVec.ofNat 64 (q - a).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [← e]
  exact hf _ h

/-- Two facts as `AllOf`. -/
theorem allOf2 {α : Type} {f : α → Prop} {a b : α} (ha : f a) (hb : f b) : AllOf f [a, b] := by
  simp only [AllOf]
  exact ⟨ha, hb, trivial⟩

/-- Three facts as `AllOf`. -/
theorem allOf3 {α : Type} {f : α → Prop} {a b c : α} (ha : f a) (hb : f b) (hc : f c) : AllOf f [a, b, c] := by
  simp only [AllOf]
  exact ⟨ha, hb, hc, trivial⟩

/-- A table's offsets in `[8, 208)`, from the list of offsets. -/
theorem offs_of {ws : List (Nat × BitVec 64)} (os : List Nat) (he : ws.map Prod.fst = os)
    (h : os.all (fun o => decide (8 ≤ o) && decide (o + 8 ≤ 208)) = true) : ∀ q ∈ ws, 8 ≤ q.1 ∧ q.1 + 8 ≤ 208 := by
  intro q hq
  have := List.all_eq_true.mp h q.1 (he ▸ List.mem_map_of_mem hq)
  simpa using this

/-- `!((log_n - 12) >> 2)` for each `log_n` from 16 to 30. -/
theorem nx_tab : ∀ a : Fin 15, UnOp.apply .not .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64
    (BitVec.ofNat 64 18446744073709551604) (BitVec.ofNat 64 (a.val + 16))) (BitVec.ofNat 64 2)) =
    BitVec.ofNat 64 (2 ^ 64 - 1 - (a.val + 16 - 12) / 4) := by
  decide +kernel

theorem nx_eval (x : BitVec 64) (h1 : 16 ≤ x.toNat) (h2 : x.toNat ≤ 30) : UnOp.apply .not .W64 (BinOp.apply .shr .W64
    (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551604) x) (BitVec.ofNat 64 2)) =
    BitVec.ofNat 64 (2 ^ 64 - 1 - (x.toNat - 12) / 4) := by
  have e : x = BitVec.ofNat 64 ((⟨x.toNat - 16, by omega⟩ : Fin 15).val + 16) := by
    rw [show (⟨x.toNat - 16, by omega⟩ : Fin 15).val + 16 = x.toNat by simp only; omega, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have := nx_tab ⟨x.toNat - 16, by omega⟩
  rw [← e, show x.toNat - 16 + 16 - 12 = x.toNat - 12 by omega] at this
  exact this

section
variable [AllocModel]

/-- **The registry through a walk** whose written ranges are apart from it. -/
theorem live_walk [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hg : AllOf (fun q : Nat × Nat × Nat => Apart ((R[q.1]?.map (·.1)).getD 0) q.2.2 base size) lim) :
    ∀ q, live st.data.dmem q = live d.dmem q := by
  refine live_eq (hm.sameOutside_within hwf hw) fun i hi ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
  have hA := mem_of_allOf hg hp
  rw [Env.ofMachine_regions] at hb
  rw [hb, Option.map_some, Option.getD_some] at hA
  dsimp only at hA
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at hA
  unfold NoWrap at b0
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  omega

end

section
variable [AllocModel] [XHostV]

/-- The callee's stack at a call from the frame's base. -/
theorem winAt {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m + BitVec.ofNat 64 8) :
    (win d).toNat = (B m).toNat + 8 - stack ∧ stack ≤ (B m).toNat + 8 := by
  obtain ⟨hB, -, h0, h8, -⟩ := geo hpre
  have hd : (rspOf d).toNat = (B m).toNat + 8 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  unfold win
  rw [toNat_below (by omega), hd]
  exact ⟨rfl, by omega⟩

/-- The frame's words at offsets from 8 miss a `malloc`'s frame. -/
theorem mallocX {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (hsp : rspOf d = B m + BitVec.ofNat 64 8)
    {p : BitVec 64} {n : Nat} (hf : ∀ i < n, d.dmem.get? (p + BitVec.ofNat 64 i) = none)
    {ws : List (Nat × BitVec 64)} (hws : ∀ q ∈ ws, 8 ≤ q.1 ∧ q.1 + 8 ≤ 208) :
    ∀ q ∈ ws, ∀ j < 8, ¬(InRange p n (B m + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 j) ∨
      InRange base size (B m + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 j) ∨
      InRange (win d) stack (B m + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 j)) := by
  intro q hq j hj
  obtain ⟨ho1, ho2⟩ := hws q hq
  obtain ⟨hm', hg', ht'⟩ := frameByte hpre hk ho2 hj
  obtain ⟨hw, hs⟩ := winAt hpre hsp
  obtain ⟨hB, -, h0, h8, -⟩ := geo hpre
  rintro (h | h | h)
  · exact notIn_fresh hf hm' h
  · exact hg' h
  · rw [inRange_iff (by omega), ht', hw] at h
    omega

/-- A `malloc`'s frame inside `Wr`, over bytes data memory at `d`. -/
theorem mallocWr {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (hsp : rspOf d = B m + BitVec.ofNat 64 8)
    {p : BitVec 64} {n : Nat} (hf : ∀ i < n, d.dmem.get? (p + BitVec.ofNat 64 i) = none) {q : BitVec 64}
    (h : InRange p n q ∨ InRange base size q ∨ InRange (win d) stack q) : Wr m q := by
  obtain ⟨hw, hs⟩ := winAt hpre hsp
  obtain ⟨hB, hW, h0, h8, -⟩ := geo hpre
  rcases h with h | h | h
  · exact .inr (.inr (.inr (none_of_kept hk (fresh_byte hf h))))
  · exact .inr (.inl h)
  · have n2 : NoWrap (W 408 m) (stack + 408) := hpre.stk.wNw.mono (by omega)
    rw [inRange_iff (by omega), hw] at h
    exact .inr (.inr (.inl ((inRange_iff n2).mpr (by omega))))

omit [XHostV] in
/-- **Back from `malloc(8)`** at the frame's base: a fresh block of one word, the call's frame, the registry gaining
it alone. -/
theorem mallocBack {m d d' : MachineData} (hk : Kept m.dmem d.dmem)
    (hdi : (d.regs.get64 .rdi).toNat = 8) (hq : NonNull MallocPost d d') :
    Blk m d'.dmem (d'.regs.get64 .rax) 1 ∧ (∀ i < 8, d.dmem.get? (d'.regs.get64 .rax + BitVec.ofNat 64 i) = none) ∧
      SameOutside d.dmem d'.dmem (fun q => InRange (d'.regs.get64 .rax) 8 q ∨ InRange base size q ∨
        InRange (win d) stack q) ∧
      (∀ q, q ≠ d'.regs.get64 .rax → live d'.dmem q = live d.dmem q) ∧ Saved d d' := by
  obtain ⟨⟨-, hok, hsv⟩, h0r⟩ := hq
  obtain ⟨hF, -, hA, hfr⟩ := hok h0r
  simp only [reg] at hF hA hfr h0r
  rw [hdi] at hF hA hfr
  exact ⟨⟨h0r, hA.1, hF.2.2.1, hF.1, hF.2.2.2, fun i hi => none_of_kept hk (hF.2.1 i hi)⟩, hF.2.1, hfr, hA.2, hsv⟩

omit [XHostV] in
/-- A block through a `malloc` that keeps it. -/
theorem blk_malloc {m : MachineData} {d d' : DataMem} {p p' : BitVec 64} {c : Nat} (hb : Blk m d p c) (hc : 0 < c)
    (hf : ∀ i < 8, d.get? (p' + BitVec.ofNat 64 i) = none) {X : BitVec 64 → Prop}
    (hfr : SameOutside d d' (fun q => InRange p' 8 q ∨ X q)) (hX : ∀ i < c * 8, ¬X (p + BitVec.ofNat 64 i))
    (hl : ∀ q, q ≠ p' → live d' q = live d q) :
    Blk m d' p c ∧ Apart p (c * 8) p' 8 ∧
      ∀ i < c * 8, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) := by
  have hap : Apart p (c * 8) p' 8 := apart_fresh hb.map hb.nw (by omega) (by decide) hf
  have hne : p ≠ p' := by
    intro h
    have := hb.map 0 (by omega)
    rw [h, hf 0 (by decide)] at this
    exact absurd this (by decide)
  have hkp : ∀ i < c * 8, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) := fun i hi =>
    hfr _ fun h => h.elim (notIn_fresh hf (hb.map i hi)) (hX i hi)
  refine ⟨⟨hb.nz, (hl p hne).trans hb.live, fun i hi => ?_, hb.nw, hb.ag, hb.fr⟩, hap, hkp⟩
  rw [hkp i hi]
  exact hb.map i hi

end

end

end X86.Pilot.WdcKit2
