module

public import X86.Pilot.NodeAggStepLists1

/-!
# `Node::__aggregate_with`: what `claim_lists` writes

From the cut, `w141` writes the return slot and `claim_lists` writes `out` (the frame at 704), its fresh blocks, the
registry and its stack (`CY`). Each such byte lies in the window outside the frame's `[0, 704)`, in the registry, or
was not data memory at the cut (`call_cls`); so none is a frame byte below 704 (`call_fr`) nor a byte of a range not
data memory at the entry (`call_blk`); the registry's entries of the call's data memory are kept (`call_live`).
-/

namespace X86.Pilot.NodeAggStepLists

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {K Kc D : Nat} {m : MachineData}

/-- The bytes `w141` and `claim_lists` may write. -/
def CY (m d d' : MachineData) (q : BitVec 64) : Prop :=
  InLim m [(0, 24, 32)] q ∨ ClaimLists.Wr d (ClaimLists.blk1 d d') (ClaimLists.blk2 d d') q

section
variable (hc : Calls F Kc D) (hpre : Pre K Kc F m) {i : Nat} {B : BitVec 64} {st : MachineState}
  {d d' : MachineData} (h : AtCall K m i B st d) (hq : ClaimLists.Post d d')
include hc hpre h hq

theorem call_cls {q : BitVec 64} (hy : CY m d d' q) :
    ((W K m).toNat ≤ q.toNat ∧ (q.toNat < (G m).toNat ∨ ((G m).toNat + 704 ≤ q.toNat ∧
      q.toNat < (G m).toNat + 704 + 48))) ∨ InRange base size q ∨ st.data.dmem.get? q = none := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  obtain ⟨hd24, hWR, hlo⟩ := call_nums hc hpre h
  have hkc := hc.kc
  obtain ⟨-, -, -, -, ph1, ph2, -, -, -, -⟩ := hq
  have fr : ∀ {p : BitVec 64} {n : Nat}, (n ≠ 0 → ∀ t < n, d.dmem.get? (p + BitVec.ofNat 64 t) = none) →
      InRange p n q → st.data.dmem.get? q = none := by
    intro p n hn hin
    have h0 : n ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
    have hd := in_blk (P := fun q => d.dmem.get? q = none) (hn h0) hin
    rcases e : st.data.dmem.get? q with _ | b
    · rfl
    · have := h.k1 q (by rw [e]; rfl)
      rw [hd] at this
      exact absurd this (by decide)
  rcases hy with hy | hy | hy | hy | hy | hy
  · have := inLim_le (lo := 24) (hi := 32) (by decide) hy
    exact .inl ⟨by omega_only [this, hr, hw, h1, h2], .inl (by omega_only [this, hr, hg, h1, h2])⟩
  · have hout : ClaimLists.outOf d = fa m 704 := h.rdi
    have hfa : (fa m 704).toNat = (G m).toNat + 704 := fa_nat hpre (by decide)
    rw [hout, inRange_iff (by rw [hfa]; omega_only [hg, h1, h2, h3]), hfa] at hy
    exact .inl ⟨by omega_only [hy, hg, hw, h1, h2], .inr hy⟩
  · exact .inr (.inr (fr (fun h0 => (ph1.2 (fun e => h0 (by simp [e]))).2.1.2.1) hy))
  · exact .inr (.inr (fr (fun h0 => (ph2.2 (fun e => h0 (by simp [e]))).2.1.2.1) hy))
  · exact .inr (.inl hy)
  · rw [inRange_iff (by rw [hWR]; omega_only [hlo, hr, h3]), hWR] at hy
    exact .inl ⟨by omega_only [hy, hw, hr, h1, h2, hkc, hlo], .inl (by omega_only [hy, hr, hg, hlo, h1, h2])⟩

/-- No frame byte below 704. -/
theorem call_fr {q : BitVec 64} (a : (G m).toNat ≤ q.toNat) (b : q.toNat < (G m).toNat + 704) : ¬CY m d d' q :=
  fun hy => by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  rcases call_cls hc hpre h hq hy with ⟨-, e | e⟩ | e | e
  · omega_only [a, e]
  · omega_only [b, e]
  · exact in_blk (P := fun x => x ≠ q) (win_reg hpre (q := q) (by omega_only [a, hg, hw, h1, h2])
      (by omega_only [b, hg, h1, h2])) e rfl
  · have hm := (r0_map hpre h.bd.ko).1 (q.toNat - (R0 m).toNat) (by omega_only [a, b, hg, hr, h1, h2])
    rw [show R0 m + BitVec.ofNat 64 (q.toNat - (R0 m).toNat) = q by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega_only [a, b, hg, hr, h1, h2, h3])]
      omega_only [a, hg, hr, h1, h2], e] at hm
    exact absurd hm (by decide)

/-- No byte data memory at the cut, not at the entry, outside the registry. -/
theorem call_new {q : BitVec 64} (hm : m.dmem.get? q = none) (hs : (st.data.dmem.get? q).isSome)
    (hb : ¬InRange base size q) : ¬CY m d d' q := fun hy => by
  obtain ⟨h1, h2, h3, hw, hg, -, hr, h8⟩ := geo hpre
  rcases call_cls hc hpre h hq hy with ⟨a, e⟩ | e | e
  · have : (m.dmem.get? q).isSome := by
      have e' : q = W K m + BitVec.ofNat 64 (q.toNat - (W K m).toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by omega_only [a, e, hw, hg, h1, h2, h3])]
        omega_only [a]
      rw [e']
      exact hpre.stk.wMap _ (by omega_only [a, e, hw, hg, h1, h2])
    rw [hm] at this
    exact absurd this (by decide)
  · exact hb e
  · rw [e] at hs
    exact absurd hs (by decide)

/-- No byte of a range data memory at the cut, none at the entry, apart from the registry. -/
theorem call_blk {p : BitVec 64} {n : Nat} (hfr : ∀ t < n, m.dmem.get? (p + BitVec.ofNat 64 t) = none)
    (hmp : Mapped st.data.dmem p n) (hnw : NoWrap p n) (hag : Apart p n base size) {q : BitVec 64}
    (hin : InRange p n q) : ¬CY m d d' q :=
  call_new hc hpre h hq (in_blk (P := fun x => m.dmem.get? x = none) hfr hin)
    (in_blk (P := fun x => (st.data.dmem.get? x).isSome) hmp hin) fun hb => by
      have bnw := AllocModel.base_nw
      unfold Apart at hag
      unfold NoWrap at hnw bnw
      rw [inRange_iff hnw] at hin
      rw [inRange_iff bnw] at hb
      omega

omit hc in
/-- The registry's entries of the call's data memory are the cut's. -/
theorem call_live {q : BitVec 64} (hs : (d.dmem.get? q).isSome) : live d'.dmem q = live st.data.dmem q := by
  obtain ⟨h1, h2, h3, hw, hg, -, hr, h8⟩ := geo hpre
  obtain ⟨-, -, -, -, ph1, ph2, -, lo, -, -⟩ := hq
  have ne : ∀ {p s : BitVec 64} {n : Nat}, ClaimLists.Ph d d'.dmem p s n → n = 0 ∨ q ≠ p := by
    intro p s n hph
    by_cases h0 : n = 0
    · exact .inl h0
    · refine .inr fun e => ?_
      have := (hph.2 h0).2.1.2.1 0 (by omega)
      rw [BitVec.add_zero, ← e] at this
      rw [this] at hs
      exact absurd hs (by decide)
  rw [lo.2.2 q (ne ph1) (ne ph2)]
  exact live_eq h.f1 (fun j hj hx => win_reg hpre
    (by have := inLim_le (lo := 24) (hi := 32) (by decide) hx; omega_only [this, hr, hw, h1, h2])
    (by have := inLim_le (lo := 24) (hi := 32) (by decide) hx; omega_only [this, hr, h1, h2]) j hj rfl) q

end

end

end X86.Pilot.NodeAggStepLists
