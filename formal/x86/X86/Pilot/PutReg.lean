module

public import X86.Pilot.PutCell

/-!
# `Mem::put`: the `Mem` through an allocator call

`inv_reg`: the invariant, the blocks and the decoded `Mem` through a change missing the header and the `Mem`'s blocks
that may change the registry, as long as each block stays live and data memory (`malloc`, `free`, `grow_one` of the
work list's block).
-/

namespace X86.Pilot.Put

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsKeep
  X86.Pilot.ExecScalarsMemCall

@[expose] public section

variable [AllocModel] {d d' : DataMem} {M : BitVec 64}

/-- A vector through a change keeping its header, its block's registry entry and data memory. -/
theorem vec_keep' {v : BitVec 64} {e : Nat} (h : VecAt d v e) (hA : Agree d d' v 24)
    (hl : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v))
    (hk : capAt d v ≠ 0 → Mapped d' (ptrAt d v) (capAt d v * e)) : VecAt d' v e := by
  have ⟨w0, wp, wl⟩ := vec_hdr hA
  have hc : capAt d' v = capAt d v := by unfold capAt; rw [w0]
  refine ⟨by rw [wl, hc]; exact h.le, by rw [hc]; exact h.capOk, fun h0 => ?_⟩
  rw [hc] at h0 ⊢
  rw [wp]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.own h0
  exact ⟨o1, by rw [hl h0]; exact o2, hk h0, o4, o5, o6⟩

/-- **The invariant through an allocator call**: see the module doc. -/
theorem inv_reg (hi : MemInv d M) (hMn : NoWrap M 144) {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y)
    (hY : ∀ q, Y q → ¬InRange M 144 q ∧ ¬InMem d M q)
    (hl : ∀ b ∈ memBlocks d M, b.2 ≠ 0 → live d' b.1 = live d b.1)
    (hk : ∀ b ∈ memBlocks d M, b.2 ≠ 0 → Mapped d' b.1 b.2) :
    MemInv d' M ∧ memBlocks d' M = memBlocks d M ∧ memOf d' M = memOf d M := by
  have hF := foot_keep hi hf hY hMn
  have eB := blocks_eq hF.hdr hF.arr
  have hh := hF.hdr
  have hlen : lenAt d' M = lenAt d M := by unfold lenAt; rw [Agree.atR hh (o := 16) (by decide)]
  have hp : ptrAt d' M = ptrAt d M := hh.atR (o := 8) (by decide)
  have h0 : word d' M = word d M := hh.wd (by decide)
  have hcap : capAt d' M = capAt d M := by unfold capAt; rw [h0]
  have hpp : ∀ j < lenAt d M, pptr d' M j = pptr d M j := fun j hj => by
    unfold pptr; rw [hp]; exact hF.arr.atR (o := 24 * j + 8) (by omega)
  have hblk : ∀ (hc : capAt d M ≠ 0), (vblk d M 24).2 = capAt d M * 24 := fun hc => by
    show blkAt d M 24 = _; exact blk_eq hc
  have hpg : PagesAt d' M := by
    have h := hi.pages
    refine ⟨vec_keep' h.vec (agree_mono hh (by decide)) (fun hc => hl _ mem_arr (by rw [hblk hc]; omega))
      (fun hc => by have := hk _ mem_arr (by rw [hblk hc]; omega); rwa [hblk hc] at this),
      by rw [hcap]; exact h.cap, by rw [hlen]; exact h.len, fun j hj => ?_, fun j hj => ?_,
      fun i j hi' hj hne => ?_, fun hc => ?_⟩
    · rw [hlen] at hj
      rw [hp, hF.arr.atR (o := 24 * j) (by omega), hF.arr.atR (o := 24 * j + 16) (by omega)]
      exact h.desc j hj
    · rw [hlen] at hj
      obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := h.own j hj
      rw [hpp j hj, hp, hcap, hl _ (mem_page hj) (show (1572864 : Nat) ≠ 0 by decide)]
      exact ⟨o1, o2, hk _ (mem_page hj) (show (1572864 : Nat) ≠ 0 by decide), o4, o5, o6, o7⟩
    · rw [hlen] at hi' hj
      rw [hpp i hi', hpp j hj]
      exact h.pp i j hi' hj hne
    · rw [hcap] at hc ⊢
      rw [hp]
      exact h.am hc
  have hmk : ∀ q, Y q → ¬InRange (at' M 24) 32 q ∧ (GPowX.mN d (at' M 24) ≠ 0 →
      ¬InRange (GPowX.mP d (at' M 24)) (24 * GPowX.mN d (at' M 24)) q) := fun q h => by
    refine ⟨fun h' => (hY q h).1 ?_, fun hn h' => (hY q h).2 ⟨_, mem_links, h'⟩⟩
    obtain ⟨hk', he⟩ := inRange_eq h'
    generalize (q - at' M 24).toNat = k at hk' he
    subst he
    unfold at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_self hMn (by omega)
  obtain ⟨hlk, hlIs, -⟩ := hi.links.keep hf hmk fun hn => hl _ mem_links (by omega)
  have eN : GPowX.mN d' (at' M 24) = GPowX.mN d (at' M 24) := hlIs.1
  have eL : GPowX.mL d' (at' M 24) = GPowX.mL d (at' M 24) := hlIs.2.1
  have hu : usedAt d' M = usedAt d M := by unfold usedAt; rw [Agree.atR hh (o := 128) (by decide)]
  have hv : ∀ {o e : Nat}, 0 < e → o + 24 ≤ 144 → VecAt d (at' M o) e →
      vblk d (at' M o) e ∈ memBlocks d M →
      VecAt d' (at' M o) e := fun {o e} he ho hV hb => by
    have hb2 : ∀ (hc : capAt d (at' M o) ≠ 0), (vblk d (at' M o) e).2 = capAt d (at' M o) * e := fun hc => by
      show blkAt _ _ _ = _; unfold blkAt; simp [hc]
    have hne : ∀ (hc : capAt d (at' M o) ≠ 0), capAt d (at' M o) * e ≠ 0 := fun hc h' =>
      by rcases Nat.mul_eq_zero.mp h' with h' | h' <;> omega
    exact vec_keep' hV (Agree.sub hh ho) (fun hc => hl _ hb (by rw [hb2 hc]; exact hne hc))
      fun hc => by have := hk _ hb (by rw [hb2 hc]; exact hne hc); rwa [hb2 hc] at this
  refine ⟨⟨hpg, by unfold UsedOk; rw [hu, hlen]; exact hi.used, hlk,
    hv (by decide) (by decide) hi.chains mem_chains, hv (by decide) (by decide) hi.edges mem_edges,
    hv (by decide) (by decide) hi.unread mem_unread, by rw [eB]; exact hi.apart,
    fun b hb h0 => by rw [eB] at hb; exact ⟨hk b hb h0, (hi.own b hb h0).2⟩,
    by rw [eN, eL]; exact hi.half, by rw [eB]; exact hi.gh⟩, eB, memOf_congr hF⟩

end

end X86.Pilot.Put
