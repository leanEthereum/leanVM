module

public import X86.Pilot.GrpOrdRunsKit

/-!
# `child::group_order`: `runs`' allocation

`memR_of`: `MemR` from `MemS`, `runs`' block and the frame's words. `grp_le`: `groups ≤ n`. `alloc` (in
`GrpOrdAlloc2`): from 103, `runs` dangling (no group) or `__rust_alloc(16 groups, 8)`, then the runs' head or 180.
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

theorem n24R_eval [Labels] (E : Env) (r : Reg64) {n : Nat} (hr : E.regs r = BitVec.ofNat 64 n)
    (h : 24 * n < 2 ^ 63) : (n24R r).eval E = BitVec.ofNat 64 (24 * n) := by
  show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (E.regs r) (BitVec.ofNat 64 3))
    (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (E.regs r) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2)) = _
  have hs : BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * n) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := n) (show n < 2 ^ 64 by omega_only [h]), show n * 2 ^ 3 = 8 * n by omega_only []]
  rw [hr, hs]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, show 8 * n + 8 * n * 2 = 24 * n by omega_only []]

theorem grp_le {m : MachineData} (h : ∀ i < nOf m, stB m i ≤ 1) : ∀ j, j ≤ nOf m → grp m j ≤ j
  | 0, _ => Nat.le_refl _
  | j + 1, hj => by
    have := grp_le h j (by omega)
    have := h j (by omega)
    show grp m j + stB m j ≤ j + 1
    omega

section
variable [AllocModel] [XHostV]

theorem gN_le {m : MachineData} (h : Pre m) : gN m ≤ nOf m := grp_le h.bit _ (Nat.le_refl _)

omit [AllocModel] [XHostV] in
theorem ne_of_apart {a b : BitVec 64} {n k : Nat} (h : Apart a n b k) (hn : 0 < n) (hk : 0 < k) : a ≠ b := by
  intro e
  subst e
  unfold Apart at h
  omega

/-- **`MemR` from `MemS`**: writes in the frame's `[8, 56)`, `runs`' block, the stack below the frame and the
registry; `runs`' block and the registry as stated; the vector's words. `order`'s entries kept. -/
theorem memR_of {m : MachineData} (h : Pre m) {ob rb : BitVec 64} {d d' : MachineData} (hM : MemS m ob d)
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → InRange (B m + BitVec.ofNat 64 8) 48 q ∨ InRange rb (16 * gN m) q ∨
      InRange (W m) (stack + 120) q ∨ InRange base size q)
    (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem) (hz : gN m = 0 → rb = 8#64)
    (hnz : gN m ≠ 0 → rb ≠ 0 ∧ Fresh m.dmem d'.dmem rb (16 * gN m) ∧ live d'.dmem rb = some (16 * gN m) ∧
      (nOf m ≠ 0 → Apart rb (16 * gN m) ob (24 * nOf m)))
    (hlv : ∀ q, (gN m = 0 ∨ q ≠ rb) → live d'.dmem q = live d.dmem q)
    (hv : WordsAt d'.dmem (B m) [(16, BitVec.ofNat 64 (gN m)), (24, BitVec.ofNat 64 (nOf m)),
      (32, BitVec.ofNat 64 (gN m)), (40, rb)]) :
    MemR m ob rb d' ∧ ∀ f c, c ≤ nOf m → OrdAt d.dmem ob f c → OrdAt d'.dmem ob f c := by
  have wb := W_B h
  have fn := h.frame.2.1
  have hwn := h.wNw
  unfold NoWrap at fn hwn
  have rbF : ∀ q, InRange rb (16 * gN m) q → m.dmem.get? q = none ∧ (nOf m ≠ 0 → ¬InRange ob (24 * nOf m) q) := by
    intro q hq
    by_cases hg : gN m = 0
    · rw [hg] at hq; unfold InRange at hq; omega
    · obtain ⟨-, hF, -, hA⟩ := hnz hg
      refine ⟨fresh_none hF hq, fun hn hx => ?_⟩
      obtain ⟨-, hF', -, -⟩ := hM.blk.nz hn
      have a := hA hn
      have p1 := hF.1
      have p2 := hF'.1
      unfold Apart at a
      unfold NoWrap at p1 p2
      rw [inRange_iff p1] at hq
      rw [inRange_iff p2] at hx
      omega_only [a, hq, hx]
  have inWW : ∀ q, InRange (W m) (stack + 120) q → InRange (W m) (stack + 264) q := fun q hq => by
    rw [inRange_iff (by omega_only [hwn])] at hq
    exact (inRange_iff (by omega_only [hwn])).mpr (by omega_only [hq])
  have hob : nOf m ≠ 0 → (gN m = 0 ∨ ob ≠ rb) := fun hn => by
    by_cases hg : gN m = 0
    · exact .inl hg
    · exact .inr (ne_of_apart ((hnz hg).2.2.2 hn) (by omega) (by omega)).symm
  refine ⟨⟨⟨hz, hnz, fun q h1 h2 => ?_, fun hn => (hM.blk.z hn).1, fun hn => ?_⟩,
    (hM.f.trans hf).mono fun q hq => ?_, hM.cf.keep hf (fun p hp j hj hx => ?_) hdf hk, hv⟩, ?_⟩
  · rw [hlv q h1]
    by_cases hn : nOf m = 0
    · exact (hM.blk.z hn).2 q
    · exact (hM.blk.nz hn).2.2.2 q (h2.resolve_left hn)
  · obtain ⟨o0, hF, hlvo, -⟩ := hM.blk.nz hn
    exact ⟨o0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩, by rw [hlv ob ((hob hn).imp id fun e => e)]; exact hlvo⟩
  · rcases hq with hq | hq
    · exact hq
    · rcases hX q hq with hx | hx | hx | hx
      · exact .inr (.inl (inW h (lo := 8) (hi := 56) (by decide) (by decide) hx))
      · exact .inr (.inr (rbF _ hx).1)
      · exact .inr (.inl (inWW _ hx))
      · exact .inl hx
  · have ho := ws_off hp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hX _ hx with hx | hx | hx | hx
    · rw [fr_in h (by decide) (by decide) (by omega)] at hx; omega
    · have h1 := (rbF _ hx).1
      have h2 := h.frame.1 (p.1 + j) (by omega)
      rw [h1] at h2
      exact absurd h2 (by decide)
    · rw [inRange_iff (by omega_only [hwn]), toNat_add_ofNat _ _ (by omega_only [fn, ho, hj])] at hx
      omega_only [hx, wb, ho]
    · exact not_inRange_of_apart h.frame.2.2.1 h.frame.2.1 base_nw (by omega) hx
  · intro f c hc hO q hq
    have hn : nOf m ≠ 0 := by omega
    obtain ⟨-, hF, -, -⟩ := hM.blk.nz hn
    have p := hF.1
    unfold NoWrap at p
    have kw : ∀ o, o + 8 ≤ 24 → word d'.dmem (ob + BitVec.ofNat 64 (24 * q + o)) =
        word d.dmem (ob + BitVec.ofNat 64 (24 * q + o)) := fun o ho => hf.word fun j hj hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      have hj' : 24 * q + o + j < 24 * nOf m := by omega
      rcases hX _ hx with hx | hx | hx | hx
      · have a := ob_apart h hF hn
        unfold Apart at a
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [fn])]; omega_only [fn]),
          toNat_add_ofNat _ _ (by omega_only [fn]), toNat_add_ofNat _ _ (by omega_only [p, hj'])] at hx
        omega_only [hx, a, hj']
      · exact (rbF _ hx).2 hn ((inRange_iff hF.1).mpr (by
          rw [toNat_add_ofNat _ _ (by omega_only [p, hj'])]; omega_only [hj']))
      · have a := AllocZeroed.fresh_apart hF (by omega_only [hn]) h.wMap (by omega_only []) h.wNw
        exact not_inRange_of_apart (a.mono (Nat.le_refl _) (by omega_only [])) hF.1 (h.wNw.mono (by omega_only []))
          hj' hx
      · exact not_inRange_of_apart hF.2.2.2 hF.1 base_nw hj' hx
    obtain ⟨a0, a8, a16⟩ := hO q hq
    exact ⟨(kw 0 (by decide)).trans a0, (kw 8 (by decide)).trans a8, (kw 16 (by decide)).trans a16⟩

end

end

end X86.Pilot.GrpOrd
