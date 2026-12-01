module

public import X86.Pilot.OSWStep100
public meta import X86.Code.F.Open_slot_weights_a7fa06b0
public meta import X86.Sym

/-!
# `slot_weights`: the product written

`after110`: what a walk from 110 leaves, the product written as the output's entry `1600 (first + segment) + j`.
`step110`: walk `v110` to the inner head with `j + 1`, the outer head with `segment + 1`, or, the last segment done,
the tail jump to `free(segments)` (`FreeAt`).
-/

namespace X86.Pilot.OSW

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.OSWWalks X86.Pilot.OSWWalksL X86.Code.F.Open_slot_weights_a7fa06b0

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The output's entry `c16 m s + j`: its address. -/
def elA (m : MachineData) (p : BitVec 64) (s j : Nat) : BitVec 64 := p + BitVec.ofNat 64 (16 * (c16 m s + j))

/-- The environment of a walk from 110. -/
def E110 (m d : MachineData) (p : BitVec 64) (s j : Nat) : Env :=
  Env.ofMachine d [(B m, 152), (elA m p s j, 16)] (fun _ => 0) 0

/-- **The product written**: `Mem` with one more entry, the output's `Vec` and the loop's words kept. -/
theorem after110 {D : Nat} {m d : MachineData} {blk p : BitVec 64} {s j : Nat} (hpre : Pre D m)
    (h : HIn D m blk p s j d) (hwf : (E110 m d p s j).WF) {S : SState} {d' : MachineData}
    (hm1 : Match (E110 m d p s j) S d') (hww : writesWithin S [(1, 0, 16)] = true)
    (hsy : symsAt S 1 16 elW = true) (hrg : S.regions = [152, 16])
    (hax : (E110 m d p s j).regs .rax = (mulW (eqV m s) (wV m j)).1)
    (hdx : (E110 m d p s j).regs .rdx = (mulW (eqV m s) (wV m j)).2) :
    Mem D m blk p (c16 m s + j + 1) d' ∧ Out m p d'.dmem ∧ WordsAt d'.dmem (B m) (lw78 m blk ++ lw100 m s) := by
  have hs := hpre.stk
  have hM := h.mem
  have hlt := h.lt
  have hjl := h.jl
  have hsz := hpre.sz
  have hcs : c16 m s + 1600 ≤ L m := by simp only [c16]; omega_only [hsz, hlt]
  have hpN := hM.pF.1
  unfold NoWrap at hpN
  have hel : NoWrap (elA m p s j) 16 := hM.pF.1.shift (by omega_only [hcs, hjl]) (by decide)
  have hf : SameOutside d.dmem d'.dmem (InRange (elA m p s j) 16) := by
    have h1 := hm1.sameOutside_range hwf hww (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl hel (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h1
    exact h1
  have hwid : ∀ q, InRange (elA m p s j) 16 q → InRange p (16 * L m) q := fun q hq =>
    hq.widen (by omega_only [hcs, hjl]) hM.pF.1 (by decide)
  have hWA := words_walk hm1 hwf (r := 1) (sz' := 16) (by rw [hrg]; rfl) rfl hsy
  have hv := val_at hlt hjl
  have h0 := hWA (0, (Sym.reg .rax).eval (E110 m d p s j)) (List.mem_map.mpr ⟨(0, .reg .rax), by simp [elW], rfl⟩)
  have h8 := hWA (8, (Sym.reg .rdx).eval (E110 m d p s j)) (List.mem_map.mpr ⟨(8, .reg .rdx), by simp [elW], rfl⟩)
  rw [BitVec.add_zero] at h0
  have hT : TblAt d'.dmem p (valB m (c16 m s + j + 1)) (L m) :=
    tbl_set hM.pT hM.pF.1 (i := c16 m s + j) (by omega_only [hcs, hjl]) hf
      (by rw [valB_new, show val m (c16 m s + j) = _ from hv]; exact h0.trans hax)
      (by rw [valB_new, show val m (c16 m s + j) = _ from hv]; exact h8.trans hdx)
      fun j' hj' => valB_succ m _ j' hj'
  refine ⟨Mem.upd hpre hM (lo := 0) (hi := 0) (.inl (by decide)) hf (fun q hq => .inr (.inr (hwid q hq))) hm1.df
    (hm1.kept hwf) hT, out_keep hpre hM h.out (lo := 0) (hi := 0) (by decide) hf (fun q hq => .inr (hwid q hq)),
    h.lw.keep hf fun w hw i hi hx => ?_⟩
  have h16 := List.all_eq_true.mp (lwl_ge m blk s) w hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h16
  exact RustAlloc.not_fresh hM.pF (mapped_in hs.wMap (fr_word_win hs h16.2 hi)) (hwid _ hx)

end

end

end X86.Pilot.OSW
