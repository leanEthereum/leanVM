module

public import X86.Auto.ViewETabKit
public import X86.Auto.StdVec
public meta import X86.Auto.ETabWalks
public meta import X86.Sym

/-!
# `multilinear::eq_table`'s two frees over view-native invariants

Each block, a block of the views, becomes the cut's heap range (`toHeap`, its pointer and size its vector view's
header words, `VecV.ldF`), is freed and leaves the views (`At2H.freeV`); the other vectors are kept (`VecV.keepV`).
-/

namespace X86.Auto.ETab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Auto.V
  X86.Code.F.Multilinear_eq_table_522dbc3e
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt rP nOf rV lenOf szOf)
open X86.Pilot.EqTab (eqTab Z K Tbl)

@[expose] public section

section
variable [XHostV] [AllocModel] {k D : Nat} {m : MachineData}

open Classical in
/-- **`high` dropped**, `IC` to `IS`. -/
theorem frHE (hp : Placed code k) (hlibc : Alloc.Libc) (hpre : Pre D m) {J : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 m J) (hA : At2H k m 96 (Ow D m ++ J) cC (IC D m) g st) :
    Eventually (stepX) (Nx k D m cS (IS D m)) st := by
  obtain ⟨⟨h18, h19, h16⟩, q, hh, o, hV, hL, hH, hO⟩ := id hA.p
  have hhl := hnB hpre
  have hld := hH.ldF hA rfl (o := 32) (o' := 40) rfl rfl (by omega) hhl
  have hsz : 16 * hn m < 2 ^ 64 := by
    have := EqTableSerial.pow_lt (n := nOf m - 10) (by have := hpre.old.n58; omega); unfold hn; omega
  have he : (eH.1.eval (cC.envAt k g st.data), (eH.2.eval (cC.envAt k g st.data)).toNat) = (hh, 16 * hn m) := by
    unfold eH; rw [hld.2, ev_bin, hld.1, ev_lit, ap_mul, toNat_mulLit hhl hsz]
  have hA' := At2H.toHeapV hA (win hpre) hJ (by unfold cw; omega) (by decide +kernel) (by decide +kernel)
    (regMap hpre (by decide +kernel) hA) he (hV.freshB (b := (hh, 16 * hn m)) (by simp))
    (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
  refine At2H.walk hp hA' wC (by walk_ret) ⟨fun st' hl => leafNo (fun hc => ?_) st' hl, fun st1 hl => ?_, trivial⟩
  · have h1 : _ = _ := hc.1
    simp only [sev_cmp, hld.1, ev_lit, cmp_eq, beq_iff_eq] at h1
    have := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhl] at this
    exact absurd this (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
  obtain ⟨hV1, hk1⟩ := leafR hpre hA' (by decide +kernel) hl.1 (by decide +kernel) hV
  refine (At2H.freeV hA' (win hpre) hl.1 hl.2.2 hlibc.free rfl frH2 fcH (by decide +kernel)
    (by rw [H_add (by decide +kernel) he]; rfl) ((hl.1.regs .rdi (.load 0 40 8) (by decide +kernel)).trans hld.2)
    hH.nz (B1 := [(q, 16384)]) (B2 := [(o, szOf m)]) hV1 (Iw := 0) ⟨_, rfl, winW0 hpre (rspF hA' (by decide +kernel)
      hl.1 (by decide +kernel)) (K' := stack) (by unfold cw; omega)⟩
    6 rfl fun st2 hV2 hk2 => ⟨aliases_var (by decide +kernel) _ _ _, ?_⟩).mono fun st2 h' => ⟨_, _, J1.filter hJ _, h'⟩
  exact ⟨⟨by auto_ghosts; exact h18, by auto_ghosts; exact h19, h16⟩, q, o, hV2,
    (hL.keepV hV.sep hk1 1 5).keepV hV1.sep hk2 1 5, hO.1, (hO.2.keepV hV.sep hk1 4 7).keepV hV1.sep hk2 4 7⟩

open Classical in
/-- **`low` dropped**, `IS` to `IF`. -/
theorem frLE (hp : Placed code k) (hlibc : Alloc.Libc) (hpre : Pre D m) {J : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 m J) (hA : At2H k m 96 (Ow D m ++ J) cS (IS D m) g st) :
    Eventually (stepX) (Nx k D m cF (IF D m)) st := by
  obtain ⟨⟨h18, h19, h16⟩, q, o, hV, hL, hO⟩ := id hA.p
  have hld := hL.ldF hA rfl (o := 8) (o' := 16) rfl rfl (by omega) (by decide)
  have he : (eL.1.eval (cS.envAt k g st.data), (eL.2.eval (cS.envAt k g st.data)).toNat) = (q, 16384) := by
    unfold eL; rw [hld.2, ev_lit]; rfl
  have hA' := At2H.toHeapV hA (win hpre) hJ (by unfold cw; omega) (by decide +kernel) (by decide +kernel)
    (regMap hpre (by decide +kernel) hA) he (hV.freshB (b := (q, 16384)) (by simp)) (by omega)
  refine At2H.walk hp hA' wS (by walk_ret) ⟨fun st' hl => leafNo (fun hc => ?_) st' hl, fun st1 hl => ?_, trivial⟩
  · have h1 : _ = _ := hc.1
    simp only [sev_cmp, hld.1, ev_lit, cmp_eq, beq_iff_eq] at h1
    simp at h1
  obtain ⟨hV1, hk1⟩ := leafR hpre hA' (by decide +kernel) hl.1 (by decide +kernel) hV
  refine (At2H.freeV hA' (win hpre) hl.1 hl.2.2 hlibc.free rfl frL2 fcL (by decide +kernel)
    (by rw [H_add (by decide +kernel) he]; rfl) ((hl.1.regs .rdi (.load 0 16 8) (by decide +kernel)).trans hld.2)
    hL.nz (B1 := []) (B2 := [(o, szOf m)]) hV1 (Iw := 0) ⟨_, rfl, winW0 hpre (rspF hA' (by decide +kernel)
      hl.1 (by decide +kernel)) (K' := stack) (by unfold cw; omega)⟩
    5 rfl fun st2 hV2 hk2 => ⟨aliases_var (by decide +kernel) _ _ _, ?_⟩).mono fun st2 h' => ⟨_, _, J1.filter hJ _, h'⟩
  exact ⟨⟨by auto_ghosts; exact h18, by auto_ghosts; exact h19, h16⟩, o, hV2, hO.1,
    (hO.2.keepV hV.sep hk1 4 6).keepV hV1.sep hk2 4 6⟩

end

end

end X86.Auto.ETab
