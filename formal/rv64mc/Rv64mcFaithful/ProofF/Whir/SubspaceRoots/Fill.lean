/-
  Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Fill

  `subspace_roots`' second part (index 94 on): `Vec::with_capacity(log_n)` (for `log_n > 0` the inlined
  `GlobalAlloc::alloc` of `8 log_n` bytes, `halt` on `Err`), the layer's fill loop (index 152, `FillI j`: word `j`
  is `K(1 << (j + 1))`), its last word, the masks and the counts spilled, to the outer loop's head (index 314,
  `OuterI 0`); for `log_n = 0`, to the exit (index 998).

  ## Main definitions

  * `FillC`, `FillI`

  ## Main results

  * `entryB`, `fill`, `fillEnd`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Entry
import Rv64mcFaithful.ProofF.BytecodeNew.Cut

namespace Rv64mc.ProofF.Whir.SubspaceRoots

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW)
open Rv64mc.GenF.Verifier.Whir.SubspaceRoots (Link tmpl)
open Rv64mc.ProofF.Whir.SubspaceAt (total_upd ofNat_inj live_in_heap subK pro pro_frame SavedH
  allocAt_stack AllocB off_ne)

/-- **The layer filled up to word `j`** (index 162 once `j = n - 1`): the layer's first `j` words
`K(1 << (i + 1))`, the roots' one word `1`. -/
def FillC (env : EnvH) (L : Link) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m : MachineState) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  let n := (regs .x11).toNat
  ∃ (rp lp : Word) (g : LHeap) (X : MachineState), j < n ∧ n < 2 ^ 28 ∧ RootsH env live τ n 1 rp lp g M ∧
    rp.toNat % 8 = 0 ∧ lp.toNat % 8 = 0 ∧ M.getMem rp = 1#64 ∧
    (∀ i, i < j → M.getMem (lp + BitVec.ofNat 64 (8 * i)) = (Model.kShl (i + 1)).toBitVec) ∧
    FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m M ∧ env.Static M ∧ M.code = m.code ∧
    R .x2 = spR (regs .x2) ∧ R .x10 = BitVec.ofNat 64 j ∧ R .x25 = 1#64 ∧ R .x7 = lp ∧ R .x9 = regs .x11 ∧
    R .x30 = rp ∧
    R .x8 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo ∧
    ∀ a, spR (regs .x2) ≤ a → M.getMem a = (stores X (regs .x2) (exitList regs (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (BitVec.ofNat 64 n) 1#64 rp 1#64)).getMem a

/-- **The fill loop's head at word `j`** (index 152): the pointer to word `j` in `a2`, `n - 1` in `a1`. -/
def FillI (env : EnvH) (L : Link) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m : MachineState) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  FillC env L live τ regs m j R M ∧ R .x12 = R .x7 + BitVec.ofNat 64 (8 * j) ∧
    R .x11 = BitVec.ofNat 64 ((regs .x11).toNat - 1)

set_option maxRecDepth 8192 in
/-- **A frame word at an offset** at or above another, both from `-0x1d0` up. -/
theorem off_le {top c d : Word} (ht : 0x1d0 ≤ top.toNat) (hd : 0xfffffffffffffe30#64 ≤ d) (h : d ≤ c) :
    top + d ≤ top + c := by
  rw [BitVec.le_def] at hd h ⊢
  have e : (0xfffffffffffffe30#64 : Word).toNat = 2 ^ 64 - 0x1d0 := rfl
  rw [e] at hd
  have := c.isLt
  have := d.isLt
  have := top.isLt
  have h1 : (top + c).toNat = top.toNat + c.toNat - 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (top + d).toNat = top.toNat + d.toNat - 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  clear e
  omega

set_option maxRecDepth 8192 in
/-- **The exit's words from the saves and the slots.** -/
theorem exit_reads {m M : MachineState} {top : Word} {regs : Reg → Word} {A lc rc rp len : Word}
    (ht : 0x1d0 ≤ top.toNat) (hsv : SavedH m top regs M)
    (h38 : M.getMem (top + 0xfffffffffffffe38#64) = A + 8#64) (h40 : M.getMem (top + 0xfffffffffffffe40#64) = A)
    (h48 : M.getMem (top + 0xfffffffffffffe48#64) = lc)
    (h50 : M.getMem (top + 0xfffffffffffffe50#64) = regs .x10)
    (h68 : M.getMem (top + 0xffffffffffffff68#64) = rc) (h70 : M.getMem (top + 0xffffffffffffff70#64) = rp)
    (h78 : M.getMem (top + 0xffffffffffffff78#64) = len) (a : Word) :
    M.getMem a = (stores M top (exitList regs A lc rc rp len)).getMem a := by
  refine (stores_self _ (fun p hp => ?_) a).symm
  simp only [exitList, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  all_goals dsimp only
  all_goals try
    rw [hsv _ (off_le ht (by decide) (by decide))]
    simp only [pro]
    repeat (first | rw [MachineState.getMem_setMem_eq] | rw [off_ne (by decide)])
  exacts [h38, h40, h48, h50, h68, h70, h78]

/-- **`allocate_first_fit` keeps the caller's frame** but the result's slot. -/
theorem aff_keep {env : EnvH} {hs : List Hole} {R : Reg → Word} {M M1 : MachineState} {top a : Word}
    (hf : ∀ a, ¬ AffW hs R M a → M1.getMem a = M.getMem a) (h10 : R .x10 = top + 0xffffffffffffff80#64)
    (h11 : (R .x11 + 8).toNat < env.stackLimit.toNat) (hhs : ∀ h ∈ hs, h.stop ≤ env.stackLimit.toNat)
    (ht : env.stackLimit.toNat + 0x1d0 ≤ top.toNat)
    (ha : ((top.toNat - 0x1d0 ≤ a.toNat ∧ a.toNat < top.toNat - 0x80) ∨ top.toNat - 0x68 ≤ a.toNat)) :
    M1.getMem a = M.getMem a := by
  have t80 : (top + 0xffffffffffffff80#64).toNat = top.toNat - 0x80 := subK rfl (by omega)
  have t8 : (top + 0xffffffffffffff80#64 + 8).toNat = top.toNat - 0x78 := by
    rw [BitVec.toNat_add, t80]; have : (8 : Word).toNat = 8 := rfl; omega
  have t16 : (top + 0xffffffffffffff80#64 + 16).toNat = top.toNat - 0x70 := by
    rw [BitVec.toNat_add, t80]; have : (16 : Word).toNat = 16 := rfl; omega
  refine hf a fun hw => ?_
  unfold AffW at hw
  rw [h10] at hw
  rcases hw with rfl | rfl | rfl | rfl | ⟨h, hh, hm⟩
  · omega
  · omega
  · omega
  · omega
  · have := hhs h hh; simp only [Hole.Mem, Hole.stop] at hm this; omega

set_option rv_sym.heap true in
theorem entryB {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : GenF.Verifier.Whir.SubspaceRoots.Link.WF p L) (hae : env.alloc = AllocEnv.image)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) (haff : AffSpecT env p L.allocateFirstFit.idx)
    (hhalt : HaltH env p L.halt.idx) {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop}
    {ret : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} (hW : WindowsH env (regs .x2) m)
    (hlim : env.stackLimit.toNat + 0x1d0 ≤ (regs .x2).toNat) (hal : (regs .x2).toNat % 16 = 0)
    (hslot : SlotH (regs .x2) (regs .x10) GenF.Layouts.Vec.byteSize)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (Rv64mc.ProofF.Whir.rootsP regs m) regs m r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hfill : ∀ R M, 1 < (regs .x11).toNat → FillI env L live τ regs m 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 152, ret, regs .x2⟩ :: rest, R, M⟩)
    (hend : ∀ R M, FillC env L live τ regs m ((regs .x11).toNat - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, regs .x2⟩ :: rest, R, M⟩)
    (hexit : ∀ R M, ExitI env L live τ regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 998, ret, regs .x2⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hI : E1 env L live τ regs m R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 94, ret, regs .x2⟩ :: rest, R, M⟩ := by
  obtain ⟨P, g, hn61, hn63, hB, hP1, h68, h70, h78, h2, h8, h19, h18, h9, h13, h30⟩ := hI
  obtain ⟨hA, hfr, hhi, hb1, hb2, hb3, hF, hsv, hS, hcode⟩ := hB
  obtain ⟨hs8, hs1, hs2⟩ := hslot
  have hHO := holesOk_of_canon hA.1.2.2.1
  rw [hA.1.1, hA.1.2.1] at hHO
  obtain ⟨i1, i2, i3, i4, i5, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  have ha := haff g.list.holes
  simp only [spR] at h2
  have hFS : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat - 0x68) M
      (((M.setMem (regs .x2 + 0xfffffffffffffe40#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)).setMem
        (regs .x2 + 0xfffffffffffffe38#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64)).setMem
        (regs .x2 + 0xfffffffffffffe50#64) (regs .x10)) :=
    Rv64mc.ProofF.Whir.SubspaceAt.fr_slot (Rv64mc.ProofF.Whir.SubspaceAt.fr_slot
      (Rv64mc.ProofF.Whir.SubspaceAt.fr_slot (FrameW.refl _ _) 0xfffffffffffffe40#64 (k := 0x1c0) rfl (by omega)
        (by omega) _) 0xfffffffffffffe38#64 (k := 0x1c8) rfl (by omega) (by omega) _) 0xfffffffffffffe50#64
      (k := 0x1b0) rfl (by omega) (by omega) _
  obtain ⟨A1, F1, S1, St1, C1⟩ := Rv64mc.ProofF.Whir.SubspaceAt.frame_stores (by omega) hA hF hsv hS hcode hFS
    (by simp)
  have hR := And.intro h2 (And.intro h8 (And.intro h19 (And.intro h18 (And.intro h9 (And.intro h13 h30)))))
  rv_introT hR
  rv_symTH hp stop [998, 152, 162] with [hL, hlim] using [ha, hhalt]
  all_goals
    have hx13 : (regs .x11 <<< 3).toNat = 8 * (regs .x11).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    have hl := env.layout
    have hbot := hW.heap_ge
    have htop := hW.heapEnd_le
    have hsl := hW.stackLimit_ge
    have hss := env.stat_le_stack
  all_goals try first
    | exact hHO.1
    | exact hHO.2
    | exact ⟨1, rfl⟩
    | (rw [hx13]; simp only [BitVec.toNat_ofNat]; omega)
  -- `log_n = 0`: no layer buffer
  · have hn0 : (regs .x11).toNat = 0 := by rw [hc]; rfl
    have hPv : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have t48 : (regs .x2 + 0xfffffffffffffe48#64).toNat = (regs .x2).toNat - 0x1b8 := subK rfl (by omega)
    have hFst : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat - 0x68)
        (((M.setMem (regs .x2 + 0xfffffffffffffe40#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)).setMem
          (regs .x2 + 0xfffffffffffffe38#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64)).setMem
          (regs .x2 + 0xfffffffffffffe50#64) (regs .x10))
        ((((M.setMem (regs .x2 + 0xfffffffffffffe40#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)).setMem
          (regs .x2 + 0xfffffffffffffe38#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64)).setMem
          (regs .x2 + 0xfffffffffffffe50#64) (regs .x10)).setMem (regs .x2 + 0xfffffffffffffe48#64) 0#64) :=
      (FrameW.refl _ _).setMem ⟨by omega, by omega⟩
    obtain ⟨A2, F2, S2, St2, C2⟩ := Rv64mc.ProofF.Whir.SubspaceAt.frame_stores (by omega) A1 F1 S1 St1 C1 hFst
      (by simp)
    have hP0 : ((((M.setMem (regs .x2 + 0xfffffffffffffe40#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)).setMem
          (regs .x2 + 0xfffffffffffffe38#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64)).setMem
          (regs .x2 + 0xfffffffffffffe50#64) (regs .x10)).setMem (regs .x2 + 0xfffffffffffffe48#64) 0#64).getMem
          (BitVec.ofNat 64 P + BitVec.ofNat 64 (8 * 0)) = 1#64 := by
      rw [show BitVec.ofNat 64 P + BitVec.ofNat 64 (8 * 0) = BitVec.ofNat 64 P by simp,
        hFst _ fun h => by have := h.1; rw [hPv] at this; omega, hFS _ fun h => by have := h.1; rw [hPv] at this; omega]
      exact hP1
    refine hexit _ _ ⟨1, 0, BitVec.ofNat 64 P, 8#64, [], g, _, .inr ⟨hn0, rfl, rfl⟩, F2, St2, C2, fun j hj => ?_,
      by simp [hn0], by simp [hn0], ?_, by rw [hPv]; exact hfr, by simp, ?_, by omega, by rw [hPv]; exact hb3, rfl,
      rfl, fun a _ => exit_reads (by omega) S2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ a⟩
    · have hl1 := (st_len (regs .x11).toNat (regs .x11).toNat).1
      have hj0 : j = 0 := by omega
      subst hj0
      rw [hP0]
      simp [hn0, st]
    · rw [hPv]; simpa using A2
    · have : alignSize (8 * 1) = 16 := by decide
      omega
    · rw [off_ne (by decide), off_ne (by decide), MachineState.getMem_setMem_eq]
    · rw [off_ne (by decide), off_ne (by decide), off_ne (by decide), MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_eq]
    · rw [off_ne (by decide), MachineState.getMem_setMem_eq]
    · rw [off_ne (by decide), off_ne (by decide), off_ne (by decide), off_ne (by decide), h68]
    · rw [off_ne (by decide), off_ne (by decide), off_ne (by decide), off_ne (by decide), h70]
    · rw [off_ne (by decide), off_ne (by decide), off_ne (by decide), off_ne (by decide), h78, hn0]
  · have h0 : (regs .x11).toNat = 0 := by
      have := congrArg BitVec.toNat hc_1; rw [hx13] at this; simp at this; omega
    exact absurd (BitVec.eq_of_toNat_eq (by simp [h0])) hc_2
  · have h0 : (regs .x11).toNat = 0 := by
      have := congrArg BitVec.toNat hc_1; rw [hx13] at this; simp at this; omega
    exact absurd (BitVec.eq_of_toNat_eq (by simp [h0])) hc_2
  all_goals
    have t80 : (regs .x2 + 0xffffffffffffff80#64).toNat = (regs .x2).toNat - 0x80 := subK (k := 0x80) rfl (by omega)
    have t88 : (regs .x2 + 0xffffffffffffff88#64).toNat = (regs .x2).toNat - 0x78 := subK (k := 0x78) rfl (by omega)
    have t90 : (regs .x2 + 0xffffffffffffff90#64).toNat = (regs .x2).toNat - 0x70 := subK (k := 0x70) rfl (by omega)
    have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
    have h8n : (affR L (regs .x2) (regs .x11 <<< 3) .x13).toNat = 8 * (regs .x11).toNat := hx13
  · have h := A1.2.2.2.2.2.2
    rw [i3, i4, i6, i1] at h
    rw [show (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat + 8 = 2684362760 + 16 by rw [hA8]; decide]
    exact h
  · -- `Err`: the halt, only without room
    have hz := Rv64mc.ProofF.Heap.alloc_site_err (regs := affR L (regs .x2) (regs .x11 <<< 3)) (hpost := hret1_16)
      (M := ((M.setMem (regs .x2 + 0xfffffffffffffe40#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)).setMem
        (regs .x2 + 0xfffffffffffffe38#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64)).setMem
        (regs .x2 + 0xfffffffffffffe50#64) (regs .x10)) (r' := r1) (s8 := regs .x2 + 0xffffffffffffff88#64)
      (hal := ⟨1, rfl⟩)
      (by show _ = (regs .x2 + 0xffffffffffffff80#64).toNat + 8; omega) hc
    have hnr := Rv64mc.ProofF.Heap.galloc_none_not_room A1.1 hhi ⟨1, rfl⟩ hz
    rw [h8n, show alignSize (8 * 1) = 16 by decide] at hnr
    have := alignSize_le (8 * (regs .x11).toNat)
    intro hr
    apply hnr
    unfold Room at hr ⊢
    unfold Rv64mc.ProofF.Whir.rootsP at hr
    omega
  rotate_right
  · rw [hc] at hc_1; exact absurd (by decide) hc_1
  all_goals
    have hcode' := hret1_17
    obtain ⟨Q, g', -, hQ, hA2, hfr2, hhi2, ⟨hq1, hq2, hq3⟩, hstep⟩ :=
      Rv64mc.ProofF.Heap.alloc_site (offs_of_image hae) (M := ((M.setMem (regs .x2 + 0xfffffffffffffe40#64)
        (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)).setMem (regs .x2 + 0xfffffffffffffe38#64)
        (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64)).setMem (regs .x2 + 0xfffffffffffffe50#64) (regs .x10))
        (regs := affR L (regs .x2) (regs .x11 <<< 3)) (r' := r1) (sp := regs .x2 + 0xffffffffffffff98#64)
        (s8 := regs .x2 + 0xffffffffffffff88#64) (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (s := regs .x2 + 0xffffffffffffff90#64) A1 hhi
        (by show (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = _; rw [hA8, i1]; rfl)
        (by show _ ≤ (regs .x2 + 0xffffffffffffff80#64).toNat; omega)
        (by show (regs .x2 + 0xffffffffffffff80#64).toNat + 24 ≤ _
            rw [t80, subK (k := 0x68) rfl (by omega)]; omega) ⟨1, rfl⟩ hret1_14 hret1_16
        (by show _ = (regs .x2 + 0xffffffffffffff80#64).toNat + 8; omega) (by assumption) eA
        (by show _ = (regs .x2 + 0xffffffffffffff80#64).toNat + 16; omega) rfl
    rw [h8n] at hA2 hfr2 hhi2 hq2
    have hQv : m1.getMem (regs .x2 + 0xffffffffffffff80#64) = BitVec.ofNat 64 Q := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hQ
    have hss2 := env.alloc_ok.2.2.1
    have hk1 : ∀ a : Word, (((regs .x2).toNat - 0x1d0 ≤ a.toNat ∧ a.toNat < (regs .x2).toNat - 0x80) ∨
        (regs .x2).toNat - 0x68 ≤ a.toNat) → m1.getMem a = (((M.setMem (regs .x2 + 0xfffffffffffffe40#64)
        (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)).setMem (regs .x2 + 0xfffffffffffffe38#64)
        (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64)).setMem (regs .x2 + 0xfffffffffffffe50#64) (regs .x10)).getMem a :=
      fun a ha => aff_keep (env := env) hret1_14 rfl
        (by show (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64 + 8).toNat < _
            rw [hA8, show (0xa0002008#64 + 8#64 + 8 : Word).toNat = 0xa0002018 by decide]
            have := env.stat_le_stack
            rw [hae] at this
            simp only [AllocEnv.image] at this
            omega)
        (fun h hh => by
          have := A1.1.2.2.1.hole h hh; rw [A1.1.2.1] at this; simp only [Hole.stop] at this ⊢; omega)
        (by omega) ha
  all_goals
    have hn1 : 1 ≤ (regs .x11).toNat := by
      rcases Nat.eq_zero_or_pos (regs .x11).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simp [h])) hc_3
      · exact h
    have hlb := le_alignSize (8 * (regs .x11).toNat)
    have hn28 : (regs .x11).toNat < 2 ^ 28 := by omega
    have hPv : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hQv' : (BitVec.ofNat 64 Q).toNat = Q := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have t48 : (regs .x2 + 0xfffffffffffffe48#64).toNat = (regs .x2).toNat - 0x1b8 := subK rfl (by omega)
    have hFst : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat)
        (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          m1.getMem (regs .x2 + 0xffffffffffffff90#64)))
        ((m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          m1.getMem (regs .x2 + 0xffffffffffffff90#64))).setMem (regs .x2 + 0xfffffffffffffe48#64) (regs .x11)) :=
      (FrameW.refl _ _).setMem ⟨by omega, by omega⟩
    have A3 : AllocAt env.alloc ((m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (regs .x2 + 0xffffffffffffff90#64))).setMem
        (regs .x2 + 0xfffffffffffffe48#64) (regs .x11)) g'
        (⟨(BitVec.ofNat 64 P).toNat, alignSize (8 * 1)⟩ ::
          ⟨(BitVec.ofNat 64 Q).toNat, alignSize (8 * (regs .x11).toNat)⟩ :: live) := by
      rw [hPv, hQv']
      exact allocAt_stack (top := regs .x2) (Rv64mc.ProofF.BytecodeNew.AllocAt.perm hA2 (List.Perm.swap _ _ _)) hFst
  all_goals
    have hAst : ∀ a : Word, (regs .x2).toNat - 0x1d0 ≤ a.toNat → a ≠ L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo :=
      fun a ha e => by
        rw [e, hA8] at ha
        have := env.stat_le_stack; rw [hae] at this; simp only [AllocEnv.image] at this
        have : (0xa0002008#64 : Word).toNat = 0xa0002008 := rfl
        omega
    have hR : ∀ a : Word, (((regs .x2).toNat - 0x1d0 ≤ a.toNat ∧ a.toNat < (regs .x2).toNat - 0x80) ∨
        (regs .x2).toNat - 0x68 ≤ a.toNat) → a ≠ regs .x2 + 0xfffffffffffffe48#64 →
        ((m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          m1.getMem (regs .x2 + 0xffffffffffffff90#64))).setMem (regs .x2 + 0xfffffffffffffe48#64)
          (regs .x11)).getMem a = (((M.setMem (regs .x2 + 0xfffffffffffffe40#64)
          (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)).setMem (regs .x2 + 0xfffffffffffffe38#64)
          (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64)).setMem (regs .x2 + 0xfffffffffffffe50#64)
          (regs .x10)).getMem a := fun a ha hne => by
      rw [MachineState.getMem_setMem_ne hne, MachineState.getMem_setMem_ne (hAst a (by omega))]
      exact hk1 a ha
    have hsv4 : SavedH m (regs .x2) regs ((m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (regs .x2 + 0xffffffffffffff90#64))).setMem
        (regs .x2 + 0xfffffffffffffe48#64) (regs .x11)) := fun a ha => by
      have t98 : (regs .x2 + 0xffffffffffffff98#64).toNat = (regs .x2).toNat - 0x68 := subK rfl (by omega)
      have ha' := BitVec.le_def.1 ha
      rw [t98] at ha'
      rw [hR a (.inr ha') fun e => by rw [e, t48] at ha'; omega, hFS a fun h => by omega]
      exact hsv a ha
  all_goals
    have hss3 := env.stat_le_stack
    have hok := env.alloc_ok.2.2.2.2
    have hrp1 : ((m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
        m1.getMem (regs .x2 + 0xffffffffffffff90#64))).setMem (regs .x2 + 0xfffffffffffffe48#64)
        (regs .x11)).getMem (BitVec.ofNat 64 P) = 1#64 := by
      rw [MachineState.getMem_setMem_ne fun e => by have := congrArg BitVec.toNat e; rw [hPv, t48] at this; omega,
        hstep _ fun h => by
          rcases h with ⟨h1, -⟩ | h | h | ⟨-, -, h3⟩
          · rw [hPv] at h1; omega
          · exact h
          · rw [hPv] at h; omega
          · exact h3 ⟨_, List.mem_cons_self .., by simp, by
              simp only [Hole.Mem, Hole.stop, hPv, show alignSize (8 * 1) = 16 by decide]; omega⟩,
        hFS _ fun h => by have := h.1; rw [hPv] at this; omega]
      exact hP1
    have hF4 : FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m
        ((m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
        m1.getMem (regs .x2 + 0xffffffffffffff90#64))).setMem (regs .x2 + 0xfffffffffffffe48#64) (regs .x11)) :=
      (F1.trans hstep fun a h => StepW.heapW h (fun b hb _ => List.mem_cons_of_mem _ hb) (by
        rw [subK (k := 0x68) rfl (by omega)]; omega)).trans hFst fun a h => HeapW.stack h.1 h.2
    have hS4 : env.Static ((m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (regs .x2 + 0xffffffffffffff90#64))).setMem
        (regs .x2 + 0xfffffffffffffe48#64) (regs .x11)) :=
      EnvH.static_setMem_stack (EnvH.static_setMem hret1_15 (by rw [eA]; omega)) (by omega)
  all_goals
    have ne48 : ∀ c : Word, c ≠ 0xfffffffffffffe48#64 → regs .x2 + c ≠ regs .x2 + 0xfffffffffffffe48#64 :=
      fun c hc e => hc ((BitVec.add_right_inj _).1 e)
    have r38 := (hR (regs .x2 + 0xfffffffffffffe38#64)
      (.inl ⟨by rw [subK (k := 0x1c8) rfl (by omega)]; omega, by rw [subK (k := 0x1c8) rfl (by omega)]; omega⟩)
      (ne48 _ (by decide))).trans
      (by rw [off_ne (by decide), MachineState.getMem_setMem_eq] : _ = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64)
    have r40 := (hR (regs .x2 + 0xfffffffffffffe40#64)
      (.inl ⟨by rw [subK (k := 0x1c0) rfl (by omega)]; omega, by rw [subK (k := 0x1c0) rfl (by omega)]; omega⟩)
      (ne48 _ (by decide))).trans
      (by rw [off_ne (by decide), off_ne (by decide), MachineState.getMem_setMem_eq] :
        _ = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
    have r50 := (hR (regs .x2 + 0xfffffffffffffe50#64)
      (.inl ⟨by rw [subK (k := 0x1b0) rfl (by omega)]; omega, by rw [subK (k := 0x1b0) rfl (by omega)]; omega⟩)
      (ne48 _ (by decide))).trans (by rw [MachineState.getMem_setMem_eq] : _ = regs .x10)
    have r68 := (hR (regs .x2 + 0xffffffffffffff68#64)
      (.inl ⟨by rw [subK (k := 0x98) rfl (by omega)]; omega, by rw [subK (k := 0x98) rfl (by omega)]; omega⟩)
      (ne48 _ (by decide))).trans
      (by rw [off_ne (by decide), off_ne (by decide), off_ne (by decide), h68] : _ = 1#64)
    have r70 := (hR (regs .x2 + 0xffffffffffffff70#64)
      (.inl ⟨by rw [subK (k := 0x90) rfl (by omega)]; omega, by rw [subK (k := 0x90) rfl (by omega)]; omega⟩)
      (ne48 _ (by decide))).trans
      (by rw [off_ne (by decide), off_ne (by decide), off_ne (by decide), h70] : _ = BitVec.ofNat 64 P)
    have r78 := (hR (regs .x2 + 0xffffffffffffff78#64)
      (.inl ⟨by rw [subK (k := 0x88) rfl (by omega)]; omega, by rw [subK (k := 0x88) rfl (by omega)]; omega⟩)
      (ne48 _ (by decide))).trans
      (by rw [off_ne (by decide), off_ne (by decide), off_ne (by decide), h78] : _ = 1#64)
    have r48 : ((m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
        m1.getMem (regs .x2 + 0xffffffffffffff90#64))).setMem (regs .x2 + 0xfffffffffffffe48#64)
        (regs .x11)).getMem (regs .x2 + 0xfffffffffffffe48#64) = BitVec.ofNat 64 (regs .x11).toNat := by simp
    have hmemX := fun a (_ : spR (regs .x2) ≤ a) => exit_reads (by omega) hsv4 r38 r40 r48 r50 r68 r70 r78 a
    have hRH : RootsH env live τ (regs .x11).toNat 1 (BitVec.ofNat 64 P) (BitVec.ofNat 64 Q) g'
        ((m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
        m1.getMem (regs .x2 + 0xffffffffffffff90#64))).setMem (regs .x2 + 0xfffffffffffffe48#64) (regs .x11)) := by
      refine ⟨A3, ?_, ?_, ?_⟩
      · rw [hPv]; exact hfr
      · rw [hQv']; exact fun h => hfr2 (List.mem_cons_of_mem _ h)
      · rw [show alignSize (8 * 1) = 16 by decide] at hhi2; omega
    have hcd : ((m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
        m1.getMem (regs .x2 + 0xffffffffffffff90#64))).setMem (regs .x2 + 0xfffffffffffffe48#64)
        (regs .x11)).code = m.code := by simp [hcode', hcode]
  · -- `log_n = 1`: no loop
    have h1 : (regs .x11).toNat = 1 := by rw [hc]; rfl
    refine hend _ _ ⟨BitVec.ofNat 64 P, BitVec.ofNat 64 Q, g', _, by omega, hn28, hRH, by rw [hPv]; exact hb3,
      by rw [hQv']; exact hq3, hrp1, fun i hi => absurd hi (by omega), hF4, hS4, hcd, rfl, ?_, rfl, ?_, rfl, rfl, rfl,
      hmemX⟩
    · rw [h1]; rfl
    · simp only [Tactic.rf_get_x7]; exact hQv
  · have h2n : 1 < (regs .x11).toNat := by
      have : (regs .x11).toNat ≠ 1 := fun e => hc (BitVec.eq_of_toNat_eq (by simp [e]))
      omega
    refine hfill _ _ h2n ⟨⟨BitVec.ofNat 64 P, BitVec.ofNat 64 Q, g', _, by omega, hn28, hRH, by rw [hPv]; exact hb3,
      by rw [hQv']; exact hq3, hrp1, fun i hi => absurd hi (by omega), hF4, hS4, hcd, rfl, rfl, rfl, ?_, rfl, rfl, rfl,
      hmemX⟩, ?_, ?_⟩
    · simp only [Tactic.rf_get_x7]; exact hQv
    · simp only [Tactic.rf_get_x7, Tactic.rf_get_x12, Nat.mul_zero, BitVec.add_zero]
    · simp only [Tactic.rf_get_x11]
      have e : regs .x11 = BitVec.ofNat 64 (regs .x11).toNat := by simp
      conv_lhs => rw [e]
      exact ofNat_pred (by omega)

/-- `K(1 << i)` as the code computes it. -/
theorem kShl_bits {i : Nat} (h : i < 2 ^ 64) :
    1#64 <<< (BitVec.ofNat 64 i &&& 63#64).toNat = (Model.kShl i).toBitVec := by
  show _ = 1#64 <<< (i % 64)
  rw [show (BitVec.ofNat 64 i &&& 63#64).toNat = i % 64 by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
    rw [show (63#64 : Word).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]]

set_option maxRecDepth 8192 in
set_option rv_sym.heap true in
theorem fill {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hW : WindowsH env (regs .x2) m)
    (hlim : env.stackLimit.toNat + 0x1d0 ≤ (regs .x2).toNat) (hal : (regs .x2).toNat % 16 = 0)
    (hend : ∀ R M, FillC env L live τ regs m ((regs .x11).toNat - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, regs .x2⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ j, j + 1 + d = (regs .x11).toNat - 1 ∧ FillI env L live τ regs m j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 152, ret, regs .x2⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun d R M hI ih => ?_
  obtain ⟨j, hjd, ⟨rp, lp, g, X, hj, hn28, hH, hrp8, hlp8, hr1, hw, hF, hS, hcode, h2, h10, h25, h7, h9, h30, h8,
    hmem⟩, h12, h11⟩ := hI
  have hmem0 := hmem
  simp only [spR, exitList, stores] at h2 hmem
  rw [h7] at h12
  obtain ⟨hA, hrf, hlf, hhi⟩ := hH
  have hlb := le_alignSize (8 * (regs .x11).toNat)
  obtain ⟨eq, hqb⟩ := heap_word hA (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (j := j) (by omega)
  have hlh := live_in_heap hA (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [Hole.stop] at hlh
  have htop := hW.heapEnd_le
  have hbot := hW.heap_ge
  have hsl := hW.stackLimit_ge
  have hl := env.layout
  have tq : inWindow (lp + BitVec.ofNat 64 (8 * j)) 8 = true :=
    (inWindow_iff (w := 8)).2 (.inl ⟨by rw [eq]; omega, by rw [eq]; omega⟩)
  have taq : (lp + BitVec.ofNat 64 (8 * j)).toNat % 8 = 0 := by rw [eq]; omega
  have tsq : (lp + BitVec.ofNat 64 (8 * j)).toNat < env.staticLo.toNat ∨
      env.staticHi.toNat ≤ (lp + BitVec.ofNat 64 (8 * j)).toNat := .inl (by rw [eq]; omega)
  have hR := And.intro h2 (And.intro h10 (And.intro h25 (And.intro h7 (And.intro h9 (And.intro h30
    (And.intro h8 (And.intro h12 h11)))))))
  rv_introT hR
  rv_symTH hp stop [152, 162] with [hlim]
  all_goals
    rw [← BitVec.ofNat_add, kShl_bits (by omega)]
    rw [← BitVec.ofNat_add] at hc
    have hqa : ∀ a, spR (regs .x2) ≤ a → a ≠ lp + BitVec.ofNat 64 (8 * j) := fun a ha e => by
      rw [e, spR, BitVec.le_def, subK (k := 0x1d0) rfl (by omega)] at ha; omega
    have hd := (List.pairwise_append.1 hA.1.2.2.1.disj).2.1
    have hdisj : ∀ c ∈ ⟨rp.toNat, alignSize (8 * 1)⟩ :: live, Disj ⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩ c := by
      intro c hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact (List.pairwise_cons.1 hd).1 _ (List.mem_cons_self ..) |>.symm
      · exact (List.pairwise_cons.1 (List.pairwise_cons.1 hd).2).1 c hc'
    have hmemq : (⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩ : Hole).Mem (lp + BitVec.ofNat 64 (8 * j)).toNat := by
      simp only [Hole.Mem, Hole.stop]; omega
    have hrq : rp ≠ lp + BitVec.ofNat 64 (8 * j) := fun e => by
      have h1 := hdisj _ (List.mem_cons_self ..)
      have := congrArg BitVec.toNat e
      rw [eq] at this
      have := le_alignSize (8 * 1)
      have := live_in_heap hA (List.mem_cons_self ..)
      simp only [Disj, Hole.stop] at h1 this
      omega
    have hRH' : RootsH env live τ (regs .x11).toNat 1 rp lp g (M.setMem (lp + BitVec.ofNat 64 (8 * j))
        (Model.kShl (j + 1)).toBitVec) :=
      ⟨Rv64mc.ProofF.Heap.allocAt_keep' hA ((FrameW.refl _ _).setMem rfl) fun a ha => by
        subst ha
        have := hW.alloc_ge
        exact ⟨by rw [eq]; omega, fun c hc' hm => (Canon.hole_live hA.1.2.2.1 hc'
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))).not_mem hm hmemq⟩, hrf, hlf, hhi⟩
    have hr1' : (M.setMem (lp + BitVec.ofNat 64 (8 * j)) (Model.kShl (j + 1)).toBitVec).getMem rp = 1#64 := by
      rw [MachineState.getMem_setMem_ne hrq]; exact hr1
    have hw' : ∀ i, i < j + 1 → (M.setMem (lp + BitVec.ofNat 64 (8 * j)) (Model.kShl (j + 1)).toBitVec).getMem
        (lp + BitVec.ofNat 64 (8 * i)) = (Model.kShl (i + 1)).toBitVec := fun i hi => by
      obtain ⟨ei, -⟩ := heap_word hA (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (j := i) (by omega)
      by_cases hij : i = j
      · subst hij; simp
      · rw [MachineState.getMem_setMem_ne fun e => hij (by have := congrArg BitVec.toNat e; rw [ei, eq] at this; omega)]
        exact hw i (by omega)
    have hF' := hF.setMem (Rv64mc.ProofF.Whir.SubspaceAt.free_heapW (fun c hc' => hdisj c (List.mem_cons_of_mem _ hc'))
      hmemq (by omega) (by omega)) (v := (Model.kShl (j + 1)).toBitVec)
    have hS' : env.Static (M.setMem (lp + BitVec.ofNat 64 (8 * j)) (Model.kShl (j + 1)).toBitVec) :=
      EnvH.static_setMem hS tsq
    have hcode' : (M.setMem (lp + BitVec.ofNat 64 (8 * j)) (Model.kShl (j + 1)).toBitVec).code = m.code := by
      simp [hcode]
    have hmem' : ∀ a, spR (regs .x2) ≤ a →
        (M.setMem (lp + BitVec.ofNat 64 (8 * j)) (Model.kShl (j + 1)).toBitVec).getMem a =
        (stores X (regs .x2) (exitList regs (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
          (BitVec.ofNat 64 (regs .x11).toNat) 1#64 rp 1#64)).getMem a := fun a ha =>
      (MachineState.getMem_setMem_ne (hqa a ha)).trans (hmem0 a ha)
    have e12 : lp + BitVec.ofNat 64 (8 * j) + 8#64 = lp + BitVec.ofNat 64 (8 * (j + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * j + 8 = 8 * (j + 1) by omega]
  · have hj1 : j + 1 < (regs .x11).toNat - 1 := by
      have : j + 1 ≠ (regs .x11).toNat - 1 := fun e => hc (by rw [e])
      omega
    refine ih (d - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨rp, lp, g, X, by omega, hn28, hRH', hrp8, hlp8, hr1', hw', hF',
      hS', hcode', rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmem'⟩, ?_, rfl⟩
    exact e12
  · have hj1 : j + 1 = (regs .x11).toNat - 1 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    rw [← hj1]
    exact hend _ _ (hj1 ▸ ⟨rp, lp, g, X, by omega, hn28, hRH', hrp8, hlp8, hr1', hw', hF', hS', hcode', rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, hmem'⟩)

set_option maxRecDepth 8192 in
set_option rv_sym.heap true in
theorem fillEnd {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : GenF.Verifier.Whir.SubspaceRoots.Link.WF p L)
    (hD8 : L.d_c8_d07a1b83.addr = 0xa0000348#64) (hdat : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hW : WindowsH env (regs .x2) m)
    (hlim : env.stackLimit.toNat + 0x1d0 ≤ (regs .x2).toNat) (hal : (regs .x2).toNat % 16 = 0)
    (houter : ∀ R M, OuterI env L live τ regs m 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 314, ret, regs .x2⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hI : FillC env L live τ regs m ((regs .x11).toNat - 1) R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, regs .x2⟩ :: rest, R, M⟩ := by
  obtain ⟨rp, lp, g, X, hj, hn28, hH, hrp8, hlp8, hr1, hw, hF, hS, hcode, h2, h10, h25, h7, h9, h30, h8,
    hmem⟩ := hI
  have hmem0 := hmem
  simp only [spR, exitList, stores] at h2 hmem
  have hd8 : L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo = 0xa0000348#64 := hL.d_c8_d07a1b83.trans hD8
  have h88 : M.getMem (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo) = 0x8888888888888888#64 := by
    rw [hd8]; exact env.static_data M hS _ hdat
  obtain ⟨hA, hrf, hlf, hhi⟩ := hH
  have hlb := le_alignSize (8 * (regs .x11).toNat)
  obtain ⟨eq, hqb⟩ := heap_word hA (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (j := (regs .x11).toNat - 1)
    (by omega)
  have hlh := live_in_heap hA (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [Hole.stop] at hlh
  have htop := hW.heapEnd_le
  have hbot := hW.heap_ge
  have hsl := hW.stackLimit_ge
  have hl := env.layout
  have e3 : BitVec.ofNat 64 ((regs .x11).toNat - 1) <<< 3 = BitVec.ofNat 64 (8 * ((regs .x11).toNat - 1)) :=
    Rv64mc.ProofF.Whir.SubspaceAt.ofNat_shl3 (by omega)
  have hR := And.intro h2 (And.intro h10 (And.intro h25 (And.intro h7 (And.intro h9 (And.intro h30 h8)))))
  rv_introT hR
  rv_symTH hp stop [314] with [hL, hlim]
  · rw [e3]; exact (inWindow_iff (w := 8)).2 (.inl ⟨by rw [eq]; omega, by rw [eq]; omega⟩)
  · rw [e3, eq]; omega
  · rw [e3]
    exact WindowsH.noCodeAt (hW.after hcode) ((inWindow_iff (w := 8)).2 (.inl ⟨by rw [eq]; omega, by rw [eq]; omega⟩))
      (by decide)
  rw [h88, e3]
  have hn0 : 0 < (regs .x11).toNat := by omega
  have en : regs .x11 = BitVec.ofNat 64 (regs .x11).toNat := by simp
  have hv : 1#64 <<< (regs .x11 &&& 63#64).toNat = (Model.kShl (regs .x11).toNat).toBitVec := by
    conv_lhs => rw [en]
    exact kShl_bits (by omega)
  rw [hv]
  have hd := (List.pairwise_append.1 hA.1.2.2.1.disj).2.1
  have hdisj : ∀ c ∈ ⟨rp.toNat, alignSize (8 * 1)⟩ :: live,
      Disj ⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩ c := by
    intro c hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact (List.pairwise_cons.1 hd).1 _ (List.mem_cons_self ..) |>.symm
    · exact (List.pairwise_cons.1 (List.pairwise_cons.1 hd).2).1 c hc'
  have hq : (lp + BitVec.ofNat 64 (8 * ((regs .x11).toNat - 1))).toNat = lp.toNat + 8 * ((regs .x11).toNat - 1) :=
    eq
  have hmemq : (⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩ : Hole).Mem
      (lp + BitVec.ofNat 64 (8 * ((regs .x11).toNat - 1))).toNat := by
    simp only [Hole.Mem, Hole.stop]; omega
  have hrq : rp ≠ lp + BitVec.ofNat 64 (8 * ((regs .x11).toNat - 1)) := fun e => by
    have h1 := hdisj _ (List.mem_cons_self ..)
    have := congrArg BitVec.toNat e
    rw [hq] at this
    have := le_alignSize (8 * 1)
    have := live_in_heap hA (List.mem_cons_self ..)
    simp only [Disj, Hole.stop] at h1 this
    omega
  have hl0 := st_len (regs .x11).toNat 0
  have hC1 : Common env live τ regs m (regs .x11).toNat 1 rp lp (st (regs .x11).toNat 0).1 (st (regs .x11).toNat 0).2 g
      (M.setMem (lp + BitVec.ofNat 64 (8 * ((regs .x11).toNat - 1))) (Model.kShl (regs .x11).toNat).toBitVec) := by
    have hsh := env.alloc_ok.2.2.1
    have := hW.alloc_ge
    refine ⟨hF.setMem (Rv64mc.ProofF.Whir.SubspaceAt.free_heapW (fun c hc' => hdisj c (List.mem_cons_of_mem _ hc'))
      hmemq (by omega) (by omega)), EnvH.static_setMem hS (.inl (by rw [hq]; omega)), by simp [hcode],
      fun t ht => ?_, fun t ht => ?_, by omega, by simp [st], by simp [st], ⟨?_, hrf, hlf, hhi⟩, hn0, hn28, hrp8,
      hlp8⟩
    · have ht0 : t = 0 := by simp [st] at ht; omega
      subst ht0
      rw [show rp + BitVec.ofNat 64 (8 * 0) = rp by simp, MachineState.getMem_setMem_ne hrq, hr1]
      rfl
    · have ht' : t < (regs .x11).toNat := by rw [hl0.2] at ht; omega
      obtain ⟨et, -⟩ := heap_word hA (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (j := t) (by omega)
      simp only [st, List.getElem_map, List.getElem_range']
      by_cases htn : t = (regs .x11).toNat - 1
      · subst htn
        rw [MachineState.getMem_setMem_eq, show 1 + 1 * ((regs .x11).toNat - 1) = (regs .x11).toNat by omega]
      · rw [MachineState.getMem_setMem_ne fun e => htn (by
            have := congrArg BitVec.toNat e; rw [et, hq] at this; omega), hw t (by omega),
          show 1 + 1 * t = t + 1 by omega]
    · refine Rv64mc.ProofF.Heap.allocAt_keep' hA ((FrameW.refl _ _).setMem rfl) fun a ha => ?_
      subst ha
      exact ⟨by rw [hq]; omega, fun c hc' hm => (Canon.hole_live hA.1.2.2.1 hc'
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))).not_mem hm hmemq⟩
  refine houter _ _ ⟨1, rp, lp, g, _, hn0, common_stack hC1 (by rv_frameTH) (by simp only [MachineState.code_setMem]),
    rfl, ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun a _ => (stores_self _ (fun q hq => ?_) a).symm⟩
  · simp only [Tactic.rf_get_x5]
    rw [Nat.sub_zero, ← BitVec.ofNat_add, Nat.sub_add_cancel hn0]
  · simp only [Tactic.rf_get_x12]
    rw [← BitVec.ofNat_add, Nat.sub_zero, show 8 * ((regs .x11).toNat - 1) + 8 = 8 * (regs .x11).toNat by omega]
  · have hqa : ∀ a, spR (regs .x2) ≤ a → a ≠ lp + BitVec.ofNat 64 (8 * ((regs .x11).toNat - 1)) := fun a ha e => by
      rw [e, spR, BitVec.le_def, subK (k := 0x1d0) rfl (by omega)] at ha; omega
    simp only [outList, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only
    all_goals
      repeat rw [off_ne (by decide)]
      first
        | rw [MachineState.getMem_setMem_eq]
        | (rw [MachineState.getMem_setMem_ne (hqa _ (spR_le (by omega) (by decide))),
            hmem0 _ (spR_le (by omega) (by decide))]
           simp [stores_getO, exitList, lookupO])

end Rv64mc.ProofF.Whir.SubspaceRoots
