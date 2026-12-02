/-
  Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Entry

  `subspace_roots`' first part (index 0 to 94): the prologue, `vec![K(1)]` (the inlined `GlobalAlloc::alloc` of 8
  bytes: `allocate_first_fit`, `halt` on `Err`, `used` raised), its one word and header stored, then
  `Vec::with_capacity(log_n)`'s overflow check (`capacity_overflow` where `8 log_n` exceeds `isize::MAX`, which
  leaves no `Room` for the peak).

  ## Main definitions

  * `E1`

  ## Main results

  * `entryA`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Fin

namespace Rv64mc.ProofF.Whir.SubspaceRoots

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW)
open Rv64mc.GenF.Verifier.Whir.SubspaceRoots (Link tmpl)
open Rv64mc.ProofF.Whir.SubspaceAt (total_upd ofNat_inj live_in_heap le_alignSize subK pro pro_frame SavedH
  allocAt_stack AllocB off_ne)

/-- `allocate_first_fit`'s arguments at the calls. -/
def affR (L : Link) (top len : Word) : Reg → Word
  | .x10 => top + 0xffffffffffffff80#64
  | .x11 => L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64
  | .x12 => 8#64
  | .x13 => len
  | _ => 0

/-- **After the overflow check** (index 94): the roots' buffer of one word (`1`) at `P`, its header in the frame. -/
def E1 (env : EnvH) (L : Link) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m : MachineState)
    (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ (P : Nat) (g : LHeap), (regs .x11).toNat < 2 ^ 61 ∧ 8 * (regs .x11).toNat ≤ 2 ^ 63 - 8 ∧
    AllocB env live τ 1 regs m P g M ∧
    M.getMem (BitVec.ofNat 64 P) = 1#64 ∧ M.getMem (regs .x2 + 0xffffffffffffff68#64) = 1#64 ∧
    M.getMem (regs .x2 + 0xffffffffffffff70#64) = BitVec.ofNat 64 P ∧
    M.getMem (regs .x2 + 0xffffffffffffff78#64) = 1#64 ∧
    R .x2 = spR (regs .x2) ∧ R .x8 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo ∧
    R .x19 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64 ∧ R .x18 = regs .x10 ∧ R .x9 = regs .x11 ∧
    R .x13 = regs .x11 <<< 3 ∧ R .x30 = BitVec.ofNat 64 P

/-- **`Vec::with_capacity(n)`'s overflow test passes** only for `n < 2 ^ 61`. -/
theorem ovf_ok {n : Word}
    (h : BinOp.ult.eval 0#64 (n >>> 61) ||| BinOp.ult.eval 0x7ffffffffffffff8#64 (n <<< 3) = 0#64) :
    n.toNat < 2 ^ 61 ∧ 8 * n.toNat ≤ 2 ^ 63 - 8 := by
  by_cases h1 : (0#64).ult (n >>> 61)
  · simp [BinOp.eval, h1] at h
  by_cases h2 : (0x7ffffffffffffff8#64).ult (n <<< 3)
  · simp [BinOp.eval, h2] at h
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat] at h1
  have := n.isLt
  have h61 : n.toNat < 2 ^ 61 := by omega
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat] at h2
  rw [Nat.mod_eq_of_lt (by omega)] at h2
  exact ⟨h61, by omega⟩

/-- **The overflow test fails** only for `n ≥ 2 ^ 60`. -/
theorem ovf_big {n : Word}
    (h : ¬ BinOp.ult.eval 0#64 (n >>> 61) ||| BinOp.ult.eval 0x7ffffffffffffff8#64 (n <<< 3) = 0#64) :
    2 ^ 60 ≤ n.toNat := by
  by_contra hlt
  have h1 : ¬ (0#64).ult (n >>> 61) := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat]
    omega
  have h2 : ¬ (0x7ffffffffffffff8#64).ult (n <<< 3) := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  exact h (by simp [BinOp.eval, h1, h2])

/-- **A store into the new buffer's first word** keeps `AllocB`. -/
theorem allocB_store {env : EnvH} {live : List Hole} {τ k : Nat} {regs : Reg → Word} {m B0 : MachineState}
    {P : Nat} {g : LHeap} (hlim : env.stackLimit.toNat + 0x1d0 ≤ (regs .x2).toNat) (hk : 0 < k)
    (hB : AllocB env live τ k regs m P g B0) (v : Word) :
    AllocB env live τ k regs m P g (B0.setMem (BitVec.ofNat 64 P) v) := by
  obtain ⟨hA, hfr, hhi, hb1, hb2, hb3, hF, hsv, hS, hc⟩ := hB
  have hl := env.layout
  have hsh := env.alloc_ok.2.2.1
  have hsz := le_alignSize (8 * k)
  have hP : (BitVec.ofNat 64 P).toNat = P := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := env.staticLo.isLt; omega)]
  have hmem : (⟨P, alignSize (8 * k)⟩ : Hole).Mem (BitVec.ofNat 64 P).toNat := by
    simp only [Hole.Mem, Hole.stop]; omega
  have hdisj : ∀ c ∈ live, Disj ⟨P, alignSize (8 * k)⟩ c := fun c hc' =>
    (List.pairwise_cons.1 (List.pairwise_append.1 hA.1.2.2.1.disj).2.1).1 c hc'
  have ht : (regs .x2 + 0xffffffffffffff98#64).toNat = (regs .x2).toNat - 0x68 := subK rfl (by omega)
  refine ⟨Rv64mc.ProofF.Heap.allocAt_keep' hA ((FrameW.refl _ _).setMem rfl) fun a ha => ?_, hfr, hhi, hb1, hb2,
    hb3, hF.setMem (Rv64mc.ProofF.Whir.SubspaceAt.free_heapW hdisj hmem (by omega) (by omega)), fun a ha => ?_,
    EnvH.static_setMem hS (.inl (by omega)), by simp [hc]⟩
  · subst ha
    exact ⟨by omega, fun c hc' hm => (Canon.hole_live hA.1.2.2.1 hc' (List.mem_cons_self ..)).not_mem hm hmem⟩
  · have ha' := BitVec.le_def.1 ha
    rw [ht] at ha'
    rw [MachineState.getMem_setMem_ne fun e => by rw [e, hP] at ha'; omega]
    exact hsv a ha

set_option rv_sym.heap true in
theorem entryA {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : GenF.Verifier.Whir.SubspaceRoots.Link.WF p L) (hae : env.alloc = AllocEnv.image)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) (haff : AffSpecT env p L.allocateFirstFit.idx)
    (hhalt : HaltH env p L.halt.idx) (hcov : AbortsH env p L.capacityOverflow.idx 0) {need : Nat}
    (hn : 0x1d0 ≤ need) {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hpre : HoldsTH.pre env need (fun regs m => Rv64mc.ProofF.Whir.RootsPre live [] τ regs m ∧
      HeapPre env.alloc live [] τ m) ret top regs m)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (Rv64mc.ProofF.Whir.rootsP regs m) regs m r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ R M, E1 env L live τ regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 94, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := hpre
  subst hra hsp
  obtain ⟨g, hA, -, hτ⟩ := hH
  have hlim : env.stackLimit.toNat + 0x1d0 ≤ (regs .x2).toNat := by omega
  have hA1 : AllocAt env.alloc (pro m (regs .x2) regs) g live :=
    allocAt_stack hA (pro_frame (by omega))
  have hHO := holesOk_of_canon hA.1.2.2.1
  rw [hA.1.1, hA.1.2.1] at hHO
  obtain ⟨i1, i2, i3, i4, i5, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  have hHA : HolesAt (memNat (pro m (regs .x2) regs)) 0 8
      ((L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat + 8) g.list.holes := by
    have h := hA1.2.2.2.2.2.2
    rw [i3, i4, i6, i1] at h
    rw [hA8]; exact h
  have ha := haff g.list.holes
  rv_symTH hp stop [94] with [hL, hlim] using [ha, hhalt, hcov]
  all_goals try first
    | exact hHO.1
    | exact hHO.2
    | exact ⟨1, rfl⟩
  all_goals
    have t80 : (regs .x2 + 0xffffffffffffff80#64).toNat = (regs .x2).toNat - 0x80 := subK (k := 0x80) rfl (by omega)
    have t88 : (regs .x2 + 0xffffffffffffff88#64).toNat = (regs .x2).toNat - 0x78 := subK (k := 0x78) rfl (by omega)
    have t90 : (regs .x2 + 0xffffffffffffff90#64).toNat = (regs .x2).toNat - 0x70 := subK (k := 0x70) rfl (by omega)
    have t98 : (regs .x2 + 0xffffffffffffff98#64).toNat = (regs .x2).toNat - 0x68 := subK (k := 0x68) rfl (by omega)
    have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  · -- `Err`: the halt, only without room
    have hz := Rv64mc.ProofF.Heap.alloc_site_err (regs := affR L (regs .x2) 8#64) (hpost := hret1_16)
      (M := pro m (regs .x2) regs) (r' := r1) (s8 := regs .x2 + 0xffffffffffffff88#64) (hal := ⟨1, rfl⟩)
      (by show _ = (regs .x2 + 0xffffffffffffff80#64).toNat + 8; omega) hc
    have h16 : ¬ Room env.alloc τ 16 := by
      have := Rv64mc.ProofF.Heap.galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ hz
      simp only [affR] at this
      exact this
    intro hr
    apply h16
    unfold Room at hr ⊢
    unfold Rv64mc.ProofF.Whir.rootsP at hr
    omega
  all_goals
    obtain ⟨P, g', hgal, hP, hA2, hfr, hhi, ⟨hb1, hb2, hb3⟩, hstep⟩ :=
      Rv64mc.ProofF.Heap.alloc_site (offs_of_image hae) (M := pro m (regs .x2) regs)
        (regs := affR L (regs .x2) 8#64) (r' := r1) (sp := regs .x2 + 0xffffffffffffff98#64)
        (s8 := regs .x2 + 0xffffffffffffff88#64) (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (s := regs .x2 + 0xffffffffffffff90#64) hA1 hτ
        (by show (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = _; rw [hA8, i1]; rfl)
        (by show _ ≤ (regs .x2 + 0xffffffffffffff80#64).toNat; omega)
        (by show (regs .x2 + 0xffffffffffffff80#64).toNat + 24 ≤ _; omega) ⟨1, rfl⟩ hret1_14 hret1_16
        (by show _ = (regs .x2 + 0xffffffffffffff80#64).toNat + 8; omega) (by assumption) eA
        (by show _ = (regs .x2 + 0xffffffffffffff80#64).toNat + 16; omega) rfl
    have hptr : m1.getMem (regs .x2 + 0xffffffffffffff80#64) = BitVec.ofNat 64 P := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hP
    try simp only [hptr]
    have hPv : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hbot := hW.heap_ge
    have htop := hW.heapEnd_le
    have hl := env.layout
    have h16 : alignSize (affR L (regs .x2) 8#64 .x13).toNat = 16 := by simp only [affR]; decide
    rw [h16] at hA2 hfr hhi hb2
  · exact (inWindow_iff (w := 8)).2 (.inl ⟨by rw [hPv]; omega, by rw [hPv]; omega⟩)
  · rw [hPv]; omega
  · exact WindowsH.noCodeAt (hW.after (by simp [hret1_17]))
      ((inWindow_iff (w := 8)).2 (.inl ⟨by rw [hPv]; omega, by rw [hPv]; omega⟩)) (by decide)
  · have hB : AllocB env live τ 1 regs m P g' (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (regs .x2 + 0xffffffffffffff90#64))) := by
      unfold AllocB
      rw [show alignSize (8 * 1) = 16 by decide]
      refine ⟨hA2, hfr, hhi, hb1, hb2, hb3, ?_, fun a ha => Rv64mc.ProofF.Whir.SubspaceAt.step_above hstep
        (by omega) ha, ?_, by simp [hret1_17]⟩
      · exact ((pro_frame (by omega)).mono fun a h => HeapW.stack h.1 h.2).trans hstep fun a h =>
          StepW.heapW h (fun b hb _ => hb) (by omega)
      · refine EnvH.static_setMem hret1_15 ?_
        have := env.alloc_ok.2.2.2.2
        rw [eA]; omega
    have hB2 := allocB_store (by omega) (by omega) hB 1#64
    obtain ⟨hA3, hfr3, hhi3, hb13, hb23, hb33, hF3, hsv3, hS3, hc3⟩ := hB2
    obtain ⟨A4, F4, S4, St4, C4⟩ := Rv64mc.ProofF.Whir.SubspaceAt.frame_stores (by omega) hA3 hF3 hsv3 hS3 hc3
      (Rv64mc.ProofF.Whir.SubspaceAt.fr_slot (Rv64mc.ProofF.Whir.SubspaceAt.fr_slot
        (Rv64mc.ProofF.Whir.SubspaceAt.fr_slot (FrameW.refl _ _) 0xffffffffffffff68#64 (k := 0x98) rfl (by omega)
          (by omega) 1#64) 0xffffffffffffff70#64 (k := 0x90) rfl (by omega) (by omega) (BitVec.ofNat 64 P))
        0xffffffffffffff78#64 (k := 0x88) rfl (by omega) (by omega) 1#64) (by simp)
    have t68 : (regs .x2 + 0xffffffffffffff68#64).toNat = (regs .x2).toNat - 0x98 := subK rfl (by omega)
    have t70 : (regs .x2 + 0xffffffffffffff70#64).toNat = (regs .x2).toNat - 0x90 := subK rfl (by omega)
    have t78 : (regs .x2 + 0xffffffffffffff78#64).toNat = (regs .x2).toNat - 0x88 := subK rfl (by omega)
    refine hk _ _ ⟨P, g', (ovf_ok hc).1, (ovf_ok hc).2, ⟨A4, hfr3, hhi3, hb13, hb23, hb33, F4, S4, St4, C4⟩, ?_, ?_,
      ?_, ?_, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩
    · have := hW.stackLimit_ge
      rw [MachineState.getMem_setMem_ne fun e => by
          have h := congrArg BitVec.toNat e; rw [t78, hPv] at h; omega,
        MachineState.getMem_setMem_ne fun e => by
          have h := congrArg BitVec.toNat e; rw [t70, hPv] at h; omega,
        MachineState.getMem_setMem_ne fun e => by
          have h := congrArg BitVec.toNat e; rw [t68, hPv] at h; omega]
      simp
    · rw [off_ne (by decide), off_ne (by decide)]
      simp
    · rw [off_ne (by decide)]; simp
    · simp
  · exact .inl (by rw [hPv]; omega)
  · have := ovf_big hc
    intro hr
    unfold Room Rv64mc.ProofF.Whir.rootsP at hr
    omega

end Rv64mc.ProofF.Whir.SubspaceRoots
