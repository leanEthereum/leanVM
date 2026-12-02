/-
  Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Push

  `subspace_roots`' push (index 280, `PushI i`): the next root stored after the roots, the length bumped, the pass's
  counts reloaded; to the outer loop's head (index 314, `OuterI (i + 1)`) or, after the last pass, to the exit
  (index 998, `ExitI`).

  ## Main results

  * `roots_succ`, `common_push`, `push`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Defs
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Whir.SubspaceRoots

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.GenF.Verifier.Whir.SubspaceRoots (Link tmpl)
open Rv64mc.ProofF.Whir.SubspaceAt (total_upd ofNat_inj live_in_heap le_alignSize subK)

/-- **A pass's roots**: the last pass's and the next root. -/
theorem roots_succ (n i : Nat) : (st n (i + 1)).1 = (st n i).1 ++ [rootOf n (i + 1)] := by
  show (rStep (st n i)).1 = (st n i).1 ++ [((rStep (st n i)).1).getLastD 0]
  simp [rStep]

/-- **`Common` after the push** of the next root at index `i + 1`. -/
theorem common_push {env : EnvH} {live : List Hole} {τ : Nat} {regs : Reg → Word} {m M : MachineState}
    {n rcap i : Nat} {rp lp : Word} {g : LHeap} (hi : i < n)
    (hF : FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m M) (hS : env.Static M)
    (hcode : M.code = m.code) (hRW : RootsW M rp (st n i).1) (hLW : LayerW M lp (st n (i + 1)).2)
    (hr1 : i + 1 < rcap) (hr2 : rcap ≤ max 4 (2 * (i + 1))) (hH : RootsH env live τ n rcap rp lp g M)
    (hn : n < 2 ^ 28) (hrp : rp.toNat % 8 = 0) (hlp : lp.toNat % 8 = 0) :
    Common env live τ regs m n rcap rp lp (st n (i + 1)).1 (st n (i + 1)).2 g
      (M.setMem (rp + BitVec.ofNat 64 (8 * (i + 1))) (rootOf n (i + 1)).toBitVec) := by
  obtain ⟨hA, h3, h4, h5⟩ := hH
  have hl := env.layout
  have hsh := env.alloc_ok.2.2.1
  have hl1 := (st_len n i).1
  have hl1' := (st_len n (i + 1)).1
  have hl2 := (st_len n (i + 1)).2
  have hrb := le_alignSize (8 * rcap)
  obtain ⟨eq, hqb⟩ := heap_word hA (List.mem_cons_self ..) (j := i + 1) (by omega)
  have hrh := live_in_heap hA (List.mem_cons_self ..)
  simp only [Hole.stop] at hrh
  have hdisj : ∀ c ∈ live ++ [⟨lp.toNat, alignSize (8 * n)⟩], Disj ⟨rp.toNat, alignSize (8 * rcap)⟩ c := by
    intro c hc
    have hd := (List.pairwise_append.1 hA.1.2.2.1.disj).2.1
    have h0 := (List.pairwise_cons.1 hd).1
    rcases List.mem_append.1 hc with hc' | hc'
    · exact h0 c (List.mem_cons_of_mem _ hc')
    · rw [List.mem_singleton.1 hc']; exact h0 _ (List.mem_cons_self ..)
  have hmem : (⟨rp.toNat, alignSize (8 * rcap)⟩ : Hole).Mem (rp + BitVec.ofNat 64 (8 * (i + 1))).toNat := by
    simp only [Hole.Mem, Hole.stop]; omega
  refine ⟨hF.setMem ?_, EnvH.static_setMem hS (.inl (by omega)), by simp [hcode], fun t ht => ?_, fun t ht => ?_,
    by omega, by omega, by omega, ⟨?_, h3, h4, h5⟩, by omega, hn, hrp, hlp⟩
  · exact Rv64mc.ProofF.Whir.SubspaceAt.free_heapW (fun c hc => hdisj c (List.mem_append_left _ hc)) hmem
      (by omega) (by omega)
  · obtain ⟨et, -⟩ := heap_word hA (List.mem_cons_self ..) (j := t) (by omega)
    simp only [roots_succ] at ht ⊢
    by_cases htj : t = i + 1
    · subst htj
      rw [MachineState.getMem_setMem_eq, List.getElem_append_right (by omega)]
      simp [hl1]
    · rw [MachineState.getMem_setMem_ne fun e => htj (by have := congrArg BitVec.toNat e; rw [et, eq] at this; omega),
        List.getElem_append_left (by omega)]
      exact hRW t (by omega)
  · have := le_alignSize (8 * n)
    obtain ⟨el, -⟩ := heap_word hA (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (j := t) (by omega)
    have hd := hdisj _ (List.mem_append_right _ (List.mem_singleton_self _))
    rw [MachineState.getMem_setMem_ne fun e => ?_]
    · exact hLW t ht
    · have := congrArg BitVec.toNat e
      rw [el, eq] at this
      simp only [Disj, Hole.stop] at hd
      omega
  · refine Rv64mc.ProofF.Heap.allocAt_keep' hA ((FrameW.refl _ _).setMem rfl) fun a ha => ?_
    subst ha
    exact ⟨by omega, fun c hc hm => (Canon.hole_live hA.1.2.2.1 hc (List.mem_cons_self ..)).not_mem hm hmem⟩

set_option maxRecDepth 8192 in
/-- **A frame word at or above `sp`**: offsets from `-0x1d0` up. -/
theorem spR_le {top c : Word} (ht : 0x1d0 ≤ top.toNat) (hc : 0xfffffffffffffe30#64 ≤ c) : spR top ≤ top + c := by
  rw [BitVec.le_def] at hc ⊢
  have e : (0xfffffffffffffe30#64 : Word).toNat = 2 ^ 64 - 0x1d0 := rfl
  rw [e] at hc
  have := c.isLt
  have := top.isLt
  have h1 : (top + c).toNat = top.toNat + c.toNat - 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [spR, subK (k := 0x1d0) rfl ht, h1]
  clear e
  omega

set_option maxRecDepth 8192 in
theorem ofNat_pred {a : Nat} (h : 0 < a) : BitVec.ofNat 64 a + 0xffffffffffffffff#64 = BitVec.ofNat 64 (a - 1) := by
  conv_lhs => rw [show a = (a - 1) + 1 by omega, BitVec.ofNat_add, BitVec.add_assoc]
  rw [show (1#64 + 0xffffffffffffffff#64) = 0#64 by decide, BitVec.add_zero]

theorem ofNat_pred8 {a : Nat} (h : 0 < a) :
    BitVec.ofNat 64 (8 * a) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (8 * (a - 1)) := by
  conv_lhs => rw [show 8 * a = 8 * (a - 1) + 8 by omega, BitVec.ofNat_add, BitVec.add_assoc]
  rw [show (8#64 + 0xfffffffffffffff8#64) = 0#64 by decide, BitVec.add_zero]

/-- **The frame's words after the push** are the outer loop's, over the memory itself. -/
theorem push_mem {M X : MachineState} {top q v len' : Word} {regs : Reg → Word} {A lc lp nw rc0 rp0 len le rt w0 w1 w2
    w3 w4 w5 rp : Word} {n i rcap : Nat} (ht : 0x1d0 ≤ top.toNat) (hq : q.toNat < (spR top).toNat)
    (hmem : ∀ a, spR top ≤ a → M.getMem a = (stores (stores (itC (outC X top regs A lc lp nw rc0 rp0 len) top n i le rt)
      top (tmpL w0 w1 w2 w3 w4 w5)) top (hdrL rcap rp)).getMem a) (a : Word) :
    ((M.setMem q v).setMem (top + 0xffffffffffffff78#64) len').getMem a =
      (outC ((M.setMem q v).setMem (top + 0xffffffffffffff78#64) len') top regs A lc lp nw (BitVec.ofNat 64 rcap) rp
        len').getMem a := by
  have hle : ∀ c : Word, 0xfffffffffffffe30#64 ≤ c → q ≠ top + c := fun c hc e => by
    have := spR_le ht hc
    rw [BitVec.le_def, ← e] at this
    clear e
    omega
  refine (stores_self _ (fun p hp => ?_) a).symm
  simp only [outList, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only
  on_goal 33 => exact MachineState.getMem_setMem_eq ..
  all_goals
    rw [MachineState.getMem_setMem_ne (by simp), MachineState.getMem_setMem_ne (hle _ (by decide)).symm,
      hmem _ (spR_le ht (by decide))]
    simp [stores_getO, itC, outC, outList, itcList, tmpL, hdrL, lookupO]

set_option maxRecDepth 8192 in
/-- **The outer loop's words hold the exit's.** -/
theorem exit_of_out {M X : MachineState} {top : Word} {regs : Reg → Word} {A lc lp nw rc rp len : Word}
    (ht : 0x1d0 ≤ top.toNat) (h : ∀ a, spR top ≤ a → M.getMem a = (outC X top regs A lc lp nw rc rp len).getMem a)
    (a : Word) : M.getMem a = (stores M top (exitList regs A lc rc rp len)).getMem a := by
  refine (stores_self _ (fun p hp => ?_) a).symm
  simp only [exitList, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  all_goals
    dsimp only
    rw [h _ (spR_le ht (by decide))]
    simp [stores_getO, outC, outList, lookupO]

set_option maxRecDepth 8192 in
set_option rv_sym.heap true in
theorem push {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hW : WindowsH env (regs .x2) m)
    (hlim : env.stackLimit.toNat + 0x1d0 ≤ (regs .x2).toNat) (hal : (regs .x2).toNat % 16 = 0) {k : Nat}
    (houter : ∀ R M, OuterI env L live τ regs m (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 314, ret, regs .x2⟩ :: rest, R, M⟩)
    (hexit : ∀ R M, ExitI env L live τ regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 998, ret, regs .x2⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hI : PushI env L live τ regs m k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 280, ret, regs .x2⟩ :: rest, R, M⟩ := by
  obtain ⟨rcap, rp, lp, g, X, rc0, rp0, w0, w1, w2, w3, w4, w5, hk, hF, hS, hcode, hRW, hLW, hr1, hr2, hH, hn28, hrp8,
    hlp8, h2, h9, h25, h22, h23, h19, h21, h18, h27, h26, h8, hmem⟩ := hI
  have hmem0 := hmem
  simp only [spR, itC, itcList, outC, outList, stores, tmpL, hdrL] at h2 hmem
  have hH0 := hH
  obtain ⟨hA, hrf, hlf, hhi⟩ := hH
  have hrb := le_alignSize (8 * rcap)
  obtain ⟨eq, hqb⟩ := heap_word hA (List.mem_cons_self ..) (j := k + 1) (by omega)
  have hrh := live_in_heap hA (List.mem_cons_self ..)
  simp only [Hole.stop] at hrh
  have htop := hW.heapEnd_le
  have hbot := hW.heap_ge
  have hsl := hW.stackLimit_ge
  have hl := env.layout
  have hqs : (rp + BitVec.ofNat 64 (8 * (k + 1))).toNat + 8 ≤ (regs .x2).toNat - 0x1d0 := by omega
  have tq : inWindow (rp + BitVec.ofNat 64 (8 * (k + 1))) 8 = true :=
    (inWindow_iff (w := 8)).2 (.inl ⟨by rw [eq]; omega, by rw [eq]; omega⟩)
  have taq : (rp + BitVec.ofNat 64 (8 * (k + 1))).toNat % 8 = 0 := by rw [eq]; omega
  have tsq : (rp + BitVec.ofNat 64 (8 * (k + 1))).toNat < env.staticLo.toNat ∨
      env.staticHi.toNat ≤ (rp + BitVec.ofNat 64 (8 * (k + 1))).toNat := .inl (by rw [eq]; omega)
  have hR := And.intro h2 (And.intro h9 (And.intro h25 (And.intro h22 (And.intro h23 (And.intro h19 (And.intro h21
    (And.intro h18 (And.intro h27 (And.intro h26 h8)))))))))
  rv_introT hR
  rv_symTH hp stop [314, 998] with [hlim]
  all_goals
    clear hmem
    have hsp : (spR (regs .x2)).toNat = (regs .x2).toNat - 0x1d0 := subK rfl (by omega)
    rw [show BitVec.ofNat 64 (k + 1) + 1#64 = BitVec.ofNat 64 (k + 1 + 1) from (BitVec.ofNat_add ..).symm,
      ofNat_pred (by omega), ofNat_pred8 (by omega)]
  on_goal 2 =>
    have hk1 : k + 1 < (regs .x11).toNat := by
      have : k + 1 ≠ (regs .x11).toNat := fun e => hc (by rw [e]; simp)
      omega
    refine houter _ _ ⟨rcap, rp, lp, g, _, hk1,
      common_stack (common_push hk hF hS hcode hRW hLW hr1 hr2 hH0 hn28 hrp8 hlp8) ?_ ?_, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun a _ => push_mem (q := rp + BitVec.ofNat 64 (8 * (k + 1))) (by omega)
        (by rw [hsp, eq]; omega) hmem0 a⟩
    · rv_frameTH
    · simp only [MachineState.code_setMem]
  have hn1 : k + 1 = (regs .x11).toNat := by
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have hC := common_stack (M' := (M.setMem (rp + BitVec.ofNat 64 (8 * (k + 1)))
    (rootOf (regs .x11).toNat (k + 1)).toBitVec).setMem (regs .x2 + 0xffffffffffffff78#64)
    (BitVec.ofNat 64 (k + 1 + 1))) (common_push hk hF hS hcode hRW hLW hr1 hr2 hH0 hn28 hrp8 hlp8) (by rv_frameTH)
    (by simp only [MachineState.code_setMem])
  obtain ⟨hF', hS', hcode', hRW', -, -, -, -, ⟨hA', hrf', hlf', hhi'⟩, -, -, -, -⟩ := hC
  have e : BitVec.ofNat 64 ((regs .x11).toNat + 1) = BitVec.ofNat 64 (k + 1 + 1) := by rw [hn1]
  refine hexit _ _ ?_
  refine ⟨rcap, (regs .x11).toNat, rp, lp, [⟨lp.toNat, alignSize (8 * (regs .x11).toNat)⟩], g,
    (M.setMem (rp + BitVec.ofNat 64 (8 * (k + 1))) (rootOf (regs .x11).toNat (k + 1)).toBitVec).setMem
      (regs .x2 + 0xffffffffffffff78#64) (BitVec.ofNat 64 (k + 1 + 1)),
    .inl ⟨by omega, rfl, rfl⟩, hF', hS', hcode', hn1 ▸ hRW', by omega, by omega, hA', hrf', by simpa using hlf', hhi',
    hn28, hrp8, rfl, rfl, fun a _ => ?_⟩
  rw [e]
  exact exit_of_out (by omega) (fun a _ => push_mem (q := rp + BitVec.ofNat 64 (8 * (k + 1))) (by omega)
    (by rw [hsp, eq]; omega) hmem0 a) a

end Rv64mc.ProofF.Whir.SubspaceRoots
