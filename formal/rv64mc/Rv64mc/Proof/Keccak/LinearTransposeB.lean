/-
  Rv64mc.Proof.Keccak.LinearTransposeB

  `linear_transpose::<E>` never aborts on a slice of `1600` elements where the heap at entry holds its budget
  (`SpecB`, `ltBudget`): the result's block of `25600` bytes and `alloc`'s rounding, and what `reserve`'s stated
  budget charges (`ReserveB.reserveBudget` of the header `(1600, ptr, 0)` and `1600` more, though `reserve` finds the
  room). The length rules out `assert_eq!`; `alloc`'s null check (`handle_error`) is refuted from `AllocPost`; the
  bounds check of `g`'s fill passes (`pi_lt`).

  The proof is `LinearTransposeT.total`'s. `g`'s fill (`loop1B`) is `LinearTransposeT.loop1` with no stop. The fill
  and the column sums (`LinearTransposeT.loop2`, reused) allocate nothing; they run at `env.lowerHeap N` for `N` the
  entry's `NEXT`, so the frame they return bounds `NEXT` by `N` (`Base.raise`), which `alloc`'s and `reserve`'s
  `Fits` need (`midB`, `LinearTransposeT.mid` with `alloc` through its heap use and `reserve` through
  `ReserveSpecB`). The result's loop and the return (`loop3`, `fin`) are reused. `memset` keeps `NEXT` by its bytes
  (`memsetN`).

  ## Main definitions

  * `ltBudget`, `PreB`, `SpecB`

  ## Main results

  * `memsetN`, `Base.raise`, `Base.lower`, `loop1B`, `midB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Keccak.LinearTransposeT
import Rv64mc.Proof.Runtime.ReserveB
import Rv64mc.Proof.Runtime.RaiseB
import Rv64mc.Proof.Runtime.MemcpyNextB

namespace Rv64mc.Proof.Keccak.LinearTransposeB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.LinearTranspose Rv64mc.Proof.Keccak.LinearTranspose Rv64mc.Proof.Keccak.LinearTransposeT
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (ReserveSpecB reserveBudget)
open Rv64mc.Gen.Verifier.Keccak.LinearTransposeE (Link tmpl)
open Rv64mc.Proof.Multilinear (step_ptr)

/-- `linear_transpose`'s budget: the result's block (`25600` bytes and `7` of rounding) and `reserve`'s stated
    budget at the header `(1600, ptr, 0)` with `1600` more, `(2 * 1600 + 0 + 1600 + 8) * 16 + 7`. -/
def ltBudget : Nat := 25607 + 76935

/-- The precondition with no abort: `PreT`, the slice of `1600` elements, `Fits`. -/
def PreB (env : Env) (ws : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env ws regs m ∧ ws.length = 1600 ∧ Fits env (fun _ _ => ltBudget) regs m

/-- **`linear_transpose::<E>` with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsT env p i need (PreB env ws) (PostT env ws) Out

/-! ## `memset` keeps `NEXT` -/

/-- **`memset` keeps `NEXT`**: its total contract with its bytes, with `NEXT` at most `0` bytes higher. -/
theorem memsetN {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : Runtime.MemsetBytesT.MemsetSpecT env p i need) :
    HoldsT env p i need (Runtime.MemsetT.MemsetPreT env)
      (fun regs m r' m' => SetPost regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) CopyOut := by
  refine Isa.TContract.mono h.with_pre (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨⟨_, top, ⟨⟨⟨_, ht⟩, hst, _, _, ⟨_, hd⟩, _⟩, hw⟩⟩, hq⟩⟩, hc⟩ =>
      ⟨⟨ha, hf, hs, hq, Nat.le_of_eq ?_⟩, hc⟩) fun _ _ _ _ _ _ _ h => h
  rename_i regs m r' m'
  have hlay := env.layout
  have hge := hw.nextAddr_ge
  have hal := hw.nextAddr_aligned
  have hhe := hw.heapEnd_le
  rw [Nat.add_zero]
  unfold Env.next
  congr 1
  refine getMem_eq_of_bytes hal fun k hk => hq.2.2 _ ?_
  have hk' : (env.nextAddr + BitVec.ofNat 64 k).toNat = env.nextAddr.toNat + k := toNat_add_lt (by omega)
  unfold InRange
  rw [hk']
  unfold InWin at hd
  omega

/-! ## The frame at a lower heap end -/

/-- `NEXT` below the lower end, where it is below both `H` and the heap's end. -/
theorem heapEnd_ge {env : Env} {H : Word} {M : MachineState} (hn : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hle : (env.next M).toNat ≤ H.toNat) : (env.next M).toNat ≤ (env.lowerHeap H).heapEnd.toNat := by
  show _ ≤ (if H.toNat ≤ env.heapEnd.toNat then H else env.heapEnd).toNat
  split <;> omega

/-- `Base` at a lower heap end holds at `env`, with `NEXT` below that end. -/
theorem Base.raise {env : Env} {H ret top : Word} {regs R : Reg → Word} {m M : MachineState}
    (h : Base (env.lowerHeap H) ret top regs m R M) :
    Base env ret top regs m R M ∧ (env.next M).toNat ≤ H.toNat := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hF, hS⟩ := h
  have hle : (env.next M).toNat ≤ (env.lowerHeap H).heapEnd.toNat := hF.2.1
  have := env.lowerHeap_heapEnd_le H
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ⟨hF.1, by omega, hF.2.2⟩, hS⟩, ?_⟩
  change (env.next M).toNat ≤ (if H.toNat ≤ env.heapEnd.toNat then H else env.heapEnd).toNat at hle
  split at hle
  · exact hle
  · omega

/-- `Base` at `env` holds at a lower heap end above `NEXT`. -/
theorem Base.lower {env : Env} {H ret top : Word} {regs R : Reg → Word} {m M : MachineState}
    (h : Base env ret top regs m R M) (hle : (env.next M).toNat ≤ H.toNat) :
    Base (env.lowerHeap H) ret top regs m R M := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hF, hS⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ⟨hF.1, heapEnd_ge hF.2.1 hle, hF.2.2⟩, hS⟩

/-! ## The parts -/

set_option rv_sym.heap true in
/-- **`g`'s fill with no stop**: `LinearTransposeT.loop1`, its bounds check passing (`pi_lt`). -/
theorem loop1B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {ws : List E}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need nMs nPb : Nat} (hnMs : 30816 + nMs ≤ need)
    (hnPb : 30816 + nPb ≤ need)
    (hms : Runtime.MemsetBytesT.MemsetSpecT env p L.memset.idx nMs)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nPb)
    (hpi : DataRef.InData env [(L.d_c200_f4afdee4, Gen.Verifier.Keccak.LinearTransposeE.d_c200_f4afdee4_words)])
    (hrhoD : DataRef.InData env [(L.d_c100_179d68cc, Gen.Verifier.Keccak.LinearTransposeE.d_c100_179d68cc_words)])
    (hrho : RhoAt env L.d_c100_179d68cc)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ (fr : Frame) (st : List Frame) (r' : rvIsa.Reg → Word) (m' : rvIsa.M), False →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hx : EListAt m (regs .x11) (ws.map Model.limbs)) (hl : env.Live m (regs .x11) (Layouts.E.byteSize * ws.length))
    (hlen : ws.length = 1600) (hsl : InWin env (regs .x11) (16 * 1600)) (hw8 : (regs .x11).toNat % 8 = 0)
    (hl2 : ∀ R M, Inv2 env ws ret top regs m 0 R M → M.code = m.code →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInv1 env ws L ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  have htop : env.stackLimit.toNat + 30816 ≤ top.toNat := by omega
  have hcal : (top + 18446744073709546424#64).toNat % 8 = 0 := by
    rw [colsBase_toNat (by omega)]; omega
  refine Total.loop (I := rvIsa) (LInv1 env ws L ret top regs m) fun k R M hI ih => ?_
  obtain ⟨lane, z, hk, hz, hinv, hcode⟩ := hI
  have hlane : lane < 25 := by omega
  have hkn : 64 * lane + z < 1600 := by omega
  have := top.isLt
  have hgb := gBase_toNat (top := top) (by omega)
  have hJ : 64 * Model.keccakPiRust.getD lane 0 + (z + Model.keccakRhoRust.getD lane 0) % 64 < 1600 := by
    have := pi_lt lane hlane; have := Nat.mod_lt (z + Model.keccakRhoRust.getD lane 0) (show 64 > 0 by decide)
    omega
  have hw0 : (regs .x11 + BitVec.ofNat 64 (16 * (64 * Model.keccakPiRust.getD lane 0 +
      (z + Model.keccakRhoRust.getD lane 0) % 64))).toNat = (regs .x11).toNat + 16 * (64 *
      Model.keccakPiRust.getD lane 0 + (z + Model.keccakRhoRust.getD lane 0) % 64) :=
    toNat_add_ofNat (by unfold InWin at hsl; omega)
  have g0 : (top + 18446744073709520824#64 + BitVec.ofNat 64 (16 * (64 * lane + z))).toNat =
      top.toNat - 30792 + 16 * (64 * lane + z) := by rw [toNat_elem (by omega), hgb]
  have g8 : (top + 18446744073709520824#64 + BitVec.ofNat 64 (16 * (64 * lane + z)) + 8#64).toNat =
      top.toNat - 30792 + 16 * (64 * lane + z) + 8 := by rw [toNat_elem8 (by omega), hgb]
  rv_introT hinv
  obtain ⟨f1, f2, f3, f4, f5⟩ := loop1_mem htop hkn hst hinv_13 hinv_14 hinv_24
  have hg := load_g hinv_13 hnx hx hl hlen hlane hz
  rv_symT hp stop [64, 68, 88, 154] with [hL] using [hms, hpb]
  · -- the bounds check: `64 π(lane) < 1600`
    have := pi_lt lane hlane
    simp only [BitVec.le_def, BitVec.toNat_ofNat] at hc
    omega
  clear hc
  rw [idx_eq (pi_lt lane hlane)]
  rv_symT hp stop [58, 64, 68, 78, 154] with [hL] using [hms, hpb]
  all_goals rw [hg.1, hg.2] at *
  · -- the next bit
    have hz1 : z + 1 < 64 := by rw [dec_ofNat hz, ofNat_inj (by omega) (by omega)] at hc; omega
    clear hc
    refine ih (k - 1) _ _ (by omega) ⟨lane, z + 1, by omega, hz1, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      f1, f2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [← Nat.add_assoc]; exact f3⟩, hcode⟩
    all_goals rv_closeT
    all_goals simp only [Tactic.rf]
    all_goals first | rw [succ_ofNat2] | rw [dec_ofNat hz] | rw [step_ptr2]
  · -- the next lane
    have hl1 : lane + 1 < 25 := by rw [ofNat_inj (by omega) (by omega)] at hc; omega
    have hz63 : z = 63 := by rw [dec_ofNat hz, ofNat_inj (by omega) (by omega)] at hc_1; omega
    clear hc hc_1
    have hp8 : 2 ^ 3 * (lane + 1) = 8 * (lane + 1) + 0 := by omega
    have hr4 : 2 ^ 2 * (lane + 1) = 8 * ((lane + 1) / 2) + 4 * ((lane + 1) % 2) := by omega
    have tp := table_win hW hpi (k := lane + 1) (j := 0) (w := 8) (by change lane + 1 < 25; omega) (by omega)
      (Or.inr rfl) rfl
    have tr := table_win hW hrhoD (k := (lane + 1) / 2) (j := 4 * ((lane + 1) % 2)) (w := 4)
      (by change (lane + 1) / 2 < 13; omega) (by omega) (Or.inl rfl) (by omega)
    rv_symT hp stop [78] with [hL] using [hms, hpb]
    · rw [shl_ofNat, hp8]; exact tp.1
    · rw [shl_ofNat, hp8]; exact tp.2
    · rw [shl_ofNat, hr4]; exact tr.1
    · rw [shl_ofNat, hr4]; exact tr.2
    rw [pi_load (hpi.words (List.mem_singleton_self _)) f4 hl1, rho_load hrho f4 hl1]
    refine ih (k - 1) _ _ (by omega) ⟨lane + 1, 0, by omega, by omega, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, f1, f2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by rw [show 64 * (lane + 1) + 0 = 64 * lane + z + 1 by omega]; exact f3⟩, hcode⟩
    all_goals rv_closeT
    all_goals simp only [Tactic.rf]
    all_goals first | rw [succ_ofNat] | rw [lane_ptr'] | rfl
    rfl
  · exact f4
  · -- the last bit: `memset` of the column sums, then the column loop's head
    have hl24 : lane = 24 := by rw [ofNat_inj (by omega) (by omega)] at hc; omega
    have hz63 : z = 63 := by rw [dec_ofNat hz, ofNat_inj (by omega) (by omega)] at hc_1; omega
    clear hc hc_1
    obtain ⟨g1, g2, g3, g4⟩ := memset_cols (ws := ws) htop (by omega) f1 f2
      (by rw [show (1600 : Nat) = 64 * lane + z + 1 by omega]; exact f3) hret1_14
      (fun b hb => by
        simp only [Spec.Runtime.CopyOut, Spec.Runtime.DwordsOf, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
          ite_false] at hb
        rw [alignToDword_self hcal, hcal] at hb
        exact hb)
      (fun k hk => (hret1_17 k (by simpa using hk)).trans (by decide))
    refine hl2 _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, g1, g2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, g3, g4⟩
      (hret1_19.trans hcode)
    all_goals rv_closeT
    · exact start_ofs top 18446744073709546424
    · exact start_ofs8 top 18446744073709546424
    · exact start_ofs8 top 18446744073709520824

set_option rv_sym.heap true in
/-- **From the column sums to the result's loop with no stop**: `LinearTransposeT.mid`, `alloc` through its heap use
    and `reserve` through `ReserveSpecB`, both fitting where the heap holds `ltBudget` at the column sums' exit. -/
theorem midB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {ws : List E}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need nAl nRes nHe : Nat} (hnAl : 30816 + nAl ≤ need)
    (hnRes : 30816 + nRes ≤ need) (hnHe : 30816 + nHe ≤ need)
    (hal : HoldsT env p L.alloc.idx nAl (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hres : ReserveSpecB env 8 16 p L.reserve.idx nRes)
    (hhe : Runtime.Aborts env p L.handleError.idx nHe)
    (hd : DataRef.InData env [(L.d_c8_e5d50e4a, Gen.Verifier.Keccak.LinearTransposeE.d_c8_e5d50e4a_words)])
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ (fr : Frame) (st : List Frame) (r' : rvIsa.Reg → Word) (m' : rvIsa.M), False →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (_hge : 0x10000000 ≤ (env.next m).toNat)
    (hl3 : ∀ P, P.toNat % 8 = 0 → ∀ k R M, LInv3 env ws ret top regs m P 1600 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 314, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Exit2 env ws ret top regs m R M → (env.next M).toNat + ltBudget ≤ env.heapEnd.toNat → M.code = m.code →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 190, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv hfit hcode
  have htop : env.stackLimit.toNat + 30816 ≤ top.toNat := by omega
  have := top.isLt
  have hlay := env.layout
  have esp := toNat_top (t := top) (c := 18446744073709520800) (by decide) (by omega)
  have eH := toNat_top (t := top) (c := 18446744073709551544) (by decide) (by omega)
  obtain ⟨hd0, hd1⟩ := Runtime.FromElemT.data0 hW hd (by decide)
  rv_introT hinv
  rv_symT hp stop [314] with [hL] using [hal, hres, hhe]
  -- `alloc`'s `Fits`, then `reserve`'s: the header `(1600, ptr, 0)` and `1600` more, `NEXT` past the block
  all_goals try (simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat]; unfold ltBudget at hfit; omega)
  all_goals try (unfold Fits reserveBudget
                 have h19 := hret1_19
                 simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
                   BitVec.toNat_ofNat] at h19
                 rw [Env.next_setMem_stack (by rw [toNat_top (by decide) (by omega)]; omega),
                   Env.next_setMem_stack (by rw [toNat_top (by decide) (by omega)]; omega),
                   Env.next_setMem_stack (by rw [toNat_top (by decide) (by omega)]; omega)]
                 simp (disch := first | exact Tactic.add_ne_add (by decide) | fail) only [vecLen, vecCap,
                   Layouts.Vec.cap, Layouts.Vec.len, add_ofNat2, Nat.reduceAdd, MachineState.getMem_setMem_ne,
                   MachineState.getMem_setMem_eq, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
                   BitVec.add_zero, BitVec.toNat_ofNat]
                 unfold ltBudget at hfit
                 omega)
  rotate_right
  · -- the loop's head
    simp (disch := first | exact Tactic.add_ne_add (by decide) | fail) only [vecLen, vecCap, vecPtr, Layouts.Vec.cap,
      Layouts.Vec.ptr, Layouts.Vec.len, add_ofNat2, Nat.reduceAdd, MachineState.getMem_setMem_ne,
      MachineState.getMem_setMem_eq] at hret3_16 hret3_17
    obtain ⟨hcap, hptr⟩ := hret3_17 (by decide)
    have hmg : m3.getMem (L.d_c8_e5d50e4a.hi + L.d_c8_e5d50e4a.lo) = 0x3333333333333334#64 :=
      DataRef.Words.get0 (hd.words (List.mem_singleton_self _)) hret3_15 (by decide)
    rw [hret3_16, hptr, hmg]
    obtain ⟨h3, -⟩ := mid_mem htop hinv_13 hinv_14 hinv_15 hinv_16 hret1_14 hret1_16 (by simpa using hret1_18)
      hret3_14 (fun b hb => by
        simp only [Spec.Runtime.GrowOut, Spec.Runtime.rvCapAt, Spec.Runtime.rvPtrAt, Layouts.RawVecInner.cap,
          Layouts.RawVecInner.ptr, Lprog.updReg_apply, Tactic.rf] at hb
        rcases hb with h | h
        · left; simpa using h
        · right; exact h) hcap hptr
    refine hl3 (r1 .x10) hret1_17 1599 _ _ ⟨0, by omega, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h3.1,
      h3.2.1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h3⟩, hret3_26.trans (hret1_20.trans hcode)⟩
    all_goals rv_closeT
    all_goals simp only [Tactic.rf]
    · simp
    · rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  all_goals try exact hd0
  all_goals simp only [Spec.Runtime.rvCapAt, Spec.Runtime.rvPtrAt, Layouts.RawVecInner.cap,
    Layouts.RawVecInner.ptr, BitVec.add_zero]
  all_goals have hMn := hinv_13.1
  all_goals rv_closeT

set_option rv_sym.heap true in
/-- **`linear_transpose::<E>` with no abort**, with `30816` bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need nMs nAl nRes nPb nAf nHe : Nat} (hnMs : 30816 + nMs ≤ need) (hnAl : 30816 + nAl ≤ need)
    (hnRes : 30816 + nRes ≤ need) (hnPb : 30816 + nPb ≤ need) (hnAf : 30816 + nAf ≤ need)
    (hnHe : 30816 + nHe ≤ need)
    (hms : ∀ hE, Runtime.MemsetBytesT.MemsetSpecT (env.lowerHeap hE) p L.memset.idx nMs)
    (hal : HoldsT env p L.alloc.idx nAl (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hres : ReserveSpecB env 8 16 p L.reserve.idx nRes)
    (hpb : ∀ hE, Runtime.Aborts (env.lowerHeap hE) p L.panicBoundsCheck.idx nPb)
    (haf : Runtime.Aborts env p L.assertFailedUsizeUsize.idx nAf)
    (hhe : Runtime.Aborts env p L.handleError.idx nHe)
    (hpi : DataRef.InData env [(L.d_c200_f4afdee4, Gen.Verifier.Keccak.LinearTransposeE.d_c200_f4afdee4_words)])
    (hrhoD : DataRef.InData env [(L.d_c100_179d68cc, Gen.Verifier.Keccak.LinearTransposeE.d_c100_179d68cc_words)])
    (hrho : RhoAt env L.d_c100_179d68cc)
    (hmagic : DataRef.InData env [(L.d_c8_e5d50e4a, Gen.Verifier.Keccak.LinearTransposeE.d_c8_e5d50e4a_words)]) :
    SpecB env p i need := by
  intro ws
  have hmsN := memsetN (Env.lowerHeap_self env ▸ hms env.heapEnd)
  have hpb0 : Runtime.Aborts env p L.panicBoundsCheck.idx nPb := Env.lowerHeap_self env ▸ hpb env.heapEnd
  rv_autoT hp stop [58, 78] with [hL] using [hmsN, hal, hres, hpb0, haf, hhe]
  -- `assert_eq!`'s failure: not reached, the slice has `1600` elements
  · exact hc (by rw [List.length_map, hpre_15])
  have htop : env.stackLimit.toNat + 30816 ≤ top.toNat := by omega
  have := top.isLt
  have hlen := hpre_15
  have hx12 : (regs .x12).toNat = 1600 := by rw [hpre_6]; simp [hlen]
  obtain ⟨hsl, hw8⟩ := hpre_14.resolve_left (by omega)
  rw [hx12] at hsl
  have hlay := env.layout
  have tp := table_win hpre_18 hpi (k := 0) (j := 0) (w := 8) (by decide) (by omega) (Or.inr rfl) rfl
  have tr := table_win hpre_18 hrhoD (k := 0) (j := 0) (w := 4) (by decide) (by omega) (Or.inl rfl) rfl
  simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero] at tp tr
  rv_symT hp stop [78] with [hL] using [hmsN, hpb0]
  · exact tp.1
  · exact tr.1
  rw [rho_load0 hrho hret2_15]
  have hge := hpre_18.next_ge
  have hown : env.Owned m top (regs .x10) Layouts.Vec.byteSize := ⟨by rw [← hpre_2]; exact hpre_9, hpre_10⟩
  -- the prologue's stores, then `g`'s `memset`
  have f0 : env.Frame top Tactic.F m ((((((m.setMem (top + 18446744073709551608#64) ret).setMem
      (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
      (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem
      (top + 18446744073709551568#64) (regs .x20)) := by
    refine Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store
      (Tactic.frame_store (Tactic.frame_refl hpre_5) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_ <;>
      rw [toNat_top (by decide) (by omega)] <;> omega
  obtain ⟨f1, s1, -⟩ := memset_frame (ret := ret) (regs := regs) htop f0 (fun a _ => rfl) hret2_14
    (a := top + 18446744073709520824#64) (len := 25600)
    (fun b hb => by
      simp only [Spec.Runtime.CopyOut, Spec.Runtime.DwordsOf, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
        ite_false] at hb
      have hal8 : (top + 18446744073709520824#64).toNat % 8 = 0 := by rw [gBase_toNat (by omega)]; omega
      rw [alignToDword_self hal8, hal8] at hb
      exact hb)
    (by rw [toNat_top (by decide) (by omega), gBase_toNat (by omega)]; omega)
    (by rw [gBase_toNat (by omega)]; omega)
  -- the fill and the column sums at the heap end `NEXT`: they allocate nothing
  have f1' : (env.lowerHeap (env.next m)).Frame top Tactic.F m m2 := ⟨f1.1, heapEnd_ge f1.2.1 (by omega), f1.2.2⟩
  have hW' := hpre_18.lowerHeap (env.next m)
  have hnx' : (env.next m).toNat ≤ (env.lowerHeap (env.next m)).heapEnd.toNat := heapEnd_ge hpre_5 le_rfl
  have hsl' : InWin (env.lowerHeap (env.next m)) (regs .x11) (16 * 1600) :=
    Runtime.WinB.InWin.lower hsl (.inl (by have := hpre_8; unfold Env.Live at this; rw [hlen] at this; exact this))
      hpre_5 le_rfl
  have h3 := fun (P : Word) (hP8 : P.toNat % 8 = 0) => loop3 (cap := 1600) hp htop hpre_18 hpre_17 hge hP8
    (fin hp htop hpre_18 hpre_17 hge hP8 (by decide) hpre_4 hpre_5 hown hpre_12 hpre_13 hlen hk)
  have h2 := midB hp hL hnAl hnRes hnHe hal hres hhe hmagic hstop hpre_3 hpre_4 hpre_5 hpre_17 hpre_18 hge h3
  have h1 := loop2 (env := env.lowerHeap (env.next m)) hp htop hW' hpre_17 fun R M h hc =>
    h2 R M ⟨(Base.raise h.1).1, h.2⟩ (by have := (Base.raise h.1).2; omega) hc
  refine loop1B (env := env.lowerHeap (env.next m)) hp hL hnMs hnPb (hms _) (hpb _) hpi hrhoD hrho hstop hpre_3
    hpre_4 hnx' hpre_17 hW' hpre_7 hpre_8 hlen hsl' hw8 (fun R M h hc => h1 1599 R M ⟨0, by omega, h, hc⟩) 1599 _ _
    ⟨0, 0, by omega, by omega, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, f1', s1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, fun k hk => absurd hk (Nat.not_lt_zero _)⟩, hret2_20⟩
  all_goals rv_closeT
  · simp only [Tactic.rf]; exact start_ofs8 top 18446744073709520824
  · rw [DataRef.Words.get0 (hpi.words (List.mem_singleton_self _)) hret2_15 (by decide)]
    decide +kernel
  · simp only [Tactic.rf]; exact start_ofs8 top 18446744073709520824

/-- `PreB` at the heap end `hE = NEXT + ltBudget`: the result's slot `Owned` (below `NEXT` or above the stack
    pointer) and the slice `Live`, so both `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ws : List E} {ret top : Word} {regs : Reg → Word} {m : MachineState}
    {hE : Word} (h : HoldsT.pre env need (PreB env ws) ret top regs m)
    (hle : (env.next m).toNat + ltBudget = hE.toNat) : PreB (env.lowerHeap hE) ws regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hP, hw, ha, hsl⟩, hlen, hf⟩, -⟩, -⟩ := h
  have hf' : (env.next m).toNat + ltBudget ≤ env.heapEnd.toNat := hf
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨hP, Runtime.WinB.InWin.lower hw ?_ hn hge, ha, ?_⟩, hlen, ?_⟩
  · rcases hP.2.2.1.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x10).toNat by omega)
  · rcases hsl with h0 | ⟨hw', ha'⟩
    · exact .inl h0
    · refine .inr ⟨Runtime.WinB.InWin.lower hw' (.inl ?_) hn hge, ha'⟩
      have hl := hP.2.1
      unfold Env.Live at hl
      rw [hP.1.1, List.length_map, hlen]
      rw [hlen] at hl
      exact hl
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`linear_transpose::<E>`'s heap use**: `NEXT` at most `ltBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) (ws : List E) :
    HoldsT env p i need (PreB env ws)
      (fun regs m r' m' => PostT env ws regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + ltBudget) Out :=
  HoldsT.within (Pre := fun e => PreB e ws) (B := fun _ _ => ltBudget) (h ws) (fun hE => hl hE ws)
    fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Keccak.LinearTransposeB

/-- info: 'Rv64mc.Proof.Keccak.LinearTransposeB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.LinearTransposeB.total
