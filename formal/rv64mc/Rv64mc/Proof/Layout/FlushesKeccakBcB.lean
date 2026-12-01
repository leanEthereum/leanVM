/-
  Rv64mc.Proof.Layout.FlushesKeccakBcB

  `flushes_keccak` (187) with no abort from the length's store to its outer loop's head: `FlushesKeccakBcF.pBCF`
  re-run with `bytecode`'s no-abort contract (`FlushesSetB.BCPreB`, `BCPostB`), its budget `bcK` and `pair`'s, at
  most `pb 3048` (`pair_leK` at `self`, whose words the length's store keeps: `pair_store`), and the two
  `keccak_cell_lanes` by their contract keeping `NEXT` (`CLPreB`, `CLPostB`, the tables `Placed` on the stack). The
  passes' words are stored on the stack (`arr_next`), so `NEXT` reaches the loops at most `preT bc` above the
  entry's.

  ## Main definitions

  * `CLPreB`, `CLPostB`, `OContB`

  ## Main results

  * `cl_specB`, `cl_preB_at`, `cl_postB`, `pair_store`, `arr_next`, `pBCB`
-/

import Rv64mc.Proof.Layout.FlushesKeccakPushB
import Rv64mc.Proof.Layout.KeccakCellLanesB

namespace Rv64mc.Proof.Layout.FlushesKeccakBcB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.FlushesSetB (BCPreB BCPostB)
open Rv64mc.Proof.Layout.FlushesBuildF (BCPreF BCPostF)
open Rv64mc.Proof.Layout.FlushesKeccakBaseT
open Rv64mc.Proof.Layout.FlushesKeccakPushT
open Rv64mc.Proof.Layout.FlushesKeccakBcT
open Rv64mc.Proof.Layout.FlushesKeccakVals
open Rv64mc.Proof.Layout.FlushesKeccakPushF
open Rv64mc.Proof.Layout.FlushesKeccakBcF
open Rv64mc.Proof.Layout.FlushesKeccakBudB (kT preT bcK bc_eq pair_leK fitBC bndBC)
open Rv64mc.Proof.Layout.FlushesKeccakPushB (PContB)
open Rv64mc.Proof.Layout.KeccakCellLanesB (PreBP)
open Rv64mc.Gen.Verifier.Layout.FlushesKeccak (Link tmpl)

variable {env : Env}

/-! ## `keccak_cell_lanes` keeping `NEXT` -/

/-- `keccak_cell_lanes`' precondition with the table `Placed`, its `odd` a ghost, sealed for the executor. -/
@[irreducible] def CLPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := ∃ odd, PreBP env odd regs m

/-- `keccak_cell_lanes`' postcondition and `NEXT` kept, its `odd` a ghost, sealed for the executor. -/
@[irreducible] def CLPostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  ∃ odd, PreBP env odd regs m ∧ (KeccakCellLanesW.PostF odd regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

theorem cl_specB {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : ∀ odd, HoldsT env p i need (PreBP env odd)
      (fun r m r' m' => KeccakCellLanesW.PostF odd r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      KeccakCellLanesT.CellOut) :
    HoldsT env p i need (CLPreB env) (CLPostB env) KeccakCellLanesT.CellOut := by
  unfold CLPreB CLPostB; exact HoldsT.exists_ghost h

/-- **`keccak_cell_lanes`' precondition** for a table at `top - k` in the frame. -/
theorem cl_preB_at {M : MachineState} {top c : Word} {R : Reg → Word} {k : Nat}
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0)
    (hc : c.toNat + k = 2 ^ 64) (hk : 416 ≤ k ∧ k ≤ 1248 ∧ k % 8 = 0) (r10 : R .x10 = top + c) (odd : Bool)
    (h11 : R .x11 = ofBool odd) : CLPreB env R M := by
  have h := cl_pre_at (M := M) hlim htl h16 hc hk r10 odd h11
  have e := top_sub (top := top) hc (by omega)
  unfold CLPre at h
  obtain ⟨o, ho⟩ := h
  unfold CLPreB
  exact ⟨o, ho, .inr (by rw [r10, e]; omega)⟩

theorem cl_postB {R r1 : Reg → Word} {M M1 : MachineState} (h : CLPostB env R M r1 M1) :
    CLPost env R M r1 M1 ∧ (env.next M1).toNat ≤ (env.next M).toNat + 0 := by
  unfold CLPostB at h
  obtain ⟨o, ⟨hP, -⟩, hl, hn⟩ := h
  unfold CLPost
  exact ⟨⟨o, hP, hl⟩, hn⟩

/-! ## `bytecode` -/

/-- **The length's store keeps `pair`'s budget at `self`.** -/
theorem pair_store {M : MachineState} {top v : Word} {R : Reg → Word} (ht : 1248 ≤ top.toNat)
    (htl : top.toNat ≤ 0xc0000000) (r10 : R .x10 = top + 18446744073709550416#64) :
    PairB.pairBudget R (M.setMem (top + 18446744073709551504#64) v) = PairB.pairBudget R M := by
  unfold PairB.pairBudget
  rw [r10]
  have a1 := top_sub (top := top) (c := 18446744073709550416#64) (k := 1200) rfl (by omega)
  have a2 : (top + 18446744073709550416#64 + 24#64).toNat = top.toNat - 1176 := by
    rw [toNat_add_ofNat (by omega), a1]; omega
  have a3 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  rw [get_ne (by omega), get_ne (by omega)]

/-- **The passes' words' stores keep `NEXT`.** -/
theorem arr_next {m M : MachineState} {top ret D : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (hF : FK env top ret regs m M) :
    env.next (arr M top 10#64 11#64 D) = env.next M := by
  have hlay := env.layout
  have htl := hW.top_le
  have hx := hF.1.1.2.1
  have q : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 1248 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => top_sub hc (by omega)
  have a0 := q 18446744073709551312#64 304 rfl (by omega)
  have a1 := q 18446744073709551320#64 296 rfl (by omega)
  have a2 := q 18446744073709551328#64 288 rfl (by omega)
  have a3 := q 18446744073709551336#64 280 rfl (by omega)
  have a4 := q 18446744073709551344#64 272 rfl (by omega)
  have a5 := q 18446744073709551352#64 264 rfl (by omega)
  have a6 := q 18446744073709551360#64 256 rfl (by omega)
  have a7 := q 18446744073709551368#64 248 rfl (by omega)
  have a8 := q 18446744073709551376#64 240 rfl (by omega)
  have a9 := q 18446744073709550392#64 1224 rfl (by omega)
  unfold arr Env.next
  repeat rw [get_ne (by omega)]

theorem bcPreB_of {R : Reg → Word} {M : MachineState} (h : BCPreF env fl0 ops R M)
    (hf : Fits env (BytecodeB.bcBudget ops) R M) : BCPreB env fl0 ops R M := by
  unfold BCPreF at h; unfold BCPreB BytecodeB.PreB; exact ⟨h, hf⟩

/-- The continuation at the outer loop's head (instruction 439), first pass, with values and `NEXT` at most `U`
    above the entry's. -/
def OContB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (D : Word) (U : Nat) : Prop :=
  ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x10 = 0#64 → R .x13 = 0#64 → R .x22 = 13#64 →
    R .x27 = top + 18446744073709551416#64 → OMemF env top ret regs m D 0 M →
    (env.next M).toNat ≤ (env.next m).toNat + U →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 439, ret, top⟩ :: rest, R, M⟩

set_option rv_sym.heap true in
/-- **From the length's store** (label 179, pc 359) with no abort: `FlushesKeccakBcF.pBCF`, `bytecode` charging
    `bc` and `pair`'s, the tables keeping `NEXT`. -/
theorem pBCB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB : Nat} (hnB : 1248 + needB ≤ need)
    (hbc : HoldsT env p L.bytecode.idx needB (BCPreB env fl0 ops) (BCPostB env fl0 ops) PairT.OutT)
    (hcl : HoldsT env p L.keccakCellLanes.idx 0 (CLPreB env) (CLPostB env) KeccakCellLanesT.CellOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hbcK : bcK = bc) (hfit : (env.next m).toNat + kT bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
    (hk : OContB env p i Q ret top rest regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) (preT bc)) :
    PContB env p i Q ret top rest regs m B N 12 12#64 359
      (fun R => R .x22 = 13#64 ∧ R .x18 = 10#64 ∧ R .x19 = 11#64) := by
  intro R M r2 r9 r8 hE hP hN
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨-, -, -, -, -, t112, -, -, -⟩ := pnat (top := top) (by omega)
  have hS1 : env.Static (M.setMem (top + 18446744073709551504#64) 12#64) :=
    Tactic.static_store hP.1.1.2.2.1 (by omega)
  have hn' : env.next (M.setMem (top + 18446744073709551504#64) 12#64) = env.next M := get_ne (by omega)
  have hmM : (env.next m).toNat ≤ (env.next M).toNat := hP.1.1.1.1
  have hpr : ∀ R' : Reg → Word, R' .x10 = top + 18446744073709550416#64 →
      PairB.pairBudget R' (M.setMem (top + 18446744073709551504#64) 12#64) + 6 * (env.next m).toNat ≤
        6 * (env.next M).toNat + 446 := fun R' r10 => by
    rw [pair_store (by omega) htl r10]; exact pair_leK hP.1.2.2.1 hmM r10
  replace hP : True → PMemF env top ret regs m B N 12 M := fun _ => hP
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (2304 + 62 * 12) := fun _ => hN
  replace hfit : True → (env.next m).toNat + kT bc ≤ env.heapEnd.toNat := fun _ => hfit
  have hR := And.intro r2 hE
  rv_introT hR
  rv_symT hp stop [439] with [hL, hnB] using [hbc, hcl]
  · rw [r8]; exact hS1
  · exact (hP trivial).1.1.1.2.1
  · rw [r8]
    refine bcPreB_of (bc_preF hW hlim h16 (hP trivial) rfl rfl rfl) ?_
    unfold Fits
    rw [bc_eq rfl rfl, hn', hbcK]
    exact fitBC (hN trivial) (hpr _ rfl) (hfit trivial)
  all_goals rw [r8] at hret1_14 hret1_16 hret1_17
  all_goals
    have hv := hret1_16
    unfold BCPostB at hv
    obtain ⟨hv1, hv2⟩ := hv
    rw [bc_eq rfl rfl, hn', hbcK] at hv2
    have N1 := bndBC (hN trivial) (hpr _ rfl) hv2
    obtain ⟨F1, S1, V1⟩ := bc_postF hW hlim h16 (hP trivial) rfl rfl rfl hret1_14 hret1_15
      (by unfold BCPostF; exact hv1) hret1_17
  · exact cl_preB_at hlim htl h16 (c := 18446744073709550464#64) (k := 1152) rfl (by decide) rfl false rfl
  · exact cl_preB_at hlim htl h16 (c := 18446744073709550880#64) (k := 736) rfl (by decide) rfl true rfl
  obtain ⟨hc2, N2⟩ := cl_postB hret2_16
  obtain ⟨hc3, N3⟩ := cl_postB hret3_16
  have e1 := top_sub (top := top) (c := 18446744073709550464#64) (k := 1152) rfl (by omega)
  have e2 := top_sub (top := top) (c := 18446744073709550880#64) (k := 736) rfl (by omega)
  have e3 := top_sub (top := top) (c := 18446744073709550368#64) (k := 1248) rfl (by omega)
  obtain ⟨F2, k2⟩ := FK.call hW hlim h16 F1 hret2_14
    (fun x hx => by have := cell_out (a := top + 18446744073709550464#64) rfl (by omega) hx; omega) hret2_15 hret2_17
  obtain ⟨F3, k3⟩ := FK.call hW hlim h16 F2 hret3_14
    (fun x hx => by have := cell_out (a := top + 18446744073709550880#64) rfl (by omega) hx; omega) hret3_15 hret3_17
  have s3 : m3.getMem (top + 18446744073709550384#64) = regs .x10 := by
    have e4 := top_sub (top := top) (c := 18446744073709550384#64) (k := 1232) rfl (by omega)
    rw [k3 _ (by omega) (by omega), k2 _ (by omega) (by omega)]
    exact S1
  have V2 := V1.call (by omega) hret2_14 (by omega) (by omega)
    (fun x hx => by have := cell_out (a := top + 18446744073709550464#64) rfl (by omega) hx; omega)
  have V3 := V2.call (by omega) hret3_14 (by omega) (by omega)
    (fun x hx => by have := cell_out (a := top + 18446744073709550880#64) rfl (by omega) hx; omega)
  have L0' := cl_at (a := top + 18446744073709550464#64) (odd := false) hc2 rfl rfl
  have L0 := lanes_call L0' hret3_14 (by omega) (by omega) (by omega)
    fun x l1 l2 h => by have := cell_out (a := top + 18446744073709550880#64) rfl (by omega) h; omega
  have L1 := cl_at (a := top + 18446744073709550880#64) (odd := true) hc3 rfl rfl
  obtain ⟨V4, D4⟩ := arr_okF (D := L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) hW hlim h16 F3 V3 L0 L1
  exact hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x10]) (by rw [Tactic.rf_get_x13])
    (by rw [Tactic.rf_get_x22]) (by rw [Tactic.rf_get_x27]) ⟨arr_ok hW hlim h16 F3 s3, V4, D4⟩
    (Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat
      (arr_next (D := L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) hW hlim F3))) (by omega))

end Rv64mc.Proof.Layout.FlushesKeccakBcB
