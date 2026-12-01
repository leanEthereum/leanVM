/-
  Rv64mc.Proof.Layout.FlushesKeccakBcF

  `flushes_keccak` (function 187) with values from `alloc` to its outer loop's head: `reserve` keeps `self`'s value
  (`pResF`); after the pushes, `bytecode`'s functional precondition (`bc_preF`: `self` holding `fl0`, the twelve
  operands in the block) and its result `flB` (`bc_postF`); the two `keccak_cell_lanes` tables by their functional
  contract (`cl_specF`, its `odd` a ghost read from `a1`); the passes' words (`arr_okF`), giving `OMemF 0` at the head
  (`pBCF`).

  ## Main definitions

  * `CLPre`, `CLPost`, `OMemF`, `OContF`

  ## Main results

  * `pResF`, `bc_preF`, `bc_postF`, `cl_specF`, `cl_odd`, `arr_okF`, `pBCF`
-/

import Rv64mc.Proof.Layout.FlushesKeccakPushF
import Rv64mc.Proof.Layout.BytecodeF
import Rv64mc.Proof.Layout.FlushesBuildF

namespace Rv64mc.Proof.Layout.FlushesKeccakBcF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (MemOk Saved)
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn formIn_move)
open Rv64mc.Proof.Layout.ConcatFormF (SliceV)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn keep_call formIn_call formIn_keep')
open Rv64mc.Proof.Layout.FlushesSetT (BCPre BCPost)
open Rv64mc.Proof.Layout.FlushesBuildF (BCPreF BCPostF)
open Rv64mc.Proof.Layout.FlushesKeccakBaseT
open Rv64mc.Proof.Layout.FlushesKeccakPushT
open Rv64mc.Proof.Layout.FlushesKeccakMidT
open Rv64mc.Proof.Layout.FlushesKeccakBcT
open Rv64mc.Proof.Layout.FlushesKeccakVals
open Rv64mc.Proof.Layout.FlushesKeccakPushF
open Rv64mc.Proof.Layout.KeccakCellLanesW (LanesAt CellLanesF)
open Rv64mc.Gen.Verifier.Layout.FlushesKeccak (Link tmpl)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **What `reserve` keeps**: memory below `NEXT` and `self`. -/
theorem res_keep {m M m1 : MachineState} {top ret B : Word} {regs R' : Reg → Word} {N : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (hA : AMem env top ret regs m B N M)
    (r10 : R' .x10 = top + 18446744073709551488#64)
    (hf : env.Frame (top + 18446744073709550368#64) (GrowOut R' (hdr M top B)) (hdr M top B) m1) :
    (∀ x : Word, x.toNat < N → m1.getMem x = M.getMem x) ∧
      ∀ b : Word, (top + 18446744073709550416#64).toNat ≤ b.toNat →
        b.toNat < (top + 18446744073709550416#64).toNat + 48 → m1.getMem b = M.getMem b := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨-, -, -, t128, t120, t112, -, t1200, t1248⟩ := pnat (top := top) (by omega)
  obtain ⟨kh, A3, n3, -⟩ := hdr_ok hW hlim hA
  obtain ⟨hM, -, hK, hNB, -, -, hBn⟩ := hA
  have hx := hM.1.2.1
  have hKN := hK.2.2.1
  have ho : ∀ x : Word, GrowOut R' (hdr M top B) x → top.toNat - 128 ≤ x.toNat ∧ x.toNat < top.toNat - 104 :=
    fun x hx' => by
      have := Multilinear.SelectorPoint.grow_in r10 (by omega) hx'; unfold InRange at this; omega
  have n1 := hf.1
  have x1 := hf.2.1
  refine ⟨fun x hx' => ?_, fun b l1 l2 => ?_⟩
  · exact (fkeep hf (.inl (by omega)) (.inl (by rw [n3]; omega)) (fun h => by rw [h] at hx'; omega)
      fun h => by have := ho x h; omega).trans (kh x (.inl (by omega)))
  · exact (fkeep hf (.inr (by omega)) (.inr (by omega)) (fun h => by rw [h] at l1; omega)
      fun h => by have := ho b h; omega).trans (kh b (.inl (by omega)))

set_option rv_sym.heap true in
/-- **From label 29** (pc 59), with values: `FlushesKeccakMidT.pRes`'s run, `self`'s value kept by `reserve`. -/
theorem pResF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 1248 + needR ≤ need)
    (hres : HoldsT env p L.reserve.idx needR (RPre env) (RPost env) GrowOut AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat} (hk : PContF env p i Q ret top rest regs m B N 0 0#64 79 (fun _ => True)) :
    ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x10 = B → AMem env top ret regs m B N M →
      FlIn env N M (top + 18446744073709550416#64) fl0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 59, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r10 hA hfl
  subst r10
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hA.1.2.1 hA.1.1.1
  obtain ⟨-, A3, -⟩ := hdr_ok hW hlim hA
  replace hA : True → AMem env top ret regs m (R .x10) N M := fun _ => hA
  replace A3 : True → MemOk env top Tactic.F cs (vs ret regs) m (hdr M top (R .x10)) := fun _ => A3
  replace hfl : True → FlIn env N M (top + 18446744073709550416#64) fl0 := fun _ => hfl
  rv_introT r2
  rv_symT hp stop [79] with [hL, hnR] using [hres]
  · exact (A3 trivial).2.2.1
  · exact (hA trivial).1.1.2.1
  · exact res_pre hW hlim h16 (hA trivial) rfl rfl
  obtain ⟨hP, e9, e8⟩ := res_post hW hlim h16 (hA trivial) rfl rfl hret1_14 hret1_15 hret1_16 hret1_17
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9]; exact e9) (by rw [Tactic.rf_get_x8]; exact e8)
    trivial ⟨hP, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  exact (hfl trivial).keep (res_keep hW hlim (hA trivial) rfl hret1_14).1 (res_keep hW hlim (hA trivial) rfl hret1_14).2

/-- **`bytecode`'s functional precondition** after the twelve pushes and the length's store. -/
theorem bc_preF {m M : MachineState} {top ret B : Word} {regs R' : Reg → Word} {N : Nat} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hP : PMemF env top ret regs m B N 12 M) (r2 : R' .x2 = top + 18446744073709550368#64)
    (r10 : R' .x10 = top + 18446744073709550416#64) (r13 : R' .x13 = top + 18446744073709551488#64) :
    BCPreF env fl0 ops R' (M.setMem (top + 18446744073709551504#64) 12#64) := by
  have hlay := env.layout
  have htl := hW.top_le
  have hge := hW.next_ge
  obtain ⟨hP, hfl, hV⟩ := hP
  have hpre := bc_pre hW hlim h16 hP r2 r10 r13
  obtain ⟨-, -, -, t128, t120, t112, -, t1200, t1248⟩ := pnat (top := top) (by omega)
  obtain ⟨hM, -, hK, hNB, hmB, hB8, hBn, w0, w8, w16, -⟩ := hP
  have hx := hM.1.2.1
  have hKN := hK.2.2.1
  set M' := M.setMem (top + 18446744073709551504#64) 12#64 with hM'
  have kq : ∀ x : Word, x.toNat ≠ top.toNat - 112 → M'.getMem x = M.getMem x := fun x hx' => get_ne (by omega)
  have hn' : env.next M' = env.next M := kq _ (by omega)
  obtain ⟨-, -, v0, v8, v16⟩ := Runtime.SavedT.hdr_at top 18446744073709551488#64 M'
  have e8 : (18446744073709551488#64 : Word) + 8#64 = 18446744073709551496#64 := rfl
  have e16 : (18446744073709551488#64 : Word) + 16#64 = 18446744073709551504#64 := rfl
  rw [e8] at v8
  rw [e16] at v16
  have f8 : top + 18446744073709551488#64 + 8#64 = top + (18446744073709551488#64 + 8#64) := BitVec.add_assoc ..
  have f16 : top + 18446744073709551488#64 + 16#64 = top + (18446744073709551488#64 + 16#64) :=
    BitVec.add_assoc ..
  rw [e8] at f8
  rw [e16] at f16
  unfold BCPreF BytecodeF.PreF
  refine ⟨by unfold BCPre at hpre; exact hpre, ?_, ?_⟩
  · rw [r10]
    refine (hfl.keep (fun x hx' => kq x (by omega)) fun b l1 l2 => kq b (by omega)).get (by rw [hn']; omega)
  · rw [r13, f8, f16, kq (top + 18446744073709551496#64) (by omega), w8, MachineState.getMem_setMem_eq]
    refine ⟨rfl, ⟨by rw [ops_len]; omega, fun k hk => ?_⟩⟩
    rw [ops_len] at hk
    rw [ops_get k hk, hn']
    have ek : (B + BitVec.ofNat 64 (24 * k)).toNat = B.toNat + 24 * k := toNat_add_ofNat (by omega)
    exact formIn_keep' (formIn_lo (hV k hk) (by simp)) (by omega) (fun x l1 l2 => kq x (by omega))
      fun x l1 l2 => kq x (by omega)

/-- **After `bytecode`**: `bc_post`'s facts and `self` holding `flB`. -/
theorem bc_postF {m M m1 : MachineState} {top ret B : Word} {regs R' r1 : Reg → Word} {N : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hP : PMemF env top ret regs m B N 12 M) (r10 : R' .x10 = top + 18446744073709550416#64)
    (r11 : R' .x11 = 91#64) (r12 : R' .x12 = 5#64)
    (hf : env.Frame (top + 18446744073709550368#64) (PairT.OutT R' (M.setMem (top + 18446744073709551504#64) 12#64))
      (M.setMem (top + 18446744073709551504#64) 12#64) m1)
    (hst : env.Static m1) (hpost : BCPostF env fl0 ops R' (M.setMem (top + 18446744073709551504#64) 12#64) r1 m1)
    (hc : m1.code = (M.setMem (top + 18446744073709551504#64) 12#64).code) :
    FK env top ret regs m m1 ∧ m1.getMem (top + 18446744073709550384#64) = regs .x10 ∧ SelfIn env top m1 flB := by
  unfold BCPostF BytecodeF.PostF at hpost
  obtain ⟨hp1, hp2⟩ := hpost
  obtain ⟨M1, S1, K1⟩ := bc_post hW hlim h16 hP.1 r10 hf hst (by unfold BCPost; exact hp1) hc
  rw [r10, r11, r12] at hp2
  exact ⟨⟨M1, _, K1⟩, S1, SelfIn.step K1.1 hp2⟩

/-- `keccak_cell_lanes`' functional precondition, its `odd` a ghost, sealed for the executor. -/
@[irreducible] def CLPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∃ odd, KeccakCellLanesW.PreF env odd regs m

/-- `keccak_cell_lanes`' functional postcondition, its `odd` a ghost, sealed for the executor. -/
@[irreducible] def CLPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  ∃ odd, KeccakCellLanesW.PreF env odd regs m ∧ KeccakCellLanesW.PostF odd regs m r' m'

theorem cl_specF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : CellLanesF env p i need) :
    HoldsT env p i need (CLPre env) (CLPost env) KeccakCellLanesT.CellOut := by
  unfold CLPre CLPost; exact HoldsT.exists_ghost h

theorem cl_pre {R : Reg → Word} {M : MachineState} (odd : Bool) (h : KeccakCellLanesT.CellPreT env R M)
    (h11 : R .x11 = ofBool odd) : CLPre env R M := by
  unfold CLPre; exact ⟨odd, h, h11⟩

/-- **`keccak_cell_lanes`' precondition** for a table at `top - k` in the frame. -/
theorem cl_pre_at {M : MachineState} {top c : Word} {R : Reg → Word} {k : Nat} (hlim : env.stackLimit.toNat + 1248 ≤
    top.toNat) (htl : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0) (hc : c.toNat + k = 2 ^ 64)
    (hk : 416 ≤ k ∧ k ≤ 1248 ∧ k % 8 = 0) (r10 : R .x10 = top + c) (odd : Bool) (h11 : R .x11 = ofBool odd) :
    CLPre env R M := by
  have e := top_sub (top := top) hc (by omega)
  refine cl_pre odd ⟨?_, .inr ⟨?_, ?_⟩⟩ h11 <;> rw [r10, e] <;> (try simp only [KeccakCellLanesT.cellBytes]) <;> omega

/-- **A table kept by a call** that writes neither it nor below the call's stack pointer. -/
theorem lanes_call {M M' : MachineState} {a t : Word} {out : Word → Prop} {odd : Bool} (h : LanesAt M a odd)
    (hf : env.Frame t out M M') (hlim : env.stackLimit.toNat ≤ t.toNat) (ht : t.toNat ≤ a.toNat)
    (ha : a.toNat + 416 < 2 ^ 64) (ho : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + 416 → ¬ out x) :
    LanesAt M' a odd :=
  lanesAt_congr ha (fun x l1 l2 => keep_call hf hlim (.inl (by omega)) (ho x l1 l2)) h

/-- **The table `keccak_cell_lanes` wrote**, its `odd` read from `a1`. -/
theorem cl_odd {R r1 : Reg → Word} {M M1 : MachineState} {odd : Bool} (h : CLPost env R M r1 M1)
    (h11 : R .x11 = ofBool odd) : LanesAt M1 (R .x10) odd := by
  unfold CLPost at h
  obtain ⟨o, ⟨-, ho⟩, hl⟩ := h
  have : o = odd := by
    rw [h11] at ho
    cases o <;> cases odd <;> first | rfl | exact absurd ho (by decide)
  subst this
  exact hl

theorem cl_at {R r1 : Reg → Word} {M M1 : MachineState} {a : Word} {odd : Bool} (h : CLPost env R M r1 M1)
    (r10 : R .x10 = a) (h11 : R .x11 = ofBool odd) : LanesAt M1 a odd := by
  rw [← r10]; exact cl_odd h h11

/-- **At the outer loop's head of pass `j`, with values**: `OMem`, `self` holding `flS j`, the frame's data. -/
def OMemF (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (D : Word) (j : Nat)
    (M : MachineState) : Prop :=
  OMem env top ret regs m D M ∧ SelfIn env top M (flS j) ∧ FD M top

theorem self_out {top b : Word} (h1 : top.toNat - 1200 ≤ b.toNat) (h2 : b.toNat < top.toNat - 1152)
    (ht : 1248 ≤ top.toNat) : b.toNat < top.toNat - 304 ∧ b.toNat ≠ top.toNat - 1224 := by
  omega

/-- The arrays' stores keep `self`'s value and the tables, and write the passes' words. -/
theorem arr_okF {m M : MachineState} {top ret D : Word} {regs : Reg → Word} {fl : Flushes} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hF : FK env top ret regs m M)
    (hS : SelfIn env top M fl) (h0 : LanesAt M (top + 18446744073709550464#64) false)
    (h1 : LanesAt M (top + 18446744073709550880#64) true) :
    SelfIn env top (arr M top 10#64 11#64 D) fl ∧ FD (arr M top 10#64 11#64 D) top := by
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
  have b0 := q 18446744073709550464#64 1152 rfl (by omega)
  have b1 := q 18446744073709550880#64 736 rfl (by omega)
  have kA : ∀ x : Word, (x.toNat < top.toNat - 304 ∨ top.toNat - 232 ≤ x.toNat) → x.toNat ≠ top.toNat - 1224 →
      (arr M top 10#64 11#64 D).getMem x = M.getMem x := fun x l1 l2 => by
    unfold arr; repeat rw [get_ne (by omega)]
  have hKN : (env.next M).toNat < top.toNat - 1248 := by omega
  have kS : ∀ b : Word, top.toNat - 1200 ≤ b.toNat → b.toNat < top.toNat - 1152 →
      (arr M top 10#64 11#64 D).getMem b = M.getMem b := fun b l1 l2 => by
    obtain ⟨h1, h2⟩ := self_out (top := top) (b := b) l1 l2 (by omega)
    exact kA b (.inl h1) h2
  have hn : env.next (arr M top 10#64 11#64 D) = env.next M := kA _ (.inl (by omega)) (by omega)
  have s1 : SelfIn env top (arr M top 10#64 11#64 D) fl :=
    hS.keep (by omega) (by rw [hn]) (fun x hx' => kA x (.inl (by omega)) (by omega)) kS
  have l0 := lanesAt_congr (M' := arr M top 10#64 11#64 D) (by omega)
    (fun x l1 l2 => kA x (.inl (by omega)) (by omega)) h0
  have l1 := lanesAt_congr (M' := arr M top 10#64 11#64 D) (by omega)
    (fun x l1 l2 => kA x (.inl (by omega)) (by omega)) h1
  refine ⟨s1, l0, l1, ?_⟩
  unfold arr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (repeat rw [get_ne (by omega)]) <;> rw [MachineState.getMem_setMem_eq]

/-- The continuation at the outer loop's head (instruction 439), first pass, with values. -/
def OContF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (D : Word) : Prop :=
  ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x10 = 0#64 → R .x13 = 0#64 → R .x22 = 13#64 →
    R .x27 = top + 18446744073709551416#64 → OMemF env top ret regs m D 0 M →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 439, ret, top⟩ :: rest, R, M⟩

set_option rv_sym.heap true in
/-- **From the length's store** (label 179, pc 359), with values: `bytecode`, the two tables, the passes' words. -/
theorem pBCF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB : Nat} (hnB : 1248 + needB ≤ need)
    (hbc : HoldsT env p L.bytecode.idx needB (BCPreF env fl0 ops) (BCPostF env fl0 ops) PairT.OutT AbortStop)
    (hcl : HoldsT env p L.keccakCellLanes.idx 0 (CLPre env) (CLPost env) KeccakCellLanesT.CellOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat} (hk : OContF env p i Q ret top rest regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo)) :
    PContF env p i Q ret top rest regs m B N 12 12#64 359
      (fun R => R .x22 = 13#64 ∧ R .x18 = 10#64 ∧ R .x19 = 11#64) := by
  intro R M r2 r9 r8 hE hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨-, -, -, -, -, t112, -, -, -⟩ := pnat (top := top) (by omega)
  have hS1 : env.Static (M.setMem (top + 18446744073709551504#64) 12#64) :=
    Tactic.static_store hP.1.1.2.2.1 (by omega)
  replace hP : True → PMemF env top ret regs m B N 12 M := fun _ => hP
  have hR := And.intro r2 hE
  rv_introT hR
  rv_symT hp stop [439] with [hL, hnB] using [hbc, hcl]
  · rw [r8]; exact hS1
  · exact (hP trivial).1.1.1.2.1
  · rw [r8]; exact bc_preF hW hlim h16 (hP trivial) rfl rfl rfl
  all_goals rw [r8] at hret1_14 hret1_16 hret1_17
  all_goals obtain ⟨F1, S1, V1⟩ := bc_postF hW hlim h16 (hP trivial) rfl rfl rfl hret1_14 hret1_15 hret1_16 hret1_17
  · exact cl_pre_at hlim htl h16 (c := 18446744073709550464#64) (k := 1152) rfl (by decide) rfl false rfl
  · exact cl_pre_at hlim htl h16 (c := 18446744073709550880#64) (k := 736) rfl (by decide) rfl true rfl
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
  have L0' := cl_at (a := top + 18446744073709550464#64) (odd := false) hret2_16 rfl rfl
  have L0 := lanes_call L0' hret3_14 (by omega) (by omega) (by omega)
    fun x l1 l2 h => by have := cell_out (a := top + 18446744073709550880#64) rfl (by omega) h; omega
  have L1 := cl_at (a := top + 18446744073709550880#64) (odd := true) hret3_16 rfl rfl
  obtain ⟨V4, D4⟩ := arr_okF (D := L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) hW hlim h16 F3 V3 L0 L1
  exact hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x10]) (by rw [Tactic.rf_get_x13])
    (by rw [Tactic.rf_get_x22]) (by rw [Tactic.rf_get_x27]) ⟨arr_ok hW hlim h16 F3 s3, V4, D4⟩

end Rv64mc.Proof.Layout.FlushesKeccakBcF
