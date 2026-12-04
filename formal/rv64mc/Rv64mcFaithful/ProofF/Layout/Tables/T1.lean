/-
  Rv64mcFaithful.ProofF.Layout.Tables.T1

  **T1 of `tables`** (`GT1`, labels 0 to 59): the prologue (`sp` lowered by `0x600`, `ra`, `s0` to `s11` and `sret`
  saved), `Flushes::default()` at `sp + 0x4c0`, `KECCAK`'s `state_step`, inlined: `col(PC, 1)` into `sp + 0x120` and
  `col(FP, 0)` into `sp + 0x2c0` (`col_call`), then `state_derived` on the default `Flushes` (`stateDerived_call`); the
  operands' buffer (`0x120` bytes, the inlined `GlobalAlloc::alloc`, `halt` on `Err`, the part's stop), its pointer in
  `s6`; then `col(2, 0)` into `sp + 0x2c0`, from the function's entry to `C60`.

  ## Main definitions

  * `T1.RK`: the callee-saved registers every state keeps (`s2 = 1`, `s10 = 8`)
  * `T1.S1` to `T1.S3`: the states after each call

  ## Main results

  * in `T1`: `base_entry` (`Base` at the bound `0` after the prologue's stores), `alloc2c0`, `tail0` to `tail2`,
    `tailA`, `seg0` to `seg2`, `segA`
  * `gT1`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T17
import Rv64mcFaithful.ProofF.Layout.Tables.T26

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)

namespace T1

/-- The callee-saved registers every state of the part keeps: `s2 = 1`, `s10 = 8`. -/
def RK (r : Reg → Word) : Prop := r .x18 = 1#64 ∧ r .x26 = 8#64

/-- **After `col(PC, 1)`** (label 28). -/
def S1 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ n1, Base V.env V.sp V.R0 V.m0 V.live V.τ D n1 r M g lv ∧ RK r ∧ FlushesAtH M (sl V.sp 0x4c0) {} [] ∧
    FormAtH M (sl V.sp 0x120) (colRust 0 1) n1

/-- **After `col(FP, 0)`** (label 33). -/
def S2 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ n1 n2, Base V.env V.sp V.R0 V.m0 V.live V.τ D (n1 ++ n2) r M g lv ∧ RK r ∧
    FlushesAtH M (sl V.sp 0x4c0) {} [] ∧ FormAtH M (sl V.sp 0x120) (colRust 0 1) n1 ∧
    FormAtH M (sl V.sp 0x2c0) (colRust 1 0) n2

/-- **After `state_derived`** (label 38): `kf0` at `sp + 0x4c0`. -/
def S3 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF, Base V.env V.sp V.R0 V.m0 V.live V.τ D bF r M g lv ∧ RK r ∧ FlushesAtH M (sl V.sp 0x4c0) kf0 bF

variable {V : Ent} {L : Link} {need : Nat}

theorem RK.abi {sp : Word} {r r' : Reg → Word} (h : RK r) (habi : AbiRegs sp r r') : RK r' := by
  obtain ⟨-, -, -, a18, -, -, -, -, -, -, -, a26, -⟩ := habi
  exact ⟨a18.trans h.1, a26.trans h.2⟩

/-- **`Base` after the prologue**, at the bound `0` with no block built: the stores into the frame above `sp + 0x10`
leave the allocator, the static data and the code, and the saves and `sret` are in their slots. -/
theorem base_entry (hO : Ok V L need) {g : LHeap} (hA : AllocAt V.env.alloc V.m0 g V.live) (hτ : g.list.hi ≤ V.τ)
    {M : MachineState} (hf : FrameW (FW V 0x10 0x600) V.m0 M) (hc : M.code = V.m0.code) (hsv : Saved V.sp V.R0 M)
    (hsr : M.getMem (sl V.sp 0x10) = V.R0 .x10) {r : Reg → Word} (h2 : r .x2 = V.sp) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ 0 [] r M g V.live := by
  have hfr := hO.fr
  have hlay := V.env.layout
  refine ⟨h2, hsv, hsr, ⟨Drop.VecVecForm.allocAt_above hA fun a ha => hf a fun hw => by unfold FW at hw; omega,
    List.Perm.refl _, fun b hb => absurd hb List.not_mem_nil, by omega⟩, fun a ha => hf a fun hw => ha ?_,
    V.env.static_frameW hO.pre.1.2.2.1 hf fun a hw => by unfold FW at hw; omega, hc⟩
  unfold FW at hw
  exact StepW.stack (by omega) (by rw [sp_add]; omega)

/-- **An inlined allocation of `s` bytes, its result in the slot `sp + 0x2c0`**, `used` updated after it: `Base` at
`D + alignSize s` with the block added, and `KpO` for the blocks in use before. -/
theorem alloc2c0 (hO : Ok V L need) {D s : Nat} {B : List Hole} {r r' : Reg → Word} {M m1 : MachineState}
    {g g' : LHeap} {lv : List Hole} {q : Nat} {v : Word}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 704#64 ∨ a = V.sp + 704#64 + 8 ∨
      a = V.sp + 704#64 + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) s 8 q g' (m1.setMem 2684362760#64 v))
    (hst : V.env.Static (m1.setMem 2684362760#64 v)) (hc : m1.code = M.code) (h2 : r' .x2 = V.sp) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize s) (B ++ [⟨q, alignSize s⟩]) r' (m1.setMem 2684362760#64 v)
      g' (⟨q, alignSize s⟩ :: lv) ∧ KpO V lv 0x2c0 24 M (m1.setMem 2684362760#64 v) := by
  have hfr := hO.fr
  have hae := hO.fx.hae
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have e0 : (V.sp + 704#64).toNat = V.sp.toNat + 0x2c0 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 704#64 + 8).toNat = V.sp.toNat + 0x2c8 := by
    rw [BitVec.toNat_add, e0]; simp; omega
  have e16 : (V.sp + 704#64 + 16).toNat = V.sp.toNat + 0x2d0 := by
    rw [BitVec.toNat_add, e0]; simp; omega
  have hx2 := hB.hsp
  have hFr : FrameW (HeapW V.env lv [] (fun _ _ a => V.sp.toNat + 0x2c0 ≤ a.toNat ∧
      a.toNat < V.sp.toNat + 0x2c0 + 24) r M) M (m1.setMem 2684362760#64 v) := by
    refine (hf1.mono fun a ha => ?_).setMem ?_
    · rcases ha with h | rfl | rfl | rfl
      · exact h.heapW (fun b hb _ => hb) (by rw [hx2])
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inr (.inl ⟨by rw [i1]; rfl, by rw [i1, i2]; decide⟩))
  exact base_call hO hB (regs := r) (bufs := [⟨q, alignSize s⟩]) hx2 (fun a ha => ha) (by decide) (by decide)
    hD.mem (hD.postRel []) (by simp) (by simpa using hD.fresh) hFr hst
    (by simp only [MachineState.code_setMem, hc]) h2

/-! ## The tails, from each call -/

/-- **Label 27**: `col(PC, 1)` into `sp + 0x120`, to `S1`. -/
theorem tail0 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D [] r M g lv)
    (hR : RK r) (hFl : FlushesAtH M (sl V.sp 0x4c0) {} []) (h10 : r .x10 = sl V.sp 0x120) (h11 : r .x11 = 0#64)
    (h12 : r .x12 = 1#64) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some L.col.idx)
    (hpc : pc + 1 = pc') (k : ∀ r M g lv, S1 V (D + colP) r M g lv → At V pc' r M) : At V pc r M := by
  subst hpc
  refine col_call hO hP hS hB hi hc (o := 0x120) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bc, hB', hR.abi habi,
      hK.flushes (by decide) (by decide) hFl (fun b hb => absurd hb List.not_mem_nil), ?_⟩
  rw [h11, h12] at hF'
  exact hF'

/-- **Label 32**: `col(FP, 0)` into `sp + 0x2c0`, to `S2`. -/
theorem tail1 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S1 V D r M g lv) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp)
    (hR : RK r1) (h10 : r1 .x10 = sl V.sp 0x2c0) (h11 : r1 .x11 = 1#64) (h12 : r1 .x12 = 0#64) {pc pc' : Nat}
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.col.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, S2 V (D + colP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨n1, hB, -, hFl, hN⟩ := hC
  have hin : ∀ b ∈ n1, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine col_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x2c0) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨n1, bc, hB', hR.abi habi,
      hK.flushes (by decide) (by decide) hFl (fun b hb => absurd hb List.not_mem_nil),
      hK.form (by decide) (by decide) hN hin, ?_⟩
  rw [h11, h12] at hF'
  exact hF'

/-- **Label 37**: `state_derived(&mut sp[0x4c0], sp[0x120], sp[0x2c0])` on `Flushes::default()`, to `S3`. -/
theorem tail2 (hO : OkP V L need) {D P : Nat}
    (hP : D + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S2 V D r M g lv) {r1 : Reg → Word}
    (h2 : r1 .x2 = V.sp) (hR : RK r1) (h10 : r1 .x10 = sl V.sp 0x4c0) (h11 : r1 .x11 = sl V.sp 0x120)
    (h12 : r1 .x12 = sl V.sp 0x2c0) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.stateDerived.idx)
    (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, S3 V (D + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length) r M g lv →
      At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨n1, n2, hB, -, hFl, hN, hFp⟩ := hC
  refine stateDerived_call hO hP hS { hB with hsp := h2 } (Bo := []) (bF := [])
    (List.Perm.of_eq (by simp)) hi hc (o := 0x4c0) (o1 := 0x120) (o2 := 0x2c0) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h10 h11 h12 hFl hN hFp
    fun r' M' g' lv' bs hB' hF' habi _ => k r' M' g' lv' ⟨bs, hB', hR.abi habi, hF'⟩

/-- **Label 59**: after the operands' buffer, `col(2, 0)` into `sp + 0x2c0`, to `C60`. -/
theorem tailA (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {bF : List Hole}
    {ob : Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ [ob]) r M g lv) (hA : Alc r) (hR : RK r)
    (hFl : FlushesAtH M (sl V.sp 0x4c0) kf0 bF) (h1 : ob.addr = (r .x22).toNat) (h2 : ob.size = alignSize 0x120)
    (h3 : (r .x22).toNat % 8 = 0) (h10 : r .x10 = sl V.sp 0x2c0) (h11 : r .x11 = 2#64) (h12 : r .x12 = 0#64)
    {pc pc' : Nat} {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.col.idx) (hpc : pc + 1 = pc') (k : From V (V.on C60 (D + colP)) pc') :
    At V pc r M := by
  subst hpc
  have hin : ∀ b ∈ bF, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ (List.mem_append_left _ hb))
  refine col_call hO hP hS hB hi hc (o := 0x2c0) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => ?_
  obtain ⟨-, a8, a9, -, -, -, -, a22, -, -, -, -, -⟩ := id habi
  refine k r' M' g' lv' ⟨bF, ob, bc, hB', ⟨a9.trans hA.1, a8.trans hA.2⟩, (hR.abi habi).1, (hR.abi habi).2,
    hK.flushes (by decide) (by decide) hFl hin, by rw [a22]; exact h1, h2, by rw [a22]; exact h3, ?_⟩
  rw [h11, h12] at hF'
  exact hF'

/-! ## The segments, up to each call -/

set_option rv_sym.heap true in
/-- **Labels 0 to 26**: the prologue, `Flushes::default()` at `sp + 0x4c0`, `col(PC, 1)`'s arguments. -/
theorem seg0 (hO : Ok V L need) {P : Nat} (hP : 0 + colP ≤ P) (hS : Stops V P)
    (k : ∀ r M g lv, S1 V (0 + colP) r M g lv → At V 56 r M) : At V 0 V.R0 V.m0 := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  obtain ⟨g0, hA0, -, hτ0⟩ := hO.fx.hheap
  have h2 : V.R0 .x2 = V.sp + 1536#64 := hO.fx.hsp
  have hWs : WindowsH V.env V.top V.m0 := hO.pre.2
  unfold At
  rv_introT h2
  rv_symTH hp stop [55]
  refine tail0 hO hP hS (base_entry hO hA0 hτ0 ?_ ?_ ?_ ?_ (Tactic.rf_get_x2 ..))
    ⟨Tactic.rf_get_x18 .., Tactic.rf_get_x26 ..⟩ ?_ (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..)
    (Tactic.rf_get_x12 ..) rfl (callee_site hL.col hL.s0 (Tactic.rf_get_x1 ..)) rfl k
  · repeat refine FrameW.setMem ?_ ?_
    all_goals first
      | exact FrameW.refl _ _
      | exact fw_sl hO (by decide) (by decide) (by decide)
  · simp only [MachineState.code_setMem]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (config := { decide := true }) (disch := decide) only [sl, getMem_sl_ne,
        MachineState.getMem_setMem_eq]
  · simp (config := { decide := true }) (disch := decide) only [sl, getMem_sl_ne, MachineState.getMem_setMem_eq]
  · refine flushes_default ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp (config := { decide := true }) (disch := decide) only [sl, BitVec.add_assoc, BitVec.reduceAdd,
        getMem_sl_ne, MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- **Labels 28 to 31**: `col(FP, 0)`'s arguments. -/
theorem seg1 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S1 V D r M g lv)
    (k : ∀ r M g lv, S2 V (D + colP) r M g lv → At V 66 r M) : At V 56 r M := by
  obtain ⟨_, hB, hR, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [65]
  exact tail1 hO hP hS hC (Tactic.rf_get_x2 ..)
    ⟨(Tactic.rf_get_x18 ..).trans hR.1, (Tactic.rf_get_x26 ..).trans hR.2⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) rfl
    (callee_site hL.col hL.s1 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 33 to 36**: `state_derived`'s arguments. -/
theorem seg2 (hO : OkP V L need) {D P : Nat}
    (hP : D + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S2 V D r M g lv)
    (k : ∀ r M g lv, S3 V (D + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length) r M g lv →
      At V 76 r M) : At V 66 r M := by
  obtain ⟨_, _, hB, hR, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [75]
  exact tail2 hO hP hS hC (Tactic.rf_get_x2 ..)
    ⟨(Tactic.rf_get_x18 ..).trans hR.1, (Tactic.rf_get_x26 ..).trans hR.2⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) rfl
    (callee_site hL.stateDerived hL.s2 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 38 to 58**: the allocator's registers, the operands' buffer allocated (halting on `Err`, the part's
stop), its pointer in `s6`, `used` updated, `col(2, 0)`'s arguments. -/
theorem segA (hO : Ok V L need) {D P : Nat} (hP : D + alignSize 0x120 + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S3 V D r M g lv)
    (k : From V (V.on C60 (D + alignSize 0x120 + colP)) 120) : At V 76 r M := by
  obtain ⟨bF, hB, hR, hFl⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hAl := hO.fx.hA
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hO.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 704#64).toNat = V.sp.toNat + 0x2c0 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 712#64).toNat = (V.sp + 704#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 720#64).toNat = (V.sp + 704#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  unfold At
  rv_introT h2
  rv_symTH hp stop [119] with [hL, hAl] using [ha, hH]
  · exact hB.static
  · simp only [hAl, BitVec.reduceAdd]
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 704#64) rfl
    have hD := hN.done (V.sp + 720#64) e16
    simp only [show (288#64 : Word).toNat = 288 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hal8 := hD.al8
    subst hq
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have hst := V.env.static_setMem hret1_15 (a := 2684362760#64)
      (v := MachineState.getMem m1 2684362760#64 + MachineState.getMem m1 (V.sp + 720#64)) (by rw [eA]; omega)
    obtain ⟨hB', hK⟩ := alloc2c0 hO hB hret1_14 hD hst hret1_17 (Tactic.rf_get_x2 ..)
    exact tailA hO hP hS hB' ⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩
      ⟨(Tactic.rf_get_x18 ..).trans hR.1, (Tactic.rf_get_x26 ..).trans hR.2⟩
      (hK.flushes (by decide) (by decide) hFl fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb))
      (by rw [Tactic.rf_get_x22 ..]) rfl (by rw [Tactic.rf_get_x22 ..]; exact hal8)
      (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) rfl
      (callee_site hL.col hL.s4 (Tactic.rf_get_x1 ..)) rfl k
  · intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    unfold Room at hr ⊢
    rw [show (288#64 : Word).toNat = 288 from rfl]
    omega

end T1

open T1 in
theorem gT1 : GT1 cT1 := by
  intro V L need hO hS hk
  have hO' := hO.toOk
  have eD : 0 + colP + colP + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length +
      alignSize 0x120 + colP = cT1 := by unfold cT1; omega
  refine seg0 hO' (by unfold cT1; omega) hS fun r M g lv h => ?_
  refine seg1 hO' (by unfold cT1; omega) hS h fun r M g lv h => ?_
  refine seg2 hO (by unfold cT1; omega) hS h fun r M g lv h => ?_
  refine segA hO' (by omega) hS h ?_
  rw [eD]
  exact hk

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT1
