/-
  Rv64mcFaithful.ProofF.Layout.Tables.T25

  **T25 of `tables`** (`GT25`, labels 2148 to 2199): `DEREF`'s three memory flushes. `prod(FP, O1, 0)` into
  `sp + 0xf0` (`prod_call`), `memory_cols` with `&[PTR]` (`memoryCols_call`); `prod(PTR, O2, 0)`, `memory` with
  `store` at `sp + 0x4c0` (`memory_call`); `prod(FP, O3, 0)`, `memory_cols` with `&V3`; each on the flushes at
  `sp + 0x538`, then the flushes moved to `sp + 0xf0`, from `CD2` at `sp + 0x538` with `dF1` to `CD2` at `sp + 0xf0`
  with `flushesDerefRust`.

  ## Main definitions

  * `T25.X1`: after a `prod`, its address at `sp + 0xf0` beside `CD2`'s facts
  * `T25.os25`: the frame slots of the flushes' move

  ## Main results

  * in `T25`: `tailP`, `tailMC`, `tailMem`, `seg0` to `seg5`, `sK25`, `fin25`, `mv25`
  * `gT25`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T23
import Rv64mcFaithful.ProofF.Layout.Tables.T14
import Rv64mcFaithful.ProofF.Layout.Tables.CallMem

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)

namespace T25

open T23 (RS RS.abi RS.trans storeAt_keep)

/-- **After a `prod`**: `CD2`'s facts with the flushes `F` at `sp + 0x538`, the `prod`'s address `a` at
`sp + 0xf0`. -/
def X1 (V : Ent) (F : Flushes) (a : Form) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop :=
  ∃ bK bT bS bF ba, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ bS ++ bF ++ ba) r M g lv ∧ Alc r ∧
    Kept V.sp r M bK ∧ Fin3 V.sp M bT ∧ StoreAt V.sp r M bS ∧ FlushesAtH M (sl V.sp 0x538) F bF ∧
    FormAtH M (sl V.sp 0xf0) a ba

variable {V : Ent} {L : Link} {need : Nat}

/-- **A `prod(c1, c2, 0)` into `sp + 0xf0`**, from `CD2` to `X1`. -/
theorem tailP (hO : Ok V L need) {F : Flushes} {a : Form} {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on CD2 D 0x538 F r M g lv)
    {r1 : Reg → Word} (h2 : r1 .x2 = V.sp) (hr : RS r r1) (h10 : r1 .x10 = sl V.sp 0xf0)
    (ha : prodRust (r1 .x11).toNat (r1 .x12).toNat (r1 .x13).toNat = a) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.prod.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, X1 V F a (D + prodP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, bT, bS, bF, hB, ⟨h9, h8⟩, hKe, hF3, hSt, hF⟩ := hC
  have hin : ∀ b ∈ bK ++ bT ++ bS ++ bF, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine prod_call hO hP hS { hB with hsp := h2 } hi hc (o := 0xf0) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => ?_
  have hr' := hr.trans (RS.abi habi)
  obtain ⟨r8, r9, -, r19, -, r21, -⟩ := id hr'
  refine k r' M' g' lv' ⟨bK, bT, bS, bF, bc, hB', ⟨r9.trans h9, r8.trans h8⟩,
    hK.kept (by decide) hKe (fun b hb => hin b (by simp [hb])) r21 r19,
    hK.fin3 (by decide) hF3 (fun b hb => hin b (by simp [hb])),
    storeAt_keep hSt hK (by decide) (fun b hb => hin b (by simp [hb])) hr',
    hK.flushes (by decide) (by decide) hF (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  rw [ha] at hF'
  exact hF'

/-- **A `memory_cols(&mut sp[0x538], sp[0xf0], cnt, cols)`**, from `X1` to `CD2`. -/
theorem tailMC (hO : OkP V L need) {F : Flushes} {a : Form} {cols : List Word} {cl : List Nat} {cnt D P : Nat}
    (hcl : cols.map BitVec.toNat = cl)
    (hP : D + memoryColsP F.push.length F.pull.length a cnt cl ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : X1 V F a D r M g lv) {r1 : Reg → Word}
    (h2 : r1 .x2 = V.sp) (hr : RS r r1) (h10 : r1 .x10 = sl V.sp 0x538)
    (h11 : r1 .x11 = sl V.sp 0xf0) (h12 : (r1 .x12).toNat = cnt) (h13 : DataWords V.env (r1 .x13) cols)
    (h14 : r1 .x14 = BitVec.ofNat 64 cols.length) (hl1 : 1 ≤ cols.length) (hl2 : cols.length < 2 ^ 64)
    {pc pc' : Nat} {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.memoryCols.idx) (hpc : pc + 1 = pc')
    (k : From V (V.on CD2 (D + memoryColsP F.push.length F.pull.length a cnt cl) 0x538
      (FlushesRust.memoryCols F a cnt cl)) pc') : At V pc r1 M := by
  subst hpc hcl
  obtain ⟨bK, bT, bS, bF, ba, hB, ⟨h9, h8⟩, hKe, hF3, hSt, hF, hA⟩ := hC
  have hin : ∀ b ∈ bK ++ bT ++ bS ++ bF ++ ba, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine memoryCols_call hO hP hS { hB with hsp := h2 } (Bo := bK ++ bT ++ bS) (bF := bF) (abs := ba)
    (List.Perm.of_eq (by simp)) hi hc (o := 0x538) (oa := 0xf0) (by decide) (by decide) (by decide) (by decide)
    (by decide) h10 h11 h12 h13 h14 hl1 hl2 hF hA fun r' M' g' lv' bs hB' hF' habi hK => ?_
  have hr' := hr.trans (RS.abi habi)
  obtain ⟨r8, r9, -, r19, -, r21, -⟩ := id hr'
  exact k r' M' g' lv' ⟨bK, bT, bS, bs, hB', ⟨r9.trans h9, r8.trans h8⟩,
    hK.kept (by decide) hKe (fun b hb => by simp [hb]) r21 r19,
    hK.fin3 (by decide) hF3 (fun b hb => by simp [hb]),
    storeAt_keep hSt hK (by decide) (fun b hb => by simp [hb]) hr', hF'⟩

/-- **The `memory(&mut sp[0x538], sp[0xf0], cnt, &store)`** (label 2173), from `X1` to `CD2`. -/
theorem tailMem (hO : OkP V L need) {F : Flushes} {a : Form} {cnt D P : Nat}
    (hP : D + memoryP F.push.length F.pull.length a cnt dStore ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : X1 V F a D r M g lv) {r1 : Reg → Word}
    (h2 : r1 .x2 = V.sp) (hr : RS r r1) (h10 : r1 .x10 = sl V.sp 0x538)
    (h11 : r1 .x11 = sl V.sp 0xf0) (h12 : (r1 .x12).toNat = cnt) (h13 : r1 .x13 = sl V.sp 0x4c0)
    {pc pc' : Nat} {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.memory.idx) (hpc : pc + 1 = pc')
    (k : From V (V.on CD2 (D + memoryP F.push.length F.pull.length a cnt dStore) 0x538
      (FlushesRust.memory F a cnt dStore)) pc') : At V pc r1 M := by
  subst hpc
  have hfr := hO.fr
  obtain ⟨bK, bT, bS, bF, ba, hB, ⟨h9, h8⟩, hKe, hF3, hSt, hF, hA⟩ := hC
  have hin : ∀ b ∈ bK ++ bT ++ bS ++ bF ++ ba, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  obtain ⟨b0, b1, hv0, hv1, rfl, -⟩ := id hSt
  have e := sl_toNat hO.toOk (o := 0x4c0) (by decide)
  refine memory_call hO hP hS { hB with hsp := h2 } (Bo := bK ++ bT ++ (b0 ++ b1)) (bF := bF) (abs := ba)
    (List.Perm.of_eq (by simp)) hi hc (o := 0x538) (oa := 0xf0) (ov := 0x4c0) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h10 h11 h12 h13 hF hA rfl
    (T14.slice2 (by rw [e]; omega) hv0
      (by rw [show sl V.sp 0x4c0 + 24#64 = sl V.sp 0x4d8 from addN _ _ _]; exact hv1))
    (fun b hb => List.mem_append_right _ hb) fun r' M' g' lv' bs hB' hF' habi hK => ?_
  have hr' := hr.trans (RS.abi habi)
  obtain ⟨r8, r9, -, r19, -, r21, -⟩ := id hr'
  exact k r' M' g' lv' ⟨bK, bT, b0 ++ b1, bs, hB', ⟨r9.trans h9, r8.trans h8⟩,
    hK.kept (by decide) hKe (fun b hb => by simp [hb]) r21 r19,
    hK.fin3 (by decide) hF3 (fun b hb => by simp [hb]),
    storeAt_keep hSt hK (by decide) (fun b hb => by simp [hb]) hr', hF'⟩

set_option rv_sym.heap true in
/-- **Labels 2148 to 2152**: the first `prod`'s arguments. -/
theorem seg0 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on CD2 D 0x538 dF1 r M g lv)
    (k : ∀ r M g lv, X1 V dF1 (prodRust DerefCol.fp DerefCol.o1 0) (D + prodP) r M g lv → At V 4308 r M) :
    At V 4296 r M := by
  obtain ⟨_, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4307]
  exact tailP hO (a := prodRust DerefCol.fp DerefCol.o1 0) (pc' := 4308) hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 ..,
      Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    (Tactic.rf_get_x10 ..) (by rw [Tactic.rf_get_x11 .., Tactic.rf_get_x12 .., Tactic.rf_get_x13 ..]; rfl)
    (by body_at) (callee_site hL.prod hL.s135 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2154 to 2160**: the first `memory_cols`' arguments, `&[PTR]`. -/
theorem seg1 (hO : OkP V L need) {D P : Nat}
    (hP : D + memoryColsP dF1.push.length dF1.pull.length (prodRust DerefCol.fp DerefCol.o1 0) DerefCol.cntPtr
      [DerefCol.ptr] ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : X1 V dF1 (prodRust DerefCol.fp DerefCol.o1 0) D r M g lv)
    (k : From V (V.on CD2 (D + memoryColsP dF1.push.length dF1.pull.length (prodRust DerefCol.fp DerefCol.o1 0)
      DerefCol.cntPtr [DerefCol.ptr]) 0x538
      (FlushesRust.memoryCols dF1 (prodRust DerefCol.fp DerefCol.o1 0) DerefCol.cntPtr [DerefCol.ptr])) 4324) :
    At V 4308 r M := by
  obtain ⟨_, _, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4323]
  exact tailMC hO (cols := GenF.Verifier.Layout.Tables.d_c8_aae89fc0_words) (pc' := 4324) rfl hP hS hC
    (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 ..,
      Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (by rw [Tactic.rf_get_x12 ..]; rfl)
    (by rw [Tactic.rf_get_x13 ..]; exact hO.fx.d7) (by rw [Tactic.rf_get_x14 ..]; rfl) (by decide) (by decide)
    (by body_at) (callee_site hL.memoryCols hL.s136 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2162 to 2166**: the second `prod`'s arguments. -/
theorem seg2 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on CD2 D 0x538 dF2 r M g lv)
    (k : ∀ r M g lv, X1 V dF2 (prodRust DerefCol.ptr DerefCol.o2 0) (D + prodP) r M g lv → At V 4336 r M) :
    At V 4324 r M := by
  obtain ⟨_, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4335]
  exact tailP hO (a := prodRust DerefCol.ptr DerefCol.o2 0) (pc' := 4336) hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 ..,
      Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    (Tactic.rf_get_x10 ..) (by rw [Tactic.rf_get_x11 .., Tactic.rf_get_x12 .., Tactic.rf_get_x13 ..]; rfl)
    (by body_at) (callee_site hL.prod hL.s137 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2168 to 2172**: `memory`'s arguments, `store` at `sp + 0x4c0`. -/
theorem seg3 (hO : OkP V L need) {D P : Nat}
    (hP : D + memoryP dF2.push.length dF2.pull.length (prodRust DerefCol.ptr DerefCol.o2 0) DerefCol.cntTarget
      dStore ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : X1 V dF2 (prodRust DerefCol.ptr DerefCol.o2 0) D r M g lv)
    (k : From V (V.on CD2 (D + memoryP dF2.push.length dF2.pull.length (prodRust DerefCol.ptr DerefCol.o2 0)
      DerefCol.cntTarget dStore) 0x538 dF3) 4348) : At V 4336 r M := by
  obtain ⟨_, _, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4347]
  exact tailMem hO (pc' := 4348) hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 ..,
      Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (by rw [Tactic.rf_get_x12 ..]; rfl) (Tactic.rf_get_x13 ..)
    (by body_at) (callee_site hL.memory hL.s138 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2174 to 2178**: the third `prod`'s arguments. -/
theorem seg4 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on CD2 D 0x538 dF3 r M g lv)
    (k : ∀ r M g lv, X1 V dF3 (prodRust DerefCol.fp DerefCol.o3 0) (D + prodP) r M g lv → At V 4360 r M) :
    At V 4348 r M := by
  obtain ⟨_, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4359]
  exact tailP hO (a := prodRust DerefCol.fp DerefCol.o3 0) (pc' := 4360) hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 ..,
      Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    (Tactic.rf_get_x10 ..) (by rw [Tactic.rf_get_x11 .., Tactic.rf_get_x12 .., Tactic.rf_get_x13 ..]; rfl)
    (by body_at) (callee_site hL.prod hL.s139 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2180 to 2186**: the second `memory_cols`' arguments, `&V3`. -/
theorem seg5 (hO : OkP V L need) {D P : Nat}
    (hP : D + memoryColsP dF3.push.length dF3.pull.length (prodRust DerefCol.fp DerefCol.o3 0) DerefCol.cntLocal
      DerefCol.v3 ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : X1 V dF3 (prodRust DerefCol.fp DerefCol.o3 0) D r M g lv)
    (k : From V (V.on CD2 (D + memoryColsP dF3.push.length dF3.pull.length (prodRust DerefCol.fp DerefCol.o3 0)
      DerefCol.cntLocal DerefCol.v3) 0x538
      (FlushesRust.memoryCols dF3 (prodRust DerefCol.fp DerefCol.o3 0) DerefCol.cntLocal DerefCol.v3)) 4376) :
    At V 4360 r M := by
  obtain ⟨_, _, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4375]
  exact tailMC hO (cols := GenF.Verifier.Layout.Tables.d_c16_5ec0616d_words) (pc' := 4376) rfl hP hS hC
    (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 ..,
      Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (by rw [Tactic.rf_get_x12 ..]; rfl)
    (by rw [Tactic.rf_get_x13 ..]; exact hO.fx.dV3) (by rw [Tactic.rf_get_x14 ..]; rfl) (by decide) (by decide)
    (by body_at) (callee_site hL.memoryCols hL.s140 (Tactic.rf_get_x1 ..)) rfl k

/-! ## The flushes moved -/

/-- The frame slots labels 2194 to 2199 store into. -/
abbrev os25 : List Nat := [0xf0, 0xf8, 0x100, 0x108, 0x110, 0x118]

/-- **`CD2` at `sp + 0xf0` from labels 2188 to 2199**: the stores' frame and words. -/
theorem fin25 (hO : Ok V L need) {D : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : V.on CD2 D 0x538 flushesDerefRust r M g lv) {M1 : MachineState} (hf : FrameW (SW V os25) M M1)
    (hmv : ∀ o, o < 48 → o % 8 = 0 →
      M1.getMem (sl V.sp 0xf0 + BitVec.ofNat 64 o) = M.getMem (sl V.sp 0x538 + BitVec.ofNat 64 o))
    (hc : M1.code = M.code) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp) (hr : RS r r1) :
    V.on CD2 D 0xf0 flushesDerefRust r1 M1 g lv := by
  have hfr := hO.fr
  obtain ⟨bK, bT, bS, bF, hB, ⟨h9, h8⟩, hKe, hF3, hSt, hF⟩ := hC
  have hbs : ∀ b ∈ bK ++ bT ++ bS ++ bF, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hsw := sw_within (lo := 0xf0) (hi := 0x120) (a := 0) (n := 0) hO (os := os25) (by decide)
  have hK : KpO V lv 0xf0 0x30 M M1 := by
    refine ⟨fun o ho hw => sw_out hO hf ho fun h => by
      simp only [os25, List.mem_cons, List.not_mem_nil, or_false] at h; omega, fun c hc a ha => hf a fun hs => ?_⟩
    have := hsw a hs
    have := blk_heap hO hB.heap.1 hc
    simp only [Hole.Mem, Hole.stop] at ha
    omega
  obtain ⟨r8, r9, -, r19, -, r21, -⟩ := id hr
  exact ⟨bK, bT, bS, bF, base_keepW hO hB hf (fun x hx => by have := hsw x hx; omega) hc h2,
    ⟨r9.trans h9, r8.trans h8⟩, hK.kept (by decide) hKe (fun b hb => hbs b (by simp [hb])) r21 r19,
    hK.fin3 (by decide) hF3 (fun b hb => hbs b (by simp [hb])),
    storeAt_keep hSt hK (by decide) (fun b hb => hbs b (by simp [hb])) hr,
    flushesAtH_move hF hmv fun y ⟨c, hc, hm⟩ => hK.2 c (hbs c (by simp [hc])) y hm⟩

set_option rv_sym.heap true in
/-- **Labels 2188 to 2199**: the flushes moved from `sp + 0x538` to `sp + 0xf0`, to `CD2` there. -/
theorem mv25 (hO : Ok V L need) {D : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : V.on CD2 D 0x538 flushesDerefRust r M g lv) (k : From V (V.on CD2 D 0xf0 flushesDerefRust) 4400) :
    At V 4376 r M := by
  obtain ⟨_, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hfr := hO.fr
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  unfold At
  rv_introT h2
  rv_symTH hp stop [4400]
  refine k _ _ _ _ (fin25 hO hC ?_ ?_ ?_ (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 ..,
      Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩)
  · fw_tac
  · intro o ho h8
    obtain rfl | rfl | rfl | rfl | rfl | rfl : o = 0 ∨ o = 8 ∨ o = 16 ∨ o = 24 ∨ o = 32 ∨ o = 40 := by omega
    all_goals simp (config := { decide := true }) (disch := decide) only [sl, BitVec.add_assoc,
      BitVec.reduceAdd, getMem_sl_ne, MachineState.getMem_setMem_eq]
  · simp only [MachineState.code_setMem]

end T25

open T25 in
theorem gT25 : GT25 cT25 := by
  intro V L need hO D hS hk r M g lv hC
  have hO' := hO.toOk
  have eD : D + prodP + memoryColsP dF1.push.length dF1.pull.length (prodRust DerefCol.fp DerefCol.o1 0)
      DerefCol.cntPtr [DerefCol.ptr] + prodP + memoryP dF2.push.length dF2.pull.length
      (prodRust DerefCol.ptr DerefCol.o2 0) DerefCol.cntTarget dStore + prodP + memoryColsP dF3.push.length
      dF3.pull.length (prodRust DerefCol.fp DerefCol.o3 0) DerefCol.cntLocal DerefCol.v3 = D + cT25 := by
    unfold cT25; omega
  refine seg0 hO' (by unfold cT25; omega) hS hC fun r M g lv h => ?_
  refine seg1 hO (by unfold cT25; omega) hS h fun r M g lv h => ?_
  refine seg2 hO' (by unfold cT25; omega) hS h fun r M g lv h => ?_
  refine seg3 hO (by unfold cT25; omega) hS h fun r M g lv h => ?_
  refine seg4 hO' (by unfold cT25; omega) hS h fun r M g lv h => ?_
  refine seg5 hO (by unfold cT25; omega) hS h fun r M g lv h => ?_
  refine mv25 hO' h ?_
  rw [eD]
  exact hk

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT25
