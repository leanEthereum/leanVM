/-
  Rv64mcFaithful.ProofF.Layout.Frame.CallL2

  **Calls of wave L2's `Flushes` methods, for any frame** (`Tables/CallSD.lean`, `CallBC.lean`, `CallMem.lean` over
  `BaseG`): `state_derived`, `bytecode`, `memory_cols` and `memory` on a `Flushes` at a scratch slot, its blocks among
  `BaseG`'s, owned by the call as its two buffers; the moved arguments' blocks the call's too, the borrowed ones among
  the others. The continuation gets `BaseG` at the bound raised by the call's peak, with the owned blocks replaced by
  the new `Flushes`' blocks, the new `Flushes` at its slot, the callee-saved registers, and `KpO` for the other
  blocks; the callee's `HeapStop` is the part's `Stops`. Each takes the callee's contract and its stack need.

  ## Main results

  * `stateDerived_call`, `bytecode_call`, `memoryCols_call`, `memory_call`
-/

import Rv64mcFaithful.ProofF.Layout.Frame.Call
import Rv64mcFaithful.ProofF.Layout.Flushes.Lemmas

namespace Rv64mc.ProofF.Layout.Frame

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl)

variable {Λ : Lay} {V : Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg}

/-- **A `state_derived(&mut sp[o], sp[o1], sp[o2])` call**: the `Flushes` `f` at the slot `sp + o` owning `bF`, the
moved `npc` at `sp + o1` owning `nb` and `nfp` at `sp + o2` owning `fb`, `Base`'s blocks `Bo ++ bF ++ nb ++ fb` up to
order. The continuation at `pc + 1` gets `Base` at `D + stateDerivedP …` over `Bo ++ bs`, the new `Flushes`
`FlushesRust.stateDerived f 0 1 npc nfp` at `sp + o` owning `bs`, the callee-saved registers and `KpO` for `Bo`; the
callee's `HeapStop` is the part's `Stops` at any `P ≥ D + stateDerivedP …`. -/
theorem stateDerived_call (hC : Ctx Λ V need fd) {fi nC : Nat} (hCC : StateDerivedC V.env V.p fi nC) 
    (hn : Λ.fs + nC ≤ need) {f : Flushes} {npc nfp : Form} {D P : Nat}
    (hP : D + stateDerivedP f.push.length f.pull.length ≤ P) (hS : Stops V P)
    {B Bo bF nb fb : List Hole} {r : Reg → Word} {M : MachineState} {gh : LHeap} {lv : List Hole}
    (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r M gh lv) (hBp : B.Perm (Bo ++ bF ++ nb ++ fb)) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : fd.body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some fi) {o o1 o2 : Nat} (ho1 : Λ.lo ≤ o)
    (ho2 : o + 48 ≤ Λ.hi) (ho8 : o % 8 = 0) (hn2 : o1 + 24 ≤ Λ.fs) (hn8 : o1 % 8 = 0) (hf2 : o2 + 24 ≤ Λ.fs)
    (hf8 : o2 % 8 = 0) (h10 : r .x10 = sl V.sp o) (h11 : r .x11 = sl V.sp o1) (h12 : r .x12 = sl V.sp o2)
    (hF : FlushesAtH M (sl V.sp o) f bF) (hN : FormAtH M (sl V.sp o1) npc nb)
    (hFp : FormAtH M (sl V.sp o2) nfp fb)
    (hk : ∀ r' M' g' lv' bs, BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ
        (D + stateDerivedP f.push.length f.pull.length) (Bo ++ bs) r' M' g' lv' →
      FlushesAtH M' (sl V.sp o) (FlushesRust.stateDerived f 0 1 npc nfp) bs → AbiRegs V.sp r r' →
      KpO Λ V Bo o 48 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  have hfr := hC.fr
  have hal := hC.al
  have h16 := hC.fs16
  have hh := hC.hifs
  have h2 := hB.hsp
  have hA := hB.heap.1
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = sl V.sp o := (Concat.upd_ne (by decide)).trans h10
  have u11 : updReg r .x1 rv .x11 = sl V.sp o1 := (Concat.upd_ne (by decide)).trans h11
  have u12 : updReg r .x1 rv .x12 = sl V.sp o2 := (Concat.upd_ne (by decide)).trans h12
  have e10 := sl_toNat hC (o := o) (by omega)
  have e11 := sl_toNat hC (o := o1) (by omega)
  have e12 := sl_toNat hC (o := o2) (by omega)
  -- the blocks: `Bo`, the `Flushes`' buffers `own` and kept elements `ebs`, `npc`'s and `nfp`'s
  set own := flushesBufs M (sl V.sp o).toNat with hown
  have hnd0 : (Bo ++ bF ++ nb ++ fb).Nodup := (hBp.nodup_iff).1 (List.nodup_append.1
    ((hB.heap.2.1.nodup_iff).1 (canon_nodup hA.1.2.2.1))).1
  have hlvB : ∀ b ∈ B, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hBF : ∀ b ∈ bF, b ∈ B := fun b hb => hBp.symm.subset (by simp [hb])
  have hHdr : ∀ a n, a + n ≤ Λ.fs → a % 8 = 0 → HdrH lv own V.sp (V.sp.toNat + a) n := fun a n h1 h2' =>
    ⟨by omega, .inl ⟨by omega, by omega⟩⟩
  obtain ⟨ebs, hArg, hpF⟩ := flushesArgH_of (live := lv) (own := own) (sp := V.sp)
    (by rw [e10]; exact hHdr o 48 (by omega) ho8) hF
    (List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1 hnd0).1).1).2.1
    (fun b hb => hlvB b (hBF b hb)) (fun _ _ ho => ho)
    (fun b hb => by
      have := blk_heap hC hA (hlvB b (hBF b hb)); rw [e10]; exact .inr (by simp only [Hole.stop]; omega))
  have hBp' : B.Perm ((Bo ++ ebs ++ nb ++ fb) ++ own) := hBp.trans (by
    rw [hown]; refine List.perm_iff_count.2 fun a => ?_
    have := (List.perm_iff_count.1 hpF) a
    simp only [List.count_append] at this ⊢; omega)
  have hnd : ((Bo ++ ebs ++ nb ++ fb) ++ own ++ V.live).Nodup :=
    ((hB.heap.2.1.trans (hBp'.append_right _)).nodup_iff).1 (canon_nodup hA.1.2.2.1)
  have hnd1 := (List.nodup_append.1 hnd).1
  have hlv : ∀ b ∈ (Bo ++ ebs ++ nb ++ fb) ++ own, b ∈ lv := fun b hb => hlvB b (hBp'.symm.subset hb)
  have hdis : ∀ b ∈ Bo ++ ebs ++ nb ++ fb, b ∉ own := fun b hb ho =>
    (List.nodup_append.1 hnd1).2.2 b hb b ho rfl
  have hkept : ∀ bs, (∀ b ∈ bs, b ∈ Bo ++ ebs ++ nb ++ fb) →
      KeptB lv own (updReg r .x1 rv .x10).toNat bs := fun bs hs b hb => by
    have hl := hlv b (List.mem_append_left _ (hs b hb))
    have := blk_heap hC hA hl
    refine ⟨hl, hdis b (hs b hb), ?_⟩
    rw [u10, e10]; exact .inr (by simp only [Hole.stop]; omega)
  have hOut : ∀ a : Word, FlushesOut (updReg r .x1 rv) M a →
      V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + 48 := fun a ha => by
    unfold FlushesOut at ha; rw [u10, e10] at ha; simp only [GenF.Layouts.Flushes.byteSize] at ha; omega
  unfold At
  refine ContractTH.call (hCC f npc nfp ebs nb fb) (live := lv) (own := own) (τ := V.τ + D)
    hC.hp hi hc (by rw [h2]; omega) hB.static (by rw [h2]; omega)
    (by rw [h2]; exact hC.winSp hB.code) hA
    (fun b hb => hlv b (List.mem_append_right _ hb)) hB.heap.2.2.2
    ⟨by rw [u10], (List.nodup_append.1 hnd1).2.1, by rw [u2, u10]; exact hArg,
      by rw [u2, u11, e11]; exact hHdr o1 _ (by simp only [GenF.Layouts.Form.byteSize]; omega) hn8,
      by rw [u11]; exact hN, hkept nb fun b hb => by simp [hb],
      by rw [u2, u12, e12]; exact hHdr o2 _ (by simp only [GenF.Layouts.Form.byteSize]; omega) hf8,
      by rw [u12]; exact hFp, hkept fb fun b hb => by simp [hb]⟩ ?_ ?_
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; omega)⟩
  · rintro r' m' g' live' hA' hrel ⟨bufs, bs, hF', hbs, hperm, hfresh⟩ habi hfr' hst' hcode'
    simp only [u10] at hF'
    rw [h2] at habi
    obtain ⟨hB', hK⟩ := base_callO hC (base_perm hB hBp') u2 hOut ho1 ho2 hA' hrel hperm hfresh hfr' hst'
      hcode' habi.1 (hC.kr r r' (Concat.abiRegs_upd habi) hB.kr)
    refine hk r' m' g' live' bs (base_perm hB' ?_) hF' (Concat.abiRegs_upd habi)
      ⟨hK.1, fun c hc => hK.2 c (by simp [hc])⟩
    refine List.perm_iff_count.2 fun a => ?_
    have := (List.perm_iff_count.1 hbs) a
    simp only [List.count_append] at this ⊢; omega



/-- **A `bytecode(&mut sp[o], cnt, opc, sp[ov])` call**: the `Flushes` `f` at the slot `sp + o` owning `bF`, the
moved operands `ops` (a `Vec<Form>` whose header is at `sp + ov`) owning `obs`, `Base`'s blocks `Bo ++ bF ++ obs` up
to order; the count `cnt` in `a1`, the opcode `opc` in `a2`. The continuation at `pc + 1` gets `Base` at
`D + bytecodeP …` over `Bo ++ bs`, the new `Flushes` `FlushesRust.bytecode f 0 cnt opc ops` at `sp + o` owning `bs`,
the callee-saved registers and `KpO` for `Bo`; the callee's `HeapStop` is the part's `Stops` at any
`P ≥ D + bytecodeP …`. -/
theorem bytecode_call (hC : Ctx Λ V need fd) {fi nC : Nat} (hCC : BytecodeFC V.env V.p fi nC) 
    (hn : Λ.fs + nC ≤ need) {f : Flushes} {ops : List Form} {cnt opc D P : Nat}
    (hP : D + bytecodeP f.push.length f.pull.length cnt opc ops ≤ P) (hS : Stops V P)
    {B Bo bF obs : List Hole} {r : Reg → Word} {M : MachineState} {gh : LHeap} {lv : List Hole}
    (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r M gh lv) (hBp : B.Perm (Bo ++ bF ++ obs)) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : fd.body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some fi) {o ov : Nat} (ho1 : Λ.lo ≤ o) (ho2 : o + 48 ≤ Λ.hi)
    (ho8 : o % 8 = 0) (hv2 : ov + 24 ≤ Λ.fs) (hv8 : ov % 8 = 0)
    (h10 : r .x10 = sl V.sp o) (h11 : (r .x11).toNat = cnt) (h12 : (r .x12).toNat = opc)
    (h13 : r .x13 = sl V.sp ov) (hF : FlushesAtH M (sl V.sp o) f bF) (hV : FormsAtH M (sl V.sp ov) ops obs)
    (hk : ∀ r' M' g' lv' bs, BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ
        (D + bytecodeP f.push.length f.pull.length cnt opc ops) (Bo ++ bs) r' M' g' lv' →
      FlushesAtH M' (sl V.sp o) (FlushesRust.bytecode f 0 cnt opc ops) bs → AbiRegs V.sp r r' →
      KpO Λ V Bo o 48 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  have hfr := hC.fr
  have hal := hC.al
  have h16 := hC.fs16
  have hh := hC.hifs
  have h2 := hB.hsp
  have hA := hB.heap.1
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = sl V.sp o := (Concat.upd_ne (by decide)).trans h10
  have u11 : (updReg r .x1 rv .x11).toNat = cnt := by rw [Concat.upd_ne (by decide)]; exact h11
  have u12 : (updReg r .x1 rv .x12).toNat = opc := by rw [Concat.upd_ne (by decide)]; exact h12
  have u13 : updReg r .x1 rv .x13 = sl V.sp ov := (Concat.upd_ne (by decide)).trans h13
  have e10 := sl_toNat hC (o := o) (by omega)
  have e13 := sl_toNat hC (o := ov) (by omega)
  -- the blocks: `Bo`, the `Flushes`' buffers and kept elements `ebs`, the operands'
  set own := flushesBufs M (sl V.sp o).toNat ++ obs with hown
  have hnd0 : (Bo ++ bF ++ obs).Nodup := (hBp.nodup_iff).1 (List.nodup_append.1
    ((hB.heap.2.1.nodup_iff).1 (canon_nodup hA.1.2.2.1))).1
  have hlvB : ∀ b ∈ B, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hBF : ∀ b ∈ bF, b ∈ B := fun b hb => hBp.symm.subset (by simp [hb])
  have hFO : ∀ b ∈ bF, b ∉ obs := fun b hb hc' =>
    (List.nodup_append.1 hnd0).2.2 b (List.mem_append_right _ hb) b hc' rfl
  have hHdr : ∀ a n, a + n ≤ Λ.fs → a % 8 = 0 → HdrH lv own V.sp (V.sp.toNat + a) n := fun a n h1 h2' =>
    ⟨by omega, .inl ⟨by omega, by omega⟩⟩
  obtain ⟨ebs, hArg, hpF⟩ := flushesArgH_of (live := lv) (own := own) (sp := V.sp)
    (by rw [e10]; exact hHdr o 48 (by omega) ho8) hF (List.nodup_append.1 (List.nodup_append.1 hnd0).1).2.1
    (fun b hb => hlvB b (hBF b hb))
    (fun b hb ho => by
      rcases List.mem_append.1 ho with h | h
      · exact h
      · exact absurd h (hFO b hb))
    (fun b hb => by
      have := blk_heap hC hA (hlvB b (hBF b hb)); rw [e10]; exact .inr (by simp only [Hole.stop]; omega))
  have hBp' : B.Perm ((Bo ++ ebs) ++ own) := hBp.trans (by
    rw [hown]; refine List.perm_iff_count.2 fun a => ?_
    have := (List.perm_iff_count.1 hpF) a
    simp only [List.count_append] at this ⊢; omega)
  have hnd : ((Bo ++ ebs) ++ own ++ V.live).Nodup :=
    ((hB.heap.2.1.trans (hBp'.append_right _)).nodup_iff).1 (canon_nodup hA.1.2.2.1)
  have hnd1 := (List.nodup_append.1 hnd).1
  have hlv : ∀ b ∈ (Bo ++ ebs) ++ own, b ∈ lv := fun b hb => hlvB b (hBp'.symm.subset hb)
  have hOut : ∀ a : Word, FlushesOut (updReg r .x1 rv) M a →
      V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + 48 := fun a ha => by
    unfold FlushesOut at ha; rw [u10, e10] at ha; simp only [GenF.Layouts.Flushes.byteSize] at ha; omega
  unfold At
  refine ContractTH.call (hCC f ops ebs obs) (live := lv) (own := own) (τ := V.τ + D)
    hC.hp hi hc (by rw [h2]; omega) hB.static (by rw [h2]; omega)
    (by rw [h2]; exact hC.winSp hB.code) hA
    (fun b hb => hlv b (List.mem_append_right _ hb)) hB.heap.2.2.2
    ⟨by rw [u10], (List.nodup_append.1 hnd1).2.1, by rw [u2, u10]; exact hArg,
      by rw [u2, u13, e13]; exact hHdr ov _ (by simp only [GenF.Layouts.Vec.byteSize]; omega) hv8,
      by rw [u13]; exact hV⟩ ?_ ?_
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; simp only [u11, u12]; omega)⟩
  · rintro r' m' g' live' hA' hrel ⟨bufs, bs, hF', hbs, hperm, hfresh⟩ habi hfr' hst' hcode'
    simp only [u10, u11, u12] at hF'
    rw [h2] at habi
    have hrel' : PostRel lv own (V.τ + D) (bytecodeP f.push.length f.pull.length cnt opc ops) live' :=
      ⟨hrel.1, fun b hb hn' => by have := hrel.2 b hb hn'; simp only [u11, u12] at this; omega⟩
    obtain ⟨hB', hK⟩ := base_callO hC (base_perm hB hBp') u2 hOut ho1 ho2 hA' hrel' hperm hfresh hfr' hst'
      hcode' habi.1 (hC.kr r r' (Concat.abiRegs_upd habi) hB.kr)
    refine hk r' m' g' live' bs (base_perm hB' ?_) hF' (Concat.abiRegs_upd habi)
      (hK.mono fun b hb => List.mem_append_left _ hb)
    refine List.perm_iff_count.2 fun a => ?_
    have := (List.perm_iff_count.1 hbs) a
    simp only [List.count_append] at this ⊢; omega



/-- **A `memory_cols(&mut sp[o], sp[oa], cnt, cols)` call**: the `Flushes` `f` at the slot `sp + o` owning `bF`, the
moved `address` at `sp + oa` owning `abs`, `Base`'s blocks `Bo ++ bF ++ abs` up to order; the count `cnt` in `a2`;
the columns `cols` (at least one) as the static slice `a3`, `a4`. The continuation at `pc + 1` gets `Base` at
`D + memoryColsP …` over `Bo ++ bs`, the new `Flushes` `FlushesRust.memoryCols f address cnt (cols.map toNat)` at
`sp + o` owning `bs`, the callee-saved registers and `KpO` for `Bo`; the callee's `HeapStop` is the part's `Stops`
at any `P ≥ D + memoryColsP …`. -/
theorem memoryCols_call (hC : Ctx Λ V need fd) {fi nC : Nat} (hCC : MemoryColsC V.env V.p fi nC) 
    (hn : Λ.fs + nC ≤ need) {f : Flushes} {address : Form} {cols : List Word} {cnt D P : Nat}
    (hP : D + memoryColsP f.push.length f.pull.length address cnt (cols.map BitVec.toNat) ≤ P) (hS : Stops V P)
    {B Bo bF abs : List Hole} {r : Reg → Word} {M : MachineState} {gh : LHeap} {lv : List Hole}
    (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r M gh lv) (hBp : B.Perm (Bo ++ bF ++ abs)) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : fd.body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some fi) {o oa : Nat} (ho1 : Λ.lo ≤ o) (ho2 : o + 48 ≤ Λ.hi)
    (ho8 : o % 8 = 0) (ha2 : oa + 24 ≤ Λ.fs) (ha8 : oa % 8 = 0)
    (h10 : r .x10 = sl V.sp o) (h11 : r .x11 = sl V.sp oa) (h12 : (r .x12).toNat = cnt)
    (h13 : DataWords V.env (r .x13) cols) (h14 : r .x14 = BitVec.ofNat 64 cols.length) (hl1 : 1 ≤ cols.length)
    (hl2 : cols.length < 2 ^ 64)
    (hF : FlushesAtH M (sl V.sp o) f bF) (hA : FormAtH M (sl V.sp oa) address abs)
    (hk : ∀ r' M' g' lv' bs, BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ
        (D + memoryColsP f.push.length f.pull.length address cnt (cols.map BitVec.toNat)) (Bo ++ bs) r' M' g' lv' →
      FlushesAtH M' (sl V.sp o) (FlushesRust.memoryCols f address cnt (cols.map BitVec.toNat)) bs →
      AbiRegs V.sp r r' → KpO Λ V Bo o 48 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  have hfr := hC.fr
  have hal := hC.al
  have h16 := hC.fs16
  have hh := hC.hifs
  have h2 := hB.hsp
  have hAl := hB.heap.1
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = sl V.sp o := (Concat.upd_ne (by decide)).trans h10
  have u11 : updReg r .x1 rv .x11 = sl V.sp oa := (Concat.upd_ne (by decide)).trans h11
  have u12 : (updReg r .x1 rv .x12).toNat = cnt := by rw [Concat.upd_ne (by decide)]; exact h12
  have u13 : updReg r .x1 rv .x13 = r .x13 := Concat.upd_ne (by decide)
  have u14 : updReg r .x1 rv .x14 = BitVec.ofNat 64 cols.length := (Concat.upd_ne (by decide)).trans h14
  have e10 := sl_toNat hC (o := o) (by omega)
  have e11 := sl_toNat hC (o := oa) (by omega)
  -- the blocks: `Bo`, the `Flushes`' buffers and kept elements `ebs`, `address`'
  set own := flushesBufs M (sl V.sp o).toNat ++ abs with hown
  have hnd0 : (Bo ++ bF ++ abs).Nodup := (hBp.nodup_iff).1 (List.nodup_append.1
    ((hB.heap.2.1.nodup_iff).1 (canon_nodup hAl.1.2.2.1))).1
  have hlvB : ∀ b ∈ B, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hBF : ∀ b ∈ bF, b ∈ B := fun b hb => hBp.symm.subset (by simp [hb])
  have hFC : ∀ b ∈ bF, b ∉ abs := fun b hb hc' =>
    (List.nodup_append.1 hnd0).2.2 b (List.mem_append_right _ hb) b hc' rfl
  have hHdr : ∀ a n, a + n ≤ Λ.fs → a % 8 = 0 → HdrH lv own V.sp (V.sp.toNat + a) n := fun a n h1 h2' =>
    ⟨by omega, .inl ⟨by omega, by omega⟩⟩
  obtain ⟨ebs, hArg, hpF⟩ := flushesArgH_of (live := lv) (own := own) (sp := V.sp)
    (by rw [e10]; exact hHdr o 48 (by omega) ho8) hF (List.nodup_append.1 (List.nodup_append.1 hnd0).1).2.1
    (fun b hb => hlvB b (hBF b hb))
    (fun b hb ho => by
      rcases List.mem_append.1 ho with h | h
      · exact h
      · exact absurd h (hFC b hb))
    (fun b hb => by
      have := blk_heap hC hAl (hlvB b (hBF b hb)); rw [e10]; exact .inr (by simp only [Hole.stop]; omega))
  have hBp' : B.Perm ((Bo ++ ebs) ++ own) := hBp.trans (by
    rw [hown]; refine List.perm_iff_count.2 fun a => ?_
    have := (List.perm_iff_count.1 hpF) a
    simp only [List.count_append] at this ⊢; omega)
  have hnd : ((Bo ++ ebs) ++ own ++ V.live).Nodup :=
    ((hB.heap.2.1.trans (hBp'.append_right _)).nodup_iff).1 (canon_nodup hAl.1.2.2.1)
  have hnd1 := (List.nodup_append.1 hnd).1
  have hlv : ∀ b ∈ (Bo ++ ebs) ++ own, b ∈ lv := fun b hb => hlvB b (hBp'.symm.subset hb)
  have hOut : ∀ a : Word, FlushesOut (updReg r .x1 rv) M a →
      V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + 48 := fun a ha => by
    unfold FlushesOut at ha; rw [u10, e10] at ha; simp only [GenF.Layouts.Flushes.byteSize] at ha; omega
  unfold At
  refine ContractTH.call (hCC f address cols ebs abs) (live := lv) (own := own) (τ := V.τ + D)
    hC.hp hi hc (by rw [h2]; omega) hB.static (by rw [h2]; omega)
    (by rw [h2]; exact hC.winSp hB.code) hAl
    (fun b hb => hlv b (List.mem_append_right _ hb)) hB.heap.2.2.2
    ⟨by rw [u10], (List.nodup_append.1 hnd1).2.1, by rw [u2, u10]; exact hArg,
      by rw [u2, u11, e11]; exact hHdr oa _ (by simp only [GenF.Layouts.Form.byteSize]; omega) ha8,
      by rw [u11]; exact hA, hl1, hl2, u14, by rw [u13]; exact h13⟩ ?_ ?_
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; simp only [u12]; omega)⟩
  · rintro r' m' g' live' hA' hrel ⟨bufs, bs, hF', hbs, hperm, hfresh⟩ habi hfr' hst' hcode'
    simp only [u10, u12] at hF'
    rw [h2] at habi
    have hrel' : PostRel lv own (V.τ + D)
        (memoryColsP f.push.length f.pull.length address cnt (cols.map BitVec.toNat)) live' :=
      ⟨hrel.1, fun b hb hn' => by have := hrel.2 b hb hn'; simp only [u12] at this; omega⟩
    obtain ⟨hB', hK⟩ := base_callO hC (base_perm hB hBp') u2 hOut ho1 ho2 hA' hrel' hperm hfresh hfr' hst'
      hcode' habi.1 (hC.kr r r' (Concat.abiRegs_upd habi) hB.kr)
    refine hk r' m' g' live' bs (base_perm hB' ?_) hF' (Concat.abiRegs_upd habi)
      (hK.mono fun b hb => List.mem_append_left _ hb)
    refine List.perm_iff_count.2 fun a => ?_
    have := (List.perm_iff_count.1 hbs) a
    simp only [List.count_append] at this ⊢; omega

/-- **A `memory(&mut sp[o], sp[oa], cnt, &sp[ov])` call**: the `Flushes` `f` at the slot `sp + o` owning `bF`, the
moved `address` at `sp + oa` owning `abs`, `Base`'s blocks `Bo ++ bF ++ abs` up to order; the count `cnt` in `a2`;
the borrowed `values` (two `Form`s) at `sp + ov`, their blocks among `Bo`. The continuation at `pc + 1` gets `Base` at
`D + memoryP …` over `Bo ++ bs`, the new `Flushes` `FlushesRust.memory f address cnt values` at `sp + o` owning
`bs`, the callee-saved registers and `KpO` for `Bo`; the callee's `HeapStop` is the part's `Stops` at any
`P ≥ D + memoryP …`. -/
theorem memory_call (hC : Ctx Λ V need fd) {fi nC : Nat} (hCC : MemoryC V.env V.p fi nC) 
    (hn : Λ.fs + nC ≤ need) {f : Flushes} {address : Form} {values : List Form} {cnt D P : Nat}
    (hP : D + memoryP f.push.length f.pull.length address cnt values ≤ P) (hS : Stops V P)
    {B Bo bF abs vbs : List Hole} {r : Reg → Word} {M : MachineState} {gh : LHeap} {lv : List Hole}
    (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r M gh lv) (hBp : B.Perm (Bo ++ bF ++ abs)) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : fd.body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some fi) {o oa ov : Nat} (ho1 : Λ.lo ≤ o) (ho2 : o + 48 ≤ Λ.hi)
    (ho8 : o % 8 = 0) (ha2 : oa + 24 ≤ Λ.fs) (ha8 : oa % 8 = 0) (hv2 : ov + 48 ≤ Λ.fs) (hv8 : ov % 8 = 0)
    (h10 : r .x10 = sl V.sp o) (h11 : r .x11 = sl V.sp oa) (h12 : (r .x12).toNat = cnt)
    (h13 : r .x13 = sl V.sp ov)
    (hF : FlushesAtH M (sl V.sp o) f bF) (hA : FormAtH M (sl V.sp oa) address abs) (hvl : values.length = 2)
    (hV : FormSliceAtH M (sl V.sp ov) values vbs) (hvb : ∀ b ∈ vbs, b ∈ Bo)
    (hk : ∀ r' M' g' lv' bs, BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ
        (D + memoryP f.push.length f.pull.length address cnt values) (Bo ++ bs) r' M' g' lv' →
      FlushesAtH M' (sl V.sp o) (FlushesRust.memory f address cnt values) bs →
      AbiRegs V.sp r r' → KpO Λ V Bo o 48 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  have hfr := hC.fr
  have hal := hC.al
  have h16 := hC.fs16
  have hh := hC.hifs
  have h2 := hB.hsp
  have hAl := hB.heap.1
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = sl V.sp o := (Concat.upd_ne (by decide)).trans h10
  have u11 : updReg r .x1 rv .x11 = sl V.sp oa := (Concat.upd_ne (by decide)).trans h11
  have u12 : (updReg r .x1 rv .x12).toNat = cnt := by rw [Concat.upd_ne (by decide)]; exact h12
  have u13 : updReg r .x1 rv .x13 = sl V.sp ov := (Concat.upd_ne (by decide)).trans h13
  have e10 := sl_toNat hC (o := o) (by omega)
  have e11 := sl_toNat hC (o := oa) (by omega)
  have e13 := sl_toNat hC (o := ov) (by omega)
  -- the blocks: `Bo`, the `Flushes`' buffers and kept elements `ebs`, `address`'
  set own := flushesBufs M (sl V.sp o).toNat ++ abs with hown
  have hnd0 : (Bo ++ bF ++ abs).Nodup := (hBp.nodup_iff).1 (List.nodup_append.1
    ((hB.heap.2.1.nodup_iff).1 (canon_nodup hAl.1.2.2.1))).1
  have hlvB : ∀ b ∈ B, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hBF : ∀ b ∈ bF, b ∈ B := fun b hb => hBp.symm.subset (by simp [hb])
  have hFC : ∀ b ∈ bF, b ∉ abs := fun b hb hc' =>
    (List.nodup_append.1 hnd0).2.2 b (List.mem_append_right _ hb) b hc' rfl
  have hHdr : ∀ a n, a + n ≤ Λ.fs → a % 8 = 0 → HdrH lv own V.sp (V.sp.toNat + a) n := fun a n h1 h2' =>
    ⟨by omega, .inl ⟨by omega, by omega⟩⟩
  obtain ⟨ebs, hArg, hpF⟩ := flushesArgH_of (live := lv) (own := own) (sp := V.sp)
    (by rw [e10]; exact hHdr o 48 (by omega) ho8) hF (List.nodup_append.1 (List.nodup_append.1 hnd0).1).2.1
    (fun b hb => hlvB b (hBF b hb))
    (fun b hb ho => by
      rcases List.mem_append.1 ho with h | h
      · exact h
      · exact absurd h (hFC b hb))
    (fun b hb => by
      have := blk_heap hC hAl (hlvB b (hBF b hb)); rw [e10]; exact .inr (by simp only [Hole.stop]; omega))
  have hBp' : B.Perm ((Bo ++ ebs) ++ own) := hBp.trans (by
    rw [hown]; refine List.perm_iff_count.2 fun a => ?_
    have := (List.perm_iff_count.1 hpF) a
    simp only [List.count_append] at this ⊢; omega)
  have hnd : ((Bo ++ ebs) ++ own ++ V.live).Nodup :=
    ((hB.heap.2.1.trans (hBp'.append_right _)).nodup_iff).1 (canon_nodup hAl.1.2.2.1)
  have hnd1 := (List.nodup_append.1 hnd).1
  have hlv : ∀ b ∈ (Bo ++ ebs) ++ own, b ∈ lv := fun b hb => hlvB b (hBp'.symm.subset hb)
  have hdis : ∀ b ∈ Bo ++ ebs, b ∉ own := fun b hb ho => (List.nodup_append.1 hnd1).2.2 b hb b ho rfl
  have hOut : ∀ a : Word, FlushesOut (updReg r .x1 rv) M a →
      V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + 48 := fun a ha => by
    unfold FlushesOut at ha; rw [u10, e10] at ha; simp only [GenF.Layouts.Flushes.byteSize] at ha; omega
  unfold At
  refine ContractTH.call (hCC f address values ebs abs vbs) (live := lv) (own := own) (τ := V.τ + D)
    hC.hp hi hc (by rw [h2]; omega) hB.static (by rw [h2]; omega)
    (by rw [h2]; exact hC.winSp hB.code) hAl
    (fun b hb => hlv b (List.mem_append_right _ hb)) hB.heap.2.2.2
    ⟨by rw [u10], (List.nodup_append.1 hnd1).2.1, by rw [u2, u10]; exact hArg,
      by rw [u2, u11, e11]; exact hHdr oa _ (by simp only [GenF.Layouts.Form.byteSize]; omega) ha8,
      by rw [u11]; exact hA, hvl,
      by rw [u2, u13, e13]; exact hHdr ov _ (by simp only [GenF.Layouts.Form.byteSize]; omega) hv8,
      by rw [u13]; exact hV,
      fun b hb => ⟨hlv b (List.mem_append_left _ (List.mem_append_left _ (hvb b hb))),
        hdis b (List.mem_append_left _ (hvb b hb))⟩⟩ ?_ ?_
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; simp only [u12]; omega)⟩
  · rintro r' m' g' live' hA' hrel ⟨bufs, bs, hF', hbs, hperm, hfresh⟩ habi hfr' hst' hcode'
    simp only [u10, u12] at hF'
    rw [h2] at habi
    have hrel' : PostRel lv own (V.τ + D) (memoryP f.push.length f.pull.length address cnt values) live' :=
      ⟨hrel.1, fun b hb hn' => by have := hrel.2 b hb hn'; simp only [u12] at this; omega⟩
    obtain ⟨hB', hK⟩ := base_callO hC (base_perm hB hBp') u2 hOut ho1 ho2 hA' hrel' hperm hfresh hfr' hst'
      hcode' habi.1 (hC.kr r r' (Concat.abiRegs_upd habi) hB.kr)
    refine hk r' m' g' live' bs (base_perm hB' ?_) hF' (Concat.abiRegs_upd habi)
      (hK.mono fun b hb => List.mem_append_left _ hb)
    refine List.perm_iff_count.2 fun a => ?_
    have := (List.perm_iff_count.1 hbs) a
    simp only [List.count_append] at this ⊢; omega

end Rv64mc.ProofF.Layout.Frame

/-- info: 'Rv64mc.ProofF.Layout.Frame.stateDerived_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Frame.stateDerived_call

/-- info: 'Rv64mc.ProofF.Layout.Frame.bytecode_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Frame.bytecode_call

/-- info: 'Rv64mc.ProofF.Layout.Frame.memoryCols_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Frame.memoryCols_call

/-- info: 'Rv64mc.ProofF.Layout.Frame.memory_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Frame.memory_call
