/-
  Rv64mcFaithful.ProofF.Layout.Tables.CallMem

  **Calls of `Flushes::memory_cols` and `Flushes::memory` inside `tables`** (`MemoryColsC`, `MemoryC`, wave L2's
  contracts in `OkP`'s `l2.memoryCols` and `l2.memory`): the `&mut Flushes` at a frame slot, its blocks among
  `Base`'s, owned by the call as its two buffers; the moved `address` at a frame slot, its blocks the call's too;
  `memory_cols`' columns a constant slice of the image's static data, `memory`'s borrowed `values` (two `Form`s) at
  a frame slot, their blocks among the others. The continuation gets `Base` at the bound raised by the call's peak,
  with the `Flushes`' blocks and `address`' replaced by the new `Flushes`' blocks, the new `Flushes` at its slot, the
  callee-saved registers, and `KpO` for the other blocks; the callee's `HeapStop` is the part's `Stops`.

  ## Main results

  * `memoryCols_call`: the call of `memory_cols`, from `Base` to `Base` at `D + memoryColsP …`
  * `memory_call`: the call of `memory`, from `Base` to `Base` at `D + memoryP …`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.CallL2

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **A `memory_cols(&mut sp[o], sp[oa], cnt, cols)` call**: the `Flushes` `f` at the slot `sp + o` owning `bF`, the
moved `address` at `sp + oa` owning `abs`, `Base`'s blocks `Bo ++ bF ++ abs` up to order; the count `cnt` in `a2`;
the columns `cols` (at least one) as the static slice `a3`, `a4`. The continuation at `pc + 1` gets `Base` at
`D + memoryColsP …` over `Bo ++ bs`, the new `Flushes` `FlushesRust.memoryCols f address cnt (cols.map toNat)` at
`sp + o` owning `bs`, the callee-saved registers and `KpO` for `Bo`; the callee's `HeapStop` is the part's `Stops`
at any `P ≥ D + memoryColsP …`. -/
theorem memoryCols_call (hO : OkP V L need) {f : Flushes} {address : Form} {cols : List Word} {cnt D P : Nat}
    (hP : D + memoryColsP f.push.length f.pull.length address cnt (cols.map BitVec.toNat) ≤ P) (hS : Stops V P)
    {B Bo bF abs : List Hole} {r : Reg → Word} {M : MachineState} {gh : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M gh lv) (hBp : B.Perm (Bo ++ bF ++ abs)) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.memoryCols.idx) {o oa : Nat} (ho1 : 0x18 ≤ o) (ho2 : o + 48 ≤ 0x598)
    (ho8 : o % 8 = 0) (ha2 : oa + 24 ≤ 0x600) (ha8 : oa % 8 = 0)
    (h10 : r .x10 = sl V.sp o) (h11 : r .x11 = sl V.sp oa) (h12 : (r .x12).toNat = cnt)
    (h13 : DataWords V.env (r .x13) cols) (h14 : r .x14 = BitVec.ofNat 64 cols.length) (hl1 : 1 ≤ cols.length)
    (hl2 : cols.length < 2 ^ 64)
    (hF : FlushesAtH M (sl V.sp o) f bF) (hA : FormAtH M (sl V.sp oa) address abs)
    (hk : ∀ r' M' g' lv' bs, Base V.env V.sp V.R0 V.m0 V.live V.τ
        (D + memoryColsP f.push.length f.pull.length address cnt (cols.map BitVec.toNat)) (Bo ++ bs) r' M' g' lv' →
      FlushesAtH M' (sl V.sp o) (FlushesRust.memoryCols f address cnt (cols.map BitVec.toNat)) bs →
      AbiRegs V.sp r r' → KpO V Bo o 48 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hCC, hn⟩ := hO.l2.memoryCols
  have hO' := hO.toOk
  have hfr := hO'.fr
  have hal := hO'.fx.al
  have hstk := hO'.fx.stk
  rw [sp_add] at hal hstk
  have h2 := hB.hsp
  have hAl := hB.heap.1
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = sl V.sp o := (Concat.upd_ne (by decide)).trans h10
  have u11 : updReg r .x1 rv .x11 = sl V.sp oa := (Concat.upd_ne (by decide)).trans h11
  have u12 : (updReg r .x1 rv .x12).toNat = cnt := by rw [Concat.upd_ne (by decide)]; exact h12
  have u13 : updReg r .x1 rv .x13 = r .x13 := Concat.upd_ne (by decide)
  have u14 : updReg r .x1 rv .x14 = BitVec.ofNat 64 cols.length := (Concat.upd_ne (by decide)).trans h14
  have e10 := sl_toNat hO' (o := o) (by omega)
  have e11 := sl_toNat hO' (o := oa) (by omega)
  -- the blocks: `Bo`, the `Flushes`' buffers and kept elements `ebs`, `address`'
  set own := flushesBufs M (sl V.sp o).toNat ++ abs with hown
  have hnd0 : (Bo ++ bF ++ abs).Nodup := (hBp.nodup_iff).1 (List.nodup_append.1
    ((hB.heap.2.1.nodup_iff).1 (canon_nodup hAl.1.2.2.1))).1
  have hlvB : ∀ b ∈ B, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hBF : ∀ b ∈ bF, b ∈ B := fun b hb => hBp.symm.subset (by simp [hb])
  have hFC : ∀ b ∈ bF, b ∉ abs := fun b hb hc' =>
    (List.nodup_append.1 hnd0).2.2 b (List.mem_append_right _ hb) b hc' rfl
  have hHdr : ∀ a n, a + n ≤ 0x600 → a % 8 = 0 → HdrH lv own V.sp (V.sp.toNat + a) n := fun a n h1 h2' =>
    ⟨by omega, .inl ⟨by omega, by omega⟩⟩
  obtain ⟨ebs, hArg, hpF⟩ := flushesArgH_of (live := lv) (own := own) (sp := V.sp)
    (by rw [e10]; exact hHdr o 48 (by omega) ho8) hF (List.nodup_append.1 (List.nodup_append.1 hnd0).1).2.1
    (fun b hb => hlvB b (hBF b hb))
    (fun b hb ho => by
      rcases List.mem_append.1 ho with h | h
      · exact h
      · exact absurd h (hFC b hb))
    (fun b hb => by
      have := blk_heap hO' hAl (hlvB b (hBF b hb)); rw [e10]; exact .inr (by simp only [Hole.stop]; omega))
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
    hO'.fx.hp hi hc (by rw [h2]; omega) hB.static (by rw [h2]; omega)
    (by rw [h2]; exact (hO'.pre.2.after hB.code).callee (by omega)) hAl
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
    obtain ⟨hB', hK⟩ := base_callO hO' (base_perm hB hBp') u2 hOut ho1 ho2 hA' hrel' hperm hfresh hfr' hst'
      hcode' habi.1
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
theorem memory_call (hO : OkP V L need) {f : Flushes} {address : Form} {values : List Form} {cnt D P : Nat}
    (hP : D + memoryP f.push.length f.pull.length address cnt values ≤ P) (hS : Stops V P)
    {B Bo bF abs vbs : List Hole} {r : Reg → Word} {M : MachineState} {gh : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M gh lv) (hBp : B.Perm (Bo ++ bF ++ abs)) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.memory.idx) {o oa ov : Nat} (ho1 : 0x18 ≤ o) (ho2 : o + 48 ≤ 0x598)
    (ho8 : o % 8 = 0) (ha2 : oa + 24 ≤ 0x600) (ha8 : oa % 8 = 0) (hv2 : ov + 48 ≤ 0x600) (hv8 : ov % 8 = 0)
    (h10 : r .x10 = sl V.sp o) (h11 : r .x11 = sl V.sp oa) (h12 : (r .x12).toNat = cnt)
    (h13 : r .x13 = sl V.sp ov)
    (hF : FlushesAtH M (sl V.sp o) f bF) (hA : FormAtH M (sl V.sp oa) address abs) (hvl : values.length = 2)
    (hV : FormSliceAtH M (sl V.sp ov) values vbs) (hvb : ∀ b ∈ vbs, b ∈ Bo)
    (hk : ∀ r' M' g' lv' bs, Base V.env V.sp V.R0 V.m0 V.live V.τ
        (D + memoryP f.push.length f.pull.length address cnt values) (Bo ++ bs) r' M' g' lv' →
      FlushesAtH M' (sl V.sp o) (FlushesRust.memory f address cnt values) bs →
      AbiRegs V.sp r r' → KpO V Bo o 48 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hCC, hn⟩ := hO.l2.memory
  have hO' := hO.toOk
  have hfr := hO'.fr
  have hal := hO'.fx.al
  have hstk := hO'.fx.stk
  rw [sp_add] at hal hstk
  have h2 := hB.hsp
  have hAl := hB.heap.1
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = sl V.sp o := (Concat.upd_ne (by decide)).trans h10
  have u11 : updReg r .x1 rv .x11 = sl V.sp oa := (Concat.upd_ne (by decide)).trans h11
  have u12 : (updReg r .x1 rv .x12).toNat = cnt := by rw [Concat.upd_ne (by decide)]; exact h12
  have u13 : updReg r .x1 rv .x13 = sl V.sp ov := (Concat.upd_ne (by decide)).trans h13
  have e10 := sl_toNat hO' (o := o) (by omega)
  have e11 := sl_toNat hO' (o := oa) (by omega)
  have e13 := sl_toNat hO' (o := ov) (by omega)
  -- the blocks: `Bo`, the `Flushes`' buffers and kept elements `ebs`, `address`'
  set own := flushesBufs M (sl V.sp o).toNat ++ abs with hown
  have hnd0 : (Bo ++ bF ++ abs).Nodup := (hBp.nodup_iff).1 (List.nodup_append.1
    ((hB.heap.2.1.nodup_iff).1 (canon_nodup hAl.1.2.2.1))).1
  have hlvB : ∀ b ∈ B, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hBF : ∀ b ∈ bF, b ∈ B := fun b hb => hBp.symm.subset (by simp [hb])
  have hFC : ∀ b ∈ bF, b ∉ abs := fun b hb hc' =>
    (List.nodup_append.1 hnd0).2.2 b (List.mem_append_right _ hb) b hc' rfl
  have hHdr : ∀ a n, a + n ≤ 0x600 → a % 8 = 0 → HdrH lv own V.sp (V.sp.toNat + a) n := fun a n h1 h2' =>
    ⟨by omega, .inl ⟨by omega, by omega⟩⟩
  obtain ⟨ebs, hArg, hpF⟩ := flushesArgH_of (live := lv) (own := own) (sp := V.sp)
    (by rw [e10]; exact hHdr o 48 (by omega) ho8) hF (List.nodup_append.1 (List.nodup_append.1 hnd0).1).2.1
    (fun b hb => hlvB b (hBF b hb))
    (fun b hb ho => by
      rcases List.mem_append.1 ho with h | h
      · exact h
      · exact absurd h (hFC b hb))
    (fun b hb => by
      have := blk_heap hO' hAl (hlvB b (hBF b hb)); rw [e10]; exact .inr (by simp only [Hole.stop]; omega))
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
    hO'.fx.hp hi hc (by rw [h2]; omega) hB.static (by rw [h2]; omega)
    (by rw [h2]; exact (hO'.pre.2.after hB.code).callee (by omega)) hAl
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
    obtain ⟨hB', hK⟩ := base_callO hO' (base_perm hB hBp') u2 hOut ho1 ho2 hA' hrel' hperm hfresh hfr' hst'
      hcode' habi.1
    refine hk r' m' g' live' bs (base_perm hB' ?_) hF' (Concat.abiRegs_upd habi)
      (hK.mono fun b hb => List.mem_append_left _ hb)
    refine List.perm_iff_count.2 fun a => ?_
    have := (List.perm_iff_count.1 hbs) a
    simp only [List.count_append] at this ⊢; omega

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.memoryCols_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.memoryCols_call

/-- info: 'Rv64mc.ProofF.Layout.Tables.memory_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.memory_call
