/-
  Rv64mcFaithful.ProofF.Layout.FlushesArith.CallC

  **`add_scaled` with its capacity** (`Frame.addScaled_call` with `AddScaledPost`'s last conjunct kept): the
  continuation also gets the sum's capacity, `capTo` of the old one at the new length, which the multiplying arm's
  cuts pin (`C402`, `C580`, `C668`). Stated for any frame (`Frame.Lay`), then at `flushes_arith`'s.

  ## Main results

  * `Frame.addScaled_callC`, `fa_addScaled_callC`
  * `Frame.addScaled_callN`, `fa_addScaled_callN`: at any charge above `add_scaled`'s at the old capacity
  * `addScaledP_room`: `add_scaled`'s charge where the capacity holds the sum
-/

import Rv64mcFaithful.ProofF.Layout.FlushesArith.Drop

namespace Rv64mc.ProofF.Layout.Frame

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl flushes_keepG frameW_ne diff_append_self asP addScaledP_le_asP
  ofLimbsW_one)

variable {Λ : Lay} {V : Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg}

theorem addScaled_callC (hC : Ctx Λ V need fd) {fi nC : Nat} (hCC : AddScaledC V.env V.p fi nC)
    (hn : Λ.fs + nC ≤ need) {f g : Form} {t : List Nat × LeanVM.Parameters.E} {lf deg : Nat}
    (hlf : f.terms.length = lf) (hg : g.terms = [t]) (hd : t.1.length = deg) {D P : Nat}
    (hP : D + asP lf deg ≤ P) (hS : Stops V P) {Bo bs gbs : List Hole} {r : Reg → Word} {M : MachineState}
    {gh : LHeap} {lv : List Hole} (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D (Bo ++ bs) r M gh lv) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : fd.body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some fi) {o o2 : Nat} (ho1 : Λ.lo ≤ o) (ho2 : o + 24 ≤ Λ.hi)
    (ho8 : o % 8 = 0) (hq2 : o2 + 24 ≤ Λ.fs) (hq8 : o2 % 8 = 0) (h10 : r .x10 = sl V.sp o)
    (h11 : r .x11 = sl V.sp o2) (h12 : r .x12 = 1#64) (h13 : r .x13 = 0#64) (hF : FormAtH M (sl V.sp o) f bs)
    (hG : FormAtH M (sl V.sp o2) g gbs) (hgb : ∀ b ∈ gbs, b ∈ Bo)
    (hk : ∀ r' M' g' lv' bufs,
      BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ (D + asP lf deg) (Bo ++ bufs) r' M' g' lv' →
      FormAtH M' (sl V.sp o) (addRust f g) bufs → AbiRegs V.sp r r' → KpO Λ V Bo o 24 M M' →
      memNat M' (sl V.sp o).toNat = capTo (memNat M (sl V.sp o).toNat) (addRust f g).terms.length →
      At V (pc + 1) r' M') :
    At V pc r M := by
  have hfr := hC.fr
  have hal := hC.al
  have h16 := hC.fs16
  have hh := hC.hifs
  have h2 := hB.hsp
  have hA := hB.heap.1
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = sl V.sp o := (Concat.upd_ne (by decide)).trans h10
  have u11 : updReg r .x1 rv .x11 = sl V.sp o2 := (Concat.upd_ne (by decide)).trans h11
  have u12 : updReg r .x1 rv .x12 = 1#64 := (Concat.upd_ne (by decide)).trans h12
  have u13 : updReg r .x1 rv .x13 = 0#64 := (Concat.upd_ne (by decide)).trans h13
  have e10 := sl_toNat hC (o := o) (by omega)
  have e11 := sl_toNat hC (o := o2) (by omega)
  have hOut : ∀ a : Word, (updReg r .x1 rv .x10).toNat ≤ a.toNat ∧
      a.toNat < (updReg r .x1 rv .x10).toNat + GenF.Layouts.Form.byteSize →
      V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + 24 := fun a ha => by
    rw [u10, e10] at ha; simp only [GenF.Layouts.Form.byteSize] at ha; omega
  have hlv : ∀ b ∈ Bo ++ bs, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hnd : (Bo ++ bs).Nodup :=
    (List.nodup_append.1 (hB.heap.2.1.nodup_iff.1 (canon_nodup hA.1.2.2.1))).1
  obtain ⟨cap, -, -, -, hcap0, -, -, hcl, hcap, -⟩ := id hF
  simp only [GenF.Layouts.Form.terms, GenF.Layouts.Vec.cap, BitVec.add_zero] at hcap0
  have hmem : memNat M (updReg r .x1 rv .x10).toNat = cap := by
    rw [u10]; unfold memNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hcap0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap]
  have hle := addScaledP_le_asP hlf (hlf ▸ hcl) hg hd
  unfold At
  refine ContractTH.call (hCC f g) (live := lv) (own := bs) (τ := V.τ + D) hC.hp hi hc (by rw [h2]; omega)
    hB.static (by rw [h2]; omega) (by rw [h2]; exact hC.winSp hB.code) hA
    (fun b hb => hlv b (List.mem_append_right _ hb)) hB.heap.2.2.2
    ⟨?_, by rw [u10]; exact hF, (List.nodup_append.1 hnd).2.1, ?_, gbs, by rw [u11]; exact hG, fun b hb =>
      ⟨hlv b (List.mem_append_left _ (hgb b hb)), fun ho => (List.nodup_append.1 hnd).2.2 b (hgb b hb) b ho rfl,
        ?_⟩⟩ ?_ ?_
  · rw [u2, u10, e10]
    exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
  · rw [u2, u11, e11]
    exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
  · have := blk_heap hC hA (hlv b (List.mem_append_left _ (hgb b hb)))
    rw [u10, e10]; exact .inr (by simp only [Hole.stop]; omega)
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; rw [hmem]; omega)⟩
  · rintro r' m' g' live' hA' hrel ⟨bufs, hF', hperm, hfresh, hcp⟩ habi hfr' hst' hcode'
    rw [u10, u12, u13, ofLimbsW_one] at hF' hcp
    rw [h2] at habi
    have habi' := Concat.abiRegs_upd habi
    have hrel' : PostRel lv bs (V.τ + D) (asP lf deg) live' :=
      ⟨hrel.1, fun b hb hn => by have := hrel.2 b hb hn; rw [hmem] at this; omega⟩
    obtain ⟨hB', hK⟩ := base_callO hC hB u2 hOut ho1 ho2 hA' hrel' hperm hfresh hfr' hst' hcode' habi.1
      (hC.kr r r' habi' hB.kr)
    exact hk r' m' g' live' bufs hB' hF' habi' hK hcp

/-- **`addScaled_callC` at any charge `c` above `add_scaled`'s at the old capacity.** -/
theorem addScaled_callN (hC : Ctx Λ V need fd) {fi nC : Nat} (hCC : AddScaledC V.env V.p fi nC)
    (hn : Λ.fs + nC ≤ need) {f g : Form} {D P c : Nat} (hP : D + c ≤ P) (hS : Stops V P) {Bo bs gbs : List Hole}
    {r : Reg → Word} {M : MachineState}
    {gh : LHeap} {lv : List Hole} (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D (Bo ++ bs) r M gh lv) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : fd.body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some fi) {o o2 : Nat} (ho1 : Λ.lo ≤ o) (ho2 : o + 24 ≤ Λ.hi)
    (ho8 : o % 8 = 0) (hq2 : o2 + 24 ≤ Λ.fs) (hq8 : o2 % 8 = 0) (h10 : r .x10 = sl V.sp o)
    (h11 : r .x11 = sl V.sp o2) (h12 : r .x12 = 1#64) (h13 : r .x13 = 0#64) (hF : FormAtH M (sl V.sp o) f bs)
    (hG : FormAtH M (sl V.sp o2) g gbs) (hgb : ∀ b ∈ gbs, b ∈ Bo)
    (hcN : ∀ cap, memNat M (sl V.sp o).toNat = cap → addScaledP f g cap ≤ c)
    (hk : ∀ r' M' g' lv' bufs,
      BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ (D + c) (Bo ++ bufs) r' M' g' lv' →
      FormAtH M' (sl V.sp o) (addRust f g) bufs → AbiRegs V.sp r r' → KpO Λ V Bo o 24 M M' →
      memNat M' (sl V.sp o).toNat = capTo (memNat M (sl V.sp o).toNat) (addRust f g).terms.length →
      At V (pc + 1) r' M') :
    At V pc r M := by
  have hfr := hC.fr
  have hal := hC.al
  have h16 := hC.fs16
  have hh := hC.hifs
  have h2 := hB.hsp
  have hA := hB.heap.1
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = sl V.sp o := (Concat.upd_ne (by decide)).trans h10
  have u11 : updReg r .x1 rv .x11 = sl V.sp o2 := (Concat.upd_ne (by decide)).trans h11
  have u12 : updReg r .x1 rv .x12 = 1#64 := (Concat.upd_ne (by decide)).trans h12
  have u13 : updReg r .x1 rv .x13 = 0#64 := (Concat.upd_ne (by decide)).trans h13
  have e10 := sl_toNat hC (o := o) (by omega)
  have e11 := sl_toNat hC (o := o2) (by omega)
  have hOut : ∀ a : Word, (updReg r .x1 rv .x10).toNat ≤ a.toNat ∧
      a.toNat < (updReg r .x1 rv .x10).toNat + GenF.Layouts.Form.byteSize →
      V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + 24 := fun a ha => by
    rw [u10, e10] at ha; simp only [GenF.Layouts.Form.byteSize] at ha; omega
  have hlv : ∀ b ∈ Bo ++ bs, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hnd : (Bo ++ bs).Nodup :=
    (List.nodup_append.1 (hB.heap.2.1.nodup_iff.1 (canon_nodup hA.1.2.2.1))).1
  obtain ⟨cap, -, -, -, hcap0, -, -, -, hcap, -⟩ := id hF
  simp only [GenF.Layouts.Form.terms, GenF.Layouts.Vec.cap, BitVec.add_zero] at hcap0
  have hmem : memNat M (updReg r .x1 rv .x10).toNat = cap := by
    rw [u10]; unfold memNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hcap0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap]
  have hle := hcN cap (u10 ▸ hmem)
  unfold At
  refine ContractTH.call (hCC f g) (live := lv) (own := bs) (τ := V.τ + D) hC.hp hi hc (by rw [h2]; omega)
    hB.static (by rw [h2]; omega) (by rw [h2]; exact hC.winSp hB.code) hA
    (fun b hb => hlv b (List.mem_append_right _ hb)) hB.heap.2.2.2
    ⟨?_, by rw [u10]; exact hF, (List.nodup_append.1 hnd).2.1, ?_, gbs, by rw [u11]; exact hG, fun b hb =>
      ⟨hlv b (List.mem_append_left _ (hgb b hb)), fun ho => (List.nodup_append.1 hnd).2.2 b (hgb b hb) b ho rfl,
        ?_⟩⟩ ?_ ?_
  · rw [u2, u10, e10]
    exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
  · rw [u2, u11, e11]
    exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
  · have := blk_heap hC hA (hlv b (List.mem_append_left _ (hgb b hb)))
    rw [u10, e10]; exact .inr (by simp only [Hole.stop]; omega)
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; rw [hmem]; omega)⟩
  · rintro r' m' g' live' hA' hrel ⟨bufs, hF', hperm, hfresh, hcp⟩ habi hfr' hst' hcode'
    rw [u10, u12, u13, ofLimbsW_one] at hF' hcp
    rw [h2] at habi
    have habi' := Concat.abiRegs_upd habi
    have hrel' : PostRel lv bs (V.τ + D) c live' :=
      ⟨hrel.1, fun b hb hn => by have := hrel.2 b hb hn; rw [hmem] at this; omega⟩
    obtain ⟨hB', hK⟩ := base_callO hC hB u2 hOut ho1 ho2 hA' hrel' hperm hfresh hfr' hst' hcode' habi.1
      (hC.kr r r' habi' hB.kr)
    exact hk r' m' g' live' bufs hB' hF' habi' hK hcp

end Rv64mc.ProofF.Layout.Frame

namespace Rv64mc.ProofF.Layout.FlushesArith

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl asP)
open Rv64mc.GenF.Verifier.Layout.FlushesArith (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **`fa_addScaled_call` with the sum's capacity**: `capTo` of `self`'s old capacity at the sum's length. -/
theorem fa_addScaled_callC (hO : Ok V L need) {f g : Form} {t : List Nat × LeanVM.Parameters.E} {lf deg : Nat}
    (hlf : f.terms.length = lf) (hg : g.terms = [t]) (hd : t.1.length = deg) {D P : Nat}
    (hP : D + asP lf deg ≤ P) (hS : Stops V P) {Bo bs gbs : List Hole} {r : Reg → Word} {M : MachineState}
    {gh : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (Bo ++ bs) r M gh lv) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.addScaled.idx) {o o2 : Nat} (ho2 : o + 24 ≤ 0x138)
    (ho8 : o % 8 = 0) (hq2 : o2 + 24 ≤ 0x1a0) (hq8 : o2 % 8 = 0) (h10 : r .x10 = sl V.sp o)
    (h11 : r .x11 = sl V.sp o2) (h12 : r .x12 = 1#64) (h13 : r .x13 = 0#64) (hF : FormAtH M (sl V.sp o) f bs)
    (hG : FormAtH M (sl V.sp o2) g gbs) (hgb : ∀ b ∈ gbs, b ∈ Bo)
    (hk : ∀ r' M' g' lv' bufs, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + asP lf deg) (Bo ++ bufs) r' M' g' lv' →
      FormAtH M' (sl V.sp o) (addRust f g) bufs → AbiRegs V.sp r r' → KpO V Bo o 24 M M' →
      memNat M' (sl V.sp o).toNat = capTo (memNat M (sl V.sp o).toNat) (addRust f g).terms.length →
      At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hCC, hn⟩ := hO.callees.addScaled
  exact Frame.addScaled_callC hO.ctx hCC hn hlf hg hd hP hS (base_iff.1 hB) hi hc (Nat.zero_le o) ho2 ho8 hq2 hq8
    h10 h11 h12 h13 hF hG hgb fun r' M' g' lv' bufs h1 h3 h4 h5 h6 => hk r' M' g' lv' bufs (base_iff.2 h1) h3 h4 h5 h6

/-- **`fa_addScaled_callC` at any charge `c` above `add_scaled`'s at the old capacity.** -/
theorem fa_addScaled_callN (hO : Ok V L need) {f g : Form} {D P c : Nat} (hP : D + c ≤ P) (hS : Stops V P)
    {Bo bs gbs : List Hole} {r : Reg → Word} {M : MachineState}
    {gh : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (Bo ++ bs) r M gh lv) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.addScaled.idx) {o o2 : Nat} (ho2 : o + 24 ≤ 0x138)
    (ho8 : o % 8 = 0) (hq2 : o2 + 24 ≤ 0x1a0) (hq8 : o2 % 8 = 0) (h10 : r .x10 = sl V.sp o)
    (h11 : r .x11 = sl V.sp o2) (h12 : r .x12 = 1#64) (h13 : r .x13 = 0#64) (hF : FormAtH M (sl V.sp o) f bs)
    (hG : FormAtH M (sl V.sp o2) g gbs) (hgb : ∀ b ∈ gbs, b ∈ Bo)
    (hcN : ∀ cap, memNat M (sl V.sp o).toNat = cap → addScaledP f g cap ≤ c)
    (hk : ∀ r' M' g' lv' bufs, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + c) (Bo ++ bufs) r' M' g' lv' →
      FormAtH M' (sl V.sp o) (addRust f g) bufs → AbiRegs V.sp r r' → KpO V Bo o 24 M M' →
      memNat M' (sl V.sp o).toNat = capTo (memNat M (sl V.sp o).toNat) (addRust f g).terms.length →
      At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hCC, hn⟩ := hO.callees.addScaled
  exact Frame.addScaled_callN hO.ctx hCC hn hP hS (base_iff.1 hB) hi hc (Nat.zero_le o) ho2 ho8 hq2 hq8
    h10 h11 h12 h13 hF hG hgb hcN fun r' M' g' lv' bufs h1 h3 h4 h5 h6 =>
      hk r' M' g' lv' bufs (base_iff.2 h1) h3 h4 h5 h6

/-- **`add_scaled`'s charge without a regrowth**: the clone of `other`'s one monomial. -/
theorem addScaledP_room {f g : Form} {t : List Nat × LeanVM.Parameters.E} {cap : Nat}
    (hc : f.terms.length + 1 ≤ cap) (hg : g.terms = [t]) : addScaledP f g cap ≤ bufCost 8 t.1.length := by
  unfold addScaledP monoCost
  rw [hg]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
  rw [growsP_zero (by omega)]
  omega

end Rv64mc.ProofF.Layout.FlushesArith

/--
info: 'Rv64mc.ProofF.Layout.FlushesArith.fa_addScaled_callC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.fa_addScaled_callC

/--
info: 'Rv64mc.ProofF.Layout.FlushesArith.fa_addScaled_callN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.fa_addScaled_callN
