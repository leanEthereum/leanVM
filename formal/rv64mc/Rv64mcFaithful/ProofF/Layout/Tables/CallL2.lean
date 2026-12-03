/-
  Rv64mcFaithful.ProofF.Layout.Tables.CallL2

  **A call of `Flushes::counted` inside `tables`** (`CountedC`, wave L2's contract in `OkP`'s `l2.counted`): the
  `&mut Flushes` at a frame slot, its blocks among `Base`'s, owned by the call as its two buffers; the consumed
  `counter` at a frame slot, its blocks the call's too; the borrowed `prefix` (two `Form`s) and `suffix` at frame
  slots, their blocks among the others. The continuation gets `Base` at the bound raised by `countedP`, with the
  `Flushes`' blocks and `counter`'s replaced by the new `Flushes`' blocks, the new `Flushes` at its slot, the
  callee-saved registers, and `KpO` for the other blocks; the callee's `HeapStop` is the part's `Stops`.

  ## Main results

  * `KpO.mono`: `KpO` for fewer blocks
  * `counted_call`: the call, from `Base` to `Base` at `D + countedP …`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.CallAS
import Rv64mcFaithful.ProofF.Layout.Flushes.Lemmas

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- `KpO` for fewer blocks. -/
theorem KpO.mono {lv lv' : List Hole} {o n : Nat} {Ms M : MachineState} (h : KpO V lv o n Ms M)
    (hs : ∀ b ∈ lv', b ∈ lv) : KpO V lv' o n Ms M :=
  ⟨h.1, fun c hc => h.2 c (hs c hc)⟩

/-- **A `counted(&mut sp[o], &sp[op], sp[oc], count, &sp[os..])` call**: the `Flushes` `f` at the slot `sp + o`
owning `bF`, the consumed `counter` at `sp + oc` owning `cbs`, `Base`'s blocks `Bo ++ bF ++ cbs` up to order; the
borrowed `pre` at `sp + op` and `suffix` at `sp + os` (its length in `a5`), their blocks among `Bo`; the count
`cnt` in `a3`. The continuation at `pc + 1` gets `Base` at `D + countedP …` over `Bo ++ bs`, the new `Flushes`
`FlushesRust.counted f pre counter cnt suffix` at `sp + o` owning `bs`, the callee-saved registers and `KpO` for
`Bo`; the callee's `HeapStop` is the part's `Stops` at any `P ≥ D + countedP …`. -/
theorem counted_call (hO : OkP V L need) {f : Flushes} {pre : List Form} {counter : Form} {suffix : List Form}
    {cnt D P : Nat} (hP : D + countedP f.push.length f.pull.length pre counter cnt suffix ≤ P) (hS : Stops V P)
    {B Bo bF cbs pbs sbs : List Hole} {r : Reg → Word} {M : MachineState} {gh : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M gh lv) (hBp : B.Perm (Bo ++ bF ++ cbs)) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.counted.idx) {o op oc os : Nat} (ho1 : 0x18 ≤ o) (ho2 : o + 48 ≤ 0x598)
    (ho8 : o % 8 = 0) (hp2 : op + 48 ≤ 0x600) (hp8 : op % 8 = 0) (hc2 : oc + 24 ≤ 0x600) (hc8 : oc % 8 = 0)
    (hs0 : os < 0x600) (hs2 : os + 24 * suffix.length ≤ 0x600)
    (hs8 : os % 8 = 0)
    (h10 : r .x10 = sl V.sp o) (h11 : r .x11 = sl V.sp op) (h12 : r .x12 = sl V.sp oc) (h13 : (r .x13).toNat = cnt)
    (h14 : r .x14 = sl V.sp os) (h15 : r .x15 = BitVec.ofNat 64 suffix.length)
    (hF : FlushesAtH M (sl V.sp o) f bF) (hpl : pre.length = 2) (hpre : FormSliceAtH M (sl V.sp op) pre pbs)
    (hpb : ∀ b ∈ pbs, b ∈ Bo) (hC : FormAtH M (sl V.sp oc) counter cbs)
    (hsuf : FormSliceAtH M (sl V.sp os) suffix sbs) (hsb : ∀ b ∈ sbs, b ∈ Bo)
    (hk : ∀ r' M' g' lv' bs, Base V.env V.sp V.R0 V.m0 V.live V.τ
        (D + countedP f.push.length f.pull.length pre counter cnt suffix) (Bo ++ bs) r' M' g' lv' →
      FlushesAtH M' (sl V.sp o) (FlushesRust.counted f pre counter cnt suffix) bs → AbiRegs V.sp r r' →
      KpO V Bo o 48 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hCC, hn⟩ := hO.l2.counted
  have hO' := hO.toOk
  have hfr := hO'.fr
  have hal := hO'.fx.al
  have hstk := hO'.fx.stk
  rw [sp_add] at hal hstk
  have h2 := hB.hsp
  have hA := hB.heap.1
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = sl V.sp o := (Concat.upd_ne (by decide)).trans h10
  have u11 : updReg r .x1 rv .x11 = sl V.sp op := (Concat.upd_ne (by decide)).trans h11
  have u12 : updReg r .x1 rv .x12 = sl V.sp oc := (Concat.upd_ne (by decide)).trans h12
  have u13 : (updReg r .x1 rv .x13).toNat = cnt := by rw [Concat.upd_ne (by decide)]; exact h13
  have u14 : updReg r .x1 rv .x14 = sl V.sp os := (Concat.upd_ne (by decide)).trans h14
  have u15 : updReg r .x1 rv .x15 = BitVec.ofNat 64 suffix.length := (Concat.upd_ne (by decide)).trans h15
  have e10 := sl_toNat hO' (o := o) (by omega)
  have e11 := sl_toNat hO' (o := op) (by omega)
  have e12 := sl_toNat hO' (o := oc) (by omega)
  have e14 := sl_toNat hO' (o := os) (by omega)
  -- the blocks: `Bo`, the `Flushes`' buffers and kept elements `ebs`, `counter`'s
  set own := flushesBufs M (sl V.sp o).toNat ++ cbs with hown
  have hnd0 : (Bo ++ bF ++ cbs).Nodup := (hBp.nodup_iff).1 (List.nodup_append.1
    ((hB.heap.2.1.nodup_iff).1 (canon_nodup hA.1.2.2.1))).1
  have hlvB : ∀ b ∈ B, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hBF : ∀ b ∈ bF, b ∈ B := fun b hb => hBp.symm.subset (by simp [hb])
  have hFC : ∀ b ∈ bF, b ∉ cbs := fun b hb hc' =>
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
      have := blk_heap hO' hA (hlvB b (hBF b hb)); rw [e10]; exact .inr (by simp only [Hole.stop]; omega))
  have hBp' : B.Perm ((Bo ++ ebs) ++ own) := hBp.trans (by
    rw [hown]; refine List.perm_iff_count.2 fun a => ?_
    have := (List.perm_iff_count.1 hpF) a
    simp only [List.count_append] at this ⊢; omega)
  have hnd : ((Bo ++ ebs) ++ own ++ V.live).Nodup :=
    ((hB.heap.2.1.trans (hBp'.append_right _)).nodup_iff).1 (canon_nodup hA.1.2.2.1)
  have hnd1 := (List.nodup_append.1 hnd).1
  have hlv : ∀ b ∈ (Bo ++ ebs) ++ own, b ∈ lv := fun b hb => hlvB b (hBp'.symm.subset hb)
  have hdis : ∀ b ∈ Bo ++ ebs, b ∉ own := fun b hb ho => (List.nodup_append.1 hnd1).2.2 b hb b ho rfl
  have hOut : ∀ a : Word, FlushesOut (updReg r .x1 rv) M a →
      V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + 48 := fun a ha => by
    unfold FlushesOut at ha; rw [u10, e10] at ha; simp only [GenF.Layouts.Flushes.byteSize] at ha; omega
  unfold At
  refine ContractTH.call (hCC f pre counter suffix ebs pbs cbs sbs) (live := lv) (own := own) (τ := V.τ + D)
    hO'.fx.hp hi hc (by rw [h2]; omega) hB.static (by rw [h2]; omega)
    (by rw [h2]; exact (hO'.pre.2.after hB.code).callee (by omega)) hA
    (fun b hb => hlv b (List.mem_append_right _ hb)) hB.heap.2.2.2
    ⟨by rw [u10], (List.nodup_append.1 hnd1).2.1, by rw [u2, u10]; exact hArg, hpl,
      by rw [u2, u11, e11]; exact hHdr op _ (by simp only [GenF.Layouts.Form.byteSize]; omega) hp8,
      by rw [u11]; exact hpre,
      fun b hb => ⟨hlv b (List.mem_append_left _ (List.mem_append_left _ (hpb b hb))),
        hdis b (List.mem_append_left _ (hpb b hb))⟩,
      by rw [u2, u12, e12]; exact hHdr oc _ (by simp only [GenF.Layouts.Form.byteSize]; omega) hc8,
      by rw [u12]; exact hC, u15,
      .inr (by rw [u2, u14, e14]; exact hHdr os _ (by simp only [GenF.Layouts.Form.byteSize]; omega) hs8),
      by rw [u14]; exact hsuf,
      fun b hb => ⟨hlv b (List.mem_append_left _ (List.mem_append_left _ (hsb b hb))),
        hdis b (List.mem_append_left _ (hsb b hb))⟩⟩ ?_ ?_
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; simp only [u13]; omega)⟩
  · rintro r' m' g' live' hA' hrel ⟨bufs, bs, hF', hbs, hperm, hfresh⟩ habi hfr' hst' hcode'
    simp only [u10, u13] at hF'
    rw [h2] at habi
    have hrel' : PostRel lv own (V.τ + D) (countedP f.push.length f.pull.length pre counter cnt suffix) live' :=
      ⟨hrel.1, fun b hb hn' => by have := hrel.2 b hb hn'; simp only [u13] at this; omega⟩
    obtain ⟨hB', hK⟩ := base_callO hO' (base_perm hB hBp') u2 hOut ho1 ho2 hA' hrel' hperm hfresh hfr' hst'
      hcode' habi.1
    refine hk r' m' g' live' bs (base_perm hB' ?_) hF' (Concat.abiRegs_upd habi)
      (hK.mono fun b hb => List.mem_append_left _ hb)
    refine List.perm_iff_count.2 fun a => ?_
    have := (List.perm_iff_count.1 hbs) a
    simp only [List.count_append] at this ⊢; omega

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.counted_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.counted_call
