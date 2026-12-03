/-
  Rv64mcFaithful.ProofF.Layout.Tables.CallSD

  **A call of `Flushes::state_derived` inside `tables`** (`StateDerivedC`, wave L2's contract in `OkP`'s
  `l2.stateDerived`): the `&mut Flushes` at a frame slot, its blocks among `Base`'s, owned by the call as its two
  buffers; the moved `npc` and `nfp` at frame slots, their blocks among `Base`'s, kept by the call (they move into the
  pushed element). The continuation gets `Base` at the bound raised by `stateDerivedP`, with the `Flushes`' blocks and
  `npc`'s and `nfp`'s replaced by the new `Flushes`' blocks, the new `Flushes` at its slot, the callee-saved
  registers, and `KpO` for the other blocks; the callee's `HeapStop` is the part's `Stops`. T1, T17, T23 and T29 call
  it, each on `Flushes::default()`.

  ## Main results

  * `stateDerived_call`: the call, from `Base` to `Base` at `D + stateDerivedP …`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.CallAS
import Rv64mcFaithful.ProofF.Layout.Flushes.Lemmas

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **A `state_derived(&mut sp[o], sp[o1], sp[o2])` call**: the `Flushes` `f` at the slot `sp + o` owning `bF`, the
moved `npc` at `sp + o1` owning `nb` and `nfp` at `sp + o2` owning `fb`, `Base`'s blocks `Bo ++ bF ++ nb ++ fb` up to
order. The continuation at `pc + 1` gets `Base` at `D + stateDerivedP …` over `Bo ++ bs`, the new `Flushes`
`FlushesRust.stateDerived f 0 1 npc nfp` at `sp + o` owning `bs`, the callee-saved registers and `KpO` for `Bo`; the
callee's `HeapStop` is the part's `Stops` at any `P ≥ D + stateDerivedP …`. -/
theorem stateDerived_call (hO : OkP V L need) {f : Flushes} {npc nfp : Form} {D P : Nat}
    (hP : D + stateDerivedP f.push.length f.pull.length ≤ P) (hS : Stops V P)
    {B Bo bF nb fb : List Hole} {r : Reg → Word} {M : MachineState} {gh : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M gh lv) (hBp : B.Perm (Bo ++ bF ++ nb ++ fb)) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.stateDerived.idx) {o o1 o2 : Nat} (ho1 : 0x18 ≤ o)
    (ho2 : o + 48 ≤ 0x598) (ho8 : o % 8 = 0) (hn2 : o1 + 24 ≤ 0x600) (hn8 : o1 % 8 = 0) (hf2 : o2 + 24 ≤ 0x600)
    (hf8 : o2 % 8 = 0) (h10 : r .x10 = sl V.sp o) (h11 : r .x11 = sl V.sp o1) (h12 : r .x12 = sl V.sp o2)
    (hF : FlushesAtH M (sl V.sp o) f bF) (hN : FormAtH M (sl V.sp o1) npc nb)
    (hFp : FormAtH M (sl V.sp o2) nfp fb)
    (hk : ∀ r' M' g' lv' bs, Base V.env V.sp V.R0 V.m0 V.live V.τ
        (D + stateDerivedP f.push.length f.pull.length) (Bo ++ bs) r' M' g' lv' →
      FlushesAtH M' (sl V.sp o) (FlushesRust.stateDerived f 0 1 npc nfp) bs → AbiRegs V.sp r r' →
      KpO V Bo o 48 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hCC, hn⟩ := hO.l2.stateDerived
  have hO' := hO.toOk
  have hfr := hO'.fr
  have hal := hO'.fx.al
  have hstk := hO'.fx.stk
  rw [sp_add] at hal hstk
  have h2 := hB.hsp
  have hA := hB.heap.1
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = sl V.sp o := (Concat.upd_ne (by decide)).trans h10
  have u11 : updReg r .x1 rv .x11 = sl V.sp o1 := (Concat.upd_ne (by decide)).trans h11
  have u12 : updReg r .x1 rv .x12 = sl V.sp o2 := (Concat.upd_ne (by decide)).trans h12
  have e10 := sl_toNat hO' (o := o) (by omega)
  have e11 := sl_toNat hO' (o := o1) (by omega)
  have e12 := sl_toNat hO' (o := o2) (by omega)
  -- the blocks: `Bo`, the `Flushes`' buffers `own` and kept elements `ebs`, `npc`'s and `nfp`'s
  set own := flushesBufs M (sl V.sp o).toNat with hown
  have hnd0 : (Bo ++ bF ++ nb ++ fb).Nodup := (hBp.nodup_iff).1 (List.nodup_append.1
    ((hB.heap.2.1.nodup_iff).1 (canon_nodup hA.1.2.2.1))).1
  have hlvB : ∀ b ∈ B, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hBF : ∀ b ∈ bF, b ∈ B := fun b hb => hBp.symm.subset (by simp [hb])
  have hHdr : ∀ a n, a + n ≤ 0x600 → a % 8 = 0 → HdrH lv own V.sp (V.sp.toNat + a) n := fun a n h1 h2' =>
    ⟨by omega, .inl ⟨by omega, by omega⟩⟩
  obtain ⟨ebs, hArg, hpF⟩ := flushesArgH_of (live := lv) (own := own) (sp := V.sp)
    (by rw [e10]; exact hHdr o 48 (by omega) ho8) hF
    (List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1 hnd0).1).1).2.1
    (fun b hb => hlvB b (hBF b hb)) (fun _ _ ho => ho)
    (fun b hb => by
      have := blk_heap hO' hA (hlvB b (hBF b hb)); rw [e10]; exact .inr (by simp only [Hole.stop]; omega))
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
    have := blk_heap hO' hA hl
    refine ⟨hl, hdis b (hs b hb), ?_⟩
    rw [u10, e10]; exact .inr (by simp only [Hole.stop]; omega)
  have hOut : ∀ a : Word, FlushesOut (updReg r .x1 rv) M a →
      V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + 48 := fun a ha => by
    unfold FlushesOut at ha; rw [u10, e10] at ha; simp only [GenF.Layouts.Flushes.byteSize] at ha; omega
  unfold At
  refine ContractTH.call (hCC f npc nfp ebs nb fb) (live := lv) (own := own) (τ := V.τ + D)
    hO'.fx.hp hi hc (by rw [h2]; omega) hB.static (by rw [h2]; omega)
    (by rw [h2]; exact (hO'.pre.2.after hB.code).callee (by omega)) hA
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
    obtain ⟨hB', hK⟩ := base_callO hO' (base_perm hB hBp') u2 hOut ho1 ho2 hA' hrel hperm hfresh hfr' hst'
      hcode' habi.1
    refine hk r' m' g' live' bs (base_perm hB' ?_) hF' (Concat.abiRegs_upd habi)
      ⟨hK.1, fun c hc => hK.2 c (by simp [hc])⟩
    refine List.perm_iff_count.2 fun a => ?_
    have := (List.perm_iff_count.1 hbs) a
    simp only [List.count_append] at this ⊢; omega

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.stateDerived_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.stateDerived_call
