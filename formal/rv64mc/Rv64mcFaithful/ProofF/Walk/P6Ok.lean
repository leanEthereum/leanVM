/-
  Rv64mcFaithful.ProofF.Walk.P6Ok

  **P6's `Ok` path** (labels 586 to 638): `table_sumcheck`'s `Ok` read from the slot at `sp + 0x418`, the words saved
  (591 to 594), the evaluations moved to `sp + 0x310` (599 to 601, their pointer, count and end at `0x30`, `0x38`,
  `0xb8`), the bus result's claims to `sp + 0x328` (605 to 607), `GLOBAL_COLUMN_BASES` at `0x438` (615 to 625), the
  slot at `0xb0`, to `C6` at table `0` (`c6_of` from the stores' read-backs).

  ## Main results

  * `wk3_6`, `shl48_6`, `c6_of`
-/

import Rv64mcFaithful.ProofF.Walk.P6Common
import Rv64mcFaithful.ProofF.Walk.Obligations.CutCharges

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK vec_move evec_move formVecs_move layout_move columnClaim_move)
open Rv64mc.ProofF.Bus.TableSumcheck (RowAtH RowsAtH)
open Rv64mc.ProofF.Layout (addN)

variable {V : Ent} {L : Link} {need : Nat}

/-- **A `Vec` header moved** between frame slots by its three words. -/
theorem wk3_6 {R0 : Reg → Word} {M M' : MachineState} {a c : Nat}
    (h0 : M'.getMem (Cut.sl R0 c) = M.getMem (Cut.sl R0 a))
    (h8 : M'.getMem (Cut.sl R0 (c + 8)) = M.getMem (Cut.sl R0 (a + 8)))
    (h16 : M'.getMem (Cut.sl R0 (c + 16)) = M.getMem (Cut.sl R0 (a + 16))) :
    WK M M' (Cut.sl R0 a) (Cut.sl R0 c) 24 := by
  intro o ho h8'
  rw [addN, addN]
  have : o = 0 ∨ o = 8 ∨ o = 16 := by omega
  rcases this with rfl | rfl | rfl
  exacts [h0, h8, h16]

/-- `x << 5 + x << 4` (the evaluations' end, labels 602 to 604) is `48 x`. -/
theorem shl48_6 (n : Nat) : BitVec.ofNat 64 n <<< 5 + BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (48 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **`C6` at table `0` from the stores of labels 591 to 630**: `C5`'s `Ok` arm, and a memory differing from `C5`'s
only on `S6`'s slots, with the stores' values read back and the registers `C6` names. -/
theorem c6_of (hO : Ok V L need) (hK : ∀ v, K6 V v 0) {v : Cut.V} {k : Cut.Bk} {lv : List Hole}
    {r : Reg → Word} {M : MachineState} (hC : V.on Cut.C5 lv r M v k) {evs : List (List E × List E)}
    {t5 : Model.TState}
    (hts : (Model.tableSumcheckRust v.l.tables v.l.tableLogHeights v.bus.forms
      ((Cut.xiPowers v.l v.xi).take (nConstraintsOf v.l)) ((Cut.xiPowers v.l v.xi).drop
        (nConstraintsOf v.l)) v.bus.point v.target).run v.tx = some (evs, t5))
    {r6 : Reg → Word} {M6 : MachineState} (hf : FrameW (W6 V) M M6) (hcd : M6.code = M.code)
    (e2 : r6 .x2 = V.sp) (e16 : r6 .x16 = 0#64) (e21 : r6 .x21 = M.getMem (Cut.sl V.R0 0x420))
    (e23 : r6 .x23 = r .x23)
    (s40 : M6.getMem (Cut.sl V.R0 0x40) = r .x18) (s58 : M6.getMem (Cut.sl V.R0 0x58) = r .x21)
    (s48 : M6.getMem (Cut.sl V.R0 0x48) = r .x27) (s50 : M6.getMem (Cut.sl V.R0 0x50) = r .x26)
    (s310 : M6.getMem (Cut.sl V.R0 0x310) = M.getMem (Cut.sl V.R0 0x418))
    (s318 : M6.getMem (Cut.sl V.R0 0x318) = M.getMem (Cut.sl V.R0 0x420))
    (s320 : M6.getMem (Cut.sl V.R0 0x320) = M.getMem (Cut.sl V.R0 0x428))
    (s38 : M6.getMem (Cut.sl V.R0 0x38) = M.getMem (Cut.sl V.R0 0x428))
    (s328 : M6.getMem (Cut.sl V.R0 0x328) = M.getMem (Cut.sl V.R0 0x280))
    (s330 : M6.getMem (Cut.sl V.R0 0x330) = M.getMem (Cut.sl V.R0 0x288))
    (s338 : M6.getMem (Cut.sl V.R0 0x338) = M.getMem (Cut.sl V.R0 0x290))
    (sb8 : M6.getMem (Cut.sl V.R0 0xb8) = M.getMem (Cut.sl V.R0 0x420) +
      (M.getMem (Cut.sl V.R0 0x428) <<< 5 + M.getMem (Cut.sl V.R0 0x428) <<< 4))
    (sB : Cut.Bases V.R0 M6) (s30 : M6.getMem (Cut.sl V.R0 0x30) = M.getMem (Cut.sl V.R0 0x420))
    (sb0 : M6.getMem (Cut.sl V.R0 0xb0) = r .x23) :
    At V 1278 r6 M6 := by
  obtain ⟨hd, hrun, htsF, hal, hhv, ⟨h18, h60⟩, ⟨hxi, -, h68⟩, hres⟩ := hC
  rw [hts] at hres
  obtain ⟨hrows, -, htr, hheap⟩ := hres
  obtain ⟨hfr, hslot, ha8, hann, hrb, hrate, hhc, hroot, hood, ⟨hbus, hbc⟩, hlay, hwd⟩ := hd
  obtain ⟨b1, b2, b3, b4, b5, hcl, hbp, hpt, hfm, htt, hbB⟩ := hbus
  have hfrn := hO.frn
  have hal16 : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  have ks : ∀ o, o < 0x620 → (∀ o' ∈ S6, o' < o ∨ o + 1 ≤ o') →
      M6.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) := fun o ho hS => hO.keep6s hf ho hS
  have sa : ∀ a b c : Nat, a + b = c → Cut.sl V.R0 a + BitVec.ofNat 64 b = Cut.sl V.R0 c := fun a b c h => by
    subst h; exact addN _ _ _
  have hw6 : ∀ a, W6 V a → ∃ o, (o = 0x40 ∨ o = 0x58 ∨ o = 0x48 ∨ o = 0x50 ∨ o = 0x310 ∨ o = 0x318 ∨ o = 0x320 ∨
      o = 0x38 ∨ o = 0x328 ∨ o = 0x330 ∨ o = 0x338 ∨ o = 0xb8 ∨ o = 0x420 ∨ o = 0x430 ∨ o = 0x438 ∨ o = 0x440 ∨
      o = 0x448 ∨ o = 0x450 ∨ o = 0x458 ∨ o = 0x460 ∨ o = 0x468 ∨ o = 0x470 ∨ o = 0x30 ∨ o = 0xb0) ∧
      a.toNat = V.sp.toNat + o := fun a ha => by
    obtain ⟨o, ho, e⟩ := hO.w6_toNat ha
    simp only [S6, List.mem_cons, List.not_mem_nil, or_false] at ho
    exact ⟨o, ho, e⟩
  have bk := bk_stk hheap hf fun a ha => (hO.w6_stk ha).1
  have bsub : ∀ bs : List Hole, (∀ b ∈ bs, b ∈ k.toB ++ k.bX ++ k.bE) → BK M M6 bs :=
    fun bs hs y ⟨b, hb, hm⟩ => bk y ⟨b, hs b hb, hm⟩
  have hst : V.env.Static M6 :=
    V.env.static_frameW hfr.static hf fun a ha => .inr (by have := V.env.layout; have := hO.w6_stk ha; omega)
  -- the evaluations' length word
  have hlen : M.getMem (Cut.sl V.R0 0x428) = BitVec.ofNat 64 evs.length := by
    have h := hrows
    unfold RowsAtH VecAtH at h
    obtain ⟨-, -, -, -, -, -, h, -⟩ := h
    rwa [sa 0x418 GenF.Layouts.Vec.len 0x428 rfl] at h
  rw [sa 0x280 GenF.Layouts.BusResult.claims 0x280 rfl] at hcl
  rw [sa 0x280 GenF.Layouts.BusResult.bytecode_point 0x298 rfl] at hbp
  rw [sa 0x280 GenF.Layouts.BusResult.point 0x2b0 rfl] at hpt
  rw [sa 0x280 GenF.Layouts.BusResult.forms 0x2c8 rfl] at hfm
  rw [sa 0x280 GenF.Layouts.BusResult.totals 0x2e0 rfl] at htt
  have mB : ∀ b, b ∈ b1 ∨ b ∈ b2 ∨ b ∈ b3 ∨ b ∈ b4 ∨ b ∈ b5 → b ∈ k.toB ++ k.bX ++ k.bE := fun b hb => by
    simp only [Cut.Bk.toB, hbB, List.mem_append]; tauto
  refine hK { v with evs := evs, t5 := t5 } { k with bB := b2 ++ b3 ++ b4 ++ b5, bC := b1 } lv r6 M6
    ⟨⟨hO.fr_stk hfr hf (fun a ha => hO.w6_stk ha) e2 hst hcd, sb0.trans hslot,
      ⟨(ks 0xe8 (by decide) (by decide)).trans hal, (ks 0xf0 (by decide) (by decide)).trans ha8⟩,
      ⟨s40.trans (h18.trans (ks 0x2e8 (by decide) (by decide)).symm),
        (ks 0x60 (by decide) (by decide)).trans (h60.trans (ks 0x2b8 (by decide) (by decide)).symm),
        (ks 0x68 (by decide) (by decide)).trans (h68.trans (ks 0x300 (by decide) (by decide)).symm)⟩,
      by rw [s50, s48]; exact hann, ?_, (ks 0x90 (by decide) (by decide)).trans hrate,
      ⟨(ks 0xa8 (by decide) (by decide)).trans hhc, by rw [s58]; exact hhv.2⟩,
      ⟨b2, b3, b4, b5, ?_, ?_, ?_, ?_, rfl⟩,
      evec_move hxi (hO.wk6 hf (by decide) (by decide)) (bsub _ fun b hb => by simp [hb]),
      ⟨rows_move6 hrows (wk3_6 s310 s318 s320) (bsub _ fun b hb => by simp [hb]), s30.trans s318.symm,
        s38.trans hlen, by rw [sb8, s318, hlen, shl48_6]⟩,
      layout_move hlay (hO.wk6 hf (by decide) (by decide)) (bsub _ fun b hb => by simp [Cut.Bk.toB, hb]),
      hO.words_keep hwd hf fun a ha => by obtain ⟨o, ho, e⟩ := hw6 a ha; omega⟩,
    ?_, ⟨hrun.setTs6 evs t5, hts, htsF, hrun.b.a.evs_length hts⟩, ⟨by decide, by rw [e16], by rw [e21, s318]; simp⟩,
    e23.trans hslot, sB, hood.keep (fun o ho => ?_) (bsub _ fun b hb => by simp [Cut.Bk.toB, hb]), ⟨?_, ?_⟩,
    hO.tr_keep htr hf fun a ha => ⟨(hO.w6_stk ha).1, by obtain ⟨o, ho, e⟩ := hw6 a ha; omega⟩, ?_⟩
  · -- `table_rows`' buffer
    rw [ks 0x88 (by decide) (by decide)]
    refine hrb.keep (bsub _ fun b hb => by simp [Cut.Bk.toB, hb]) ?_
    obtain ⟨-, hbuf, -⟩ := hrb
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, hbe, hba, hbs⟩
    · omega
    · have := heapAt_bnd hheap b (by simp [Cut.Bk.toB, hbe])
      have := le_alignSize 48
      omega
  · exact evec_move hbp (hO.wk6 hf (by decide) (by decide)) (bsub _ fun b hb => mB b (by tauto))
  · exact evec_move hpt (hO.wk6 hf (by decide) (by decide)) (bsub _ fun b hb => mB b (by tauto))
  · exact formVecs_move hfm (hO.wk6 hf (by decide) (by decide)) (bsub _ fun b hb => mB b (by tauto))
  · exact evec_move htt (hO.wk6 hf (by decide) (by decide)) (bsub _ fun b hb => mB b (by tauto))
  · -- the root
    refine Rv64mc.Proof.Transcript.digest_keep hroot fun y h1 h2 => hO.keep6 hf (lo := 0x260) (hi := 0x310)
      (by decide) ?_ ?_
    · rw [hO.sl_eq, toNat_alignToDword, hO.sl_toNat (by decide)] at h1; omega
    · rw [hO.sl_eq, hO.sl_toNat (by decide)] at h2; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> exact ks _ (by decide) (by decide)
  · -- the claims at `0x328`
    have e0 : Model.tableClaimsRust (evs.take 0) = [] := by simp [Model.tableClaimsRust]
    show ColumnClaimsAtH M6 (Cut.sl V.R0 0x328) (v.bus.claims ++ Model.tableClaimsRust (evs.take 0)) b1
    rw [e0, List.append_nil]
    exact vec_move (sz := 48) (El := ColumnClaimAtH)
      (fun _ _ _ _ _ he hp hk hb' => columnClaim_move he (WK.of_rk hk hp) hb') (by decide) hcl
      (wk3_6 s328 s330 s338) (bsub _ fun b hb => mB b (.inl hb))
  · show M6.getMem (Cut.sl V.R0 0x328) = BitVec.ofNat 64 (Cut.capT v.bus (evs.take 0))
    rw [s328, hbc]
    simp [Cut.capT, tableClaimsCap]
  · -- the heap
    show Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M6
      ((k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bO ++ (b2 ++ b3 ++ b4 ++ b5)) ++ k.bX ++ k.bE ++ b1) 8
      (Cut.ocTables v.bus evs 0 0)
    rw [Cut.ocTables_zero]
    refine heapAt_perm6 (heapAt_stk hheap hf fun a ha => (hO.w6_stk ha).1) ?_
    simp only [Cut.Bk.toB, hbB]
    exact List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.wk3_6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wk3_6

/-- info: 'Rv64mc.ProofF.Walk.shl48_6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms shl48_6

/-- info: 'Rv64mc.ProofF.Walk.c6_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c6_of

end Rv64mc.ProofF.Walk
