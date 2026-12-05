/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.GkrNext

  **Part B22 of `verify_bus_balance`, the tail's end** (wave B2), labels 2062 to 2070: the next layer's head
  (`GInv` at 686) or the loop's end (`GkrOut` at 2071), and the part composed from `Vals`.

  ## Main results

  * `Vx.f6`: labels 2062 to 2070
  * `Vx.b22`: part B22, from `Vals` at 1946
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.GkrFree

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **A `Vec<E>`'s header and buffer** from `EVecAtH`: capacity, pointer, length, its one block, its scalars. -/
theorem evec_point {M : MachineState} {a : Word} {es : List E} {bs : List Hole}
    (h : EVecAtH M a (es.map Model.limbs) bs) :
    ∃ cap ptr, M.getMem a = BitVec.ofNat 64 cap ∧ M.getMem (a + 8#64) = ptr ∧
      M.getMem (a + 16#64) = BitVec.ofNat 64 es.length ∧ es.length ≤ cap ∧ cap < 2 ^ 64 ∧
      bs = eBuf ptr cap ∧ EsAt M ptr es := by
  obtain ⟨cap, ptr, buf, ebs, h1, h2, h3, h4, h5, -, h7, h8, h9, h10⟩ := h
  simp only [List.length_map] at h3 h4 h8 h9
  have hf : ebs.flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    exact (h9 k (by omega) hk).2
  refine ⟨cap, ptr, by simpa using h1, h2, h3, h4, h5, ?_, fun k hk => ?_⟩
  · rw [h10, hf, List.append_nil]
    rcases h7 with ⟨h0, rfl⟩ | ⟨hpos, b, rfl, hb1, hb2⟩
    · simp only [GenF.Layouts.E.byteSize] at h0
      simp [vBuf, show cap = 0 by omega]
    · simp only [GenF.Layouts.E.byteSize] at hpos hb2
      cases b
      simp_all [vBuf, show cap ≠ 0 by omega]
  · have := (h9 k hk (by omega)).1
    simpa [GenF.Layouts.E.byteSize] using this

/-- **`es` kept** where the bytes of their buffer's block, among `own`, are those of `M`. -/
theorem esAt_kn {M M' : MachineState} {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M' g live) {a : Word}
    {es : List E} {cap : Nat} {own : List Hole} (hle : es.length ≤ cap) (hin : ∀ e ∈ eBuf a cap, e ∈ live)
    (hE : EsAt M a es) (hs : ∀ e ∈ eBuf a cap, e ∈ own)
    (hk : ∀ e ∈ own, ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size → M'.getMem y = M.getMem y) :
    EsAt M' a es := by
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  rcases Nat.eq_zero_or_pos es.length with h0 | hpos
  · intro j hj; omega
  have hc0 : cap ≠ 0 := by omega
  have hmem : (⟨a.toNat, alignSize (16 * cap)⟩ : Hole) ∈ eBuf a cap := by simp [eBuf, vBuf, hc0]
  obtain ⟨c1, c2, -⟩ := allocAt_block hA (hin _ hmem)
  have hle' := le_alignSize (16 * cap)
  dsimp only at c1 c2
  exact esAt_keep (by omega) hE fun x h1 h2 => hk _ (hs _ hmem) x h1 (by dsimp only; omega)

theorem step_le {L : Nat} (h : 0 < L) : layerStep L ≤ L := by
  unfold layerStep; split <;> omega

theorem spent_all (L plen : Nat) : layerSpent L plen 13 = layerP L plen := by
  rw [← layerParts_sum]; rfl

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

set_option maxRecDepth 4000 in
/-- **Labels 2062 to 2070**: the next layer `L - step`, the values and the point moved to the loop's registers, to
`GInv (L - step)` at 686 or, at layer `0`, `GkrOut` at 2071. -/
theorem f6 {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {ys : List E} {ty : Model.TState}
    {vs' : List E} {liveV : List Hole} {regsV : Reg → Word} {mV mN : MachineState} {new : List Hole}
    (hV : Vals env l t bs live0 R0 m0 τ0 liveV regsV mV bL wb w b sh ct tc Ly vs pt ti c xs cl ch ys ty vs')
    (h : TU env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly pt.length (regsV .x10) (regsV .x18) vs' ys xs
      [] new ty mV mN ∧ regs .x24 = blocksPtr R0 m0 GenF.Layouts.Layout.count ∧
      regs .x9 = R0 .x12 ∧ regs .x20 = blocksPtr R0 m0 GenF.Layouts.Layout.pull ∧ regs .x8 = regs .x23)
    (hk : ∀ regs', GInv env l t bs live0 R0 m0 τ0 live regs' m bL wb w b sh ct tc (Ly - layerStep Ly) vs'
      (ys ++ xs) ty → Run p i Q ret top rest m0 1372 regs' m)
    (hx : ∀ regs', GkrOut env l t bs live0 R0 m0 τ0 live regs' m bL wb w b sh ct tc vs' (ys ++ xs) ty →
      Run p i Q ret top rest m0 4142 regs' m) :
    Run p i Q ret top rest m0 4124 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  obtain ⟨hu, h24, h9, h20, h8⟩ := h
  have hH := hV.model.1
  have ⟨hL0, hd⟩ := heads_layer hH
  have hd64 := gkr0_depth hH.1
  have hsl := step_le hL0
  have e158 : top + 18446744073709550472#64 = spOf R0 + 0x158#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e1f8 : top + 18446744073709550632#64 = spOf R0 + 0x1f8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e140 : top + 18446744073709550448#64 = spOf R0 + 0x140#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have k12 : m.getMem (top + 18446744073709550472#64) - m.getMem (top + 18446744073709550632#64) =
      BitVec.ofNat 64 (Ly - layerStep Ly) := by
    rw [e158, e1f8, hu.ts.ks 0x158 (by decide), hu.ts.ks 0x1f8 (by decide), hV.slots.layer.1, hV.y.1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have k140 : m.getMem (top + 18446744073709550448#64) = regsV .x10 := by rw [e140]; exact hu.r.2.2.2
  have hstep := step_some hV.model.2.1 hV.model.2.2
  have hyl := ys_ylen hV.model.2.1
  have hv3 : vs'.length = 3 := by rw [mapM_len _ _ hV.model.2.2]; exact hV.children.2.2.2.1
  obtain ⟨cap, ptr, n1, n2, n3, n4, n5, hnew, hE⟩ := evec_point hu.pt.1
  have n2' : mN.getMem (spOf R0 + 0x528#64) = ptr := by rw [← n2, BitVec.add_assoc]; rfl
  have n3' : mN.getMem (spOf R0 + 0x530#64) = BitVec.ofNat 64 (ys ++ xs).length := by
    rw [← n3, BitVec.add_assoc]; rfl
  have hcap : cap = (ys ++ xs).length := by
    have := congrArg BitVec.toNat (n1.symm.trans hu.pt.2)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt n5, Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have hc0 : m.getMem (spOf R0 + 0xc0#64) = BitVec.ofNat 64 cap := hu.hdr.1.trans n1
  have hc120 : m.getMem (spOf R0 + 0x120#64) = ptr := hu.hdr.2.1.trans n2'
  have hc0n : (m.getMem (spOf R0 + 0xc0#64)).toNat = cap := by rw [hc0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt n5]
  obtain ⟨hperm, ⟨τa, hpa⟩, ⟨τ, hpre, hbud⟩⟩ := hu.ts.tf.heap
  obtain ⟨g, hA, hpre2⟩ := hpre
  have hnl : ∀ e ∈ eBuf ptr cap, e ∈ live := fun e he => hperm.symm.subset (List.mem_append_left _
    (List.mem_append_right _ (by rw [List.nil_append, hnew]; exact he)))
  have hpt : BufLive live (m.getMem (spOf R0 + 0x120#64)) (ys ++ xs).length
      (m.getMem (spOf R0 + 0xc0#64)).toNat ∧ EsAt m (m.getMem (spOf R0 + 0x120#64)) (ys ++ xs) := by
    rw [hc0n, hc120]
    refine ⟨?_, esAt_kn hA n4 hnl hE (fun e he => by rw [hnew]; exact he) hu.ts.kn⟩
    rcases Nat.eq_zero_or_pos cap with h0 | hpos
    · exact .inl ⟨h0, by omega⟩
    · have hmem : (⟨ptr.toNat, alignSize (16 * cap)⟩ : Hole) ∈ eBuf ptr cap := by simp [vBuf, show cap ≠ 0 by omega]
      obtain ⟨-, -, a8⟩ := allocAt_block hA (hnl _ hmem)
      exact .inr ⟨hnl, n4, a8⟩
  have hperm' : live.Perm (bL ++ wb ++ eBuf (regsV .x10) (regs .x18).toNat ++
      eBuf (m.getMem (spOf R0 + 0x120#64)) (m.getMem (spOf R0 + 0xc0#64)).toNat ++ live0) := by
    rw [hc0n, hc120, hu.r.2.1, ← hnew]
    simpa only [List.nil_append] using hperm
  have hvals : BufLive live (regsV .x10) 3 (regs .x18).toNat ∧ EsAt m (regsV .x10) vs' := by
    rw [hu.r.2.1, ← hv3]; exact hu.ts.tf.lc.values
  have hsp := gkrP_step pt.length hL0 (Ly := Ly)
  have hsa := spent_all Ly pt.length
  have hR : regs .x2 = top + 18446744073709550128#64 := hu.ts.tf.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [1372, 4142] with [hL]
  all_goals subst hP
  all_goals simp only [k12, k140] at *
  · have hz : Ly - layerStep Ly = 0 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    refine hx _ ?_ hcd
    exact ⟨⟨(Tactic.rf_get_x2 ..).trans V.sp_eq.symm, hu.ts.tf.fr.frame, hu.ts.tf.fr.saved, hu.ts.tf.fr.proof⟩,
      ⟨hu.ts.tf.lc.ta, (Tactic.rf_get_x25 ..).trans hu.ts.tf.res, (Tactic.rf_get_x27 ..).trans hu.ts.tf.la,
        hu.ts.tf.lc.lm, hu.ts.tf.lc.lb, hu.ts.tf.lc.beta, hu.ts.tf.lc.weights, hu.ts.tf.lc.layouts,
        ⟨(Tactic.rf_get_x26 ..).trans hu.ts.tf.alloc, hu.ts.tf.lc.alloc8⟩,
        ⟨(Tactic.rf_get_x21 ..).trans hu.ts.tf.push, (Tactic.rf_get_x19 ..).trans hu.r.2.2.1⟩, hu.ts.tf.lc.lens⟩,
      ⟨(Tactic.rf_get_x20 ..).trans h20, (Tactic.rf_get_x24 ..).trans h24⟩, (Tactic.rf_get_x9 ..).trans h9,
      hu.ts.tf.lc.count, (Tactic.rf_get_x8 ..).trans (h8.trans (hu.hdr.2.2.trans n3')), hpt,
      hc0.trans (by rw [hcap]), ⟨(Tactic.rf_get_x11 ..).trans hu.r.1, hv3⟩,
      by rw [Tactic.rf_get_x23, Tactic.rf_get_x18]; exact hvals,
      ⟨by rw [Tactic.rf_get_x23, Tactic.rf_get_x18]; simpa only [List.append_assoc] using hperm', ⟨τa, hpa⟩,
        ⟨τ, ⟨g, hA, hpre2⟩, by omega⟩⟩, hu.ts.tf.transcript, ⟨hH.1, (heads_next _ _ _ _ hH.2 hstep).2 hz⟩⟩
  · have hpos : 0 < Ly - layerStep Ly := by
      rcases Nat.eq_zero_or_pos (Ly - layerStep Ly) with h0 | h0
      · rw [h0] at hc; exact absurd rfl hc
      · exact h0
    have hmem := (heads_next _ _ _ _ hH.2 hstep).1 hpos
    have hlen := (heads_inv _ _ _ _ hmem).2.1
    simp only [List.length_nil, Nat.add_zero] at hlen hd
    refine hk _ ?_ hcd
    exact ⟨⟨(Tactic.rf_get_x2 ..).trans V.sp_eq.symm, hu.ts.tf.fr.frame, hu.ts.tf.fr.saved, hu.ts.tf.fr.proof⟩,
      ⟨hu.ts.tf.lc.ta, (Tactic.rf_get_x25 ..).trans hu.ts.tf.res, (Tactic.rf_get_x27 ..).trans hu.ts.tf.la,
        hu.ts.tf.lc.lm, hu.ts.tf.lc.lb, hu.ts.tf.lc.beta, hu.ts.tf.lc.weights, hu.ts.tf.lc.layouts,
        ⟨(Tactic.rf_get_x26 ..).trans hu.ts.tf.alloc, hu.ts.tf.lc.alloc8⟩,
        ⟨(Tactic.rf_get_x21 ..).trans hu.ts.tf.push, (Tactic.rf_get_x19 ..).trans hu.r.2.2.1⟩, hu.ts.tf.lc.lens⟩,
      hu.ts.tf.lc.consts, hu.ts.tf.lc.ptrs, (Tactic.rf_get_x9 ..).trans h9, hu.ts.tf.lc.count, Tactic.rf_get_x12 ..,
      ⟨(Tactic.rf_get_x11 ..).trans hu.r.1, hv3⟩, by rw [Tactic.rf_get_x13, Tactic.rf_get_x10]; exact hvals,
      (Tactic.rf_get_x8 ..).trans (h8.trans (hu.hdr.2.2.trans n3')), hpt, hc0.trans (by rw [hcap]),
      by rw [Tactic.rf_get_x13, Tactic.rf_get_x10]; exact hperm', ⟨τa, hpa⟩,
      ⟨τ, ⟨g, hA, hpre2⟩, by
        rw [show (ys ++ xs).length = pt.length + layerStep Ly by omega]; omega⟩,
      hu.ts.tf.transcript, ⟨hH.1, hmem⟩⟩

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
/-- **Part B22** (labels 1946 to 2070): from `Vals`, the old values, the old point, `y`, `x`, the children and the
equalities freed and `point = [y, x].concat()`, to `GInv (L - step)` at 686 or, at layer `0`, `GkrOut` at 2071. -/
theorem b22 {nD nC : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    (hCV : ConcatVecEC env p L.sliceVecE_AsConcatE_Concat.idx nC) (hnC : 0x5d0 + nC ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {ys : List E} {ty : Model.TState}
    {vs' : List E} (h : Vals env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch ys ty vs')
    (hk : ∀ live' regs' m', GInv env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc (Ly - layerStep Ly) vs'
      (ys ++ xs) ty → Run p i Q ret top rest m0 1372 regs' m')
    (hx : ∀ live' regs' m', GkrOut env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc vs' (ys ++ xs) ty →
      Run p i Q ret top rest m0 4142 regs' m') :
    Run p i Q ret top rest m0 3892 regs m :=
  V.f1 hDe hnD h fun _ _ _ h1 =>
  V.f2a hCV hnC h h1 fun _ _ _ _ h2 =>
  V.f2b hDe hnD h h2 fun _ _ _ h3 =>
  V.f3a hDe hnD h h3 fun _ _ _ h4 =>
  V.f3b hDe hnD h h4.1 h4.2 fun _ _ _ h5 =>
  V.f4a h h5.1 h5.2 fun _ h6 =>
  V.f4 hDe hnD h h6 fun _ _ _ h7 =>
  V.f5a hDe hnD h h7 fun _ _ _ h8 =>
  V.f5b hDe hnD h h8 fun _ _ _ h9 =>
  V.f6 h h9 (fun _ h10 => hk _ _ _ h10) (fun _ h10 => hx _ _ _ h10)

end Vx

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.b22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Vx.b22

end Rv64mc.ProofF.Bus.VerifyBusBalance
