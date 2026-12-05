/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.GkrFree

  **Part B22 of `verify_bus_balance`, the tail's last frees** (wave B2), labels 2020 to 2070: the children's loop,
  the children's `Vec` and the equalities freed, then the next layer's head (`GInv` at 686) or the loop's end
  (`GkrOut` at 2071).

  ## Main results

  * `Vx.f4`: the children's loop (`f4b` its body, `f4c` its latch)
  * `Vx.f5a`, `Vx.f5b`: the children's `Vec` and the equalities freed
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.GkrTail

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **The children's loop's body** (labels 2022 to 2033): child `j`'s buffer freed (skipped at capacity `0`), to
`TC (j + 1) j` at 2020. -/
theorem f4b {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {ys : List E} {ty : Model.TState}
    {vs' : List E} {liveV : List Hole} {regsV : Reg → Word} {mV mN : MachineState} {new : List Hole} {j : Nat}
    (hj : j < 3)
    (hV : Vals env l t bs live0 R0 m0 τ0 liveV regsV mV bL wb w b sh ct tc Ly vs pt ti c xs cl ch ys ty vs')
    (h : TC env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly pt.length (regsV .x10) (regsV .x18) vs' ys xs j j
      new ty mV mN)
    (hk : ∀ live' regs' m', TC env l bs live0 R0 m0 τ0 live' regs' m' bL wb w b ct Ly pt.length
      (regsV .x10) (regsV .x18) vs' ys xs (j + 1) j new ty mV mN → Run p i Q ret top rest m0 4040 regs' m') :
    Run p i Q ret top rest m0 4044 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hae := V.hae
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have hS : ∀ c ∈ tS2, c < 0x5d0 ∧ c % 8 = 0 := by decide
  have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have k150 : m.getMem (top + 18446744073709550464#64) = allocW env + 8#64 := by
    rw [e150]; exact h.tu.ts.tf.lc.alloc8
  set P := mV.getMem (spOf R0 + 0x148#64) with hPdef
  have hts := h.tu.ts
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := hts.tf.heap.budget
  have hc70 : 3 ≤ (mV.getMem (spOf R0 + 0x70#64)).toNat := hV.children.2.1
  have hVB : (⟨P.toNat, alignSize (GenF.Layouts.Vec.byteSize * (mV.getMem (spOf R0 + 0x70#64)).toNat)⟩ : Hole) ∈
      cbs mV P j ++ tOwn5 mV (spOf R0) pt.length := by
    simp [tOwn5, vBuf, show (mV.getMem (spOf R0 + 0x70#64)).toNat ≠ 0 by omega, hPdef]
  have hVBl := hts.tf.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _
    (List.mem_append_left _ hVB)))
  obtain ⟨v1, v2, v3⟩ := allocAt_block hA hVBl
  have hal := le_alignSize (GenF.Layouts.Vec.byteSize * (mV.getMem (spOf R0 + 0x70#64)).toNat)
  simp only [GenF.Layouts.Vec.byteSize] at hal v2
  dsimp only at v1 v2 v3
  have ad : ∀ d, d < 80 → (P + BitVec.ofNat 64 d).toNat = P.toNat + d := fun d hd => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have kv : ∀ d, d < 72 → m.getMem (P + BitVec.ofNat 64 d) = mV.getMem (P + BitVec.ofNat 64 d) := fun d hd =>
    hts.kb _ hVB _ (by dsimp only; rw [ad d (by omega)]; omega) (by
      dsimp only
      rw [ad d (by omega)]
      simp only [GenF.Layouts.Vec.byteSize]
      omega)
  have kcap : m.getMem (P + BitVec.ofNat 64 (24 * j)) = mV.getMem (P + BitVec.ofNat 64 (24 * j)) := kv _ (by omega)
  have kptr : m.getMem (P + BitVec.ofNat 64 (24 * j + 8)) = mV.getMem (P + BitVec.ofNat 64 (24 * j + 8)) :=
    kv _ (by omega)
  have eC : (P + BitVec.ofNat 64 (24 * j)).toNat = P.toNat + 24 * j := ad _ (by omega)
  have eP : (P + BitVec.ofNat 64 (24 * j + 8)).toNat = P.toNat + 24 * j + 8 := by rw [ad _ (by omega)]; omega
  have wC : inWindow (P + BitVec.ofNat 64 (24 * j + 8) + 18446744073709551608#64) 8 = true := by
    rw [cur_sub _ hj]; exact hw.heap (by omega) (by rw [eC]; omega)
  have aC : (P + BitVec.ofNat 64 (24 * j + 8) + 18446744073709551608#64).toNat % 8 = 0 := by
    rw [cur_sub _ hj, eC]; omega
  have wP : inWindow (P + BitVec.ofNat 64 (24 * j + 8)) 8 = true := hw.heap (by omega) (by rw [eP]; omega)
  have aP : (P + BitVec.ofNat 64 (24 * j + 8)).toNat % 8 = 0 := by rw [eP]; omega
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧
      regs .x8 = P + BitVec.ofNat 64 (24 * j + 8) ∧ regs .x20 = P + 80#64 :=
    ⟨h.tu.ts.tf.fr.sp.trans V.sp_eq, h.tu.ts.tf.alloc.trans hAW, h.r.2.2.1, h.r.2.2.2⟩
  rw [cbs_succ _ _ hj] at hts
  by_cases hz : mV.getMem (P + BitVec.ofNat 64 (24 * j)) = 0#64
  · have e0 : eBuf (mV.getMem (P + BitVec.ofNat 64 (24 * j + 8))) (mV.getMem (P + BitVec.ofNat 64 (24 * j))).toNat =
        [] := by simp [vBuf, hz]
    rw [e0, List.nil_append] at hts
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
    rv_introT hR
    rv_symTH hp stop [4040] with [hL]
    all_goals subst hP
    all_goals simp only [cur_sub _ hj, kcap, kptr] at *
    · exact hk _ _ _ ⟨TU.rg ⟨hts, h.tu.pt, h.tu.hdr, h.tu.r⟩ ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
        (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..) ((Tactic.rf_get_x26 ..).trans hR_2.symm) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x22 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x23 ..),
        (Tactic.rf_get_x24 ..).trans h.r.1, (Tactic.rf_get_x9 ..).trans h.r.2.1, Tactic.rf_get_x8 ..,
        Tactic.rf_get_x20 ..⟩ hcd
    · exact absurd hz hc
  · have hcap0 : (mV.getMem (P + BitVec.ofNat 64 (24 * j))).toNat ≠ 0 := fun e =>
      hz (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have eB : eBuf (mV.getMem (P + BitVec.ofNat 64 (24 * j + 8))) (mV.getMem (P + BitVec.ofNat 64 (24 * j))).toNat =
        [⟨(mV.getMem (P + BitVec.ofNat 64 (24 * j + 8))).toNat,
          alignSize (16 * (mV.getMem (P + BitVec.ofNat 64 (24 * j))).toNat)⟩] := by simp [vBuf, hcap0]
    rw [eB, List.singleton_append] at hts
    have hb : (⟨(mV.getMem (P + BitVec.ofNat 64 (24 * j + 8))).toNat,
        alignSize (16 * (mV.getMem (P + BitVec.ofNat 64 (24 * j))).toNat)⟩ : Hole) ∈ live :=
      hts.tf.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_cons_self ..))))
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hsh : (mV.getMem (P + BitVec.ofNat 64 (24 * j)) <<< 4).toNat =
        16 * (mV.getMem (P + BitVec.ofNat 64 (24 * j))).toNat := by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have := le_alignSize (16 * (mV.getMem (P + BitVec.ofNat 64 (24 * j))).toNat)
      dsimp only at c1 c2
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
    rv_introT hR
    rv_symTH hp stop [4040] with [hL, hnD, k150] using [hgD]
    all_goals subst hP
    all_goals simp only [cur_sub _ hj, kcap, kptr] at *
    all_goals try rw [← V.sp_eq] at hret1_14
    · exact absurd hc hz
    · have hstk := V.stk
      rw [toNat_neg (k := 1488) rfl (by omega)]; omega
    · exact V.static hts.tf.fr.frame
    · exact AllocAtS.intro hA
    · show alignSize (mV.getMem (P + BitVec.ofNat 64 (24 * j)) <<< 4).toNat = _
      rw [hsh]
    · have hf2 := (show FrameW _ _ m1 from hret1_14).setMem
        (v := MachineState.getMem m1 2684362760#64 - r1 .x11) (a := 2684362760#64)
        (StepW.static (by rw [i1]; rfl) (by rw [i1, (imgFacts hae).2.1]; decide))
      have kf := (V.ts_free hts (fun c hc => (hS c hc).1) hA hτg hτ hd (Nat.le_refl _) hf2
        hret1_18.get (regs' := regs) h.tu.ts.tf.fr.sp rfl rfl rfl rfl).2
      refine hk _ _ _ ⟨⟨(V.ts_free hts (fun c hc => (hS c hc).1) hA hτg hτ hd (Nat.le_refl _) hf2
        hret1_18.get ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
          ((Tactic.rf_get_x26 ..).trans hR_2.symm) (Tactic.rf_get_x21 ..)).1, h.tu.pt,
        ⟨(kf 0xc0 (by decide)).trans h.tu.hdr.1, (kf 0x120 (by decide)).trans
        h.tu.hdr.2.1, (Tactic.rf_get_x23 ..).trans h.tu.hdr.2.2⟩,
        ⟨(Tactic.rf_get_x22 ..).trans h.tu.r.1, (Tactic.rf_get_x18 ..).trans h.tu.r.2.1,
          (Tactic.rf_get_x19 ..).trans h.tu.r.2.2.1, (kf 0x140 (by decide)).trans h.tu.r.2.2.2⟩⟩,
        (Tactic.rf_get_x24 ..).trans h.r.1, (Tactic.rf_get_x9 ..).trans h.r.2.1, Tactic.rf_get_x8 ..,
        Tactic.rf_get_x20 ..⟩ ?_
      simp only [MachineState.code_setMem]; rw [hret1_19]; exact hcd

set_option maxRecDepth 4000 in
/-- **The children's loop's latch** (labels 2020, 2021): the cursor moved to child `k + 1`, to `TC (k + 1) (k + 1)`
at 2022 or, after the third child, to `TU` at 2034. -/
theorem f4c {bL wb : List Hole} {w : List E} {b ct : E} {Ly plen : Nat} {vp vq : Word} {vs ys xs : List E}
    {new : List Hole} {tt : Model.TState} {mV mN : MachineState} {k : Nat} (hk3 : k < 3)
    (h : TC env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly plen vp vq vs ys xs (k + 1) k new tt mV mN)
    (hk1 : ∀ regs', k + 1 < 3 → TC env l bs live0 R0 m0 τ0 live regs' m bL wb w b ct Ly plen vp vq vs ys xs (k + 1)
      (k + 1) new tt mV mN → Run p i Q ret top rest m0 4044 regs' m)
    (hk2 : ∀ regs', TU env l bs live0 R0 m0 τ0 live regs' m bL wb w b ct Ly plen vp vq vs ys xs
      (tOwn5 mV (spOf R0) plen) new tt mV mN ∧
      regs' .x24 = blocksPtr R0 m0 GenF.Layouts.Layout.count ∧ regs' .x9 = R0 .x12 →
      Run p i Q ret top rest m0 4068 regs' m) :
    Run p i Q ret top rest m0 4040 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hR : regs .x2 = top + 18446744073709550128#64 ∧
      regs .x8 = mV.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * k + 8) ∧
      regs .x20 = mV.getMem (spOf R0 + 0x148#64) + 80#64 :=
    ⟨h.tu.ts.tf.fr.sp.trans V.sp_eq, h.r.2.2.1, h.r.2.2.2⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4044, 4068] with [hL]
  all_goals subst hP
  all_goals simp only [cur_next _ hk3, cur_end _ hk3] at *
  · have hu := h.tu
    rw [hc, cbs_three, List.nil_append] at hu
    exact hk2 _ ⟨TU.rg hu ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x23 ..), (Tactic.rf_get_x24 ..).trans h.r.1,
      (Tactic.rf_get_x9 ..).trans h.r.2.1⟩ hcd
  · exact hk1 _ (by omega) ⟨TU.rg h.tu ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x27 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x23 ..), (Tactic.rf_get_x24 ..).trans h.r.1,
      (Tactic.rf_get_x9 ..).trans h.r.2.1, Tactic.rf_get_x8 .., Tactic.rf_get_x20 ..⟩ hcd

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
/-- **The children's loop** (labels 2020 to 2033): from `TC 0 0` at 2022, the three children's buffers freed, to
`TU` at 2034. -/
theorem f4 {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {ys : List E} {ty : Model.TState}
    {vs' : List E} {liveV : List Hole} {regsV : Reg → Word} {mV mN : MachineState} {new : List Hole}
    (hV : Vals env l t bs live0 R0 m0 τ0 liveV regsV mV bL wb w b sh ct tc Ly vs pt ti c xs cl ch ys ty vs')
    (h : TC env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly pt.length (regsV .x10) (regsV .x18) vs' ys xs 0 0
      new ty mV mN)
    (hk : ∀ live' regs' m', TU env l bs live0 R0 m0 τ0 live' regs' m' bL wb w b ct Ly pt.length (regsV .x10)
      (regsV .x18) vs' ys xs (tOwn5 mV (spOf R0) pt.length) new ty mV mN ∧
      regs' .x24 = blocksPtr R0 m0 GenF.Layouts.Layout.count ∧ regs' .x9 = R0 .x12 →
      Run p i Q ret top rest m0 4068 regs' m') :
    Run p i Q ret top rest m0 4044 regs m := by
  suffices H : ∀ n j, 3 - j = n → j < 3 → ∀ live regs m, TC env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly
      pt.length (regsV .x10) (regsV .x18) vs' ys xs j j new ty mV mN → Run p i Q ret top rest m0 4044 regs m from
    H 3 0 rfl (by decide) _ _ _ h
  intro n
  induction n with
  | zero => intro j hn hj; omega
  | succ n ih =>
    intro j hn hj live regs m hc
    exact V.f4b hDe hnD hj hV hc fun live' regs' m' h' =>
      V.f4c hj h' (fun regs'' hlt h'' => ih (j + 1) (by omega) hlt _ _ _ h'') (fun regs'' h'' => hk _ _ _ h'')

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 2034 to 2046**: the children's `Vec` freed (capacity at least `3`), to 2047. -/
theorem f5a {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {ys : List E} {ty : Model.TState}
    {vs' : List E} {liveV : List Hole} {regsV : Reg → Word} {mV mN : MachineState} {new : List Hole}
    (hV : Vals env l t bs live0 R0 m0 τ0 liveV regsV mV bL wb w b sh ct tc Ly vs pt ti c xs cl ch ys ty vs')
    (h : TU env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly pt.length (regsV .x10) (regsV .x18) vs' ys xs
      (tOwn5 mV (spOf R0) pt.length) new ty mV mN ∧
      regs .x24 = blocksPtr R0 m0 GenF.Layouts.Layout.count ∧ regs .x9 = R0 .x12)
    (hk : ∀ live' regs' m', TU env l bs live0 R0 m0 τ0 live' regs' m' bL wb w b ct Ly pt.length (regsV .x10)
      (regsV .x18) vs' ys xs (vBuf GenF.Layouts.OptionE.byteSize (mV.getMem (spOf R0 + 0x40#64)) pt.length) new ty
      mV mN ∧ regs' .x24 = blocksPtr R0 m0 GenF.Layouts.Layout.count ∧ regs' .x9 = R0 .x12 →
      Run p i Q ret top rest m0 4094 regs' m') :
    Run p i Q ret top rest m0 4068 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hae := V.hae
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have hS : ∀ c ∈ tS2, c < 0x5d0 ∧ c % 8 = 0 := by decide
  have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  obtain ⟨hu, h24, h9⟩ := h
  have e70 : top + 18446744073709550240#64 = spOf R0 + 0x70#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e148 : top + 18446744073709550456#64 = spOf R0 + 0x148#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have k70 : m.getMem (spOf R0 + 0x70#64) = mV.getMem (spOf R0 + 0x70#64) := hu.ts.ks 0x70 (by decide)
  have k148 : m.getMem (spOf R0 + 0x148#64) = mV.getMem (spOf R0 + 0x148#64) := hu.ts.ks 0x148 (by decide)
  have hc70 : 3 ≤ (mV.getMem (spOf R0 + 0x70#64)).toNat := hV.children.2.1
  have hts := hu.ts
  have eB : vBuf GenF.Layouts.Vec.byteSize (mV.getMem (spOf R0 + 0x148#64)) (mV.getMem (spOf R0 + 0x70#64)).toNat =
      [⟨(mV.getMem (spOf R0 + 0x148#64)).toNat,
        alignSize (GenF.Layouts.Vec.byteSize * (mV.getMem (spOf R0 + 0x70#64)).toNat)⟩] := by
    simp [vBuf, show (mV.getMem (spOf R0 + 0x70#64)).toNat ≠ 0 by omega]
  rw [tOwn5, eB, List.singleton_append] at hts
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := hts.tf.heap.budget
  have hb : (⟨(mV.getMem (spOf R0 + 0x148#64)).toNat,
      alignSize (GenF.Layouts.Vec.byteSize * (mV.getMem (spOf R0 + 0x70#64)).toNat)⟩ : Hole) ∈ live :=
    hts.tf.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_cons_self ..))))
  obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
  have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
  have hsz : ((mV.getMem (spOf R0 + 0x70#64) <<< 4) + (mV.getMem (spOf R0 + 0x70#64) <<< 3)).toNat =
      24 * (mV.getMem (spOf R0 + 0x70#64)).toNat := by
    obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
    have := le_alignSize (GenF.Layouts.Vec.byteSize * (mV.getMem (spOf R0 + 0x70#64)).toNat)
    simp only [GenF.Layouts.Vec.byteSize] at this c2
    dsimp only at c1 c2
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  have hz' : ¬ m.getMem (top + 18446744073709550240#64) = 0#64 := by
    rw [e70, k70]; intro h0; rw [h0] at hc70; simp at hc70
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 :=
    ⟨hu.ts.tf.fr.sp.trans V.sp_eq, hu.ts.tf.alloc.trans hAW⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4094] with [hL, hnD, hz'] using [hgD]
  all_goals subst hP
  all_goals simp only [e70, e148, e150, k70, k148] at *
  all_goals try rw [← V.sp_eq] at hret1_14
  · exact absurd hc hz'
  · have hstk := V.stk
    rw [toNat_neg (k := 1488) rfl (by omega)]; omega
  · exact V.static hts.tf.fr.frame
  · exact AllocAtS.intro hA
  · rw [hu.ts.tf.lc.alloc8, hAW, i1]; rfl
  · rw [hsz]
  · have hf2 := (show FrameW _ _ m1 from hret1_14).setMem
      (v := MachineState.getMem m1 2684362760#64 - r1 .x11) (a := 2684362760#64)
      (StepW.static (by rw [i1]; rfl) (by rw [i1, (imgFacts hae).2.1]; decide))
    have kf := (V.ts_free hts (fun c hc => (hS c hc).1) hA hτg hτ hd (Nat.le_refl _) hf2
      hret1_18.get (regs' := regs) hu.ts.tf.fr.sp rfl rfl rfl rfl).2
    refine hk _ _ _ ⟨⟨(V.ts_free hts (fun c hc => (hS c hc).1) hA hτg hτ hd (Nat.le_refl _) hf2
      hret1_18.get ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
        ((Tactic.rf_get_x26 ..).trans (hu.ts.tf.alloc.trans hAW).symm) (Tactic.rf_get_x21 ..)).1, hu.pt,
      ⟨(kf 0xc0 (by decide)).trans hu.hdr.1, (kf 0x120 (by decide)).trans
      hu.hdr.2.1, (Tactic.rf_get_x23 ..).trans hu.hdr.2.2⟩,
      ⟨(Tactic.rf_get_x22 ..).trans hu.r.1, (Tactic.rf_get_x18 ..).trans hu.r.2.1,
        (Tactic.rf_get_x19 ..).trans hu.r.2.2.1, (kf 0x140 (by decide)).trans hu.r.2.2.2⟩⟩,
      (Tactic.rf_get_x24 ..).trans h24, (Tactic.rf_get_x9 ..).trans h9⟩ ?_
    simp only [MachineState.code_setMem]; rw [hret1_19]; exact hcd

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 2047 to 2061**: the pull pointer loaded, the new point's length moved to `x8`, the equalities freed
(skipped at length `0`), to 2062 with nothing of the layer's own left. -/
theorem f5b {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {ys : List E} {ty : Model.TState}
    {vs' : List E} {liveV : List Hole} {regsV : Reg → Word} {mV mN : MachineState} {new : List Hole}
    (hV : Vals env l t bs live0 R0 m0 τ0 liveV regsV mV bL wb w b sh ct tc Ly vs pt ti c xs cl ch ys ty vs')
    (h : TU env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly pt.length (regsV .x10) (regsV .x18) vs' ys xs
      (vBuf GenF.Layouts.OptionE.byteSize (mV.getMem (spOf R0 + 0x40#64)) pt.length) new ty mV mN ∧
      regs .x24 = blocksPtr R0 m0 GenF.Layouts.Layout.count ∧ regs .x9 = R0 .x12)
    (hk : ∀ live' regs' m', TU env l bs live0 R0 m0 τ0 live' regs' m' bL wb w b ct Ly pt.length (regsV .x10)
      (regsV .x18) vs' ys xs [] new ty mV mN ∧ regs' .x24 = blocksPtr R0 m0 GenF.Layouts.Layout.count ∧
      regs' .x9 = R0 .x12 ∧ regs' .x20 = blocksPtr R0 m0 GenF.Layouts.Layout.pull ∧ regs' .x8 = regs' .x23 →
      Run p i Q ret top rest m0 4124 regs' m') :
    Run p i Q ret top rest m0 4094 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hae := V.hae
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have hS : ∀ c ∈ tS2, c < 0x5d0 ∧ c % 8 = 0 := by decide
  have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  obtain ⟨hu, h24, h9⟩ := h
  have e98 : top + 18446744073709550280#64 = spOf R0 + 0x98#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e80 : top + 18446744073709550256#64 = spOf R0 + 0x80#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e40 : top + 18446744073709550192#64 = spOf R0 + 0x40#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have k80 : m.getMem (spOf R0 + 0x80#64) = BitVec.ofNat 64 pt.length :=
    (hu.ts.ks 0x80 (by decide)).trans hV.slots.eqs.1
  have k40 : m.getMem (spOf R0 + 0x40#64) = mV.getMem (spOf R0 + 0x40#64) := hu.ts.ks 0x40 (by decide)
  have k98 := hu.ts.tf.lc.ptrs.1
  have hts := hu.ts
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 :=
    ⟨hu.ts.tf.fr.sp.trans V.sp_eq, hu.ts.tf.alloc.trans hAW⟩
  by_cases hz : pt.length = 0
  · have e0 : vBuf GenF.Layouts.OptionE.byteSize (mV.getMem (spOf R0 + 0x40#64)) pt.length = [] := by
      simp [vBuf, hz]
    rw [e0] at hts
    have hz' : m.getMem (top + 18446744073709550256#64) = 0#64 := by rw [e80, k80, hz]
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [4124] with [hL, hz']
    all_goals subst hP
    all_goals simp only [e98, e80, e40] at *
    · refine hk _ _ _ ⟨TU.rg ⟨hts, hu.pt, hu.hdr, hu.r⟩ ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
        (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..) ((Tactic.rf_get_x26 ..).trans (hu.ts.tf.alloc.trans hAW).symm)
        (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..)
        (Tactic.rf_get_x23 ..), (Tactic.rf_get_x24 ..).trans h24, (Tactic.rf_get_x9 ..).trans h9,
        (Tactic.rf_get_x20 ..).trans k98, (Tactic.rf_get_x8 ..).trans (Tactic.rf_get_x23 ..).symm⟩ hcd
    · exact absurd hz' hc
  · have eB : vBuf GenF.Layouts.OptionE.byteSize (mV.getMem (spOf R0 + 0x40#64)) pt.length =
        [⟨(mV.getMem (spOf R0 + 0x40#64)).toNat, alignSize (GenF.Layouts.OptionE.byteSize * pt.length)⟩] := by
      simp [vBuf, hz]
    rw [eB] at hts
    obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := hts.tf.heap.budget
    have hb : (⟨(mV.getMem (spOf R0 + 0x40#64)).toNat, alignSize (GenF.Layouts.OptionE.byteSize * pt.length)⟩ :
        Hole) ∈ live := hts.tf.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_cons_self ..))))
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hlt : 24 * pt.length < 2 ^ 64 := by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have := le_alignSize (GenF.Layouts.OptionE.byteSize * pt.length)
      simp only [GenF.Layouts.OptionE.byteSize] at this c2
      dsimp only at c1 c2
      omega
    have hsz : ((BitVec.ofNat 64 pt.length <<< 4) + (BitVec.ofNat 64 pt.length <<< 3)).toNat = 24 * pt.length := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hz' : ¬ m.getMem (top + 18446744073709550256#64) = 0#64 := by
      rw [e80, k80]; intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact hz this
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_introT hR
    rv_symTH hp stop [4124] with [hL, hnD, hz'] using [hgD]
    all_goals subst hP
    all_goals simp only [e98, e80, e40, e150, k80, k40] at *
    all_goals try rw [← V.sp_eq] at hret1_14
    · exact absurd hc hz'
    · have hstk := V.stk
      rw [toNat_neg (k := 1488) rfl (by omega)]; omega
    · exact V.static hts.tf.fr.frame
    · exact AllocAtS.intro hA
    · rw [hu.ts.tf.lc.alloc8, hAW, i1]; rfl
    · rw [hsz]
    · have hf2 := (show FrameW _ _ m1 from hret1_14).setMem
        (v := MachineState.getMem m1 2684362760#64 - r1 .x11) (a := 2684362760#64)
        (StepW.static (by rw [i1]; rfl) (by rw [i1, (imgFacts hae).2.1]; decide))
      have kf := (V.ts_free hts (fun c hc => (hS c hc).1) hA hτg hτ hd (Nat.le_refl _) hf2
        hret1_18.get (regs' := regs) hu.ts.tf.fr.sp rfl rfl rfl rfl).2
      refine hk _ _ _ ⟨⟨(V.ts_free hts (fun c hc => (hS c hc).1) hA hτg hτ hd (Nat.le_refl _) hf2
        hret1_18.get ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
          ((Tactic.rf_get_x26 ..).trans (hu.ts.tf.alloc.trans hAW).symm) (Tactic.rf_get_x21 ..)).1, hu.pt,
        ⟨(kf 0xc0 (by decide)).trans hu.hdr.1, (kf 0x120 (by decide)).trans hu.hdr.2.1,
          (Tactic.rf_get_x23 ..).trans hu.hdr.2.2⟩,
        ⟨(Tactic.rf_get_x22 ..).trans hu.r.1, (Tactic.rf_get_x18 ..).trans hu.r.2.1,
          (Tactic.rf_get_x19 ..).trans hu.r.2.2.1, (kf 0x140 (by decide)).trans hu.r.2.2.2⟩⟩,
        (Tactic.rf_get_x24 ..).trans h24, (Tactic.rf_get_x9 ..).trans h9, (Tactic.rf_get_x20 ..).trans k98,
        (Tactic.rf_get_x8 ..).trans (Tactic.rf_get_x23 ..).symm⟩ ?_
      simp only [MachineState.code_setMem]; rw [hret1_19]; exact hcd

end Vx

end Rv64mc.ProofF.Bus.VerifyBusBalance
