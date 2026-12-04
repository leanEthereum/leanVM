/-
  Rv64mcFaithful.ProofF.Keccak.NextWeights.AfterAlloc

  **`from_iter` after the allocator returns** (label 40): the allocation's `Err` halts only without room for `nwP`,
  its `Ok` hands over to `mid` at label 51 (`after_alloc`). The context is the one `total`'s executor run leaves at
  the allocator's return, its facts restated as hypotheses so that the two runs are separate declarations.

  ## Main results

  * `after_alloc`
-/

import Rv64mcFaithful.ProofF.Keccak.NextWeights.Mid
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs

namespace Rv64mc.ProofF.Keccak.NextWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Spec.Field
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW)
open Rv64mc.ProofF.Shared.Contracts (ClmulC)
open Rv64mc.GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter (Link tmpl)

-- three executor runs: the return to the branch, `Err` to `halt`, `Ok` to the hand-off to `mid`
set_option maxHeartbeats 830000 in
-- the register files of the runs carry the range's length as the code computes it
set_option maxRecDepth 20000 in
-- one rewrite list for every goal a run leaves, each goal using part of it
set_option linter.unusedSimpArgs false in
set_option rv_sym.heap true in
/-- **From the allocator's return** (label 40): `Err` halts without room, `Ok` runs the loop to the exit. -/
theorem after_alloc
    {env : EnvH}
    {p : Lprog (Op Reg) Reg}
    {i needC need : ℕ}
    {L : Link}
    (hae : env.alloc = AllocEnv.image)
    (hp : p[i]? = some (tmpl L))
    (hL : Link.WF p L)
    (hD : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 2684362760#64)
    (hhalt : HaltH env p L.halt.idx)
    (hC : ClmulC env p L.clmul.idx needC)
    (hn : 176 + needC ≤ need)
    {ws zs : List E}
    {zbs : List Hole}
    {s e : ℕ}
    {live : List Hole}
    {τ : ℕ}
    {Q : State rvIsa → Prop}
    {rest : List Frame}
    {regs : rvIsa.Reg → Word}
    {m : rvIsa.M}
    (hslot :
      (regs Reg.x2).toNat ≤ (regs Reg.x10).toNat ∧
        (regs Reg.x10).toNat + GenF.Layouts.Vec.byteSize ≤ 3221225472 ∧ (regs Reg.x10).toNat % 8 = 0)
    (hit : StableAt live (regs Reg.x2) (regs Reg.x11) 32)
    (hwsS : StableAt live (regs Reg.x2) (MachineState.getMem m (regs Reg.x11)) (GenF.Layouts.E.byteSize * 25))
    (hws : ws.length = 25)
    (hwsA : EListAt m (MachineState.getMem m (regs Reg.x11)) (List.map Model.limbs ws))
    (hVS : StableAt live (regs Reg.x2) (MachineState.getMem m (regs Reg.x11 + 8#64)) GenF.Layouts.Vec.byteSize)
    (hzV : EVecAtH m (MachineState.getMem m (regs Reg.x11 + 8#64)) (List.map Model.limbs zs) zbs)
    (hzbs : ∀ b ∈ zbs, b ∈ live)
    (hz64 : 64 ≤ zs.length)
    (hs : MachineState.getMem m (regs Reg.x11 + 16#64) = BitVec.ofNat 64 s)
    (hs64 : s < 2 ^ 64)
    (he : MachineState.getMem m (regs Reg.x11 + 24#64) = BitVec.ofNat 64 e)
    (he1600 : e ≤ 1600)
    {g : LHeap}
    (hA0 : AllocAt env.alloc m g live)
    (hτ : g.list.hi ≤ τ)
    (hW : WindowsH env (regs Reg.x2) m)
    (hstk : env.stackLimit.toNat + need ≤ (regs Reg.x2).toNat)
    (hal : (regs Reg.x2).toNat % 16 = 0)
    (hstop :
      ∀ (fr : Frame) (st : List Frame) (r' : rvIsa.Reg → Word) (m' : rvIsa.M),
        (fun _ _ regs m r' m' =>
              (fun regs m r' m' => HeapStop env.alloc τ ((fun _ _ => nwP s e) regs m) regs m r' m') regs m r' m')
            (regs Reg.x1) (regs Reg.x2) regs m r' m' →
          rvIsa.accept p stmtCtx { «stack» := fr :: st, regs := r', m := m' } →
            Q { «stack» := fr :: st, regs := r', m := m' })
    (hk :
      ∀ (r' : rvIsa.Reg → Word) (m' : rvIsa.M),
        HoldsTH.post env
            (fun regs m r' m' =>
              HeapPost env.alloc live [] τ ((fun _ _ => nwP s e) regs m) (NwPost ws zs s e live [] τ regs m r' m') m')
            (HeapW env live [] NwOut) (regs Reg.x1) (regs Reg.x2) regs m r' m' →
          rvIsa.Total p stmtCtx (WinOk p) Q { «stack» := rest, regs := r', m := m' })
    (hlive : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top)
    {r1 : rvIsa.Reg → Word}
    {m1 : rvIsa.M}
    (hret1_1 : r1 Reg.x2 = regs Reg.x2 + 18446744073709551440#64)
    (hret1_4 : r1 Reg.x18 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
    (hret1_14 :
      ∀ (a : Word),
        ¬AffW g.list.holes
              (updReg
                (Tactic.rf (regs Reg.x0) L.s1.hi (regs Reg.x2 + 18446744073709551440#64) (regs Reg.x3) (regs Reg.x4)
                 (regs Reg.x5) (regs Reg.x6) (regs Reg.x7) (MachineState.getMem m (regs Reg.x11 + 24#64)) (regs Reg.x11)
                  (regs Reg.x2 + 18446744073709551488#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) (8#64)
                  ((BinOp.ult.eval (MachineState.getMem m (regs Reg.x11 + 24#64))
                         (MachineState.getMem m (regs Reg.x11 + 24#64) - MachineState.getMem m (regs Reg.x11 + 16#64)) +
                        18446744073709551615#64 &&&
                      MachineState.getMem m (regs Reg.x11 + 24#64) - MachineState.getMem m (regs Reg.x11 + 16#64)) <<<
                    4)
                  (BinOp.ult.eval (0#64)
                    ((BinOp.ult.eval (MachineState.getMem m (regs Reg.x11 + 24#64))
                         (MachineState.getMem m (regs Reg.x11 + 24#64) - MachineState.getMem m (regs Reg.x11 + 16#64)) +
                          18446744073709551615#64 &&&
                        MachineState.getMem m (regs Reg.x11 + 24#64) - MachineState.getMem m (regs Reg.x11 + 16#64)) >>>
                      60))
                  (regs Reg.x15) (regs Reg.x16) (regs Reg.x17) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
                  (BinOp.ult.eval (MachineState.getMem m (regs Reg.x11 + 24#64))
                        (MachineState.getMem m (regs Reg.x11 + 24#64) - MachineState.getMem m (regs Reg.x11 + 16#64)) +
                      18446744073709551615#64 &&&
                    MachineState.getMem m (regs Reg.x11 + 24#64) - MachineState.getMem m (regs Reg.x11 + 16#64))
              (MachineState.getMem m (regs Reg.x11 + 16#64)) (regs Reg.x21) (regs Reg.x22) (regs Reg.x23) (regs Reg.x24)
               (regs Reg.x25) (regs Reg.x26) (regs Reg.x27) (regs Reg.x28) (regs Reg.x29) (regs Reg.x30) (regs Reg.x31))
                Reg.x1 (L.base + 160#64))
              ((((((((((((((MachineState.setMem m (regs Reg.x2 + 18446744073709551608#64) (regs Reg.x1)).setMem
                                                                (regs Reg.x2 + 18446744073709551600#64)
                                                                (regs Reg.x8)).setMem
                                                           (regs Reg.x2 + 18446744073709551592#64) (regs Reg.x9)).setMem
                                                        (regs Reg.x2 + 18446744073709551584#64) (regs Reg.x18)).setMem
                                                    (regs Reg.x2 + 18446744073709551576#64) (regs Reg.x19)).setMem
                                                (regs Reg.x2 + 18446744073709551568#64) (regs Reg.x20)).setMem
                                            (regs Reg.x2 + 18446744073709551560#64) (regs Reg.x21)).setMem
                                        (regs Reg.x2 + 18446744073709551552#64) (regs Reg.x22)).setMem
                                    (regs Reg.x2 + 18446744073709551544#64) (regs Reg.x23)).setMem
                                (regs Reg.x2 + 18446744073709551536#64) (regs Reg.x24)).setMem
                            (regs Reg.x2 + 18446744073709551528#64) (regs Reg.x25)).setMem
                        (regs Reg.x2 + 18446744073709551520#64) (regs Reg.x26)).setMem
                    (regs Reg.x2 + 18446744073709551512#64) (regs Reg.x27)).setMem
                (regs Reg.x2 + 18446744073709551456#64) (regs Reg.x10))
              a →
          MachineState.getMem m1 a =
            ((((((((((((((MachineState.setMem m (regs Reg.x2 + 18446744073709551608#64) (regs Reg.x1)).setMem
                                                                  (regs Reg.x2 + 18446744073709551600#64)
                                                                  (regs Reg.x8)).setMem
                                                           (regs Reg.x2 + 18446744073709551592#64) (regs Reg.x9)).setMem
                                                          (regs Reg.x2 + 18446744073709551584#64) (regs Reg.x18)).setMem
                                                      (regs Reg.x2 + 18446744073709551576#64) (regs Reg.x19)).setMem
                                                  (regs Reg.x2 + 18446744073709551568#64) (regs Reg.x20)).setMem
                                              (regs Reg.x2 + 18446744073709551560#64) (regs Reg.x21)).setMem
                                          (regs Reg.x2 + 18446744073709551552#64) (regs Reg.x22)).setMem
                                      (regs Reg.x2 + 18446744073709551544#64) (regs Reg.x23)).setMem
                                  (regs Reg.x2 + 18446744073709551536#64) (regs Reg.x24)).setMem
                              (regs Reg.x2 + 18446744073709551528#64) (regs Reg.x25)).setMem
                          (regs Reg.x2 + 18446744073709551520#64) (regs Reg.x26)).setMem
                      (regs Reg.x2 + 18446744073709551512#64) (regs Reg.x27)).setMem
                  (regs Reg.x2 + 18446744073709551456#64) (regs Reg.x10)).getMem
              a)
    (hret1_15 : env.Static m1)
    (hret1_16 :
      match
        firstFit g.list.holes
          (alignSize
            ((BinOp.ult.eval (MachineState.getMem m (regs Reg.x11 + 24#64))
                      (MachineState.getMem m (regs Reg.x11 + 24#64) - MachineState.getMem m (regs Reg.x11 + 16#64)) +
                    18446744073709551615#64 &&&
                  MachineState.getMem m (regs Reg.x11 + 24#64) - MachineState.getMem m (regs Reg.x11 + 16#64)) <<<
                4).toNat)
          (8#64).toNat with
      | some (p, hs') =>
        memNat m1 (regs Reg.x2 + 18446744073709551488#64).toNat = p ∧
          memNat m1 ((regs Reg.x2 + 18446744073709551488#64).toNat + 8) = (8#64).toNat ∧
            memNat m1 ((regs Reg.x2 + 18446744073709551488#64).toNat + 16) =
                alignSize
                  ((BinOp.ult.eval (MachineState.getMem m (regs Reg.x11 + 24#64))
                         (MachineState.getMem m (regs Reg.x11 + 24#64) - MachineState.getMem m (regs Reg.x11 + 16#64)) +
                          18446744073709551615#64 &&&
                        MachineState.getMem m (regs Reg.x11 + 24#64) - MachineState.getMem m (regs Reg.x11 + 16#64)) <<<
                      4).toNat ∧
              HolesAt (memNat m1) 0 8 ((L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat + 8) hs'
      | none =>
        memNat m1 ((regs Reg.x2 + 18446744073709551488#64).toNat + 8) = 0 ∧
          HolesAt (memNat m1) 0 8 ((L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat + 8) g.list.holes)
    (hret1_17 :
      m1.code =
        ((((((((((((((MachineState.setMem m (regs Reg.x2 + 18446744073709551608#64) (regs Reg.x1)).setMem
                                                           (regs Reg.x2 + 18446744073709551600#64) (regs Reg.x8)).setMem
                                                        (regs Reg.x2 + 18446744073709551592#64) (regs Reg.x9)).setMem
                                                    (regs Reg.x2 + 18446744073709551584#64) (regs Reg.x18)).setMem
                                                (regs Reg.x2 + 18446744073709551576#64) (regs Reg.x19)).setMem
                                            (regs Reg.x2 + 18446744073709551568#64) (regs Reg.x20)).setMem
                                        (regs Reg.x2 + 18446744073709551560#64) (regs Reg.x21)).setMem
                                    (regs Reg.x2 + 18446744073709551552#64) (regs Reg.x22)).setMem
                                (regs Reg.x2 + 18446744073709551544#64) (regs Reg.x23)).setMem
                            (regs Reg.x2 + 18446744073709551536#64) (regs Reg.x24)).setMem
                        (regs Reg.x2 + 18446744073709551528#64) (regs Reg.x25)).setMem
                    (regs Reg.x2 + 18446744073709551520#64) (regs Reg.x26)).setMem
                (regs Reg.x2 + 18446744073709551512#64) (regs Reg.x27)).setMem
            (regs Reg.x2 + 18446744073709551456#64) (regs Reg.x10)).code)
    (hc : ¬BitVec.ofNat 64 (16 * (e - s)) = 0#64) :
    rvIsa.Total p stmtCtx (WinOk p) Q
    { «stack» := { fn := i, pc := 79 + 1, ret := regs Reg.x1, top := regs Reg.x2 } :: rest,
      regs :=
        Tactic.rf (r1 Reg.x0) (r1 Reg.x1) (regs Reg.x2 + 18446744073709551440#64) (r1 Reg.x3) (r1 Reg.x4) (r1 Reg.x5)
          (r1 Reg.x6) (r1 Reg.x7) (BitVec.ofNat 64 e) (regs Reg.x11) (r1 Reg.x10) (r1 Reg.x11) (r1 Reg.x12) (r1 Reg.x13)
          (r1 Reg.x14) (r1 Reg.x15) (r1 Reg.x16) (r1 Reg.x17) (2684362760#64) (BitVec.ofNat 64 (e - s))
          (BitVec.ofNat 64 s) (regs Reg.x21) (regs Reg.x22) (regs Reg.x23) (regs Reg.x24) (regs Reg.x25) (regs Reg.x26)
          (regs Reg.x27) (r1 Reg.x28) (r1 Reg.x29) (r1 Reg.x30) (r1 Reg.x31),
      m := m1 } := by
  rv_symTH hp stop [82] with [hL]
  have hes : s < e := by
    by_contra h
    apply hc
    rw [show e - s = 0 by omega]
  have hP : nwP s e = alignSize (16 * (e - s)) := by unfold nwP; simp [hes]
  have h16 : (BitVec.ofNat 64 (16 * (e - s))).toNat = 16 * (e - s) := by
    rw [BitVec.toNat_ofNat]; omega
  simp only [hs, he, hD, cnt_eq (s := s) (e := e) hs64 (by omega), Shared.shl4_eq (e - s), h16,
    show (8#64 : Word).toNat = 8 from rfl] at hret1_16
  have w0 : (regs .x2 + 18446744073709551488#64).toNat = (regs .x2).toNat - 128 :=
    toNat_neg (k := 128) rfl (by omega)
  have w8 : (regs .x2 + 18446744073709551496#64).toNat = (regs .x2).toNat - 128 + 8 :=
    by rw [toNat_neg (k := 120) rfl (by omega)]; omega
  have w16 : (regs .x2 + 18446744073709551504#64).toNat = (regs .x2).toNat - 128 + 16 :=
    by rw [toNat_neg (k := 112) rfl (by omega)]; omega
  rw [w0] at hret1_16
  rcases hff : firstFit g.list.holes (alignSize (16 * (e - s))) 8 with _ | ⟨P, hs'⟩ <;>
    simp only [hff] at hret1_16
  · -- `Err`: no room for the buffer, `halt`
    have hnone : galloc g (16 * (e - s)) 8 = none := by
      unfold galloc LHeap.alloc HoleList.allocate; rw [hff]; rfl
    have hnr := galloc_none_not_room hA0.1 hτ ⟨1, rfl⟩ hnone
    rw [← hP] at hnr
    replace hstop : ∀ fr st r' m', r' .x10 = 2 → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
        Q ⟨fr :: st, r', m'⟩ := fun fr st r' m' h2 hacc => hstop fr st r' m' ⟨h2, hnr⟩ hacc
    have hz : m1.getMem (regs .x2 + 18446744073709551496#64) = 0#64 :=
      BitVec.eq_of_toNat_eq (by rw [← memNat_word w8]; exact hret1_16.1)
    rv_symTH hp with [hL, hz] using [hhalt]
    all_goals exact absurd hz hc_2
  · -- `Ok`: the buffer, `used` raised, into the loop
    have hz : m1.getMem (regs .x2 + 18446744073709551496#64) = 8#64 :=
      BitVec.eq_of_toNat_eq (by rw [← memNat_word w8]; exact hret1_16.2.1)
    rv_symTH hp stop [128, 296] with [hL, hz]
    · exact absurd (hz.symm.trans hc) (by decide)
    · exfalso
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
      omega
    obtain ⟨hAS, hPR, hfresh, hhi⟩ := alloc_entry hae hA0 hτ
      (by rv_frameTH) hret1_14
      (by rv_mem; rw [w0]; omega) (by rv_mem; rw [w0]; omega) (by rv_mem; rw [hD]; rfl) hff hret1_16.2.2.2
      (s16 := regs .x2 + 18446744073709551504#64) (by rw [← memNat_word w16]; exact hret1_16.2.2.1)
    have hP0 : (m1.getMem (regs .x2 + 18446744073709551488#64)).toNat = P := by
      rw [← memNat_word w0]; exact hret1_16.1
    have hn0 : 0 < e - s := by omega
    rw [alignSize_mul16 hn0, ← hP0] at hAS hPR hfresh
    rw [alignSize_mul16 hn0] at hP
    have hBk := hAS.1.2.2.1.block _ (List.mem_cons_self ..)
    rw [hAS.1.1, hAS.1.2.1] at hBk
    simp only [Hole.stop] at hBk
    obtain ⟨Zp, hV8, hV16, hZst, hzs⟩ := zs_facts (top := regs .x2) hA0.1.2.2.1 hzV hzbs (by simp; omega)
    rw [List.length_map] at hV16 hZst
    have hm1 := wr_m1 hae (top := regs .x2) hA0
      (by rv_frameTH) hret1_14
      (by rv_mem; rw [w0]; omega) (by rv_mem; rw [hD]; rfl)
    have kS := fun (a : Word) (h1 : (regs .x2).toNat - 176 ≤ a.toNat) (h2 : a.toNat < (regs .x2).toNat)
        (h3 : a.toNat < (regs .x2).toNat - 128 ∨ (regs .x2).toNat - 104 ≤ a.toNat) =>
      hret1_14 a (by
        have := env.layout
        have := env.stat_le_stack
        have hb := hA0.1.1
        have ht := hA0.1.2.1
        simp only [AffW, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
        rintro (h | h | h | h | ⟨g0, hg0, hgm⟩)
        · subst h; rw [w0] at h1 h2 h3; omega
        · have := congrArg BitVec.toNat h
          rw [BitVec.toNat_add, w0, show (8 : Word).toNat = 8 from rfl] at this
          omega
        · have := congrArg BitVec.toNat h
          rw [BitVec.toNat_add, w0, show (16 : Word).toNat = 16 from rfl] at this
          omega
        · rw [hD] at h
          have e' : a.toNat = 2684362776 := by rw [h]; rfl
          have hss := env.stat_le_stack
          rw [hae] at hss
          simp only [AllocEnv.image] at hss
          omega
        · have hk := hA0.1.2.2.1.hole g0 hg0
          rw [hb, ht] at hk
          simp only [Hole.Mem, Hole.stop] at hgm hk
          omega)
    refine mid (h1 := ⟨{ g.list with holes := hs' }, g.used + 16 * (e - s)⟩) hp hL hC (by omega) hal hW rfl hslot
      hlive hit hwsS hws hwsA hVS hV8 hV16 hZst hzs hz64 hes
      he1600 ⟨hBk.2.2.2.1, by omega, Nat.mod_eq_zero_of_dvd hBk.2.1⟩ (by rw [hP]; exact hPR) hfresh hk _ _
      ⟨by rv_mem; rfl, ?_, by rv_mem; rfl, by rv_mem; rfl, by rv_mem; rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rv_mem; rw [show s + (e - s) = e by omega]
    · have hss := env.stat_le_stack
      rw [hae] at hss
      simp only [AllocEnv.image] at hss
      unfold Sl
      and_intros
      all_goals rv_mem
      all_goals rfl
    · rv_frameTH
      · refine .inr (.inr (.inl ?_))
        rw [hae]; exact ⟨by decide, by decide⟩
      all_goals exact .inl ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
        by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega⟩
    · refine allocAt_keep hAS (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) ?_
        fun a ha => ⟨by have := env.stat_le_stack; omega, by have := env.layout; omega⟩
      rv_frameTH
    · rv_staticTH
    · simp only [MachineState.code_setMem]; rw [hret1_17]; simp only [MachineState.code_setMem]

end Rv64mc.ProofF.Keccak.NextWeights

/-- info: 'Rv64mc.ProofF.Keccak.NextWeights.after_alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.NextWeights.after_alloc
