/-
  Rv64mc.Proof.Layout.BuildLayoutT.OuterSt

  What one iteration of `build_layout`'s inner loop does to the frame's state: `SFc` carried by `Fr` from the
  iteration's start across its calls (`SFc.fr`), and across the six stores of a `BusBlock` into `count`'s next slot
  (`SFc.st`, `SFc.st'`: one store past the blocks held), the new block's coordinates the clone's at `sp + 0xd8`, whose
  footprint lies above the three buffers (`inner_st`).

  ## Main results

  * `SFc.fr`, `SFc.st`, `SFc.st'`, `inner_st`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.OuterW

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT)
open Rv64mc.Proof.Layout.ExtendTrustedT (InFoot)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **`SFc` carried by `Fr`** from the iteration's start, `count`'s header kept. -/
theorem SFc.fr {Mj M MT : MachineState} {top ret : Word} {regs : Reg → Word} {m : MachineState}
    {B hc hp hl : Word} {nC : Nat} (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (hS : SFc env top ret regs m MT B hc hp hl nC Mj) (hF : Fr env ret top regs m Mj M) :
    SFc env top ret regs m MT B hc hp hl nC M ∧ M.getMem (hC top) = Mj.getMem (hC top) ∧
      M.getMem (hC top + 8#64) = Mj.getMem (hC top + 8#64) ∧
      M.getMem (hC top + 16#64) = Mj.getMem (hC top + 16#64) := by
  obtain ⟨-, ⟨f1, f2, f3⟩, ⟨w0, w10, w18, w38, w40, w48, w50⟩, ⟨hb, h1, h2, h3⟩, ⟨hT, hw, ha, hB, hn, hK⟩, hV⟩ := hS
  obtain ⟨-, hn1, hK1, -⟩ := hF.get
  have lo := fun (c : Word) (h1 : 18446744073709551072 ≤ c.toNat) (h2 : c.toNat < 18446744073709551232) =>
    hF.lo hlim h1 h2
  have g : ∀ c : Word, 18446744073709551072 ≤ c.toNat → c.toNat < 18446744073709551216 →
      M.getMem (top + c + 8#64) = Mj.getMem (top + c + 8#64) ∧
        M.getMem (top + c + 16#64) = Mj.getMem (top + c + 16#64) := fun c h1 h2 => by
    rw [BitVec.add_assoc, BitVec.add_assoc]
    exact ⟨lo _ (by simp; omega) (by simp; omega), lo _ (by simp; omega) (by simp; omega)⟩
  have lP : vecLen M (hP top) = vecLen Mj (hP top) := by
    rw [vecLen_eq, vecLen_eq]; exact (g _ (by decide) (by decide)).2
  have lQ : vecLen M (hQ top) = vecLen Mj (hQ top) := by
    rw [vecLen_eq, vecLen_eq]; exact (g _ (by decide) (by decide)).2
  refine ⟨⟨hF.mem, ⟨by rw [lo _ (by decide) (by decide)]; exact f1, by rw [lo _ (by decide) (by decide)]; exact f2,
    by rw [lo _ (by decide) (by decide)]; exact f3⟩, ⟨by rw [lo _ (by decide) (by decide)]; exact w0,
    by rw [lo _ (by decide) (by decide)]; exact w10, by rw [lo _ (by decide) (by decide)]; exact w18,
    by rw [lo _ (by decide) (by decide)]; exact w38, by rw [lo _ (by decide) (by decide)]; exact w40,
    by rw [lo _ (by decide) (by decide)]; exact w48, by rw [lo _ (by decide) (by decide)]; exact w50⟩,
    ⟨hb.mono hn1, h1, h2, h3⟩, ⟨hT, hw, ha, hB, by omega, hK.trans hK1 hn⟩, ?_⟩,
    lo _ (by decide) (by decide), (g _ (by decide) (by decide)).1, (g _ (by decide) (by decide)).2⟩
  rw [lP, lQ]
  exact hV.keep hn1 hK1 (lo _ (by decide) (by decide)) (g _ (by decide) (by decide)).1
    (g _ (by decide) (by decide)).2 (lo _ (by decide) (by decide)) (g _ (by decide) (by decide)).1
    (g _ (by decide) (by decide)).2 (lo _ (by decide) (by decide)) (g _ (by decide) (by decide)).1
    (g _ (by decide) (by decide)).2

/-- **`SFc` across a store into `count`'s buffer past its `nC` blocks**, `count`'s header and `NEXT` kept. -/
theorem SFc.st {X MT : MachineState} {top ret : Word} {regs : Reg → Word} {m : MachineState}
    {B hc hp hl : Word} {nC : Nat} {a v : Word} (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hS : SFc env top ret regs m MT B hc hp hl nC X)
    (hnm : (env.next m).toNat ≤ (env.next MT).toNat)
    (ha1 : (vecPtr X (hC top)).toNat + 48 * nC ≤ a.toNat) (ha2 : a.toNat + 8 ≤ ExtendTrustedT.bufHi X (hC top)) :
    SFc env top ret regs m MT B hc hp hl nC (X.setMem a v) ∧
      (X.setMem a v).getMem (hC top) = X.getMem (hC top) ∧
      (X.setMem a v).getMem (hC top + 8#64) = X.getMem (hC top + 8#64) ∧
      (X.setMem a v).getMem (hC top + 16#64) = X.getMem (hC top + 16#64) ∧ env.next (X.setMem a v) = env.next X := by
  obtain ⟨hM, ⟨f1, f2, f3⟩, ⟨w0, w10, w18, w38, w40, w48, w50⟩, ⟨hb, h1, h2, h3⟩, ⟨hT, hw, hal, hB, hn, hK⟩,
    vP, vQ, vC, dPQ, dPC, dQC⟩ := hS
  have hlay := env.layout
  have hnx := hM.1.2.1
  have hcb : (vecCap X (hC top)).toNat ≠ 0 := by unfold ExtendTrustedT.bufHi at ha2; intro h; rw [h] at ha2; omega
  obtain ⟨g1, g2, -⟩ := vC.buf.resolve_left hcb
  have hNp : (env.next MT).toNat ≤ (vecPtr X (hC top)).toNat := by
    rcases vC.2.2.1 with ⟨h0, -⟩ | h
    · exact absurd h0 hcb
    · exact h
  obtain ⟨hM', hN⟩ := hM.fresh (a := a) (v := v) (K := 104) Runtime.SavedT.slots_le (by omega) (by omega) (by omega)
  have rd : ∀ b : Word, env.stackLimit.toNat ≤ b.toNat → (X.setMem a v).getMem b = X.getMem b := fun b hb =>
    get_ne (by omega)
  have rdc : ∀ c : Word, 18446744073709551072 ≤ c.toNat → (X.setMem a v).getMem (top + c) = X.getMem (top + c) :=
    fun c hc => rd _ (by have := c.isLt; rw [BitVec.toNat_add]; omega)
  have qC : (hC top).toNat = top.toNat - 408 := top_sub rfl (by omega)
  have e8 : (hC top + 8#64).toNat = top.toNat - 400 := by rw [toNat_add_ofNat (by omega), qC]; omega
  have e16 : (hC top + 16#64).toNat = top.toNat - 392 := by rw [toNat_add_ofNat (by omega), qC]; omega
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have qP : (hP top).toNat = top.toNat - 456 := top_sub rfl (by omega)
  have qQ : (hQ top).toNat = top.toNat - 432 := top_sub rfl (by omega)
  have hs := step_of (t := hC top) (o1 := hP top) (o2 := hQ top) (MT := MT) (out := fun b => b = a) hsp (by omega)
    hnx hn (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    ⟨by rw [hN], by rw [hN]; exact hnx, fun b hb => get_ne (fun e => hb (.inr (.inr (.inr
      (BitVec.eq_of_toNat_eq e)))))⟩
    (fun b hb => .inr ⟨by subst hb; omega, by subst hb; unfold InB; omega⟩)
    (.inl ⟨by rw [vecPtr_eq, vecPtr_eq, rd _ (by omega)], by rw [vecCap_eq, vecCap_eq, rd _ (by omega)]⟩)
  have lC : vecLen (X.setMem a v) (hC top) = vecLen X (hC top) := by rw [vecLen_eq, vecLen_eq, rd _ (by omega)]
  have hV' : VecT env (X.setMem a v) (hC top) 48 :=
    CloneFormsT.vecT_copy vC.1 vC.1.1 vC.1.2.1.2.1 (by rw [hN]) (rd _ (by omega)) (rd _ (by omega)) (rd _ (by omega))
  have hK3 : KW3 X (hC top) (vecPtr (X.setMem a v) (hC top)) (X.setMem a v) nC := by
    have ep : vecPtr (X.setMem a v) (hC top) = vecPtr X (hC top) := by rw [vecPtr_eq, vecPtr_eq, rd _ (by omega)]
    rw [ep]
    intro i hi
    have e : (vecPtr X (hC top) + BitVec.ofNat 64 (48 * i)).toNat = (vecPtr X (hC top)).toNat + 48 * i :=
      toNat_add_ofNat (by have := (env.next X).isLt; unfold ExtendTrustedT.bufHi at g2; omega)
    refine ⟨get_ne (by omega), get_ne (by rw [toNat_add_ofNat (by omega)]; omega),
      get_ne (by rw [toNat_add_ofNat (by omega)]; omega)⟩
  have hc' : nC ≤ (vecCap (X.setMem a v) (hC top)).toNat := by
    have := vC.2.1; rw [vecCap_eq, rd _ (by omega)]; rw [vecCap_eq] at this; exact this
  obtain ⟨wC, wP, wQ, d1, d2, d3⟩ := hs.v3 (fun _ _ => ⟨fun ⟨x, y, z⟩ => ⟨z, x, y⟩, fun ⟨z, x, y⟩ => ⟨x, y, z⟩⟩)
    vC vP vQ dPC.symm dQC.symm dPQ hV' hc' hK3 (fun j h1 h2 => absurd h2 (by omega))
  have lP : vecLen (X.setMem a v) (hP top) = vecLen X (hP top) := by rw [vecLen_eq, vecLen_eq, hs.o1.2.2]
  have lQ : vecLen (X.setMem a v) (hQ top) = vecLen X (hQ top) := by rw [vecLen_eq, vecLen_eq, hs.o2.2.2]
  refine ⟨⟨hM', ⟨by rw [rdc _ (by decide)]; exact f1, by rw [rdc _ (by decide)]; exact f2,
    by rw [rdc _ (by decide)]; exact f3⟩, ⟨by rw [rdc _ (by decide)]; exact w0, by rw [rdc _ (by decide)]; exact w10,
    by rw [rdc _ (by decide)]; exact w18, by rw [rdc _ (by decide)]; exact w38, by rw [rdc _ (by decide)]; exact w40,
    by rw [rdc _ (by decide)]; exact w48, by rw [rdc _ (by decide)]; exact w50⟩, ⟨hb.mono (by rw [hN]), h1, h2, h3⟩,
    ⟨hT, hw, hal, hB, by rw [hN]; exact hn, hK.store (by omega)⟩, by rw [lP]; exact wP, by rw [lQ]; exact wQ, wC, d3,
    d1.symm, d2.symm⟩, rd _ (by omega), rd _ (by omega), rd _ (by omega), hN⟩

/-- `SFc.st` with the slot given against a memory `X0` whose `count` header `X` keeps. -/
theorem SFc.st' {X0 X MT : MachineState} {top ret : Word} {regs : Reg → Word} {m : MachineState}
    {B hc hp hl : Word} {nC : Nat} {a v : Word} (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hS : SFc env top ret regs m MT B hc hp hl nC X)
    (hnm : (env.next m).toNat ≤ (env.next MT).toNat)
    (k0 : X.getMem (hC top) = X0.getMem (hC top)) (k8 : X.getMem (hC top + 8#64) = X0.getMem (hC top + 8#64))
    (ha1 : (vecPtr X0 (hC top)).toNat + 48 * nC ≤ a.toNat) (ha2 : a.toNat + 8 ≤ ExtendTrustedT.bufHi X0 (hC top)) :
    SFc env top ret regs m MT B hc hp hl nC (X.setMem a v) ∧
      (X.setMem a v).getMem (hC top) = X0.getMem (hC top) ∧
      (X.setMem a v).getMem (hC top + 8#64) = X0.getMem (hC top + 8#64) ∧
      env.next (X.setMem a v) = env.next X := by
  have ep : vecPtr X (hC top) = vecPtr X0 (hC top) := by rw [vecPtr_eq, vecPtr_eq, k8]
  have ec : vecCap X (hC top) = vecCap X0 (hC top) := by rw [vecCap_eq, vecCap_eq, k0]
  obtain ⟨h1, h2, h3, -, h5⟩ := SFc.st (v := v) hlim htop hS hnm (by rw [ep]; exact ha1)
    (by unfold ExtendTrustedT.bufHi; rw [ep, ec]; exact ha2)
  exact ⟨h1, h2.trans k0, h3.trans k8, h5⟩

/-- **The six stores of a `BusBlock`** into `count`'s slot `nC` (labels 303 to 308), its coordinates the clone's at
    `sp + 0xd8`, whose footprint lies at or above `Nf`, above the three buffers: `SFc` with one more block. -/
theorem inner_st {M MT : MachineState} {top ret : Word} {regs : Reg → Word} {m : MachineState}
    {B hc hp hl : Word} {nC Nf : Nat} {S v1 v2 v3 : Word} (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hS : SFc env top ret regs m MT B hc hp hl nC M)
    (hnm : (env.next m).toNat ≤ (env.next MT).toNat) (hnc : nC < (vecCap M (hC top)).toNat)
    (hSe : S = vecPtr M (hC top) + BitVec.ofNat 64 (48 * nC)) (hV : VecFormT env M (hD top))
    (hfo : ∀ x, InFoot M (hD top) x → Nf ≤ x.toNat)
    (hbP : (vecCap M (hP top)).toNat = 0 ∨ ExtendTrustedT.bufHi M (hP top) ≤ Nf)
    (hbQ : (vecCap M (hQ top)).toNat = 0 ∨ ExtendTrustedT.bufHi M (hQ top) ≤ Nf)
    (hbC : ExtendTrustedT.bufHi M (hC top) ≤ Nf) :
    SFc env top ret regs m MT B hc hp hl (nC + 1)
      ((((((M.setMem (S + 32#64) v1).setMem (S + 40#64) v2).setMem S (M.getMem (hD top))).setMem (S + 8#64)
        (M.getMem (hD top + 8#64))).setMem (S + 16#64) (M.getMem (hD top + 16#64))).setMem (S + 24#64) v3) ∧
    ((((((M.setMem (S + 32#64) v1).setMem (S + 40#64) v2).setMem S (M.getMem (hD top))).setMem (S + 8#64)
        (M.getMem (hD top + 8#64))).setMem (S + 16#64) (M.getMem (hD top + 16#64))).setMem (S + 24#64) v3).getMem
        (hC top) = M.getMem (hC top) ∧
    ((((((M.setMem (S + 32#64) v1).setMem (S + 40#64) v2).setMem S (M.getMem (hD top))).setMem (S + 8#64)
        (M.getMem (hD top + 8#64))).setMem (S + 16#64) (M.getMem (hD top + 16#64))).setMem (S + 24#64) v3).getMem
        (hC top + 8#64) = M.getMem (hC top + 8#64) ∧
    (∀ x : Word, (x.toNat < S.toNat ∨ S.toNat + 48 ≤ x.toNat) →
      ((((((M.setMem (S + 32#64) v1).setMem (S + 40#64) v2).setMem S (M.getMem (hD top))).setMem (S + 8#64)
        (M.getMem (hD top + 8#64))).setMem (S + 16#64) (M.getMem (hD top + 16#64))).setMem (S + 24#64) v3).getMem x =
        M.getMem x) ∧ S.toNat = (vecPtr M (hC top)).toNat + 48 * nC := by
  have vC := hS.2.2.2.2.2.2.2.1
  have hlay := env.layout
  have hnx := hS.1.1.2.1
  obtain ⟨g1, g2, g3⟩ := vC.buf.resolve_left (by omega)
  unfold ExtendTrustedT.bufHi at g2 hbC hbP hbQ
  have hlt : (vecPtr M (hC top)).toNat + 48 * nC + 48 ≤ (vecPtr M (hC top)).toNat + 48 * (vecCap M (hC top)).toNat :=
    by omega
  have hbig := env.heapEnd.isLt
  have eS : S.toNat = (vecPtr M (hC top)).toNat + 48 * nC := by rw [hSe]; exact toNat_add_ofNat (by omega)
  have e32 : (S + 32#64).toNat = S.toNat + 32 := toNat_add_ofNat (by omega)
  have e40 : (S + 40#64).toNat = S.toNat + 40 := toNat_add_ofNat (by omega)
  have e8 : (S + 8#64).toNat = S.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (S + 16#64).toNat = S.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (S + 24#64).toNat = S.toNat + 24 := toNat_add_ofNat (by omega)
  obtain ⟨s1, a1, b1, n1⟩ := SFc.st' (a := S + 32#64) (v := v1) hlim htop hS hnm rfl rfl (by omega)
    (by unfold ExtendTrustedT.bufHi; omega)
  obtain ⟨s2, a2, b2, n2⟩ := SFc.st' (a := S + 40#64) (v := v2) hlim htop s1 hnm a1 b1 (by omega)
    (by unfold ExtendTrustedT.bufHi; omega)
  obtain ⟨s3, a3, b3, n3⟩ := SFc.st' (a := S) (v := M.getMem (hD top)) hlim htop s2 hnm a2 b2 (by omega)
    (by unfold ExtendTrustedT.bufHi; omega)
  obtain ⟨s4, a4, b4, n4⟩ := SFc.st' (a := S + 8#64) (v := M.getMem (hD top + 8#64)) hlim htop s3 hnm a3 b3 (by omega)
    (by unfold ExtendTrustedT.bufHi; omega)
  obtain ⟨s5, a5, b5, n5⟩ := SFc.st' (a := S + 16#64) (v := M.getMem (hD top + 16#64)) hlim htop s4 hnm a4 b4 (by omega)
    (by unfold ExtendTrustedT.bufHi; omega)
  obtain ⟨s6, a6, b6, n6⟩ := SFc.st' (a := S + 24#64) (v := v3) hlim htop s5 hnm a5 b5 (by omega)
    (by unfold ExtendTrustedT.bufHi; omega)
  have rd : ∀ x : Word, (x.toNat < S.toNat ∨ S.toNat + 48 ≤ x.toNat) →
      ((((((M.setMem (S + 32#64) v1).setMem (S + 40#64) v2).setMem S (M.getMem (hD top))).setMem (S + 8#64)
        (M.getMem (hD top + 8#64))).setMem (S + 16#64) (M.getMem (hD top + 16#64))).setMem (S + 24#64) v3).getMem x =
        M.getMem x := fun x hx => by
    rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega),
      get_ne (by omega)]
  have hn6 : env.next ((((((M.setMem (S + 32#64) v1).setMem (S + 40#64) v2).setMem S (M.getMem (hD top))).setMem
      (S + 8#64) (M.getMem (hD top + 8#64))).setMem (S + 16#64) (M.getMem (hD top + 16#64))).setMem (S + 24#64) v3) =
      env.next M := by rw [n6, n5, n4, n3, n2, n1]
  have hsl : env.stackLimit.toNat > S.toNat + 48 := by omega
  have qP : (hP top).toNat = top.toNat - 456 := top_sub rfl (by omega)
  have qQ : (hQ top).toNat = top.toNat - 432 := top_sub rfl (by omega)
  have qC : (hC top).toNat = top.toNat - 408 := top_sub rfl (by omega)
  have hh : ∀ (o : Word), env.stackLimit.toNat ≤ o.toNat → o.toNat + 24 < 2 ^ 64 →
      (∀ x, InB ((((((M.setMem (S + 32#64) v1).setMem (S + 40#64) v2).setMem S (M.getMem (hD top))).setMem (S + 8#64)
        (M.getMem (hD top + 8#64))).setMem (S + 16#64) (M.getMem (hD top + 16#64))).setMem (S + 24#64) v3) o x ↔
        InB M o x) := fun o h1 h2 x => InB.congr (by rw [vecCap_eq, vecCap_eq, rd _ (by omega)])
      (by rw [vecPtr_eq, vecPtr_eq, rd _ (by rw [toNat_add_ofNat (by omega)]; omega)])
  have hlimt : env.stackLimit.toNat ≤ top.toNat - 456 := by omega
  obtain ⟨hM6, hFV6, hFW6, hHF6, hTF6, vP6, vQ6, vC6, d1, d2, d3⟩ := s6
  refine ⟨⟨hM6, hFV6, hFW6, hHF6, hTF6, vP6, vQ6, ?_, d1, d2, d3⟩, a6, b6, rd, eS⟩
  obtain ⟨hV6, hc6, hb6, hB6⟩ := vC6
  have ep6 : vecPtr ((((((M.setMem (S + 32#64) v1).setMem (S + 40#64) v2).setMem S (M.getMem (hD top))).setMem
      (S + 8#64) (M.getMem (hD top + 8#64))).setMem (S + 16#64) (M.getMem (hD top + 16#64))).setMem (S + 24#64) v3)
      (hC top) = vecPtr M (hC top) := by rw [vecPtr_eq, vecPtr_eq, b6]
  have ec6 : vecCap ((((((M.setMem (S + 32#64) v1).setMem (S + 40#64) v2).setMem S (M.getMem (hD top))).setMem
      (S + 8#64) (M.getMem (hD top + 8#64))).setMem (S + 16#64) (M.getMem (hD top + 16#64))).setMem (S + 24#64) v3)
      (hC top) = vecCap M (hC top) := by rw [vecCap_eq, vecCap_eq, a6]
  refine ⟨hV6, by rw [ec6]; omega, hb6, fun j hj => ?_⟩
  by_cases hjn : j < nC
  · exact hB6 j hjn
  have hjn' : j = nC := by omega
  subst hjn'
  rw [ep6, ← hSe]
  have hfk : ∀ x, InFoot M (hD top) x → _ = M.getMem x := fun x hx => rd x (.inr (by have := hfo x hx; omega))
  obtain ⟨hf', hsub⟩ := ExtendTrustedT.VecFormT.move' (b := S) hV (by rw [hn6]) (.inl ⟨by omega, by omega⟩) (by omega)
    (by rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq])
    (by rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq])
    (by rw [get_ne (by omega), MachineState.getMem_setMem_eq]) hfk
  refine ⟨hf', fun b hb => ?_⟩
  have := hfo b (hsub b hb)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hh _ (by omega) (by omega)] at h; unfold InB ExtendTrustedT.bufHi at h; omega
  · rw [hh _ (by omega) (by omega)] at h; unfold InB ExtendTrustedT.bufHi at h; omega
  · rw [hh _ (by omega) (by omega)] at h; unfold InB at h; unfold ExtendTrustedT.bufHi at h; omega

end Rv64mc.Proof.Layout.BuildLayoutT
