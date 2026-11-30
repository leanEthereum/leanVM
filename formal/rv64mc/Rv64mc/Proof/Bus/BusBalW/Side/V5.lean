/-
  Rv64mc.Proof.Bus.BusBalW.Side.V5

  The side loop's head with values, its xor loop (template labels 640 to 649): `BusBalT.t3l_loop`'s run with the
  third table's values, the fingerprints `fs` plus `beta` (`xorL`; the code's xors are the sum's limbs,
  `limbs_add_xor`), read from the side's record at its start `M1`, below `NEXT` there; the first two tables' values
  kept below the third.

  ## Main definitions

  * `xorL`, `T3LInvV`, `T3InvV`

  ## Main results

  * `xorL_succ`, `elist_rd`, `t3l_loopV`
-/

import Rv64mc.Proof.Bus.BusBalT.SideT3L
import Rv64mc.Proof.Bus.BusBalW.Side.V0
import Rv64mc.Proof.Bus.BusBalW.Side.HeadAlg
import Rv64mc.Proof.Bus.BusBalW.Side.H1

namespace Rv64mc.Proof.Bus.BusBalW.Side

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- The limbs of the first `j` fingerprints of `fs` plus `b`. -/
abbrev xorL (b : E) (fs : List E) (j : Nat) : List (Word × Word) := ((fs.take j).map (b + ·)).map Model.limbs

theorem xorL_succ (b : E) (fs : List E) (j : Nat) (h : j < fs.length) :
    xorL b fs (j + 1) = xorL b fs j ++ [Model.limbs (b + fs[j])] := by
  unfold xorL
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]

theorem xorL_length (b : E) (fs : List E) (j : Nat) : (xorL b fs j).length = min j fs.length := by
  simp [xorL]

/-- The two words of the `j`-th element of a list of `E`s' limbs. -/
theorem elist_rd {M : MachineState} {f : Word} {es : List (Word × Word)} (h : EListAt M f es) {j : Nat}
    (hj : j < es.length) :
    M.getMem (f + BitVec.ofNat 64 (16 * j)) = es[j].1 ∧ M.getMem (f + BitVec.ofNat 64 (16 * j + 8)) = es[j].2 := by
  obtain ⟨a0, a1⟩ := h.2 j hj
  simp only [Layouts.E.byteSize, Layouts.E.c0, Layouts.E.c1, BitVec.add_assoc, ← BitVec.ofNat_add] at a0 a1
  simp only [Nat.add_zero] at a0
  exact ⟨a0, a1⟩

/-- **`T3LInv` with values**: the third table `t` holds the first `j` fingerprints `fs` plus `b`; the first two
    tables their values, ending at or below `t`. -/
def T3LInvV (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 : Word) (l1 l2 : List (Word × Word)) (b : E) (fs : List E) (t : Word) (j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  T3LInv env ret top regs m k M1 t1 t2 t j R M ∧ EListAt M t (xorL b fs j) ∧ TabV env M t1 l1 ∧
    TabV env M t2 l2 ∧ t1.toNat + 16 * l1.length ≤ t.toNat ∧ t2.toNat + 16 * l2.length ≤ t.toNat ∧ Hi top M1 M

/-- **`T3Inv` with values**: the three tables' values. -/
def T3InvV (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 : Word) (l1 l2 : List (Word × Word)) (b : E) (fs : List E) (R : Reg → Word) (M : MachineState) :
    Prop :=
  T3Inv env ret top regs m k M1 t1 t2 R M ∧ TabV env M (R .x12) (xorL b fs fs.length) ∧ TabV env M t1 l1 ∧
    TabV env M t2 l2 ∧ Hi top M1 M

set_option rv_sym.heap true in
/-- **The xor loop with values** (label 640). -/
theorem t3l_loopV (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState)
    (t1 t2 : Word) (l1 l2 : List (Word × Word)) (t : Word) (b : E) (fs : List E)
    (hfs : EListAt M1 (RW top k 8 M1) (fs.map Model.limbs)) (hfl : (RW top k 16 M1).toNat = fs.length)
    (hb0 : RW top k 64 M1 = (Model.limbs b).1) (hb1 : RW top k 72 M1 = (Model.limbs b).2)
    (hnext : ∀ R M, T3InvV env ret top regs m k M1 t1 t2 l1 l2 b fs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ j, j + d = (RW top k 16 M1).toNat ∧ T3LInvV env ret top regs m k M1 t1 t2 l1 l2 b fs t j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1280, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun d R M ⟨j, hjd, ⟨hI, hE, hU1, hU2, hd1, hd2, hH⟩⟩ ih => ?_
  obtain ⟨h2, h8, h23, hk3, h10, h22, h11, h12, h13, h16', h17, hjn, hT, ht1, ht2, ht3⟩ := hI
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x10 = RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8) ∧
      R .x22 = RW top k 8 M1 + BitVec.ofNat 64 (16 * (RW top k 16 M1).toNat + 8) ∧
      R .x11 = t + BitVec.ofNat 64 (16 * j + 8) ∧ R .x12 = t ∧ R .x13 = RW top k 16 M1 ∧
      R .x16 = RW top k 64 M1 ∧ R .x17 = RW top k 72 M1 := ⟨h2, h8, h23, h10, h22, h11, h12, h13, h16', h17⟩
  have hK := hT.1
  have hB0 := hK.1
  have hc0 := hB0.1.2.1
  have hn0 := hB0.1.1.1
  have hs0 := hB0.1.2.2.1
  have hnM := hB0.1.1.2.1
  have hhe := hW.heapEnd_le
  have hge := hW.next_ge
  have hlay := env.layout
  have hn1 := hK.2.2.2.2.2.2
  obtain ⟨R1, hI1⟩ := hK.2.1
  have hq := (fp_buf ((linv_lframe hI1).2.2.2.2.1 k hk3)).2 (by omega)
  have hjf : j < fs.length := by omega
  have hjm : j < (fs.map Model.limbs).length := by rw [List.length_map]; exact hjf
  obtain ⟨g0, g1⟩ := elist_rd hfs hjm
  rw [List.getElem_map] at g0 g1
  have hlo : ∀ c : Word, c.toNat < (env.next M1).toNat → M.getMem c = M1.getMem c := fun c hc =>
    bodyK_low hC hlim hK hc
  have f0 : M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64) =
      (Model.limbs fs[j]).1 := by
    rw [cur_back, hlo _ (by rw [toNat_add_ofNat (by omega)]; omega)]; exact g0
  have f1 : M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8)) = (Model.limbs fs[j]).2 := by
    rw [hlo _ (by rw [toNat_add_ofNat (by omega)]; omega)]; exact g1
  generalize hfd : RW top k 8 M1 = f at hR hq f0 f1
  have e1 := GkrT.cur_lo f j (by omega)
  have e2 : (f + BitVec.ofNat 64 (16 * j + 8)).toNat = f.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have e3 := GkrT.cur_lo t j (by omega)
  have e4 : (t + BitVec.ofNat 64 (16 * j + 8)).toNat = t.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have hX := PLift.up (And.intro hT (And.intro hE (And.intro hU1 (And.intro hU2 (And.intro hd1 (And.intro hd2 hH))))))
  clear hB0 h2 h8 h23 h10 h22 h11 h12 h13 h16' h17 hK hT hI1 hE hU1 hU2 hd1 hd2 hH hlo g0 g1
  rv_introT hR
  rv_symT hp stop [1280, 1298] with [hlim]
  all_goals
    subst hfd
    obtain ⟨⟨hK, hS, hT3, hT1, hT2⟩, hE, hU1, hU2, hd1, hd2, hH⟩ := hX.down
    have hH1 := (hH.low (v := RW top k 64 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8) +
      18446744073709551608#64)) (by rw [e3]; have := env.layout; omega)).low
      (v := RW top k 72 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8)))
      (by rw [e4]; have := env.layout; omega)
    obtain ⟨k2, nn2⟩ := bodyK_fresh (a := t + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64)
      (v := RW top k 64 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64))
      hC.tO hlim (by rw [e3]; omega) (by rw [e3]; omega) hK
    obtain ⟨k3, nn3⟩ := bodyK_fresh (a := t + BitVec.ofNat 64 (16 * j + 8))
      (v := RW top k 72 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8))) hC.tO hlim
      (by rw [e4]; omega) (by rw [e4, nn2]; omega) k2
    have q1 : FRC top M _ := ((FRC.refl (top := top) (X := M)).set (a := t + BitVec.ofNat 64 (16 * j + 8) +
      18446744073709551608#64) (v := RW top k 64 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8) +
        18446744073709551608#64)) (by rw [e3]; omega)).set (a := t + BitVec.ofNat 64 (16 * j + 8))
      (v := RW top k 72 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8))) (by rw [e4]; omega)
    have hT3' := t3sl_keep (X := M) (Y := (M.setMem (t + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64)
      (RW top k 64 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64))).setMem
      (t + BitVec.ofNat 64 (16 * j + 8)) (RW top k 72 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8))))
      (fun c hc => by
      rw [rd_hf (by rw [e4]; omega) hlim (by rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        rd_hf (by rw [e3]; omega) hlim (by rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]) hT3
    have hM : T3Mem env ret top regs m k M1 t1 t2 _ := ⟨k3, slC_keep (by omega) q1.1 q1.2 hS, hT3',
      TabOk.mono hT1 (by rw [nn3, nn2]), TabOk.mono hT2 (by rw [nn3, nn2])⟩
    have hU1' := (hU1.past (by rw [e3]; omega) nn2).past (by rw [e4]; omega) nn3
    have hU2' := (hU2.past (by rw [e3]; omega) nn2).past (by rw [e4]; omega) nn3
    have hE2 := EListAt.snocC hE (e := Model.limbs (b + fs[j]))
      (v0 := RW top k 64 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64))
      (v1 := RW top k 72 M1 ^^^ M.getMem (RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8))) (by rw [xorL_length]; omega)
      (by rw [f0, hb0, limbs_add_xor]) (by rw [f1, hb1, limbs_add_xor])
    rw [xorL_length, Nat.min_eq_left (by omega), ← xorL_succ b fs j hjf] at hE2
  · have hj : j + 1 < (RW top k 16 M1).toNat := by
      by_contra h
      exact hc (by rw [GkrT.cur_next, show j + 1 = (RW top k 16 M1).toNat by omega])
    exact ih (d - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨rfl, rfl, rfl, hk3, GkrT.cur_next _ _, rfl,
      GkrT.cur_next _ _, rfl, rfl, rfl, rfl, hj, hM, ht1, by rw [nn3, nn2]; omega, ht3⟩, hE2, hU1', hU2', hd1, hd2, hH1⟩
  · have hj : j + 1 = fs.length := by
      rw [GkrT.cur_next] at hc
      have := congrArg BitVec.toNat hc
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this
      omega
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, hk3, rfl, hM, .inr ⟨ht1, by rw [nn3, nn2]; exact ht2, ht3⟩⟩, ⟨?_, ?_⟩,
      hU1', hU2', hH1⟩
    · rw [← hj]; exact hE2
    · rw [xorL_length, Nat.min_self, nn3, nn2, ← hfl]; exact ht2

end Rv64mc.Proof.Bus.BusBalW.Side

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.t3l_loopV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.t3l_loopV
