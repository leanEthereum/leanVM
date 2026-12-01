/-
  Rv64mc.Proof.Bus.BusBalW.Mid.FwLem

  What the framework and forms part (instructions 364 to 477) of `verify_bus_balance`'s functional proof needs
  beside its calls: the run once the two fingerprints are known (`afterFw`, `fromFw_eq`), the forms at the side
  loop's start (`forms0`), `frameworkRust`'s length, the pull side's `gpow` argument as the code computes it
  (`pull_arg`), a vector of `E`s from `VecT` and its elements (`evec_of_vecT`), `Kv` from `BusBalT.KR` and the finals'
  words (`kv_of_kr`).

  ## Main definitions

  * `forms0`, `afterFw`

  ## Main results

  * `fromFw_eq`, `frameworkRust_length`, `pull_arg`, `evec_of_vecT`, `kv_of_kr`
-/

import Rv64mc.Proof.Bus.BusBalW.Mid.Bs2b
import Rv64mc.Proof.Bus.FrameworkW
import Rv64mc.Proof.Bus.BusBalT.Fw3

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (KR HK FR)
open Rv64mc.Proof.Runtime.VecReprT (VecT)

/-- The forms at the side loop's start: three empty `Form`s per table. -/
def forms0 (l : Model.LayoutRust) : List (List Form) := List.replicate l.tables.length (List.replicate 3 ({} : Form))

/-- **The run once the two fingerprints are known**: the sides from side `0`, then the result. -/
def afterFw (l : Model.LayoutRust) (v : V1) (bcp pushF pullF : List E) : Option Model.BusResultRust :=
  (sidesRun l.tables v.point v.treeValues (sidePs l v.weights v.beta pushF pullF) 0 (forms0 l) []).map
    (resultOf l v bcp)

theorem fromFw_eq {l : Model.LayoutRust} {v : V1} {share : E} {bcp pushF pullF : List E}
    (h1 : Model.frameworkRust v.weights v.memory (Model.indexMleRust (v.point.take l.logMemory))
      (Model.indexMleRust (v.point.take l.logBytecode)) share (Model.gpowRust 0) 1 1 = some pushF)
    (h2 : Model.frameworkRust v.weights v.memory (Model.indexMleRust (v.point.take l.logMemory))
      (Model.indexMleRust (v.point.take l.logBytecode)) share
      (Model.gpowRust ((1#64 <<< (l.logBytecode % 64)) - 1#64)) v.memoryFinal v.bytecodeFinal = some pullF) :
    fromFw l v share bcp = afterFw l v bcp pushF pullF := by
  simp only [fromFw, afterFw, forms0, h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  cases sidesRun l.tables v.point v.treeValues (sidePs l v.weights v.beta pushF pullF) 0
    (List.replicate l.tables.length (List.replicate 3 ({} : Form))) [] <;> rfl

theorem frameworkRust_length {ws mem : List E} {mi bi bs pc mc bc : E} {fp : List E}
    (h : Model.frameworkRust ws mem mi bi bs pc mc bc = some fp) : fp.length = 3 := by
  unfold Model.frameworkRust at h
  simp only [Option.bind_eq_bind, Option.pure_def] at h
  cases h1 : Model.dotRust (ws.take 3) [1, pc, Model.gpowRust 0] <;> rw [h1] at h
  · cases h
  cases h2 : Model.dotRust (ws.take 5) [gen, mi, mc, mem.getD 0 0, mem.getD 1 0] <;>
    simp only [h2, Option.bind_some, Option.bind_none] at h
  · cases h
  cases h3 : Model.dotRust (ws.take 3) [Model.sepBytecodeRust, bi, bc] <;>
    simp only [h3, Option.bind_some, Option.bind_none] at h
  · cases h
  cases h
  rfl

/-- **The pull side's `gpow` argument**: `!(-1 << (log_bytecode & 63))` is `(1 << (log_bytecode % 64)) - 1`. -/
theorem pull_arg (n : Nat) (h : n < 2 ^ 64) :
    18446744073709551615#64 <<< (BitVec.ofNat 64 n &&& 63#64).toNat ^^^ 18446744073709551615#64 =
      (1#64 <<< (n % 64)) - 1#64 := by
  have e : (BitVec.ofNat 64 n &&& 63#64).toNat = n % 64 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
    exact Nat.and_two_pow_sub_one_eq_mod n 6
  rw [e]
  have hk : n % 64 < 64 := Nat.mod_lt _ (by decide)
  generalize n % 64 = k at hk ⊢
  have key : ∀ k : Fin 64, (18446744073709551615#64 <<< k.val) ^^^ 18446744073709551615#64 =
      (1#64 <<< k.val) - 1#64 := by decide
  exact key ⟨k, hk⟩

/-- **A vector of `E`s** from `VecT`, its length and its elements, none empty. -/
theorem evec_of_vecT {env : Env} {M : MachineState} {a : Word} {xs : List E} (hV : VecT env M a 16)
    (hl : vecLen M a = BitVec.ofNat 64 xs.length) (hE : EListAt M (vecPtr M a) (xs.map Model.limbs))
    (hne : 0 < xs.length) : Spec.Bus.EVecAt env M a xs := by
  obtain ⟨-, ⟨-, -, hb, hc⟩, hle⟩ := hV
  have hlt := len_lt hE
  have hln : (vecLen M a).toNat = xs.length := by rw [hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have ecap : vecCap M a = M.getMem (rvCapAt a) := by simp [Runtime.VecHdrT.vecCap_eq, rvCapAt]
  have eptr : vecPtr M a = M.getMem (rvPtrAt a) := rfl
  refine ⟨vecPtr M a, (vecCap M a).toNat, ⟨rfl, by simp, by rw [hl, List.length_map], by
    rw [List.length_map]; omega, by rw [ecap]; omega, hE⟩, ?_⟩
  rcases hb with h0 | ⟨-, hL, -⟩
  · rw [← ecap] at h0; omega
  · rw [← ecap, ← eptr] at hL
    unfold Env.Live at hL ⊢
    simp only [List.length_map, Layouts.E.byteSize]
    have : 16 * xs.length ≤ (vecCap M a).toNat * 16 := by omega
    omega

/-- **`Kv` from `KR`, the finals' words and the heap**: `KR` misses only `[top - 968, top - 936)` of the value
    words. -/
theorem kv_of_kr {env : Env} {top : Word} {M X : MachineState} (hK : KR top M X)
    (hF : FR (top.toNat - 968) (top.toNat - 936) M X) (hH : HK env M X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : Kv env top M X := by
  refine ⟨hn, fun x hx => ?_⟩
  rcases hx with hx | hx
  · exact hH x hx
  · unfold VW at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hK.1 x h1 h2
    · by_cases h : x.toNat < top.toNat - 936
      · exact hF x h1 h
      · exact hK.2 x (Nat.le_of_not_lt h) (Nat.lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by decide) _))
    · exact hK.2 x (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1)
        (Nat.lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by decide) _))

end Rv64mc.Proof.Bus.BusBalW.Mid
