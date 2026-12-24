module

public import ProverAsm.Commit.X64.RunLayers.Lone.MulCut
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Lone.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Lone.MulCut
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure4

/-!
# The lone-layer closure: a mul row's end after its tail (`c211`)

After the row tail's last `memcpy`, row pair `j` is done (`P211`). `w211`'s two leaves, which write
nothing: the return after the last row pair, else the next row's head (`c109`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunLayersClosure4 LeanVM.Parameters

set_option Elab.async false

sym_walk w211 := run code (jumpTable code) cuts c211.i c211.S

@[expose] public section

theorem x211_0 : exitOk 48 c211.toCut w211.S0 (.var 16) [] = true := by decide +kernel
theorem e211_109 : edgeOkF 18 σNext c211 c109 13 w211.S1 [] = true := by decide +kernel
theorem c211_109 : (c211.dirty ++ []).all (covered σNext [] c211 c109) = true := by decide

section
variable [Host] {k S : Nat} {a : LoneArgs} {m0 : MachineData}

/-- **A mul row's end** (`c211`): row pair `j` done. -/
def P211 (S : Nat) (a : LoneArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P11 S a m0 g d ∧ MulG a g ∧ a.tw ≠ 0 ∧ ∃ j < a.half, MulRow a g j ∧ Rows a m0.dmem d.dmem j a.n

/-- The cuts `c211`'s walk reaches. -/
def After211 (k S : Nat) (a : LoneArgs) (m0 : MachineData) (M : Nat) (st : MachineState) : Prop :=
  Fin S a m0 st ∨ (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c109 (P109 S a m0) g st ∧ μHead a g < M)

set_option maxHeartbeats 1000000 in
/-- **From a mul row's end.** -/
theorem c211_step (hp : Placed code k) (h : LonePre S a m0) (hS : 400 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) c211 (P211 S a m0) g st) :
    Eventually (step1 Host.exe) (After211 k S a m0 (μTail a 3 g)) st := by
  obtain ⟨⟨hb0, hG⟩, hmul, htw, j, hj, hrow, hrows⟩ := hA.p
  have hhw : a.half < 2 ^ 64 := (pre_nums h).2.2.2.2.2.1
  let E := c211.envAt k g st.data
  have hsame : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      writesWithin Sy [] = true → Rows a m0.dmem st'.data.dmem j a.n := fun hm hw =>
    hrows.frame fun i _ => hm.sameOutside_within hA.wf hw _ not_inLim_nil
  have hlast : ∀ b : Bool, CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 30) (BitVec.ofNat 64 1))
      (g 32) = b → (j + 1 = a.half ↔ b = true) := fun b hb => by
    rw [eq64, add64, hrow.1, hmul.2.2.1, ← BitVec.ofNat_add, ofNat_beq (by omega) hhw] at hb
    subst hb
    simp
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w211 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the last row pair: the return
    have hj1 := (hlast _ hc.1).mpr rfl
    have hr := (hsame hm (writes_of_exitOk x211_0)).next
    rw [hj1] at hr
    exact .done _ (.inl (ret_fin hA hb0 hm hpc x211_0 (fun x hx => (not_inLim_nil hx).elim) hr))
  · -- the next row's head
    have hj1 : j + 1 < a.half := by
      have := (hlast _ hc.1).not.mpr (by simp)
      omega
    have hl : ∀ i < 30, gOf σNext E i = g i := fun i hi => gOf_below hi (by decide)
    exact .done _ (.inr (At2.split (to_row h hS hA hb0 hG hm hpc e211_109
      (fun x hx => (not_inLim_nil hx).elim)
      (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) c211_109 hx)) rfl rfl rfl
      (fun i hi => hl i (by omega)) fun hb' hG' =>
        ⟨mul_next hb' hG' hmul htw hrow hj1 (hsame hm (writes_of_edgeOkF e211_109)),
          rowM_next hrow.1 (next30 hrow.1) hj hhw _ _⟩)))

end

end

end ProverAsm.Commit.X64.RunLayers.Lone
