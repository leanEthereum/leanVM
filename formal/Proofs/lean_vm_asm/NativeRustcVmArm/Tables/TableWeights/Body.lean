module

public import NativeRustcVmArm.Tables.TableWeights.Reads

/-! Symbolic effects shared by the coordinate blocks and their six unrolled call sites. -/

namespace NativeRustcVmArm.Tables.TableWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVmArm.Vm.TableWeights

@[expose] public section

abbrev KeepsLive (S : SState) : Prop :=
  MidOk slots S = true ∧ FrameOnly S ∧ wload S 16 = .load 0 16 8 ∧ wload S 72 = .load 0 72 8

abbrev KeepsCfg (S : SState) : Prop :=
  (∀ i : Fin 6, wload S (24 + 8 * i.val) = .load 0 (24 + 8 * i.val) 8) ∧
  S.reg .X29 = some (.reg .X29)

abbrev KeepsWeights (S : SState) : Prop :=
  ∀ i : Fin 6, ∀ l : Fin 3,
    wload S (weightOff i + 8 * l.val) = .load 0 (weightOff i + 8 * l.val) 8

abbrev KeepsCursor (S : SState) : Prop :=
  S.reg .X20 = some (.reg .X20) ∧ S.reg .X21 = some (.reg .X21) ∧ S.reg .X22 = some (.reg .X22)

abbrev KeepsFactors (S : SState) : Prop :=
  S.reg .X27 = some (.reg .X27) ∧ S.reg .X24 = some (.reg .X24) ∧ S.reg .X23 = some (.reg .X23) ∧
  S.reg .X28 = some (.reg .X28) ∧ S.reg .X25 = some (.reg .X25) ∧ S.reg .X26 = some (.reg .X26)

def heightSym (j : Fin 6) : Sym :=
  if j.val = 5 then .reg .X29 else .load 0 (56 - 8 * j.val) 8

def factorReg (l : Fin 3) : XReg :=
  match l.val with | 0 => .X28 | 1 => .X25 | _ => .X26

def challengeReg (l : Fin 3) : XReg :=
  match l.val with | 0 => .X27 | 1 => .X24 | _ => .X23

def selectSym (j : Fin 6) (l : Fin 3) : Sym :=
  .ite (.cmp .ult .W64 (.reg .X22) (heightSym j)) (.reg (factorReg l)) (.reg (challengeReg l))

/-- The previous product is copied back to weight `j-1`, with no other weight changed. -/
def StoresPrev (j : Nat) (S : SState) : Prop :=
  ∀ i : Fin 6, ∀ l : Fin 3,
    wload S (weightOff i + 8 * l.val) =
      .load 0 (if i.val + 1 = j then productOff + 8 * l.val else weightOff i + 8 * l.val) 8

instance (j : Nat) (S : SState) : Decidable (StoresPrev j S) := by unfold StoresPrev; infer_instance

abbrev CallPtrs (j : Fin 6) (S : SState) : Prop :=
  S.reg .X0 = some (.ptr 0 224) ∧ S.reg .X1 = some (.ptr 0 (Int.ofNat (weightOff j))) ∧
  S.reg .X2 = some (.ptr 0 248)

end

public section

variable [Kraken.Labels] {m0 d d' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}

theorem Live.keepBlock (h : StackOk m0 tableWeightsStack) (f : Live m0 d)
    (hm : Match (EnvAt m0 d rs) S d') (hwf : (EnvAt m0 d rs).WF) (k : KeepsLive S) : Live m0 d' :=
  f.block h hm hwf k.1 k.2.1 k.2.2.1 k.2.2.2

theorem Cfg.keepBlock (f : Cfg m0 d) (hm : Match (EnvAt m0 d rs) S d') (hwf : (EnvAt m0 d rs).WF)
    (k : KeepsCfg S) (hx : rg d' .X19 = rg d .X19) : Cfg m0 d' := f.block hm hwf k.1 hx k.2

theorem Cursor.keepBlock {c p : Nat} (f : Cursor m0 c p d)
    (hm : Match (EnvAt m0 d rs) S d') (k : KeepsCursor S) : Cursor m0 c p d' :=
  ⟨(hm.regs _ _ k.1).trans f.x20, (hm.regs _ _ k.2.1).trans f.x21,
    (hm.regs _ _ k.2.2).trans f.x22⟩

theorem Factors.keepBlock {c : Nat} (f : Factors m0 c d)
    (hm : Match (EnvAt m0 d rs) S d') (k : KeepsFactors S) : Factors m0 c d' :=
  ⟨(hm.regs _ _ k.1).trans f.x27, (hm.regs _ _ k.2.1).trans f.x24,
    (hm.regs _ _ k.2.2.1).trans f.x23, (hm.regs _ _ k.2.2.2.1).trans f.x28,
    (hm.regs _ _ k.2.2.2.2.1).trans f.x25, (hm.regs _ _ k.2.2.2.2.2).trans f.x26⟩

theorem Weights.keepBlock {c j : Nat} (h : Weights m0 c j d) (f : Live m0 d')
    (hst : StackOk m0 tableWeightsStack) (hm : Match (EnvAt m0 d rs) S d')
    (hwf : (EnvAt m0 d rs).WF) (k : KeepsWeights S) : Weights m0 c j d' := by
  refine weightsBlock (fmap hst f.frame.kept) fun i l ↦ ?_
  have hfit : weightOff i + 8 * l.val + 8 ≤ F := by
    change 80 + 24 * i.val + 8 * l.val + 8 ≤ 368
    have := i.isLt
    have := l.isLt
    omega
  rw [keepWord hm hwf hfit (k i l)]
  exact fw_ewAt (h i) l

theorem height_eval (cfg : Cfg m0 d) (j : Fin 6) :
    (heightSym j).eval (EnvAt m0 d rs) = hword m0 j := by
  fin_cases j
  · exact (load_fw 56).trans (cfg.fields (56, hword m0 0) (by simp [setup]))
  · exact (load_fw 48).trans (cfg.fields (48, hword m0 1) (by simp [setup]))
  · exact (load_fw 40).trans (cfg.fields (40, hword m0 2) (by simp [setup]))
  · exact (load_fw 32).trans (cfg.fields (32, hword m0 3) (by simp [setup]))
  · exact (load_fw 24).trans (cfg.fields (24, hword m0 4) (by simp [setup]))
  · exact cfg.x29

theorem select_eval {c p : Nat} (hc : c < 2 ^ 64) (cfg : Cfg m0 d) (cur : Cursor m0 c p d)
    (f : Factors m0 c d) (j : Fin 6) (l : Fin 3) :
    (selectSym j l).eval (EnvAt m0 d rs) =
      (limb (if c < (H m0).getD j 0 then fac m0 c else ch m0 c) l).toBitVec := by
  have hi : (SBool.cmp .ult .W64 (.reg .X22) (heightSym j)).eval (EnvAt m0 d rs) =
      decide (c < (H m0).getD j 0) := by
    change CmpOp.apply .ult .W64 (rg d .X22) ((heightSym j).eval (EnvAt m0 d rs)) = _
    rw [cur.x22, height_eval cfg, wordIndex hc, H_getD j.isLt]
  unfold selectSym
  rw [Sym.eval, hi]
  split <;> rename_i hh
  · have hh' := of_decide_eq_true hh
    simp only [hh', ↓reduceIte]
    fin_cases l
    · exact f.x28
    · exact f.x25
    · exact f.x26
  · have hh' : ¬ c < (H m0).getD j 0 := by simpa using hh
    simp only [hh', ↓reduceIte]
    fin_cases l
    · exact f.x27
    · exact f.x24
    · exact f.x23

end
end NativeRustcVmArm.Tables.TableWeights
