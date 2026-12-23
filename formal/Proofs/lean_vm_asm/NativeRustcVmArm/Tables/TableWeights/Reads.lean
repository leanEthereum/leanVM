module

public import NativeRustcVmArm.Tables.TableWeights.Facts

/-! Read environments for the heights, the point, and the optional equality coordinate. -/

namespace NativeRustcVmArm.Tables.TableWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeVm.Model

public section

variable [Labels] {m0 d : MachineData}

theorem matchFrame (h : StackOk m0 tableWeightsStack) (f : Frame m0 F slots d) :
    Match (EnvAt m0 d) frameS d :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h frame_le (by native_decide), trivial⟩
    (frameSP f) trivial trivial trivial trivial

theorem matchMul (h : StackOk m0 tableWeightsStack) (f : Live m0 d) (cfg : Cfg m0 d) :
    Match (EnvAt m0 d) mulS d :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h frame_le (by native_decide), trivial⟩
    (frameSP f.frame) ⟨by simpa [Sym.eval, off] using cfg.x19, trivial⟩ trivial trivial trivial

theorem matchSetup (h : StackOk m0 tableWeightsStack) (f : Live m0 d) (hx : rg d .X1 = heights m0) :
    Match (EnvAt m0 d [(heights m0, 48)]) setupS d :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h frame_le (by native_decide), rfl, nofun, trivial⟩
    (frameSP f.frame) ⟨known_ptr rfl hx, trivial⟩ trivial trivial trivial

theorem matchPoint (h : StackOk m0 tableWeightsStack) (f : Live m0 d) {c : Nat} (hx : Cursor m0 c c d) :
    Match (EnvAt m0 d [(off (pt m0) (24 * c), 24)]) pointS d :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h frame_le (by native_decide), rfl, nofun, trivial⟩
    (frameSP f.frame) ⟨known_ptr rfl hx.x20, trivial⟩ trivial trivial trivial

theorem matchEq (h : StackOk m0 tableWeightsStack) (f : Live m0 d) {c : Nat} (hx : Cursor m0 c c d) :
    Match (EnvAt m0 d [(off (ep m0) (24 * c), 24)]) eqS d :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h frame_le (by native_decide), rfl, nofun, trivial⟩
    (frameSP f.frame)
    ⟨by change rg d .X21 = off (off (ep m0) (24 * c)) 16
        rw [off_off]; exact hx.x21, trivial⟩ trivial trivial trivial

omit [Labels] in
theorem inputLoad {p : BitVec 64} {v : EW} (h : NativeRustcVm.EWAt d.dmem p v) (l : Fin 3) :
    (EnvAt m0 d [(p, 24)]).load 1 (8 * l.val) 8 = (limb v l).toBitVec := by
  fin_cases l
  · exact load_ofMachine (r := 1) (b := p) (o := 0) rfl (by simpa only [off_zero, limb] using h.limb0)
  · exact load_ofMachine (r := 1) (b := p) (o := 8) rfl h.limb1
  · exact load_ofMachine (r := 1) (b := p) (o := 16) rfl h.limb2

end
end NativeRustcVmArm.Tables.TableWeights
