module

public import X86.Pilot.ConstraintsProveSetupFe
import all X86.Pilot.ConstraintsProveWalksA
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`'s setup: walk `w86`'s environment

Walk `w86` (from 86) reads the frame (region 0) and writes the slot (region 1, at frame 616's word) on the exit path
without airs. Its environment from `C86` (`E86`, `env86`) and the frame's words it loads (`load86`).
-/

namespace X86.Pilot.ConstraintsProveSetupW86

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveKit X86.Pilot.ConstraintsProveSetupEq
open X86.Pilot.ConstraintsProveSetupFe
open X86.Pilot.ConstraintsProveInit (Apart.sub)
open X86.Pilot.ConstraintsProveWalksA X86.Code.F.Constraints_prove

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- `w86`'s environment: the frame, the slot; calls return to 812 (`free` of the `eq` table). -/
def E86 (k : Nat) (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(R0 m, 832), (outP m, 48)] (fun _ => 0) (Host.addrOf (k + 812)).toBitVec

/-- The frame's words `w86` loads. -/
theorem load86 (hpre : Pre K Kc D m) {k : Nat} {st : MachineState} (hB : Body K m st) {o : Nat} (ho : o + 8 ≤ 800) :
    (Sym.load 0 (o + 32) 8).eval (E86 k m st) = word st.data.dmem (fa m o) := by
  obtain ⟨m0, -⟩ := r0_map hpre hB.ko
  unfold E86
  rw [show (Sym.load 0 (o + 32) 8).eval (Env.ofMachine st.data [(R0 m, 832), (outP m, 48)] (fun _ => 0)
      (Host.addrOf (k + 812)).toBitVec) = (Env.ofMachine st.data [(R0 m, 832), (outP m, 48)] (fun _ => 0)
      (Host.addrOf (k + 812)).toBitVec).load 0 (o + 32) 8 from rfl,
    load_eq (r := 0) rfl m0 (by omega), r0_add]

/-- **`w86`'s environment** from `C86`: well formed, matching `S86`. -/
theorem env86 (hpre : Pre K Kc D m) {k : Nat} {tp : BitVec 64} {st : MachineState} (h : C86 k K m tp st) :
    (E86 k m st).WF ∧ Match (E86 k m st) S86 st.data := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  have oM := wr_map hpre hB (w := (outP m, 48)) (by simp)
  have oN := (hpre.wMap (outP m, 48) (by simp)).2
  have hA : Apart (outP m) 48 (W K m) (stack + K + 8) :=
    ConstraintsProveKit.Sep.ap hpre.wSep (i := 0) (j := 1) (by decide) (by simp [wrL]) (by simp [wrL])
      (by show stack + K + 8 ≠ 0; omega)
  have a01 : Apart (R0 m) 832 (outP m) 48 := Apart.symm (Apart.sub hA (Nat.le_refl _) (Nat.le_refl _) r1
    (by omega))
  have hwf : (E86 k m st).WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨oM, oN⟩, trivial⟩
    (List.Pairwise.cons (fun _ h => by rw [List.mem_singleton] at h; subst h; exact a01) (List.pairwise_singleton _ _))
  refine ⟨hwf, ?_⟩
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_32 m).symm
  have h0 : Match (E86 k m st) (init [832, 48] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
  refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
  · rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
  · rw [Env.base_eq (b := outP m) (n := 48) rfl]
    exact (load86 hpre hB (o := 616) (by decide)).trans ((h.ws (616, outP m) (by simp [wsE, ws0])).trans
      (BitVec.add_zero _).symm)

end

end

end X86.Pilot.ConstraintsProveSetupW86
