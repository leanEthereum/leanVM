module

public import Elf.X64.Sym.AccFrame
public import Elf.X64.Frame
import all Elf.X64.Sym.AccFrame
import all Elf.X64.Frame
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# A confined run of the stripped host

`Eventually.lift_stripZmmsDf` lifts a run of the host without AVX, `cld` and `std` to the host, the vector registers and the
direction flag kept. `Eventually.lift_stripZmmsDfAcc` does it for a run under `step1Acc Rd Wr`: the accesses are the same,
since an instruction that the strip replaces never runs.
-/

namespace NativeRustcX64

open Sym (step1Acc)

public section

variable {Rd Wr : BitVec 64 → Prop}

/-- What the accesses' check and the plain semantics say of one run, together. -/
private theorem allAcc_and {P Q R : MachineState → Prop} (hR : ∀ s, P s → Q s → R s) {e : Effects}
    (h : e.AllAcc Rd Wr P) (h' : e.All Q) : e.AllAcc Rd Wr R := by
  induction e with
  | done _ => exact hR _ h h'
  | undefined _ ih => exact fun v => ih v (h v) (h' v)
  | require_read_access _ _ ih => exact ⟨h.1, ih () h.2 h'⟩
  | require_write_access _ _ ih => exact ⟨h.1, ih () h.2 h'⟩
  | require_exec_access _ _ ih => exact ih () h h'
  | _ => exact False.elim h

private theorem directives_strip_acc [Kraken.Labels] (K : Keep) (ds : List (Kraken.Sized Directive))
    (hpos : ∀ sd ∈ ds, K.ok sd.directive = false → 0 < sd.size) (pc : Int64) {m : MachineData}
    {ret : Int64 → MachineData → Effects} {P : MachineState → Prop}
    (h : (Directives.interp (ds.map (stripSized K)) m pc ret).AllAcc Rd Wr P) :
    (Directives.interp ds m pc ret).AllAcc Rd Wr P := by
  induction ds generalizing pc m with
  | nil => exact h
  | cons hd tl ih =>
    simp only [List.map_cons, Directives.interp, size_stripSized] at h ⊢
    have hs := hpos hd List.mem_cons_self
    obtain ⟨d, size⟩ := hd
    dsimp only [stripSized] at h hs ⊢
    cases hno : K.ok d with
    | true =>
      rw [stripWith_of_ok hno] at h
      exact directive_acc d _ (fun m₁ _ h' => ih (fun sd hsd => hpos sd (List.mem_cons_of_mem _ hsd)) _ h')
        (fun _ _ _ h' => h') h
    | false =>
      have hne : (size == 0) = false := by simpa using Nat.pos_iff_ne_zero.mp (hs hno)
      simp only [stripWith, hno, Bool.false_eq_true, ↓reduceIte, Directive.interp, hne, Kraken.Effects.AllAcc] at h

/-- A confined step of the stripped host is one of the host, the vector registers and the direction flag kept. -/
theorem step1Acc_lift_stripZmmsDf [h : Host] {s : MachineState} {P Q : MachineState → Prop}
    (hstep : step1Acc Rd Wr (@Host.exe (stripZmmsDfHost h)) s P)
    (hPQ : ∀ st', st'.data.zmms = s.data.zmms → st'.data.df = s.data.df → P st' → Q st') :
    step1Acc Rd Wr Host.exe s Q := by
  have h2 : step1 Host.exe s fun st' => st'.data.zmms = s.data.zmms ∧ st'.data.df = s.data.df :=
    step1_lift_stripZmmsDf (P := P) (Kraken.Effects.AllAcc.all hstep) fun _ hz hd _ => ⟨hz, hd⟩
  have h1 : step1Acc Rd Wr Host.exe s P := by
    unfold step1Acc Executable.step at hstep ⊢
    have hL := stripHost_labels zmmsDfKeep h
    simp only [instLabelsOfHost] at hL
    dsimp only at hstep ⊢
    rw [hL, directivesAtAddress_strip zmmsDfKeep h] at hstep
    exact directives_strip_acc zmmsDfKeep _
      (fun sd hsd => pos_of_mem_directivesAtAddress zmmsDfKeep h hsd) s.pc hstep
  exact allAcc_and (fun st' hp hz => hPQ st' hz.1 hz.2 hp) h1 h2

/-- **The lift of a confined run**: a run of `stripZmmsDfHost h` that accesses only `Rd` and `Wr` is one of `h`, and keeps
the vector registers and the direction flag. -/
theorem Eventually.lift_stripZmmsDfAcc [h : Host] {s : MachineState} {Q : MachineState → Prop}
    (hev : Eventually (step1Acc Rd Wr (@Host.exe (stripZmmsDfHost h))) Q s) :
    Eventually (step1Acc Rd Wr Host.exe)
      (fun st => Q st ∧ st.data.zmms = s.data.zmms ∧ st.data.df = s.data.df) s := by
  induction hev with
  | done s' hq => exact Eventually.done _ ⟨hq, rfl, rfl⟩
  | step s' mid hstep _ ih =>
    refine Eventually.step _ _ ?_ (fun _ hnext => hnext)
    exact step1Acc_lift_stripZmmsDf hstep fun st' hz hd hmid =>
      Eventually.monoR (ih st' hmid) fun st ⟨hq, hz2, hd2⟩ => ⟨hq, hz2.trans hz, hd2.trans hd⟩

end

end NativeRustcX64
