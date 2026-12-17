module

public import FieldAsm.X64.Lanes

/-!
# Running a straight-line fragment

`field_step` runs one VEX instruction of a fragment: its result becomes the next state's register.

After the last one, `Keeps.set` discharges the frame register by register.
-/

@[expose] public section

namespace FieldAsm.X64

open LeanVM.Parameters FieldAsm.Statement.X64

/-- One directive that falls through to `s'`, from which the rest of the fragment runs. -/
theorem wp_step [Host] {d : Directive} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} (s' : MachineData)
    (h : ∀ r next jmp post, (next s').All post → (d.interp s r next jmp).All post)
    (hp : Program.wp p Q E s') : Program.wp (d :: p) Q E s := by
  refine Program.wp_cons fun k hk => Host.eventually_of_interp (p := []) hk (h _ _ _ _ ?_)
  exact Or.inl ⟨rfl, hp⟩

/-- The empty fragment ends where it starts. -/
theorem wp_nil [Host] {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (h : Q s) : Program.wp [] Q E s :=
  fun _ _ => Eventually.done _ (Or.inl ⟨by simp, h⟩)

/-- Writing a full register leaves the others. -/
private theorem _root_.RegZmms.get512_set512 (z : RegZmms) (r r' : RegMm) (v : BitVec 512) :
    (z.set512 r v).get512 r' = if r = r' then v else z.get512 r' := by
  cases r <;> cases r' <;> rfl

/-- Reading an xmm register after a VEX write of one. -/
theorem get_setAvxReg (s : MachineData) (r r' : RegMm) (v : BitVec 128) :
    (s.setAvxReg (.xmm r) v).zmms.get (.xmm r') = if r = r' then v else s.zmms.get (.xmm r') := by
  by_cases h : r = r'
  · subst h
    ext i hi
    simp only [AvxWidth.bits] at hi
    simp [MachineData.setAvxReg, RegZmms.get, RegZmms.set, RegZmms.get512_set512, AvxReg.base,
      BitVec.take, show i < 512 by omega, hi]
  · simp [MachineData.setAvxReg, RegZmms.get, RegZmms.set, RegZmms.get512_set512, AvxReg.base, h]

/-- A VEX write of an xmm register leaves the other full registers. -/
private theorem get512_setAvxReg (s : MachineData) (r r' : RegMm) (v : BitVec 128) (h : r ≠ r') :
    (s.setAvxReg (.xmm r) v).zmms.get512 r' = s.zmms.get512 r' := by
  simp [MachineData.setAvxReg, RegZmms.set, RegZmms.get512_set512, h]

end FieldAsm.X64

namespace FieldAsm.Statement.X64.Keeps

/-- Nothing has changed yet. -/
theorem refl (writes : List RegMm) (s : MachineData) : Keeps writes s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- A write of a listed register keeps the frame. -/
theorem set {writes : List RegMm} {s s' : MachineData} {r : RegMm} {v : BitVec 128}
    (h : Keeps writes s s') (hr : r ∈ writes) : Keeps writes s (s'.setAvxReg (.xmm r) v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun r' hr' => ?_⟩
  rw [FieldAsm.X64.get512_setAvxReg _ _ _ _ (by rintro rfl; exact hr' hr), h5 r' hr']

end FieldAsm.Statement.X64.Keeps

namespace FieldAsm.X64

open LeanVM.Parameters FieldAsm.Statement.X64

/-- The statement's quadwords are `q2`'s. -/
theorem pair_eq_q2 (lo hi : K) : pair lo hi = q2 (bits hi) (bits lo) := rfl

/-- A register whose low quadword is known. -/
theorem exists_eq_q2 {v : BitVec 128} {l : BitVec 64} (h : low v = l) : ∃ u, v = q2 u l :=
  ⟨high v, by rw [← h, q2_high_low]⟩

/-- Runs the next instruction: its result is the next state's register. -/
scoped macro "field_step" : tactic => `(tactic| (
  refine wp_step ?s (fun r next jmp post hn => ?h) ?p
  case h =>
    simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
      MachineData.setAvx, Effects.All, ConstExpr.interp, get_setAvxReg, Int64.toBitVec_ofNat, BitVec.take] at hn ⊢
    exact hn))

/-- Discharges the frame of a run of listed register writes. -/
scoped macro "field_keeps" : tactic => `(tactic| (
  repeat (refine Keeps.set ?_ (by simp))
  exact Keeps.refl _ _))

end FieldAsm.X64
