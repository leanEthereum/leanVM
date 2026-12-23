module

public import ProverX64V3Clmul.Ntt.Transform.ValPM
public import ProverX64V3Clmul.Ntt.Transform.Steps2
public import ProverX64V3Clmul.Ntt.Transform.Segs

/-!
# `transform`'s run: the steps and how they compose

`Call.From`, a step from a cut with its fact; `Call.Steps`, the steps not yet proved; `Call.andThen`, `Call.seg`.
The run (`Run`) is the steps one after another:

`entry → c66 → c106 → c140 → c157 → (c180 → c196 → c291 ⇒ c427 →) c430 → (c439 → c816 →) c820 → (c841 →) c842`,
then `c842 → c1160`, or through `c926 ⇒ c1158` or `c1022 ⇒ c1158` to `c1160`; from `c1160` the return, or
`c1231 ⇒ c1417` and the return (`⇒` a segment).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform (code)

set_option Elab.async false

@[expose] public section

section
variable [Host]

/-- **From cut `A`** with its fact, the machine reaches a stop or `R`. -/
def Call.From (k : Nat) (c : Call) (PM : PMem) (A : Cut2) (R : MachineState → Prop) : Prop :=
  ∀ g st, c.AtF k PM A g st → Eventually (step1 Host.exe) (fun s ↦ AtStop s ∨ R s) st

/-- **The steps from cut to cut not yet proved**, the walks' edges through a call (`__tls_get_addr`'s at
430, 842 and 1160, `replicate`'s at 820) and the gathered passes' loop (`s439`, its dispatch's segment
`Segments.gathered` among its hypotheses). -/
structure Call.Steps (k : Nat) (c : Call) (PM : PMem) : Prop where
  s430 : c.From k PM c430 (fun s ↦ c.Lands k PM c439 s ∨ c.Lands k PM c820 s)
  s439 : c.From k PM c439 (c.Lands k PM c816)
  s820 : c.From k PM c820 (fun s ↦ c.Lands k PM c841 s ∨ c.Lands k PM c842 s)
  s841 : c.From k PM c841 (c.Lands k PM c842)
  s842 : c.From k PM c842 (fun s ↦ c.Lands k PM c926 s ∨ c.Lands k PM c1022 s ∨ c.Lands k PM c1160 s)
  s1160 : c.From k PM c1160 (fun s ↦ c.Lands k PM c1231 s ∨ c.Ret1160 k PM s)

/-- **`transform`'s run ends** at a stop or its return. -/
def Call.Fin (c : Call) (s : MachineState) : Prop := c.Ret s ∨ AtStop s

variable {k : Nat} {c : Call} {PM : PMem}

/-- A stop or `R`, then from `R` to `Fin`: `Fin`. -/
theorem Call.andThen {R : MachineState → Prop} {st : MachineState}
    (h : Eventually (step1 Host.exe) (fun s ↦ AtStop s ∨ R s) st)
    (hR : ∀ s, R s → Eventually (step1 Host.exe) c.Fin s) : Eventually (step1 Host.exe) c.Fin st :=
  h.bind fun s hs ↦ hs.elim (fun h ↦ .done _ (.inr h)) (hR s)

/-- A segment as a step. -/
theorem Call.seg {A B : Cut2} (h : SegSpec k c.m0 c.Out c.heap (fact c PM) AtStop A B) :
    c.From k PM A (c.Lands k PM B) := h

/-- **At `c66` with its fact**: the entry's step's facts (`P66`) give the base part, and `PMOk.entry` the
phase-memory part. -/
theorem Pre.at66 (hp : Pre c) (hPM : PMOk c PM) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (c.heap 66) c66 c.P66 g s) : c.AtF k PM c66 g s := by
  obtain ⟨hdf, hfr, -, h21, h29⟩ := hA.p
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have h8 : g 8 = reg c.m0 .r8 := hA.fixed.regs .r8
  refine { hA with p := ⟨⟨by decide, ⟨hdf, h21, h29⟩, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
    fun h ↦ absurd h (by decide),
    fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
    fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
    fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
    fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
    fun h ↦ absurd h (by decide)⟩, hPM.entry hp g s.data h17 h8 hfr hA.kept⟩ }

end

end

end ProverX64V3Clmul.Ntt.Transform
