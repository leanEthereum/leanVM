module

public import ProverX64V3Clmul.Ntt.Transform.Exit
public import ProverX64V3Clmul.Ntt.Transform.Steps1
public import ProverX64V3Clmul.Ntt.Transform.Segs

/-!
# `transform` meets its contract

`transform_spec`: `TransformSpec`, from the entry's step (`Pre.entry_step`), the steps from cut to cut
(`Call.s66`, and those past `c106`, `Call.Steps`), the segments the walks do not cross (`Segments`), the
returns (`Call.s1160`, `Call.s1417`) and what the phase-memory part gives (`PMOk`, `PMExit`). Outside the
segments the cuts' graph has no loop (the gathered passes' loop is inside `Call.Steps.s439`), so the run is
the steps one after another:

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

/-- **The steps from cut to cut past `c106`**, each a lemma of the walks; `s439` runs the gathered
passes' loop, its dispatch's segment (`Segments.gathered`) among its hypotheses. -/
structure Call.Steps (k : Nat) (c : Call) (PM : PMem) : Prop where
  s106 : c.From k PM c106 (c.Lands k PM c140)
  s140 : c.From k PM c140 (c.Lands k PM c157)
  s157 : c.From k PM c157 (fun s ↦ c.Lands k PM c180 s ∨ c.Lands k PM c430 s)
  s180 : c.From k PM c180 (c.Lands k PM c196)
  s196 : c.From k PM c196 (c.Lands k PM c291)
  s427 : c.From k PM c427 (c.Lands k PM c430)
  s430 : c.From k PM c430 (fun s ↦ c.Lands k PM c439 s ∨ c.Lands k PM c820 s)
  s439 : c.From k PM c439 (c.Lands k PM c816)
  s816 : c.From k PM c816 (c.Lands k PM c820)
  s820 : c.From k PM c820 (fun s ↦ c.Lands k PM c841 s ∨ c.Lands k PM c842 s)
  s841 : c.From k PM c841 (c.Lands k PM c842)
  s842 : c.From k PM c842 (fun s ↦ c.Lands k PM c926 s ∨ c.Lands k PM c1022 s ∨ c.Lands k PM c1160 s)
  s1158 : c.From k PM c1158 (c.Lands k PM c1160)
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
    fun h ↦ absurd h (by decide)⟩, hPM.entry hp g s.data h17 h8 hfr hA.kept⟩ }

/-- **`transform`'s run**, from the entry: a stop or the return in `TransformPost`. -/
theorem Call.run (hk : Placed code k) (hp : Pre c) (hPM : PMOk c PM) (hX : PMExit c PM)
    (hseg : Segments k c.m0 c.Out c.heap (fact c PM) AtStop) (hs : c.Steps k PM) :
    Eventually (step1 Host.exe) c.Fin ⟨c.m0, Host.addrOf k⟩ := by
  have f1417 : ∀ s, c.Lands k PM c1417 s → Eventually (step1 Host.exe) c.Fin s := fun s ⟨g, hA⟩ ↦
    (Call.s1417 hk hp hX hA).mono fun _ h ↦ .inl h
  have f1160 : ∀ s, c.Lands k PM c1160 s → Eventually (step1 Host.exe) c.Fin s := fun s ⟨g, hA⟩ ↦
    Call.andThen (hs.s1160 g s hA) fun s h ↦ h.elim
      (fun ⟨g, h⟩ ↦ Call.andThen (Call.seg hseg.handOver g s h) f1417)
      (fun h ↦ .done _ (.inl (Call.ret1160 hp hX h)))
  have f1158 : ∀ s, c.Lands k PM c1158 s → Eventually (step1 Host.exe) c.Fin s := fun s ⟨g, hA⟩ ↦
    Call.andThen (hs.s1158 g s hA) f1160
  have f842 : ∀ s, c.Lands k PM c842 s → Eventually (step1 Host.exe) c.Fin s := fun s ⟨g, hA⟩ ↦
    Call.andThen (hs.s842 g s hA) fun s h ↦ by
      rcases h with ⟨g, h⟩ | ⟨g, h⟩ | h
      · exact Call.andThen (Call.seg hseg.withMessage g s h) f1158
      · exact Call.andThen (Call.seg hseg.deep g s h) f1158
      · exact f1160 s h
  have f820 : ∀ s, c.Lands k PM c820 s → Eventually (step1 Host.exe) c.Fin s := fun s ⟨g, hA⟩ ↦
    Call.andThen (hs.s820 g s hA) fun s h ↦ h.elim (fun ⟨g, h⟩ ↦ Call.andThen (hs.s841 g s h) f842) (f842 s)
  have f430 : ∀ s, c.Lands k PM c430 s → Eventually (step1 Host.exe) c.Fin s := fun s ⟨g, hA⟩ ↦
    Call.andThen (hs.s430 g s hA) fun s h ↦ h.elim
      (fun ⟨g, h⟩ ↦ Call.andThen (hs.s439 g s h) fun s ⟨g, h⟩ ↦ Call.andThen (hs.s816 g s h) f820) (f820 s)
  have f180 : ∀ s, c.Lands k PM c180 s → Eventually (step1 Host.exe) c.Fin s := fun s ⟨g, hA⟩ ↦
    Call.andThen (hs.s180 g s hA) fun s ⟨g, h⟩ ↦ Call.andThen (hs.s196 g s h) fun s ⟨g, h⟩ ↦
      Call.andThen (Call.seg hseg.transpose g s h) fun s ⟨g, h⟩ ↦ Call.andThen (hs.s427 g s h) f430
  refine Call.andThen (hp.entry_step hk) fun s ⟨g, hA⟩ ↦ ?_
  refine Call.andThen (Call.s66 hk hp hPM (hp.at66 hPM hA)) fun s ⟨g, h⟩ ↦ ?_
  refine Call.andThen (hs.s106 g s h) fun s ⟨g, h⟩ ↦ Call.andThen (hs.s140 g s h) fun s ⟨g, h⟩ ↦ ?_
  exact Call.andThen (hs.s157 g s h) fun s h ↦ h.elim (f180 s) (f430 s)

/-- **A call of the contract**: the runtime `rt` with `S` bytes of stack, the dispatcher's `WORKER_ID` at
`cell`, its block of thread-local storage at `tb` and `SCRATCH` at `@DTPOFF` `off`, a sink that meets its
contract with `Ss` bytes of stack, whose calls keep its invariant and compose apart from the bytes `A`, which
miss the window's words, the stack fitting the sink's (`TransformSpec`'s hypotheses). -/
structure Call.Of [Kraken.Labels] (rt : Runtime) (S Ss : Nat) (cell tb : BitVec 64) (off : Nat) (c : Call) :
    Prop where
  hrt : c.rt = rt
  hS : c.S = S
  hcell : c.cell = cell
  htb : c.sc.tbs 0 = tb
  hoff : c.sc.off = off
  sink : SinkSpec rt Ss c.a.sink c.j c.J c.H
  steps : c.j.Steps
  composes : ∃ A : BitVec 64 → Prop, c.j.Composes c.J c.H A ∧
    ∀ p, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) p → ¬ A p
  fits : TransformFits S Ss

/-- **`transform` meets its contract**, for a frame within the stack, given for each call of the contract
the phase-memory part `PM c` of its facts with what the walks and the returns need of it (`PMOk`,
`PMExit`), the segments the walks do not cross (`Segments`) and the steps past `c106` (`Call.Steps`). -/
theorem transform_spec {k : Nat} (hk : Placed code k) {rt : Runtime} {S Ss : Nat} {cell tb : BitVec 64}
    {off : Nat} (PM : Call → PMem)
    (hPM : ∀ c, Pre c → c.Of rt S Ss cell tb off → PMOk c (PM c))
    (hX : ∀ c, Pre c → c.Of rt S Ss cell tb off → PMExit c (PM c))
    (hseg : ∀ c, Pre c → c.Of rt S Ss cell tb off → Segments k c.m0 c.Out c.heap (fact c (PM c)) AtStop)
    (hs : ∀ c, Pre c → c.Of rt S Ss cell tb off → c.Steps k (PM c)) :
    TransformSpec rt S Ss cell tb off := by
  intro σ T pool wp sc a j J H A htb hoff hsink hsteps hcomp hwA hfits m hpre
  let c : Call := ⟨rt, S, σ, T, pool, wp, cell, sc, a, j, J, H, m⟩
  have hp : Pre c := ⟨hpre, show fsz ≤ S by unfold TransformFits at hfits; simp only [fsz]; omega⟩
  have hc : c.Of rt S Ss cell tb off := ⟨rfl, rfl, rfl, htb, hoff, hsink, hsteps, ⟨A, hcomp, hwA⟩, hfits⟩
  have hlab : Kraken.label! transformLabel = Host.addrOf (k + 0) := hk.label (j := 0) rfl
  rw [hlab, Nat.add_zero]
  exact Call.run hk hp (hPM c hp hc) (hX c hp hc) (hseg c hp hc) (hs c hp hc)

end

#guard_axioms transform_spec

end

end ProverX64V3Clmul.Ntt.Transform
