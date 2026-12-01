module

public import X86.Pilot.RV2Entry3
public import X86.Cfg.Rec
public meta import X86.Code.F.Whir_replay_whir_ccdce52b
public meta import X86.Sym

/-!
# `whir::replay_whir`: the contract

The steps composed: the entry (`entryA`, `entryB`) to the levels' head at level 0, a level's fold rounds (`rounds`, a
loop on the rounds left), a level below the last (`midLevel`) to the next head, the last level (`lastLevel`) to the
`Ok` exit, the levels (`levelsLoop`, a loop on the levels left), the exits (`e189`, `e178`, `e146`).
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Code.F.Whir_replay_whir_ccdce52b

@[expose] public section

variable [AllocModel] [XHostV]

/-- The callees' contracts, at their labels. -/
structure Callees : Prop where
  dc : Spec (Labels.label dcL) WdcModel.Pre WdcAp
  ss : Spec (Labels.label sscL) SkipScalars.Pre SkipScalars.Post
  gr : Spec (Labels.label grL) GrindCheck.Pre RVGrind.Post2
  sk : Spec (Labels.label sksL) SkipSamples.Pre RVSkipS.Post2
  ns : Spec (Labels.label nsL) NextScalar.Pre NextScalar.Post
  sq : Spec (Labels.label sqL) WsqModel.Pre WsqG
  sm : Spec (Labels.label smL) SpongeSample.Pre SpongeSample.Post
  mp : Spec (Labels.label mpL) MerklePaths.Pre MerklePaths.Post
  rs : Spec (Labels.label rsL) ReplaySc.Pre RsPost
  free : Spec (Labels.label "free") FreePre FreePost
  dr : Spec (Labels.label dropL) DropVec2.Pre DropVec2.Post

/-- The error exits to the return. -/
theorem x189 {k : Nat} (hp : Placed code k) (hc : Callees) {m : MachineData} (hpre : Pre m) {c : Cfg}
    {st : MachineState} (h : At189 k m c st) : Eventually stepX (Ret m) st := e189 hp hc.dr hpre h

theorem x178 {k : Nat} (hp : Placed code k) (hc : Callees) {m : MachineData} (hpre : Pre m) {c : Cfg}
    {st : MachineState} (h : At178 k m c st) : Eventually stepX (Ret m) st :=
  Eventually.bind (e178 hp hc.free hpre h) fun _ h1 => x189 hp hc hpre h1

/-- **A level's fold rounds** from `j` left: the last level's or a level below's values. -/
theorem rounds {k : Nat} (hp : Placed code k) (hc : Callees) {m : MachineData} (hpre : Pre m) (hok : OkCfg m)
    {c : Cfg} {l j : Nat} {st : MachineState} (hI : In k m c l j st) :
    Eventually stepX (fun st' => Ret m st' ∨ A156 k m c st' ∨ B88 k m c l st') st :=
  Sym.loop (Q := fun st' => Ret m st' ∨ A156 k m c st' ∨ B88 k m c l st') (fun n st => In k m c l n st)
    (fun n st hI => by
      refine Eventually.bind (s50 hp hc.ss hpre hI) fun _ h1 => ?_
      refine Eventually.bind (s55 hp hc.gr hpre h1) fun _ h2 =>
        h2.elim (fun h => Eventually.mono (x189 hp hc hpre h) fun _ h => .inl (.inl h)) fun h2 => ?_
      refine Eventually.bind (s60 hp hc.sk hpre h2) fun _ h3 =>
        h3.elim (fun h => Eventually.mono (x189 hp hc hpre h) fun _ h => .inl (.inl h)) fun h3 => ?_
      have hn := h3.2.1
      refine Eventually.mono (s65 hp hc.ss hpre hok h3) fun _ h4 => ?_
      rcases h4 with h4 | h4 | h4
      · exact .inr ⟨n - 1, by omega, h4⟩
      · exact .inl (.inr (.inl h4))
      · exact .inl (.inr (.inr h4))) hI

/-- **A level below the last**, from back at 88 to the next head. -/
theorem midLevel {k : Nat} (hp : Placed code k) (hc : Callees) {m : MachineData} (hpre : Pre m) (hok : OkCfg m)
    {c : Cfg} {l : Nat} {st : MachineState} (hB : B88 k m c l st) :
    Eventually stepX (fun st' => Ret m st' ∨ Hd k m c (l + 1) st') st := by
  have hsq : Spec (Labels.label sqL) WsqModel.Pre WsqModel.Post := Spec.post hc.sq fun _ _ _ h => h.1
  have e : ∀ {st'}, At189 k m c st' → Eventually stepX (fun st' => Ret m st' ∨ Hd k m c (l + 1) st') st' :=
    fun h => Eventually.mono (x189 hp hc hpre h) fun _ h => .inl h
  refine Eventually.bind (s88 hp hc.gr hpre hB) fun _ h1 => h1.elim e fun h1 => ?_
  refine Eventually.bind (s93 hp hc.sk hpre hok h1) fun _ h2 => h2.elim e fun h2 => ?_
  refine Eventually.bind (s98 hp hc.ns hpre h2) fun _ h3 => ?_
  refine Eventually.bind (s102 hp hc.gr hpre h3) fun _ h4 => h4.elim e fun h4 => ?_
  refine Eventually.bind (s107 hp hsq hpre hok h4) fun _ h5 => h5.elim e fun h5 => ?_
  refine Eventually.bind (s119 hp hc.sm hpre hok h5) fun _ h6 => ?_
  refine Eventually.bind (s126 hp hc.mp hpre hok h6) fun _ h7 => ?_
  refine Eventually.bind (s133 hp hc.free hpre hok h7) fun _ h8 =>
    h8.elim (fun h => Eventually.mono (x178 hp hc hpre h) fun _ h => .inl h) fun h8 => ?_
  exact Eventually.mono (s139 hp hpre hok h8) fun _ h => .inr h

/-- **The last level**, from its values to the return. -/
theorem lastLevel {k : Nat} (hp : Placed code k) (hc : Callees) {m : MachineData} (hpre : Pre m) (hok : OkCfg m)
    {c : Cfg} {st : MachineState} (hA : A156 k m c st) : Eventually stepX (Ret m) st := by
  refine Eventually.bind (s156 hp hc.ss hpre hok hA) fun _ h1 => ?_
  refine Eventually.bind (s164 hp hc.gr hpre h1) fun _ h2 => h2.elim (x189 hp hc hpre) fun h2 => ?_
  refine Eventually.bind (s185 hp hc.sq hpre hok h2) fun _ h3 => h3.elim (x189 hp hc hpre) fun h3 => ?_
  refine Eventually.bind (s216 hp hc.mp hpre hok h3) fun _ h4 => ?_
  refine Eventually.bind (s229 hp hc.rs hpre hok h4) fun _ h5 => h5.elim (x178 hp hc hpre) fun h5 => ?_
  refine Eventually.bind (s243 hp hc.free hpre h5) fun _ h6 => h6.elim (x178 hp hc hpre) fun h6 => ?_
  exact Eventually.bind (s257 hp hpre h6) fun _ h7 => e146 hp hc.dr hpre h7

/-- **The levels** from a head. -/
theorem levelsLoop {k : Nat} (hp : Placed code k) (hc : Callees) {m : MachineData} (hpre : Pre m) (hok : OkCfg m)
    {c : Cfg} {l : Nat} {st : MachineState} (hH : Hd k m c l st) : Eventually stepX (Ret m) st :=
  Sym.loop (Q := Ret m) (fun n st => ∃ l, n = LOf m - l ∧ Hd k m c l st) (fun n st ⟨l, hn, hH⟩ => by
    have hl := hH.1
    refine Eventually.bind (s44 hp hpre hH) fun _ h1 => ?_
    refine Eventually.bind (rounds hp hc hpre hok h1) fun _ h2 => ?_
    rcases h2 with h2 | h2 | h2
    · exact .done _ (.inl h2)
    · exact Eventually.mono (lastLevel hp hc hpre hok h2) fun _ h => .inl h
    · refine Eventually.mono (midLevel hp hc hpre hok h2) fun _ h3 => ?_
      rcases h3 with h3 | h3
      · exact .inl h3
      · exact .inr ⟨LOf m - (l + 1), by omega, l + 1, rfl, h3⟩) ⟨l, rfl, hH⟩

/-- **The contract of `whir::replay_whir`**: placed anywhere, given its callees' contracts, the replay as the
model's. -/
theorem spec {k : Nat} (hp : Placed code k) (hc : Callees) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entryA hp hc.dc hpre) fun _ h1 => ?_
  refine Eventually.bind (entryB hp hpre h1) fun _ h2 => h2.elim (.done _) fun ⟨hok, c, hH⟩ => ?_
  exact levelsLoop hp hc hpre hok hH

end

end X86.Pilot.RV2
