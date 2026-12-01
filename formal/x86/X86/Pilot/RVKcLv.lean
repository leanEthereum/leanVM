module

public import X86.Pilot.RVKcLvEntry
public import X86.Pilot.RVKcLvStepA
public import X86.Pilot.RVKcLvStepL
public import X86.Pilot.RVKcLvStepM
public import X86.Pilot.RVKcLvStepT
public import X86.Pilot.RVKc

/-!
# `keccak::replay_keccak` with the registry kept: the contract

`RVKc.spec`'s composition over the steps carrying `Lv` (`RVKcLvEntry`, `RVKcLvStep*`), with `replay_sumcheck`'s
contract `ReplayScLv.PostLv`: `specS` gives `Post` with every registry entry as at the entry (`PostS`), `specLv` its
form for callers (`PostLv`: every entry at an address of data memory kept, `RegInv` kept).
-/

namespace X86.Pilot.RVKc

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Code.F.Keccak_replay_keccak_72c08093
open X86.Pilot.RVKcLv

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The tail** from its start, the registry carried. -/
theorem tailALv {k : Nat} (hp : Placed code k) (hss : Spec (Labels.label sscL) SkipScalars.Pre SkipScalars.Post)
    (hrs : Spec (Labels.label rsL) ReplaySc.Pre ReplayScLv.PostLv) {m : MachineData} (hpre : Pre m) {x : TS}
    {st : MachineState} (hA : At k m 132 x (tl2 (pOf m)) (RT m) st) (hlv : Lv m st.data.dmem) :
    Eventually stepX (RetLv m) st :=
  Eventually.bind (s132Lv hp hrs hpre hA hlv) fun _ ⟨h1, l1⟩ =>
    Eventually.bind (s138Lv hp hrs hpre h1 l1) fun _ h2 => h2.elim (.done _) fun ⟨_, _, h2, l2⟩ =>
      Eventually.bind (s152Lv hp hss hpre h2 l2) fun _ h3 => h3.elim (.done _) fun ⟨_, _, h3, l3⟩ =>
        s157Lv hp hpre h3 l3

/-- **The tail** with more than one segment, the registry carried. -/
theorem tailBLv {k : Nat} (hp : Placed code k) (hns : Spec (Labels.label nsL) NextScalar.Pre NextScalar.Post)
    (hss : Spec (Labels.label sscL) SkipScalars.Pre SkipScalars.Post)
    (hrs : Spec (Labels.label rsL) ReplaySc.Pre ReplayScLv.PostLv) {m : MachineData} (hpre : Pre m) {r : Res}
    {st : MachineState} (hB : Back k m 124 r (tl1 (pOf m)) (RT m) true st) (hlv : Lv m st.data.dmem) :
    Eventually stepX (RetLv m) st :=
  Eventually.bind (s124Lv hp hns hpre hB hlv) fun _ h1 => h1.elim (.done _) fun ⟨_, _, h1, l1⟩ =>
    Eventually.bind (s130Lv hp hpre h1 l1) fun _ h2 => h2.elim (.done _) fun ⟨_, _, h2, l2⟩ =>
      tailALv hp hss hrs hpre h2 l2

/-- **A layer** from the loop's head, the registry carried: the head again, or the tail to the return. -/
theorem turnLv {k : Nat} (hp : Placed code k) (hgr : Spec (Labels.label grL) GrindCheck.Pre RVGrind.Post2)
    (hns : Spec (Labels.label nsL) NextScalar.Pre NextScalar.Post)
    (hss : Spec (Labels.label sscL) SkipScalars.Pre SkipScalars.Post)
    (hsm : Spec (Labels.label smL) SpongeSample.Pre SpongeSample.Post)
    (hrs : Spec (Labels.label rsL) ReplaySc.Pre ReplayScLv.PostLv) {m : MachineData} (hpre : Pre m) {n : Nat}
    {st : MachineState} (hH : Hd k m (n + 1) st) (hlv : Lv m st.data.dmem) :
    Eventually stepX (fun st' => RetLv m st' ∨ (Hd k m n st' ∧ Lv m st'.data.dmem)) st := by
  obtain ⟨-, hn, x, hA⟩ := hH
  refine Eventually.bind (s76Lv hp hss hpre hA hlv) fun _ ⟨h1, l1⟩ => ?_
  refine Eventually.bind (s80Lv hp hgr hpre h1 l1) fun _ h2 =>
    h2.elim (fun r => .done _ (.inl r)) fun ⟨_, _, h2, l2⟩ => ?_
  refine Eventually.bind (s85Lv hp hsm hpre h2 l2) fun _ h3 =>
    h3.elim (fun r => .done _ (.inl r)) fun ⟨_, _, h3, l3⟩ => ?_
  refine Eventually.bind (s89Lv hp hrs hpre h3 l3) fun _ ⟨h4, l4⟩ => ?_
  refine Eventually.bind (s94Lv hp hrs hpre h4 l4) fun _ h5 =>
    h5.elim (fun r => .done _ (.inl r)) fun ⟨_, _, h5, l5⟩ => ?_
  refine Eventually.bind (s101Lv hp hss hpre h5 l5) fun _ h6 =>
    h6.elim (fun r => .done _ (.inl r)) fun ⟨_, _, h6, l6⟩ => ?_
  refine Eventually.bind (s106Lv hp hsm hpre h6 l6) fun _ h7 =>
    h7.elim (fun r => .done _ (.inl r)) fun ⟨_, _, h7, l7⟩ => ?_
  refine Eventually.bind (s110Lv hp hrs hpre hn h7 l7) fun _ ⟨h8, l8⟩ => ?_
  rcases h8 with hH' | ⟨-, hT | hT⟩
  · exact .done _ (.inr ⟨hH', l8⟩)
  · exact Eventually.mono (tailALv hp hss hrs hpre hT l8) fun _ h => .inl h
  · exact Eventually.mono (tailBLv hp hns hss hrs hpre hT l8) fun _ h => .inl h

/-- **The contract of `keccak::replay_keccak` with the registry kept**: `spec`'s, and every registry entry as at the
entry (`PostS`), given `replay_sumcheck`'s contract with the registry kept (`ReplayScLv.PostLv`). -/
theorem specS {k : Nat} (hp : Placed code k) (hgr : Spec (Labels.label grL) GrindCheck.Pre RVGrind.Post2)
    (hsk : Spec (Labels.label sksL) SkipSamples.Pre RVSkipS.Post2)
    (hns : Spec (Labels.label nsL) NextScalar.Pre NextScalar.Post)
    (hss : Spec (Labels.label sscL) SkipScalars.Pre SkipScalars.Post)
    (hsm : Spec (Labels.label smL) SpongeSample.Pre SpongeSample.Post)
    (hrs : Spec (Labels.label rsL) ReplaySc.Pre ReplayScLv.PostLv) : Spec (Host.addrOf k) Pre PostS := by
  intro m hpre
  refine Eventually.mono ?_ fun (st : MachineState) (h : RetLv m st) => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
  have hloop : ∀ {st : MachineState}, Hd k m (depOf m) st → Lv m st.data.dmem → Eventually stepX (RetLv m) st :=
    fun hH hl => Sym.loop (Q := RetLv m) (fun n st => Hd k m n st ∧ Lv m st.data.dmem) (fun n st ⟨hH, hl⟩ => by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hH.1; omega⟩
      exact Eventually.mono (turnLv hp hgr hns hss hsm hrs hpre hH hl) fun _ h =>
        h.elim .inl fun h' => .inr ⟨n', by omega, h'⟩) ⟨hH, hl⟩
  refine Eventually.bind (entryLv hp hgr hpre) fun _ h => h.elim (.done _) fun ⟨⟨hsh, hB⟩, l0⟩ => ?_
  refine Eventually.bind (s43Lv hp hsk hpre hB l0) fun _ h1 => h1.elim (.done _) fun ⟨_, hA, l1⟩ => ?_
  refine Eventually.bind (s48Lv hp hns hpre hsh hA l1) fun _ h2 => ?_
  rcases h2 with ⟨hH, l2⟩ | ⟨hN, l2⟩
  · exact hloop hH l2
  · exact Eventually.bind (s54Lv hp hpre hsh hN l2) fun _ h3 => h3.elim (.done _) fun ⟨hH, l3⟩ => hloop hH l3

/-- **The contract of `keccak::replay_keccak` for callers holding blocks**: `spec`'s, every registry entry at an
address of data memory at the entry as it was, and `RegInv` kept (`PostLv`). -/
theorem specLv {k : Nat} (hp : Placed code k) (hgr : Spec (Labels.label grL) GrindCheck.Pre RVGrind.Post2)
    (hsk : Spec (Labels.label sksL) SkipSamples.Pre RVSkipS.Post2)
    (hns : Spec (Labels.label nsL) NextScalar.Pre NextScalar.Post)
    (hss : Spec (Labels.label sscL) SkipScalars.Pre SkipScalars.Post)
    (hsm : Spec (Labels.label smL) SpongeSample.Pre SpongeSample.Post)
    (hrs : Spec (Labels.label rsL) ReplaySc.Pre ReplayScLv.PostLv) : Spec (Host.addrOf k) Pre PostLv :=
  fun m hm => Eventually.mono (specS hp hgr hsk hns hss hsm hrs m hm) fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, postLv_of h3⟩

end

end X86.Pilot.RVKc
