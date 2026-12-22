module

public import NativeRustcVmX64.Whir.NextLevel.Exec
public import NativeRustcVmX64.Whir.TFrame
public import NativeRustcVm.Whir.Model
public import NativeRustcVm.Whir.Sample
public import NativeRustcVmX64.Whir.MathFrame
public import NativeVm.Math.Whir.Roots
public meta import NativeRustcVmX64.Spec.Whir

namespace NativeRustcVmX64.Whir.Levels.NL

open NativeRustcX64 NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Transcript (Frame)
open NativeRustcVm (EWAt BufEWAt BufWordsAt)
open LeanVM.Parameters

@[expose] public section

abbrev prefixFrame (m : MachineData) := stackBelow m 256
abbrev atF (m : MachineData) (o : Nat) := off (prefixFrame m) o
abbrev pendingAddr (m : MachineData) (w : WhirStateW) :=
  off (stackArg m 2) (gluedOff + 8 + gluedBytes * w.glued.size)

abbrev queryRegion (m : MachineData) (w : WhirStateW) := off (pendingAddr m w) 760
abbrev pointRegion (m : MachineData) (w : WhirStateW) := off (pendingAddr m w) 32

abbrev nlMu (m : MachineData) := (stackArg m 1).toNat
abbrev nlWidth (m : MachineData) := 3 * 2 ^ (reg m .r8).toNat
abbrev nlHeight (m : MachineData) := nlMu m - (reg m .r8).toNat + (reg m .r9).toNat
abbrev nlCommit (m : MachineData) := readCommitment (nlHeight m) (nlWidth m) (nlWidth m)

abbrev nlGrind := grind Whir.queryGrindingBits

abbrev prefixRun (m : MachineData) (s : TState) (level : Whir.Level) (w : WhirStateW)
    (alphas : Array EW) : Option (WhirStateW × TState) :=
  (nextLevelM (reg m .rsi).toNat level ⟨(reg m .r8).toNat, (reg m .r9).toNat, 0⟩
    (stackArg m 1).toNat w alphas).run s

/-- The suffix after the batching scalar has been squeezed; it has not yet read any openings. -/
def afterSqueezeRun (index : Nat) (w : WhirStateW) (alphas ood : Array EW) (v : EW)
    (qs : Array UInt64) (lam : EW) (s' : TState) : Option (WhirStateW × TState) :=
  ((queryOpenings index qs).run s').bind fun (rows, s'') ↦
    (qs.mapM rows.leaf).map fun words ↦ (glueLevel w lam ood v qs (batchedOf index alphas words lam), s'')

def beforeQueries (m : MachineData) (level : Whir.Level) (w : WhirStateW)
    (alphas ood : Array EW) (v : EW) (s : TState) : Option (WhirStateW × TState) :=
  ((sampleQueries (nlMu m + level.logInvRate) level.queries).run s).bind fun (qs, t) ↦
    afterSqueezeRun (reg m .rsi).toNat w alphas ood v qs (sq t).1 (sq t).2

abbrev PrefixGoal [Host] (a : NativeRustcVm.Region) (s : TState) (level : Whir.Level)
    (w : WhirStateW) (alphas : Array EW) (m : MachineData) (st : MachineState) :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ NextLevelPost a s level w alphas m st.data

abbrev prefixOut (m : MachineData) (w : WhirStateW) (p : BitVec 64) :=
  NativeRustcVm.InRange (pendingAddr m w) gluedBytes p ∨
  NativeRustcVm.InRange (reg m .rdi) tstateBytes p

abbrev PrefixBody (m : MachineData) (w : WhirStateW) (d : MachineData) :=
  NativeRustcVmX64.Whir.WFr m 256 nextLevelStack slots (prefixOut m w) d

abbrev PrefixCall (m : MachineData) (w : WhirStateW) (a : NativeRustcVm.Region)
    (s : TState) (d : MachineData) :=
  NativeRustcVmX64.Whir.AtCall m 256 nextLevelStack slots (prefixOut m w) (reg m .rdi) a s d

structure PrefixInput [Labels] (a : NativeRustcVm.Region) (s : TState) (level : Whir.Level)
    (w : WhirStateW) (m : MachineData) : Prop where
  whir : WhirT m (reg m .rdi) a nextLevelStack
  args : ArgsOk m 3
  ts : TStateAt m.dmem (reg m .rdi) a s
  roots : s.roots.size < maxRoots
  narrow : OpenOk a s
  work : WhirAt m.dmem (stackArg m 2) w
  rateReg : (reg m .rdx).toNat = level.logInvRate
  countReg : (reg m .rcx).toNat = level.queries
  rate : level.logInvRate < 64
  count : level.queries ≤ queryCap
  width : nlWidth m ≤ maxLeafWords
  nextRate : (reg m .r9).toNat < 64
  mu : nlMu m ≤ stackCap
  room : w.glued.size < gluedCap
  output : WhirOut m (reg m .rdi) a (stackArg m 2) whirBytes nextLevelStack
  argT : NativeRustcVm.Apart (rspOf m + 8#64) 24 (reg m .rdi) tstateBytes
  argW : NativeRustcVm.Apart (rspOf m + 8#64) 24 (stackArg m 2) whirBytes
  got : GotAt m nextLevelStack
    ([(reg m .rdi, tstateBytes), (a.addr, a.size), (stackArg m 2, whirBytes),
      (rspOf m + 8#64, 24)] ++ rodataAreas) ["memcpy", "memset"]

/-- At `b12`, the pending record holds the OOD point and query list, but is not yet committed. -/
structure AfterSqueeze [Labels] (a : NativeRustcVm.Region) (s : TState) (level : Whir.Level)
    (w : WhirStateW) (alphas : Array EW) (m : MachineData) (ood : Array EW) (v : EW)
    (qs : Array UInt64) (lam : EW) (s' : TState) (d : MachineData) : Prop where
  frame : Transcript.Frame m 256 slots 8 d
  changes : ChangesIn m d nextLevelStack [⟨stackArg m 2, whirBytes⟩, ⟨reg m .rdi, tstateBytes⟩]
  work : WhirAt d.dmem (stackArg m 2) w
  point : BufEWAt d.dmem (off (pendingAddr m w) 32) stackCap ood.toList
  queries : BufWordsAt d.dmem (off (pendingAddr m w) 760) queryCap qs.toList
  oodValue : EWAt d.dmem (atF m 88) v
  challenge : EWAt d.dmem (atF m 184) lam
  ts : TStateAt d.dmem (reg m .rdi) a s'
  openOk : OpenOk a s'
  index : reg d .rbx = reg m .rsi
  transcript : reg d .r15 = reg m .rdi
  pending : reg d .r14 = pendingAddr m w
  model : prefixRun m s level w alphas = afterSqueezeRun (reg m .rsi).toNat w alphas ood v qs lam s'

end

end NativeRustcVmX64.Whir.Levels.NL

namespace NativeRustcVmX64.Whir.Levels.NL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Whir LeanVM.Parameters

public section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m d : MachineData} {alphas : Array EW}

theorem PrefixInput.of_pre (h : NextLevelPre a s level w alphas m) : PrefixInput a s level w m := by
  obtain ⟨ht, ha, hs, hr, ho, hw, hrate, hqs, _, _, _, hlr, hlq, hwidth, hnr, hm, hroom, hout, hat, haw, hg⟩ := h
  exact ⟨ht, ha, hs, hr, ho, hw, hrate, hqs, hlr, hlq, hwidth, hnr, hm, hroom, hout, hat, haw, hg⟩

abbrev PrefixInput.stack (c : PrefixInput a s level w m) := c.whir.1
abbrev PrefixInput.workOut (c : PrefixInput a s level w m) := c.output.1

theorem PrefixInput.pending_bound (c : PrefixInput a s level w m) :
    gluedOff + 8 + gluedBytes * w.glued.size + gluedBytes ≤ whirBytes := by
  have hr := c.room
  simp only [gluedCap, gluedOff, gluedBytes, whirBytes] at *
  omega

theorem PrefixInput.pending_range (c : PrefixInput a s level w m) {p : BitVec 64}
    (hp : InRange (pendingAddr m w) gluedBytes p) : InRange (stackArg m 2) whirBytes p :=
  Transcript.inRange_of_off c.workOut.2.1 c.pending_bound hp

theorem PrefixInput.gotBytes (c : PrefixInput a s level w m)
    (hs : SameOutside m.dmem d.dmem
      (fun p ↦ prefixOut m w p ∨ InRange (stackBelow m nextLevelStack) nextLevelStack p))
    (l : Label) (hl : l ∈ ["memcpy", "memset"]) :
    ∀ i < 8, d.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
      m.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := by
  let areas := [(reg m .rdi, tstateBytes), (stackArg m 2, whirBytes)]
  have hg := c.got.areas (areas' := areas) (by intro ar hr; simp [areas] at hr; rcases hr with rfl | rfl <;> simp)
  refine GotAt.unchanged_vm hg c.stack ?_ ?_ l hl
  · intro ar hr
    simp [areas] at hr
    rcases hr with rfl | rfl
    · exact c.ts.footprint.1.2
    · exact c.workOut.2.1
  · intro p hp
    apply hs p
    rintro ((hw | ht) | hf)
    · exact hp (.inr ⟨(stackArg m 2, whirBytes), List.mem_cons_of_mem _ (List.mem_singleton_self _),
        c.pending_range hw⟩)
    · exact hp (.inr ⟨(reg m .rdi, tstateBytes), List.mem_cons_self .., ht⟩)
    · exact hp (.inl hf)

theorem PrefixInput.context (c : PrefixInput a s level w m) :
    TCtx m 256 nextLevelStack (reg m .rdi) a (prefixOut m w) := by
  have ht := c.whir.2.2.2.1
  have hr := c.whir.2.1
  have hp := c.workOut
  have hF : 256 ≤ nextLevelStack := by native_decide
  have hn := Transcript.frame_noWrap c.stack hF
  have hf := c.ts.footprint
  refine ⟨c.stack, hr, ht, hf, hF, fun _ ↦ Or.inr, ?_, ?_, ?_, ?_, ?_⟩
  · rintro p (hw | hT) hR
    · exact not_inRange_of_apart hp.2.2.2.2.2 hp.2.1 hr.2.1 (c.pending_range hw) hR
    · exact not_inRange_of_apart ht.2.2 hf.1.2 hr.2.1 hT hR
  · rintro p (hw | hT) hA
    · exact not_inRange_of_apart hp.2.2.2.1 hp.2.1 hf.2.1.2 (c.pending_range hw) hA
    · exact not_inRange_of_apart hf.2.2 hf.1.2 hf.2.1.2 hT hA
  · rintro p (hw | hT) hfr
    · exact not_inRange_of_apart (Transcript.apart_frame hp.2.2.2.2.1 c.stack.1 hF)
        hp.2.1 hn (c.pending_range hw) hfr
    · exact not_inRange_of_apart (Transcript.apart_frame ht.1 c.stack.1 hF) hf.1.2 hn hT hfr
  · apply (c.got.symbols (by decide : ["memcpy"].Sublist ["memcpy", "memset"])).areas
    intro ar har
    simp only [List.mem_cons, List.not_mem_nil, or_false] at har
    rcases har with rfl | rfl | rfl
    · simp
    · simp
    · exact List.mem_append_right _ rc_mem_rodata
  · intro d hs i hi
    exact c.gotBytes hs "memcpy" (by simp) i hi

theorem PrefixInput.changes (c : PrefixInput a s level w m)
    (hs : SameOutside m.dmem d.dmem
      (fun p ↦ prefixOut m w p ∨ InRange (stackBelow m nextLevelStack) nextLevelStack p)) :
    ChangesIn m d nextLevelStack [⟨stackArg m 2, whirBytes⟩, ⟨reg m .rdi, tstateBytes⟩] := by
  intro p hp
  apply hs p
  rintro ((hw | ht) | hf)
  · exact hp (.inl ⟨_, List.mem_cons_self .., c.pending_range hw⟩)
  · exact hp (.inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ht⟩)
  · exact hp (.inr hf)

omit [Labels] in
theorem prefixRun_eq (m : MachineData) (s : TState) (level : Whir.Level) (w : WhirStateW)
    (alphas : Array EW) :
    prefixRun m s level w alphas =
      ((nlCommit m).run s).bind fun (_, s₁) ↦
        ((sampleChallenges (nlMu m)).run s₁).bind fun (ood, s₂) ↦
          (readScalar.run s₂).bind fun (v, s₃) ↦
            ((nlGrind).run s₃).bind fun (_, s₄) ↦ beforeQueries m level w alphas ood v s₄ := by
  have hr {α : Type} (x : Option α) (t : TState) :
      (liftOpt x).run t = x.map (·, t) := by cases x <;> rfl
  unfold prefixRun nextLevelM
  simp [levelShape, StateT.run_bind, beforeQueries, afterSqueezeRun, sampleChallenge_run, hr,
    Option.map_eq_bind, Option.bind_assoc]

end
end NativeRustcVmX64.Whir.Levels.NL
