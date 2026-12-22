module

public import NativeRustcVmX64.Whir.GlueLevel.Basic
public import NativeRustcVm.Layout.RepLemmas
public meta import NativeRustcVm.Whir.Rep
public meta import NativeRustcVmX64.Spec.Whir

namespace NativeRustcVmX64.Whir.GlueLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm.Transcript NativeRustcVmX64.Transcript
open NativeRustcVm (EWAt BufEWAt BufWordsAt WordAt ewOf InAny Region)
open NativeRustcVm.Layout (Same)
open NativeRustcVmX64.Arrays (stackOk_mono not_inRange_of_apart)

@[expose] public section

abbrev base (m0 : MachineData) := stackBelow m0 112
abbrev loc (m0 : MachineData) (o : Nat) := off (base m0) o
abbrev pOf (m0 : MachineData) := reg m0 .rdi
abbrev pos (s : WhirStateW) := 760 + 2576 * s.glued.size
abbrev slot (s : WhirStateW) (m0 : MachineData) := off (pOf m0) (pos s)
abbrev input (m0 : MachineData) (r : Reg64) := ewOf m0.dmem (reg m0 r)
abbrev Out (m0 : MachineData) : List Region := [⟨pOf m0, stateBytes⟩]
abbrev Changes (m0 d : MachineData) := ChangesIn m0 d glueLevelStack (Out m0)
abbrev Fr (m0 : MachineData) (o : Nat) (d : MachineData) := Transcript.Frame m0 112 slots o d

structure Ctx (s : WhirStateW) (p : Array EW) (qs : Array UInt64) (m0 : MachineData) : Prop where
  stack : StackOk m0 glueLevelStack
  state : WhirStateAt m0.dmem (pOf m0) s
  room : s.glued.size < gluedCap
  point : BufEWAt m0.dmem (off (slot s m0) 32) stackCap p.toList
  queries : BufWordsAt m0.dmem (off (slot s m0) 760) queryCap qs.toList
  stateIn : WhirIn m0 (pOf m0) stateBytes glueLevelStack
  inputIn : ∀ r ∈ [Reg64.rsi, .rdx, .rcx], WhirIn m0 (reg m0 r) 24 glueLevelStack ∧
    Apart (reg m0 r) 24 (pOf m0) stateBytes

theorem Ctx.of_pre {s : WhirStateW} {p : Array EW} {qs : Array UInt64} {m0 : MachineData}
    (h : GlueLevelPre s p qs m0) : Ctx s p qs m0 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    fun r hr ↦ h.2.2.2.2.2.2 _ (List.mem_map.mpr ⟨r, hr, rfl⟩)⟩

end

public section

variable {s : WhirStateW} {p : Array EW} {qs : Array UInt64} {m0 d d' : MachineData}

@[simp] theorem out_range {q : BitVec 64} : InAny (Out m0) q ↔ InRange (pOf m0) stateBytes q := by
  simp [InAny, NativeRustcVm.Region.Holds]
  rfl

theorem Ctx.pos_bound (c : Ctx s p qs m0) : pos s + 2576 ≤ stateBytes := by
  have := c.room
  simp only [pos, gluedCap, stateBytes] at *
  omega

theorem Ctx.frame (c : Ctx s p qs m0) (hk : Kept m0.dmem d.dmem)
    {rs : List (BitVec 64 × Nat)} {ret : BitVec 64}
    (areas : ∀ x ∈ rs, WhirIn m0 x.1 x.2 glueLevelStack)
    (hap : rs.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2) : (frameEnv m0 d 112 rs (fun _ ↦ 0) ret).WF := by
  refine frame_wf ⟨fun i hi ↦ hk _ (frame_mapped c.stack (by native_decide) i hi),
    (noWrap_stackBelow (stackOk_mono c.stack (by decide : 112 ≤ glueLevelStack)))⟩ ?_ ?_
  · intro x hx
    exact ⟨fun i hi ↦ hk _ ((areas x hx).1.1 i hi), (areas x hx).1.2⟩
  · exact .cons (fun x hx ↦ ((apart_frame (areas x hx).2 c.stack.1 (by decide : 112 ≤ glueLevelStack))).symm) hap

theorem Ctx.old_input (c : Ctx s p qs m0) (h : Changes m0 d) {r : Reg64}
    (hr : r ∈ [Reg64.rsi, .rdx, .rcx]) : ewOf d.dmem (reg m0 r) = input m0 r := by
  have ⟨hi, ha⟩ := c.inputIn r hr
  have ew := NativeRustcVm.ewAt_of_mapped hi.1.1
  refine NativeRustcVm.ewOf_of_ewAt (NativeRustcVm.Layout.EWAt.of_same ew
    (n := 24) (fun j hj ↦ h _ ?_) (by native_decide))
  simp only [out_range]
  exact fun hp ↦ hp.elim (not_inRange_of_apart ha hi.1.2 c.stateIn.1.2 hj)
    (not_inRange_of_apart (Arrays.apart_mono hi.2 (by omega)) hi.1.2
      ((noWrap_stackBelow c.stack).mono (by omega)) hj)

/-- Read the three limbs of a represented extension-field value in a block. -/
theorem loads {env : Env} {r o : Nat} {x : EW}
    (h : EWAt env.mem0 (off (env.base r) o) x) :
    env.load r o 8 = x.c0.toBitVec ∧ env.load r (o + 8) 8 = x.c1.toBitVec ∧
    env.load r (o + 16) 8 = x.c2.toBitVec := by
  have h := NativeRustcVm.ewAt_iff.mp h
  refine ⟨load_of_wordAt h.1, load_of_wordAt ?_, load_of_wordAt ?_⟩
  · change WordAt env.mem0 (off (env.base r) (o + 8)) x.c1
    rw [← off_add]
    exact h.2.1
  · change WordAt env.mem0 (off (env.base r) (o + 16)) x.c2
    rw [← off_add]
    exact h.2.2

theorem of_same_glued {d d' : DataMem} {b : BitVec 64} {g : GluedClaimW}
    (hg : GluedAt d b g) (hs : Same d d' b gluedBytes) : GluedAt d' b g := by
  refine ⟨NativeRustcVm.Layout.EWAt.of_same hg.1 hs (by native_decide), hg.2.1,
    NativeRustcVm.Layout.WordAt.of_same hg.2.2.1 (hs.sub (o := 24) (k := 8) (by native_decide)) le_rfl,
    NativeRustcVm.Layout.BufEWAt.of_same hg.2.2.2.1 (hs.sub (o := 32) (k := 728) (by native_decide)) (by native_decide), ?_⟩
  obtain ⟨hl, hw, hwds⟩ := hg.2.2.2.2
  have hh := hs.sub (o := 760) (k := 1816) (by native_decide)
  exact ⟨hl, NativeRustcVm.Layout.WordAt.of_same hw hh (by native_decide),
    NativeRustcVm.Layout.BytesAt.of_same hwds (hh.sub (o := 8) (k := 1808) (by native_decide))
    (by rw [NativeRustcVm.length_wordsBytes]; unfold queryCap at hl; omega)⟩

/-- The occupied prefix of the work state ends at the pending record. -/
theorem state_of_same_prefix {d d' : DataMem} {b : BitVec 64} {s : WhirStateW}
    (hs : WhirStateAt d b s) (h : Same d d' b (pos s)) : WhirStateAt d' b s where
  claim := NativeRustcVm.Layout.EWAt.of_same hs.claim h (by dsimp [pos]; omega)
  alphas := NativeRustcVm.Layout.BufEWAt.of_same hs.alphas
    (h.sub (o := 24) (k := 728) (by dsimp [pos]; omega)) (by native_decide)
  glued_le := hs.glued_le
  glued_len := NativeRustcVm.Layout.WordAt.of_same hs.glued_len
    (h.sub (o := 752) (k := 8) (by dsimp [pos]; omega)) le_rfl
  glued i hi := of_same_glued (hs.glued i hi)
    (h.sub (o := 760 + 2576 * i) (k := gluedBytes) (by dsimp [pos, gluedBytes]; omega))

end
end NativeRustcVmX64.Whir.GlueLevel
