module

public import NativeRustcVmArm.Sumcheck.ClimbLevel.Exec
public import NativeRustcVm.Transcript.ClimbLevel
public import NativeRustcVmArm.Spec.Sumcheck
public import NativeRustcVmArm.Transcript.Callee
public import NativeRustcVm.MemLemmas
public meta import NativeRustcVmArm.Spec.Sumcheck
public meta import NativeRustcVmArm.Sumcheck.ClimbLevel.Exec

/-!
# `climb_level`'s frame and footprint (AArch64)

The frame (`fb`, 208 bytes below the entry's SP) and what `climb_level` may change (`Out`: the
next level's nodes, the `TState`, its stack). `Mem0`: what holds at every point of the body: the
frame, the `TState`, the nodes and `n` in X23, X22, X21, `40` in X26, the frame's `40` in X24,
the parents `ps` written at X3, the `TState` at `s'`, X19 = `|ps|`, X25 the next parent's digest.
A block writing only the frame's scratch bytes keeps it (`Mem0.block`). The geometry as numbers
(`Geo`), the areas as numbers (`Areas`).
-/

namespace NativeRustcVmArm.Sumcheck.ClimbLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateClimbLevel
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Transcript.ClimbLevel

@[expose] public section

/-- The frame: 208 bytes below the entry's SP. -/
abbrev fb (m0 : MachineData) : BitVec 64 := frameBase m0 208

/-- What `climb_level` may change: the next level's nodes, the `TState`, its stack. -/
abbrev Out (m0 : MachineData) (q : BitVec 64) : Prop :=
  NativeRustcVm.InRange m0.regs.X3.toBitVec (nodeBytes * queryCap) q ∨
    NativeRustcVm.InRange m0.regs.X0.toBitVec tstateBytes q ∨
    NativeRustcVm.InRange (stackBelow m0 climbLevelStack) climbLevelStack q

/-- What holds throughout the body. -/
structure Mem0 (m0 : MachineData) (a : NativeRustcVm.Region) (ps : List NodeW) (s' : TState)
    (d : MachineData) : Prop where
  frame : Frame m0 208 slots d
  x21 : d.regs.X21 = m0.regs.X2
  x22 : d.regs.X22 = m0.regs.X1
  x23 : d.regs.X23 = m0.regs.X0
  x24 : d.regs.X24.toBitVec = off (fb m0) 40
  x26 : d.regs.X26 = 40
  cap : ps.length ≤ queryCap
  out : NodesAt d.dmem m0.regs.X3.toBitVec ps
  ts : TStateAt d.dmem m0.regs.X0.toBitVec a s'
  same : NativeRustcVm.SameOutside m0.dmem d.dmem (Out m0)
  x19 : d.regs.X19.toBitVec = BitVec.ofNat 64 ps.length
  x25 : d.regs.X25.toBitVec = off m0.regs.X3.toBitVec (40 * ps.length + 8)

/-- The end of `climb_level`: at the return address, the postcondition. -/
abbrev Fin [Host] (a : NativeRustcVm.Region) (s : TState) (ns : List NodeW) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ ClimbLevelPost a s ns m0 st.data

/-- The geometry of the entry's SP. -/
structure Geo (m0 : MachineData) : Prop where
  le : 912 ≤ m0.regs.SP.toNat
  lt : m0.regs.SP.toNat < 2 ^ 64
  fbN : (fb m0).toNat = m0.regs.SP.toNat - 208
  stk : (stackBelow m0 climbLevelStack).toNat = m0.regs.SP.toNat - 912

/-- What the precondition says of the areas, as numbers. -/
structure Areas [Labels] (m0 : MachineData) (a : NativeRustcVm.Region) (n : Nat) : Prop where
  nnw : m0.regs.X1.toBitVec.toNat + 40 * n ≤ 2 ^ 64
  nS : NativeRustcVm.Apart m0.regs.X1.toBitVec (40 * n) (stackBelow m0 climbLevelStack)
    climbLevelStack
  nT : NativeRustcVm.Apart m0.regs.X1.toBitVec (40 * n) m0.regs.X0.toBitVec tstateBytes
  xn : NativeRustcVm.Apart m0.regs.X3.toBitVec 9040 m0.regs.X1.toBitVec (40 * n)
  xnw : m0.regs.X3.toBitVec.toNat + 9040 ≤ 2 ^ 64
  xS : NativeRustcVm.Apart m0.regs.X3.toBitVec 9040 (stackBelow m0 climbLevelStack)
    climbLevelStack
  xT : NativeRustcVm.Apart m0.regs.X3.toBitVec 9040 m0.regs.X0.toBitVec tstateBytes
  xA : NativeRustcVm.Apart m0.regs.X3.toBitVec 9040 a.addr a.size
  xR : NativeRustcVm.Apart m0.regs.X3.toBitVec 9040 rcAddr 192
  tR : NativeRustcVm.Apart m0.regs.X0.toBitVec tstateBytes rcAddr 192
  tnw : m0.regs.X0.toBitVec.toNat + 728 ≤ 2 ^ 64
  anw : a.addr.toNat + a.size ≤ 2 ^ 64
  tS : NativeRustcVm.Apart m0.regs.X0.toBitVec tstateBytes (stackBelow m0 climbLevelStack)
    climbLevelStack
  aS : NativeRustcVm.Apart a.addr a.size (stackBelow m0 climbLevelStack) climbLevelStack

end

public section

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 208 := by native_decide
theorem slots_ge : ∀ p ∈ slots, 112 ≤ p.1 := by native_decide
theorem N_eq : climbLevelStack = 912 := rfl
theorem hashPairStack_eq : hashPairStack = 704 := rfl

variable {m0 : MachineData} {a : NativeRustcVm.Region} {s : TState} {ns : List NodeW}

theorem geo (hst : StackOk m0 climbLevelStack) : Geo m0 := by
  have h1 := hst.2.1
  rw [N_eq] at h1
  exact ⟨h1, m0.regs.SP.toNat_lt, frameBase_toNat (n := 912) h1 (by native_decide),
    by rw [N_eq]; exact toNat_stackBelow h1⟩

theorem Geo.offN (g : Geo m0) {o : Nat} (ho : o ≤ 208) :
    (off (fb m0) o).toNat = m0.regs.SP.toNat - 208 + o := by
  have := g.le; have := g.lt
  rw [toNat_off (by rw [g.fbN]; omega), g.fbN]

theorem Geo.noWrap (g : Geo m0) {o n : Nat} (h : o + n ≤ 208) :
    NativeRustcVm.NoWrap (off (fb m0) o) n := by
  have := g.le; have := g.lt
  unfold NativeRustcVm.NoWrap; rw [g.offN (by omega)]; omega

theorem Geo.fnw (g : Geo m0) : NativeRustcVm.NoWrap (fb m0) 208 := by
  have := g.le; have := g.lt
  unfold NativeRustcVm.NoWrap; rw [g.fbN]; omega

theorem Geo.snw (g : Geo m0) : NativeRustcVm.NoWrap (stackBelow m0 climbLevelStack) 912 := by
  have := g.le; have := g.lt
  unfold NativeRustcVm.NoWrap; rw [g.stk]; omega

/-- The frame is in `climb_level`'s stack. -/
theorem Geo.frame_out (g : Geo m0) {q : BitVec 64} (h : NativeRustcVm.InRange (fb m0) 208 q) :
    Out m0 q :=
  Or.inr (Or.inr (inRange_frame_stack (n := climbLevelStack) (by rw [N_eq]; exact g.le)
    (by native_decide) h))

/-- What is apart from the stack is apart from the frame. -/
theorem Geo.not_frame (g : Geo m0) {x : BitVec 64} {n : Nat}
    (h : NativeRustcVm.Apart x n (stackBelow m0 climbLevelStack) climbLevelStack)
    (hnw : NativeRustcVm.NoWrap x n) {q : BitVec 64} (hq : NativeRustcVm.InRange x n q) :
    ¬ NativeRustcVm.InRange (fb m0) 208 q :=
  fun hf ↦ not_inRange_of_apart (apart_frame h (by rw [N_eq]; exact g.le) (by native_decide)) hnw g.fnw
    hq hf

/-- The frame's bytes from `o` are in the stack. -/
theorem Geo.in_stack (g : Geo m0) {o l : Nat} (h : o + l ≤ 208) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (off (fb m0) o) l q) :
    NativeRustcVm.InRange (stackBelow m0 climbLevelStack) climbLevelStack q :=
  inRange_frame_stack (n := climbLevelStack) (by rw [N_eq]; exact g.le) (by native_decide)
    (inRange_of_off g.fnw h hq)

/-! ## Nodes -/

theorem nodeAt_iff {d : Mem 64} {b : BitVec 64} {n : NodeW} :
    NodeAt d b n ↔ NativeRustcVm.WordsAt d b (n.key :: n.digest.toList) :=
  wordsAt_cons.symm

theorem length_node (n : NodeW) :
    ((n.key :: n.digest.toList).flatMap NativeRustcVm.wordBytes).length = 40 := by
  rw [length_flatMap_wordBytes]; simp

theorem nodeAt_keep {d d' : Mem 64} {b : BitVec 64} {n : NodeW} {R : BitVec 64 → Prop}
    (h : NodeAt d b n) (hs : NativeRustcVm.SameOutside d d' R)
    (hR : ∀ j < 40, ¬ R (b + BitVec.ofNat 64 j)) : NodeAt d' b n := by
  rw [nodeAt_iff] at h ⊢
  exact NativeRustcVm.BytesAt.of_sameOutside h hs fun j hj ↦ hR j (by rwa [length_node] at hj)

theorem nodesAt_keep {d d' : Mem 64} {b : BitVec 64} {ps : List NodeW} {R : BitVec 64 → Prop}
    (h : NodesAt d b ps) (hs : NativeRustcVm.SameOutside d d' R)
    (hR : ∀ j < 40 * ps.length, ¬ R (b + BitVec.ofNat 64 j)) : NodesAt d' b ps := by
  intro i hi
  refine nodeAt_keep (h i hi) hs fun j hj ↦ ?_
  rw [show off b (nodeBytes * i) + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (40 * i + j) from
    off_add b _ j]
  exact hR _ (by omega)

theorem nodesAt_snoc {d : Mem 64} {b : BitVec 64} {ps : List NodeW} {x : NodeW}
    (h : NodesAt d b ps) (hx : NodeAt d (off b (40 * ps.length)) x) :
    NodesAt d b (ps ++ [x]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i ps.length with h1 | h1
  · rw [List.getElem_append_left h1]; exact h i h1
  · obtain rfl : i = ps.length := by omega
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, List.getElem_singleton]
    exact hx

theorem areas [Labels] (hpre : ClimbLevelPre a s ns m0) : Areas m0 a ns.length := by
  obtain ⟨-, -, hts, htok, -, -, -, hnw, hnS, hnT, hout, hnx⟩ := hpre
  obtain ⟨⟨-, hTn⟩, ⟨-, hAn⟩, -⟩ := hts.footprint
  exact ⟨hnw, hnS, hnT, hnx, hout.2.1, hout.2.2.2.2.1, hout.2.2.1, hout.2.2.2.1,
    hout.2.2.2.2.2, htok.2.2, hTn, hAn, htok.1, htok.2.1⟩

theorem Areas.not_out [Labels] {n : Nat} (h : Areas m0 a n) (g : Geo m0) {j : Nat} (hj : j < 40 * n) :
    ¬ Out m0 (m0.regs.X1.toBitVec + BitVec.ofNat 64 j) := by
  rintro (hq | hq | hq)
  · exact NativeRustcVm.Apart.not_inRange_add (Apart.symm' h.xn) h.nnw h.xnw hj hq
  · exact NativeRustcVm.Apart.not_inRange_add h.nT h.nnw h.tnw hj hq
  · exact NativeRustcVm.Apart.not_inRange_add h.nS h.nnw (by rw [N_eq]; exact g.snw) hj hq

theorem Areas.next_frame [Labels] {n : Nat} (h : Areas m0 a n) (g : Geo m0) {j : Nat} (hj : j < 9040) :
    ¬ NativeRustcVm.InRange (fb m0) 208 (m0.regs.X3.toBitVec + BitVec.ofNat 64 j) :=
  g.not_frame h.xS h.xnw (NativeRustcVm.inRange_add hj (by omega))

theorem Areas.t_frame [Labels] {n : Nat} (h : Areas m0 a n) (g : Geo m0) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (fb m0) 208 q) :
    ¬ NativeRustcVm.InRange m0.regs.X0.toBitVec tstateBytes q ∧
      ¬ NativeRustcVm.InRange a.addr a.size q :=
  ⟨fun ht ↦ g.not_frame h.tS h.tnw ht hq, fun ha ↦ g.not_frame h.aS h.anw ha hq⟩

/-- **A block** writing only the frame's bytes below `112` keeps `Mem0`, the loop's registers
kept. -/
theorem Mem0.block [Labels] (hpre : ClimbLevelPre a s ns m0) {ps : List NodeW} {s' : TState}
    {rest : List (BitVec 64 × Nat)} {S : SState} {d d' : MachineData} (h : Mem0 m0 a ps s' d)
    (hwf : (frameEnv m0 d 208 rest).WF) (hm : Match (frameEnv m0 d 208 rest) S d')
    (hmid : MidOk slots S = true) (hws : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 112)
    (hk : ∀ r ∈ [XReg.X19, .X21, .X22, .X23, .X24, .X25, .X26],
      d'.regs.getXReg r = d.regs.getXReg r) :
    Mem0 m0 a ps s' d' := by
  have g := geo hpre.1
  have A := areas hpre
  have hs : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (fb m0) 208) :=
    fun q hq ↦ hm.get?_mem0 hwf fun hW ↦ hq (by
      obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hW
      obtain ⟨hr, hle⟩ := hws w hw
      rw [hr] at hb
      cases hb
      rw [inRange_iff' g.fnw]
      simp only [fb] at *
      omega)
  refine ⟨Frame.of_block h.frame hwf hm hmid slots_le, (hk .X21 (by simp)).trans h.x21,
    (hk .X22 (by simp)).trans h.x22, (hk .X23 (by simp)).trans h.x23,
    by rw [show d'.regs.X24 = d.regs.X24 from hk .X24 (by simp)]; exact h.x24,
    (hk .X26 (by simp)).trans h.x26, h.cap,
    nodesAt_keep h.out hs fun j hj ↦ A.next_frame g (by
      have := h.cap; unfold queryCap at this; omega),
    h.ts.frame (hm.kept hwf) (fun q hq ↦ A.t_frame g hq) hs,
    fun q hq ↦ (hs q fun h' ↦ hq (g.frame_out h')).trans (h.same q hq),
    by rw [show d'.regs.X19 = d.regs.X19 from hk .X19 (by simp)]; exact h.x19,
    by rw [show d'.regs.X25 = d.regs.X25 from hk .X25 (by simp)]; exact h.x25⟩

end

end NativeRustcVmArm.Sumcheck.ClimbLevel
