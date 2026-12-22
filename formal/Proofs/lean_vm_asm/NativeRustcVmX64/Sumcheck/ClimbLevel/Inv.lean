module

public import NativeRustcVmX64.Sumcheck.ClimbLevel.Exec
public import NativeRustcVm.Transcript.ClimbLevel
public import NativeRustcVmX64.Spec.Sumcheck
public import NativeRustcVmX64.Transcript.Callee
public meta import NativeRustcVmX64.Sumcheck.ClimbLevel.Exec

/-!
# `climb_level`'s frame and footprint (x86-64)

The frame (`fb`, 192 bytes below the entry's RSP) and what `climb_level` may change (`Out`: the
next level's nodes, the `TState`, its stack). `Mem0`: what holds at every point of the body: the
frame at RSP offset `o`, the `TState`'s address, `n` and the nodes' address in it, the parents `ps`
written at RCX, the `TState` at `s'`, R13 = `|ps|`, R14 the next parent's digest. It survives a
block writing only the frame's scratch bytes (`Mem0.block`). The nodes are read in place, never
written (`nodeAt`). The geometry as numbers (`geo`).
-/

namespace NativeRustcVmX64.Sumcheck.ClimbLevel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateClimbLevel
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Transcript.ClimbLevel

@[expose] public section

/-- The frame: 192 bytes below the entry's RSP. -/
abbrev fb (m0 : MachineData) : BitVec 64 := stackBelow m0 192

/-- What `climb_level` may change: the next level's nodes, the `TState`, its stack. -/
abbrev Out (m0 : MachineData) (q : BitVec 64) : Prop :=
  NativeRustcVm.InRange (reg m0 .rcx) (nodeBytes * queryCap) q ∨
    NativeRustcVm.InRange (reg m0 .rdi) tstateBytes q ∨
    NativeRustcVm.InRange (stackBelow m0 climbLevelStack) climbLevelStack q

/-- What holds throughout the body: the frame at RSP offset `o`, the saved `TState`, `n` and
nodes' address, the parents `ps` at RCX, the `TState` at `s'`, R13 and R14 the next parent's
index and digest. -/
structure Mem0 (m0 : MachineData) (a : NativeRustcVm.Region) (ps : List NodeW) (s' : TState)
    (o : Nat) (d : MachineData) : Prop where
  frame : Frame m0 192 slots o d
  wt : NativeRustcVm.WordAt d.dmem (off (fb m0) 48) (UInt64.ofBitVec (reg m0 .rdi))
  wn : NativeRustcVm.WordAt d.dmem (off (fb m0) 56) (UInt64.ofBitVec (reg m0 .rdx))
  wv : NativeRustcVm.WordAt d.dmem (off (fb m0) 64) (UInt64.ofBitVec (reg m0 .rsi))
  cap : ps.length ≤ queryCap
  out : NodesAt d.dmem (reg m0 .rcx) ps
  ts : TStateAt d.dmem (reg m0 .rdi) a s'
  same : NativeRustcVm.SameOutside m0.dmem d.dmem (Out m0)
  r13 : reg d .r13 = BitVec.ofNat 64 ps.length
  r14 : reg d .r14 = off (reg m0 .rcx) (40 * ps.length + 8)

/-- The end of `climb_level`: at the return address, RSP 8 above, the postcondition. -/
abbrev Fin [Labels] (a : NativeRustcVm.Region) (s : TState) (ns : List NodeW) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ClimbLevelPost a s ns m0 st.data

end

public section

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 192 := by native_decide
theorem slots_ge : ∀ p ∈ slots, 144 ≤ p.1 := by native_decide
theorem N_eq : climbLevelStack = 976 := rfl
theorem hashPairStack_eq : hashPairStack = 784 := rfl

variable {m0 : MachineData} {a : NativeRustcVm.Region} {s : TState} {ns : List NodeW}

/-- The geometry of the entry's RSP. -/
structure Geo (m0 : MachineData) : Prop where
  le : 976 ≤ (rspOf m0).toNat
  lt : (rspOf m0).toNat + 8 ≤ 2 ^ 64
  fbN : (fb m0).toNat = (rspOf m0).toNat - 192
  stk : (stackBelow m0 climbLevelStack).toNat = (rspOf m0).toNat - 976

theorem geo (hst : StackOk m0 climbLevelStack) : Geo m0 := by
  have h1 := hst.1
  rw [N_eq] at h1
  exact ⟨h1, hst.2.1, stackBelow_toNat (by omega), by rw [N_eq]; exact stackBelow_toNat h1⟩

theorem Geo.offN (g : Geo m0) {o : Nat} (ho : o < 200) :
    (off (fb m0) o).toNat = (rspOf m0).toNat - 192 + o := by
  have := g.le; have := g.lt
  rw [toNat_off (by rw [g.fbN]; omega), g.fbN]

theorem Geo.noWrap (g : Geo m0) {o n : Nat} (h : o + n ≤ 200) (ho : o < 200) :
    NativeRustcVm.NoWrap (off (fb m0) o) n := by
  have := g.le; have := g.lt
  unfold NativeRustcVm.NoWrap; rw [g.offN (by omega)]; omega

theorem Geo.fnw (g : Geo m0) : NativeRustcVm.NoWrap (fb m0) (192 + 8) := by
  have := g.le; have := g.lt
  unfold NativeRustcVm.NoWrap; rw [g.fbN]; omega

theorem Geo.snw (g : Geo m0) : NativeRustcVm.NoWrap (stackBelow m0 climbLevelStack) (976 + 8) := by
  have := g.le; have := g.lt
  unfold NativeRustcVm.NoWrap; rw [g.stk]; omega

/-- The frame is in `climb_level`'s stack. -/
theorem Geo.frame_out (g : Geo m0) {q : BitVec 64} (h : NativeRustcVm.InRange (fb m0) 192 q) :
    Out m0 q := by
  have := g.le; have := g.lt
  refine Or.inr (Or.inr ?_)
  rw [inRange_iff' (g.fnw.mono (by omega))] at h
  rw [inRange_iff' (by have := g.snw; rw [N_eq]; exact this.mono (by omega)), g.stk, N_eq]
  rw [g.fbN] at h
  omega

/-- What is apart from the stack is apart from the frame's bytes from `o`. -/
theorem Geo.apart_frame (g : Geo m0) {x : BitVec 64} {n o k : Nat}
    (h : NativeRustcVm.Apart x n (stackBelow m0 climbLevelStack) (climbLevelStack + 8))
    (hk : o + k ≤ 200) (ho : o < 200) : NativeRustcVm.Apart x n (off (fb m0) o) k := by
  have := g.le
  unfold NativeRustcVm.Apart at h ⊢
  rw [g.stk, N_eq] at h
  rw [g.offN (by omega)]
  omega

/-- A byte apart from the stack is not in the frame. -/
theorem Geo.not_frame (g : Geo m0) {x : BitVec 64} {n : Nat}
    (h : NativeRustcVm.Apart x n (stackBelow m0 climbLevelStack) (climbLevelStack + 8))
    (hnw : NativeRustcVm.NoWrap x n) {q : BitVec 64} (hq : NativeRustcVm.InRange x n q) :
    ¬ NativeRustcVm.InRange (fb m0) (192 + 8) q := by
  have h' := g.apart_frame h (o := 0) (k := 200) (by omega) (by omega)
  rw [off_zero] at h'
  exact not_inRange_of_apart h' hnw g.fnw hq

/-! ## Nodes -/

theorem nodeAt_iff {d : Mem 64} {b : BitVec 64} {n : NodeW} :
    NodeAt d b n ↔ NativeRustcVm.WordsAt d b (n.key :: n.digest.toList) :=
  wordsAt_cons.symm

theorem length_node (n : NodeW) :
    ((n.key :: n.digest.toList).flatMap NativeRustcVm.wordBytes).length = 40 := by
  rw [length_flatMap_wordBytes]; simp

/-- A node kept where nothing changed. -/
theorem nodeAt_keep {d d' : Mem 64} {b : BitVec 64} {n : NodeW} {R : BitVec 64 → Prop}
    (h : NodeAt d b n) (hs : NativeRustcVm.SameOutside d d' R)
    (hR : ∀ j < 40, ¬ R (b + BitVec.ofNat 64 j)) : NodeAt d' b n := by
  rw [nodeAt_iff] at h ⊢
  exact NativeRustcVm.BytesAt.of_sameOutside h hs fun j hj ↦ hR j (by rwa [length_node] at hj)

/-- Nodes kept where nothing changed. -/
theorem nodesAt_keep {d d' : Mem 64} {b : BitVec 64} {ps : List NodeW} {R : BitVec 64 → Prop}
    (h : NodesAt d b ps) (hs : NativeRustcVm.SameOutside d d' R)
    (hR : ∀ j < 40 * ps.length, ¬ R (b + BitVec.ofNat 64 j)) : NodesAt d' b ps := by
  intro i hi
  refine nodeAt_keep (h i hi) hs fun j hj ↦ ?_
  rw [show off b (nodeBytes * i) + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (40 * i + j) from
    off_add b _ j]
  exact hR _ (by omega)

/-- A node more. -/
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

/-- What the precondition says of the areas, as numbers. -/
structure Areas [Labels] (m0 : MachineData) (a : NativeRustcVm.Region) (n : Nat) : Prop where
  nnw : (reg m0 .rsi).toNat + 40 * n ≤ 2 ^ 64
  nS : NativeRustcVm.Apart (reg m0 .rsi) (40 * n) (stackBelow m0 climbLevelStack)
    (climbLevelStack + 8)
  nT : NativeRustcVm.Apart (reg m0 .rsi) (40 * n) (reg m0 .rdi) tstateBytes
  xn : NativeRustcVm.Apart (reg m0 .rcx) 9040 (reg m0 .rsi) (40 * n)
  xnw : (reg m0 .rcx).toNat + 9040 ≤ 2 ^ 64
  xS : NativeRustcVm.Apart (reg m0 .rcx) 9040 (stackBelow m0 climbLevelStack)
    (climbLevelStack + 8)
  xT : NativeRustcVm.Apart (reg m0 .rcx) 9040 (reg m0 .rdi) tstateBytes
  xA : NativeRustcVm.Apart (reg m0 .rcx) 9040 a.addr a.size
  xR : NativeRustcVm.Apart (reg m0 .rcx) 9040 rcAddr 192
  tnw : (reg m0 .rdi).toNat + 728 ≤ 2 ^ 64
  anw : a.addr.toNat + a.size ≤ 2 ^ 64
  tS : NativeRustcVm.Apart (reg m0 .rdi) tstateBytes (stackBelow m0 climbLevelStack)
    (climbLevelStack + 8)
  aS : NativeRustcVm.Apart a.addr a.size (stackBelow m0 climbLevelStack) (climbLevelStack + 8)
  tR : NativeRustcVm.Apart (reg m0 .rdi) tstateBytes rcAddr 192

theorem areas [Labels] (hpre : ClimbLevelPre a s ns m0) : Areas m0 a ns.length := by
  obtain ⟨-, -, hts, htok, -, -, -, hnw, hnS, hnT, hout, hnx, -⟩ := hpre
  obtain ⟨⟨-, hTn⟩, ⟨-, hAn⟩, -⟩ := hts.footprint
  exact ⟨hnw, hnS, hnT, hnx, hout.2.1, hout.2.2.2.2.1, hout.2.2.1, hout.2.2.2.1,
    hout.2.2.2.2.2, hTn, hAn, htok.1, htok.2.1, htok.2.2⟩

/-- A byte of the nodes is not one `climb_level` may change. -/
theorem Areas.not_out [Labels] {n : Nat} (h : Areas m0 a n) (g : Geo m0) {j : Nat} (hj : j < 40 * n) :
    ¬ Out m0 (reg m0 .rsi + BitVec.ofNat 64 j) := by
  rintro (hq | hq | hq)
  · exact NativeRustcVm.Apart.not_inRange_add (Apart.symm' h.xn) h.nnw h.xnw hj hq
  · exact NativeRustcVm.Apart.not_inRange_add h.nT h.nnw h.tnw hj hq
  · exact NativeRustcVm.Apart.not_inRange_add h.nS h.nnw g.snw hj (inRange_mono hq (by omega))

/-- A byte of the next level's nodes is not in the frame. -/
theorem Areas.next_frame [Labels] {n : Nat} (h : Areas m0 a n) (g : Geo m0) {j : Nat}
    (hj : j < 9040) : ¬ NativeRustcVm.InRange (fb m0) 192 (reg m0 .rcx + BitVec.ofNat 64 j) :=
  fun hq ↦ g.not_frame h.xS h.xnw (NativeRustcVm.inRange_add hj (by omega)) (inRange_mono hq (by omega))

/-- The `TState` and its proof area miss the frame. -/
theorem Areas.t_frame [Labels] {n : Nat} (h : Areas m0 a n) (g : Geo m0) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (fb m0) 200 q) :
    ¬ NativeRustcVm.InRange (reg m0 .rdi) tstateBytes q ∧ ¬ NativeRustcVm.InRange a.addr a.size q :=
  ⟨fun ht ↦ g.not_frame h.tS h.tnw ht hq, fun ha ↦ g.not_frame h.aS h.anw ha hq⟩

/-- **A block** writing only the frame's scratch bytes (below `48` or from `72`) keeps `Mem0`. -/
theorem Mem0.block [Labels] (hpre : ClimbLevelPre a s ns m0) {ps : List NodeW} {s' : TState}
    {o o' : Nat} {rest : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {d d' : MachineData} (h : Mem0 m0 a ps s' o d)
    (hwf : (frameEnv m0 d 192 rest vars ret).WF)
    (hm : Match (frameEnv m0 d 192 rest vars ret) S d') (hmid : MidOk 192 o' slots S = true)
    (hws : ∀ w ∈ S.mem, w.r = 0 ∧ (w.off + w.n ≤ 48 ∨ 72 ≤ w.off ∧ w.off + w.n ≤ 192))
    (h13 : reg d' .r13 = reg d .r13) (h14 : reg d' .r14 = reg d .r14) :
    Mem0 m0 a ps s' o' d' := by
  have g := geo hpre.1
  have A := areas hpre
  have hin := writesIn_of_mid hmid
  have hs : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (fb m0) 192) :=
    sameOutside_low hwf hm (r := 0) rfl (by native_decide) fun w hw ↦
      ⟨(hws w hw).1, by rcases (hws w hw).2 with h | h <;> omega⟩
  have hmiss : ∀ o, 48 ≤ o → o + 8 ≤ 72 → ∀ w ∈ S.mem, w.r = 0 → w.off + w.n ≤ o ∨ o + 8 ≤ w.off :=
    fun o h1 h2 w hw _ ↦ by rcases (hws w hw).2 with h | h <;> omega
  refine ⟨Frame.of_block h.frame hwf hm hmid slots_le,
    keepW hwf hm hin (by native_decide) (hmiss 48 (by native_decide) (by native_decide)) h.wt,
    keepW hwf hm hin (by native_decide) (hmiss 56 (by native_decide) (by native_decide)) h.wn,
    keepW hwf hm hin (by native_decide) (hmiss 64 (by native_decide) (by native_decide)) h.wv, h.cap,
    nodesAt_keep h.out hs fun j hj ↦ A.next_frame g (by have := h.cap; unfold queryCap at this; omega),
    h.ts.frame (hm.kept hwf) (fun q hq ↦ A.t_frame g (inRange_mono hq (by omega))) hs,
    fun q hq ↦ (hs q fun h' ↦ hq (g.frame_out h')).trans (h.same q hq),
    h13.trans h.r13, h14.trans h.r14⟩

end

end NativeRustcVmX64.Sumcheck.ClimbLevel
