module

public import ProverAsm.Commit.X64.Absorb.AExit
public import ProverAsm.Commit.X64.Keep.SegComplete
public import ProverAsm.Commit.X64.Keep.SegRound
public import ProverAsm.Commit.X64.Keep.Sink
public import ProverAsm.Commit.X64.Keep.CompleteRep
public import ProverAsm.Heavy

/-!
# The sink call's runs between `complete`'s atomic accesses, and its return

The machine side of a sink call's segments after its first `lock xadd` (`Keep/SinkSteps.lean`), for a call `c`
of `complete` made by `absorb` (entered at `m0`), whose every return in its contract reaches `absorb`'s epilogue
(`Absorb.cC`, `hdone`):

- `xadd_step`: the `lock xadd` (`Complete.cX`) is one machine step to right after it (`Complete.cXa`), in the
  call pinned to the builders the arrival leaves (`Call.arrivePin`), which returns as `c` does;
- `cXa_next`: from right after a `lock xadd`, the machine reaches a stop, the next `lock xadd` (`xadd_round`)
  of the unit's group, or `absorb`'s return in its contract (`cC_ret`: `complete`'s return, the epilogue
  `Absorb.absorb_exit`).

Against the model's claim (`absorbStep`), the boundary after a `lock xadd` is `XAt`: the call pinned to the
model's builder after the claim's node and arrive steps, at `cXa`, and the claim's place then. A segment is a
round, two of the model's steps (`round_absorbStep`):

- `xat_of_xadd`: from a `lock xadd` of the group the claim stands at, one step to `XAt` of the round's steps;
- `xat_round`: from `XAt` at the unit's group below its level's width, to a stop or the next `lock xadd`, one
  step from `XAt` of the next round;
- `xat_ret`: from `XAt` done, or at a whole level (`xat_exit`, `xat_whole`), to a stop or the sink closure's
  return in `absorb`'s contract (`absorbRet_tail`); the claim's steps left are its whole level's climb and
  steps of a task held done, which are nothing (`MerkleInst.runSteps_done`);
- `xat_repMem`: at `XAt` memory represents the model's builder (`repMem_of_mem`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Keccak
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Complete
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PC)
open ProverAsm.Commit.X64.Finish (AtF)
open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

section
variable [Host] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {m0 : MachineData} {ka kq : Nat}

/-- `absorb`'s return in its contract, from its entry `m0`. -/
def AbsorbRet (rt : Runtime) (S lanes : Nat) (σ0 : RtState) (st : Builder) (np up : BitVec 64)
    (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K)
    (m0 : MachineData) (s : MachineState) : Prop :=
  s.pc = retOf m0 ∧ rspOf s.data = rspOf m0 + 8#64 ∧ AbsorbPost rt S lanes σ0 st np up ups fp done first xs m0 s.data

/-- **`complete`'s return to `absorb`'s**: from a return of the call `c` in its contract, which reaches
`absorb`'s epilogue (`hdone`), the epilogue returns in `absorb`'s contract. -/
theorem cC_ret (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hF : FlagsAt m0.dmem st fp done)
    (hS : Absorb.fsz ≤ S) (hl0 : 0 < lanes) (hl : lanes ≤ 512) {c : Call}
    (hdone : ∀ s2, c.Done s2 → ∃ g', AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
      (PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s2)
    {s : MachineState} (hs : c.Done s) :
    Eventually (step1 Host.exe) (AbsorbRet rt S lanes σ0 st np up ups fp done first xs m0) s :=
  let ⟨_, hA⟩ := hdone s hs
  Absorb.absorb_exit hpa h hF hS hl0 hl hA

/-- **The `lock xadd`, as a sink call's atomic access**: one machine step to right after it, in the call
pinned to the builders the arrival leaves, which returns as `c` does (`Done` does not read the pin). -/
theorem xadd_step (hpq : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq) {c : Call} (hp : PreC c)
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 kq c.m0 fsz c.Out c.Hx cX c.PX g s) :
    step1 Host.exe s (fun s' => ∃ c' : Call, c' = { c with pin := c.arrivePin g } ∧ PreC c' ∧
      (∀ s2, c'.Done s2 ↔ c.Done s2) ∧ ∃ g', At2 kq c'.m0 fsz c'.Out c'.Hx cXa c'.PA g' s' ∧
        ∀ j, j ≠ 44 → g' j = g j) :=
  step1_mono (cX_xadd hpq hp hA) fun _ ⟨g', hX, hg⟩ => ⟨_, rfl, hp.repin _, fun _ => Iff.rfl, g', hX, hg⟩

/-- **From right after a `lock xadd`**: the machine reaches a stop, `absorb`'s return in its contract, or the
next `lock xadd` of the unit's group (ghosts `20`, `21`, `22` the unit, `level + h` and the unit's first
node). -/
theorem cXa_next (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hF : FlagsAt m0.dmem st fp done)
    (hS : Absorb.fsz ≤ S) (hl0 : 0 < lanes) (hl : lanes ≤ 512) {c : Call} (hp : PreC c)
    (hHM : HashManySpec c.S0)
    (hdone : ∀ s2, c.Done s2 → ∃ g', AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
      (PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s2)
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 kq c.m0 fsz c.Out c.Hx cXa c.PA g s) :
    Eventually (step1 Host.exe) (fun s' => AtStop s' ∨ AbsorbRet rt S lanes σ0 st np up ups fp done first xs m0 s' ∨
      ∃ g', At2 kq c.m0 fsz c.Out c.Hx cX c.PX g' s' ∧
        g' 20 = g 31 ∧ g' 21 = g 24 ∧ g' 22 = BinOp.apply .sub .W64 (g 33) (g 41)) s :=
  (xadd_round hpq hp hHM hA).bind fun s' hs => by
    rcases hs with hs | hs | hs
    · exact (cC_ret hpa h hF hS hl0 hl hdone hs).mono fun _ hs => .inr (.inl hs)
    · exact .done _ (.inl hs)
    · exact .done _ (.inr (.inr hs))

/-! ## The boundary right after a `lock xadd`, against the model -/

/-- The call `c` with its builders pinned to `B`. -/
abbrev pinned (c : Call) (B : Builder) : Call := { c with pin := (· = B) }

/-- **Right after a `lock xadd`, against the model**: the call `c` of `complete` (placed at `kq`), pinned to the
model's builder `B` after the claim's arrival step, at `cXa` with ghosts `g`, and the claim's place `pc` after
that step: the unit's group (with some fuel) when `B` counts the unit full, else done. -/
def XAt (kq : Nat) (c : Call) (B : Builder) (pc : AbsorbPc) (s : MachineState) : Prop :=
  ∃ g : Nat → BitVec 64, At2 kq c.m0 fsz c.Out c.Hx cXa (pinned c B).PA g s ∧
    ∃ fuel, pc = if B.units (g 24).toNat ((g 33).toNat / (g 31).toNat) = (g 31).toNat then
      .node fuel (g 24).toNat ((g 33).toNat - (g 41).toNat) (g 31).toNat else .done

/-- A builder `Mem` holds has the call's leaves and lanes. -/
theorem shape_of_mem {c : Call} (hp : PreC c) {stc : Builder} {d : MachineData} (hM : c.Mem stc d) :
    stc.numLeaves = c.N ∧ stc.lanes = 4 := by
  obtain ⟨nd, us, rfl⟩ := hM.1
  exact ⟨rfl, (hp.shape.choose_spec).2.2.2⟩

/-- **The `lock xadd` of a group the model's claim stands at**: from `complete`'s `lock xadd` in the call `c`
pinned to the model's builder `B`, of the group `n` nodes of `L` from `F` (ghosts `20`, `21`, `22`), one
machine step reaches `XAt` of the model's climb and arrival (`round_absorbStep`) from `.node (fuel + 1) L F n`. -/
theorem xat_of_xadd (hpq : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq) {c : Call}
    {B : Builder} (hpin : c.pin = (· = B)) (hp : PreC c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 kq c.m0 fsz c.Out c.Hx cX c.PX g s) {fuel L F n : Nat} (h20 : (g 20).toNat = n)
    (h21 : (g 21).toNat = L) (h22 : (g 22).toNat = F) :
    step1 Host.exe s (XAt kq c (runAbsorb keccakF1600 2 (.node (fuel + 1) L F n) B).1
      (runAbsorb keccakF1600 2 (.node (fuel + 1) L F n) B).2) := by
  obtain ⟨⟨⟨-, -, fuel', stc, hG, h23, h24, -, hM, -⟩, h31, -, h33, h40, h41, -⟩, -, h38, -, -⟩ := hA.p
  have hB : stc = B := (congrFun hpin stc).mp hG.2.2.2.2.2.2.2.2
  subst hB
  have hshape : stc.numLeaves = c.N ∧ stc.lanes = 4 := by
    obtain ⟨nd, us, he⟩ := hM.1
    rw [Builder.climb_with] at he
    have e1 := congrArg Builder.numLeaves he
    have e2 := congrArg Builder.lanes he
    simp only at e1 e2
    exact ⟨e1, e2.trans (hp.shape.choose_spec).2.2.2⟩
  have hwid : ∀ j, stc.width j = c.N >>> j := fun j => by
    show stc.numLeaves >>> j = _; rw [hshape.1]
  have hw : n ≠ stc.width L := by rw [hwid, ← h20, ← h21]; exact hG.2.2.2.2.2.2.2.1
  have hr := round_absorbStep (fuel := fuel) (F := F) hshape.2 hw
  dsimp only at hr
  simp only [hwid] at hr
  have e : runAbsorb keccakF1600 2 (.node (fuel + 1) L F n) stc =
      absorbStep keccakF1600 (absorbStep keccakF1600 (.node (fuel + 1) L F n) stc).2
        (absorbStep keccakF1600 (.node (fuel + 1) L F n) stc).1 := rfl
  rw [e, hr]
  simp only [h20, h21, h22] at h23 h24 h33 h38
  simp only [h23] at h24 h33 h38
  simp only [h24] at h31
  simp only [h31, h33] at h40 h41
  refine step1_mono (cX_xadd hpq hp hA) fun s' ⟨g', hX, hg⟩ => ⟨g', ?_, fuel, ?_⟩
  · -- the arrival's builders, from the one `B` the call pins
    have hpe : c.arrivePin g = (· = (Call.arriveSt stc L F n (Builder.climbHeight 4 n)
        (L + Builder.climbHeight 4 n) ((F >>> Builder.climbHeight 4 n) /
          min unitNodes (c.N >>> (L + Builder.climbHeight 4 n))) (n >>> Builder.climbHeight 4 n))) := by
      funext b
      apply propext
      show (∃ s0, c.pin s0 ∧ b = Call.arriveSt s0 (g 21).toNat (g 22).toNat (g 20).toNat (g 23).toNat
        (g 24).toNat (g 40).toNat (g 38).toNat) ↔ _
      rw [h20, h21, h22, h23, h24, h40, h38]
      constructor
      · rintro ⟨s0, hs0, rfl⟩
        obtain rfl : s0 = stc := (congrFun hpin s0).mp hs0
        rfl
      · rintro rfl
        exact ⟨stc, (congrFun hpin stc).mpr rfl, rfl⟩
    rw [hpe] at hX
    exact hX
  · simp only [hg 24 (by decide), hg 33 (by decide), hg 31 (by decide), hg 41 (by decide), h24, h33, h31, h41,
      Call.arriveSt, and_self, ↓reduceIte]

/-- **A round of the claim**: from `XAt` at the unit's group `n` nodes of `L` from `F` below the level's width,
with fuel `fuel + 1`, the machine reaches a stop, or `complete`'s next `lock xadd`, one step from `XAt` of the
model's climb and arrival. -/
theorem xat_round (hpq : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq) {c : Call}
    (hp : PreC c) (hHM : HashManySpec c.S0) {B : Builder} {fuel L F n : Nat} {s : MachineState}
    (h : XAt kq c B (.node (fuel + 1) L F n) s) (hw : n ≠ B.width L) :
    Eventually (step1 Host.exe) (fun s' => AtStop s' ∨
      (∃ g : Nat → BitVec 64, At2 kq c.m0 fsz c.Out c.Hx cX (pinned c B).PX g s') ∧
        step1 Host.exe s' (XAt kq c (runAbsorb keccakF1600 2 (.node (fuel + 1) L F n) B).1
          (runAbsorb keccakF1600 2 (.node (fuel + 1) L F n) B).2)) s := by
  obtain ⟨g, hA, fuel0, hpc⟩ := h
  have hp1 : PreC (pinned c B) := hp.repin _
  by_cases hcnt : B.units (g 24).toNat ((g 33).toNat / (g 31).toNat) = (g 31).toNat
  · rw [ite_eq_left hcnt] at hpc
    obtain ⟨-, rfl, rfl, rfl⟩ := AbsorbPc.node.inj hpc
    obtain ⟨-, -, -, -, -, -, -, h41, -, stc, hps, hun, hM, -⟩ := hA.p
    obtain rfl : stc = B := hps
    have hcu : (g 44).toNat + (g 38).toNat = (g 31).toNat := hun.symm.trans hcnt
    have hnw : (g 31).toNat ≠ c.N >>> (g 24).toNat := by
      have := hw; unfold Builder.width at this; rwa [(shape_of_mem hp1 hM).1] at this
    refine (cXa_step hpq hp1 hA).bind fun s1 h1 => ?_
    rcases h1 with ⟨-, hne⟩ | ⟨g1, h8, h21, h22, h20, -, -⟩ | ⟨g1, -, -, -, -, hwe⟩
    · exact absurd hcu hne
    · refine (to_xadd hpq hp1 hHM (j := 0) (by decide) h8).mono fun s2 h2 => ?_
      rcases h2 with ⟨h6, -⟩ | h2 | ⟨g', hX, -, h20', h21', -, h22'⟩
      · exact absurd h6 (by decide)
      · exact .inl h2
      · refine .inr ⟨⟨g', hX⟩, xat_of_xadd (c := pinned c stc) hpq rfl hp1 hX ?_ ?_ ?_⟩
        · rw [h20', h20]
        · rw [h21', h21]
        · rw [h22', h22]
          exact sub_toNat (by rw [h41]; exact Nat.mod_le _ _)
    · exact absurd hwe hnw
  · rw [ite_eq_right hcnt] at hpc
    cases hpc

/-- **The claim's last climb**: from `XAt` at a group the whole level (`n` its width), the machine reaches a
stop or `complete`'s return (the whole level's climb). -/
theorem xat_whole (hpq : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq) {c : Call}
    (hp : PreC c) (hHM : HashManySpec c.S0) {B : Builder} {fuel L F n : Nat} {s : MachineState}
    (h : XAt kq c B (.node fuel L F n) s) (hw : n = B.width L) :
    Eventually (step1 Host.exe) (fun s' => AtStop s' ∨ c.Done s') s := by
  obtain ⟨g, hA, fuel0, hpc⟩ := h
  have hp1 : PreC (pinned c B) := hp.repin _
  by_cases hcnt : B.units (g 24).toNat ((g 33).toNat / (g 31).toNat) = (g 31).toNat
  · rw [ite_eq_left hcnt] at hpc
    obtain ⟨-, rfl, -, rfl⟩ := AbsorbPc.node.inj hpc
    obtain ⟨-, -, -, -, -, -, -, -, -, stc, hps, hun, hM, -⟩ := hA.p
    obtain rfl : stc = B := hps
    have hcu : (g 44).toNat + (g 38).toNat = (g 31).toNat := hun.symm.trans hcnt
    have hwe : (g 31).toNat = c.N >>> (g 24).toNat := by
      have := hw; unfold Builder.width at this; rwa [(shape_of_mem hp1 hM).1] at this
    refine (cXa_step hpq hp1 hA).bind fun s1 h1 => ?_
    rcases h1 with ⟨-, hne⟩ | ⟨g1, h8, h21, -, h20, -, -⟩ | ⟨g1, h2, -⟩
    · exact absurd hcu hne
    · obtain ⟨-, -, fuel1, stc1, -, -, hG⟩ := h8.p
      have := hG.2.2.2.2.2.2.2.1
      rw [h20, h21] at this
      exact absurd hwe this
    · refine (to_xadd hpq hp1 hHM (j := 6) (by decide) h2).mono fun s2 h2 => ?_
      rcases h2 with ⟨-, h2⟩ | h2 | ⟨-, -, h4, -⟩
      · exact .inr h2
      · exact .inl h2
      · exact absurd h4 (by decide)
  · rw [ite_eq_right hcnt] at hpc
    cases hpc

/-- **The claim done**: from `XAt` with the claim's place done (not the unit's last arrival), the machine
reaches a stop or `complete`'s return. -/
theorem xat_exit (hpq : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq) {c : Call}
    (hp : PreC c) {B : Builder} {s : MachineState} (h : XAt kq c B .done s) :
    Eventually (step1 Host.exe) (fun s' => AtStop s' ∨ c.Done s') s := by
  obtain ⟨g, hA, fuel0, hpc⟩ := h
  by_cases hcnt : B.units (g 24).toNat ((g 33).toNat / (g 31).toNat) = (g 31).toNat
  · rw [ite_eq_left hcnt] at hpc
    cases hpc
  obtain ⟨-, -, -, -, -, -, -, -, -, stc, hps, hun, -⟩ := hA.p
  obtain rfl : stc = B := hps
  refine (cXa_step (c := pinned c stc) hpq (hp.repin _) hA).mono fun s1 h1 => ?_
  rcases h1 with ⟨h1, -⟩ | ⟨-, -, -, -, -, -, hcu⟩ | ⟨-, -, -, -, hcu, -⟩
  · exact .inr h1
  · exact absurd (hun.trans hcu) hcnt
  · exact absurd (hun.trans hcu) hcnt

/-- **At `XAt` memory represents the model's builder**: from memory that represents the call's builder at its
entry (`RepMem`), the nodes' buffer at `base` and the counters at `uptr`, and `B` holding every node the entry's
builder holds, memory at `XAt` represents `B`, and off the stack and the builder it is the entry's
(`repMem_of_mem`). -/
theorem xat_repMem {c : Call} (hp : PreC c) {B : Builder} {pc : AbsorbPc} {s : MachineState}
    (h : XAt kq c B pc s) {base : BitVec 64} {uptr : Nat → BitVec 64} {d0 : DataMem} (hbase : c.np = base)
    (hups : ∀ j < c.ups.length, c.ups.getD j 0 = uptr j) (hR : RepMem base uptr c.N c.cut d0 c.m0.dmem c.st)
    (hgrow : ∀ j i, (c.st.nodes j i).isSome → (B.nodes j i).isSome) :
    RepMem base uptr c.N c.cut d0 s.data.dmem B ∧
      ∀ a, ¬ scratch c.m0 c.S a → ¬ InBuilder base uptr c.N c.cut a → s.data.dmem.get? a = c.m0.dmem.get? a := by
  obtain ⟨g, hA, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, stc, hps, -, hM, hF, -⟩ := hA.p
  obtain rfl : stc = B := hps
  exact repMem_of_mem (c := pinned c stc) (hp.repin _) hbase hups hR hM hF hgrow

/-- **`absorb`'s return is the sink closure's**: from the closure's entry `m`, whose tail jump enters `absorb` at
`m1` (`Sink.Tail`), `absorb`'s return in its contract returns from the closure, its callee-saved registers and
mapped memory kept. -/
theorem absorbRet_tail {m m1 : MachineData} (ht : Sink.Tail m m1) {s : MachineState}
    (h : AbsorbRet rt S lanes σ0 st np up ups fp done first xs m1 s) :
    s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Saved m s.data ∧ s.data.df = false ∧
      AbsorbPost rt S lanes σ0 st np up ups fp done first xs m1 s.data := by
  obtain ⟨hpc, hrsp, hpost⟩ := h
  obtain ⟨σ', fp', ⟨⟨hsv, hkept⟩, -⟩, -, -, hdf, -⟩ := id hpost
  refine ⟨hpc.trans (Sink.retOf_tail ht), hrsp.trans (by rw [Sink.rspOf_tail ht]), ⟨fun r hr => ?_, ?_⟩, hdf,
    hpost⟩
  · rw [hsv r hr]
    exact ht.2.2.2 r (by rintro rfl; exact absurd hr (by decide))
  · rw [← ht.1]; exact hkept

/-- **The claim's exit**: from `XAt` with the claim's place done, or at a group the whole level, in a call of
`complete` made by `absorb` entered at `m1` after the sink closure's tail jump from `m` (`Sink.Tail`), whose every
return reaches `absorb`'s epilogue (`hdone`), the machine reaches a stop or the closure's return in `absorb`'s
contract (`absorbRet_tail`). -/
theorem xat_ret (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq) {m m1 : MachineData}
    (ht : Sink.Tail m m1) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1)
    (hF : FlagsAt m1.dmem st fp done) (hS : Absorb.fsz ≤ S) (hl0 : 0 < lanes) (hl : lanes ≤ 512) {c : Call}
    (hp : PreC c) (hHM : HashManySpec c.S0)
    (hdone : ∀ s2, c.Done s2 → ∃ g', AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.cC
      (PC rt S lanes σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st np up ups fp done first xs) g' s2)
    {B : Builder} {pc : AbsorbPc} {s : MachineState} (hx : XAt kq c B pc s)
    (hpc : pc = .done ∨ ∃ fuel L F n, pc = .node fuel L F n ∧ n = B.width L) :
    Eventually (step1 Host.exe) (fun s' => AtStop s' ∨ s'.pc = retOf m ∧ rspOf s'.data = rspOf m + 8#64 ∧
      Saved m s'.data ∧ s'.data.df = false ∧ AbsorbPost rt S lanes σ0 st np up ups fp done first xs m1 s'.data) s := by
  have hc : Eventually (step1 Host.exe) (fun s' => AtStop s' ∨ c.Done s') s := by
    rcases hpc with rfl | ⟨fuel, L, F, n, rfl, hw⟩
    · exact xat_exit hpq hp hx
    · exact xat_whole hpq hp hHM hx hw
  refine hc.bind fun s1 h1 => ?_
  rcases h1 with h1 | h1
  · exact .done _ (.inl h1)
  · exact (cC_ret hpa h hF hS hl0 hl hdone h1).mono fun _ h2 => .inr (absorbRet_tail ht h2)

end

end

#guard_axioms cC_ret
#guard_axioms xadd_step
#guard_axioms cXa_next
#guard_axioms xat_of_xadd
#guard_axioms xat_round
#guard_axioms xat_whole
#guard_axioms xat_exit
#guard_axioms xat_repMem
#guard_axioms absorbRet_tail
#guard_axioms xat_ret

end ProverAsm.Commit.X64.Keep
