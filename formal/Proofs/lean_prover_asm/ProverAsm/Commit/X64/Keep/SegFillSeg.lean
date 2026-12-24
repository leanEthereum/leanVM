module

public import ProverAsm.Commit.X64.Keep.SegFillStep
public import ProverAsm.Commit.X64.Keep.SegStart
public import ProverAsm.Commit.X64.Keep.MerklePost

/-!
# A round of the sink call after an arrival that fills its unit

The boundaries of a sink call after its first `lock xadd`, against the model (`Keep/SinkSteps.lean`'s `At`):

- `FillB`: after an arrival that fills its unit (`FillRun`), the claim's task at the unit's group, `64 - b`
  fuel at boundary `b`;
- `DoneB`: after an arrival short of its unit (`DoneRun`), the claim's task done;
- each with the call's machine precondition at the memory there (`CallF`), memory representing the model
  (`sinkRep`) and the claim holding no later task.

`fill_seg`: from `FillB` at boundary `b`, the machine climbs the group (`complete`'s call made again, `repin`)
and reaches a stop, the sink call's return after the whole level's climb (`RetDone`), or the next `lock xadd`, one
step from `FillB` or `DoneB` at `b + 1`, of the model's state after the round's two steps (`held_rep2`). Its
pieces:
- `xat_next`: the boundary right after the next `lock xadd` (`XAt`) is `FillB` or `DoneB` (`callF_own`: the
  call's precondition after its own writes; `protW_same`: `absorb`'s regions kept);
- `xadd_roundInW`: `complete`'s round, confined, returning only on the whole level;
- `fill_ret`: the whole level's return through `absorb`'s epilogue to the closure's, `RetDone`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
  ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle LeanVM.Semantics
open ProverAsm.Keccak.X64 (HashManySpecIn)

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {sink : Sink} {j : SinkJob} {J : BitVec 64 → Prop}
  {H : DataMem → List (BitVec 64 × Nat)} {cx : Ctx} {p np up : BitVec 64} {uptr : Nat → BitVec 64}
  {N cut : Nat} {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop}
  {first0 wt : Nat} {f : Nat} {xs : List K}

/-- **The call's machine precondition at memory `M`**, from the entry `m0`'s registers, at some runtime state
that could hand out only `Fresh` memory. -/
def CallF (rt : Runtime) (S : Nat) (sink : Sink) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat))
    (j : SinkJob) (f : Nat) (xs : List K) (m0 : MachineData) (M : DataMem) : Prop :=
  ∃ σ₀, SinkCallAt rt S sink J H σ₀ f xs { m0 with dmem := M } ∧ RtFresh j σ₀ M

/-- **The boundary `b` after an arrival that fills its unit**, task `t` of claim `c`: the call's precondition at
the memory there, memory representing the model, the claim holding no task after `t`, and the machine at
`complete`'s `cXa` (`FillRun`) with `t` at the unit's group the ghosts name, with fuel `64 - b`. -/
def FillB (rt : Runtime) (S : Nat) (sink : Sink) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat))
    (j : SinkJob) (f : Nat) (xs : List K) (R : DataMem → DataMem × (Claim → MLoc) → Prop) (N cut : Nat)
    (c : Claim) (t b : Nat) (m0 : MachineData) (st : MachineState) (s : DataMem × (Claim → MLoc)) : Prop :=
  CallF rt S sink J H j f xs m0 st.data.dmem ∧ R st.data.dmem s ∧ (∀ t', t < t' → s.2 c t' = none) ∧
    FillRun rt S N cut (fun g => s.2 c t =
      some (.node (64 - b) (g 24).toNat ((g 33).toNat - (g 41).toNat) (g 31).toNat)) m0 st

/-- **The boundary after an arrival short of its unit**, task `t` of claim `c`: the call's precondition at the
memory there, memory representing the model, the claim holding no task after `t` and `t` done, and the machine
at `complete`'s `cXa` (`DoneRun`, its accesses within `Rd` and `Wr`). -/
def DoneB (rt : Runtime) (S : Nat) (sink : Sink) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat))
    (j : SinkJob) (f : Nat) (xs : List K) (R : DataMem → DataMem × (Claim → MLoc) → Prop)
    (Rd Wr : BitVec 64 → Prop) (c : Claim) (t : Nat) (m0 : MachineData) (st : MachineState)
    (s : DataMem × (Claim → MLoc)) : Prop :=
  CallF rt S sink J H j f xs m0 st.data.dmem ∧ R st.data.dmem s ∧ (∀ t', t < t' → s.2 c t' = none) ∧
    s.2 c t = some .done ∧ DoneRun rt S Rd Wr m0 st

/-- **The call's precondition after its own writes**: from the call's precondition at `M` (`SinkCallAt`, `RtFresh`),
memory `M'` that keeps `M`'s mapped memory and its bytes off the call's stack and the builder's nodes and
counters: the rows, the runtime's bytes and GOT slots and the header (so the heap) are none of those. -/
theorem callF_own (hL : Layout p np uptr N cut Arena Free) (hJh : ∀ q, Hdr p q ∨ InBuilder np uptr N cut q → J q)
    (hHr : ∀ d d', (∀ q, Hdr p q → d'.get? q = d.get? q) → H d' = H d) {M M' : DataMem} {σ₀ : RtState}
    {m0 : MachineData} (hcall : SinkCallAt rt S sink J H σ₀ f xs { m0 with dmem := M }) (hfresh : RtFresh j σ₀ M)
    (hk : Kept M M')
    (hout : ∀ q, ¬ scratchRet m0 S q → ¬ InBuilder np uptr N cut q → M'.get? q = M.get? q) :
    CallF rt S sink J H j f xs m0 M' := by
  obtain ⟨hrt, -, -, -, -, -, -, hsJ, hJo, -, hoff, -, -, hrJ, -, -⟩ := id hcall
  have hrow : ∀ q, InRange (reg m0 .rdx) (8 * xs.length) q → M'.get? q = M.get? q := fun q hq => by
    obtain ⟨i, hi, rfl⟩ : ∃ i < 8 * xs.length, q = reg m0 .rdx + BitVec.ofNat 64 i :=
      ⟨_, hq, eq_add_of_inRange hq⟩
    exact hout _ (Absorb.off_not_scratch hrt hoff hq) fun hb => hrJ i hi (hJh _ (.inr hb))
  have hown : ∀ q, σ₀.own q → M'.get? q = M.get? q := fun q hq =>
    hout q (fun hs => hrt.2.2.2.1 q hs hq) fun hb => (hJo q (hJh q (.inr hb))).1 hq
  have hgot : GotSlots σ₀ M' := by
    refine gotSlots_same hrt.2.2.2.2.1 fun l hl i hi => hout _ (hrt.2.2.2.2.2 l hl i hi) fun hb => ?_
    exact (hJo _ (hJh _ (.inr hb))).2 l hl i hi (by unfold InRange; rw [BitVec.sub_self]; decide)
  have hHeq : H M' = H M := hHr M M' fun q hq =>
    hout q (fun hs => hsJ q hs (hJh q (.inl hq))) fun hb => by
      obtain ⟨i, hi, rfl⟩ := hq; exact (hL.hdr i hi).1 hb
  exact ⟨σ₀, SinkCallAt.own (M' := M') hcall hk hrow hown hgot hHeq, RtFresh.kept hfresh hk⟩

omit [Host] in
/-- **Memory represents the model's builder** where it represents the model (`sinkRep`): it agrees with the
model's memory on the builder's nodes and counters, which the renaming of the flags keeps. -/
theorem repMem_here (hL : Layout p np uptr N cut Arena Free) (hFb : ∀ q, InBuilder np uptr N cut q → ¬ Free q)
    (hJB : ∀ q, InBuilder np uptr N cut q → J q) {M : DataMem} {s : DataMem × (Claim → MLoc)}
    (hrep : sinkRep cx p np up uptr N cut lh tabs Arena Free first0 wt J H M s) {d0 : DataMem} {x : Conf}
    (hR0 : Rep cx p np uptr N cut d0 Arena Free first0 s x) : RepMem np uptr N cut d0 M x.1 := by
  obtain ⟨-, d, hd, -, ha⟩ := id hrep
  refine repMem_of_agree hR0.1 fun q hq => ?_
  rw [ha q (.inl (hJB q hq))]
  refine hd.outside q (fun hA => hL.arena q hA hq) (hFb q hq) fun hP => ?_
  obtain ⟨k, hk, rfl⟩ : ∃ k < 8, q = p + BitVec.ofNat 64 mbFlagsPtr + BitVec.ofNat 64 k :=
    ⟨_, hP, eq_add_of_inRange hP⟩
  rw [add_ofNat_add] at hq
  exact (hL.hdr _ (by unfold mbFlagsPtr mbBytes; omega)).1 hq

/-- **`complete`'s writes keep `absorb`'s regions** but the `OnceLock`: a byte of them off `complete`'s stack is
none of the builder's nodes and counters (`prot_not_xn`), which with the stack are all `complete` writes (`fr_out`). -/
theorem protW_same {C2 : Complete.Call} (hp : Complete.PreC C2) {stc : Builder} {d : MachineData}
    (hM : C2.Mem stc d) (hF : C2.Fr stc d) {m1 : MachineData} {M : DataMem} {σ : RtState} {lanes : Nat}
    {fp : Option (BitVec 64 × Nat)} {dn : Nat → Bool} {first : Nat} {xs1 : List K}
    (hpre : Absorb.AbsorbPreW rt S lanes σ C2.st C2.np C2.up C2.ups fp dn first xs1 { m1 with dmem := M })
    (hS : Absorb.fsz ≤ S) (hrdi : reg C2.m0 .rdi = reg m1 .rdi) {a : BitVec 64} (ha : Absorb.absorbProtW m1 a)
    (hs : ¬ scratch C2.m0 C2.S a) : d.dmem.get? a = C2.m0.dmem.get? a := by
  refine fr_out hp hM hF hs fun hx => prot_not_xn hpre hS (a := a) ?_ ?_
  · rcases ha with h | ⟨h, -⟩ | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · have hx' : InRegions (builderRegions (reg C2.m0 .rdi) C2.np C2.up C2.ups none C2.st).tail a := hx
    rw [hrdi] at hx'
    exact hx'

/-- **After a round's `lock xadd`, the next boundary**: from the boundary before the round (memory `M`, the call's
precondition there, memory representing the model at `x` where task `t` stands at the group `n` nodes of `L` from
`F` with `fu + 1` fuel, `64 - b` of them), `absorb`'s call of `complete` from `C.m0` made again at `M` (`hpC`,
`absorb`'s precondition at `M`, `hpre`), the machine right after the `lock xadd` of the model's round (`XAt`)
is at `FillB` at `b + 1` or at `DoneB`, of the model's state after the round's two steps. -/
theorem xat_next {a : BitVec 64} {ups : List (BitVec 64)}
    (hL : Layout p np uptr N cut Arena Free) (hFb : ∀ q, InBuilder np uptr N cut q → ¬ Free q)
    (hJh : ∀ q, Hdr p q ∨ InBuilder np uptr N cut q ∨ MerkleRead p up N tabs q → J q)
    (hHr : ∀ d d', (∀ q, Hdr p q → d'.get? q = d.get? q) → H d' = H d) (hπ : cx.π = keccakF1600)
    (hlanes : cx.sh.lanes = 4) (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hw0 : 0 < wt) (hw : wt ∣ first0) {c : Claim} (hcw : c.stop ≤ wt) {t : Nat}
    (ht : t ∈ Ctx.claimBlocks first0 c) (hups : ∀ j' < ups.length, ups.getD j' 0 = uptr j')
    {m0 : MachineData} (hp0 : word m0.dmem (reg m0 .rdi) = p) {Rd' Wr' : BitVec 64 → Prop}
    (hRd' : ∀ q, scratchRet m0 S q ∨ InRange p 328 q ∨ InRange up (16 * ups.length) q ∨
      (∃ t ∈ ProverAsm.Statement.tableRegions absorbTables, InRange t.1 t.2 q) ∨ InRange (gotAddr "memcpy") 8 q →
      Rd' q)
    (hWr' : ∀ q, scratchRet m0 S q → Wr' q)
    {M : DataMem} {σ₀ : RtState} (hcall : SinkCallAt rt S sink J H σ₀ f xs { m0 with dmem := M })
    (hfresh : RtFresh j σ₀ M) {s : DataMem × (Claim → MLoc)}
    (hrep : sinkRep cx p np up uptr N cut lh tabs Arena Free first0 wt J H M s) {d0 : DataMem} {x : Conf}
    (hR0 : Rep cx p np uptr N cut d0 Arena Free first0 s x) {fu L F n : Nat}
    (hQ : s.2 c t = some (.node (fu + 1) L F n)) (hlater : ∀ t', t < t' → s.2 c t' = none)
    {m1 : MachineData} {ka kq lanes : Nat} {σA : RtState} {st0 : Builder} {np' up' : BitVec 64}
    {ups' : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done0 : Nat → Bool} {first' : Nat} {xs' : List K}
    (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq) (ht1 : Sink.Tail m0 m1)
    (hpre0 : Absorb.AbsorbPreW rt S lanes σA st0 np' up' ups' fp done0 first' xs' m1) (hS : Absorb.fsz ≤ S)
    {C : Complete.Call} (hHM : HashManySpecIn C.S0)
    (hKw : ∀ s2 : MachineState, s2.pc = retOf C.m0 → rspOf s2.data = rspOf C.m0 + 8#64 →
      Absorb.BackW ka m1 σA S (Absorb.Xa m1 st0 np' up' ups' fp) C.m0 s2)
    (hkC : Kept C.m0.dmem M) (hprotC : ∀ a, Absorb.absorbProtW m1 a → M.get? a = C.m0.dmem.get? a)
    (hprotS : ∀ a, Absorb.absorbProtW m1 a → ¬ scratch C.m0 C.S a)
    (hretC : word M (rspOf C.m0) = word C.m0.dmem (rspOf C.m0))
    (hrsp : rspOf C.m0 = rspOf m1 - BitVec.ofNat 64 Absorb.fsz) (hrdi : reg C.m0 .rdi = reg m1 .rdi)
    (hSc : C.S + Absorb.fsz ≤ S) (hsc : ∀ q, scratchRet C.m0 C.S q → scratchRet m0 S q)
    {fl : BitVec 64 × Nat} {dn : Nat → Bool} {first : Nat} {xs1 : List K}
    (hpre : Absorb.AbsorbPreW rt S 4 σ₀ x.1 np up ups (some fl) dn first xs1 { m1 with dmem := M })
    (hpC : Complete.PreC (repinCall C M x.1 np up ups fl L F n)) {B : Builder} {pc : AbsorbPc}
    (hrun : runAbsorb keccakF1600 2 (.node (fu + 1) L F n) x.1 = (B, pc)) {st₂ : MachineState}
    (hx : XAt kq (repinCall C M x.1 np up ups fl L F n) B pc st₂) {b : Nat} (hb : 64 - b = fu + 1) :
    FillB rt S sink J H j f xs (sinkRep cx p np up uptr N cut lh tabs Arena Free first0 wt J H) N cut c t (b + 1)
        m0 st₂
        (runSteps ([cstep cx p np uptr N cut Arena (fun _ ↦ a) c t,
          cstep cx p np uptr N cut Arena (fun _ ↦ a) c t].map (liftStep c)) s) ∨
      DoneB rt S sink J H j f xs (sinkRep cx p np up uptr N cut lh tabs Arena Free first0 wt J H) Rd' Wr' c t m0
        st₂
        (runSteps ([cstep cx p np uptr N cut Arena (fun _ ↦ a) c t,
          cstep cx p np uptr N cut Arena (fun _ ↦ a) c t].map (liftStep c)) s) := by
  have hxat := hx
  obtain ⟨g, hX2, fuel2, hpc⟩ := hx
  have hp2 : Complete.PreC (pinned (repinCall C M x.1 np up ups fl L F n) B) := hpC.repin _
  obtain ⟨hdf, h42, h24a, h24b, h31, h32, h33, h41, h64, stc, hps, hun, hMem, hFr, -, -, -⟩ := hX2.p
  obtain rfl : B = stc := hps.symm
  -- the model's configuration
  have hx0 : x.2 t = .node (fu + 1) L F n := (hR0.2.2.2.2.1.1 c t _ hQ).2.1
  obtain ⟨e1, e2⟩ := adv2 hπ hx0
  rw [hrun] at e1 e2
  obtain ⟨B0, Cc, Bb, φ, hrunM⟩ := hR0.2.2.2.2.2
  have hN : x.1.numLeaves = N := hR0.1.numLeaves_eq
  have hcut : x.1.cut = cut := hR0.1.cut_eq
  have hBN : B.numLeaves = x.1.numLeaves ∧ B.cut = x.1.cut := by
    obtain ⟨nd, us, he⟩ := hMem.1
    rw [he]; exact ⟨rfl, rfl⟩
  -- memory represents `x.1` there
  have hJB : ∀ q, InBuilder np uptr N cut q → J q := fun q hq => hJh q (.inr (.inl hq))
  have hRMx : RepMem np uptr (repinCall C M x.1 np up ups fl L F n).N (repinCall C M x.1 np up ups fl L F n).cut d0
      M x.1 := by
    show RepMem np uptr x.1.numLeaves x.1.cut d0 M x.1
    rw [hN, hcut]
    exact repMem_here hL hFb hJB hrep hR0
  have hgrow : ∀ j' i, (x.1.nodes j' i).isSome → (B.nodes j' i).isSome := by
    have hG := groupOk_of_rep hR0 hx0
    rw [hπ] at hG
    have := grows_round hG hN (hrunM.inv.lanes.trans hlanes)
    rw [hrun] at this
    exact this
  obtain ⟨hRM2, hout2⟩ := xat_repMem hpC hxat rfl hups hRMx hgrow
  replace hRM2 : RepMem np uptr N cut d0 st₂.data.dmem B := by
    have h' : RepMem np uptr x.1.numLeaves x.1.cut d0 st₂.data.dmem B := hRM2
    rwa [hN, hcut] at h'
  replace hout2 : ∀ q, ¬ scratch (repinCall C M x.1 np up ups fl L F n).m0 (repinCall C M x.1 np up ups fl L F n).S q →
      ¬ InBuilder np uptr N cut q → st₂.data.dmem.get? q = M.get? q := by
    intro q h1 h2
    exact hout2 q h1 (by show ¬ InBuilder np uptr x.1.numLeaves x.1.cut q; rw [hN, hcut]; exact h2)
  -- the call's stack and the job's bytes
  obtain ⟨-, -, -, -, -, -, -, hsJ, -, -, -, -, -, -, -, hHS⟩ := id hcall
  have hstk : ∀ q, scratch (repinCall C M x.1 np up ups fl L F n).m0 (repinCall C M x.1 np up ups fl L F n).S q →
      scratchRet { m0 with dmem := M } S q := fun q hq => hsc q (Finish.scratch_ret hq)
  have hout : ∀ q, JobByte J H M q → ¬ InBuilder np uptr N cut q → st₂.data.dmem.get? q = M.get? q :=
    fun q hq hb => hout2 q (fun hs => by
      rcases hq with hq | ⟨bb, hbb, hin⟩
      · exact hsJ q (hstk q hs) hq
      · exact hHS bb hbb q hin (hstk q hs)) hb
  have hk2 : Kept M st₂.data.dmem := hX2.kept
  obtain ⟨hrep2, hR2, hloc, hoth⟩ := held_rep2 hL hfa hw0 hw hcw ht (fun q hq => hJh q (.inl hq)) hHr hrep hR0 hQ
    (by rw [e1]; exact hRM2) hk2 hout
  -- the claim's place after the round: the model's round
  have hloc' : (liftStep c (cstep cx p np uptr N cut Arena (fun _ ↦ a) c t)
      (liftStep c (cstep cx p np uptr N cut Arena (fun _ ↦ a) c t) s)).2 c t = some pc := by
    obtain ⟨-, hxq, -⟩ := hR2.2.2.2.2.1.1 c t _ hloc
    rw [hloc, ← hxq, e2]
  have hlater2 : ∀ t', t < t' → (liftStep c (cstep cx p np uptr N cut Arena (fun _ ↦ a) c t)
      (liftStep c (cstep cx p np uptr N cut Arena (fun _ ↦ a) c t) s)).2 c t' = none :=
    fun t' h => (hoth t' (Nat.ne_of_gt h)).trans (hlater t' h)
  -- the call's precondition after the round's writes
  have hnsr : ∀ q, ¬ scratchRet { m0 with dmem := M } S q →
      ¬ scratch (repinCall C M x.1 np up ups fl L F n).m0 (repinCall C M x.1 np up ups fl L F n).S q :=
    fun q h hs => h (hstk q hs)
  have hcf : CallF rt S sink J H j f xs m0 st₂.data.dmem :=
    callF_own hL (fun q h => hJh q (h.elim .inl (.inr ∘ .inl))) hHr hcall hfresh hk2 fun q h1 h2 =>
      hout2 q (hnsr q h1) h2
  -- the machine's facts for `FillRun` and `DoneRun`, in the call pinned to the round's builder
  have hKw' := backW_move hKw hkC hprotC hretC
  have hA2 : At2 kq (repinCall C M x.1 np up ups fl L F n).m0 Complete.fsz
      (repinCall C M x.1 np up ups fl L F n).Out (repinCall C M x.1 np up ups fl L F n).Hx Complete.cXa
      (fun _ d => d.df = false) g st₂ :=
    ⟨hX2.pc, hX2.fixed, hX2.wf, hX2.m, hX2.kept, hX2.frame, hX2.outer, hX2.born, hdf⟩
  have hret2 : word st₂.data.dmem (rspOf C.m0) = g 16 := (ret_word hp2 hX2).trans hX2.fixed.ret.symm
  have hsc2 : ∀ q, scratchRet C.m0 C.S q → scratchRet m0 S q := hsc
  have htl : ∀ q, scratchRet m1 S q → scratchRet m0 S q := fun q h => by
    unfold scratchRet at h ⊢; rwa [Sink.rspOf_tail ht1] at h
  have hprot2 : ∀ a, Absorb.absorbProtW m1 a → st₂.data.dmem.get? a = M.get? a ∧ ¬ scratch C.m0 C.S a :=
    fun a ha => ⟨protW_same hp2 hMem hFr hpre hS hrdi ha (hprotS a ha), hprotS a ha⟩
  have hpp : reg C.m0 .rdi = p := by rw [hrdi, ht1.2.2.1, hp0]
  by_cases hcnt : B.units (g 24).toNat ((g 33).toNat / (g 31).toNat) = (g 31).toNat
  · -- the arrival filled its unit: `FillB` at `b + 1`
    rw [ite_eq_left hcnt] at hpc
    have hfu : fuel2 = fu := runAbsorb2_fuel (π := keccakF1600) (st := x.1) (by rw [hrun]; exact hpc)
    refine .inl ⟨hcf, hrep2, hlater2, m1, ka, kq, lanes, σA, st0, np', up', ups', fp, done0, first', xs',
      pinned (repinCall C M x.1 np up ups fl L F n) B, _, _, g, hpa, hpq, ht1, hpre0, hS, hp2, hHM, hKw', hA2,
      ⟨by rw [← hN]; exact h42, by rw [← hcut]; exact h24a, by rw [← hN]; exact h24b,
        by rw [← hN]; exact h31, h32, by rw [← hN]; exact h33, h41, h64, hun.symm.trans hcnt⟩,
      ?_, hret2, hrsp, hrdi, hSc, hprot2, hsc2⟩
    show _ = _
    refine hloc'.trans ?_
    rw [hpc, hfu]
    congr 2
    omega
  · -- the arrival left its unit short: `DoneB`
    rw [ite_eq_right hcnt] at hpc
    refine .inr ⟨hcf, hrep2, hlater2, hloc'.trans (by rw [hpc]), m1, ka, kq, lanes, σA, st0, np', up', ups', fp, done0,
      first', xs', pinned (repinCall C M x.1 np up ups fl L F n) B, _, _, g, hpa, hpq, ht1, hpre0, hS, hp2, hKw',
      hA2, h64, fun e => hcnt (hun.trans e), hprot2, hsc2, ?_, ?_⟩
    · rintro q ((h | h | h | h | h) | (h | h | h))
      · exact hRd' q (.inl (hsc2 q h))
      · exact hRd' q (.inr (.inl (by rw [← hpp]; exact h)))
      · exact hRd' q (.inr (.inr (.inl h)))
      · exact hRd' q (.inr (.inr (.inr (.inl h))))
      · exact hRd' q (.inr (.inr (.inr (.inr h))))
      · obtain ⟨i, hi, rfl⟩ : ∃ i < Absorb.fsz + 8, q = rspOf m1 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 i :=
          ⟨_, h, eq_add_of_inRange h⟩
        exact hRd' _ (.inl (htl _ (Absorb.frame_scratchRet hpre0 hS hi)))
      · exact hRd' q (.inr (.inl (by rw [← hpp, hrdi]; exact h)))
      · exact hRd' q (.inr (.inr (.inr (.inr h))))
    · rintro q (h | h)
      · exact hWr' q (hsc2 q h)
      · exact hWr' q (htl q h)


/-! ## `complete`'s round after a filling arrival, with its whole level -/

section
open ProverAsm.Commit.X64.Complete in
/-- **A round after the `lock xadd`, confined, with its return**: `xadd_roundIn`, where `complete` returns only
after an arrival short of its unit or on the whole level's climb (`cXa_stepR`'s cases). -/
theorem xadd_roundInW {kq : Nat} {c : Call} {Rd Wr : BitVec 64 → Prop} {g : Nat → BitVec 64}
    (hRd : ∀ q, completeRdG c (g 24).toNat (BinOp.apply .sub .W64 (g 33) (g 41)).toNat (g 31).toNat q → Rd q)
    (hWr : ∀ q, completeWrG c (g 24).toNat (BinOp.apply .sub .W64 (g 33) (g 41)).toNat (g 31).toNat q → Wr q)
    (hk : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq) (hp : PreC c)
    (hHM : HashManySpecIn c.S0) {st : MachineState}
    (hA : At2 kq c.m0 Complete.fsz c.Out c.Hx Complete.cXa c.PA g st) :
    Eventually (step0In Host.exe rt Rd Wr) (fun s => (c.Done s ∧ ((g 44).toNat + (g 38).toNat ≠ (g 31).toNat ∨
      (g 31).toNat = c.N >>> (g 24).toNat)) ∨ AtStop s ∨ ∃ g',
      At2 kq c.m0 Complete.fsz c.Out c.Hx Complete.cX c.PX g' s ∧
        g' 20 = g 31 ∧ g' 21 = g 24 ∧ g' 22 = BinOp.apply .sub .W64 (g 33) (g 41)) st := by
  have hlift : Lift c (step0In Host.exe rt Rd Wr) := lift_step0InG hRd hWr
  have hHMR : HashManyR c (g 24).toNat (BinOp.apply .sub .W64 (g 33) (g 41)).toNat (g 31).toNat
      (step0In Host.exe rt Rd Wr) := hHM.toR hRd hWr
  refine Eventually.thenR (fun _ _ h => h) (cXa_stepR hlift hk hp hA) fun s h => ?_
  rcases h with ⟨h, hne⟩ | ⟨g1, h, h21, h22, h20, -⟩ | ⟨g1, h, h21, h20, -, hwe⟩
  · exact .done _ (.inl ⟨h, .inl hne⟩)
  · refine (to_xaddR hlift hk hp (j := 0) (by decide) (by rw [h21, h22, h20]; exact hHMR) h).monoR
      fun s h => ?_
    rcases h with ⟨h6, -⟩ | h | ⟨g', h, -, h20', h21', -, h22'⟩
    · exact absurd h6 (by decide)
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨g', h, h20'.trans h20, h21'.trans h21, h22'.trans h22⟩)
  · obtain ⟨-, -, stc, -, -, -, hn, -⟩ := h.p
    refine (to_xaddR hlift hk hp (j := 6) (by decide)
      (HashManyR.whole (F := (BinOp.apply .sub .W64 (g 33) (g 41)).toNat) (by rw [h21, h20]; exact hHMR) hn)
      h).monoR fun s h => ?_
    rcases h with ⟨-, h⟩ | h | ⟨g', -, h4, -⟩
    · exact .inl ⟨h, .inr hwe⟩
    · exact .inr (.inl h)
    · exact absurd h4 (by decide)

end

omit [Host] in
/-- **A round on the whole level is its climb**, then nothing. -/
theorem runAbsorb_whole {π : KeccakState → KeccakState} {st : Builder} {fu L F n : Nat} (hw : n = st.width L) :
    runAbsorb π 2 (.node (fu + 1) L F n) st = (st.climb π L 0 n (Nat.log2 n), .done) := by
  simp [runAbsorb, absorbStep, hw]

omit [Host] in
/-- A byte of the stack and the return address is data memory. -/
theorem scratchRet_isSome {m : MachineData} {S : Nat} (h : StackOk m S) {q : BitVec 64} (hq : scratchRet m S q) :
    (m.dmem.get? q).isSome := by
  obtain ⟨i, hi, rfl⟩ : ∃ i < S + 8, q = rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 i :=
    ⟨_, hq, eq_add_of_inRange hq⟩
  exact h.2.2 i hi

/-- **The whole level's return**: from `complete`'s return (`Done`) in its call made again at `M` after a filling
arrival on the whole level (`hw`), `absorb`'s epilogue (`cC_exitP`) and the closure's return (`ret_tail`), each step
within `Rd` and `Wr`, reach `RetDone` of the model's state after the round's two steps: memory there represents
the climbed builder (`repMem_of_mem`, `held_rep2`), the task done. -/
theorem fill_ret {a : BitVec 64} {ups : List (BitVec 64)} (hL : Layout p np uptr N cut Arena Free)
    (hFb : ∀ q, InBuilder np uptr N cut q → ¬ Free q)
    (hJh : ∀ q, Hdr p q ∨ InBuilder np uptr N cut q ∨ MerkleRead p up N tabs q → J q)
    (hHr : ∀ d d', (∀ q, Hdr p q → d'.get? q = d.get? q) → H d' = H d) (hπ : cx.π = keccakF1600)
    (hlanes : cx.sh.lanes = 4) (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hw0 : 0 < wt) (hw : wt ∣ first0) {c : Claim} (hcw : c.stop ≤ wt) {i : Nat}
    (ht : first0 + i ∈ Ctx.claimBlocks first0 c) (hups : ∀ j' < ups.length, ups.getD j' 0 = uptr j')
    {m0 : MachineData} {M : DataMem} {σ₀ : RtState} (hcall : SinkCallAt rt S sink J H σ₀ f xs { m0 with dmem := M })
    (hfresh : RtFresh j σ₀ M) {s : DataMem × (Claim → MLoc)}
    (hrep : sinkRep cx p np up uptr N cut lh tabs Arena Free first0 wt J H M s) {d0 : DataMem} {x : Conf}
    (hR0 : Rep cx p np uptr N cut d0 Arena Free first0 s x) {fu L F n : Nat}
    (hQ : s.2 c (first0 + i) = some (.node (fu + 1) L F n)) (hlater : ∀ t', first0 + i < t' → s.2 c t' = none)
    (hwl : n = x.1.width L)
    {m1 : MachineData} {ka lanes : Nat} {σA : RtState} {st0 : Builder} {np' up' : BitVec 64}
    {ups' : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done0 : Nat → Bool} {first' : Nat} {xs' : List K}
    (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka) (ht1 : Sink.Tail m0 m1)
    (hpre0 : Absorb.AbsorbPreW rt S lanes σA st0 np' up' ups' fp done0 first' xs' m1) (hS : Absorb.fsz ≤ S)
    {C : Complete.Call}
    (hKw : ∀ s2 : MachineState, s2.pc = retOf C.m0 → rspOf s2.data = rspOf C.m0 + 8#64 →
      Absorb.BackW ka m1 σA S (Absorb.Xa m1 st0 np' up' ups' fp) C.m0 s2)
    (hkC : Kept C.m0.dmem M) (hprotC : ∀ a, Absorb.absorbProtW m1 a → M.get? a = C.m0.dmem.get? a)
    (hprotS : ∀ a, Absorb.absorbProtW m1 a → ¬ scratch C.m0 C.S a)
    (hretC : word M (rspOf C.m0) = word C.m0.dmem (rspOf C.m0)) (hrdi : reg C.m0 .rdi = reg m1 .rdi)
    (hsc : ∀ q, scratchRet C.m0 C.S q → scratchRet m0 S q)
    {fl : BitVec 64 × Nat} {dn : Nat → Bool} {first : Nat} {xs1 : List K}
    (hpre : Absorb.AbsorbPreW rt S 4 σ₀ x.1 np up ups (some fl) dn first xs1 { m1 with dmem := M })
    (hpC : Complete.PreC (repinCall C M x.1 np up ups fl L F n)) {Rd Wr : BitVec 64 → Prop}
    (hRdA : ∀ q, Absorb.absorbProt m1 q → Rd q) (hWrA : ∀ q, scratchRet m1 S q → Wr q) {s2 : MachineState}
    (hD : (repinCall C M x.1 np up ups fl L F n).Done s2) :
    Eventually (SegStepIn Host.exe rt Rd Wr) (fun s3 ↦
      RetDone rt H (sinkRep cx p np up uptr N cut lh tabs Arena Free first0 wt J H) first0 c i m0 s3
        (runSteps ([cstep cx p np uptr N cut Arena (fun _ ↦ a) c (first0 + i),
          cstep cx p np uptr N cut Arena (fun _ ↦ a) c (first0 + i)].map (liftStep c)) s)) s2 := by
  obtain ⟨hpc2, hrsp2, ⟨-, hdf2, -, hsv2⟩, hMem, hFr⟩ := hD
  have hRet : Absorb.RetW (Absorb.absorbProtW m1) (repinCall C M x.1 np up ups fl L F n).m0 s2.data :=
    ⟨hsv2, hdf2, fun a ha => protW_same hpC hMem hFr hpre hS hrdi ha (hprotS a ha)⟩
  obtain ⟨g', hA'⟩ := backW_move hKw hkC hprotC hretC s2 hpc2 hrsp2 hRet
  refine (cC_exitP (tr := SegStepIn Host.exe rt Rd Wr) (fun s P h => .inl (.inl (step1Acc_iff.mp
      (Kraken.Effects.AllAcc.mono hRdA hWrA h)))) hpa hpre0 hS hA' hA'.p).monoR
    fun s3 ⟨hpc3, hrsp3, hsv3, hdf3, hmem3⟩ => ?_
  obtain ⟨h1, h2, h3, h4⟩ := ret_tail ht1 ⟨hpc3, hrsp3, hsv3, hdf3⟩
  -- the model's round: the whole level's climb, then the task done
  have hx0 : x.2 (first0 + i) = .node (fu + 1) L F n := (hR0.2.2.2.2.1.1 c _ _ hQ).2.1
  obtain ⟨e1, e2⟩ := adv2 hπ hx0
  rw [runAbsorb_whole hwl] at e1 e2
  obtain ⟨B0, Cc, Bb, φ, hrunM⟩ := hR0.2.2.2.2.2
  have hN : x.1.numLeaves = N := hR0.1.numLeaves_eq
  have hcut : x.1.cut = cut := hR0.1.cut_eq
  have htg : (repinCall C M x.1 np up ups fl L F n).target = x.1.climb keccakF1600 L 0 n (Nat.log2 n) := by
    show complete keccakF1600 (63 + 1) x.1 L F n = _
    rw [complete, ite_eq_left hwl]
  have hJB : ∀ q, InBuilder np uptr N cut q → J q := fun q hq => hJh q (.inr (.inl hq))
  have hRMx : RepMem np uptr (repinCall C M x.1 np up ups fl L F n).N (repinCall C M x.1 np up ups fl L F n).cut
      d0 M x.1 := by
    show RepMem np uptr x.1.numLeaves x.1.cut d0 M x.1
    rw [hN, hcut]
    exact repMem_here hL hFb hJB hrep hR0
  have hgrow : ∀ j' i', (x.1.nodes j' i').isSome →
      ((repinCall C M x.1 np up ups fl L F n).target.nodes j' i').isSome := by
    have hG := groupOk_of_rep hR0 hx0
    rw [hπ] at hG
    have := grows_round hG hN (hrunM.inv.lanes.trans hlanes)
    rw [runAbsorb_whole hwl] at this
    rw [htg]
    exact this
  obtain ⟨hRM2, hout2⟩ := repMem_of_mem hpC rfl hups hRMx hMem hFr hgrow
  -- the call's stack and the job's bytes
  obtain ⟨hrt, -, -, -, -, -, -, hsJ, -, -, -, -, -, -, -, hHS⟩ := id hcall
  have htl : ∀ q, scratchRet m1 S q → scratchRet m0 S q := fun q h => by
    unfold scratchRet at h ⊢; rwa [Sink.rspOf_tail ht1] at h
  have h23 : ∀ q, ¬ scratchRet m0 S q → s3.data.dmem.get? q = s2.data.dmem.get? q := fun q h =>
    hmem3 q fun h' => h (htl q h')
  have hout' : ∀ q, ¬ scratchRet m0 S q → ¬ InBuilder np uptr N cut q → s3.data.dmem.get? q = M.get? q :=
    fun q h hb => (h23 q h).trans (hout2 q (fun hs => h (hsc q (Finish.scratch_ret hs)))
      (by show ¬ InBuilder np uptr x.1.numLeaves x.1.cut q; rw [hN, hcut]; exact hb))
  have hk3 : Kept M s3.data.dmem := fun q hq => by
    by_cases hs : scratchRet m1 S q
    · refine hsv3.2 q ?_
      exact scratchRet_isSome (Absorb.apre_rt hpre0).1 hs
    · rw [hmem3 q hs]; exact hsv2.2 q hq
  have hRM3 : RepMem np uptr N cut d0 s3.data.dmem (cx.advStep (first0 + i) (cx.advStep (first0 + i) x)).1 := by
    rw [e1, ← htg]
    have h' : RepMem np uptr N cut d0 s2.data.dmem (repinCall C M x.1 np up ups fl L F n).target := by
      have := hRM2; show RepMem np uptr N cut d0 s2.data.dmem _; rwa [show (repinCall C M x.1 np up ups fl L F n).N = N from hN,
        show (repinCall C M x.1 np up ups fl L F n).cut = cut from hcut] at this
    exact repMem_of_agree h' fun q hq => h23 q fun hs => hsJ q hs (hJB q hq)
  obtain ⟨hrep3, hR3, hloc, hoth⟩ := held_rep2 hL hfa hw0 hw hcw ht (fun q hq => hJh q (.inl hq)) hHr hrep hR0 hQ
    hRM3 hk3 fun q hq hb => hout' q (fun hs => by
      rcases hq with hq | ⟨bb, hbb, hin⟩
      · exact hsJ q hs hq
      · exact hHS bb hbb q hin hs) hb
  obtain ⟨σ₃, hcall3, -⟩ := callF_own hL (fun q h => hJh q (h.elim .inl (.inr ∘ .inl))) hHr hcall hfresh hk3 hout'
  obtain ⟨⟨-, hinv3, hla3, -, hgs3, -⟩, -, -, -, -, -, -, -, -, hHl3, -⟩ := hcall3
  refine ⟨⟨⟨h1, h2, h3, h4, σ₃, ⟨hinv3, hla3, hgs3⟩, hHl3⟩, fun t' ht' => ?_, hrep3⟩, ?_⟩
  · exact (hoth t' (by omega)).trans (hlater t' (by omega))
  · obtain ⟨-, hxq, -⟩ := hR3.2.2.2.2.1.1 c _ _ hloc
    refine hloc.trans ?_
    rw [← hxq, e2]

/-- **A round after an arrival that fills its unit**: from `FillB` at boundary `b ≥ 1`, the machine runs, within
`Rd` and `Wr`, to a stop, the sink call's return (`RetDone`), or `complete`'s next `lock xadd` (an atomic access to
a counter among `Lw`), one step from `FillB` or `DoneB` at `b + 1`, of the model's state after the round's two
steps of task `t`. The job's facts: the builder's layout, its own bytes the job's, its heap the flags'
(`hH`, `hHr`), its tables holding `absorb`'s (`htabs`) and the closure's environment's word (`hp0`, `henv`), the counters
among `Lw`; `Rd` and `Wr` hold the call's stack, the builder's own memory `complete` reads and the group's climb
(`hRdG`, `hWrG`). -/
theorem fill_seg {sb : List UInt8} {ups : List (BitVec 64)} {a : BitVec 64}
    (hL : Layout p np uptr N cut Arena Free) (hFb : ∀ q, InBuilder np uptr N cut q → ¬ Free q)
    (hJh : ∀ q, Hdr p q ∨ InBuilder np uptr N cut q ∨ MerkleRead p up N tabs q → J q)
    (hJo : ∀ q, InRange p mbBytes q ∨ MerkleOwn p np up uptr N cut (absorbTabs sb) q → J q)
    (hH : ∀ d, OnceDone p d → (flagsPtr p d, flagsLen p d) ∈ H d)
    (hHr : ∀ d d', (∀ q, Hdr p q → d'.get? q = d.get? q) → H d' = H d)
    (htabs : ∀ d, MerkleInv p np up uptr N cut lh tabs Arena Free d →
      MerkleInv p np up uptr N cut lh (absorbTabs sb) Arena Free d) (hsb : sb.length = 8)
    (hvt : ∀ d, BytesAt d claimOnceSlot.1 sb → ClaimOnceVtableAt d)
    (halign : ∀ t ∈ absorbTables, (Kraken.label! t.1).toBitVec.toNat % ProverAsm.Statement.tableAlign t.1 = 0)
    (hlen : ups.length = Nat.log2 N + 1) (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j])
    (hNB : 32 * ((2 * N) >>> cut - 1) < 2 ^ 63) (hlh : cx.lh = lh) (hleaf : LeafOk lh)
    (hπ : cx.π = keccakF1600) (hlanes : cx.sh.lanes = 4)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hw0 : 0 < wt) (hw : wt ∣ first0)
    {c : Claim} (hcw : c.stop ≤ wt) {i : Nat} (ht : first0 + i ∈ Ctx.claimBlocks first0 c)
    (htG : first0 + i < cx.G0) (hfirst : f ≤ N) (hxs : 0 < xs.length) (hxs63 : 8 * xs.length < 2 ^ 63)
    {m0 : MachineData} (hp0 : word m0.dmem (reg m0 .rdi) = p)
    (henv : ∀ M s, sinkRep cx p np up uptr N cut lh tabs Arena Free first0 wt J H M s → word M (reg m0 .rdi) = p)
    {Lw : DataMem → List (BitVec 64 × Nat)} (hLw : ∀ d j u, InUnits N j u → (unitAddr uptr j u, 8) ∈ Lw d)
    {Rd Wr Rd' Wr' : BitVec 64 → Prop}
    (hRd : ∀ q, scratchRet m0 S q ∨ InRange p 328 q ∨ InRange up (16 * ups.length) q ∨
      (∃ t ∈ ProverAsm.Statement.tableRegions absorbTables, InRange t.1 t.2 q) ∨ InRange (gotAddr "memcpy") 8 q →
      Rd q ∧ Rd' q)
    (hWr : ∀ q, scratchRet m0 S q → Wr q ∧ Wr' q)
    {b : Nat} (hb : 1 ≤ b) {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (hRdG : ∀ (c' : Complete.Call), c'.np = np → c'.N = N → c'.cut = cut → ∀ fuel L F n q,
      s.2 c (first0 + i) = some (.node fuel L F n) →
      Complete.climbBand c' L F n q ∨ InRange (c'.nodeAddr L (c'.climbOf L F n).1) (32 * n) q → Rd q)
    (hWrG : ∀ (c' : Complete.Call), c'.np = np → c'.N = N → c'.cut = cut → ∀ fuel L F n q,
      s.2 c (first0 + i) = some (.node fuel L F n) → Complete.climbBand c' L F n q → Wr q)
    (h : FillB rt S sink J H j f xs (sinkRep cx p np up uptr N cut lh tabs Arena Free first0 wt J H) N cut c
      (first0 + i) b m0 st s) :
    Eventually (SegStepIn Host.exe rt Rd Wr) (fun st₁ ↦ AtStop st₁ ∨
      (AtomicAt Host.exe (Lw st₁.data.dmem) st₁ ∧ step1 Host.exe st₁ (fun st₂ ↦
        FillB rt S sink J H j f xs (sinkRep cx p np up uptr N cut lh tabs Arena Free first0 wt J H) N cut c
          (first0 + i) (b + 1) m0 st₂
          (runSteps ([cstep cx p np uptr N cut Arena (fun _ ↦ a) c (first0 + i),
            cstep cx p np uptr N cut Arena (fun _ ↦ a) c (first0 + i)].map (liftStep c)) s) ∨
        DoneB rt S sink J H j f xs (sinkRep cx p np up uptr N cut lh tabs Arena Free first0 wt J H) Rd' Wr' c
          (first0 + i) m0 st₂
          (runSteps ([cstep cx p np uptr N cut Arena (fun _ ↦ a) c (first0 + i),
            cstep cx p np uptr N cut Arena (fun _ ↦ a) c (first0 + i)].map (liftStep c)) s))) ∨
      RetDone rt H (sinkRep cx p np up uptr N cut lh tabs Arena Free first0 wt J H) first0 c i m0 st₁
        (runSteps ([cstep cx p np uptr N cut Arena (fun _ ↦ a) c (first0 + i),
          cstep cx p np uptr N cut Arena (fun _ ↦ a) c (first0 + i)].map (liftStep c)) s)) st := by
  obtain ⟨⟨σ₀, hcall, hfresh⟩, hrep, hlater, hrun⟩ := h
  obtain ⟨m1, ka, kq, lanes, σA, st0, np', up', ups', fp, done0, first', xs', C, Out, Hc, g, hpa, hpq, ht1, hpre0,
    hS, hp, hHM, hKw, hA, hG, hQ, hret, hrsp, hrdi, hSc, hprot, hsc⟩ := hrun
  obtain ⟨h42, h24a, h24b, h31, h32, h33, h41, h64, hfill⟩ := hG
  -- the model there
  obtain ⟨hInvS, d0, x, hR0, -, h1⟩ := hrep.1
  have hRM : Rep cx p np uptr N cut st.data.dmem Arena Free first0 (st.data.dmem, s.2) x :=
    sinkRep_rep hL hFb (fun q hq => hJh q (hq.elim .inl (.inr ∘ .inl))) hH hHr hrep hR0
  obtain ⟨B0, Cc, Bb, φ, hrunM⟩ := hR0.2.2.2.2.2
  have hon : OnceDone p st.data.dmem := onceDone_of_held hL (fun q hq => hJh q (.inl hq)) hrep hQ htG
  have hfl : flagsLen p st.data.dmem = cx.G0 := flagsLen_of_held hL (fun q hq => hJh q (.inl hq)) hrep hQ htG
  have hI : MerkleInv p np up uptr N cut lh (absorbTabs sb) Arena Free st.data.dmem :=
    htabs _ (sinkRep_merkle hL hFb hJh hH hHr hrep).1
  have hpre := apreW_of_call (sb := sb) (σ := σ₀) (m := { m0 with dmem := st.data.dmem })
    (m1 := { m1 with dmem := st.data.dmem }) hcall
    ⟨rfl, ht1.2.1, by show reg m1 .rdi = word st.data.dmem (reg m0 .rdi); rw [ht1.2.2.1, hp0, henv _ _ hrep],
      ht1.2.2.2⟩
    (by show reg m1 .rdi = p; rw [ht1.2.2.1, hp0]) hL hI hRM hlh hleaf hsb (hvt _) halign hlen huptr
    (fun j u _ => Nat.lt_of_le_of_lt (units_le_of_inv hrunM.inv j u) (by decide)) hJo hNB (hH _) hfirst hxs hxs63
  have hfo : flagsOf p st.data.dmem = some (flagsPtr p st.data.dmem, flagsLen p st.data.dmem) := by
    unfold flagsOf; rw [ite_eq_left hon]
  rw [hfo, hlanes] at hpre
  -- the group's fuel: at least one, the boundary at least the first
  obtain ⟨fu, hfu⟩ : ∃ fu, 64 - b = fu + 1 := ⟨63 - b, by
    have hG := groupOk_of_rep hR0 ((hR0.2.2.2.2.1.1 c _ _ hQ).2.1)
    obtain ⟨-, hF, -⟩ := hG
    unfold Complete.Fuel at hF
    omega⟩
  -- `complete`'s call made again at the memory here
  obtain ⟨hpC, hA'⟩ := repin hp hA hret hrsp hrdi hSc hpre (by rw [hfl]; omega) hR0 hπ hQ (by omega) h42
    ⟨h24a, h24b⟩ h31 h32 h33 h41 h64 hfill
  -- the round: `complete`'s climb and arrival, to the next `lock xadd` or the whole level's return
  rw [hfu] at hQ
  have hN : x.1.numLeaves = N := hR0.1.numLeaves_eq
  have hcut : x.1.cut = cut := hR0.1.cut_eq
  have hups : ∀ j' < ups.length, ups.getD j' 0 = uptr j' := fun j' hj => by
    rw [huptr j' hj]; simp [hj]
  have hF' : (BinOp.apply .sub .W64 (g 33) (g 41)).toNat = (g 33).toNat - (g 41).toNat :=
    sub_toNat (by rw [h41]; exact Nat.mod_le _ _)
  have hpp : reg m1 .rdi = p := by rw [ht1.2.2.1, hp0]
  have htl : ∀ q, scratchRet m1 S q → scratchRet m0 S q := fun q h => by
    unfold scratchRet at h ⊢; rwa [Sink.rspOf_tail ht1] at h
  have hRdC : ∀ q, Complete.completeRd (repinCall C st.data.dmem x.1 np up ups (flagsPtr p st.data.dmem,
      flagsLen p st.data.dmem) (g 24).toNat ((g 33).toNat - (g 41).toNat) (g 31).toNat) q → Rd q := by
    rintro q (h | h | h | h | h)
    · exact (hRd q (.inl (hsc q h))).1
    · exact (hRd q (.inr (.inl (by
        have h' : InRange (reg C.m0 .rdi) 328 q := h
        rwa [hrdi, hpp] at h')))).1
    · exact (hRd q (.inr (.inr (.inl h)))).1
    · exact (hRd q (.inr (.inr (.inr (.inl h))))).1
    · exact (hRd q (.inr (.inr (.inr (.inr h))))).1
  refine ((xadd_roundInW (rt := rt) (Rd := Rd) (Wr := Wr) (fun q hq => ?_) (fun q hq => ?_) hpq hpC hHM
    hA').of_imp fun _ _ h => Or.inl h).bindR fun s1 h1 => ?_
  · rw [hF'] at hq
    rcases hq with hq | hq | hq
    · exact hRdC q hq
    · exact hRdG _ rfl hN hcut _ _ _ _ q hQ (.inl hq)
    · exact hRdG _ rfl hN hcut _ _ _ _ q hQ (.inr hq)
  · rw [hF'] at hq
    rcases hq with hq | hq
    · exact (hWr q (hsc q hq)).1
    · exact hWrG _ rfl hN hcut _ _ _ _ q hQ hq
  rcases h1 with ⟨hD, hne | hwe⟩ | h1 | ⟨g', hX, h20, h21, h22⟩
  · exact absurd hfill hne
  · -- the whole level: `complete` returns, then `absorb` and the closure
    refine (fill_ret hL hFb hJh hHr hπ hlanes hfa hw0 hw hcw ht hups hcall hfresh hrep hR0 hQ
      (fun t' h => hlater t' h) hwe hpa ht1 hpre0 hS hKw
      (hA.kept) (fun a ha => (hprot a ha).1) (fun a ha => (hprot a ha).2)
      (hret.trans hA.fixed.ret) hrdi hsc hpre hpC (fun q hq => ?_) (fun q hq => (hWr q (htl q hq)).1) hD).monoR
      fun s3 h3 => .inr (.inr h3)
    rcases hq with hq | hq | hq
    · obtain ⟨k, hk, rfl⟩ : ∃ k < Absorb.fsz + 8, q = rspOf m1 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 k :=
        ⟨_, hq, eq_add_of_inRange hq⟩
      exact (hRd _ (.inl (htl _ (Absorb.frame_scratchRet hpre0 hS hk)))).1
    · exact (hRd q (.inr (.inl (by rwa [hpp] at hq)))).1
    · exact (hRd q (.inr (.inr (.inr (.inr hq))))).1
  · exact .done _ (.inl h1)
  · -- the next `lock xadd`: an atomic access to a counter, one step to the next boundary
    obtain ⟨hu, h39⟩ := px_counter hpC hX hN hups
    refine .done _ (.inr (.inl ⟨xadd_atomicAt hpq hX (by rw [h39]; exact hLw _ _ _ hu), ?_⟩))
    refine step1_mono (xat_of_xadd (fuel := fu) hpq rfl hpC hX (by rw [h20]) (by rw [h21])
      (by rw [h22, hF'])) fun s2 hs2 => ?_
    exact xat_next hL hFb hJh hHr hπ hlanes hfa hw0 hw hcw ht hups hp0 (fun q hq => (hRd q hq).2)
      (fun q hq => (hWr q hq).2) hcall hfresh hrep hR0 hQ (fun t' h => hlater t' h) hpa hpq ht1 hpre0 hS hHM
      hKw hA.kept (fun a ha => (hprot a ha).1) (fun a ha => (hprot a ha).2) (hret.trans hA.fixed.ret) hrsp hrdi
      hSc hsc hpre hpC rfl hs2 (by omega)

end

end

#guard_axioms callF_own
#guard_axioms repMem_here
#guard_axioms protW_same
#guard_axioms xat_next
#guard_axioms xadd_roundInW
#guard_axioms runAbsorb_whole
#guard_axioms scratchRet_isSome
#guard_axioms fill_ret
#guard_axioms fill_seg

end ProverAsm.Commit.X64.Keep
