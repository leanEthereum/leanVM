module

public import ProverX64V3Clmul.Ntt.Transform.Segs
public import ProverX64V3Clmul.Runtime.DispKit.Spec

/-!
# `transform`'s dispatches as segments: from a cut to the kit's head, from the kit's end to a cut

A dispatch of `transform` the kit runs (`Ntt.Transform.Sites`) is a segment between two cuts with the
same regions and ghosts (`c291` to `c427`, `c1022` to `c1158`, `c1231` to `c1417`). This module states
what the segment's proof takes at the head (`KitAt`: the kit's context in the head's data, its calls'
contracts) and gives at the end (`KitDone`: the kit's `AtDoneK`), both over the machine's data and
the kit's context rather than the cuts' ghosts, and `At2.hop`, the step from one cut to the other
across the segment.

The kit's frame is `transform`'s from RSP `- 16` in the body: its base is region `0`'s less `8`
(`kbase`), so region `0`'s offset `o` is the kit's `o + 8`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit

@[expose] public section

/-- A symbolic value that names no register, memory or vector register: its value is the same in
two environments with the same ghosts and regions. -/
def Sym.pure : Sym → Bool
  | .lit _ => true
  | .var _ => true
  | .ptr _ _ => true
  | .label _ => true
  | _ => false

/-- The kit's frame base at a cut's ghosts: region `0`'s base less `8`. -/
def kbase (g : Nat → BitVec 64) : BitVec 64 := g 17 - 8#64

/-- The bytes a dispatch may change from the head's data `d0` (the kit's `AtDoneK.same`). -/
def KitW [Kraken.Labels] (K : DispSite) (c : DispCtx) (σc : RtState) (lines : Nat → BitVec 64 × Nat)
    (Bf : BitVec 64 → Prop) (d0 : MachineData) (q : BitVec 64) : Prop :=
  DispW K c d0 q ∨ Bf q ∨ RtMem σc c.X.T lines d0.dmem q

section
variable [Host]

/-- **The kit's facts at a dispatch's head** in the head's data `d`, for the frame at the cut's
ghosts `g`: the context `c` (its base `kbase g`, its runtime `rt` and its pool `X` but the
dispatching thread's worker index), the runtime at `σc`, the lines `lines`, `n` tasks;
the kit's context facts (`HeadInv`), `IN_TASK`'s address and the count as the head names them; the
stacks of `drain`'s claims (`Sd`), the trampoline (`Si`) and the futex wake (`Sw`); the output's
bytes `Bf` off the call's stack and the shared bytes; `drain`'s contract on the job; what the
dispatch may change (`KitW`) in region `0`'s `624` bytes or the outer memory `Out`, and none of
the source's tag word (at `src`) or `TOPOLOGY`'s `Once` word. -/
structure KitAt (K : DispSite) (k : Nat) (Out : BitVec 64 → Prop) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop)
    (g : Nat → BitVec 64) (src : BitVec 64) (rt : Runtime) (X : DispPool) (c : DispCtx)
    (σc : RtState) (lines : Nat → BitVec 64 × Nat) (n Sd Sw : Nat) (d : MachineData) : Prop where
  rtEq : c.rt = rt
  xEq : c.X.T = X.T ∧ c.X.p = X.p ∧ c.X.wp = X.wp ∧ c.X.it = X.it ∧ c.X.cell = X.cell ∧
    c.X.tbs = X.tbs ∧ c.X.off = X.off
  base : c.base = kbase g
  inv : HeadInv K c σc lines d
  df : d.df = false
  it : K.itS.eval (K.headEnv c d) = c.X.it
  cnt : K.nS.eval (K.headEnv c d) = BitVec.ofNat 64 n
  nLt : n < 2 ^ 64
  sd : Sd + drainFrame + 8 ≤ c.S
  sw : Sw + 8 ≤ c.S
  wake : FutexWakeSpec Sw
  bf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines d.dmem q
  drain : SpecOrStop (Kraken.label! drainLabel)
    (fun m ↦ DrainPre Sd c.X.T (K.job c n) c.X.cell 0 c.X.w0 m ∧ PreD σc lines m)
    (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
      Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val m m')
  preD : ∀ st', AtDrain K k c n Sd d st' → PreD σc lines st'.data
  cov : ∀ q, KitW K c σc lines Bf d q → InRange (g 17) 624 q ∨ Out q
  keep : ∀ q, InRange src 8 q ∨ InRange (addrOf topologyLabel + 16#64) 4 q →
    ¬ KitW K c σc lines Bf d q

/-- **The trampoline's facts at a dispatch's head**: its stack (`Si`), its contract on the tasks
`[0, n)`, and `Val` of the head's data when there is no task. A contract whose precondition asks that
the job's heap blocks lie off the trampoline's stack (`HeapOffStack`) is discharged with
`DispKit.tramp_scratchRet` (`Runtime/DispKit/Spec.lean`): `X := scratchRet m0 S` at `AtTramp`'s RSP,
the heap `H` unchanged. -/
structure KitTramp (K : DispSite) (k : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) (c : DispCtx) (σc : RtState)
    (lines : Nat → BitVec 64 × Nat) (n Si : Nat) (d : MachineData) : Prop where
  si : Si + 8 ≤ c.S
  tramp : SpecOrStop (Kraken.label! K.tramp)
    (fun m ↦ reg m .rdi = K.e c ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 n ∧
      0 < n ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
      WordAt m.dmem c.X.cell 8 c.X.w0 ∧ c.X.w0 < c.X.T ∧ PreI σc lines m)
    (DispPost Si (fun _ ↦ False) Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val)
  preI : ∀ st', AtTramp K k c n d st' → PreI σc lines st'.data
  empty : n = 0 → Val σc lines σc lines d d

/-- **At a dispatch's head** (a site whose inline path calls the trampoline), in the head's data `d`
at the cut's ghosts `g`, the source at `src`, the call's runtime `rt` and pool `X`; the caller's
facts `Hd` of the kit's context, the runtime's state, the lines and the head's data. -/
def KitIn (K : DispSite) (k : Nat) (Out Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop)
    (g : Nat → BitVec 64) (src : BitVec 64) (rt : Runtime) (X : DispPool)
    (Hd : DispCtx → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) (d : MachineData) : Prop :=
  ∃ c σc lines n Sd Si Sw, KitAt K k Out Bf Val PreD g src rt X c σc lines n Sd Sw d ∧
    KitTramp K k Bf Val PreI c σc lines n Si d ∧ Hd c σc lines d

/-- **At a dispatch's head** (a site whose inline path is its own, `DispSpecPoolK`), as `KitIn`. -/
def KitInP (K : DispSite) (k : Nat) (Out Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop)
    (g : Nat → BitVec 64) (src : BitVec 64) (rt : Runtime) (X : DispPool)
    (Hd : DispCtx → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) (d : MachineData) : Prop :=
  ∃ c σc lines n Sd Sw, KitAt K k Out Bf Val PreD g src rt X c σc lines n Sd Sw d ∧ Hd c σc lines d

/-- **At a dispatch's end**, in the end's data `d`, at the cut's ghosts `g`: the kit's `AtDoneK`
from a head's data `d0` where the kit's facts and the caller's `Hd` held, the runtime gone from `σc`
to `σ'` and the lines from `lines` to `lines'`. -/
def KitDone (K : DispSite) (k : Nat) (Out Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop)
    (g : Nat → BitVec 64) (src : BitVec 64) (rt : Runtime) (X : DispPool)
    (Hd : DispCtx → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) (d : MachineData) : Prop :=
  ∃ c σc lines n Sd Sw d0 σ' lines', KitAt K k Out Bf Val PreD g src rt X c σc lines n Sd Sw d0 ∧
    Hd c σc lines d0 ∧ AtDoneK K k c σc lines Bf Val d0 σ' lines' ⟨d, Host.addrOf (k + K.done)⟩

end

/-! ## From a cut to a cut across a segment -/

section
variable [Kraken.Labels]

theorem Sym.pure_eval {s : Sym} (hs : Sym.pure s = true) {env env' : Env} (hv : env.vars = env'.vars)
    (hr : env.regions = env'.regions) : s.eval env = s.eval env' := by
  cases s <;> first | exact absurd hs Bool.false_ne_true | simp only [Sym.eval, Env.base, hv, hr]

end

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **From cut `A` to cut `B` with the same ghosts**: `B` has `A`'s regions, read-only regions, born
regions, labels and aliases, no bounds or vector registers, and words of `A`'s with pure values
whose bytes the step does not change; memory changed only in `W`, which with `A`'s frame lies in
`B`'s dirty ranges, its heap part, the outer memory or where the entry had no data memory. -/
theorem At2.hop (hA : At2 k m0 fsz Out H A P g st)
    (hrs : B.rs = A.rs) (hro : B.ro = A.ro) (hborn : B.born = A.born)
    (hlab : ∀ p ∈ B.labels, A.labels.lookup p.1 = some p.2)
    (hal : ∀ q ∈ B.aliases, A.aliases.lookup q.1 = some q.2 ∧ Sym.pure q.1 = true)
    (hbd : B.bounds = []) (hvr : B.vregs = [])
    (hpc : st'.pc = Host.addrOf (k + B.i))
    (hregs : ∀ p ∈ B.regs, st'.data.regs.get64 p.1 = p.2.eval (B.envAt k g st'.data))
    (hw : ∀ w ∈ B.words, w ∈ A.words ∧ Sym.pure w.v = true)
    {W : BitVec 64 → Prop}
    (hkw : ∀ w ∈ B.words, ∀ i < w.n,
      ¬ W ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)))
    (hkept : Kept st.data.dmem st'.data.dmem) (hsame : SameOutside st.data.dmem st'.data.dmem W)
    (hcov : ∀ a, InLim (A.envAt k g st.data) A.dirty a ∨ H g a ∨ W a →
      InLim (B.envAt k g st'.data) B.dirty a ∨ H' g a ∨ Out a ∨ Unm m0 a)
    (hP : P' g st'.data) : At2 k m0 fsz Out H' B P' g st' := by
  have hrg : B.toCut.regions g = A.toCut.regions g := by
    unfold Cut.regions
    rw [show B.toCut.rs = A.toCut.rs from hrs]
  have hreg : (B.envAt k g st'.data).regions = (A.envAt k g st.data).regions := hrg
  have hvar : (B.envAt k g st'.data).vars = (A.envAt k g st.data).vars := rfl
  have hbase : ∀ r, (B.envAt k g st'.data).base r = (A.envAt k g st.data).base r := fun r ↦ by
    unfold Env.base
    rw [hreg]
  have hroR : (B.envAt k g st'.data).roRegions = (A.envAt k g st.data).roRegions :=
    show B.ro = A.ro from hro
  have hwf : (B.envAt k g st'.data).WFRo :=
    ⟨fun r b n h ↦ hA.wf.noWrap r b n (hreg ▸ h),
      fun r b n h i hi ↦ hkept _ (hA.wf.mapped r b n (hreg ▸ h) i hi),
      fun r r' b b' n n' hr hne h h' ↦
        hA.wf.disjointOf r r' b b' n n' (hroR ▸ hr) hne (hreg ▸ h) (hreg ▸ h')⟩
  refine ⟨hpc, hA.fixed, hwf, Cut2.match_of hregs (fun w hw' i hi ↦ ?_) (fun p hp ↦ ?_)
    (fun q hq ↦ ?_) (fun p hp ↦ by rw [hvr] at hp; cases hp)
    (fun p hp ↦ by rw [hbd] at hp; cases hp),
    hA.kept.trans hkept, ?_, fun r b n h hr ↦ hA.outer r b n (hrg ▸ h) (hborn ▸ hr),
    fun r hr b n h ↦ hA.born r (hborn ▸ hr) b n (hrg ▸ h), hP⟩
  · obtain ⟨hwA, hpure⟩ := hw w hw'
    have h := hA.m.known w hwA i hi
    change st.data.dmem.get? _ = _ at h
    change st'.data.dmem.get? ((B.envAt k g st'.data).base w.r + _) = _
    rw [hbase, hsame _ (hkw w hw' i hi), h, Sym.pure_eval hpure hvar.symm hreg.symm]
    rfl
  · change (B.envAt k g st'.data).base p.2 = _
    rw [hbase]
    exact hA.m.labels p.1 p.2 (hlab p hp)
  · obtain ⟨hl, hpure⟩ := hal q hq
    change q.1.eval (B.envAt k g st'.data) = (B.envAt k g st'.data).base q.2.1 + _
    have := hA.m.aliases q.1 q.2.1 q.2.2 hl
    rw [Sym.pure_eval hpure hvar hreg, hbase]
    exact this
  · refine (hA.frame.trans hsame).mono fun a h ↦ ?_
    rcases h with (h | h | h | h) | h
    · exact hcov a (.inl h)
    · exact hcov a (.inr (.inl h))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact hcov a (.inr (.inr h))

end


/-! ## A dispatch between two of `transform`'s cuts -/

/-- The kit's frame offset `o` lies above the calls' slot, in the frame and off the site's slots. -/
def frameOff (K : DispSite) (o : Nat) : Bool :=
  decide (16 ≤ o ∧ o < K.fsz) &&
    K.slots.all fun s ↦ decide (s.1 + s.2.1 ≤ K.fsz) && decide (o < s.1 ∨ s.1 + s.2.1 ≤ o)

/-- A cut's words that a dispatch keeps: pure values in region `0` off the site's slots (the kit's
offset `8` above region `0`'s), in the source's tag word (region `3`) or in `TOPOLOGY`'s `Once` word
(region `5`). -/
def wordsOk (K : DispSite) (ws : List Write) : Bool :=
  ws.all fun w ↦ Sym.pure w.v &&
    ((w.r == 0 && (List.range w.n).all fun i ↦ frameOff K (w.off + i + 8)) ||
      (w.r == 3 && decide (w.off + w.n ≤ 8)) || (w.r == 5 && decide (16 ≤ w.off ∧ w.off + w.n ≤ 20)))

theorem kbase_16 (g : Nat → BitVec 64) : kbase g + 16#64 = g 17 + 8#64 := by
  unfold kbase
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem kbase_off (g : Nat → BitVec 64) (o : Nat) :
    kbase g + BitVec.ofNat 64 (o + 8) = g 17 + BitVec.ofNat 64 o := by
  unfold kbase
  rw [BitVec.sub_eq_add_neg, BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.add_assoc (-8#64),
    BitVec.add_comm (-8#64), BitVec.add_assoc, show (-8#64 + 8#64 : BitVec 64) = 0#64 from rfl,
    BitVec.add_zero]

section
variable [Host] {K : DispSite} {k : Nat} {Out Bf : BitVec 64 → Prop}
  {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
    MachineData → MachineData → Prop}
  {PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
  {g : Nat → BitVec 64} {src : BitVec 64} {rt : Runtime} {X : DispPool} {c : DispCtx} {σc : RtState}
  {lines : Nat → BitVec 64 × Nat} {n Sd Sw : Nat} {d : MachineData}

/-- **A frame byte off the site's slots** is none of the bytes a dispatch may change. -/
theorem KitAt.not_frame (hK : KitAt K k Out Bf Val PreD g src rt X c σc lines n Sd Sw d) {o : Nat}
    (ho : frameOff K (o + 8) = true) : ¬ KitW K c σc lines Bf d (g 17 + BitVec.ofNat 64 o) := by
  have hI := hK.inv
  have hf := hI.fr
  simp only [frameOff, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ho
  obtain ⟨⟨h16, hlt⟩, hs⟩ := ho
  rw [← kbase_off, ← hK.base]
  have hst := hf.frame_stack hlt
  rintro (hx | hx | hx | hx | ⟨i, hi, hin⟩)
  · exact notDispW_frame hI h16 hlt (fun s hs' ↦ offSlot_of hf hlt (hs s hs').1 (hs s hs').2) hx
  · exact (hK.bf _ hx).1 hst
  · exact hI.stkOwn _ hst hx
  · exact not_isNone_of_isSome (hI.stkMapped _ hst) hx
  · exact hI.stackX _ hst (.inl (.inr (.inr ⟨i, hi, hin⟩)))

end

section
variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {K : DispSite} {Bf : BitVec 64 → Prop}
  {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
    MachineData → MachineData → Prop}
  {PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
  {rt : Runtime} {X : DispPool}
  {c : DispCtx} {σc σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {n Sd Sw : Nat}
  {t : Sym} {iA iB : Nat} {rA rB : List (Reg64 × Sym)} {wsA wsB : List Write}

/-- **Across a dispatch the kit runs**, from `transform`'s cut `baseT t iA rA wsA` at its head to the
cut `baseT t iB rB wsB` at its end (`wsB` among `wsA`), with the same ghosts: the registers `rB` as
the end has them, the heap part kept, the facts `P'`. -/
theorem kit_hop (hA : At2 k m0 fsz Out H (baseT t iA rA wsA) P g st)
    (hK : KitAt K k Out Bf Val PreD g (g 8) rt X c σc lines n Sd Sw st.data)
    (hd : AtDoneK K k c σc lines Bf Val st.data σ' lines' st') (hdone : K.done = iB)
    (hsub : ∀ w ∈ wsB, w ∈ wsA) (hws : wordsOk K (baseT t iB rB wsB).words = true)
    (hrB : ∀ p ∈ rB, st'.data.regs.get64 p.1 = p.2.eval ((baseT t iB rB wsB).envAt k g st'.data))
    (hH : ∀ a, H g a → H' g a) (hP : P' g st'.data) :
    At2 k m0 fsz Out H' (baseT t iB rB wsB) P' g st' := by
  have hb0 : ((baseT t iA rA wsA).envAt k g st.data).regions[0]? = some (g 17, 632) := rfl
  have hnw : (g 17).toNat + 632 ≤ 2 ^ 64 := hA.wf.noWrap 0 _ _ hb0
  have hb5 : ((baseT t iA rA wsA).envAt k g st.data).base 5 = addrOf topologyLabel :=
    hA.m.labels topologyLabel 5 rfl
  refine At2.hop hA rfl rfl rfl
    (fun p hp ↦ (show ∀ p ∈ entry.labels, entry.labels.lookup p.1 = some p.2 by decide) p hp)
    (fun q hq ↦ (show ∀ q ∈ stkA, stkA.lookup q.1 = some q.2 ∧ Sym.pure q.1 = true by decide) q hq)
    rfl rfl (by rw [hd.pc, hdone]; rfl)
    (fun p hp ↦ ?_) (fun w hw ↦ ⟨?_, ?_⟩) (W := KitW K c σc lines Bf st.data) (fun w hw i hi ↦ ?_)
    hd.same.1 hd.same.2 (fun a ha ↦ ?_) hP
  · rcases List.mem_cons.mp hp with rfl | hp
    · show rspOf st'.data = _
      rw [hd.rsp, hK.base, kbase_16]
      rfl
    · exact hrB p hp
  · simp only [baseT, List.mem_append] at hw ⊢
    rcases hw with hw | hw
    · exact .inl hw
    · exact .inr (hsub w hw)
  · have := List.all_eq_true.mp hws w hw
    simp only [Bool.and_eq_true] at this
    exact this.1
  · have := List.all_eq_true.mp hws w hw
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true, List.mem_range] at this
    rcases this.2 with (⟨hr, hfo⟩ | ⟨hr, hle⟩) | ⟨hr, h16, hle⟩
    · rw [hr]
      exact hK.not_frame (hfo i hi)
    · rw [hr]
      exact hK.keep _ (.inl (inRange_of_lt _ (by omega)))
    · rw [hr, hb5]
      exact hK.keep _ (.inr (inRange_of_off (by omega) (by omega) (by omega)))
  · rcases ha with ha | ha | ha
    · exact .inl ha
    · exact .inr (.inl (hH a ha))
    · rcases hK.cov a ha with h | h
      · refine .inl ⟨(0, 0, 624), List.mem_singleton_self _, g 17, 632, rfl, ?_⟩
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h
        omega
      · exact .inr (.inr (.inl h))

end

end

end ProverX64V3Clmul.Ntt.Transform
