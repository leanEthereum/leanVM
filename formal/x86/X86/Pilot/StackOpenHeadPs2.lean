module

public import X86.Pilot.StackOpenHeadKit2
public import X86.Pilot.StackOpenHeadPs
public import X86.Pilot.ImageFacts

/-!
# `stack_open::open`'s head: the prover state's vectors through steps, `sample` held or new, the samples' program

`PsSep K m dg d`: the bytes the stream and the hints read in a reference memory `dg` are as in `dg`, outside the
state's first 232 bytes and the stack; then the stream and the hints at `d` are `dg`'s (`PsSep.stream`,
`PsSep.merkle`), and a step writing only the 232 bytes and the stack keeps `PsSep` (`PsSep.keep`). `sample_runs2`:
`sample` as `Mv.sampleE`, whether a challenge is held or not. `restSamples_succ`: one sample off the samples' program.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Model.Keccak X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.ProverTr X86.Pilot.StackOpenSpec

@[expose] public section

/-! ## The samples' program -/

theorem Mv.bind_assoc' {α β γ : Type} (P : Mv α) (g : α → Mv β) (f : β → Mv γ) :
    (P.bind g).bind f = P.bind fun a => (g a).bind f := by
  induction P with
  | ret a => rfl
  | send x k ih => simp only [Mv.bind, ih]
  | sample k ih => simp only [Mv.bind, ih]
  | grind b k ih => simp only [Mv.bind, ih]
  | grindS b k ih => simp only [Mv.bind, ih]
  | hint ps k ih => simp only [Mv.bind, ih]

section
variable [XHostV]

/-- **One sample off the samples' program.** -/
theorem restSamples_succ (C : Callees) (m : MachineData) (cs : List V) (n : Nat) :
    restSamples C m cs (n + 1) = Mv.sampleE.bind fun x => restSamples C m (cs ++ [x]) n := by
  unfold restSamples
  simp only [Mv.sampleN, Mv.sampleE, Mv.bind, Mv.bind_assoc', List.append_assoc, List.singleton_append]

/-- The samples' program done. -/
theorem restSamples_zero (C : Callees) (m : MachineData) (cs : List V) :
    restSamples C m cs 0 = restBasis C (cfgOf m) (oracleAt m.dmem (comP m)) (logN m) (stackOf m) (claimsOf m)
      (ringOf m) (coordWeights cs) := by
  simp only [restSamples, Mv.sampleN, Mv.bind, List.append_nil]

end

/-! ## The prover state from its parts -/

/-- `psOf` from its state's first 232 bytes, its stream and its hints. -/
theorem psOf_eq {d d' : DataMem} {p : BitVec 64} (h : ∀ q, InRange p 232 q → d'.get? q = d.get? q)
    (hs : (psOf d' p).stream = (psOf d p).stream) (hm : (psOf d' p).merkle = (psOf d p).merkle) :
    psOf d' p = psOf d p := by
  have hb : d'.get? p = d.get? p := by
    have := h (p + BitVec.ofNat 64 0) (inR (by decide))
    rwa [BitVec.add_zero] at this
  have ht : (psOf d' p).t = (psOf d p).t := by
    show (⟨_, _⟩ : T) = ⟨_, _⟩
    congr 1
    · funext j
      split
      · exact word_in (o := 24 + 8 * j) (by omega) h
      · rfl
    · rw [word_in (o := 224) (by decide) h]
  have hg : (psOf d' p).ground = (psOf d p).ground := by
    show (if _ then _ else _) = (if _ then _ else _)
    rw [hb, word_in (o := 8) (by decide) h, word_in (o := 16) (by decide) h]
  show PS.mk _ _ _ _ = PS.mk _ _ _ _
  congr 1
  all_goals first | exact ht | exact hg | exact hs | exact hm

/-! ## The vectors' bytes apart -/

section
variable [XHostV] [AllocModel]

omit [XHostV] in
theorem PsSep.stream {K : Nat} {m : MachineData} {dg d : DataMem} (h : PsSep K m dg d) :
    (psOf d (psP m)).stream = (psOf dg (psP m)).stream :=
  stream_congr fun q hq => (h q (.inr hq)).1

omit [XHostV] in
theorem PsSep.merkle {K : Nat} {m : MachineData} {dg d : DataMem} (h : PsSep K m dg d) :
    (psOf d (psP m)).merkle = (psOf dg (psP m)).merkle :=
  merkle_congr fun q hq => (h q (.inl hq)).1

omit [XHostV] in
/-- **`PsSep` through a step** writing only the state's first 232 bytes and the stack. -/
theorem PsSep.keep {K : Nat} {m : MachineData} {dg d d' : DataMem} (h : PsSep K m dg d) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → InRange (psP m) 232 q ∨ InRange (Stack K m).1 (Stack K m).2 q) :
    PsSep K m dg d' := fun q hq => by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h q hq
  refine ⟨(hf q fun hx => ?_).trans h1, h2, h3, h4, h5⟩
  rcases hX q hx with h' | h'
  · exact h2 h'
  · exact h3 h'

/-- The prover state through a step writing only the stack. -/
theorem PsSep.psOf {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {dg d d' : DataMem}
    (h : PsSep K m dg d) (hf : SameOutside d d' (fun q => InRange (Stack K m).1 (Stack K m).2 q)) :
    psOf d' (psP m) = psOf d (psP m) := by
  have hpS := hpre.psS
  obtain ⟨-, -, hS1, hS2, h0, h8⟩ := geo hpre
  have hpN := hpre.psN
  unfold NoWrap at hpN
  have hSn : NoWrap (Stack K m).1 (Stack K m).2 := by unfold NoWrap; rw [hS1, hS2]; omega
  refine psOf_eq (fun q hq => hf q fun hs => ?_) ((h.keep hf fun q hq => .inr hq).stream.trans h.stream.symm)
    ((h.keep hf fun q hq => .inr hq).merkle.trans h.merkle.symm)
  have hq' := hq
  change InRange (Stack K m).1 (Stack K m).2 q at hs
  rw [inRange_iff (by omega)] at hq'
  rw [inRange_iff hSn] at hs
  unfold Apart at hpS
  omega

/-! ## `sample`, held or new -/

omit [XHostV] [AllocModel] in
/-- **`sample()` as `Mv.sampleE`**: the held challenge returned and cleared, or the state permuted; its value RDX:RAX;
the stream and the hints as before. -/
theorem sample_runs2 {m m' : MachineData} {p : BitVec 64} (hp : Sample.selfOf m = p) (hm8 : Mapped m.dmem p 8)
    (hN : NoWrap p 232) (hq : Sample.Post m m') (hS : (psOf m'.dmem p).stream = (psOf m.dmem p).stream)
    (hM : (psOf m'.dmem p).merkle = (psOf m.dmem p).merkle) :
    Runs Mv.sampleE (psOf m.dmem p) (pair (m'.regs.get64 .rdx) (m'.regs.get64 .rax)) (psOf m'.dmem p) := by
  subst hp
  obtain ⟨hw0, hHeld, hNew, hsv⟩ := hq
  have hm8' : Mapped m'.dmem (Sample.selfOf m) 8 := hm8.of_kept hsv.2.1
  have hgr' := ground_none hm8' hw0
  have hb0 : ((m.dmem.get? (Sample.selfOf m)).getD 0).toNat = Sample.tagOf m := rfl
  rcases hg : (psOf m.dmem (Sample.selfOf m)).ground with _ | ⟨c0, c1⟩
  · -- nothing held: the permutation
    have htag : Sample.tagOf m % 2 = 0 := by
      have : (if ((m.dmem.get? (Sample.selfOf m)).getD 0).toNat % 2 = 1 then
          some (word m.dmem (at' (Sample.selfOf m) 8), word m.dmem (at' (Sample.selfOf m) 16)) else none) = none := hg
      rw [hb0] at this
      refine Classical.byContradiction fun hc => ?_
      rw [ite_eq_right_iff] at this
      exact absurd (this (by omega)) (by simp)
    obtain ⟨hax, hdx, hz, hl, hn, -⟩ := hNew htag
    have hlanes : KeccakF.lanesAt m.dmem (Sample.stOf m) = stT (psOf m.dmem (Sample.selfOf m)).t := by
      unfold KeccakF.lanesAt stT Sample.stOf
      refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [psOf, at', j.isLt, ite_true]
    have hL : Sample.L m = keccakF1600 (stT (psOf m.dmem (Sample.selfOf m)).t) := by
      unfold Sample.L
      rw [hlanes]
    rw [hL] at hax hdx hl
    unfold Sample.stOf at hz hl
    have ht : GrindN.tCut m'.dmem (Sample.selfOf m) = (sampleT (psOf m.dmem (Sample.selfOf m)).t).1 := by
      refine tCut_of ⟨fun j hj => ?_, ?_⟩ (fun j hj => ?_) (by simp [sampleT])
      · rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        simp only [sampleT]
        by_cases hj16 : j < 16
        · simp only [hj16, ite_true]; exact hz j hj16
        · simp only [hj16, ite_false]; exact hl j (by omega) hj
      · rw [hn]; rfl
      · simp only [sampleT, show ¬j < 16 by omega, ite_false, lane_big hj]; rfl
    have he : psOf m'.dmem (Sample.selfOf m) =
        { psOf m.dmem (Sample.selfOf m) with t := (sampleT (psOf m.dmem (Sample.selfOf m)).t).1 } := by
      show PS.mk _ _ _ _ = PS.mk _ _ _ _
      congr 1
      all_goals first | exact ht | exact hgr'.trans hg.symm | exact hS | exact hM
    rw [he, hax, hdx]
    exact runs_sampleNew hg
  · -- a challenge held
    have htag : Sample.tagOf m % 2 = 1 := by
      have : (if ((m.dmem.get? (Sample.selfOf m)).getD 0).toNat % 2 = 1 then
          some (word m.dmem (at' (Sample.selfOf m) 8), word m.dmem (at' (Sample.selfOf m) 16)) else none) =
          some (c0, c1) := hg
      rw [hb0] at this
      refine Classical.byContradiction fun hc => ?_
      simp only [show ¬(Sample.tagOf m % 2 = 1) by omega, ite_false] at this
      exact absurd this (by simp)
    have hv : (psOf m.dmem (Sample.selfOf m)).ground =
        some (word m.dmem (at' (Sample.selfOf m) 8), word m.dmem (at' (Sample.selfOf m) 16)) := by
      show (if _ then _ else _) = _
      rw [hb0]
      simp only [htag, ite_true]
    rw [hg] at hv
    obtain ⟨hc0, hc1⟩ := Prod.mk.inj (Option.some.inj hv)
    obtain ⟨hax, hdx, hfr⟩ := hHeld htag
    have hw : ∀ o, 8 ≤ o → o + 8 ≤ 232 →
        word m'.dmem (at' (Sample.selfOf m) o) = word m.dmem (at' (Sample.selfOf m) o) := fun o h1 h2 =>
      hfr.word fun i hi h => by
        unfold NoWrap at hN
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
        omega
    have ht : (psOf m'.dmem (Sample.selfOf m)).t = (psOf m.dmem (Sample.selfOf m)).t := by
      show (⟨_, _⟩ : T) = ⟨_, _⟩
      congr 1
      · funext j
        split
        · exact hw _ (by omega) (by omega)
        · rfl
      · rw [hw 224 (by decide) (by decide)]
    have he : psOf m'.dmem (Sample.selfOf m) = { psOf m.dmem (Sample.selfOf m) with ground := none } := by
      show PS.mk _ _ _ _ = PS.mk _ _ _ _
      congr 1
      all_goals first | exact ht | exact hgr' | exact hS | exact hM
    rw [he, hax, hdx, ← hc0, ← hc1]
    exact runs_sampleHeld hg

/-! ## The round constants -/

/-- **Keccak's round constants at a cut**, from the image: the table misses every byte a cut may have written. -/
theorem rc_at {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {st : MachineState} (bd : Body K m st) :
    BytesAt st.data.dmem (KeccakF.tbl KeccakF.rcL) KeccakF.rcBytes := by
  have h := (ImageFacts.keccakF_tables hpre.img).1
  have hro : RO K m (KeccakF.tbl KeccakF.rcL) 192 := hpre.ro .rc trivial
  obtain ⟨rM, rN, rS, rG, rP⟩ := hro
  obtain ⟨-, -, hS1, hS2, h0, h8⟩ := geo hpre
  have hSn : NoWrap (Stack K m).1 (Stack K m).2 := by unfold NoWrap; rw [hS1, hS2]; omega
  have hl : KeccakF.rcBytes.length = 192 := by decide +kernel
  intro i hi
  rw [← h i hi]
  have hi' : i < 192 := hl ▸ hi
  refine bd.fr _ fun hw => ?_
  rcases hw with h1 | h1 | h1 | h1 | h1 | h1
  · exact not_inRange_of_apart rP rN hpre.psN hi' h1
  · exact not_inRange_of_apart rS rN hSn hi' h1
  · exact not_inRange_of_apart rG rN base_nw hi' h1
  · have := rM i hi'; rw [h1] at this; exact absurd this (by decide)
  · exact (hpre.rcB _ (inRange_add rN hi')).2 h1
  · exact (hpre.rcB _ (inRange_add rN hi')).1 h1

end

end

end X86.Pilot.StackOpenHead
