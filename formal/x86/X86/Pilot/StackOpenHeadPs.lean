module

public import X86.Pilot.StackOpenHeadDefs
public import X86.Pilot.StackOpenPs
public import X86.Pilot.GrindNDefs
public import X86.Pilot.Sample
public import X86.Spec.Bytes

/-!
# `stack_open::open`: the transcript callees' contracts as moves of the prover state

`psOf` read through each callee's postcondition: `grind`'s (`GrindN.Post`) is `PS.grind` at the least passing nonce
(`grind_ps`, then `runs_grindE`), `sample`'s with nothing held (`Sample.Post`) is `sampleT` (`sample_ps`, then
`runs_sampleNew`). Each needs the hints' bytes (`MkBytes`) kept, which the callees' frames give when the hints' blocks
are apart from them; `sample` also the stream's (`StBytes`).
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Model X86.Model.Keccak X86.Pilot.PushKit X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs
  X86.Pilot.StackOpenPs X86.Pilot.ProverTr X86.Pilot.StackOpenSpec

@[expose] public section

/-! ## The prover state's parts -/

/-- **The hints' bytes `psOf` reads**: their header at 256, its block, each hint's paths, each path's leaf and
siblings. -/
def MkBytes (d : DataMem) (p : BitVec 64) (q : BitVec 64) : Prop :=
  InRange (at' p 256) 24 q ∨ InRange (ptrAt d (at' p 256)) (24 * lenAt d (at' p 256)) q ∨
    ∃ i < lenAt d (at' p 256), let v := at' (ptrAt d (at' p 256)) (24 * i);
      InRange (ptrAt d v) (56 * lenAt d v) q ∨ ∃ j < lenAt d v, let a := at' (ptrAt d v) (56 * j);
        InRange (ptrAt d a) (8 * lenAt d a) q ∨ InRange (ptrAt d (at' a 24)) (32 * lenAt d (at' a 24)) q

/-- **The stream's bytes**: its header at 232 and its elements. -/
def StBytes (d : DataMem) (p : BitVec 64) (q : BitVec 64) : Prop :=
  InRange (at' p 232) 24 q ∨ InRange (ptrAt d (at' p 232)) (16 * lenAt d (at' p 232)) q

/-- The hints read only `MkBytes`. -/
theorem merkle_congr {d d' : DataMem} {p : BitVec 64} (h : ∀ q, MkBytes d p q → d'.get? q = d.get? q) :
    (psOf d' p).merkle = (psOf d p).merkle := by
  have h24 : ∀ q, InRange (at' p 256) 24 q → d'.get? q = d.get? q := fun q hq => h q (.inl hq)
  obtain ⟨mp, ml⟩ := hdr_in (a := at' p 256) (o := 0) (by decide) h24
  simp only [at', BitVec.add_zero] at mp ml
  show (List.range (lenAt d' (at' p 256))).map _ = (List.range (lenAt d (at' p 256))).map _
  simp only [at'] at *
  rw [ml, mp]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  have hv : ∀ q, InRange (ptrAt d (p + BitVec.ofNat 64 256)) (24 * lenAt d (p + BitVec.ofNat 64 256)) q →
      d'.get? q = d.get? q := fun q hq => h q (.inr (.inl hq))
  obtain ⟨vp, vl⟩ := hdr_in (o := 24 * i) (by omega) hv
  exact pathsAt_in vp vl (fun q hq => h q (.inr (.inr ⟨i, hi, .inl hq⟩)))
    fun j hj => ⟨fun q hq => h q (.inr (.inr ⟨i, hi, .inr ⟨j, hj, .inl hq⟩⟩)),
      fun q hq => h q (.inr (.inr ⟨i, hi, .inr ⟨j, hj, .inr hq⟩⟩))⟩

/-- The stream reads only `StBytes`. -/
theorem stream_congr {d d' : DataMem} {p : BitVec 64} (h : ∀ q, StBytes d p q → d'.get? q = d.get? q) :
    (psOf d' p).stream = (psOf d p).stream := by
  have h24 : ∀ q, InRange (at' p 232) 24 q → d'.get? q = d.get? q := fun q hq => h q (.inl hq)
  obtain ⟨sp, sl⟩ := hdr_in (a := at' p 232) (o := 0) (by decide) h24
  simp only [at', BitVec.add_zero] at sp sl
  show elems d' (ptrAt d' (at' p 232)) 2 (lenAt d' (at' p 232)) = elems d (ptrAt d (at' p 232)) 2 (lenAt d (at' p 232))
  simp only [at'] at *
  rw [sp, sl]
  exact elems_in fun q hq => h q (.inr (by rwa [show 8 * 2 * lenAt d (p + BitVec.ofNat 64 232) =
    16 * lenAt d (p + BitVec.ofNat 64 232) from by omega] at hq))

/-- The lanes `psOf` reads are `GrindN.tCut`'s. -/
theorem psOf_t (d : DataMem) (p : BitVec 64) : (psOf d p).t = GrindN.tCut d p := rfl

/-- `tCut` of lanes stored at `p`, zero past the 25th, the count a word. -/
theorem tCut_of {d : DataMem} {p : BitVec 64} {t : T} (h : TAt d p t) (hz : ∀ j, 25 ≤ j → t.ln j = 0)
    (hn : t.n < 2 ^ 64) : GrindN.tCut d p = t := by
  obtain ⟨hl, hc⟩ := h
  obtain ⟨ln, n⟩ := t
  unfold GrindN.tCut
  congr 1
  · funext j
    split
    · exact hl j (by omega)
    · exact (hz j (by omega)).symm
  · rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- Nothing held when the tag's word is zero. -/
theorem ground_none {d : DataMem} {p : BitVec 64} (hm : Mapped d p 8) (h : word d p = 0) :
    (psOf d p).ground = none := by
  have := byteOf_word hm h (i := 0) (by decide)
  rw [BitVec.add_zero] at this
  show (if ((d.get? p).getD 0).toNat % 2 = 1 then _ else _) = none
  rw [this]
  rfl

/-- The challenge held when the tag's word is one. -/
theorem ground_some {d : DataMem} {p : BitVec 64} (hm : Mapped d p 8) (h : word d p = 1) :
    (psOf d p).ground = some (word d (at' p 8), word d (at' p 16)) := by
  have := byteOf_word hm h (i := 0) (by decide)
  rw [BitVec.add_zero] at this
  show (if ((d.get? p).getD 0).toNat % 2 = 1 then _ else _) = _
  rw [this]
  rfl

theorem lane_big {S : KeccakState} {j : Nat} (h : 25 ≤ j) : lane S j = 0 := by
  unfold lane
  simp [Array.getD, show ¬j < 25 by omega]

/-! ## `grind` -/

/-- **`grind(bits)` as a move**: the state after is `PS.grind` at the least passing nonce, the hints' bytes kept. -/
theorem grind_ps [AllocModel] [XHost] {K : Nat} {m m' : MachineData} {p : BitVec 64} (hp : AddScalar.selfOf m = p)
    (hm8 : Mapped m'.dmem p 8) (hq : GrindN.Post K m m')
    (hmk : ∀ q, MkBytes m.dmem p q → m'.dmem.get? q = m.dmem.get? q) :
    ∃ n, GrindN.IsNonce (psOf m.dmem p).t (GrindN.bitsOf m) 0 n ∧ psOf m'.dmem p = (psOf m.dmem p).grind n := by
  subst hp
  obtain ⟨n, hn, hG, -, hel, -, -, -⟩ := hq
  obtain ⟨hT, h1, h8, h16⟩ := hG
  refine ⟨n, hn, ?_⟩
  have ht : GrindN.tCut m'.dmem (AddScalar.selfOf m) = GrindN.grindT (GrindN.tIn m) n :=
    tCut_of hT (fun j hj => by
      simp only [GrindN.grindT, show ¬j < 16 by omega, ite_false, lane_big hj]; rfl) (by simp [GrindN.grindT])
  have hgr := ground_some hm8 h1
  rw [h8, h16] at hgr
  have hmk' := merkle_congr hmk
  show PS.mk _ _ _ _ = PS.mk _ _ _ _
  congr 1
  all_goals first | exact ht | exact hgr | exact hel | exact hmk'

/-- `grind`'s run from the state the memory holds, nothing held, to the state after. -/
theorem grind_runs [AllocModel] [XHost] {K : Nat} {m m' : MachineData} {p : BitVec 64} (hp : AddScalar.selfOf m = p)
    (hm8 : Mapped m'.dmem p 8) (hq : GrindN.Post K m m')
    (hmk : ∀ q, MkBytes m.dmem p q → m'.dmem.get? q = m.dmem.get? q) (hb0 : 0 < GrindN.bitsOf m)
    (hb : GrindN.bitsOf m < 64) (hg : (psOf m.dmem p).ground = none) :
    Runs (Mv.grindE (GrindN.bitsOf m)) (psOf m.dmem p) () (psOf m'.dmem p) := by
  obtain ⟨n, hn, he⟩ := grind_ps hp hm8 hq hmk
  rw [he]
  exact runs_grindE hb0 hb hg hn

/-! ## `sample` -/

/-- **`sample()` with nothing held as a move**: the state after is `sampleT`'s, the value returned (RDX:RAX) its
challenge; the hints' and the stream's bytes kept. -/
theorem sample_ps [XHost] {m m' : MachineData} {p : BitVec 64} (hp : Sample.selfOf m = p)
    (hm8 : Mapped m.dmem p 8) (h0 : word m.dmem p = 0) (hq : Sample.Post m m')
    (hmk : ∀ q, MkBytes m.dmem p q → m'.dmem.get? q = m.dmem.get? q)
    (hst : ∀ q, StBytes m.dmem p q → m'.dmem.get? q = m.dmem.get? q) :
    psOf m'.dmem p = { psOf m.dmem p with t := (sampleT (psOf m.dmem p).t).1 } ∧
      pair (m'.regs.get64 .rdx) (m'.regs.get64 .rax) = (sampleT (psOf m.dmem p).t).2 := by
  subst hp
  obtain ⟨hw0, -, h0b, hsv⟩ := hq
  have htag : Sample.tagOf m % 2 = 0 := by
    unfold Sample.tagOf
    have := byteOf_word hm8 h0 (i := 0) (by decide)
    rw [BitVec.add_zero] at this
    rw [this]
    rfl
  obtain ⟨hax, hdx, hz, hl, hn, -⟩ := h0b htag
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
  refine ⟨?_, by rw [hax, hdx]; rfl⟩
  have ht : GrindN.tCut m'.dmem (Sample.selfOf m) = (sampleT (psOf m.dmem (Sample.selfOf m)).t).1 := by
    refine tCut_of ⟨fun j hj => ?_, ?_⟩ (fun j hj => ?_) (by simp [sampleT])
    · rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      simp only [sampleT]
      by_cases hj16 : j < 16
      · simp only [hj16, ite_true]; exact hz j hj16
      · simp only [hj16, ite_false]; exact hl j (by omega) hj
    · rw [hn]; rfl
    · simp only [sampleT, show ¬j < 16 by omega, ite_false, lane_big hj]; rfl
  have hgr := ground_none (hm8.of_kept hsv.2.1) hw0
  show PS.mk _ _ _ _ = PS.mk _ _ _ _
  have hgr' := hgr.trans (ground_none hm8 h0).symm
  have hs' := stream_congr hst
  have hm' := merkle_congr hmk
  congr 1
  all_goals first | exact ht | exact hgr' | exact hs' | exact hm'

/-- `sample`'s run from the state the memory holds, nothing held, to the state after, its value RDX:RAX. -/
theorem sample_runs [XHost] {m m' : MachineData} {p : BitVec 64} (hp : Sample.selfOf m = p)
    (hm8 : Mapped m.dmem p 8) (h0 : word m.dmem p = 0) (hq : Sample.Post m m')
    (hmk : ∀ q, MkBytes m.dmem p q → m'.dmem.get? q = m.dmem.get? q)
    (hst : ∀ q, StBytes m.dmem p q → m'.dmem.get? q = m.dmem.get? q) :
    Runs Mv.sampleE (psOf m.dmem p) (pair (m'.regs.get64 .rdx) (m'.regs.get64 .rax)) (psOf m'.dmem p) := by
  obtain ⟨he, hv⟩ := sample_ps hp hm8 h0 hq hmk hst
  rw [he, hv]
  exact runs_sampleNew (ground_none hm8 h0)

/-! ## `add_scalar` -/

/-- **`add_scalar(x)` as a move**: the state after is `PS.send x`, given the tag's 24 bytes and the hints' kept. -/
theorem addScalar_ps [AllocModel] [XHost] {m m' : MachineData} {p : BitVec 64} {x : V}
    (hp : AddScalar.selfOf m = p) (hn : (psOf m.dmem p).t.n ≤ 4) (hq : AddScalar.Post m m')
    (hlo : FieldPowers.lo x = AddScalar.c0Of m) (hhi : FieldPowers.hi x = AddScalar.c1Of m)
    (h24 : ∀ q, InRange p 24 q → m'.dmem.get? q = m.dmem.get? q)
    (hmk : ∀ q, MkBytes m.dmem p q → m'.dmem.get? q = m.dmem.get? q) :
    psOf m'.dmem p = (psOf m.dmem p).send x := by
  subst hp
  have hT := ProverTr.addScalar_tAt (GrindN.tAt_tCut m.dmem _) hn hq
  obtain ⟨-, -, -, hel, -, -, -⟩ := hq
  have hn' : (GrindN.tCut m.dmem (AddScalar.selfOf m)).n ≤ 4 := hn
  have ht : GrindN.tCut m'.dmem (AddScalar.selfOf m) =
      absorb (GrindN.tCut m.dmem (AddScalar.selfOf m)) (AddScalar.c0Of m) (AddScalar.c1Of m) 1 := by
    refine tCut_of hT (fun j hj => ?_) (Nat.lt_of_le_of_lt (absorb_n hn') (by decide))
    unfold absorb
    dsimp only
    split
    · simp only [show ¬j < 4 by omega, show ¬j < 16 by omega, ite_false, lane_big hj]; rfl
    · simp only [show ¬(4 * (GrindN.tCut m.dmem (AddScalar.selfOf m)).n ≤ j ∧
        j < 4 * (GrindN.tCut m.dmem (AddScalar.selfOf m)).n + 4) by omega, ite_false]
      simp only [GrindN.tCut, show ¬j < 25 by omega, ite_false]
  have hb : m'.dmem.get? (AddScalar.selfOf m) = m.dmem.get? (AddScalar.selfOf m) := by
    have := h24 (AddScalar.selfOf m + BitVec.ofNat 64 0) (inR (by decide))
    rwa [BitVec.add_zero] at this
  have hgr : (psOf m'.dmem (AddScalar.selfOf m)).ground = (psOf m.dmem (AddScalar.selfOf m)).ground := by
    show (if _ then _ else _) = (if _ then _ else _)
    rw [hb, word_in (o := 8) (by decide) h24, word_in (o := 16) (by decide) h24]
  have hm' := merkle_congr hmk
  show PS.mk _ _ _ _ = PS.mk _ _ _ _
  rw [hlo, hhi]
  congr 1
  all_goals first | exact ht | exact hgr | exact hel | exact hm'

end

end X86.Pilot.StackOpenHead
