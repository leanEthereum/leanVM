module

public import ProverAsm.Commit.X64.Keep.SegExit
public import ProverAsm.Commit.X64.Keep.SinkRep
public import ProverAsm.Runtime.MerkleInst.Complete

/-!
# The sink call after an arrival that fills its unit: the model's side

After a `lock xadd` that fills its unit the claim climbs on from the unit's first node. The boundary there
relates memory that other claims change to the model's state. This module gives what the model says there:

- `units_of_node`: in a run, a task about to climb a group of a stage after the first (with less than `64` fuel)
  stands at a unit its arrivals filled, so the unit's count is the group's size (`Inv.count`, `Inv.rng`); no
  other claim arrives there;
- `sinkRep_own`: the representation (`sinkRep`) survives the claim's own steps on the builder, memory that
  holds the model's new nodes and counters, the job's other bytes unchanged.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-! ## A filled unit -/

section
variable {cx : Ctx} {x : Conf} {B0 : Nat → Bool} {C : Nat → Nat} {B : Nat → Bool} {φ : Nat → Nat → GS}

/-- **A task about to climb with less than the first stage's fuel stands at a filled unit**: in a run, a task
at `.node fuel L F n`, `fuel < 64`, holds a group of a stage after the first (`held_of_node`: the fuel is `64`
less the stage), which is available only once every group of its unit arrived (`Inv.rng`), so its unit `F / n`
counts `n` (`Inv.count`). -/
theorem units_of_node (hR : cx.Run x B0 C B φ) {t fuel L F n : Nat} (hx : x.2 t = .node fuel L F n)
    (hf : fuel < 64) : x.1.units L (F / n) = n := by
  obtain ⟨s, g, hh, hfs, rfl, rfl, rfl⟩ := held_of_node hR hx
  have hI := hR.inv
  cases s with
  | zero => omega
  | succ s =>
    obtain ⟨hs1, -, hav⟩ := hI.rng (s + 1) g (by rw [hh]; exact GS.noConfusion)
    have hav' : ∀ g' < cx.sh.R s, φ s (g * cx.sh.R s + g') = .arr := hav
    obtain ⟨hs, ht⟩ := Shape.isStage_succ.mp hs1
    have hKH := (Shape.K_succ_ge hs ht).1
    have hcnt : cx.cnt φ s g = cx.sh.R s := by
      unfold Ctx.cnt
      rw [List.countP_eq_length.mpr fun g' hg' => by simp [hav' g' (List.mem_range.mp hg')],
        List.length_range]
    rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _), Shape.L_succ, hI.count s g hs ht, hcnt]
    unfold Shape.R
    rw [← Nat.pow_add]
    congr 1
    omega

end

/-! ## The representation after the claim's own steps -/

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat}
  {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}

/-- **The representation after the claim's own steps on the builder**: from memory `M` that represents `s`, the
model's state `s'` (meeting the run invariant) changed only in the builder's nodes and counters (`hm`), memory
`M1` that holds `s'`'s nodes and counters (`hb`), keeps `M`'s mapped memory and the job's other bytes (`hout`)
represents `s'`. The job's bytes hold the header (`hJ`), the job's heap reads only the header (`hHr`). The
witness is the old one with `M1`'s nodes and counters (`Absorb.patchMem`). -/
theorem sinkRep_own (hL : Layout p base uptr N cut Arena Free) (hJ : ∀ q, Hdr p q → J q)
    (hHr : ∀ d d', (∀ q, Hdr p q → d'.get? q = d.get? q) → H d' = H d) {M M1 : DataMem}
    {s s' : DataMem × (Claim → MLoc)}
    (h : sinkRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s)
    (hQ : MQ cx p base units uptr N cut lh tabs Arena Free first0 wt s')
    (hm : ∀ q, ¬ InBuilder base uptr N cut q → s'.1.get? q = s.1.get? q)
    (hb : ∀ q, InBuilder base uptr N cut q → M1.get? q = s'.1.get? q) (hk : Kept M M1)
    (hout : ∀ q, JobByte J H M q → ¬ InBuilder base uptr N cut q → M1.get? q = M.get? q) :
    sinkRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M1 s' := by
  classical
  obtain ⟨⟨-, d0, x, hR, -⟩, d, hd, hk0, ha⟩ := h
  have hfl := hR.2.2.2.1
  let P : DataMem := Absorb.patchMem (InBuilder base uptr N cut) M1 d
  have hP : ∀ q, P.get? q = if InBuilder base uptr N cut q then M1.get? q else d.get? q :=
    Absorb.patchMem_get _ _ _
  have hPo : ∀ q, ¬ InBuilder base uptr N cut q → P.get? q = d.get? q := fun q hq => by
    rw [hP, ite_eq_right hq]
  -- the header: `P`'s and `d`'s, `s'`'s and `s`'s
  have hhP : ∀ i < mbBytes, P.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) :=
    fun i hi => hPo _ (hL.hdr i hi).1
  have hhs : ∀ i < mbBytes, s'.1.get? (p + BitVec.ofNat 64 i) = s.1.get? (p + BitVec.ofNat 64 i) :=
    fun i hi => hm _ (hL.hdr i hi).1
  have hw : ∀ {a b : DataMem}, (∀ i < mbBytes, a.get? (p + BitVec.ofNat 64 i) = b.get? (p + BitVec.ofNat 64 i)) →
      ∀ o n, o + n ≤ mbBytes → wordOf a (p + BitVec.ofNat 64 o) n = wordOf b (p + BitVec.ofNat 64 o) n :=
    fun hab o n ho => wordOf_congr fun i hi => by rw [add_ofNat_add]; exact hab _ (by omega)
  have eO : ∀ {a b : DataMem}, (∀ i < mbBytes, a.get? (p + BitVec.ofNat 64 i) = b.get? (p + BitVec.ofNat 64 i)) →
      (OnceDone p a ↔ OnceDone p b) := fun hab => by unfold OnceDone; rw [hw hab mbOnce 4 (by decide)]
  have eP : ∀ {a b : DataMem}, (∀ i < mbBytes, a.get? (p + BitVec.ofNat 64 i) = b.get? (p + BitVec.ofNat 64 i)) →
      flagsPtr p a = flagsPtr p b := fun hab => by unfold flagsPtr; rw [hw hab mbFlagsPtr 8 (by decide)]
  have eL : ∀ {a b : DataMem}, (∀ i < mbBytes, a.get? (p + BitVec.ofNat 64 i) = b.get? (p + BitVec.ofNat 64 i)) →
      flagsLen p a = flagsLen p b := fun hab => by unfold flagsLen; rw [hw hab mbFlagsLen 8 (by decide)]
  have eI : ∀ {a b : DataMem}, (∀ i < mbBytes, a.get? (p + BitVec.ofNat 64 i) = b.get? (p + BitVec.ofNat 64 i)) →
      (FlagsIn p Arena a ↔ FlagsIn p Arena b) := fun hab => by unfold FlagsIn; rw [eP hab, eL hab]
  -- the job's heap reads only the header, which `M1` keeps
  have hHM : H M1 = H M := hHr M M1 fun q hq => hout q (.inl (hJ q hq)) fun hb' => (builder_off hL hb').2 hq
  refine ⟨hQ, P, ⟨fun q hA hF hPw => ?_, fun i hi hp => ?_, fun i hi => ?_, fun ho i hi => ?_, fun ho => ?_,
    fun ho hn => ?_⟩, fun q hq => ?_, fun q hq => ?_⟩
  · -- outside `Arena`, `Free` and the flags' pointer
    rw [hP]
    split
    · rename_i hq
      exact hb q hq
    · rename_i hq
      rw [hm q hq]
      exact hd.outside q hA hF hPw
  · rw [hhP i hi, hhs i hi]
    exact hd.header i hi hp
  · have hi' : mbFlagsPtr + i < mbBytes := by simp only [mbFlagsPtr, mbBytes]; omega
    rw [hhP _ hi', hhs _ hi']
    exact hd.ptrMapped i hi
  · -- the flags' block: off the builder (in `Arena`), `d`'s and `s`'s
    have ho' : OnceDone p d := (eO hhP).mp ho
    have hos : OnceDone p s.1 := hd.once_iff.mp ho'
    have hin : FlagsIn p Arena d := (hd.flagsIn ho').mpr ⟨(hfl hos).1, (hfl hos).2.1⟩
    rw [eL hhP] at hi
    have hA : Arena (flagsPtr p d + BitVec.ofNat 64 i) := hin.2 i hi
    have hAs : Arena (flagsPtr p s.1 + BitVec.ofNat 64 i) := (hfl hos).2.1 i (by rw [← hd.len_eq]; exact hi)
    rw [eP hhP, eP hhs, hPo _ (hL.arena _ hA), hm _ (hL.arena _ hAs)]
    exact hd.flags ho' i hi
  · rw [eI hhP, eI hhs]
    exact hd.flagsIn ((eO hhP).mp ho)
  · -- the flags, once allocated, are in `Arena` (`s`'s, by the representation): `ptrKept` holds vacuously
    have ho' : OnceDone p d := (eO hhP).mp ho
    have hos : OnceDone p s.1 := hd.once_iff.mp ho'
    exact absurd ((eI hhP).mpr ((hd.flagsIn ho').mpr ⟨(hfl hos).1, (hfl hos).2.1⟩)) hn
  · -- mapped memory
    rw [hP] at hq
    split at hq
    · exact hq
    · exact hk q (hk0 q hq)
  · -- the job's bytes
    have hq' : JobByte J H M q := by
      rcases hq with hq | ⟨b, hbH, hin⟩
      · exact .inl hq
      · exact .inr ⟨b, hHM ▸ hbH, hin⟩
    rw [hP]
    split
    · rfl
    · rename_i hnb
      rw [hout q hq' hnb]
      exact ha q hq'

/-- **Another claim's step keeps the builder's header but its `OnceLock`** in the memories that represent the
model's states before and after it (`sinkRep`): the renamings keep the header but the flags' pointer
(`MerkleSame.header`), and a claim's step writes no header byte outside the `OnceLock` (`cstep_foot`; its
flags' block, in `Arena`, is no header byte). The job's bytes hold the header (`hJ`). `DoneRun.stable`'s
`hbld`. -/
theorem hdr_otherStep {a : BitVec 64} (hL : Layout p base uptr N cut Arena Free)
    (hfa : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hJ : ∀ q, Hdr p q → J q) {T n : Nat} {c : Claim}
    {M M' : DataMem} {s s' : DataMem × (Claim → MLoc)}
    (h : sinkRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s)
    (h' : sinkRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M' s')
    (ho : OtherStep T n (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0) c s s')
    {i : Nat} (hi : i < mbBytes) (hO : ¬ (mbFlagsPtr ≤ i ∧ i < mbOnce + 8)) :
    M'.get? (p + BitVec.ofNat 64 i) = M.get? (p + BitVec.ofNat 64 i) := by
  obtain ⟨⟨-, d0, x, hR, -⟩, d, hd, -, ha⟩ := h
  obtain ⟨-, d', hd', -, ha'⟩ := h'
  have hJq : J (p + BitVec.ofNat 64 i) := hJ _ ⟨i, hi, rfl⟩
  have hnp : ¬ (mbFlagsPtr ≤ i ∧ i < mbFlagsPtr + 8) := fun h ↦
    hO ⟨h.1, by simp only [mbFlagsPtr, mbOnce] at h ⊢; omega⟩
  rw [ha' _ (.inl hJq), ha _ (.inl hJq), hd'.header i hi hnp, hd.header i hi hnp]
  rcases ho with rfl | ⟨c', -, -, f, hf, rfl⟩
  · rfl
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hf
  have hAh : ¬ Arena (p + BitVec.ofNat 64 i) := (hL.hdr i hi).2.1
  refine (cstep_foot (cx := cx) hL hfa c' t (s.1, s.2 c')).1 _ (fun hW ↦ ?_) (hL.hdr i hi).1 fun hB ↦ ?_
  · obtain ⟨j, hj, e⟩ := hdr_of_hdrW hW
    have hjW : 288 ≤ j ∧ j < 308 := by
      rcases hW with hW | hW
      · have := (ptrWord_hdr p hj).mp (e ▸ hW); unfold mbFlagsPtr at this; omega
      · have h12 : (p + BitVec.ofNat 64 i - (p + BitVec.ofNat 64 mbFlagsLen)).toNat < 12 := hW
        rw [e] at h12
        have := p.isLt
        simp only [mbFlagsLen, mbBytes, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h12 hj ⊢
        omega
    have hij : j = i := by
      have e' := congrArg BitVec.toNat e
      have := p.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e'
      unfold mbBytes at hi hj
      omega
    subst hij
    exact hO ⟨by unfold mbFlagsPtr; omega, by unfold mbOnce; omega⟩
  · rcases cstep_flagsBlk hL hfa c' t (s.1, s.2 c') hB with ⟨ho, hq⟩ | ⟨k, hk, e⟩
    · have hA := (hR.2.2.2.1 ho).2.1 _ hq
      rw [← eq_add_of_inRange hq] at hA
      exact hAh hA
    · exact hAh (e ▸ hfa k hk)

end

end

/-- **`memcpy`'s GOT slot is the same in two memories where the runtime is in some state** (`RtAt`'s
`GotSlots`: the slot holds `memcpy`'s address). `DoneRun.stable`'s `hgot`. -/
theorem got_of_rtAt [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {M M' : DataMem} (h : RtAt rt σ M)
    (h' : RtAt rt σ' M') {q : BitVec 64} (hq : InRange (gotAddr "memcpy") 8 q) : M'.get? q = M.get? q := by
  have hm : "memcpy" ∈ runtimeSyms := by simp [runtimeSyms]
  rw [eq_add_of_inRange hq, (h'.2.2.1 _ hm).1.get? hq, (h.2.2.1 _ hm).1.get? hq]

#guard_axioms units_of_node
#guard_axioms sinkRep_own
#guard_axioms hdr_otherStep
#guard_axioms got_of_rtAt

end ProverAsm.Commit.X64.Keep
