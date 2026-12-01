module

public import X86.Pilot.RoundArpPost
public meta import X86.Code.F.Round_2cec2052
public meta import X86.Sym

/-!
# `Sumcheck::round`: `ps.sample()`

`Mid` through writes to the prover state's first 232 bytes and the stack below the frame's words (`Mid.mem`); the
call to `add_round_poly` (`arpStep`); the walk to `sample` and the call (`smpStep`): back with the challenge in
RAX:RDX and `Mid m (t2 m)`.
-/

namespace X86.Pilot.Round

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
  X86.Model.Keccak X86.Pilot.RoundWalks X86.Code.F.Round_2cec2052
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)
open X86.Pilot.AddScalar (keep_of)

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The call to `add_round_poly`**: back with `Mid m (t1 m)`, `ps` in R14. -/
theorem arpStep {k : Nat} (harp : Spec (Labels.label arpL) RoundPoly.Pre RoundPoly.Post) {m : MachineData}
    (hpre : Pre m) {st : MachineState} (hpc1 : st.pc = Labels.label arpL) (hpc2 : retOf st.data = Host.addrOf (k + 52))
    (hA : Arp m st) :
    Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 52) ∧ reg st'.data .r14 = psOf m ∧ Mid m (t1 m) st')
      st :=
  call_leaf (env := EB k 52 m st) (k := k) (l := arpL) (i := 52) ⟨hpc1, hpc2⟩ harp (arpPre hpre hA)
    fun _ hpc' hsp hq => .done _ ⟨hpc', arpMid hpre hA hsp hq⟩

/-- A range apart from the stream's block misses it. -/
theorem sOut {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hn : NoWrap a n)
    (h : capS m ≠ 0 → Apart (ptrS m) (capS m * 16) a n) :
    ∀ i < n, ¬InRange (ptrS m) (blkS m) (a + BitVec.ofNat 64 i) := by
  intro i hi
  unfold blkS blkAt
  split
  · intro hin; unfold InRange at hin; omega
  · next hc =>
    obtain ⟨-, -, -, o4, -, -⟩ := hpre.vecS.own hc
    exact not_inRange_of_apart (h hc).symm hn o4 hi

/-- A range apart from `point`'s block misses it. -/
theorem pOut {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hn : NoWrap a n)
    (h : capP m ≠ 0 → Apart (ptrP m) (capP m * 16) a n) :
    ∀ i < n, ¬InRange (ptrP m) (blkP m) (a + BitVec.ofNat 64 i) := by
  intro i hi
  unfold blkP blkAt
  split
  · intro hin; unfold InRange at hin; omega
  · next hc =>
    obtain ⟨-, -, -, o4, -, -⟩ := hpre.vecP.own hc
    exact not_inRange_of_apart (h hc).symm hn o4 hi

omit [AllocModel] [XHostV] in
/-- Bytes of data memory outside the stream's block kept by `KeptOut`. -/
theorem keptM {m : MachineData} {d : DataMem} (hko : KeptOut m.dmem d (InRange (ptrS m) (blkS m))) {a : BitVec 64}
    {n : Nat} (hM : Mapped m.dmem a n) (h : ∀ i < n, ¬InRange (ptrS m) (blkS m) (a + BitVec.ofNat 64 i)) :
    Mapped d a n := fun i hi => hko _ (h i hi) (hM i hi)

/-- The stack window's bytes are in neither of the entry's blocks. -/
theorem w_notBlk {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < stack + 792) :
    ¬Blk0 m (W 760 m + BitVec.ofNat 64 i) := by
  rintro (h | h)
  · exact sOut hpre hpre.fN hpre.sW i hi h
  · exact pOut hpre hpre.fN hpre.cW i hi h

/-- The prover state's bytes are in neither of the entry's blocks. -/
theorem ps_notBlk {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < 256) :
    ¬Blk0 m (psOf m + BitVec.ofNat 64 i) := by
  rintro (h | h)
  · exact sOut hpre hpre.pN hpre.sP i hi h
  · exact pOut hpre hpre.pN hpre.cP i hi h

omit [AllocModel] [XHostV] in
/-- **A vector's current block misses a data byte outside the entry's blocks.** -/
theorem curOutV {m : MachineData} {d : DataMem} {v : BitVec 64} (hO : OldV m d v) {q : BitVec 64}
    (hq : (m.dmem.get? q).isSome) (hb : ¬Blk0 m q) : ¬InRange (ptrAt d v) (capAt d v * 16) q := by
  intro h
  unfold InRange at h
  rcases hO _ h with h1 | h1
  · rw [RoundPoly.inRange_eq] at h1; exact hb h1
  · rw [RoundPoly.inRange_eq] at h1; rw [h1] at hq; cases hq

omit [AllocModel] [XHostV] in
/-- A byte as an offset into a range it is in. -/
theorem in_off {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, h, RoundPoly.inRange_eq.symm⟩

/-- **`Mid` through writes** to the prover state's first 232 bytes and the stack below the frame's words. -/
theorem Mid.mem {m : MachineData} (hpre : Pre m) {t : T} {st : MachineState} (hM : Mid m t st) {d' : DataMem}
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d' X)
    (hX : ∀ q, X q → InRange (psOf m) 232 q ∨ InRange (W 760 m) (stack + 656) q) (hk : Kept st.data.dmem d') :
    WordsAt d' (B m) (wsC m) ∧ VecAt d' (vS m) 16 ∧ lenAt d' (vS m) = lenS m + 2 ∧
      elems d' (ptrAt d' (vS m)) 2 (lenS m + 2) = ysS m ++ sent m ∧ OldS m d' ∧ LiveS m d' ∧
      SameOutside m.dmem d' (FrA m) ∧ KeptOut m.dmem d' (InRange (ptrS m) (blkS m)) := by
  obtain ⟨hB, hW, h0, w0, wG, b0, p0, pW, pG, -, -, -, -, hv⟩ := geo hpre
  have hXp : ∀ o, o + 8 ≤ 24 → ∀ i < 8, ¬X (vS m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
    intro o ho i hi hx
    have e : (vS m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (psOf m).toNat + (232 + o + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hv, p0, ho, hi]), hv]
      omega_only []
    rcases hX _ hx with h | h
    · rw [inRange_iff (by omega_only [p0]), e] at h; omega_only [h, ho, hi]
    · rw [inRange_iff (by omega_only [hW, h0, w0]), e] at h; omega_only [h, hW, h0, pW, ho, hi]
  have hv0 : word d' (vS m) = word st.data.dmem (vS m) := hf.word fun i hi => by
    have := hXp 0 (by decide) i hi; rwa [BitVec.add_zero] at this
  have hv8 : ptrAt d' (vS m) = ptrAt st.data.dmem (vS m) := hf.word (hXp 8 (by decide))
  have hv16 : lenAt d' (vS m) = lenAt st.data.dmem (vS m) := by
    unfold lenAt; rw [hf.word (hXp 16 (by decide))]
  have hcap : capAt d' (vS m) = capAt st.data.dmem (vS m) := by unfold capAt; rw [hv0]
  have hlv : ∀ q, AllocModel.live d' q = AllocModel.live st.data.dmem q := GrowKit.live_of_same hf fun i hi hx => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [b0, hi])
    rcases hX _ hx with h | h
    · rw [inRange_iff (by omega_only [p0]), e] at h; omega_only [h, pG, hi]
    · rw [inRange_iff (by omega_only [hW, h0, w0]), e] at h; omega_only [h, hW, h0, wG, hi]
  have hXd : ∀ q, X q → (m.dmem.get? q).isSome ∧ ¬Blk0 m q := by
    intro q hx
    rcases hX q hx with h | h
    · obtain ⟨i, hi, rfl⟩ := in_off h
      exact ⟨hpre.pM i (by omega_only [hi]), ps_notBlk hpre (by omega_only [hi])⟩
    · obtain ⟨i, hi, rfl⟩ := in_off h
      exact ⟨hpre.fM i (by omega_only [hi]), w_notBlk hpre (by omega_only [hi])⟩
  refine ⟨hM.words.keep hf fun p hp j hj hx => ?_, hM.vec.keep hv0 hv8 hv16 hlv hk, by rw [hv16]; exact hM.len, ?_,
    fun i hi => ?_, fun q hq hb => (hlv q).trans (hM.live q hq hb), ?_, hM.ko.trans hk⟩
  · have ho := offs hp (lo := 16) (hi := 112) (by rw [wsC_fst]; decide)
    have e := B_byte hpre (o := p.1) (j := j) (by omega_only [ho, hj])
    rcases hX _ hx with h | h
    · rw [inRange_iff (by omega_only [p0]), e] at h; omega_only [h, hB, hW, h0, pW, ho, hj]
    · rw [inRange_iff (by omega_only [hW, h0, w0]), e] at h; omega_only [h, hB, hW, h0, ho, hj]
  · rw [hv8, ← hM.el]
    refine elems_keep hf fun i hi hx => ?_
    obtain ⟨hs, hb⟩ := hXd _ hx
    refine curOutV hM.old.toV hs hb ?_
    have hle := hM.vec.le
    have hcp := hM.vec.capOk
    rw [hM.len] at hle
    unfold InRange
    rw [BitVec.add_comm (ptrAt st.data.dmem (vS m)), BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_only [hi, hle, hcp])]
    omega_only [hi, hle]
  · rw [hcap] at hi
    rw [hv8]
    exact hM.old i hi
  · refine (hM.fr.trans hf).mono fun q h => h.elim id fun hx => ?_
    rcases hX q hx with h | h
    · exact .inl (AddScalar.inRange_le h (by decide))
    · exact .inr (.inr (.inr (.inl (AddScalar.inRange_le h (by omega_only [])))))

end

end X86.Pilot.Round
