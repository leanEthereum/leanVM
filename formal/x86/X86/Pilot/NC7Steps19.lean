module

public import X86.Pilot.NC7Steps18

/-!
# `New_call_7`: the round latch (306) and the two `free`s

At 306 (`N306`) round `r` is done: the state after `r` rounds, the output's words before round `r + 1`'s head. Not
the last round: the round head with `r + 1` (`H314`). The last: `free(u)`, back at 42, `free(state)`, back at 44
(`F44`), the output complete (`PF`).
-/

namespace X86.Pilot.NC7Steps19

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps16
  X86.Pilot.NC7Steps17 X86.Pilot.NC7Facts3

@[expose] public section

variable [XHostV] [AllocModel]

/-- **The round latch** (306): round `r` done. -/
structure N306 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 306)
  rf : RF m g sP uP oP st.data
  rl : r ≤ lastOf m
  w80 : word st.data.dmem (G m + BitVec.ofNat 64 80) = BitVec.ofNat 64 r
  w96 : word st.data.dmem (G m + BitVec.ofNat 64 96) = BitVec.ofNat 64 (r + 1)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (atOf m (r + 1))
  rbp : reg st.data .rbp = G m + BitVec.ofNat 64 21216
  sat : SAt m g sP r st.data.dmem
  out : OutAt m g oP (wrOf m (r + 1)) st.data.dmem

/-- What the task keeps past its rounds: the slots before `g` done, the output's block complete. -/
structure PF (m : MachineData) (g : Nat) (oP : BitVec 64) (d : DataMem) : Prop where
  lo : sOf m ≤ g
  hi : g < eOf m
  done : ∀ g', sOf m ≤ g' → g' < g → Done m g' d
  frame : SameOutside m.dmem d (XT m g)
  oB : Blk m d oP (8 * lenOf m)
  out : ∀ j < lenOf m, word d (oP + BitVec.ofNat 64 (8 * j)) = outW m g j
  oD : ∀ g', sOf m ≤ g' → g' < g →
    Apart oP (8 * lenOf m) (word d (slot m g' + BitVec.ofNat 64 8)) (8 * lenOf m)

/-- **After the two `free`s** (44). -/
structure F44 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 44)
  cf : CallFrame m (G m) (wsR m g sP uP oP) st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = BitVec.ofNat 64 (3 * g)
  pf : PF m g oP st.data.dmem

omit [XHostV] [AllocModel] in
theorem apart_ne {a b : BitVec 64} {n k : Nat} (h : Apart a n b k) (hn : 0 < n) (hk : 0 < k) : a ≠ b := by
  rintro rfl
  unfold Apart at h
  omega

omit [XHostV] in
/-- A block through a change outside it. -/
theorem Blk.so {m : MachineData} {d d' : DataMem} {p : BitVec 64} {n : Nat} (hb : Blk m d p n)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ i < n, ¬X (p + BitVec.ofNat 64 i))
    (hl : live d' p = live d p) : Blk m d' p n :=
  ⟨hb.ne, hb.nw, fun i hi => by rw [hf _ (hX i hi)]; exact hb.map i hi, hb.rg, hb.fresh, hl.trans hb.lv⟩

/-- The output's words before the last round's head are all of them. -/
theorem wr_last {m : MachineData} (hpre : Pre m) : wrOf m (lastOf m + 1) = lenOf m := by
  have h1 := hpre.d1
  have h2 := hpre.d24
  unfold wrOf lastOf atOf lenOf outLen
  cases keepOf m
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show 24 - depthOf m + 1 + depthOf m - 1 = 24 by omega]
  · simp only [↓reduceIte]

/-- **The task's end facts through a change** at `Out` bytes or in a block `p` fresh since the entry, apart from the
output's and the done slots' blocks, the registry kept off `p`. -/
theorem PF.step {m : MachineData} (hpre : Pre m) {g : Nat} {oP : BitVec 64} {d d' : DataMem} (h : PF m g oP d)
    (hkm : Kept m.dmem d) {p : BitVec 64} {n : Nat} (hn : 0 < n) (hpn : NoWrap p n)
    (hpf : ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none) (hpo : Apart p n oP (8 * lenOf m))
    (hpD : ∀ g', sOf m ≤ g' → g' < g → Apart p n (word d (slot m g' + BitVec.ofNat 64 8)) (8 * lenOf m))
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ q, X q → Out m d q ∨ InRange p n q)
    (hl : ∀ q, q ≠ p → live d' q = live d q) :
    PF m g oP d' ∧ ∀ g', sOf m ≤ g' → g' < g →
      word d' (slot m g' + BitVec.ofNat 64 8) = word d (slot m g' + BitVec.ofNat 64 8) := by
  have hlp := len_pos hpre
  have hgi := h.hi
  have hBm : ∀ q, InRange p n q → m.dmem.get? q = none := fun q hq => by
    rcases hm : m.dmem.get? q with _ | x
    · rfl
    · exact absurd hq (notIn_none hpn hpf (by rw [hm]; rfl))
  have hw : ∀ g', sOf m ≤ g' → g' < g →
      word d' (slot m g' + BitVec.ofNat 64 8) = word d (slot m g' + BitVec.ofNat 64 8) := fun g' h1 h2 =>
    slot_wordB hpre hkm h1 (by omega) hf hX hBm (by decide)
  have hoX : ∀ i < 8 * lenOf m, ¬X (oP + BitVec.ofNat 64 i) := fun i hi hq => by
    rcases hX _ hq with h' | h'
    · exact blk_out hpre h.oB hi h'
    · exact not_inRange_of_apart hpo.symm h.oB.nw hpn hi h'
  refine ⟨⟨h.lo, h.hi, fun g' h1 h2 => ?_, ?_, Blk.so h.oB hf hoX (hl _ (apart_ne hpo hn (by omega)).symm),
    fun j hj => ?_, fun g' h1 h2 => ?_⟩, hw⟩
  · have hD := h.done g' h1 h2
    have hB := hD.blk
    have hbX : ∀ i < 8 * lenOf m, ¬X (word d (slot m g' + BitVec.ofNat 64 8) + BitVec.ofNat 64 i) :=
      fun i hi hq => by
        rcases hX _ hq with h' | h'
        · exact blk_out hpre hB hi h'
        · exact not_inRange_of_apart (hpD g' h1 h2).symm hB.nw hpn hi h'
    have hs := hw g' h1 h2
    have hc := slot_wordB hpre hkm h1 (by omega) hf hX hBm (o := 0) (by decide)
    have hn16 := slot_wordB hpre hkm h1 (by omega) hf hX hBm (o := 16) (by decide)
    rw [BitVec.add_zero] at hc
    refine ⟨hc.trans hD.cap, hn16.trans hD.len, ?_, fun j hj => ?_⟩
    · rw [hs]
      exact Blk.so hB hf hbX (hl _ (apart_ne (hpD g' h1 h2) hn (by omega)).symm)
    · rw [hs, ← hD.val j hj]
      exact hf.word fun i hi hq => hbX (8 * j + i) (by omega)
        (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq; exact hq)
  · refine (h.frame.trans hf).mono fun q hq => ?_
    rcases hq with hq | hq
    · exact hq
    rcases hX q hq with (h' | h' | h') | h'
    · exact .inl h'
    · exact .inr (.inr (.inl h'))
    · refine .inr (.inr (.inr ?_))
      rcases hm : m.dmem.get? q with _ | x
      · rfl
      · have := hkm q (by rw [hm]; rfl)
        rw [h'] at this
        exact absurd this (by decide)
    · exact .inr (.inr (.inr (hBm q h')))
  · rw [← h.out j hj]
    exact hf.word fun i hi hq => hoX (8 * j + i) (by omega)
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq; exact hq)
  · rw [hw g' h1 h2]
    exact h.oD g' h1 h2

omit [XHostV] in
theorem RF.of_eq {m : MachineData} {g : Nat} {sP uP oP : BitVec 64} {d d' : MachineData} (h : RF m g sP uP oP d)
    (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) (hsp : rspOf d' = rspOf d) : RF m g sP uP oP d' :=
  ⟨NC7Steps7.TF.of_eq h.tf hd hdf hsp, hd ▸ h.oB, h.os, h.ou, hd ▸ h.oD⟩

/-- The output complete at the last round's latch, as `PF`. -/
theorem pf_of {m : MachineData} (hpre : Pre m) {g : Nat} {sP uP oP : BitVec 64} {d : MachineData}
    (hrf : RF m g sP uP oP d) (hout : OutAt m g oP (wrOf m (lastOf m + 1)) d.dmem) : PF m g oP d.dmem :=
  ⟨hrf.tf.lo, hrf.tf.hi, hrf.tf.done, hrf.tf.frame, hrf.oB, fun j hj => by
    rw [hout j hj, wr_last hpre]
    simp only [hj, ↓reduceIte], hrf.oD⟩

end

end X86.Pilot.NC7Steps19
