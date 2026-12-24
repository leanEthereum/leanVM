module

public import ProverAsm.Commit.X64.Keep.SegFillRun
public import ProverAsm.Commit.X64.Keep.SegRoundRep
public import ProverAsm.Commit.X64.Keep.SegAbsorb

/-!
# Pieces of a round after an arrival that fills its unit

- `grows_round`: a round of the model's absorb from a `GroupOk` group (its climb and its arrival) keeps every
  node the builder held (`climb_written`); `complete`'s memory then represents the round's builder
  (`xat_repMem`'s `hgrow`);
- `ret_word`: at `complete`'s `cXa` the return address is the entry's: no write of `complete`'s run reaches it;
- `backW_move`: `absorb`'s weak continuation from a call of `complete` holds of the call made again at memory that
  keeps the entry's mapped memory, `absorb`'s regions and the return address.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
  ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle LeanVM.Semantics

@[expose] public section

/-! ## The round keeps the builder's nodes -/

section
variable {π : KeccakState → KeccakState} {N cut : Nat}

/-- **A round of the absorb from a `GroupOk` group keeps the builder's nodes**: the climb from its written nodes
grows the builder (`climb_written`: on a whole level from node `0`, else the group's `climbHeight` levels, which
divide its first node and count), and the arrival changes only the counters. -/
theorem grows_round {fuel : Nat} {st : Builder} {L F n : Nat} (hG : GroupOk π N cut (fuel + 1) st L F n)
    (hN : st.numLeaves = N) (hl : st.lanes = 4) :
    Grows st (runAbsorb π 2 (.node (fuel + 1) L F n) st).1 := by
  obtain ⟨hok, -, -, ⟨k, rfl⟩, hal, hin, -⟩ := hG
  have hw : ∀ i, F ≤ i → i < F + 2 ^ k → st.Written L i := hok.1
  show Grows st (absorbStep π (absorbStep π (.node (fuel + 1) L F (2 ^ k)) st).2
    (absorbStep π (.node (fuel + 1) L F (2 ^ k)) st).1).1
  by_cases hwd : 2 ^ k = st.width L
  · simp only [absorbStep, hwd, ↓reduceIte]
    have hF : F = 0 := by
      have : F + 2 ^ k ≤ st.width L := by rw [Builder.width, hN]; exact hin
      omega
    subst hF
    rw [← hwd]
    exact (climb_written (π := π) (Nat.log2 (2 ^ k)) L 0 (2 ^ k) st (Nat.dvd_zero _) (by rw [Nat.log2_two_pow]) hw).1
  · simp only [absorbStep, hwd, ↓reduceIte]
    have hH : Nat.log2 (max (2 ^ k / st.lanes) 1) ≤ k := by
      rcases Complete.climbHeight_le (2 ^ k) with h | h
      · rw [hl]; exact h.trans (by rw [Nat.log2_two_pow])
      · exact absurd h (Nat.two_pow_pos k).ne'
    exact (climb_written _ L F _ st
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 hH) (Nat.dvd_of_mod_eq_zero hal)) (Nat.pow_dvd_pow 2 hH) hw).1

end

/-! ## The return address at `cXa` -/

section
variable [Host] {kq : Nat} {c : Complete.Call}

/-- **At `complete`'s `cXa` the return address is the entry's**: a byte of it is in no dirty range (the frame
below it), not the builder's buffers or the stack below the frame (`Out`, `Hx`: off the call's stack), and data
memory at the entry. -/
theorem ret_word (hp : Complete.PreC c) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : At2 kq c.m0 Complete.fsz c.Out c.Hx Complete.cXa P g s) :
    word s.data.dmem (rspOf c.m0) = word c.m0.dmem (rspOf c.m0) := by
  unfold word
  rw [loadInt_congr fun i hi => ?_]
  have hsr := ret_scratchRet hp hi
  obtain ⟨hS0, hS1⟩ := hp.stack_facts
  have hst := hp.stack
  have ha : (rspOf c.m0 + BitVec.ofNat 64 i).toNat = (rspOf c.m0).toNat + i := by
    have e : rspOf c.m0 + BitVec.ofNat 64 i =
        rspOf c.m0 - BitVec.ofNat 64 Complete.fsz + BitVec.ofNat 64 (Complete.fsz + i) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rw [e, hp.frame_toNat (by omega)]
    have : Complete.fsz ≤ (rspOf c.m0).toNat := by have := hp.stack; omega
    omega
  refine hA.frame _ fun h => ?_
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | hh | ho | hu
  · simp only [Complete.cXa, Complete.limF, List.mem_singleton] at hq
    subst hq
    have hreg : (Complete.cXa.regions g)[0]? = some (g 17, Complete.fsz + 8) := by
      rw [Cut.regions_get]; rfl
    have hb' : (b, sz) = (g 17, Complete.fsz + 8) :=
      Option.some.inj (hb.symm.trans hreg)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb'
    rw [hA.fixed.base_eq, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), ha] at h2
    simp only at h2
    omega
  · exact hp.x_off hh hsr
  · rcases hp.out_cases ho with h | h
    · omega
    · exact hp.x_off h hsr
  · have hm := hp.stackOk.2.2 (c.S + i) (by omega)
    have e : rspOf c.m0 - BitVec.ofNat 64 c.S + BitVec.ofNat 64 (c.S + i) = rspOf c.m0 + BitVec.ofNat 64 i := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rw [e] at hm
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at hm
    cases hm

end

/-! ## `absorb`'s weak continuation from the call made again -/

section
variable [Host] {ka : Nat} {m1 : MachineData} {σA : RtState} {S : Nat} {X : BitVec 64 → Prop}

/-- **`absorb`'s weak continuation from a call made again**: from a call of `complete` at `m` whose every return
lands at `absorb`'s `cC` on a weak return (`Absorb.BackW`), the same call at memory `M` that keeps `m`'s mapped
memory, `absorb`'s regions but the `OnceLock` (`Absorb.absorbProtW`) and the return address. -/
theorem backW_move {m : MachineData}
    (hK : ∀ s2 : MachineState, s2.pc = retOf m → rspOf s2.data = rspOf m + 8#64 →
      Absorb.BackW ka m1 σA S X m s2) {M : DataMem} (hk : Kept m.dmem M)
    (hprot : ∀ a, Absorb.absorbProtW m1 a → M.get? a = m.dmem.get? a)
    (hret : word M (rspOf m) = word m.dmem (rspOf m)) :
    ∀ s2 : MachineState, s2.pc = retOf { m with dmem := M } → rspOf s2.data = rspOf { m with dmem := M } + 8#64 →
      Absorb.BackW ka m1 σA S X { m with dmem := M } s2 := by
  intro s2 hpc hrsp ⟨⟨hsv, hkp⟩, hdf, hpr⟩
  have hr : retOf { m with dmem := M } = retOf m := by
    rw [retOf_eq_word, retOf_eq_word]
    exact congrArg _ hret
  exact hK s2 (hpc.trans hr) hrsp ⟨⟨hsv, fun q hq => hkp q (hk q hq)⟩, hdf,
    fun a ha => (hpr a ha).trans (hprot a ha)⟩

end

/-! ## The `lock xadd`, an atomic access to the unit's counter -/

section
variable [Host] {kq : Nat} {c : Complete.Call}

/-- **At `complete`'s `lock xadd` the counter is a unit's**: the counter's address (ghost `39`) is unit `g 40`'s of
level `g 24`, a unit the builder holds (`InUnits`), its levels' boxes at `uptr`. -/
theorem px_counter (hp : Complete.PreC c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 kq c.m0 Complete.fsz c.Out c.Hx Complete.cX c.PX g s) {uptr : Nat → BitVec 64} {N : Nat}
    (hN : c.N = N) (hups : ∀ j < c.ups.length, c.ups.getD j 0 = uptr j) :
    InUnits N (g 24).toNat (g 40).toNat ∧ g 39 = unitAddr uptr (g 24).toNat (g 40).toNat := by
  obtain ⟨⟨⟨-, -, fuel, stc, hG, h23, h24, -, -, -⟩, -, -, -, -, -, -, -, -⟩, -, -, hidx, h39⟩ := hA.p
  obtain ⟨h, hN', -, -, -⟩ := hp.shape
  have hlog : Nat.log2 c.N = h := by rw [hN', Nat.log2_two_pow]
  obtain ⟨hL, -, -, -, hHle⟩ := hp.group_bounds hG
  rw [hlog] at hL hHle
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlen, -, -⟩ := hp.b
  have hL' : (g 24).toNat < c.ups.length := by rw [hlen, hlog]; omega
  refine ⟨⟨by rw [← hN, hlog]; omega, ?_⟩, ?_⟩
  · have e : unitCount c.st (g 24).toNat = (N >>> (g 24).toNat + unitSize - 1) / unitSize := by
      rw [← hN]; rfl
    rw [← e]; exact hidx
  · rw [h39, hups _ hL']; rfl

/-- **The `lock xadd` is an atomic access to a word of `Lw`**: the counter's word (ghost `39`, `8` bytes). -/
theorem xadd_atomicAt (hpq : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq) {m0 : MachineData}
    {Out : BitVec 64 → Prop} {Hh : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 kq m0 Complete.fsz Out Hh Complete.cX P g s) {Lw : List (BitVec 64 × Nat)} (hm : (g 39, 8) ∈ Lw) :
    AtomicAt Host.exe Lw s := by
  obtain ⟨k', sz, o, e, h1, h2, h3, h4⟩ := xadd_atomic hpq hA
  exact ⟨k', _, sz, h1, h2, h3, (g 39, 8), hm, rfl, h4⟩

end

/-! ## The round on the model's configuration -/

section
variable {cx : Ctx}

/-- **Two of the run's steps of task `t` are the absorb's two steps alone** (`runAbsorb`), from its place. -/
theorem adv2 (hπ : cx.π = keccakF1600) {x : Conf} {t : Nat} {pc : AbsorbPc} (hx : x.2 t = pc) :
    (cx.advStep t (cx.advStep t x)).1 = (runAbsorb keccakF1600 2 pc x.1).1 ∧
      (cx.advStep t (cx.advStep t x)).2 t = (runAbsorb keccakF1600 2 pc x.1).2 := by
  simp [Ctx.advStep, upd, runAbsorb, hx, hπ]

/-- **A round from `fuel + 1` that ends at a group holds `fuel`**: the climb leaves the arrival `fuel`, which
keeps it on its unit's group. -/
theorem runAbsorb2_fuel {π : KeccakState → KeccakState} {fu L F n fuel L' F' n' : Nat} {st : Builder}
    (h : (runAbsorb π 2 (.node (fu + 1) L F n) st).2 = .node fuel L' F' n') : fuel = fu := by
  have e : runAbsorb π 2 (.node (fu + 1) L F n) st = absorbStep π (absorbStep π (.node (fu + 1) L F n) st).2
      (absorbStep π (.node (fu + 1) L F n) st).1 := rfl
  rw [e] at h
  by_cases hw : n = st.width L
  · simp [absorbStep, hw] at h
  · simp only [absorbStep, hw, ↓reduceIte] at h
    split at h
    · exact (AbsorbPc.node.inj h).1.symm
    · cases h

end

/-! ## `complete`'s writes, `absorb`'s regions and the call's precondition -/

section
variable [Host]

/-- **`complete`'s memory off its stack and the builder's buffers is the entry's** (`Fr`: its writes are its stack,
the slots of the nodes its state holds and the counters, all among them). -/
theorem fr_out {c : Complete.Call} (hp : Complete.PreC c) {stc : Builder} {d : MachineData} (hM : c.Mem stc d)
    (hF : c.Fr stc d) {a : BitVec 64} (hs : ¬ scratch c.m0 c.S a) (hX : ¬ c.X a) :
    d.dmem.get? a = c.m0.dmem.get? a := by
  obtain ⟨h, hN, -, -, -⟩ := hp.shape
  refine hF a fun hw => ?_
  rcases hw with hw | hw | ⟨j, hj, hin⟩
  · exact hs hw
  · refine hX ⟨(c.np, 32 * c.len), ?_, hp.slot_in hN hM.1 hw⟩
    simp [builderRegions]
  · refine hX ⟨(c.ups.getD j 0, 8 * unitCount c.st j), ?_, hin⟩
    simp only [builderRegions, List.tail_cons, Option.toList_none, List.append_nil, List.mem_cons,
      List.mem_map, List.mem_range]
    exact .inr (.inr ⟨j, hj, rfl⟩)

/-- **`absorb`'s regions are none of the builder's nodes and counters**: its frame is on its stack, which the
builder's regions are off (`xa_off`), the builder's own bytes are apart from its buffers (`xn_not_builder`), and
`memcpy`'s GOT slot is none of them (`xn_not_got`). -/
theorem prot_not_xn {rt : Runtime} {S lanes : Nat} {σ : RtState} {st : Builder} {np up : BitVec 64}
    {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
    {m : MachineData} (h : Absorb.AbsorbPreW rt S lanes σ st np up ups fp done first xs m) (hS : Absorb.fsz ≤ S)
    {a : BitVec 64} (ha : Absorb.absorbProt m a) : ¬ Absorb.Xn m st np up ups a := by
  rcases ha with ha | ha | ha
  · obtain ⟨i, hi, rfl⟩ : ∃ i < Absorb.fsz + 8, a = rspOf m - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 i :=
      ⟨_, ha, eq_add_of_inRange ha⟩
    exact fun hx => Absorb.xa_off h (Absorb.xn_xa (fp := fp) hx) (Absorb.frame_scratchRet h hS hi)
  · obtain ⟨i, hi, rfl⟩ : ∃ i < 328, a = reg m .rdi + BitVec.ofNat 64 i := ⟨_, ha, eq_add_of_inRange ha⟩
    exact Absorb.xn_not_builder h hi
  · obtain ⟨i, hi, rfl⟩ : ∃ i < 8, a = gotAddr "memcpy" + BitVec.ofNat 64 i := ⟨_, ha, eq_add_of_inRange ha⟩
    exact Absorb.xn_not_got h (by simp [runtimeSyms]) hi

/-- **The runtime's GOT slots stay** while their bytes do. -/
theorem gotSlots_same {σ : RtState} {d d' : DataMem} (h : GotSlots σ d)
    (hs : ∀ l ∈ runtimeSyms, ∀ i < 8, d'.get? (gotAddr l + BitVec.ofNat 64 i) = d.get? (gotAddr l + BitVec.ofNat 64 i)) :
    GotSlots σ d' :=
  ⟨fun l hl => ⟨wordAt_congr (fun i hi => (hs l hl i hi).symm) (h.1 l hl).1, (h.1 l hl).2⟩, h.2⟩

end

end

#guard_axioms adv2
#guard_axioms runAbsorb2_fuel
#guard_axioms fr_out
#guard_axioms prot_not_xn
#guard_axioms gotSlots_same
#guard_axioms px_counter
#guard_axioms xadd_atomicAt
#guard_axioms grows_round
#guard_axioms ret_word
#guard_axioms backW_move

end ProverAsm.Commit.X64.Keep
