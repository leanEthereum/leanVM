module

public import ProverAsm.Commit.X64.Keep.SegRepin

/-!
# The sink call right after an arrival that fills its unit

`FillRun`: the boundary after a `lock xadd` that fills its unit, on the machine. The machine is at `complete`'s
`cXa` with only the direction flag known, as `DoneRun` holds it, and with what `repin` needs to make the call
again at the memory there: the ghosts the `lock xadd` left (`FillG`), the return address, the call's entry
`8` below `absorb`'s frame, its builder `absorb`'s. `FillRun.stable`: it survives a change of memory that keeps
mapped memory mapped and the call's stack, the builder but its `OnceLock` and `memcpy`'s GOT slot
(`SinkCodeSteps.stable`), as `DoneRun.stable`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW)
open ProverAsm.Keccak.X64 (HashManySpecIn)

@[expose] public section

/-- **The ghosts a `lock xadd` that filled its unit leaves** at `cXa`, of a tree of `N` leaves cut at `cut`
(`Complete.PA`'s ghost facts): `N` (ghost `42`), the unit's level (`24`, from the cut up, its low six bits
`32`), its size (`31`), the climbed group's first node (`33`) inside the level and its remainder by the unit
(`41`); the counter's old value (`44`) plus the arrival (`38`) the unit's size, below `2^64`. -/
def FillG (N cut : Nat) (g : Nat → BitVec 64) : Prop :=
  g 42 = BitVec.ofNat 64 N ∧ cut ≤ (g 24).toNat ∧ (g 24).toNat ≤ Nat.log2 N ∧
    (g 31).toNat = min unitNodes (N >>> (g 24).toNat) ∧ (g 32).toNat = (g 24).toNat ∧
    (g 33).toNat < N >>> (g 24).toNat ∧ (g 41).toNat = (g 33).toNat % (g 31).toNat ∧
    (g 44).toNat + (g 38).toNat < 2 ^ 64 ∧ (g 44).toNat + (g 38).toNat = (g 31).toNat

section
variable [Host] {rt : Runtime} {S N cut : Nat} {m : MachineData} {st : MachineState}

/-- **A sink call right after a `lock xadd` that filled its unit**, entered at `m`, of a tree of `N` leaves cut at
`cut`: after the closure's tail jump to `absorb` at `m1` (with `absorb`'s precondition there), `absorb`'s call of
`complete` from `C.m0` (`PreC`, `hash_many_from_state_uninit`'s confined contract), entered `8` below `absorb`'s
frame with `absorb`'s builder, whose weak returns land at `absorb`'s `cC` (`Absorb.BackW`); the machine at
`complete`'s `cXa` with only the direction flag known, the ghosts `FillG` and `Q`, the return address as at `C.m0`;
`absorb`'s regions but the builder's `OnceLock` as at `C.m0` and off `complete`'s stack, which with its return slot
is within the call's. -/
def FillRun (rt : Runtime) (S N cut : Nat) (Q : (Nat → BitVec 64) → Prop) (m : MachineData) (st : MachineState) :
    Prop :=
  ∃ (m1 : MachineData) (ka kq lanes : Nat) (σA : RtState) (st0 : Builder) (np up : BitVec 64)
    (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done0 : Nat → Bool) (first : Nat) (xs : List K)
    (C : Complete.Call) (Out : BitVec 64 → Prop) (Hc : (Nat → BitVec 64) → BitVec 64 → Prop)
    (g : Nat → BitVec 64),
    Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka ∧
    Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq ∧ Sink.Tail m m1 ∧
    AbsorbPreW rt S lanes σA st0 np up ups fp done0 first xs m1 ∧ Absorb.fsz ≤ S ∧ Complete.PreC C ∧
    HashManySpecIn C.S0 ∧
    (∀ s2 : MachineState, s2.pc = retOf C.m0 → rspOf s2.data = rspOf C.m0 + 8#64 →
      Absorb.BackW ka m1 σA S (Absorb.Xa m1 st0 np up ups fp) C.m0 s2) ∧
    At2 kq C.m0 Complete.fsz Out Hc Complete.cXa (fun _ d => d.df = false) g st ∧ FillG N cut g ∧ Q g ∧
    word st.data.dmem (rspOf C.m0) = g 16 ∧ rspOf C.m0 = rspOf m1 - BitVec.ofNat 64 Absorb.fsz ∧
    reg C.m0 .rdi = reg m1 .rdi ∧ C.S + Absorb.fsz ≤ S ∧
    (∀ a, Absorb.absorbProtW m1 a → st.data.dmem.get? a = C.m0.dmem.get? a ∧ ¬ scratch C.m0 C.S a) ∧
    (∀ q, scratchRet C.m0 C.S q → scratchRet m S q)

/-- The return address's bytes are on the call's stack. -/
theorem ret_scratchRet {C : Complete.Call} (hp : Complete.PreC C) {i : Nat} (hi : i < 8) :
    scratchRet C.m0 C.S (rspOf C.m0 + BitVec.ofNat 64 i) := by
  have e : rspOf C.m0 + BitVec.ofNat 64 i =
      rspOf C.m0 - BitVec.ofNat 64 Complete.fsz + BitVec.ofNat 64 (Complete.fsz + i) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [e]
  exact hp.frame_scratch (by omega)

/-- **`FillRun` survives a change of memory** that keeps mapped memory mapped and the call's stack, the builder
but its `OnceLock` and `memcpy`'s GOT slot (`SinkCodeSteps.stable`), as `DoneRun.stable`: `cXa` re-anchored on
the same entry (`At2.reanchorAt`), the return address on the call's stack. -/
theorem FillRun.stable {Q : (Nat → BitVec 64) → Prop} (h : FillRun rt S N cut Q m st) {M' : DataMem} (hk : Kept st.data.dmem M')
    (hstk : ∀ q, scratchRet m S q → M'.get? q = st.data.dmem.get? q)
    (hbld : ∀ q, InRange (word m.dmem (reg m .rdi)) 328 q → ¬ Absorb.OnceB (word m.dmem (reg m .rdi)) q →
      M'.get? q = st.data.dmem.get? q)
    (hgot : ∀ q, InRange (gotAddr "memcpy") 8 q → M'.get? q = st.data.dmem.get? q) :
    FillRun rt S N cut Q m ⟨{ st.data with dmem := M' }, st.pc⟩ := by
  obtain ⟨m1, ka, kq, lanes, σA, st0, np, up, ups, fp, done0, first, xs, C, Out, Hc, g, hpa, hpq, ht, hpre, hS,
    hp, hHM, hKw, hA, hG, hQ, hret, hrsp, hrdi, hSc, hprot, hsc⟩ := h
  have h17 : g 17 = rspOf C.m0 - BitVec.ofNat 64 Complete.fsz := hA.fixed.base_eq
  have hreg : ∀ r, (Complete.cXa.regions g)[r]? = (Complete.rs2[r]?).map fun p : Nat × Nat => (g p.1, p.2) :=
    Cut.regions_get _ _
  -- the frame of `complete`, return slot included, is the call's stack
  have hfr : ∀ q, InRange (g 17) (Complete.fsz + 8) q → M'.get? q = st.data.dmem.get? q := fun q hq => by
    obtain ⟨i, hi, rfl⟩ : ∃ i < Complete.fsz + 8, q = g 17 + BitVec.ofNat 64 i := ⟨_, hq, eq_add_of_inRange hq⟩
    refine hstk _ (hsc _ ?_)
    rw [h17]
    exact hp.frame_scratch hi
  have hA' := At2.reanchorAt hA cXa_memFree (dA := C.m0.dmem) (H' := fun _ _ => True)
    (P' := fun _ d => d.df = false)
    (Out' := fun a => ¬ (InRange (g 17) (Complete.fsz + 8) a ∨ InRange (g 5) 328 a)) hk (hA.kept.trans hk)
    (fun a ha => absurd (.inl trivial) ha) (fun w hw i hi => ?_) hA.fixed.ret.symm (fun r b n hb _ i hi => ?_)
    (fun r hr => by simp [Complete.cXa] at hr) hA.p
  · refine ⟨m1, ka, kq, lanes, σA, st0, np, up, ups, fp, done0, first, xs, C, _, _, g, hpa, hpq, ht, hpre, hS,
      hp, hHM, hKw, hA', hG, hQ, ?_, hrsp, hrdi, hSc, fun a ha => ⟨?_, (hprot a ha).2⟩, hsc⟩
    · rw [← hret]
      unfold word
      rw [loadInt_congr fun i hi => hstk _ (hsc _ (ret_scratchRet hp hi))]
    refine Eq.trans ?_ (hprot a ha).1
    rcases ha with ha | ⟨ha, ho⟩ | ha
    · obtain ⟨i, hi, rfl⟩ : ∃ i < Absorb.fsz + 8, a = rspOf m1 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 i :=
        ⟨_, ha, eq_add_of_inRange ha⟩
      refine hstk _ ?_
      have := Absorb.frame_scratchRet hpre hS hi
      unfold scratchRet at this ⊢
      rwa [← Sink.rspOf_tail ht]
    · rw [ht.2.2.1] at ha ho
      exact hbld a ha ho
    · exact hgot a ha
  · obtain ⟨hr, hn⟩ := cXa_words w hw
    rw [hr, Env.base_eq (env := Complete.cXa.envAt kq g st.data) (r := 0) (b := g 17) (n := Complete.fsz + 8)
      (by rw [show (Complete.cXa.envAt kq g st.data).regions = Complete.cXa.regions g from rfl, hreg]; rfl)]
    exact hfr _ (Runtime.inRange_add (by omega))
  · rw [hreg] at hb
    match r, hb with
    | 0, hb =>
      simp only [Complete.rs2, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact fun h => h (.inl (Runtime.inRange_add hi))
    | 1, hb =>
      simp only [Complete.rs2, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact fun h => h (.inr (Runtime.inRange_add hi))
    | r + 2, hb => simp [Complete.rs2] at hb

end

end

#guard_axioms FillRun.stable

end ProverAsm.Commit.X64.Keep
