module

public import ProverAsm.Commit.X64.Complete.Post
public import ProverAsm.Commit.X64.Arith
public import ProverAsm.Bus.X64.Kit

/-!
# `MerkleBuilder::complete`: the cuts' facts and the entry

The facts a cut carries, over the model's state `stc` in memory (`Mem`, `Fr`):

- `Group fuel stc L F n`: below the whole level, `complete` from `stc` with `fuel` is the call's result,
  safe (`CompleteOk`), with fuel enough (`Fuel`), on an aligned power-of-two group of a kept level; `P8`
  at the outer loop's head, `L`, `F`, `n` the ghosts 21, 22, 20;
- `Whole stc L n`: the whole level `L` of `n` written nodes, whose climb to the root is the call's result;
  `P2` at the whole level's climb.

At the entry (`entry_at`): the frame, the builder (read only). The outer memory `Out` is the stack below the
frame and the builder's buffers; the heap part `Hx` the builder's buffers too, where the `lock xadd` writes.
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverAsm.Bus.X64 (wfro_of)

set_option Elab.async false

@[expose] public section

namespace Call

variable (c : Call)

/-- The heap part of every cut: the builder's buffers. -/
abbrev Hx : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ a => c.X a

/-- **A group below the whole level**, `complete` from `stc` with `fuel` the call's result. -/
def Group (fuel : Nat) (stc : Builder) (L F n : Nat) : Prop :=
  complete keccakF1600 fuel stc L F n = c.target ∧ CompleteOk keccakF1600 fuel stc L F n ∧
    Fuel (Nat.log2 c.N) L n fuel ∧ c.cut ≤ L ∧ (∃ k, n = 2 ^ k) ∧ F % n = 0 ∧ F + n ≤ c.N >>> L ∧
    n ≠ c.N >>> L ∧ c.pin stc

/-- **The whole level `L`**, its `n` nodes written, their climb to the root the call's result. -/
def Whole (stc : Builder) (L n : Nat) : Prop :=
  stc.climb keccakF1600 L 0 n (Nat.log2 n) = c.target ∧ n = c.N >>> L ∧ c.cut ≤ L ∧ L ≤ Nat.log2 c.N ∧
    (∀ i < n, (stc.nodes L i).isSome) ∧ c.pin stc

/-- At the outer loop's head: `n`, `level`, `first` the ghosts 20, 21, 22, `N` the ghost 42. -/
def P8 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 42 = BitVec.ofNat 64 c.N ∧
    ∃ fuel stc, c.Mem stc d ∧ c.Fr stc d ∧ c.Group fuel stc (g 21).toNat (g 22).toNat (g 20).toNat

/-- At the whole level's climb: `n`, `level` the ghosts 20, 21, `N` the ghost 42. -/
def P2 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 42 = BitVec.ofNat 64 c.N ∧
    ∃ stc, c.Mem stc d ∧ c.Fr stc d ∧ c.Whole stc (g 21).toNat (g 20).toNat

/-- **A group's climb, `t` levels up**: the group `n`, `level`, `first` (ghosts 20, 21, 22) from `stc`, its
height `H` (ghost 23) and `level + H` (24); memory holds `stc` climbed `t ≤ H` levels. -/
def Core (g : Nat → BitVec 64) (d : MachineData) (t : Nat) : Prop :=
  d.df = false ∧ g 42 = BitVec.ofNat 64 c.N ∧
    ∃ fuel stc, c.Group fuel stc (g 21).toNat (g 22).toNat (g 20).toNat ∧
      (g 23).toNat = climbHeight 4 (g 20).toNat ∧ (g 24).toNat = (g 21).toNat + (g 23).toNat ∧
      t ≤ (g 23).toNat ∧ c.Mem (stc.climb keccakF1600 (g 21).toNat (g 22).toNat (g 20).toNat t) d ∧
      c.Fr (stc.climb keccakF1600 (g 21).toNat (g 22).toNat (g 20).toNat t) d

/-- A climb's loop `t` levels up from `n` nodes of `level`: the nodes' buffer (ghost 43), `(2N) >> cut` (25),
`2N` (30), the level (26) and its count (28). -/
def Loop (g : Nat → BitVec 64) (level n t : Nat) : Prop :=
  g 43 = c.np ∧ (g 25).toNat = (2 * c.N) >>> c.cut ∧ g 30 = BitVec.ofNat 64 (2 * c.N) ∧
    (g 26).toNat = level + t ∧ (g 28).toNat = n >>> t

/-- At the climb's loop head: `t` levels done, `g 29 > 0` left, the level's first node (27). -/
def P10 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t, c.Core g d t ∧ c.Loop g (g 21).toNat (g 20).toNat t ∧ (g 27).toNat = (g 22).toNat >>> t ∧
    t + (g 29).toNat = (g 23).toNat ∧ 0 < (g 29).toNat

/-- After a level of the climb: `t + 1` levels done, `g 29` not yet counted down. -/
def P10r (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t, c.Core g d (t + 1) ∧ c.Loop g (g 21).toNat (g 20).toNat (t + 1) ∧
    (g 27).toNat = (g 22).toNat >>> (t + 1) ∧ t + (g 29).toNat = (g 23).toNat ∧ 0 < (g 29).toNat

/-- After the climb. -/
def P12 (g : Nat → BitVec 64) (d : MachineData) : Prop := c.Core g d (g 23).toNat

/-- After the division: the unit (ghost 31), `level + H` (24, its low six bits 32), `first >> H` (33), its
quotient (40) and remainder (41) by the unit, the counters' outer box (34) and the level's entry (36). -/
def P15 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  c.P12 g d ∧ (g 31).toNat = min unitNodes (c.N >>> (g 24).toNat) ∧ (g 32).toNat = (g 24).toNat ∧
    (g 33).toNat = (g 22).toNat >>> (g 23).toNat ∧ (g 40).toNat = (g 33).toNat / (g 31).toNat ∧
    (g 41).toNat = (g 33).toNat % (g 31).toNat ∧ g 34 = c.up ∧ (g 35).toNat = 16 * (g 24).toNat ∧
    g 36 = off c.up (16 * (g 24).toNat)

/-- At the `lock xadd`: the level's counters (37), `n >> H` (38), the unit's counter (39), in bounds. -/
def PX (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  c.P15 g d ∧ g 37 = c.ups.getD (g 24).toNat 0 ∧ (g 38).toNat = (g 20).toNat >>> (g 23).toNat ∧
    (g 40).toNat < unitCount c.st (g 24).toNat ∧ g 39 = off (c.ups.getD (g 24).toNat 0) (8 * (g 40).toNat)

/-- The builder after the climb of `n` nodes of `L` from `F`, `H` levels, and an arrival of `m` at unit `u` of
`L'`. -/
def arriveSt (s0 : Builder) (L F n H L' u m : Nat) : Builder :=
  { s0.climb keccakF1600 L F n H with units := fun l w =>
      if l = L' ∧ w = u then (s0.climb keccakF1600 L F n H).units L' u + m
      else (s0.climb keccakF1600 L F n H).units l w }

/-- **Right after the `lock xadd`**: `PX`'s ghosts, the counter's old value (ghost 44) the climbed state's count,
and memory holding the climbed state with the arrival added (`arriveSt`). -/
def PXa (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 42 = BitVec.ofNat 64 c.N ∧
    (∃ fuel stc, c.Group fuel stc (g 21).toNat (g 22).toNat (g 20).toNat ∧
      (g 23).toNat = climbHeight 4 (g 20).toNat ∧ (g 24).toNat = (g 21).toNat + (g 23).toNat ∧
      (g 44).toNat = (stc.climb keccakF1600 (g 21).toNat (g 22).toNat (g 20).toNat (g 23).toNat).units
        (g 24).toNat (g 40).toNat ∧ (g 44).toNat + (g 38).toNat < 2 ^ 64 ∧
      c.Mem (arriveSt stc (g 21).toNat (g 22).toNat (g 20).toNat (g 23).toNat (g 24).toNat (g 40).toNat
        (g 38).toNat) d ∧
      c.Fr (arriveSt stc (g 21).toNat (g 22).toNat (g 20).toNat (g 23).toNat (g 24).toNat (g 40).toNat
        (g 38).toNat) d) ∧
    (g 31).toNat = min unitNodes (c.N >>> (g 24).toNat) ∧ (g 32).toNat = (g 24).toNat ∧
    (g 33).toNat = (g 22).toNat >>> (g 23).toNat ∧ (g 40).toNat = (g 33).toNat / (g 31).toNat ∧
    (g 41).toNat = (g 33).toNat % (g 31).toNat ∧ g 34 = c.up ∧ (g 35).toNat = 16 * (g 24).toNat ∧
    g 36 = off c.up (16 * (g 24).toNat) ∧ g 37 = c.ups.getD (g 24).toNat 0 ∧
    (g 38).toNat = (g 20).toNat >>> (g 23).toNat ∧ (g 40).toNat < unitCount c.st (g 24).toNat ∧
    g 39 = off (c.ups.getD (g 24).toNat 0) (8 * (g 40).toNat)

/-- **The whole level's climb, `t` levels up.** -/
def WCore (g : Nat → BitVec 64) (d : MachineData) (t : Nat) : Prop :=
  d.df = false ∧ g 42 = BitVec.ofNat 64 c.N ∧
    ∃ stc, c.Whole stc (g 21).toNat (g 20).toNat ∧ t ≤ Nat.log2 (g 20).toNat ∧
      c.Mem (stc.climb keccakF1600 (g 21).toNat 0 (g 20).toNat t) d ∧
      c.Fr (stc.climb keccakF1600 (g 21).toNat 0 (g 20).toNat t) d

/-- At the whole level's loop head. -/
def P5 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t, c.WCore g d t ∧ c.Loop g (g 21).toNat (g 20).toNat t ∧ t + (g 29).toNat = Nat.log2 (g 20).toNat ∧
    0 < (g 29).toNat

/-- After a level of the whole level's climb. -/
def P5r (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t, c.WCore g d (t + 1) ∧ c.Loop g (g 21).toNat (g 20).toNat (t + 1) ∧
    t + (g 29).toNat = Nat.log2 (g 20).toNat ∧ 0 < (g 29).toNat

end Call

/-- The ghosts the measure reads (`n`, `level`, `N`) kept. -/
abbrev Keep (g g' : Nat → BitVec 64) : Prop := g' 20 = g 20 ∧ g' 21 = g 21 ∧ g' 42 = g 42 ∧ g' 22 = g 22

section
variable [Host] {k : Nat} {c : Call}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 fsz []

theorem g0_17 {m0 : MachineData} : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 fsz := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_reg {m0 : MachineData} (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 fsz r

/-- The entry's regions. -/
theorem entry_regions {m0 d : MachineData} :
    (entry.envAt k (g0 m0) d).regions = [(rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8), (reg m0 .rdi, 328)] := by
  show [(g0 m0 17, fsz + 8), (g0 m0 5, 328)] = _
  rw [g0_17, show (5 : Nat) = Reg64.rdi.idx from rfl, g0_reg]

namespace PreC

variable (hp : PreC c)
include hp

theorem stack_facts : c.S ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hp.stackOk.1, hp.stackOk.2.1⟩

/-- A byte of the frame is a byte of the call's stack, below the return address or at it. -/
theorem frame_toNat {i : Nat} (hi : i < fsz + 8) :
    (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i).toNat = (rspOf c.m0).toNat - fsz + i := by
  obtain ⟨hS0, hS1⟩ := hp.stack_facts
  have := hp.stack
  rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]

/-- The builder's buffers are off the stack. -/
theorem x_off {a : BitVec 64} (ha : c.X a) :
    ¬InRange (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) a := by
  obtain ⟨r, hr, hin⟩ := ha
  have hr' : r ∈ c.rs := by
    have : (builderRegions c.p c.np c.up c.ups none c.st).tail ⊆ c.rs := by
      intro x hx
      rw [Call.rs_eq]
      simp only [builderRegions, List.tail_cons, Option.toList_none, List.append_nil] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))
    exact this hr
  obtain ⟨hnw, hap⟩ := hp.offRs r hr'
  intro hs
  obtain ⟨hS0, hS1⟩ := hp.stack_facts
  have hS : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat + (c.S + 8) ≤ 2 ^ 64 := by
    rw [toNat_sub_ofNat hS0]; omega
  exact not_inRange_of_apart' hap hnw hS hin hs

/-- The outer memory is the stack below the frame or the builder's buffers: not the frame, not the
builder. -/
theorem out_cases {a : BitVec 64} (h : c.Out a) :
    (a.toNat < (rspOf c.m0).toNat - fsz ∧ (rspOf c.m0).toNat - c.S ≤ a.toNat) ∨ c.X a := by
  obtain ⟨hS0, hS1⟩ := hp.stack_facts
  have := hp.stack
  refine h.imp (fun h => ?_) id
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at h
  omega

/-- A node slot of a state of the call is in the nodes' buffer, off the stack. -/
theorem slot_off {h : Nat} (hN : c.N = 2 ^ h) {stc : Builder} (hst : ∃ nodes units, stc = { c.st with nodes, units })
    {a : BitVec 64} (ha : NodeSlots c.np stc a) : ¬scratch c.m0 c.S a :=
  (hp.offStack (r := (c.np, 32 * c.len)) (by rw [Call.rs_eq]; simp)).2 a (hp.slot_in hN hst ha)

/-- A counter's byte is off the stack. -/
theorem ctr_off {a : BitVec 64} (ha : c.Ctr a) : ¬scratch c.m0 c.S a := by
  obtain ⟨j, hj, hin⟩ := ha
  exact (hp.offStack (r := (c.ups.getD j 0, 8 * unitCount c.st j)) (by
    rw [Call.rs_eq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))))).2 a hin

/-- `Mem` across writes to the stack. -/
theorem mem_tr {h : Nat} (hN : c.N = 2 ^ h) {stc : Builder} {d d' : MachineData} (hM : c.Mem stc d)
    (hs : ∀ a, ¬scratch c.m0 c.S a → d'.dmem.get? a = d.dmem.get? a) : c.Mem stc d' := by
  obtain ⟨hst, hNA, hUA⟩ := hM
  refine ⟨hst, fun j i v hc hj hi hv => fun t ht => ?_, fun j hj u hu => ⟨(hUA j hj u hu).1, fun t ht => ?_⟩⟩
  · rw [hs _ fun hsc => hp.slot_off hN hst ⟨j, i, ?_, ?_, ?_, ?_, ?_⟩ hsc]
    · exact hNA j i v hc hj hi hv t ht
    all_goals obtain ⟨nd, us, rfl⟩ := hst
    · exact hc
    · exact hj
    · exact hi
    · rw [hv]; rfl
    · exact inRange_add _ (by rwa [ProverAsm.Commit.X64.Finish.length_digestBytes] at ht)
  · rw [hs _ (hp.ctr_off (Call.ctr_byte hj hu (by simpa [NativeRustc.length_wordBytes] using ht)))]
    exact (hUA j hj u hu).2 t ht

omit [Host] hp in
/-- `Fr` across writes to the stack. -/
theorem fr_tr {stc : Builder} {d d' : MachineData} (hF : c.Fr stc d)
    (hs : ∀ a, ¬scratch c.m0 c.S a → d'.dmem.get? a = d.dmem.get? a) : c.Fr stc d' :=
  fun a ha => (hs a fun h => ha (.inl h)).trans (hF a ha)

/-- **The entry's memory holds the call's state.** -/
theorem mem0 : c.Mem c.st c.m0 ∧ c.Fr c.st c.m0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hnodes, -, -, -, hups, -⟩ := hp.b
  refine ⟨⟨⟨c.st.nodes, c.st.units, rfl⟩, fun j i v hc hj hi hv => hnodes j i v hc hj hi hv,
    fun j hj u hu => ?_⟩, fun a _ => rfl⟩
  have := (hups j hj).2.2 u hu
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-- The entry's regions: not wrapping, data memory, not outer memory, apart. -/
theorem entry_facts :
    let rs : List (BitVec 64 × Nat) := [(rspOf c.m0 - BitVec.ofNat 64 fsz, fsz + 8), (c.p, 328)]
    (∀ x ∈ rs, NoWrap x.1 x.2 ∧ Mapped c.m0.dmem x.1 x.2 ∧ ∀ i < x.2, ¬c.Out (x.1 + BitVec.ofNat 64 i)) ∧
      rs.Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  intro rs
  obtain ⟨hS0, hS1⟩ := hp.stack_facts
  have hst := hp.stack
  have hlo := toNat_sub_ofNat (x := rspOf c.m0) hS0
  have hf := toNat_sub_ofNat (x := rspOf c.m0) (n := fsz) (by omega)
  have hpr : (c.p, builderBytes) ∈ c.rs := by rw [Call.rs_eq]; simp
  obtain ⟨hnwp, happ⟩ := hp.offRs _ hpr
  unfold Apart at happ
  unfold NoWrap at hnwp
  rw [hlo] at happ
  simp only [builderBytes] at happ hnwp
  refine ⟨?_, ?_⟩
  · simp only [rs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by unfold NoWrap; rw [hf]; omega, fun i hi => ?_, fun i hi hout => ?_⟩,
      ⟨hnwp, hp.pmap, fun i hi hout => ?_⟩⟩
    · have := hp.stackOk.2.2 (c.S - fsz + i) (by omega)
      rwa [show rspOf c.m0 - BitVec.ofNat 64 c.S + BitVec.ofNat 64 (c.S - fsz + i) =
        rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo, hp.frame_toNat (by omega)]
          omega] at this
    · rcases hp.out_cases hout with h | h
      · rw [hp.frame_toNat hi] at h; omega
      · apply hp.x_off h
        rw [inRange_iff (by rw [hlo]; omega), hlo, hp.frame_toNat hi]
        omega
    · have hx : InRange c.p builderBytes (c.p + BitVec.ofNat 64 i) := inRange_add _ hi
      rcases hp.out_cases hout with h | ⟨r, hr, hin⟩
      · rw [toNat_add_ofNat _ _ (by omega)] at h; omega
      · -- the builder is apart from its buffers
        obtain ⟨hpnp, -, -, -⟩ := hp.pw'
        have hr' : r ∈ (c.np, 32 * c.len) :: (c.up, 16 * c.ups.length) :: c.rest := by
          simp only [builderRegions, List.tail_cons, Option.toList_none, List.append_nil] at hr
          rcases List.mem_cons.mp hr with rfl | hr
          · simp
          rcases List.mem_cons.mp hr with rfl | hr
          · simp
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hr))
        have hnr := (hp.offStack (r := r) (by rw [Call.rs_eq]; exact List.mem_cons_of_mem _ hr')).1
        exact not_inRange_of_apart' (hpnp r hr') (by unfold NoWrap; omega) hnr hx hin
  · simp only [rs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq, Apart,
      List.Pairwise.nil, and_true]
    rw [hf]
    have : fsz = 112 := rfl
    exact ⟨by omega, fun _ h => by simp at h⟩

/-- **The entry's environment is well formed.** -/
theorem entry_wf : (entry.envAt k (g0 c.m0) c.m0).WFRo := by
  obtain ⟨h1, h2⟩ := hp.entry_facts
  rw [← entry_regions (k := k) (d := c.m0)] at h1 h2
  exact wfro_of (fun x hx => (h1 x hx).1) (fun x hx => (h1 x hx).2.1) h2

/-- **At the entry.** -/
theorem entry_at : At2 k c.m0 fsz c.Out c.Hx entry (fun _ d => d.df = false) (g0 c.m0) ⟨c.m0, Host.addrOf k⟩ :=
  At2.entry2 hp.entry_wf (fun _ hw => by cases hw)
    (fun r b n hr i hi => by
      obtain ⟨h1, -⟩ := hp.entry_facts
      have hr' : (entry.envAt k (g0 c.m0) c.m0).regions[r]? = some (b, n) := hr
      rw [entry_regions] at hr'
      exact (h1 _ (List.mem_of_getElem? hr')).2.2 i hi) hp.df

/-- **A walk that writes only the frame below the return address** changes no byte off the stack. -/
theorem frame_leaf {c' : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx c' P g st) (h0 : c'.rs[0]? = some (17, fsz + 8))
    {Sy : SState} {d' : MachineData} (hm : Match (c'.envAt k g st.data) Sy d') (hw : writesWithin Sy limF = true)
    (a : BitVec 64) (ha : ¬scratch c.m0 c.S a) : d'.dmem.get? a = st.data.dmem.get? a := by
  refine hm.sameOutside_within hA.wf hw a fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ha ?_
  simp only [limF, List.mem_singleton] at hq
  subst hq
  have hb' : (c'.regions g)[0]? = some (b, sz) := hb
  rw [Cut.regions_get, h0] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  obtain ⟨hS0, hS1⟩ := hp.stack_facts
  have := hp.stack
  rw [h17, toNat_sub_ofNat (by omega)] at h1 h2
  unfold scratch
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  simp only at h1 h2
  omega

end PreC

end

end

end ProverAsm.Commit.X64.Complete
