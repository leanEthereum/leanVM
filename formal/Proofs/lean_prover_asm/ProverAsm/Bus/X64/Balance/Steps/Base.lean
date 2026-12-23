module

public import ProverAsm.Bus.X64.Balance.Edge
public import ProverAsm.Bus.X64.Balance.Forms.Reg
public import ProverAsm.Bus.X64.Balance.Shapes.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `prove_balance`'s part B: what every cut carries

Every cut `A` of part B (1584 to 3466) carries `BaseB A Q`: the direction flag clear, the stack arguments' ghosts
the start's (`ArgsG`), and, for a runtime state `σ` and the blocks `L` the function allocated that the cut's regions
lie in, the state's facts (`StateB`: the runtime at `σ`, the entry's data memory kept, the blocks `L`, the inputs as
at the entry), the cut's regions `RegOk` (region 0 the frame, 1 to 6 the entry's bytes, from 7 on within blocks of
`L`, `entryB`) and its own facts `Q`.

`edge_step`: a leaf that `leafOk A (.edge B 7)` checks is at `B` with `BaseB B Q'`, given, on the state after the
leaf with the same `σ` and `L`: `B`'s regions from 7 within blocks of `L` and apart unless both are read-only, its
aliases, its bounds and `Q'`.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

@[expose] public section

/-- The entry regions of part B's cuts: the result and the GOT slots. -/
def entryB : List Nat := [1, 2, 3, 4, 5, 6]

/-- A leaf's `limB` writes are `LimOk` with the entry regions `entryB`. -/
theorem limOk_of {A : Cut2} {lim : List (Nat × Nat × Nat)} (h : limB A lim = true) : LimOk A entryB lim = true := h

/-- A ghost below 31 that `σ` keeps. -/
theorem gOf_low [Kraken.Labels] {σ : List (Nat × Sym)} (h : keepsLow σ = true) (env : Env) {j : Nat} (hj : j < 31) :
    gOf σ env j = env.vars j := by
  have hj' := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simp only [beq_iff_eq] at hj'
  show (sv σ j).eval env = _
  rw [hj']
  rfl

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)

/-- **The state's facts**: the runtime at `σ`, the entry's data memory kept, the blocks `L` the function allocated,
the inputs as at the entry. -/
def StateB (σ : RtState) (L : List (BitVec 64 × Nat)) (d : MachineData) : Prop :=
  RtAt rt σ0 m0 σ d ∧ Kept m0.dmem d.dmem ∧ Blocks σ0 m0 σ d L ∧ InputsKept a m0 d.dmem

/-- **What every cut `A` of part B carries**: the direction flag clear, the stack arguments' ghosts, the state's
facts, `A`'s regions `RegOk` and its own facts `Q`, for a runtime state `σ` and blocks `L`. -/
def BaseB (A : Cut2) (Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ArgsG g m0 ∧ ∃ σ L, StateB rt σ0 m0 a σ L d ∧ RegOk σ0 S m0 A entryB g L ∧ Q σ L g d

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

omit [Host] in
/-- An edge leaf writes within its ranges `limOf`. -/
theorem leafOk_edge_within {A B : Cut2} {lf : Leaf} {p : Nat} {σo : Option (List (Nat × Sym))}
    {wo : Option (List Write)} (hok : leafOk A (.edge B p σo wo) lf = true) :
    writesWithin lf.S (limOf lf.S) = true := by
  unfold leafOk edgeB edgeOk2 at hok
  simp only [Bool.and_eq_true] at hok
  exact hok.1.1.2.1.1.1.1.1.2

omit [Host] in
/-- A call leaf writes within its ranges `limOf`. -/
theorem leafOk_call_within {A : Cut2} {c : CallB} {lf : Leaf} (hok : leafOk A (.callTo c) lf = true) :
    writesWithin lf.S (limOf lf.S) = true := by
  unfold leafOk callB callOk2 at hok
  simp only [Bool.and_eq_true] at hok
  exact hok.1.1.1.2.1.1.1.1.1.1.1.1.1.2

/-- **The state's facts across a leaf** that writes `LimOk` ranges. -/
theorem StateB.leaf {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st) {σ : RtState} {L : List (BitVec 64 × Nat)}
    (hreg : RegOk σ0 S m0 A entryB g L) (hs : StateB rt σ0 m0 a σ L st.data)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : LimOk A entryB lim = true) : StateB rt σ0 m0 a σ L st'.data := by
  obtain ⟨hrt, hk0, hB, hin⟩ := hs
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  exact ⟨leaf_rt h hS hA hreg hrt hB hm hw hl, hk0.trans hk,
    hB.step (fun b hb => hb) hk fun x hx i hi => ((hB.2 x hx).2.1.2.2 i hi).2,
    leaf_inputs h hS hA hreg hB hin hm hw hl⟩

omit [Host] in
/-- A region of `rsF` under ghosts that agree below 31. -/
theorem rsF_regions {g g' : Nat → BitVec 64} (hg : ∀ j < 31, g' j = g j) {r : Nat} (hr : r < 7) :
    (rsF[r]?).map (fun p => (g' p.1, p.2)) = (rsF[r]?).map (fun p => (g p.1, p.2)) := by
  rw [rsF_eq]
  interval_cases r <;> simp [hg _ (by decide : (17 : Nat) < 31), hg _ (by decide : (5 : Nat) < 31),
    hg _ (by decide : (18 : Nat) < 31), hg _ (by decide : (19 : Nat) < 31), hg _ (by decide : (20 : Nat) < 31),
    hg _ (by decide : (21 : Nat) < 31), hg _ (by decide : (22 : Nat) < 31)]

/-- **`B`'s regions are `RegOk`**: `rsF` under the ghosts below 31 of a cut `A` at which the run is (the frame, the
entry's bytes), then regions within blocks of `L`. -/
theorem regOkB_of (h : BalancePre rt S σ0 T pool wp cell sc a m0) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st) {extA : List (Nat × Nat)} (hrsA : A.rs = rsF ++ extA)
    (hlabA : A.labels = labsF) {B : Cut2} {g' : Nat → BitVec 64} (hg : ∀ j < 31, g' j = g j)
    {ext : List (Nat × Nat)} (hrs : B.rs = rsF ++ ext) {L : List (BitVec 64 × Nat)}
    (hblk : ∀ r b n, 7 ≤ r → (B.regions g')[r]? = some (b, n) →
      ∃ x ∈ L, x.1.toNat ≤ b.toNat ∧ b.toNat + n ≤ x.1.toNat + x.2) :
    RegOk σ0 S m0 B entryB g' L := by
  intro r b n hb
  rcases Nat.lt_or_ge r 7 with h7 | h7
  · have hl : r < rsF.length := by rw [rsF_eq]; exact h7
    have hbA : (A.regions g)[r]? = some (b, n) := by
      rw [Cut.regions_get, hrsA, List.getElem?_append_left hl, ← rsF_regions hg h7, ← List.getElem?_append_left hl,
        ← hrs, ← Cut.regions_get]
      exact hb
    rcases c0_reg h hA hrsA hlabA h7 hbA with h0 | ⟨h0, he⟩
    · exact .inl h0
    · exact .inr (.inl ⟨h0, by simp only [entryB, List.mem_cons, List.not_mem_nil]; omega, he⟩)
  · refine .inr (.inr ⟨by omega, fun hm => ?_, hblk r b n h7 hb⟩)
    simp only [entryB, List.mem_cons, List.not_mem_nil, or_false] at hm
    omega

omit [Host] in
/-- A byte of a range within a block is one of the block's. -/
theorem sub_addr {x : BitVec 64 × Nat} (hnw : NoWrap x.1 x.2) {b : BitVec 64} {n : Nat} (h1 : x.1.toNat ≤ b.toNat)
    (h2 : b.toNat + n ≤ x.1.toNat + x.2) {i : Nat} (hi : i < n) :
    b + BitVec.ofNat 64 i = x.1 + BitVec.ofNat 64 (b.toNat - x.1.toNat + i) ∧ b.toNat - x.1.toNat + i < x.2 := by
  unfold NoWrap at hnw
  refine ⟨BitVec.eq_of_toNat_eq ?_, by omega⟩
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A byte of a cut's region below 7** is data memory at the entry and none of the runtime's then. -/
theorem old_byte (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {B : Cut2} {g : Nat → BitVec 64}
    {L : List (BitVec 64 × Nat)} (hreg : RegOk σ0 S m0 B entryB g L) {r : Nat} (hr : r < 7) {b : BitVec 64}
    {n : Nat} (hb : (B.regions g)[r]? = some (b, n)) :
    ∀ i < n, (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 i) := by
  intro i hi
  rcases hreg r b n hb with ⟨rfl, rfl, rfl⟩ | ⟨-, -, he⟩ | ⟨h0, hE, -⟩
  · obtain ⟨hm, hn, -⟩ := frame_entry h hS hi
    exact ⟨hm, hn⟩
  · exact ⟨(he i hi).1, (he i hi).2.1⟩
  · exact absurd (by simp only [entryB, List.mem_cons, List.not_mem_nil, or_false]; omega) hE

/-- **A cut's regions from 7 on, new**: each born, nonempty, within a block of `L` (`RegOk`), apart from the
others unless both are read-only (`hap` for two of them). -/
theorem freshB (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {B : Cut2} {g : Nat → BitVec 64}
    {d : MachineData} {σ : RtState} {L : List (BitVec 64 × Nat)} (hreg : RegOk σ0 S m0 B entryB g L)
    (hB : Blocks σ0 m0 σ d L) (hpos : ∀ q ∈ B.rs, 0 < q.2) (hborn : ∀ r, 7 ≤ r → r < B.rs.length → r ∈ B.born)
    (hap : ∀ r r2 b n b2 n2, 7 ≤ r → 7 ≤ r2 → r ≠ r2 → (B.regions g)[r]? = some (b, n) →
      (B.regions g)[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2) :
    Fresh2 m0 d (Out σ0 S pool wp T sc a m0) B g 7 := by
  have hn_of : ∀ {r b n}, (B.regions g)[r]? = some (b, n) → 0 < n ∧ r < B.rs.length := fun {r b n} hb => by
    rw [Cut.regions_get] at hb
    obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hb
    simp only [Prod.mk.injEq] at he
    obtain ⟨hq', -⟩ := List.getElem?_eq_some_iff.mp hq
    exact ⟨he.2 ▸ hpos q (List.mem_of_getElem? hq), hq'⟩
  intro r hr b n hb
  have hn := hn_of hb
  obtain ⟨x, hx, h1, h2⟩ : ∃ x ∈ L, x.1.toNat ≤ b.toNat ∧ b.toNat + n ≤ x.1.toNat + x.2 := by
    rcases hreg r b n hb with ⟨h0, -⟩ | ⟨-, hE, -⟩ | ⟨-, -, hx⟩
    · omega
    · simp only [entryB, List.mem_cons, List.not_mem_nil, or_false] at hE
      omega
    · exact hx
  obtain ⟨-, ⟨hmap, hnw, hsrc⟩, -⟩ := hB.2 x hx
  have hnew : ∀ i < n, σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i) := fun i hi => by
    obtain ⟨he, hj⟩ := sub_addr hnw h1 h2 hi
    rw [he]
    exact (hsrc _ hj).1
  refine ⟨fun i hi => ?_, by unfold NoWrap at hnw ⊢; omega, fun r2 b2 n2 hne hb2 hro => ?_,
    fun hnb => absurd (hborn r hr hn.2) hnb, fun _ i hi => (hnew i hi).imp .inl Option.isNone_iff_eq_none.mp⟩
  · obtain ⟨he, hj⟩ := sub_addr hnw h1 h2 hi
    rw [he]
    exact hmap _ hj
  · rcases Nat.lt_or_ge r2 7 with h7 | h7
    · exact LayoutTables.apart_of_new hn.1 hnew (hn_of hb2).1 (old_byte h hS hreg h7 hb2)
    · exact hap r r2 b n b2 n2 hr h7 (Ne.symm hne) hb hb2 hro

/-- **The frame's slots `alignF` are 16-aligned**: the entry's RSP is `8` modulo `16`. -/
theorem alignF_ok (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72)) :
    ∀ q ∈ alignF, (q.1.eval env).toNat < q.2 := by
  obtain ⟨hS0, -⟩ := stack_facts h
  have h16 : (rspOf m0).toNat % 16 = 8 := h.2.1
  have hfz : fsz = 2464 := rfl
  have hlo := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  intro q hq
  simp only [alignF, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
  obtain ⟨o, ho, rfl⟩ := hq
  show (BinOp.apply .and .W64 (env.base 0 + BitVec.ofInt 64 (o : Int)) (BitVec.ofNat 64 15)).toNat < 1
  have ho' : o ≤ 1400 ∧ o % 16 = 8 := by
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [LayoutTables.and15_toNat, Env.base_eq h0, BitVec.ofInt_natCast, toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
  omega

/-- **An edge of part B**: a leaf that `leafOk A (.edge B 7)` checks, from `A` (its regions `rsF` then blocks') with
`BaseB A Q`, is at `B` (its regions `rsF` then blocks', born, nonempty) with `BaseB B Q'`, given, on the state after
the leaf with the same `σ` and `L`: `B`'s regions from 7 within blocks of `L` and apart unless both are read-only,
`B`'s aliases, its bounds past `alignF` and `Q'`. -/
theorem edge_step (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A B : Cut2}
    {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A Q) g st)
    {extA : List (Nat × Nat)} (hrsA : A.rs = rsF ++ extA) (hlabA : A.labels = labsF)
    {ext : List (Nat × Nat)} (hrs : B.rs = rsF ++ ext) (hpos : B.rs.all (0 < ·.2) = true)
    (hborn : (List.range' 7 (B.rs.length - 7)).all B.born.contains = true) {bx : List (Sym × Nat)}
    (hbd : B.bounds = alignF ++ bx) {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk A (.edge B 7 σo wo) lf = true) {st' : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st')
    (hB : ∀ σ L, StateB rt σ0 m0 a σ L st'.data → RegOk σ0 S m0 A entryB g L → Q σ L g st.data →
      (∀ r b n, 7 ≤ r → (B.regions (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)))[r]? = some (b, n) →
        ∃ x ∈ L, x.1.toNat ≤ b.toNat ∧ b.toNat + n ≤ x.1.toNat + x.2) ∧
      (∀ r r2 b n b2 n2, 7 ≤ r → 7 ≤ r2 → r ≠ r2 →
        (B.regions (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)))[r]? = some (b, n) →
        (B.regions (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)))[r2]? = some (b2, n2) →
        (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2) ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data) =
        (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ bx, (q.1.eval (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data)).toNat < q.2) ∧
      Q' σ L (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (BaseB rt S σ0 m0 a B Q')
      (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st' := by
  obtain ⟨hlim, hlow⟩ := leafOk_edge_low hok
  have hw := leafOk_edge_within hok
  obtain ⟨hdf, hargs, σ, L, hs, hreg, hq⟩ := hA.p
  have hm := hl.1
  have hs' := StateB.leaf h hS hA hreg hs hm hw (limOk_of hlim)
  have hg : ∀ j < 31, gOf (sigmaOf A B lf.S) (A.envAt k g st.data) j = g j := fun j hj => gOf_low hlow _ hj
  obtain ⟨hblk, hap, hal, hbd', hq'⟩ := hB σ L hs' hreg hq
  have hregB := regOkB_of h hA hrsA hlabA hg hrs hblk
  have h0 : (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data).regions[0]? =
      some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
    show (B.regions _)[0]? = _
    rw [Cut.regions_get, hrs, rsF_eq]
    simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, hg 17 (by decide), base17 hA]
  refine Balance.At2.edgeStep hA hok hl (freshB h hS hregB hs'.2.2.1 (fun q hq => by
      simpa using List.all_eq_true.mp hpos q hq)
    (fun r h7 hr => by
      have := List.all_eq_true.mp hborn r (List.mem_range'_1.mpr ⟨h7, by omega⟩)
      simpa using this) hap) hal
    (fun q hq => by
      rw [hbd] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact alignF_ok h hS h0 q hq
      · exact hbd' q hq)
    (fun _ h => .inl (h.elim (fun h => h) .inr)) ⟨hm.df.trans hdf, fun j hj => (hg _ (by omega)).trans (hargs j hj), σ, L, hs', hregB, hq'⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
