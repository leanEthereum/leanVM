module

public import ProverAsm.Bus.X64.Balance.Forms.Step
public import ProverAsm.Bus.X64.Balance.Forms.Keep
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Commit.X64.Absorb.Div

/-!
# `prove_balance`'s forms: the null test of a side's forms' block

From `cM s` (`PM s`), the leaf past `malloc`'s null test (RAX, ghost 201, nonzero, `nz_of_test`) reaches the
block's cut with `PB s` (`null_step`): the block (ghost `78 + s`) the current side's one block, the leaf writing
nothing. The block is the cut's new region 8 (`fresh_blk`): data memory, not wrapping, apart from the inherited
regions, which are the frame's or the entry's bytes (`reg_entry`).
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverAsm.Commit.X64.Absorb (and_self_apply eq_apply)

@[expose] public section

/-- **A test's fall-through**: `test %r, %r` then `je` not taken, the register (ghost `j`) nonzero. -/
theorem nz_of_test [Kraken.Labels] {env : Env} {j : Nat}
    (hc : CondsOk env [(SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0), false)]) :
    env.vars j ≠ 0 := fun h0 => by
  have h1 := hc.1
  simp only [SBool.eval, Sym.eval, and_self_apply, eq_apply, h0] at h1
  simp at h1

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **A region of the frame or the entry's**: its bytes data memory at the entry, none of the runtime's then. -/
theorem reg_entry (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A : Cut2} {g : Nat → BitVec 64}
    {L : List (BitVec 64 × Nat)} (hreg : RegOk σ0 S m0 A entryRs g L) {r : Nat} (hr8 : r < 8) {b : BitVec 64}
    {n : Nat} (hb : (A.regions g)[r]? = some (b, n)) :
    ∀ i < n, (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 i) := by
  intro i hi
  rcases hreg r b n hb with ⟨rfl, rfl, rfl⟩ | ⟨-, -, he⟩ | ⟨h0, hE, -⟩
  · obtain ⟨hm, hn, -⟩ := frame_entry h hS hi
    exact ⟨hm, hn⟩
  · exact ⟨(he i hi).1, (he i hi).2.1⟩
  · exact absurd (by simp only [entryRs, List.mem_cons, List.not_mem_nil, or_false]; omega) hE

/-- **A new block as region 8**, the only new one of `B` (nine regions, the others inherited from `A`'s, the frame's
or the entry's): the block's bytes the runtime's at the entry or not data memory then. -/
theorem fresh_blk (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A B : Cut2}
    {g g' : Nat → BitVec 64} {d d' : MachineData} {ret : BitVec 64} {σv : List (Nat × Sym)}
    (hv : GOk σv [] (A.env g d ret) g') (hinh : inherits σv [] A.toCut B.toCut 8 = true)
    {L : List (BitVec 64 × Nat)} (hreg : RegOk σ0 S m0 A entryRs g L) (hAlen : A.rs.length ≤ 8)
    (hlen : B.rs.length = 9) (hborn : 8 ∈ B.born) (hpos : ∀ x ∈ B.rs, 0 < x.2) {b : BitVec 64} {n : Nat}
    (hn : 0 < n) (hb : (B.regions g')[8]? = some (b, n)) (hmap : Mapped d'.dmem b n) (hnw : NoWrap b n)
    (hnew : ∀ i < n, σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i)) :
    Fresh2 m0 d' (Out σ0 S pool wp T sc a m0) B g' 8 := by
  refine fresh2_new hlen hborn hb hmap hnw (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => ?_
  · have hr2 : r2 < 8 := by have := regions_lt hb2; omega
    obtain ⟨r', nA, -, hA, hle⟩ := inherited hv hinh hr2 hb2
    have hn2 : 0 < n2 := by
      rw [Cut.regions_get] at hb2
      obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp hb2
      have := hpos x (List.mem_of_getElem? hx)
      simp only [Prod.mk.injEq] at hxe
      omega
    have hr' : r' < 8 := by have := regions_lt hA; omega
    exact LayoutTables.apart_of_new hn hnew hn2 fun i hi => reg_entry h hS hreg hr' hA i (by omega)
  · rcases hnew i hi with h1 | h1
    · exact .inl (.inl h1)
    · exact .inr (Option.isNone_iff_eq_none.mp h1)

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {X : XFacts}

/-- **The null test's fall-through** from `cM s` to the block's cut `B` (new regions from `p` on, given `Fresh2`),
the block (ghost `78 + s`) RAX's (ghost 201): `PB s`. -/
theorem null_step (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat} {B : Cut2}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cM s) (PM rt S σ0 m0 a X s) g st)
    (hreg : ∀ L, RegOk σ0 S m0 (cM s) entryRs g L) {Sy : SState}
    (hm : Match ((cM s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) (hnz : g 201 ≠ 0)
    {p : Nat} (hok : edgeChk [(78 + s, .var 201)] (cM s) B p Sy [] = true)
    (hfr : ∀ σ, NewBlk σ0 m0 σ st'.data (g 201) 432 → InputsKept a m0 st'.data.dmem →
      Fresh2 m0 st'.data (Out σ0 S pool wp T sc a m0) B (gOf [(78 + s, .var 201)] ((cM s).envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf [(78 + s, .var 201)] ((cM s).envAt k g st.data)) st'.data) =
      (B.envAt k (gOf [(78 + s, .var 201)] ((cM s).envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : B.bounds = []) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (PB rt S σ0 m0 a X s)
      (gOf [(78 + s, .var 201)] ((cM s).envAt k g st.data)) st' := by
  simp only [edgeChk, Bool.and_eq_true] at hok
  obtain ⟨⟨he2, hcov⟩, hl⟩ := hok
  have hw : writesWithin Sy [] = true := by
    have he := he2
    unfold edgeOk2 at he
    simp only [Bool.and_eq_true] at he
    exact he.1.1.2
  obtain ⟨hdf, hargs, σ, Lc, Lo, hs, hside, hLc, hal16⟩ := hA.p
  have hgot : got (g 201) 432 = [(g 201, 432)] := by unfold got; simp only [ite_eq_right_iff]; exact fun h => absurd h hnz
  have hg78 : gOf [(78 + s, .var 201)] ((cM s).envAt k g st.data) (78 + s) = g 201 := by
    unfold gOf sv
    simp only [List.lookup, beq_self_eq_true, Option.getD_some]
    rfl
  have hgx := gOf_x (σ := [(78 + s, .var 201)])
    (fun q hq => .inl (by rw [List.mem_singleton.mp hq]; exact Nat.le_add_right _ _)) ((cM s).envAt k g st.data)
  have hgs : ∀ s' < s, gOf [(78 + s, .var 201)] ((cM s).envAt k g st.data) (78 + s') = g (78 + s') :=
    fun s' hs' => sv_eval_of (fun q hq he => by
      rw [List.mem_singleton.mp hq] at he
      simp only at he
      omega) _
  have hso := hm.sameOutside_within hA.wf hw
  have hag : ∀ q, st'.data.dmem.get? q = st.data.dmem.get? q := fun q => hso q fun ⟨_, hq, _⟩ => by cases hq
  have hs' := StateOk.leaf h hS hA (hreg _) hs hm hw (lim := []) rfl hgx
  have hB := hs.2.2.2.1
  rw [hLc, hgot] at hB hs'
  have hmem : (g 201, 432) ∈ [(g 201, 432)] ++ Lo := List.mem_append_left _ List.mem_cons_self
  refine hA.next hm hpc he2 (hfr σ (hs'.2.2.2.1.2 _ hmem).2.1 hs'.2.2.2.2) hal (fun q hq => by rw [hbd] at hq; cases hq)
    (fun x hx => cov_blk (fun _ _ => rfl) (hreg _) (fun q hq => (blk_byte hB hq).1) hcov x hx)
    ⟨hm.df.trans hdf, ArgsG.keepX hargs hgx, σ, [(gOf [(78 + s, .var 201)] ((cM s).envAt k g st.data) (78 + s), 432)], Lo,
      by rw [hg78]; exact hs', hside.keep (fun x hx => (hB.2 x (List.mem_append_right _ hx)).2.1.2.1)
        (fun q _ => hag q) hgs, rfl, by rw [hg78]; exact hal16⟩

end

end

end ProverAsm.Bus.X64.Balance.Forms
