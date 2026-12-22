module

public import ProverAsm.Bus.X64.Balance.Tuples
public import ProverAsm.Bus.X64.Balance.EntryStep

/-!
# `leaf::prove_balance`: the bytecode's tuples (46 to 75)

`public = stacked_bytecode.chunks_exact(len >> 4)`: after `malloc` (`c46`) the loop at 61 writes the 16 tuples
`(address, length)` of the bytecode's columns into the block, tuple `k` (ghost 37) the cut's region 7; the run
reaches `c75` with all 16 (`TuplesAt`), or a stop.

The block's bytes were the runtime's or not data memory at the entry (`NewBlk`); the start's regions (the frame,
the result, the GOT slots) were data memory and none of the runtime's (`start_facts`), so a tuple's 16 bytes are
apart from them (`start_apart`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

theorem rsF_eq : rsF = [(17, fsz + 72), (5, 120), (18, 8), (19, 8), (20, 8), (21, 8), (22, 8)] := by decide

theorem labsF_eq : labsF = [(gotLabel "malloc", 2), (gotLabel "free", 3), (gotLabel "memcpy", 4),
    (gotLabel "memset", 5), (gotLabel "syscall", 6)] := by decide

section
variable [Host] {k : Nat} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches}
  {m0 : MachineData} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A cut's first seven regions are the start's**, when its regions begin with `rsF` and its labels are
`labsF`: the frame's base is fixed, the result's is the entry's RDI, the GOT slots' their labels. -/
theorem regions_rsF (hA : At2 k m0 fsz (Out σ0 S pool wp T sc m0) H c P g st) {rest : List (Nat × Nat)}
    (hrs : c.rs = rsF ++ rest) (hl : c.labels = labsF) {r : Nat} (hr : r < 7) :
    (c.regions g)[r]? = (startRegions m0)[r]? := by
  have hlab : ∀ l j, labsF.lookup l = some j → (c.envAt k g st.data).base j = (Kraken.Labels.label! l).toBitVec :=
    fun l j h => hA.m.labels l j (by show c.labels.lookup l = _; rw [hl]; exact h)
  have hreg : ∀ j < 7, (c.regions g)[j]? = rsF[j]?.map fun p => (g p.1, p.2) := fun j hj => by
    rw [Cut.regions_get, hrs, List.getElem?_append_left (by rw [rsF_eq]; simp; omega)]
  have hbase : ∀ j < 7, ∀ q, rsF[j]? = some q → (c.envAt k g st.data).base j = g q.1 := fun j hj q hq => by
    show ((c.regions g)[j]?.map (·.1)).getD 0 = _
    rw [hreg j hj, hq]
    rfl
  rw [hreg r hr]
  rw [rsF_eq] at hbase ⊢
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  · show some (g 17, fsz + 72) = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72)
    rw [base17 hA]
  · show some (g 5, 120) = some (reg m0 .rdi, 120)
    rw [show g 5 = g Reg64.rdi.idx from rfl, hA.fixed.regs .rdi]
  · show some (g 18, 8) = _
    rw [show g 18 = _ from (hbase 2 (by decide) (18, 8) rfl).symm.trans (hlab (gotLabel "malloc") 2 rfl)]
    rfl
  · show some (g 19, 8) = _
    rw [show g 19 = _ from (hbase 3 (by decide) (19, 8) rfl).symm.trans (hlab (gotLabel "free") 3 rfl)]
    rfl
  · show some (g 20, 8) = _
    rw [show g 20 = _ from (hbase 4 (by decide) (20, 8) rfl).symm.trans (hlab (gotLabel "memcpy") 4 rfl)]
    rfl
  · show some (g 21, 8) = _
    rw [show g 21 = _ from (hbase 5 (by decide) (21, 8) rfl).symm.trans (hlab (gotLabel "memset") 5 rfl)]
    rfl
  · show some (g 22, 8) = _
    rw [show g 22 = _ from (hbase 6 (by decide) (22, 8) rfl).symm.trans (hlab (gotLabel "syscall") 6 rfl)]
    rfl

end


section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- The start's regions are nonempty. -/
theorem start_pos {x : BitVec 64 × Nat} (hx : x ∈ startRegions m0) : 0 < x.2 := by
  simp only [startRegions, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | rfl | ⟨l, -, rfl⟩ <;> simp

/-- **A block the runtime handed out is apart from the start's regions**: its bytes were the runtime's or not data
memory at the entry, theirs data memory and none of the runtime's. -/
theorem new_apart (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {σ1 : RtState} {d : MachineData}
    {b : BitVec 64} {n : Nat} (hb : NewBlk σ0 m0 σ1 d b n) (hn : 0 < n) {r : Nat} {b2 : BitVec 64} {n2 : Nat}
    (hr : (startRegions m0)[r]? = some (b2, n2)) : Apart b n b2 n2 := by
  have hx := (start_facts h hS).1 _ (List.mem_of_getElem? hr)
  have hn2 := start_pos (List.mem_of_getElem? hr)
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  rcases (hb.2.2 i hi).1 with ho | hu
  · rw [hj'] at ho
    exact hx.2.2 j hj (.inl ho)
  · rw [hj'] at hu
    have := hx.2.1 j hj
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

/-- **A new region 7 in a block the runtime handed out**, at a cut whose other regions are the start's. -/
theorem fresh_win (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {B : Cut2}
    {g' : Nat → BitVec 64} {d : MachineData} (hlen : B.rs.length = 8) (hborn : 7 ∈ B.born)
    (hregs : ∀ r < 7, (B.regions g')[r]? = (startRegions m0)[r]?) {σ1 : RtState} {b : BitVec 64} {n : Nat}
    (hb : (B.regions g')[7]? = some (b, n)) (hn : 0 < n) (hnb : NewBlk σ0 m0 σ1 d b n) :
    Fresh2 m0 d (Out σ0 S pool wp T sc m0) B g' 7 := by
  refine fresh2_new hlen hborn hb hnb.1 hnb.2.1 (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => ?_
  · have hr2 : r2 < 7 := by
      rcases Nat.lt_or_ge r2 8 with h8 | h8
      · omega
      · rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb2
        cases hb2
    rw [hregs r2 hr2] at hb2
    exact new_apart h hS hnb hn hb2
  · rcases (hnb.2.2 i hi).1 with ho | hu
    · exact .inl (.inl ho)
    · exact .inr (Option.isNone_iff_eq_none.mp hu)

end

end

end ProverAsm.Bus.X64.Balance
