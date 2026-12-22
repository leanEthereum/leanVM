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

/-! ## The facts -/

/-- Tuple `j` of the bytecode (its words at `bc`, a column's `n`) at `p`: the column's address and length. -/
def TupleAt (d : DataMem) (p bc : BitVec 64) (n j : Nat) : Prop :=
  UsizeAt d (p + BitVec.ofNat 64 (16 * j)) (bc + BitVec.ofNat 64 (8 * n * j)).toNat ∧
    UsizeAt d (p + BitVec.ofNat 64 (16 * j + 8)) n

/-- The tuples' block (ghost 33): the runtime at some `σ1` with the block the one new live block, 256 bytes,
16-aligned; the arguments' ghosts the start's; the direction flag clear. -/
def BlkP [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ ArgsG g m0 ∧ g 33 ≠ 0 ∧ (g 33).toNat % 16 = 0 ∧ ∃ σ1, RtAt rt σ0 m0 σ1 d ∧
    σ1.live = (g 33, 256) :: σ0.live ∧ NewBlk σ0 m0 σ1 d (g 33) 256

/-- **At the loop's head (61) before tuple `k`**, a column `n` words: the tuple's region at `16 k` in the block,
`16 - k` columns left (ghost 38), the column's address (39) and bytes (41); the tuples before it in place. -/
def P61 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (n k : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  BlkP rt σ0 m0 g d ∧ (g 27).toNat = n * 16 ∧ k < 16 ∧ g 34 = g 33 + BitVec.ofNat 64 (16 * k) ∧
    g 37 = BitVec.ofNat 64 k ∧ (g 38).toNat = (16 - k) * n ∧ g 39 = g 26 + BitVec.ofNat 64 (8 * n * k) ∧
    g 41 = BitVec.ofNat 64 (8 * n) ∧ ∀ j < k, TupleAt d.dmem (g 33) (g 26) n j

/-- **Before `layout` (75)**: the 16 tuples in the block. -/
def P75 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (n : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  BlkP rt σ0 m0 g d ∧ (g 27).toNat = n * 16 ∧ ∀ j < 16, TupleAt d.dmem (g 33) (g 26) n j

/-- `n ≤ x` as the walks test it (`jbe`). -/
theorem le_cond [Kraken.Labels] (env : Env) (a b : Sym) :
    ((SBool.cmp .ult .W64 a b).or (.cmp .eq .W64 a b)).eval env =
      decide ((a.eval env).toNat ≤ (b.eval env).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low]
  by_cases h : (a.eval env).toNat ≤ (b.eval env).toNat
  · rw [decide_eq_true h]
    rcases Nat.lt_or_eq_of_le h with h | h
    · simp [BitVec.ult, h]
    · simp [BitVec.toNat_inj.mp h]
  · rw [decide_eq_false h]
    have h1 : ¬(a.eval env).toNat < (b.eval env).toNat := by omega
    have h2 : a.eval env ≠ b.eval env := fun he => h (by rw [he])
    simp [BitVec.ult, h1, h2]

/-- An offset into a block that does not wrap. -/
theorem blk_toNat {b : BitVec 64} {n m : Nat} (hnw : NoWrap b n) (hm : m < n) :
    (b + BitVec.ofNat 64 m).toNat = b.toNat + m := toNat_add_ofNat _ _ (by unfold NoWrap at hnw; omega)

/-- Not in a range of `lim` but `p`'s, or in `p`'s. -/
theorem inLim_split {env : Env} {l : List (Nat × Nat × Nat)} {a : BitVec 64} (h : InLim env l a) (p : Nat) :
    InLim env (l.filter (·.1 != p)) a ∨ ∃ q ∈ l, q.1 = p ∧ ∃ b sz, env.regions[p]? = some (b, sz) ∧
      b.toNat + q.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + q.2.2 := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  by_cases hp : q.1 = p
  · exact .inr ⟨q, hq, hp, b, sz, hp ▸ hb, h1, h2⟩
  · exact .inl ⟨q, List.mem_filter.mpr ⟨hq, by simpa using hp⟩, b, sz, hb, h1, h2⟩

/-- The ghosts an edge's `σ` leaves unbound keep their values. -/
theorem gOf_none [Kraken.Labels] {σ : List (Nat × Sym)} {c : Cut} {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} {j : Nat} (h : σ.lookup j = none) : gOf σ (c.env g d ret) j = g j := by
  show ((σ.lookup j).getD (.var j)).eval _ = _
  rw [h]
  rfl

section
variable [Host] {k : Nat} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches}
  {m0 : MachineData} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A cut after an edge from `A` keeps the start's regions** when `σ` leaves their ghosts unbound. -/
theorem regions_keep (hA : At2 k m0 fsz (Out σ0 S pool wp T sc m0) H A P g st) {restA restB : List (Nat × Nat)}
    (hrsA : A.rs = rsF ++ restA) (hl : A.labels = labsF) {B : Cut2} (hrsB : B.rs = rsF ++ restB)
    {σ : List (Nat × Sym)} (hσ : ∀ j ∈ [17, 5, 18, 19, 20, 21, 22], σ.lookup j = none) {d : MachineData}
    {r : Nat} (hr : r < 7) :
    (B.regions (gOf σ (A.envAt k g d)))[r]? = (startRegions m0)[r]? := by
  rw [← regions_rsF hA hrsA hl hr, Cut.regions_get, Cut.regions_get, hrsA, hrsB,
    List.getElem?_append_left (by rw [rsF_eq]; simp; omega), List.getElem?_append_left (by rw [rsF_eq]; simp; omega)]
  rw [rsF_eq]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  all_goals
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
    rw [show gOf σ (A.envAt k g d) _ = _ from gOf_none (hσ _ (by decide))]

end

/-- A byte of the block from `16 k` on, for 16 bytes: the heap's. -/
theorem tuple_hp {σ0 σ1 : RtState} {m0 d : MachineData} {b : BitVec 64} (hnb : NewBlk σ0 m0 σ1 d b 256) {kk : Nat}
    (hk : kk < 16) {g' : Nat → BitVec 64} {a : BitVec 64} (h1 : (b + BitVec.ofNat 64 (16 * kk)).toNat ≤ a.toNat)
    (h2 : a.toNat < (b + BitVec.ofNat 64 (16 * kk)).toNat + 16) : Hp σ0 m0 g' a := by
  rw [blk_toNat hnb.2.1 (by omega)] at h1 h2
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := 256) (by omega) (by omega)
  exact (hnb.2.2 i hi).1

/-- `x >> 4` of `16 n`. -/
theorem shr_n {x : BitVec 64} {n : Nat} (h : x.toNat = n * 16) :
    BinOp.apply .shr .W64 x (BitVec.ofNat 64 4) = BitVec.ofNat 64 n := by
  rw [shr4_apply, h, Nat.mul_div_cancel _ (by decide)]

/-- `8 n` as the walks compute it. -/
theorem mul8_n {n : Nat} (hn : n * 16 < 2 ^ 64) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * n) := by
  have : BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8) = BitVec.ofNat 64 n * BitVec.ofNat 64 8 := by
    simp [BinOp.apply, low, ext]
  rw [this]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mul_comm]

/-- The next column's address. -/
theorem col_next (c : BitVec 64) (n kk : Nat) :
    BitVec.ofNat 64 (8 * n) + (c + BitVec.ofNat 64 (8 * n * kk)) = c + BitVec.ofNat 64 (8 * n * (kk + 1)) := by
  rw [Nat.mul_succ, BitVec.ofNat_add]
  ac_rfl

/-- The next tuple's region. -/
theorem tup_next (b : BitVec 64) (kk : Nat) :
    b + BitVec.ofNat 64 (16 * kk) + BitVec.ofInt 64 24 - BitVec.ofNat 64 8 = b + BitVec.ofNat 64 (16 * (kk + 1)) := by
  rw [Nat.mul_succ, BitVec.ofNat_add, show BitVec.ofInt 64 24 = BitVec.ofNat 64 16 + BitVec.ofNat 64 8 from rfl,
    ← BitVec.add_assoc, BitVec.add_sub_cancel, BitVec.add_assoc]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

omit [Host] in
theorem c61_r7 (g : Nat → BitVec 64) : (c61.regions g)[7]? = some (g 34, 16) := by
  rw [Cut.regions_get]; rfl

/-- **The loop's body's writes**: the frame below the return address and tuple `kk`'s 16 bytes. A byte of the block
outside the tuple is not among them; the runtime is as before; tuple `kk` is the column's, the earlier ones kept. -/
theorem body_leaf (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {n kk : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc m0) (Hp σ0 m0) c61 (P61 rt σ0 m0 n kk) g st) {Sy : SState}
    {st' : MachineState} (hm : Match (c61.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy limT = true)
    (hwr : ∀ t < 8, findWrite 7 t Sy.mem = some (.var 39, t) ∧
      findWrite 7 (8 + t) Sy.mem = some (.bin .shr .W64 (.var 27) (.lit 4), t)) {σ1 : RtState}
    (hrt : RtAt rt σ0 m0 σ1 st.data) (hlive : σ1.live = (g 33, 256) :: σ0.live)
    (hnb : NewBlk σ0 m0 σ1 st.data (g 33) 256) :
    RtAt rt σ0 m0 σ1 st'.data ∧ NewBlk σ0 m0 σ1 st'.data (g 33) 256 ∧
      ∀ j < kk + 1, TupleAt st'.data.dmem (g 33) (g 26) n j := by
  obtain ⟨-, h27, hk, h34, -, -, h39, -, htup⟩ := hA.p
  have hnw := hnb.2.1
  have h0 : (c61.regions g)[0]? = (startRegions m0)[0]? := regions_rsF hA rfl rfl (by decide)
  have hap : Apart (g 33) 256 (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 72) := new_apart h hS hnb (by decide) (r := 0) rfl
  have hk' : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hsame := hm.sameOutside_within hA.wf hw
  -- a write is the frame's or the tuple's
  have hcases : ∀ p, (∃ q ∈ limT, ∃ b sz, (c61.envAt k g st.data).regions[q.1]? = some (b, sz) ∧
      b.toNat + q.2.1 ≤ p.toNat ∧ p.toNat < b.toNat + q.2.2) →
      InLim (c61.envAt k g st.data) [(0, 0, fsz)] p ∨ ∃ m < 256, p = g 33 + BitVec.ofNat 64 m ∧
        16 * kk ≤ m ∧ m < 16 * kk + 16 := by
    intro p ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [limT, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩
    · have hb' : b = g 34 := by
        have := c61_r7 g
        rw [show (c61.envAt k g st.data).regions = c61.regions g from rfl, this] at hb
        cases hb; rfl
      subst hb'
      simp only at h1 h2
      rw [h34, blk_toNat hnw (by omega)] at h1 h2
      obtain ⟨m, hm', rfl⟩ := addr_of_range (b := g 33) (a := p) (n := 256) (by omega) (by omega)
      rw [blk_toNat hnw hm'] at h1 h2
      exact .inr ⟨m, hm', rfl, by omega, by omega⟩
  -- a byte of the block outside the tuple is kept
  have hkeep : ∀ m < 256, (m < 16 * kk ∨ 16 * kk + 16 ≤ m) →
      st'.data.dmem.get? (g 33 + BitVec.ofNat 64 m) = st.data.dmem.get? (g 33 + BitVec.ofNat 64 m) := by
    intro m hm' hout
    refine (hsame (g 33 + BitVec.ofNat 64 m) fun hl => ?_)
    rcases hcases _ hl with ⟨q, hq, b, sz, hb, h1, h2⟩ | ⟨m', hm'', he, h1, h2⟩
    · simp only [List.mem_singleton] at hq
      subst hq
      rw [show (c61.envAt k g st.data).regions = c61.regions g from rfl, h0] at hb
      simp only [startRegions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      rw [blk_toNat hnw hm'] at h1 h2
      unfold Apart at hap
      omega
    · have := congrArg BitVec.toNat he
      rw [blk_toNat hnw hm', blk_toNat hnw hm''] at this
      omega
  refine ⟨hrt.frame hsame hk' (fun p hp => ?_) (fun l hl i hi hp => ?_), hnb.kept hk', fun j hj => ?_⟩
  · rcases hcases p hp with hp | ⟨m, hm', rfl, -, -⟩
    · obtain ⟨-, hm0, hn0⟩ := frame_lim h hS hA rfl hp
      exact entry_not_own hrt hm0 hn0
    · exact (hnb.2.2 m hm').2
  · rcases hcases _ hp with hp | ⟨m, hm', he, -, -⟩
    · exact (pre_rt h).2.2.2.2.2 l hl i hi (frame_lim h hS hA rfl hp).1
    · refine hrt.2.1.2.2.1 (g 33, 256) (by rw [hlive]; exact List.mem_cons_self) l hl i hi ?_
      unfold InRange
      rw [he, add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
      exact hm'
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hjk
    · obtain ⟨t1, t2⟩ := htup j hj
      refine ⟨UsizeAt.of_eq t1 fun i hi => ?_, UsizeAt.of_eq t2 fun i hi => ?_⟩
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hkeep _ (by omega) (.inl (by omega))
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hkeep _ (by omega) (.inl (by omega))
    · rw [hjk]
      have hr7 : (c61.envAt k g st.data).regions[7]? = some (g 34, 16) := c61_r7 g
      have w0 := word_at hm hr7 (off := 0) (by decide) fun t ht => by rw [Nat.zero_add]; exact (hwr t ht).1
      have w8 := word_at hm hr7 (off := 8) (by decide) fun t ht => (hwr t ht).2
      refine ⟨?_, ?_⟩
      · have := usizeAt_of_bytes (d := st'.data.dmem) (a := g 33 + BitVec.ofNat 64 (16 * kk))
          (x := g 26 + BitVec.ofNat 64 (8 * n * kk)) fun t ht => by
            rw [← h34, ← h39, show g 34 = g 34 + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm]
            exact w0 t ht
        exact this
      · have hn : n < 2 ^ 64 := by have := (g 27).isLt; omega
        have := usizeAt_of_bytes (d := st'.data.dmem) (a := g 33 + BitVec.ofNat 64 (16 * kk + 8))
          (x := BitVec.ofNat 64 n) fun t ht => by
            rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← h34, ← shr_n h27]
            exact w8 t ht
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this

end

theorem sub_apply (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by simp [BinOp.apply, low, ext]
theorem add_apply (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by simp [BinOp.apply, low, ext]

/-- The block's test: RAX (ghost 33) and itself, zero or not. -/
theorem nz_cond [Kraken.Labels] {env : Env} (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 33) (.var 33)) (.lit 0)).eval env = false) :
    env.vars 33 ≠ 0 := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low, ext, BitVec.and_self] at h
  simpa using h

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **Round the loop**: from 61 before tuple `kk`, at 61 before `kk + 1`, or at 75 after the sixteenth. -/
theorem step61 (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {n kk : Nat}
    (hn : 0 < n) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc m0) (Hp σ0 m0) c61 (P61 rt σ0 m0 n kk) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (kk + 1 < 16 ∧ ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc m0) (Hp σ0 m0) c61 (P61 rt σ0 m0 n (kk + 1)) g' st') ∨
      ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc m0) (Hp σ0 m0) c75 (P75 rt σ0 m0 n) g' st') st := by
  obtain ⟨⟨hdf, hargs, h33, h16, σ1, hrt, hlive, hnb⟩, h27, hk, h34, h37, h38, h39, h41, htup⟩ := hA.p
  have hn16 : n * 16 < 2 ^ 64 := h27 ▸ (g 27).isLt
  have hM : n ≤ (16 - kk) * n := Nat.le_mul_of_pos_left n (by omega)
  -- the test: `n` at most the length left after the tuple
  have hcond : ∀ {b : Bool}, ((SBool.cmp .ult .W64 (.bin .shr .W64 (.var 27) (.lit 4))
        (.bin .sub .W64 (.var 38) (.bin .shr .W64 (.var 27) (.lit 4)))).or
      (.cmp .eq .W64 (.bin .shr .W64 (.var 27) (.lit 4))
        (.bin .sub .W64 (.var 38) (.bin .shr .W64 (.var 27) (.lit 4))))).eval (c61.envAt k g st.data) = b →
      decide (n ≤ (16 - kk) * n - n) = b := by
    intro b hb
    rw [le_cond] at hb
    have e1 : (Sym.bin .shr .W64 (.var 27) (.lit 4)).eval (c61.envAt k g st.data) = BitVec.ofNat 64 n := shr_n h27
    have e2 : (Sym.bin .sub .W64 (.var 38) (.bin .shr .W64 (.var 27) (.lit 4))).eval (c61.envAt k g st.data) =
        g 38 - BitVec.ofNat 64 n := by
      show BinOp.apply .sub .W64 (g 38) ((Sym.bin .shr .W64 (.var 27) (.lit 4)).eval _) = _
      rw [e1, sub_apply]
    rw [e1, e2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ProverAsm.Commit.X64.toNat_sub_ofNat (by omega),
      h38] at hb
    exact hb
  -- the ghosts the edges leave
  have g61 : ∀ j ∈ [26, 27, 33, 41], gOf σ61 (c61.envAt k g st.data) j = g j := fun j hj =>
    gOf_none (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl | rfl | rfl <;> rfl)
  have g0 : ∀ j, gOf [] (c61.envAt k g st.data) j = g j := fun j => gOf_none rfl
  have hb7 : (c61.envAt k g st.data).base 7 = g 34 := Env.base_eq (c61_r7 g)
  -- a byte of the dirty ranges: carried, or in the block
  have hcov : ∀ {σ : List (Nat × Sym)} {B : Cut2} {d' : MachineData} {g' : Nat → BitVec 64},
      ((c61.dirty ++ limT).filter (·.1 != 7)).all (covered σ [] c61 B) = true →
      GOk σ [] (c61.envAt k g st.data) g' →
      ∀ x, InLim (c61.envAt k g st.data) (c61.dirty ++ limT) x ∨ Hp σ0 m0 g x →
        InLim (B.envAt k g' d') B.dirty x ∨ Hp σ0 m0 g' x := by
    intro σ B d' g' hc hv x hx
    rcases hx with hl | hx
    · rcases inLim_split hl 7 with hl | ⟨q, hq, hq7, b, sz, hb, h1, h2⟩
      · exact .inl (covered_all hv hc hl)
      · obtain ⟨hq1, hq2⟩ := lim7 q hq hq7
        rw [show (c61.envAt k g st.data).regions = c61.regions g from rfl, c61_r7] at hb
        cases hb
        rw [hq1] at h1
        rw [hq2] at h2
        rw [h34] at h1 h2
        exact .inr (tuple_hp hnb hk (by omega) (by omega))
    · exact .inr hx
  refine At2.walk hp hA (cuts := cutsA) (jt := jumpTargets) w61 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- round the loop
    have hc1 := hcond hc.1
    have hk1 : kk + 1 < 16 := by
      have := of_decide_eq_true hc1
      by_contra hc'
      have h1 : 16 - kk = 1 := by omega
      rw [h1, Nat.one_mul, Nat.sub_self] at this
      omega
    obtain ⟨hrt', hnb', htup'⟩ := body_leaf h hS hA hm w_within.2.1 w61_writes.1 hrt hlive hnb
    have e34 : gOf σ61 (c61.envAt k g st.data) 34 = g 33 + BitVec.ofNat 64 (16 * (kk + 1)) := by
      show BinOp.apply .sub .W64 ((c61.envAt k g st.data).base 7 + BitVec.ofInt 64 24) (BitVec.ofNat 64 8) = _
      rw [sub_apply, hb7, h34, tup_next]
    refine .done _ (.inl ⟨hk1, _, hA.next (B := c61) (σ := σ61) (p := 7) (lim := limT) hm hpc e61_61
      (fresh_win h hS (by decide) (by decide) (fun r hr => regions_keep hA rfl rfl rfl (by decide) hr)
        (c61_r7 _) (by decide) (by rw [e34]; exact hnb'.sub (by omega) (by decide)))
      (fun q hq => by cases hq) (fun q hq => by cases hq) (hcov cov61 fun _ _ => rfl) ?_⟩)
    rw [← g61 33 (by decide)] at e34
    refine ⟨⟨(hm.df).trans hdf, hargs.gOf (by decide), ?_, ?_, σ1, hrt', ?_, ?_⟩, ?_, hk1, e34, ?_, ?_, ?_, ?_, ?_⟩
    · rw [g61 33 (by decide)]; exact h33
    · rw [g61 33 (by decide)]; exact h16
    · rw [g61 33 (by decide)]; exact hlive
    · rw [g61 33 (by decide)]; exact hnb'
    · rw [g61 27 (by decide)]; exact h27
    · show BinOp.apply .add .W64 (g 37) (BitVec.ofNat 64 1) = _
      rw [add_apply, h37, ← BitVec.ofNat_add]
    · show (BinOp.apply .sub .W64 (g 38) (BinOp.apply .shr .W64 (g 27) (BitVec.ofNat 64 4))).toNat = _
      rw [sub_apply, shr_n h27, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h38,
        show 16 - kk = (16 - (kk + 1)) + 1 by omega, Nat.succ_mul, Nat.add_sub_cancel]
    · show BinOp.apply .add .W64 (g 41) (g 39) = _
      rw [add_apply, h41, h39, g61 26 (by decide), col_next]
    · exact (g61 41 (by decide)).trans h41
    · rw [g61 33 (by decide), g61 26 (by decide)]
      exact fun j hj => htup' j hj
  · -- out of the loop: the sixteenth tuple
    have hc1 := hcond hc.1
    have hk1 : kk = 15 := by
      have := of_decide_eq_false hc1
      by_contra hc'
      have h2 : 2 * n ≤ (16 - kk) * n := Nat.mul_le_mul_right n (by omega)
      omega
    obtain ⟨hrt', hnb', htup'⟩ := body_leaf h hS hA hm w_within.2.2 w61_writes.2 hrt hlive hnb
    refine .done _ (.inr ⟨_, hA.next (B := c75) (σ := []) (p := 7) (lim := limT) hm hpc e61_75 (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq) (hcov cov75 fun _ _ => rfl) ?_⟩)
    rw [show gOf [] (c61.envAt k g st.data) = g from funext g0]
    subst hk1
    exact ⟨⟨(hm.df).trans hdf, hargs, h33, h16, σ1, hrt', hlive, hnb'⟩, h27, htup'⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **Into the loop**: after `malloc`, a null block a stop, else the loop's head before the first tuple (the
bytecode's length is sixteen columns, so the loop is entered). -/
theorem step46 (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc m0) (Hp σ0 m0) c46 (P46 rt σ0 m0) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc m0) (Hp σ0 m0) c61
      (P61 rt σ0 m0 (2 ^ a.L.logBytecode) 0) g' st') st := by
  obtain ⟨hdf, hargs, h35, -, σ1, hrt, halt⟩ := hA.p
  have h27 : (g 27).toNat = 2 ^ a.L.logBytecode * 16 := by
    rw [show g 27 = startG m0 27 from hargs 4 (by decide)]; exact len_ghost h
  have hn16 := h27 ▸ (g 27).isLt
  have hcond : ∀ {b : Bool}, ((SBool.cmp .ult .W64 (.bin .shr .W64 (.var 27) (.lit 4))
        (.bin .sub .W64 (.var 27) (.var 35))).or
      (.cmp .eq .W64 (.bin .shr .W64 (.var 27) (.lit 4)) (.bin .sub .W64 (.var 27) (.var 35)))).eval
        (c46.envAt k g st.data) = b → b = true := by
    intro b hb
    rw [le_cond] at hb
    have e1 : (Sym.bin .shr .W64 (.var 27) (.lit 4)).eval (c46.envAt k g st.data) =
      BitVec.ofNat 64 (2 ^ a.L.logBytecode) := shr_n h27
    have e2 : (Sym.bin .sub .W64 (.var 27) (.var 35)).eval (c46.envAt k g st.data) = g 27 := by
      show BinOp.apply .sub .W64 (g 27) (g 35) = _
      simp [sub_apply, h35]
    rw [e1, e2, h27, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
    rw [← hb]
    exact decide_eq_true (by omega)
  have g46 : ∀ j ∈ [26, 27, 33], gOf σ46 (c46.envAt k g st.data) j = g j := fun j hj =>
    gOf_none (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl | rfl <;> rfl)
  refine At2.walk hp hA (cuts := cutsA) (jt := jumpTargets) w46 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm w46_rsp (by decide) hpc).mono fun _ h => .inl h,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => absurd (hcond hc.1) Bool.false_ne_true, trivial⟩
  have h33 : g 33 ≠ 0 := nz_cond hc.2.1
  obtain ⟨-, hlive, hnb, h16⟩ := halt.resolve_left fun h => h33 h.1
  have hrt' := rtAt_leaf h hS hA rfl hm w_within.1 hrt
  have hnb' := hnb.kept (hm.kept_ro hA.wf)
  have e34 : gOf σ46 (c46.envAt k g st.data) 34 = g 33 := by
    show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 33) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 8) = _
    rw [sub_apply, add_apply, BitVec.add_sub_cancel]
  refine .done _ (.inr ⟨_, hA.next (B := c61) (σ := σ46) (p := 7) (lim := limE) hm hpc e46_61
    (fresh_win h hS (by decide) (by decide) (fun r hr => regions_keep hA rfl rfl rfl (by decide) hr)
      (c61_r7 _) (by decide) (by
        rw [e34]
        have := hnb'.sub (o := 0) (n' := 16) (by decide) (by decide)
        rwa [BitVec.add_zero] at this))
    (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun x hx => hx.elim (fun hl => .inl (covered_all (ex := []) (fun _ _ => rfl) cov46 hl)) .inr) ?_⟩)
  rw [← g46 33 (by decide)] at e34 hnb' hlive h33 h16
  refine ⟨⟨(hm.df).trans hdf, hargs.gOf (by decide), h33, h16, σ1, hrt', hlive, hnb'⟩, by rw [g46 27 (by decide)]; exact h27,
    by decide, by rw [e34, Nat.mul_zero, BitVec.add_zero], rfl, ?_, ?_, ?_, fun j hj => absurd hj (by omega)⟩
  · show (BinOp.apply .sub .W64 (g 27) (g 35)).toNat = _
    simp only [sub_apply, h35]
    simp [h27, Nat.mul_comm]
  · show g 26 = _
    rw [g46 26 (by decide), Nat.mul_zero, BitVec.add_zero]
  · show BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (g 27) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 8) = _
    rw [shr_n h27, mul8_n (by omega)]

/-- **The loop**: from 61 before tuple `kk`, at 75 with the sixteen tuples. -/
theorem loop61 (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {n : Nat}
    (hn : 0 < n) : ∀ j kk g st, 16 - kk = j →
      At2 k m0 fsz (Out σ0 S pool wp T sc m0) (Hp σ0 m0) c61 (P61 rt σ0 m0 n kk) g st →
      Eventually (step1 Host.exe) (fun st' =>
        ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc m0) (Hp σ0 m0) c75 (P75 rt σ0 m0 n) g' st') st := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro kk g st hj hA
    refine Eventually.bind (step61 hp h hS hn hA) fun st1 h1 => ?_
    rcases h1 with ⟨hk, g1, hA1⟩ | h1
    · exact ih _ (by omega) (kk + 1) g1 st1 rfl hA1
    · exact .done _ h1

/-- **The bytecode's tuples**: from `c46`, at `c75` with the sixteen tuples in the block, or a stop. -/
theorem tuples_step (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc m0) (Hp σ0 m0) c46 (P46 rt σ0 m0) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc m0) (Hp σ0 m0) c75
      (P75 rt σ0 m0 (2 ^ a.L.logBytecode)) g' st') st :=
  Eventually.bind (step46 hp h hS hA) fun _ h1 => h1.elim (fun h1 => .done _ (.inl h1)) fun ⟨_, hA1⟩ =>
    (loop61 hp h hS (Nat.two_pow_pos _) _ 0 _ _ rfl hA1).mono fun _ h2 => .inr h2

end

end

end ProverAsm.Bus.X64.Balance
