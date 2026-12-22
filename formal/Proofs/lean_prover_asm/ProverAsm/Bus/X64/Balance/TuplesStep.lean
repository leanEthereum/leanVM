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

end

end ProverAsm.Bus.X64.Balance
