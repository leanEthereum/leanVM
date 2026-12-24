module

public import ProverAsm.Commit.X64.RunLayers.Kit
public import ProverAsm.Commit.X64.RunLayers.Cuts
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd

/-!
# What the closures of `run_layers` share: the entry, the regions, the calls, the panics

The closures `Lone`, `Quad` and `Oct` differ in their captures' layout, frame and shuffle table,
not in how their proofs use them. `Layout pre tab env self blk N be b cells cellRegions offs` says
what a closure's precondition `pre` gives (`Layout.parts`): its captures `env` (RDI) and their
words `cells`, the regions they point to `cellRegions`, the table of `standard(N)` at `self`, the
shuffle table `tab`, the block `blk` of `8 · be` bytes, `b` in RSI; `offs` are the read-only regions
off the stack a cut names. `Frame smin fsz` picks the frame. Everything here holds for any closure
with both; each closure gives its instances and its own walks.

- The entry: the entry cut `entryOf tab` from `pre` (`entry_at`).
- The regions: those off the stack (`offs_ok`); a cut's region list of the pushes' frame (`0`),
  the frame (`4`) and regions off the stack (`RegOk`) is new at an edge (`cls`, `fresh_gen`).
- A call from the frame's base: its stack, its tables (`stackOk_call`, `table_call`); the call to
  `twiddle` (`tw_call`).
- The panic blocks (`stop_of`, `At2.stop`).
-/

namespace ProverAsm.Commit.X64.RunLayers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit.X64 (twiddleLabel TwiddlePre TwiddlePost TwiddleSpec OffStack nttRegions twiddleStack twiddleTables
  layersShuffleBytes reduceShuffleBytes)
open ProverAsm.Statement (TableAt TablesAt tableAlign)
open ProverAsm.Runtime ProverAsm.Statement.Commit

set_option Elab.async false

@[expose] public section

/-- **A closure's layout**: what its precondition `pre` gives the proofs of its cuts. -/
class Layout [Kraken.Labels] {α : Type} (pre : Nat → α → MachineData → Prop) (tab : outParam Label)
    (env self blk : outParam (α → BitVec 64)) (N be b : outParam (α → Nat))
    (cells : outParam (α → List (BitVec 64 × BitVec 64)))
    (cellRegions offs : outParam (α → List (BitVec 64 × Nat))) : Prop where
  parts : ∀ {S : Nat} {a : α} {m : MachineData}, pre S a m →
    m.df = false ∧ StackOk m S ∧ reg m .rdi = env a ∧ (reg m .rsi).toNat = b a ∧
    (∀ c ∈ cells a, wordOf m.dmem c.1 8 = c.2.toNat) ∧
    (∀ r ∈ cellRegions a, Mapped m.dmem r.1 r.2 ∧ OffStack m S r.1 r.2 ∧
      Apart r.1 r.2 (blk a) (8 * be a)) ∧
    (∃ ev tb, NttAt m.dmem (self a) ev tb (N a) ∧
      (∀ r ∈ nttRegions (self a) ev tb (N a), OffStack m S r.1 r.2 ∧
        Apart r.1 r.2 (blk a) (8 * be a))) ∧
    TablesAt m S (twiddleTables ++ [(tab, layersShuffleBytes)]) ∧
    TablesApart (blk a) (8 * be a) (twiddleTables ++ [(tab, layersShuffleBytes)]) ∧
    GotAt m S [(blk a, 8 * be a)] ["memcpy"] ∧ N a ≤ 63 ∧
    Mapped m.dmem (blk a) (8 * be a) ∧ OffStack m S (blk a) (8 * be a)
  env_mem : ∀ a, (env a, 72) ∈ cellRegions a
  tab_al : tableAlign tab = 32
  offs_mem : ∀ a, ∀ x ∈ offs a, x ∈ cellRegions a ∨ x = (gotAddr "memcpy", 8) ∨
    x = ((Kraken.Labels.label! tab).toBitVec, 32) ∨ x = (self a, 48)

/-- A region off the stack, in numbers: not wrapping, data memory at the entry, below the stack or
above the return address, apart from the block, `n` bytes at `blk`. -/
def OffOk (S : Nat) (blk : BitVec 64) (n : Nat) (m0 : MachineData) (x : BitVec 64 × Nat) : Prop :=
  x.1.toNat + x.2 ≤ 2 ^ 64 ∧ Mapped m0.dmem x.1 x.2 ∧
    (x.1.toNat + x.2 ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ x.1.toNat) ∧ Apart x.1 x.2 blk n

/-- A cut's region list `L`: the pushes' frame at `0`, the frame of `fsz` bytes at `4`, the others
in `os`. -/
def RegOk (fsz : Nat) (m0 : MachineData) (os L : List (BitVec 64 × Nat)) : Prop :=
  ∀ r x, L[r]? = some x → (r = 0 ∧ x = (rspOf m0 - BitVec.ofNat 64 48, 56)) ∨
    (r = 4 ∧ x = (fBase fsz m0, fsz)) ∨ (r ≠ 0 ∧ r ≠ 4 ∧ x ∈ os)

/-- No heap. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (tab : Label) (m0 : MachineData) : Nat → BitVec 64 := entryG m0 48 (labsOf tab)

/-! ## Words and regions, for any cut -/

theorem RegOk.cases {fsz : Nat} {m0 : MachineData}
    {os L : List (BitVec 64 × Nat)} (h : RegOk fsz m0 os L) {r : Nat} {x : BitVec 64 × Nat}
    (hr : L[r]? = some x) : x ∈ os ∨ x = (rspOf m0 - BitVec.ofNat 64 48, 56) ∨ x = (fBase fsz m0, fsz) := by
  rcases h r x hr with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, hx⟩
  exacts [.inr (.inl rfl), .inr (.inr rfl), .inl hx]

/-- **A region list of the shape every closure's is**: the pushes' frame, the captures, `memcpy`'s
slot, the table, the frame, then regions off the stack. -/
theorem regOk_of [Kraken.Labels] {fsz : Nat} {m0 : MachineData} {os rest : List (BitVec 64 × Nat)}
    {e t : BitVec 64} (he : (e, 72) ∈ os) (hg : (gotAddr "memcpy", 8) ∈ os) (ht : (t, 32) ∈ os)
    (hrest : ∀ x ∈ rest, x ∈ os) :
    RegOk fsz m0 os ([(rspOf m0 - BitVec.ofNat 64 48, 56), (e, 72), (gotAddr "memcpy", 8), (t, 32),
      (fBase fsz m0, fsz)] ++ rest) := by
  intro r x hr
  match r, hr with
  | 0, hr => cases hr; exact .inl ⟨rfl, rfl⟩
  | 1, hr => cases hr; exact .inr (.inr ⟨by omega, by omega, he⟩)
  | 2, hr => cases hr; exact .inr (.inr ⟨by omega, by omega, hg⟩)
  | 3, hr => cases hr; exact .inr (.inr ⟨by omega, by omega, ht⟩)
  | 4, hr => cases hr; exact .inr (.inl ⟨rfl, rfl⟩)
  | r + 5, hr =>
    simp only [List.cons_append, List.getElem?_cons_succ, List.nil_append] at hr
    exact .inr (.inr ⟨by omega, by omega, hrest x (List.mem_of_getElem? hr)⟩)

/-- A load of a captured word, at an alias: its region's base. -/
theorem alias_load [Kraken.Labels] {B : Cut} {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64}
    {L : List (BitVec 64 × Nat)} (hR : B.regions g = L) {r1 r off : Nat} {p1 v : BitVec 64}
    (h1 : (L[r1]?).map (·.1) = some p1) (hr : (L[r]?).map (·.1) = some v)
    (hw : wordOf d.dmem (p1 + BitVec.ofNat 64 off) 8 = v.toNat) :
    (Sym.load r1 off 8).eval (B.env g d ret) = (B.env g d ret).base r + BitVec.ofInt 64 0 := by
  show (B.env g d ret).load r1 off 8 = _
  rw [load_eq, base_of hR, base_of hR, h1, hr]
  simp only [Option.getD_some]
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, BitVec.ofInt_natCast, BitVec.add_zero]
  exact ofNat_word hw

/-- **`CutBase` after a leaf** whose writes lie in ranges of the block or of the stack below the
entry RSP. -/
theorem base_step [Kraken.Labels] {S : Nat} {bl : BitVec 64} {n : Nat} {m0 : MachineData} {env : Env}
    {d d' : MachineData} {Sy : SState} (hb : CutBase S bl n m0 d)
    (hmem : env.mem0 = d.dmem) (hdf : env.df = d.df) (hwf : env.WFRo) (hm : Match env Sy d')
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : ∀ x, InLim env lim x → InRange bl n x ∨ scratch m0 S x) :
    CutBase S bl n m0 d' := by
  refine ⟨hm.df.trans (hdf.trans hb.1), ?_⟩
  have := hm.sameOutside_within hwf hw
  rw [hmem] at this
  exact (hb.2.trans this).mono fun x hx => hx.elim id fun hx => hl x hx

/-- Bytes off the stack and apart from the block are as at the entry. -/
theorem agree_of {S : Nat} {bl : BitVec 64} {n : Nat} {m0 : MachineData}
    (hS0 : S ≤ (rspOf m0).toNat) (hblk : bl.toNat + n ≤ 2 ^ 64)
    {d : MachineData} (hb : CutBase S bl n m0 d) {x : BitVec 64} {nx : Nat} (ho : OffStack m0 S x nx)
    (hap : Apart x nx bl n) : Agree m0.dmem d.dmem x nx := by
  rw [offStack_iff hS0] at ho
  intro i hi
  refine hb.2 _ fun hr => hr.elim (fun hr => not_inRange_of hblk ?_ hr) fun hr => ?_
  · unfold Apart at hap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [scratch_iff hS0, toNat_add_ofNat _ _ (by omega)] at hr; omega

/-- `b + nb · sub` in a word, its value. -/
theorem blockIdx (b nb sub : Nat) (h : sub * nb + b < 2 ^ 64) (hb : b < 2 ^ 64) (hnb : nb < 2 ^ 64)
    (hsub : sub < 2 ^ 64) :
    (BitVec.ofNat 64 b + BitVec.ofNat 64 nb * BitVec.ofNat 64 sub).toNat = sub * nb + b := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hnb, Nat.mod_eq_of_lt hsub, Nat.mul_comm nb sub,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- The ghosts after a call whose result is RAX in ghost `j`: the others as they were. -/
theorem gC_ne [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {d : MachineData} {j i : Nat}
    (hij : i ≠ j) : gC σ [(.rax, j)] [] env d i = gOf σ env i := by
  have : [(Reg64.rax, j)].find? (fun q => q.2 == i) = none := by
    simp only [List.find?_cons, List.find?_nil]
    rw [show (j == i) = false from by simpa using Ne.symm hij]
  unfold gC
  rw [this]
  rfl

theorem gC_res [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {d : MachineData} {j : Nat} :
    gC σ [(.rax, j)] [] env d j = d.regs.get64 .rax := by
  unfold gC
  simp

/-- The ghosts below `m`, kept by an edge that sets only ghosts from `m` on. -/
theorem gOf_below [Kraken.Labels] {E : Env} {m j : Nat} (hj : j < m) :
    ∀ {σ : List (Nat × Sym)}, (∀ q ∈ σ, m ≤ q.1) → gOf σ E j = E.vars j
  | [], _ => rfl
  | q :: σ, hσ => by
    have h1 := hσ q List.mem_cons_self
    have ih := gOf_below (E := E) hj (σ := σ) fun q' hq' => hσ q' (List.mem_cons_of_mem _ hq')
    unfold gOf sv at ih ⊢
    simp only [List.lookup, show (j == q.1) = false from beq_false_of_ne (by omega)]
    exact ih

/-- `usize`'s 8 bytes, from `o` bytes past `a`, are data memory. -/
theorem usize_mapped {d : DataMem} {a : BitVec 64} {o n : Nat} (h : UsizeAt d (a + BitVec.ofNat 64 o) n)
    {i : Nat} (h1 : o ≤ i) (h2 : i < o + 8) : (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  have := h.2 (i - o) (by rw [length_wordBytes]; omega)
  rw [addr_add, Nat.add_sub_cancel' h1] at this
  rw [this]; rfl

/-- **The table of `standard(N)`'s 48 bytes are data memory**: its two `Vec`s' words. -/
theorem ntt_mapped {d : DataMem} {p ev tb : BitVec 64} {dim : Nat} (h : NttAt d p ev tb dim) :
    Mapped d p 48 := by
  obtain ⟨⟨⟨c1, h0, h8, h16, -⟩, -⟩, ⟨c2, h24, h32, h40, -⟩, -⟩ := h
  have h0' : UsizeAt d (p + BitVec.ofNat 64 0) c1 := by rwa [BitVec.add_zero]
  simp only [off, addr_add] at h8 h16 h24 h32 h40
  intro i hi
  by_cases i0 : i < 8
  · exact usize_mapped h0' (by omega) (by omega)
  by_cases i1 : i < 16
  · exact usize_mapped h8 (by omega) (by omega)
  by_cases i2 : i < 24
  · exact usize_mapped h16 (by omega) (by omega)
  by_cases i3 : i < 32
  · exact usize_mapped h24 (by omega) (by omega)
  by_cases i4 : i < 40
  · exact usize_mapped h32 (by omega) (by omega)
  · exact usize_mapped h40 (by omega) (by omega)

/-! ## A closure's precondition -/

section
variable [Host] {α : Type} {pre : Nat → α → MachineData → Prop} {tab : Label}
  {envP self blk : α → BitVec 64} {N be bP : α → Nat} {cells : α → List (BitVec 64 × BitVec 64)}
  {cellRegions offs : α → List (BitVec 64 × Nat)}
  [hL : Layout pre tab envP self blk N be bP cells cellRegions offs]
  {smin fsz : Nat} [hF : Frame smin fsz] {slots : List Nat} [hSl : Slots fsz slots] {k S : Nat} {a : α} {m0 : MachineData}
include hL

/-- The precondition, unpacked. -/
theorem pre_parts (h : pre S a m0) :
    m0.df = false ∧ StackOk m0 S ∧ reg m0 .rdi = envP a ∧ (reg m0 .rsi).toNat = bP a ∧
    (∀ c ∈ cells a, wordOf m0.dmem c.1 8 = c.2.toNat) ∧
    (∀ r ∈ cellRegions a, Mapped m0.dmem r.1 r.2 ∧ OffStack m0 S r.1 r.2 ∧
      Apart r.1 r.2 (blk a) (8 * be a)) ∧
    TablesAt m0 S (twiddleTables ++ [(tab, layersShuffleBytes)]) ∧
    GotAt m0 S [(blk a, 8 * be a)] ["memcpy"] ∧
    Mapped m0.dmem (blk a) (8 * be a) ∧ OffStack m0 S (blk a) (8 * be a) := by
  obtain ⟨h1, h3, h4, h5, h6, h7, -, h9, -, h11, -, h17, h18⟩ := Layout.parts h
  exact ⟨h1, h3, h4, h5, h6, h7, h9, h11, h17, h18⟩

/-- The table of `standard(N)`, off the stack and apart from the block. -/
theorem ntt_of (h : pre S a m0) : ∃ ev tb, NttAt m0.dmem (self a) ev tb (N a) ∧
    (∀ r ∈ nttRegions (self a) ev tb (N a), OffStack m0 S r.1 r.2 ∧
      Apart r.1 r.2 (blk a) (8 * be a)) :=
  (Layout.parts h).2.2.2.2.2.2.1

/-- The tables apart from the block. -/
theorem tabs_apart (h : pre S a m0) :
    TablesApart (blk a) (8 * be a) (twiddleTables ++ [(tab, layersShuffleBytes)]) :=
  (Layout.parts h).2.2.2.2.2.2.2.2.1

/-- The domain's size. -/
theorem dim_le (h : pre S a m0) : N a ≤ 63 := (Layout.parts h).2.2.2.2.2.2.2.2.2.2.1

/-- The stack's bounds at the entry. -/
theorem stack_facts (h : pre S a m0) : S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨(pre_parts h).2.1.1, (pre_parts h).2.1.2.1⟩

/-- A range of the stack is data memory at the entry. -/
theorem stack_mapped (h : pre S a m0) {b : BitVec 64} {n : Nat}
    (h1 : (rspOf m0).toNat - S ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m0).toNat + 8) :
    Mapped m0.dmem b n := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  intro i hi
  have := (pre_parts h).2.1.2.2 (b.toNat - ((rspOf m0).toNat - S) + i) (by omega)
  have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (b.toNat - ((rspOf m0).toNat - S) + i) =
      b + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
      toNat_add_ofNat _ _ (by omega)]
    omega
  rwa [he] at this

/-- The shuffle table's facts. -/
theorem tab_at (h : pre S a m0) : TableAt m0 S (tab, layersShuffleBytes) :=
  (pre_parts h).2.2.2.2.2.2.1 _ (List.mem_append_right _ (List.mem_singleton_self _))

omit hL in
theorem g0_17 : g0 tab m0 17 = rspOf m0 - BitVec.ofNat 64 48 := by
  rw [g0, entryG_low (by decide)]; rfl

omit hL in
theorem g0_reg (r : Reg64) : g0 tab m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 48 r

omit hL in
theorem g0_18 : g0 tab m0 18 = gotAddr "memcpy" := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [labsOf]⟩]
  rfl

omit hL in
theorem g0_19 : g0 tab m0 19 = (Kraken.Labels.label! tab).toBitVec := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [labsOf]⟩]
  rfl

omit hL in
/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    ((entryOf tab).envAt k (g0 tab m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 48, 56), (reg m0 .rdi, 72), (gotAddr "memcpy", 8),
        ((Kraken.Labels.label! tab).toBitVec, 32)] := by
  show [(g0 tab m0 17, 56), (g0 tab m0 5, 72), (g0 tab m0 18, 8), (g0 tab m0 19, 32)] = _
  rw [g0_17, g0_18, g0_19, show (5 : Nat) = Reg64.rdi.idx from rfl, g0_reg]

/-- **The entry's environment is well formed**: the pushes' frame is apart from the read-only
regions. -/
theorem entry_wf (h : pre S a m0) (hS : 48 ≤ S) : ((entryOf tab).envAt k (g0 tab m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, hrdi, -, -, hcr, -, hgot, -⟩ := pre_parts h
  obtain ⟨hme, hoe, -⟩ := hcr (envP a, 72) (Layout.env_mem (pre := pre) a)
  obtain ⟨-, hnwg, hapg, -⟩ := hgot.1 "memcpy" (by simp)
  obtain ⟨-, hmt, hot, -⟩ := (tab_at h).parts
  dsimp only at hme hoe hmt hot
  rw [offStack_iff hS0] at hoe hot
  unfold Apart at hapg
  unfold NoWrap at hnwg
  rw [rsp_sub hS0] at hapg
  simp only [layersShuffleBytes, reduceShuffleBytes, List.length_append, List.length_cons,
    List.length_nil] at hot hmt
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  refine ⟨fun r b n hr => ?_, fun r b n hr => ?_, fun r r' b b' n n' hro hne hr hr' => ?_⟩
  · rw [entry_regions] at hr
    match r, hr with
    | 0, hr => cases hr; rw [h48]; omega
    | 1, hr => cases hr; rw [hrdi]; omega
    | 2, hr => cases hr; omega
    | 3, hr => cases hr; omega
  · rw [entry_regions] at hr
    match r, hr with
    | 0, hr => cases hr; exact stack_mapped h (by rw [h48]; omega) (by rw [h48]; omega)
    | 1, hr => cases hr; rw [hrdi]; exact hme
    | 2, hr => cases hr; exact hgot.mapped (by simp)
    | 3, hr => cases hr; exact hmt
  · have hr0 : r = 0 := by
      have : r ∉ [1, 2, 3] := hro
      have := regions_lt (B := (entryOf tab).toCut) (g' := g0 tab m0) hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at *
      have : (entryOf tab).rs.length = 4 := rfl
      omega
    subst hr0
    rw [entry_regions] at hr hr'
    cases hr
    match r', hr' with
    | 0, _ => exact absurd rfl hne
    | 1, hr' => cases hr'; rw [h48, hrdi]; omega
    | 2, hr' => cases hr'; rw [h48]; omega
    | 3, hr' => cases hr'; rw [h48]; omega

omit hL in
/-- The shuffle table's words are its bytes. -/
theorem tabW_bytes (env : Env) :
    ∀ w ∈ tabW, ∀ i < w.n, layersShuffleBytes[w.off + i]? = some (byteOf (w.v.eval env) i) := by
  intro w hw i hi
  simp only [tabW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> simp only at hi ⊢ <;>
    (show _ = some (byteOf (BitVec.ofNat 64 _) i); revert i; decide)

/-- **At the entry.** -/
theorem entry_at (h : pre S a m0) (hS : smin ≤ S) :
    At2 k m0 48 (Out fsz S m0) (fun _ _ => False) (entryOf tab)
      (fun _ d => CutBase S (blk a) (8 * be a) m0 d) (g0 tab m0) ⟨m0, Host.addrOf k⟩ := by
  have := hF.ok
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨hdf, -, hrdi, -, -, hcr, -, hgot, -⟩ := pre_parts h
  obtain ⟨-, hoe, -⟩ := hcr (envP a, 72) (Layout.env_mem (pre := pre) a)
  obtain ⟨hbt, -, hot, -⟩ := (tab_at h).parts
  dsimp only at hoe hbt hot
  obtain ⟨-, hnwg, hapg, -⟩ := hgot.1 "memcpy" (by simp)
  have hg := frame_geom fsz (m0 := m0) (by omega)
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  refine At2.entry2 (entry_wf h (by omega)) (fun w hw i hi => ?_) (fun r b n hr i hi hout => ?_)
    ⟨hdf, SameOutside.refl _ _⟩
  · simp only [List.mem_append, gotW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | hw
    · show m0.dmem.get? (((entryOf tab).envAt k (g0 tab m0) m0).base 2 + BitVec.ofNat 64 (0 + i)) = _
      rw [Env.base_eq (b := gotAddr "memcpy") (n := 8) (by erw [entry_regions]; rfl), Nat.zero_add]
      exact hgot.byte (by simp) hi
    · have hw' := hw
      simp only [tabW, List.mem_cons, List.not_mem_nil, or_false] at hw'
      have hr3 : w.r = 3 := by rcases hw' with rfl | rfl | rfl | rfl <;> rfl
      have hlt : w.off + i < 32 := by
        rcases hw' with rfl | rfl | rfl | rfl <;> simp only at hi ⊢ <;> omega
      have hb := tabW_bytes ((entryOf tab).envAt k (g0 tab m0) m0) w hw i hi
      have hlen : w.off + i < layersShuffleBytes.length := by
        simp only [layersShuffleBytes, reduceShuffleBytes, List.length_append, List.length_cons,
          List.length_nil]; omega
      rw [List.getElem?_eq_getElem hlen] at hb
      rw [hr3, Env.base_eq (b := (Kraken.Labels.label! tab).toBitVec) (n := 32)
        (by erw [entry_regions]; rfl), hbt _ hlen]
      exact hb
  · rw [out_iff hS0 hS] at hout
    have hr' : ((entryOf tab).envAt k (g0 tab m0) m0).regions[r]? = some (b, n) := hr
    rw [entry_regions] at hr'
    rw [offStack_iff hS0] at hoe hot
    unfold Apart at hapg
    unfold NoWrap at hnwg
    rw [rsp_sub hS0] at hapg
    simp only [layersShuffleBytes, reduceShuffleBytes, List.length_append, List.length_cons,
      List.length_nil] at hot
    match r, hr' with
    | 0, hr =>
      cases hr
      rw [toNat_add_ofNat _ _ (by rw [h48]; omega), h48] at hout; omega
    | 1, hr => cases hr; rw [toNat_add_ofNat _ _ (by rw [hrdi]; omega), hrdi] at hout; omega
    | 2, hr => cases hr; rw [toNat_add_ofNat _ _ (by omega)] at hout; omega
    | 3, hr => cases hr; rw [toNat_add_ofNat _ _ (by omega)] at hout; omega

/-! ## The regions off the stack -/

/-- **The regions off the stack.** -/
theorem offs_ok (h : pre S a m0) : ∀ x ∈ offs a, OffOk S (blk a) (8 * be a) m0 x := by
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, hcr, htab, hgot, -⟩ := pre_parts h
  have htap := tabs_apart h
  intro x hx
  rcases Layout.offs_mem (pre := pre) a x hx with hx | hx | hx | hx
  · obtain ⟨hm, ho, hap⟩ := hcr x hx
    rw [offStack_iff hS0] at ho
    exact ⟨ho.1, hm, ho.2, hap⟩
  · rw [hx]
    obtain ⟨-, hnw, hap, hareas⟩ := hgot.1 "memcpy" (by simp)
    unfold Apart at hap
    unfold NoWrap at hnw
    rw [rsp_sub hS0] at hap
    exact ⟨hnw, hgot.mapped (by simp), by dsimp only; omega, hareas (blk a, 8 * be a) (by simp)⟩
  · rw [hx]
    obtain ⟨-, hm, ho, -⟩ := (htab _ (List.mem_append_right _ (List.mem_singleton_self _))).parts
    rw [offStack_iff hS0] at ho
    have ha := htap _ (List.mem_append_right _ (List.mem_singleton_self _))
    simp only [layersShuffleBytes, reduceShuffleBytes, List.length_append, List.length_cons,
      List.length_nil] at ho hm ha
    exact ⟨ho.1, hm, ho.2, ha⟩
  · rw [hx]
    obtain ⟨ev, tb, hntt, hreg⟩ := ntt_of h
    obtain ⟨ho, hap⟩ := hreg (self a, nttBytes) (by simp [nttRegions])
    rw [offStack_iff hS0] at ho
    exact ⟨ho.1, ntt_mapped hntt, ho.2, hap⟩

omit [Host] hL in
/-- A region off the stack and one of the stack's, between `r0 - S` and the return address, are
apart. -/
theorem OffOk.apart {bl : BitVec 64} {n : Nat} {x : BitVec 64 × Nat} (hx : OffOk S bl n m0 x)
    {bs : BitVec 64} {ns : Nat} (h1 : (rspOf m0).toNat - S ≤ bs.toNat)
    (h2 : bs.toNat + ns ≤ (rspOf m0).toNat + 8) : Apart x.1 x.2 bs ns ∧ Apart bs ns x.1 x.2 := by
  obtain ⟨-, -, h, -⟩ := hx
  unfold Apart
  omega

/-- A region off the stack is not outer memory. -/
theorem OffOk.not_out (h : pre S a m0) (hS : smin ≤ S) {x : BitVec 64 × Nat}
    (hx : OffOk S (blk a) (8 * be a) m0 x) {i : Nat} (hi : i < x.2) :
    ¬Out fsz S m0 (x.1 + BitVec.ofNat 64 i) := by
  have := hF.ok
  obtain ⟨hS0, -⟩ := stack_facts h
  have hg := frame_geom fsz (m0 := m0) (by omega)
  obtain ⟨hnw, -, hs, -⟩ := hx
  rw [out_iff hS0 hS, toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] hL in
/-- A region off the stack keeps its entry bytes. -/
theorem OffOk.same {bl : BitVec 64} {n : Nat} {x : BitVec 64 × Nat} (hx : OffOk S bl n m0 x)
    (hS0 : S ≤ (rspOf m0).toNat) (hblk : bl.toNat + n ≤ 2 ^ 64) {d : MachineData}
    (hb : CutBase S bl n m0 d) {i : Nat} (hi : i < x.2) :
    d.dmem.get? (x.1 + BitVec.ofNat 64 i) = m0.dmem.get? (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hnw, -, hs, hap⟩ := hx
  refine hb.2 _ fun hr => hr.elim (fun hr => not_inRange_of hblk ?_ hr) fun hr => ?_
  · unfold Apart at hap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [scratch_iff hS0, toNat_add_ofNat _ _ (by omega)] at hr; omega

/-- The block does not wrap. -/
theorem blk_nw (h : pre S a m0) : (blk a).toNat + 8 * be a ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hnw, -⟩ := pre_parts h
  exact hnw

/-- A word of the captures' regions: its entry value. -/
theorem cell_word (h : pre S a m0) {d : MachineData} (hb : CutBase S (blk a) (8 * be a) m0 d)
    {x : BitVec 64 × Nat} (hx : x ∈ offs a) {o : Nat} (ho : o + 8 ≤ x.2) {v : BitVec 64}
    (hv : (x.1 + BitVec.ofNat 64 o, v) ∈ cells a) :
    wordOf d.dmem (x.1 + BitVec.ofNat 64 o) 8 = v.toNat := by
  obtain ⟨hS0, -⟩ := stack_facts h
  have hok := offs_ok h x hx
  have hnw := blk_nw h
  have he : wordOf d.dmem (x.1 + BitVec.ofNat 64 o) 8 = wordOf m0.dmem (x.1 + BitVec.ofNat 64 o) 8 :=
    wordOf_congr fun i hi => by rw [addr_add]; exact hok.same hS0 hnw hb (by omega)
  obtain ⟨-, -, -, -, hcells, -⟩ := pre_parts h
  rw [he]
  exact hcells (x.1 + BitVec.ofNat 64 o, v) hv

/-- A captured word read at a cut with the regions `L`. -/
theorem load_cell (h : pre S a m0) {B : Cut} {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} {L : List (BitVec 64 × Nat)} (hR : B.regions g = L)
    (hb : CutBase S (blk a) (8 * be a) m0 d) {r o : Nat} {x : BitVec 64 × Nat} (hx : x ∈ offs a)
    (hr : L[r]? = some x) (ho : o + 8 ≤ x.2) {v : BitVec 64} (hv : (x.1 + BitVec.ofNat 64 o, v) ∈ cells a) :
    (Sym.load r o 8).eval (B.env g d ret) = v := by
  show (B.env g d ret).load r o 8 = v
  rw [load_eq, base_of hR, hr]
  exact ofNat_word (cell_word h hb hx ho hv)

/-! ## New regions at an edge -/

/-- A cut's regions are new at an edge (from `p` on) when each is a read-only region off the stack,
or a writable one on the stack or in the block, data memory at the entry and not wrapping; two
writable ones are apart; a writable one is not outer memory; none is born. -/
theorem fresh_gen (h : pre S a m0) (hS : smin ≤ S) {B : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    {p : Nat} (hk : Kept m0.dmem d.dmem)
    (hcls : ∀ r bs n, (B.regions g)[r]? = some (bs, n) → (r ∈ B.ro ∧ OffOk S (blk a) (8 * be a) m0 (bs, n)) ∨
      (r ∉ B.ro ∧ (((rspOf m0).toNat - S ≤ bs.toNat ∧ bs.toNat + n ≤ (rspOf m0).toNat + 8) ∨
        ((blk a).toNat ≤ bs.toNat ∧ bs.toNat + n ≤ (blk a).toNat + 8 * be a)) ∧
        bs.toNat + n ≤ 2 ^ 64 ∧ Mapped m0.dmem bs n))
    (hnn : ∀ r r2 bs n b2 n2, p ≤ r → r2 ≠ r → (B.regions g)[r]? = some (bs, n) →
      (B.regions g)[r2]? = some (b2, n2) → r ∉ B.ro → r2 ∉ B.ro → Apart bs n b2 n2)
    (hnout : ∀ r bs n, p ≤ r → (B.regions g)[r]? = some (bs, n) → r ∉ B.ro → ∀ i < n,
      ¬Out fsz S m0 (bs + BitVec.ofNat 64 i))
    (hborn : B.born = []) : Fresh2 m0 d (Out fsz S m0) B g p := by
  have := hF.ok
  obtain ⟨hS0, -⟩ := stack_facts h
  have hg := frame_geom fsz (m0 := m0) (by omega)
  have hoff : ∀ {x : BitVec 64 × Nat}, OffOk S (blk a) (8 * be a) m0 x → ∀ {bs n},
      (((rspOf m0).toNat - S ≤ bs.toNat ∧ bs.toNat + n ≤ (rspOf m0).toNat + 8) ∨
        ((blk a).toNat ≤ bs.toNat ∧ bs.toNat + n ≤ (blk a).toNat + 8 * be a)) →
      Apart x.1 x.2 bs n ∧ Apart bs n x.1 x.2 := by
    intro x hx bs n hp
    obtain ⟨-, -, h, hap⟩ := hx
    unfold Apart at hap ⊢
    omega
  intro r hr bs n hb
  rcases hcls r bs n hb with ⟨hro, hx⟩ | ⟨hro, hpos, hnw, hm⟩
  · refine ⟨fun i hi => hk _ (hx.2.1 i hi), hx.1, fun r2 b2 n2 hne hb2 hor => ?_,
      fun _ i hi hout => ?_, fun h => by simp [hborn] at h⟩
    · have hr2 : r2 ∉ B.ro := hor.resolve_left (not_not.mpr hro)
      rcases hcls r2 b2 n2 hb2 with ⟨h, -⟩ | ⟨-, hpos2, -, -⟩
      · exact absurd h hr2
      · exact (hoff hx hpos2).1
    · obtain ⟨hnw, -, hs, -⟩ := hx
      rw [out_iff hS0 hS, toNat_add_ofNat _ _ (by dsimp only at hnw hi; omega)] at hout
      dsimp only at hs hi
      omega
  · refine ⟨fun i hi => hk _ (hm i hi), hnw, fun r2 b2 n2 hne hb2 _ => ?_,
      fun _ => hnout r bs n hr hb hro, fun h => by simp [hborn] at h⟩
    rcases hcls r2 b2 n2 hb2 with ⟨-, hx2⟩ | ⟨hro2, -, -, -⟩
    · exact (hoff hx2 hpos).2
    · exact hnn r r2 bs n b2 n2 hr hne hb hb2 hro hro2

/-- The frame (region `4`) is not outer memory. -/
theorem frame_not_out (h : pre S a m0) (hS : smin ≤ S) {i : Nat} (hi : i < fsz) :
    ¬Out fsz S m0 (fBase fsz m0 + BitVec.ofNat 64 i) := by
  have := hF.ok
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom fsz (m0 := m0) (by omega)
  rw [out_iff hS0 hS, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The frame (region `4`) and the pushes' (region `0`) are apart. -/
theorem frame_apart (h : pre S a m0) (hS : smin ≤ S) :
    Apart (fBase fsz m0) fsz (rspOf m0 - BitVec.ofNat 64 48) 56 ∧
      Apart (rspOf m0 - BitVec.ofNat 64 48) 56 (fBase fsz m0) fsz := by
  have := hF.ok
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom fsz (m0 := m0) (by omega)
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  unfold Apart
  rw [h48]
  omega

/-- **A region of a cut's list**, read-only off the stack, or the pushes' frame or the frame on it,
writable. -/
theorem cls (h : pre S a m0) (hS : smin ≤ S) {L : List (BitVec 64 × Nat)}
    (hL0 : RegOk fsz m0 (offs a) L) {B : Cut2} {g : Nat → BitVec 64} {nr : Nat}
    (hR : ∀ r < nr, (B.regions g)[r]? = L[r]?)
    (hro : ∀ r < nr, r ∈ B.ro ↔ r ≠ 0 ∧ r ≠ 4) {r : Nat} {bs : BitVec 64} {n : Nat} (hr : r < nr)
    (hb : (B.regions g)[r]? = some (bs, n)) :
    (r ∈ B.ro ∧ OffOk S (blk a) (8 * be a) m0 (bs, n)) ∨
      (r ∉ B.ro ∧ (((rspOf m0).toNat - S ≤ bs.toNat ∧ bs.toNat + n ≤ (rspOf m0).toNat + 8) ∨
        ((blk a).toNat ≤ bs.toNat ∧ bs.toNat + n ≤ (blk a).toNat + 8 * be a)) ∧
        bs.toNat + n ≤ 2 ^ 64 ∧ Mapped m0.dmem bs n) := by
  have := hF.ok
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom fsz (m0 := m0) (by omega)
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  rw [hR r hr] at hb
  rcases hL0 r _ hb with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨h0, h4, hx⟩
  · cases he
    exact .inr ⟨by rw [hro 0 hr]; simp, .inl (by rw [h48]; omega), by rw [h48]; omega,
      stack_mapped h (by rw [h48]; omega) (by rw [h48]; omega)⟩
  · cases he
    exact .inr ⟨by rw [hro 4 hr]; simp, .inl (by omega), by omega,
      stack_mapped h (by omega) (by omega)⟩
  · exact .inl ⟨(hro r hr).mpr ⟨h0, h4⟩, offs_ok h _ hx⟩

/-- No byte of a cut's regions is below the frame's base on the stack. -/
theorem above (h : pre S a m0) (hS : smin ≤ S) {bs : BitVec 64} {n : Nat}
    (hx : (bs, n) ∈ offs a ∨ (bs, n) = (rspOf m0 - BitVec.ofNat 64 48, 56) ∨ (bs, n) = (fBase fsz m0, fsz))
    {i : Nat} (hi : i < n) {x : BitVec 64}
    (he : x = bs + BitVec.ofNat 64 i) (hlo : (rspOf m0).toNat - S ≤ x.toNat)
    (hhi : x.toNat < (fBase fsz m0).toNat) : False := by
  have := hF.ok
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom fsz (m0 := m0) (by omega)
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  subst he
  rcases hx with hx | hx | hx
  · obtain ⟨hnw, -, hs, -⟩ := offs_ok h _ hx
    dsimp only at hnw hs
    rw [toNat_add_ofNat _ _ (by omega)] at hlo hhi
    omega
  · cases hx
    rw [toNat_add_ofNat _ _ (by rw [h48]; omega), h48] at hhi
    omega
  · cases hx
    rw [toNat_add_ofNat _ _ (by omega)] at hhi
    omega

/-- The cut's bounds: the frame's vector slots 32-aligned, the table 32-aligned. -/
theorem bnds_ok (h : pre S a m0) (hS : smin ≤ S) {B : Cut} {g : Nat → BitVec 64}
    {d : MachineData} {ret : BitVec 64} (h4 : (B.env g d ret).base 4 = fBase fsz m0)
    (h3 : (B.env g d ret).base 3 = (Kraken.Labels.label! tab).toBitVec) :
    ∀ q ∈ bndsOf slots, (q.1.eval (B.env g d ret)).toNat < q.2 := by
  have := hF.ok
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom fsz (m0 := m0) (by omega)
  obtain ⟨-, -, -, htal⟩ := (tab_at h).parts
  intro q hq
  simp only [bndsOf, List.mem_append, List.mem_map, List.mem_singleton] at hq
  rcases hq with ⟨o, ho, rfl⟩ | rfl
  · obtain ⟨ho1, ho2⟩ := hSl.ok o ho
    simp only [alignFactAt, Sym.eval, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, h4,
      show (32 - 1 : Nat) = 31 from rfl, and31, BitVec.ofInt_natCast]
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · have ht : (Kraken.Labels.label! tab).toBitVec.toNat % 32 = 0 := by
      rw [Layout.tab_al (pre := pre)] at htal; exact htal
    simp only [alignFact, Sym.eval, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, h3,
      show (32 - 1 : Nat) = 31 from rfl, and31]
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, BitVec.ofInt_natCast, BitVec.add_zero]
    omega

/-- A range of the pushes' frame (region `0`) or of the frame (region `4`) is on the stack. -/
theorem scr_of_inLim (h : pre S a m0) (hS : smin ≤ S) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56))
    (h4 : env.regions[4]? = some (fBase fsz m0, fsz) ∨ env.regions.length ≤ 4)
    {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 48) ∨ (q.1 = 4 ∧ q.2.2 ≤ fsz)) {x : BitVec 64}
    (hx : InLim env lim x) : scratch m0 S x := by
  have := hF.ok
  obtain ⟨hS0, -⟩ := stack_facts h
  have hg := frame_geom fsz (m0 := m0) (by omega)
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  obtain ⟨q, hq, bs, sz, hb, h1, h2⟩ := hx
  rw [scratch_iff hS0]
  rcases hl q hq with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
  · rw [hq1, h0] at hb
    cases hb
    rw [h48] at h1 h2
    omega
  · rw [hq1] at hb
    rcases h4 with h4 | h4
    · rw [h4] at hb
      cases hb
      omega
    · rw [List.getElem?_eq_none (by omega)] at hb
      cases hb

/-! ## A call from the frame's base -/

omit [Host] hL in
/-- Off the entry's stack is off the stack of a call from the frame's base. -/
theorem offStack_call (hS0 : S ≤ (rspOf m0).toNat) (hS : smin ≤ S) {d : MachineData}
    (hd : rspOf d = fBase fsz m0) {x : BitVec 64} {n : Nat} (ho : OffStack m0 S x n) :
    OffStack d 24 x n := by
  have := hF.ok
  have hg := frame_geom fsz (m0 := m0) (by omega)
  rw [offStack_iff hS0] at ho
  rw [offStack_iff (by rw [hd]; omega), hd]
  omega

/-- The stack of a call from the frame's base: `n` bytes below it, within the entry's `S`. -/
theorem stackOk_call (h : pre S a m0) (hS : smin ≤ S) {d : MachineData}
    (hd : rspOf d = fBase fsz m0) (hk : Kept m0.dmem d.dmem) {n : Nat} (hn : n + fsz + 80 ≤ S) :
    StackOk d n := by
  have := hF.ok
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom fsz (m0 := m0) (by omega)
  refine ⟨by rw [hd]; omega, by rw [hd]; omega, fun i hi => hk _ ?_⟩
  rw [hd]
  have := stack_mapped h (b := fBase fsz m0 - BitVec.ofNat 64 n) (n := n + 8)
    (by rw [rsp_sub (by omega)]; omega) (by rw [rsp_sub (by omega)]; omega)
  exact this i hi

/-- The scratch stack of a call from the frame's base is outer memory. -/
theorem scratch_out (h : pre S a m0) (hS : smin ≤ S) {d : MachineData}
    (hd : rspOf d = fBase fsz m0) {n : Nat} (hn : n + fsz + 80 ≤ S) {x : BitVec 64}
    (hx : scratch d n x) : Out fsz S m0 x := by
  have := hF.ok
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom fsz (m0 := m0) (by omega)
  rw [scratch_iff (by rw [hd]; omega), hd] at hx
  rw [out_iff hS0 hS]
  omega

/-- The scratch stack of a call from the frame's base is the entry's. -/
theorem scratch_call (h : pre S a m0) (hS : smin ≤ S) {d : MachineData}
    (hd : rspOf d = fBase fsz m0) {n : Nat} (hn : n + fsz + 80 ≤ S) {x : BitVec 64}
    (hx : scratch d n x) : scratch m0 S x := by
  have := hF.ok
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom fsz (m0 := m0) (by omega)
  rw [scratch_iff (by rw [hd]; omega), hd] at hx
  rw [scratch_iff hS0]
  omega

/-- A table of the precondition's at a call from the frame's base. -/
theorem table_call (h : pre S a m0) (hS : smin ≤ S) {d : MachineData}
    (hd : rspOf d = fBase fsz m0) (hk : Kept m0.dmem d.dmem) (hb : CutBase S (blk a) (8 * be a) m0 d)
    {t : Label × List UInt8} (ht : t ∈ twiddleTables ++ [(tab, layersShuffleBytes)]) :
    TableAt d 24 t := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, htab, -⟩ := pre_parts h
  obtain ⟨hby, hm, ho, hal⟩ := (htab t ht).parts
  exact .of_parts (BytesAt.agree hby (agree_of hS0 (blk_nw h) hb ho (tabs_apart h t ht)))
    (fun i hi => hk _ (hm i hi)) (offStack_call hS0 hS hd ho) hal

/-- **A call to `twiddle`** from a cut `A` with the regions `L` to `B`, with `A`'s regions, whose
ghosts are below `j0`, its result RAX in ghost `j`: `twiddle(self, Lr, blkI)`, `B`'s aliases and
facts given. -/
theorem tw_call (htw : TwiddleSpec) (h : pre S a m0) (hS : smin ≤ S) {L : List (BitVec 64 × Nat)}
    (hL0 : RegOk fsz m0 (offs a) L) (h0 : L[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56))
    (h3 : L[3]? = some ((Kraken.Labels.label! tab).toBitVec, 32))
    (h4 : L[4]? = some (fBase fsz m0, fsz))
    {A B : Cut2} {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k m0 48 (Out fsz S m0) NoH A P g st)
    (hb0 : CutBase S (blk a) (8 * be a) m0 st.data) (hR : A.regions g = L) {j0 : Nat}
    (hlt : ∀ q ∈ A.rs, q.1 < j0) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call twiddleLabel B.i))
    (hBR : B.rs = A.rs) (hBbd : B.bounds = bndsOf slots) {j : Nat} (hj : j0 ≤ j)
    {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, j0 ≤ q.1) {p : Nat} (hpl : A.rs.length ≤ p)
    (hok : callOk2 σ [(.rax, j)] [] A B p Sy [(4, 0, fsz)] [] [] = true)
    (hcov : (A.dirty ++ [(4, 0, fsz)] ++ []).all (covered σ (exOf [(.rax, j)] []) A B) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 4 0)) {Lr blkI : Nat}
    (vrdi : NativeRustcX64.reg st1.data .rdi = self a)
    (vrsi : (NativeRustcX64.reg st1.data .rsi).toNat = Lr)
    (vrdx : (NativeRustcX64.reg st1.data .rdx).toNat = blkI) (hLr : Lr < N a) (hblk : blkI < 2 ^ Lr)
    (hal : ∀ (d2 : MachineData) (g2 : Nat → BitVec 64), CutBase S (blk a) (8 * be a) m0 d2 →
      (∀ i, i ≠ j → g2 i = gOf σ (A.envAt k g st.data) i) → B.regions g2 = L →
      ∀ q ∈ B.aliases, q.1.eval (B.envAt k g2 d2) = (B.envAt k g2 d2).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hQ : ∀ (d2 : MachineData) (g2 : Nat → BitVec 64), CutBase S (blk a) (8 * be a) m0 d2 →
      (∀ i, i ≠ j → g2 i = gOf σ (A.envAt k g st.data) i) →
      g2 j = (twiddleOf (N a) Lr blkI).lane.toBitVec → Q g2 d2) :
    Eventually (step1 Host.exe) (fun s => ∃ g', At2 k m0 48 (Out fsz S m0) NoH B Q g' s) st1 := by
  have := hF.ok
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom fsz (m0 := m0) (by omega)
  let E := A.envAt k g st.data
  have hw : writesWithin Sy [(4, 0, fsz)] = true := by
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hb1 := base_step (lim := [(4, 0, fsz)]) hb0 rfl rfl hA.wf hm hw
    fun x hx => .inr (scr_of_inLim h hS (by rw [show E.regions = _ from hR]; exact h0)
      (.inl (by rw [show E.regions = _ from hR]; exact h4)) (by simp) hx)
  have hrsp1 : rspOf st1.data = fBase fsz m0 := by
    rw [rspOf, hm.regs _ _ hrsp]
    show E.base 4 + BitVec.ofInt 64 0 = _
    rw [show E.base 4 = _ from base_of hR 4, h4, show (0 : Int) = ((0 : Nat) : Int) from rfl,
      BitVec.ofInt_natCast, BitVec.add_zero]
    rfl
  obtain ⟨ev, tb, hntt, hnreg⟩ := ntt_of h
  have hPc : TwiddlePre (N a) Lr blkI st1.data :=
    ⟨stackOk_call h hS hrsp1 hk1 (by unfold twiddleStack; omega),
      fun t ht => table_call h hS hrsp1 hk1 hb1 (List.mem_append_left _ ht),
      ⟨ev, tb, (by rw [vrdi]; exact hntt.agree fun r hr => agree_of hS0 (blk_nw h) hb1 (hnreg r hr).1 (hnreg r hr).2),
        fun r hr => by rw [vrdi] at hr; exact offStack_call hS0 hS hrsp1 (hnreg r hr).1⟩,
      dim_le h, vrsi, hLr, vrdx, hblk⟩
  refine Eventually.mono (hA.call (B := B) hm hpc (htw (N a) Lr blkI) hPc rfl
    (σ := σ) (res := [(.rax, j)]) (resM := []) (p := p) (lim := [(4, 0, fsz)]) (clim := [])
    (cp := []) (Rc := scratch st1.data 24) hok fun st2 hq => ?_) fun s hs => ⟨_, hs⟩
  obtain ⟨hrax, hso, hsv, hdf⟩ := hq
  let g2 := gC σ [(.rax, j)] [] E st2.data
  have hg2' : ∀ i, i ≠ j → g2 i = gOf σ E i := fun i hi => gC_ne hi
  have hg2 : ∀ i < j0, g2 i = g i := fun i hi =>
    (hg2' i (by omega)).trans (gOf_below hi fun q hq => hσ q hq)
  have hR2 : B.regions g2 = L := by
    rw [← hR]
    show B.rs.map (fun q => (g2 q.1, q.2)) = A.rs.map (fun q => (g q.1, q.2))
    rw [hBR]
    exact List.map_congr_left fun q hq => by rw [hg2 q.1 (hlt q hq)]
  have hb2 : CutBase S (blk a) (8 * be a) m0 st2.data :=
    ⟨hdf.trans hb1.1, (hb1.2.trans hso).mono fun x hx => hx.elim id fun hx =>
      .inr (scratch_call h hS hrsp1 (by unfold twiddleStack; omega) hx)⟩
  refine ⟨⟨hso.mono fun x hx => .inr (.inl hx), fun x hx => .inl (scratch_out h hS hrsp1 (by omega) hx),
    fun r b n hr i hi hx => ?_, hsv.2, hsv.1⟩, (fun c hc => by cases hc),
    (fresh2_none (by rw [hBR]; exact hpl)), hal _ _ hb2 hg2' hR2,
    (by rw [hBbd]; exact bnds_ok h hS (by rw [base_of hR2 4, h4]; rfl) (by rw [base_of hR2 3, h3]; rfl)),
    (fun x hx => hx.elim (fun hx => .inl (covered_all (gC_gok _ _ _ _ _) hcov hx)) fun hx => hx.elim),
    hQ _ _ hb2 hg2' (gC_res.trans hrax)⟩
  have hr' : L[r]? = some (b, n) := by rw [← hR]; exact hr
  rw [scratch_iff (by rw [hrsp1]; omega), hrsp1] at hx
  exact above h hS (hL0.cases hr') hi rfl (by omega) hx.2

end

/-! ## The panic blocks -/

section
variable [Host] {k : Nat}

/-- **A cut with more outer memory and heap**, its regions apart from the new outer memory. -/
theorem At2.widen {m0 : MachineData} {fsz : Nat} {Out Out' : BitVec 64 → Prop}
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz Out H A P g st) (hO : ∀ x, Out x → Out' x) (hH : ∀ x, H g x → H' g x)
    (hP : P' g st.data)
    (hout : ∀ r b n, (A.regions g)[r]? = some (b, n) → r ∉ A.born → ∀ i < n,
      ¬Out' (b + BitVec.ofNat 64 i)) :
    At2 k m0 fsz Out' H' A P' g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept,
    hA.frame.mono fun x hx => hx.imp id fun h => h.imp (hH x) fun h => h.imp (hO x) id, hout,
    fun r hr b n hb i hi => (hA.born r hr b n hb i hi).imp (hO _) id, hP⟩


/-- **A panic block reaches a stop entry**, from any machine whose 48 bytes from 8 below RSP are
data memory, not wrapping. -/
theorem stop_of {code : List Directive} (hp : Placed code k) {i ret : Nat}
    {cs : List (SBool × Bool)} {S' : SState} {l : Label}
    (hw : run code (jumpTable code) [] i (pcut i ret).S = some [⟨cs, S', .call l ret⟩])
    (hl : l ∈ stopEntries) {m : MachineData} (hnw : (rspOf m - 8#64).toNat + 48 ≤ 2 ^ 64)
    (hmap : Mapped m.dmem (rspOf m - 8#64) 48) :
    Eventually (step1 Host.exe) AtStop ⟨m, Host.addrOf (k + i)⟩ := by
  let g : Nat → BitVec 64 := fun _ => rspOf m - 8#64
  have hR : (pcut i ret).regions g = [(rspOf m - 8#64, 48)] := rfl
  have hwf : ((pcut i ret).envAt k g m).WFRo := by
    refine ⟨fun r b n h => ?_, fun r b n h => ?_, fun r r' b b' n n' _ hne h h' => ?_⟩
    · match r, h with
      | 0, h => cases h; exact hnw
    · match r, h with
      | 0, h => cases h; exact hmap
    · match r, r', h, h' with
      | 0, 0, _, _ => exact absurd rfl hne
  have hm : Match ((pcut i ret).envAt k g m) (pcut i ret).S m := by
    refine Cut.match_of (fun p hp => ?_) (fun w hw => by simp [pcut] at hw)
      (fun p hp => by simp [pcut] at hp) (fun p hp => by simp [pcut] at hp)
      (fun p hp => by simp [pcut] at hp)
    simp only [pcut, List.mem_singleton] at hp
    subst hp
    show rspOf m = ((pcut i ret).env g m _).base 0 + BitVec.ofInt 64 8
    rw [Env.base_eq (b := rspOf m - 8#64) (n := 48) rfl]
    simp only [BitVec.ofInt_ofNat]
    exact (BitVec.sub_add_cancel _ _).symm
  exact walk_then hp hw hwf ⟨rfl, trivial⟩ rfl hm
    ⟨fun st h => .done _ (h.2.2.call_stop fun st h => ⟨l, hl, h⟩), trivial⟩

/-- **A leaf at a panic block** reaches a stop entry, given RSP 8 into a region of the cut, with 40
bytes above it. -/
theorem At2.stop {code : List Directive} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {S : SState} (hA : At2 k m0 fsz Out H A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hp : Placed code k) {i ret : Nat} {cs : List (SBool × Bool)} {S' : SState} {l : Label}
    (hw : run code (jumpTable code) [] i (pcut i ret).S = some [⟨cs, S', .call l ret⟩])
    (hl : l ∈ stopEntries) (hpc : st'.pc = Host.addrOf (k + i)) {r o : Nat}
    (hrsp : S.reg .rsp = some (.ptr r o)) {b : BitVec 64} {n : Nat}
    (hr : (A.regions g)[r]? = some (b, n)) (ho : 8 ≤ o) (hon : o + 40 ≤ n) :
    Eventually (step1 Host.exe) AtStop st' := by
  have hb : (A.envAt k g st.data).regions[r]? = some (b, n) := hr
  have hnw := hA.wf.noWrap r b n hb
  have hk := hm.kept_ro hA.wf
  have hrs : rspOf st'.data = b + BitVec.ofNat 64 o := by
    rw [rspOf, hm.regs _ _ hrsp]
    show (A.envAt k g st.data).base r + BitVec.ofInt 64 (o : Int) = _
    rw [Env.base_eq hb, BitVec.ofInt_natCast]
  have he : rspOf st'.data - 8#64 = b + BitVec.ofNat 64 (o - 8) := by
    rw [hrs]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      rsp_sub (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega
  obtain ⟨d, pc⟩ := st'
  simp only at hpc
  subst hpc
  refine stop_of hp hw hl (by rw [he, toNat_add_ofNat _ _ (by omega)]; omega) fun j hj => ?_
  rw [he, addr_add]
  exact hk _ (hA.wf.mapped r b n hb _ (by omega))

end

end

end ProverAsm.Commit.X64.RunLayers
