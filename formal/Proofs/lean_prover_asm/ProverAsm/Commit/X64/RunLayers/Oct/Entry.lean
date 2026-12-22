module

public import ProverAsm.Commit.X64.RunLayers.Oct.Kit
public import Elf.X64.Got
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Oct.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the entry

The entry cut (`Cut2.entry`: the pushes' frame, the captures, `memcpy`'s GOT slot and the shuffle
table as label regions) from `OctPre` (`entry_at`); the walk to `c10` (`entry_step`), where the frame
is realigned and the words the captures point to are regions, and one directive on to `c11`
(`c10_step`), where `sub` and `num_blocks`, which `global` points to, are too.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open ProverAsm.Commit.X64.RunLayers.Lone (fTop rsp_sub scratch_iff offStack_iff not_inRange_of base_of load_eq and31
  wordOf_congr ofNat_word)
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk w10 := run code (jumpTable code) cuts c10.i c10.S

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- `OctPre`, unpacked. -/
theorem pre_parts (h : OctPre S a m0) :
    m0.df = false ∧ StackOk m0 S ∧ reg m0 .rdi = a.env ∧ (reg m0 .rsi).toNat = a.b ∧
    (∀ c ∈ a.cells, wordOf m0.dmem c.1 8 = c.2.toNat) ∧
    (∀ r ∈ a.cellRegions, Mapped m0.dmem r.1 r.2 ∧ OffStackL m0 S r.1 r.2 ∧
      Apart r.1 r.2 a.blk (8 * a.be)) ∧
    TablesAtL m0 S (twiddleTablesL ++ [(".LCPI635_0", layersShuffleBytes)]) ∧
    GotAt m0 S [(a.blk, 8 * a.be)] ["memcpy"] ∧
    Mapped m0.dmem a.blk (8 * a.be) ∧ OffStackL m0 S a.blk (8 * a.be) := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7, -, h9, -, h11, -, -, -, -, -, -, -, -, -, h17, h18, -⟩ := h
  exact ⟨h1, h3, h4, h5, h6, h7, h9, h11, h17, h18⟩

/-- `OctPre`'s numbers. -/
theorem pre_nums (h : OctPre S a m0) :
    a.N ≤ 63 ∧ a.layer + 2 < a.N ∧ a.gb < 2 ^ a.layer ∧ a.sub < 2 ^ 64 ∧ a.nb < 2 ^ 64 ∧
      a.e < 2 ^ 64 ∧ a.n < 2 ^ 64 ∧ (a.b + 1) * a.be ≤ a.bufLen ∧ 8 * a.bufLen < 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- The stack's bounds at the entry. -/
theorem stack_facts (h : OctPre S a m0) : S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨(pre_parts h).2.1.1, (pre_parts h).2.1.2.1⟩

/-- A range of the stack is data memory at the entry. -/
theorem stack_mapped (h : OctPre S a m0) {b : BitVec 64} {n : Nat}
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
theorem tab_at (h : OctPre S a m0) : TableAtL m0 S (".LCPI635_0", layersShuffleBytes) :=
  (pre_parts h).2.2.2.2.2.2.1 _ (by simp)

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 48 labs

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 48 := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 48 r

theorem g0_18 : g0 m0 18 = gotAddr "memcpy" := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [labs]⟩]
  rfl

theorem g0_19 : g0 m0 19 = tabAddr := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [labs]⟩]
  rfl

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 48, 56), (reg m0 .rdi, 72), (gotAddr "memcpy", 8), (tabAddr, 32)] := by
  show [(g0 m0 17, 56), (g0 m0 5, 72), (g0 m0 18, 8), (g0 m0 19, 32)] = _
  rw [g0_17, g0_18, g0_19, show (5 : Nat) = Reg64.rdi.idx from rfl, g0_reg]

/-- **The entry's environment is well formed**: the pushes' frame is apart from the read-only
regions. -/
theorem entry_wf (h : OctPre S a m0) (hS : 1600 ≤ S) : (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, hrdi, -, -, hcr, -, hgot, -⟩ := pre_parts h
  obtain ⟨hme, hoe, -⟩ := hcr (a.env, 72) (by simp [OctArgs.cellRegions])
  obtain ⟨-, hnwg, hapg, -⟩ := hgot.1 "memcpy" (by simp)
  obtain ⟨-, hmt, hot, -⟩ := tab_at h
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
    | 3, hr => cases hr; simp only [tabAddr]; omega
  · rw [entry_regions] at hr
    match r, hr with
    | 0, hr => cases hr; exact stack_mapped h (by rw [h48]; omega) (by rw [h48]; omega)
    | 1, hr => cases hr; rw [hrdi]; exact hme
    | 2, hr => cases hr; exact hgot.mapped (by simp)
    | 3, hr => cases hr; exact hmt
  · have hr0 : r = 0 := by
      have : r ∉ [1, 2, 3] := hro
      have := regions_lt (B := entry.toCut) (g' := g0 m0) hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at *
      have : entry.rs.length = 4 := rfl
      omega
    subst hr0
    rw [entry_regions] at hr hr'
    cases hr
    match r', hr' with
    | 0, _ => exact absurd rfl hne
    | 1, hr' => cases hr'; rw [h48, hrdi]; omega
    | 2, hr' => cases hr'; rw [h48]; omega
    | 3, hr' => cases hr'; rw [h48]; simp only [tabAddr]; omega

/-- The shuffle table's words are its bytes. -/
theorem tabW_bytes (env : Env) :
    ∀ w ∈ tabW, ∀ i < w.n, layersShuffleBytes[w.off + i]? = some (byteOf (w.v.eval env) i) := by
  intro w hw i hi
  simp only [tabW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> simp only at hi ⊢ <;>
    (show _ = some (byteOf (BitVec.ofNat 64 _) i); revert i; decide)

/-- **At the entry.** -/
theorem entry_at (h : OctPre S a m0) (hS : 1600 ≤ S) :
    At2 k m0 48 (Out S m0) (fun _ _ => False) entry (fun _ d => OctBase S a m0 d) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨hdf, -, hrdi, -, -, hcr, -, hgot, -⟩ := pre_parts h
  obtain ⟨-, hoe, -⟩ := hcr (a.env, 72) (by simp [OctArgs.cellRegions])
  obtain ⟨hbt, -, hot, -⟩ := tab_at h
  dsimp only at hoe hbt hot
  obtain ⟨-, hnwg, hapg, -⟩ := hgot.1 "memcpy" (by simp)
  have hg := frame_geom (m0 := m0) (by omega)
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  refine At2.entry2 (entry_wf h hS) (fun w hw i hi => ?_) (fun r b n hr i hi hout => ?_)
    ⟨hdf, SameOutside.refl _ _⟩
  · simp only [List.mem_append, gotW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | hw
    · show m0.dmem.get? ((entry.envAt k (g0 m0) m0).base 2 + BitVec.ofNat 64 (0 + i)) = _
      rw [Env.base_eq (b := gotAddr "memcpy") (n := 8) (by erw [entry_regions]; rfl), Nat.zero_add]
      exact hgot.byte (by simp) hi
    · have hw' := hw
      simp only [tabW, List.mem_cons, List.not_mem_nil, or_false] at hw'
      have hr3 : w.r = 3 := by rcases hw' with rfl | rfl | rfl | rfl <;> rfl
      have hlt : w.off + i < 32 := by
        rcases hw' with rfl | rfl | rfl | rfl <;> simp only at hi ⊢ <;> omega
      have hb := tabW_bytes (entry.envAt k (g0 m0) m0) w hw i hi
      have hlen : w.off + i < layersShuffleBytes.length := by
        simp only [layersShuffleBytes, reduceShuffleBytes, List.length_append, List.length_cons,
          List.length_nil]; omega
      rw [List.getElem?_eq_getElem hlen] at hb
      rw [hr3, Env.base_eq (b := tabAddr) (n := 32) (by erw [entry_regions]; rfl), hbt _ hlen]
      exact hb
  · rw [out_iff hS0 hS] at hout
    have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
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
    | 3, hr => cases hr; simp only [tabAddr] at hout; rw [toNat_add_ofNat _ _ (by omega)] at hout; omega

/-- The read-only regions off the stack: the captures, `memcpy`'s slot, the table, the words the
captures point to. -/
def offs (a : OctArgs) : List (BitVec 64 × Nat) :=
  [(a.env, 72), (gotAddr "memcpy", 8), (tabAddr, 32), (a.pLayer, 8), (a.pGlobal, 16), (a.pBe, 8),
    (a.pSrc, 16), (a.pE, 8), (a.pN, 8), (a.pSub, 8), (a.pNb, 8), (a.self, 48)]

/-- A region off the stack, in numbers: not wrapping, data memory at the entry, below the stack or
above the return address, apart from the block. -/
def OffOk (S : Nat) (a : OctArgs) (m0 : MachineData) (x : BitVec 64 × Nat) : Prop :=
  x.1.toNat + x.2 ≤ 2 ^ 64 ∧ Mapped m0.dmem x.1 x.2 ∧
    (x.1.toNat + x.2 ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ x.1.toNat) ∧
    Apart x.1 x.2 a.blk (8 * a.be)

omit [Host] in
/-- A `usize`'s 8 bytes, from `o` bytes past `a`, are data memory. -/
theorem usize_mapped {d : DataMem} {a : BitVec 64} {o n : Nat} (h : UsizeAt d (a + BitVec.ofNat 64 o) n)
    {i : Nat} (h1 : o ≤ i) (h2 : i < o + 8) : (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  have := h.2 (i - o) (by rw [Lone.length_wordBytes]; omega)
  rw [addr_add, Nat.add_sub_cancel' h1] at this
  rw [this]; rfl

omit [Host] in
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

/-- **The regions off the stack.** -/
theorem offs_ok (h : OctPre S a m0) : ∀ x ∈ offs a, OffOk S a m0 x := by
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, hcr, htab, hgot, -⟩ := pre_parts h
  have htap : TablesApart a.blk (8 * a.be) (twiddleTablesL ++ [(".LCPI635_0", layersShuffleBytes)]) :=
    h.2.2.2.2.2.2.2.2.2.1
  have hc : ∀ x ∈ a.cellRegions, OffOk S a m0 x := fun x hx => by
    obtain ⟨hm, ho, hap⟩ := hcr x hx
    rw [offStack_iff hS0] at ho
    exact ⟨ho.1, hm, ho.2, hap⟩
  intro x hx
  simp only [offs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hc _ (by simp [OctArgs.cellRegions])
  · obtain ⟨-, hnw, hap, hareas⟩ := hgot.1 "memcpy" (by simp)
    unfold Apart at hap
    unfold NoWrap at hnw
    rw [rsp_sub hS0] at hap
    exact ⟨hnw, hgot.mapped (by simp), by dsimp only; omega, hareas (a.blk, 8 * a.be) (by simp)⟩
  · obtain ⟨-, hm, ho, -⟩ := htab _ (List.mem_append_right _ (List.mem_singleton_self _))
    rw [offStack_iff hS0] at ho
    have ha := htap _ (List.mem_append_right _ (List.mem_singleton_self _))
    simp only [layersShuffleBytes, reduceShuffleBytes, List.length_append, List.length_cons,
      List.length_nil] at ho hm ha
    exact ⟨ho.1, hm, ho.2, ha⟩
  rotate_right
  · obtain ⟨ev, tb, hntt, hreg⟩ := h.2.2.2.2.2.2.2.1
    obtain ⟨ho, hap⟩ := hreg (a.self, nttBytes) (by simp [nttRegionsL])
    rw [offStack_iff hS0] at ho
    exact ⟨ho.1, ntt_mapped hntt, ho.2, hap⟩
  all_goals exact hc _ (by simp [OctArgs.cellRegions])

omit [Host] in
/-- A region off the stack and one of the stack's, between `r0 - S` and the return address, are
apart. -/
theorem OffOk.apart {x : BitVec 64 × Nat} (hx : OffOk S a m0 x) {b : BitVec 64} {n : Nat}
    (h1 : (rspOf m0).toNat - S ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m0).toNat + 8) :
    Apart x.1 x.2 b n ∧ Apart b n x.1 x.2 := by
  obtain ⟨-, -, h, -⟩ := hx
  unfold Apart
  omega

/-- A region off the stack is not outer memory. -/
theorem OffOk.not_out (h : OctPre S a m0) (hS : 1600 ≤ S) {x : BitVec 64 × Nat}
    (hx : OffOk S a m0 x) {i : Nat} (hi : i < x.2) : ¬Out S m0 (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, -⟩ := stack_facts h
  have hg := frame_geom (m0 := m0) (by omega)
  obtain ⟨hnw, -, hs, -⟩ := hx
  rw [out_iff hS0 hS, toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] in
/-- A region off the stack keeps its entry bytes. -/
theorem OffOk.same {x : BitVec 64 × Nat} (hx : OffOk S a m0 x) (hS0 : S ≤ (rspOf m0).toNat)
    (hblk : a.blk.toNat + 8 * a.be ≤ 2 ^ 64) {d : MachineData} (hb : OctBase S a m0 d) {i : Nat}
    (hi : i < x.2) : d.dmem.get? (x.1 + BitVec.ofNat 64 i) = m0.dmem.get? (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hnw, -, hs, hap⟩ := hx
  refine hb.2 _ fun hr => hr.elim (fun hr => not_inRange_of hblk ?_ hr) fun hr => ?_
  · unfold Apart at hap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [scratch_iff hS0, toNat_add_ofNat _ _ (by omega)] at hr; omega

/-- The block does not wrap. -/
theorem blk_nw (h : OctPre S a m0) : a.blk.toNat + 8 * a.be ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hnw, -⟩ := pre_parts h
  exact hnw

/-- A word of the captures' regions: its entry value. -/
theorem cell_word (h : OctPre S a m0) {d : MachineData} (hb : OctBase S a m0 d) {x : BitVec 64 × Nat}
    (hx : x ∈ offs a) {o : Nat} (ho : o + 8 ≤ x.2) {v : BitVec 64}
    (hv : (x.1 + BitVec.ofNat 64 o, v) ∈ a.cells) :
    wordOf d.dmem (x.1 + BitVec.ofNat 64 o) 8 = v.toNat := by
  obtain ⟨hS0, -⟩ := stack_facts h
  have hok := offs_ok h x hx
  have hnw := blk_nw h
  have he : wordOf d.dmem (x.1 + BitVec.ofNat 64 o) 8 = wordOf m0.dmem (x.1 + BitVec.ofNat 64 o) 8 :=
    wordOf_congr fun i hi => by rw [addr_add]; exact hok.same hS0 hnw hb (by omega)
  obtain ⟨-, -, -, -, hcells, -⟩ := pre_parts h
  rw [he]
  exact hcells (x.1 + BitVec.ofNat 64 o, v) hv


/-! ## Regions -/

omit [Host] in
/-- A cut's regions are new at an edge (from `p` on) when each is a read-only region off the stack,
or a writable one on the stack or in the block, data memory at the entry and not wrapping; two
writable ones are apart; a writable one is not outer memory; none is born. -/
theorem fresh_gen [Kraken.Labels] {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {p : Nat}
    (hS0 : S ≤ (rspOf m0).toNat) (hS : 1600 ≤ S) (hk : Kept m0.dmem d.dmem)
    (hcls : ∀ r b n, (B.regions g)[r]? = some (b, n) → (r ∈ B.ro ∧ OffOk S a m0 (b, n)) ∨
      (r ∉ B.ro ∧ (((rspOf m0).toNat - S ≤ b.toNat ∧ b.toNat + n ≤ (rspOf m0).toNat + 8) ∨
        (a.blk.toNat ≤ b.toNat ∧ b.toNat + n ≤ a.blk.toNat + 8 * a.be)) ∧
        b.toNat + n ≤ 2 ^ 64 ∧ Mapped m0.dmem b n))
    (hnn : ∀ r r2 b n b2 n2, p ≤ r → r2 ≠ r → (B.regions g)[r]? = some (b, n) →
      (B.regions g)[r2]? = some (b2, n2) → r ∉ B.ro → r2 ∉ B.ro → Apart b n b2 n2)
    (hnout : ∀ r b n, p ≤ r → (B.regions g)[r]? = some (b, n) → r ∉ B.ro → ∀ i < n,
      ¬Out S m0 (b + BitVec.ofNat 64 i))
    (hborn : B.born = []) : Fresh2 m0 d (Out S m0) B g p := by
  have hg := frame_geom (m0 := m0) (by omega)
  have hoff : ∀ {x : BitVec 64 × Nat}, OffOk S a m0 x → ∀ {b n}, (((rspOf m0).toNat - S ≤ b.toNat ∧
      b.toNat + n ≤ (rspOf m0).toNat + 8) ∨ (a.blk.toNat ≤ b.toNat ∧
      b.toNat + n ≤ a.blk.toNat + 8 * a.be)) → Apart x.1 x.2 b n ∧ Apart b n x.1 x.2 := by
    intro x hx b n hp
    obtain ⟨-, -, h, hap⟩ := hx
    unfold Apart at hap ⊢
    omega
  intro r hr b n hb
  rcases hcls r b n hb with ⟨hro, hx⟩ | ⟨hro, hpos, hnw, hm⟩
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
      fun _ => hnout r b n hr hb hro, fun h => by simp [hborn] at h⟩
    rcases hcls r2 b2 n2 hb2 with ⟨-, hx2⟩ | ⟨hro2, -, -, -⟩
    · exact (hoff hx2 hpos).2
    · exact hnn r r2 b n b2 n2 hr hne hb hb2 hro hro2

/-- The frame (region `4`) is not outer memory. -/
theorem frame_not_out (h : OctPre S a m0) (hS : 1600 ≤ S) {i : Nat} (hi : i < 1384) :
    ¬Out S m0 (fBase m0 + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom (m0 := m0) (by omega)
  rw [out_iff hS0 hS, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The frame (region `4`) and the pushes' (region `0`) are apart. -/
theorem frame_apart (h : OctPre S a m0) (hS : 1600 ≤ S) :
    Apart (fBase m0) 1384 (rspOf m0 - BitVec.ofNat 64 48) 56 ∧
      Apart (rspOf m0 - BitVec.ofNat 64 48) 56 (fBase m0) 1384 := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom (m0 := m0) (by omega)
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  unfold Apart
  rw [h48]
  omega

/-- The cut's bounds: the frame's vectors 32-aligned, the table 32-aligned. -/
theorem bnds_ok (h : OctPre S a m0) (hS : 1600 ≤ S) {B : Cut} {g : Nat → BitVec 64}
    {d : MachineData} {ret : BitVec 64} (h4 : (B.env g d ret).base 4 = fBase m0)
    (h3 : (B.env g d ret).base 3 = tabAddr) : ∀ q ∈ bnds, (q.1.eval (B.env g d ret)).toNat < q.2 := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom (m0 := m0) (by omega)
  obtain ⟨-, -, -, htal⟩ := tab_at h
  simp only [tableAlignL] at htal
  have ht : tabAddr.toNat % 32 = 0 := by simpa using htal
  intro q hq
  simp only [bnds, alignFactAt, alignFact, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Sym.eval, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, h4, h3,
      show (32 - 1 : Nat) = 31 from rfl, and31, BitVec.ofInt_natCast] <;>
    first
    | (rw [toNat_add_ofNat _ _ (by omega)]; omega)
    | (rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, BitVec.ofInt_natCast, BitVec.add_zero]; omega)

/-- A load of a captured word, at an alias: its region's base. -/
theorem alias_load {B : Cut} {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64}
    {L : List (BitVec 64 × Nat)} (hR : B.regions g = L) {r1 r off : Nat} {p1 v : BitVec 64}
    (h1 : (L[r1]?).map (·.1) = some p1) (hr : (L[r]?).map (·.1) = some v)
    (hw : wordOf d.dmem (p1 + BitVec.ofNat 64 off) 8 = v.toNat) :
    (Sym.load r1 off 8).eval (B.env g d ret) = (B.env g d ret).base r + BitVec.ofInt 64 0 := by
  show (B.env g d ret).load r1 off 8 = _
  rw [load_eq, base_of hR, base_of hR, h1, hr]
  simp only [Option.getD_some]
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, BitVec.ofInt_natCast, BitVec.add_zero]
  exact ofNat_word hw

/-- **`OctBase` after a leaf** whose writes lie in ranges of the block or of the stack below the
entry RSP. -/
theorem base_step {env : Env} {d d' : MachineData} {Sy : SState} (hb : OctBase S a m0 d)
    (hmem : env.mem0 = d.dmem) (hdf : env.df = d.df) (hwf : env.WFRo) (hm : Match env Sy d')
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : ∀ x, InLim env lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x) :
    OctBase S a m0 d' := by
  refine ⟨hm.df.trans (hdf.trans hb.1), ?_⟩
  have := hm.sameOutside_within hwf hw
  rw [hmem] at this
  exact (hb.2.trans this).mono fun x hx => hx.elim id fun hx => hl x hx

/-- A range of the pushes' frame (region `0`) or of the frame (region `4`) is on the stack. -/
theorem scr_of_inLim (h : OctPre S a m0) (hS : 1600 ≤ S) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56))
    (h4 : env.regions[4]? = some (fBase m0, 1384) ∨ env.regions.length ≤ 4)
    {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 48) ∨ (q.1 = 4 ∧ q.2.2 ≤ 1384)) {x : BitVec 64}
    (hx : InLim env lim x) : scratch m0 S x := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom (m0 := m0) (by omega)
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hx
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

/-! ## From the entry to `c10` -/

/-- No heap. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- At `c10`. -/
def P10 (S : Nat) (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  OctBase S a m0 d ∧ G10 a m0 g

/-- The edge from the entry to `c10`: the frame's base, the captures' pointers. -/
def σE : List (Nat × Sym) :=
  [(20, .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 1384)),
    (21, .load 1 8 8), (22, .load 1 16 8), (25, .load 1 24 8), (26, .load 1 48 8),
    (27, .load 1 56 8), (28, .load 1 64 8)]

omit [Host] in
theorem eEntry : edgeOkF 18 σE entry c10 4 wEntry.S0 [(0, 0, 48)] = true := by heavy_decide

omit [Host] in
theorem cEntry : [(0, 0, 48)].all (covered σE [] entry c10) = true := by decide

/-- **From the entry to `c10`.** -/
theorem entry_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out S m0) NoH c10 (P10 S a m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  have hA := entry_at (k := k) h hS
  have hER : entry.regions (g0 m0) =
      [(rspOf m0 - BitVec.ofNat 64 48, 56), (a.env, 72), (gotAddr "memcpy", 8), (tabAddr, 32)] := by
    have := entry_regions (k := k) (m0 := m0) (d := m0); rw [hrdi] at this; exact this
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hb := base_step (lim := [(0, 0, 48)]) hA.p rfl rfl hA.wf hm (by heavy_decide)
    fun x hx => .inr (scr_of_inLim h hS (by show (entry.regions (g0 m0))[0]? = _; rw [hER]; rfl)
      (.inr (by show (entry.regions (g0 m0)).length ≤ 4; rw [hER]; simp)) (by decide) hx)
  let env := entry.envAt k (g0 m0) m0
  have e0 : env.base 0 = rspOf m0 - BitVec.ofNat 64 48 := by
    rw [show env.base 0 = _ from base_of hER 0]; rfl
  have ecell : ∀ (o : Nat) (v : BitVec 64), (a.env + BitVec.ofNat 64 o, v) ∈ a.cells → o + 8 ≤ 72 →
      (Sym.load 1 o 8).eval env = v := fun o v hv ho => by
    show env.load 1 o 8 = v
    rw [load_eq, show env.base 1 = a.env from by rw [show env.base 1 = _ from base_of hER 1]; rfl]
    exact ofNat_word (cell_word h (d := m0) ⟨(pre_parts h).1, SameOutside.refl _ _⟩
      (x := (a.env, 72)) (by simp [offs]) ho hv)
  have hG : G10 a m0 (gOf σE env) := by
    refine ⟨g0_18 (m0 := m0), g0_19 (m0 := m0), ?_, ecell 8 _ (by simp [OctArgs.cells]) (by omega),
      ecell 16 _ (by simp [OctArgs.cells]) (by omega), ecell 24 _ (by simp [OctArgs.cells]) (by omega),
      ecell 48 _ (by simp [OctArgs.cells]) (by omega), ecell 56 _ (by simp [OctArgs.cells]) (by omega),
      ecell 64 _ (by simp [OctArgs.cells]) (by omega)⟩
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 (env.base 0 + BitVec.ofInt 64 0) _) _ = _
    rw [e0]
    simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, fBase, fTop, Sym.eval]
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, BitVec.ofInt_natCast, BitVec.add_zero]
  have hR : c10.regions (gOf σE env) = R10 a m0 := by
    obtain ⟨g18, g19, g20, g21, g22, g25, g26, g27, g28⟩ := hG
    show [(gOf σE env 17, 56), (gOf σE env 5, 72), (gOf σE env 18, 8), (gOf σE env 19, 32),
      (gOf σE env 20, 1384), (gOf σE env 21, 8), (gOf σE env 22, 16), (gOf σE env 25, 8),
      (gOf σE env 26, 16), (gOf σE env 27, 8), (gOf σE env 28, 8)] = _
    rw [g18, g19, g20, g21, g22, g25, g26, g27, g28,
      show gOf σE env 17 = g0 m0 17 from rfl, show gOf σE env 5 = g0 m0 5 from rfl, g0_17,
      show (5 : Nat) = Reg64.rdi.idx from rfl, g0_reg, show m0.regs.get64 .rdi = a.env from hrdi]
    rfl
  have hk : Kept m0.dmem st'.data.dmem := hm.kept_ro hA.wf
  have ho := offs_ok h
  refine .done _ ⟨_, hA.nextF (B := c10) hm hpc (k0 := 18) (σ := σE) (p := 4) (lim := [(0, 0, 48)])
    eEntry ?_ ?_ (bnds_ok h hS (base_of hR 4) (base_of hR 3))
    (fun x hx => hx.elim (fun hx => .inl (covered_all (ex := []) (fun _ _ => rfl) cEntry hx))
      fun hx => hx.elim) ⟨hb, hG⟩⟩
  · have hg := frame_geom (m0 := m0) (by omega)
    have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
    have hlen : ∀ {r b n}, (c10.regions (gOf σE env))[r]? = some (b, n) → r < 11 := fun hb =>
      regions_lt (B := c10.toCut) hb
    refine fresh_gen (a := a) hS0 hS hk (fun r b n hb => ?_)
      (fun r r2 b n b2 n2 hr hne hb hb2 hro hro2 => ?_) (fun r b n hr hb hro i hi => ?_) rfl
    · have hb' := hb
      rw [hR] at hb'
      have hoff : ∀ x ∈ offs a, (b, n) = x → OffOk S a m0 (b, n) := fun x hx he => he ▸ ho x hx
      match r, hb' with
      | 0, hb' =>
        cases hb'
        exact .inr ⟨by decide, .inl (by rw [h48]; omega), by rw [h48]; omega,
          stack_mapped h (by rw [h48]; omega) (by rw [h48]; omega)⟩
      | 1, hb' => cases hb'; exact .inl ⟨by decide, hoff _ (by simp [offs]) rfl⟩
      | 2, hb' => cases hb'; exact .inl ⟨by decide, hoff _ (by simp [offs]) rfl⟩
      | 3, hb' => cases hb'; exact .inl ⟨by decide, hoff _ (by simp [offs]) rfl⟩
      | 4, hb' =>
        cases hb'
        exact .inr ⟨by decide, .inl (by omega), by omega, stack_mapped h (by omega) (by omega)⟩
      | 5, hb' => cases hb'; exact .inl ⟨by decide, hoff _ (by simp [offs]) rfl⟩
      | 6, hb' => cases hb'; exact .inl ⟨by decide, hoff _ (by simp [offs]) rfl⟩
      | 7, hb' => cases hb'; exact .inl ⟨by decide, hoff _ (by simp [offs]) rfl⟩
      | 8, hb' => cases hb'; exact .inl ⟨by decide, hoff _ (by simp [offs]) rfl⟩
      | 9, hb' => cases hb'; exact .inl ⟨by decide, hoff _ (by simp [offs]) rfl⟩
      | 10, hb' => cases hb'; exact .inl ⟨by decide, hoff _ (by simp [offs]) rfl⟩
      | r + 11, hb' => exact absurd (hlen hb) (by omega)
    · have h1 := hlen hb
      have h2 := hlen hb2
      have hro' : r ∉ [1, 2, 3, 5, 6, 7, 8, 9, 10] := hro
      have hro2' : r2 ∉ [1, 2, 3, 5, 6, 7, 8, 9, 10] := hro2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hro' hro2'
      obtain rfl : r = 4 := by omega
      obtain rfl : r2 = 0 := by omega
      rw [hR] at hb hb2
      cases hb
      cases hb2
      exact (frame_apart h hS).1
    · have h1 := hlen hb
      have hro' : r ∉ [1, 2, 3, 5, 6, 7, 8, 9, 10] := hro
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hro'
      obtain rfl : r = 4 := by omega
      rw [hR] at hb
      cases hb
      exact frame_not_out h hS hi
  · intro q hq
    simp only [c10, cellAl11, List.mem_cons, List.not_mem_nil, or_false] at hq
    have hw : ∀ (o : Nat) (v : BitVec 64), (a.env + BitVec.ofNat 64 o, v) ∈ a.cells → o + 8 ≤ 72 →
        wordOf st'.data.dmem (a.env + BitVec.ofNat 64 o) 8 = v.toNat := fun o v hv ho =>
      cell_word h hb (x := (a.env, 72)) (by simp [offs]) ho hv
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact alias_load hR rfl rfl (hw _ _ (by simp [OctArgs.cells]) (by omega))


/-- The regions `R14`: read-only ones off the stack, the pushes' frame and the frame on it. -/
theorem cls14 (h : OctPre S a m0) (hS : 1600 ≤ S) {B : Cut2} {g : Nat → BitVec 64}
    (hR : ∀ r < 14, (B.regions g)[r]? = (R14 a m0)[r]?)
    (hro : ∀ r < 14, r ∈ B.ro ↔ r ≠ 0 ∧ r ≠ 4) {r : Nat} {b : BitVec 64} {n : Nat} (hr : r < 14)
    (hb : (B.regions g)[r]? = some (b, n)) :
    (r ∈ B.ro ∧ OffOk S a m0 (b, n)) ∨
      (r ∉ B.ro ∧ (((rspOf m0).toNat - S ≤ b.toNat ∧ b.toNat + n ≤ (rspOf m0).toNat + 8) ∨
        (a.blk.toNat ≤ b.toNat ∧ b.toNat + n ≤ a.blk.toNat + 8 * a.be)) ∧
        b.toNat + n ≤ 2 ^ 64 ∧ Mapped m0.dmem b n) := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom (m0 := m0) (by omega)
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have ho := offs_ok h
  rw [hR r hr] at hb
  have hoff : ∀ x ∈ offs a, (b, n) = x → r ≠ 0 ∧ r ≠ 4 → r ∈ B.ro ∧ OffOk S a m0 (b, n) :=
    fun x hx he hr' => ⟨(hro r hr).mpr hr', he ▸ ho x hx⟩
  match r, hb with
  | 0, hb =>
    cases hb
    exact .inr ⟨by rw [hro 0 (by omega)]; simp, .inl (by rw [h48]; omega), by rw [h48]; omega,
      stack_mapped h (by rw [h48]; omega) (by rw [h48]; omega)⟩
  | 4, hb =>
    cases hb
    exact .inr ⟨by rw [hro 4 (by omega)]; simp, .inl (by omega), by omega,
      stack_mapped h (by omega) (by omega)⟩
  | 1, hb => cases hb; exact .inl (hoff _ (by simp [offs]) rfl (by omega))
  | 2, hb => cases hb; exact .inl (hoff _ (by simp [offs]) rfl (by omega))
  | 3, hb => cases hb; exact .inl (hoff _ (by simp [offs]) rfl (by omega))
  | 5, hb => cases hb; exact .inl (hoff _ (by simp [offs]) rfl (by omega))
  | 6, hb => cases hb; exact .inl (hoff _ (by simp [offs]) rfl (by omega))
  | 7, hb => cases hb; exact .inl (hoff _ (by simp [offs]) rfl (by omega))
  | 8, hb => cases hb; exact .inl (hoff _ (by simp [offs]) rfl (by omega))
  | 9, hb => cases hb; exact .inl (hoff _ (by simp [offs]) rfl (by omega))
  | 10, hb => cases hb; exact .inl (hoff _ (by simp [offs]) rfl (by omega))
  | 11, hb => cases hb; exact .inl (hoff _ (by simp [offs]) rfl (by omega))
  | 12, hb => cases hb; exact .inl (hoff _ (by simp [offs]) rfl (by omega))
  | 13, hb => cases hb; exact .inl (hoff _ (by simp [offs]) rfl (by omega))

/-! ## From `c10` to `c11` -/

/-- At `c11` and the cuts after it. -/
def P11 (S : Nat) (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  OctBase S a m0 d ∧ G11 a m0 g

omit [Host] in
/-- `c10`'s regions. -/
theorem c10_R [Kraken.Labels] {g : Nat → BitVec 64} (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48)
    (h5 : g 5 = a.env) (hG : G10 a m0 g) : c10.regions g = R10 a m0 := by
  obtain ⟨g18, g19, g20, g21, g22, g25, g26, g27, g28⟩ := hG
  show [(g 17, 56), (g 5, 72), (g 18, 8), (g 19, 32), (g 20, 1384), (g 21, 8), (g 22, 16), (g 25, 8),
    (g 26, 16), (g 27, 8), (g 28, 8)] = _
  rw [h17, h5, g18, g19, g20, g21, g22, g25, g26, g27, g28]
  rfl

omit [Host] in
/-- The regions of a cut with `rs14`'s. -/
theorem rs14_R [Kraken.Labels] {B : Cut} (hB : B.rs = rs14) {g : Nat → BitVec 64}
    (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48) (h5 : g 5 = a.env) (hG : G11 a m0 g) :
    B.regions g = R14 a m0 := by
  obtain ⟨⟨g18, g19, g20, g21, g22, g25, g26, g27, g28⟩, g23, g24, g29⟩ := hG
  show B.rs.map (fun p => (g p.1, p.2)) = _
  rw [hB]
  show [(g 17, 56), (g 5, 72), (g 18, 8), (g 19, 32), (g 20, 1384), (g 21, 8), (g 22, 16), (g 25, 8),
    (g 26, 16), (g 27, 8), (g 28, 8), (g 23, 8), (g 24, 8), (g 29, 48)] = _
  rw [h17, h5, g18, g19, g20, g21, g22, g25, g26, g27, g28, g23, g24, g29]
  rfl

/-- The edge from `c10` to `c11`: `sub`'s and `num_blocks`' pointers, words of `global`'s region,
and `self`, a word of the captures. -/
def σ11 : List (Nat × Sym) := [(23, .load 6 0 8), (24, .load 6 8 8), (29, .load 1 0 8)]

omit [Host] in
theorem e10 : edgeOkF 18 σ11 c10 c11 11 w10.S0 [(4, 0, 1384)] = true := by heavy_decide

omit [Host] in
theorem c10c : (c10.dirty ++ [(4, 0, 1384)]).all (covered σ11 [] c10 c11) = true := by decide

/-- **From `c10` to `c11`.** -/
theorem c10_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out S m0) NoH c10 (P10 S a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out S m0) NoH c11 (P11 S a m0) g st) st := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  obtain ⟨hb0, hG⟩ := hA.p
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hA.fixed.base_eq
  have h5 : g 5 = a.env := (hA.fixed.regs .rdi).trans hrdi
  have hRA := c10_R h17 h5 hG
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w10 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hb := base_step (lim := [(4, 0, 1384)]) hb0 rfl rfl hA.wf hm (by heavy_decide)
    fun x hx => .inr (scr_of_inLim h hS (by rw [show (c10.envAt k g st.data).regions = _ from hRA]; rfl)
      (.inl (by rw [show (c10.envAt k g st.data).regions = _ from hRA]; rfl)) (by decide) hx)
  let env := c10.envAt k g st.data
  have hw : ∀ (o : Nat) (v : BitVec 64), (a.pGlobal + BitVec.ofNat 64 o, v) ∈ a.cells → o + 8 ≤ 16 →
      ∀ d : MachineData, OctBase S a m0 d → wordOf d.dmem (a.pGlobal + BitVec.ofNat 64 o) 8 = v.toNat :=
    fun o v hv ho d hd => cell_word h hd (x := (a.pGlobal, 16)) (by simp [offs]) ho hv
  have ecell : ∀ (o : Nat) (v : BitVec 64), (a.pGlobal + BitVec.ofNat 64 o, v) ∈ a.cells → o + 8 ≤ 16 →
      (Sym.load 6 o 8).eval env = v := fun o v hv ho => by
    show env.load 6 o 8 = v
    rw [load_eq, show env.base 6 = a.pGlobal from by rw [show env.base 6 = _ from base_of hRA 6]; rfl]
    exact ofNat_word (hw o v hv ho _ hb0)
  have hself : (Sym.load 1 0 8).eval env = a.self := by
    show env.load 1 0 8 = a.self
    rw [load_eq, show env.base 1 = a.env from by rw [show env.base 1 = _ from base_of hRA 1]; rfl]
    exact ofNat_word (cell_word h hb0 (x := (a.env, 72)) (by simp [offs]) (by omega)
      (by rw [BitVec.add_zero]; simp [OctArgs.cells]))
  have hG' : G11 a m0 (gOf σ11 env) :=
    ⟨hG, ecell 0 _ (by simp [OctArgs.cells]) (by omega), ecell 8 _ (by simp [OctArgs.cells]) (by omega),
      hself⟩
  have hR : c11.regions (gOf σ11 env) = R14 a m0 := rs14_R rfl h17 h5 hG'
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st'.data.dmem := hA.kept.trans hk
  have ho := offs_ok h
  refine .done _ ⟨_, hA.nextF (B := c11) hm hpc (k0 := 18) (σ := σ11) (p := 11) (lim := [(4, 0, 1384)])
    e10 ?_ ?_ (bnds_ok h hS (base_of hR 4) (base_of hR 3))
    (fun x hx => hx.elim (fun hx => .inl (covered_all (ex := []) (fun _ _ => rfl) c10c hx))
      fun hx => hx.elim) ⟨hb, hG'⟩⟩
  · have hlen : ∀ {r b n}, (c11.regions (gOf σ11 env))[r]? = some (b, n) → r < 14 := fun hb =>
      regions_lt (B := c11.toCut) hb
    have hro : ∀ r < 14, r ∈ c11.ro ↔ r ≠ 0 ∧ r ≠ 4 := by decide
    refine fresh_gen (a := a) hS0 hS hk0 (fun r b n hb => cls14 h hS (fun r _ => by rw [hR]) hro
      (hlen hb) hb) (fun r r2 b n b2 n2 hr hne hb hb2 hro1 hro2 => ?_)
      (fun r b n hr hb hro1 i hi => ?_) rfl
    · have := hlen hb; rw [hro r this] at hro1; omega
    · have := hlen hb; rw [hro r this] at hro1; omega
  · intro q hq
    simp only [c11, cellAl, cellAl11, List.mem_cons, List.not_mem_nil, or_false,
      List.cons_append, List.nil_append] at hq
    have hwe : ∀ (o : Nat) (v : BitVec 64), (a.env + BitVec.ofNat 64 o, v) ∈ a.cells → o + 8 ≤ 72 →
        wordOf st'.data.dmem (a.env + BitVec.ofNat 64 o) 8 = v.toNat := fun o v hv ho =>
      cell_word h hb (x := (a.env, 72)) (by simp [offs]) ho hv
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    iterate 6 exact alias_load hR rfl rfl (hwe _ _ (by simp [OctArgs.cells]) (by omega))
    iterate 2 exact alias_load hR rfl rfl (hw _ _ (by simp [OctArgs.cells]) (by omega) _ hb)
    exact alias_load hR rfl rfl (hwe 0 _ (by rw [BitVec.add_zero]; simp [OctArgs.cells]) (by omega))


end

end

end ProverAsm.Commit.X64.RunLayers.Oct
