module

public import ProverAsm.Bus.X64.Balance.Call
public import ProverAsm.Bus.X64.Balance.Bounded
public import ProverAsm.Contract.Bus.LeafLayout

/-!
# `leaf::prove_balance`: `layout`'s precondition at its three calls

`let layouts = [layout(push), layout(pull), layout(count)]`: call `l` (`0`, `1`, `2`) takes the side's blocks
(`sideBs`), at RSI and RDX the entry's slice and its length (`sideP`, the ghosts `sG l` and `lG l`), and the frame's
32 bytes at `1304 + 32 l` of the frame region (`slotA`) at RDI. `layout_pre` gives `LeafLayoutPre` at the call from
the runtime there (`RtAt`), the inputs and the tables as at the entry:

- the blocks' `kappa`s from the inputs (`BlocksAt`, `kappas_of_blocks`), their bounds from `LayoutBounded`;
- the slot and the slice off the callee's stack, none of the runtime's, apart (`Regions`), the slice from
  `BalancePre`'s regions (`balanceBlocks`);
- `stack_offsets`' constant pools (`PoolsAt`) from the tables `balanceRodata` (`RodataPre`, `RodataSafe`) and their
  regions in `BalancePre`'s.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.LeafLayout ProverAsm.Bus.X64
open ProverAsm.Model.Bus.Balance
open ProverAsm.Bus.X64.LayoutOf.StackOffsets (PoolsAt poolWords labelAddr stackOffsetsGot)
open ProverAsm.Statement.Bus (balanceRodata wordsLE)
open ProverAsm.Statement (tableRegions TablesAt TableAt RodataSafe tableAlign)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

@[expose] public section

/-! ## The sides -/

/-- Side `l`'s blocks: `push`, `pull`, `count`. -/
def sideBs (a : BalanceArgs) : Nat → List Block
  | 0 => (sidesOf a.L).1
  | 1 => (sidesOf a.L).2.1
  | _ => (sidesOf a.L).2.2

/-- Side `l`'s slice at the entry: RSI, RCX, R9. -/
def sideP (m0 : MachineData) : Nat → BitVec 64
  | 0 => reg m0 .rsi
  | 1 => reg m0 .rcx
  | _ => reg m0 .r9

/-- The ghosts of side `l`'s slice and of its length: RSI and RDX, RCX and R8, R9 and the first stack argument. -/
def sG : Nat → Nat
  | 0 => 4
  | 1 => 2
  | _ => 9

def lG : Nat → Nat
  | 0 => 3
  | 1 => 8
  | _ => 23

/-- Layout `l`'s 32 bytes in the frame: `1304 + 32 l` of the frame region, `1296 + 32 l (%rsp)`. -/
def slotA (m0 : MachineData) (l : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (1304 + 32 * l)

theorem side_blocks {a : BalanceArgs} {m0 : MachineData} {d : DataMem} (hin : a.InputsAt m0 d) {l : Nat}
    (hl : l < 3) : BlocksAt d (sideP m0 l) (sideBs a l) := by
  obtain ⟨h0, -, h1, -, h2, -⟩ := hin
  interval_cases l
  exacts [h0, h1, h2]

theorem side_mem {a : BalanceArgs} {m0 : MachineData} {l : Nat} (hl : l < 3) :
    (sideP m0 l, 40 * (sideBs a l).length) ∈ balanceBlocks m0 a := by
  interval_cases l <;> simp [balanceBlocks, sideP, sideBs]

theorem side_bounded {a : BalanceArgs} (h : LayoutBounded a.L) {l : Nat} (hl : l < 3) :
    (∀ b ∈ sideBs a l, b.kappa < 64) ∧ ((sideBs a l).map fun b ↦ 2 ^ b.kappa).sum < 2 ^ 64 :=
  kappas_bounded h _ (by interval_cases l <;> simp [sideBs])

/-! ## Bytes -/

/-- A `usize`'s bytes are data memory. -/
theorem usize_some {d : DataMem} {x : BitVec 64} {v : Nat} (hu : UsizeAt d x v) {t : Nat} (ht : t < 8) :
    (d.get? (x + BitVec.ofNat 64 t)).isSome := by
  rw [bytes_of_usizeAt hu t ht]; rfl

/-- **The blocks' `kappa`s**: a slice of `Block`s holds its `kappa`s, its bytes data memory. -/
theorem kappas_of_blocks {d : DataMem} {p : BitVec 64} {bs : List Block} (hb : BlocksAt d p bs) :
    KappasAt d p bs := by
  refine ⟨hb.1, fun j hj => ?_, fun i hi => ?_⟩
  · have hi : j / 40 < bs.length := by omega
    obtain ⟨⟨q, ⟨cap, h0, h8, h16, -⟩, -⟩, h24, h32⟩ := hb.2 (j / 40) hi
    have key : ∀ (o : Nat) (v : Nat), o = j % 40 / 8 →
        UsizeAt d (off (off p (40 * (j / 40))) (8 * o)) v → (d.get? (p + BitVec.ofNat 64 j)).isSome := by
      intro o v ho hu
      have := usize_some hu (t := j % 8) (by omega)
      have e : off (off p (40 * (j / 40))) (8 * o) + BitVec.ofNat 64 (j % 8) = p + BitVec.ofNat 64 j := by
        simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        omega
      rwa [e] at this
    have hc : j % 40 / 8 = 0 ∨ j % 40 / 8 = 1 ∨ j % 40 / 8 = 2 ∨ j % 40 / 8 = 3 ∨ j % 40 / 8 = 4 := by omega
    rcases hc with hc | hc | hc | hc | hc
    · exact key 0 cap hc.symm (by simpa [off] using h0)
    · exact key 1 _ hc.symm h8
    · exact key 2 _ hc.symm h16
    · exact key 3 _ hc.symm h24
    · exact key 4 _ hc.symm h32
  · have := (hb.2 i hi).2.1
    simpa only [off, BitVec.add_assoc, ← BitVec.ofNat_add] using this

theorem length_wordsLE (ws : List Nat) : (wordsLE ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [wordsLE, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih, NativeRustc.length_wordBytes]
    omega

/-- **Words from their little-endian bytes.** -/
theorem usizesAt_of_wordsLE {d : DataMem} {ws : List Nat} :
    ∀ {a : BitVec 64}, BytesAt d a (wordsLE ws) → NoWrap a (8 * ws.length) → (∀ w ∈ ws, w < 2 ^ 64) →
      UsizesAt d a ws := by
  induction ws with
  | nil => exact fun _ hnw _ => ⟨hnw, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons w ws ih =>
    intro a hb hnw hlt
    have hb' : BytesAt d a (LeanVM.Protocol.KeccakHash.wordBytes w.toUInt64 ++ wordsLE ws) := hb
    have hw : UsizeAt d a w := ⟨hlt w List.mem_cons_self, fun i hi => by
      have := hb' i (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hi] at this⟩
    have hr : BytesAt d (a + BitVec.ofNat 64 8) (wordsLE ws) := fun i hi => by
      have := hb' (8 + i) (by rw [List.length_append, NativeRustc.length_wordBytes]; omega)
      rw [List.getElem_append_right (by rw [NativeRustc.length_wordBytes]; omega)] at this
      simp only [NativeRustc.length_wordBytes, Nat.add_sub_cancel_left] at this
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold NoWrap at hnw
    simp only [List.length_cons] at hnw
    have ih' := ih hr (by
      unfold NoWrap
      rcases Nat.eq_zero_or_pos ws.length with h0 | hpos
      · rw [h0]; have := (a + BitVec.ofNat 64 8).isLt; omega
      · rw [toNat_add_ofNat _ _ (by omega)]; omega)
      fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    refine ⟨by unfold NoWrap; simp only [List.length_cons]; omega, fun i hi => ?_⟩
    match i, hi with
    | 0, _ => simpa [off] using hw
    | i + 1, hi =>
      have := ih'.2 i (by simp at hi; omega)
      simp only [List.getElem_cons_succ]
      simpa only [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * i = 8 * (i + 1) by omega] using this

/-! ## The tables -/

/-- `stack_offsets`' constant pools, as tables. -/
def poolRows : List (Label × List UInt8) := poolWords.map fun p ↦ (p.1, wordsLE p.2)

theorem poolRows_infix : poolRows <:+: balanceRodata :=
  ⟨balanceRodata.take 18, balanceRodata.drop 23, rfl⟩

/-- Two ranges apart, the other way round. -/
theorem apart_flip {x y : BitVec 64} {n m : Nat} (h : Apart x n y m) : Apart y m x n := by
  unfold Apart at h ⊢; omega

theorem poolWords_pos : ∀ q ∈ poolWords, 0 < q.2.length := by decide

theorem poolWords_lt : ∀ p ∈ poolWords, ∀ w ∈ p.2, w < 2 ^ 64 := by decide

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

theorem pre_tables (h : BalancePre rt S σ0 T pool wp cell sc a m0) : TablesAt m0 S balanceRodata := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨ht, -⟩, -⟩ := h
  exact ht

theorem pre_scratch (h : BalancePre rt S σ0 T pool wp cell sc a m0) :
    RegionsApart (sc.regions T) (preRs m0 a ++ balanceBlocks m0 a ++ tableRegions balanceRodata) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ := h
  exact fun p hp hq => hs p hp (hq.elim fun r hr => ⟨r, List.mem_append_left _ hr.1, hr.2⟩)

theorem pre_safe (h : BalancePre rt S σ0 T pool wp cell sc a m0) :
    RodataSafe σ0 pool wp T m0.dmem (tableRegions balanceRodata ++ ProverAsm.Statement.Bus.X64.busShared) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ := h
  exact hs

theorem pre_inputs (h : BalancePre rt S σ0 T pool wp cell sc a m0) {d : DataMem}
    (hd : ∀ p, a.inputs p → d.get? p = m0.dmem.get? p) : a.InputsAt m0 d := by
  obtain ⟨-, -, -, -, -, -, -, -, hc, -⟩ := h
  exact hc d hd

theorem pre_bounded (h : BalancePre rt S σ0 T pool wp cell sc a m0) : LayoutBounded a.L := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hb, -⟩ := h
  exact hb

/-- A table's region. -/
theorem table_mem {t : Label × List UInt8} (ht : t ∈ balanceRodata) :
    ((Kraken.Labels.label! t.1).toBitVec, t.2.length) ∈ tableRegions balanceRodata :=
  List.mem_map.mpr ⟨t, ht, rfl⟩

/-- A byte on the entry's stack or its return address: data memory then, none of the runtime's. -/
theorem ret_entry (h : BalancePre rt S σ0 T pool wp cell sc a m0) {x : BitVec 64} (hx : scratchRet m0 S x) :
    (m0.dmem.get? x).isSome ∧ ¬σ0.own x := by
  have hrt := pre_rt h
  obtain ⟨hS0, hS1⟩ := stack_facts h
  refine ⟨?_, hrt.2.2.2.1 x hx⟩
  unfold scratchRet at hx
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at hx
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := x) (n := S + 8)
    (by rw [toNat_sub_ofNat hS0]; omega) (by rw [toNat_sub_ofNat hS0]; omega)
  exact hrt.1.2.2 i hi

/-- **The slot's bytes**: the frame's, data memory at the entry, none of the runtime's, on the entry's stack. -/
theorem slot_facts (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {l : Nat} (hl : l < 3) {i : Nat}
    (hi : i < 32) :
    (m0.dmem.get? (slotA m0 l + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (slotA m0 l + BitVec.ofNat 64 i) ∧
      scratchRet m0 S (slotA m0 l + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  have he : slotA m0 l + BitVec.ofNat 64 i = rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (1304 + 32 * l + i) := by
    simp only [slotA, BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨hm, hn, -⟩ := frame_entry h hS (i := 1304 + 32 * l + i) (by omega)
  rw [he]
  refine ⟨hm, hn, ?_⟩
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0,
    toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
  omega

/-- The slot does not wrap and lies `1304 + 32 l` into the frame. -/
theorem slot_toNat (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {l : Nat} (hl : l < 3) :
    (slotA m0 l).toNat = (rspOf m0).toNat - fsz + 1304 + 32 * l := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  unfold slotA
  rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
  omega

/-- **`stack_offsets`' constant pools** at a call of `layout`, from the tables as at the entry. -/
theorem pools_at (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) (hSr : Sr + fsz ≤ S)
    {σ : RtState} {d : MachineData} (hrt : RtAt rt σ0 m0 σ d) (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz)
    (hk : ∀ t ∈ balanceRodata, ∀ i < t.2.length, d.dmem.get? ((Kraken.Labels.label! t.1).toBitVec + BitVec.ofNat 64 i) =
      m0.dmem.get? ((Kraken.Labels.label! t.1).toBitVec + BitVec.ofNat 64 i))
    {l : Nat} (hl : l < 3) {p : BitVec 64} {n : Nat} (hpn : (p, n) ∈ balanceBlocks m0 a) :
    PoolsAt σ Sr [(slotA m0 l, 32), (p, n)] d := by
  have hrow : ∀ q ∈ poolWords, (q.1, wordsLE q.2) ∈ balanceRodata := fun q hq =>
    poolRows_infix.subset (List.mem_map.mpr ⟨q, hq, rfl⟩)
  have hfz : fsz = 2464 := rfl
  have hpw : (tableRegions poolRows).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 :=
    (List.pairwise_append.mp (pre_regs h).2).2.1.sublist (poolRows_infix.sublist.map _)
  unfold PoolsAt labelAddr
  refine ⟨fun q hq => ?_, ?_, ?_⟩
  · have hpre := (pre_regs h).1 _ (List.mem_append_right _ (table_mem (hrow q hq)))
    simp only [length_wordsLE] at hpre
    obtain ⟨hoff, hown, hgot⟩ := hpre
    have hb := (pre_tables h _ (hrow q hq)).1.1
    simp only at hb
    have hnw := hoff.1
    unfold NoWrap at hnw
    refine ⟨usizesAt_of_wordsLE (fun i hi => ?_) hoff.1 (poolWords_lt q hq), offStack_callee h hSr hd hoff,
      fun x hx => ?_, fun l' hl' => ?_, fun i hi => entry_not_own hrt ?_ (hown i hi)⟩
    · have := hk _ (hrow q hq) i hi
      simp only at this
      rw [this]; exact hb i hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact offStack_slot h hS hoff (o := 1304 + 32 * l) (w := 32) (by omega)
      · have := tables_apart h (List.mem_append_right _ hpn) (table_mem (hrow q hq))
        simp only [length_wordsLE] at this
        exact apart_flip this
    · have hpos : 0 < 8 * q.2.length := by have := poolWords_pos q hq; omega
      have hsym : l' ∈ runtimeSyms := by
        simp only [stackOffsetsGot, List.mem_cons, List.not_mem_nil, or_false] at hl'
        rcases hl' with rfl | rfl | rfl | rfl <;> simp [runtimeSyms]
      exact apart_flip (slot_apart hoff.1 hpos fun i hi => hgot l' hsym i hi)
    · have := hb i (by rw [length_wordsLE]; exact hi)
      unfold off
      rw [this]; rfl
  · have := List.pairwise_map.mp (List.pairwise_map.mp hpw)
    refine this.imp fun {x y} hxy => ?_
    simpa only [length_wordsLE] using hxy
  · have := (pre_tables h _ (hrow _ (by simp [poolWords] : (".LCPI1167_0", [0, 1, 2, 3]) ∈ poolWords))).1.2
    have ha : tableAlign ".LCPI1167_0" = 32 := by decide
    rw [ha] at this
    exact this

/-- **`layout`'s precondition at call `l`**: the runtime at `σ` there, the callee entered at the frame's base with
`Sr` bytes of stack, RDI the slot, RSI and RDX side `l`'s slice and its length, the inputs and the tables as at the
entry. -/
theorem layout_pre (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) (hSr : Sr + fsz ≤ S)
    {σ : RtState} {d : MachineData} (hrt : RtAt rt σ0 m0 σ d) (hk0 : Kept m0.dmem d.dmem)
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {l : Nat} (hl : l < 3) (hrdi : reg d .rdi = slotA m0 l)
    (hrsi : reg d .rsi = sideP m0 l) (hrdx : (reg d .rdx).toNat = (sideBs a l).length) (hdf : d.df = false)
    (hinp : ∀ p, a.inputs p → d.dmem.get? p = m0.dmem.get? p)
    (htab : ∀ t ∈ balanceRodata, ∀ i < t.2.length,
      d.dmem.get? ((Kraken.Labels.label! t.1).toBitVec + BitVec.ofNat 64 i) =
        m0.dmem.get? ((Kraken.Labels.label! t.1).toBitVec + BitVec.ofNat 64 i)) :
    LeafLayoutPre rt Sr σ (sideBs a l) d := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  have hbs0 := side_blocks (pre_inputs h (d := m0.dmem) fun _ _ => rfl) hl
  have hkap0 := kappas_of_blocks hbs0
  have hreg := (pre_regs h).1 _ (List.mem_append_left _ (List.mem_append_right _ (side_mem (a := a) (m0 := m0) hl)))
  have hst := slot_toNat h hS hl
  unfold LeafLayoutPre
  dsimp only
  rw [hrdi, hrsi]
  refine ⟨callee_rtPre h hSr hd hk0 hrt, fun i hi => hk0 _ (slot_facts h hS hl hi).1,
    kappas_of_blocks (side_blocks (pre_inputs h hinp) hl), hrdx, (side_bounded (pre_bounded h) hl).1,
    (side_bounded (pre_bounded h) hl).2, ⟨fun r hr => ?_, ?_⟩, pools_at h hS hSr hrt hd htab hl (side_mem hl), hdf⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨⟨by unfold NoWrap; rw [hst]; omega, ?_⟩, fun i hi => entry_not_own hrt (slot_facts h hS hl hi).1
        (slot_facts h hS hl hi).2.1, fun l' hl' i hi hin => ?_⟩
      · unfold Apart
        rw [hd, toNat_sub_ofNat (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega), hst]
        omega
      · rw [inRange_iff (by rw [hst]; omega), hst] at hin
        obtain ⟨j, hj, he⟩ := addr_of_range (b := slotA m0 l) (a := gotAddr l' + BitVec.ofNat 64 i) (n := 32)
          (by rw [hst]; omega) (by rw [hst]; omega)
        exact (pre_rt h).2.2.2.2.2 l' hl' i hi (he ▸ (slot_facts h hS hl hj).2.2)
    · exact ⟨offStack_callee h hSr hd hreg.1, fun i hi => entry_not_own hrt (hkap0.2.1 i hi) (hreg.2.1 i hi),
        hreg.2.2⟩
  · exact List.pairwise_pair.mpr (apart_flip (offStack_slot h hS hreg.1 (o := 1304 + 32 * l) (w := 32) (by omega)))

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **A table's byte is kept by a cut** whose regions begin with the start's and whose dirty ranges lie in the
frame, the result or a born region: none of the runtime's, the scratches', the pool's, off the stack, apart from the
stack arguments and the result. -/
theorem table_kept (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c P g st) {rest : List (Nat × Nat)}
    (hrs : c.rs = rsF ++ rest) (hl : c.labels = labsF)
    (hd : ∀ q ∈ c.dirty, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) ∨
      (q.1 ∈ c.born ∧ ∃ j n, c.rs[q.1]? = some (j, n) ∧ q.2.2 ≤ n))
    {t : Label × List UInt8} (ht : t ∈ balanceRodata) {i : Nat} (hi : i < t.2.length) :
    st.data.dmem.get? ((Kraken.Labels.label! t.1).toBitVec + BitVec.ofNat 64 i) =
      m0.dmem.get? ((Kraken.Labels.label! t.1).toBitVec + BitVec.ofNat 64 i) := by
  have hy := table_mem ht
  have hyL : ((Kraken.Labels.label! t.1).toBitVec, t.2.length) ∈
      preRs m0 a ++ balanceBlocks m0 a ++ tableRegions balanceRodata := List.mem_append_right _ hy
  obtain ⟨hoff, hown, -⟩ := (pre_regs h).1 _ hyL
  have hnw := hoff.1
  unfold NoWrap at hnw
  dsimp only at hnw hown
  have hin : InRange (Kraken.Labels.label! t.1).toBitVec t.2.length
      ((Kraken.Labels.label! t.1).toBitVec + BitVec.ofNat 64 i) := by
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]; omega
  have hret := offStack_not_ret h hoff hi
  have hmap : (m0.dmem.get? ((Kraken.Labels.label! t.1).toBitVec + BitVec.ofNat 64 i)).isSome := by
    rw [(pre_tables h t ht).1.1 i hi]; rfl
  have hsc : ¬InRegions (sc.regions T) ((Kraken.Labels.label! t.1).toBitVec + BitVec.ofNat 64 i) :=
    fun hs => pre_scratch h _ hs ⟨_, hyL, hin⟩
  have hpool := (((pre_safe h) _ (List.mem_append_left _ hy)).2 i hi).2
  have hap : ∀ x ∈ preRs m0 a, ¬InRange x.1 x.2 ((Kraken.Labels.label! t.1).toBitVec + BitVec.ofNat 64 i) :=
    fun x hx hq => not_inRange_of_apart (tables_apart h (List.mem_append_left _ hx) hy)
      ((pre_regs h).1 x (List.mem_append_left _ (List.mem_append_left _ hx))).1.1 hoff.1 hin hq
  refine byte_kept h hS hA hrs hl hd (fun ⟨x, hx, hq⟩ => ?_) (hown i hi) hret
    (not_out_of (hown i hi) hsc hpool (fun ⟨x, hx, hq⟩ =>
      hap x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)) hq) hret hmap) hmap
  have hx' : x ∈ preRs m0 a ++ balanceBlocks m0 a := by
    refine List.mem_append_left _ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  exact not_inRange_of_apart (tables_apart h hx' hy) ((pre_regs h).1 x (List.mem_append_left _ hx')).1.1 hoff.1 hin hq

/-- **A byte off the entry's stack is kept by a leaf** that writes only the frame below the return address. -/
theorem leaf_kept (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {c : Cut2}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H c P g st) (h0 : c.rs[0]? = some (17, fsz + 72))
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data)
    (hw : writesWithin Sy [(0, 0, fsz)] = true) {p : BitVec 64} (hret : ¬scratchRet m0 S p) :
    st1.data.dmem.get? p = st.data.dmem.get? p :=
  hm.sameOutside_within hA.wf hw p fun hp => hret (frame_lim h hS hA h0 hp).1

end

end

end ProverAsm.Bus.X64.Balance
