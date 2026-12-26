module

public import ProverAsm.Whir.X64.FoldRows.Chunk
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.FoldRows.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirLanesFoldRows

/-!
# `fold_rows`: an output's rows

At the outputs' loop head (`ih_step`), the row `lo` read; the row `hi` read when the chunk has it
(`ihh_step`); then the output's slot in the block (`fresh_out`) and the product's operands `lo` and
`s = lo + hi`, `hi` zero past the chunk (`ib`).
-/

namespace ProverAsm.Whir.X64.FoldRows

open ProverAsm.Field.Lanes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverX64V3Clmul.Whir.WhirLanesFoldRows

set_option Elab.async false

@[expose] public section

sym_walk wIh := run code (jumpTable code) cuts ih.i ih.S

sym_walk wIhh := run code (jumpTable code) cuts ihh.i ihh.S

/-- The row `lo` of output `t` of chunk `c`. -/
abbrev loOf (rows : List E) (w c t : Nat) : E := rows.getD (2 * w * c + t) 0

/-- The row `hi` of output `t` of chunk `c`, zero past the rows. -/
abbrev hiOf (rows : List E) (w c t : Nat) : E := rows.getD (2 * w * c + w + t) 0

/-- What every cut of the outputs' loop has, at output `t` of chunk `c`: as `PIh` but for the row
index and the row. -/
def Bs [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (rows : List E) (w : Nat) (r : E)
    (g : Nat → BitVec 64) (d : MachineData) (c t : Nat) : Prop :=
  d.df = false ∧ (g 24).toNat = capOf rows.length w ∧ capOf rows.length w < lmax ∧
    g 30 = lw0 r ∧ g 31 = lw1 r ∧ g 34 = lw2 r ∧
    2 * w * c < rows.length ∧ t < w ∧ w ≤ chunkLen rows.length w c ∧
    g 29 = reg m0 .rsi + BitVec.ofNat 64 (48 * w * c) ∧ (g 26).toNat = w * c ∧
    g 40 = BitVec.ofNat 64 (16 + 24 * t) ∧
    g 42 = g 29 + BitVec.ofNat 64 (24 * w) ∧ g 43 = g 25 + BitVec.ofNat 64 (24 * (w * c)) ∧
    (g 44).toNat = chunkLen rows.length w c - w ∧
    (g 45).toNat = rows.length - 2 * w * c - chunkLen rows.length w c ∧
    g 46 = g 29 + BitVec.ofNat 64 (24 * chunkLen rows.length w c) ∧
    VInv rt σ0 m0 rows w r (capOf rows.length w) (g 25) (w * c + t) d

/-- `lo`'s limbs: XMM0 (ghosts 50, 51) and R11 (54). -/
def LoAt (rows : List E) (w c t : Nat) (g : Nat → BitVec 64) : Prop :=
  g 50 = lw0 (loOf rows w c t) ∧ g 51 = lw1 (loOf rows w c t) ∧ g 54 = lw2 (loOf rows w c t)

/-- **The row `hi` about to be read**: `lo` read, `hi` the second half's row `t` (region 5, ghost
48). -/
def PIhh [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (rows : List E) (w : Nat) (r : E) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => ∃ c t, Bs rt σ0 m0 rows w r g d c t ∧ (g 41).toNat = t ∧
    t < chunkLen rows.length w c - w ∧ g 48 = g 42 + BitVec.ofNat 64 (24 * t) ∧ LoAt rows w c t g

/-- **The product's operands**: `lo`, `s = lo + hi` (XMM1, ghosts 52, 53, and R14, 55); the output's
slot (region 5, ghost 56). -/
def PIb [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (rows : List E) (w : Nat) (r : E) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => ∃ c t, Bs rt σ0 m0 rows w r g d c t ∧ (g 41).toNat = t ∧
    g 56 = g 43 + BitVec.ofNat 64 (24 * t) ∧ LoAt rows w c t g ∧
    g 52 = lw0 (loOf rows w c t + hiOf rows w c t) ∧ g 53 = lw1 (loOf rows w c t + hiOf rows w c t) ∧
    g 55 = lw2 (loOf rows w c t + hiOf rows w c t)

/-- The edge from `ih` to `ib`: `lo` and `s = lo`, the output's slot. -/
def σIb : List (Nat × Sym) :=
  [(50, .load 5 0 8), (51, .load 5 8 8), (54, .load 5 16 8), (52, .load 5 0 8), (53, .load 5 8 8),
    (55, .load 5 16 8), (56, .bin .sub .W64 (.bin .add .W64 (.var 43) (.var 40)) (.lit 16))]

/-- The edge from `ih` to `ihh`: `lo`, the row `hi`. -/
def σIhh : List (Nat × Sym) :=
  [(50, .load 5 0 8), (51, .load 5 8 8), (54, .load 5 16 8),
    (48, .bin .sub .W64 (.bin .add .W64 (.var 42) (.var 40)) (.lit 16))]

/-- The edge from `ihh` to `ib`: `s = lo + hi`, the output's slot. -/
def σHb : List (Nat × Sym) :=
  [(52, .bin .xor .W64 (.var 50) (.load 5 0 8)), (53, .bin .xor .W64 (.var 51) (.load 5 8 8)),
    (55, .bin .xor .W64 (.load 5 16 8) (.var 54)),
    (56, .bin .sub .W64 (.bin .add .W64 (.var 43) (.var 40)) (.lit 16))]

/-! ## Arithmetic -/

theorem xor64 (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by
  simp [BinOp.apply, low, ext]

theorem lw0_add (x y : E) : lw0 (x + y) = lw0 x ^^^ lw0 y := k_add _ _
theorem lw1_add (x y : E) : lw1 (x + y) = lw1 x ^^^ lw1 y := k_add _ _
theorem lw2_add (x y : E) : lw2 (x + y) = lw2 x ^^^ lw2 y := k_add _ _

theorem slot_eval {b : BitVec 64} {t : Nat} :
    BinOp.apply .sub .W64 (BinOp.apply .add .W64 b (BitVec.ofNat 64 (16 + 24 * t))) (BitVec.ofNat 64 16) =
      b + BitVec.ofNat 64 (24 * t) := by
  rw [sub64, add64, show 16 + 24 * t = 24 * t + 16 by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
    BitVec.add_sub_cancel]

theorem row_addr {a : BitVec 64} {w c t : Nat} :
    a + BitVec.ofNat 64 (48 * w * c) + BitVec.ofNat 64 (24 * t) =
      a + BitVec.ofNat 64 (24 * (2 * w * c + t)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; ring

theorem hi_addr {a : BitVec 64} {w c t : Nat} :
    a + BitVec.ofNat 64 (48 * w * c) + BitVec.ofNat 64 (24 * w) + BitVec.ofNat 64 (24 * t) =
      a + BitVec.ofNat 64 (24 * (2 * w * c + w + t)) := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 2; ring

theorem getD_of_lt {l : List E} {i : Nat} (h : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_of_ge {l : List E} {i : Nat} (h : l.length ≤ i) : l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, h]

/-- A block the runtime handed out is apart from bytes that were data memory and not the
runtime's. -/
theorem apart_blk {σ0 : RtState} {m0 : MachineData} {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n)
    (hb : ∀ i < n, σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i))
    (hn2 : 0 < n2)
    (he : ∀ i < n2, (m0.dmem.get? (b2 + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b2 + BitVec.ofNat 64 i)) :
    Apart b n b2 n2 := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  obtain ⟨hm, ho⟩ := he j hj
  rw [← hj'] at hm ho
  rcases hb i hi with h | h
  · exact ho h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- Row `t` of the chunk's first half is a row. -/
theorem lo_lt {n w c t : Nat} (hc : 2 * w * c < n) (ht : t < w) (hL : w ≤ chunkLen n w c) :
    2 * w * c + t < n := by
  unfold chunkLen at hL; omega

/-- **The second half's row `t`**, when the chunk has it. -/
theorem hi_lt {n w c t : Nat} (h : t < chunkLen n w c - w) : 2 * w * c + w + t < n := by
  unfold chunkLen at h; omega

/-- **No row `hi`** past the chunk's: past the rows. -/
theorem hi_none {n w c t : Nat} (ht : t < w) (h : ¬t < chunkLen n w c - w) : n ≤ 2 * w * c + w + t := by
  unfold chunkLen at h; omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {rows : List E} {w : Nat} {r : E}
  {m0 : MachineData}

/-- **The output's slot as `B`'s region 5**, in the block, born. -/
theorem fresh_out (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true) {B : Cut2}
    {g' : Nat → BitVec 64} {d : MachineData} (hlen : B.rs.length = 6)
    (hborn : B.born = [5])
    (hsame : ∀ r2 < 5, (B.regions g')[r2]? = (c.envAt k g st.data).regions[r2]?)
    {p : BitVec 64} {cap j : Nat} (hj : j < cap) {σ : RtState} (hnb : NewBlk σ0 m0 σ d p (24 * cap))
    (hb5 : (B.regions g')[5]? = some (p + BitVec.ofNat 64 (24 * j), 24)) :
    Fresh2 m0 d (Out σ0 S m0) B g' 5 := by
  have hnw := hnb.2.1
  unfold NoWrap at hnw
  have he : ∀ i < 24, p + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (24 * j + i) :=
    fun i _ => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  intro rr hr b n hb
  have hr5 : rr = 5 := by
    have := regions_lt (B := B.toCut) hb
    rw [hlen] at this
    omega
  subst hr5
  rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hblk : ∀ i < 24, σ0.own (p + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 i) ∨
      Unm m0 (p + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 i) := fun i hi => by
    rw [he i hi]; exact (hnb.2.2 _ (by omega)).1
  refine ⟨fun i hi => by rw [he i hi]; exact hnb.1 _ (by omega),
    by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega, fun r2 b2 n2 hne hb2 _ => ?_,
    fun h => absurd (by simp [hborn]) h, fun _ i hi => ?_⟩
  · have hr2 : r2 < 6 := by
      have := regions_lt (B := B.toCut) hb2
      rw [hlen] at this
      exact this
    have hr2' : r2 < 5 := by omega
    rw [hsame r2 hr2'] at hb2
    rcases reg0_cases hpre hA hc hr2' hb2 with ⟨-, rfl, rfl⟩ | ⟨-, hn2, -, hm⟩
    · refine apart_blk (by decide) hblk (by decide) fun i hi => ?_
      obtain ⟨hS0, hS1⟩ := stack_facts hpre
      have h176 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 176) (by omega)
      have hfr : (rspOf m0 - BitVec.ofNat 64 176 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 176 + i := by
        rw [toNat_add_ofNat _ _ (by omega), h176]
      obtain ⟨h1, h2, -⟩ := frame_ok hpre hS (by rw [hfr]; omega) (by rw [hfr]; omega)
      exact ⟨h1, h2⟩
    · exact apart_blk (by decide) hblk hn2 fun i hi => ⟨(hm i hi).1, (hm i hi).2.1⟩
  · rcases hblk i hi with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

omit [Host] in
/-- `Bs` across a leaf that writes neither the block nor the runtime's memory. -/
theorem Bs.frame [Kraken.Labels] {g : Nat → BitVec 64} {d d' : MachineData} {c t : Nat}
    (h : Bs rt σ0 m0 rows w r g d c t) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hR : ∀ a, R a → Wr σ0 m0 a) (hdf : d'.df = d.df) :
    Bs rt σ0 m0 rows w r g d' c t := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hv⟩ := h
  exact ⟨hdf.trans h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    hv.frame hs hk hR⟩

/-- The table's base is `16`-aligned at a cut with the regions every cut has. -/
theorem tab_al (hpre : FoldRowsPre rt S σ0 rows w r m0) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true) {B : Cut2}
    {g' : Nat → BitVec 64} {d : MachineData} (hB : Std0 B = true) (h19 : g' 19 = g 19) :
    ((alignFact 4 16).1.eval (B.envAt k g' d)).toNat < (alignFact 4 16).2 := by
  obtain ⟨-, -, -, ⟨-, -, h16, -⟩, -⟩ := pre_parts hpre
  have hb : (B.envAt k g' d).base 4 = tabAddr := by
    rw [Env.base_eq (region_get (k := k) (g := g') (d := d) hB (i := 4) (by decide))]
    show g' 19 = _
    rw [h19]; exact (base0 hA hc).2.2.2.2
  show (BinOp.apply .and .W64 ((B.envAt k g' d).base 4 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
  rw [and15_toNat, hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  omega

/-- **The outputs' loop head**: `lo` read; then the row `hi` when the chunk has it. -/
theorem ih_step (hp : Placed code k) (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) ih (PIh rt σ0 m0 rows w r) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) ib (PIb rt σ0 m0 rows w r) g' st' (rtRel σ0.own) ∧ g' 26 = g 26 ∧ g' 41 = g 41) ∨
      ∃ g', At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) ihh (PIhh rt σ0 m0 rows w r) g' st' (rtRel σ0.own) ∧ g' 26 = g 26 ∧ g' 41 = g 41) st := by
  obtain ⟨hdf, h24, hlt, h30, h31, h34, c, t, hcn, ht, hLw, h29, h26, h41, h40, h42, h43, h44, h45,
    h46, h47, hv⟩ := hA.p
  have hBs : Bs rt σ0 m0 rows w r g st.data c t :=
    ⟨hdf, h24, hlt, h30, h31, h34, hcn, ht, hLw, h29, h26, h40, h42, h43, h44, h45, h46, hv⟩
  have hlo := lo_lt hcn ht hLw
  set E0 := ih.envAt k g st.data with hE0
  have hb5 : E0.regions[5]? = some (reg m0 .rsi + BitVec.ofNat 64 (24 * (2 * w * c + t)), 24) := by
    show some (g 47, 24) = _; rw [h47, h29, row_addr]
  have hl : ∀ j : Fin 3, E0.load 5 (8 * j.val) 8 = ((loOf rows w c t).limb j).lane.toBitVec := fun j => by
    rw [rows_limb hpre hS hA (by decide +kernel) hlo hb5 j, loOf, getD_of_lt hlo]
  have h17 := base17 hA
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have hlt41 : CmpOp.apply .ult .W64 (g 41) (g 44) = decide (t < chunkLen rows.length w c - w) := by
    rw [ult64, h41, h44]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wIh ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no row `hi`: `s = lo`
    have hnot : ¬t < chunkLen rows.length w c - w := by
      have h1 : (!CmpOp.apply .ult .W64 (g 41) (g 44)) = true := hc.1
      rw [hlt41] at h1
      simpa using h1
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    obtain ⟨σ, -, -, -, -, -, -, hblk⟩ := hv
    have hj : w * c + t < capOf rows.length w := by have := cap_room (Nat.lt_of_le_of_lt (Nat.zero_le _) ht) hcn; omega
    have e56 : gOf σIb E0 56 = g 43 + BitVec.ofNat 64 (24 * t) := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 43) (g 40)) (BitVec.ofNat 64 16) = _
      rw [h40, slot_eval]
    have hhi : hiOf rows w c t = 0 := getD_of_ge (hi_none ht hnot)
    refine .done _ (.inl ⟨_, hA.next (B := ib) hm hpc (σ := σIb) (p := 5) (lim := [])
      (by decide +kernel)
      (fresh_out hpre hS hA (by decide +kernel) rfl rfl
        (fun r2 h => by interval_cases r2 <;> rfl) hj ((hblk (by omega)).2.kept hk)
        (by show some (gOf σIb E0 56, 24) = _
            rw [e56, h43, BitVec.add_assoc, ← BitVec.ofNat_add,
              show 24 * (w * c) + 24 * t = 24 * (w * c + t) by ring]))
      (fun q hq => ?_) (fun q hq => ?_)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨c, t, hBs.frame (hm.sameOutside_within hA.wf (lim := []) rfl) hk
          (fun a ha => (not_inLim_nil ha).elim) (df_leaf hm),
        h41, e56, ⟨hl 0, hl 1, hl 2⟩, ?_, ?_, ?_⟩, rfl, rfl⟩)
    · simp only [ib, outAl, List.mem_singleton] at hq
      subst hq
      show g 43 + g 40 = (ib.envAt k (gOf σIb E0) st'.data).base 5 + BitVec.ofInt 64 16
      rw [Env.base_eq (show (ib.envAt k (gOf σIb E0) st'.data).regions[5]? = some (gOf σIb E0 56, 24) from rfl),
        e56, h40, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega
    · rcases List.mem_append.mp hq with hq | hq
      · exact alignW_ok (c := ib) (g := gOf σIb E0) hpre hS (by decide +kernel) h17 q hq
      · simp only [List.mem_singleton] at hq
        subst hq
        exact tab_al (B := ib) hpre hA (by decide +kernel) (by decide +kernel) rfl
    · rw [hhi, lw0_add, show lw0 (0 : E) = 0#64 from rfl, BitVec.xor_zero]; exact hl 0
    · rw [hhi, lw1_add, show lw1 (0 : E) = 0#64 from rfl, BitVec.xor_zero]; exact hl 1
    · rw [hhi, lw2_add, show lw2 (0 : E) = 0#64 from rfl, BitVec.xor_zero]; exact hl 2
  · -- the row `hi`
    have hyes : t < chunkLen rows.length w c - w := by
      have h1 : (!CmpOp.apply .ult .W64 (g 41) (g 44)) = false := hc.1
      rw [hlt41] at h1
      simpa using h1
    have hhi := hi_lt hyes
    have hk : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e48 : gOf σIhh E0 48 = g 42 + BitVec.ofNat 64 (24 * t) := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 42) (g 40)) (BitVec.ofNat 64 16) = _
      rw [h40, slot_eval]
    refine .done _ (.inr ⟨_, hA.next (B := ihh) hm hpc (σ := σIhh) (p := 5) (lim := [])
      (by decide +kernel)
      (fresh_row hpre hS hk (by decide +kernel) rfl rfl rfl h17 h5 hhi
        (by show some (gOf σIhh E0 48, 24) = _; rw [e48, h42, h29, hi_addr]))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨c, t, hBs.frame (hm.sameOutside_within hA.wf (lim := []) rfl) (hm.kept_ro hA.wf)
          (fun a ha => (not_inLim_nil ha).elim) (df_leaf hm),
        h41, hyes, e48, ⟨hl 0, hl 1, hl 2⟩⟩, rfl, rfl⟩)
    simp only [ihh, List.mem_singleton] at hq
    subst hq
    show g 42 + g 40 = (ihh.envAt k (gOf σIhh E0) st'.data).base 5 + BitVec.ofInt 64 16
    rw [Env.base_eq (show (ihh.envAt k (gOf σIhh E0) st'.data).regions[5]? = some (gOf σIhh E0 48, 24) from rfl),
      e48, h40, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega

/-- **The row `hi` read**: `s = lo + hi`. -/
theorem ihh_step (hp : Placed code k) (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) ihh (PIhh rt σ0 m0 rows w r) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) ib (PIb rt σ0 m0 rows w r) g' st' (rtRel σ0.own) ∧ g' 26 = g 26 ∧ g' 41 = g 41) st := by
  obtain ⟨c, t, hBs, h41, hyes, h48, e50, e51, e54⟩ := hA.p
  have hBs' := hBs
  obtain ⟨hdf, h24, hlt, h30, h31, h34, hcn, ht, hLw, h29, h26, h40, h42, h43, h44, h45, h46, hv⟩ := hBs'
  have hhi := hi_lt hyes
  set E0 := ihh.envAt k g st.data with hE0
  have hb5 : E0.regions[5]? = some (reg m0 .rsi + BitVec.ofNat 64 (24 * (2 * w * c + w + t)), 24) := by
    show some (g 48, 24) = _; rw [h48, h42, h29, hi_addr]
  have hl : ∀ j : Fin 3, E0.load 5 (8 * j.val) 8 = ((hiOf rows w c t).limb j).lane.toBitVec := fun j => by
    rw [rows_limb hpre hS hA (by decide +kernel) hhi hb5 j, hiOf, getD_of_lt hhi]
  have h17 := base17 hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wIhh ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  obtain ⟨σ, -, -, -, -, -, -, hblk⟩ := hv
  have hj : w * c + t < capOf rows.length w := by have := cap_room (Nat.lt_of_le_of_lt (Nat.zero_le _) ht) hcn; omega
  have e56 : gOf σHb E0 56 = g 43 + BitVec.ofNat 64 (24 * t) := by
    show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 43) (g 40)) (BitVec.ofNat 64 16) = _
    rw [h40, slot_eval]
  refine .done _ ⟨_, hA.next (B := ib) hm hpc (σ := σHb) (p := 5) (lim := [])
    (by decide +kernel)
    (fresh_out hpre hS hA (by decide +kernel) rfl rfl
      (fun r2 h => by interval_cases r2 <;> rfl) hj ((hblk (by omega)).2.kept hk)
      (by show some (gOf σHb E0 56, 24) = _
          rw [e56, h43, BitVec.add_assoc, ← BitVec.ofNat_add,
            show 24 * (w * c) + 24 * t = 24 * (w * c + t) by ring]))
    (fun q hq => ?_) (fun q hq => ?_)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨c, t, hBs.frame (hm.sameOutside_within hA.wf (lim := []) rfl) hk
        (fun a ha => (not_inLim_nil ha).elim) (df_leaf hm),
      h41, e56, ⟨e50, e51, e54⟩, ?_, ?_, ?_⟩, rfl, rfl⟩
  · simp only [ib, outAl, List.mem_singleton] at hq
    subst hq
    show g 43 + g 40 = (ib.envAt k (gOf σHb E0) st'.data).base 5 + BitVec.ofInt 64 16
    rw [Env.base_eq (show (ib.envAt k (gOf σHb E0) st'.data).regions[5]? = some (gOf σHb E0 56, 24) from rfl),
      e56, h40, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega
  · rcases List.mem_append.mp hq with hq | hq
    · exact alignW_ok (c := ib) (g := gOf σHb E0) hpre hS (by decide +kernel) h17 q hq
    · simp only [List.mem_singleton] at hq
      subst hq
      exact tab_al (B := ib) hpre hA (by decide +kernel) (by decide +kernel) rfl
  · show BinOp.apply .xor .W64 (g 50) (E0.load 5 0 8) = _
    rw [xor64, e50, lw0_add, show E0.load 5 0 8 = _ from hl 0]; rfl
  · show BinOp.apply .xor .W64 (g 51) (E0.load 5 8 8) = _
    rw [xor64, e51, lw1_add, show E0.load 5 8 8 = _ from hl 1]; rfl
  · show BinOp.apply .xor .W64 (E0.load 5 16 8) (g 54) = _
    rw [xor64, e54, lw2_add, show E0.load 5 16 8 = _ from hl 2, BitVec.xor_comm]; rfl

end

end

end ProverAsm.Whir.X64.FoldRows
