module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegD3
public import ProverAsm.Bus.X64.LayoutOf.Fn.OffMain
import ProverAsm.Heavy

/-!
# `layout_of`, directives 515 to 552: the blocks of a table's read-count columns

One round makes the coordinate `Col(c)` in a block of 32 bytes, moves it to the table's global columns by
`offset_coords`, and writes the 40 bytes of the new `Block` at the end of `count`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Model.Layout
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks BlkAt Same Al8 mal mal_ne null_test allocStop_of colAt leafWord
  inRegions_one inRegions_nil inRegions_append inRegions_perm off_off)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Fn.Off (OffTo OffPre offLabel)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The loop over the columns of table `t`**, `i` blocks done: `count`'s buffer at `b` has place for `c` blocks, and
its length in the frame is still the old one. -/
structure ColP [Kraken.Labels] (rows : Vector Nat 6) (lb lm : Nat) (q : BitVec 64) (t : Nat) (g0 : Nat → BitVec 64)
    (hP hQ h : List Blk) (c : Nat) (b : BitVec 64) (hR : List Blk) (i : Nat) (g : Nat → BitVec 64) (d : DataMem) :
    Prop where
  kd : KD g0 g
  push : VgB 43 (accD rows lb lm (t + 1)).1 hP g d
  pull : VgB 46 (accD rows lb lm (t + 1)).2.1 hQ g d
  prs : ArrAt PairE 48 d (g 94) (prs.drop (t + 1)) hR
  g94 : g 94 = off q (48 * (t + 1))
  g95 : g 95 = off q 288
  g93 : g 93 = q
  sl : SlG t g
  cap : (g 49).toNat = c
  ptr : g 50 = b
  len : (g 51).toNat = (accD rows lb lm t).2.2.length
  room : (accD rows lb lm t).2.2.length + nT t ≤ c ∧ c ≤ blkCap ∧ b ≠ 0 ∧ b.toNat % 8 = 0
  arr : ArrAt BlkAt 40 d b ((accD rows lb lm t).2.2 ++ ((colsT t).take i).map (cntB t (kaT rows t) (roT rows t))) h
  g108 : (g 108).toNat = i
  g113 : g 113 = off b (40 * ((accD rows lb lm t).2.2.length + i))

/-- Its ghosts. -/
def colG : List Nat := tblG ++ [108, 111, 113]

/-- Its blocks. -/
def colB (q : BitVec 64) (hP hQ h : List Blk) (c : Nat) (b : BitVec 64) (hR : List Blk) : List Blk :=
  tblB q hP hQ (h ++ [(b, 40 * c)]) hR

/-- Ghost `j` stays. -/
def keepG (σs : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (j : Nat) : Bool :=
  σs.all (fun p ↦ p.1 != j) && res.all (fun p ↦ p.2 != j) && resM.all fun p ↦ p.2.2 != j

/-- Column `i` of table `t`. -/
def colI (t i : Nat) : Nat := (colsT t).getD i 0

/-- The coordinate's words, and the block's. -/
def nW : List Write := [⟨9, 0, 8, .lit 1⟩, ⟨9, 8, 8, .var 115⟩]
def bW (t : Nat) : List Write := [⟨9, 0, 8, .var 117⟩, ⟨9, 8, 8, .var 118⟩, ⟨9, 16, 8, .var 119⟩,
  ⟨9, 24, 8, .var (70 + t)⟩, ⟨9, 32, 8, .var 116⟩]
/-- The `Vec` of one coordinate. -/
def vW1 : List Write := [⟨0, 592, 8, .lit 1⟩, ⟨0, 600, 8, .var 114⟩, ⟨0, 608, 8, .lit 1⟩]

theorem wdJ : ∀ t < 6, nW.all (wordOk [] [] (s529 t).toCut (s529 t).toCut (leafS (rJ t) 0)) = true := by decide +kernel
theorem wdL : ∀ t < 6, (bW t).all (fun w ↦ wordOk [] [] (o544 t).toCut (o544 t).toCut (leafS (rL t) 0) w &&
    wordOk [] [] (o544 t).toCut (o544 t).toCut (leafS (rL t) 1) w) = true := by decide +kernel
theorem wdK : ∀ t < 6, vW1.all (wordOk [] [] (s534 t).toCut (s534 t).toCut (leafS (rK t) 0)) = true := by decide +kernel
theorem rs534 : ∀ t < 6, rsOk 912 9 (s534 t) = true := by decide +kernel

end

public section

variable {rows : Vector Nat 6} {lb lm n t i c : Nat} {q b : BitVec 64} {g0 g g' : Nat → BitVec 64}
  {hP hQ h hR bl : List Blk} {d d' : DataMem}

theorem colI_lt (ht : t < 6) (hi : i < nT t) : colI t i < 200 ∧ (colsT t)[i]? = some (colI t i) := by
  obtain ⟨-, h1, h2, -⟩ := cnt_image t ht
  have h3 : i < (colsT t).length := by omega
  unfold colI
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3]
  exact ⟨h2 _ (List.getElem_mem h3), rfl⟩

theorem nT_bd (ht : t < 6) : 0 < nT t ∧ nT t < 32 := by
  have : ∀ t < 6, 0 < nT t ∧ nT t < 32 := by decide
  exact this t ht

theorem gOf_other [Kraken.Labels] {σs : List (Nat × Sym)} {env : Env} {j : Nat} (hk : keepG σs [] [] j = true) :
    gOf σs env j = env.vars j := by
  simp only [keepG, Bool.and_eq_true] at hk
  unfold gOf sv
  rw [show σs.lookup j = none from List.lookup_eq_none_iff.mpr fun p hp ↦ by
    have := List.all_eq_true.mp hk.1.1 p hp
    simp only [bne_iff_ne, ne_eq] at this ⊢
    exact fun h ↦ this h.symm]
  rfl

theorem gC_other [Kraken.Labels] {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {env : Env} {d : MachineData} {j : Nat}
        (hk : keepG σs res resM j = true) : gC σs res resM env d j = env.vars j := by
  have h0 := hk
  simp only [keepG, Bool.and_eq_true] at hk
  unfold gC
  rw [List.find?_eq_none.mpr fun p hp ↦ ?_, List.find?_eq_none.mpr fun p hp ↦ ?_]
  · exact gOf_other (σs := σs) (by simp only [keepG, hk.1.1, List.all_nil, Bool.and_true])
  · have := List.all_eq_true.mp hk.2 p hp
    simpa using this
  · have := List.all_eq_true.mp hk.1.2 p hp
    simpa using this

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k nb : Nat} {σ0 : RtState} {m0 : MachineData}
  {st st' : MachineState}

theorem ColP.move (H : ColP rows lb lm q t g0 hP hQ h c b hR i g d) (hg : ∀ j ∈ colG, g' j = g j)
    (hd : Agr (colB q hP hQ h c b hR) d d') (ht : t < 6) (hi : i ≤ nT t) :
    ColP rows lb lm q t g0 hP hQ h c b hR i g' d' := by
  have s : ∀ {l : List Blk}, (∀ x ∈ l, x ∈ colB q hP hQ h c b hR) → Agr l d d' := fun h ↦ hd.sub h
  have hcl : (colsT t).length = nT t := (cnt_image t ht).2.1
  refine ⟨kd_move H.kd fun j hj ↦ hg j ?_, H.push.move (hg 43 (by decide)) (hg 44 (by decide)) (hg 45 (by decide))
    (s fun x hx ↦ ?_), H.pull.move (hg 46 (by decide)) (hg 47 (by decide)) (hg 48 (by decide)) (s fun x hx ↦ ?_), ?_,
    (hg 94 (by decide)).trans H.g94, (hg 95 (by decide)).trans H.g95, (hg 93 (by decide)).trans H.g93,
    (hg 111 (by decide)).trans H.sl, (congrArg BitVec.toNat (hg 49 (by decide))).trans H.cap,
    (hg 50 (by decide)).trans H.ptr, (congrArg BitVec.toNat (hg 51 (by decide))).trans H.len, H.room, ?_,
    (congrArg BitVec.toNat (hg 108 (by decide))).trans H.g108, (hg 113 (by decide)).trans H.g113⟩
  · have : ∀ j ∈ [42, 70, 71, 72, 73, 74, 75], j ∈ colG := by decide
    exact this j hj
  · simp only [colB, tblB, List.mem_append, hx, true_or]
  · simp only [colB, tblB, List.mem_append, hx, true_or, or_true]
  · rw [hg 94 (by decide)]
    refine H.prs.move pairE_movable (fun x hx ↦ hd _ ⟨(q, 288), List.mem_append_right _ (List.mem_singleton_self _),
        ?_⟩)
      (s fun x hx ↦ by simp only [colB, tblB, List.mem_append, hx, true_or, or_true])
    rw [List.length_drop, prs_len] at hx
    show InRange q 288 (off (g 94) x)
    rw [H.g94, off_off]
    exact inRange_base (by omega)
  · refine H.arr.move blkE_movable (fun x hx ↦ hd _ ⟨(b, 40 * c), ?_, ?_⟩)
      (s fun x hx ↦ by simp only [colB, tblB, List.mem_append, hx, true_or, or_true])
    · simp only [colB, tblB, List.mem_append, List.mem_singleton, or_true, true_or]
    · rw [List.length_append, List.length_map, List.length_take, hcl, Nat.min_eq_left hi] at hx
      have := H.room.1
      exact inRange_base (Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_left _ (by omega)))

/-- A whole block opens. -/
theorem opIn_block {z : Pm} {bl op : List Blk} {Q : DataMem → Prop} {σ : RtState} {dm : MachineData}
    (H : HeldO z bl op Q σ dm) {x : Blk} (hx : x ∈ bl) : OpIn bl [x] := by
  obtain ⟨-, h1, -, -, h2, -⟩ := H.apart.2.2 x (H.block hx)
  refine ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
  obtain rfl := List.mem_singleton.mp hr
  exact ⟨h2, h1, fun a ha ↦ ⟨_, hx, ha⟩⟩

/-- Other bounds at a cut. -/
theorem bound_at {z : Pm} {wr : List Nat} {A : Cut2} {bA : (Nat → BitVec 64) → List Blk}
    {P : (Nat → BitVec 64) → DataMem → Prop} (hA : AtO z k nb wr A bA P g st) {bd : List (Sym × Nat)}
    (hb : ∀ p ∈ bd, (p.1.eval (A.envAt k g st.data)).toNat < p.2) : AtO z k nb wr { A with bounds := bd } bA P g st :=
  ⟨hA.pc, hA.fixed, hA.wf, { hA.m with bounds := fun x n h ↦ hb (x, n) h }, hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

/-- A row count in the memory of a state. -/
theorem row_at (e : TailEnv Stp rt S Sc σ0 m0 k) (hrows : Words6At m0.dmem (reg m0 .rcx) rows) (ht : t < 6)
    {bl op : List Blk} {Q : DataMem → Prop} {σ : RtState} {dm : MachineData} (H : HeldO (lz rt S σ0 m0) bl op Q σ dm) :
    UsizeAt dm.dmem (off (reg m0 .rcx) (8 * t)) (roT rows t) := by
  have hw6 := hrows t ht
  have : roT rows t = rows[t] := by
    unfold roT
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using ht)]
    simp
  rw [this]
  refine ⟨hw6.1, fun x hx ↦ ?_⟩
  refine Eq.trans ?_ (hw6.2 x hx)
  have hx8 : x < 8 := hx
  have ha : InRange (reg m0 .rcx) 48 (off (off (reg m0 .rcx) (8 * t)) x) := by
    rw [off_off]
    exact inRange_base (by omega)
  obtain ⟨h1, h2, h3⟩ := e.obj.each (reg m0 .rcx, 48) (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨-, h5, h6, -⟩ := h3 _ ha
  have hap : Apart (reg m0 .rdi) 208 (reg m0 .rcx) 48 :=
    (List.pairwise_cons.mp e.obj.apart).1 _ (List.mem_singleton_self _)
  refine H.same h5 ?_
  rintro (h | h)
  · exact h6 (ProverAsm.Bus.X64.LayoutOf.Body.scratchRet_of_scratch h)
  · exact ProverAsm.Bus.X64.LayoutOf.Body.apart_no_byte (b := (reg m0 .rdi, 208)) (b' := (reg m0 .rcx, 48))
      (e.obj.each _ List.mem_cons_self).2.1 h2 hap (inRegions_one.mp h) ha

/-- **515 to 522**: the loop's entry. -/
theorem step515 (e : TailEnv Stp rt S Sc σ0 m0 k) (ht : t < 6) {hC : List Blk}
    (hA : AtO (lz rt S σ0 m0) k 9 [1] (s515 t) (fun _ ↦ tblB q hP hQ hC hR ++ bl) (TblR rows lb lm q t g0 hP hQ hC hR) g
      st) :
    Eventually (step1 Host.exe) (fun st1 ↦ ∃ h c b g', AtO (lz rt S σ0 m0) k 9 [1] (s522 t)
      (fun _ ↦ colB q hP hQ h c b hR ++ bl) (ColP rows lb lm q t g0 hP hQ h c b hR 0) g' st1) st := by
  obtain ⟨hF, -, hrm⟩ := hA.facts
  obtain ⟨-, ⟨-, h, rfl, -⟩, -⟩ := hF.count
  have hn := nT_bd ht
  have hone : bufB (g 50) 40 (g 49).toNat = [(g 50, 40 * (g 49).toNat)] := ite_eq_right (by omega)
  rw [hone] at hA
  refine At2.walk e.hp hA (cuts := [522]) (jt := J) (shape1 (shG t ht)) ⟨trivial, trivial⟩ ⟨fun st1 hh ↦ ?_, trivial⟩
  obtain ⟨hm, hpc⟩ := holds_get hh
  refine .done _ ⟨h, (g 49).toNat, g 50, _, edgeN (B := s522 t) (op' := []) e.ok rfl hA hm hpc (kG t ht) .rfl rfl
    fun σ H ↦ ⟨opIn_nil, fun d hd ↦ ?_⟩⟩
  obtain ⟨w, w2, w3⟩ := H.box d fun y hy _ ↦ hd y hy fun h ↦ (inRegions_nil h).elim
  have hk : ∀ j ∈ tblG ++ [111], gOf σG ((s515 t).envAt k g st.data) j = g j := fun j hj ↦ by
    have : ∀ j ∈ tblG ++ [111], keepG σG [] [] j = true := by decide
    exact gOf_other (this j hj)
  have w' := w.move (fun j hj ↦ hk j (List.mem_append_left _ hj)) (d' := d) fun _ _ ↦ rfl
  obtain ⟨c1, ⟨⟨c2, c3, c4, c5⟩, h', he, c6⟩, c7⟩ := w'.count
  rw [hk 49 (by decide)] at c1 c2 c3 he
  rw [hk 50 (by decide)] at c4 c5 he c6
  rw [hone, List.append_cancel_right_eq] at he
  subst he
  have c8 : (g 51).toNat = (accD rows lb lm t).2.2.length := (congrArg BitVec.toNat (hk 51 (by decide))).symm.trans c7
  refine ⟨w'.kd, w'.push, w'.pull, w'.prs, w'.g94, w'.g95, w'.g93, (hk 111 (by decide)).trans w2,
    congrArg BitVec.toNat (hk 49 (by decide)), hk 50 (by decide), c7, ⟨w3, c1, c4, c5⟩, ?_, rfl, ?_⟩
  · rw [List.take_zero, List.map_nil, List.append_nil]
    exact c6
  · show BinOp.apply .add .W64 (g 50) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 51) (BinOp.apply .mul .W64 (g 51)
      (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8)) = _
    have e1 : g 51 = BitVec.ofNat 64 (accD rows lb lm t).2.2.length := by rw [← c8, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    simp only [BinOp.apply, low_W64, ext_W64, e1, off]
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
    congr 2
    omega

/-- The new coordinate. -/
@[expose] def NewP (t i : Nat) (p : BitVec 64) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  g 114 = p ∧ p ≠ 0 ∧ Al8 p ∧ CoordE d p (.col (colI t i)) []

/-- **522 to 534**: the coordinate of column `i`. -/
theorem step522 (e : TailEnv Stp rt S Sc σ0 m0 k) (hmal : MallocSpec rt Sc) (ht : t < 6) (hi : i < nT t)
    (hA : AtO (lz rt S σ0 m0) k 9 [1] (s522 t) (fun _ ↦ colB q hP hQ h c b hR ++ bl)
      (ColP rows lb lm q t g0 hP hQ h c b hR i) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ p g', AtO (lz rt S σ0 m0) k 9 [1] (s534 t)
      (fun _ ↦ [(p, 32)] ++ (colB q hP hQ h c b hR ++ bl)) (fun g d ↦ ColP rows lb lm q t g0 hP hQ h c b hR i g d ∧
        NewP t i p g d) g' st1) ∨ Stp st1) st := by
  obtain ⟨-, σh, Hh⟩ := hA.p
  have hF := hA.facts
  have hn := nT_bd ht
  obtain ⟨hc1, hc2⟩ := colI_lt ht hi
  have hbd : ∀ p ∈ (b522 t).bounds, (p.1.eval ((s522 t).envAt k g st.data)).toNat < p.2 := fun p hp ↦ by
    rcases List.mem_append.mp hp with hp | hp
    · exact hA.m.bounds p.1 p.2 hp
    · obtain rfl := List.mem_singleton.mp hp
      show (g 108).toNat < nT t
      rw [hF.g108]
      exact hi
  have hA1 : AtO (lz rt S σ0 m0) k 9 [1] (b522 t) (fun _ ↦ colB q hP hQ h c b hR ++ bl)
    (ColP rows lb lm q t g0 hP hQ h c b hR i) g st := bound_at hA hbd
  -- the column
  have hft : (addrOf (ccT t).2.1, 8 * nT t) ∈ layoutImage.fixed := by
    rw [← slice_len t ht]
    exact mem_fixed_table (cnt_image t ht).1
  have hb8 : ((b522 t).envAt k g st.data).base 8 = addrOf (ccT t).2.1 :=
    (Env.base_eq (env := (b522 t).envAt k g st.data) (n := 8 * nT t) rfl).trans hF.sl
  have hcol : ((Sym.loadx 8 0 (.bin .mul .W64 (.var 108) (.lit 8)) 8).eval ((b522 t).envAt k g st.data)).toNat =
      colI t i := by
    have hidx : ((Sym.bin .mul .W64 (.var 108) (.lit 8)).eval ((b522 t).envAt k g st.data)).toNat = 8 * i := by
      show (BinOp.apply .mul .W64 (g 108) (BitVec.ofNat 64 8)).toNat = _
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, hF.g108, BitVec.toNat_ofNat]
      omega
    show (((b522 t).envAt k g st.data).load 8 (0 + _) 8).toNat = _
    rw [hidx, Nat.zero_add]
    refine load_of (env := (b522 t).envAt k g st.data) (o := 8 * i) hb8 ?_
    have h3 : i < (colsT t).length := (List.getElem?_eq_some_iff.mp hc2).1
    have h1 := usizes_word (e.img.file.table _ (cnt_image t ht).1).1 (fun w hw ↦ by
      have := (cnt_image t ht).2.2.1 w hw
      omega) i h3
    rw [(List.getElem?_eq_some_iff.mp hc2).2] at h1
    refine ProverAsm.Bus.X64.UsizeAt.of_eq h1 fun x hx ↦ (e.img_same Hh hft ?_).1
    show InRange _ _ (off (off _ _) x)
    rw [off_off]
    exact inRange_base (by omega)
  -- the `malloc`
  have hk := bAnd (kH t ht)
  refine Eventually.bind (p := fun st1 ↦ ∃ g', AtO (lz rt S σ0 m0) k 9 [1] (s527 t)
    (fun g ↦ mal (g 114) 32 ++ (colB q hP hQ h c b hR ++ bl)) (fun g d ↦ (ColP rows lb lm q t g0 hP hQ h c b hR i g d ∧
      (g 115).toNat = colI t i) ∧ (g 114 ≠ 0 → Al8 (g 114))) g' st1) ?_ fun st1 ⟨g1, hB⟩ ↦ ?_
  · refine At2.walk e.hp hA1 (cuts := []) (jt := J) (shape1 (shH t ht)) ⟨rfl, trivial⟩ ⟨fun st1 hh ↦ ?_, trivial⟩
    obtain ⟨hm, hpc⟩ := holds_get hh
    refine AtO.alloc (j := 114) (sz := 32) e.ok hA1 hm hpc hmal e.hS hk.1 hk.2 ?_ (by decide) (fun d2 ↦ rfl)
      fun d2 d ha hq ↦ ⟨⟨hq.move (fun j hj ↦ ?_) (fun _ _ ↦ rfl) ht (by omega), ?_⟩, ha⟩
    · rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (regs_get (gH t ht) (q := (.rdi, .lit 32)) (by simp))]
      rfl
    · have : ∀ j ∈ colG, keepG σH [(.rax, 114)] [] j = true := by decide
      exact gC_other (this j hj)
    · exact hcol
  -- its result
  refine At2.walk e.hp hB (cuts := [529]) (jt := J) (shape2 (shI t ht)) ⟨rfl, trivial, trivial⟩ ⟨fun st2 hh ↦ ?_,
    fun st2 hh ↦ ?_, trivial⟩
  · obtain ⟨hm, hpc⟩ := holds_get hh
    exact .done _ (.inr (e.stop _ (allocStop_of hm hpc (.inl rfl))))
  have hne : g1 114 ≠ 0 := fun h ↦ Bool.noConfusion ((null_test (.var 114) hh.2.1.1).mp h)
  obtain ⟨hm, hpc⟩ := holds_get hh
  have hB' := hB.cst
  have hal : Al8 (g1 114) := hB'.facts.2 hne
  simp only [mal_ne hne] at hB'
  have hop : blks 9 (s529 t) (gOf [] ((s527 t).envAt k g1 st1.data)) = [(g1 114, 32)] := rfl
  have hC := edgeN (B := s529 t) (P' := fun g' d ↦ g' = g1 ∧ ColP rows lb lm q t g0 hP hQ h c b hR i g1 d ∧
    (g1 115).toNat = colI t i) e.ok rfl hB' hm hpc (kI t ht) .rfl hop fun σ H ↦
      ⟨opIn_block H (List.mem_cons_self), fun d hd ↦ ⟨gOf_nil, ?_⟩⟩
  swap
  · obtain ⟨⟨w1, w2⟩, -⟩ := H.box _ fun _ _ _ ↦ rfl
    refine ⟨w1.move (fun _ _ ↦ rfl) (fun y hy ↦ ?_) ht (by omega), w2⟩
    have hy' : InRegions (colB q hP hQ h c b hR ++ bl) y := inRegions_append.mpr (.inl hy)
    exact hd y (inRegions_append.mpr (.inr hy')) fun h' ↦ H.off_other (List.perm_append_comm) hy' h'
  rw [gOf_nil] at hC
  replace hC : AtO (lz rt S σ0 m0) k 9 [1] (s529 t) (fun _ ↦ [(g1 114, 32)] ++ (colB q hP hQ h c b hR ++ bl)) _ g1 st2
    := hC
  -- the words
  refine At2.walk e.hp hC (cuts := [534]) (jt := J) (shape1 (shJ t ht)) ⟨trivial, trivial⟩ ⟨fun st3 hh ↦ ?_, trivial⟩
  obtain ⟨hm3, hpc3⟩ := holds_get hh
  have hb9 : ((s529 t).envAt k g1 st2.data).base 9 = g1 114 :=
    Env.base_eq (env := (s529 t).envAt k g1 st2.data) (n := 32) rfl
  have hr9 : ((s529 t).regions g1)[9]? = some (g1 114, 32) := rfl
  have w0 := leafWord (st := st2) hm3 (List.all_eq_true.mp (wdJ t ht) ⟨9, 0, 8, .lit 1⟩ (by simp [nW])) hr9
  have w1 := leafWord (st := st2) hm3 (List.all_eq_true.mp (wdJ t ht) ⟨9, 8, 8, .var 115⟩ (by simp [nW])) hr9
  rw [show ∀ a : BitVec 64, off a 0 = a from BitVec.add_zero] at w0
  have w1' : UsizeAt st3.data.dmem (off (g1 114) 8) (colI t i) := hC.facts.2.2 ▸ w1
  refine .done _ (.inl ⟨g1 114, _, edgeN (B := s534 t) (op' := []) e.ok rfl hC hm3 hpc3 (kJ t ht) .rfl rfl fun σ H ↦
    ⟨opIn_nil, fun d hd ↦ ?_⟩⟩)
  have hd' : ∀ y, InRegions ([(g1 114, 32)] ++ (colB q hP hQ h c b hR ++ bl)) y → d.get? y = st3.data.dmem.get? y :=
    fun y hy ↦ hd y hy fun h ↦ (inRegions_nil h).elim
  obtain ⟨-, z1, -⟩ := H.box d fun y hy _ ↦ hd' y hy
  have g114 : gOf [(114, Sym.ptr 9 0)] ((s529 t).envAt k g1 st2.data) 114 = g1 114 := by
    show ((s529 t).envAt k g1 st2.data).base 9 + BitVec.ofInt 64 0 = _
    rw [hb9]
    exact BitVec.add_zero _
  refine ⟨z1.move (fun j hj ↦ ?_) (fun _ _ ↦ rfl) ht (by omega), g114, hne, hal, ?_⟩
  · have : ∀ j ∈ colG, keepG [(114, Sym.ptr 9 0)] [] [] j = true := by decide
    exact gOf_other (this j hj)
  · refine ⟨colAt ?_ ?_, rfl⟩
    · exact ProverAsm.Bus.X64.UsizeAt.of_eq w0 fun x hx ↦ hd' _ (inRegions_append.mpr (.inl (inRegions_one.mpr
        (inRange_base (by omega)))))
    · refine ProverAsm.Bus.X64.UsizeAt.of_eq w1' fun x hx ↦ hd' _ (inRegions_append.mpr (.inl (inRegions_one.mpr ?_)))
      show InRange _ _ (off (off _ _) x)
      rw [off_off]
      exact inRange_base (by omega)

end

#guard_axioms step515
#guard_axioms step522

end ProverAsm.Bus.X64.LayoutOf.Tail
