module

public import ProverAsm.Whir.X64.FoldRows.Facts

/-!
# `fold_rows`: what every cut shares

Every cut's first five regions are `rs0`: the frame (ghost 17, 184 bytes), the result (5, 24), the
challenge (8, 24), `malloc`'s GOT slot (18, 8) and the table (19, 16), the last two label regions
(`labsAt`). Here: their bases (`base0`), what each is (`reg0_cases`), the runtime across a leaf that
writes only the frame (`rtAt_frame`), and words and loads (`usize_leaf`, `load_usize`).
-/

namespace ProverAsm.Whir.X64.FoldRows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt NewBlk usizeAt_of_bytes bytes_of_usizeAt word_at)
open ProverAsm.Commit.X64 (wfro_of)

set_option Elab.async false

@[expose] public section

/-! ## Words and loads -/

/-- A cut's ghost in its environment. -/
@[simp] theorem envAt_vars' [Host] (c : Cut2) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) (j : Nat) :
    (c.envAt k g d).vars j = g j := rfl

/-- A `usize` a leaf wrote: the word at `off` of region `r`. -/
theorem usize_leaf [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {r : Nat} {b : BitVec 64} {n off : Nat} {v : Sym} (hb : env.regions[r]? = some (b, n))
    (hoff : off + 8 ≤ n) (hw : ∀ t < 8, findWrite r (off + t) Sy.mem = some (v, t)) :
    UsizeAt m.dmem (b + BitVec.ofNat 64 off) (v.eval env).toNat :=
  usizeAt_of_bytes (word_at hm hb hoff hw)

/-- The word a load reads from a `usize`. -/
theorem load_usize {env : Env} {r off : Nat} {b : BitVec 64} {n v : Nat}
    (hb : env.regions[r]? = some (b, n)) (h : UsizeAt env.mem0 (b + BitVec.ofNat 64 off) v) :
    env.load r off 8 = BitVec.ofNat 64 v := by
  have hbase : env.base r = b := Env.base_eq hb
  have hby := bytes_of_usizeAt h
  have hbs : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 off)
      ((List.range 8).map (byteOf (BitVec.ofNat 64 v))) := by
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [hbase, hby i hi, List.getElem_map, List.getElem_range]
  rw [Env.load_of_bytesAt (by simp) hbs]
  have := ofBytes_byteOf (BitVec.ofNat 64 v) 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  rw [this]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

/-! ## The regions every cut has -/

/-- A cut whose first regions are `rs0` and whose label regions are `labsAt`. -/
def Std0 (c : Cut2) : Bool := c.rs.take 5 == rs0 && c.labels == labsAt

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {rows : List E} {w : Nat} {r : E}
  {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

set_option linter.deprecated false in
omit [Host] in
theorem rs_get (hc : Std0 c = true) {i : Nat} (hi : i < 5) : c.rs[i]? = rs0[i]? := by
  simp only [Std0, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1, List.getElem?_take, if_pos hi]

theorem region_get (hc : Std0 c = true) {d : MachineData} {i : Nat} (hi : i < 5) :
    (c.envAt k g d).regions[i]? = (rs0[i]?).map fun p => (g p.1, p.2) := by
  show (c.regions g)[i]? = _
  rw [Cut.regions_get, rs_get hc hi]

/-- **The bases of the regions every cut has.** -/
theorem base0 (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true) :
    g 17 = rspOf m0 - BitVec.ofNat 64 176 ∧ g 5 = reg m0 .rdi ∧ g 8 = reg m0 .r8 ∧
      g 18 = gotAddr "malloc" ∧ g 19 = tabAddr := by
  have hl : c.labels = labsAt := by simp only [Std0, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
  have hlab : ∀ l j, labsAt.lookup l = some j → (c.envAt k g st.data).base j = (Kraken.label! l).toBitVec :=
    fun l j h => hA.m.labels l j (by show c.S.labels.lookup l = _; simp only [Cut2.S, init]; rw [hl]; exact h)
  have h3 := hlab (gotLabel "malloc") 3 rfl
  have h4 := hlab ".LCPI693_0" 4 rfl
  rw [Env.base_eq (region_get (k := k) (g := g) (d := st.data) hc (i := 3) (by decide))] at h3
  rw [Env.base_eq (region_get (k := k) (g := g) (d := st.data) hc (i := 4) (by decide))] at h4
  exact ⟨base17 hA, hA.fixed.regs .rdi, hA.fixed.regs .r8, h3, h4⟩

/-- **The regions every cut has**: the frame, or bytes the function only reads. -/
theorem reg0_cases (hpre : FoldRowsPre rt S σ0 rows w r m0)
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true) {d : MachineData}
    {i : Nat} (hi : i < 5) {b : BitVec 64} {n : Nat} (h : (c.envAt k g d).regions[i]? = some (b, n)) :
    (i = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 176 ∧ n = 184) ∨
      (0 < i ∧ 0 < n ∧ NoWrap b n ∧ ∀ j < n, Mine σ0 S m0 (b + BitVec.ofNat 64 j)) := by
  obtain ⟨h17, h5, h8, h18, h19⟩ := base0 hA hc
  rw [region_get hc hi] at h
  obtain ⟨-, -, -, ⟨-, ⟨-, hnwt, -⟩, -⟩, -, -, -, -, -, -, -, ⟨hall, -⟩, hgot, -⟩ := pre_parts hpre
  match i, hi with
  | 0, _ =>
    simp only [rs0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨rfl, h17, rfl⟩
  | 1, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h5]
    exact .inr ⟨by decide, by decide, (hall (reg m0 .rdi, 24) (by simp)).1.1,
      fun j hj => res_mine hpre hj⟩
  | 2, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h8]
    exact .inr ⟨by decide, by decide, (hall (reg m0 .r8, 24) (by simp)).1.1,
      fun j hj => chal_mine hpre hj⟩
  | 3, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h18]
    exact .inr ⟨by decide, by decide, (hgot.1 "malloc" (by simp)).2.1, fun j hj => got_mine hpre hj⟩
  | 4, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h19]
    exact .inr ⟨by decide, by decide, hnwt, fun j hj => tab_mine hpre hj⟩

/-! ## The runtime along the function -/

/-- The runtime owns no byte the function only reads. -/
theorem mine_not_own {σ : RtState} {d : MachineData} (hrt : RtAt rt σ0 m0 σ d) {a : BitVec 64}
    (h : Mine σ0 S m0 a) : ¬σ.own a := fun ho =>
  (hrt.2.2 a ho).elim h.2.1 h.not_unm

/-- The runtime owns no frame byte. -/
theorem frame_not_own (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S) {σ : RtState}
    {d : MachineData} (hrt : RtAt rt σ0 m0 σ d) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 176 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : ¬σ.own a :=
  fun ho => by
    obtain ⟨hm, hn, -⟩ := frame_ok hpre hS h1 h2
    rcases hrt.2.2 a ho with h | h
    · exact hn h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- The ranges of `lim` are on the frame. -/
def FrOnly (lim : List (Nat × Nat × Nat)) : Bool := lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ 184)

/-- **A byte of a frame range** is a frame byte. -/
theorem inLim_frame (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S)
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true)
    {lim : List (Nat × Nat × Nat)} (hl : FrOnly lim = true) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) lim a) :
    (rspOf m0).toNat - 176 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [FrOnly, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  obtain ⟨hq0, hqs⟩ := hl q hq
  rw [hq0, region_get hc (by decide)] at hb
  simp only [rs0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have h17 := (base0 hA hc).1
  have hlo := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 176) (by omega)
  rw [h17, hlo] at h1 h2
  omega

/-- **The runtime across a leaf** that writes the frame only. -/
theorem rtAt_frame (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S)
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true) {Sy : SState}
    {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : FrOnly lim = true)
    {σ : RtState} (hrt : RtAt rt σ0 m0 σ st.data) : RtAt rt σ0 m0 σ st'.data :=
  hrt.frame (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) (fun _ ha =>
    frame_not_own hpre hS hrt (inLim_frame hpre hS hA hc hl ha).1 (inLim_frame hpre hS hA hc hl ha).2)
    fun l hl' i hi ha => (pre_rt hpre).2.2.2.2.2 l hl' i hi
      (frame_stack hpre hS (inLim_frame hpre hS hA hc hl ha).1 (inLim_frame hpre hS hA hc hl ha).2)

/-- The direction flag after a leaf: the cut's. -/
theorem df_leaf {Sy : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data) :
    st'.data.df = st.data.df :=
  hm.df

/-- A frame range is covered by `B`'s frame range `(0, 0, 176)` when `B` is `Std0` and `σ` keeps the
frame's base. -/
theorem kept_frame (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true) {d : MachineData} :
    (c.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 176, 184) := by
  rw [region_get hc (by decide), ← (base0 hA hc).1]
  rfl

end

end

end ProverAsm.Whir.X64.FoldRows
