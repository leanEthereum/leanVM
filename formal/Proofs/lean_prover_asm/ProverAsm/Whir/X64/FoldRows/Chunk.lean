module

public import ProverAsm.Whir.X64.FoldRows.Store
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.FoldRows.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirLanesFoldRows

/-!
# `fold_rows`: a chunk

The chunks' loop head (`oh_step`): the chunk `min(left, 2w)` rows; shorter than `w` it panics
(`split_at`, a stop entry); the `Vec` never needs to grow (`do_reserve_and_handle` is not
reached: the capacity holds a chunk's `w` outputs past the length); else the outputs' loop head
(`ih`) at its first row. A row of the input as a region (`row_facts`, `fresh_row`) and its limbs
(`rows_limb`).
-/

namespace ProverAsm.Whir.X64.FoldRows

open ProverAsm.Field.Lanes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverX64V3Clmul.Whir.WhirLanesFoldRows

set_option Elab.async false

@[expose] public section

sym_walk wOh := run code (jumpTable code) cuts oh.i oh.S

/-- The chunk's rows: the rows left, at most `2w`. -/
def chunkLen (n w c : Nat) : Nat := min (n - 2 * w * c) (2 * w)

/-- The chunk's rows as the code computes them (`cmovb`). -/
def mS : Sym := .ite (.cmp .ult .W64 w2 (.var 28)) w2 (.var 28)

/-- `24 x`, as the code computes it (`lea (x, x, 2)`, then `* 8`). -/
def m24 (x : Sym) : Sym := .bin .mul .W64 (.bin .add .W64 x (.bin .mul .W64 x (.lit 2))) (.lit 8)

/-- The edge from `oh` to `ih`: the chunk's second half (42), the outputs (43), the first row (40,
41, 47), the second half's rows (44), the rows left after the chunk (45), the next chunk (46). -/
def σO : List (Nat × Sym) :=
  [(45, .bin .sub .W64 (.var 28) mS), (42, .bin .add .W64 (.var 29) (.bin .mul .W64 w3 (.lit 8))),
    (43, .bin .add .W64 (.var 25) (m24 (.var 26))), (40, .lit 16), (41, .lit 0),
    (44, .bin .sub .W64 mS (.var 2)), (46, .bin .add .W64 (.var 29) (m24 mS)), (47, .var 29)]

/-- **At the outputs' loop head**, chunk `c`, row `t` of its first half: the row `lo` (region 5,
ghost 47), the row index `t` (41) and its offset `16 + 24t` (40); the second half (42) and its rows
(44); the outputs (43); the rows left after the chunk (45), the next chunk (46); the `Vec` of the
first `wc + t` outputs. -/
def PIh [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (rows : List E) (w : Nat) (r : E) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ (g 24).toNat = capOf rows.length w ∧ capOf rows.length w < lmax ∧
    g 30 = lw0 r ∧ g 31 = lw1 r ∧ g 34 = lw2 r ∧
    ∃ c t, 2 * w * c < rows.length ∧ t < w ∧ w ≤ chunkLen rows.length w c ∧
      g 29 = reg m0 .rsi + BitVec.ofNat 64 (48 * w * c) ∧ (g 26).toNat = w * c ∧
      (g 41).toNat = t ∧ g 40 = BitVec.ofNat 64 (16 + 24 * t) ∧
      g 42 = g 29 + BitVec.ofNat 64 (24 * w) ∧ g 43 = g 25 + BitVec.ofNat 64 (24 * (w * c)) ∧
      (g 44).toNat = chunkLen rows.length w c - w ∧
      (g 45).toNat = rows.length - 2 * w * c - chunkLen rows.length w c ∧
      g 46 = g 29 + BitVec.ofNat 64 (24 * chunkLen rows.length w c) ∧
      g 47 = g 29 + BitVec.ofNat 64 (24 * t) ∧
      VInv rt σ0 m0 rows w r (capOf rows.length w) (g 25) (w * c + t) d

/-! ## The arithmetic -/

theorem m24_eval [Kraken.Labels] {env : Env} {x : Sym} : (m24 x).eval env = BitVec.ofNat 64 (24 * (x.eval env).toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [m24, Sym.eval, add64, mul64, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem w3_eval [Kraken.Labels] {env : Env} : (Sym.bin .mul .W64 w3 (.lit 8)).eval env =
    BitVec.ofNat 64 (24 * (env.vars 2).toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [w3, Sym.eval, add64, mul64, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The capacity holds a chunk's outputs past those of the chunks done. -/
theorem cap_room {n w c : Nat} (hw : 0 < w) (hc : 2 * w * c < n) : w * c + w ≤ capOf n w := by
  unfold capOf
  have : c + 1 ≤ (n + 2 * w - 1) / (2 * w) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : (c + 1) * (2 * w) = 2 * w * c + 2 * w := by ring
    omega
  calc w * c + w = (c + 1) * w := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ this

/-! ## The rows -/

theorem flatMap_toBytes_getElem (xs : List E) {i : Nat} (hi : i < xs.length) {b : Nat} (hb : b < 24) :
    (xs.flatMap E.toBytes)[24 * i + b]'(by rw [flatMap_toBytes_length]; omega) =
      xs[i].toBytes[b]'(by rw [E_toBytes_length]; omega) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    cases i with
    | zero =>
      rw [List.getElem_append_left (by rw [E_toBytes_length]; omega)]
      simp
    | succ i =>
      rw [List.getElem_append_right (by rw [E_toBytes_length]; omega)]
      simp only [E_toBytes_length, List.getElem_cons_succ]
      rw [← ih (by simpa using hi)]
      congr 1
      omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {rows : List E} {w : Nat} {r : E}
  {m0 : MachineData}

/-- **Row `i` of the input**: where it is, apart from the frame and the result, the function's to
read. -/
theorem row_facts (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S) {i : Nat}
    (hi : i < rows.length) :
    (reg m0 .rsi + BitVec.ofNat 64 (24 * i)).toNat = (reg m0 .rsi).toNat + 24 * i ∧
      NoWrap (reg m0 .rsi + BitVec.ofNat 64 (24 * i)) 24 ∧
      Apart (reg m0 .rsi + BitVec.ofNat 64 (24 * i)) 24 (rspOf m0 - BitVec.ofNat 64 176) 184 ∧
      Apart (reg m0 .rsi + BitVec.ofNat 64 (24 * i)) 24 (reg m0 .rdi) 24 ∧
      ∀ j < 24, Mine σ0 S m0 (reg m0 .rsi + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) := by
  obtain ⟨-, -, -, -, -, hes, -, -, -, -, -, ⟨hall, hpw⟩, -⟩ := pre_parts hpre
  obtain ⟨⟨hnw, hap⟩, -⟩ := hall (reg m0 .rsi, 24 * rows.length) (by simp)
  dsimp only at hnw hap
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hpw
  have hRS : Apart (reg m0 .rdi) 24 (reg m0 .rsi) (24 * rows.length) := hpw.1.1
  have hF := apart_frame hpre hS hap
  unfold NoWrap at hnw
  have he : (reg m0 .rsi + BitVec.ofNat 64 (24 * i)).toNat = (reg m0 .rsi).toNat + 24 * i :=
    toNat_add_ofNat _ _ (by omega)
  unfold Apart at hRS hF
  refine ⟨he, by unfold NoWrap; omega, by unfold Apart; omega, by unfold Apart; omega, fun j hj => ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact rows_mine hpre (by omega)

/-- **A row's limb** as a walk loads it from the region at the row. -/
theorem rows_limb (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hd : DirtyOk c = true) {q : Nat}
    {i : Nat} (hi : i < rows.length) (hb : (c.envAt k g st.data).regions[q]? =
      some (reg m0 .rsi + BitVec.ofNat 64 (24 * i), 24)) (j : Fin 3) :
    (c.envAt k g st.data).load q (8 * j.val) 8 = (rows[i].limb j).lane.toBitVec := by
  obtain ⟨-, -, -, -, -, hes, -⟩ := pre_parts hpre
  have hu : UsizeAt (c.envAt k g st.data).mem0
      (reg m0 .rsi + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * j.val)) (rows[i].limb j).lane.toNat := by
    refine ⟨(rows[i].limb j).lane.toNat_lt, fun b hb' => ?_⟩
    have hb8 : b < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hb'
    show st.data.dmem.get? _ = _
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      mine_kept hpre hS hA hd (rows_mine hpre (by omega)),
      hes.2 (24 * i + (8 * j.val + b)) (by rw [flatMap_toBytes_length]; omega),
      flatMap_toBytes_getElem rows hi (by omega), E_limb_bytes rows[i] j b hb8]
    simp
  rw [load_usize hb hu]
  simp

/-- **A row as `B`'s region 5**, read-only, after the regions every cut has: fresh at the edge. -/
theorem fresh_row (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S) {B : Cut2}
    {g' : Nat → BitVec 64} {d : MachineData} (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    (hB : Std0 B = true)
    (hlen : B.rs.length = 6) (hro : B.ro = [2, 3, 4, 5]) (hborn : B.born = [])
    (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 176) (h5 : g' 5 = reg m0 .rdi) {i : Nat}
    (hi : i < rows.length)
    (hb5 : (B.regions g')[5]? = some (reg m0 .rsi + BitVec.ofNat 64 (24 * i), 24)) :
    Fresh2 m0 d (Out σ0 S m0) B g' 5 := by
  obtain ⟨he, hnw, hF, hR, hmine⟩ := row_facts hpre hS hi
  intro rr hr b n hb
  have hr5 : rr = 5 := by
    have := regions_lt (B := B.toCut) hb
    rw [hlen] at this
    omega
  subst hr5
  rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨fun j hj => hk.getRt (hmine j hj).2.1 (hmine j hj).1, hnw, fun r2 b2 n2 hne hb2 hro2 => ?_,
    fun _ j hj => (hmine j hj).not_out hpre, fun h => by simp [hborn] at h⟩
  have hr2 : r2 < 6 := by
    have := regions_lt (B := B.toCut) hb2
    rw [hlen] at this
    exact this
  rw [hro] at hro2
  have hrg : ∀ {ii : Nat} (hii : ii < 5), (B.regions g')[ii]? = (rs0[ii]?).map fun p => (g' p.1, p.2) :=
    fun hii => by rw [Cut.regions_get, rs_get hB hii]
  match r2, hr2 with
  | 0, _ =>
    rw [hrg (by decide)] at hb2
    simp only [rs0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rw [h17]; exact hF
  | 1, _ =>
    rw [hrg (by decide)] at hb2
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rw [h5]; exact hR
  | 2, _ => simp at hro2
  | 3, _ => simp at hro2
  | 4, _ => simp at hro2
  | 5, _ => exact absurd rfl hne

/-! ## The chunks' loop head -/

/-- **A chunk**: shorter than `w`, `split_at` panics; else the outputs' loop at its first row. -/
theorem oh_step (hp : Placed code k) (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) oh (POh rt σ0 m0 rows w r) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 rows w r m0 st' ∨
      ∃ g', At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) ih (PIh rt σ0 m0 rows w r) g' st' (rtRel σ0.own) ∧
        g' 26 = g 26 ∧ g' 41 = 0#64) st := by
  obtain ⟨hdf, h24, hlt, h30, h31, h34, c, hcn, h28, h29, h26, hv⟩ := hA.p
  obtain ⟨-, -, -, -, -, -, hlen, hw, hw0, hw2, -⟩ := pre_parts hpre
  have h2 : (g 2).toNat = w := by rw [show g 2 = reg m0 .rcx from hA.fixed.regs .rcx]; exact hw
  have h22 : (g 2 + g 2).toNat = 2 * w := w2_eval hpre (hA.fixed.regs .rcx)
  have hroom := cap_room hw0 hcn
  set E0 := oh.envAt k g st.data with hE0
  have hvars : ∀ j, E0.vars j = g j := fun _ => rfl
  have hM : (mS.eval E0).toNat = chunkLen rows.length w c := by
    simp only [mS, w2, Sym.eval, SBool.eval, ult64, add64, hvars]
    split <;> rename_i h <;> simp only [decide_eq_true_eq, h22, h28] at h
    · rw [h22]; unfold chunkLen; omega
    · rw [h28]; unfold chunkLen; omega
  have hlt' : (mS.eval E0).toNat < w ↔
      (SBool.cmp .ult .W64 mS (.var 2)).eval E0 = true := by
    show _ ↔ CmpOp.apply .ult .W64 (mS.eval E0) (g 2) = true
    rw [ult64, h2]; simp
  have hsub : (Sym.bin .sub .W64 (.var 24) (.var 26)).eval E0 =
      BitVec.ofNat 64 (capOf rows.length w - w * c) := by
    apply BitVec.eq_of_toNat_eq
    show (BinOp.apply .sub .W64 (g 24) (g 26)).toNat = _
    rw [sub64, BitVec.toNat_sub, h24, h26, BitVec.toNat_ofNat]
    unfold lmax at hlt
    omega
  have hres : (SBool.and (.not (.cmp .ult .W64 (.var 2) (.bin .sub .W64 (.var 24) (.var 26))))
      (.not (.cmp .eq .W64 (.var 2) (.bin .sub .W64 (.var 24) (.var 26))))).eval E0 = false := by
    show (!CmpOp.apply .ult .W64 (g 2) _ && !CmpOp.apply .eq .W64 (g 2) _) = false
    rw [ult64, eq64, hsub, h2, BitVec.toNat_ofNat]
    unfold lmax at hlt
    rw [Nat.mod_eq_of_lt (by omega)]
    by_cases hlt2 : w < capOf rows.length w - w * c
    · simp [hlt2]
    · have : w = capOf rows.length w - w * c := by omega
      have he : g 2 = BitVec.ofNat 64 (capOf rows.length w - w * c) := by
        apply BitVec.eq_of_toNat_eq; rw [h2, BitVec.toNat_ofNat]; omega
      simp [he]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wOh ⟨rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- a chunk shorter than `w`: `split_at` panics
    exact .done _ (.inl (.inr (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)))
  · -- `do_reserve_and_handle`: not reached
    have h1 : (SBool.and (.not (.cmp .ult .W64 (.var 2) (.bin .sub .W64 (.var 24) (.var 26))))
      (.not (.cmp .eq .W64 (.var 2) (.bin .sub .W64 (.var 24) (.var 26))))).eval E0 = true := hc.1
    rw [hres] at h1
    cases h1
  · -- the first row of the chunk
    have hLw : w ≤ chunkLen rows.length w c := by
      have h1 : (SBool.cmp .ult .W64 mS (.var 2)).eval E0 = false := hc.2.1
      by_contra hc'
      rw [hlt'.mp (by omega)] at h1
      cases h1
    have hL : chunkLen rows.length w c ≤ rows.length - 2 * w * c := by unfold chunkLen; omega
    have hi : 2 * w * c < rows.length := hcn
    have hrow : 2 * w * c < rows.length := hcn
    have h17 := base17 hA
    have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
    have hk : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e47 : gOf σO E0 47 = reg m0 .rsi + BitVec.ofNat 64 (24 * (2 * w * c)) := by
      show g 29 = _; rw [h29, show 24 * (2 * w * c) = 48 * w * c by ring]
    refine .done _ (.inr ⟨_, hA.next (B := ih) hm hpc (σ := σO) (p := 5) (lim := [(0, 0, 176)])
      (by decide +kernel)
      (fresh_row hpre hS hk (by decide +kernel) rfl rfl rfl h17 h5 hrow (by
        show some (gOf σO E0 47, 24) = _; rw [e47]))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨(df_leaf hm).trans hdf, h24, hlt, h30, h31, h34, c, 0, hcn, hw0, hLw, h29, h26,
        rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩)
    · -- the alias: the row at `R15 + R9 - 16`
      simp only [ih, List.mem_singleton] at hq
      subst hq
      show g 29 + BitVec.ofNat 64 16 = (ih.envAt k (gOf σO E0) st'.data).base 5 + BitVec.ofInt 64 16
      rw [Env.base_eq (show (ih.envAt k (gOf σO E0) st'.data).regions[5]? = some (g 29, 24) from rfl)]
      rfl
    · show g 29 + (Sym.bin .mul .W64 w3 (.lit 8)).eval E0 = _
      rw [w3_eval, hvars, h2]; rfl
    · show g 25 + (m24 (.var 26)).eval E0 = _
      rw [m24_eval]; show _ + BitVec.ofNat 64 (24 * (g 26).toNat) = _; rw [h26]; rfl
    · show (BinOp.apply .sub .W64 (mS.eval E0) (g 2)).toNat = _
      rw [sub64, BitVec.toNat_sub, hM, h2]
      omega
    · show (BinOp.apply .sub .W64 (g 28) (mS.eval E0)).toNat = _
      rw [sub64, BitVec.toNat_sub, hM, h28]
      omega
    · show g 29 + (m24 mS).eval E0 = _
      rw [m24_eval, hM]; rfl
    · show g 29 = g 29 + BitVec.ofNat 64 (24 * 0)
      simp
    · rw [Nat.add_zero]
      exact hv.frame (hm.sameOutside_within hA.wf (lim := [(0, 0, 176)]) (by decide +kernel))
        (hm.kept_ro hA.wf) fun a ha => wr_of_lim hpre hS hA (by decide +kernel) (by decide +kernel) ha

end

end

end ProverAsm.Whir.X64.FoldRows
