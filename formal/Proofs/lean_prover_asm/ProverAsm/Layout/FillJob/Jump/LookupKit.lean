module

public import ProverAsm.Layout.FillJob.Jump.RowStepsC
public import ProverAsm.Layout.FillJob.Block.Tables
public import ProverAsm.Layout.FillJob.Block.Op
public import ProverAsm.Bus.X64.Coarsen.Exit
public import ProverAsm.Layout.FillJob.Block.InitLeaf

/-!
# `JUMP`'s row loop: what the lookups' steps share

Each of a row's nine `g_at`s ends at the next one's cut: the load of `gpow[i]` (`cG`, `i` below `gpow`'s length), of
`TABLES.0[i]` (`cZ`, `TABLES` built, `i < 2^16`), of both tables' words (`cT`), or `OnceLock::initialize`'s call
(to `cI`); a leaf at a panic block stops. This module gives what such an edge asks beyond its walk and its checks:

- `ren`, `gOf_ren`, `keep_ren`, `done_ren`, `cells_ren`, `pend_ren`: the ghosts a leaf keeps or renames, as one
  `svIs` check states them (`Jump.Walks`);
- `alNew`, `aliases_lk`: the aliases of a lookup cut, its new regions' keys as the edge gives them;
- `gKey`, `zKey`, `tKey`, `lo16`, `hi16` and their values (`eval_key`, `eval_lo16`, `eval_hi16`, `hi16_cond`): the
  addresses the walks compute;
- `idx_lt`: a row's indices are below `2^32`;
- `gpow_ctx`: `gpow` in the context, its words bytes the claims read;
- `to_G`, `to_Z`, `to_T`: a leaf at a lookup's load cut, given the ghosts kept and the index.
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks TablesBuilt)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables
open ProverAsm.Contract.Layout.FillJobJump (code frameSize bufOff FrameAt)
open LeanVM.Parameters (K)
open ProverAsm.Contract.Layout.GPowInit (GPowInitSpec gPowInitializeLabel)

@[expose] public section

/-! ## The ghosts a leaf keeps -/

/-- The ghosts every lookup edge keeps: the start's, the frame's base, the row's, the row's address, the spill
table's base. -/
def lkKeep : List Nat := 17 :: keepG ++ rowG ++ [200, 26]

theorem svIs_left {σ : List (Nat × Sym)} {l l' : List (Nat × Sym)} (h : svIs σ (l ++ l') = true) :
    svIs σ l = true :=
  List.all_eq_true.mpr fun q hq => List.all_eq_true.mp h q (List.mem_append_left _ hq)

theorem svIs_right {σ : List (Nat × Sym)} {l l' : List (Nat × Sym)} (h : svIs σ (l ++ l') = true) :
    svIs σ l' = true :=
  List.all_eq_true.mpr fun q hq => List.all_eq_true.mp h q (List.mem_append_right _ hq)

section
variable [Kraken.Labels]

theorem gOf_ren {σ : List (Nat × Sym)} {R : List (Nat × Nat)} (h : svIs σ (ren R) = true) {env : Env}
    {x y : Nat} (hq : (x, y) ∈ R) : gOf σ env x = env.vars y :=
  gOf_svIs h (List.mem_map.mpr ⟨(x, y), hq, rfl⟩)

/-- **A renamed ghost** at a cut's environment. -/
theorem gOf_ren_at [Host] {σ : List (Nat × Sym)} {R : List (Nat × Nat)} (h : svIs σ (ren R) = true) {c : Cut2} {kk : Nat}
    {g : Nat → BitVec 64} {d : MachineData} {x y : Nat} (hq : (x, y) ∈ R) : gOf σ (c.envAt kk g d) x = g y :=
  gOf_ren h hq

end

theorem svKeep_ren {σ : List (Nat × Sym)} {R : List (Nat × Nat)} (h : svIs σ (ren R) = true) {l : List Nat}
    (hl : l.all (fun x => (x, x) ∈ R) = true) : svKeep σ l = true :=
  List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h (x, .var x)
    (List.mem_map.mpr ⟨(x, x), of_decide_eq_true (List.all_eq_true.mp hl x hx), rfl⟩)

/-- **The start's ghosts kept**, from the renames. -/
theorem keepOk_ren {σ : List (Nat × Sym)} {R : List (Nat × Nat)} (h : svIs σ (ren R) = true)
    (hl : lkKeep.all (fun x => (x, x) ∈ R) = true) : keepOk σ = true :=
  svKeep_ren h (List.all_eq_true.mpr fun x hx => List.all_eq_true.mp hl x (by
    simp only [lkKeep, List.cons_append, List.mem_cons, List.mem_append] at hx ⊢
    rcases hx with h | h
    · exact .inl h
    · exact .inr (.inl (.inl h))))

theorem rowG_ren {σ : List (Nat × Sym)} {R : List (Nat × Nat)} (h : svIs σ (ren R) = true)
    (hl : lkKeep.all (fun x => (x, x) ∈ R) = true) : svKeep σ rowG = true :=
  svKeep_ren h (List.all_eq_true.mpr fun x hx => List.all_eq_true.mp hl x (by
    simp only [lkKeep, List.cons_append, List.mem_cons, List.mem_append]
    exact .inr (.inl (.inr hx))))

section
variable {J : Job}

/-- **The lookups done, kept.** -/
theorem done_ren {j s : Nat} {g g' : Nat → BitVec 64} (hD : Done J j s g) {R : List (Nat × Nat)}
    (hR : ∀ x y, (x, y) ∈ R → g' x = g y) (hs : (List.range s).all (fun i => (slotG i, slotG i) ∈ R) = true) :
    Done J j s g' := fun i hi =>
  (hR _ _ (of_decide_eq_true (List.all_eq_true.mp hs i (List.mem_range.mpr hi)))).trans (hD i hi)

theorem pend_nil {j : Nat} {g : Nat → BitVec 64} : Pend J j [] g := fun _ h => absurd h List.not_mem_nil

theorem pend_one {j x i : Nat} {g : Nat → BitVec 64} (h : g x = BitVec.ofNat 64 (J.idx j i)) :
    Pend J j [(x, i)] g := fun p hp => by
  rw [List.mem_singleton] at hp
  subst hp
  exact h

/-- **One more lookup done.** -/
theorem done_succ {j s : Nat} {g : Nat → BitVec 64} (hD : Done J j s g) (hv : g (slotG s) = J.gw j s) :
    Done J j (s + 1) g := fun i hi => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
  · exact hD i h
  · exact hv

/-- **The cells read, kept.** -/
theorem cells_ren {j c c' : Nat} {g g' : Nat → BitVec 64} (hC : Cells J j c g) (hc : c' ≤ c)
    {R : List (Nat × Nat)} (hR : ∀ x y, (x, y) ∈ R → g' x = g y)
    (hs : ([228, 227, 201].take c').all (fun x => (x, x) ∈ R) = true) : Cells J j c' g' := by
  have hm := fun x (hx : x ∈ [228, 227, 201].take c') => hR x x (of_decide_eq_true (List.all_eq_true.mp hs x hx))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hm 228 (by rcases c' with _ | _ <;> simp_all)]; exact hC.1 (by omega)
  · rw [hm 227 (by rcases c' with _ | _ | _ <;> simp_all)]; exact hC.2.1 (by omega)
  · rw [hm 201 (by rcases c' with _ | _ | _ | _ <;> simp_all)]; exact hC.2.2 (by omega)

/-- **The indices still needed, renamed.** -/
theorem pend_ren {j : Nat} {L L' : List (Nat × Nat)} {g g' : Nat → BitVec 64} (hP : Pend J j L g)
    {R : List (Nat × Nat)} (hR : ∀ x y, (x, y) ∈ R → g' x = g y)
    (hs : L'.all (fun p => R.any fun q => q.1 == p.1 && L.contains (q.2, p.2)) = true) : Pend J j L' g' :=
  fun p hp => by
    obtain ⟨q, hq, hq'⟩ := List.any_eq_true.mp (List.all_eq_true.mp hs p hp)
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hq'
    obtain ⟨e1, e2⟩ := hq'
    rw [← e1, hR q.1 q.2 hq]
    exact hP (q.2, p.2) e2

end

/-! ## The aliases of a lookup cut -/

section
variable [Kraken.Labels]

theorem eval_subst {σ : List (Nat × Sym)} {envA envB : Env} (hB : ∀ x, envB.vars x = gOf σ envA x) :
    ∀ e : Sym, varsOnly e = true → e.eval envB = (subst σ e).eval envA
  | .var x, _ => hB x
  | .lit _, _ => rfl
  | .bin op w a b, h => by
    simp only [varsOnly, Bool.and_eq_true] at h
    simp only [Sym.eval, subst, eval_subst hB a h.1, eval_subst hB b h.2]
  | .un op w a, h => by
    simp only [varsOnly] at h
    simp only [Sym.eval, subst, eval_subst hB a h]
  | .reg _, h | .ptr _ _, h | .label _, h | .load _ _ _, h | .loadx _ _ _ _, h | .retAddr, h | .vreg _ _, h
  | .tern _ _ _ _ _, h | .ite _ _ _, h => by simp [varsOnly] at h

/-- **A new region's alias** at `B`, from `alNew`. -/
theorem alias_newOf [Host] {σ : List (Nat × Sym)} {B : Cut2} (h : alNew σ B = true) {kk : Nat} {envA : Env}
    {d : MachineData} {q : Sym × Nat × Int} (hq : q ∈ B.aliases) (h13 : 13 ≤ q.2.1) :
    q.1.eval (B.envAt kk (gOf σ envA) d) = (B.envAt kk (gOf σ envA) d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hq' := List.all_eq_true.mp h q hq
  simp only [show decide (q.2.1 < 13) = false from decide_eq_false (by omega), Bool.false_or, Bool.and_eq_true,
    beq_iff_eq] at hq'
  obtain ⟨⟨ho, hv⟩, hm⟩ := hq'
  cases hr : B.rs[q.2.1]? with
  | none => rw [hr] at hm; cases hm
  | some p =>
    rw [hr] at hm
    have hm' : sv σ p.1 = subst σ q.1 := beq_iff_eq.mp hm
    rw [base_envAt hr, ho, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      eval_subst (fun _ => rfl) q.1 hv]
    show _ = (sv σ p.1).eval envA
    rw [hm']

end

/-- A cut of the row loop past its head: the frame and `TABLES` its regions 0 and 5, the spill table 9, the row
11, the row loop's bounds, the row's address an alias of region 11. -/
structure LoopCut (c : Cut2) : Prop extends RowCut c where
  r9 : c.rs[9]? = some (26, 16)
  r11 : c.rs[11]? = some (33, 24)
  bounds : c.bounds = rowBounds
  al : c.S.aliases.lookup (.var 200) = some (11, 0)
  als : ∀ q ∈ c.aliases, q = (.var 200, 11, 0) ∨ 13 ≤ q.2.1

section
variable [Host] {k : Nat} {J : Job}

/-- **A lookup cut's aliases**: the row's address kept, the new regions' keys the edge's. -/
theorem aliases_lk {A B : Cut2} (hcA : LoopCut A) (hcB : LoopCut B) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {σ : List (Nat × Sym)}
    (hal : alNew σ B = true) (h33 : gOf σ (A.envAt k g st.data) 33 = g 33)
    (h200 : gOf σ (A.envAt k g st.data) 200 = g 200) {d : MachineData} :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) d) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rcases hcB.als q hq with rfl | h13
  · exact alias_keep hA hcA.al hcA.r11 hcB.r11 h33
      (by rw [eval_var_envAt, eval_var_envAt, h200])
  · exact alias_newOf hal hq h13

end

/-! ## The walks' addresses -/

section
variable [Kraken.Labels] {env : Env}

theorem eval_redS {lo hi : Sym} {a b : BitVec 64} (ha : lo.eval env = a) (hb : hi.eval env = b) :
    (redS lo hi).eval env = reduceTail a b := by
  have hs : (sS hi).eval env = b ^^^ b >>> 60 ^^^ b >>> 61 := by
    simp only [sS, Sym.eval, hb, BinOp.apply, ext, low, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq]
    show b >>> 60 ^^^ b >>> 61 ^^^ b = _
    ac_rfl
  simp only [redS, Sym.eval, ha, hs, BinOp.apply, ext, low, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq,
    reduceTail]
  generalize b ^^^ b >>> 60 ^^^ b >>> 61 = x
  show x + x ^^^ a ^^^ (x <<< 4 ^^^ x * 8#64) ^^^ x = _
  have h1 : x + x = x <<< 1 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 1 = 2#64 by decide, BitVec.mul_two]
  have h3 : x * 8#64 = x <<< 3 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 3 = 8#64 by decide]
  rw [h1, h3]
  ac_rfl

theorem eval_key {r o : Nat} {b : BitVec 64} {ix : Sym} {n : Nat} (hb : env.load r o 8 = b)
    (hx : ix.eval env = BitVec.ofNat 64 n) :
    (Sym.bin .add .W64 (.load r o 8) (.bin .mul .W64 ix (.lit 8))).eval env = b + BitVec.ofNat 64 (8 * n) := by
  simp only [Sym.eval, hb, hx, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod]
  rw [Nat.mul_comm, show (8 : Nat) % 2 ^ 64 = 8 from rfl]

theorem eval_lo16 {ix : Sym} {n : Nat} (hx : ix.eval env = BitVec.ofNat 64 n) :
    (lo16 ix).eval env = BitVec.ofNat 64 (n % 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [lo16, Sym.eval, hx, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd n (by decide : 2 ^ 16 ∣ 2 ^ 64), Nat.mod_eq_of_lt (a := n % 2 ^ 16) (by omega)]

theorem eval_hi16 {ix : Sym} {n : Nat} (hx : ix.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) :
    (hi16 ix).eval env = BitVec.ofNat 64 (n / 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [hi16, Sym.eval, hx, BinOp.apply, UnOp.apply, ext, low, shiftCount, shiftMask, Width.bits,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show BitVec.ushiftRight (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n))))
      (16 % 2 ^ 64 % 2 ^ 8 &&& 31) = BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n))) >>> 16
    from rfl, BitVec.toNat_ushiftRight]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hn]

theorem eval_hi16L {ix : Sym} {n : Nat} (hx : ix.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) :
    (hi16L ix).eval env = BitVec.ofNat 64 (n / 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [hi16L, Sym.eval, hx, BinOp.apply, ext, low, shiftCount, shiftMask, Width.bits,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show BitVec.ushiftRight (BitVec.setWidth 32 (BitVec.ofNat 64 n)) (16 % 2 ^ 64 % 2 ^ 8 &&& 31) =
      BitVec.setWidth 32 (BitVec.ofNat 64 n) >>> 16 from rfl, BitVec.toNat_ushiftRight]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt hn]

/-- **The test `i / 2^16 = 0`**, `hi` the value `i / 2^16` of a `u32`. -/
theorem hi16_cond {hi : Sym} {n : Nat} (hh : hi.eval env = BitVec.ofNat 64 (n / 2 ^ 16)) (hn : n < 2 ^ 32) :
    (SBool.cmp .eq .W32 hi (.lit 0)).eval env = decide (n < 2 ^ 16) := by
  simp only [SBool.eval, Sym.eval, hh]
  simp only [CmpOp.apply, low, Width.bits]
  by_cases h : n < 2 ^ 16
  · simp only [h, decide_true, Nat.div_eq_of_lt h]
    decide
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (a := n / 2 ^ 16) (by omega), Nat.mod_eq_of_lt (a := n / 2 ^ 16) (by omega)] at this
    omega

end

/-! ## A row's indices -/

section
variable [Kraken.Labels] {J : Job}

/-- **A row's indices are below `2^32`**: the row's fields and its `Jump`'s offsets are `u32`s. -/
theorem idx_lt {j : Nat} {g : Nat → BitVec 64} {m : MachineData} (h : RowIn J j g m) (i : Nat) :
    J.idx j i < 2 ^ 32 := by
  have hrow : JrowAt J.m0.dmem (g 33) (J.r j) := h.1.2.2.2.2.2.2.1
  obtain ⟨-, -, hprog, -, hOp⟩ := h
  rw [hprog] at hOp
  obtain ⟨-, -, -, h2, h3, h4⟩ := hOp
  obtain ⟨h0, h1, h5, h6, h7, h8⟩ := hrow
  match i with
  | 0 => exact u32_lt h0
  | 1 => exact u32_lt h1
  | 2 => exact u32_lt h2
  | 3 => exact u32_lt h3
  | 4 => exact u32_lt h4
  | 5 => exact u32_lt h5
  | 6 => exact u32_lt h6
  | 7 => exact u32_lt h7
  | _ + 8 => exact u32_lt h8

end


/-! ## Sub-ranges -/

theorem sub_noWrap {b : BitVec 64} {N o n : Nat} (h : NoWrap b N) (hn : 0 < n) (ho : o + n ≤ N) :
    NoWrap (b + BitVec.ofNat 64 o) n := by
  unfold NoWrap at h ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem sub_apart {b c : BitVec 64} {N o n m : Nat} (h : Apart b N c m) (hnw : NoWrap b N) (hn : 0 < n)
    (ho : o + n ≤ N) :
    Apart (b + BitVec.ofNat 64 o) n c m := by
  unfold NoWrap at hnw
  unfold Apart at h ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem not_inRange_of_apart {b c p : BitVec 64} {n m : Nat} (h : Apart b n c m) (hb : NoWrap b n)
    (hc : NoWrap c m) (hp : InRange b n p) : ¬ InRange c m p := fun hq => by
  unfold NoWrap at hb hc
  rw [inRange_iff hb] at hp
  rw [inRange_iff hc] at hq
  unfold Apart at h
  omega

/-! ## Memory across a leaf -/

section
variable [Host] {k : Nat} {J : Job}

/-- **A byte off the frame region** after a leaf writing only the frame: as at the cut. -/
theorem leaf_off (hJ : Start J) {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 8, frameSize + 8)] = true)
    {p : BitVec 64} (hp : ¬ InFrameB J.m0 frameSize p) : st'.data.dmem.get? p = st.data.dmem.get? p := by
  refine leaf_out hJ hc hA hm le_rfl hw p fun h => hp ?_
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have hS := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfb := Fragment.fragBase_toNat (m := J.m0) (by have := hS.1; have := hJ.s8; omega)
  have hfnw := hJ.frame_noWrap
  unfold InFrameB
  rw [show frameSize + 8 - 8 = frameSize from rfl, inRange_iff hnw] at h
  unfold NoWrap at hfnw
  rw [inRange_iff hfnw, hfb]
  have := hS.1
  have := hJ.s8
  omega

/-- **`TABLES` built, after a leaf** writing only the frame. -/
theorem built_leaf (hJ : Start J) {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 8, frameSize + 8)] = true)
    (hb : Built st.data.dmem) : Built st'.data.dmem := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  exact built_agree hb fun p hp => leaf_off hJ hc hA hm hw fun hf => (frame_byte hpre hJ.s8 hf).2.2.1 hp

/-- **`TABLES`' table `kk` at a cut**, built: its buffer as region 5's word `24 kk + 8` loads it, mapped, not
wrapping, its words, apart from the frame region and `TABLES`, outer memory, off the start's stack. -/
theorem tables_at (hJ : Start J) {c : Cut2} (hc : RowCut c) {g : Nat → BitVec 64} {st : MachineState} (hC : Common J g st.data)
    (hb : Built st.data.dmem) {kk : Nat} (hk : kk < 2) :
    ∃ buf : BitVec 64, (c.envAt k g st.data).load 5 (24 * kk + 8) 8 = buf ∧ Mapped st.data.dmem buf (8 * 2 ^ 16) ∧
      NoWrap buf (8 * 2 ^ 16) ∧
      (∀ i < 2 ^ 16, BytesAt st.data.dmem (off buf (8 * i))
        (LeanVM.Protocol.KeccakHash.wordBytes (LeanVM.Parameters.g ^ (2 ^ (16 * kk) * i)).lane)) ∧
      Apart buf (8 * 2 ^ 16) (Fragment.fragBase J.m0) (frameSize + 8) ∧
      Apart buf (8 * 2 ^ 16) (addrOf gPowTablesLabel) 56 ∧ (∀ i < 8 * 2 ^ 16, J.Out (buf + BitVec.ofNat 64 i)) ∧
      ∀ i < 8 * 2 ^ 16, ¬ scratch J.m0 J.S (buf + BitVec.ofNat 64 i) := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  obtain ⟨σ, hrt⟩ := hC.1
  obtain ⟨buf, hu, hmap, hnw, hby, haf, hat, hout, hns⟩ := tables_buf hpre hJ.s8 hrt hb hk
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have hr5 : (c.envAt k g st.data).regions[5]? = some (g 22, 56) := by
    show (c.regions g)[5]? = _
    rw [Cut.regions_get, hc.r5, Option.map_some]
  refine ⟨buf, ?_, hmap, hnw, hby, haf, hat, hout, hns⟩
  rw [ProverAsm.Bus.X64.Coarsen.load_usize hr5 (by rw [h22]; exact hu), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A word of `TABLES`' table `kk`** after a leaf writing only the frame: a new region of 8 bytes, mapped, not
wrapping, apart from the frame region and `TABLES`, outer memory, holding `g^(2^(16 kk) i)`. -/
theorem tword_leaf (hJ : Start J) {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 8, frameSize + 8)] = true)
    {buf : BitVec 64} (hmap : Mapped st.data.dmem buf (8 * 2 ^ 16)) (hnw : NoWrap buf (8 * 2 ^ 16))
    {kk : Nat} (hby : ∀ i < 2 ^ 16, BytesAt st.data.dmem (off buf (8 * i))
      (LeanVM.Protocol.KeccakHash.wordBytes (LeanVM.Parameters.g ^ (2 ^ (16 * kk) * i)).lane))
    (haf : Apart buf (8 * 2 ^ 16) (Fragment.fragBase J.m0) (frameSize + 8))
    (hat : Apart buf (8 * 2 ^ 16) (addrOf gPowTablesLabel) 56) (hout : ∀ i < 8 * 2 ^ 16, J.Out (buf + BitVec.ofNat 64 i))
    {n : Nat} (hn : n < 2 ^ 16) :
    Mapped st'.data.dmem (buf + BitVec.ofNat 64 (8 * n)) 8 ∧ NoWrap (buf + BitVec.ofNat 64 (8 * n)) 8 ∧
      Apart (buf + BitVec.ofNat 64 (8 * n)) 8 (Fragment.fragBase J.m0) (frameSize + 8) ∧
      Apart (buf + BitVec.ofNat 64 (8 * n)) 8 (addrOf gPowTablesLabel) 56 ∧
      (∀ i < 8, J.Out (buf + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 i)) ∧
      ∀ u < 8, st'.data.dmem.get? (buf + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 u) =
        some (Sym.byteOf (kWord (LeanVM.Parameters.g ^ (2 ^ (16 * kk) * n))) u) := by
  have hk' : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hfnw := hJ.frame_noWrap
  have e : ∀ i, buf + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 i = buf + BitVec.ofNat 64 (8 * n + i) := fun i => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hoff : ∀ u < 8, ¬ InFrameB J.m0 frameSize (buf + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 u) :=
    fun u hu => by
      rw [e]
      exact not_inRange_of_apart haf hnw hfnw (inRange_off _ (by omega))
  refine ⟨fun i hi => by
      have := hk' _ (show (st.data.dmem.get? (buf + BitVec.ofNat 64 (8 * n + i))).isSome from hmap _ (by omega))
      rwa [← e] at this, sub_noWrap hnw (by omega) (by omega),
    sub_apart haf hnw (by omega) (by omega), sub_apart hat hnw (by omega) (by omega), fun i hi => by rw [e]; exact hout _ (by omega),
    fun u hu => ?_⟩
  rw [leaf_off hJ hc hA hm hw (hoff u hu)]
  have := hby n hn u (by rw [length_wordBytes8]; exact hu)
  rw [show off buf (8 * n) = buf + BitVec.ofNat 64 (8 * n) from rfl] at this
  rw [this]
  exact congrArg some (toBytes_getElem _ (by rw [length_toBytes]; exact hu))

end

/-! ## `gpow` -/

section
variable [Kraken.Labels] {J : Job}

/-- **`gpow` in the context**: its buffer and length at the context's words 40 and 48, bytes the claims read, its
words bytes the claims read. -/
theorem gpow_ctx (hJ : Start J) :
    ∃ gb : BitVec 64, UsizeAt J.m0.dmem (off J.y.ctx 40) gb.toNat ∧ UsizeAt J.m0.dmem (off J.y.ctx 48) J.a.gpow.size ∧
      (∀ i < 8, J.a.reads (off J.y.ctx 40 + BitVec.ofNat 64 i)) ∧ (∀ i < 8, J.a.reads (off J.y.ctx 48 + BitVec.ofNat 64 i)) ∧
      KsAt J.m0.dmem gb J.a.gpow.toList ∧ ∀ i < 8 * J.a.gpow.size, J.a.reads (gb + BitVec.ofNat 64 i) := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  obtain ⟨-, -, -, ⟨gb, hgb, hlen, hks⟩, -⟩ := FillInv.ctxAt_reads hpre.2.1
  obtain ⟨hgb', hR1⟩ := UsizeAt.of_restrictTo hgb
  obtain ⟨hlen', hR2⟩ := UsizeAt.of_restrictTo hlen
  obtain ⟨hks', hR⟩ := KsAt.of_restrictTo hks
  exact ⟨gb, hgb', hlen', hR1, hR2, hks', fun i hi => hR i (by simpa using hi)⟩

end


/-! ## A leaf at a lookup's load cut -/

/-- A lookup's `TABLES.0` load cut: region 13 its word, born. -/
structure ZCut (B : Cut2) : Prop extends LoopCut B where
  len : B.rs.length = 14
  r13 : B.rs[13]? = some (35, 8)
  ro13 : 13 ∈ B.ro
  born13 : 13 ∈ B.born
  fr : ∀ r < B.rs.length, r ∉ B.ro → r = 0 ∨ r = 5

/-- A lookup's two tables' load cut: regions 13 and 14 their words, born. -/
structure TCut (B : Cut2) : Prop extends LoopCut B where
  len : B.rs.length = 15
  r13 : B.rs[13]? = some (35, 8)
  r14 : B.rs[14]? = some (36, 8)
  ro13 : 13 ∈ B.ro
  ro14 : 14 ∈ B.ro
  born13 : 13 ∈ B.born
  born14 : 14 ∈ B.born
  fr : ∀ r < B.rs.length, r ∉ B.ro → r = 0 ∨ r = 5

/-- A lookup's `gpow` load cut: region 13 its word, not born. -/
structure GCut (B : Cut2) : Prop extends LoopCut B where
  len : B.rs.length = 14
  r13 : B.rs[13]? = some (35, 8)
  ro13 : 13 ∈ B.ro
  nb13 : 13 ∉ B.born
  fr : ∀ r < B.rs.length, r ∉ B.ro → r = 0 ∨ r = 5

section
variable [Host] {k : Nat} {J : Job}

omit [Host] in
/-- **`g_at` past `gpow`, as a word**: `g^i`. -/
theorem gw_pow {j i : Nat} (hle : J.a.gpow.size ≤ J.idx j i) :
    J.gw j i = kWord (LeanVM.Parameters.g ^ J.idx j i) := by
  rw [Job.gw, gAt_of_le (jctx J.a) hle]

/-- **A leaf at a lookup's `TABLES.0` load cut** (`TABLES` built, the index `ix` past `gpow` and below `2^16`), given
the ghosts it keeps (`R`, with `lkKeep`) and the lookups done, cells read and indices needed after it. -/
theorem to_Z (hJ : Start J) {A : Cut2} (hcA : LoopCut A) {i : Nat} (hcB : ZCut (lkCut i .Z))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + (lkCut i .Z).i))
    (hok : edgeOk2 (mkσ edgeCap [] A (lkCut i .Z) S) A (lkCut i .Z) 13 S dirtyAll = true) {R : List (Nat × Nat)}
    (hR : svIs (mkσ edgeCap [] A (lkCut i .Z) S) (ren R) = true) {X : List (Nat × Sym)}
    (hX : svIs (mkσ edgeCap [] A (lkCut i .Z) S) X = true) {ix : Sym} (h35 : (35, zKey ix) ∈ X)
    (hal : alNew (mkσ edgeCap [] A (lkCut i .Z) S) (lkCut i .Z) = true) (hwb : writesWithin S [(0, 8, bufOff + 8)] = true)
    (hkR : lkKeep.all (fun x => (x, x) ∈ R) = true) {j : Nat} (hRI : RowIn J j g st.data)
    (hb : Built st.data.dmem) (hix : ix.eval (A.envAt k g st.data) = BitVec.ofNat 64 (J.idx j i))
    (hle : J.a.gpow.size ≤ J.idx j i) (h16 : J.idx j i < 2 ^ 16)
    (hD : Done J j i (gOf (mkσ edgeCap [] A (lkCut i .Z) S) (A.envAt k g st.data)))
    (hCl : Cells J j (if i < 5 then 1 else 3) (gOf (mkσ edgeCap [] A (lkCut i .Z) S) (A.envAt k g st.data)))
    (hPd : Pend J j (pendOf i .Z) (gOf (mkσ edgeCap [] A (lkCut i .Z) S) (A.envAt k g st.data))) :
    At2 k J.m0 8 J.Out H0 (lkCut i .Z) (LkAt J i .Z) (gOf (mkσ edgeCap [] A (lkCut i .Z) S) (A.envAt k g st.data)) st' := by
  have hwf := writesWithin_widen hwb le_rfl (show bufOff + 8 ≤ frameSize + 8 by decide)
  have ek : ∀ x ∈ lkKeep, gOf (mkσ edgeCap [] A (lkCut i .Z) S) (A.envAt k g st.data) x = g x := fun x hx =>
    gOf_ren_at hR (of_decide_eq_true (List.all_eq_true.mp hkR x hx))
  have hkp := keepOk_ren hR hkR
  have hC := hRI.1.1
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  obtain ⟨buf, hl, hmap, hnw, hby, haf, hat, hout, hns⟩ :=
    tables_at hJ hcA.toRowCut (k := k) hC hb (kk := 0) (by decide)
  have e35 : gOf (mkσ edgeCap [] A (lkCut i .Z) S) (A.envAt k g st.data) 35 = buf + BitVec.ofNat 64 (8 * J.idx j i) :=
    (gOf_svIs hX h35).trans (eval_key hl hix)
  obtain ⟨hmp, hnw', ha0, ha5, hout', hbytes⟩ := tword_leaf hJ hcA.toRowCut hA hm hwf hmap hnw hby haf hat hout h16
  refine row_next hcA.toRowCut hcB.toRowCut hA hm hpc hok hkp ?_ (aliases_lk hcA hcB.toLoopCut hA hal
    (ek 33 (by decide)) (ek 200 (by decide))) (bounds_row hA hcA.bounds hcB.bounds hcA.r0 hcB.r0 hcA.r9 hcB.r9
    (ek 27 (by decide)) (ek 17 (by decide)) (ek 26 (by decide))) ?_
  · refine fresh_new hcB.toRowCut hcB.fr fun r hr13 x n hx => ?_
    have hr : r = 13 := by
      have := (List.getElem?_eq_some_iff.mp hx).1
      rw [hcB.len] at this
      omega
    subst hr
    rw [hcB.r13, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    rw [e35, ek 17 (by decide), ek 22 (by decide), h17, h22]
    exact ⟨hcB.ro13, hmp, hnw', ha0, ha5, fun h => absurd hcB.born13 h, fun _ i hi => .inl (hout' i hi)⟩
  · refine ⟨j, rowIn_leaf hJ hcA.toRowCut hA hm hwb hkp (rowG_ren hR hkR) hRI, hD, hCl, hPd, fun u hu => ?_,
      built_leaf hJ hcA.toRowCut hA hm hwf hb, fun u hu => ?_⟩
    · rw [e35, hbytes u hu, gw_pow hle]
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
    · rw [e35, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hns _ (by omega)

/-- **A leaf at a lookup's two tables' load cut** (`TABLES` built, the index `ix` past `gpow`). -/
theorem to_T (hJ : Start J) {A : Cut2} (hcA : LoopCut A) {i : Nat} (hcB : TCut (lkCut i .T))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + (lkCut i .T).i))
    (hok : edgeOk2 (mkσ edgeCap [] A (lkCut i .T) S) A (lkCut i .T) 13 S dirtyAll = true) {R : List (Nat × Nat)}
    (hR : svIs (mkσ edgeCap [] A (lkCut i .T) S) (ren R) = true) {X : List (Nat × Sym)}
    (hX : svIs (mkσ edgeCap [] A (lkCut i .T) S) X = true) {ix hi : Sym} (h35 : (35, zKey (lo16 ix)) ∈ X)
    (h36 : (36, tKey hi) ∈ X)
    (hal : alNew (mkσ edgeCap [] A (lkCut i .T) S) (lkCut i .T) = true) (hwb : writesWithin S [(0, 8, bufOff + 8)] = true)
    (hkR : lkKeep.all (fun x => (x, x) ∈ R) = true) {j : Nat} (hRI : RowIn J j g st.data)
    (hb : Built st.data.dmem) (hix : ix.eval (A.envAt k g st.data) = BitVec.ofNat 64 (J.idx j i))
    (hhi : hi.eval (A.envAt k g st.data) = BitVec.ofNat 64 (J.idx j i / 2 ^ 16)) (hle : J.a.gpow.size ≤ J.idx j i)
    (hD : Done J j i (gOf (mkσ edgeCap [] A (lkCut i .T) S) (A.envAt k g st.data)))
    (hCl : Cells J j (if i < 5 then 1 else 3) (gOf (mkσ edgeCap [] A (lkCut i .T) S) (A.envAt k g st.data)))
    (hPd : Pend J j (pendOf i .T) (gOf (mkσ edgeCap [] A (lkCut i .T) S) (A.envAt k g st.data))) :
    At2 k J.m0 8 J.Out H0 (lkCut i .T) (LkAt J i .T) (gOf (mkσ edgeCap [] A (lkCut i .T) S) (A.envAt k g st.data)) st' := by
  have hwf := writesWithin_widen hwb le_rfl (show bufOff + 8 ≤ frameSize + 8 by decide)
  have ek : ∀ x ∈ lkKeep, gOf (mkσ edgeCap [] A (lkCut i .T) S) (A.envAt k g st.data) x = g x := fun x hx =>
    gOf_ren_at hR (of_decide_eq_true (List.all_eq_true.mp hkR x hx))
  have hkp := keepOk_ren hR hkR
  have hC := hRI.1.1
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI i
  have hlo : J.idx j i % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hhi' : J.idx j i / 2 ^ 16 < 2 ^ 16 := by omega
  obtain ⟨b0, hl0, hmap0, hnw0, hby0, haf0, hat0, hout0, hns0⟩ :=
    tables_at hJ hcA.toRowCut (k := k) hC hb (kk := 0) (by decide)
  obtain ⟨b1, hl1, hmap1, hnw1, hby1, haf1, hat1, hout1, hns1⟩ :=
    tables_at hJ hcA.toRowCut (k := k) hC hb (kk := 1) (by decide)
  have e35 : gOf (mkσ edgeCap [] A (lkCut i .T) S) (A.envAt k g st.data) 35 = b0 + BitVec.ofNat 64 (8 * (J.idx j i % 2 ^ 16)) :=
    (gOf_svIs hX h35).trans (eval_key hl0 (eval_lo16 hix))
  have e36 : gOf (mkσ edgeCap [] A (lkCut i .T) S) (A.envAt k g st.data) 36 = b1 + BitVec.ofNat 64 (8 * (J.idx j i / 2 ^ 16)) :=
    (gOf_svIs hX h36).trans
      (eval_key hl1 hhi)
  obtain ⟨hmp0, hnw0', ha00, ha50, hout0', hbytes0⟩ :=
    tword_leaf hJ hcA.toRowCut hA hm hwf hmap0 hnw0 hby0 haf0 hat0 hout0 hlo
  obtain ⟨hmp1, hnw1', ha01, ha51, hout1', hbytes1⟩ :=
    tword_leaf hJ hcA.toRowCut hA hm hwf hmap1 hnw1 hby1 haf1 hat1 hout1 hhi'
  refine row_next hcA.toRowCut hcB.toRowCut hA hm hpc hok hkp ?_ (aliases_lk hcA hcB.toLoopCut hA hal
    (ek 33 (by decide)) (ek 200 (by decide))) (bounds_row hA hcA.bounds hcB.bounds hcA.r0 hcB.r0 hcA.r9 hcB.r9
    (ek 27 (by decide)) (ek 17 (by decide)) (ek 26 (by decide))) ?_
  · refine fresh_new hcB.toRowCut hcB.fr fun r hr13 x n hx => ?_
    have hr : r = 13 ∨ r = 14 := by
      have := (List.getElem?_eq_some_iff.mp hx).1
      rw [hcB.len] at this
      omega
    rcases hr with rfl | rfl
    · rw [hcB.r13, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      rw [e35, ek 17 (by decide), ek 22 (by decide), h17, h22]
      exact ⟨hcB.ro13, hmp0, hnw0', ha00, ha50, fun h => absurd hcB.born13 h, fun _ i hi => .inl (hout0' i hi)⟩
    · rw [hcB.r14, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      rw [e36, ek 17 (by decide), ek 22 (by decide), h17, h22]
      exact ⟨hcB.ro14, hmp1, hnw1', ha01, ha51, fun h => absurd hcB.born14 h, fun _ i hi => .inl (hout1' i hi)⟩
  · refine ⟨j, rowIn_leaf hJ hcA.toRowCut hA hm hwb hkp (rowG_ren hR hkR) hRI, hD, hCl, hPd, _, _,
      fun u hu => by rw [e35, hbytes0 u hu], fun u hu => by rw [e36, hbytes1 u hu], ?_, fun u hu => ⟨?_, ?_⟩⟩
    · rw [gw_pow hle, kWord_gPow_split (J.idx j i)]
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    · rw [e35, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hns0 _ (by omega)
    · rw [e36, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hns1 _ (by omega)

/-- **A leaf at a lookup's `gpow` load cut** (the index `ix` below `gpow`'s length, `gpow`'s buffer `gb`). -/
theorem to_G (hJ : Start J) {A : Cut2} (hcA : LoopCut A) {i : Nat} (hcB : GCut (lkCut i .G))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + (lkCut i .G).i))
    (hok : edgeOk2 (mkσ edgeCap [] A (lkCut i .G) S) A (lkCut i .G) 13 S dirtyAll = true) {R : List (Nat × Nat)}
    (hR : svIs (mkσ edgeCap [] A (lkCut i .G) S) (ren R) = true) {X : List (Nat × Sym)}
    (hX : svIs (mkσ edgeCap [] A (lkCut i .G) S) X = true) {ix : Sym} (h35 : (35, gKey ix) ∈ X)
    (hal : alNew (mkσ edgeCap [] A (lkCut i .G) S) (lkCut i .G) = true) (hwb : writesWithin S [(0, 8, bufOff + 8)] = true)
    (hkR : lkKeep.all (fun x => (x, x) ∈ R) = true) {j : Nat} (hRI : RowIn J j g st.data)
    (hix : ix.eval (A.envAt k g st.data) = BitVec.ofNat 64 (J.idx j i)) (hlt : J.idx j i < J.a.gpow.size)
    {gb : BitVec 64} (hgb : (A.envAt k g st.data).load 7 40 8 = gb) (hks : KsAt J.m0.dmem gb J.a.gpow.toList)
    (hksR : ∀ u < 8 * J.a.gpow.size, J.a.reads (gb + BitVec.ofNat 64 u))
    (hD : Done J j i (gOf (mkσ edgeCap [] A (lkCut i .G) S) (A.envAt k g st.data)))
    (hCl : Cells J j (if i < 5 then 1 else 3) (gOf (mkσ edgeCap [] A (lkCut i .G) S) (A.envAt k g st.data)))
    (hPd : Pend J j (pendOf i .G) (gOf (mkσ edgeCap [] A (lkCut i .G) S) (A.envAt k g st.data)))
    (h100 : i ≠ 4 ∧ i < 8 → gOf (mkσ edgeCap [] A (lkCut i .G) S) (A.envAt k g st.data) 100 = BitVec.ofNat 64 J.a.gpow.size) :
    At2 k J.m0 8 J.Out H0 (lkCut i .G) (LkAt J i .G) (gOf (mkσ edgeCap [] A (lkCut i .G) S) (A.envAt k g st.data)) st' := by
  have hwf := writesWithin_widen hwb le_rfl (show bufOff + 8 ≤ frameSize + 8 by decide)
  have ek : ∀ x ∈ lkKeep, gOf (mkσ edgeCap [] A (lkCut i .G) S) (A.envAt k g st.data) x = g x := fun x hx =>
    gOf_ren_at hR (of_decide_eq_true (List.all_eq_true.mp hkR x hx))
  have hkp := keepOk_ren hR hkR
  have hC := hRI.1.1
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have e35 : gOf (mkσ edgeCap [] A (lkCut i .G) S) (A.envAt k g st.data) 35 = gb + BitVec.ofNat 64 (8 * J.idx j i) :=
    (gOf_svIs hX h35).trans (eval_key hgb hix)
  have hsz : 8 * J.a.gpow.toList.length = 8 * J.a.gpow.size := by simp
  have hgnw : NoWrap gb (8 * J.a.gpow.size) := by have := hks.1; rwa [hsz] at this
  have hnw : NoWrap (gb + BitVec.ofNat 64 (8 * J.idx j i)) 8 := sub_noWrap hgnw (by decide) (by omega)
  have e : ∀ u, gb + BitVec.ofNat 64 (8 * J.idx j i) + BitVec.ofNat 64 u = gb + BitVec.ofNat 64 (8 * J.idx j i + u) :=
    fun u => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrd : ∀ u < 8, Rd J (gb + BitVec.ofNat 64 (8 * J.idx j i) + BitVec.ofNat 64 u) := fun u hu =>
    .inr (by rw [e]; exact hksR _ (by omega))
  have hk' : Kept J.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  refine row_next hcA.toRowCut hcB.toRowCut hA hm hpc hok hkp
    (fresh13 hJ hcB.toRowCut hcB.fr hcB.len hcB.r13 hcB.ro13 hcB.nb13 hk' ((ek 17 (by decide)).trans h17)
      ((ek 22 (by decide)).trans h22) (by rw [e35]; exact hnw) (by rw [e35]; exact hrd))
    (aliases_lk hcA hcB.toLoopCut hA hal (ek 33 (by decide)) (ek 200 (by decide)))
    (bounds_row hA hcA.bounds hcB.bounds hcA.r0 hcB.r0 hcA.r9 hcB.r9 (ek 27 (by decide)) (ek 17 (by decide))
      (ek 26 (by decide))) ?_
  refine ⟨j, rowIn_leaf hJ hcA.toRowCut hA hm hwb hkp (rowG_ren hR hkR) hRI, hD, hCl, hPd,
    ld_leaf hJ hcA.toRowCut hA hm hwf h22 e35 hrd fun u hu => ?_, h100⟩
  have hw := gpow_word hks hlt u (by rw [length_wordBytes8]; exact hu)
  rw [show off gb (8 * J.idx j i) = gb + BitVec.ofNat 64 (8 * J.idx j i) from rfl] at hw
  rw [hw, Job.gw, gAt_of_lt (jctx J.a) hlt]
  exact congrArg some (toBytes_getElem _ (by rw [length_toBytes]; exact hu))

end

/-! ## `OnceLock::initialize`'s call -/

section
variable [Host] {k : Nat} {J : Job}

omit [Host] in
theorem gC_nil [Kraken.Labels] (σ : List (Nat × Sym)) (env : Env) (d : MachineData) :
    Cfg.gC σ [] [] env d = gOf σ env := rfl

/-- **`RowIn` with other ghosts and memory**: the row's ghosts kept, `Common` and the buffer at the new state. -/
theorem rowIn_move {j : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (h : RowIn J j g d)
    (e : ∀ x ∈ rowG, g' x = g x) (hC : Common J g' d') (hbuf : ∀ buf, J.BufIs d buf → J.BufIs d' buf) :
    RowIn J j g' d' := by
  obtain ⟨⟨-, h27, hjl, h220, h225, hb, hrow, hrr⟩, h229, hprog, h34, hOp⟩ := h
  exact ⟨⟨hC, by rw [e 27 (by decide)]; exact h27, hjl, by rw [e 220 (by decide)]; exact h220,
    by rw [e 225 (by decide)]; exact h225, hbuf _ hb, by rw [e 33 (by decide)]; exact hrow,
    by rw [e 33 (by decide)]; exact hrr⟩, by rw [e 229 (by decide)]; exact h229, hprog,
    by rw [e 34 (by decide)]; exact h34, by rw [e 34 (by decide)]; exact hOp⟩

/-- **The buffer after a leaf** writing the frame region below it (region 0's `[0, bufOff + 8)`). -/
theorem buf_leaf0 (hJ : Start J) {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 0, bufOff + 8)] = true)
    {buf : Buf 14} (hb : J.BufIs st.data buf) : J.BufIs st'.data buf := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have hS := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfb := Fragment.fragBase_toNat (m := J.m0) (by have := hS.1; have := hJ.s8; omega)
  have hr0 := Fragment.region0 hA hc.r0 st.data
  intro cc hcc kk hkk u hu
  rw [hm.sameOutside_within hA.wf hw _ fun h => ?_]
  · exact hb cc hcc kk hkk u hu
  obtain ⟨q, hq, b, sz, hb', h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  have hk32 : kk < 32 := hkk
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat] at h2
  unfold NoWrap at hnw
  simp only [bufOff, frameSize] at h2 hnw
  have := hS.1
  have := hJ.s8
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hfb] at h2
  omega

/-- **A leaf at `OnceLock::initialize`'s call** from a lookup cut `A` (`TABLES` unbuilt, the index past `gpow`) to
the cut after it, `lkCut i .I`: the run is there or at a stop. -/
theorem to_I {Sc : Nat} (hgi : GPowInitSpec J.rt Sc) (hSc : Sc + 8 ≤ J.S) (hJ : Start J) {A : Cut2}
    (hcA : LoopCut A) (hborn : A.born = []) {i : Nat} (hcB : LoopCut (lkCut i .I))
    (hlen : (lkCut i .I).rs.length = 13) (hals : (lkCut i .I).aliases = [(.var 200, 11, 0)])
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call gPowInitializeLabel (lkCut i .I).i))
    (hok : callOk2 (mkσ edgeCap [] A (lkCut i .I) S) [] [] A (lkCut i .I) 13 S dirtyAll [(5, 0, 56)] [] = true)
    {R : List (Nat × Nat)} (hR : svIs (mkσ edgeCap [] A (lkCut i .I) S) (ren R) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hwb : writesWithin S [(0, 0, bufOff + 8)] = true)
    (hkR : lkKeep.all (fun x => (x, x) ∈ R) = true) {j : Nat} (hRI : RowIn J j g st.data)
    (hun : ¬ TablesBuilt st1.data.dmem) (hle : J.a.gpow.size ≤ J.idx j i)
    (hD : Done J j i (gOf (mkσ edgeCap [] A (lkCut i .I) S) (A.envAt k g st.data)))
    (hCl : Cells J j (if i < 5 then 1 else 3) (gOf (mkσ edgeCap [] A (lkCut i .I) S) (A.envAt k g st.data)))
    (hPd : Pend J j (pendOf i .I) (gOf (mkσ edgeCap [] A (lkCut i .I) S) (A.envAt k g st.data))) :
    Eventually (step1 Host.exe) (fun st2 =>
      At2 k J.m0 8 J.Out H0 (lkCut i .I) (LkAt J i .I) (gOf (mkσ edgeCap [] A (lkCut i .I) S) (A.envAt k g st.data)) st2 ∨
        AtStop st2) st1 := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  set σ := mkσ edgeCap [] A (lkCut i .I) S with hσ
  set E := A.envAt k g st.data with hE
  have hwf : writesWithin S [(0, 0, frameSize + 8)] = true :=
    writesWithin_widen hwb le_rfl (show bufOff + 8 ≤ frameSize + 8 by decide)
  have ek : ∀ x ∈ lkKeep, gOf σ E x = g x := fun x hx =>
    gOf_ren_at hR (of_decide_eq_true (List.all_eq_true.mp hkR x hx))
  have hC := hRI.1.1
  have hr0 := Fragment.region0 hA hcA.r0 st.data
  have hfnw := hJ.frame_noWrap
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have hC1 : Common J g st1.data :=
    common_leaf_pre hpre hJ.s8 hA hcA.r0 hC hm hwf fun _ _ => rfl
  obtain ⟨⟨σr, hrt⟩, hdf1, -⟩ := hC1
  have hl5 : E.regions[5]? = some (addrOf gPowTablesLabel, 56) := by
    show (A.regions g)[5]? = _
    rw [Cut.regions_get, hcA.r5, Option.map_some, h22]
  have htnw := hJ.t56_noWrap
  have hT56 : ∀ q, T56 q ↔ InLim E [(5, 0, 56)] q := by
    intro q
    have hnw : (addrOf gPowTablesLabel).toNat + 56 ≤ 2 ^ 64 := htnw
    constructor
    · intro hq
      rw [show T56 q = InRange (addrOf gPowTablesLabel) 56 q from rfl, inRange_iff hnw] at hq
      exact ⟨(5, 0, 56), List.mem_singleton_self _, _, _, hl5, by simp; omega, hq.2⟩
    · rintro ⟨r, hr, b, sz, hb, h1, h2⟩
      simp only [List.mem_singleton] at hr
      subst hr
      rw [hl5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      show InRange (addrOf gPowTablesLabel) 56 q
      rw [inRange_iff hnw]
      exact ⟨by simpa using h1, h2⟩
  have hrd : ∀ q, FillReads .jump J.y J.a q → ¬ T56 q → st1.data.dmem.get? q = J.m0.dmem.get? q := fun q hq hT =>
    (hm.sameOutside_within hA.wf hwf q fun h => not_fillJ_of_frame hpre hJ.s8
      (Fragment.inFrag_of_inLim hr0 hfnw (by decide) h) (fillJ_of_reads hq)).trans
      (reads_same_pre hpre hJ.s8 hA hcA.r0 hcA.r5 hcA.dirty h22 hq hT)
  have hR0 : ∀ d, ((lkCut i .I).envAt k (gOf σ E) d).regions[0]? = E.regions[0]? := fun d => by
    show ((lkCut i .I).regions _)[0]? = (A.regions g)[0]?
    rw [Cut.regions_get, Cut.regions_get, hcB.r0, hcA.r0, Option.map_some, Option.map_some, ek 17 (by decide)]
  have hR5 : ∀ d, ((lkCut i .I).envAt k (gOf σ E) d).regions[5]? = E.regions[5]? := fun d => by
    show ((lkCut i .I).regions _)[5]? = (A.regions g)[5]?
    rw [Cut.regions_get, Cut.regions_get, hcB.r5, hcA.r5, Option.map_some, Option.map_some,
      ek 22 (by simp [lkKeep, keepG])]
  refine Block.init_leaf hgi hSc hJ.s8 hpre hA hcA.r0 hborn hm hpc hrsp rfl hok (fun q h => (hT56 q).mp h)
    (fun q h => (hT56 q).mpr h) (by rw [hlen]) hrt hun hdf1 hrd (fun st2 q hq => ?_) (fun st2 => ?_)
    (fun d q h => ?_) fun st2 σ' hrt' hdf2 hw hso => ?_
  · rw [hals, List.mem_singleton] at hq
    subst hq
    rw [gC_nil]
    exact alias_keep hA hcA.al hcA.r11 hcB.r11 (ek 33 (by decide))
      (by rw [eval_var_envAt, eval_var_envAt, ek 200 (by decide)])
  · rw [gC_nil]
    exact bounds_row hA hcA.bounds hcB.bounds hcA.r0 hcB.r0 hcA.r9 hcB.r9 (ek 27 (by decide)) (ek 17 (by decide))
      (ek 26 (by decide))
  · left
    rw [gC_nil, hcB.dirty]
    rcases h with h | h
    · rw [hcA.dirty] at h
      obtain ⟨r, hr, b, sz, hb, h1, h2⟩ := h
      have hr' : r ∈ dirtyAll := by
        simp only [dirtyAll, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with (h | h) | h <;> simp_all
      refine ⟨r, hr', b, sz, ?_, h1, h2⟩
      simp only [dirtyAll, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · rw [hR0]; exact hb
      · rw [hR5]; exact hb
    · exact h.elim
  · -- the facts after the call
    have hfr : ∀ q, InFrameB J.m0 frameSize q → st2.data.dmem.get? q = st1.data.dmem.get? q :=
      fun q hq => hso q fun h => by
        obtain ⟨-, hsome, hT, -⟩ := frame_byte hpre hJ.s8 hq
        rcases h with h | h | h
        · exact hT h
        · exact outB_frame hq h
        · unfold Unm at h
          rw [Option.isNone_iff_eq_none.mp h] at hsome
          cases hsome
    have hC2 : Common J (gOf σ E) st2.data :=
      ⟨⟨σ', hrt'⟩, hdf2, fun x hx => (ek x (by simp [lkKeep, hx])).trans (hC.2.2 x hx)⟩
    have hbuf : ∀ buf, J.BufIs st.data buf → J.BufIs st2.data buf := fun buf hb cc hcc kk hkk u hu => by
      have hb1 := buf_leaf0 hJ hcA.toRowCut hA hm hwb hb cc hcc kk hkk u hu
      have hk32 : kk < 32 := hkk
      have hS := hpre.2.2.2.2.1
      have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hfb := Fragment.fragBase_toNat (m := J.m0) (by have := hS.1; have := hJ.s8; omega)
      rw [hfr _ ?_]
      · exact hb1
      unfold InFrameB
      unfold NoWrap at hfnw hnw
      rw [inRange_iff hfnw, hfb, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [bufOff, frameSize] at hnw ⊢
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have := hS.1
      have := hJ.s8
      omega
    have er : ∀ x ∈ rowG, gOf σ E x = g x := fun x hx => ek x (by
      simp only [lkKeep, List.cons_append, List.mem_cons, List.mem_append]
      exact .inr (.inl (.inr hx)))
    rw [gC_nil]
    exact ⟨j, rowIn_move hRI er hC2 hbuf, hD, hCl, hPd, hle, hw⟩

end

/-! ## What the walks read -/

section
variable [Host] {k : Nat} {J : Job}

/-- **A word the claims read** at a lookup cut, as a load of region `r` (base ghost `x`) reads it. -/
theorem load_reads (hJ : Start J) {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st)
    (h22 : g 22 = addrOf gPowTablesLabel) {r x n o w nb : Nat} (hr : c.rs[r]? = some (x, n)) (hn : nb ≤ 8)
    (hw : WordAt J.m0.dmem (g x + BitVec.ofNat 64 o) nb w)
    (hrd : ∀ u < nb, Rd J (g x + BitVec.ofNat 64 o + BitVec.ofNat 64 u)) :
    (c.envAt k g st.data).load r o nb = BitVec.ofNat 64 w := by
  refine ProverAsm.Commit.X64.LeafHash.load_of_wordAt hn ?_
  rw [base_envAt hr]
  exact wordAt_agree hw fun u hu => reads_same hJ hc hA h22 (hrd u hu)

/-- **`gpow`'s buffer and length** at a lookup cut: the context's words 40 and 48 (region 7). -/
theorem gpow_loads (hJ : Start J) {c : Cut2} (hc : RowCut c) (h7 : c.rs[7]? = some (24, 56))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 c P g st) (hC : Common J g st.data) :
    ∃ gb : BitVec 64, (c.envAt k g st.data).load 7 40 8 = gb ∧
      (c.envAt k g st.data).load 7 48 8 = BitVec.ofNat 64 J.a.gpow.size ∧ J.a.gpow.size < 2 ^ 64 ∧
      KsAt J.m0.dmem gb J.a.gpow.toList ∧ ∀ u < 8 * J.a.gpow.size, J.a.reads (gb + BitVec.ofNat 64 u) := by
  obtain ⟨gb, hgb, hlen, hr1, hr2, hks, hksR⟩ := gpow_ctx hJ
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h24 : g 24 = J.y.ctx := hC.2.2 24 (by decide)
  have hr7 : (c.envAt k g st.data).regions[7]? = some (g 24, 56) := by
    show (c.regions g)[7]? = _
    rw [Cut.regions_get, h7, Option.map_some]
  have hmv : ∀ {o v : Nat}, UsizeAt J.m0.dmem (off J.y.ctx o) v → (∀ u < 8, J.a.reads (off J.y.ctx o + BitVec.ofNat 64 u)) →
      (c.envAt k g st.data).load 7 o 8 = BitVec.ofNat 64 v := fun hu hr =>
    ProverAsm.Bus.X64.Coarsen.load_usize hr7 (by
      rw [h24]
      exact usizeAt_agree hu fun u hu' => reads_same hJ hc hA h22 (.inr (hr u hu')))
  refine ⟨gb, ?_, hmv hlen hr2, hlen.1, hks, hksR⟩
  rw [hmv hgb hr1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A field of the row** (region 11, the `Jrow` at ghost 33), a `u32` at `o`. -/
theorem row_load {c : Cut2} (hc : RowCut c) (hJ : Start J) (h11 : c.rs[11]? = some (33, 24))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 c P g st) (h22 : g 22 = addrOf gPowTablesLabel)
    (hrr : ∀ u < 24, J.a.reads (g 33 + BitVec.ofNat 64 u)) {o v : Nat} (ho : o + 4 ≤ 24)
    (hv : U32At J.m0.dmem (off (g 33) o) v) : (Sym.load 11 o 4).eval (c.envAt k g st.data) = BitVec.ofNat 64 v :=
  load_reads hJ hc hA h22 h11 (by decide) hv fun u hu => .inr (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hrr _ (by omega))

end

/-! ## The walks' tests -/

section
variable [Kraken.Labels] {env : Env}

/-- **An unsigned `>` test on 64 bits** (`cmp`, `ja`), of two values below `2^64`. -/
theorem gtCond_eval {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x)
    (hb : b.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (SBool.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))).eval env = decide (y < x) := by
  have h := leCond_eval ha hb hx hy
  simp only [SBool.eval] at h ⊢
  rw [← Bool.not_or, h]
  by_cases hxy : x ≤ y
  · simp [hxy, Nat.not_lt.mpr hxy]
  · simp [hxy, Nat.lt_of_not_le hxy]

end

section
variable [Host] {k : Nat} {J : Job}

/-- **`TABLES`' `Once` test** at a lookup cut: `false` exactly when built. -/
theorem once_cond (hJ : Start J) {c : Cut2} (hc : RowCut c) {g : Nat → BitVec 64} {st : MachineState}
    (hC : Common J g st.data) {b : Bool}
    (h : (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.load 5 48 4) (.load 5 48 4)) (.lit 0))).eval
      (c.envAt k g st.data) = b) : (b = false → Built st.data.dmem) ∧ (b = true → ¬ TablesBuilt st.data.dmem) := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  obtain ⟨σ, hrt⟩ := hC.1
  obtain ⟨v, hw, hv⟩ := once_word hrt
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have hw' : WordAt (c.envAt k g st.data).mem0 ((c.envAt k g st.data).base 5 + BitVec.ofNat 64 48) 4 v := by
    rw [base_envAt hc.r5, h22]; exact hw
  have he := once_eval hw' hv
  rw [show (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.load 5 48 4) (.load 5 48 4)) (.lit 0))).eval
    (c.envAt k g st.data) = !(SBool.cmp .eq .W32 (.bin .and .W32 (.load 5 48 4) (.load 5 48 4)) (.lit 0)).eval
    (c.envAt k g st.data) from rfl, he] at h
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · subst hb
    have : v = 0 := of_decide_eq_true (by simpa using h)
    subst this
    exact hw
  · subst hb
    have : v ≠ 0 := of_decide_eq_false (by simpa using h)
    unfold TablesBuilt
    rw [hw.2]
    exact this

/-- **`TABLES` unbuilt, after a leaf** writing only the frame region. -/
theorem unbuilt_leaf (hJ : Start J) {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 0, frameSize + 8)] = true)
    (hb : ¬ TablesBuilt st.data.dmem) : ¬ TablesBuilt st'.data.dmem := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have hr0 := Fragment.region0 hA hc.r0 st.data
  have hfnw := hJ.frame_noWrap
  unfold TablesBuilt at hb ⊢
  rwa [wordOf_congr fun u hu => hm.sameOutside_within hA.wf hw _ fun h =>
    (frame_byte hpre hJ.s8 (Fragment.inFrag_of_inLim hr0 hfnw (by decide) h)).2.2.1 (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off _ (by omega))]

/-- **The product's slot after `clmul`**: the inlined reduction of RAX, RDX is the lookup's word. -/
theorem redS_word {j i : Nat} {g : Nat → BitVec 64} {d : MachineData} (h : LkFact J j i .M g d) {c : Cut2}
    {kk : Nat} : (redS (.var 100) (.var 102)).eval (c.envAt kk g d) = J.gw j i := by
  obtain ⟨w1, w2, h100, h102, hk⟩ := h
  rw [eval_redS (a := g 100) (b := g 102) rfl rfl, h100, h102, reduceTail_clmul, hk]

end

end

end ProverAsm.Layout.FillJob.Jump
