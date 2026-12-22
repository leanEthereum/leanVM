module

public import ProverAsm.Bus.X64.ProductsInto.T
public import ProverAsm.Bus.X64.ProductsInto.Walk
public import ProverAsm.Bus.X64.ProductsInto.TailDefs
public meta import ProverAsm.Bus.X64.ProductsInto.Walk
public meta import ProverAsm.Bus.X64.ProductsInto.T
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProductsInto

/-!
# `gkr::products_into`: the tail's body

The tail's row `i`: the product `(a · b) · (c · d)` of the tuple `4i ..= 4i + 3`, computed inline
(carry-less products, Karatsuba's fold, the `vpshufb` reduction with `.LCPI308_0` in YMM0), stored
to output row `i` (`b_step`). The walk (`wB`, `sym_walk_shared`) states the three words it stores
as shared terms over the tuple's loads (region 5) and the table's words (ghosts 30 to 33);
`TailMulEq` is their contract, stated lane by lane in `E`, for lane B's field lemmas.
-/

namespace ProverAsm.Bus.X64.ProductsInto

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Coarsen
open ProverX64V3Clmul.Bus.GkrProductsInto

set_option Elab.async false

@[expose] public section

sym_walk_shared wB := run code (jumpTable code) cuts b.i b.S

/-- The table's word `i`: bytes `8i ..< 8i + 8` of `.LCPI308_0`. -/
def tblConst (i : Nat) : BitVec 64 :=
  BitVec.ofInt 64 (Int.ofBytes ((List.range 8).map fun j => (reduceNibbles ++ reduceNibbles).getD (8 * i + j) 0))

/-- **The tail's product**: in an environment whose region 5 holds the limbs of `x 0 … x 3` and
whose ghosts 30 to 33 are the table's words, the body's write at offset `8k` of region 6 is limb
`k` of `(x 0 · x 1) · (x 2 · x 3)`. -/
def TailMulEq [Kraken.Labels] : Prop :=
  ∀ (env : Env) (x : Fin 4 → E),
    (∀ (e : Fin 4) (k : Fin 3), env.load 5 (24 * e.1 + 8 * k.1) 8 = limbW (x e) k) →
    (∀ i < 4, env.vars (30 + i) = tblConst i) →
    ∀ (k : Fin 3), ∀ w ∈ wB.S2.mem, w.r = 6 → w.off = 8 * k.1 →
      w.v.eval env = limbW (x 0 * x 1 * (x 2 * x 3)) k

/-- The body's stores: the row's three words. -/
theorem wB_mem : wB.S2.mem.map (fun w => (w.r, w.off, w.n)) = [(6, 16, 8), (6, 8, 8), (6, 0, 8)] := by
  decide +kernel


set_option maxRecDepth 100000 in
/-- **The body's stores** are the `xmm1` and `r10` values of `TailMul.m087` and `TailMul.g099`
(`ProductsInto.TailDefs`). -/
theorem wB_writes :
    wB.S2.mem.map (·.v) = [TailMul.g099, vlaneAt TailMul.m087 1, vlaneAt TailMul.m087 0] := by
  decide +kernel

/-- A store of the body at byte `q` of the row. -/
theorem wB_find {q : Nat} (hq : q < 24) :
    ∃ w ∈ wB.S2.mem, w.r = 6 ∧ w.off = 8 * (q / 8) ∧
      findWrite 6 q wB.S2.mem = some (w.v, q % 8) := by
  have h := wB_mem
  generalize wB.S2.mem = ws at h ⊢
  match ws, h with
  | [w1, w2, w3], h =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at h
    obtain ⟨⟨r1, o1, n1⟩, ⟨r2, o2, n2⟩, ⟨r3, o3, n3⟩⟩ := h
    by_cases h16 : 16 ≤ q
    · exact ⟨w1, by simp, r1, by rw [o1]; omega, by
        simp [findWrite, r1, o1, n1, h16, show q < 24 from hq]; omega⟩
    · by_cases h8 : 8 ≤ q
      · exact ⟨w2, by simp, r2, by rw [o2]; omega, by
          simp [findWrite, r1, o1, n1, r2, o2, n2, h16, h8, show q < 16 by omega]; omega⟩
      · exact ⟨w3, by simp, r3, by rw [o3]; omega, by
          simp [findWrite, r1, o1, n1, r2, o2, n2, r3, o3, n3, h16, h8, show q < 8 by omega]; omega⟩
  | [], h => simp at h
  | [_], h => simp at h
  | [_, _], h => simp at h
  | _ :: _ :: _ :: _ :: _, h => simp at h

/-- The edge to `t`: the next row, its output 24 bytes on. -/
def σBT : List (Nat × Sym) := [(27, .bin .add .W64 (.var 27) (.lit 1)), (28, .ptr 6 24)]

/-- A load of eight bytes that are a word's. -/
theorem load_of_bytes {env : Env} {r off : Nat} {x : BitVec 64}
    (h : ∀ i < 8, env.mem0.get? (env.base r + BitVec.ofNat 64 (off + i)) = some (byteOf x i)) :
    env.load r off 8 = x := by
  have hbs : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 off) ((List.range 8).map (byteOf x)) := by
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [addr_add, h i hi, List.getElem_map, List.getElem_range]
  rw [Env.load_of_bytesAt (by simp) hbs]
  have := ofBytes_byteOf x 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  rw [this]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  have := x.isLt
  omega

section
variable [Host] {k S : Nat} {cur : List E} {m0 : MachineData}

/-- The table's words at the entry are `tblConst`'s. -/
theorem tblWord_eq (hpre : PIPre S cur m0) {i : Nat} (hi : i < 4) : tblWord m0 i = tblConst i := by
  obtain ⟨⟨hb, -, -⟩, -⟩ := tbl_facts hpre
  unfold tblWord tblConst
  congr 2
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  have hl : 8 * i + j < (reduceNibbles ++ reduceNibbles).length := by simp [reduceNibbles]; omega
  rw [hb _ hl, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl,
    Option.getD_some]

/-- **The tail's body**: row `i` stored, then the tail's head at row `i + 1`. -/
theorem b_step (hp : Placed code k) (hpre : PIPre S cur m0) (hS : 3704 ≤ S) (hmul : TailMulEq)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hout cur m0) b (Pb S cur m0) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 48 (Out S m0) (Hout cur m0) t (Pt S cur m0) g' st' ∧
        (g' 27).toNat = (g 27).toNat + 1) st := by
  have hP := hA.p
  have hB := hP.toBase
  obtain ⟨h4, h2, h3r, h5r, hl24⟩ := lens_of hpre hA.fixed
  have h63 := len_bound hpre
  have hrow := hP.row
  have hd4 : 4 * (g 27).toNat + 4 ≤ cur.length := by omega
  have h19 := g19_of hA rfl rfl
  have htal := (tbl_parts hpre).2.2.2
  have hcond : ∀ j, j < 4 → CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 34) (BitVec.ofNat 64 j)) (g 4) =
      true := fun j hj => by
    rw [bult, badd, hP.rdi, ← BitVec.ofNat_add, h4, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [decide_eq_true_eq]; omega
  have hnwo := (pre_parts hpre).2.2.2.2.2.2.2.2.1.1
  unfold NoWrap at hnwo
  have heo := toNat_add_ofNat (reg m0 .rdx) (24 * (g 27).toNat) (by omega)
  have hb6 : (b.envAt k g st.data).regions[6]? = some (g 28, 24) := rfl
  have hb5 : (b.envAt k g st.data).regions[5]? = some (g 35, 96) := rfl
  -- the row's output is `outR`
  have hout6 : ∀ a, InLim (b.envAt k g st.data) [(6, 0, 24)] a → outR cur m0 a := fun a ha => by
    obtain ⟨q', hq', bb, sz, hb, h1, h2'⟩ := ha
    rw [List.mem_singleton] at hq'
    subst hq'
    rw [hb6] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hP.r9, heo] at h1 h2'
    exact (out_iff hpre).mpr (by simp only at h1 h2'; omega)
  have hlimS : ∀ {l : List (Nat × Nat × Nat)}, l.all (fun q => q ∈ dirtyB ∨ q = (6, 0, 24)) = true →
      ∀ {a}, InLim (b.envAt k g st.data) l a → InLim (b.envAt k g st.data) dirtyB a ∨
        InLim (b.envAt k g st.data) [(6, 0, 24)] a := fun hl a h => by
    obtain ⟨q, hq, bb, sz, hb, h1, h2'⟩ := h
    have := List.all_eq_true.mp hl q hq
    simp only [decide_eq_true_eq] at this
    rcases this with h | rfl
    · exact .inl ⟨q, h, bb, sz, hb, h1, h2'⟩
    · exact .inr ⟨_, List.mem_singleton_self _, bb, sz, hb, h1, h2'⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wB ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `panic_bounds_check` at `4i + 2`: impossible
    have c1 := hc.1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 34) (BitVec.ofNat 64 2)) (g 4)) = true at c1
    rw [hcond 2 (by decide)] at c1
    exact absurd c1 (by decide)
  · -- `panic_bounds_check` at `4i + 3`: impossible
    have c1 := hc.1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 34) (BitVec.ofNat 64 3)) (g 4)) = true at c1
    rw [hcond 3 (by decide)] at c1
    exact absurd c1 (by decide)
  · -- the row stored, the next row
    have hs := hm.sameOutside_within hA.wf (lim := dirtyB ++ [(6, 0, 24)]) (by decide +kernel)
    have hM : Mem S cur m0 st'.data := mem_leaf hB.mem rfl hm hA.wf (lim := dirtyB ++ [(6, 0, 24)])
      (by decide +kernel) fun a ha => (hlimS (by decide) ha).elim
        (fun h => W_dirty hpre hS rfl hA.fixed hB.loc hB.ret h) fun h => .inr (hout6 a h)
    have g27 : (gOf σBT (b.envAt k g st.data) 27).toNat = (g 27).toNat + 1 := by
      show (BinOp.apply .add .W64 (g 27) (BitVec.ofNat 64 1)).toNat = _
      rw [badd, toNat_add_ofNat _ _ (by omega)]
    have g28 : gOf σBT (b.envAt k g st.data) 28 = reg m0 .rdx + BitVec.ofNat 64 (24 * ((g 27).toNat + 1)) := by
      show (b.envAt k g st.data).base 6 + BitVec.ofInt 64 24 = _
      rw [Env.base_eq hb6, hP.r9, show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl, addr_add,
        Nat.mul_add, Nat.mul_one]
    -- the row's product
    let x : Fin 4 → E := fun e => cur.getD (4 * (g 27).toNat + e.1) 0
    have hes := (pre_parts hpre).2.2.2.2.1.2
    have hnwi := (pre_parts hpre).2.2.2.2.1.1
    unfold NoWrap at hnwi
    obtain ⟨-, -, -, hnoti⟩ := input_part hpre (by omega) (o := 96 * (g 27).toNat) (n := 96)
      (by decide) (by omega)
    have hload : ∀ (e : Fin 4) (kk : Fin 3),
        (b.envAt k g st.data).load 5 (24 * e.1 + 8 * kk.1) 8 = limbW (x e) kk := fun e kk => by
      apply load_of_bytes
      intro i hi
      have he : 4 * (g 27).toNat + e.1 < cur.length := by omega
      rw [show (b.envAt k g st.data).base 5 = g 35 from Env.base_eq hb5, hP.inb,
        show (b.envAt k g st.data).mem0 = st.data.dmem from rfl,
        hP.mem _ (hnoti (24 * e.1 + 8 * kk.1 + i) (by omega)).1, addr_add,
        BytesAt.get? hes (by rw [flatMap_length_uniform _ E.toBytes_length]; omega),
        show 96 * (g 27).toNat + (24 * e.1 + 8 * kk.1 + i) = 24 * (4 * (g 27).toNat + e.1) + (8 * kk.1 + i) by
          omega, inBytes_getElem? cur he kk.2 hi]
      simp only [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, Option.getD_some]
    have htbl : ∀ i < 4, (b.envAt k g st.data).vars (30 + i) = tblConst i := fun i hi => by
      show g (30 + i) = _
      rw [hP.tbl i hi, tblWord_eq hpre hi]
    have hprod : x 0 * x 1 * (x 2 * x 3) = prodRow cur (g 27).toNat := by
      rw [prodRow_eq]; rfl
    have hrowi : BytesAt st'.data.dmem (reg m0 .rdx + BitVec.ofNat 64 (24 * (g 27).toNat))
        (prodRow cur (g 27).toNat).toBytes := by
      refine bytesAt_of_get? fun q hq => ?_
      rw [E.toBytes_length] at hq
      obtain ⟨w, hw, hwr, hwo, hf⟩ := wB_find hq
      rw [← hP.r9, hm.mem 6 (g 28) 24 hb6 q hq]
      unfold memByte
      rw [hf]
      dsimp only
      have hR := E.toBytes_getElem? (prodRow cur (g 27).toNat) (k := q / 8) (t := q % 8) (by omega)
        (by omega)
      rw [show 8 * (q / 8) + q % 8 = q by omega] at hR
      rw [hmul _ x hload htbl ⟨q / 8, by omega⟩ w hw hwr hwo, hprod, hR]
    refine .done _ ⟨_, hA.next (B := t) hm hpc (σ := σBT) (p := 5) (lim := dirtyB ++ [(6, 0, 24)])
      (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by
        simp only [t, List.mem_singleton] at hq; subst hq
        exact alias_ret (k := k) (c := t) (g := gOf σBT (b.envAt k g st.data)) rfl hB.ret st'.data)
      (alignB_ok (c := t) (g := gOf σBT (b.envAt k g st.data)) rfl hB.loc h19 htal _)
      (fun a h => ?_)
      ⟨⟨hM, (hm.df).trans hB.df, hB.loc, hB.ret⟩, by rw [g27]; omega, by rw [g28, g27], hP.rbx,
        fun i hi => ?_, fun j hjl hR => ?_⟩, g27⟩
    · rcases h with h | h
      · rcases hlimS (by decide) h with h | h
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)
        · exact .inr (hout6 a h)
      · exact .inr h
    · interval_cases i
      · exact hP.tbl 0 (by decide)
      · exact hP.tbl 1 (by decide)
      · exact hP.tbl 2 (by decide)
      · exact hP.tbl 3 (by decide)
    · rw [g27] at hR
      by_cases hj : j = (g 27).toNat
      · subst hj; exact hrowi
      · intro q hq
        rw [E.toBytes_length] at hq
        have hja : (reg m0 .rdx + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 q).toNat =
            (reg m0 .rdx).toNat + (24 * j + q) := by
          rw [addr_add, toNat_add_ofNat _ _ (by omega)]
        rw [hs _ fun h => ?_]
        · exact hP.rows j hjl (by omega) q (by rw [E.toBytes_length]; exact hq)
        rcases hlimS (by decide) h with h | h
        · exact out_not_scratch0 hpre ((out_iff hpre).mpr (by rw [hja]; omega))
            (scratch_dirty hpre hS rfl hA.fixed hB.loc hB.ret h)
        · obtain ⟨q', hq', bb, sz, hb, h1, h2'⟩ := h
          rw [List.mem_singleton] at hq'
          subst hq'
          rw [hb6] at hb
          simp only [Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          rw [hP.r9, heo, hja] at h1 h2'
          simp only at h1 h2'
          omega

end

end

end ProverAsm.Bus.X64.ProductsInto
