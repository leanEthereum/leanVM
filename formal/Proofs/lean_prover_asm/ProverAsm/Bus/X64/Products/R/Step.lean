module

public import ProverAsm.Bus.X64.Products.R.Facts
public import ProverAsm.Bus.X64.Products.R.Walks
public import ProverAsm.Bus.X64.Products.E.Step
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `gkr::prove_products_with`: `R`'s steps

- `cut3`'s shared region 24, `IN_TASK`'s byte: `cut3_task`, and a write there in the next cut's
  dirty ranges (`task_dirty`);
- `hdr_eval`: tree `t`'s root layer's `Vec`, `ptr_t + 24 D`;
- `fresh_heap`: a new read-only region in the heap (`Heapy`: the runtime's at the entry, not data
  memory then, or an argument's) apart from a cut's stack regions and `IN_TASK`'s byte;
- `rt_hd`: from `rt` to `R.hd`, the root layers' `Vec`s (own regions 0 to 2, born: in the layers'
  block, which the runtime handed out during the call);
- `hd_hd2`: from `R.hd` to `R.hd2`, the roots (own regions 3 to 5, born: in the root layers' blocks,
  handed out during the call or a `Leaves`').
-/

namespace ProverAsm.Bus.X64.Products.R

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64.Coarsen (load_usize)
open ProverAsm.Bus.X64.LayoutTables (load_limb)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

/-! ## `IN_TASK`'s byte -/

theorem cut3_task [Kraken.Labels] {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write}
    {rs : List (Nat × Nat)} {al : List (Sym × Nat × Int)} {ro born : List Nat} {ret : Nat}
    {dirty : List (Nat × Nat × Nat)} {task : Sym} (g : Nat → BitVec 64) :
    ((cut3 i regs words rs al ro born ret dirty task).regions g)[24]? = some (g taskG, 1) := by
  rw [Cut.regions_get]
  show ((baseRs ++ constRs ++ (taskG, 1) :: rs)[24]?).map _ = _
  rw [List.getElem?_append_right (by rw [baseRs_constRs_length]), baseRs_constRs_length]
  rfl

/-- A write to `IN_TASK`'s byte lands in the next cut's dirty ranges. -/
theorem task_dirty [Host] {k : Nat} {A B : Cut2} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hA : (A.regions g)[24]? = some (g taskG, 1)) (hB : (B.regions g')[24]? = some (g' taskG, 1))
    (hBd : (24, 0, 1) ∈ B.dirty) (hg : g' taskG = g taskG) {x : BitVec 64}
    (h : InLim (A.envAt k g d) [(24, 0, 1)] x) : InLim (B.envAt k g' d') B.dirty x := by
  obtain ⟨q, hq, b, sz, hrb, h1, h2⟩ := h
  obtain rfl := List.mem_singleton.mp hq
  change (A.regions g)[24]? = some (b, sz) at hrb
  rw [hA] at hrb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
  exact ⟨_, hBd, g' taskG, 1, hB, by rw [hg]; exact h1, by rw [hg]; exact h2⟩

/-! ## The roots' `Vec`s -/

theorem length_treeLayers : ∀ (n : Nat) (t : Array E), (treeLayers n t).length = n + 1
  | 0, _ => rfl
  | n + 1, t => by simp [treeLayers, length_treeLayers n]

/-- Tree `t`'s root layer's `Vec`: `ptr_t + 24 D`. -/
theorem hdr_eval [Kraken.Labels] (env : Env) (t : Nat) (hD : (env.vars 26).toNat < 64) :
    (hdr t).eval env = off (env.vars (121 + 3 * t)) (24 * (env.vars 26).toNat) := by
  simp only [hdr, d3, Sym.eval, BinOp.apply, low_W64, ext_W64, off]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  rw [Nat.mod_eq_of_lt (a := 2) (by decide), Nat.mod_eq_of_lt (a := 8) (by decide),
    Nat.mod_eq_of_lt (a := (env.vars 26).toNat * 2) (by omega),
    Nat.mod_eq_of_lt (a := (env.vars 26).toNat + (env.vars 26).toNat * 2) (by omega),
    Nat.mod_eq_of_lt (a := ((env.vars 26).toNat + (env.vars 26).toNat * 2) * 8) (by omega),
    Nat.mod_eq_of_lt (a := 24 * (env.vars 26).toNat) (by omega)]
  omega

/-- The edge from `rt` to `hd`. -/
abbrev σHd : List (Nat × Sym) := [(129, hdr 0), (130, hdr 1), (131, hdr 2)]

theorem σHd_keep [Kraken.Labels] {env : Env} {j : Nat} (h : j < 129 ∨ 131 < j) : gOf σHd env j = env.vars j := by
  have e : σHd.lookup j = none := by
    simp only [List.lookup]
    rcases h with h | h <;>
      simp [show (j == 129) = false by simp; omega, show (j == 130) = false by simp; omega,
        show (j == 131) = false by simp; omega]
  simp [gOf, sv, e, Sym.eval]

/-! ## A region in the heap -/

/-- A byte of the heap as the entry has it: the runtime's, not data memory, or an argument's. -/
def Heapy (σ0 : RtState) (m0 : MachineData) (a : ProductsArgs) (y : BitVec 64) : Prop :=
  σ0.own y ∨ Unm m0 y ∨ InRegions (a.regions m0) y

/-- A cut's region from its region list. -/
theorem regions_some {B : Cut2} {g : Nat → BitVec 64} {r j n : Nat} (h : B.rs[r]? = some (j, n)) :
    (B.regions g)[r]? = some (g j, n) := by
  rw [Cut.regions_get, h]
  rfl

/-- A cut's region index is below its region count. -/
theorem regions_lt {B : Cut2} {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (B.regions g)[r]? = some (b, n)) : r < B.rs.length := by
  by_contra hc
  rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at h
  cases h

/-- A layer of a product tree: its leaves halved `j` times. -/
theorem size_treeLayers : ∀ (n : Nat) (t : Array E) (j : Nat) (h : j < (treeLayers n t).length),
    ((treeLayers n t)[j]).size = t.size / 2 ^ j
  | 0, t, 0, _ => by simp [treeLayers]
  | 0, _, j + 1, h => by simp [treeLayers] at h
  | n + 1, t, 0, _ => by simp [treeLayers]
  | n + 1, t, j + 1, h => by
    simp only [treeLayers, List.getElem_cons_succ]
    rw [size_treeLayers n (mulPairsA t) j (by simpa [treeLayers] using h), mulPairsA, Array.size_ofFn,
      Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (2 ^ j)]

/-- A tree's root layer: its root alone. -/
theorem toList_root (a : ProductsArgs) (t : Fin 3) (h : a.D < (treeLayers a.D (a.P t)).length)
    (h1 : ((treeLayers a.D (a.P t))[a.D]).size = 1) : ((treeLayers a.D (a.P t))[a.D]).toList = [root a t] := by
  unfold root
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  generalize (treeLayers a.D (a.P t))[a.D] = x at h1 ⊢
  obtain ⟨l⟩ := x
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp h1
  rfl

/-- The edge from `hd` to `hd2`: the roots' pointers. -/
abbrev σHd2 : List (Nat × Sym) := [(132, .load (own 0) 8 8), (133, .load (own 1) 8 8), (134, .load (own 2) 8 8)]

theorem σHd2_keep [Kraken.Labels] {env : Env} {j : Nat} (h : j < 132 ∨ 134 < j) : gOf σHd2 env j = env.vars j := by
  have e : σHd2.lookup j = none := by
    simp only [List.lookup]
    rcases h with h | h <;>
      simp [show (j == 132) = false by simp; omega, show (j == 133) = false by simp; omega,
        show (j == 134) = false by simp; omega]
  simp [gOf, sv, e, Sym.eval]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- A byte of a stack region (the frame, the local area, the return slot) of a standard cut
carrying `Base` is in the entry's stack, so not in the heap. -/
theorem stack_not_heapy (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {B : Cut2} (hBs : Std B) {g : Nat → BitVec 64} (hfx : Fixed m0 48 g) {d : MachineData} (hb : Base m0 g d)
    {r : Nat} (hr : r = 0 ∨ r = 8 ∨ r = 9) {b : BitVec 64} {n : Nat}
    (hrb : (B.regions g)[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬Heapy σ0 m0 a (b + BitVec.ofNat 64 i) := by
  have hs := pre_stack hpre
  have hS0 := hs.1
  have hS1 := hs.2.1
  have hsr : scratchRet m0 S (b + BitVec.ofNat 64 i) := by
    rcases hr with rfl | rfl | rfl
    · have e : (B.regions g)[0]? = some (g 17, 56) := (hBs.region g (by omega)).trans rfl
      rw [e] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := by rw [← hfx.base]; exact (BitVec.add_sub_cancel _ _).symm
      have h48 := rsp_sub_toNat hs (n := 48) (by omega)
      have hx : (g 17 + BitVec.ofNat 64 i).toNat = (g 17).toNat + i :=
        toNat_add_ofNat _ _ (by rw [h17, h48]; omega)
      exact (scratchRet_iff hs).mpr ⟨by rw [hx, h17, h48]; omega, by rw [hx, h17, h48]; omega⟩
    all_goals
      have hrb' := hrb
      rw [hBs.region g (by omega)] at hrb'
      have hnw : b.toNat + n ≤ 2 ^ 64 := by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb')
        obtain ⟨hl64, hl1, hl2⟩ := hb.loc
        dsimp only
        first
          | omega
          | (rw [hb.ret, toNat_sub_ofNat (by omega)]; omega)
      have hx : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ (by omega)
      exact E.stackLim_scratch (k := 0) (d := d) hpre hS hBs hfx hb (lim := [(_, 0, n)]) (fun q hq => by
          obtain rfl := List.mem_singleton.mp hq
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hrb')
          rfl) ⟨_, List.mem_singleton_self _, b, n, hrb, by rw [hx]; show b.toNat + 0 ≤ b.toNat + i; omega,
          by rw [hx]; show b.toNat + i < b.toNat + n; omega⟩
  rintro (h | h | h)
  · exact (pre_rt hpre).2.2.2.1 _ hsr h
  · exact new_not_stack hpre (.inr h) hsr
  · exact regions_not_stack hpre h hsr

/-- `IN_TASK`'s byte is not in the heap: none of the runtime's, data memory, apart from the
arguments. -/
theorem task_not_heapy (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) :
    ¬Heapy σ0 m0 a (sc.tbs 0 + dtpoff) := by
  have hreg := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 (sc.tbs 0 + dtpoff, 1)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))
  have hmap := (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).1 0 (by decide)
  rw [BitVec.add_zero] at hmap
  rintro (h | h | ⟨r, hr, hx⟩)
  · exact hreg.2.1 0 Nat.one_pos (by rw [off, BitVec.add_zero]; exact h)
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hmap
    cases hmap
  · have hP := (List.pairwise_append.mp (List.pairwise_append.mp
      (List.pairwise_append.mp hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2).1).1).2.2
    exact not_both (region_ok hpre hr).1 hreg.1.1 (hP r hr _ (List.mem_singleton_self _)) hx
      (by unfold InRange; simp)

/-- **A new region in the heap** of a standard cut whose regions but its read-only ones are the
stack's and `IN_TASK`'s byte (`hro`): a read-only, born region of data memory whose bytes were the
runtime's, not data memory, or in a block the call may free, at the entry, is `Fresh2`'s. -/
theorem fresh_heap (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {B : Cut2} (hBs : Std B) {g : Nat → BitVec 64} (hfx : Fixed m0 48 g) {d : MachineData} (hb : Base m0 g d)
    (htask : (B.regions g)[24]? = some (g taskG, 1)) (hgt : g taskG = sc.tbs 0 + dtpoff)
    (hro : ∀ r2 < B.rs.length, r2 ∉ B.ro → r2 = 0 ∨ r2 = 8 ∨ r2 = 9 ∨ r2 = 24)
    {r : Nat} (hr : r ∈ B.ro) (hrb : r ∈ B.born) {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (hm : Mapped d.dmem b n) (hnw : NoWrap b n)
    (hy : ∀ i < n, σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i) ∨
      InRegions (freedB a) (b + BitVec.ofNat 64 i)) :
    Mapped d.dmem b n ∧ NoWrap b n ∧
      (∀ r2 b2 n2, r2 ≠ r → (B.regions g)[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) →
        Apart b n b2 n2) ∧
      (r ∉ B.born → ∀ i < n, ¬Out σ0 S m0 a (b + BitVec.ofNat 64 i)) ∧
      (r ∈ B.born → ∀ i < n, Out σ0 S m0 a (b + BitVec.ofNat 64 i) ∨
        m0.dmem.get? (b + BitVec.ofNat 64 i) = none) := by
  have hH : ∀ i < n, Heapy σ0 m0 a (b + BitVec.ofNat 64 i) := fun i hi =>
    (hy i hi).imp_right (·.imp_right freed_regions)
  refine ⟨hm, hnw, fun r2 b2 n2 _ hrb2 hro2 => ?_, fun h => absurd hrb h, fun _ i hi => ?_⟩
  · have hr2 : r2 ∉ B.ro := hro2.resolve_left (not_not.mpr hr)
    have hr2l : r2 < B.rs.length := by
      by_contra hc
      rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hrb2
      cases hrb2
    have stk : ∀ {r2 : Nat} {j n2' : Nat}, (r2 = 0 ∨ r2 = 8 ∨ r2 = 9) → (B.regions g)[r2]? = some (b2, n2) →
        (B.regions g)[r2]? = some (g j, n2') → 0 < n2' → Apart b n b2 n2 := by
      intro r2 j n2' h2 hrb2 e hn2'
      have e' := e
      rw [e] at hrb2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb2)
      exact LayoutTables.apart_of_sep (Q := Heapy σ0 m0 a) hn hn2' hH fun i hi =>
        stack_not_heapy hpre hS hBs hfx hb h2 e' hi
    rcases hro r2 hr2l hr2 with rfl | rfl | rfl | rfl
    · exact stk (.inl rfl) hrb2 ((hBs.region g (by omega)).trans (rfl : _ = some (g 17, 56))) (by decide)
    · exact stk (.inr (.inl rfl)) hrb2 ((hBs.region g (by omega)).trans (rfl : _ = some (g 24, 3072))) (by decide)
    · exact stk (.inr (.inr rfl)) hrb2 ((hBs.region g (by omega)).trans (rfl : _ = some (g 25, 8))) (by decide)
    · rw [htask] at hrb2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb2)
      refine LayoutTables.apart_of_sep (Q := Heapy σ0 m0 a) hn Nat.one_pos hH fun i hi => ?_
      obtain rfl : i = 0 := by omega
      rw [hgt, BitVec.add_zero]
      exact task_not_heapy hpre
  · rcases hy i hi with h | h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)
    · exact .inl (.inr (.inr h))

/-! ## `rt → hd` -/

/-- **`rt → hd`**: the root layers' `Vec`s, at `ptr_t + 24 D` in the layers' block. -/
theorem rt_hd (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) Products.rt
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held g d) g st)
    (hm : Match (Products.rt.envAt k g st.data) wkRt.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + hd.i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) hd
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held g d)
      (gOf σHd (Products.rt.envAt k g st.data)) st' := by
  have hb := hA.p.1
  have hpr := hA.p.2
  have hfx := hA.fixed
  have hrtS : Std Products.rt := cut2_std
  have hhdS : Std hd := cut2_std
  let env := Products.rt.envAt k g st.data
  have hg : ∀ j, j < 129 ∨ 131 < j → gOf σHd env j = g j := fun j h => σHd_keep h
  have hso := hm.sameOutside_within hA.wf (E.writes_of_edge okRtHd)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hR : ∀ x, InLim env stk x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hrtS hfx hb (by decide) h
  have hD : (env.vars 26).toNat < 64 := by
    show (g 26).toNat < 64
    rw [hpr.D]; exact hpr.D64
  obtain ⟨σ, -, -, -, -, -, hly⟩ := hpr.rt
  /- own region `t`: tree `t`'s root layer's `Vec`, in the layers' block -/
  have hown : ∀ t : Fin 3, gOf σHd env (129 + t.val) = off (g (121 + 3 * t.val)) (24 * a.D) ∧
      NewBlk σ0 m0 σ st.data (gOf σHd env (129 + t.val)) 24 := by
    intro t
    have e : gOf σHd env (129 + t.val) = (hdr t.val).eval env := by fin_cases t <;> rfl
    have ev : (hdr t.val).eval env = off (g (121 + 3 * t.val)) (24 * a.D) := by
      rw [hdr_eval env t.val hD]
      show off (g (121 + 3 * t.val)) (24 * (g 26).toNat) = _
      rw [hpr.D]
    refine ⟨e.trans ev, ?_⟩
    obtain ⟨-, hc, -, hnew, -⟩ := hly t
    rw [length_treeLayers] at hc
    rw [e, ev]
    exact hnew.sub (by omega) (by omega)
  have hb' : Base m0 (gOf σHd env) st'.data :=
    Base.next (fun j hj => gOf_base (by decide) hj) hb (hm.df.trans hb.df)
  have hfx' : Fixed m0 48 (gOf σHd env) := hfx.of_low fun j hj => hg j (.inl (by omega))
  refine pstep hpre hS hrtS hhdS hA hm hpc okRtHd (by decide) (fun q hq => ?_) ?_ ?_ ?_
    (PR.stack hpre hpr hb'
      (fun j hj => hg j (by
        rcases hj with rfl | rfl | ⟨t, rfl⟩ | hj
        · decide
        · decide
        · fin_cases t <;> decide
        · omega))
      hso hk hR)
  · -- the writes: the stack, `IN_TASK`'s byte
    simp only [show Products.rt.dirty.tail = [(24, 0, 1)] from rfl, stk, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inr fun x h => .inl (task_dirty (cut3_task g) (cut3_task _) (by decide) (hg taskG (by decide)) h)
    · exact .inl rfl
    · exact .inl rfl
  · -- the new regions: in the layers' block, born
    intro r hr b n hrb
    have hr28 : r < 28 := (show hd.rs.length = 28 by decide) ▸ regions_lt hrb
    obtain ⟨t, rfl⟩ : ∃ t : Fin 3, r = 25 + t.val := ⟨⟨r - 25, by omega⟩, by simp; omega⟩
    have e : hd.rs[25 + t.val]? = some (129 + t.val, 24) := by fin_cases t <;> rfl
    rw [regions_some e] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    obtain ⟨-, hnew⟩ := hown t
    exact fresh_heap hpre hS hhdS hfx' hb' (cut3_task _) (by rw [hg taskG (by decide)]; exact hpr.task)
      (by decide) (by fin_cases t <;> decide) (by fin_cases t <;> decide) (by omega)
      (fun i hi => hk _ (hnew.1 i hi)) hnew.2.1 fun i hi => (hnew.2.2 i hi).1.elim .inl (.inr ∘ .inl)
  · -- the aliases: `hdr t` the region's base
    intro q hq
    have hal : ∀ t : Fin 3, (hdr t.val).eval (hd.envAt k (gOf σHd env) st'.data) =
        (hd.envAt k (gOf σHd env) st'.data).base (own t.val) + BitVec.ofInt 64 0 := by
      intro t
      have ht := t.isLt
      have e : (hd.envAt k (gOf σHd env) st'.data).regions[own t.val]? = some (gOf σHd env (129 + t.val), 24) := by
        show (hd.regions _)[own t.val]? = _
        rw [Cut.regions_get]
        fin_cases t <;> rfl
      rw [Env.base_eq e, (hown t).1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
        hdr_eval _ t.val (by show (gOf σHd env 26).toNat < 64; rw [hg 26 (by decide)]; exact hD)]
      show off (gOf σHd env (121 + 3 * t.val)) (24 * (gOf σHd env 26).toNat) = _
      rw [hg _ (.inl (by omega)), hg 26 (by decide), show (g 26).toNat = a.D from hpr.D]
    simp only [hd, cut3, cut2, hdA, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hal 0
    · exact hal 1
    · exact hal 2
  · intro q hq
    exact absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [hd, cut3, cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil)

/-! ## `hd → hd2` -/

/-- **`hd → hd2`**: the roots, the root layers' single entries, at the layers' pointers, in their
blocks (handed out during the call, or a `Leaves`'). -/
theorem hd_hd2 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) hd
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held g d) g st)
    (hm : Match (hd.envAt k g st.data) wkHd.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + hd2.i)) :
    At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) hd2
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held g d ∧ RootsAt a g d)
      (gOf σHd2 (hd.envAt k g st.data)) st' := by
  have hb := hA.p.1
  have hpr := hA.p.2
  have hfx := hA.fixed
  have hhdS : Std hd := cut2_std
  have hS2 : Std hd2 := cut2_std
  let env := hd.envAt k g st.data
  let g' := gOf σHd2 env
  have hg : ∀ j, j < 132 ∨ 134 < j → g' j = g j := fun j h => σHd2_keep h
  have hso := hm.sameOutside_within hA.wf (E.writes_of_edge okHdHd2)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hR : ∀ x, InLim env stk x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hhdS hfx hb (by decide) h
  have hD : (env.vars 26).toNat < 64 := by
    show (g 26).toNat < 64
    rw [hpr.D]; exact hpr.D64
  obtain ⟨σ, -, -, -, -, -, hly⟩ := hpr.rt
  /- own region `t` of `hd`: tree `t`'s root layer's `Vec`, by `hd`'s alias -/
  have hreg : ∀ t : Fin 3, hd.rs[own t.val]? = some (129 + t.val, 24) := by intro t; fin_cases t <;> rfl
  have hvec : ∀ t : Fin 3, g (129 + t.val) = off (g (121 + 3 * t.val)) (24 * a.D) := by
    intro t
    have hal := hA.m.aliases (hdr t.val) (own t.val) 0 (by fin_cases t <;> rfl)
    rw [Env.base_eq (show env.regions[own t.val]? = _ from regions_some (hreg t)), hdr_eval env t.val hD,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hal
    rw [← hal]
    show off (g (121 + 3 * t.val)) (24 * (g 26).toNat) = _
    rw [hpr.D]
  /- the `Vec` in the layers' block; the root at its pointer, in the root layer's block -/
  have hroot : ∀ t : Fin 3, NewBlk σ0 m0 σ st.data (g (129 + t.val)) 24 ∧
      ∃ q : BitVec 64, UsizeAt st.data.dmem (off (g (129 + t.val)) 8) q.toNat ∧ Mapped st.data.dmem q 24 ∧
        NoWrap q 24 ∧ EsAt st.data.dmem q [root a t] ∧ ∀ i < 24, σ0.own (q + BitVec.ofNat 64 i) ∨ Unm m0 (q + BitVec.ofNat 64 i) ∨
          InRegions (freedB a) (q + BitVec.ofNat 64 i) := by
    intro t
    obtain ⟨-, hc, -, hnew, hj⟩ := hly t
    rw [length_treeLayers] at hc
    have hD' : a.D < (treeLayers a.D (a.P t)).length := by rw [length_treeLayers]; omega
    obtain ⟨cap, q, -, h8, -, hle, hes, hblk⟩ := hj a.D hD'
    have h1 : (treeLayers a.D (a.P t))[a.D].toList.length = 1 := by
      rw [Array.length_toList, size_treeLayers, (hpre.2.2.2.2.2.1 t).2.1, Nat.div_self (Nat.two_pow_pos _)]
    have hroot1 := toList_root a t hD' (by rw [← Array.length_toList]; exact h1)
    rw [h1] at hle
    rw [← hvec t] at h8
    refine ⟨by rw [hvec t]; exact hnew.sub (by omega) (by omega), q, h8, fun i hi => ?_, ?_, hroot1 ▸ hes,
      fun i hi => ?_⟩
    · rw [hes.2 i (by rw [esBytes_length, h1]; omega)]
      rfl
    · have := hes.1
      rwa [h1] at this
    · rcases hblk with h0 | ⟨-, hn | ht⟩
      · omega
      · exact (hn.2.2 i (by omega)).1.elim .inl (.inr ∘ .inl)
      · exact .inr (.inr ⟨_, List.mem_append_left _ ht, inRange_add_self (by omega)⟩)
  have hb' : Base m0 g' st'.data := Base.next (fun j hj => gOf_base (by decide) hj) hb (hm.df.trans hb.df)
  have hfx' : Fixed m0 48 g' := hfx.of_low fun j hj => hg j (.inl (by omega))
  have hpr' := PR.stack hpre hpr hb'
      (fun j hj => hg j (by
        rcases hj with rfl | rfl | ⟨t, rfl⟩ | hj
        · decide
        · decide
        · fin_cases t <;> decide
        · omega))
      hso hk hR
  /- the root's pointer, loaded at the edge -/
  have hptr : ∀ t : Fin 3, ∃ q : BitVec 64, g' (132 + t.val) = q ∧
      UsizeAt st'.data.dmem (off (g (129 + t.val)) 8) q.toNat ∧ Mapped st'.data.dmem q 24 ∧ NoWrap q 24 ∧
        EsAt st'.data.dmem q [root a t] ∧ ∀ i < 24, σ0.own (q + BitVec.ofNat 64 i) ∨ Unm m0 (q + BitVec.ofNat 64 i) ∨
          InRegions (freedB a) (q + BitVec.ofNat 64 i) := by
    intro t
    obtain ⟨hnew, q, h8, hmq, hnw, hes, hy⟩ := hroot t
    have e : g' (132 + t.val) = env.load (own t.val) 8 8 := by fin_cases t <;> rfl
    refine ⟨q, ?_, UsizeAt.keep h8 hso fun i hi hr => ?_, fun i hi => hk _ (hmq i hi), hnw,
      EsAt.keep hes hso fun i hi hr => ?_, hy⟩
    · rw [e, load_usize (regions_some (hreg t)) h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [off, addr_add] at hr
      exact new_not_stack hpre (hnew.2.2 _ (by omega)).1 (hR _ hr)
    · rcases hy i (by simpa using hi) with h | h | h
      · exact new_not_stack hpre (.inl h) (hR _ hr)
      · exact new_not_stack hpre (.inr h) (hR _ hr)
      · exact regions_not_stack hpre (freed_regions h) (hR _ hr)
  refine pstep hpre hS hhdS hS2 hA hm hpc okHdHd2 (by decide) (fun q hq => ?_) ?_ ?_ ?_
    ⟨hpr', fun t => by
      obtain ⟨q, hgq, -, -, -, hes, -⟩ := hptr t
      show EsAt _ (g' (132 + t.val)) _
      rw [hgq]; exact hes⟩
  · -- the writes: the stack, `IN_TASK`'s byte
    simp only [show hd.dirty.tail = [(24, 0, 1)] from rfl, stk, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inr fun x h => .inl (task_dirty (cut3_task g) (cut3_task _) (by decide) (hg taskG (by decide)) h)
    · exact .inl rfl
    · exact .inl rfl
  · -- the new regions: tree 2's `Vec` (inherited at 27) and the three roots
    intro r hr b n hrb
    have hr31 : r < 31 := (show hd2.rs.length = 31 by decide) ▸ regions_lt hrb
    have hfresh := fun {r : Nat} (hro : r ∈ hd2.ro) (hbo : r ∈ hd2.born) {b : BitVec 64} {n : Nat} (hn : 0 < n) =>
      fresh_heap (r := r) (b := b) (n := n) hpre hS hS2 hfx' hb' (cut3_task _)
        (by rw [hg taskG (by decide)]; exact hpr.task) (by decide) hro hbo hn
    obtain rfl | ⟨t, rfl⟩ : r = 27 ∨ ∃ t : Fin 3, r = 28 + t.val := by
      by_cases h : r = 27
      · exact .inl h
      · exact .inr ⟨⟨r - 28, by omega⟩, by simp; omega⟩
    · rw [regions_some (show hd2.rs[27]? = some (131, 24) from rfl)] at hrb
      obtain ⟨hb27, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      obtain rfl : b = g 131 := hb27.symm.trans (hg 131 (.inl (by omega)))
      have hnew := (hroot 2).1
      exact hfresh (by decide) (by decide) (by omega) (fun i hi => hk _ (hnew.1 i hi)) hnew.2.1
        fun i hi => (hnew.2.2 i hi).1.elim .inl (.inr ∘ .inl)
    · have e : hd2.rs[28 + t.val]? = some (132 + t.val, 24) := by fin_cases t <;> rfl
      rw [regions_some e] at hrb
      obtain ⟨hbq, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      obtain ⟨q, hgq, -, hmq, hnw, -, hy⟩ := hptr t
      obtain rfl : b = q := hbq.symm.trans hgq
      exact hfresh (by fin_cases t <;> decide) (by fin_cases t <;> decide) (by omega) hmq hnw hy
  · -- the aliases: `hdr t` tree `t`'s `Vec`, its pointer the root
    intro q hq
    let env' := hd2.envAt k g' st'.data
    have hD2 : (env'.vars 26).toNat < 64 := by
      show (g' 26).toNat < 64
      rw [hg 26 (by decide)]; exact hD
    have hvb : ∀ t : Fin 3, env'.regions[own t.val]? = some (g (129 + t.val), 24) := by
      intro t
      have e : hd2.rs[own t.val]? = some (129 + t.val, 24) := by fin_cases t <;> rfl
      rw [show env'.regions = hd2.regions g' from rfl, regions_some e, hg _ (.inl (by omega))]
    have hvec' : ∀ t : Fin 3, (hdr t.val).eval env' = env'.base (own t.val) + BitVec.ofInt 64 0 := by
      intro t
      have ht := t.isLt
      rw [Env.base_eq (hvb t), hvec t, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hdr_eval _ t.val hD2]
      show off (g' (121 + 3 * t.val)) (24 * (g' 26).toNat) = _
      rw [hg _ (.inl (by omega)), hg 26 (by decide), show (g 26).toNat = a.D from hpr.D]
    have hrt' : ∀ t : Fin 3, (Sym.load (own t.val) 8 8).eval env' = env'.base (own (3 + t.val)) + BitVec.ofInt 64 0 := by
      intro t
      obtain ⟨q, hgq, h8, -⟩ := hptr t
      have e : hd2.rs[own (3 + t.val)]? = some (132 + t.val, 24) := by fin_cases t <;> rfl
      rw [Env.base_eq (show env'.regions[own (3 + t.val)]? = _ from regions_some e), hgq,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      show env'.load (own t.val) 8 8 = q
      rw [load_usize (hvb t) h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp only [hd2, cut3, cut2, hdA, List.tail_cons, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hvec' 0
    · exact hvec' 1
    · exact hvec' 2
    · exact hrt' 0
    · exact hrt' 1
    · exact hrt' 2
  · intro q hq
    exact absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [hd2, cut3, cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil)


/-! ## An argument's region -/

/-- **An argument's region apart from a standard cut's base regions**: the stack's (none of the
arguments'), the `Leaves` (`hL`), the GOT slots (`GotApart`), the constants (none of the
arguments'). `A` the cut before, for the GOT slots' and the constants' bases. -/
theorem arg_apart_base (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} (hAs : Std A) (hBs : Std B)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 a) H A (fun g d => Base m0 g d ∧ Q g d) g st)
    (hgg : ∀ j, BaseG j → g' j = g j) {d' : MachineData} (hb' : Base m0 g' d')
    {b : BitVec 64} {n : Nat} (hn : 0 < n) (hR : ∀ i < n, InRegions (a.regions m0) (b + BitVec.ofNat 64 i))
    (hga : GotApart b n) (hL : Apart b n (reg m0 .rsi) 288)
    {r2 : Nat} (hr2 : r2 < 24) {b2 : BitVec 64} {n2 : Nat} (hrb2 : (B.regions g')[r2]? = some (b2, n2)) :
    Apart b n b2 n2 := by
  have hfx' : Fixed m0 48 g' := hA.fixed.of_low fun j hj => hgg j (.inl (by omega))
  have eA : (A.envAt k g st.data).regions[r2]? = some (b2, n2) := by
    rw [show (A.envAt k g st.data).regions = A.regions g from rfl, ← Std.region_eq hAs hBs hgg hr2]
    exact hrb2
  have e := hBs.region g' hr2
  rw [hrb2] at e
  have stk : (r2 = 0 ∨ r2 = 8 ∨ r2 = 9) → 0 < n2 → Apart b n b2 n2 := fun h h2 =>
    LayoutTables.apart_of_sep (Q := InRegions (a.regions m0)) hn h2 hR fun i hi hx =>
      stack_not_heapy hpre hS hBs hfx' hb' h hrb2 hi (.inr (.inr hx))
  rcases (show r2 = 0 ∨ r2 = 1 ∨ r2 = 8 ∨ r2 = 9 ∨ (2 ≤ r2 ∧ r2 < 8) ∨ 10 ≤ r2 by omega) with
    rfl | rfl | rfl | rfl | ⟨h2, h8⟩ | h10
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (e.trans (by rfl : _ = some (g' 17, 56))))
    exact stk (.inl rfl) (by decide)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.trans (by rfl : _ = some (g' 4, 288))))
    rwa [show g' 4 = reg m0 .rsi from hfx'.regs .rsi]
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (e.trans (by rfl : _ = some (g' 24, 3072))))
    exact stk (.inr (.inl rfl)) (by decide)
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (e.trans (by rfl : _ = some (g' 25, 8))))
    exact stk (.inr (.inr rfl)) (by decide)
  · obtain ⟨j, rfl⟩ : ∃ j, r2 = 2 + j := ⟨r2 - 2, by omega⟩
    have hj : j < gots.length := by simp [gots]; omega
    have hl := hA.m.labels (gotLabel gots[j]) (2 + j) (by
      rw [show A.S.labels = A.labels from rfl, hAs.labels, labs_lookup j hj])
    rw [Env.base_eq eA] at hl
    have hn2 : n2 = 8 := by
      have e' := e.trans (by rw [List.getElem?_append_left (by simp [baseRs]; omega)] :
        _ = ((baseRs[2 + j]?).map fun p => (g' p.1, p.2)))
      have hj6 : j < 6 := by omega
      interval_cases j <;> exact ((by simpa [baseRs] using e'.symm : _ = b2 ∧ 8 = n2).2).symm
    subst hn2
    refine LayoutTables.apart_of_sep (Q := InRange b n) hn (by decide) (fun i hi => inRange_add_self hi)
      fun i hi => ?_
    rw [hl]
    exact hga _ (gots_sublist.subset (List.getElem_mem _)) i hi
  · have hj : r2 - 10 < consts.length := by rw [consts_length]; omega
    have hcb := hAs.const_base rfl hA.m (r2 - 10) hj
    rw [show 10 + (r2 - 10) = r2 by omega, Env.base_eq eA] at hcb
    have hn2 : n2 = consts[r2 - 10].2 := by
      rw [List.getElem?_append_right (by simp [baseRs]; omega)] at e
      simp only [baseRs, List.length_cons, List.length_nil, constRs, List.getElem?_mapIdx,
        List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      exact e.2
    subst hn2
    have hc := consts_ok hpre _ (List.getElem_mem hj)
    exact LayoutTables.apart_of_sep (Q := InRegions (a.regions m0)) hn (consts_pos _ (List.getElem_mem hj)) hR
      fun i hi => by rw [hcb]; exact hc.regs i hi

omit [Host] in
/-- The `ProverState`'s region among the arguments'. -/
theorem ps_mem : (reg m0 .rdx, TranscriptTier.psSize) ∈ a.regions m0 := by
  simp [ProductsArgs.regions, PsArgs.regions]

/-- **The `ProverState`'s region** (at the entry's RDX): apart from the `Leaves`, none of the
blocks the call may free. -/
theorem ps_apart (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) :
    Apart (reg m0 .rdx) 288 (reg m0 .rsi) 288 ∧
      ∀ i < 288, ¬InRegions (freedB a) (reg m0 .rdx + BitVec.ofNat 64 i) := by
  have hP := (List.pairwise_append.mp (List.pairwise_append.mp
    (List.pairwise_append.mp hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2).1).1).1
  simp only [ProductsArgs.regions] at hP
  have hPa := List.pairwise_append.mp hP
  have hPb := List.pairwise_append.mp hPa.1
  have hPc := List.pairwise_cons.mp hPb.2.1
  have hps := ps_mem (m0 := m0) (a := a)
  refine ⟨?_, fun i hi ⟨y, hy, hx⟩ => ?_⟩
  · have := hPb.2.2 (reg m0 .rsi, 3 * leavesBytes) (by simp) _ (List.mem_cons_self ..)
    unfold Apart at this ⊢
    unfold leavesBytes at this
    exact this.symm
  · have hap : Apart (reg m0 .rdx) TranscriptTier.psSize y.1 y.2 := by
      simp only [freedB, List.mem_append] at hy
      rcases hy with hy | hy
      · exact hPa.2.2 _ (List.mem_append_right _ (List.mem_cons_self ..)) y hy
      · exact hPc.1 y (List.mem_append_left _ (List.mem_append_left _ hy))
    exact not_both (region_ok hpre hps).1 (region_ok hpre (freed_mem hy)).1 hap (inRange_add_self hi) hx

/-! ## `hd2 → cp` -/

omit [Host] in
theorem rootsσ_keep [Kraken.Labels] {env : Env} {j : Nat} (h : j < 135 ∨ 143 < j) :
    gOf rootsσ env j = env.vars j := by
  have e : rootsσ.lookup j = none := by
    rw [rootsσ, show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl]
    rcases h with h | h <;>
      simp [List.lookup, show (j == 135) = false by simp; omega, show (j == 136) = false by simp; omega,
        show (j == 137) = false by simp; omega, show (j == 138) = false by simp; omega,
        show (j == 139) = false by simp; omega, show (j == 140) = false by simp; omega,
        show (j == 141) = false by simp; omega, show (j == 142) = false by simp; omega,
        show (j == 143) = false by simp; omega]
  simp [gOf, sv, e, Sym.eval]

/-- **`hd2 → cp`**: the roots copied, their lanes at ghosts `135 + 3 t + j`; the `ProverState` (own
region 0, at the entry's RDX). -/
theorem hd2_cp (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) hd2
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held g d ∧ RootsAt a g d) g st)
    (hm : Match (hd2.envAt k g st.data) wkHd2.S4 st'.data) (hpc : st'.pc = Host.addrOf (k + cp.i)) :
    At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) cp
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held g d ∧ LanesAt a g)
      (gOf rootsσ (hd2.envAt k g st.data)) st' := by
  have hb := hA.p.1
  have hpr := hA.p.2.1
  have hra := hA.p.2.2
  have hfx := hA.fixed
  have hS2 : Std hd2 := cut2_std
  have hcpS : Std cp := cut2_std
  let env := hd2.envAt k g st.data
  let g' := gOf rootsσ env
  have hg : ∀ j, j < 135 ∨ 143 < j → g' j = g j := fun j h => rootsσ_keep h
  have hgg : ∀ j, BaseG j → g' j = g j := fun j hj => gOf_base (by decide) hj
  have hso := hm.sameOutside_within hA.wf (E.writes_of_edge okHd2Cp)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hR : ∀ x, InLim env stk x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hS2 hfx hb (by decide) h
  have hb' : Base m0 g' st'.data := Base.next hgg hb (hm.df.trans hb.df)
  have hpr' := PR.stack hpre hpr hb'
      (fun j hj => hg j (by
        rcases hj with rfl | rfl | ⟨t, rfl⟩ | hj
        · decide
        · decide
        · fin_cases t <;> decide
        · omega))
      hso hk hR
  have h3 : g' 3 = reg m0 .rdx := (hgg 3 (.inl (by omega))).trans (hfx.regs .rdx)
  /- the roots' lanes: loads of the roots at `hd2` -/
  have hlanes : LanesAt a g' := by
    intro t j
    have hb3 : env.base (own (3 + t.val)) = g (132 + t.val) := by
      have e : hd2.rs[own (3 + t.val)]? = some (132 + t.val, 24) := by fin_cases t <;> rfl
      exact Env.base_eq (show env.regions[own (3 + t.val)]? = _ from regions_some e)
    have e : g' (135 + 3 * t.val + j.val) = env.load (own (3 + t.val)) (8 * j.val) 8 := by
      fin_cases t <;> fin_cases j <;> rfl
    rw [e, load_limb hb3 (hra t) j]
  refine pstep hpre hS hS2 hcpS hA hm hpc okHd2Cp (by decide) (fun q hq => ?_) ?_ ?_ ?_ ⟨hpr', hlanes⟩
  · -- the writes: the stack, `IN_TASK`'s byte
    simp only [show hd2.dirty.tail = [(24, 0, 1)] from rfl, stk, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inr fun x h => .inl (task_dirty (cut3_task g) (cut3_task _) (by decide) (hg taskG (by decide)) h)
    · exact .inl rfl
    · exact .inl rfl
  · -- the new region: the `ProverState`, an argument's
    intro r hr b n hrb
    have hr26 : r < 26 := (show cp.rs.length = 26 by decide) ▸ regions_lt hrb
    obtain rfl : r = 25 := by omega
    rw [regions_some (show cp.rs[25]? = some (3, 288) from rfl)] at hrb
    obtain ⟨hb3, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    obtain rfl : b = reg m0 .rdx := hb3.symm.trans h3
    obtain ⟨σ, -, -, -, -, ⟨pv, hpsAt, -⟩, -⟩ := hpr'.rt
    have hps := ps_mem (m0 := m0) (a := a)
    have hRps : ∀ i < 288, InRegions (a.regions m0) (reg m0 .rdx + BitVec.ofNat 64 i) := fun i hi =>
      ⟨_, hps, inRange_add_self hi⟩
    obtain ⟨hL, hF⟩ := ps_apart hpre
    refine ⟨ProverAsm.Transcript.X64Tier.ProverStateAt.mapped hpsAt _ (List.mem_cons_self ..), (region_ok hpre hps).1, fun r2 b2 n2 hne hrb2 _ => ?_,
      fun _ i hi hout => ?_, fun h => absurd h (by decide)⟩
    · have hr2 : r2 < 26 := (show cp.rs.length = 26 by decide) ▸ regions_lt hrb2
      rcases (show r2 < 24 ∨ r2 = 24 by omega) with h24 | rfl
      · exact arg_apart_base hpre hS hS2 hcpS hA hgg hb' (by decide) hRps (region_ok hpre hps).2 hL h24 hrb2
      · rw [show (cp.regions g')[24]? = some (g' taskG, 1) from cut3_task _] at hrb2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb2)
        refine LayoutTables.apart_of_sep (Q := InRegions (a.regions m0)) (by decide) Nat.one_pos hRps fun i hi hx => ?_
        obtain rfl : i = 0 := by omega
        rw [hg taskG (by decide), hpr.task, BitVec.add_zero] at hx
        exact task_not_heapy hpre (.inr (.inr hx))
    · have hs := pre_stack hpre
      have hS0 := hs.1
      rcases hout with h | h | h
      · exact regions_not_own hpre (hRps i hi) h
      · rw [below_iff hs (by omega)] at h
        exact regions_not_stack hpre (hRps i hi) ((scratchRet_iff hs).mpr ⟨h.1, by omega⟩)
      · exact hF i hi h
  · -- the alias: `ps` the region's base
    intro q hq
    simp only [cp, cut3, cut2, psA, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    show g' 3 = _
    rw [Env.base_eq (show (cp.envAt k g' st'.data).regions[own 0]? = _ from
      regions_some (show cp.rs[own 0]? = some (3, 288) from rfl)), show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
  · intro q hq
    exact absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [cp, cut3, cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil)

end

end

end ProverAsm.Bus.X64.Products.R
