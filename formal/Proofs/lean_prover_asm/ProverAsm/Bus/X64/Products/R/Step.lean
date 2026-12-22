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
- `rt_hd`: from `rt` to `R.hd`, the root layers' `Vec`s (own regions 0 to 2, born: in the layers'
  block, which the runtime handed out during the call).
-/

namespace ProverAsm.Bus.X64.Products.R

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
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

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

omit [Host] in
/-- `rt`'s regions: the shared ones and `IN_TASK`'s byte. -/
theorem rt_regions_none (g : Nat → BitVec 64) {r : Nat} (hr : 25 ≤ r) : (Products.rt.regions g)[r]? = none := by
  rw [Cut.regions_get]
  show ((baseRs ++ constRs ++ [(taskG, 1)])[r]?).map _ = none
  rw [List.getElem?_eq_none (by rw [List.length_append, baseRs_constRs_length]; simp; omega)]
  rfl

/-- A byte of a stack region (the frame, the local area, the return slot) of a standard cut
carrying `Base`: neither the runtime's at the entry nor unmapped then. -/
theorem stack_region_old (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {B : Cut2} (hBs : Std B) {g : Nat → BitVec 64} (hfx : Fixed m0 48 g) {d : MachineData} (hb : Base m0 g d)
    {r : Nat} (hr : r = 0 ∨ r = 8 ∨ r = 9) {b : BitVec 64} {n : Nat}
    (hrb : (B.regions g)[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬(σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i)) := by
  have hs := pre_stack hpre
  have hS0 := hs.1
  have hS1 := hs.2.1
  rcases hr with rfl | rfl | rfl
  · rw [hBs.region g (by omega)] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    have h17 : (g 17).toNat + 48 = (rspOf m0).toNat := by
      rw [← hfx.base, toNat_add_ofNat _ _ (by
        have := BitVec.toNat_lt_twoPow_of_le (n := 64) (le_refl _) (x := rspOf m0)
        by_contra hc
        have e := congrArg BitVec.toNat hfx.base
        rw [BitVec.toNat_add, BitVec.toNat_ofNat] at e
        omega)]
    have hx : (g 17 + BitVec.ofNat 64 i).toNat = (g 17).toNat + i := toNat_add_ofNat _ _ (by omega)
    obtain ⟨hm, hno⟩ := frame_ok hpre (by omega) (x := g 17 + BitVec.ofNat 64 i) (by omega) (by omega)
    rintro (h | h)
    · exact hno (.inl h)
    · unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at hm
      cases hm
  all_goals
    intro hq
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
    refine new_not_stack hpre hq (E.stackLim_scratch (k := 0) (d := d) hpre hS hBs hfx hb
      (lim := [(_, 0, n)]) (fun q hq => by
        obtain rfl := List.mem_singleton.mp hq
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hrb')
        rfl) ⟨_, List.mem_singleton_self _, b, n, hrb, by rw [hx]; show b.toNat + 0 ≤ b.toNat + i; omega,
        by rw [hx]; show b.toNat + i < b.toNat + n; omega⟩)

/-- **`rt → hd`**: the root layers' `Vec`s, at `ptr_t + 24 D` in the layers' block. -/
theorem rt_hd (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    (hrc : ∀ i < TranscriptTier.rcSize, ¬scratchRet m0 S (TranscriptTier.rcAddr + BitVec.ofNat 64 i))
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) Products.rt
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes g d) g st)
    (hm : Match (Products.rt.envAt k g st.data) wkRt.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + hd.i)) :
    At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) hd
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes g d)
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
  have hR : ∀ x, InLim env lims x → scratchRet m0 S x := by
    rintro x ⟨q, hq, b, sz, hrb, h1, h2⟩
    simp only [lims, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact E.stackLim_scratch hpre hS hrtS hfx hb (lim := [(8, 0, 3072)]) (fun q hq => by
        obtain rfl := List.mem_singleton.mp hq; rfl) ⟨_, List.mem_singleton_self _, b, sz, hrb, h1, h2⟩
    · exact E.stackLim_scratch hpre hS hrtS hfx hb (lim := [(9, 0, 8)]) (fun q hq => by
        obtain rfl := List.mem_singleton.mp hq; rfl) ⟨_, List.mem_singleton_self _, b, sz, hrb, h1, h2⟩
    all_goals
      change (Products.rt.regions g)[own _]? = some (b, sz) at hrb
      rw [rt_regions_none g (by simp [own])] at hrb
      cases hrb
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
  have hro : ∀ r2 < 28, r2 ∉ hd.ro → r2 = 0 ∨ r2 = 8 ∨ r2 = 9 ∨ r2 = 24 := by decide
  have hlen : hd.rs.length = 28 := by decide
  refine pstep hpre hS hrtS hhdS hA hm hpc okRtHd (by decide) (fun q hq => ?_) ?_ ?_ ?_
    (PR.stack hpre hrc hpr hb'
      (fun j hj => hg j (by
        rcases hj with rfl | rfl | ⟨t, rfl⟩ | hj
        · decide
        · decide
        · fin_cases t <;> decide
        · omega))
      hso hk hR)
  · -- the writes: the stack, `IN_TASK`'s byte, no own region of `rt`
    simp only [show Products.rt.dirty.tail = [(24, 0, 1)] from rfl, lims, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact .inr fun x h => .inl (task_dirty (cut3_task g) (cut3_task _) (by decide) (hg taskG (by decide)) h)
    · exact .inl rfl
    · exact .inl rfl
    all_goals
      refine .inr fun x h => ?_
      obtain ⟨q, hq, b, sz, hrb, -⟩ := h
      obtain rfl := List.mem_singleton.mp hq
      change (Products.rt.regions g)[own _]? = some (b, sz) at hrb
      rw [rt_regions_none g (by simp [own])] at hrb
      cases hrb
  · -- the new regions: in the layers' block, born
    intro r hr b n hrb
    rw [Cut.regions_get] at hrb
    have hr28 : r < 28 := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hrb
      cases hrb
    obtain ⟨t, rfl⟩ : ∃ t : Fin 3, r = 25 + t.val := ⟨⟨r - 25, by omega⟩, by simp; omega⟩
    have e : hd.rs[25 + t.val]? = some (129 + t.val, 24) := by fin_cases t <;> rfl
    rw [e] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    obtain ⟨-, hnew⟩ := hown t
    have hrro : 25 + t.val ∈ hd.ro := by fin_cases t <;> decide
    have hrborn : 25 + t.val ∈ hd.born := by fin_cases t <;> decide
    refine ⟨fun i hi => hk _ (hnew.1 i hi), hnew.2.1, fun r2 b2 n2 hne hrb2 hro2 => ?_,
      fun h => absurd hrborn h, fun _ i hi => ?_⟩
    · have hr2 : r2 ∉ hd.ro := hro2.resolve_left (not_not.mpr hrro)
      have hr2l : r2 < 28 := by
        by_contra hc
        rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hrb2
        cases hrb2
      have hn2 : 0 < n2 := by
        have h' := hrb2
        rw [Cut.regions_get] at h'
        rcases hro r2 hr2l hr2 with rfl | rfl | rfl | rfl
        · rw [show hd.rs[0]? = some (17, 56) from rfl] at h'
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h'); omega
        · rw [show hd.rs[8]? = some (24, 3072) from rfl] at h'
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h'); omega
        · rw [show hd.rs[9]? = some (25, 8) from rfl] at h'
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h'); omega
        · rw [show hd.rs[24]? = some (taskG, 1) from rfl] at h'
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h'); omega
      refine LayoutTables.apart_of_sep (Q := fun y => σ0.own y ∨ Unm m0 y) (by show 0 < 24; omega) hn2
        (fun i hi => (hnew.2.2 i hi).1) fun i hi => ?_
      rcases hro r2 hr2l hr2 with rfl | rfl | rfl | rfl
      · exact stack_region_old (d := st'.data) hpre hS hhdS hfx' hb' (.inl rfl) hrb2 hi
      · exact stack_region_old (d := st'.data) hpre hS hhdS hfx' hb' (.inr (.inl rfl)) hrb2 hi
      · exact stack_region_old (d := st'.data) hpre hS hhdS hfx' hb' (.inr (.inr rfl)) hrb2 hi
      · have e24 : (hd.regions (gOf σHd env))[24]? = some (gOf σHd env taskG, 1) := cut3_task _
        rw [e24] at hrb2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb2)
        obtain rfl : i = 0 := by omega
        rw [hg taskG (by decide), hpr.task, BitVec.add_zero]
        have hreg := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 (sc.tbs 0 + dtpoff, 1)
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
        have hmap := (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).1 0 (by decide)
        rw [BitVec.add_zero] at hmap
        rintro (h | h)
        · exact hreg.2.1 0 Nat.one_pos (by rw [off, BitVec.add_zero]; exact h)
        · unfold Unm at h
          rw [Option.isNone_iff_eq_none.mp h] at hmap
          cases hmap
    · rcases (hnew.2.2 i hi).1 with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)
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

end

end

end ProverAsm.Bus.X64.Products.R
