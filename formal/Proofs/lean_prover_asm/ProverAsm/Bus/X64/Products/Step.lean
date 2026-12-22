module

public import ProverAsm.Bus.X64.Products.Entry

/-!
# `gkr::prove_products_with`: from cut to cut

The cuts from `f` on, as `cut2` builds them (`Std`): the frame, the `Leaves`, the GOT slots, the
local area, its return slot and the constants first (regions 0 to 23, ghosts below 26 and 400 to
413), the return slot's alias and the local area's and the constants' alignment first, the frame
dirty. An edge that keeps those ghosts (`KeepsBase`) keeps those regions.

`pstep`: a leaf of a walk at the next cut, its writes in the frame, the local area, the return slot
or the heap part (`Hp`); `Base` carried, the next cut's own facts given.
-/

namespace ProverAsm.Bus.X64.Products

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64

set_option Elab.async false

@[expose] public section

/-- A cut as `cut2` builds it. -/
structure Std (c : Cut2) : Prop where
  rs : ∃ t, c.rs = baseRs ++ constRs ++ t
  labels : c.labels = labs ++ constLabs 10
  aliases : ∃ t, c.aliases = (.ptr 8 (-8), 9, 0) :: t
  bounds : ∃ t, c.bounds = alignB ++ constAl 10 ++ t
  dirty : c.dirty = [(0, 0, 48)]

theorem cut2_std {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {rs : List (Nat × Nat)}
    {al : List (Sym × Nat × Int)} {ro born : List Nat} : Std (cut2 i regs words rs al ro born) :=
  ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, ⟨[], (List.append_nil _).symm⟩, rfl⟩

/-- A cut with more bounds and its vector registers set. -/
theorem Std.with {c : Cut2} (h : Std c) (vr : List (RegMm × List Sym)) (bd : List (Sym × Nat)) :
    Std { c with vregs := vr, bounds := c.bounds ++ bd } :=
  ⟨h.rs, h.labels, h.aliases, by obtain ⟨t, ht⟩ := h.bounds; exact ⟨t ++ bd, by simp [ht]⟩, h.dirty⟩

/-- An edge's ghosts leave the base ones (below 26) and the constants' (400 to 413). -/
def KeepsBase (σ : List (Nat × Sym)) : Bool :=
  σ.all fun q => decide (26 ≤ q.1) && (decide (q.1 < 400) || decide (414 ≤ q.1))

/-- A base ghost. -/
def BaseG (j : Nat) : Prop := j < 26 ∨ 400 ≤ j ∧ j < 414

theorem gOf_base [Kraken.Labels] {σ : List (Nat × Sym)} (h : KeepsBase σ = true) {env : Env} {j : Nat}
    (hj : BaseG j) : gOf σ env j = env.vars j := by
  have : σ.lookup j = none := by
    induction σ with
    | nil => rfl
    | cons q σ ih =>
      obtain ⟨a, s⟩ := q
      simp only [KeepsBase, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      have ha : (j == a) = false := by simp only [BaseG] at hj; simp only [beq_eq_false_iff_ne]; omega
      simp only [List.lookup, ha]
      exact ih h.2
  simp [gOf, sv, this, Sym.eval]

theorem baseRs_constRs_length : (baseRs ++ constRs).length = 24 := by
  simp [baseRs, constRs, consts_length]

/-- The base regions' ghosts are base ghosts. -/
theorem baseRs_ghosts : ∀ p ∈ baseRs ++ constRs, BaseG p.1 := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · simp only [baseRs, List.mem_cons, List.not_mem_nil, or_false] at hp
    unfold BaseG
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hp
    rw [consts_length] at hj
    exact .inr ⟨by simp, by simp; omega⟩

theorem Std.region {c : Cut2} (h : Std c) (g : Nat → BitVec 64) {r : Nat} (hr : r < 24) :
    (c.regions g)[r]? = ((baseRs ++ constRs)[r]?).map fun p => (g p.1, p.2) := by
  obtain ⟨t, ht⟩ := h.rs
  rw [Cut.regions_get, ht, List.getElem?_append_left (by rw [baseRs_constRs_length]; exact hr)]

/-- Two standard cuts' base regions, under ghosts that agree on the base ones. -/
theorem Std.region_eq {A B : Cut2} (hA : Std A) (hB : Std B) {g g' : Nat → BitVec 64}
    (hg : ∀ j, BaseG j → g' j = g j) {r : Nat} (hr : r < 24) :
    (B.regions g')[r]? = (A.regions g)[r]? := by
  rw [hA.region g hr, hB.region g' hr]
  cases hp : (baseRs ++ constRs)[r]? with
  | none => rfl
  | some p => simp [hg p.1 (baseRs_ghosts p (List.mem_of_getElem? hp))]

/-- The constants' label regions: the `j`th at region `10 + j`. -/
theorem constLabs_lookup : ∀ j (h : j < consts.length),
    (labs ++ constLabs 10).lookup consts[j].1 = some (10 + j) := by
  decide

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

theorem Std.base {c : Cut2} (h : Std c) {g : Nat → BitVec 64} {d : MachineData} {r : Nat}
    (hr : r < 24) : (c.envAt k g d).base r = (((baseRs ++ constRs)[r]?).map fun p => g p.1).getD 0 := by
  have e : (c.envAt k g d).regions[r]? = _ := h.region g hr
  unfold Env.base
  rw [e]
  cases (baseRs ++ constRs)[r]? <;> rfl

/-- A standard cut's constants' bases: their labels'. -/
theorem Std.const_base {c : Cut2} (h : Std c) {g : Nat → BitVec 64} {d : MachineData}
    {S : SState} (hS : S.labels = c.labels) (hm : Match (c.envAt k g d) S d) :
    ∀ j (hj : j < consts.length), (c.envAt k g d).base (10 + j) = addrOf consts[j].1 := by
  intro j hj
  exact hm.labels _ _ (by rw [hS, h.labels]; exact constLabs_lookup j hj)

/-- A write range of a leaf in the frame (its first 48 bytes), the local area or the return slot. -/
def StackLim (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (q.2.2 ≤ 48)) || (q.1 == 8 && decide (q.2.2 ≤ 3072)) || (q.1 == 9 && decide (q.2.2 ≤ 8))

/-- **A leaf at the next cut**: `B` under `σ`, its writes in the stack (`StackLim`) or the heap
part; `Base` carried, `B`'s new regions, extra aliases and bounds and own facts given. -/
theorem pstep (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hkeys : KeepsBase σ = true)
    (hlim : ∀ q ∈ lim, StackLim q = true ∨
      ∀ x, InLim (A.envAt k g st.data) [q] x → Hp S σ0 T pool wp sc a m0 g x)
    (hfr : Fresh2 m0 st'.data (Out σ0 S m0) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases.tail, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds.drop 17,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0) (Hp S σ0 T pool wp sc a m0) B (fun g d => Base m0 g d ∧ Q' g d)
      (gOf σ (A.envAt k g st.data)) st' := by
  have hgg : ∀ j, BaseG j → gOf σ (A.envAt k g st.data) j = g j := fun j hj => gOf_base hkeys hj
  have hb := hA.p.1
  have hs := pre_stack hpre
  have hS0 := hs.1
  have hS1 := hs.2.1
  obtain ⟨hl64, hl1, hl2⟩ := hb.loc
  have h24 : gOf σ (A.envAt k g st.data) 24 = g 24 := hgg 24 (.inl (by omega))
  have h25 : gOf σ (A.envAt k g st.data) 25 = g 25 := hgg 25 (.inl (by omega))
  have hl8 : (g 24 - BitVec.ofNat 64 8).toNat = (g 24).toNat - 8 := toNat_sub_ofNat (by omega)
  have hBr : ∀ r, r < 24 → (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).regions[r]? =
      (A.envAt k g st.data).regions[r]? := fun r hr => Std.region_eq hAs hBs hgg hr
  have hBb : ∀ r, r < 24 → (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base r =
      (A.envAt k g st.data).base r := fun r hr => by
    unfold Env.base
    rw [hBr r hr]
  have hB8 : (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base 8 = g 24 := by
    rw [hBs.base (by omega)]; exact h24
  have hloc : LocOk m0 (gOf σ (A.envAt k g st.data) 24) := by rw [h24]; exact hb.loc
  refine hA.next_out hm hpc hok hfr ?_ ?_ ?_
    ⟨⟨hm.df.trans hb.df, hloc, by rw [h24, h25]; exact hb.ret⟩, hQ⟩
  · -- the return slot's alias, then `B`'s
    obtain ⟨t, ht⟩ := hBs.aliases
    intro q hq
    rw [ht] at hq hal
    rcases List.mem_cons.mp hq with rfl | hq
    · show (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base 8 + BitVec.ofInt 64 (-8) =
        (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base 9 + BitVec.ofInt 64 0
      rw [hB8, hBb 9 (by omega), hAs.base (by omega)]
      show g 24 + BitVec.ofInt 64 (-8) = g 25 + BitVec.ofInt 64 0
      rw [hb.ret, show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide,
        BitVec.sub_eq_add_neg, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · exact hal q hq
  · -- the local area's alignment, the constants', then `B`'s
    obtain ⟨t, ht⟩ := hBs.bounds
    intro q hq
    have hdrop : B.bounds.drop 17 = t := by
      rw [ht]; exact List.drop_left' (by simp [alignB, constAl, consts_length])
    rw [ht] at hq
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · simp only [alignB, alignFact, List.mem_cons, List.not_mem_nil, or_false] at hq
        have hal : ∀ n, n ≤ 6 → (g 24).toNat % 2 ^ n = 0 →
            ((Sym.bin .and .W64 (.ptr 8 0) (.lit (2 ^ n - 1))).eval
              (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < 1 :=
          fun n hn hbn => by
            show (BinOp.apply .and .W64 ((B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base 8 +
              BitVec.ofInt 64 0) (BitVec.ofNat 64 (2 ^ n - 1))).toNat < 1
            rw [hB8]
            exact and_mask_lt hn hbn
        rcases hq with rfl | rfl | rfl
        · exact hal 6 le_rfl hl64
        · exact hal 5 (by omega) (by omega)
        · exact hal 4 (by omega) (by omega)
      · refine constAl_ok (fun j hj => ?_) (fun c hc => (consts_ok hpre c hc).align) q hq
        rw [hBb _ (by rw [consts_length] at hj; omega)]
        exact hAs.const_base rfl hA.m j hj
    · exact hbd q (hdrop ▸ hq)
  · -- the writes: the frame's in `B`'s dirty range, the local area's and the return slot's outer
    intro x h
    rcases h with h | h
    · obtain ⟨q, hq, b, sz, hrb, h1, h2⟩ := h
      rw [hAs.dirty] at hq
      have hstack : StackLim q = true →
          InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty x ∨ Out σ0 S m0 x := by
        intro hq'
        obtain ⟨r, lo, hi⟩ := q
        simp only [StackLim, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq' hrb h1 h2
        rcases hq' with (⟨rfl, hn⟩ | ⟨rfl, hn⟩) | ⟨rfl, hn⟩
        · refine .inl ⟨(0, 0, 48), by rw [hBs.dirty]; exact List.mem_singleton_self _, b, sz, ?_, ?_, ?_⟩
          · rw [hBr 0 (by omega)]; exact hrb
          · show b.toNat + 0 ≤ x.toNat; omega
          · show x.toNat < b.toNat + 48; omega
        · have e : (A.regions g)[8]? = some (b, sz) := hrb
          rw [hAs.region g (by omega)] at e
          have e' : (g 24, 3072) = (b, sz) := Option.some.inj e
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
          exact .inr (.inr ((below_iff hs (by omega)).mpr ⟨by omega, by omega⟩))
        · have e : (A.regions g)[9]? = some (b, sz) := hrb
          rw [hAs.region g (by omega)] at e
          have e' : (g 25, 8) = (b, sz) := Option.some.inj e
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
          rw [hb.ret, hl8] at h1 h2
          exact .inr (.inr ((below_iff hs (by omega)).mpr ⟨by omega, by omega⟩))
      rcases List.mem_append.mp hq with hq | hq
      · obtain rfl := List.mem_singleton.mp hq
        exact (hstack rfl).imp_right .inr
      · rcases hlim q hq with hq' | hH
        · exact (hstack hq').imp_right .inr
        · exact .inr (.inl (hH x ⟨q, List.mem_singleton_self _, b, sz, hrb, h1, h2⟩))
    · exact .inr (.inl h)

end

end

end ProverAsm.Bus.X64.Products
