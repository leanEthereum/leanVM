module

public import ProverAsm.Bus.X64.Products.Entry
public import ProverAsm.Runtime.FirstDispatch
public import ProverX64V3Clmul.Runtime.Join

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
  dirty : ∃ t, c.dirty = (0, 0, 48) :: t

theorem cut2_std {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {rs : List (Nat × Nat)}
    {al : List (Sym × Nat × Int)} {ro born : List Nat} {ret : Nat} {dirty : List (Nat × Nat × Nat)} :
    Std (cut2 i regs words rs al ro born ret dirty) :=
  ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, ⟨[], (List.append_nil _).symm⟩, ⟨_, rfl⟩⟩

/-- A cut with more bounds and its vector registers set. -/
theorem Std.with {c : Cut2} (h : Std c) (vr : List (RegMm × List Sym)) (bd : List (Sym × Nat)) :
    Std { c with vregs := vr, bounds := c.bounds ++ bd } :=
  ⟨h.rs, h.labels, h.aliases, by obtain ⟨t, ht⟩ := h.bounds; exact ⟨t ++ bd, by simp [ht]⟩, h.dirty⟩

/-- A ghost an edge may set: not a base one (below 26) nor a constant's (400 to 413). -/
def keyOk (j : Nat) : Bool := decide (26 ≤ j) && (decide (j < 400) || decide (414 ≤ j))

/-- An edge's ghosts leave the base ones and the constants'. -/
def KeepsBase (σ : List (Nat × Sym)) : Bool := σ.all fun q => keyOk q.1

/-- A base ghost. -/
def BaseG (j : Nat) : Prop := j < 26 ∨ 400 ≤ j ∧ j < 414

theorem gOf_base [Kraken.Labels] {σ : List (Nat × Sym)} (h : KeepsBase σ = true) {env : Env} {j : Nat}
    (hj : BaseG j) : gOf σ env j = env.vars j := by
  have : σ.lookup j = none := by
    induction σ with
    | nil => rfl
    | cons q σ ih =>
      obtain ⟨a, s⟩ := q
      simp only [KeepsBase, keyOk, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      have ha : (j == a) = false := by simp only [BaseG] at hj; simp only [beq_eq_false_iff_ne]; omega
      simp only [List.lookup, ha]
      exact ih h.2
  simp [gOf, sv, this, Sym.eval]

theorem keyOk_not {j : Nat} (h : keyOk j = true) (hj : BaseG j) : False := by
  simp only [keyOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [BaseG] at hj
  omega

/-- The base ghosts after a call: neither `σ`'s nor a result's. -/
theorem gC_base [Kraken.Labels] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    (hk : KeepsBase σ = true) (hr : (exOf res resM).all keyOk = true) {env : Env} {d2 : MachineData}
    {j : Nat} (hj : BaseG j) : gC σ res resM env d2 j = env.vars j := by
  simp only [exOf, List.all_append, List.all_map, Bool.and_eq_true, List.all_eq_true, Function.comp] at hr
  have h1 : res.find? (fun q => q.2 == j) = none :=
    List.find?_eq_none.mpr fun q hq he => keyOk_not (hr.1 q hq) (by rw [beq_iff_eq.mp he]; exact hj)
  have h2 : resM.find? (fun q => q.2.2 == j) = none :=
    List.find?_eq_none.mpr fun q hq he => keyOk_not (hr.2 q hq) (by rw [beq_iff_eq.mp he]; exact hj)
  simp only [gC, h1, h2]
  exact gOf_base hk hj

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

/-- A write range of `A`'s own dirty ranges or of `lim` (the stack, `B`'s dirty ranges or the heap
part): in `B`'s dirty ranges, the heap part or the outer memory, `B` standard over ghosts `g'` that keep
the base ones. -/
theorem std_cov (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S) {A B : Cut2}
    (hAs : Std A) (hBs : Std B) {g g' : Nat → BitVec 64} (hgg : ∀ j, BaseG j → g' j = g j)
    {d d' : MachineData} (hb : Base m0 g d) {lim : List (Nat × Nat × Nat)}
    (hlim : ∀ q ∈ A.dirty.tail ++ lim, StackLim q = true ∨ ∀ x, InLim (A.envAt k g d) [q] x →
      InLim (B.envAt k g' d') B.dirty x ∨ Hp S σ0 T pool wp sc a m0 g x) {x : BitVec 64}
    (h : InLim (A.envAt k g d) (A.dirty ++ lim) x ∨ Hp S σ0 T pool wp sc a m0 g x) :
    InLim (B.envAt k g' d') B.dirty x ∨ Hp S σ0 T pool wp sc a m0 g' x ∨ Out σ0 S m0 T sc a x := by
  have hs := pre_stack hpre
  have hS0 := hs.1
  have hS1 := hs.2.1
  obtain ⟨hl64, hl1, hl2⟩ := hb.loc
  have hl8 : (g 24 - BitVec.ofNat 64 8).toNat = (g 24).toNat - 8 := toNat_sub_ofNat (by omega)
  rcases h with h | h
  · obtain ⟨q, hq, b, sz, hrb, h1, h2⟩ := h
    obtain ⟨tA, htA⟩ := hAs.dirty
    obtain ⟨tB, htB⟩ := hBs.dirty
    have hq0 : q ∈ (0, 0, 48) :: (tA ++ lim) := by rw [htA] at hq; simpa using hq
    have hlim' : ∀ q ∈ tA ++ lim, _ := fun q hq => hlim q (by rw [htA]; exact hq)
    have hstack : StackLim q = true → InLim (B.envAt k g' d') B.dirty x ∨ Out σ0 S m0 T sc a x := by
      intro hq'
      obtain ⟨r, lo, hi⟩ := q
      simp only [StackLim, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq' hrb h1 h2
      rcases hq' with (⟨rfl, hn⟩ | ⟨rfl, hn⟩) | ⟨rfl, hn⟩
      · refine .inl ⟨(0, 0, 48), by rw [htB]; exact List.mem_cons_self .., b, sz, ?_, ?_, ?_⟩
        · have e : (B.regions g')[0]? = (A.regions g)[0]? := Std.region_eq hAs hBs hgg (by omega)
          exact e.trans hrb
        · show b.toNat + 0 ≤ x.toNat; omega
        · show x.toNat < b.toNat + 48; omega
      · have e : (A.regions g)[8]? = some (b, sz) := hrb
        rw [hAs.region g (by omega)] at e
        have e' : (g 24, 3072) = (b, sz) := Option.some.inj e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        exact .inr (.inr (.inl ((below_iff hs (by omega)).mpr ⟨by omega, by omega⟩)))
      · have e : (A.regions g)[9]? = some (b, sz) := hrb
        rw [hAs.region g (by omega)] at e
        have e' : (g 25, 8) = (b, sz) := Option.some.inj e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        rw [hb.ret, hl8] at h1 h2
        exact .inr (.inr (.inl ((below_iff hs (by omega)).mpr ⟨by omega, by omega⟩)))
    rcases List.mem_cons.mp hq0 with rfl | hq
    · exact (hstack rfl).imp_right .inr
    · rcases hlim' q hq with hq' | hH
      · exact (hstack hq').imp_right .inr
      · exact (hH x ⟨q, List.mem_singleton_self _, b, sz, hrb, h1, h2⟩).imp_right .inl
  · exact .inr (.inl h)

/-- A standard cut's aliases: the return slot's, then `B`'s own. -/
theorem std_aliases {B : Cut2} (hBs : Std B) {g g' : Nat → BitVec 64}
    (hgg : ∀ j, BaseG j → g' j = g j) {d d' : MachineData} (hb : Base m0 g d)
    (hal : ∀ q ∈ B.aliases.tail, q.1.eval (B.envAt k g' d') = (B.envAt k g' d').base q.2.1 + BitVec.ofInt 64 q.2.2) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' d') = (B.envAt k g' d').base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨t, ht⟩ := hBs.aliases
  intro q hq
  rw [ht] at hq hal
  rcases List.mem_cons.mp hq with rfl | hq
  · show (B.envAt k g' d').base 8 + BitVec.ofInt 64 (-8) = (B.envAt k g' d').base 9 + BitVec.ofInt 64 0
    rw [hBs.base (by omega), hBs.base (by omega)]
    show g' 24 + BitVec.ofInt 64 (-8) = g' 25 + BitVec.ofInt 64 0
    rw [hgg 24 (.inl (by omega)), hgg 25 (.inl (by omega)), hb.ret,
      show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide,
      BitVec.sub_eq_add_neg, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · exact hal q hq

/-- A standard cut's bounds: the local area's alignment, the constants', then `B`'s own. -/
theorem std_bounds (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {A B : Cut2}
    (hAs : Std A) (hBs : Std B) {g g' : Nat → BitVec 64} (hgg : ∀ j, BaseG j → g' j = g j)
    {d d' : MachineData} (hb : Base m0 g d) (hm : Match (A.envAt k g d) A.S d)
    (hbd : ∀ q ∈ B.bounds.drop 17, (q.1.eval (B.envAt k g' d')).toNat < q.2) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d')).toNat < q.2 := by
  have hBb : ∀ r, r < 24 → (B.envAt k g' d').base r = (A.envAt k g d).base r := fun r hr => by
    unfold Env.base
    rw [show (B.envAt k g' d').regions[r]? = (A.envAt k g d).regions[r]? from Std.region_eq hAs hBs hgg hr]
  have hB8 : (B.envAt k g' d').base 8 = g 24 := by
    rw [hBs.base (by omega)]; exact hgg 24 (.inl (by omega))
  obtain ⟨hl64, -, -⟩ := hb.loc
  obtain ⟨t, ht⟩ := hBs.bounds
  intro q hq
  have hdrop : B.bounds.drop 17 = t := by
    rw [ht]; exact List.drop_left' (by simp [alignB, constAl, consts_length])
  rw [ht] at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · simp only [alignB, alignFact, List.mem_cons, List.not_mem_nil, or_false] at hq
      have hal : ∀ n, n ≤ 6 → (g 24).toNat % 2 ^ n = 0 →
          ((Sym.bin .and .W64 (.ptr 8 0) (.lit (2 ^ n - 1))).eval (B.envAt k g' d')).toNat < 1 :=
        fun n hn hbn => by
          show (BinOp.apply .and .W64 ((B.envAt k g' d').base 8 + BitVec.ofInt 64 0)
            (BitVec.ofNat 64 (2 ^ n - 1))).toNat < 1
          rw [hB8]
          exact and_mask_lt hn hbn
      rcases hq with rfl | rfl | rfl
      · exact hal 6 le_rfl hl64
      · exact hal 5 (by omega) (by omega)
      · exact hal 4 (by omega) (by omega)
    · refine constAl_ok (fun j hj => ?_) (fun c hc => (consts_ok hpre c hc).align) q hq
      rw [hBb _ (by rw [consts_length] at hj; omega)]
      exact hAs.const_base rfl hm j hj
  · exact hbd q (hdrop ▸ hq)

omit [Host] in
/-- `Base` at the next cut. -/
theorem Base.next {g g' : Nat → BitVec 64} (hgg : ∀ j, BaseG j → g' j = g j) {d d' : MachineData}
    (hb : Base m0 g d) (hdf : d'.df = false) : Base m0 g' d' :=
  ⟨hdf, by rw [hgg 24 (.inl (by omega))]; exact hb.loc,
    by rw [hgg 24 (.inl (by omega)), hgg 25 (.inl (by omega))]; exact hb.ret⟩

/-- **A leaf at the next cut**: `B` under `σ`, its writes and `A`'s own dirty ranges in the stack
(`StackLim`), `B`'s dirty ranges or the heap part; `Base` carried, `B`'s new regions, extra aliases and bounds and own facts given. -/
theorem pstep (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hkeys : KeepsBase σ = true)
    (hlim : ∀ q ∈ A.dirty.tail ++ lim, StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty x ∨ Hp S σ0 T pool wp sc a m0 g x)
    (hfr : Fresh2 m0 st'.data (Out σ0 S m0 T sc a) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases.tail, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds.drop 17,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B (fun g d => Base m0 g d ∧ Q' g d)
      (gOf σ (A.envAt k g st.data)) st' := by
  have hgg : ∀ j, BaseG j → gOf σ (A.envAt k g st.data) j = g j := fun j hj => gOf_base hkeys hj
  have hb := hA.p.1
  exact hA.next_out hm hpc hok hfr (std_aliases hBs hgg hb hal) (std_bounds hpre hAs hBs hgg hb hA.m hbd)
    (fun x h => std_cov hpre hS hAs hBs hgg hb hlim h) ⟨hb.next hgg (hm.df.trans hb.df), hQ⟩

/-- **A call leaf at the next cut**: the callee's contract (`hspec`), then `B` under `σ` and the
results `res` (registers) and `resM` (words); the leaf's and the callee's ranges in the stack or the heap part;
`Base` carried from the callee's direction flag; the callee's effect (`CallEff`), `B`'s new regions,
extra aliases and bounds and own facts given after the call. -/
theorem pcall (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : Spec (Kraken.Labels.label! l) Pc Qc) (hPc : Pc st1.data)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B p Sy lim clim [] = true) (hkeys : KeepsBase σ = true)
    (hres : (exOf res resM).all keyOk = true)
    (hlim : ∀ q ∈ A.dirty.tail ++ (lim ++ clim), StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x →
      ∀ st2 : MachineState, InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty x ∨
        Hp S σ0 T pool wp sc a m0 g x)
    {Rc : BitVec 64 → Prop}
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) (Out σ0 S m0 T sc a) m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data ∧
      Fresh2 m0 st2.data (Out σ0 S m0 T sc a) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases.tail,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds.drop 17,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      st2.data.df = false ∧ Q' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ Q' g d) (gC σ res resM (A.envAt k g st.data) st2.data) st2) st1 := by
  have hb := hA.p.1
  refine At2.call hA hm hpc hspec hPc rfl (cp := []) (Rc := Rc) hok fun st2 hq => ?_
  obtain ⟨he, hfr, hal, hbd, hdf, hQ⟩ := hB st2 hq
  have hgg : ∀ j, BaseG j → gC σ res resM (A.envAt k g st.data) st2.data j = g j :=
    fun j hj => gC_base hkeys hres hj
  refine ⟨he, fun _ hc => (List.not_mem_nil hc).elim, hfr, std_aliases hBs hgg hb hal,
    std_bounds hpre hAs hBs hgg hb hA.m hbd, fun x h => ?_, hb.next hgg hdf, hQ⟩
  have h' : InLim (A.envAt k g st.data) (A.dirty ++ (lim ++ clim)) x ∨ Hp S σ0 T pool wp sc a m0 g x := by
    rwa [← List.append_assoc]
  exact (std_cov hpre hS hAs hBs hgg hb (fun q hq => (hlim q hq).imp_right fun h x hx => h x hx st2) h').imp_right
    fun h => h.imp_right .inl

/-- **A call leaf whose callee may stop** (`pcall` for a `SpecOrStop` contract, through
`At2.callS`): at `B` after a return, or at the stop `Stp`. -/
theorem pcallS (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop} {Stp : MachineState → Prop}
    (hspec : ∀ m, Pc m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st)
      ⟨m, Kraken.Labels.label! l⟩) (hPc : Pc st1.data)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {p : Nat} {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res [] A B p Sy lim clim [] = true) (hkeys : KeepsBase σ = true)
    (hres : (exOf res []).all keyOk = true)
    (hlim : ∀ q ∈ A.dirty.tail ++ (lim ++ clim), StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x →
      ∀ st2 : MachineState, InLim (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) B.dirty x ∨
        Hp S σ0 T pool wp sc a m0 g x)
    {Rc : BitVec 64 → Prop}
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) (Out σ0 S m0 T sc a) m0 B (gC σ res [] (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data ∧
      Fresh2 m0 st2.data (Out σ0 S m0 T sc a) B (gC σ res [] (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases.tail,
        q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds.drop 17,
        (q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      st2.data.df = false ∧ Q' (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ Q' g d) (gC σ res [] (A.envAt k g st.data) st2.data) st2 ∨ Stp st2) st1 := by
  have hb := hA.p.1
  refine At2.callS hA hm hpc hspec hPc rfl (cp := []) (Rc := Rc) hok fun st2 hq => ?_
  obtain ⟨he, hfr, hal, hbd, hdf, hQ⟩ := hB st2 hq
  have hgg : ∀ j, BaseG j → gC σ res [] (A.envAt k g st.data) st2.data j = g j :=
    fun j hj => gC_base hkeys hres hj
  refine ⟨he, fun _ hc => (List.not_mem_nil hc).elim, hfr, std_aliases hBs hgg hb hal,
    std_bounds hpre hAs hBs hgg hb hA.m hbd, fun x h => ?_, hb.next hgg hdf, hQ⟩
  have h' : InLim (A.envAt k g st.data) (A.dirty ++ (lim ++ clim)) x ∨ Hp S σ0 T pool wp sc a m0 g x := by
    rwa [← List.append_assoc]
  exact (std_cov hpre hS hAs hBs hgg hb (fun q hq => (hlim q hq).imp_right fun h x hx => h x hx st2) h').imp_right
    fun h => h.imp_right .inl

/-- A runtime call's footprint, entered at `d1` with `Sr` bytes of stack: the runtime's memory, the
callee's stack and what was not data memory. -/
abbrev RtFoot (σ : RtState) (Sr : Nat) (d1 : MachineData) (x : BitVec 64) : Prop :=
  σ.own x ∨ scratch d1 Sr x ∨ (d1.dmem.get? x).isNone

/-- **A runtime call's effect** (`RtPost`), entered from the local area's base with the runtime at
`σ`: `CallEff` with footprint `RtFoot`, the bytes it is given (`G`) in the leaf's call ranges `clim`;
the runtime at `σ'` after it, when what it may now own besides was the runtime's or not data memory
at the entry (`hG'`). The cut's regions apart from the footprint are the caller's (`hap`). -/
theorem rt_callEff (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} {st1 st2 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hr : rspOf st1.data = g 24 - 8#64) {σ σ' : RtState} (hrt : RtAt rt σ0 m0 σ st1.data)
    {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G st1.data st2.data)
    {clim : List (Nat × Nat × Nat)} (hG : ∀ x, G x → InLim (A.envAt k g st.data) clim x)
    (hG' : ∀ x, G x → σ0.own x ∨ Unm m0 x)
    (hap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬RtFoot σ Sr st1.data (b + BitVec.ofNat 64 i))
    {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) (Out σ0 S m0 T sc a) m0 B g' p clim (RtFoot σ Sr st1.data) st1.data st2.data ∧
      RtAt rt σ0 m0 σ' st2.data := by
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have unm : ∀ x, (st1.data.dmem.get? x).isNone → Unm m0 x := fun x h => by
    unfold Unm
    cases h0 : m0.dmem.get? x
    · rfl
    · have := hk1 x (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  obtain ⟨hsv, hinv, hla, hso, hown, hgot⟩ := hpost
  refine ⟨⟨fun x hx => hso x fun h => hx ?_, fun x h => ?_, hap, hsv.2, hsv.1⟩,
    hinv, ⟨hla, hgot⟩, fun x h => ?_⟩
  · rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inl (hG x h)
    · exact .inr (.inl (.inr (.inr h)))
  · rcases h with h | h | h
    · exact (hrt.2.2 x h).imp_left .inl
    · exact .inl (callee_out hpre hSr hA.p.1.loc hr h)
    · exact .inr (unm x h)
  · rcases hown x h with h | h | h
    · exact hrt.2.2 x h
    · exact .inr (unm x h)
    · exact hG' x h

omit [Host] in
/-- Memory a call may change at the entry (`RtMem`) or a block it may free (`freedB`) is the outer
memory's or was not data memory. -/
theorem rtMem_out {x : BitVec 64} (h : RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) :
    Out σ0 S m0 T sc a x ∨ Unm m0 x := by
  rcases h with (h | h | h) | h
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr (.inr (.inr (line_blocks h))))
  · exact .inl (.inr (.inr (.inl h)))

/-- **A runtime call's effect after a dispatch** (`rt_callEff` over `RtAtM`): the call's footprint
(`RtFoot`) the outer memory's or not data memory at the entry, the runtime after it at `σ'`; `G`
in the leaf's ranges `clim`, and what of it the runtime owns after the call memory a call may change
along the dispatch. -/
theorem rt_callEffM (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} {st1 st2 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hr : rspOf st1.data = g 24 - 8#64) {σ σ' : RtState}
    (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ st1.data)
    {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G st1.data st2.data)
    {clim : List (Nat × Nat × Nat)} (hG : ∀ x, G x → InLim (A.envAt k g st.data) clim x)
    (hG' : ∀ x, G x → σ'.own x → RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x)
    (hap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬RtFoot σ Sr st1.data (b + BitVec.ofNat 64 i))
    {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) (Out σ0 S m0 T sc a) m0 B g' p clim (RtFoot σ Sr st1.data) st1.data st2.data ∧
      RtAtM rt σ0 m0 T sc.lines (freedB a) σ' st2.data := by
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have unm : ∀ x, (st1.data.dmem.get? x).isNone → Unm m0 x := fun x h => by
    unfold Unm
    cases h0 : m0.dmem.get? x
    · rfl
    · have := hk1 x (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  obtain ⟨hsv, hinv, hla, hso, hown, hgot⟩ := hpost
  refine ⟨⟨fun x hx => hso x fun h => hx ?_, fun x h => ?_, hap, hsv.2, hsv.1⟩,
    hinv, ⟨hla, hgot⟩, fun x h => ?_⟩
  · rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inl (hG x h)
    · exact .inr (.inl (.inr (.inr h)))
  · rcases h with h | h | h
    · exact rtMem_out (hrt.2.2 x h)
    · exact .inl (callee_out hpre hSr hA.p.1.loc hr h)
    · exact .inr (unm x h)
  · rcases hown x h with h' | h' | h'
    · exact hrt.2.2 x h'
    · exact .inl (.inr (.inl (unm x h')))
    · exact hG' x h' h

omit [Host] in
/-- The GOT slots' label regions: the `j`th at region `2 + j`. -/
theorem labs_lookup : ∀ j (h : j < gots.length), (labs ++ constLabs 10).lookup (gotLabel gots[j]) = some (2 + j) := by
  decide

/-- **A standard cut's base regions** (the frame, the `Leaves`, the GOT slots, the local area, the
return slot, the constants), none born but the local area and the return slot: their bytes were
data memory at the entry and none of the runtime's. -/
theorem Std.old (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} (hAs : Std A)
    (hborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 24 ≤ r) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st)
    {r : Nat} (hr : r < 24) {b : BitVec 64} {n : Nat}
    (hb : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 i) := by
  have hs := pre_stack hpre
  have hS0 := hs.1
  have hS1 := hs.2.1
  obtain ⟨hl64, hl1, hl2⟩ := hA.p.1.loc
  have e := hAs.region g hr
  rw [show A.regions g = (A.envAt k g st.data).regions from rfl, hb] at e
  /- the local area and the return slot: the stack -/
  have stk : b.toNat + n ≤ (rspOf m0).toNat - 48 → (rspOf m0).toNat - S ≤ b.toNat → b.toNat + n ≤ 2 ^ 64 →
      (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 i) := fun h1 h2 h3 => by
    have hx : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ (by omega)
    refine ⟨by simpa using stack_mapped hs (b := b + BitVec.ofNat 64 i) (n := 1) (by omega) (by omega) 0 (by omega),
      fun h => (pre_rt hpre).2.2.2.1 _ ((scratchRet_iff hs).mpr ⟨by omega, by omega⟩) h⟩
  have own : r ≠ 8 → r ≠ 9 → ¬σ0.own (b + BitVec.ofNat 64 i) := fun h8 h9 h =>
    hA.outer r b n hb (fun hr' => by rcases hborn r hr' with h' | h' | h' <;> omega) i hi (.inl h)
  have hfx := hA.fixed
  have hbase : (A.envAt k g st.data).base r = b := by unfold Env.base; rw [hb]; rfl
  rcases (show r = 0 ∨ r = 1 ∨ r = 8 ∨ r = 9 ∨ (2 ≤ r ∧ r < 8) ∨ 10 ≤ r by omega) with
    rfl | rfl | rfl | rfl | ⟨h2, h8⟩ | h10
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.trans (by rfl : _ = some (g 17, 56))))
    have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := by rw [← hfx.base]; exact (BitVec.add_sub_cancel _ _).symm
    have h48 := rsp_sub_toNat hs (n := 48) (by omega)
    have hx : (g 17 + BitVec.ofNat 64 i).toNat = (g 17).toNat + i := toNat_add_ofNat _ _ (by rw [h17, h48]; omega)
    exact ⟨(frame_ok hpre (by omega) (by rw [hx, h17, h48]; omega) (by rw [hx, h17, h48]; omega)).1,
      own (by omega) (by omega)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.trans (by rfl : _ = some (g 4, 288))))
    exact ⟨by rw [show g 4 = reg m0 .rsi from hfx.regs .rsi]; exact leaves_mapped hpre i hi, own (by omega) (by omega)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.trans (by rfl : _ = some (g 24, 3072))))
    exact stk (by omega) (by omega) (by omega)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.trans (by rfl : _ = some (g 25, 8))))
    have h8 : (g 25).toNat = (g 24).toNat - 8 := by rw [hA.p.1.ret, toNat_sub_ofNat (by omega)]
    exact stk (by omega) (by omega) (by omega)
  · refine ⟨?_, own (by omega) (by omega)⟩
    obtain ⟨j, rfl⟩ : ∃ j, r = 2 + j := ⟨r - 2, by omega⟩
    have hj6 : j < 6 := by omega
    have hj : j < gots.length := by simp [gots]; omega
    have hl := hA.m.labels (gotLabel gots[j]) (2 + j) (by
      rw [show A.S.labels = A.labels from rfl, hAs.labels, labs_lookup j hj])
    rw [hbase] at hl
    have hn : n = 8 := by
      have e' := e.trans (by rw [List.getElem?_append_left (by simp [baseRs]; omega)] :
        _ = ((baseRs[2 + j]?).map fun p => (g p.1, p.2)))
      interval_cases j <;> exact ((by simpa [baseRs] using e'.symm : _ = b ∧ 8 = n).2).symm
    subst hn
    rw [hl]
    exact (got_facts hpre).1.mapped (List.getElem_mem _) i hi
  · refine ⟨?_, own (by omega) (by omega)⟩
    have hj : r - 10 < consts.length := by rw [consts_length]; omega
    have hcb := hAs.const_base rfl hA.m (r - 10) hj
    rw [show 10 + (r - 10) = r by omega, hbase] at hcb
    have hn : n = consts[r - 10].2 := by
      rw [List.getElem?_append_right (by simp [baseRs]; omega)] at e
      simp only [baseRs, List.length_cons, List.length_nil, constRs, List.getElem?_mapIdx,
        List.getElem?_eq_getElem hj, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at e
      exact e.2
    subst hn
    rw [hcb]
    exact (consts_ok hpre _ (List.getElem_mem _)).mapped i hi


/-! ## The pool across a leaf or a call -/

/-- The pool's bytes, the workers' array, the statics a dispatch reads, the dispatcher's `WORKER_ID`
cell and the workers' scratch cells: what `PoolReady` reads. -/
def PoolFoot [Kraken.Labels] (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (q : BitVec 64) : Prop :=
  InRange pool poolBytes q ∨ InRange wp (workerBytes * T) q ∨ ProverX64V3Clmul.Runtime.Statics q ∨
    InRange cell 8 q ∨ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q

omit [Host] in
/-- **The pool ready across a change of memory** that keeps data memory and its bytes
(`PoolFoot`), the runtime's state now `σ'`: the scratches' lines still live, their cells still
none of the runtime's. -/
theorem PoolReady.keep [Kraken.Labels] {σ σ' : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {d d' : DataMem} (h : PoolReady σ T pool wp cell sc d) (hk : Kept d d')
    {R : BitVec 64 → Prop} (hs : SameOutside d d' R) (hR : ∀ q, R q → ¬PoolFoot T pool wp cell sc q)
    (hl : ∀ i < T, 0 < (sc.lines i).2 → lineBlock (sc.lines i) ∈ σ'.live)
    (ho : ∀ i < T, ∀ p, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes p → σ'.own p → σ.own p) :
    PoolReady σ' T pool wp cell sc d' := by
  obtain ⟨htop, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, ⟨w0, hw⟩, htls⟩ := h
  have ag : ∀ q, PoolFoot T pool wp cell sc q → d'.get? q = d.get? q := fun q hq => hs q fun hr => hR q hr hq
  have hP : ∀ {o n v : Nat}, o + n ≤ poolBytes → WordAt d (pool + BitVec.ofNat 64 o) n v →
      WordAt d' (pool + BitVec.ofNat 64 o) n v := fun hon hw =>
    ProverX64V3Clmul.Runtime.wordAt_pool (X := fun _ => False)
      (fun i hi _ => ag _ (.inl (ProverAsm.Commit.X64.inRange_add _ hi))) hon (fun _ _ h => h) hw
  have hS : ∀ {a : BitVec 64} {n v : Nat}, (∀ i < n, ProverX64V3Clmul.Runtime.Statics (a + BitVec.ofNat 64 i)) →
      WordAt d a n v → WordAt d' a n v := fun ha hw => hw.of_agree fun i hi => ag _ (.inr (.inr (.inl (ha i hi))))
  refine ⟨ProverX64V3Clmul.Runtime.TopologyAt.of_agree htop fun i hi => ag _ (.inr (.inr (.inl
      (.inl (ProverAsm.Commit.X64.inRange_add _ hi))))), ⟨hS (fun i hi => .inr (.inl (ProverAsm.Commit.X64.inRange_add _
      (by unfold ProverX64V3Clmul.Runtime.poolStaticBytes; omega)))) h1, hS (fun i hi => .inr (.inl (by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverX64V3Clmul.Runtime.add_off]
        exact ProverAsm.Commit.X64.inRange_add _ (by unfold ProverX64V3Clmul.Runtime.poolStaticBytes; omega)))) h2,
      fun i hi => hk _ (h3 i hi), h4, hP (by decide) h5, hP (by decide) h6, hP (by decide) h7,
      hP (by decide) h8, hP (by decide) h9, fun i hi => hk _ (h10 i hi), h11,
      fun q hq => hk _ (h12 q ((ProverX64V3Clmul.Runtime.poolMem_congr (fun q hq => ag _ (.inr (.inl hq))) q).mp hq)),
      ProverX64V3Clmul.Runtime.NoPanic.of_agree h13 fun i hi => ag _ (.inr (.inr (.inl
        (.inr (.inr (ProverAsm.Commit.X64.inRange_add _ hi))))))⟩,
    ⟨w0, hw.of_agree fun i hi => ag _ (.inr (.inr (.inr (.inl (ProverAsm.Commit.X64.inRange_add _ hi)))))⟩,
    fun i hi => ⟨(htls i hi).1.of_sameOutside hk hs fun j hj _ hr => hR _ hr
        (.inr (.inr (.inr (.inr ⟨i, hi, ProverAsm.Commit.X64.inRange_add _ hj⟩)))), hl i hi,
      (htls i hi).2.2.1, fun p hp hown => (htls i hi).2.2.2 p hp (ho i hi p hp hown)⟩⟩


/-- No byte of the stack is one `PoolReady` reads. -/
theorem PoolFoot.not_stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {q : BitVec 64} (hsr : scratchRet m0 S q) (hf : PoolFoot T pool wp cell sc q) : False := by
  have hst := pre_stack hpre
  have := hst.1
  have := hst.2.1
  have hsa := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcells := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hstk : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap; rw [rsp_sub_toNat hst le_rfl]; omega
  have sh : DispatchReads pool wp T cell m0.dmem q → False := fun hd => (hsa.2.2.2 q hd).1 hsr
  rcases hf with h | h | (h | h | h) | h | ⟨i, hi, h⟩
  · exact sh (.inl (.inl h))
  · exact sh (.inl (.inr (.inl h)))
  · exact sh (.inr (.inl h))
  · exact sh (.inr (.inr (.inl h)))
  · exact sh (.inr (.inr (.inr (.inr h))))
  · exact sh (.inr (.inr (.inr (.inl h))))
  · have ho := hcells _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩)
    exact ProverAsm.Commit.X64.not_inRange_of_apart' ho.2 ho.1 hstk h hsr

omit [Host] in
/-- A byte `PoolReady` reads (`PoolFoot`): one a dispatch reads, or a worker's scratch cell. -/
theorem PoolFoot.reads [Kraken.Labels] {pool wp cell : BitVec 64} {d : DataMem} {q : BitVec 64}
    (h : PoolFoot T pool wp cell sc q) :
    DispatchReads pool wp T cell d q ∨ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q := by
  rcases h with h | h | (h | h | h) | h | h
  · exact .inl (.inl (.inl h))
  · exact .inl (.inl (.inr (.inl h)))
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr (.inr h))))
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · exact .inr h

omit [Host] in
/-- **`PoolReady`'s bytes are data memory.** -/
theorem poolFoot_mapped [Kraken.Labels] {σ : RtState} {pool wp cell : BitVec 64} {d : DataMem}
    (h : PoolReady σ T pool wp cell sc d) {q : BitVec 64} (hq : PoolFoot T pool wp cell sc q) :
    (d.get? q).isSome := by
  obtain ⟨⟨_, _, ht0, ht8, ht16, -⟩, ⟨h1, h2, h3, -, -, -, -, -, -, h10, -, -, h13⟩, ⟨_, hw⟩, htls⟩ := h
  have of : ∀ {b : BitVec 64} {n : Nat}, Mapped d b n → InRange b n q → (d.get? q).isSome := fun hm hr => by
    have := hm _ hr
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  rcases hq with hq | hq | (hq | hq | hq) | hq | ⟨i, hi, hq⟩
  · exact of h3 hq
  · exact of h10 hq
  · exact of (Mapped.append (Mapped.append ht0.1 ht8.1) ht16.1 : Mapped d _ (8 + 8 + 4)) hq
  · exact of (Mapped.append h1.1 h2.1 : Mapped d _ (8 + 4)) hq
  · exact of h13.1 hq
  · exact of hw.1 hq
  · exact of (htls i hi).1.2.2.2.2.2.2.2.2 hq

/-- **A runtime call's footprint misses `PoolReady`'s bytes**: the call entered at `d1` from the
local area's base (RSP `l - 8`, `Sr` bytes of stack), the runtime at `σ` (`RtAtM`) and the pool
ready there with the scratches holding any lines; the runtime's bytes, the callee's stack and
unmapped bytes (`RtFoot`). -/
theorem foot_not_pool (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {d1 : MachineData} (hd : rspOf d1 = l - 8#64)
    {σ : RtState} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1) {lines : Nat → BitVec 64 × Nat}
    (hp : PoolReady σ T pool wp cell { sc with lines := lines } d1.dmem) {q : BitVec 64}
    (hq : PoolFoot T pool wp cell sc q) : ¬RtFoot σ Sr d1 q := by
  rintro (ho | hs | hn)
  · rcases PoolFoot.reads (d := m0.dmem) hq with hD | ⟨i, hi, hc⟩
    · obtain ⟨-, hno, -, hnr⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 q hD
      rcases hrt.2.2 q ho with (h | h | ⟨i, hi, h⟩) | ⟨b, hb, h⟩
      · exact hno h
      · have := poolFoot_mapped hpre.2.2.2.1 hq
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
      · exact hnr ⟨lineBlock (sc.lines i), List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩), h⟩
      · exact hnr ⟨b, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (freed_mem hb))))), h⟩
    · exact (hp.2.2.2 i hi).2.2.2 q hc ho
  · exact PoolFoot.not_stack hpre (callee_stack hpre hSr hl hd
      (show scratchRet d1 Sr q from Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _))).1 hq
  · have := poolFoot_mapped hp hq
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this

/-- **The runtime across writes to the stack**, its memory what a call may change at the entry
(`RtAtM`): an entry line's byte is off the stack. -/
theorem rtAtM_stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {d d' : MachineData} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hR : ∀ x, R x → scratchRet m0 S x) :
    RtAtM rt σ0 m0 T sc.lines (freedB a) σ d' :=
  hrt.frame hs hk (fun x hx ho => rtMemT_not_stack hpre (hrt.2.2 x ho) (hR x hx))
    fun l hl i hi h => (pre_rt hpre).2.2.2.2.2 l hl i hi (hR _ h)

/-- **The pool ready across writes to the stack**, the scratches holding any lines (a dispatch
changes them). -/
theorem PoolReady.stackL (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d d' : DataMem}
    (h : PoolReady σ T pool wp cell { sc with lines := lines } d) (hk : Kept d d') {R : BitVec 64 → Prop}
    (hs : SameOutside d d' R) (hR : ∀ x, R x → scratchRet m0 S x) :
    PoolReady σ T pool wp cell { sc with lines := lines } d' :=
  PoolReady.keep h hk hs (fun q hr hf => PoolFoot.not_stack hpre (hR q hr) hf)
    (fun i hi h0 => (h.2.2.2 i hi).2.1 h0) fun _ _ _ _ h => h

/-- **The pool ready across writes to the stack.** -/
theorem PoolReady.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {σ : RtState} {d d' : DataMem}
    (h : PoolReady σ T pool wp cell sc d) (hk : Kept d d') {R : BitVec 64 → Prop}
    (hs : SameOutside d d' R) (hR : ∀ x, R x → scratchRet m0 S x) : PoolReady σ T pool wp cell sc d' :=
  PoolReady.stackL hpre (lines := sc.lines) h hk hs hR

omit [Host] in
/-- Each of the scratches' `lines` is memory the call may change: the runtime's at the entry, not
data memory then, an entry line's or a byte of the blocks the call may free (`taken`). -/
def LinesIn (σ0 : RtState) (m0 : MachineData) (T : Nat) (sc : Scratches) (taken : List (BitVec 64 × Nat))
    (lines : Nat → BitVec 64 × Nat) : Prop :=
  ∀ i < T, ∀ p, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p →
    σ0.own p ∨ Unm m0 p ∨ InRegions (sc.blocks T) p ∨ InRegions taken p

omit [Host] in
/-- **The pool ready now**, the scratches holding some `lines` (a dispatch changes them, `RtStep`),
each line memory the call may change (`LinesIn`). -/
def PoolNow [Kraken.Labels] (σ0 : RtState) (m0 : MachineData) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (taken : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  ∃ lines : Nat → BitVec 64 × Nat, PoolReady σ T pool wp cell { sc with lines := lines } d ∧
    LinesIn σ0 m0 T sc taken lines

omit [Host] in
/-- The pool ready with the entry's lines. -/
theorem PoolNow.of_ready [Kraken.Labels] {σ0 : RtState} {m0 : MachineData} {σ : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {taken : List (BitVec 64 × Nat)} {d : DataMem} (h : PoolReady σ T pool wp cell sc d) :
    PoolNow σ0 m0 σ T pool wp cell sc taken d :=
  ⟨sc.lines, h, fun i hi _ hp => .inr (.inr (.inl ⟨lineBlock (sc.lines i),
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hp⟩))⟩

/-- **The pool ready now across writes to the stack.** -/
theorem PoolNow.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {taken : List (BitVec 64 × Nat)} {σ : RtState} {d d' : DataMem} (h : PoolNow σ0 m0 σ T pool wp cell sc taken d)
    (hk : Kept d d')
    {R : BitVec 64 → Prop} (hs : SameOutside d d' R) (hR : ∀ x, R x → scratchRet m0 S x) :
    PoolNow σ0 m0 σ T pool wp cell sc taken d' :=
  let ⟨lines, hr, hl⟩ := h
  ⟨lines, PoolReady.stackL hpre hr hk hs hR, hl⟩

/-- **The pool ready now across a runtime call** (`RtPost`, the runtime from `σ` to `σ'`, the caller
giving it `G`) entered at `d1` from the local area's base (RSP `l - 8`, `Sr` bytes of stack), the
runtime at `σ` (`RtAtM`): the call keeps the live blocks of `F` (`hkl`), the scratches' lines among
them (`hFl`); `G` misses `PoolReady`'s bytes (`hGp`); the call's other footprint misses them by
`foot_not_pool`, and a scratch cell's byte the runtime owns after it was its before. -/
theorem PoolNow.rtCall (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {d1 d2 : MachineData} (hd : rspOf d1 = l - 8#64)
    {σ σ' : RtState} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1)
    (h : PoolNow σ0 m0 σ T pool wp cell sc (freedB a) d1.dmem)
    {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G d1 d2) {F : BitVec 64 × Nat → Prop}
    (hkl : ∀ b ∈ σ.live, F b → b ∈ σ'.live)
    (hFl : ∀ lines, PoolReady σ T pool wp cell { sc with lines := lines } d1.dmem → ∀ i < T,
      0 < (lines i).2 → F (lineBlock (lines i)))
    (hGp : ∀ x, G x → ¬PoolFoot T pool wp cell sc x) :
    PoolNow σ0 m0 σ' T pool wp cell sc (freedB a) d2.dmem := by
  obtain ⟨hsv, -, -, hso, hown, -⟩ := hpost
  obtain ⟨lines, hpr, hli⟩ := h
  refine ⟨lines, PoolReady.keep hpr hsv.2 hso (fun q hx hf => ?_)
    (fun i hi h0 => hkl _ ((hpr.2.2.2 i hi).2.1 h0) (hFl lines hpr i hi h0)) (fun i hi p hp ho => ?_), hli⟩
  · rcases hx with hx | hx | hx | hx
    · exact foot_not_pool hpre hSr hl hd hrt hpr hf (.inl hx)
    · exact foot_not_pool hpre hSr hl hd hrt hpr hf (.inr (.inl hx))
    · exact hGp q hx hf
    · exact foot_not_pool hpre hSr hl hd hrt hpr hf (.inr (.inr hx))
  · rcases hown p ho with h | h | h
    · exact h
    · have := poolFoot_mapped hpr (q := p) (.inr (.inr (.inr (.inr ⟨i, hi, hp⟩))))
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · exact absurd (.inr (.inr (.inr (.inr ⟨i, hi, hp⟩)))) (hGp p h)

/-! ## The pool between a publication and the join -/

omit [Host] in
/-- **The pool between a dispatch's publication and its join** (from the publication to the join's
end): ready in some `d0` but for the scratches (`TopologyAt`, `PoolAt`, the dispatcher's
`WORKER_ID`), memory since kept mapped, and the `Pool`'s bytes but at the publication's and the
join's offsets (`PubOff`, `JoinOff`), the workers' array, the statics and the `WORKER_ID` cell as in
`d0`; the scratches holding some `lines` now (`TlsScratch`, `LinesIn`). `drain` and the wake loop
keep it; the join's release of the locks makes it `PoolNow` (`PoolMid.join`, by `PoolAt.of_join`). -/
def PoolMid [Kraken.Labels] (σ0 : RtState) (m0 : MachineData) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (taken : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  ∃ d0, (TopologyAt T d0 ∧ PoolAt pool wp T d0 ∧ ∃ w0, WordAt d0 cell 8 w0) ∧ Kept d0 d ∧
    (∀ i < poolBytes, ¬ProverX64V3Clmul.Runtime.PubOff i → ¬ProverX64V3Clmul.Runtime.JoinOff i →
      d.get? (pool + BitVec.ofNat 64 i) = d0.get? (pool + BitVec.ofNat 64 i)) ∧
    (∀ q, InRange wp (workerBytes * T) q ∨ ProverX64V3Clmul.Runtime.Statics q ∨ InRange cell 8 q →
      d.get? q = d0.get? q) ∧
    ∃ lines : Nat → BitVec 64 × Nat, TlsScratch σ T sc.tbs sc.off lines d ∧ LinesIn σ0 m0 T sc taken lines

omit [Host] in
/-- The pool ready now is between a publication and the join. -/
theorem PoolMid.of_now [Kraken.Labels] {σ0 : RtState} {m0 : MachineData} {σ : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {taken : List (BitVec 64 × Nat)} {d : DataMem} (h : PoolNow σ0 m0 σ T pool wp cell sc taken d) :
    PoolMid σ0 m0 σ T pool wp cell sc taken d :=
  let ⟨lines, ⟨htop, hpa, hw, hts⟩, hl⟩ := h
  ⟨d, ⟨htop, hpa, hw⟩, fun _ h => h, fun _ _ _ _ => rfl, fun _ _ => rfl, lines, hts, hl⟩

omit [Host] in
/-- **The join**: with both locks' futex words and the panic payload back to `0`, the pool is ready
now. -/
theorem PoolMid.join [Kraken.Labels] {σ0 : RtState} {m0 : MachineData} {σ : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {taken : List (BitVec 64 × Nat)} {d : DataMem} (h : PoolMid σ0 m0 σ T pool wp cell sc taken d)
    (hl : WordAt d (pool + BitVec.ofNat 64 poolDispatchLock) 4 0)
    (hpl : WordAt d (pool + BitVec.ofNat 64 poolPanicLock) 4 0)
    (hpay : WordAt d (pool + BitVec.ofNat 64 poolPanicPayload) 8 0) :
    PoolNow σ0 m0 σ T pool wp cell sc taken d :=
  let ⟨_, ⟨htop, hpa, w0, hw⟩, hk, hag, hst, lines, hts, hli⟩ := h
  ⟨lines, ⟨ProverX64V3Clmul.Runtime.TopologyAt.of_agree htop fun _ hi =>
      hst _ (.inr (.inl (.inl (ProverAsm.Commit.X64.inRange_add _ hi)))),
    ProverX64V3Clmul.Runtime.PoolAt.of_join hpa hk hag (fun q hq => hst q (.inl hq))
      (fun q hq => hst q (.inr (.inl hq))) hl hpl hpay,
    ⟨w0, hw.of_agree fun _ hi => hst _ (.inr (.inr (ProverAsm.Commit.X64.inRange_add _ hi)))⟩, hts⟩, hli⟩

/-- **The pool between a publication and the join across writes to the stack.** -/
theorem PoolMid.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {taken : List (BitVec 64 × Nat)} {σ : RtState} {d d' : DataMem} (h : PoolMid σ0 m0 σ T pool wp cell sc taken d)
    (hk : Kept d d')
    {R : BitVec 64 → Prop} (hs : SameOutside d d' R) (hR : ∀ x, R x → scratchRet m0 S x) :
    PoolMid σ0 m0 σ T pool wp cell sc taken d' := by
  obtain ⟨d0, h0, hk0, hag, hst, lines, hts, hli⟩ := h
  have ag : ∀ q, PoolFoot T pool wp cell sc q → d'.get? q = d.get? q := fun q hq =>
    hs q fun hr => PoolFoot.not_stack hpre (hR q hr) hq
  refine ⟨d0, h0, hk0.trans hk, fun i hi h1 h2 => ?_, fun q hq => ?_, lines, fun i hi => ?_, hli⟩
  · rw [ag _ (.inl (ProverAsm.Commit.X64.inRange_add _ hi))]
    exact hag i hi h1 h2
  · rw [← hst q hq]
    exact ag q (hq.elim (fun h => .inr (.inl h)) fun h => h.elim (fun h => .inr (.inr (.inl h)))
      fun h => .inr (.inr (.inr (.inl h))))
  · exact ⟨(hts i hi).1.of_sameOutside hk hs fun j hj _ hr => PoolFoot.not_stack hpre (hR _ hr)
        (.inr (.inr (.inr (.inr ⟨i, hi, ProverAsm.Commit.X64.inRange_add _ hj⟩)))),
      (hts i hi).2.1, (hts i hi).2.2.1, (hts i hi).2.2.2⟩

omit [Host] in
/-- **The pool between a publication and the join across a step** that keeps data memory, the
`Pool`'s bytes but at the publication's and the join's offsets, the workers' array, the statics and
the `WORKER_ID` cell, to the runtime at `σ'` with the scratches holding `lines'` (a dispatch's
`RtStep`). -/
theorem PoolMid.step [Kraken.Labels] {σ0 : RtState} {m0 : MachineData} {σ σ' : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {taken : List (BitVec 64 × Nat)} {d d' : DataMem} (h : PoolMid σ0 m0 σ T pool wp cell sc taken d)
    (hk : Kept d d')
    (hag : ∀ i < poolBytes, ¬ProverX64V3Clmul.Runtime.PubOff i → ¬ProverX64V3Clmul.Runtime.JoinOff i →
      d'.get? (pool + BitVec.ofNat 64 i) = d.get? (pool + BitVec.ofNat 64 i))
    (hst : ∀ q, InRange wp (workerBytes * T) q ∨ ProverX64V3Clmul.Runtime.Statics q ∨ InRange cell 8 q →
      d'.get? q = d.get? q)
    {lines' : Nat → BitVec 64 × Nat} (hts : TlsScratch σ' T sc.tbs sc.off lines' d')
    (hli : LinesIn σ0 m0 T sc taken lines') : PoolMid σ0 m0 σ' T pool wp cell sc taken d' :=
  let ⟨d0, h0, hk0, hag0, hst0, _⟩ := h
  ⟨d0, h0, hk0.trans hk, fun i hi h1 h2 => (hag i hi h1 h2).trans (hag0 i hi h1 h2),
    fun q hq => (hst q hq).trans (hst0 q hq), lines', hts, hli⟩

/-! ## The runtime across a dispatch -/

omit [Host] in
/-- The runtime's state for a callee that may call the runtime or dispatch (`next_site`,
`next_inline`). -/
theorem RtAtM.rtAt [Kraken.Labels] {σ0 σ : RtState} {m0 d : MachineData} {T : Nat}
    {lines : Nat → BitVec 64 × Nat} {taken : List (BitVec 64 × Nat)} (h : RtAtM rt σ0 m0 T lines taken σ d) :
    ProverAsm.Runtime.RtAt rt σ d.dmem :=
  ⟨h.1, h.2.1⟩

omit [Host] in
/-- **Memory a call may change now is memory it could change at the entry** or a byte of the
blocks the call may free (`taken`): the runtime now at `σ` (`RtAtM`), the scratches now holding
`lines` (`LinesIn`), memory since kept mapped. -/
theorem RtMem.entry [Kraken.Labels] {taken : List (BitVec 64 × Nat)} {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : RtAtM rt σ0 m0 T sc.lines taken σ d) (hli : LinesIn σ0 m0 T sc taken lines) (hk : Kept m0.dmem d.dmem)
    {p : BitVec 64} (h : RtMem σ T lines d.dmem p) : RtMem σ0 T sc.lines m0.dmem p ∨ InRegions taken p := by
  rcases h with h | h | ⟨i, hi, h⟩
  · exact hrt.2.2 p h
  · refine .inl (.inr (.inl ?_))
    cases h0 : m0.dmem.get? p
    · rfl
    · have := hk p (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · rcases hli i hi p h with h | h | ⟨r, hr, h⟩ | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
      exact .inl (.inr (.inr ⟨j, List.mem_range.mp hj, h⟩))
    · exact .inr h

omit [Host] in
/-- **The runtime after a dispatch** (`RtStep`) from the runtime at `σ` (`RtAtM`), the scratches
holding `lines` (`LinesIn`) and memory kept mapped since the entry: the runtime at `σ'` as `RtAtM`,
the scratches holding `lines'` (`TlsScratch`, `LinesIn`). -/
theorem RtStep.entry [Kraken.Labels] {taken : List (BitVec 64 × Nat)} {σ σ' : RtState}
    {lines lines' : Nat → BitVec 64 × Nat}
    {d d' : MachineData} (hrt : RtAtM rt σ0 m0 T sc.lines taken σ d) (hli : LinesIn σ0 m0 T sc taken lines)
    (hk : Kept m0.dmem d.dmem) (hs : RtStep rt T sc.tbs sc.off σ lines σ' lines' d d') :
    RtAtM rt σ0 m0 T sc.lines taken σ' d' ∧ TlsScratch σ' T sc.tbs sc.off lines' d'.dmem ∧
      LinesIn σ0 m0 T sc taken lines' :=
  ⟨⟨hs.1.1, hs.1.2, fun p hp => RtMem.entry hrt hli hk (hs.2.2.2.2.1 p hp)⟩, hs.2.1,
    fun i hi p hp => (RtMem.entry hrt hli hk (hs.2.2.1 i hi p hp)).elim
      (fun h => h.imp_right (Or.imp_right fun ⟨j, hj, h⟩ =>
        .inl ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, h⟩))
      fun h => .inr (.inr (.inr h))⟩

end

end

end ProverAsm.Bus.X64.Products
