module

public import ProverAsm.Bus.X64.Sort.HeapK.Code
public import ProverAsm.Bus.X64.Sort.Move
public import ProverAsm.Model.Sort.Heap

/-!
# `heapsort`: the facts its cuts carry, and its leaves

Over the slice `v` (RDI at the entry) of the `len ≥ 1` elements `xs`, `H = heapsort le xs` (`Model.Sort.Heap`): at
every cut the slice holds a list `L` of `len` elements (`Base`) from which the turns left make `H` (`outer le len L c =
H`, `Ends`).

- `PTop`: before the turns `c - 1` down to `0`, `1 ≤ c ≤ len + len / 2`;
- `PSw`, `PSw0`: the turn `i < len`, before its swap of the elements `0` and `i`;
- `PSf`, `PSf2`, `PC7`: the turn `i`, in its sift of the first `n = min i len` elements at `node` (`Sift`).

`to_cut`: a leaf at a cut whose regions beyond the frame are elements (`ElemRegs`). `exit_done`: a return with the
slice holding `H`. `swap_leaf`, `swap0_leaf`: the swaps' memory.
-/

namespace ProverAsm.Bus.X64.Sort.HeapK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub and15_toNat)

set_option Elab.async false

@[expose] public section

/-! ## Words -/

theorem toNat_ofNat_of {a : Nat} (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ofNat_sub_ofNat {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  rw [sub_eq_iff_eq_add, ← BitVec.ofNat_add, Nat.sub_add_cancel h]

theorem ofNat_eq_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [toNat_ofNat_of ha, toNat_ofNat_of hb] at this
  · rintro rfl; rfl

theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply, low, ext]

/-! ## The conditions -/

section
variable [Kraken.Labels] {E : Env}

theorem ev_zeroC (x : Sym) : (zeroC x).eval E = (x.eval E == 0#64) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (x.eval E) (x.eval E)) (BitVec.ofNat 64 0) = _
  rw [Coarsen.and64, Coarsen.eq64]

theorem ev_geC (x y : Sym) : (geC x y).eval E = !decide ((x.eval E).toNat < (y.eval E).toNat) := by
  show (!CmpOp.apply .ult .W64 (x.eval E) (y.eval E)) = _
  rw [Coarsen.ult64]

theorem ev_minS (x : Sym) :
    (minS x).eval E = if (E.vars 4).toNat < (x.eval E).toNat then E.vars 4 else x.eval E := by
  show (if CmpOp.apply .ult .W64 (E.vars 4) (x.eval E) then _ else _) = _
  rw [Coarsen.ult64]; simp only [decide_eq_true_eq]; rfl

theorem ev_kidS (x : Sym) : (kidS x).eval E = x.eval E * BitVec.ofNat 64 2 + BitVec.ofNat 64 1 := by
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (x.eval E) (BitVec.ofNat 64 2)) (BitVec.ofNat 64 1) = _
  rw [Coarsen.add64, mul64]

theorem ev_iT : iT.eval E = E.vars 18 - BitVec.ofNat 64 1 := Coarsen.sub64 _ _

theorem ev_nodeT : nodeT.eval E = E.vars 18 - BitVec.ofNat 64 1 - E.vars 4 := by
  show BinOp.apply .sub .W64 (iT.eval E) (E.vars 4) = _
  rw [Coarsen.sub64, ev_iT]

/-- A value `a < 2^64` with `x = a`: `zeroC x` is `a = 0`. -/
theorem zeroC_of {x : Sym} {a : Nat} (ha : a < 2 ^ 64) (hx : x.eval E = BitVec.ofNat 64 a) :
    (zeroC x).eval E = decide (a = 0) := by
  rw [ev_zeroC, hx]
  by_cases h : a = 0
  · subst h; rfl
  · rw [decide_eq_false h]
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact fun he => h ((ofNat_eq_ofNat ha (by decide)).1 he)

/-- `geC x y` for values `a`, `b` below `2^64`: `b ≤ a`. -/
theorem geC_of {x y : Sym} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hx : x.eval E = BitVec.ofNat 64 a)
    (hy : y.eval E = BitVec.ofNat 64 b) : (geC x y).eval E = decide (b ≤ a) := by
  rw [ev_geC, hx, hy, toNat_ofNat_of ha, toNat_ofNat_of hb]
  by_cases h : b ≤ a
  · simp [h, Nat.not_lt.2 h]
  · simp [h, Nat.lt_of_not_le h]

/-- `minS x` for `x = i`, the length `len`: `min i len`. -/
theorem minS_of {x : Sym} {i len : Nat} (hi : i < 2 ^ 64) (hl : len < 2 ^ 64) (h4 : E.vars 4 = BitVec.ofNat 64 len)
    (hx : x.eval E = BitVec.ofNat 64 i) : (minS x).eval E = BitVec.ofNat 64 (min i len) := by
  rw [ev_minS, h4, hx, toNat_ofNat_of hi, toNat_ofNat_of hl]
  by_cases h : len < i
  · rw [ite_eq_left h, Nat.min_eq_right (by omega)]
  · rw [ite_eq_right h, Nat.min_eq_left (by omega)]

theorem kidS_of {x : Sym} {a : Nat} (hx : x.eval E = BitVec.ofNat 64 a) :
    (kidS x).eval E = BitVec.ofNat 64 (2 * a + 1) := by
  rw [ev_kidS, hx, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm]

end

/-! ## The facts -/

section
variable (s : Shape) {α : Type} [Inhabited α] (rt : Runtime) (σ : RtState) (At : DataMem → BitVec 64 → α → Prop)
  (le : α → α → Prop) [DecidableRel le] (xs : List α) (m0 : MachineData)

/-- Element `j`'s address. -/
abbrev ea (j : Nat) : BitVec 64 := reg m0 .rdi + BitVec.ofNat 64 (s.sz * j)

/-- The slice holds `L`, as many elements as `xs`; the runtime's invariant; the direction flag clear. -/
def Base (L : List α) (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ d.dmem ∧ ElemsAt At s.sz d.dmem (reg m0 .rdi) L ∧ L.length = xs.length

/-- The turns `c - 1` down to `0` from `L` make `heapsort`. -/
abbrev Ends (L : List α) (c : Nat) : Prop := outer le xs.length L c = heapsort le xs

/-- The loop's head, `c` turns left (ghost 18). -/
def PTop (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ L c, Base s rt σ At xs m0 L d ∧ 1 ≤ c ∧ c ≤ xs.length + xs.length / 2 ∧ g 18 = BitVec.ofNat 64 c ∧
    Ends le xs L c

/-- The turn `0 < i < len` (ghost 18), before its swap; ghost 19 element `i`'s address. -/
def PSw (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ L i, Base s rt σ At xs m0 L d ∧ 0 < i ∧ i < xs.length ∧ g 18 = BitVec.ofNat 64 i ∧ g 19 = ea s m0 i ∧
    Ends le xs (step le xs.length L i) i

/-- The turn `0`, before its swap. -/
def PSw0 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ L, Base s rt σ At xs m0 L d ∧ g 18 = 0#64 ∧ Ends le xs (step le xs.length L 0) 0

/-- The turn `i` (ghost 18), in its sift of the first `n = min i len` elements (ghost 21) at `node` (ghost 22). -/
def Sift (g : Nat → BitVec 64) (L : List α) (i node : Nat) : Prop :=
  i < xs.length + xs.length / 2 ∧ g 18 = BitVec.ofNat 64 i ∧ g 21 = BitVec.ofNat 64 (min i xs.length) ∧
    g 22 = BitVec.ofNat 64 node ∧ 2 * node + 1 < min i xs.length ∧
    Ends le xs (sift le (min i xs.length) L node) i

/-- `sift_down`'s head: R8 and R10 `2 node + 1` and `2 node`. -/
def PSf (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ L i node, Base s rt σ At xs m0 L d ∧ Sift le xs g L i node ∧ g 23 = BitVec.ofNat 64 (2 * node + 1) ∧
    g 24 = BitVec.ofNat 64 (2 * node)

/-- The node's two children (ghosts 23, 25), at ghosts 27 and 28. -/
def PSf2 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ L i node, Base s rt σ At xs m0 L d ∧ Sift le xs g L i node ∧ g 23 = BitVec.ofNat 64 (2 * node + 1) ∧
    g 25 = BitVec.ofNat 64 (2 * node + 2) ∧ 2 * node + 2 < min i xs.length ∧ g 27 = ea s m0 (2 * node + 1) ∧
    g 28 = ea s m0 (2 * node + 2)

/-- The node (at ghost 27) and the child picked (ghost 26, at ghost 28). -/
def PC7 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ L i node, Base s rt σ At xs m0 L d ∧ Sift le xs g L i node ∧
    g 26 = BitVec.ofNat 64 (pick le (min i xs.length) L node) ∧ g 27 = ea s m0 node ∧
    g 28 = ea s m0 (pick le (min i xs.length) L node)

end

/-! ## Leaves -/

/-- A cut's regions beyond the frame are elements of the slice. -/
def ElemRegs [Kraken.Labels] (s : Shape) {α : Type} (xs : List α) (m0 : MachineData) (c : Cut2) (g : Nat → BitVec 64) : Prop :=
  ∀ r, 1 ≤ r → ∀ b n, (c.regions g)[r]? = some (b, n) → n = s.sz ∧ ∃ j < xs.length, b = ea s m0 j

/-- A leaf's writes: in the frame, or of a region beyond it, at most an element's bytes. -/
def LimOk (s : Shape) (lim : List (Nat × Nat × Nat)) : Prop :=
  ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ s.F ∨ 1 ≤ q.1 ∧ q.2.2 ≤ s.sz

theorem limOk_frW (s : Shape) : LimOk s (frW s) := by
  intro q hq; simp only [frW, List.mem_singleton] at hq; subst hq; exact .inl ⟨rfl, le_rfl⟩

theorem limOk_swW (s : Shape) : LimOk s (swW s) := by
  intro q hq
  simp only [swW, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact .inl ⟨rfl, le_rfl⟩
  · exact .inr ⟨Nat.le_refl 1, le_rfl⟩
  · exact .inr ⟨show 1 ≤ 2 by omega, le_rfl⟩

theorem limOk_sw0W (s : Shape) : LimOk s (sw0W s) := by
  intro q hq
  simp only [sw0W, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact .inl ⟨rfl, le_rfl⟩
  · exact .inr ⟨Nat.le_refl 1, le_rfl⟩

section
variable [Host] {s : Shape} {α : Type} {rt : Runtime} {S : Nat} {σ : RtState}
  {At : DataMem → BitVec 64 → α → Prop} {xs : List α} {m0 : MachineData} {k : Nat}

/-- The precondition: one element or more. -/
abbrev Pre (s : Shape) (rt : Runtime) (S : Nat) (σ : RtState) (At : DataMem → BitVec 64 → α → Prop) (xs : List α)
    (m0 : MachineData) : Prop :=
  SortPre rt S σ At s.sz 1 xs m0

/-- A cut of the function. -/
abbrev AtH (s : Shape) (k S : Nat) (xs : List α) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 s.F (Out S s.F m0) (Hs m0 s.sz xs.length) c P g st

/-- The slice's length bound. -/
theorem len_bound (hpre : Pre s rt S σ At xs m0) : s.sz * xs.length < 2 ^ 63 := hpre.2.2.2.2.2.1

/-- An element's bytes are the slice's. -/
theorem elem_byte (hpre : Pre s rt S σ At xs m0) {j i : Nat} (hj : j < xs.length) (hi : i < s.sz) :
    InRange (reg m0 .rdi) (s.sz * xs.length) (ea s m0 j + BitVec.ofNat 64 i) := by
  have hend := slice_end hpre
  have : s.sz * j + s.sz ≤ s.sz * xs.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  rw [inRange_iff (by omega), addr_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- Two elements' bytes are apart. -/
theorem elem_apart (hpre : Pre s rt S σ At xs m0) {j j' : Nat} (hj : j < xs.length) (hj' : j' < xs.length)
    (hne : j ≠ j') : Apart (ea s m0 j) s.sz (ea s m0 j') s.sz := by
  have hend := slice_end hpre
  have h1 : s.sz * j + s.sz ≤ s.sz * xs.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  have h2 : s.sz * j' + s.sz ≤ s.sz * xs.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj'
  unfold Apart
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : s.sz * j + s.sz ≤ s.sz * j' := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
    exact .inl (by omega)
  · have : s.sz * j' + s.sz ≤ s.sz * j := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
    exact .inr (by omega)

/-- Distinct elements have distinct addresses. -/
theorem ea_inj (hpre : Pre s rt S σ At xs m0) (hsz : 0 < s.sz) {j j' : Nat} (hj : j < xs.length)
    (hj' : j' < xs.length) (h : ea s m0 j = ea s m0 j') : j = j' :=
  Classical.byContradiction fun hne => by
    have := elem_apart hpre hj hj' hne
    unfold Apart at this
    rw [h] at this
    omega

variable {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A leaf's writes**: in the frame's range or the slice. -/
theorem lim_cov (hpre : Pre s rt S σ At xs m0) (hel : ElemRegs s xs m0 c g) (hc0 : c.rs[0]? = some (17, s.F + 8))
    (hd : ∀ q ∈ c.dirty, q = (0, 0, s.F)) {lim : List (Nat × Nat × Nat)} (hl : LimOk s lim) {d : MachineData}
    {a : BitVec 64} (h : InLim (c.envAt k g d) (c.dirty ++ lim) a) :
    (g 17).toNat ≤ a.toNat ∧ a.toNat < (g 17).toNat + s.F ∨ InRange (reg m0 .rdi) (s.sz * xs.length) a := by
  obtain ⟨q, hq, b, n, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, n) := hb
  have fr : q.1 = 0 → q.2.2 ≤ s.F → (g 17).toNat ≤ a.toNat ∧ a.toNat < (g 17).toNat + s.F := fun h0 hF => by
    rw [h0, Cut.regions_get, hc0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    dsimp only at h1 h2
    omega
  rcases List.mem_append.mp hq with hq | hq
  · obtain rfl := hd q hq
    exact .inl (fr rfl le_rfl)
  rcases hl q hq with ⟨h0, hF⟩ | ⟨h1', hsz⟩
  · exact .inl (fr h0 hF)
  · obtain ⟨rfl, j, hj, rfl⟩ := hel q.1 h1' b n hb
    refine .inr ?_
    obtain ⟨i, hi, rfl⟩ := addr_of_range (by omega) (show a.toNat < (ea s m0 j).toNat + s.sz by omega)
    exact elem_byte hpre hj hi

/-- **A leaf at a cut** whose regions beyond the frame are elements, read-only or apart, at its facts. -/
theorem to_cut (hpre : Pre s rt S σ At xs m0) (hS : s.F ≤ S) (hmap : ElemMapped At s.sz) (hsz : 0 < s.sz)
    (hA : AtH s k S xs m0 c P g st) (hc0 : c.rs[0]? = some (17, s.F + 8)) (hel : ElemRegs s xs m0 c g)
    (hd : ∀ q ∈ c.dirty, q = (0, 0, s.F)) {B : Cut2}
    {P' : (Nat → BitVec 64) → MachineData → Prop} {st' : MachineState} {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ' c B 1 Sy lim = true)
    (hl : LimOk s lim) (hB0 : B.rs[0]? = some (17, s.F + 8)) (hBd : B.dirty = frD s) (hBb : B.born = [])
    (h17 : gOf σ' (c.envAt k g st.data) 17 = g 17) (hel' : ElemRegs s xs m0 B (gOf σ' (c.envAt k g st.data)))
    (hap : ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (B.regions (gOf σ' (c.envAt k g st.data)))[r]? = some (b, n) →
      (B.regions (gOf σ' (c.envAt k g st.data)))[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → b ≠ b2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' (c.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ' (c.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ' (c.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ' (c.envAt k g st.data)) st'.data) :
    AtH s k S xs m0 B P' (gOf σ' (c.envAt k g st.data)) st' := by
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have e17 := base17 hA
  have h0 : (B.regions (gOf σ' (c.envAt k g st.data)))[0]? = some (rspOf m0 - BitVec.ofNat 64 s.F, s.F + 8) := by
    rw [Cut.regions_get, hB0]; simp only [Option.map_some]; rw [h17, e17]
  refine hA.next hm hpc hok
    (fresh hpre hS (areas := [(reg m0 .rdi, s.sz * xs.length)])
      (fun x hx => by
        rw [List.mem_singleton] at hx; subst hx
        exact ⟨(slice_facts hpre).1, ElemsAt.mapped hmap hpre.2.1⟩) hk h0 hBb
      (fun r b n hr hb => by
        obtain ⟨rfl, j, hj, rfl⟩ := hel' r hr b n hb
        have : s.sz * j + s.sz ≤ s.sz * xs.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
        exact ⟨hsz, _, List.mem_singleton_self _, s.sz * j, this, rfl⟩)
      (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => by
        have hne' := hap r r2 b n b2 n2 hr hr2 hne hb hb2 hro
        obtain ⟨rfl, j, hj, rfl⟩ := hel' r hr b n hb
        obtain ⟨rfl, j', hj', rfl⟩ := hel' r2 hr2 b2 n2 hb2
        exact elem_apart hpre hj hj' fun h => hne' (by rw [h])))
    hal hbd (fun a h => ?_) hP
  rcases h with h | h
  · rcases lim_cov hpre hel hc0 hd hl h with h | h
    · refine .inl ⟨(0, 0, s.F), by rw [hBd]; exact List.mem_singleton_self _, g 17, s.F + 8, ?_, by
        dsimp only; omega, by dsimp only; omega⟩
      show (B.regions (gOf σ' (c.envAt k g st.data)))[0]? = _
      rw [Cut.regions_get, hB0, Option.map_some, h17]
    · exact .inr h
  · exact .inr h


omit [Host] in
theorem idx_eq {sz r t j t' : Nat} (ht : t < sz) (ht' : t' < sz) (h : sz * r + t = sz * j + t') : r = j := by
  have hsz : 0 < sz := by omega
  have h1 := Nat.mul_add_div hsz r t
  have h2 := Nat.mul_add_div hsz j t'
  rw [Nat.div_eq_of_lt ht] at h1
  rw [Nat.div_eq_of_lt ht'] at h2
  rw [h] at h1
  omega

/-- A byte of the slice in element `j` is of element `j`. -/
theorem byte_idx (hpre : Pre s rt S σ At xs m0) {r t j t' : Nat} (hr : r < xs.length) (ht : t < s.sz)
    (hj : j < xs.length) (ht' : t' < s.sz)
    (he : reg m0 .rdi + BitVec.ofNat 64 (s.sz * r + t) = ea s m0 j + BitVec.ofNat 64 t') : r = j := by
  have hend := slice_end hpre
  have hrl : s.sz * r + s.sz ≤ s.sz * xs.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hr
  have hjl : s.sz * j + s.sz ≤ s.sz * xs.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  rw [ea, addr_add] at he
  have := congrArg BitVec.toNat he
  have e1 : (reg m0 .rdi + BitVec.ofNat 64 (s.sz * r + t)).toNat = (reg m0 .rdi).toNat + (s.sz * r + t) :=
    toNat_add_ofNat _ _ (by omega)
  have e2 : (reg m0 .rdi + BitVec.ofNat 64 (s.sz * j + t')).toNat = (reg m0 .rdi).toNat + (s.sz * j + t') :=
    toNat_add_ofNat _ _ (by omega)
  rw [e1, e2] at this
  exact idx_eq ht ht' (by omega)

/-- The bytes of `c`'s region `r` (element `j`) after a leaf that copies to them region `r'`'s (element `j'`). -/
theorem copy_byte {Sy : SState} {st' : MachineState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) {L : List α} (hmap : ElemMapped At s.sz)
    (hv : ElemsAt At s.sz st.data.dmem (reg m0 .rdi) L) (hL : L.length = xs.length) {r r' j j' : Nat}
    (hj' : j' < xs.length)
    (hr : (c.envAt k g st.data).regions[r]? = some (ea s m0 j, s.sz))
    (hr' : (c.envAt k g st.data).regions[r']? = some (ea s m0 j', s.sz))
    (hf : ∀ t < s.sz, findWrite r t Sy.mem = some (.load r' (8 * (t / 8)) 8, t % 8)) :
    ∀ t < s.sz, st'.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 (s.sz * j + t)) =
      st.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 (s.sz * j' + t)) := fun t ht => by
  have hmapd := ElemsAt.mapped hmap hv
  rw [hL] at hmapd
  have hj'l : s.sz * j' + s.sz ≤ s.sz * xs.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj'
  rw [← addr_add, hm.mem _ _ _ hr t ht]
  unfold memByte
  rw [hf t ht]
  dsimp only
  rw [show (Sym.load r' (8 * (t / 8)) 8).eval (c.envAt k g st.data) = (c.envAt k g st.data).load r' (8 * (t / 8)) 8
    from rfl, byteOf_load (by omega) (by decide), Env.base_eq hr', addr_add,
    show s.sz * j' + (8 * (t / 8) + t % 8) = s.sz * j' + t by omega]
  have := hmapd (s.sz * j' + t) (by omega)
  revert this
  show (st.data.dmem.get? _).isSome = true → some ((st.data.dmem.get? _).getD 0) = _
  cases st.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 (s.sz * j' + t)) <;> simp

/-- A byte a swap may write: the frame's, or one of its two elements'. -/
theorem swap_lim (hpre : Pre s rt S σ At xs m0) (hS : s.F ≤ S) (hA : AtH s k S xs m0 c P g st)
    (hc0 : c.rs[0]? = some (17, s.F + 8)) {j j' : Nat}
    (hr1 : (c.envAt k g st.data).regions[1]? = some (ea s m0 j, s.sz))
    (hr2 : (c.envAt k g st.data).regions[2]? = some (ea s m0 j', s.sz)) {x : BitVec 64}
    (h : InLim (c.envAt k g st.data) (swW s) x) :
    ((rspOf m0).toNat - s.F ≤ x.toNat ∧ x.toNat < (rspOf m0).toNat + 8) ∨
      (∃ t < s.sz, x = ea s m0 j + BitVec.ofNat 64 t) ∨ ∃ t < s.sz, x = ea s m0 j' + BitVec.ofNat 64 t := by
  obtain ⟨q, hq, b, n, hb, h1, h2⟩ := h
  simp only [swW, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact .inl (inLim_fr hpre hS hA hc0 (lim := frW s) (by simp [Fr, frW]) ⟨_, List.mem_singleton_self _, b, n, hb, h1, h2⟩)
  · rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inr (.inl (addr_of_range (by dsimp only at h1; omega) (by dsimp only at h2; omega)))
  · rw [hr2, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inr (.inr (addr_of_range (by dsimp only at h1; omega) (by dsimp only at h2; omega)))

/-- **A swap of the elements `j ≠ j'`** (regions 1 and 2): the slice holds `swapL L j j'`, the runtime's invariant kept. -/
theorem swap_leaf [Inhabited α] (hpre : Pre s rt S σ At xs m0) (hS : s.F ≤ S) (hmov : Moves At s.sz) (hmap : ElemMapped At s.sz)
    (hA : AtH s k S xs m0 c P g st) (hc0 : c.rs[0]? = some (17, s.F + 8)) {L : List α} (hL : L.length = xs.length)
    (hv : ElemsAt At s.sz st.data.dmem (reg m0 .rdi) L) (hinv : rt.Inv σ st.data.dmem) {j j' : Nat}
    (hj : j < xs.length) (hj' : j' < xs.length)
    (hr1 : (c.envAt k g st.data).regions[1]? = some (ea s m0 j, s.sz))
    (hr2 : (c.envAt k g st.data).regions[2]? = some (ea s m0 j', s.sz)) {st' : MachineState} {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy (swW s) = true)
    (hsw : swapOk s.sz Sy = true) :
    rt.Inv σ st'.data.dmem ∧ ElemsAt At s.sz st'.data.dmem (reg m0 .rdi) (swapL L j j') := by
  have hend := slice_end hpre
  have hso := hm.sameOutside_within hA.wf hw
  have hf1 : ∀ t < s.sz, findWrite 1 t Sy.mem = some (.load 2 (8 * (t / 8)) 8, t % 8) := fun t ht => by
    have := List.all_eq_true.mp hsw t (List.mem_range.2 ht)
    simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1
  have hf2 : ∀ t < s.sz, findWrite 2 t Sy.mem = some (.load 1 (8 * (t / 8)) 8, t % 8) := fun t ht => by
    have := List.all_eq_true.mp hsw t (List.mem_range.2 ht)
    simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
  have hjl : s.sz * j + s.sz ≤ s.sz * xs.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  have hj'l : s.sz * j' + s.sz ≤ s.sz * xs.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj'
  have hsw' := ElemsAt.swap hmov (i := j) (j := j') (by omega) (by omega) hv
    (copy_byte hm hmap hv hL hj' hr1 hr2 hf1) (copy_byte hm hmap hv hL hj hr2 hr1 hf2)
    (fun r hr hrj hrj' t ht => hso _ fun hx => by
      rw [hL] at hr
      rcases swap_lim hpre hS hA hc0 hr1 hr2 hx with hx | ⟨t', ht', he⟩ | ⟨t', ht', he⟩
      · exact slice_off_frame hpre hS
          (by have : s.sz * r + s.sz ≤ s.sz * xs.length := by
                rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hr
              omega) hx
      · exact hrj (byte_idx hpre hr ht hj ht' he)
      · exact hrj' (byte_idx hpre hr ht hj' ht' he))
  rw [← swapL_eq (by omega) (by omega)] at hsw'
  refine ⟨rt.inv_frame σ _ _ hinv fun x ho => hso x fun hx => ?_, hsw'⟩
  rcases swap_lim hpre hS hA hc0 hr1 hr2 hx with hx | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exact frame_not_own hpre hS hx.1 hx.2 ho
  · rw [addr_add] at ho; exact slice_not_own hpre (by omega) ho
  · rw [addr_add] at ho; exact slice_not_own hpre (by omega) ho

/-- **A swap of element `0` with itself** (region 1): the slice as it was, the runtime's invariant kept. -/
theorem swap0_leaf (hpre : Pre s rt S σ At xs m0) (hS : s.F ≤ S) (hloc : Local At s.sz) (hmap : ElemMapped At s.sz)
    (hA : AtH s k S xs m0 c P g st) (hc0 : c.rs[0]? = some (17, s.F + 8)) {L : List α} (hL : L.length = xs.length)
    (hv : ElemsAt At s.sz st.data.dmem (reg m0 .rdi) L) (hinv : rt.Inv σ st.data.dmem) (h0 : 0 < xs.length)
    (hr1 : (c.envAt k g st.data).regions[1]? = some (ea s m0 0, s.sz)) {st' : MachineState} {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy (sw0W s) = true)
    (hsw : swap0Ok s.sz Sy = true) :
    rt.Inv σ st'.data.dmem ∧ ElemsAt At s.sz st'.data.dmem (reg m0 .rdi) L := by
  have hend := slice_end hpre
  have hso := hm.sameOutside_within hA.wf hw
  have hf1 : ∀ t < s.sz, findWrite 1 t Sy.mem = some (.load 1 (8 * (t / 8)) 8, t % 8) := fun t ht => by
    have := List.all_eq_true.mp hsw t (List.mem_range.2 ht)
    simpa only [beq_iff_eq] using this
  have hc := copy_byte hm hmap hv hL h0 hr1 hr1 hf1
  have hlim : ∀ x, InLim (c.envAt k g st.data) (sw0W s) x →
      ((rspOf m0).toNat - s.F ≤ x.toNat ∧ x.toNat < (rspOf m0).toNat + 8) ∨ ∃ t < s.sz, x = ea s m0 0 + BitVec.ofNat 64 t :=
    fun x ⟨q, hq, b, n, hb, h1, h2⟩ => by
      simp only [sw0W, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl (inLim_fr hpre hS hA hc0 (lim := frW s) (by simp [Fr, frW])
          ⟨_, List.mem_singleton_self _, b, n, hb, h1, h2⟩)
      · rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr (addr_of_range (by dsimp only at h1; omega) (by dsimp only at h2; omega))
  have hl0 : s.sz * 0 + s.sz ≤ s.sz * xs.length := by rw [Nat.mul_zero, Nat.zero_add]; exact Nat.le_mul_of_pos_right _ h0
  refine ⟨rt.inv_frame σ _ _ hinv fun x ho => hso x fun hx => ?_, ElemsAt.of_eq hloc hv fun i hi => ?_⟩
  · rcases hlim x hx with hx | ⟨t, ht, rfl⟩
    · exact frame_not_own hpre hS hx.1 hx.2 ho
    · rw [addr_add] at ho; exact slice_not_own hpre (by omega) ho
  · rw [hL] at hi
    by_cases hi0 : i < s.sz
    · have := hc i hi0
      rwa [Nat.mul_zero, Nat.zero_add] at this
    · refine hso _ fun hx => ?_
      rcases hlim _ hx with hx | ⟨t, ht, he⟩
      · exact slice_off_frame hpre hS hi hx
      · have := congrArg BitVec.toNat he
        rw [addr_add, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
        omega


/-! ## The cuts' regions -/

/-- A cut with the frame alone has no element regions. -/
theorem elemRegs0 {c : Cut2} {g : Nat → BitVec 64} (hrs : c.rs = [(17, s.F + 8)]) : ElemRegs s xs m0 c g := by
  intro r hr b n hb
  rw [Cut.regions_get, hrs, List.getElem?_eq_none (by simp; omega)] at hb
  cases hb

omit [Host] in
theorem regs1_get {c : Cut2} {g : Nat → BitVec 64} {a : Nat} (hrs : c.rs = [(17, s.F + 8), (a, s.sz)]) {r : Nat}
    {b : BitVec 64} {n : Nat} (hr : 1 ≤ r) (hb : (c.regions g)[r]? = some (b, n)) : r = 1 ∧ b = g a ∧ n = s.sz := by
  rw [Cut.regions_get, hrs] at hb
  match r, hr, hb with
  | 1, _, hb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    exact ⟨rfl, hb.1.symm, hb.2.symm⟩
  | r + 2, _, hb => simp at hb

omit [Host] in
theorem regs2_get {c : Cut2} {g : Nat → BitVec 64} {a a' : Nat}
    (hrs : c.rs = [(17, s.F + 8), (a, s.sz), (a', s.sz)]) {r : Nat} {b : BitVec 64} {n : Nat} (hr : 1 ≤ r)
    (hb : (c.regions g)[r]? = some (b, n)) : (r = 1 ∧ b = g a ∨ r = 2 ∧ b = g a') ∧ n = s.sz := by
  rw [Cut.regions_get, hrs] at hb
  match r, hr, hb with
  | 1, _, hb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    exact ⟨.inl ⟨rfl, hb.1.symm⟩, hb.2.symm⟩
  | 2, _, hb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    exact ⟨.inr ⟨rfl, hb.1.symm⟩, hb.2.symm⟩
  | r + 3, _, hb => simp at hb

theorem elemRegs1 {c : Cut2} {g : Nat → BitVec 64} {a j : Nat} (hrs : c.rs = [(17, s.F + 8), (a, s.sz)])
    (ha : g a = ea s m0 j) (hj : j < xs.length) : ElemRegs s xs m0 c g := fun r hr b n hb => by
  obtain ⟨-, rfl, rfl⟩ := regs1_get hrs hr hb
  exact ⟨rfl, j, hj, ha⟩

theorem elemRegs2 {c : Cut2} {g : Nat → BitVec 64} {a a' j j' : Nat}
    (hrs : c.rs = [(17, s.F + 8), (a, s.sz), (a', s.sz)]) (ha : g a = ea s m0 j) (hj : j < xs.length)
    (ha' : g a' = ea s m0 j') (hj' : j' < xs.length) : ElemRegs s xs m0 c g := fun r hr b n hb => by
  obtain ⟨h | h, rfl⟩ := regs2_get hrs hr hb
  · exact ⟨rfl, j, hj, h.2.trans ha⟩
  · exact ⟨rfl, j', hj', h.2.trans ha'⟩

omit [Host] in
/-- The element regions of a cut with one are apart. -/
theorem apart0 {c : Cut2} {g : Nat → BitVec 64} {a : Nat} (hrs : c.rs = [(17, s.F + 8), (a, s.sz)]) :
    ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (c.regions g)[r]? = some (b, n) →
      (c.regions g)[r2]? = some (b2, n2) → (r ∉ c.ro ∨ r2 ∉ c.ro) → b ≠ b2 :=
  fun _ _ _ _ _ _ hr hr2 hne hb hb2 _ => absurd ((regs1_get hrs hr hb).1.trans (regs1_get hrs hr2 hb2).1.symm) hne

omit [Host] in
/-- The two element regions of a cut, at different addresses. -/
theorem apart2 {c : Cut2} {g : Nat → BitVec 64} {a a' : Nat}
    (hrs : c.rs = [(17, s.F + 8), (a, s.sz), (a', s.sz)]) (hne : g a ≠ g a') :
    ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (c.regions g)[r]? = some (b, n) →
      (c.regions g)[r2]? = some (b2, n2) → (r ∉ c.ro ∨ r2 ∉ c.ro) → b ≠ b2 :=
  fun r r2 _ _ _ _ hr hr2 hrr hb hb2 _ => by
    obtain ⟨h1 | h1, -⟩ := regs2_get hrs hr hb <;> obtain ⟨h2 | h2, -⟩ := regs2_get hrs hr2 hb2
    · exact absurd (h1.1.trans h2.1.symm) hrr
    · rw [h1.2, h2.2]; exact hne
    · rw [h1.2, h2.2]; exact Ne.symm hne
    · exact absurd (h1.1.trans h2.1.symm) hrr

omit [Host] in
theorem apartNone {c : Cut2} {g : Nat → BitVec 64} (hrs : c.rs = [(17, s.F + 8)]) :
    ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (c.regions g)[r]? = some (b, n) →
      (c.regions g)[r2]? = some (b2, n2) → (r ∉ c.ro ∨ r2 ∉ c.ro) → b ≠ b2 :=
  fun r _ _ _ _ _ hr _ _ hb _ _ => by
    rw [Cut.regions_get, hrs, List.getElem?_eq_none (by simp; omega)] at hb
    cases hb

/-! ## The return -/

/-- **A return** with the slice holding `heapsort le xs`. -/
theorem exit_done [Inhabited α] {le : α → α → Prop} [DecidableRel le] (hpre : Pre s rt S σ At xs m0)
    (hS : s.F ≤ S) (hsort : (heapsort le xs).Pairwise le) (hA : AtH s k S xs m0 c P g st)
    (hc0 : c.rs[0]? = some (17, s.F + 8)) (hd : c.dirty = frD s) (hel : ElemRegs s xs m0 c g)
    {st' : MachineState} {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : retOk s c Sy lim = true) (hl : LimOk s lim) (hdf : st'.data.df = false) (hinv : rt.Inv σ st'.data.dmem)
    (hv : ElemsAt At s.sz st'.data.dmem (reg m0 .rdi) (heapsort le xs)) :
    DoneS NoStop rt S σ At s.sz (List.Pairwise le) xs m0 st' := by
  have hd' : ∀ q ∈ c.dirty, q = (0, 0, s.F) := fun q hq => by rw [hd, frD, List.mem_singleton] at hq; exact hq
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hok
  have e17 := base17 hA
  obtain ⟨hS0, -⟩ := stack_bounds hpre
  refine .inl ⟨e1, e2, post_of hpre hS hA hc0 (c := c) (lim := []) ?_ (fun a h => absurd h ?_) e3 hdf
    (hA.kept.trans (hm.kept_ro hA.wf)) (e4.mono fun a h => ?_) hinv hv (heapsort_perm xs) hsort⟩
  · simp only [FrD, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    intro q hq; obtain rfl := hd' q hq; exact ⟨rfl, Nat.le_refl _⟩
  · rintro ⟨q, hq, -⟩; cases hq
  rcases h with h | h | h | h
  · rcases lim_cov hpre hel hc0 hd' hl h with h | h
    · refine .inl (inLim_append.mpr (.inl ⟨(0, 0, s.F), ?_, g 17, s.F + 8, ?_, by dsimp only; omega,
        by dsimp only; omega⟩))
      · rw [hd]; exact List.mem_singleton_self _
      · show (c.regions g)[0]? = _
        rw [Cut.regions_get, hc0]; rfl
    · exact .inr (.inl h)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

end

end

end ProverAsm.Bus.X64.Sort.HeapK
