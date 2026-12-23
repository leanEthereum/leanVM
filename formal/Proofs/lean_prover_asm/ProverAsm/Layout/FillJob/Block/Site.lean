module

public import ProverAsm.Layout.FillJob.Block.Calls
public import ProverAsm.Layout.FillJob.Block.ClmulCall
public import ProverAsm.Layout.FillJob.Block.Ghosts
public import ProverAsm.Layout.FillJob.Block.Reduce
public import ProverAsm.Layout.FillJob.Lookups
public import ProverAsm.Bus.X64.Coarsen.Exit

/-!
# The fills' block closures: a `g_at` site

Each `FillCtx::g_at x` the block closures inline is a site: `gpow[x]` if `x` is below `gpow`'s length, else from
`g_pow`'s `TABLES`: the `Once` word read, `OnceLock::initialize` called if it is not `0`, then `TABLES[0][x]` for
`x < 2^16`, else `clmul(TABLES[0][x mod 2^16], TABLES[1][x / 2^16])` reduced inline. A table's sites (`Sites`) give
each row's facts before a site (`TF`, the table's own) and the site's index (`x`); every site's cuts carry
`AtSite`: the row's facts, the table's, then per phase (`PhaseF`): at the `gpow[x]` load (`0`) `gpow`'s buffer (ghost
42) and, but at the last site, length (43) above `x`; past it `gpow` at most `x` and `TABLES` built; after `clmul`
(`3`) the product's words (44, 45); at the `TABLES[0][x]` load (`4`) `x < 2^16` (50).

What every site's steps share:

- `site_move`: a site's facts across an edge that keeps their ghosts, the bytes the claims read and the buffer;
- `fresh_tables`, `enter_c`: a leaf at `TABLES`' built cut, its two buffers new born regions;
- `enter_g`: a leaf at `gpow[x]`'s load, the word a new region of bytes the claims read;
- `enter_i`: a leaf at `OnceLock::initialize`'s call;
- `rC_val`: after `clmul`'s return, the walk's reduction of the product is the site's value.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel TablesBuilt)
open ProverAsm.Contract.Layout.GPowInit (GPowInitSpec gPowInitializeLabel)

@[expose] public section

theorem ofInt_zero : BitVec.ofInt 64 (0 : Int) = 0#64 := rfl

/-- `8 x`, as `x * 8`. -/
theorem mul8_eq (x : Nat) : BitVec.ofNat 64 x * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_comm]

/-- Two `usize`s at one address are one. -/
theorem usize_unique {d : DataMem} {a : BitVec 64} {x y : BitVec 64} (hx : UsizeAt d a x.toNat)
    (hy : UsizeAt d a y.toNat) : x = y :=
  BitVec.eq_of_toNat_eq ((wordOf_usizeAt hx).symm.trans (wordOf_usizeAt hy))

theorem mul64' (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply]

/-- The product of `TABLES`' words for index `x`. -/
abbrev prodOf (x : Nat) : BitVec 64 × BitVec 64 :=
  NativeRustcVm.Field.clmul (kWord (LeanVM.Parameters.g ^ (x % 2 ^ 16)))
    (kWord (LeanVM.Parameters.g ^ (2 ^ 16 * (x / 2 ^ 16))))

section
variable [Kraken.Labels] (B : Blk)

/-- **A site's phase's facts**, index `xv`: at `gpow[x]`'s load (`0`) `gpow`'s buffer and, but at the last site,
length above the index; past it `gpow` at most the index, `TABLES` built; after `clmul` (`3`) the product's words,
at `TABLES[0][x]`'s load (`4`) the index below `2^16`. -/
def PhaseF (xv : Nat) (last : Bool) (ph : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  match ph with
  | 0 => xv < B.a.gpow.size ∧ (last = false → (g 43).toNat = B.a.gpow.size) ∧ KsAt d.dmem (g 42) B.a.gpow.toList
  | 3 => B.a.gpow.size ≤ xv ∧ Built d.dmem ∧ g 44 = (prodOf xv).1 ∧ g 45 = (prodOf xv).2
  | 4 => B.a.gpow.size ≤ xv ∧ Built d.dmem ∧ g 50 = BitVec.ofNat 64 xv ∧ xv < 2 ^ 16
  | _ => B.a.gpow.size ≤ xv ∧ Built d.dmem

end

/-- **A table's sites**: the row's facts before site `s` (`TF B j s`), site `s`'s index of row `j` (`x B j s`), the
last site, and the ghosts `TF` reads (`keep`), which `TF` survives an edge keeping, with the bytes the claims read. -/
structure Sites where
  TF : Blk → Nat → Nat → (Nat → BitVec 64) → MachineData → Prop
  x : Blk → Nat → Nat → Nat
  last : Nat
  keep : List Nat
  move : ∀ {B : Blk} {j s : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData}, TF B j s g d →
    (∀ x ∈ keep, g' x = g x) → (∀ q, B.a.reads q → d'.dmem.get? q = d.dmem.get? q) → TF B j s g' d'

/-- The ghosts every site's facts read besides the table's: the regions' bases, `j`, `32 t`, the count. -/
def rowKeep : List Nat := [17, 18, 19, 20, 21, 22, 26, 27, 36]

section
variable [Kraken.Labels] (sh : Shape) (K : Sites) (B : Blk)

/-- **The facts at site `s`'s phase `ph`** (row `j`). -/
def AtSite (s ph : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh sh B g ∧ Com sh B d ∧ ∃ j, RowF sh B j g d ∧ K.TF B j s g d ∧ PhaseF B (K.x B j s) (s == K.last) ph g d

end

section
variable [Kraken.Labels] {sh : Shape} {K : Sites} {B : Blk}

/-- **A site's facts across an edge**, `TABLES` built, the ghosts kept. -/
theorem site_move {s ph ph' : Nat} (hph : ph = 1 ∨ ph = 2) (hph' : ph' = 1 ∨ ph' = 2) {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : AtSite sh K B s ph g d) (hg : ∀ x ∈ rowKeep ++ K.keep, g' x = g x)
    (hcom : Com sh B d')
    (hbuf : ∀ {bf : ProverAsm.Model.Witness.Tables.Buf sh.kind.nCommittedColumns},
      BufAt d.dmem (B.bufA sh) bf → BufAt d'.dmem (B.bufA sh) bf)
    (hrd : ∀ q, B.a.reads q → d'.dmem.get? q = d.dmem.get? q) (hb : Built d'.dmem) : AtSite sh K B s ph' g' d' := by
  obtain ⟨⟨g18, g19, g20, g21, g22⟩, -, j, ⟨g26, hjc, g27, g36, hbf⟩, hT, hph0⟩ := h
  have e : ∀ x ∈ rowKeep, g' x = g x := fun x hx => hg x (List.mem_append_left _ hx)
  have hle : B.a.gpow.size ≤ K.x B j s := by rcases hph with rfl | rfl <;> exact hph0.1
  refine ⟨⟨(e 18 (by decide)).trans g18, (e 19 (by decide)).trans g19, (e 20 (by decide)).trans g20,
      (e 21 (by decide)).trans g21, (e 22 (by decide)).trans g22⟩, hcom, j,
    ⟨by rw [e 26 (by decide)]; exact g26, hjc, (e 27 (by decide)).trans g27, by rw [e 36 (by decide)]; exact g36,
      hbuf hbf⟩, K.move hT (fun x hx => hg x (List.mem_append_right _ hx)) hrd, ?_⟩
  rcases hph' with rfl | rfl <;> exact ⟨hle, hb⟩

/-- **The site's value after `clmul`**: the walk's reduction of the product's words (ghosts 44, 45) is
`kWord (g_at x)`. -/
theorem rC_val {xv : Nat} {last : Bool} {g : Nat → BitVec 64} {d : MachineData} (h : PhaseF B xv last 3 g d)
    (env : Env) (h44 : env.vars 44 = g 44) (h45 : env.vars 45 = g 45) :
    (Block.redS (.var 44) (.var 45)).eval env = kWord ((B.a.ctx sh.kind).gAt xv) := by
  obtain ⟨hle, -, e44, e45⟩ := h
  rw [Block.redS_eval]
  show reduceTail (env.vars 44) (env.vars 45) = _
  rw [h44, h45, e44, e45, reduceTail_clmul, gAt_of_le _ hle, kWord_gPow_split xv]

end

/-! ## `TABLES`' indices -/

/-- Site index `e`'s `TABLES` indices: `x mod 2^16` and `x / 2^16`, as the walks compute them. -/
def bdOf (e : Sym) : List (Sym × Nat) :=
  [(.un (.zext .W16) .W32 e, 65536), (.bin .shr .W32 (.un .trunc .W32 e) (.lit 16), 65536)]

/-- **A site's `TABLES` indices are below `2^16`.** -/
theorem bdOf_lt [Kraken.Labels] (env : Env) (e : Sym) : ∀ q ∈ bdOf e, (q.1.eval env).toNat < q.2 := by
  intro q hq
  simp only [bdOf, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show (UnOp.apply (.zext .W16) .W32 (e.eval env)).toNat < 65536
    simp [UnOp.apply, ext, low, Width.bits]
    omega
  · show (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (e.eval env)) (BitVec.ofNat 64 16)).toNat < 65536
    simp [BinOp.apply, UnOp.apply, ext, low, shiftCount, shiftMask, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega

section
variable [Host] {sh : Shape} {k : Nat} {B : Blk} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {Sy : SState} {st' : MachineState} {σ : List (Nat × Sym)}

/-- `TABLES`' 56 bytes are region 5 of a cut of the shape. -/
theorem region5 (hc : sh.IsCut A = true) (h22 : g 22 = addrOf gPowTablesLabel) (d : MachineData) :
    (A.envAt k g d).regions[5]? = some (addrOf gPowTablesLabel, 56) := by
  show (A.regions g)[5]? = _
  rw [Cut.regions_get, isCut_rs hc (by decide), ← h22]
  rfl

/-- **`TABLES`' 56 bytes at a leaf** from a cut past the start, its writes in the frame region: the cut's. -/
theorem t56_leaf (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut A = true)
    (hA : At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    {d : MachineData} (hm : Match (A.envAt k g st.data) Sy d) {buf : Bool}
    (hf : sh.frameOk buf Sy = true) {p : BitVec 64} (hp : T56 p) : d.dmem.get? p = st.data.dmem.get? p := by
  have hww : writesWithin Sy [(0, 0, sh.fs)] = true := by
    simp only [Shape.frameOk, Bool.and_eq_true] at hf
    exact hf.1.1
  exact hm.sameOutside_within hA.wf hww p fun h => (frame_byte hpre hS8 (inLim_frame hc hA h)).2.2.1 hp

/-- **The regions a `TABLES` cut adds**, `TABLES` built: its two buffers (regions 7 and 8), born. -/
theorem fresh_tables (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) {Bc : Cut2} {n : Nat}
    (hrs : Bc.rs = baseRs sh.fs ++ [(23, n), (40, 524288), (41, 524288)]) (hro : Bc.ro = [1, 2, 3, 4, 6, 7, 8])
    (hborn : Bc.born = [7, 8]) {g' : Nat → BitVec 64} {d : MachineData}
    (hrt : BlockRt B.rt B.T B.tbs B.off B.σ0 B.lines B.m0.dmem d.dmem) (hb : Built d.dmem)
    (h17 : g' 17 = Fragment.fragBase B.m0) (h22 : g' 22 = addrOf gPowTablesLabel)
    (h40 : UsizeAt d.dmem (off (addrOf gPowTablesLabel) 8) (g' 40).toNat)
    (h41 : UsizeAt d.dmem (off (addrOf gPowTablesLabel) 32) (g' 41).toNat) :
    Fresh2 B.m0 d (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) Bc g' 7 := by
  obtain ⟨σ, hrt⟩ := hrt
  have key : ∀ (kk : Nat) (hk : kk < 2) (x : BitVec 64),
      UsizeAt d.dmem (off (addrOf gPowTablesLabel) (24 * kk + 8)) x.toNat →
      Mapped d.dmem x 524288 ∧ NoWrap x 524288 ∧ Apart x 524288 (g' 17) sh.fs ∧ Apart x 524288 (g' 22) 56 ∧
        ∀ i < 524288, OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0 (x + BitVec.ofNat 64 i) := by
    intro kk hk x hx
    obtain ⟨buf, hu, hmap, hnw, -, hf, ht, hout⟩ := tables_buf hpre hS8 hrt hb hk
    have e : x = buf := usize_unique hx hu
    subst e
    rw [h17, h22]
    exact ⟨hmap, hnw, hf, ht, hout.1⟩
  have hreg : ∀ r b m, (Bc.regions g')[r]? = some (b, m) →
      (r = 0 ∧ b = g' 17 ∧ m = sh.fs) ∨ (r = 5 ∧ b = g' 22 ∧ m = 56) ∨ r ∈ ([1, 2, 3, 4, 6] : List Nat) ∨
        (r = 7 ∧ b = g' 40 ∧ m = 524288) ∨ (r = 8 ∧ b = g' 41 ∧ m = 524288) := by
    intro r b m hb'
    rw [Cut.regions_get, hrs] at hb'
    have hr : r < 9 := by
      rcases Nat.lt_or_ge r 9 with h | h
      · exact h
      · rw [List.getElem?_eq_none (by simp [baseRs]; omega)] at hb'; cases hb'
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [baseRs, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb' <;> simp_all
  intro r hr b m hbr
  have hr' : r = 7 ∨ r = 8 := by
    rcases hreg r b m hbr with h | h | h | h | h
    · omega
    · omega
    · simp at h; omega
    · exact .inl h.1
    · exact .inr h.1
  obtain ⟨hmap, hnw, ha0, ha5, hout⟩ : Mapped d.dmem b m ∧ NoWrap b m ∧ Apart b m (g' 17) sh.fs ∧
      Apart b m (g' 22) 56 ∧ ∀ i < m, OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0 (b + BitVec.ofNat 64 i) := by
    rcases hreg r b m hbr with h | h | h | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · omega
    · omega
    · simp at h; omega
    · exact key 0 (by decide) _ h40
    · exact key 1 (by decide) _ h41
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 hro2 => ?_, fun hnb => absurd (by
      rw [hborn]; rcases hr' with rfl | rfl <;> decide) hnb, fun _ i hi => .inl (hout i hi)⟩
  have hr2 : r2 ∉ Bc.ro :=
    hro2.resolve_left fun h => h (by rw [hro]; rcases hr' with rfl | rfl <;> decide)
  rw [hro] at hr2
  rcases hreg r2 b2 n2 hb2 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | h | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ha0
  · exact ha5
  · exact absurd (by simp at h ⊢; omega) hr2
  · exact absurd (by decide) hr2
  · exact absurd (by decide) hr2

/-- **`TABLES`' buffers' words in `TABLES`' 56 bytes**, at a cut of the shape: region 5's words at `8` and `32`. -/
theorem tables_load (hc : sh.IsCut A = true) (h22 : g 22 = addrOf gPowTablesLabel) {d : MachineData} {b : BitVec 64}
    {o : Nat} (hu : UsizeAt d.dmem (off (addrOf gPowTablesLabel) o) b.toNat) (hmem : (A.envAt k g d).mem0 = d.dmem) :
    (A.envAt k g d).load 5 o 8 = b := by
  have hr5 := region5 (k := k) hc h22 d
  rw [ProverAsm.Bus.X64.Coarsen.load_usize hr5 (by rw [hmem]; exact hu), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A leaf at `TABLES`' built cut** `Bc` (its buffers new, born regions 7 and 8), `TABLES` built at the cut. -/
theorem enter_c (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut A = true) {Bc : Cut2} (hc' : sh.IsCut Bc = true)
    {n : Nat} (hrs : Bc.rs = baseRs sh.fs ++ [(23, n), (40, 524288), (41, 524288)])
    (hro : Bc.ro = [1, 2, 3, 4, 6, 7, 8]) (hborn : Bc.born = [7, 8]) {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    (hcom : Com sh B st.data) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + Bc.i)) {p : Nat} (hok : edgeOk2 σ A Bc p Sy (dirtyAll sh.fs) = true)
    (hp7 : 7 ≤ p) {buf : Bool}
    (hf : sh.frameOk buf Sy = true) (hg22 : g 22 = addrOf gPowTablesLabel) (hb : Built st.data.dmem)
    (h17 : gOf σ (A.envAt k g st.data) 17 = g 17) (h22 : gOf σ (A.envAt k g st.data) 22 = g 22)
    (h40 : gOf σ (A.envAt k g st.data) 40 = (A.envAt k g st.data).load 5 8 8)
    (h41 : gOf σ (A.envAt k g st.data) 41 = (A.envAt k g st.data).load 5 32 8)
    (hal : Built st'.data.dmem → ∀ q ∈ Bc.aliases,
      q.1.eval (Bc.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
        (Bc.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ Bc.bounds, (q.1.eval (Bc.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : Built st'.data.dmem → P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) Bc P'
      (gOf σ (A.envAt k g st.data)) st' := by
  set E := A.envAt k g st.data with hE
  set g' := gOf σ E with hg'
  have hfb : g 17 = Fragment.fragBase B.m0 := by
    show g 17 = rspOf B.m0 - BitVec.ofNat 64 8
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  obtain ⟨σr, hrt⟩ := hcom.2.1
  have hag : ∀ p, T56 p → st'.data.dmem.get? p = st.data.dmem.get? p := fun p hp =>
    t56_leaf hpre hS8 hc hA hm hf hp
  have hb' : Built st'.data.dmem := built_agree hb hag
  obtain ⟨b0, hu0, -⟩ := tables_buf hpre hS8 hrt hb (k := 0) (by decide)
  obtain ⟨b1, hu1, -⟩ := tables_buf hpre hS8 hrt hb (k := 1) (by decide)
  have hu0' := t56_usize_agree (by decide) hu0 hag
  have hu1' := t56_usize_agree (by decide) hu1 hag
  have a40 : g' 40 = b0 := h40.trans (tables_load hc hg22 hu0 rfl)
  have a41 : g' 41 = b1 := h41.trans (tables_load hc hg22 hu1 rfl)
  refine hA.next (B := Bc) hm hpc hok
    (fun r hr => fresh_tables hpre hS8 hrs hro hborn (com_leaf hpre hS8 hc hA hcom hm hf).2.1 hb' (h17.trans hfb)
      (h22.trans hg22) (by have h := hu0'; rw [← a40] at h; exact h) (by have h := hu1'; rw [← a41] at h; exact h)
      r (by omega))
    (hal hb') hbd
    (fun a h => dirty_cov (H := fun _ _ => False) (g := g) (g' := g') hc hc' h17 h22 (fun q hq => hq) a h
      fun _ h => h) (hP hb')

/-- **`TABLES`' buffers' aliases** at a `TABLES` cut: regions 7 and 8 are its words at `8`, `32`. -/
theorem tables_alias {Bc : Cut2} (hc' : sh.IsCut Bc = true) {g' : Nat → BitVec 64} {d : MachineData}
    (h22 : g' 22 = addrOf gPowTablesLabel)
    (h40 : UsizeAt d.dmem (off (addrOf gPowTablesLabel) 8) (g' 40).toNat)
    (h41 : UsizeAt d.dmem (off (addrOf gPowTablesLabel) 32) (g' 41).toNat)
    (h7 : (Bc.envAt k g' d).base 7 = g' 40) (h8 : (Bc.envAt k g' d).base 8 = g' 41) :
    (Sym.load 5 8 8).eval (Bc.envAt k g' d) = (Bc.envAt k g' d).base 7 + BitVec.ofInt 64 0 ∧
      (Sym.load 5 32 8).eval (Bc.envAt k g' d) = (Bc.envAt k g' d).base 8 + BitVec.ofInt 64 0 := by
  rw [ofInt_zero, BitVec.add_zero, BitVec.add_zero, h7, h8]
  exact ⟨tables_load hc' h22 h40 rfl, tables_load hc' h22 h41 rfl⟩

/-- **A leaf at `gpow[x]`'s load** `Bc` (the word a new region 7 of bytes the claims read), `x` below `gpow`'s
length. -/
theorem enter_g (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut A = true) {Bc : Cut2} (hc' : sh.IsCut Bc = true)
    {n : Nat} (hrs : Bc.rs = baseRs sh.fs ++ [(23, n), (39, 8)]) (hro : Bc.ro = [1, 2, 3, 4, 6, 7])
    (hborn : Bc.born = []) {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + Bc.i)) (hok : edgeOk2 σ A Bc 7 Sy (dirtyAll sh.fs) = true)
    (hg22 : g 22 = addrOf gPowTablesLabel)
    (h17 : gOf σ (A.envAt k g st.data) 17 = g 17) (h22 : gOf σ (A.envAt k g st.data) 22 = g 22)
    {x : Nat} {gb : BitVec 64}
    (h39 : gOf σ (A.envAt k g st.data) 39 = gb + BitVec.ofNat 64 x * BitVec.ofNat 64 8)
    (hlt : x < B.a.gpow.size) (hnwG : NoWrap gb (8 * B.a.gpow.size))
    (hrG : ∀ i < 8 * B.a.gpow.size, B.a.reads (gb + BitVec.ofNat 64 i))
    (hal : ∀ q ∈ Bc.aliases,
      q.1.eval (Bc.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
        (Bc.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ Bc.bounds, (q.1.eval (Bc.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) Bc P'
      (gOf σ (A.envAt k g st.data)) st' := by
  set E := A.envAt k g st.data with hE
  set g' := gOf σ E with hg'
  have hfb : g 17 = Fragment.fragBase B.m0 := by
    show g 17 = rspOf B.m0 - BitVec.ofNat 64 8
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have a39 : g' 39 = off gb (8 * x) := by rw [h39, mul8_eq]
  have hnw : NoWrap (off gb (8 * x)) 8 := by
    unfold NoWrap at hnwG ⊢
    rw [off, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hreg : ∀ r b m, (Bc.regions g')[r]? = some (b, m) →
      (r = 0 ∧ b = g' 17 ∧ m = sh.fs) ∨ (r = 5 ∧ b = g' 22 ∧ m = 56) ∨ r ∈ ([1, 2, 3, 4, 6] : List Nat) ∨
        (r = 7 ∧ b = g' 39 ∧ m = 8) := by
    intro r b m hb'
    rw [Cut.regions_get, hrs] at hb'
    have hr : r < 8 := by
      rcases Nat.lt_or_ge r 8 with h | h
      · exact h
      · rw [List.getElem?_eq_none (by simp [baseRs]; omega)] at hb'; cases hb'
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [baseRs, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb' <;> simp_all
  have h0' : (Bc.regions g')[0]? = some (Fragment.fragBase B.m0, sh.fs) := by
    rw [Cut.regions_get, hrs]
    simp only [baseRs, List.cons_append, List.getElem?_cons_zero, Option.map_some, h17, hfb]
  have h5' : (Bc.regions g')[5]? = some (addrOf gPowTablesLabel, 56) := by
    rw [Cut.regions_get, hrs]
    simp only [baseRs, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, h22,
      hg22]
  have hrd : ∀ b m, (Bc.regions g')[7]? = some (b, m) → 0 < m ∧ NoWrap b m ∧
      ∀ i < m, InRegions (fillEnvRegions sh.kind B.y ++ fillRodata) (b + BitVec.ofNat 64 i) ∨
        B.a.reads (b + BitVec.ofNat 64 i) := by
    intro b m hb
    rcases hreg 7 b m hb with h | h | h | ⟨-, rfl, rfl⟩
    · omega
    · omega
    · simp at h
    rw [a39]
    refine ⟨by decide, hnw, fun i hi => .inr ?_⟩
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hrG _ (by omega)
  refine hA.next (B := Bc) hm hpc hok
    (fresh_reads hpre hS8 hk (by rw [hrs]; simp [baseRs]) (by rw [hro]; decide) (by rw [hborn]; decide)
      (fun r hr hro' => ?_) h0' h5' hrd) hal hbd
    (fun a h => dirty_cov (H := fun _ _ => False) (g := g) (g' := g') hc hc' h17 h22 (fun q hq => hq) a h
      fun _ h => h) hP
  rw [hrs] at hr
  rw [hro] at hro'
  simp [baseRs] at hr hro'
  omega

/-- **A leaf at `OnceLock::initialize`'s call** to `Bc` (no new region), `TABLES` unbuilt: at `Bc` or a stop. -/
theorem enter_i (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) {Sc : Nat} (hgi : GPowInitSpec B.rt Sc) (hSc : Sc + 8 ≤ B.S)
    (hc : sh.IsCut A = true) (hborn : A.born = []) {Bc : Cut2} (hc' : sh.IsCut Bc = true)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    (hcom : Com sh B st.data) {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call gPowInitializeLabel Bc.i)) (hf : sh.frameOk true Sy = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {p : Nat}
    (hok : callOk2 σ [] [] A Bc p Sy (dirtyAll sh.fs) [(5, 0, 56)] [] = true) (hp : Bc.rs.length ≤ p)
    {v : Nat} (hw : WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 v) (hv : v ≠ 0)
    {bf : ProverAsm.Model.Witness.Tables.Buf sh.kind.nCommittedColumns}
    (hbuf : BufAt st.data.dmem (B.bufA sh) bf)
    (h17 : ∀ d, Cfg.gC σ [] [] (A.envAt k g st.data) d 17 = g 17)
    (h22 : ∀ d, Cfg.gC σ [] [] (A.envAt k g st.data) d 22 = g 22)
    (hal : ∀ st2 : MachineState, ∀ q ∈ Bc.aliases,
      q.1.eval (Bc.envAt k (Cfg.gC σ [] [] (A.envAt k g st.data) st2.data) st2.data) =
        (Bc.envAt k (Cfg.gC σ [] [] (A.envAt k g st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ st2 : MachineState, ∀ q ∈ Bc.bounds,
      (q.1.eval (Bc.envAt k (Cfg.gC σ [] [] (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2)
    (hP : ∀ st2 : MachineState, Com sh B st2.data → Built st2.data.dmem → BufAt st2.data.dmem (B.bufA sh) bf →
      (∀ q, B.a.reads q → st2.data.dmem.get? q = st.data.dmem.get? q) →
      P' (Cfg.gC σ [] [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 =>
      At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) Bc P'
        (Cfg.gC σ [] [] (A.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 := by
  have hun : ¬ TablesBuilt st1.data.dmem := by
    have := (wordAt_agree hw fun i hi => t56_leaf hpre hS8 hc hA hm hf (by
      rw [show addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i =
        addrOf gPowTablesLabel + BitVec.ofNat 64 (48 + i) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact inRange_off _ (by omega))).2
    unfold TablesBuilt
    rw [this]
    exact hv
  exact init_call hgi hSc hpre hS8 hc hc' hborn hA hcom hm hpc hf hrsp rfl hok hp h17 h22 hun hbuf hal hbd hP

end

end

end ProverAsm.Layout.FillJob.Block
