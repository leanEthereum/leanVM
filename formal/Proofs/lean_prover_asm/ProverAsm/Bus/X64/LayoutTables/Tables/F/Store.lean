module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Sum

/-!
# `tables`' phase F: the steps of an inline form and of `Form::sum`, for any cut

`store[0]`, `store[1]` and `store[2]` each build `col(v, 0)`, `prod(f_pc, v, 0)` and `prod(f_fp, v, 0)` inline,
then add them. The steps here take a walk's facts as hypotheses, for a walk from any cut of G's shape (`cutG`), so
that each store's steps are these lemmas applied to its own walks:
- `f_mal`: a leaf that moves forms (`GFacts.leafMv`), then `malloc` (`g_malloc`);
- `f_blk`: `malloc`'s null test, the block a region (`g_blk`);
- `f_rec`: a one-term form built inline becomes a record (`inline_form`, `GFacts.addForm`, `g_drop`);
- `f_addInl`: the last inline form a record, `Form::default()` and a moved form added (`g_formAdd`).

`FS` and `FM` are F's facts at the records `fs`, the blocks `bl` being filled (base ghost, bytes) and the ghost facts
`Q`, before and after a `malloc`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- F's facts: the records `r0` and the forms `fs`, the blocks `bl` being filled, the ghost facts `Q`; the first `c`
columns of `cols` in their ghosts (F's seven by default). -/
abbrev FS [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (r0 : GRecs)
    (fs : List (Nat × FormRs)) (bl : List (Nat × Nat)) (Q : (Nat → BitVec 64) → Prop) (c : Nat := 7) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => GFacts rt σ0 m0 c { r0 with fs := fs } (blksAt bl g) g d ∧ Q g

/-- `FS` after a `malloc` of `sz` bytes, its result the ghost `j`. -/
abbrev FM [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (r0 : GRecs)
    (fs : List (Nat × FormRs)) (bl : List (Nat × Nat)) (j sz : Nat) (Q : (Nat → BitVec 64) → Prop) (c : Nat := 7) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => GMal rt σ0 m0 c { r0 with fs := fs } (blksAt bl g) j sz g d ∧ Q g

theorem take_rsG (bl : List (Nat × Nat)) : (rsG ++ bl).take 10 = rsG := List.take_left' rfl

/-- A check over a list, stated over another expression of it. -/
theorem all_of_eq {α : Type _} {p : α → Bool} {l' : List α} (h : l'.all p = true) {l : List α} (he : l' = l) :
    l.all p = true := he ▸ h

/-- A permutation, stated over other expressions of its lists. -/
theorem perm_of_eq {α : Type _} {a' b' : List α} (h : a'.Perm b') {a b : List α} (ha : a' = a) (hb : b' = b) :
    a.Perm b := ha ▸ hb ▸ h

set_option hygiene false in
/-- `g_malloc`'s and `g_formAdd`'s `hg` for a call whose results are ghosts from 48 on: the ghosts F's facts read
are kept. -/
macro "keepG" : term =>
  `(fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])

/-- `store[1]`'s and `store[2]`'s forms for the column `c`: `col(c, 0)`, `prod(f_pc, c, 0)`, `prod(f_fp, c, 0)`. -/
def storeF (c : Nat) : List FormRs := [col c 0, prod 5 c 0, prod 6 c 0]

/-- The sum of the first `i` of them. -/
def sumS (c i : Nat) : FormRs := FormRs.sum ((storeF c).take i)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sa : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **A leaf that moves forms, then `malloc(sz)`**, from a cut `A` of B to G (`cutG`, any `buf` and label regions,
the blocks `bl` being filled) to
`B`: the forms `fs` at the offsets `ρ` gives them, `malloc`'s result the ghost `j`, null or a new block. -/
theorem f_malL (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {c iA retA : Nat} {buf : Bool} {labs : List (Label × Nat × Nat)} {regsA : List (Reg64 × Sym)} {wA : List Write}
    {bl : List (Nat × Nat)} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState}
    (hw : run code jt cs iA (cutG iA regsA wA bl retA buf labs).S = some [⟨cnd, Sy, .call "malloc" B.i⟩])
    (hret : retA = B.i) (hA0 : Std0 (cutG iA regsA wA bl retA buf labs) = true) (hB0 : Std0 B = true)
    (hBr : B.rs = (cutG iA regsA wA bl retA buf labs).rs) (hBal : B.aliases = []) (hBb : B.bounds = alignedG)
    (hbn : BornG (cutG iA regsA wA bl retA buf labs) = true)
    {r0 : GRecs} {fs : List (Nat × FormRs)} (ρ : Nat → Nat) {σs : List (Nat × Sym)} {j sz : Nat}
    {lim : List (Nat × Nat × Nat)} (hl : limG bl lim labs.length = true)
    (hun : ((({ r0 with fs := [] } : GRecs).recs).all fun q => untouched Sy 0 q.1 q.2) = true)
    (hmv : ((fs.map Prod.fst).all fun o => movedOk2 (cutG iA regsA wA bl retA buf labs) Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 2064 ∧ ρ q.1 + 24 ≤ 2064)
    (hok : callOk2 σs [(.rax, j)] [] (cutG iA regsA wA bl retA buf labs) B (cutG iA regsA wA bl retA buf labs).rs.length
      Sy lim [] [] = true)
    (hcv : ((cutG iA regsA wA bl retA buf labs).dirty ++ lim ++ []).all
      (coveredP σs (exOf [(.rax, j)] []) (cutG iA regsA wA bl retA buf labs) B
        (cutG iA regsA wA bl retA buf labs).rs.length) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.lit sz)) (h8 : 8 ≤ sz)
    (hsz : sz < 2 ^ 64) (hrec2 : ∀ q ∈ (({ r0 with fs := fs } : GRecs).reloc ρ).recs, q.1 + q.2 ≤ 2072)
    {Q0 Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA regsA wA bl retA buf labs) (FS rt σ0 m0 r0 fs bl Q0 c) g st)
    (hg : ∀ d2 j', (j' = 17 ∨ j' = 22 ∨ j' = 46 ∨ (31 ≤ j' ∧ j' < 31 + c)) →
      gC σs [(.rax, j)] [] ((cutG iA regsA wA bl retA buf labs).envAt k g st.data) d2 j' = g j')
    (hj : ∀ d2, gC σs [(.rax, j)] [] ((cutG iA regsA wA bl retA buf labs).envAt k g st.data) d2 j = reg d2 .rax)
    (hpad : ∀ d2,
      blksAt bl (gC σs [(.rax, j)] [] ((cutG iA regsA wA bl retA buf labs).envAt k g st.data) d2) = blksAt bl g)
    (hQ : ∀ d2, Q (gC σs [(.rax, j)] [] ((cutG iA regsA wA bl retA buf labs).envAt k g st.data) d2))
    (h2072 : ∀ q ∈ ({ r0 with fs := [] } : GRecs).recs, q.1 + q.2 ≤ 2072 := by decide)
    (hz : ∀ q ∈ fs, ρ q.1 ∈ r0.hz → q.1 ∈ r0.hz := by decide)
    (hbuf : r0.buf = buf := by rfl) (hAl : LabsOk (cutG iA regsA wA bl retA buf labs) = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 B
      (FM rt σ0 m0 r0 (fs.map fun q => (ρ q.1, q.2)) bl j sz Q c) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨by subst hret; rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 c { r0 with fs := fs } (blksAt bl g)) hA.p.1
  have hF := GFacts.leafMv hpre hS hA1 hA0 hm (callOk2_within hok) (fun h => cutG_lim hA1 hl h) hun h2072 ρ hmv
    hfr hz
  exact g_malloc (B := B) (padF := blksAt bl) hmal hSr hpre hA0 hB0 cutG_take10 hBr hAl hBal hBb hbn hA hm hpc
    hF (fun s _ => cutG_born (fun h => by simp [GRecs.rb, hbuf, h]) fun x hx => List.mem_append_left _ hx) hok hcv
    hrsp
    hrdi h8 hsz hrec2 hg hj
    hpad hQ

/-- **`malloc`'s null test**, from a cut `A` of B to G (`cutG`, any `buf` and label regions, the blocks `bl` being
filled) to `B`: a null block
stops at the error handler `l`; a block is `B`'s next region, among the blocks being filled. -/
theorem f_blkL (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S)
    {c iA retA : Nat} {buf : Bool} {labs : List (Label × Nat × Nat)} {regsA : List (Reg64 × Sym)} {wA : List Write}
    {bl : List (Nat × Nat)} {B : Cut2}
    {cs : List Nat} {c1 c2 : List (SBool × Bool)} {S1 Sy : SState} {l : Label} {j sz : Nat}
    (hw : run code jt cs iA (cutG iA regsA wA bl retA buf labs).S = some [⟨c1, S1, .call l retA⟩,
      ⟨(SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0), false) :: c2, Sy, .at B.i⟩])
    (hl : l ∈ stopEntries) (hA0 : Std0 (cutG iA regsA wA bl retA buf labs) = true) (hB0 : Std0 B = true)
    (hbn : BornG (cutG iA regsA wA bl retA buf labs) = true)
    (hBr : B.rs = (cutG iA regsA wA bl retA buf labs).rs ++ [(j, sz)])
    (hBborn : (cutG iA regsA wA bl retA buf labs).rs.length ∈ B.born) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hpos : ∀ q ∈ (cutG iA regsA wA bl retA buf labs).rs, 0 < q.2 ∨ q = (22, 0))
    (hsz : 0 < sz)
    (hBd : ∀ q ∈ (cutG iA regsA wA bl retA buf labs).dirty, q ∈ B.dirty)
    (hok : edgeOk2 [] (cutG iA regsA wA bl retA buf labs) B (cutG iA regsA wA bl retA buf labs).rs.length Sy [] = true)
    (hwi : writesWithin Sy [] = true)
    {r0 : GRecs} {fs : List (Nat × FormRs)} {Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (cutG iA regsA wA bl retA buf labs) (FM rt σ0 m0 r0 fs bl j sz Q c) g st)
    (hbuf : r0.buf = buf := by rfl) (hAl : LabsOk (cutG iA regsA wA bl retA buf labs) = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 B
      (FS rt σ0 m0 r0 fs (bl ++ [(j, sz)]) Q c) g' st') st := by
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, hl, h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g j ≠ 0 := fun h0 => by
    have := (zero_test (.var j) hc.1).mpr h0
    cases this
  have h := g_blk (A := cutG iA regsA wA bl retA buf labs) (B := B) (n := c) (r := { r0 with fs := fs })
    (pad := blksAt bl g) (j := j) (sz := sz) hpre hS hA0 hB0 cutG_take10 hAl hbn hBr hBborn hBal hBb
    hpos hsz hBd
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 c { r0 with fs := fs } (blksAt bl g) j sz g' d ∧ Q g') hA.p) hnz
    (fun s _ => cutG_born (fun h => by simp [GRecs.rb, hbuf, h]) fun x hx => List.mem_append_left _ hx) hm hpc hok hwi
  rw [show gOf [] ((cutG iA regsA wA bl retA buf labs).envAt k g st.data) = g from funext fun _ => rfl] at h
  refine h.reP ⟨?_, h.p.2⟩
  rw [show blksAt (bl ++ [(j, sz)]) g = blksAt bl g ++ [(g j, sz)] from List.map_append ..]
  exact h.p.1

/-- **A one-term form built inline a record**, from a cut `A` of B to G (any `buf` and label regions) whose blocks
being filled are `bl0`, then the
form's key's buffer (`n` columns, region `rk`) and its leaf (region `rl`), to `B`, which keeps `A`'s first `p`
regions: the leaf writes the form at the frame's `o`, its key the columns `ns`, and the edge drops the two regions. -/
theorem f_recL (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S)
    {c iA retA n : Nat} {buf : Bool} {labs : List (Label × Nat × Nat)} {regsA : List (Reg64 × Sym)} {wA : List Write}
    {bl0 : List (Nat × Nat)} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState}
    (hw : run code jt cs iA (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs).S =
      some [⟨cnd, Sy, .at B.i⟩])
    (hA0 : Std0 (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs) = true) (hB0 : Std0 B = true)
    {p : Nat} (hp10 : 10 ≤ p)
    (hBr : B.rs = (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs).rs.take p)
    (hBal : B.aliases = []) (hBb : B.bounds = alignedG)
    {lim : List (Nat × Nat × Nat)} (hl : limG (bl0 ++ [(48, 8 * n), (49, 544)]) lim labs.length = true)
    (hok : edgeOk2 [] (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs) B p Sy lim = true)
    (hwi : writesWithin Sy lim = true)
    (hcv : ((cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs).dirty ++ lim).all
      (coveredP [] [] (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs) B p) = true)
    {r0 : GRecs} {fs : List (Nat × FormRs)}
    (hun : (({ r0 with fs := fs } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : ∀ q ∈ ({ r0 with fs := fs } : GRecs).recs, q.1 + q.2 ≤ 2072)
    {rk rl : Nat}
    (h10 : ∀ g,
      ((cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs).regions g)[rk]? = some (g 48, 8 * n))
    (h11 : ∀ g, ((cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs).regions g)[rl]? = some (g 49, 544))
    {o : Nat} (ho : o + 24 ≤ 2072) {ks : List Sym} (hks : ks.length = n) (hn0 : n ≠ 0) (hn : n < 2 ^ 63)
    (hinl : (formW o rl ++ (leafW rl rk n).take 7 ++ keyW rk ks).all
      (hasWord (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs) Sy) = true)
    (hlen : wroteLen Sy rl = true) {ns : List Nat} {f : FormRs} (hf : FormRs.term ns (eNew 1 0 0) = f)
    {Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs)
      (FS rt σ0 m0 r0 fs (bl0 ++ [(48, 8 * n), (49, 544)]) Q c) g st)
    (hkv : GP r0.buf r0.cl c g → Q g →
      (ks.map fun s =>
        (s.eval ((cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs).envAt k g st.data)).toNat) = ns)
    (hbuf : r0.buf = buf := by rfl)
    (hAl : LabsOk (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA buf labs) = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 B
      (FS rt σ0 m0 r0 (fs ++ [(o, f)]) bl0 (fun _ => True) c) g' st') st := by
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 c { r0 with fs := fs } (blksAt (bl0 ++ [(48, 8 * n), (49, 544)]) g))
    hA.p.1
  have hF := GFacts.leaf hpre hS hA1 hA0 hm hwi (fun h => cutG_lim hA1 hl h) hun hrec2
  have hb0 := frame_region (d := st.data) hA hA0
  obtain ⟨h48, h48a⟩ := hA.p.1.2 (g 48, 8 * n) (by simp [blksAt])
  have hform := inline_form hA hm hb0 ho (h10 g) (h11 g) hn h48 h48a hks hinl hlen
  rw [hkv hA.p.1.1.2.1 hA.p.2, hf] at hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨n, g 48⟩, ns, eNew 1 0 0)] [])) = [(g 49, 544), (g 48, 8 * n)] :=
    Term.leaf_blocks _ _ hn0 _
  have hF2 : GFacts rt σ0 m0 c { r0 with fs := fs ++ [(o, f)] } (blksAt bl0 g) g st1.data := GFacts.addForm hF (by
    rw [hfb, show blksAt (bl0 ++ [(48, 8 * n), (49, 544)]) g = blksAt bl0 g ++ [(g 48, 8 * n), (g 49, 544)] from
      List.map_append ..]
    exact List.perm_append_comm.trans ((List.Perm.swap _ _ []).append_right _))
    (by rw [off]; exact hform) fun _ => height_has hA hm hb0 ho (List.all_eq_true.mp hinl _ (by simp [formW]))
  exact g_drop (B := B) (p := p) hpre hS hA0 hB0 cutG_take10 hp10 hBr hAl hBal hBb hA hA.p.1
    (cutG_born (fun h => by simp [GRecs.rb, hbuf, h]) fun x hx => List.mem_append_left _ hx) hm hpc hok hcv
    ⟨hF2, trivial⟩

/-- **A leaf that moves forms, then `malloc(sz)`**, from a cut `A` of F (`cutG`, the blocks `bl` being filled) to
`B`: the forms `fs` at the offsets `ρ` gives them, `malloc`'s result the ghost `j`, null or a new block. -/
theorem f_mal (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {c iA retA : Nat} {regsA : List (Reg64 × Sym)} {wA : List Write} {bl : List (Nat × Nat)} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState}
    (hw : run code jt cs iA (cutG iA regsA wA bl retA).S = some [⟨cnd, Sy, .call "malloc" B.i⟩])
    (hret : retA = B.i) (hA0 : Std0 (cutG iA regsA wA bl retA) = true) (hB0 : Std0 B = true)
    (hBr : B.rs = rsG ++ bl) (hBal : B.aliases = []) (hBb : B.bounds = alignedG)
    (hbn : BornG (cutG iA regsA wA bl retA) = true)
    {r0 : GRecs} {fs : List (Nat × FormRs)} (ρ : Nat → Nat) {σs : List (Nat × Sym)} {j sz : Nat}
    {lim : List (Nat × Nat × Nat)} (hl : limG bl lim = true)
    (hun : ((({ r0 with fs := [] } : GRecs).recs).all fun q => untouched Sy 0 q.1 q.2) = true)
    (hmv : ((fs.map Prod.fst).all fun o => movedOk2 (cutG iA regsA wA bl retA) Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 2064 ∧ ρ q.1 + 24 ≤ 2064)
    (hok : callOk2 σs [(.rax, j)] [] (cutG iA regsA wA bl retA) B (rsG ++ bl).length Sy lim [] [] = true)
    (hcv : ((cutG iA regsA wA bl retA).dirty ++ lim ++ []).all
      (coveredP σs (exOf [(.rax, j)] []) (cutG iA regsA wA bl retA) B (rsG ++ bl).length) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.lit sz)) (h8 : 8 ≤ sz)
    (hsz : sz < 2 ^ 64) (hrec2 : ∀ q ∈ (({ r0 with fs := fs } : GRecs).reloc ρ).recs, q.1 + q.2 ≤ 2072)
    {Q0 Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA regsA wA bl retA) (FS rt σ0 m0 r0 fs bl Q0 c) g st)
    (hg : ∀ d2 j', (j' = 17 ∨ j' = 22 ∨ j' = 46 ∨ (31 ≤ j' ∧ j' < 31 + c)) →
      gC σs [(.rax, j)] [] ((cutG iA regsA wA bl retA).envAt k g st.data) d2 j' = g j')
    (hj : ∀ d2, gC σs [(.rax, j)] [] ((cutG iA regsA wA bl retA).envAt k g st.data) d2 j = reg d2 .rax)
    (hpad : ∀ d2, blksAt bl (gC σs [(.rax, j)] [] ((cutG iA regsA wA bl retA).envAt k g st.data) d2) = blksAt bl g)
    (hQ : ∀ d2, Q (gC σs [(.rax, j)] [] ((cutG iA regsA wA bl retA).envAt k g st.data) d2))
    (h2072 : ∀ q ∈ ({ r0 with fs := [] } : GRecs).recs, q.1 + q.2 ≤ 2072 := by decide)
    (hz : ∀ q ∈ fs, ρ q.1 ∈ r0.hz → q.1 ∈ r0.hz := by decide)
    (hbuf : r0.buf = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 B
      (FM rt σ0 m0 r0 (fs.map fun q => (ρ q.1, q.2)) bl j sz Q c) g' st') st :=
  f_malL hp hmal hSr hpre hw hret hA0 hB0 hBr hBal hBb hbn ρ hl hun hmv hfr hok hcv hrsp hrdi h8 hsz hrec2 hA hg hj
    hpad hQ h2072 hz hbuf

/-- **`malloc`'s null test**, from a cut `A` of F (`cutG`, the blocks `bl` being filled) to `B`: a null block
stops at the error handler `l`; a block is `B`'s next region, among the blocks being filled. -/
theorem f_blk (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S)
    {c iA retA : Nat} {regsA : List (Reg64 × Sym)} {wA : List Write} {bl : List (Nat × Nat)} {B : Cut2}
    {cs : List Nat} {c1 c2 : List (SBool × Bool)} {S1 Sy : SState} {l : Label} {j sz : Nat}
    (hw : run code jt cs iA (cutG iA regsA wA bl retA).S = some [⟨c1, S1, .call l retA⟩,
      ⟨(SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0), false) :: c2, Sy, .at B.i⟩])
    (hl : l ∈ stopEntries) (hA0 : Std0 (cutG iA regsA wA bl retA) = true) (hB0 : Std0 B = true)
    (hbn : BornG (cutG iA regsA wA bl retA) = true)
    (hBr : B.rs = (rsG ++ bl) ++ [(j, sz)]) (hBborn : (rsG ++ bl).length ∈ B.born) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hpos : ∀ q ∈ rsG ++ bl, 0 < q.2) (hsz : 0 < sz)
    (hBd : ∀ q ∈ (cutG iA regsA wA bl retA).dirty, q ∈ B.dirty)
    (hok : edgeOk2 [] (cutG iA regsA wA bl retA) B (rsG ++ bl).length Sy [] = true)
    (hwi : writesWithin Sy [] = true)
    {r0 : GRecs} {fs : List (Nat × FormRs)} {Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (cutG iA regsA wA bl retA) (FM rt σ0 m0 r0 fs bl j sz Q c) g st)
    (hbuf : r0.buf = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 B
      (FS rt σ0 m0 r0 fs (bl ++ [(j, sz)]) Q c) g' st') st :=
  f_blkL hp hpre hS hw hl hA0 hB0 hbn hBr hBborn hBal hBb (fun q hq => .inl (hpos q hq)) hsz hBd hok hwi hA hbuf

/-- **A one-term form built inline a record**, from a cut `A` of F whose blocks being filled are `bl0`, then the
form's key's buffer (`n` columns, region `rk`) and its leaf (region `rl`), to `B`, which keeps `A`'s first `p`
regions: the leaf writes the form at the frame's `o`, its key the columns `ns`, and the edge drops the two regions. -/
theorem f_rec (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S)
    {c iA retA n : Nat} {regsA : List (Reg64 × Sym)} {wA : List Write} {bl0 : List (Nat × Nat)} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState}
    (hw : run code jt cs iA (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA).S =
      some [⟨cnd, Sy, .at B.i⟩])
    (hA0 : Std0 (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA) = true) (hB0 : Std0 B = true)
    {p : Nat} (hp10 : 10 ≤ p) (hBr : B.rs = (rsG ++ (bl0 ++ [(48, 8 * n), (49, 544)])).take p)
    (hBal : B.aliases = []) (hBb : B.bounds = alignedG)
    {lim : List (Nat × Nat × Nat)} (hl : limG (bl0 ++ [(48, 8 * n), (49, 544)]) lim = true)
    (hok : edgeOk2 [] (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA) B p Sy lim = true)
    (hwi : writesWithin Sy lim = true)
    (hcv : ((cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA).dirty ++ lim).all
      (coveredP [] [] (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA) B p) = true)
    {r0 : GRecs} {fs : List (Nat × FormRs)}
    (hun : (({ r0 with fs := fs } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : ∀ q ∈ ({ r0 with fs := fs } : GRecs).recs, q.1 + q.2 ≤ 2072)
    {rk rl : Nat}
    (h10 : ∀ g, ((cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA).regions g)[rk]? = some (g 48, 8 * n))
    (h11 : ∀ g, ((cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA).regions g)[rl]? = some (g 49, 544))
    {o : Nat} (ho : o + 24 ≤ 2072) {ks : List Sym} (hks : ks.length = n) (hn0 : n ≠ 0) (hn : n < 2 ^ 63)
    (hinl : (formW o rl ++ (leafW rl rk n).take 7 ++ keyW rk ks).all
      (hasWord (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA) Sy) = true)
    (hlen : wroteLen Sy rl = true) {ns : List Nat} {f : FormRs} (hf : FormRs.term ns (eNew 1 0 0) = f)
    {Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA)
      (FS rt σ0 m0 r0 fs (bl0 ++ [(48, 8 * n), (49, 544)]) Q c) g st)
    (hkv : GP r0.buf r0.cl c g → Q g →
      (ks.map fun s =>
        (s.eval ((cutG iA regsA wA (bl0 ++ [(48, 8 * n), (49, 544)]) retA).envAt k g st.data)).toNat) = ns)
    (hbuf : r0.buf = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 B
      (FS rt σ0 m0 r0 (fs ++ [(o, f)]) bl0 (fun _ => True) c) g' st') st :=
  f_recL hp hpre hS hw hA0 hB0 hp10 hBr hBal hBb hl hok hwi hcv hun hrec2 h10 h11 ho hks hn0 hn hinl hlen hf hA hkv hbuf

/-- **The first `add` of a store**, from a cut `A` of F whose blocks being filled are a two-column form's key's
buffer (region 10) and leaf (region 11) to `B`: the leaf moves the records `fs` by `ρ`, writes the inline form at the
frame's `oi` (its key the columns `ns`), a record, and `Form::default()` at `os`, and calls `add` of it and the moved
form `f2` at `ox` into the frame's 280; the call may name the leaf's values as ghosts (`σs`). -/
theorem f_addInl (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0)
    {iA retA : Nat} {regsA : List (Reg64 × Sym)} {wA : List Write} {B : Cut2} {cs : List Nat}
    {cnd : List (SBool × Bool)} {Sy : SState}
    (hw : run code jt cs iA (cutG iA regsA wA [(48, 16), (49, 544)] retA).S =
      some [⟨cnd, Sy, .call formAddLabel B.i⟩])
    (hret : retA = B.i) (hA0 : Std0 (cutG iA regsA wA [(48, 16), (49, 544)] retA) = true) (hB0 : Std0 B = true)
    (hbn : BornG (cutG iA regsA wA [(48, 16), (49, 544)] retA) = true)
    (hd : DirtyG (cutG iA regsA wA [(48, 16), (49, 544)] retA) = true)
    (hBr : B.rs = rsG) (hBal : B.aliases = []) (hBb : B.bounds = alignedG)
    {lim : List (Nat × Nat × Nat)} (hl : limG [(48, 16), (49, 544)] lim = true)
    (hl2 : LimG (cutG iA regsA wA [(48, 16), (49, 544)] retA) lim = true)
    {r0 : GRecs} {fs fsk : List (Nat × FormRs)} {f f2 : FormRs} {oi os ox : Nat} {ks : List Sym}
    {ns : List Nat}
    (ρ : Nat → Nat) {σs : List (Nat × Sym)}
    (hun : ((({ r0 with fs := [] } : GRecs).recs).all fun q => untouched Sy 0 q.1 q.2) = true)
    (hmv : ((fs.map Prod.fst).all fun o => movedOk2 (cutG iA regsA wA [(48, 16), (49, 544)] retA) Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 2064 ∧ ρ q.1 + 24 ≤ 2064) (hoi : oi + 24 ≤ 2072) (hos : os + 24 ≤ 2072)
    (hks : ks.length = 2)
    (hinl : (formW oi 11 ++ (leafW 11 10 2).take 7 ++ keyW 10 ks).all
      (hasWord (cutG iA regsA wA [(48, 16), (49, 544)] retA) Sy) = true)
    (hlen : wroteLen Sy 11 = true) (hf : FormRs.term ns (eNew 1 0 0) = f)
    (hempty : ([⟨0, os, 8, .lit 0⟩, ⟨0, os + 16, 8, .lit 0⟩] : List Write).all
      (hasWord (cutG iA regsA wA [(48, 16), (49, 544)] retA) Sy) = true)
    (hperm : (((fs.map fun q => (ρ q.1, q.2)) ++ [(oi, f)]) ++ [(os, ({} : FormRs))]).Perm
      (fsk ++ [(os, ({} : FormRs)), (ox, f2)]))
    (hfsk : (oi, f) ∈ fsk)
    (hok : callOk2 σs [] [] (cutG iA regsA wA [(48, 16), (49, 544)] retA) B 10 Sy lim (addWAt 280 os ox) [] = true)
    (hcv : ((cutG iA regsA wA [(48, 16), (49, 544)] retA).dirty ++ lim ++ addWAt 280 os ox).all
      (coveredP σs (exOf [] []) (cutG iA regsA wA [(48, 16), (49, 544)] retA) B 10) = true)
    (hregs : AddRegsAt 280 os ox Sy)
    (hw3 : ∀ w ∈ [(280, 24), (os, 24), (ox, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2)
    (hwp : [(280, 24), (os, 24), (ox, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hrec : ∀ q ∈ ({ r0 with fs := fsk } : GRecs).recs, ∀ w ∈ [(280, 24), (os, 24), (ox, 24)],
      q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : ∀ q ∈ ({ r0 with fs := fsk } : GRecs).recs, q.1 + q.2 ≤ 2072)
    {Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA regsA wA [(48, 16), (49, 544)] retA)
      (FS rt σ0 m0 r0 fs [(48, 16), (49, 544)] Q) g st)
    (hkv : Q g →
      (ks.map fun s => (s.eval ((cutG iA regsA wA [(48, 16), (49, 544)] retA).envAt k g st.data)).toNat) = ns)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + 7)) →
      gC σs [] [] ((cutG iA regsA wA [(48, 16), (49, 544)] retA).envAt k g st.data) d2 j = g j)
    (h2072 : ∀ q ∈ ({ r0 with fs := [] } : GRecs).recs, q.1 + q.2 ≤ 2072 := by decide)
    (hz : ∀ q ∈ fs, ρ q.1 ∈ r0.hz → q.1 ∈ r0.hz := by decide) (hos0 : os ∉ r0.hz := by decide)
    (hf2 : f2.terms ≠ [] := by decide) (hf2l : f2.terms.length ≤ 11 := by decide)
    (hbuf : r0.buf = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 B
      (GFacts rt σ0 m0 7 { r0 with fs := fsk ++ [(280, ({} : FormRs).add f2)] } []) g' st') st := by
  have hS : 2064 ≤ S := by unfold formAddStack at hSr; omega
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨by subst hret; rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hregs
  have hw' := callOk2_within hok
  have hrod := rod_leaf hpre hS hA hA0 hd hm hw' hl2
  have h10 : ((cutG iA regsA wA [(48, 16), (49, 544)] retA).regions g)[10]? = some (g 48, 16) := rfl
  have h11 : ((cutG iA regsA wA [(48, 16), (49, 544)] retA).regions g)[11]? = some (g 49, 544) := rfl
  have h6 : ((cutG iA regsA wA [(48, 16), (49, 544)] retA).regions g)[6]? = some (g 22, 624) := rfl
  have hb0 := frame_region (d := st.data) hA hA0
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 7 { r0 with fs := fs } (blksAt [(48, 16), (49, 544)] g)) hA.p.1
  have hF := GFacts.leafMv hpre hS hA1 hA0 hm hw' (fun h => cutG_lim hA1 hl h) hun h2072 ρ hmv hfr
    hz
  -- the inline form at the frame's `oi`, a record
  obtain ⟨h48, h48a⟩ := hA.p.1.2 (g 48, 16) (by simp [blksAt])
  have h49 := (hA.p.1.2 (g 49, 544) (by simp [blksAt])).1
  have hform := inline_form hA hm hb0 hoi (rk := 10) (rl := 11) (n := 2) h10 h11 (by decide) h48 h48a hks hinl hlen
  rw [hkv hA.p.2, hf] at hform
  have hform' : FormAt st1.data.dmem (off (fr0 m0) oi) f (some (.mk (g 49) [(⟨2, g 48⟩, ns, eNew 1 0 0)] [])) := by
    rw [off]; exact hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨2, g 48⟩, ns, eNew 1 0 0)] [])) = [(g 49, 544), (g 48, 8 * 2)] :=
    Term.leaf_blocks _ _ (by decide) _
  have hF2 := GFacts.addForm hF (by
    rw [hfb, List.append_nil]
    exact List.Perm.swap _ _ []) hform' fun _ =>
      height_has hA hm hb0 hoi (List.all_eq_true.mp hinl _ (by simp [formW]))
  -- `Form::default()` at the frame's `os`
  have hwe := List.all_eq_true.mp hempty
  have e0 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 os) 0 :=
    usize_has hA hm (hwe ⟨0, os, 8, .lit 0⟩ (by simp)) hb0 (by simp only; omega)
  have e16 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 (os + 16)) 0 :=
    usize_has hA hm (hwe ⟨0, os + 16, 8, .lit 0⟩ (by simp)) hb0 (by simp only; omega)
  have hempty' : FormAt st1.data.dmem (off (fr0 m0) os) ({} : FormRs) none := by
    refine ⟨e0, ?_, rfl⟩
    rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact e16
  have hF3 := GFacts.addForm (pad' := []) hF2 List.Perm.nil hempty' fun h => absurd h hos0
  have hF4 : GFacts rt σ0 m0 7 { r0 with fs := fsk ++ [(os, ({} : FormRs)), (ox, f2)] } [] g st1.data :=
    GFacts.perm hF3 hperm
  refine g_formAdd (rk := { r0 with fs := fsk }) hadd hSr hpre hA0 hB0 (take_rsG _) (le_refl _)
    (by rw [hBr]; exact (take_rsG _).symm) rfl hBal hBb hbn FormRs.empty_sorted hA hm hpc hF4
    (fun s hat j hj b sz hb i hi => ?_) hrod hw3 hwp hok hcv hr1 hr2 hr3 hr4 hrec hrec2
    (fun _ => ⟨.inr ⟨by rw [off]; exact e0, hf2⟩, le_trans (FormRs.add_length_le _ _)
      (by show 0 + f2.terms.length ≤ 11; omega)⟩) hg
  -- the born regions: the result's buffer, and the inline form's two blocks, now the record's at `oi`
  have hj : j = 6 ∨ j = 10 ∨ j = 11 := by simpa [cutG] using hj
  obtain ⟨-, -, -, hl', hfs'⟩ := hat
  obtain ⟨idx, hidx, he⟩ := List.getElem_of_mem hfsk
  have hf0 := (hfs' idx hidx (by rw [hl']; exact hidx)).1
  rw [he] at hf0
  have hin : ∀ x ∈ [(g 49, 544), (g 48, 8 * 2)], ∀ i < x.2,
      InRegions ([] ++ (r0.rb g ++ s.blocks { r0 with fs := fsk })) (x.1 + BitVec.ofNat 64 i) :=
      fun x hx i hi => by
    obtain ⟨y, hy, hya⟩ := FormAt.leaf_bytes hform' h49 (by decide) hf0 x hx i hi
    refine ⟨y, List.mem_append_right _ (List.mem_append_right _ ?_), hya⟩
    simp only [GShape.blocks, List.mem_append, List.mem_flatMap]
    exact .inr ⟨_, List.getElem_mem _, hy⟩
  rcases hj with rfl | rfl | rfl
  · rw [h6, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact GRecs.rb_born (by rw [hbuf]; exact hi)
  · rw [h10, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hin (g 48, 8 * 2) (List.mem_cons_of_mem _ List.mem_cons_self) i hi
  · rw [h11, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hin (g 49, 544) List.mem_cons_self i hi

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
