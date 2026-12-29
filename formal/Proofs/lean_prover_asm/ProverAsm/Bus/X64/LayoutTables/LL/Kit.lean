module

public import ProverAsm.Bus.X64.LayoutTables.LL.Entry
public import ProverAsm.Bus.X64.LayoutTables.Recs.Malloc
public import ProverAsm.Bus.X64.LayoutTables.Recs.Move
public import ProverAsm.Bus.X64.LayoutTables.Recs.New
public import ProverAsm.Bus.X64.LayoutTables.Recs.Pure

/-!
# `layout_limb`: the steps its cuts share

The records (`rL`: forms on the frame, those at `hz` of height `0`), and the steps: a leaf that keeps or moves the
records then an edge (`l_edge`), `malloc` (`l_mal`), its null test (`l_blk`), a one-term form built inline made a
record (`l_inline`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.LL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP live_pairwise movedOk formW leafW keyW
  hasWord wroteLen)

set_option Elab.async false

@[expose] public section

/-- The records: the forms `fs` on the frame, those at `hz` of height `0`. -/
abbrev rL (fs : List (Nat × FormRs)) (hz : List Nat := []) : GRecs := { ts := [], fs := fs, hz := hz, buf := false }

theorem recs_rL (fs : List (Nat × FormRs)) (hz : List Nat) : (rL fs hz).recs = fs.map fun f => (f.1, 24) := by
  simp [GRecs.recs]

theorem recsIn_rL {fs : List (Nat × FormRs)} {hz : List Nat} (h : ∀ q ∈ fs, q.1 + 24 ≤ 552) :
    RecsIn 544 (rL fs hz) := by
  intro q hq
  rw [recs_rL] at hq
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
  exact h f hf

/-- More blocks hold a cut's regions from `N` on. -/
theorem blkIn_mono [Kraken.Labels] {N : Nat} {c : Cut2} {g : Nat → BitVec 64} {L L' : List (BitVec 64 × Nat)}
    (h : BlkIn N c g L) (hL : ∀ x ∈ L, x ∈ L') : BlkIn N c g L' := fun j hj b sz hb =>
  ⟨(h j hj b sz hb).1, fun i hi => by
    obtain ⟨x, hx, hxa⟩ := (h j hj b sz hb).2 i hi
    exact ⟨x, hL x hx, hxa⟩⟩

/-- A cut with no region past `N` and none born holds its blocks in any list. -/
theorem blkIn_short [Kraken.Labels] {N : Nat} {c : Cut2} (h : c.rs.length ≤ N) (hb0 : c.born = [])
    {g : Nat → BitVec 64} {L : List (BitVec 64 × Nat)} : BlkIn N c g L := fun j hj b sz hb => by
  have := regions_lt (B := c.toCut) hb
  rw [hb0] at hj
  simp only [List.not_mem_nil, or_false] at hj
  omega

/-- **A cut's regions from 7 on are its blocks `bl`, born.** -/
theorem mk_blkIn7 [Kraken.Labels] {c : Cut2} {bl : List (Nat × Nat)} (hrs : c.rs = rs0 ++ bl)
    (hborn : ∀ q < bl.length, 7 + q ∈ c.born) (hb7 : ∀ j ∈ c.born, 7 ≤ j) {g : Nat → BitVec 64}
    {L : List (BitVec 64 × Nat)} (hL : ∀ x ∈ bl.map (fun p => (g p.1, p.2)), x ∈ L) : BlkIn 7 c g L := by
  intro j hj' b sz hb
  have hj : 7 ≤ j := hj'.elim id (hb7 j)
  have hb' : ((rs0 ++ bl)[j]?).map (fun p => (g p.1, p.2)) = some (b, sz) := by
    rw [← hrs]; exact (Cut.regions_get c.toCut g j).symm.trans hb
  have hl7 : rs0.length = 7 := rfl
  rw [List.getElem?_append_right (by omega), hl7] at hb'
  obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.mp hb'
  refine ⟨?_, fun i hi => ⟨(b, sz), hL _ ?_, inRange_add hi⟩⟩
  · obtain ⟨q, rfl⟩ : ∃ q, j = 7 + q := ⟨j - 7, by omega⟩
    refine hborn q ?_
    rcases Nat.lt_or_ge q bl.length with h | h
    · exact h
    · rw [show 7 + q - 7 = q by omega, List.getElem?_eq_none h] at hp; cases hp
  · rw [← hpe]
    exact List.mem_map.mpr ⟨p, List.mem_of_getElem? hp, rfl⟩

/-- `At2` with other facts that hold at its state. -/
theorem _root_.NativeRustcX64.Sym.Cfg.At2.withP [Host] {k : Nat} {σ0 : RtState} {m0 : MachineData} {fsz : Nat}
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz Out H c P g st (rtRel σ0.own)) (h : P' g st.data) :
        At2 k m0 fsz Out H c P' g st (rtRel σ0.own) :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, h⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {e o miss : Option Nat} {m0 : MachineData}

/-- **A leaf that keeps the records or moves them (`ρ`)**, from a `Std` cut. -/
theorem l_leaf (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {c : Cut2} (hc : Std c = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 c P0 g st) (h22 : MissG m0 g) {P : (Nat → BitVec 64) → Prop} {fs : List (Nat × FormRs)}
    {hz : List Nat} {pad : List (BitVec 64 × Nat)} (hF : Held rt σ0 m0 544 P (rL fs hz) pad g st.data)
    (hbl : BlkIn 7 c g pad) {Sy : SState} {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hwo : WriteOk 7 [] c lim = true)
    (ρ : Nat → Nat) (hmv : ((fs.map Prod.fst).all fun o => movedRe c Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 552 ∧ ρ q.1 + 24 ≤ 552) (hz' : ∀ q ∈ fs, ρ q.1 ∈ hz → q.1 ∈ hz) :
    Held rt σ0 m0 544 P (rL (fs.map fun q => (ρ q.1, q.2)) hz) pad g d1 := by
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hc h22).regsOk
  exact Held.leafRe hC hA hF hstd hbl hm hw hwo (by simp [GRecs.recs]) (by intro q hq; simp [GRecs.recs] at hq) ρ
    hmv hfr hz'

/-- **A leaf that keeps or moves the records, then an edge** from `A` to `B` (the blocks `pad` kept). -/
theorem l_edge (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {A B : Cut2} (hAs : Std A = true) {p : Nat}
    (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) {P Q : (Nat → BitVec 64) → Prop} {fs : List (Nat × FormRs)}
    {hz : List Nat} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 A (fun g d => Held rt σ0 m0 544 P (rL fs hz) pad g d) g st) (h22 : MissG m0 g)
    (hbl : BlkIn 7 A g pad) {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs A B p Sy lim = true) (hw : writesWithin Sy lim = true) (hwo : WriteOk 7 [] A lim = true)
    (hcv : (A.dirty ++ lim).all (coveredP σs [] A B 7) = true)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σs (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (ρ : Nat → Nat) (hmv : ((fs.map Prod.fst).all fun o => movedRe A Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 552 ∧ ρ q.1 + 24 ≤ 552) (hz' : ∀ q ∈ fs, ρ q.1 ∈ hz → q.1 ∈ hz)
    (hQ : P g → Q (gOf σs (A.envAt k g st.data))) :
    AtLL k S σ0 m0 B (fun g d => Held rt σ0 m0 544 Q (rL (fs.map fun q => (ρ q.1, q.2)) hz) pad g d)
      (gOf σs (A.envAt k g st.data)) st' := by
  have hF' := l_leaf h hS hAs hA h22 hA.p hbl hm hw hwo ρ hmv hfr hz'
  obtain ⟨-, -, -, σ, s, -, -, hnb, -⟩ := hA.p
  obtain ⟨hdf, hP, hpk, rest⟩ := hF'
  exact held_edge hBl hBal hA hnb (blkIn_mono hbl fun x hx => List.mem_append_left _ hx) hm hpc hok hcv hbd
    ⟨hdf, hQ hP, hpk, rest⟩

/-- **A leaf that keeps the records, then `malloc(sz)`**, from a cut `A` (blocks `padF g`) to `B`: `HMal`, its
result ghost `j`. -/
theorem l_mal (hmal : MallocSpec rt Sr) (hSr : Sr + 544 ≤ S) (h : LayoutLimbPre rt S σ0 e o miss m0)
    {A B : Cut2} (hAs : Std A = true) {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {P : (Nat → BitVec 64) → Prop} {fs : List (Nat × FormRs)} {hz : List Nat}
    {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 A (fun g d => Held rt σ0 m0 544 P (rL fs hz) (padF g) g d) g st) (h22 : MissG m0 g)
    (hbl : ∀ L, (∀ x ∈ padF g, x ∈ L) → BlkIn 7 A g L) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i))
    {σs : List (Nat × Sym)} {j : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [(.rax, j)] [] A B p Sy lim [] [] = true) (hwo : WriteOk 7 [] A lim = true)
    (hcv : (A.dirty ++ lim ++ []).all (coveredP σs (exOf [(.rax, j)] []) A B 7) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {sz : Nat} (hrdi : Sy.reg .rdi = some (.lit sz)) (hsz : sz < 2 ^ 64)
    (h8 : 8 ≤ sz) (hun : ((fs.map Prod.fst).all fun o => untouched Sy 0 o 24) = true)
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 552)
    (hbd : ∀ d2, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) d2)).toNat < q.2)
    (hj : ∀ d2, gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax)
    (hpad : ∀ d2, padF (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) = padF g)
    {Q : (Nat → BitVec 64) → Prop} (hP : ∀ d2, P g → Q (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', AtLL k S σ0 m0 B
      (fun g' d => HMal rt σ0 m0 544 Q (rL fs hz) (padF g') j sz g' d) g' st2) st1 := by
  have hC := ctx h (by omega)
  have hstd := (std_cut h hC hA hAs h22).regsOk
  have hF := l_leaf h (by omega) hAs hA h22 hA.p (hbl _ fun _ h => h) hm (callOk2_within hok) hwo id
    (List.all_eq_true.mpr fun o ho => by
      have := List.all_eq_true.mp hun o ho
      simp [movedRe, movedOk, this]) (fun q hq => ⟨hfr q hq, hfr q hq⟩) (fun _ _ h => h)
  rw [show (fs.map fun q => (id q.1, q.2)) = fs by simp] at hF
  exact held_malloc hmal hC hSr hBl hBal hA hstd hm hpc hF (fun s _ => hbl _ fun x hx => List.mem_append_left _ hx)
    hok hcv hrsp (by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]; exact Nat.mod_eq_of_lt hsz) h8
    (recsIn_rL hfr) hbd hj hpad (fun d2 => hP d2 hF.2.1)

/-- **The null test after `malloc`**, from `A` to `B`: a block is `B`'s last region. -/
theorem l_blk (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {A B : Cut2} (hAs : Std A = true)
    {j sz : Nat} (hBr : B.rs = A.rs ++ [(j, sz)]) (hBborn : A.rs.length ∈ B.born) (hBal : B.aliases = [])
    (hpos : ∀ q ∈ A.rs, 0 < q.2) (hsz : 0 < sz) {P : (Nat → BitVec 64) → Prop} {fs : List (Nat × FormRs)}
    {hz : List Nat} {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 A (fun g d => HMal rt σ0 m0 544 P (rL fs hz) (padF g) j sz g d) g st) (h22 : MissG m0 g)
    (hnz : g j ≠ 0) (hbl : BlkIn 7 A g (padF g)) {Sy : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 [] A B A.rs.length Sy [] = true) (hw : writesWithin Sy [] = true)
    (hcv : (A.dirty ++ []).all (covered [] [] A B) = true)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf [] (A.envAt k g st.data)) st'.data)).toNat < q.2) :
    AtLL k S σ0 m0 B (fun g' d => Held rt σ0 m0 544 P (rL fs hz) (padF g ++ [(g j, sz)]) g' d)
      (gOf [] (A.envAt k g st.data)) st' := by
  have hC := ctx h hS
  exact held_blk (pad := padF g) hC hBr hBborn hBal hpos hsz hA
      ((std_cut h hC hA hAs h22).regsOk) hA.p hnz hbl hm hpc hok hw hcv
    hbd

/-- **A one-term form built inline made a record**, from `A` to `B`: the leaf moves the records (`ρ`) and writes the
form at the frame's `od`, its leaf in region `rl`, its key `ks` in region `rk` (the blocks the code is filling); the
edge drops them. -/
theorem l_inline (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {A B : Cut2} (hAs : Std A = true)
    {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBb : B.bounds = [])
    {P Q : (Nat → BitVec 64) → Prop} {fs : List (Nat × FormRs)} {hz : List Nat}
    {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {pad0 : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtLL k S σ0 m0 A (fun g d => Held rt σ0 m0 544 P (rL fs hz) (padF g) g d) g st) (h22 : MissG m0 g)
    (hbl : BlkIn 7 A g (padF g)) {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs A B p Sy lim = true)
    (hw : writesWithin Sy lim = true) (hwo : WriteOk 7 [] A lim = true)
    (hcv : (A.dirty ++ lim).all (coveredP σs [] A B 7) = true)
    (ρ : Nat → Nat) (hmv : ((fs.map Prod.fst).all fun o => movedRe A Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 552 ∧ ρ q.1 + 24 ≤ 552) (hz' : ∀ q ∈ fs, ρ q.1 ∈ hz → q.1 ∈ hz)
    {od rk rl n : Nat} {bk bl : BitVec 64} (hod : od + 24 ≤ 552) (hodz : od ∉ hz)
    (hbk : (A.regions g)[rk]? = some (bk, 8 * n))
    (hblr : (A.regions g)[rl]? = some (bl, 544)) (hn : n < 2 ^ 63) (hn0 : n ≠ 0) (hpk : (bk, 8 * n) ∈ padF g)
    {ks : List Sym} (hks : ks.length = n)
    (hwr : (formW od rl ++ (leafW rl rk n).take 7 ++ keyW rk ks).all (hasWord A Sy) = true)
    (hlen : wroteLen Sy rl = true) (hp : (padF g).Perm ([(bl, 544), (bk, 8 * n)] ++ pad0))
    (hQ : P g → Q (gOf σs (A.envAt k g st.data))) :
    AtLL k S σ0 m0 B (fun g' d => Held rt σ0 m0 544 Q
      (rL ((fs.map fun q => (ρ q.1, q.2)) ++
        [(od, .term (ks.map fun s => (s.eval (A.envAt k g st.data)).toNat) (eNew 1 0 0))]) hz) pad0 g' d)
      (gOf σs (A.envAt k g st.data)) st' := by
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hAs h22).regsOk
  have hF := l_leaf h hS hAs hA h22 hA.p hbl hm hw hwo ρ hmv hfr hz'
  have hb0 := hstd.frame' (k := k) (d := st.data)
  obtain ⟨hbk0, hbk8⟩ := hF.2.2.1 _ hpk
  have hform := Tables.inline_form hA hm hb0 (o := od) hod (rk := rk) (rl := rl) (n := n) hbk hblr hn hbk0 hbk8
    hks hwr hlen
  have hfb : formBlocks (some (Node.mk bl [(⟨n, bk⟩, ks.map fun s => (s.eval (A.envAt k g st.data)).toNat,
      eNew 1 0 0)] [])) = [(bl, 544), (bk, 8 * n)] := Term.leaf_blocks _ _ hn0 _
  have hF2 := hF.addForm (o := od) (by rw [hfb]; exact hp) hform (fun h' => absurd h' hodz)
  obtain ⟨-, -, -, σ, s, -, -, hnb, -⟩ := hA.p
  obtain ⟨hdf, hP, hpk', rest⟩ := hF2
  exact held_edge hBl hBal hA hnb (blkIn_mono hbl fun x hx => List.mem_append_left _ hx) hm hpc hok hcv
    (fun q hq => by rw [hBb] at hq; cases hq) ⟨hdf, hQ hP, hpk', rest⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.LL
