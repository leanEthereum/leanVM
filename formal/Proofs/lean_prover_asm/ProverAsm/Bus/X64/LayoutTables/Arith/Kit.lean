module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Cols
public import ProverAsm.Bus.X64.LayoutTables.Recs.Malloc
public import ProverAsm.Bus.X64.LayoutTables.Recs.New
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Form
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Kit

/-!
# `flushes_arith`: the steps every cut shares

A cut `mk … bl` has the standard regions, then the blocks `bl` (base ghost, bytes) the code is filling, born
(`mk_blkIn`). From such a cut: a leaf and a `malloc` (`a_mal`), and a one-term form built inline made a record, its
regions dropped (`a_inline`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP blksAt formW leafW keyW hasWord wroteLen
  inline_form usize_has)

set_option Elab.async false

@[expose] public section

/-- **A cut's regions from 9 on are its blocks `bl` (base ghost, bytes), born.** -/
theorem mk_blkIn [Kraken.Labels] {c : Cut2} {bl : List (Nat × Nat)} (hrs : c.rs = rs0 ++ bl)
    (hborn : ∀ q < bl.length, 9 + q ∈ c.born) (hb9 : ∀ j ∈ c.born, 9 ≤ j) {g : Nat → BitVec 64}
    {L : List (BitVec 64 × Nat)}
    (hL : ∀ x ∈ blksAt bl g, x ∈ L) : BlkIn 9 c g L := by
  intro j hj' b sz hb
  have hj : 9 ≤ j := hj'.elim id (hb9 j)
  have hb' : ((rs0 ++ bl)[j]?).map (fun p => (g p.1, p.2)) = some (b, sz) := by
    rw [← hrs]; exact (Cut.regions_get c.toCut g j).symm.trans hb
  have hl9 : rs0.length = 9 := rfl
  rw [List.getElem?_append_right (by omega), hl9] at hb'
  obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.mp hb'
  refine ⟨?_, fun i hi => ⟨(b, sz), hL _ ?_, inRange_add hi⟩⟩
  · obtain ⟨q, rfl⟩ : ∃ q, j = 9 + q := ⟨j - 9, by omega⟩
    refine hborn q ?_
    rcases Nat.lt_or_ge q bl.length with h | h
    · exact h
    · rw [show 9 + q - 9 = q by omega, List.getElem?_eq_none h] at hp; cases hp
  · rw [← hpe]
    exact List.mem_map.mpr ⟨p, List.mem_of_getElem? hp, rfl⟩

/-- More blocks hold a cut's regions from `N` on. -/
theorem blkIn_mono [Kraken.Labels] {N : Nat} {c : Cut2} {g : Nat → BitVec 64} {L L' : List (BitVec 64 × Nat)}
    (h : BlkIn N c g L) (hL : ∀ x ∈ L, x ∈ L') : BlkIn N c g L' := fun j hj b sz hb =>
  ⟨(h j hj b sz hb).1, fun i hi => by
    obtain ⟨x, hx, hxa⟩ := (h j hj b sz hb).2 i hi
    exact ⟨x, hL x hx, hxa⟩⟩

/-- The ghosts from 31 kept. -/
theorem GA.keep {n : Nat} {g g' : Nat → BitVec 64} (h : GA n g) (hg : ∀ i < n, g' (31 + i) = g (31 + i)) :
    GA n g' := fun i hi => (hg i hi).trans (h i hi)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {mul : Bool} {m0 : MachineData}

/-- **The columns' ghosts across a call** that neither results in nor substitutes them. -/
theorem GA.gC {n : Nat} {g : Nat → BitVec 64} (h : GA n g) {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {c : Cut2} {d d2 : MachineData}
    (hx : ∀ i < n, (exOf res resM).contains (31 + i) = false ∧ σs.lookup (31 + i) = none) :
    GA n (gC σs res resM (c.envAt k g d) d2) := fun i hi => by
  rw [gC_gok σs res resM _ d2 (31 + i) (hx i hi).1, sv, (hx i hi).2]
  exact h i hi

/-- **A leaf and `malloc(sz)`**, from a cut `A` (blocks `pad`, the regions from 9 on) to `B`: `HMal`, its result
ghost `j`, the ghosts' facts `P` becoming `Q`. -/
theorem a_mal (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S) (h : FlushesArithPre rt S σ0 mul m0)
    {A B : Cut2} (hAs : Std A = true) {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    (hBb : B.bounds = []) {P : (Nat → BitVec 64) → Prop} {r : GRecs}
    {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtA k S σ0 m0 A (Held rt σ0 m0 688 P r (padF g)) g st)
    (hbl : ∀ L, (∀ x ∈ padF g, x ∈ L) → BlkIn 9 A g L) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i))
    {σs : List (Nat × Sym)} {j : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [(.rax, j)] [] A B p Sy lim [] [] = true) (hwo : WriteOk 9 [] A lim = true)
    (hcv : (A.dirty ++ lim ++ []).all (coveredP σs (exOf [(.rax, j)] []) A B 9) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {sz : Nat} (hrdi : Sy.reg .rdi = some (.lit sz)) (hsz : sz < 2 ^ 64)
    (h8 : 8 ≤ sz) (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec : RecsIn 688 r)
    (hj : ∀ d2, gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax)
    (hpad : ∀ d2, padF (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) = padF g)
    {Q : (Nat → BitVec 64) → Prop} (hP : ∀ d2, P g → Q (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', AtA k S σ0 m0 B (fun g' d => HMal rt σ0 m0 688 Q r (padF g') j sz g' d) g' st2) st1 := by
  have hC := ctx h (by omega)
  have hstd := (std_cut h hC hA hAs).regsOk
  have hF := Held.leaf hC hA hA.p hstd (hbl _ fun _ h => h) hm (callOk2_within hok) hwo hun hrec
  exact held_malloc hmal hC hSr hBl hBal hA hstd hm hpc hF
    (fun s _ => hbl _ fun x hx => List.mem_append_left _ hx) hok hcv hrsp
    (by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]; exact Nat.mod_eq_of_lt hsz) h8 hrec
    (fun d2 q hq => by rw [hBb] at hq; cases hq) hj hpad fun d2 => hP d2 hF.2.1

/-- **A one-term form built inline made a record**, from a cut `A` to `B`: the leaf writes the form at the frame's
`o`, its leaf in region `rl` and its key, the columns `ks`, in region `rk` (both blocks the code is filling); the
edge drops them, now the record's, of height `0`. -/
theorem a_inline (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {A B : Cut2} (hAs : Std A = true) {p : Nat}
    (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBb : B.bounds = [])
    {P : (Nat → BitVec 64) → Prop} {r : GRecs} {pad pad0 : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 A (Held rt σ0 m0 688 P r pad) g st) (hbl : BlkIn 9 A g pad)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 [] A B p Sy lim = true)
    (hw : writesWithin Sy lim = true) (hwo : WriteOk 9 [] A lim = true)
    (hcv : (A.dirty ++ lim).all (coveredP [] [] A B 9) = true)
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec : RecsIn 688 r)
    {o rk rl n : Nat} {bk bl : BitVec 64} (ho : o + 24 ≤ 696) (hbk : (A.regions g)[rk]? = some (bk, 8 * n))
    (hblr : (A.regions g)[rl]? = some (bl, 544)) (hn : n < 2 ^ 63) (hn0 : n ≠ 0) (hpk : (bk, 8 * n) ∈ pad)
    {ks : List Sym} (hks : ks.length = n)
    (hwr : (formW o rl ++ (leafW rl rk n).take 7 ++ keyW rk ks).all (hasWord A Sy) = true)
    (hlen : wroteLen Sy rl = true) (hp : pad.Perm ([(bl, 544), (bk, 8 * n)] ++ pad0)) :
    AtA k S σ0 m0 B (Held rt σ0 m0 688 P
      { r with fs := r.fs ++ [(o, .term (ks.map fun s => (s.eval (A.envAt k g st.data)).toNat) (eNew 1 0 0))] } pad0)
      g st' := by
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hAs).regsOk
  have hF := Held.leaf hC hA hA.p hstd hbl hm hw hwo hun hrec
  have hb0 := hstd.frame' (k := k) (d := st.data)
  obtain ⟨hbk0, hbk8⟩ := hF.2.2.1 _ hpk
  have hform := inline_form hA hm hb0 (o := o) ho (rk := rk) (rl := rl) (n := n) hbk hblr hn hbk0 hbk8 hks hwr hlen
  have hfb : formBlocks (some (Node.mk bl [(⟨n, bk⟩, ks.map fun s => (s.eval (A.envAt k g st.data)).toNat,
      eNew 1 0 0)] [])) = [(bl, 544), (bk, 8 * n)] := Term.leaf_blocks _ _ hn0 _
  -- its height `0`, the form's second word
  have hht : HeightsAt st'.data.dmem (off (frB 688 m0) o) 1 0 := fun i hi => by
    obtain rfl : i = 0 := by omega
    have hu := usize_has hA hm (List.all_eq_true.mp hwr ⟨0, o + 8, 8, .lit 0⟩
      (List.mem_append_left _ (List.mem_append_left _ (by simp [formW])))) hb0 (by show o + 8 + 8 ≤ 696; omega)
    refine ⟨0, ?_, le_refl _⟩
    rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hu
  have hF2 := hF.addForm (o := o) (by rw [hfb]; exact hp) hform (fun _ => hht)
  obtain ⟨-, -, -, σ, s, -, -, hnb, -⟩ := hA.p
  exact held_edge hBl hBal hA hnb (blkIn_mono hbl fun x hx => List.mem_append_left _ hx) hm hpc hok hcv
    (fun q hq => by rw [hBb] at hq; cases hq) hF2

end

end

end ProverAsm.Bus.X64.LayoutTables.Arith
