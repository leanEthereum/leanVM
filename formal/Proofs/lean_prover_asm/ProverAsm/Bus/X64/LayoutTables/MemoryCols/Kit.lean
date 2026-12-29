module

public import ProverAsm.Bus.X64.LayoutTables.MemoryCols.Facts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Col2

/-!
# `Flushes::memory_cols`: a limb's steps

For any limb, a step from a cut `A` to a cut `B`: `malloc` (`mal_step`), its null test (`blk_step`), the column read
(`col_read`), a leaf written that is not yet a form, with the zero leaf to free (`node_step`, `XN`), the free
(`free_step`), the form's words written (`form_step`); `constant(0)` as a form (`zero_edge`). In each of the last two
the other forms may move (`ρ`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.MemoryCols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Memory
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape PadOk coveredP hasWord wroteLen usize_has col_term leafW
  keyW constW formWr inline_constE constNode constNode_blocks)
open ProverX64V3Clmul.Verifier.FlushesMemoryCols

set_option Elab.async false

@[expose] public section

/-- `alloc::handle_alloc_error`. -/
abbrev allocErrLabel : Label := "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error"

/-- The node of `col(c, 0)`: its leaf `l`, its key's buffer `b`. -/
abbrev nd (l b : BitVec 64) (c : Nat) : Node := .mk l [(⟨1, b⟩, [c], eNew 1 0 0)] []

/-- **A leaf written that is no form yet**, besides the records `r`. -/
def XN [Kraken.Labels] (m0 : MachineData) (r : GRecs) (s : GShape) (l b : BitVec 64) (c : Nat) (d : MachineData) :
    Prop :=
  GAt r d.dmem (frB 224 m0) s ∧ NodeAt d.dmem 0 none (nd l b c)

/-- The ghosts at the free of the zero leaf `y`: it is ghost 41, the new leaf ghost 42. -/
def PN (cs : List Nat) (m0 : MachineData) (y l : BitVec 64) (g : Nat → BitVec 64) : Prop :=
  PC cs m0 g ∧ g 41 = y ∧ g 42 = l

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {fA : FormRs}
  {tA : Option Node} {cs : List Nat} {m0 d1 : MachineData} {A B : Cut2}

/-- **A cut with its aliases.** -/
theorem with_alias {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 224 S σ0 m0 c P g st) {al : List (Sym × Nat × Int)}
    (hal : ∀ q ∈ al, q.1.eval (c.envAt k g st.data) =
      (c.envAt k g st.data).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    AtF k 224 S σ0 m0 { c with aliases := al } P g st :=
  ⟨hA.pc, hA.fixed, hA.wf, { hA.m with aliases := fun x r o h => hal (x, r, o) (mem_of_lookup h) }, hA.kept, hA.frame,
    hA.outer, hA.born, hA.p⟩

/-- The ghosts' facts at a `malloc`'s return. -/
theorem hmal_ghosts {P : (Nat → BitVec 64) → Prop} {r : GRecs} {pad : List (BitVec 64 × Nat)} {j n : Nat}
    {g : Nat → BitVec 64} {d : MachineData} (h : HMal rt σ0 m0 224 P r pad j n g d) : P g := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h.2.1

/-- **The null test of a `malloc`**, from `A` to `B`: a null block stops at `handle_alloc_error`; a block is `B`'s last
region. -/
theorem blk_step (hp : Placed code k) (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) (hS : 224 ≤ S)
    {j sz n : Nat} {S0 S1 : SState}
    (hw : run code (jumpTable code) cuts A.i A.S = some
      [⟨[(.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0), true)], S0, .call allocErrLabel n⟩,
        ⟨[(.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0), false)], S1, .at B.i⟩])
    (hret : A.ret = n) (hAs : Std A = true) (hBr : B.rs = A.rs ++ [(j, sz)]) (hBborn : A.rs.length ∈ B.born)
    (hBal : B.aliases = []) (hpos : ∀ q ∈ A.rs, 0 < q.2) (hsz : 0 < sz) {P : (Nat → BitVec 64) → Prop}
    (hP : ∀ g, P g → PC cs m0 g) {r : GRecs} {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    (hbl : ∀ g, BlkIn 8 A g (padF g)) (hok : edgeOk2 [] A B A.rs.length S1 [] = true)
    (hcv : (A.dirty ++ []).all (covered [] [] A B) = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 224 S σ0 m0 A (fun g d => HMal rt σ0 m0 224 P r (padF g) j sz g d) g st)
    (hbd : ∀ d, ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g d)).toNat < q.2) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 224 S σ0 m0 B
      (fun g d => Held rt σ0 m0 224 P r (padF g ++ [(g j, sz)]) g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) hw ⟨by rw [← hret]; rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  have hnz : g j ≠ 0 := fun h0 => by
    have := (zero_test (.var j) hc.1).mpr h0
    cases this
  have hB := held_blk (A := A) (B := B) (ctxK h hS) hBr hBborn hBal hpos hsz hA
    (regsK h hS hA hAs (hP _ (hmal_ghosts hA.p))) hA.p hnz (hbl g) hm hpc hok (edgeOk2_within hok) hcv (hbd _)
  exact ⟨_, hB.reP hB.p⟩

/-- **A leaf and `malloc(sz)`**, from `A` to `B`. -/
theorem mal_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 224 ≤ S)
    (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) {j sz p : Nat} {Sy : SState}
    (hw : run code (jumpTable code) cuts A.i A.S = some [⟨[], Sy, .call "malloc" B.i⟩]) (hret : A.ret = B.i)
    (hAs : Std A = true) (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBb : B.bounds = [])
    {P Q : (Nat → BitVec 64) → Prop} (hP : ∀ g, P g → PC cs m0 g) {r : GRecs}
    {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} (hbl : ∀ g L, (∀ x ∈ padF g, x ∈ L) → BlkIn 8 A g L)
    {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [(.rax, j)] [] A B p Sy lim [] [] = true) (hwo : WriteOk 8 [] A lim = true)
    (hcv : (A.dirty ++ lim ++ []).all (coveredP σs (exOf [(.rax, j)] []) A B 8) = true)
    (hr : Sy.reg .rsp = some (.ptr 0 0) ∧ Sy.reg .rdi = some (.lit sz)) (hsz : sz < 2 ^ 64) (h8 : 8 ≤ sz)
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec : RecsIn 224 r) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtF k 224 S σ0 m0 A (fun g d => Held rt σ0 m0 224 P r (padF g) g d) g st)
    (hj : ∀ d2, gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax)
    (hpad : ∀ d2, padF (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) = padF g)
    (hQ : ∀ d2, P g → Q (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 224 S σ0 m0 B
      (fun g d => HMal rt σ0 m0 224 Q r (padF g) j sz g d) g' st') st := by
  have hS : 224 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) hw ⟨by rw [← hret]; rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact a_mal (padF := padF) (A := A) (B := B) (N := 8) hmal (ctxK h hS) hSr hBl hBal hBb (hA.reP hA.p)
    (regsK h hS hA hAs (hP _ hA.p.2.1)) (hbl g) hm hpc hok hwo hcv hr.1 hr.2 hsz h8 hun hrec hj hpad hQ

/-! ## A column's leaf -/

/-- **The leaf of `col(c, 0)` in memory**, from its words and its key's: the leaf is region 10, the key region 9. -/
theorem node_at {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 224 S σ0 m0 A P g st) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy d1)
    (hbk : (A.regions g)[9]? = some (g 51, 8)) (hbl : (A.regions g)[10]? = some (g 52, 544)) (hk0 : g 51 ≠ 0)
    (hk8 : (g 51).toNat % 8 = 0)
    (hw : ((leafW 10 9 1).take 7 ++ keyW 9 [.var 40]).all (hasWord A Sy) = true) (hlen : wroteLen Sy 10 = true) :
    NodeAt d1.dmem 0 none (nd (g 52) (g 51) (g 40).toNat) := by
  have hnwl := hA.wf.noWrap 10 (g 52) 544 hbl
  have hW : ∀ w ∈ (leafW 10 9 1).take 7 ++ keyW 9 [.var 40], hasWord A Sy w = true := List.all_eq_true.mp hw
  have hpk : (Sym.ptr 9 0).eval (A.envAt k g st.data) = g 51 := by
    show (A.envAt k g st.data).base 9 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hbk]
    exact BitVec.add_zero _
  have hlit : ∀ v : Nat, v < 2 ^ 64 → ((Sym.lit v).eval (A.envAt k g st.data)).toNat = v := fun v hv => by
    show (BitVec.ofNat 64 v).toNat = v
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  have lw : ∀ (off : Nat) (v : Sym), off + 8 ≤ 544 → (⟨10, off, 8, v⟩ : Write) ∈ (leafW 10 9 1).take 7 →
      UsizeAt d1.dmem (g 52 + BitVec.ofNat 64 off) (v.eval (A.envAt k g st.data)).toNat := fun off v hoff hmem =>
    usize_has (w := ⟨10, off, 8, v⟩) hA hm (hW _ (List.mem_append_left _ hmem)) hbl hoff
  have l0 := lw 0 (.lit 0) (by omega) (by simp [leafW])
  have l8 := lw 8 (.lit 1) (by omega) (by simp [leafW])
  have l16 := lw 16 (.ptr 9 0) (by omega) (by simp [leafW])
  have l24 := lw 24 (.lit 1) (by omega) (by simp [leafW])
  have l272 := lw 272 (.lit 1) (by omega) (by simp [leafW])
  have l280 := lw 280 (.lit 0) (by omega) (by simp [leafW])
  have l288 := lw 288 (.lit 0) (by omega) (by simp [leafW])
  rw [hlit _ (by decide)] at l0 l8 l24 l272 l280 l288
  rw [hpk] at l16
  have kw := usize_has (w := ⟨9, 0, 8, .var 40⟩) hA hm (hW _ (by simp [keyW])) hbk (by decide)
  have hl538 : ∀ t < 2, d1.dmem.get? (g 52 + BitVec.ofNat 64 (538 + t)) = some (byteOf (BitVec.ofNat 64 1) t) :=
    fun t ht => by
      have := bytes_at hm hbl (off := 538) (by omega) (w := 2) (v := .lit 1) (fun t ht => by
        have := List.all_eq_true.mp hlen t (List.mem_range.mpr ht)
        simpa using this) t ht
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have hnv : NoWrap (g 52 + BitVec.ofNat 64 272) 24 := by
    unfold NoWrap at hnwl ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hv : EsAt d1.dmem (g 52 + BitVec.ofNat 64 272) [eNew 1 0 0] := esAt_of_limbs hnv fun j => match j with
    | ⟨0, _⟩ => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact l272
    | ⟨1, _⟩ => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact l280
    | ⟨2, _⟩ => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact l288
  refine Term.leafAt (d := d1.dmem) (a := g 52) (key := ⟨1, g 51⟩) (ks := [(g 40).toNat]) (v := eNew 1 0 0) l0
    ⟨⟨l8, by rw [Term.off_add]; exact l16, by rw [Term.off_add]; exact l24, le_refl _,
    show (1 : Nat) < 2 ^ 63 by decide, hk0, hk8⟩,
      fun i hi => ?_⟩ hv hl538
  obtain rfl : i = 0 := by simp only [List.length_singleton] at hi; omega
  exact kw

/-- **The leaf written**, from `A` (the zero leaf, the key, the leaf) to `B`: the blocks are the method's. -/
theorem node_step (hp : Placed code k) (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) (hS : 224 ≤ S)
    {Sy : SState} (hw : run code (jumpTable code) cuts A.i A.S = some [⟨[], Sy, .at B.i⟩]) (hAs : Std A = true)
    (hAr : A.rs = rs0 ++ [(50, 544), (51, 8), (52, 544)]) (hAb : A.born = [8, 9, 10]) (hBl : B.rs.length ≤ 8)
    (hBal : B.aliases = []) (hBb : B.bounds = []) {r : GRecs}
    (hok : edgeOk2 [(41, .ptr 8 0), (42, .ptr 10 0)] A B 8 Sy [(10, 0, 544)] = true)
    (hwo : WriteOk 8 [] A [(10, 0, 544)] = true)
    (hcv : (A.dirty ++ [(10, 0, 544)]).all (coveredP [(41, .ptr 8 0), (42, .ptr 10 0)] [] A B 8) = true)
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec : RecsIn 224 r)
    (hwr : ((leafW 10 9 1).take 7 ++ keyW 9 [.var 40]).all (hasWord A Sy) = true) (hlen : wroteLen Sy 10 = true)
    {c : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 224 S σ0 m0 A (fun g d => Held rt σ0 m0 224 (fun g => PC cs m0 g ∧ (g 40).toNat = c) r
      [(g 50, 544), (g 51, 8), (g 52, 544)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ y l b s g', PadOk [(l, 544), (b, 8)] ∧
      AtF k 224 S σ0 m0 B (Own rt σ0 m0 (PN cs m0 y l) ([(y, 544)] ++ ([(l, 544), (b, 8)] ++ s.blocks r))
        (XN m0 r s l b c)) g' st') st := by
  have hC := ctxK h hS
  have hstd := regsK h hS hA hAs hA.p.2.1.1
  have hbl : BlkIn 8 A g [(g 50, 544), (g 51, 8), (g 52, 544)] :=
    mk_blkIn (rs0 := rs0) (bl := [(50, 544), (51, 8), (52, 544)]) hAr rfl (fun q hq => by
      have hq : q < 3 := hq
      rw [hAb]
      interval_cases q <;> decide) (fun j hj => by
      rw [hAb] at hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      show 8 ≤ j
      omega) fun x hx => hx
  have hreg : ∀ j, (A.regions g)[j]? = ((rs0 ++ [(50, 544), (51, 8), (52, 544)])[j]?).map
      fun p : Nat × Nat => (g p.1, p.2) := fun j => by rw [Cut.regions_get, hAr]
  obtain ⟨-, -, -, σa, sa, -, -, hnba, -⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) hw ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  have hF := Held.leaf hC hA hA.p hstd hbl hm (edgeOk2_within hok) hwo hun hrec
  have hpk := hF.2.2.1
  have hn := node_at hA hm (hreg 9) (hreg 10) (hpk (g 51, 8) (by simp)).1 (hpk (g 51, 8) (by simp)).2 hwr hlen
  obtain ⟨hdf, ⟨hg, hc⟩, -, σ, s, hrt, hperm, hnb, hat⟩ := hF
  rw [hc] at hn
  have hpm : ([(g 50, 544), (g 51, 8), (g 52, 544)] ++ s.blocks r).Perm
      ([(g 50, 544)] ++ ([(g 52, 544), (g 51, 8)] ++ s.blocks r)) := by
    refine List.perm_iff_count.mpr fun a => ?_
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  have hptr : ∀ j : Nat, ∀ x : BitVec 64, ∀ n : Nat, (A.regions g)[j]? = some (x, n) →
      (Sym.ptr j 0).eval (A.envAt k g st.data) = x := fun j x n hb => by
    show (A.envAt k g st.data).base j + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := A.envAt k g st.data) hb]
    exact BitVec.add_zero _
  refine ⟨g 50, g 52, g 51, s, _, fun x hx => hpk x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      tauto), held_edge (N := 8) (p := 8) hBl hBal hA hnba (Arith.blkIn_mono hbl fun x hx => List.mem_append_left _ hx)
    hm hpc hok hcv (fun q hq => by rw [hBb] at hq; cases hq) ⟨hdf, ⟨⟨hg.1, hg.2.1, hg.2.2⟩,
      hptr 8 (g 50) 544 (hreg 8), hptr 10 (g 52) 544 (hreg 10)⟩, σ, hrt, hperm.trans (hpm.append_right _),
      fun x hx => hnb x (hpm.mem_iff.mpr hx), hat, hn⟩⟩

omit [Host] in
/-- `XN` across a change of memory that keeps the blocks and the records' bytes on the frame. -/
theorem XN.move [Kraken.Labels] {r : GRecs} {s : GShape} {l b : BitVec 64} {c : Nat} {d d' : MachineData}
    (hX : XN m0 r s l b c d) (hag : Agree d.dmem d'.dmem ([(l, 544), (b, 8)] ++ s.blocks r))
    (hr : ∀ q ∈ r.recs, Same d.dmem d'.dmem (off (frB 224 m0) q.1) (off (frB 224 m0) q.1) q.2) :
    XN m0 r s l b c d' :=
  ⟨hX.1.move (hag.mono fun x hx => List.mem_append_right _ hx) hr, NodeAt.agree _ hX.2 (hag.mono fun x hx =>
    List.mem_append_left _ (by
      have e : formBlocks (some (nd l b c)) = [(l, 544), (b, 8 * 1)] := Term.leaf_blocks _ _ (by decide) _
      have hx : x ∈ formBlocks (some (nd l b c)) := hx
      rw [e] at hx
      exact hx))⟩

/-- **The free of the zero leaf**, from `A` to `B`. -/
theorem free_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 224 ≤ S)
    (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) {Sy : SState}
    (hw : run code (jumpTable code) cuts A.i A.S = some [⟨[], Sy, .call "free" B.i⟩]) (hret : A.ret = B.i)
    (hAs : Std A = true) (hAl : A.rs.length ≤ 8) (hAb : A.born = []) (hBl : B.rs.length ≤ 8) (hBal : B.aliases = [])
    (hBb : B.bounds = []) (hok : callOk2 [] [] [] A B 8 Sy [(0, 0, 224)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, 224)] ++ []).all (covered [] (exOf [] []) A B) = true)
    (hr : Sy.reg .rsp = some (.ptr 0 0) ∧ Sy.reg .rdi = some (.var 41)) {r : GRecs}
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec : RecsIn 224 r) {y l b : BitVec 64} {s : GShape}
    {c : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 224 S σ0 m0 A (Own rt σ0 m0 (PN cs m0 y l) ([(y, 544)] ++ ([(l, 544), (b, 8)] ++ s.blocks r))
      (XN m0 r s l b c)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 224 S σ0 m0 B (Own rt σ0 m0 (PN cs m0 y l)
      ([(l, 544), (b, 8)] ++ s.blocks r) (XN m0 r s l b c)) g' st') st := by
  have hS : 224 ≤ S := by omega
  have hstd := regsK h hS hA hAs hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) hw ⟨by rw [← hret]; rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine own_free (N := 8) (q := 8) (A := A) (B := B) (x := (y, 544)) (Xr := XN m0 r s l b c) hfree (ctxK h hS) hSr hAl
    hAb hBl hBal hBb hA hstd hm hpc hok hcv hr.1 (.refl _) ((hm.regs .rdi _ hr.2).trans hA.p.2.1.2.1)
    (fun hX hag => hX.move (hag.mono fun x hx => List.mem_append_right _ hx) fun q hq =>
      untouched_same hm (hstd.frame' (k := k) (d := st.data)) (hrec q hq) (List.all_eq_true.mp hun q hq))
    (fun d2 hX hag hfr => hX.move hag fun q hq i hi => ?_) fun _ => rfl
  have := hrec q hq
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hfr _ (by omega)

/-- The new form's words on the frame at `o`: the leaf ghost 42, height `0`, one term. -/
def nodeW (o : Nat) : List Write := [⟨0, o, 8, .var 42⟩, ⟨0, o + 8, 8, .lit 0⟩, ⟨0, o + 16, 8, .lit 1⟩]

/-- **The new leaf a form** at the frame's `o`, the other forms moved by `ρ`, from `A` to `B`. -/
theorem form_step (hp : Placed code k) (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) (hS : 224 ≤ S)
    {Sy : SState} (hw : run code (jumpTable code) cuts A.i A.S = some [⟨[], Sy, .at B.i⟩]) (hAs : Std A = true)
    (hAl : A.rs.length ≤ 8) (hAb : A.born = []) {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    (hBb : B.bounds = []) (hok : edgeOk2 [] A B p Sy [(0, 0, 224)] = true)
    (hwo : WriteOk 8 [] A [(0, 0, 224)] = true)
    (hcv : (A.dirty ++ [(0, 0, 224)]).all (coveredP [] [] A B 8) = true) {fs : List (Nat × FormRs)} (ρ : Nat → Nat)
    (hmv : ((fs.map Prod.fst).all fun o => movedRe A Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 224 + 8 ∧ ρ q.1 + 24 ≤ 224 + 8 ∧ q.1 ∈ [24, 48, 72, 104, 128]) {o : Nat}
    (ho : o + 24 ≤ 224 + 8) (hwr : (nodeW o).all (hasWord A Sy) = true) {y l b : BitVec 64} {s : GShape} {c : Nat}
    (hpk : PadOk [(l, 544), (b, 8)]) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 224 S σ0 m0 A (Own rt σ0 m0 (PN cs m0 y l) ([(l, 544), (b, 8)] ++ s.blocks (rK fs))
      (XN m0 (rK fs) s l b c)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 224 S σ0 m0 B
      (Held rt σ0 m0 224 (PC cs m0) (rK ((fs.map fun q => (ρ q.1, q.2)) ++ [(o, col c 0)])) []) g' st') st := by
  have hC := ctxK h hS
  have hstd := regsK h hS hA hAs hA.p.2.1.1
  have hbl : ∀ L, BlkIn 8 A g L := fun _ => blkIn_none hAl hAb
  have hb0 := hstd.frame' (k := k) (d := st.data)
  obtain ⟨hdf, ⟨hg, -, h42⟩, σ, hrt, hperm, hnb, hat, hn⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) hw ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => .done _ ⟨gOf [] (A.envAt k g st.data), ?_⟩, trivial⟩
  have hH : Held rt σ0 m0 224 (PC cs m0) (rK fs) [(l, 544), (b, 8)] g st.data :=
    ⟨hdf, hg, hpk, σ, s, hrt, hperm, hnb, hat⟩
  have hF := Held.leafRe hC hA hH hstd (hbl _) hm (edgeOk2_within hok) hwo rfl nofun ρ hmv
    (fun q hq => ⟨(hfr q hq).1, (hfr q hq).2.1⟩) fun q hq _ => (hfr q hq).2.2
  -- the leaf, which the walk leaves alone
  have hag : Agree st.data.dmem st1.data.dmem [(l, 544), (b, 8)] := fun p hp => by
    refine (hm.sameOutside_within hA.wf (edgeOk2_within hok)) p fun hf => ?_
    obtain ⟨j, hj, rfl⟩ := fr_cases hC (inLim_fr hC hb0 hf)
    exact frame_not_new hC (fun x hx => hnb x (List.mem_append_left _ hx)) hj hp
  have e : formBlocks (some (nd l b c)) = [(l, 544), (b, 8 * 1)] := Term.leaf_blocks _ _ (by decide) _
  have hn1 : NodeAt st1.data.dmem 0 none (nd l b c) := NodeAt.agree _ hn (hag.mono fun x hx => by
    have hx : x ∈ formBlocks (some (nd l b c)) := hx
    rw [e] at hx
    exact hx)
  have hW := List.all_eq_true.mp hwr
  have f0 := usize_has (w := ⟨0, o, 8, .var 42⟩) hA hm (hW _ (by simp [nodeW])) hb0 (by simp only; omega)
  have f8 := usize_has (w := ⟨0, o + 8, 8, .lit 0⟩) hA hm (hW _ (by simp [nodeW])) hb0 (by simp only; omega)
  have f16 := usize_has (w := ⟨0, o + 16, 8, .lit 1⟩) hA hm (hW _ (by simp [nodeW])) hb0 (by simp only; omega)
  have hform : FormAt st1.data.dmem (off (frB 224 m0) o) (col c 0) (some (nd l b c)) :=
    Term.formAt_words (n := nd l b c) (h42 ▸ f0) f8 f16 hn1 (by rw [← col_term]; simp [FormRs.term])
      (by rw [← col_term]; simp [Term.leaf_entries, FormRs.term])
  have hF2 := hF.addForm (o := o) (pad' := []) (by rw [e]; simp) hform fun _ i hi => by
    obtain rfl : i = 0 := by omega
    refine ⟨0, ?_, le_refl _⟩
    rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact f8
  exact held_edge hBl hBal hA hnb (hbl _) hm hpc hok hcv (fun q hq => by rw [hBb] at hq; cases hq) hF2

/-- **`constant(0)` a form** at the frame's `o`, its leaf region 8, the other forms moved by `ρ`: the edge from `A` to
`B` after a leaf. -/
theorem zero_edge (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) (hS : 224 ≤ S) (hAs : Std A = true)
    (hAr : A.rs = rs0 ++ [(50, 544)]) (hAb : A.born = [8]) {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    (hBb : B.bounds = []) {Sy : SState} (hok : edgeOk2 [] A B p Sy [(0, 0, 224), (8, 0, 544)] = true)
    (hwo : WriteOk 8 [] A [(0, 0, 224), (8, 0, 544)] = true)
    (hcv : (A.dirty ++ [(0, 0, 224), (8, 0, 544)]).all (coveredP [] [] A B 8) = true) {fs : List (Nat × FormRs)}
    (ρ : Nat → Nat) (hmv : ((fs.map Prod.fst).all fun o => movedRe A Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 224 + 8 ∧ ρ q.1 + 24 ≤ 224 + 8 ∧ q.1 ∈ [24, 48, 72, 104, 128]) {o : Nat}
    (ho : o + 24 ≤ 224 + 8) (hwr : (formWr 0 o 8 ++ constW 8 (0, 0, 0)).all (hasWord A Sy) = true)
    (hlen : wroteLen Sy 8 = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 224 S σ0 m0 A (fun g d => Held rt σ0 m0 224 (PC cs m0) (rK fs) [(g 50, 544)] g d) g st)
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + B.i)) :
    AtF k 224 S σ0 m0 B (Held rt σ0 m0 224 (PC cs m0) (rK ((fs.map fun q => (ρ q.1, q.2)) ++ [(o, constant 0)])) [])
      (gOf [] (A.envAt k g st.data)) st1 := by
  have hC := ctxK h hS
  have hstd := regsK h hS hA hAs hA.p.2.1
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hbl : BlkIn 8 A g [(g 50, 544)] :=
    mk_blkIn (rs0 := rs0) (bl := [(50, 544)]) hAr rfl (fun q hq => by
      have hq : q < 1 := hq
      obtain rfl : q = 0 := by omega
      rw [hAb]; exact List.mem_singleton_self _) (fun j hj => by
      rw [hAb] at hj; exact (List.mem_singleton.mp hj).ge) fun x hx => hx
  have hF := Held.leafRe hC hA hA.p hstd hbl hm (edgeOk2_within hok) hwo rfl nofun ρ hmv
    (fun q hq => ⟨(hfr q hq).1, (hfr q hq).2.1⟩) fun q hq _ => (hfr q hq).2.2
  have hform := inline_constE hA hm hb0 (o := o) ho (rl := 8) (bl := g 50) (by
    show (A.regions g)[8]? = _
    rw [Cut.regions_get, hAr]; rfl) 0 (0, 0, 0) (by decide) (by decide) (by decide) hwr hlen
  have hF2 := hF.addForm (o := o) (pad' := []) (by rw [constNode_blocks (g 50) 0]; exact .refl _) hform fun _ =>
    height0 hA hm hstd ho (List.all_eq_true.mp hwr ⟨0, o + 8, 8, .lit 0⟩ (List.mem_append_left _ (by simp [formWr])))
  obtain ⟨-, -, -, σ, s, -, -, hnb, -⟩ := hA.p
  exact held_edge hBl hBal hA hnb (Arith.blkIn_mono hbl fun x hx => List.mem_append_left _ hx) hm hpc hok hcv
    (fun q hq => by rw [hBb] at hq; cases hq) hF2

/-- **To the read of column `i`** (region `rc`), from `A` to `B` with the slice's address an alias. -/
theorem col_edge (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) (hS : 224 ≤ S) (hAs : Std A = true)
    (hAr : A.rs = rs0 ++ [(50, 544)]) (hAb : A.born = [8]) (hBr : B.rs = rs0 ++ [(50, 544)]) (hBal : B.aliases = [])
    (hBb : B.bounds = []) {Sy : SState} (hok : edgeOk2 [] A B 9 Sy [(0, 0, 224), (8, 0, 544)] = true)
    (hwo : WriteOk 8 [] A [(0, 0, 224), (8, 0, 544)] = true)
    (hcv : (A.dirty ++ [(0, 0, 224), (8, 0, 544)]).all (coveredP [] [] A B 8) = true) {r : GRecs}
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec : RecsIn 224 r) {i rc : Nat}
    (hi : i < cs.length) (hrc : ∀ g, PC cs m0 g → g 2 = reg m0 .rcx →
      ((rs0 ++ [(50, 544)])[rc]?).map (fun p : Nat × Nat => (g p.1, p.2)) = some (colA cs m0 i, 8))
    {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtF k 224 S σ0 m0 A (fun g d => Held rt σ0 m0 224 (PC cs m0) r [(g 50, 544)] g d) g st)
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + B.i)) :
    AtF k 224 S σ0 m0 { B with aliases := [(.var 24, rc, -(8 * i : Int))] }
      (fun g d => Held rt σ0 m0 224 (PC cs m0) r [(g 50, 544)] g d) (gOf [] (A.envAt k g st.data)) st1 := by
  have hC := ctxK h hS
  have hg := hA.p.2.1
  have hbl : BlkIn 8 A g [(g 50, 544)] :=
    mk_blkIn (rs0 := rs0) (bl := [(50, 544)]) hAr rfl (fun q hq => by
      have hq : q < 1 := hq
      obtain rfl : q = 0 := by omega
      rw [hAb]; exact List.mem_singleton_self _) (fun j hj => by
      rw [hAb] at hj; exact (List.mem_singleton.mp hj).ge) fun x hx => hx
  have hF := Held.leaf hC hA hA.p (regsK h hS hA hAs hg) hbl hm (edgeOk2_within hok) hwo hun hrec
  obtain ⟨-, -, -, σ, s, -, -, hnb, -⟩ := hA.p
  have hB := held_edge (N := 8) (p := 9) (B := B)
    (P := fun g d => Held rt σ0 m0 224 (PC cs m0) r [(g 50, 544)] g d) (by rw [hBr]; decide) hBal hA hnb
    (Arith.blkIn_mono hbl fun x hx => List.mem_append_left _ hx) hm hpc hok hcv
    (fun q hq => by rw [hBb] at hq; cases hq) hF
  refine with_alias hB fun q hq => ?_
  rw [List.mem_singleton] at hq
  subst hq
  have hb : (B.envAt k (gOf [] (A.envAt k g st.data)) st1.data).base rc = colA cs m0 i := by
    apply Env.base_eq (n := 8)
    show (B.regions _)[rc]? = _
    rw [Cut.regions_get, hBr]
    exact hrc g hg (hA.fixed.regs .rcx)
  show g 24 = (B.envAt k (gOf [] (A.envAt k g st.data)) st1.data).base rc + BitVec.ofInt 64 (-(8 * i : Int))
  rw [hb, hg.2.2, colA_of hi, BitVec.ofInt_neg, show (8 * i : Int) = ((8 * i : Nat) : Int) by push_cast; rfl,
    BitVec.ofInt_natCast, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]

/-- **The column that a leaf reads.** -/
theorem col_read (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) (hS : 224 ≤ S)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 224 S σ0 m0 A P g st) (hd : DirtyOk 224 A = true) {i rc : Nat} (hi : i < cs.length)
    (hb : (A.regions g)[rc]? = some (colA cs m0 i, 8)) :
    ((A.envAt k g st.data).load rc 0 8).toNat = cs[i] := by
  obtain ⟨h1, h2⟩ := col_word h hi
  rw [addr_load (ctxK h hS) (col_lab h i) hA hd hb (by decide), off, BitVec.add_zero, h1, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h2]

end

end

end ProverAsm.Bus.X64.LayoutTables.MemoryCols
