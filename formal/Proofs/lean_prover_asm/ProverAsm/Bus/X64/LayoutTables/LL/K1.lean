module

public import ProverAsm.Bus.X64.LayoutTables.LL.KitQ

/-!
# `layout_limb`: `a = b`, the constant and `col(a, 0)`

From `a = b` (`kP`): `malloc(544)`, the constant's leaf (region 7), `constant(E::ZERO)` built inline, a record at the
frame's 8 (`kn1_step`); `a` unset, its copy to the result and the return (`kc_exit`); `a` set, `col(a, 0)` built
inline in the result from two `malloc`s (`kq_step` to `kn3_step`), the constant's leaf still region 7.
-/

namespace ProverAsm.Bus.X64.LayoutTables.LL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP formW leafW keyW hasWord wroteLen)
open ProverX64V3Clmul.Verifier.LayoutLayoutLimb

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {e o miss : Option Nat} {m0 : MachineData}
  {P : (Nat → BitVec 64) → Prop}

/-- **The constant's root word** at a cut that knows it: the frame's 8 holds region 7's base (ghost 51). -/
theorem frame8 (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {c : Cut2} (hc : Std c = true)
    (hw : (⟨0, 8, 8, .ptr 7 0⟩ : Write) ∈ c.words) (h7 : c.rs[7]? = some (51, 544))
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 c P0 g st) (h22 : MissG m0 g) :
    UsizeAt st.data.dmem (frB 544 m0 + BitVec.ofNat 64 8) (g 51).toNat := by
  have hb0 := (std_cut h (ctx h hS) hA hc h22).regsOk.frame' (k := k) (d := st.data)
  have hb7 : (c.envAt k g st.data).regions[7]? = some (g 51, 544) := by
    show (c.regions g)[7]? = _
    rw [Cut.regions_get, h7]
    rfl
  have hv : (Sym.ptr 7 0).eval (c.envAt k g st.data) = g 51 := by
    show (c.envAt k g st.data).base 7 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb7]
    exact BitVec.add_zero _
  refine usizeAt_of_bytes fun i hi => ?_
  have := hA.m.known _ hw i hi
  rw [Env.base_eq hb0, hv] at this
  rw [addr_add]
  exact this

/-- **`.LCPI1184_0` is 32-byte aligned** at a `Std` cut whose ghost 21 is its address. -/
theorem lcpi_bound (h : LayoutLimbPre rt S σ0 e o miss m0) {c : Cut2} (hc : Std c = true) {g : Nat → BitVec 64}
    (h21 : g 21 = (Kraken.Labels.label! lcpiLabel).toBitVec) {d : MachineData} :
    ∀ q ∈ [alignFactAt 6 0 32], (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  intro q hq
  rw [List.mem_singleton] at hq
  subst hq
  show (BinOp.apply .and .W64 ((c.envAt k g d).base 6 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
  obtain ⟨hT, -, -⟩ := (pre_consts h).2 flushesRodata (by simp)
  have hm : (lcpiLabel, wordsLE [0, 0, 8, 0]) ∈ flushesRodata := by decide
  have hal := (hT _ hm).1.2
  rw [show Statement.tableAlign lcpiLabel = 32 by decide] at hal
  have hb6 : (c.envAt k g d).regions[6]? = some (g 21, 32) := by
    show (c.regions g)[6]? = _
    rw [region_get hc (by decide)]
    rfl
  rw [and31_toNat, Env.base_eq hb6, BitVec.ofInt_ofNat, BitVec.add_zero, h21]
  exact Nat.lt_one_iff.mpr hal

/-- **`malloc(544)`** for the constant's leaf, from `kP` to `kM1`. -/
theorem kp_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 kP (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL []) [] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 kM1
      (fun g d => HMal rt σ0 m0 544 (PL m0 P) (rL []) [] 51 544 g d) g' st') st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wKP ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := kp_regs
  exact l_mal (padF := fun _ => []) hmal hSr h (A := kP) (B := kM1) (by decide) (p := 7) (by decide) rfl
    hA h22 (fun L _ => blkIn_short (by decide) rfl) hm hpc kp_call (by decide +kernel)
    (by decide +kernel) hr1 hr2 (by decide) (by decide) rfl (fun q hq => nomatch hq)
    (fun d2 q hq => by simp [kM1, mk] at hq) (fun d2 => rfl) (fun d2 => rfl)
    (fun d2 hP' => keep_gC (by simp) (by simp) (by simp) hP hP')

/-- The facts `P` and the constant's leaf (ghost 51) nonzero. -/
abbrev P51 (P : (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64) : Prop := P g ∧ g 51 ≠ 0

omit [Host] in
theorem gC_51 [Kraken.Labels] {j : Nat} (hj : j ≠ 51) {env : Env} {d2 : MachineData} :
    gC [] [(.rax, j)] [] env d2 51 = env.vars 51 := by
  have : (j == 51) = false := by simpa using hj
  simp [gC, List.find?, sv, this]
  rfl

/-- **After `malloc(544)`**: a null block stops; a block is region 7 at `kN1`. -/
theorem km1_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 kM1 (fun g d => HMal rt σ0 m0 544 (PL m0 P) (rL []) [] 51 544 g d) g st)
    (h22 : MissG m0 g) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtLL k S σ0 m0 kN1
      (fun g' d => Held rt σ0 m0 544 (PL m0 (P51 P)) (rL []) [(g' 51, 544)] g' d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wKM1 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨gOf [] (kM1.envAt k g st.data), ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  have hB := l_blk (padF := fun _ => []) h hS (A := kM1) (B := kN1) (by decide) rfl (by decide) rfl
    (by decide) (by decide) hA h22 hnz (blkIn_short (by decide) rfl) hm hpc km1_edge km1_within (by decide)
    (lcpi_bound h (c := kN1) (by decide) (by
      show g 21 = _
      exact base_lab hA (by decide) (j := 3) (by decide)))
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hB.p
  exact hB.withP ⟨h1, ⟨h2, h3, hnz⟩, h4⟩

/-- `a`'s tag word's low bit (ghost 28). -/
abbrev ASet (g : Nat → BitVec 64) : Prop := (g 28).toNat % 2 = 1

/-- **`constant(E::ZERO)` built inline**, a record at the frame's 8 (its leaf, region 7, its block), from `kN1` to
`B` (`kC` or `kQ`). -/
theorem kn1_edge (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {B : Cut2} {p : Nat} (hBl : B.rs.length ≤ p)
    (hBal : B.aliases = []) (hBb : B.bounds = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 kN1 (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL []) [(g 51, 544)] g d) g st)
    {st' : MachineState} (hm : Match (kN1.envAt k g st.data) wKN1.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 [] kN1 B p wKN1.S0 [(0, 0, 544), (7, 0, 544)] = true)
    (hcv : (kN1.dirty ++ [(0, 0, 544), (7, 0, 544)]).all (coveredP [] [] kN1 B 7) = true) :
    AtLL k S σ0 m0 B (fun g d => Held rt σ0 m0 544 (PL m0 P) rK [] g d) (gOf [] (kN1.envAt k g st.data)) st' := by
  have h22 := hA.p.2.1.1
  have hC := ctx h hS
  have hstd := (std_cut h hC hA (by decide) h22).regsOk
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hb7 : (kN1.envAt k g st.data).regions[7]? = some (g 51, 544) := by
    show (kN1.regions g)[7]? = _
    rw [Cut.regions_get]
    rfl
  have hbl : BlkIn 7 kN1 g [(g 51, 544)] := mk_blkIn7 rfl (by decide) (by decide) (by simp)
  have hF1 := l_leaf h hS (c := kN1) (by decide) hA h22 hA.p hbl hm (edgeOk2_within hok) (by decide +kernel) id rfl
    (fun q hq => nomatch hq) (fun q hq => nomatch hq)
  have hF2 := Held.setHz hF1 (hz := [8]) (by simp [Tables.GRecs.HzOk])
  have hform := Tables.inline_constE hA hm hb0 (o := 8) (by decide) hb7 0 (0, 0, 0) (by decide) (by decide)
    (by decide) kn1_inline kn1_len
  have h16 := Tables.usize_has (w := ⟨0, 16, 8, .lit 0⟩) hA hm
    (List.all_eq_true.mp kn1_inline _ (by simp [Tables.formWr])) hb0 (by decide)
  have hF3 := Held.addForm hF2 (o := 8) (pad' := []) (by simp [Tables.constNode_blocks]) hform fun _ i hi => by
    obtain rfl : i = 0 := by omega
    exact ⟨0, by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]; simpa [Sym.eval] using h16, le_refl _⟩
  obtain ⟨-, -, -, σ, s, -, -, hnb, -⟩ := hA.p
  obtain ⟨hdf, hP, hpk', rest⟩ := hF3
  exact held_edge hBl hBal hA hnb (blkIn_mono hbl fun x hx => List.mem_append_left _ hx) hm hpc hok hcv
    (fun q hq => by rw [hBb] at hq; cases hq) ⟨hdf, hP, hpk', rest⟩

/-- **The constant built inline**: `a` unset, to `kC`; `a` set, to `kQ`. -/
theorem kn1_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 kN1 (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL []) [(g 51, 544)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (¬ASet g ∧ ∃ g', AtLL k S σ0 m0 kC (fun g d => Held rt σ0 m0 544 (PL m0 P) rK [] g d) g' st') ∨
      (ASet g ∧ ∃ g', AtLL k S σ0 m0 kQ (fun g d => Held rt σ0 m0 544 (PL m0 P) rK [] g d) g' st')) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wKN1 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨?_, _, kn1_edge h hS (by decide) rfl rfl hA hm hpc kn1_c
        (by decide +kernel)⟩),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨?_, _, kn1_edge h hS (by decide) rfl rfl hA hm hpc kn1_q
        (by decide +kernel)⟩), trivial⟩
  · have h1 : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 28) (.lit 1)) (.lit 0)).eval
        (kN1.envAt k g st.data) = true := hc.1
    rw [tag_test] at h1
    have : (g 28).toNat % 2 = 0 := of_decide_eq_true h1
    show ¬(g 28).toNat % 2 = 1
    omega
  · have h1 : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 28) (.lit 1)) (.lit 0)).eval
        (kN1.envAt k g st.data) = false := hc.1
    rw [tag_test] at h1
    have : ¬(g 28).toNat % 2 = 0 := of_decide_eq_false h1
    show (g 28).toNat % 2 = 1
    omega

/-- **The return with the constant**, `a` unset, from `kC`: the leaf copies the record to the result. -/
theorem kc_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 kC (fun g d => Held rt σ0 m0 544 (PL m0 P) rK [] g d) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 (constant 0) m0) st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wKC ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  have hb0 := (std_cut h (ctx h hS) hA (by decide) h22).regsOk.frame' (k := k) (d := st.data)
  have hb1 := res_region (c := kC) (by decide) hA (d := st.data)
  have hmap : Mapped (kC.envAt k g st.data).mem0 ((kC.envAt k g st.data).base 0 + BitVec.ofNat 64 8) (8 * 3) :=
    fun j hj => by
      rw [Env.base_eq hb0, addr_add]
      exact hA.wf.mapped 0 _ _ hb0 _ (by omega)
  have hc1 := copy_same hm hb1 (od := 0) (by decide) kc_copy.1 hmap
  have hu := untouched_same hm hb0 (o := 8) (n := 24) (by decide) kc_copy.2
  refine exit_rec h hS (c := kC) (by decide) (od := 8) (hz := [8]) (by decide) (by decide) hA h22 hm hpc kc_exit
    (by decide) kc_copy.2 fun i hi => ?_
  rw [hu i hi]
  have := hc1 i hi
  rwa [BitVec.add_zero, Env.base_eq hb0] at this

/-- **The constant's root word after a leaf that keeps the record.** -/
theorem frame8_leaf (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {c : Cut2} (hc : Std c = true)
    (hw : (⟨0, 8, 8, .ptr 7 0⟩ : Write) ∈ c.words) (h7 : c.rs[7]? = some (51, 544))
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 c P0 g st) (h22 : MissG m0 g) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) (hun : keptK c Sy 8 = true) :
    UsizeAt d1.dmem (frB 544 m0 + BitVec.ofNat 64 8) (g 51).toNat := by
  have hb0 := (std_cut h (ctx h hS) hA hc h22).regsOk.frame' (k := k) (d := st.data)
  exact UsizeAt.move (frame8 h hS hc hw h7 hA h22) ((keptK_same hA hm hb0 (by decide) hun).head (by omega))

/-- **A leaf that keeps the constant's record, then `malloc(sz)`**, from a cut `A` whose region 7 is the
constant's leaf and whose regions `bl` past it are among the blocks `padF g`. -/
theorem l_malQ (hmal : MallocSpec rt Sr) (hSr : Sr + 544 ≤ S) (h : LayoutLimbPre rt S σ0 e o miss m0)
    {A B : Cut2} (hAs : Std A = true) {bl : List (Nat × Nat)} (hrs : A.rs = rs0 ++ (51, 544) :: bl)
    (hborn : ∀ q < bl.length + 1, 7 + q ∈ A.born) (hb7 : ∀ j ∈ A.born, 7 ≤ j)
    (h8w : (⟨0, 8, 8, .ptr 7 0⟩ : Write) ∈ A.words) {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 A (fun g d => Held rt σ0 m0 544 (PL m0 P) rK (padF g) g d) g st)
    (hpadL : ∀ x ∈ bl.map (fun p => (g p.1, p.2)), x ∈ padF g) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i))
    {j : Nat} {lim : List (Nat × Nat × Nat)} (hok : callOk2 [] [(.rax, j)] [] A B p Sy lim [] [] = true)
    (hwo : WriteOk 7 [] A lim = true)
    (hlb : ∀ q ∈ lim, 7 ≤ q.1 → ∀ b sz, (A.regions g)[q.1]? = some (b, sz) → ∀ i < sz,
      InRegions (padF g) (b + BitVec.ofNat 64 i))
    (hcv : (A.dirty ++ lim ++ []).all (coveredP [] (exOf [(.rax, j)] []) A B 7) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {sz : Nat} (hrdi : Sy.reg .rdi = some (.lit sz)) (hsz : sz < 2 ^ 64)
    (h8 : 8 ≤ sz) (hun : keptK A Sy 8 = true)
    (hbd : ∀ d2, ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gC [] [(.rax, j)] [] (A.envAt k g st.data) d2) d2)).toNat < q.2)
    (hj : ∀ d2, gC [] [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax)
    (hj50 : 50 ≤ j) (hpad : ∀ d2, padF (gC [] [(.rax, j)] [] (A.envAt k g st.data) d2) = padF g)
    (hP : ∀ d2, P g → P (gC [] [(.rax, j)] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', AtLL k S σ0 m0 B
      (fun g' d => HMal rt σ0 m0 544 (PL m0 P) rK (padF g') j sz g' d) g' st2) st1 := by
  have hS : 544 ≤ S := by omega
  have h22 := hA.p.2.1.1
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hAs h22).regsOk
  have h7 : A.rs[7]? = some (51, 544) := by rw [hrs]; rfl
  have hF1 := l_keepQ h hS hAs hA h22 hA.p (W := []) (fun _ h => nomatch h) (fun _ h => nomatch h) hm
    (callOk2_within hok) hwo hlb (by simp) (by simp [hun])
  have hx := frame8_leaf h hS hAs h8w h7 hA h22 hm hun
  exact held_malloc hmal hC hSr hBl hBal hA hstd hm hpc hF1
    (fun s hat => blkQ hrs hborn hb7 hat hx hpadL) hok hcv hrsp
    (by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]; exact Nat.mod_eq_of_lt hsz) h8
    (recsIn_rL (by simp)) hbd hj hpad (fun d2 => ⟨by
      unfold MissG
      rw [gC_low (by simp) (by simpa using hj50) (by simp) (by decide)]
      exact hF1.2.1.1, hP d2 hF1.2.1.2⟩)

/-- **The null test after `malloc`**, from a cut `A` whose region 7 is the constant's leaf, to `B`: a block is
`B`'s last region. -/
theorem l_blkQ (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {A B : Cut2} (hAs : Std A = true)
    {bl : List (Nat × Nat)} (hrs : A.rs = rs0 ++ (51, 544) :: bl) (hborn : ∀ q < bl.length + 1, 7 + q ∈ A.born)
    (hb7 : ∀ j ∈ A.born, 7 ≤ j) (h8w : (⟨0, 8, 8, .ptr 7 0⟩ : Write) ∈ A.words)
    {j sz : Nat} (hBr : B.rs = A.rs ++ [(j, sz)]) (hBborn : A.rs.length ∈ B.born) (hBal : B.aliases = [])
    (hpos : ∀ q ∈ A.rs, 0 < q.2) (hsz : 0 < sz) {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 A (fun g d => HMal rt σ0 m0 544 (PL m0 P) rK (padF g) j sz g d) g st) (h22 : MissG m0 g)
    (hpadL : ∀ x ∈ bl.map (fun p => (g p.1, p.2)), x ∈ padF g)
    (hnz : g j ≠ 0) {Sy : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 [] A B A.rs.length Sy [] = true) (hw : writesWithin Sy [] = true)
    (hcv : (A.dirty ++ []).all (covered [] [] A B) = true)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf [] (A.envAt k g st.data)) st'.data)).toNat < q.2) :
    AtLL k S σ0 m0 B (fun g' d => Held rt σ0 m0 544 (PL m0 P) rK (padF g ++ [(g j, sz)]) g' d)
      (gOf [] (A.envAt k g st.data)) st' := by
  have hC := ctx h hS
  have h7 : A.rs[7]? = some (51, 544) := by rw [hrs]; rfl
  have hx := frame8 h hS hAs h8w h7 hA h22
  exact held_blkG hC hBr hBborn hBal (fun q hq => .inl (hpos q hq)) hsz hA ((std_cut h hC hA hAs h22).regsOk)
    hA.p hnz (fun s hat => blkQ hrs hborn hb7 hat hx hpadL) hm hpc hok hw
    (fun _ h => covered_all (ex := []) (fun _ _ => rfl) hcv h) hbd

/-- **`malloc(8)`** for `col(a, 0)`'s key, from `kQ` to `kM2`. -/
theorem kq_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 kQ (fun g d => Held rt σ0 m0 544 (PL m0 (P51 P)) rK [] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 kM2
      (fun g d => HMal rt σ0 m0 544 (PL m0 (P51 P)) rK [] 52 8 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wKQ ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := kq_regs
  exact l_malQ (padF := fun _ => []) (bl := []) hmal hSr h (A := kQ) (B := kM2) (by decide) rfl (by decide)
    (by decide) (by decide) (p := 8) (by decide) rfl hA (by simp) hm hpc kq_call (by decide +kernel)
    (fun q hq h7 => absurd h7 (by simp at hq; subst hq; decide)) (by decide +kernel) hr1 hr2 (by decide)
    (by decide) k_kept.1 (fun d2 q hq => by simp [kM2, mk] at hq) (fun d2 => rfl) (by decide)
    (fun d2 => rfl) (fun d2 hq => ⟨hP _ _ (fun _ hj => gC_low (by simp) (by simp) (by simp) hj) hq.1,
      by rw [gC_51 (by decide)]; exact hq.2⟩)

/-- **After `malloc(8)`**: a null block stops; a block is region 8 at `kN2`. -/
theorem km2_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 kM2 (fun g d => HMal rt σ0 m0 544 (PL m0 P) rK [] 52 8 g d) g st) (h22 : MissG m0 g) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtLL k S σ0 m0 kN2
      (fun g' d => Held rt σ0 m0 544 (PL m0 P) rK [(g' 52, 8)] g' d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wKM2 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨gOf [] (kM2.envAt k g st.data), ?_⟩), trivial⟩
  have hnz : g 52 ≠ 0 := fun h0 => by
    have := (zero_test (.var 52) hc.1).mpr h0
    cases this
  have hB := l_blkQ (padF := fun _ => []) (bl := []) h hS (A := kM2) (B := kN2) (by decide) rfl (by decide)
    (by decide) (by decide) rfl (by decide) rfl (by decide) (by decide) hA h22 (by simp) hnz hm hpc km2_edge
    km2_within (by decide) (fun q hq => by simp [kN2, mk] at hq)
  exact hB.withP hB.p

/-- **The key `[a]` and `malloc(544)`**, from `kN2` to `kM3`. -/
theorem kn2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 kN2 (fun g d => Held rt σ0 m0 544 (PL m0 (P51 P)) rK [(g 52, 8)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 kM3
      (fun g d => HMal rt σ0 m0 544 (PL m0 (P51 P)) rK [(g 52, 8)] 53 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wKN2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := kn2_regs
  exact l_malQ (padF := fun g => [(g 52, 8)]) (bl := [(52, 8)]) hmal hSr h (A := kN2) (B := kM3) (by decide)
    rfl (by decide) (by decide) (by decide) (p := 9) (by decide) rfl hA (by simp) hm hpc kn2_call
    (by decide +kernel) (fun q hq h7 b sz hb i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact absurd h7 (by decide)
      · have hb' : (kN2.regions g)[8]? = some (b, sz) := hb
        rw [Cut.regions_get] at hb'
        simp only [kN2, mk, rs0, blK] at hb'
        obtain ⟨rfl, rfl⟩ : g 52 = b ∧ 8 = sz := by simpa using hb'
        exact ⟨_, List.mem_singleton_self _, inRange_add hi⟩)
    (by decide +kernel) hr1 hr2 (by decide) (by decide) k_kept.2.2.1 (fun d2 q hq => by simp [kM3, mk] at hq)
    (fun d2 => rfl) (by decide) (fun d2 => rfl)
        (fun d2 hq => ⟨hP _ _ (fun _ hj => gC_low (by simp) (by simp) (by simp) hj) hq.1,
      by rw [gC_51 (by decide)]; exact hq.2⟩)

/-- **After `malloc(544)`**: a null block stops; a block is region 9 at `kN3`. -/
theorem km3_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 kM3 (fun g d => HMal rt σ0 m0 544 (PL m0 P) rK [(g 52, 8)] 53 544 g d) g st)
    (h22 : MissG m0 g) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtLL k S σ0 m0 kN3
      (fun g' d => Held rt σ0 m0 544 (PL m0 P) rK [(g' 52, 8), (g' 53, 544)] g' d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wKM3 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨gOf [] (kM3.envAt k g st.data), ?_⟩), trivial⟩
  have hnz : g 53 ≠ 0 := fun h0 => by
    have := (zero_test (.var 53) hc.1).mpr h0
    cases this
  have hB := l_blkQ (padF := fun g => [(g 52, 8)]) (bl := [(52, 8)]) h hS (A := kM3) (B := kN3) (by decide) rfl
    (by decide) (by decide) (by decide) rfl (by decide) rfl (by decide) (by decide) hA h22 (by simp) hnz hm hpc
    km3_edge km3_within (by decide) (fun q hq => by simp [kN3, mk] at hq)
  exact hB.withP hB.p

/-- **`col(a, 0)` built inline in the result**, and the iterator over the constant's tree, from `kN3` to `kD1`. -/
theorem kn3_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 kN3 (fun g d => Held rt σ0 m0 544 (PL m0 P) rK [(g 52, 8), (g 53, 544)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 kD1
      (fun g' d => Held rt σ0 m0 544 (PL m0 P) rK [(g' 52, 8), (g' 53, 544)] g' d) g' st') st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wKN3 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf [] (kN3.envAt k g st.data), ?_⟩, trivial⟩
  have h7 : kN3.rs[7]? = some (51, 544) := rfl
  have hx := frame8 h hS (c := kN3) (by decide) (by decide) h7 hA h22
  have hF1 := l_keepQ h hS (c := kN3) (by decide) hA h22 hA.p (W := [1]) (by decide)
    (by simp) hm (edgeOk2_within kn3_edge) (by decide +kernel) (fun q hq h7 b sz hb i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact absurd h7 (by decide)
      · have hb' : (kN3.regions g)[9]? = some (b, sz) := hb
        rw [Cut.regions_get] at hb'
        simp only [kN3, mk, rs0, blK] at hb'
        obtain ⟨rfl, rfl⟩ : g 53 = b ∧ 544 = sz := by simpa using hb'
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), inRange_add hi⟩
      · exact absurd h7 (by decide)) (by simp) (by simp [k_kept.2.2.2.2.1])
  obtain ⟨-, -, -, σ, s, -, -, hnb, hat⟩ := hA.p
  obtain ⟨hdf, hP, hpk', rest⟩ := hF1
  have hB := held_edge (B := kD1) (by decide) rfl hA hnb
    (blkQ (c := kN3) (bl := [(52, 8), (53, 544)]) rfl (by decide) (by decide) hat hx (by simp)) hm hpc kn3_edge
    (by decide +kernel) (fun q hq => by simp [kD1, withRes, mk] at hq) (P := fun g' d =>
      Held rt σ0 m0 544 (PL m0 P) rK [(g' 52, 8), (g' 53, 544)] g' d) ⟨hdf, hP, hpk', rest⟩
  exact hB

end

end

end ProverAsm.Bus.X64.LayoutTables.LL
