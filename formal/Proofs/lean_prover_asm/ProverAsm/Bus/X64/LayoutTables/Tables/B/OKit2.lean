module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OKit

/-!
# `tables`' phase B: the calls of an output cell that write its row

After its limbs an output cell builds `constant(0)` inline (`f_constB`), then calls `memory` (cells 0 and 1,
`f_memB`) or `memory_if_any` with the flags on the frame (cells 3 to 12, `f_memIfAnyB`) or in `three`'s block (cell
2, `f_memIfAnyH`), and drops the values (`f_dropB`). Each step goes from a cut `A` of B with the blocks `bl` being
filled as regions to a cut `B` that keeps `A`'s first `p` regions; `g_rowsP` is `g_rowsL` with those blocks.

`memory_if_any`'s flags in `three`'s block are a range of a live block, not of the frame: `disjoint_sub` cuts the
block to that range among regions apart, and `fconsts_blk` adds it to the areas the constants are apart from.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## A range of a live block among a method's arguments -/

/-- **Regions apart with one of them cut to its first `n'` bytes.** -/
theorem disjoint_sub {L L' M : List (BitVec 64 × Nat)} {b : BitVec 64} {n n' : Nat}
    (h : Statement.TranscriptTier.Disjoint L) (hL : L.Perm ((b, n) :: M)) (hL' : L'.Perm ((b, n') :: M))
    (hn : n' ≤ n) : Statement.TranscriptTier.Disjoint L' := by
  obtain ⟨hnw, hpw⟩ := h
  have hP := (hL.pairwise_iff fun {a c} h => apart_symm h).mp hpw
  obtain ⟨hx, hr⟩ := List.pairwise_cons.mp hP
  refine ⟨fun r hr' => ?_, (hL'.pairwise_iff fun {a c} h => apart_symm h).mpr
    (List.pairwise_cons.mpr ⟨fun y hy => apart_sub (hx y hy) hn, hr⟩)⟩
  rcases List.mem_cons.mp (hL'.mem_iff.mp hr') with rfl | hr'
  · have := hnw _ (hL.mem_iff.mpr List.mem_cons_self)
    unfold NoWrap at this ⊢
    simp only at this ⊢
    omega
  · exact hnw r (hL.mem_iff.mpr (List.mem_cons_of_mem _ hr'))


/-! ## The calls -/

/-- The lower limb of output cell `c`, before its slot. -/
abbrev outLoRs (c : Nat) : FormRs :=
  layoutLimbRs (((keccakCellLanesRs false).getD c (none, none)).1.map fun w => keccakOutRs + w)
    (((keccakCellLanesRs true).getD c (none, none)).1.map fun w => keccakOutRs + w)
    (keccakInwRs + keccakFlagOutOddRs) none

/-- The upper limb of output cell `c`, before its slot. -/
abbrev outHiRs (c : Nat) : FormRs :=
  layoutLimbRs (((keccakCellLanesRs false).getD c (none, none)).2.map fun w => keccakOutRs + w)
    (((keccakCellLanesRs true).getD c (none, none)).2.map fun w => keccakOutRs + w)
    (keccakInwRs + keccakFlagOutOddRs) none

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`g_rowsL` with blocks being filled** (`padF g`, named by ghosts the call keeps). -/
theorem g_rowsP {l : Label} {S' : Nat} {Pc : RtState → GShape → MachineData → Prop}
    {Qc : RtState → GShape → MachineData → MachineData → Prop}
    (hspec : ∀ σ s, SpecOrStop (Kraken.label! l) (Pc σ s) (Qc σ s)) (hSr : S' + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true)
    {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) {p : Nat} (hp10 : 10 ≤ p) (hBr : B.rs = A.rs.take p)
    (hAl : LabsOk A = true) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hbn : BornG A = true) {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat}
    {r rk : GRecs} {f : FlushesRs} (hfl : r.fl = some f) (hrk : rk.fl = none) (hfo : rk.fo = r.fo)
    (hcl : rk.cl = r.cl) (hbuf : rk.buf = r.buf)
    {push pull : List FormRs} {X : GShape → List (BitVec 64 × Nat)} {sk : GShape → GShape}
    {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hF : GFacts rt σ0 m0 n r (padF g) g st1.data)
    (hsplit : ∀ s, GAt r st1.data.dmem (fr0 m0) s → GAt rk st1.data.dmem (fr0 m0) (sk s) ∧
      (s.blocks r).Perm (s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24 ++ X s ++
        (rowsBlocks s.fl ++ (sk s).blocks rk)))
    (hbl : ∀ s, GAt r st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions (padF g ++ (r.rb g ++ (rowsBlocks s.fl ++ (sk s).blocks rk))) (b + BitVec.ofNat 64 i))
    {ws : List (Nat × Nat)} (hws : ∀ w ∈ (r.fo, 48) :: ws, w.1 + w.2 ≤ 2064) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B p Sy lim (((r.fo, 48) :: ws).map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : (A.dirty ++ lim ++ ((r.fo, 48) :: ws).map fun w : Nat × Nat => (0, w.1, w.1 + w.2)).all
      (coveredP [] (exOf [] []) A B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    (hrec : ∀ q ∈ rk.recs, ∀ w ∈ (r.fo, 48) :: ws, q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : ∀ q ∈ rk.recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + n)) →
      gC [] [] [] (A.envAt k g st.data) d2 j = g j)
    (hpad : ∀ d2, padF (gC [] [] [] (A.envAt k g st.data) d2) = padF g)
    (hPc : ∀ σ s, RtOk rt σ0 m0 σ st1.data → σ.live.Perm ((padF g ++ (r.rb g ++ s.blocks r)) ++ σ0.live) →
      (∀ x ∈ padF g ++ (r.rb g ++ s.blocks r), NewBlk σ0 m0 σ st1.data x.1 x.2) →
      GAt r st1.data.dmem (fr0 m0) s → rspOf st1.data = fr0 m0 → KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem →
      st1.data.df = false → Pc σ s st1.data)
    (hQc : ∀ σ s d2, Qc σ s st1.data d2 → RowsPost rt S' σ (fr0 m0 + BitVec.ofNat 64 r.fo) s.fl.push.buf
      s.fl.pull.buf f.push.length f.pull.length push pull (X s) st1.data d2) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtT k S σ0 m0 B
      (fun g' d => GFacts rt σ0 m0 n { rk with fl := some (f.pair push pull) } (padF g') g' d) g' st2) st1 := by
  refine Eventually.mono (g_callG (Sr := S') (l := l) (B := B) (σs := []) (res := []) (padF := padF) (r := r)
    (rk := rk) (r' := { rk with fl := some (f.pair push pull) }) (ws := (r.fo, 48) :: ws) (Pc := Pc) (Qc := Qc)
    hspec hSr hpre hA0 hB0 hAr hp10 hBr hAl hBal hBb hbn hA hm hpc hF hws hok hcv hrsp hrec hrec2 hg
    hpad hPc (fun s hat => ?_) (Q := fun _ => True) (fun _ => trivial) hcl hbuf)
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  obtain ⟨hk, hperm⟩ := hsplit s hat
  have hfl0 : FlushesAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 r.fo) f s.fl := (hat.2.2.1 f hfl).1
  let gone := s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24 ++ X s
  have hgo : ∀ {a}, InRegions (s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24) a → InRegions gone a :=
    fun h => h.imp fun y hy => ⟨List.mem_append_left _ hy.1, hy.2⟩
  refine ⟨sk s, gone, rowsBlocks s.fl, hk, hperm, hbl s hat, fun σ d2 hq => ?_⟩
  obtain ⟨σ', bP', bL', sP, sL, hpost, hvP, hvL, hcP, hcL, hbyP, hbyL, hfP, hfL, hrest⟩ := hQc σ s d2 hq
  dsimp only at hrest
  obtain ⟨-, hswap, hbP, hbL, hfr, -, hno, hdf2, hhk⟩ := hrest
  refine ⟨σ', bP'.block 24 ++ bL'.block 24 ++ (sP.blocks ++ sL.blocks), _, hpost, fun a h => ?_,
    fun a h hg => ?_, ⟨_, _, [], hswap, by rw [List.append_nil], by rw [List.append_nil]⟩, fun b hb i hi => ?_,
    hdf2, hhk, fun hagY hat2 => ?_⟩
  · rcases h with h | h
    · exact .inl ⟨(r.fo, 48), List.mem_cons_self, h⟩
    · exact .inr h
  · rcases h with h | h
    · exact hno a ⟨(_, 48), List.mem_cons_self, h⟩
    · exact absurd h hg
  · rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · rcases hbP with rfl | hbP
        · exact .inr (.inr (hgo ⟨b, List.mem_append_left _ hb, inRange_add hi⟩))
        · exact ((hbP b hb).2.2 i hi).1
      · rcases hbL with rfl | hbL
        · exact .inr (.inr (hgo ⟨b, List.mem_append_right _ hb, inRange_add hi⟩))
        · exact ((hbL b hb).2.2 i hi).1
    · exact ((hfr b hb).2.2 i hi).1.imp_right (Or.imp_right fun h =>
        h.imp fun y hy => ⟨List.mem_append_right _ hy.1, hy.2⟩)
  · -- the `Flushes` with its new row
    have hfl2 := hfl0.pair (d' := d2.dmem) (FormssAt.mapped hfl0.1) (FormssAt.mapped hfl0.2) hagY hvP hvL hbyP
      hbyL hfP hfL
    refine ⟨{ sk s with fl := ⟨⟨bP', s.fl.push.rows ++ [sP]⟩, ⟨bL', s.fl.pull.rows ++ [sL]⟩⟩ },
      ⟨hat2.1, hat2.2.1, fun f' hf => ?_, hat2.2.2.2⟩, ?_⟩
    · obtain rfl := Option.some.inj hf
      refine ⟨?_, hcP, hcL⟩
      show FlushesAt d2.dmem (off (fr0 m0) rk.fo) _ _
      rw [hfo]
      exact hfl2
    · refine List.perm_iff_count.mpr fun a => ?_
      simp [GShape.blocks, hrk, FlushesShape.blocks, FormssShape.blocks, List.count_append]
      omega

omit [Host] in
/-- The values and the address of a row's call: three records at the frame's `ov`, the address last. -/
theorem vals_split {r0 : GRecs} {vs : Vector FormRs 3} {ov oa : Nat} {fA : FormRs} {d : DataMem} {s : GShape}
    (hat : GAt { r0 with fs := memVals ov vs ++ [(oa, fA)] } d (fr0 m0) s) :
    GAt { r0 with fs := memVals ov vs } d (fr0 m0) { s with forms := s.forms.take 3 } ∧
      FormAt d (off (fr0 m0) oa) fA ((s.forms.drop 3).headD none) ∧
      s.blocks { r0 with fs := memVals ov vs ++ [(oa, fA)] } = GShape.blocks { r0 with fs := memVals ov vs }
        { s with forms := s.forms.take 3 } ++ formBlocks ((s.forms.drop 3).headD none) := by
  obtain ⟨hat0, hl, hts, hbs⟩ := GAt.split (rk := { r0 with fs := memVals ov vs }) hat
  simp only [show (memVals ov vs).length = 3 from rfl] at hat0 hl hts hbs
  obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hl
  have := hts 0 (by simp) (by simp [ht])
  simp only [ht] at this hbs ⊢
  exact ⟨hat0, this, by simpa using hbs⟩

omit [Host] in
/-- The three values at the frame's `ov`, as a slice of forms. -/
theorem vals_slice {r0 : GRecs} {vs : Vector FormRs 3} {ov : Nat} {d : DataMem} {s : GShape}
    (hat0 : GAt { r0 with fs := memVals ov vs } d (fr0 m0) { s with forms := s.forms.take 3 }) :
    FormSliceAt d (fr0 m0 + BitVec.ofNat 64 ov) vs.toList (s.forms.take 3) := by
  obtain ⟨-, -, -, hl, h5⟩ := hat0
  have hl3 : (s.forms.take 3).length = 3 := hl
  refine ⟨by rw [hl3]; simp, fun i h h' => ?_⟩
  have hi : i < 3 := by simpa using h
  have := (h5 i (by simpa [memVals] using hi) h').1
  rw [memVals_get ov vs i hi] at this
  have hoff : ∀ x y, off (fr0 m0 + BitVec.ofNat 64 x) y = off (fr0 m0) (x + y) := fun x y => by
    rw [Term.off_add, off]
  rw [hoff]
  exact this

/-- **The values' and the address's heights** for a row's call: the address of height `0` (`oa ∈ r0.hz`), the
values' height words the cut's words at `ov + 8`, `ov + 32` (at most `1`) and `0` at `ov + 56`. -/
theorem vals_heights {c iA retA : Nat} {regsA : List (Reg64 × Sym)} {wA : List Write} {bl : List (Nat × Nat)}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutB iA regsA wA bl retA) P g st) (hA0 : Std0 (cutB iA regsA wA bl retA) = true)
    {Sy : SState} {d1 : MachineData} (hm : Match ((cutB iA regsA wA bl retA).envAt k g st.data) Sy d1)
    {r0 : GRecs} {vs : Vector FormRs 3} {ov oa : Nat} {fA : FormRs} {pad : List (BitVec 64 × Nat)}
    (hF : GFacts rt σ0 m0 c { r0 with fs := memVals ov vs ++ [(oa, fA)] } pad g d1) (hza : oa ∈ r0.hz)
    (hov : ov + 72 ≤ 2064) {j1 j2 : Nat}
    (hv1 : hasWord (cutB iA regsA wA bl retA) Sy ⟨0, ov + 8, 8, .var j1⟩ = true)
    (hv2 : hasWord (cutB iA regsA wA bl retA) Sy ⟨0, ov + 32, 8, .var j2⟩ = true)
    (hv3 : hasWord (cutB iA regsA wA bl retA) Sy ⟨0, ov + 56, 8, .lit 0⟩ = true)
    (hq1 : (g j1).toNat ≤ 1) (hq2 : (g j2).toNat ≤ 1) :
    HeightsAt d1.dmem (off (fr0 m0) oa) 1 1 ∧ HeightsAt d1.dmem (off (fr0 m0) ov) 3 1 := by
  have hb0 := frame_region (d := st.data) hA hA0
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨-, -, σ, s, -, -, -, hat⟩, -⟩ := hF
    obtain ⟨-, -, -, hl, h5⟩ := hat
    have H0 : HeightsAt d1.dmem (off (fr0 m0) oa) 1 0 :=
      (h5 3 (by simp [memVals]) (by rw [hl]; simp [memVals])).2 hza
    intro i hi
    obtain ⟨h, hu, hle⟩ := H0 i hi
    exact ⟨h, hu, by omega⟩
  · have hu : ∀ {w : Write}, hasWord (cutB iA regsA wA bl retA) Sy w = true → w.r = 0 → w.off + 8 ≤ 2072 →
        UsizeAt d1.dmem (fr0 m0 + BitVec.ofNat 64 w.off)
          (w.v.eval ((cutB iA regsA wA bl retA).envAt k g st.data)).toNat := fun hw hr ho => by
      have := usize_has hA hm hw (by rw [hr]; exact hb0) ho
      exact this
    have e : ∀ x : Nat, off (off (fr0 m0) ov) x = fr0 m0 + BitVec.ofNat 64 (ov + x) := fun x => addr_add _ _ _
    intro i hi
    show ∃ h, UsizeAt d1.dmem (off (off (fr0 m0) ov) (24 * i + 8)) h ∧ h ≤ 1
    rw [e]
    have u1 := hu hv1 rfl (by simp only; omega)
    have u2 := hu hv2 rfl (by simp only; omega)
    have u3 := hu hv3 rfl (by simp only; omega)
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact ⟨_, u1, hq1⟩
    · exact ⟨_, u2, hq2⟩
    · exact ⟨_, u3, show (BitVec.ofNat 64 0).toNat ≤ 1 by decide⟩

/-- **`memory(address, cnt, values)`**, from a cut `A` of B filling the blocks `bl` (regions) to `B`, which keeps
`A`'s first `p` regions: the values three records at the frame's `ov`, their height words the ghosts `j1` and `j2`
(at most `1`) and `0`; the address the record at `oa`, of height `0` (`oa ∈ r0.hz`); `memory` at height `1`. -/
theorem f_memB (hp : Placed code k) (hmem : MemorySpec rt Sr) (hSr : memoryStack Sr 1 + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0)
    {c iA retA : Nat} {regsA : List (Reg64 × Sym)} {wA : List Write} {bl : List (Nat × Nat)} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState} {g : Nat → BitVec 64} {st : MachineState}
    (hw : run code jt cs iA (cutB iA regsA wA bl retA).S = some [⟨cnd, Sy, .call memoryLabel B.i⟩])
    (hret : retA = B.i) (hA0 : Std0 (cutB iA regsA wA bl retA) = true) (hB0 : Std0 B = true)
    (hdg : DirtyG (cutB iA regsA wA bl retA) = true) (hlg : LimG (cutB iA regsA wA bl retA) [(0, 0, 2064)] = true)
    (hbn : BornG (cutB iA regsA wA bl retA) = true) (hAl : LabsOk (cutB iA regsA wA bl retA) = true)
    {p : Nat} (hp10 : 10 ≤ p) (hBr : B.rs = (cutB iA regsA wA bl retA).rs.take p) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG)
    {r0 : GRecs} {f : FlushesRs} (hfl0 : r0.fl = some f) {vs : Vector FormRs 3}
    {fA : FormRs} {ov oa cnt : Nat} (hza : oa ∈ r0.hz)
    (hwr : ∀ w ∈ [(r0.fo, 48), (oa, 24), (ov, 72)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2)
    (hwp : [(r0.fo, 48), (oa, 24), (ov, 72)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hok : callOk2 [] [] [] (cutB iA regsA wA bl retA) B p Sy [(0, 0, 2064)]
      ([(r0.fo, 48), (oa, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : ((cutB iA regsA wA bl retA).dirty ++ [(0, 0, 2064)] ++ [(r0.fo, 48), (oa, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (cutB iA regsA wA bl retA) B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 r0.fo))
    (hrsi : Sy.reg .rsi = some (.ptr 0 oa)) (hrcx : Sy.reg .rcx = some (.ptr 0 ov))
    (hrdx : Sy.reg .rdx = some (.lit cnt)) (hcnt : cnt < 2 ^ 64)
    {j1 j2 : Nat} (hv1 : hasWord (cutB iA regsA wA bl retA) Sy ⟨0, ov + 8, 8, .var j1⟩ = true)
    (hv2 : hasWord (cutB iA regsA wA bl retA) Sy ⟨0, ov + 32, 8, .var j2⟩ = true)
    (hv3 : hasWord (cutB iA regsA wA bl retA) Sy ⟨0, ov + 56, 8, .lit 0⟩ = true)
    (hun : (({ r0 with fs := memVals ov vs ++ [(oa, fA)] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec : ∀ q ∈ ({ r0 with fl := none, fs := memVals ov vs } : GRecs).recs,
      ∀ w ∈ [(r0.fo, 48), (oa, 24)], q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : ∀ q ∈ ({ r0 with fs := memVals ov vs ++ [(oa, fA)] } : GRecs).recs, q.1 + q.2 ≤ 2072)
    (hrec3 : ∀ q ∈ ({ r0 with fl := none, fs := memVals ov vs } : GRecs).recs, q.1 + q.2 ≤ 2072)
    {Q : (Nat → BitVec 64) → Prop} (hQ : Q g → (g j1).toNat ≤ 1 ∧ (g j2).toNat ≤ 1)
    (hA : AtT k S σ0 m0 (cutB iA regsA wA bl retA) (FS rt σ0 m0 r0 (memVals ov vs ++ [(oa, fA)]) bl Q c) g st)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + c)) →
      gC [] [] [] ((cutB iA regsA wA bl retA).envAt k g st.data) d2 j = g j) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 B
      (GFacts rt σ0 m0 c { r0 with fl := some (f.memory fA cnt vs), fs := memVals ov vs } (blksAt bl g')) g' st')
      st := by
  have hS : 2064 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨by subst hret; rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 c { r0 with fs := memVals ov vs ++ [(oa, fA)] } (blksAt bl g)) hA.p.1
  have hb0 := frame_region (d := st.data) hA hA0
  have hwi := callOk2_within hok
  have hrod := rod_leaf hpre hS hA hA0 hdg hm hwi hlg
  have hF := GFacts.leaf hpre hS hA1 hA0 hm hwi (fun h => .inl h) hun hrec2
  obtain ⟨hq1, hq2⟩ := hQ hA.p.2
  obtain ⟨hHa, hHv⟩ := vals_heights hA hA0 hm hF hza (hwr (ov, 72) (by simp)).2.1 hv1 hv2 hv3 hq1 hq2
  have hreg : ∀ (r : Reg64) (o : Nat), Sy.reg r = some (.ptr 0 o) →
      reg st1.data r = fr0 m0 + BitVec.ofNat 64 o := fun r o hr => by
    rw [show reg st1.data r = _ from hm.regs r _ hr]
    show ((cutB iA regsA wA bl retA).envAt k g st.data).base 0 + BitVec.ofInt 64 ((o : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrdi1 := hreg .rdi _ hrdi
  have hrsi1 := hreg .rsi oa hrsi
  have hrcx1 := hreg .rcx ov hrcx
  have hrdx1 : (reg st1.data .rdx).toNat = cnt := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]
    show (BitVec.ofNat 64 cnt).toNat = cnt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcnt]
  have hkeep : ∀ s, GAt { r0 with fs := memVals ov vs } st1.data.dmem (fr0 m0) s →
      GAt { r0 with fl := none, fs := memVals ov vs } st1.data.dmem (fr0 m0) s := fun s h =>
    ⟨h.1, h.2.1, fun _ h => by simp at h, h.2.2.2⟩
  refine Eventually.mono (g_rowsP (S' := memoryStack Sr 1) (l := memoryLabel)
    (Pc := fun σ s => MemoryPre rt (memoryStack Sr 1) 1 σ s.fl.push.buf s.fl.pull.buf f.push.length
      f.pull.length fA ((s.forms.drop 3).headD none) vs (s.forms.take 3))
    (Qc := fun σ s => MemoryPost rt (memoryStack Sr 1) σ s.fl.push.buf s.fl.pull.buf f.push.length
      f.pull.length fA ((s.forms.drop 3).headD none) vs)
    (r := { r0 with fs := memVals ov vs ++ [(oa, fA)] })
    (rk := { r0 with fl := none, fs := memVals ov vs }) (push := (rowOf (({} : FlushesRs).memory fA cnt vs)).1)
    (pull := (rowOf (({} : FlushesRs).memory fA cnt vs)).2)
    (X := fun s => formBlocks ((s.forms.drop 3).headD none))
    (sk := fun s => { s with forms := s.forms.take 3 }) (ws := [(oa, 24)]) (padF := blksAt bl)
    (fun σ s => hmem _ 1 σ _ _ _ _ _ _ _ _ le_rfl) hSr hpre hA0 hB0 cutG_take10 hp10 hBr hAl hBal hBb hbn
    hfl0 rfl rfl rfl rfl hA hm
    hpc hF (fun s hat => ?_) (fun s hat j hj b sz hb i hi => ?_)
    (fun w hw' => (hwr w (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw' ⊢
      rcases hw' with h | h
      · exact .inl h
      · exact .inr (.inl h))).2.1) hok hcv hrsp hrec hrec3
    hg (fun _ => rfl) (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_) (fun σ s d2 hq => ?_))
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p⟩
  · -- the records the call keeps
    obtain ⟨hat0, -, hbs⟩ := vals_split hat
    refine ⟨hkeep _ hat0, ?_⟩
    rw [hbs]
    refine List.perm_iff_count.mpr fun a => ?_
    simp [GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hfl0, List.count_append]
    omega
  · -- the born regions: the blocks being filled
    exact cutG_born (fun h => absurd h (by decide)) (fun x hx => List.mem_append_left _ hx)
      j hj b sz hb i hi
  · -- `memory`'s precondition
    obtain ⟨hat0, hfA, hbs⟩ := vals_split hat
    obtain ⟨hfl, hcap⟩ := hat.2.2.1 f hfl0
    let tA := (s.forms.drop 3).headD none
    let tv := s.forms.take 3
    let bl' := s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24 ++ (formBlocks tA ++ tv.flatMap formBlocks)
    let rest := blksAt bl g ++ (r0.rb g ++ (rowsBlocks s.fl ++
      GShape.blocks { r0 with fl := none, fs := [] } { s with forms := [] }))
    have hL : (blksAt bl g ++ (({ r0 with fs := memVals ov vs ++ [(oa, fA)] } : GRecs).rb g ++
        s.blocks { r0 with fs := memVals ov vs ++ [(oa, fA)] })).Perm (bl' ++ rest) := by
      rw [hbs]
      refine List.perm_iff_count.mpr fun a => ?_
      simp [bl', rest, tA, tv, GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hfl0, List.count_append]
      omega
    have hsub : ∀ x ∈ bl', x ∈ blksAt bl g ++ (({ r0 with fs := memVals ov vs ++ [(oa, fA)] } : GRecs).rb g ++
        s.blocks { r0 with fs := memVals ov vs ++ [(oa, fA)] }) :=
      fun x hx => hL.mem_iff.mpr (List.mem_append_left _ hx)
    have hbp : bl'.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
      ((hL.pairwise_iff fun {a b} h => apart_symm h).mp (live_pairwise hrt hperm)).sublist
        (List.sublist_append_left _ _)
    obtain ⟨hE, hSelf, hArgs, hCon⟩ := flushesArgs_of hpre hSr hrt hrsp1 hk0 hdf hrod
      (ws := [(r0.fo, 48), (oa, 24), (ov, 72)]) hwr hwp hfl hcap (bl := formBlocks tA ++ tv.flatMap formBlocks)
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact formBlocks_pos hx
        · obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hx
          exact formBlocks_pos ht) hbp
    show MemoryPre rt (memoryStack Sr 1) 1 σ s.fl.push.buf s.fl.pull.buf f.push.length f.pull.length fA tA vs tv
      st1.data
    unfold MemoryPre
    rw [hrdi1, hrsi1, hrcx1]
    exact ⟨hE, hSelf, hfA, vals_slice hat0, hHa, hHv, hArgs, hCon.sub fun r hr => List.mem_append_left _ hr⟩
  · -- `memory`'s postcondition, its row
    simp only [MemoryPost, hrdx1, hrdi1] at hq
    exact hq

/-- **`memory_if_any(flags, address, cnt, values)`**, from a cut `A` of B filling the blocks `bl` (regions) to `B`,
which keeps `A`'s first `p` regions: as `f_memB`, the flags `fl` in the region `rf` from `of` (the frame, or a block
being filled, `hfa` the facts a callee needs of them besides those of the frame's ranges). -/
theorem f_memIfAnyG (hp : Placed code k) (hmia : MemoryIfAnySpec rt Sr) (hSr : memoryIfAnyStack Sr 1 + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0)
    {c iA retA : Nat} {regsA : List (Reg64 × Sym)} {wA : List Write} {bl : List (Nat × Nat)} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState} {g : Nat → BitVec 64} {st : MachineState}
    (hw : run code jt cs iA (cutB iA regsA wA bl retA).S = some [⟨cnd, Sy, .call memoryIfAnyLabel B.i⟩])
    (hret : retA = B.i) (hA0 : Std0 (cutB iA regsA wA bl retA) = true) (hB0 : Std0 B = true)
    (hdg : DirtyG (cutB iA regsA wA bl retA) = true) (hlg : LimG (cutB iA regsA wA bl retA) [(0, 0, 2064)] = true)
    (hbn : BornG (cutB iA regsA wA bl retA) = true) (hAl : LabsOk (cutB iA regsA wA bl retA) = true)
    {p : Nat} (hp10 : 10 ≤ p) (hBr : B.rs = (cutB iA regsA wA bl retA).rs.take p) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG)
    {r0 : GRecs} {f : FlushesRs} (hfl0 : r0.fl = some f) {vs : Vector FormRs 3}
    {fA : FormRs} {ov oa cnt : Nat} (hza : oa ∈ r0.hz) {fl : List Nat} (hfl34 : fl.length ≤ 34)
    (hflx : ∀ x ∈ fl, x < 2 ^ 64)
    (hwr : ∀ w ∈ [(r0.fo, 48), (oa, 24), (ov, 72)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2)
    (hwp : [(r0.fo, 48), (oa, 24), (ov, 72)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hok : callOk2 [] [] [] (cutB iA regsA wA bl retA) B p Sy [(0, 0, 2064)]
      ([(r0.fo, 48), (oa, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : ((cutB iA regsA wA bl retA).dirty ++ [(0, 0, 2064)] ++ [(r0.fo, 48), (oa, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (cutB iA regsA wA bl retA) B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 r0.fo))
    {rf ofl : Nat} {bf : BitVec 64} {nf : Nat}
    (hrf : ((cutB iA regsA wA bl retA).regions g)[rf]? = some (bf, nf)) (hofl : ofl + 8 * fl.length ≤ nf)
    (hrsi : Sy.reg .rsi = some (.ptr rf ofl)) (hrdx : Sy.reg .rdx = some (.lit fl.length))
    (hflw : (natsW rf ofl fl).all (hasWord (cutB iA regsA wA bl retA) Sy) = true)
    (hrcx : Sy.reg .rcx = some (.ptr 0 oa)) (hr9 : Sy.reg .r9 = some (.ptr 0 ov))
    (hr8 : Sy.reg .r8 = some (.lit cnt)) (hcnt : cnt < 2 ^ 64)
    {j1 j2 : Nat} (hv1 : hasWord (cutB iA regsA wA bl retA) Sy ⟨0, ov + 8, 8, .var j1⟩ = true)
    (hv2 : hasWord (cutB iA regsA wA bl retA) Sy ⟨0, ov + 32, 8, .var j2⟩ = true)
    (hv3 : hasWord (cutB iA regsA wA bl retA) Sy ⟨0, ov + 56, 8, .lit 0⟩ = true)
    (hun : (({ r0 with fs := memVals ov vs ++ [(oa, fA)] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec : ∀ q ∈ ({ r0 with fl := none, fs := memVals ov vs } : GRecs).recs,
      ∀ w ∈ [(r0.fo, 48), (oa, 24)], q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : ∀ q ∈ ({ r0 with fs := memVals ov vs ++ [(oa, fA)] } : GRecs).recs, q.1 + q.2 ≤ 2072)
    (hrec3 : ∀ q ∈ ({ r0 with fl := none, fs := memVals ov vs } : GRecs).recs, q.1 + q.2 ≤ 2072)
    {Q : (Nat → BitVec 64) → Prop} (hQ : Q g → (g j1).toNat ≤ 1 ∧ (g j2).toNat ≤ 1)
    (hA : AtT k S σ0 m0 (cutB iA regsA wA bl retA) (FS rt σ0 m0 r0 (memVals ov vs ++ [(oa, fA)]) bl Q c) g st)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + c)) →
      gC [] [] [] ((cutB iA regsA wA bl retA).envAt k g st.data) d2 j = g j)
    (hfa : ∀ (σ : RtState) (d1 : MachineData) (bP bL : Buf) (blk : List (BitVec 64 × Nat)),
      RtOk rt σ0 m0 σ d1 → (∀ x ∈ blksAt bl g ++ (bP.block 24 ++ bL.block 24 ++ blk), x ∈ σ.live) →
      (blksAt bl g ++ (bP.block 24 ++ bL.block 24 ++ blk)).Pairwise (fun b b' => Apart b.1 b.2 b'.1 b'.2) →
      (∀ x ∈ blksAt bl g ++ (bP.block 24 ++ bL.block 24 ++ blk), NewBlk σ0 m0 σ d1 x.1 x.2) →
      (∀ x ∈ blk, 0 < x.2) → rspOf d1 = fr0 m0 → KeptRel (rtRel σ0.own) m0.dmem d1.dmem → d1.df = false →
      (∀ a, Rod σ0 S m0 a → d1.dmem.get? a = m0.dmem.get? a) →
      ArgsOk σ (memoryIfAnyStack Sr 1) bP bL (frameAreas m0 [(r0.fo, 48), (oa, 24), (ov, 72)]) blk d1 →
      FlushesConstsAt σ (memoryIfAnyStack Sr 1) (frameAreas m0 [(r0.fo, 48), (oa, 24), (ov, 72)] ++ bP.block 24 ++
        bL.block 24) d1 →
      ArgsOk σ (memoryIfAnyStack Sr 1) bP bL [(fr0 m0 + BitVec.ofNat 64 r0.fo, 48),
          (bf + BitVec.ofNat 64 ofl, 8 * fl.length), (fr0 m0 + BitVec.ofNat 64 oa, 24),
          (fr0 m0 + BitVec.ofNat 64 ov, 72)] blk d1 ∧
        FlushesConstsAt σ (memoryIfAnyStack Sr 1) ([(fr0 m0 + BitVec.ofNat 64 r0.fo, 48),
          (bf + BitVec.ofNat 64 ofl, 8 * fl.length), (fr0 m0 + BitVec.ofNat 64 oa, 24),
          (fr0 m0 + BitVec.ofNat 64 ov, 72)] ++ bP.block 24 ++ bL.block 24) d1 ∧ bf + BitVec.ofNat 64 ofl ≠ 0) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 B
      (GFacts rt σ0 m0 c { r0 with fl := some (f.memoryIfAny fl fA cnt vs), fs := memVals ov vs } (blksAt bl g'))
        g' st') st := by
  have hS : 2064 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨by subst hret; rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 c { r0 with fs := memVals ov vs ++ [(oa, fA)] } (blksAt bl g)) hA.p.1
  have hb0 := frame_region (d := st.data) hA hA0
  have hwi := callOk2_within hok
  have hrod := rod_leaf hpre hS hA hA0 hdg hm hwi hlg
  have hF := GFacts.leaf hpre hS hA1 hA0 hm hwi (fun h => .inl h) hun hrec2
  obtain ⟨hq1, hq2⟩ := hQ hA.p.2
  obtain ⟨hHa, hHv⟩ := vals_heights hA hA0 hm hF hza (hwr (ov, 72) (by simp)).2.1 hv1 hv2 hv3 hq1 hq2
  have hreg : ∀ (r : Reg64) (o : Nat), Sy.reg r = some (.ptr 0 o) →
      reg st1.data r = fr0 m0 + BitVec.ofNat 64 o := fun r o hr => by
    rw [show reg st1.data r = _ from hm.regs r _ hr]
    show ((cutB iA regsA wA bl retA).envAt k g st.data).base 0 + BitVec.ofInt 64 ((o : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hlit : ∀ (r : Reg64) (x : Nat), Sy.reg r = some (.lit x) → x < 2 ^ 64 → (reg st1.data r).toNat = x :=
    fun r x hr hx => by
      rw [show reg st1.data r = _ from hm.regs r _ hr]
      show (BitVec.ofNat 64 x).toNat = x
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  have hrdi1 := hreg .rdi _ hrdi
  have hrcx1 := hreg .rcx oa hrcx
  have hr91 := hreg .r9 ov hr9
  have hrsi1 : reg st1.data .rsi = bf + BitVec.ofNat 64 ofl := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    show ((cutB iA regsA wA bl retA).envAt k g st.data).base rf + BitVec.ofInt 64 ((ofl : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hrf]
  have hrdx1 := hlit .rdx _ hrdx (by omega)
  have hr81 := hlit .r8 _ hr8 hcnt
  have hnats : NatsAt st1.data.dmem (bf + BitVec.ofNat 64 ofl) fl := natsAt_has hA hm hrf hflw hofl hflx
  have hkeep : ∀ s, GAt { r0 with fs := memVals ov vs } st1.data.dmem (fr0 m0) s →
      GAt { r0 with fl := none, fs := memVals ov vs } st1.data.dmem (fr0 m0) s := fun s h =>
    ⟨h.1, h.2.1, fun _ h => by simp at h, h.2.2.2⟩
  refine Eventually.mono (g_rowsP (S' := memoryIfAnyStack Sr 1) (l := memoryIfAnyLabel)
    (Pc := fun σ s => MemoryIfAnyPre rt (memoryIfAnyStack Sr 1) 1 σ s.fl.push.buf s.fl.pull.buf f.push.length
      f.pull.length fl fA ((s.forms.drop 3).headD none) vs (s.forms.take 3))
    (Qc := fun σ s => MemoryIfAnyPost rt (memoryIfAnyStack Sr 1) σ s.fl.push.buf s.fl.pull.buf f.push.length
      f.pull.length fl fA ((s.forms.drop 3).headD none) vs)
    (r := { r0 with fs := memVals ov vs ++ [(oa, fA)] })
    (rk := { r0 with fl := none, fs := memVals ov vs })
    (push := (rowOf (({} : FlushesRs).memoryIfAny fl fA cnt vs)).1)
    (pull := (rowOf (({} : FlushesRs).memoryIfAny fl fA cnt vs)).2)
    (X := fun s => formBlocks ((s.forms.drop 3).headD none))
    (sk := fun s => { s with forms := s.forms.take 3 }) (ws := [(oa, 24)]) (padF := blksAt bl)
    (fun σ s => hmia _ 1 σ _ _ _ _ _ _ _ _ _ le_rfl) hSr hpre hA0 hB0 cutG_take10 hp10 hBr hAl hBal hBb hbn
    hfl0 rfl rfl rfl rfl hA hm
    hpc hF (fun s hat => ?_) (fun s hat j hj b sz hb i hi => ?_)
    (fun w hw' => (hwr w (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw' ⊢
      rcases hw' with h | h
      · exact .inl h
      · exact .inr (.inl h))).2.1) hok hcv hrsp hrec hrec3
    hg (fun _ => rfl) (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_) (fun σ s d2 hq => ?_))
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p⟩
  · -- the records the call keeps
    obtain ⟨hat0, -, hbs⟩ := vals_split hat
    refine ⟨hkeep _ hat0, ?_⟩
    rw [hbs]
    refine List.perm_iff_count.mpr fun a => ?_
    simp [GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hfl0, List.count_append]
    omega
  · -- the born regions: the blocks being filled
    exact cutG_born (fun h => absurd h (by decide)) (fun x hx => List.mem_append_left _ hx)
      j hj b sz hb i hi
  · -- `memory_if_any`'s precondition
    obtain ⟨hat0, hfA, hbs⟩ := vals_split hat
    obtain ⟨hfl, hcap⟩ := hat.2.2.1 f hfl0
    let tA := (s.forms.drop 3).headD none
    let tv := s.forms.take 3
    let blk := formBlocks tA ++ tv.flatMap formBlocks
    let bl' := s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24 ++ blk
    let rest := r0.rb g ++ (rowsBlocks s.fl ++
      GShape.blocks { r0 with fl := none, fs := [] } { s with forms := [] })
    have hL : (blksAt bl g ++ (({ r0 with fs := memVals ov vs ++ [(oa, fA)] } : GRecs).rb g ++
        s.blocks { r0 with fs := memVals ov vs ++ [(oa, fA)] })).Perm ((blksAt bl g ++ bl') ++ rest) := by
      rw [hbs]
      refine List.perm_iff_count.mpr fun a => ?_
      simp [bl', blk, rest, tA, tv, GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hfl0, List.count_append]
      omega
    have hsub : ∀ x ∈ blksAt bl g ++ bl', x ∈ blksAt bl g ++ (({ r0 with fs := memVals ov vs ++ [(oa, fA)] } :
        GRecs).rb g ++ s.blocks { r0 with fs := memVals ov vs ++ [(oa, fA)] }) :=
      fun x hx => hL.mem_iff.mpr (List.mem_append_left _ hx)
    have hbp : (blksAt bl g ++ bl').Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
      ((hL.pairwise_iff fun {a b} h => apart_symm h).mp (live_pairwise hrt hperm)).sublist
        (List.sublist_append_left _ _)
    obtain ⟨hE, hSelf, hArgs, hCon⟩ := flushesArgs_of hpre hSr hrt hrsp1 hk0 hdf hrod
      (ws := [(r0.fo, 48), (oa, 24), (ov, 72)]) hwr hwp hfl hcap (bl := blk)
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x (List.mem_append_right _ hx))),
        hnb x (hsub x (List.mem_append_right _ hx))⟩)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact formBlocks_pos hx
        · obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hx
          exact formBlocks_pos ht) (hbp.sublist (List.sublist_append_right _ _))
    obtain ⟨hArgs', hCon', hf0⟩ := hfa σ st1.data _ _ blk hrt
      (fun x hx => hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx))) hbp
      (fun x hx => hnb x (hL.mem_iff.mpr (by
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ (List.mem_append_left _ hx)
        · exact List.mem_append_left _ (List.mem_append_right _ hx))))
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact formBlocks_pos hx
        · obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hx
          exact formBlocks_pos ht) hrsp1 hk0 hdf hrod hArgs (hCon.sub fun r hr => List.mem_append_left _ hr)
    show MemoryIfAnyPre rt (memoryIfAnyStack Sr 1) 1 σ s.fl.push.buf s.fl.pull.buf f.push.length f.pull.length
      fl fA tA vs tv st1.data
    unfold MemoryIfAnyPre
    rw [hrdi1, hrsi1, hrcx1, hr91]
    exact ⟨hE, hSelf, hnats, fun _ => hf0, hrdx1, hfl34, hfA, vals_slice hat0, hHa, hHv, hArgs', hCon'⟩
  · -- `memory_if_any`'s postcondition, its row
    simp only [MemoryIfAnyPost, hr81, hrdi1] at hq
    exact hq

/-- **`memory_if_any` with its flags on the frame** (at `ofl`), `f_memIfAnyG`'s extra facts the frame's. -/
theorem f_memIfAnyB (hp : Placed code k) (hmia : MemoryIfAnySpec rt Sr) (hSr : memoryIfAnyStack Sr 1 + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0)
    {c iA retA : Nat} {regsA : List (Reg64 × Sym)} {wA : List Write} {bl : List (Nat × Nat)} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState} {g : Nat → BitVec 64} {st : MachineState}
    (hw : run code jt cs iA (cutB iA regsA wA bl retA).S = some [⟨cnd, Sy, .call memoryIfAnyLabel B.i⟩])
    (hret : retA = B.i) (hA0 : Std0 (cutB iA regsA wA bl retA) = true) (hB0 : Std0 B = true)
    (hdg : DirtyG (cutB iA regsA wA bl retA) = true) (hlg : LimG (cutB iA regsA wA bl retA) [(0, 0, 2064)] = true)
    (hbn : BornG (cutB iA regsA wA bl retA) = true) (hAl : LabsOk (cutB iA regsA wA bl retA) = true)
    {p : Nat} (hp10 : 10 ≤ p) (hBr : B.rs = (cutB iA regsA wA bl retA).rs.take p) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG)
    {r0 : GRecs} {f : FlushesRs} (hfl0 : r0.fl = some f) {vs : Vector FormRs 3}
    {fA : FormRs} {ov oa cnt : Nat} (hza : oa ∈ r0.hz) {fl : List Nat} (hfl34 : fl.length ≤ 34)
    (hflx : ∀ x ∈ fl, x < 2 ^ 64) {ofl : Nat}
    (hwr : ∀ w ∈ [(r0.fo, 48), (ofl, 8 * fl.length), (oa, 24), (ov, 72)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2)
    (hwp : [(r0.fo, 48), (ofl, 8 * fl.length), (oa, 24), (ov, 72)].Pairwise
      fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hok : callOk2 [] [] [] (cutB iA regsA wA bl retA) B p Sy [(0, 0, 2064)]
      ([(r0.fo, 48), (oa, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : ((cutB iA regsA wA bl retA).dirty ++ [(0, 0, 2064)] ++ [(r0.fo, 48), (oa, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (cutB iA regsA wA bl retA) B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 r0.fo))
    (hrsi : Sy.reg .rsi = some (.ptr 0 ofl)) (hrdx : Sy.reg .rdx = some (.lit fl.length))
    (hflw : (natsW 0 ofl fl).all (hasWord (cutB iA regsA wA bl retA) Sy) = true)
    (hrcx : Sy.reg .rcx = some (.ptr 0 oa)) (hr9 : Sy.reg .r9 = some (.ptr 0 ov))
    (hr8 : Sy.reg .r8 = some (.lit cnt)) (hcnt : cnt < 2 ^ 64)
    {j1 j2 : Nat} (hv1 : hasWord (cutB iA regsA wA bl retA) Sy ⟨0, ov + 8, 8, .var j1⟩ = true)
    (hv2 : hasWord (cutB iA regsA wA bl retA) Sy ⟨0, ov + 32, 8, .var j2⟩ = true)
    (hv3 : hasWord (cutB iA regsA wA bl retA) Sy ⟨0, ov + 56, 8, .lit 0⟩ = true)
    (hun : (({ r0 with fs := memVals ov vs ++ [(oa, fA)] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec : ∀ q ∈ ({ r0 with fl := none, fs := memVals ov vs } : GRecs).recs,
      ∀ w ∈ [(r0.fo, 48), (oa, 24)], q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : ∀ q ∈ ({ r0 with fs := memVals ov vs ++ [(oa, fA)] } : GRecs).recs, q.1 + q.2 ≤ 2072)
    (hrec3 : ∀ q ∈ ({ r0 with fl := none, fs := memVals ov vs } : GRecs).recs, q.1 + q.2 ≤ 2072)
    {Q : (Nat → BitVec 64) → Prop} (hQ : Q g → (g j1).toNat ≤ 1 ∧ (g j2).toNat ≤ 1)
    (hA : AtT k S σ0 m0 (cutB iA regsA wA bl retA) (FS rt σ0 m0 r0 (memVals ov vs ++ [(oa, fA)]) bl Q c) g st)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + c)) →
      gC [] [] [] ((cutB iA regsA wA bl retA).envAt k g st.data) d2 j = g j) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 B
      (GFacts rt σ0 m0 c { r0 with fl := some (f.memoryIfAny fl fA cnt vs), fs := memVals ov vs } (blksAt bl g'))
        g' st') st := by
  have hS : 2064 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  have hb0 := frame_region (d := st.data) hA hA0
  have hw3 : ∀ w ∈ [(r0.fo, 48), (oa, 24), (ov, 72)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2 :=
    fun w hw' => hwr w (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw' ⊢
      rcases hw' with h | h | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h)))
  have hwp3 : [(r0.fo, 48), (oa, 24), (ov, 72)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1 := by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hwp
    obtain ⟨-, h3⟩ := List.pairwise_cons.mp h2
    refine List.Pairwise.cons (fun w hw => ?_) h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
  have hofl2 := hwr (ofl, 8 * fl.length) (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only at hofl2
  have hofl := hofl2.2.1
  refine f_memIfAnyG (rf := 0) (bf := fr0 m0) (nf := 2072) hp hmia hSr hpre hw hret hA0 hB0 hdg hlg hbn
    hAl hp10 hBr hBal hBb hfl0 hza hfl34 hflx hw3 hwp3 hok hcv hrsp hrdi
    (frame_region (d := st.data) hA hA0) (by omega) hrsi hrdx hflw hrcx hr9 hr8 hcnt hv1 hv2 hv3
    hun hrec hrec2 hrec3 hQ hA hg fun σ d1 bP bL blk hrt hlv hpw hnb hpos hrsp1 hk0 hdf hrod hArgs hCon => ?_
  obtain ⟨hA1, hA2, hA3, hA4⟩ := frameArgs_of hpre hSr hrt hrsp1 hk0
    (ws := [(r0.fo, 48), (ofl, 8 * fl.length), (oa, 24), (ov, 72)]) hwr hwp (bl := bP.block 24 ++ bL.block 24 ++ blk)
    (fun x hx => ⟨hlv x (List.mem_append_right _ hx),
      hnb x (List.mem_append_right _ hx)⟩)
    (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        exacts [Buf.block_pos (by decide) hx, Buf.block_pos (by decide) hx]
      · exact hpos x hx)
    (hpw.sublist (List.sublist_append_right _ _))
  have hfc := fconsts_of hpre hSr hrt hrsp1 hrod (ws := [(ofl, 8 * fl.length)])
    fun w hw => by rw [List.mem_singleton.mp hw]; exact ⟨hofl2.1, hofl2.2.1⟩
  refine ⟨⟨hA1, hA2, fun x hx => hA3 x (List.mem_append_right _ hx), hA4⟩,
    fconsts_perm (fconsts_append hfc hCon) (List.perm_iff_count.mpr fun a => ?_), fun h => ?_⟩
  · simp only [frameAreas, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil]
    omega
  · have h' := frame_toNat hpre hS (j := ofl) (by omega)
    rw [show rspOf m0 - BitVec.ofNat 64 2064 + BitVec.ofNat 64 ofl = 0 from h] at h'
    have : (0 : BitVec 64).toNat = 0 := rfl
    omega

/-- **`memory_if_any` with its flags in a block being filled** (the region `rf` of the block `(jb, nb)`, from its
first byte), `f_memIfAnyG`'s extra facts the block's: a range of a live block. -/
theorem f_memIfAnyH (hp : Placed code k) (hmia : MemoryIfAnySpec rt Sr) (hSr : memoryIfAnyStack Sr 1 + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0)
    {c iA retA : Nat} {regsA : List (Reg64 × Sym)} {wA : List Write} {bl : List (Nat × Nat)} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState} {g : Nat → BitVec 64} {st : MachineState}
    (hw : run code jt cs iA (cutB iA regsA wA bl retA).S = some [⟨cnd, Sy, .call memoryIfAnyLabel B.i⟩])
    (hret : retA = B.i) (hA0 : Std0 (cutB iA regsA wA bl retA) = true) (hB0 : Std0 B = true)
    (hdg : DirtyG (cutB iA regsA wA bl retA) = true) (hlg : LimG (cutB iA regsA wA bl retA) [(0, 0, 2064)] = true)
    (hbn : BornG (cutB iA regsA wA bl retA) = true) (hAl : LabsOk (cutB iA regsA wA bl retA) = true)
    {p : Nat} (hp10 : 10 ≤ p) (hBr : B.rs = (cutB iA regsA wA bl retA).rs.take p) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG)
    {r0 : GRecs} {f : FlushesRs} (hfl0 : r0.fl = some f) {vs : Vector FormRs 3}
    {fA : FormRs} {ov oa cnt : Nat} (hza : oa ∈ r0.hz) {fl : List Nat} (hfl34 : fl.length ≤ 34)
    (hflx : ∀ x ∈ fl, x < 2 ^ 64)
    (hwr : ∀ w ∈ [(r0.fo, 48), (oa, 24), (ov, 72)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2)
    (hwp : [(r0.fo, 48), (oa, 24), (ov, 72)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    {rf jb nb : Nat} (hjb : (jb, nb) ∈ bl) (hnb : 8 * fl.length ≤ nb) (hnb0 : 0 < nb)
    (hrf : ∀ g', ((cutB iA regsA wA bl retA).regions g')[rf]? = some (g' jb, nb))
    (hok : callOk2 [] [] [] (cutB iA regsA wA bl retA) B p Sy [(0, 0, 2064)]
      ([(r0.fo, 48), (oa, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : ((cutB iA regsA wA bl retA).dirty ++ [(0, 0, 2064)] ++ [(r0.fo, 48), (oa, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (cutB iA regsA wA bl retA) B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 r0.fo))
    (hrsi : Sy.reg .rsi = some (.ptr rf 0)) (hrdx : Sy.reg .rdx = some (.lit fl.length))
    (hflw : (natsW rf 0 fl).all (hasWord (cutB iA regsA wA bl retA) Sy) = true)
    (hrcx : Sy.reg .rcx = some (.ptr 0 oa)) (hr9 : Sy.reg .r9 = some (.ptr 0 ov))
    (hr8 : Sy.reg .r8 = some (.lit cnt)) (hcnt : cnt < 2 ^ 64)
    {j1 j2 : Nat} (hv1 : hasWord (cutB iA regsA wA bl retA) Sy ⟨0, ov + 8, 8, .var j1⟩ = true)
    (hv2 : hasWord (cutB iA regsA wA bl retA) Sy ⟨0, ov + 32, 8, .var j2⟩ = true)
    (hv3 : hasWord (cutB iA regsA wA bl retA) Sy ⟨0, ov + 56, 8, .lit 0⟩ = true)
    (hun : (({ r0 with fs := memVals ov vs ++ [(oa, fA)] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec : ∀ q ∈ ({ r0 with fl := none, fs := memVals ov vs } : GRecs).recs,
      ∀ w ∈ [(r0.fo, 48), (oa, 24)], q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : ∀ q ∈ ({ r0 with fs := memVals ov vs ++ [(oa, fA)] } : GRecs).recs, q.1 + q.2 ≤ 2072)
    (hrec3 : ∀ q ∈ ({ r0 with fl := none, fs := memVals ov vs } : GRecs).recs, q.1 + q.2 ≤ 2072)
    {Q : (Nat → BitVec 64) → Prop} (hQ : Q g → (g j1).toNat ≤ 1 ∧ (g j2).toNat ≤ 1)
    (hA : AtT k S σ0 m0 (cutB iA regsA wA bl retA) (FS rt σ0 m0 r0 (memVals ov vs ++ [(oa, fA)]) bl Q c) g st)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + c)) →
      gC [] [] [] ((cutB iA regsA wA bl retA).envAt k g st.data) d2 j = g j) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 B
      (GFacts rt σ0 m0 c { r0 with fl := some (f.memoryIfAny fl fA cnt vs), fs := memVals ov vs } (blksAt bl g'))
        g' st') st := by
  have hx : (g jb, nb) ∈ blksAt bl g := List.mem_map.mpr ⟨(jb, nb), hjb, rfl⟩
  refine f_memIfAnyG (rf := rf) (ofl := 0) (bf := g jb) (nf := nb) hp hmia hSr hpre hw hret hA0 hB0
    hdg hlg hbn hAl hp10 hBr hBal hBb hfl0 hza hfl34 hflx hwr hwp hok hcv hrsp hrdi (hrf g) (by omega) hrsi hrdx hflw
    hrcx hr9 hr8 hcnt hv1 hv2 hv3 hun hrec hrec2 hrec3 hQ hA hg
    fun σ d1 bP bL blk hrt hlv hpw hnb' hpos hrsp1 hk0 hdf hrod hArgs hCon => ?_
  have hlive : (g jb, nb) ∈ σ.live :=
    hlv _ (List.mem_append_left _ hx)
  have hNB := hnb' _ (List.mem_append_left _ hx)
  obtain ⟨hA1, hA2, hA3, hA4⟩ := frameArgs_of hpre hSr hrt hrsp1 hk0 (ws := [(r0.fo, 48), (oa, 24), (ov, 72)]) hwr hwp
    (bl := (g jb, nb) :: (bP.block 24 ++ bL.block 24 ++ blk))
    (fun x hx' => by
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact ⟨hlive, hNB⟩
      · exact ⟨hlv x (List.mem_append_right _ hx'),
          hnb' x (List.mem_append_right _ hx')⟩)
    (fun x hx' => by
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact hnb0
      rcases List.mem_append.mp hx' with hx' | hx'
      · rcases List.mem_append.mp hx' with hx' | hx'
        exacts [Buf.block_pos (by decide) hx', Buf.block_pos (by decide) hx']
      · exact hpos x hx')
    (List.pairwise_cons.mpr
      ⟨fun y hy => (List.pairwise_append.mp hpw).2.2 _ hx y hy, (List.pairwise_append.mp hpw).2.1⟩)
  obtain ⟨-, hmap, -⟩ := hA3 _ List.mem_cons_self
  have hgot : GotApart (g jb) nb := hrt.1.2.2.2.1 _ hlive
  have hsubR : ∀ p, InRange (g jb) (8 * fl.length) p → InRange (g jb) nb p := fun p hp => by
    unfold InRange at hp ⊢; omega
  show ArgsOk σ (memoryIfAnyStack Sr 1) bP bL [(fr0 m0 + BitVec.ofNat 64 r0.fo, 48),
      (g jb + BitVec.ofNat 64 0, 8 * fl.length), (fr0 m0 + BitVec.ofNat 64 oa, 24),
      (fr0 m0 + BitVec.ofNat 64 ov, 72)] blk d1 ∧
    FlushesConstsAt σ (memoryIfAnyStack Sr 1) ([(fr0 m0 + BitVec.ofNat 64 r0.fo, 48),
      (g jb + BitVec.ofNat 64 0, 8 * fl.length), (fr0 m0 + BitVec.ofNat 64 oa, 24),
      (fr0 m0 + BitVec.ofNat 64 ov, 72)] ++ bP.block 24 ++ bL.block 24) d1 ∧ g jb + BitVec.ofNat 64 0 ≠ 0
  rw [show g jb + BitVec.ofNat 64 0 = g jb from BitVec.add_zero _]
  refine ⟨⟨fun r hr => ?_, fun a ⟨r, hr, ha⟩ => ?_, fun x hx' => hA3 x (List.mem_cons_of_mem _
    (List.mem_append_right _ hx')), disjoint_sub hA4 ((List.Perm.append_left _ (List.Perm.swap _ _ _)).trans
      List.perm_middle) (List.Perm.swap _ _ _) hnb⟩, ?_, (hrt.1.2.1.2.2 _ hlive).2.2.1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hA1 _ List.mem_cons_self
    · exact ⟨fun i hi => hmap i (by omega), fun l hl i hi hin => hgot l hl i hi (hsubR _ hin)⟩
    · exact hA1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hA1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hA2 a ⟨_, List.mem_cons_self, ha⟩
    · have ha' := hsubR a ha
      unfold InRange at ha'
      have := (hNB.2.2 _ ha').2
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq,
        show (g jb, nb).1 + (a - g jb) = a by simp only; rw [BitVec.add_comm, BitVec.sub_add_cancel]] at this
    · exact hA2 a ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ha⟩
    · exact hA2 a ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ha⟩
  · exact fconsts_perm (fconsts_blk hpre hCon hNB hnb0 hnb)
      ((List.perm_append_singleton _ _).trans (List.Perm.swap _ _ _))

/-- **`constant(0)` built inline a record**, from a cut `A` of B filling the blocks `bl` and then one more block
(ghost `j`, region `rl`) to `B`, which keeps `A`'s first `p` regions: the leaf moves the forms `fs` by `ρ` and writes
the constant's form at the frame's `oc`, its leaf the last block. -/
theorem f_constB (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S)
    {c iA retA j rl : Nat} {regsA : List (Reg64 × Sym)} {wA : List Write} {bl : List (Nat × Nat)} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState}
    (hw : run code jt cs iA (cutB iA regsA wA (bl ++ [(j, 544)]) retA).S = some [⟨cnd, Sy, .at B.i⟩])
    (hA0 : Std0 (cutB iA regsA wA (bl ++ [(j, 544)]) retA) = true) (hB0 : Std0 B = true) {p : Nat} (hp10 : 10 ≤ p)
    (hBr : B.rs = (cutB iA regsA wA (bl ++ [(j, 544)]) retA).rs.take p) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hAl : LabsOk (cutB iA regsA wA (bl ++ [(j, 544)]) retA) = true)
    {lim : List (Nat × Nat × Nat)} (hl : limG (bl ++ [(j, 544)]) lim labsB.length = true)
    (hok : edgeOk2 [] (cutB iA regsA wA (bl ++ [(j, 544)]) retA) B p Sy lim = true)
    (hwi : writesWithin Sy lim = true)
    (hcv : ((cutB iA regsA wA (bl ++ [(j, 544)]) retA).dirty ++ lim).all
      (coveredP [] [] (cutB iA regsA wA (bl ++ [(j, 544)]) retA) B p) = true)
    {r0 : GRecs} {fs : List (Nat × FormRs)} (ρ : Nat → Nat)
    (hun : (({ r0 with fs := [] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : ∀ q ∈ ({ r0 with fs := [] } : GRecs).recs, q.1 + q.2 ≤ 2072)
    (hmv : ((fs.map Prod.fst).all fun o => movedOk2 (cutB iA regsA wA (bl ++ [(j, 544)]) retA) Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 2064 ∧ ρ q.1 + 24 ≤ 2064) (hz : ∀ q ∈ fs, ρ q.1 ∈ r0.hz → q.1 ∈ r0.hz)
    (hrl : ∀ g, ((cutB iA regsA wA (bl ++ [(j, 544)]) retA).regions g)[rl]? = some (g j, 544))
    {oc : Nat} (hoc : oc + 24 ≤ 2072)
    (hinl : (formWr 0 oc rl ++ constW rl).all (hasWord (cutB iA regsA wA (bl ++ [(j, 544)]) retA) Sy) = true)
    (hlen : wroteLen Sy rl = true)
    {Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutB iA regsA wA (bl ++ [(j, 544)]) retA) (FS rt σ0 m0 r0 fs (bl ++ [(j, 544)]) Q c) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 B
      (FS rt σ0 m0 r0 (fs.map (fun q => (ρ q.1, q.2)) ++ [(oc, constant 0)]) bl Q c) g' st') st := by
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 c { r0 with fs := fs } (blksAt (bl ++ [(j, 544)]) g)) hA.p.1
  have hF := GFacts.leafMv hpre hS hA1 hA0 hm hwi (fun h => cutG_lim hA1 hl h) hun hrec2 ρ hmv hfr hz
  have hb0 := frame_region (d := st.data) hA hA0
  have hc := inline_const hA hm hb0 hoc (hrl g) hinl hlen
  have hF2 : GFacts rt σ0 m0 c { r0 with fs := fs.map (fun q => (ρ q.1, q.2)) ++ [(oc, constant 0)] }
      (blksAt bl g) g st1.data :=
    GFacts.addForm hF (by
        rw [constNode_blocks]
        simp only [blksAt, List.map_append, List.map_cons, List.map_nil]
        exact List.perm_append_comm) (by rw [off]; exact hc)
      fun _ => height_has hA hm hb0 hoc (List.all_eq_true.mp hinl _ (by simp [formWr]))
  exact g_drop (B := B) (p := p) hpre hS hA0 hB0 cutG_take10 hp10 hBr hAl hBal hBb hA hA.p.1
    (cutG_born (fun h => absurd h (by decide)) fun x hx => List.mem_append_left _ hx) hm hpc hok
    hcv ⟨hF2, hA.p.2⟩

/-- **`drop_glue::<[Form]>` of `n` forms**, from a cut `A` of B filling the blocks `bl` (regions) to `B`, which keeps
`A`'s first `p` regions: the forms `fs` at the frame's `o`, `o + 24`, … dropped. -/
theorem f_dropB (hp : Placed code k) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {c iA retA : Nat} {regsA : List (Reg64 × Sym)} {wA : List Write} {bl : List (Nat × Nat)} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState} {g : Nat → BitVec 64} {st : MachineState}
    (hw : run code jt cs iA (cutB iA regsA wA bl retA).S = some [⟨cnd, Sy, .call dropFormsLabel B.i⟩])
    (hret : retA = B.i) (hA0 : Std0 (cutB iA regsA wA bl retA) = true) (hB0 : Std0 B = true)
    (hbn : BornG (cutB iA regsA wA bl retA) = true) (hAl : LabsOk (cutB iA regsA wA bl retA) = true)
    {p : Nat} (hp10 : 10 ≤ p) (hBr : B.rs = (cutB iA regsA wA bl retA).rs.take p) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG)
    {r0 : GRecs} (hfs0 : r0.fs = []) {fs : List (Nat × FormRs)} {o : Nat}
    (ho : ∀ i (h : i < fs.length), fs[i].1 = o + 24 * i)
    (hwo : 8 ≤ o ∧ o + 24 * fs.length ≤ 2064 ∧ 0 < 24 * fs.length)
    (hok : callOk2 [] [] [] (cutB iA regsA wA bl retA) B p Sy [(0, 0, 2064)] [] [] = true)
    (hcv : ((cutB iA regsA wA bl retA).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [] []) (cutB iA regsA wA bl retA) B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 o))
    (hrsi : Sy.reg .rsi = some (.lit fs.length))
    (hun : (({ r0 with fs := fs } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : ∀ q ∈ ({ r0 with fs := fs } : GRecs).recs, q.1 + q.2 ≤ 2072) (hrec3 : ∀ q ∈ r0.recs, q.1 + q.2 ≤ 2072)
    (hlen : fs.length < 2 ^ 64)
    (hA : AtT k S σ0 m0 (cutB iA regsA wA bl retA) (GFacts rt σ0 m0 c { r0 with fs := fs } (blksAt bl g)) g st)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + c)) →
      gC [] [] [] ((cutB iA regsA wA bl retA).envAt k g st.data) d2 j = g j) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 B
      (GFacts rt σ0 m0 c r0 (blksAt bl g')) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨by subst hret; rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hwi := callOk2_within hok
  have hF := GFacts.leaf hpre hS hA hA0 hm hwi (fun h => .inl h) hun hrec2
  have hb0 := frame_region (d := st.data) hA hA0
  have hrdi1 : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show ((cutB iA regsA wA bl retA).envAt k g st.data).base 0 + BitVec.ofInt 64 ((o : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrsi1 : (reg st1.data .rsi).toNat = fs.length := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    exact Nat.mod_eq_of_lt hlen
  have hr : ({ r0 with fs := fs } : GRecs) = { r0 with fs := r0.fs ++ fs } := by rw [hfs0]; rfl
  have hsplit : ∀ s, GAt { r0 with fs := fs } st1.data.dmem (fr0 m0) s →
      GAt r0 st1.data.dmem (fr0 m0) { s with forms := [] } ∧ s.forms.length = fs.length ∧
        (∀ i (h : i < fs.length) (h' : i < s.forms.length), FormAt st1.data.dmem (off (fr0 m0) fs[i].1) fs[i].2
          s.forms[i]) ∧
        s.blocks { r0 with fs := fs } = GShape.blocks r0 { s with forms := [] } ++ s.forms.flatMap formBlocks :=
    fun s hat => by
      rw [hr] at hat
      obtain ⟨hat0, hl, hts, hbs⟩ := GAt.split (rk := r0) hat
      simp only [hfs0, List.length_nil, List.take_zero, List.drop_zero] at hat0 hl hts hbs
      refine ⟨hat0, hl, hts, ?_⟩
      rw [hr]
      simpa [hfs0] using hbs
  refine Eventually.mono (g_callG (Sr := Sr) (l := dropFormsLabel) (B := B) (σs := []) (res := [])
    (padF := blksAt bl) (r := { r0 with fs := fs }) (rk := r0) (r' := r0) (ws := [])
    (Pc := fun σ s => DropFormsPre rt Sr σ (fs.map Prod.snd) s.forms)
    (Qc := fun σ s => DropFormsPost rt Sr σ s.forms)
    (fun σ s m hP => (hdrop σ _ s.forms m hP).mono fun _ h => .inl h) hSr hpre hA0 hB0 cutG_take10 hp10 hBr hAl
    hBal hBb hbn hA hm hpc hF (fun _ h => by cases h) hok hcv hrsp (fun _ _ _ h => by cases h) hrec3 hg
    (fun _ => rfl) (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_)
    (fun s hat => ?_) (Q := fun _ => True) (fun _ => trivial) rfl)
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  · -- `drop_glue`'s precondition
    obtain ⟨-, hl, hts, hbs⟩ := hsplit s hat
    let gone := s.forms.flatMap formBlocks
    have hL : (blksAt bl g ++ (r0.rb g ++ s.blocks { r0 with fs := fs })).Perm
        (gone ++ (blksAt bl g ++ (r0.rb g ++ GShape.blocks r0 { s with forms := [] }))) := by
      rw [hbs]
      refine List.perm_iff_count.mpr fun a => ?_
      simp only [gone, List.count_append]
      omega
    have hsub : ∀ x ∈ gone, x ∈ blksAt bl g ++ (r0.rb g ++ s.blocks { r0 with fs := fs }) :=
      fun x hx => hL.mem_iff.mpr (List.mem_append_left _ hx)
    have hbp : gone.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
      ((hL.pairwise_iff fun {a b} h => apart_symm h).mp (live_pairwise hrt hperm)).sublist
        (List.sublist_append_left _ _)
    obtain ⟨-, hno, hlive, hdisj⟩ := frameArgs_of hpre hSr hrt hrsp1 hk0 (ws := [(o, 24 * fs.length)])
      (fun w hw' => by rw [List.mem_singleton] at hw'; subst hw'; exact hwo) (List.pairwise_singleton _ _)
      (bl := gone) (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩)
      (fun x hx => by
        obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hx
        exact formBlocks_pos ht) hbp
    have hfa : frameAreas m0 [(o, 24 * fs.length)] = [(reg st1.data .rdi, 24 * (fs.map Prod.snd).length)] := by
      simp [frameAreas, hrdi1]
    rw [hfa] at hno hdisj
    refine ⟨rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp1 hk0 hrt, hdf, by simpa using hrsi1, by simpa using hl,
      fun i hi hi' => ?_, hlive, hno, hdisj⟩
    have hi0 : i < fs.length := by simpa using hi
    have := hts i hi0 hi'
    rw [ho i hi0, off] at this
    rw [hrdi1, Term.off_add]
    simpa using this
  · -- the call: the trees freed, the other records kept
    obtain ⟨hat0, -, -, hbs⟩ := hsplit s hat
    refine ⟨{ s with forms := [] }, s.forms.flatMap formBlocks, [], hat0, ?_, fun j hj b sz hb i hi => ?_,
      fun σ d2 ⟨σ', hpost, hlv, hdf2⟩ => ⟨σ', [], _, hpost, fun a h => .inr h, fun a h hn => absurd h hn,
        ⟨_, [], [], ⟨σ'.live, hlv, by simp⟩, by simp, by simp⟩, (fun b hb => by cases hb), hdf2.1, hdf2.2,
        fun _ hsk => ⟨_, hsk, by simp⟩⟩⟩
    · rw [hbs, List.nil_append]
      exact List.perm_append_comm
    · exact cutG_born (fun h => absurd h (by decide)) (fun x hx => List.mem_append_left _ hx)
        j hj b sz hb i hi

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
