module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Limb
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.CKit

/-!
# `tables`' phase B: the steps of a cell's body

Each cell of the three loops builds its values, a `constant(0)` inline (`f_constL`), its address by a call of
`prod` (`f_prodL`, the address's height `0` recorded in `GRecs.hz`), then calls `memory` with values of height at
most `1` (`f_memL`: the limbs' height words are ghosts at most `1`, `FormPost`'s height clause) and drops the
values (`f_dropL`). The steps take a walk's facts as hypotheses, for a walk from any cut of B (`cutB`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`constant(0)` built inline a record**, from a cut `A` of B filling one block (ghost `j`, region `rl`) to `B`,
which keeps `A`'s first `p` regions: the leaf moves the forms `fs` by `ρ` and writes the constant's form at the
frame's `oc`, its leaf the block. -/
theorem f_constL (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S)
    {c iA retA j rl : Nat} {regsA : List (Reg64 × Sym)} {wA : List Write} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState}
    (hw : run code jt cs iA (cutB iA regsA wA [(j, 544)] retA).S = some [⟨cnd, Sy, .at B.i⟩])
    (hA0 : Std0 (cutB iA regsA wA [(j, 544)] retA) = true) (hB0 : Std0 B = true) {p : Nat} (hp10 : 10 ≤ p)
    (hBr : B.rs = (cutB iA regsA wA [(j, 544)] retA).rs.take p) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hAl : LabsOk (cutB iA regsA wA [(j, 544)] retA) = true)
    {lim : List (Nat × Nat × Nat)} (hl : limG [(j, 544)] lim labsB.length = true)
    (hok : edgeOk2 [] (cutB iA regsA wA [(j, 544)] retA) B p Sy lim = true) (hwi : writesWithin Sy lim = true)
    (hcv : ((cutB iA regsA wA [(j, 544)] retA).dirty ++ lim).all
      (coveredP [] [] (cutB iA regsA wA [(j, 544)] retA) B p) = true)
    {r0 : GRecs} {fs : List (Nat × FormRs)} (ρ : Nat → Nat)
    (hun : (({ r0 with fs := [] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : ∀ q ∈ ({ r0 with fs := [] } : GRecs).recs, q.1 + q.2 ≤ 2072)
    (hmv : ((fs.map Prod.fst).all fun o => movedOk2 (cutB iA regsA wA [(j, 544)] retA) Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 2064 ∧ ρ q.1 + 24 ≤ 2064) (hz : ∀ q ∈ fs, ρ q.1 ∈ r0.hz → q.1 ∈ r0.hz)
    (hrl : ∀ g, ((cutB iA regsA wA [(j, 544)] retA).regions g)[rl]? = some (g j, 544))
    {oc : Nat} (hoc : oc + 24 ≤ 2072)
    (hinl : (formWr 0 oc rl ++ constW rl).all (hasWord (cutB iA regsA wA [(j, 544)] retA) Sy) = true)
    (hlen : wroteLen Sy rl = true)
    {Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutB iA regsA wA [(j, 544)] retA) (FS rt σ0 m0 r0 fs [(j, 544)] Q c) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 B
      (FS rt σ0 m0 r0 (fs.map (fun q => (ρ q.1, q.2)) ++ [(oc, constant 0)]) [] Q c) g' st') st := by
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 c { r0 with fs := fs } (blksAt [(j, 544)] g)) hA.p.1
  have hF := GFacts.leafMv hpre hS hA1 hA0 hm hwi (fun h => cutG_lim hA1 hl h) hun hrec2 ρ hmv hfr hz
  have hb0 := frame_region (d := st.data) hA hA0
  have hc := inline_const hA hm hb0 hoc (hrl g) hinl hlen
  have hF2 : GFacts rt σ0 m0 c { r0 with fs := fs.map (fun q => (ρ q.1, q.2)) ++ [(oc, constant 0)] } [] g st1.data :=
    GFacts.addForm hF (by rw [constNode_blocks]; rfl) (by rw [off]; exact hc)
      fun _ => height_has hA hm hb0 hoc (List.all_eq_true.mp hinl _ (by simp [formWr]))
  exact g_drop (B := B) (p := p) hpre hS hA0 hB0 cutG_take10 hp10 hBr hAl hBal hBb hA hA.p.1
    (cutG_born (fun h => absurd h (by decide)) fun x hx => List.mem_append_left _ hx) hm hpc hok hcv
    ⟨hF2, hA.p.2⟩

/-- **`prod(a, b, e)` a record**, from a cut `A` of B (no blocks being filled) to `B`: the call's result at the
frame's `o`, of height `0` (`o` added to `GRecs.hz`). -/
theorem f_prodL (hp : Placed code k) (hprod : ProdSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {c iA retA : Nat} {regsA : List (Reg64 × Sym)} {wA : List Write} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState} {g : Nat → BitVec 64} {st : MachineState}
    (hw : run code jt cs iA (cutB iA regsA wA [] retA).S = some [⟨cnd, Sy, .call prodLabel B.i⟩])
    (hret : retA = B.i) (hA0 : Std0 (cutB iA regsA wA [] retA) = true) (hB0 : Std0 B = true)
    (hdg : DirtyG (cutB iA regsA wA [] retA) = true) (hlg : LimG (cutB iA regsA wA [] retA) [(0, 0, 2064)] = true)
    (hbn : BornG (cutB iA regsA wA [] retA) = true) (hAl : LabsOk (cutB iA regsA wA [] retA) = true)
    (hBr : B.rs = (cutB iA regsA wA [] retA).rs.take 50) (hBal : B.aliases = []) (hBb : B.bounds = alignedG)
    {o : Nat} (ho : 8 ≤ o) (ho' : o + 24 ≤ 2064)
    (hok : callOk2 [] [] [] (cutB iA regsA wA [] retA) B 50 Sy [(0, 0, 2064)] [(0, o, o + 24)] [] = true)
    (hcv : ((cutB iA regsA wA [] retA).dirty ++ [(0, 0, 2064)] ++ [(0, o, o + 24)]).all
      (coveredP [] (exOf [] []) (cutB iA regsA wA [] retA) B 50) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 o))
    {ssi sdx scx : Sym} (hrsi : Sy.reg .rsi = some ssi) (hrdx : Sy.reg .rdx = some sdx)
    (hrcx : Sy.reg .rcx = some scx) {a b e : Nat} {r0 : GRecs} {fs : List (Nat × FormRs)}
    (hab : GP r0.buf r0.cl c g → (ssi.eval ((cutB iA regsA wA [] retA).envAt k g st.data)).toNat = a ∧
      (sdx.eval ((cutB iA regsA wA [] retA).envAt k g st.data)).toNat = b ∧
      (scx.eval ((cutB iA regsA wA [] retA).envAt k g st.data)).toNat = e)
    (hun : (({ r0 with fs := fs } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec : ∀ q ∈ ({ r0 with fs := fs } : GRecs).recs, q.1 + q.2 ≤ o ∨ o + 24 ≤ q.1)
    (hrec2 : ∀ q ∈ ({ r0 with fs := fs } : GRecs).recs, q.1 + q.2 ≤ 2072)
    (hfo : ∀ q ∈ fs, q.1 ≠ o) (hvo : ∀ q ∈ r0.vs, q.1 ≠ o)
    {Q : (Nat → BitVec 64) → Prop} (hA : AtT k S σ0 m0 (cutB iA regsA wA [] retA) (FS rt σ0 m0 r0 fs [] Q c) g st)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + c)) →
      gC [] [] [] ((cutB iA regsA wA [] retA).envAt k g st.data) d2 j = g j)
    (hQ : ∀ d2, Q g → Q (gC [] [] [] ((cutB iA regsA wA [] retA).envAt k g st.data) d2)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 B
      (FS rt σ0 m0 { r0 with hz := r0.hz ++ [o] } (fs ++ [(o, prod a b e)]) [] Q c) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨by subst hret; rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 c { r0 with fs := fs } (blksAt [] g)) hA.p.1
  have hb0 := frame_region (d := st.data) hA hA0
  have hwi := callOk2_within hok
  have hrod := rod_leaf hpre hS hA hA0 hdg hm hwi hlg
  have hF := GFacts.leaf hpre hS hA1 hA0 hm hwi (fun h => .inl h) hun hrec2
  have hF' : GFacts rt σ0 m0 c { r0 with fs := fs, hz := r0.hz ++ [o] } [] g st1.data :=
    GFacts.setHz hF fun o' ho' => by
      rcases List.mem_append.mp ho' with h | h
      · exact .inl h
      · rw [List.mem_singleton] at h
        subst h
        exact .inr ⟨fun q hq => hfo q hq, fun q hq => hvo q hq⟩
  have hP : GP r0.buf r0.cl c g := hA.p.1.1.2.1
  obtain ⟨ha, hb, he⟩ := hab hP
  have hrdi1 : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show ((cutB iA regsA wA [] retA).envAt k g st.data).base 0 + BitVec.ofInt 64 ((o : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hr1 : (reg st1.data .rsi).toNat = a := by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]; exact ha
  have hr2 : (reg st1.data .rdx).toNat = b := by rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]; exact hb
  have hr3 : (reg st1.data .rcx).toNat = e := by rw [show reg st1.data .rcx = _ from hm.regs .rcx _ hrcx]; exact he
  refine Eventually.mono (g_call (Sr := Sr) (l := prodLabel) (B := B) (σs := []) (res := [])
    (padF := fun _ => []) (r := { r0 with fs := fs, hz := r0.hz ++ [o] })
    (r' := { r0 with fs := fs ++ [(o, prod a b e)], hz := r0.hz ++ [o] })
    (Pc := fun σ => ProdPre rt Sr σ) (Qc := fun σ => ProdPost rt Sr σ) hprod hSr hpre
    hA0 hB0 cutG_take10 (p := 50) (by decide) hBr hAl hBal hBb hbn hA hm hpc hF'
    (fun s _ => cutG_born (fun h => absurd h (by decide)) fun x hx => by simp [blksAt] at hx) ho' hok hcv hrsp
    hrdi hrec hrec2 hg (fun _ => rfl)
    (fun σ s hrt _ _ _ hrsp1 hk0 hdf _ => prodPre_of hpre hSr hrt hrsp1 hk0 hdf hrod ho ho' hrdi1)
    (fun σ s d2 ⟨σ', n, hpost, hform, hNB, hno, hh0, hdf2, hhk⟩ => ⟨σ', _, hpost, hno, hNB, hdf2, hhk, fun hat => ?_⟩)
    (Q := Q) (fun d2 => hQ d2 hA.p.2) (hcG := rfl) (hbG := rfl))
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p⟩
  rw [hr1, hr2, hr3, hrdi1] at hform
  rw [hrdi1] at hh0
  obtain ⟨h1, h2⟩ := hat.push (o := o) (f := prod a b e) (by rw [off]; exact hform) fun _ i hi => by
    obtain rfl : i = 0 := by omega
    exact ⟨0, hh0, le_refl _⟩
  exact ⟨_, h1, by rw [h2]; exact List.perm_append_comm⟩

/-- **`memory(address, cnt, values)`**, from a cut `A` of B (no blocks being filled) to `B`: the values three
records at the frame's `ov`, their height words the ghosts `j1` and `j2` (at most `1`) and `0`; the address the
record at `oa`, of height `0` (`oa ∈ r0.hz`); `memory` at height `1` (`g_memoryL`). -/
theorem f_memL (hp : Placed code k) (hmem : MemorySpec rt Sr) (hSr : memoryStack Sr 1 + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0)
    {c iA retA : Nat} {regsA : List (Reg64 × Sym)} {wA : List Write} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState} {g : Nat → BitVec 64} {st : MachineState}
    (hw : run code jt cs iA (cutB iA regsA wA [] retA).S = some [⟨cnd, Sy, .call memoryLabel B.i⟩])
    (hret : retA = B.i) (hA0 : Std0 (cutB iA regsA wA [] retA) = true) (hB0 : Std0 B = true)
    (hdg : DirtyG (cutB iA regsA wA [] retA) = true) (hlg : LimG (cutB iA regsA wA [] retA) [(0, 0, 2064)] = true)
    (hbn : BornG (cutB iA regsA wA [] retA) = true) (hAl : LabsOk (cutB iA regsA wA [] retA) = true)
    (hBr : B.rs = (cutB iA regsA wA [] retA).rs.take 50) (hBal : B.aliases = []) (hBb : B.bounds = alignedG)
    {r0 : GRecs} (h6 : ∀ g, ((cutB iA regsA wA [] retA).regions g)[6]? = some (g 22, rbSize r0.buf))
    {f : FlushesRs} (hfl0 : r0.fl = some f) {vs : Vector FormRs 3} {fA : FormRs} {ov oa cnt : Nat}
    (hza : oa ∈ r0.hz)
    (hwr : ∀ w ∈ [(r0.fo, 48), (oa, 24), (ov, 72)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2)
    (hwp : [(r0.fo, 48), (oa, 24), (ov, 72)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hok : callOk2 [] [] [] (cutB iA regsA wA [] retA) B 50 Sy [(0, 0, 2064)]
      ([(r0.fo, 48), (oa, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : ((cutB iA regsA wA [] retA).dirty ++ [(0, 0, 2064)] ++ [(r0.fo, 48), (oa, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) (cutB iA regsA wA [] retA) B 50) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 r0.fo))
    (hrsi : Sy.reg .rsi = some (.ptr 0 oa)) (hrcx : Sy.reg .rcx = some (.ptr 0 ov))
    {sdx : Sym} (hrdx : Sy.reg .rdx = some sdx)
    (hcnt : (sdx.eval ((cutB iA regsA wA [] retA).envAt k g st.data)).toNat = cnt)
    {j1 j2 : Nat} (hv1 : hasWord (cutB iA regsA wA [] retA) Sy ⟨0, ov + 8, 8, .var j1⟩ = true)
    (hv2 : hasWord (cutB iA regsA wA [] retA) Sy ⟨0, ov + 32, 8, .var j2⟩ = true)
    (hv3 : hasWord (cutB iA regsA wA [] retA) Sy ⟨0, ov + 56, 8, .lit 0⟩ = true)
    (hun : (({ r0 with fs := memVals ov vs ++ [(oa, fA)] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec : ∀ q ∈ ({ r0 with fl := none, fs := memVals ov vs } : GRecs).recs,
      ∀ w ∈ [(r0.fo, 48), (oa, 24)], q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : ∀ q ∈ ({ r0 with fs := memVals ov vs ++ [(oa, fA)] } : GRecs).recs, q.1 + q.2 ≤ 2072)
    (hrec3 : ∀ q ∈ ({ r0 with fl := none, fs := memVals ov vs } : GRecs).recs, q.1 + q.2 ≤ 2072)
    {Q : (Nat → BitVec 64) → Prop} (hQ : Q g → (g j1).toNat ≤ 1 ∧ (g j2).toNat ≤ 1)
    (hA : AtT k S σ0 m0 (cutB iA regsA wA [] retA) (FS rt σ0 m0 r0 (memVals ov vs ++ [(oa, fA)]) [] Q c) g st)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + c)) →
      gC [] [] [] ((cutB iA regsA wA [] retA).envAt k g st.data) d2 j = g j) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 B
      (GFacts rt σ0 m0 c { r0 with fl := some (f.memory fA cnt vs), fs := memVals ov vs } []) g' st') st := by
  have hS : 2064 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨by subst hret; rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 c { r0 with fs := memVals ov vs ++ [(oa, fA)] } (blksAt [] g)) hA.p.1
  have hb0 := frame_region (d := st.data) hA hA0
  have hwi := callOk2_within hok
  have hrod := rod_leaf hpre hS hA hA0 hdg hm hwi hlg
  have hF := GFacts.leaf hpre hS hA1 hA0 hm hwi (fun h => .inl h) hun hrec2
  -- the address's height, `0`
  have hHa : HeightsAt st1.data.dmem (off (fr0 m0) oa) 1 1 := by
    obtain ⟨⟨-, -, σ, s, -, -, -, hat⟩, -⟩ := hF
    obtain ⟨-, -, -, hl, h5⟩ := hat
    have H0 : HeightsAt st1.data.dmem (off (fr0 m0) oa) 1 0 :=
      (h5 3 (by simp [memVals]) (by rw [hl]; simp [memVals])).2 hza
    intro i hi
    obtain ⟨h, hu, hle⟩ := H0 i hi
    exact ⟨h, hu, by omega⟩
  -- the values' heights: the limbs' at most `1`, the constant's `0`
  obtain ⟨hq1, hq2⟩ := hQ hA.p.2
  have hu : ∀ {w : Write}, hasWord (cutB iA regsA wA [] retA) Sy w = true → w.r = 0 → w.off + 8 ≤ 2072 →
      UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 w.off)
        (w.v.eval ((cutB iA regsA wA [] retA).envAt k g st.data)).toNat := fun hw hr ho => by
    have := usize_has hA hm hw (by rw [hr]; exact hb0) ho
    exact this
  have hov : ov + 72 ≤ 2064 := (hwr (ov, 72) (by simp)).2.1
  have hHv : HeightsAt st1.data.dmem (off (fr0 m0) ov) 3 1 := by
    have e : ∀ x : Nat, off (off (fr0 m0) ov) x = fr0 m0 + BitVec.ofNat 64 (ov + x) := fun x => addr_add _ _ _
    intro i hi
    show ∃ h, UsizeAt st1.data.dmem (off (off (fr0 m0) ov) (24 * i + 8)) h ∧ h ≤ 1
    rw [e]
    have u1 := hu hv1 rfl (by simp only; omega)
    have u2 := hu hv2 rfl (by simp only; omega)
    have u3 := hu hv3 rfl (by simp only; omega)
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact ⟨_, u1, hq1⟩
    · exact ⟨_, u2, hq2⟩
    · exact ⟨_, u3, show (BitVec.ofNat 64 0).toNat ≤ 1 by decide⟩
  have hrdx' : (reg st1.data .rdx).toNat = cnt :=
      by rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]; exact hcnt
  exact g_memoryL (r0 := r0) (vs := vs) (ov := ov) (oa := oa) (p := 50) hmem hSr hpre hA0 hB0 cutG_take10
    (by decide) hBr hAl hBal hBb hbn (fun j hj => by
      have h : (cutB iA regsA wA [] retA).born =
          6 :: ([] : List (Nat × Nat)).zipIdx.map fun (_, j) => 10 + labsB.length + j := cutG_born_eq
      simpa [h] using hj) h6 hfl0 hA hm hpc hF
    hrod hwr hwp hok hcv hrsp hrdi hrsi hrcx hrdx' hHa hHv hrec hrec3 hg

/-- **`drop_glue::<[Form]>` of `n` forms**, from a cut `A` of B (no blocks being filled) to `B`: the forms `fs` at
the frame's `o`, `o + 24`, … dropped. -/
theorem f_dropL (hp : Placed code k) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {c iA retA : Nat} {regsA : List (Reg64 × Sym)} {wA : List Write} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState} {g : Nat → BitVec 64} {st : MachineState}
    (hw : run code jt cs iA (cutB iA regsA wA [] retA).S = some [⟨cnd, Sy, .call dropFormsLabel B.i⟩])
    (hret : retA = B.i) (hA0 : Std0 (cutB iA regsA wA [] retA) = true) (hB0 : Std0 B = true)
    (hbn : BornG (cutB iA regsA wA [] retA) = true) (hAl : LabsOk (cutB iA regsA wA [] retA) = true)
    (hBr : B.rs = (cutB iA regsA wA [] retA).rs.take 50) (hBal : B.aliases = []) (hBb : B.bounds = alignedG)
    {r0 : GRecs} (h6 : ∀ g, ((cutB iA regsA wA [] retA).regions g)[6]? = some (g 22, rbSize r0.buf))
    (hfs0 : r0.fs = []) {fs : List (Nat × FormRs)} {o : Nat} (ho : ∀ i (h : i < fs.length), fs[i].1 = o + 24 * i)
    (hwo : 8 ≤ o ∧ o + 24 * fs.length ≤ 2064 ∧ 0 < 24 * fs.length)
    (hok : callOk2 [] [] [] (cutB iA regsA wA [] retA) B 50 Sy [(0, 0, 2064)] [] [] = true)
    (hcv : ((cutB iA regsA wA [] retA).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP [] (exOf [] []) (cutB iA regsA wA [] retA) B 50) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 o))
    (hrsi : Sy.reg .rsi = some (.lit fs.length))
    (hun : (({ r0 with fs := fs } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : ∀ q ∈ ({ r0 with fs := fs } : GRecs).recs, q.1 + q.2 ≤ 2072) (hrec3 : ∀ q ∈ r0.recs, q.1 + q.2 ≤ 2072)
    (hlen : fs.length < 2 ^ 64)
    (hA : AtT k S σ0 m0 (cutB iA regsA wA [] retA) (GFacts rt σ0 m0 c { r0 with fs := fs } []) g st)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + c)) →
      gC [] [] [] ((cutB iA regsA wA [] retA).envAt k g st.data) d2 j = g j) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 B (GFacts rt σ0 m0 c r0 []) g' st')
      st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨by subst hret; rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hwi := callOk2_within hok
  have hF := GFacts.leaf hpre hS hA hA0 hm hwi (fun h => .inl h) hun hrec2
  have hrsi' : (reg st1.data .rsi).toNat = fs.length := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    exact Nat.mod_eq_of_lt hlen
  exact g_dropFormsL hdrop hSr hpre hA0 hB0 cutG_take10 (by decide) hBr hAl hBal hBb hbn
    (fun j hj => by
      have h : (cutB iA regsA wA [] retA).born =
          6 :: ([] : List (Nat × Nat)).zipIdx.map fun (_, j) => 10 + labsB.length + j := cutG_born_eq
      simpa [h] using hj) h6 hfs0 ho hwo hA hm hpc hF hok hcv hrsp hrdi hrsi'
    hrec3 hg

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
