module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Table

/-!
# `tables`' phase D: the result's buffer

`malloc(624)` hands out the result's buffer; after its null test it is the block the code is filling, region 10
(ghost 48). An edge that writes nothing makes it the result's buffer, region 6 (ghost 22) of a cut with the buffer
(`g_rbuf`): G's facts without it and the block among those being filled are G's facts with it (`GFacts.toBuf`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- **G's facts with the result's buffer**: the block `malloc(624)` handed out, being filled without the buffer,
is the buffer at ghosts `g'` that name it (ghost 22) and keep `cols`' columns. -/
theorem GFacts.toBuf [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {n : Nat} {r : GRecs}
    (hb : r.buf = false) {g g' : Nat → BitVec 64} {d : MachineData}
    (h : GFacts rt σ0 m0 n r [(g 48, 624)] g d) (h22 : g' 22 = g 48)
    (hg : ∀ i < n, g' (31 + i) = g (31 + i)) : GFacts rt σ0 m0 n { r with buf := true } [] g' d := by
  obtain ⟨⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩, hpad⟩ := h
  have hrb : r.rb g = [] := by simp [GRecs.rb, hb]
  have hrb' : ({ r with buf := true } : GRecs).rb g' = [(g 48, 624)] := by simp [GRecs.rb, h22]
  have hbl : ([] ++ (({ r with buf := true } : GRecs).rb g' ++ s.blocks { r with buf := true })) =
      [(g 48, 624)] ++ (r.rb g ++ s.blocks r) := by
    rw [hrb', hrb]
    rfl
  refine ⟨⟨hdf, ⟨?_, fun i hi => (hg i hi).trans (hP.2 i hi)⟩, σ, s, hrt, ?_, ?_, hat⟩,
    fun x hx => by cases hx⟩
  · show ResultBuf g'
    rw [ResultBuf, h22]
    exact hpad (g 48, 624) (List.mem_singleton_self _)
  · beta_reduce
    rw [hbl]
    exact hperm
  · beta_reduce
    rw [hbl]
    exact hnb

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The block `malloc(624)` handed out, the result's buffer**, from a cut `A` without the buffer whose region 10
is the block (ghost 48) to `B` with it: an edge that writes nothing, ghost 22 the block (`σ`). -/
theorem g_rbuf (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S)
    {iA iB retA retB : Nat} {regsA regsB : List (Reg64 × Sym)} {wA wB : List Write} {cs : List Nat} {Sy : SState}
    (hw : run code jt cs iA (cutG iA regsA wA [(48, 624)] retA false).S = some [⟨[], Sy, .at iB⟩])
    (hok : edgeOk2 [(22, .var 48)] (cutG iA regsA wA [(48, 624)] retA false) (cutG iB regsB wB [] retB) 10 Sy [] =
      true)
    (hwi : writesWithin Sy [] = true)
    (hcv : ((cutG iA regsA wA [(48, 624)] retA false).dirty ++ []).all
      (covered [(22, .var 48)] [] (cutG iA regsA wA [(48, 624)] retA false) (cutG iB regsB wB [] retB)) = true)
    {n : Nat} {r : GRecs} (hb : r.buf = false) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA regsA wA [(48, 624)] retA false) (GFacts rt σ0 m0 n r [(g 48, 624)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (cutG iB regsB wB [] retB)
      (GFacts rt σ0 m0 n { r with buf := true } []) g' st') st := by
  have hA0 : Std0 (cutG iA regsA wA [(48, 624)] retA false) = true := rfl
  have h17 := (base0 hA hA0).1
  set E0 := (cutG iA regsA wA [(48, 624)] retA false).envAt k g st.data with hE0
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hs := hm.sameOutside_within hA.wf hwi
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hF := hA.p.same (fun a _ => hs a fun ⟨q, hq, _⟩ => by cases hq) hk hm.df
  refine .done _ ⟨_, hA.next (B := cutG iB regsB wB [] retB) hm hpc (σ := [(22, .var 48)]) (p := 10) (lim := [])
    hok (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => by cases hq)
    (alignedG_ok hpre hS rfl rfl (show g 17 = _ from h17)
      (show g 46 = _ from g46_label (buf := false) hA rfl rfl))
    (fun a h => h.elim (fun h => .inl (covered_all (fun _ _ => rfl) hcv h)) .inr)
    (hF.toBuf hb rfl fun i hi => gOf_ne (by omega))⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
