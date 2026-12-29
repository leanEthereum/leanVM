module

public import ProverAsm.Bus.X64.LayoutTables.Placed.Kit

/-!
# `placed`: the steps of a cut, with the records' fact `XR`

The records are forms on the frame only (`rP fs`), the first the accumulated form, which `XR` says is occupied or
of height `0`. The steps: a leaf that leaves the records alone (`leafX0`), `malloc` (`p_mal`), its null test
(`p_blk`), `free` (`p_free`), a one-term form built inline made a record (`p_inline`), `add` of the two records
(`p_add`), and a product built inline added into the last record with `add_scaled` (`p_prod`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Placed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP live_pairwise movedOk formW leafW keyW
  hasWord wroteLen)

set_option Elab.async false

@[expose] public section

/-- The frame's runtime at the entry: base's tree's blocks its own. -/
abbrev σT (σ0 : RtState) (tb : Option Node) : RtState := σB σ0 (formBlocks tb)

/-- The forms `fs` as records, their offsets. -/
theorem recs_rP (fs : List (Nat × FormRs)) : (rP fs).recs = fs.map fun f => (f.1, 24) := by
  simp [GRecs.recs]

theorem recsIn_rP {fs : List (Nat × FormRs)} (h : ∀ q ∈ fs, q.1 + 24 ≤ 392) : RecsIn 384 (rP fs) := by
  intro q hq
  rw [recs_rP] at hq
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
  exact h f hf

theorem reloc_idP (r : GRecs) : r.reloc id = r := by
  cases r
  simp [Tables.GRecs.reloc]

/-- The first record. -/
theorem fs_head {fs : List (Nat × FormRs)} {o : Nat} {f0 : FormRs} (hr0 : fs[0]? = some (o, f0)) :
    ∃ hi : 0 < fs.length, fs[0] = (o, f0) := by
  have hi0 : 0 < fs.length := by
    rcases h' : fs with _ | ⟨x, l⟩
    · rw [h'] at hr0; cases hr0
    · simp
  refine ⟨hi0, ?_⟩
  rw [List.getElem?_eq_getElem hi0] at hr0
  exact Option.some.inj hr0

/-- **`XR` kept** when the records' bytes and blocks are. -/
theorem xr_keep {m0 : MachineData} {r : GRecs} {d d' : DataMem} {s : GShape}
    (hat : GAt r d (frB 384 m0) s)
    (hrs : ∀ q ∈ r.recs, Same d d' (off (frB 384 m0) q.1) (off (frB 384 m0) q.1) q.2)
    (hag : Agree d d' (s.blocks r)) {o : Nat} {f0 : FormRs} (hr0 : r.fs[0]? = some (o, f0)) {b : Prop}
    (hX : b → RecOK d (off (frB 384 m0) o)) : b → RecOK d' (off (frB 384 m0) o) := fun hb => by
  obtain ⟨hi0, he0⟩ := fs_head hr0
  have hq0 : (o, f0) ∈ r.fs := he0 ▸ List.getElem_mem hi0
  have hs := hrs (o, 24) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hq0, rfl⟩)))
  obtain ⟨_, hf, hbk⟩ := gat_rec hat hi0
  simp only [he0] at hf
  exact (hX hb).move hf hs (hag.mono hbk)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {place : List Nat} {fb : FormRs}
  {tb : Option Node} {m0 : MachineData}

/-- **A leaf that leaves the records alone.** -/
theorem leafX0 {σ1 : RtState} (hC : Ctx 384 S [] σ1 m0) {c : Cut2} {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : At2 k m0 384 (Out 384 [] σ1 S m0) (Hp σ1 m0) c P0 g st (rtRel σ1.own))
    {P : (Nat → BitVec 64) → Prop} {fs : List (Nat × FormRs)} {pad : List (BitVec 64 × Nat)}
    (hF : Held rt σ1 m0 384 P (rP fs) pad g st.data) {b : Prop} {o : Nat} {f0 : FormRs}
    (hr0 : fs[0]? = some (o, f0)) (hX : XR m0 b o st.data) (hstd : RegsOk 384 8 σ1 S m0 c g)
    (hbl : BlkIn 8 c g pad) {Sy : SState} {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hwo : WriteOk 8 [] c lim = true)
    (hun : ((fs.map Prod.fst).all fun o => untouched Sy 0 o 24) = true) (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 392) :
    Held rt σ1 m0 384 P (rP fs) pad g d1 ∧ XR m0 b o d1 := by
  have := leafX hC hA hF (r := rP fs) hr0 hX hstd hbl hm hw hwo (by simp [GRecs.recs])
    (by intro q hq; simp [GRecs.recs] at hq) id
    (List.all_eq_true.mpr fun o ho => by
      have := List.all_eq_true.mp hun o ho
      simp [movedRe, movedOk, this])
    (fun q hq => ⟨hfr q hq, hfr q hq⟩) (fun _ _ h => h)
  rwa [reloc_idP] at this

omit [Host] in
/-- **A cut's regions from 8 on are its blocks `bl`, born.** -/
theorem mk_blkIn8 [Kraken.Labels] {c : Cut2} {bl : List (Nat × Nat)} (hrs : c.rs = rs0 ++ bl)
    (hborn : ∀ q < bl.length, 8 + q ∈ c.born) (hb8 : ∀ j ∈ c.born, 8 ≤ j) {g : Nat → BitVec 64}
    {L : List (BitVec 64 × Nat)} (hL : ∀ x ∈ bl.map (fun p => (g p.1, p.2)), x ∈ L) : BlkIn 8 c g L := by
  intro j hj' b sz hb
  have hj : 8 ≤ j := hj'.elim id (hb8 j)
  have hb' : ((rs0 ++ bl)[j]?).map (fun p => (g p.1, p.2)) = some (b, sz) := by
    rw [← hrs]; exact (Cut.regions_get c.toCut g j).symm.trans hb
  have hl8 : rs0.length = 8 := rfl
  rw [List.getElem?_append_right (by omega), hl8] at hb'
  obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.mp hb'
  refine ⟨?_, fun i hi => ⟨(b, sz), hL _ ?_, inRange_add hi⟩⟩
  · obtain ⟨q, rfl⟩ : ∃ q, j = 8 + q := ⟨j - 8, by omega⟩
    refine hborn q ?_
    rcases Nat.lt_or_ge q bl.length with h | h
    · exact h
    · rw [show 8 + q - 8 = q by omega, List.getElem?_eq_none h] at hp; cases hp
  · rw [← hpe]
    exact List.mem_map.mpr ⟨p, List.mem_of_getElem? hp, rfl⟩

/-- The alignment facts of a `Std` cut: the frame's offsets 8 past a multiple of 16 are 16-aligned. -/
theorem alignP (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hS : 384 ≤ S) {c : Cut2} (hc : Std c = true)
    {g : Nat → BitVec 64} (h17 : g 17 = frB 384 m0) {os : List Nat} (hos : ∀ o ∈ os, o % 16 = 8 ∧ o ≤ 384)
    {d : MachineData} : ∀ q ∈ alignAt os, (q.1.eval (c.envAt k g d)).toNat < q.2 :=
  align_ok (ctx h hS) h.1.2.2.1 (by decide) hos (by rw [region_get hc (by decide)]; show some (g 17, 392) = _; rw [h17])

/-- **A leaf and `malloc(sz)`**, from a cut `A` (blocks `padF g`) to `B`: `HMal`, its result ghost `j`. -/
theorem p_mal (hmal : MallocSpec rt Sr) (hSr : Sr + 384 ≤ S) (h : KeccakPlacedPre rt S σ0 place fb tb m0)
    {A B : Cut2} (hAs : Std A = true) {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    (hBb : B.bounds = []) {P : (Nat → BitVec 64) → Prop} {fs : List (Nat × FormRs)}
    {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {o : Nat} {f0 : FormRs} (hr0 : fs[0]? = some (o, f0))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 A (fun g d => Held rt (σT σ0 tb) m0 384 P (rP fs) (padF g) g d ∧ XR m0 True o d) g st)
    (hbl : ∀ L, (∀ x ∈ padF g, x ∈ L) → BlkIn 8 A g L) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i))
    {σs : List (Nat × Sym)} {j : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [(.rax, j)] [] A B p Sy lim [] [] = true) (hwo : WriteOk 8 [] A lim = true)
    (hcv : (A.dirty ++ lim ++ []).all (coveredP σs (exOf [(.rax, j)] []) A B 8) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {sz : Nat} (hrdi : Sy.reg .rdi = some (.lit sz)) (hsz : sz < 2 ^ 64)
    (h8 : 8 ≤ sz) (hun : ((fs.map Prod.fst).all fun o => untouched Sy 0 o 24) = true)
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 392)
    (hj : ∀ d2, gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax)
    (hpad : ∀ d2, padF (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) = padF g)
    {Q : (Nat → BitVec 64) → Prop} (hP : ∀ d2, P g → Q (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', AtP k S σ0 tb m0 B
      (fun g' d => HMal rt (σT σ0 tb) m0 384 Q (rP fs) (padF g') j sz g' d ∧ XR m0 True o d) g' st2) st1 := by
  have hC := ctx h (by omega)
  have hstd := (std_cut h hC hA hAs).regsOk
  obtain ⟨hF0, hX0⟩ := hA.p
  obtain ⟨hF, hX⟩ := leafX0 hC hA hF0 hr0 hX0 hstd (hbl _ fun _ h => h) hm (callOk2_within hok) hwo hun hfr
  exact held_mallocX hmal hC hSr hBl hBal hA hstd hm hpc hF (fun s _ => hbl _ fun x hx => List.mem_append_left _ hx)
    hok hcv hrsp (by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]; exact Nat.mod_eq_of_lt hsz) h8
    (recsIn_rP hfr) (fun d2 q hq => by rw [hBb] at hq; cases hq) hj hpad (fun d2 => hP d2 hF.2.1)
    (X := XR m0 True o) (fun s d2 hat hrs hag => xr_keep hat hrs hag hr0 hX)

/-- **A leaf that moves the records (`ρ`), then `malloc(sz)`**, from `A` (no block being filled) to `B`. -/
theorem p_malR (hmal : MallocSpec rt Sr) (hSr : Sr + 384 ≤ S) (h : KeccakPlacedPre rt S σ0 place fb tb m0)
    {A B : Cut2} (hAs : Std A = true) {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    (hBb : B.bounds = []) {P : (Nat → BitVec 64) → Prop} {fs : List (Nat × FormRs)} {o : Nat} {f0 : FormRs}
    (hr0 : fs[0]? = some (o, f0)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 A (fun g d => Held rt (σT σ0 tb) m0 384 P (rP fs) [] g d ∧ XR m0 True o d) g st)
    (hbl : BlkIn 8 A g []) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i))
    {σs : List (Nat × Sym)} {j : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [(.rax, j)] [] A B p Sy lim [] [] = true) (hwo : WriteOk 8 [] A lim = true)
    (hcv : (A.dirty ++ lim ++ []).all (coveredP σs (exOf [(.rax, j)] []) A B 8) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {sz : Nat} (hrdi : Sy.reg .rdi = some (.lit sz)) (hsz : sz < 2 ^ 64)
    (h8 : 8 ≤ sz) (ρ : Nat → Nat) (hmv : ((fs.map Prod.fst).all fun o => movedRe A Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 392 ∧ ρ q.1 + 24 ≤ 392)
    (hj : ∀ d2, gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax)
    {Q : (Nat → BitVec 64) → Prop} (hP : ∀ d2, P g → Q (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', AtP k S σ0 tb m0 B
      (fun g' d => HMal rt (σT σ0 tb) m0 384 Q (rP (fs.map fun q => (ρ q.1, q.2))) [] j sz g' d ∧
        XR m0 True (ρ o) d) g' st2) st1 := by
  have hC := ctx h (by omega)
  have hstd := (std_cut h hC hA hAs).regsOk
  obtain ⟨hF0, hX0⟩ := hA.p
  obtain ⟨hF, hX⟩ := leafX hC hA hF0 (r := rP fs) hr0 hX0 hstd hbl hm (callOk2_within hok) hwo
    (by simp [GRecs.recs]) (by intro q hq; simp [GRecs.recs] at hq) ρ hmv hfr (fun _ _ h => by simp at h)
  have hfr' : ∀ q ∈ fs.map (fun q => (ρ q.1, q.2)), q.1 + 24 ≤ 392 := fun q hq => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    exact (hfr x hx).2
  have hr0' : (fs.map fun q => (ρ q.1, q.2))[0]? = some (ρ o, f0) := by simp [hr0]
  exact held_mallocX (padF := fun _ => []) hmal hC hSr hBl hBal hA hstd hm hpc hF
    (fun s _ => blkIn_mono' hbl fun x hx => by simp at hx) hok hcv hrsp
    (by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]; exact Nat.mod_eq_of_lt hsz) h8
    (recsIn_rP hfr') (fun d2 q hq => by rw [hBb] at hq; cases hq) hj (fun _ => rfl) (fun d2 => hP d2 hF.2.1)
    (X := XR m0 True (ρ o)) (fun s d2 hat hrs hag => xr_keep hat hrs hag hr0' hX)

/-- **The null test after `malloc`**, from `A` to `B`: a block is `B`'s last region. -/
theorem p_blk (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hS : 384 ≤ S) {A B : Cut2} (hAs : Std A = true)
    {j sz : Nat} (hBr : B.rs = A.rs ++ [(j, sz)]) (hBborn : A.rs.length ∈ B.born) (hBal : B.aliases = [])
    (hpos : ∀ q ∈ A.rs, 0 < q.2) (hsz : 0 < sz) {P : (Nat → BitVec 64) → Prop} {fs : List (Nat × FormRs)}
    {pad : List (BitVec 64 × Nat)} {o : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 A (fun g d => HMal rt (σT σ0 tb) m0 384 P (rP fs) pad j sz g d ∧ XR m0 True o d) g st)
    (hnz : g j ≠ 0) (hbl : BlkIn 8 A g pad) {Sy : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 [] A B A.rs.length Sy [] = true) (hw : writesWithin Sy [] = true)
    (hcv : (A.dirty ++ []).all (covered [] [] A B) = true)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf [] (A.envAt k g st.data)) st'.data)).toNat < q.2) :
    AtP k S σ0 tb m0 B (fun g' d => Held rt (σT σ0 tb) m0 384 P (rP fs) (pad ++ [(g j, sz)]) g' d ∧
      XR m0 True o d) (gOf [] (A.envAt k g st.data)) st' := by
  have hC := ctx h hS
  have hB := held_blk hC hBr hBborn hBal hpos hsz hA ((std_cut h hC hA hAs).regsOk) hA.p.1 hnz hbl hm hpc hok hw hcv
    hbd
  exact ⟨hB.pc, hB.fixed, hB.wf, hB.m, hB.kept, hB.frame, hB.outer, hB.born,
    ⟨hB.p, hA.p.2.of_eq (same_of_nil hA hm hw)⟩⟩

/-- **A leaf, then `free` of region `rb`** (the block `(b, n)` the code was filling), from `A` to `B`. -/
theorem p_free (hfree : FreeSpec rt Sr) (hSr : Sr + 384 ≤ S) (h : KeccakPlacedPre rt S σ0 place fb tb m0)
    {A B : Cut2} (hAs : Std A = true) {p0 : Nat} (hBl : B.rs.length ≤ p0) (hBal : B.aliases = [])
    (hBb : B.bounds = []) {P Q : (Nat → BitVec 64) → Prop} {fs : List (Nat × FormRs)} {o : Nat} {f0 : FormRs}
    (hr0 : fs[0]? = some (o, f0)) {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 A (fun g d => Held rt (σT σ0 tb) m0 384 P (rP fs) pad g d ∧ XR m0 True o d) g st)
    (hbl : BlkIn 8 A g pad) {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i)) {rb n : Nat} {b : BitVec 64}
    (hrb : (A.regions g)[rb]? = some (b, n)) (hbp : (b, n) ∈ pad) {σs : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : callOk2 σs [] [] A B p0 Sy lim [(rb, 0, n)] [] = true)
    (hfo : freeOk σs A B p0 Sy lim rb = true)
    (hwo : WriteOk 8 [] A lim = true)
    (hcv : (A.dirty ++ lim ++ [(rb, 0, n)]).all (coveredP σs (exOf [] []) A B 8) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr rb 0))
    (hun : ((fs.map Prod.fst).all fun o => untouched Sy 0 o 24) = true) (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 392)
    (hQ : ∀ d2, P g → Q (gC σs [] [] (A.envAt k g st.data) d2)) {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    (hpadF : ∀ d2, padF (gC σs [] [] (A.envAt k g st.data) d2) = pad.erase (b, n)) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', AtP k S σ0 tb m0 B
      (fun g' d => Held rt (σT σ0 tb) m0 384 Q (rP fs) (padF g') g' d ∧ XR m0 True o d) g' st2) st1 := by
  have hC := ctx h (by omega)
  have hstd := (std_cut h hC hA hAs).regsOk
  obtain ⟨hF0, hX0⟩ := hA.p
  obtain ⟨hF, hX⟩ := leafX0 hC hA hF0 hr0 hX0 hstd hbl hm (callOk2_within hok) hwo hun hfr
  have hrdi1 : reg st1.data .rdi = b := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base rb + BitVec.ofInt 64 0 = b
    rw [Env.base_eq hrb, BitVec.ofInt_ofNat, BitVec.add_zero]
  exact held_freeX hfree hC hSr hBl hBal hA hstd hm hpc hF
    (fun _ _ => blkIn_mono' hbl fun x hx => List.mem_append_left _ hx) hrb hbp hrdi1 hfo hcv hrsp (recsIn_rP hfr)
    (fun d2 q hq => by rw [hBb] at hq; cases hq) (fun d2 => hQ d2 hF.2.1) hpadF
    (X := XR m0 True o) (fun s d2 hat hrs hag => xr_keep hat hrs hag hr0 hX)

/-- **A one-term form built inline made a record**, from `A` to `B`: the leaf writes the form at the frame's `od`,
its leaf in region `rl`, its key `ks` in region `rk` (the blocks the code is filling); the edge drops them. -/
theorem p_inline (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hS : 384 ≤ S) {A B : Cut2} (hAs : Std A = true)
    {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBb : B.bounds = [])
    {P : (Nat → BitVec 64) → Prop} {fs : List (Nat × FormRs)} {o : Nat} {f0 : FormRs} (hr0 : fs[0]? = some (o, f0))
    {pad pad0 : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 A (fun g d => Held rt (σT σ0 tb) m0 384 P (rP fs) pad g d ∧ XR m0 True o d) g st)
    (hbl : BlkIn 8 A g pad) {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 [] A B p Sy lim = true)
    (hw : writesWithin Sy lim = true) (hwo : WriteOk 8 [] A lim = true)
    (hcv : (A.dirty ++ lim).all (coveredP [] [] A B 8) = true)
    (hun : ((fs.map Prod.fst).all fun o => untouched Sy 0 o 24) = true) (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 392)
    {od rk rl n : Nat} {bk bl : BitVec 64} (hod : od + 24 ≤ 392) (hbk : (A.regions g)[rk]? = some (bk, 8 * n))
    (hblr : (A.regions g)[rl]? = some (bl, 544)) (hn : n < 2 ^ 63) (hn0 : n ≠ 0) (hpk : (bk, 8 * n) ∈ pad)
    {ks : List Sym} (hks : ks.length = n)
    (hwr : (formW od rl ++ (leafW rl rk n).take 7 ++ keyW rk ks).all (hasWord A Sy) = true)
    (hlen : wroteLen Sy rl = true) (hp : pad.Perm ([(bl, 544), (bk, 8 * n)] ++ pad0)) :
    AtP k S σ0 tb m0 B (fun g' d => Held rt (σT σ0 tb) m0 384 P
      (rP (fs ++ [(od, .term (ks.map fun s => (s.eval (A.envAt k g st.data)).toNat) (eNew 1 0 0))])) pad0 g' d ∧
      XR m0 True o d) g st' := by
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hAs).regsOk
  obtain ⟨hF0, hX0⟩ := hA.p
  obtain ⟨hF, hX⟩ := leafX0 hC hA hF0 hr0 hX0 hstd hbl hm hw hwo hun hfr
  have hb0 := hstd.frame' (k := k) (d := st.data)
  obtain ⟨hbk0, hbk8⟩ := hF.2.2.1 _ hpk
  have hform := Tables.inline_form hA hm hb0 (o := od) hod (rk := rk) (rl := rl) (n := n) hbk hblr hn hbk0 hbk8
    hks hwr hlen
  have hfb : formBlocks (some (Node.mk bl [(⟨n, bk⟩, ks.map fun s => (s.eval (A.envAt k g st.data)).toNat,
      eNew 1 0 0)] [])) = [(bl, 544), (bk, 8 * n)] := Term.leaf_blocks _ _ hn0 _
  have hF2 := hF.addForm (o := od) (by rw [hfb]; exact hp) hform (fun h' => by simp at h')
  obtain ⟨-, -, -, σ, s, -, -, hnb, -⟩ := hF0
  exact held_edge hBl hBal hA hnb (blkIn_mono' hbl fun x hx => List.mem_append_left _ hx) hm hpc hok hcv
    (fun q hq => by rw [hBb] at hq; cases hq) ⟨hF2, hX⟩

/-- **`<Form as Add>::add` of the two records**, moved by the leaf (`ρ`, the moves `movedRe`), from `A` to `B`: their
sum a record at the frame's `od`, occupied or of height `0` (`XR`). -/
theorem p_add (hadd : FormAddSpec rt Sr) (hSr : formAddStack Sr + 384 ≤ S)
    (h : KeccakPlacedPre rt S σ0 place fb tb m0) {A B : Cut2} (hAs : Std A = true) (hAd : DirtyOk 384 A = true)
    {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {P : (Nat → BitVec 64) → Prop} {a b od : Nat} {f f2 : FormRs} (hfs : f.Sorted) (hne : (f.add f2).terms ≠ [])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 A (fun g d => Held rt (σT σ0 tb) m0 384 P (rP [(a, f), (b, f2)]) [] g d ∧
      XR m0 True a d) g st)
    (hbl : BlkIn 8 A g []) {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call formAddLabel B.i)) (ρ : Nat → Nat)
    (hw : ∀ w ∈ [(od, 24), (ρ a, 24), (ρ b, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 392 ∧ 0 < w.2)
    (hwp : [(od, 24), (ρ a, 24), (ρ b, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B p Sy lim
      ([(od, 24), (ρ a, 24), (ρ b, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hwo : WriteOk 8 [] A lim = true) (hlo : LimOk A lim = true)
    (hcv : (A.dirty ++ lim ++ [(od, 24), (ρ a, 24), (ρ b, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)).all
      (coveredP [] (exOf [] []) A B 8) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 od))
    (hrsi : Sy.reg .rsi = some (.ptr 0 (ρ a))) (hrdx : Sy.reg .rdx = some (.ptr 0 (ρ b)))
    (hmv : ([a, b].all fun o => movedRe A Sy o (ρ o)) = true) (hfr : a + 24 ≤ 392 ∧ b + 24 ≤ 392)
    (hbd : ∀ d2, ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gC [] [] [] (A.envAt k g st.data) d2) d2)).toNat < q.2)
    {Q : (Nat → BitVec 64) → Prop} (hP : ∀ d2, Q (gC [] [] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtP k S σ0 tb m0 B
      (fun g d => Held rt (σT σ0 tb) m0 384 Q (rP [(od, f.add f2)]) [] g d ∧ XR m0 True od d) g' st2) st1 := by
  have hS : 384 ≤ S := by unfold formAddStack at hSr; omega
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hAs).regsOk
  have hwi := callOk2_within hok
  obtain ⟨hF0, hX0⟩ := hA.p
  have hfr' : ∀ q ∈ (rP [(a, f), (b, f2)]).fs, q.1 + 24 ≤ 392 ∧ ρ q.1 + 24 ≤ 392 := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨hfr.1, (hw (ρ a, 24) (by simp)).2.1⟩
    · exact ⟨hfr.2, (hw (ρ b, 24) (by simp)).2.1⟩
  obtain ⟨hF, hX⟩ := leafX hC hA hF0 (r := rP [(a, f), (b, f2)]) (o := a) (f0 := f) rfl hX0 hstd hbl hm hwi hwo rfl
    (by intro q hq; simp [GRecs.recs] at hq) ρ hmv hfr' (fun _ _ h => by simp at h)
  have hkm := keptMine_leaf hC hA hAd hm hwi hlo
  have hreg : ∀ (r : Reg64) (o : Nat), Sy.reg r = some (.ptr 0 o) →
      reg st1.data r = frB 384 m0 + BitVec.ofNat 64 o := fun r o h' => (hm.regs r _ h').trans (hstd.ptr o)
  have hrdi1 := hreg .rdi od hrdi
  have hrsi1 := hreg .rsi (ρ a) hrsi
  have hrdx1 := hreg .rdx (ρ b) hrdx
  have hr : (rP [(a, f), (b, f2)]).reloc ρ = { rP [] with fs := (rP []).fs ++ [(ρ a, f), (ρ b, f2)] } := rfl
  rw [hr] at hF
  have hget : ∀ {s : GShape} {s0 : GShape} {t0 t1 : Option Node}, s.forms = s0.forms ++ [t0, t1] →
      s0.forms.length = (rP []).fs.length →
      s.forms.getD 0 none = t0 ∧ s.forms.getD 1 none = t1 := fun {s s0 t0 t1} hst hl0 => by
    rw [hst]
    have : s0.forms = [] := List.length_eq_zero_iff.mp hl0
    simp [this]
  refine held_callX (l := formAddLabel) (B := B) (σs := []) (res := []) (padF := fun _ => [])
    (r := { rP [] with fs := (rP []).fs ++ [(ρ a, f), (ρ b, f2)] }) (rk := rP [])
    (r' := { rP [] with fs := (rP []).fs ++ [(od, f.add f2)] }) (ws := [(od, 24), (ρ a, 24), (ρ b, 24)])
    (Pc := fun σ s => FormAddPre rt (formAddStack Sr) σ f f2 (s.forms.getD 0 none) (s.forms.getD 1 none))
    (Qc := fun σ s => FormAddPost rt (formAddStack Sr) σ f f2 (s.forms.getD 0 none) (s.forms.getD 1 none))
    (fun σ s => hadd _ σ _ _ _ _ le_rfl) hC hSr hBl hBal hA hstd hm hpc hF (fun w hw' => (hw w hw').2.1) hok hcv
    hrsp (fun q hq => by simp [GRecs.recs] at hq) (by intro q hq; simp [GRecs.recs] at hq) hbd (fun _ => rfl)
    (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_) (fun s hat => ?_) hP (X := XR m0 True od)
    (fun σ s sk d2 hat _ hq _ => ?_)
  · obtain ⟨s0, t0, t1, -, hf0, hf1, hst, hl0, hbs, -⟩ := hat.pop2
    obtain ⟨e0, e1⟩ := hget hst hl0
    have hsub : ∀ x ∈ formBlocks t0 ++ formBlocks t1,
        x ∈ [] ++ GShape.blocks { rP [] with fs := (rP []).fs ++ [(ρ a, f), (ρ b, f2)] } s := fun x hx => by
      rw [List.nil_append, hbs]
      exact List.mem_append_right _ hx
    have hsl : (formBlocks t0 ++ formBlocks t1).Sublist
        ([] ++ GShape.blocks { rP [] with fs := (rP []).fs ++ [(ρ a, f), (ρ b, f2)] } s) := by
      rw [List.nil_append, hbs]
      exact List.sublist_append_right _ _
    show FormAddPre rt (formAddStack Sr) σ f f2 (s.forms.getD 0 none) (s.forms.getD 1 none) st1.data
    rw [e0, e1]
    dsimp only at hf0 hf1
    exact formAddPreP h hC hSr hrt hrsp1 hk0 hkm hdf hw hwp hrdi1 hrsi1 hrdx1 hf0 hfs hf1
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩)
      ((live_pairwise hrt hperm).sublist hsl)
  · obtain ⟨s0, t0, t1, hat0, -, -, hst, hl0, hbs, -, -⟩ := hat.pop2
    obtain ⟨e0, e1⟩ := hget hst hl0
    refine ⟨s0, formBlocks t0 ++ formBlocks t1, [], hat0, by rw [hbs]; exact List.perm_append_comm,
      blkIn_mono' hbl (fun x hx => nomatch hx), fun σ d2 hq => ?_⟩
    beta_reduce at hq
    rw [e0, e1] at hq
    obtain ⟨σ', n', hpost, hform, hswap, hhand, -, -, -, hno, hdf2, hhk⟩ := hq
    refine ⟨σ', formBlocks n', _, hpost, fun x h => ?_, fun x h hg => ?_,
      ⟨_, _, [], hswap, List.Perm.of_eq (List.append_nil _).symm, List.Perm.of_eq (List.append_nil _).symm⟩,
      fun b hb i hi => ((hhand b hb).2.2 i hi).1, hdf2, hhk, fun _ hat2 => ?_⟩
    · rcases h with h | h | h | h
      · exact .inl ⟨(od, 24), List.mem_cons_self, by rw [← hrdi1]; exact h⟩
      · exact .inl ⟨(ρ a, 24), List.mem_cons_of_mem _ List.mem_cons_self, by rw [← hrsi1]; exact h⟩
      · exact .inl ⟨(ρ b, 24), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          by rw [← hrdx1]; exact h⟩
      · exact .inr h
    · rcases h with h | h | h | h
      · exact hno x ⟨(reg st1.data .rdi, 24), List.mem_cons_self, h⟩
      · exact hno x ⟨(reg st1.data .rsi, 24), List.mem_cons_of_mem _ List.mem_cons_self, h⟩
      · exact hno x ⟨(reg st1.data .rdx, 24), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩
      · exact absurd h hg
    · obtain ⟨h1, h2⟩ := hat2.push (o := od) (by rw [off, ← hrdi1]; exact hform) fun hd => by simp at hd
      exact ⟨_, h1, h2 ▸ List.perm_append_comm⟩
  · -- the sum's tree occupied: `add` keeps `self`'s occupancy
    obtain ⟨s0, t0, t1, -, hf0, -, hst, hl0, -, -, -⟩ := hat.pop2
    obtain ⟨e0, -⟩ := hget hst hl0
    beta_reduce at hq
    rw [e0] at hq
    obtain ⟨σ', n', -, hform, -, -, -, -, hocc, -, -⟩ := hq
    intro _
    have h0 : RecOK st1.data.dmem (off (frB 384 m0) (ρ a)) := hX trivial
    refine RecOK.of_post (f := f.add f2) (t := n') ?_ (hocc (h0.occ hf0)) hne
    rw [off, ← hrdi1]
    exact hform

omit [Host] in
/-- **The sum `Form::default()`** at the frame's 72, root and length `0`, no record. -/
theorem acc_emptyP {rk : GRecs} {d : DataMem} {fr : BitVec 64}
    (h0 : UsizeAt d (fr + BitVec.ofNat 64 72) 0) (h16 : UsizeAt d (fr + BitVec.ofNat 64 88) 0) (s : GShape)
    (hat : GAt rk d fr s) :
    ∃ s0, GAt rk d fr s0 ∧ FormAt d (fr + BitVec.ofNat 64 72) {} ((fun _ => none) s) ∧
      (s.blocks rk).Perm (formBlocks ((fun _ => none) s) ++ s0.blocks rk) := by
  refine ⟨s, hat, ⟨h0, ?_, rfl⟩, .refl _⟩
  rw [off, BitVec.add_assoc]
  exact h16

omit [Host] in
/-- **The last form split off the records.** -/
theorem gat_popLastP {rk : GRecs} {a : Nat × FormRs} {d : DataMem} {fr : BitVec 64} {s : GShape}
    (h : GAt { rk with fs := rk.fs ++ [a] } d fr s) :
    ∃ s0, GAt rk d fr s0 ∧ FormAt d (off fr a.1) a.2 (s.forms.getD rk.fs.length none) ∧
      GShape.blocks { rk with fs := rk.fs ++ [a] } s =
        GShape.blocks rk s0 ++ formBlocks (s.forms.getD rk.fs.length none) := by
  obtain ⟨t, cols, names, fl, forms, vecs⟩ := s
  obtain ⟨ht, hc, hfl, hl, hfs⟩ := h
  simp only [List.length_append, List.length_cons, List.length_nil] at hl hfs
  obtain ⟨l0, t0, rfl, hl0⟩ : ∃ l0 t0, forms = l0 ++ [t0] ∧ l0.length = rk.fs.length :=
    ⟨forms.dropLast, forms.getLast (List.ne_nil_of_length_pos (by omega)),
      (List.dropLast_append_getLast _).symm, by simp [hl]⟩
  have ha := hfs rk.fs.length (by simp) (by simp; omega)
  simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
    List.getElem_append_right (show l0.length ≤ rk.fs.length by omega), hl0] at ha
  have hget : (l0 ++ [t0]).getD rk.fs.length none = t0 := by simp [← hl0]
  refine ⟨⟨t, cols, names, fl, l0, vecs⟩, ⟨ht, hc, hfl, hl0, fun i hi hi' => ?_⟩, by rw [hget]; exact ha.1,
    by rw [hget]; simp [GShape.blocks, List.flatMap_append, List.append_assoc]⟩
  have := hfs i (by simp; omega) (by simp; omega)
  simp only [List.getElem_append_left hi, List.getElem_append_left hi'] at this
  exact this

/-- **A product built inline at the frame's 96, then `add_scaled(&sum, &product)`**, from `A` (the key's buffer
region 8, the leaf region 9, the blocks the code is filling) to `B`: the sum `f` at the frame's 72, the last record or
none (`hacc`), the records before it `[(280, f1)]`, `f1` nonempty, the first and accumulated one. -/
theorem p_prod (hads : AddScaledSpec rt Sr) (hSr : addScaledStack Sr + 384 ≤ S)
    (h : KeccakPlacedPre rt S σ0 place fb tb m0) {A B : Cut2} (hAs : Std A = true) (hAd : DirtyOk 384 A = true)
    {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBb : B.bounds = []) {P : (Nat → BitVec 64) → Prop}
    {fs : List (Nat × FormRs)} {f1 f : FormRs} (hf1 : f1.terms ≠ []) (hfs0 : fs[0]? = some (280, f1))
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 392) (hfs : f.Sorted) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 A (fun g d => Held rt (σT σ0 tb) m0 384 P (rP fs) [(g 50, 16), (g 51, 544)] g d ∧
      XR m0 True 280 d) g st)
    (hbl : BlkIn 8 A g [(g 50, 16), (g 51, 544)]) (hbk : (A.regions g)[8]? = some (g 50, 16))
    (hblr : (A.regions g)[9]? = some (g 51, 544)) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call addScaledLabel B.i)) {lim : List (Nat × Nat × Nat)}
    {resM : List (Nat × Nat × Nat)} (hok : callOk2 [] [] resM A B p Sy lim [(0, 72, 96)] [] = true)
    (hwo : WriteOk 8 [] A lim = true) (hlo : LimOk A lim = true)
    (hcv : (A.dirty ++ lim ++ [(0, 72, 96)]).all (coveredP [] (exOf [] resM) A B 8) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 72))
    (hrsi : Sy.reg .rsi = some (.ptr 0 96)) (hmv : ((fs.map Prod.fst).all fun o => movedRe A Sy o o) = true)
    {ks : List Sym} (hks : ks.length = 2)
    (hwr : (formW 96 9 ++ (leafW 9 8 2).take 7 ++ keyW 8 ks).all (hasWord A Sy) = true)
    (hlen : wroteLen Sy 9 = true) {tfOf : GShape → Option Node}
    (hacc : ∀ s, GAt (rP fs) st1.data.dmem (frB 384 m0) s → ∃ s0, GAt (rP [(280, f1)]) st1.data.dmem (frB 384 m0) s0 ∧
      FormAt st1.data.dmem (frB 384 m0 + BitVec.ofNat 64 72) f (tfOf s) ∧
      (s.blocks (rP fs)).Perm (formBlocks (tfOf s) ++ s0.blocks (rP [(280, f1)])))
    (hgk : ∀ d2, gC [] [] resM (A.envAt k g st.data) d2 50 = g 50 ∧ gC [] [] resM (A.envAt k g st.data) d2 51 = g 51)
    (hP : ∀ d2, P g → P (gC [] [] resM (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtP k S σ0 tb m0 B
      (fun g2 d => Held rt (σT σ0 tb) m0 384 P (rP [(280, f1), (72, f.add
        (.term (ks.map fun s => (s.eval (A.envAt k g st.data)).toNat) (eNew 1 0 0)))])
        [(g2 50, 16), (g2 51, 544)] g2 d ∧ XR m0 True 280 d) g' st2) st1 := by
  have hS : 384 ≤ S := by unfold addScaledStack at hSr; omega
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hAs).regsOk
  have hwi := callOk2_within hok
  obtain ⟨hF0, hX0⟩ := hA.p
  obtain ⟨hF, hX⟩ := leafX hC hA hF0 (r := rP fs) hfs0 hX0 hstd hbl hm hwi hwo (by simp [GRecs.recs])
    (by intro q hq; simp [GRecs.recs] at hq) id hmv (fun q hq => ⟨hfr q hq, hfr q hq⟩) (fun _ _ h => h)
  rw [reloc_idP] at hF
  have hb0 := hstd.frame' (k := k) (d := st.data)
  obtain ⟨hbk0, hbk8⟩ := hF0.2.2.1 _ List.mem_cons_self
  have hform := Tables.inline_form hA hm hb0 (o := 96) (by decide) (rk := 8) (rl := 9) (n := 2) hbk hblr
    (by decide) hbk0 hbk8 hks hwr hlen
  set f2 : FormRs := .term (ks.map fun s => (s.eval (A.envAt k g st.data)).toNat) (eNew 1 0 0) with hf2
  have hkm := keptMine_leaf hC hA hAd hm hwi hlo
  have hreg : ∀ (r : Reg64) (o : Nat), Sy.reg r = some (.ptr 0 o) →
      reg st1.data r = frB 384 m0 + BitVec.ofNat 64 o := fun r o h' => (hm.regs r _ h').trans (hstd.ptr o)
  have hrdi1 := hreg .rdi 72 hrdi
  have hrsi1 := hreg .rsi 96 hrsi
  have hw : ∀ w ∈ [(72, 24), (96, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 392 ∧ 0 < w.2 := by decide
  have hwp : [(72, 24), (96, 24)].Pairwise fun w w' : Nat × Nat => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1 := by
    decide
  set tg : Option Node := some (Node.mk (g 51)
      [(⟨2, g 50⟩, ks.map fun s => (s.eval (A.envAt k g st.data)).toNat, eNew 1 0 0)] []) with htg
  have hpad : [(g 50, 16), (g 51, 544)].Perm (formBlocks tg) := by
    rw [htg]
    simp only [formBlocks]
    rw [Term.leaf_blocks _ _ (by decide)]
    exact List.Perm.swap _ _ []
  refine held_callX (l := addScaledLabel) (B := B) (σs := []) (res := []) (resM := resM)
    (padF := fun g => [(g 50, 16), (g 51, 544)]) (r := rP fs) (rk := rP [(280, f1)])
    (r' := { rP [(280, f1)] with fs := (rP [(280, f1)]).fs ++ [(72, f.add f2)] }) (ws := [(72, 24)])
    (Pc := fun σ s => AddScaledPre rt (addScaledStack Sr) σ f f2 (tfOf s) tg)
    (Qc := fun σ s => AddScaledPost rt (addScaledStack Sr) σ f f2 (tfOf s))
    (fun σ s => hads _ σ _ _ _ _ le_rfl) hC hSr hBl hBal hA hstd hm hpc hF (fun w hw' => by
      rw [List.mem_singleton] at hw'; subst hw'; decide) hok hcv hrsp
    (fun q hq w hw' => by
      rw [List.mem_singleton] at hw'; subst hw'
      simp [GRecs.recs] at hq; subst hq; decide)
    (by intro q hq; simp [GRecs.recs] at hq; subst hq; decide)
    (fun d2 q hq => by rw [hBb] at hq; cases hq) (fun d2 => by simp only [(hgk d2).1, (hgk d2).2])
    (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_) (fun s hat => ?_) (fun d2 => hP d2 hF.2.1)
    (X := XR m0 True 280) (fun σ s sk d2 _ hsk _ hsk2 => ?_)
  · -- `add_scaled`'s precondition
    obtain ⟨s0, -, hf0, hbs⟩ := hacc s hat
    have hsub : ∀ x ∈ formBlocks (tfOf s) ++ formBlocks tg, x ∈ [(g 50, 16), (g 51, 544)] ++ s.blocks (rP fs) :=
      fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_right _ (hbs.mem_iff.mpr (List.mem_append_left _ hx))
        · exact List.mem_append_left _ (hpad.mem_iff.mpr hx)
    have hpw := live_pairwise hrt hperm
    have hp2 : ([(g 50, 16), (g 51, 544)] ++ s.blocks (rP fs)).Perm
        (formBlocks tg ++ (formBlocks (tfOf s) ++ s0.blocks (rP [(280, f1)]))) := hpad.append hbs
    have hpw' := (hp2.pairwise_iff fun {a c} h => by unfold Apart at h ⊢; omega).mp hpw
    have hpw'' : (formBlocks (tfOf s) ++ formBlocks tg).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
      have h1 := (List.pairwise_append.mp hpw').1
      have h2 := (List.pairwise_append.mp (List.pairwise_append.mp hpw').2.1).1
      have h3 := fun a ha b hb => (List.pairwise_append.mp hpw').2.2 b hb a (List.mem_append_left _ ha)
      refine List.pairwise_append.mpr ⟨h2, h1, fun a ha b hb => ?_⟩
      have := h3 a ha b hb
      unfold Apart at this ⊢
      omega
    exact addScaledPreP h hC hSr hrt hrsp1 hk0 hkm hdf hw hwp hrdi1 hrsi1 hf0 hfs (by rw [hf2]; exact hform)
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩) hpw''
  · -- the call takes the sum's blocks and leaves the other records
    obtain ⟨s0, hat0, -, hbs⟩ := hacc s hat
    refine ⟨s0, formBlocks (tfOf s), [], hat0, hbs, blkIn_mono' hbl fun x hx => List.mem_append_left _ hx,
      fun σ d2 hq => ?_⟩
    obtain ⟨σ', n', hpost, hform2, hswap, hhand, -, -, -, hno, hdf2, hhk⟩ := hq
    refine ⟨σ', formBlocks n', _, hpost, fun x h => ?_, fun x h hg => ?_,
      ⟨_, _, [], hswap, List.Perm.of_eq (List.append_nil _).symm, List.Perm.of_eq (List.append_nil _).symm⟩,
      fun b hb i hi => ((hhand b hb).2.2 i hi).1, hdf2, hhk, fun _ hat2 => ?_⟩
    · rcases h with h | h
      · exact .inl ⟨(72, 24), List.mem_singleton_self _, by rw [← hrdi1]; exact h⟩
      · exact .inr h
    · rcases h with h | h
      · exact hno x ⟨(reg st1.data .rdi, 24), List.mem_singleton_self _, h⟩
      · exact absurd h hg
    · obtain ⟨h1, h2⟩ := hat2.push (o := 72) (f := f.add f2) (by rw [off, ← hrdi1]; exact hform2)
        fun hd => by simp at hd
      exact ⟨_, h1, by rw [h2]; exact List.perm_append_comm.trans (by simp)⟩
  · -- the first record, kept with its shape
    intro _
    have := recok_keep (r := rP [(280, f1)]) hsk hsk2 (i := 0) (by simp) hf1 (by
      have h0 : RecOK st1.data.dmem (off (frB 384 m0) 280) := hX trivial
      exact h0)
    exact this

/-- **A leaf that keeps or moves the records, then an edge** with no block being filled, the fact `XR` of the first
record. -/
theorem p_move (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hS : 384 ≤ S) {A B : Cut2} (hAs : Std A = true)
    {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) {P Q : (Nat → BitVec 64) → Prop}
    {fs : List (Nat × FormRs)} {pad : List (BitVec 64 × Nat)} {o : Nat} {f0 : FormRs} (hr0 : fs[0]? = some (o, f0))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 A (fun g d => Held rt (σT σ0 tb) m0 384 P (rP fs) pad g d ∧ XR m0 True o d) g st)
    (hbl : BlkIn 8 A g pad) {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs A B p Sy lim = true) (hw : writesWithin Sy lim = true) (hwo : WriteOk 8 [] A lim = true)
    (hcv : (A.dirty ++ lim).all (coveredP σs [] A B 8) = true)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σs (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (ρ : Nat → Nat) (hmv : ((fs.map Prod.fst).all fun o => movedRe A Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 392 ∧ ρ q.1 + 24 ≤ 392) (hQ : P g → Q (gOf σs (A.envAt k g st.data))) :
    AtP k S σ0 tb m0 B (fun g d => Held rt (σT σ0 tb) m0 384 Q (rP (fs.map fun q => (ρ q.1, q.2))) pad g d ∧
      XR m0 True (ρ o) d) (gOf σs (A.envAt k g st.data)) st' := by
  have hC := ctx h hS
  exact p_edge hC hBl hBal hA (r := rP fs) hr0 ((std_cut h hC hA hAs).regsOk) hbl hm hpc hok hw hwo hcv hbd
    (by simp [GRecs.recs]) (by intro q hq; simp [GRecs.recs] at hq) ρ hmv hfr (fun _ _ h => by simp at h) hQ

end

end

end ProverAsm.Bus.X64.LayoutTables.Placed
