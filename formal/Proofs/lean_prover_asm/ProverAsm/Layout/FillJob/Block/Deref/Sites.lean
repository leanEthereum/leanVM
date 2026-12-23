module

public import ProverAsm.Layout.FillJob.Block.Deref.Cells
public import ProverAsm.Layout.FillJob.Block.SiteSteps

/-!
# `DEREF`'s block closure: the sites

`DEREF`'s cuts have the sites' shared layout (`Block.SiteNext`): site `s`'s index at its cuts is `idxS s` (`ix`). The
steps, through the generic kit (`Block.SiteSteps`):

- `celB_step`: the local cell's limbs (ghosts 73 … 75), then site 1's start;
- `gC_next`, `rC_next`, `loC_next`: from site `s ≤ 8`'s value (its `gpow[x]` load, after `clmul`, its `TABLES[0][x]`
  load), site `s + 1`'s start; the next row's facts from the value and the next index (`next_tf`);
- `cC_step`, `iC_step`: from `TABLES` built and after `OnceLock::initialize`, at every site.
-/

namespace ProverAsm.Layout.FillJob.Block.Deref

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Contract.Layout.GPowInit (GPowInitSpec)
open ProverAsm.Bus.X64.LayoutTables (ClmulSpec)

@[expose] public section

/-! ## The sites' indices and cuts -/

/-- **`DEREF`'s sites' indices**: site `s`'s at its cuts `idxS s`. -/
def ix [Kraken.Labels] : SiteIx shape sites where
  idx := idxS
  idx_eval := by
    intro B j s g d E hs hT hE
    obtain ⟨-, -, -, g55, g56, g57, g58, -, -, -, -, -, -, g38⟩ := hT
    subst hE
    rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ 6 ≤ s) with rfl | rfl | rfl | rfl | rfl | h6
    · exact g38 (.inl rfl)
    · exact g55
    · exact g56
    · exact g57
    · exact g58
    · obtain ⟨n, rfl⟩ : ∃ n, s = n + 6 := ⟨s - 6, by omega⟩
      exact g38 (.inr (by omega))
  row90 := fun h => h.1
  x_lt := by
    intro B j s g d hpre hT s'
    obtain ⟨-, ⟨hdr, -, -⟩, ⟨hpc, o1, o2, o3, md, hop⟩, -⟩ := hT
    obtain ⟨-, -, -, -, ⟨pb, -, -, hops⟩, -⟩ := FillInv.ctxAt_reads hpre.2.1
    have hopR := hops _ hpc
    rw [hop] at hopR
    obtain ⟨h1, h2, h3⟩ := OpAt.derefOffs hopR
    have ho := opOf_eq hpc hop
    rcases (by omega : s' = 1 ∨ s' = 2 ∨ s' = 3 ∨ s' = 4 ∨ s' = 5 ∨ s' = 6 ∨ s' = 7 ∨ s' = 8 ∨ s' = 0 ∨ 9 ≤ s')
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h9
    · exact wordAt4_lt hdr.1
    · exact wordAt4_lt hdr.2.1
    · show (opOf B j).1 < _; rw [ho]; exact wordAt4_lt h1
    · show (opOf B j).2.1 < _; rw [ho]; exact wordAt4_lt h2
    · show (opOf B j).2.2.1 < _; rw [ho]; exact wordAt4_lt h3
    · exact wordAt4_lt hdr.2.2.1
    · exact wordAt4_lt hdr.2.2.2.1
    · exact wordAt4_lt hdr.2.2.2.2.1
    · exact wordAt4_lt hdr.2.2.2.2.2
    · obtain ⟨n, rfl⟩ : ∃ n, s' = n + 9 := ⟨s' - 9, by omega⟩
      exact wordAt4_lt hdr.2.2.2.2.2

theorem gCut (s : Nat) : GCut shape (gC s) (idxS s) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem cCut (s : Nat) : CCut shape (cC s) (idxS s) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem iCut (s : Nat) : ICut shape (iC s) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem rCut (s : Nat) : ICut shape (rC s) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem loCut (s : Nat) : LoCut shape (loC s) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The next site's row facts -/

/-- Site `t`'s index as the walk to its start loads it: `fp`, `o1`, `o2`, `o3` (ghosts), then the row's `r1`, `r2`,
`r3`, `bytecode_read` (region 6). -/
def nxS : Nat → Sym
  | 2 => .var 55
  | 3 => .var 56
  | 4 => .var 57
  | 5 => .var 58
  | 6 => .load 6 8 4
  | 7 => .load 6 12 4
  | 8 => .load 6 16 4
  | _ => .load 6 20 4

/-- What the walk from site `s`'s value keeps: the facts' ghosts but site `s`'s value and the index. -/
def kpOf (s : Nat) : List Nat := tfKeep.filter fun x => x != 38 && x != valG s

/-- What the walk from site `s`'s value sets: the value `v`, from site 5 on the next index `nx`. -/
def nlOf (s : Nat) (v nx : Sym) : List (Nat × Sym) :=
  (valG s, v) :: (if 6 ≤ s + 1 then [(38, nx)] else [])

theorem valG_mem {s : Nat} (h1 : 1 ≤ s) (h8 : s ≤ 8) : valG s ∈ tfKeep := by
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `TABLES` built's and the call's keeps, as `c_step` takes them. -/
theorem cK [Kraken.Labels] {σ1 σ4 : List (Nat × Sym)} {s : Nat}
    (h : (svKeep σ1 (rowKeep ++ 40 :: tfKeep) && svIs σ1 [(50, idxS s)] && svKeep σ4 (rowKeep ++ tfKeep)) = true) :
    (svKeep σ1 (rowKeep ++ 40 :: sites.keep) && svIs σ1 [(50, ix.idx s)] && svKeep σ4 (rowKeep ++ sites.keep)) = true :=
  h

/-- An edge's keeps of the facts' ghosts, as `i_step` takes them. -/
theorem iK [Kraken.Labels] {σ : List (Nat × Sym)} (h : svKeep σ (rowKeep ++ tfKeep) = true) :
    svKeep σ (rowKeep ++ sites.keep) = true :=
  h

section
variable [Kraken.Labels] {B : Blk}

/-- **Site `s + 1`'s row facts** from site `s`'s (`1 ≤ s ≤ 8`), its value `v` and, from site 5 on, the next index
`nx`. -/
theorem next_tf {s : Nat} (h1 : 1 ≤ s) (h8 : s ≤ 8) {E : Env} {g : Nat → BitVec 64} {d : MachineData} {v nx : Sym}
    {R : Nat → Prop}
    (hR : ∀ j, R j → TF B j s g d ∧ v.eval E = kWord ((B.a.ctx .deref).gAt (xOf B j s)) ∧
      (6 ≤ s + 1 → nx.eval E = BitVec.ofNat 64 (xOf B j (s + 1)))) :
    NextTF sites B s R (kpOf s) (nlOf s v nx) E g d := by
  intro j hj g' d' hk hn hrd
  obtain ⟨⟨g90, hra, hop, g55, g56, g57, g58, g91, g70, g73, g74, g75, hvs, -⟩, hv, hx⟩ := hR j hj
  have e : ∀ x ∈ tfKeep, x ≠ 38 → x ≠ valG s → g' x = g x := fun x hx h38 hvx =>
    hk x (List.mem_filter.mpr ⟨hx, by simp [h38, hvx]⟩)
  have e' : ∀ x ∈ tfKeep, x ≠ 38 → (x < 60 ∨ 68 ≤ x) → g' x = g x := fun x hx h38 hr =>
    e x hx h38 (by unfold valG; omega)
  have h23 := e' 23 (by decide) (by decide) (by omega)
  refine ⟨by rw [e' 90 (by decide) (by decide) (by omega), h23]; exact g90,
    by rw [h23]; exact rowAt_agree hra hrd, hop,
    (e' 55 (by decide) (by decide) (by omega)).trans g55, (e' 56 (by decide) (by decide) (by omega)).trans g56,
    (e' 57 (by decide) (by decide) (by omega)).trans g57, (e' 58 (by decide) (by decide) (by omega)).trans g58,
    (e' 91 (by decide) (by decide) (by omega)).trans g91, (e' 70 (by decide) (by decide) (by omega)).trans g70,
    (e' 73 (by decide) (by decide) (by omega)).trans g73, (e' 74 (by decide) (by decide) (by omega)).trans g74,
    (e' 75 (by decide) (by decide) (by omega)).trans g75, fun s' hs' h1' => ?_, fun h => ?_⟩
  · have hs'' : s' ≤ s := by omega
    rcases Nat.lt_or_eq_of_le hs'' with hlt | rfl
    · rw [e (valG s') (valG_mem h1' (by omega)) (by unfold valG; omega) (by unfold valG; omega)]
      exact hvs s' (by omega) h1'
    · rw [hn (valG s', v) (List.mem_cons_self ..)]
      exact hv
  · have h6 : 6 ≤ s + 1 := by omega
    rw [hn (38, nx) (by simp [nlOf, h6])]
    exact hx h6

end

/-! ## The steps -/

section
variable [Host] {k : Nat} {B : Blk} {g : Nat → BitVec 64} {st : MachineState} {s : Nat}

/-- **Site `t`'s index**, `2 ≤ t ≤ 9`, at a site's cut, from the row's facts. -/
theorem nxS_eval {c : Cut2} {l : List (Nat × Nat)} (hrs : c.rs = Block.baseRs shape.fs ++ (23, 24) :: l)
    {g : Nat → BitVec 64} {d : MachineData} {j s t : Nat} (h2 : 2 ≤ t) (h9 : t ≤ 9) (hT : TF B j s g d) :
    (nxS t).eval (c.envAt k g d) = BitVec.ofNat 64 (xOf B j t) := by
  obtain ⟨-, ⟨hdr, -, -⟩, -, g55, g56, g57, g58, -⟩ := hT
  have hb : (c.envAt k g d).base 6 = g 23 := base6 hrs g d
  have w : ∀ {o v : Nat}, U32At d.dmem (off (g 23) o) v →
      (Sym.load 6 o 4).eval (c.envAt k g d) = BitVec.ofNat 64 v := fun h =>
    ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (by rw [hb]; exact h)
  rcases (by omega : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g55
  · exact g56
  · exact g57
  · exact g58
  · exact w hdr.2.2.1
  · exact w hdr.2.2.2.1
  · exact w hdr.2.2.2.2.1
  · exact w hdr.2.2.2.2.2


/-- The value at site `s`'s `gpow[x]` load. -/
theorem gC_v (hA : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (gC s)
      (AtSite shape sites B s 0) g st) {j : Nat} (hs : 1 ≤ s) (hT : TF B j s g st.data)
    (hph : PhaseF B (xOf B j s) (s == 9) 0 g st.data) :
    (Sym.load 7 0 8).eval ((gC s).envAt k g st.data) = kWord ((B.a.ctx .deref).gAt (xOf B j s)) :=
  gC_val (gCut s) hA hph (ix.idx_eval _ hs hT rfl)

/-- The value after site `s`'s `clmul`. -/
theorem rC_v {j : Nat} (hph : PhaseF B (xOf B j s) (s == 9) 3 g st.data) :
    (Block.redS (.var 44) (.var 45)).eval ((rC s).envAt k g st.data) = kWord ((B.a.ctx .deref).gAt (xOf B j s)) :=
  rC_val (sh := shape) hph _ rfl rfl

/-- The value at site `s`'s `TABLES[0][x]` load. -/
theorem loC_v (hpre : B.Pre shape) (hS8 : 8 ≤ B.S)
    (hA : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (loC s)
      (AtSite shape sites B s 4) g st) {j : Nat} (hph : PhaseF B (xOf B j s) (s == 9) 4 g st.data) :
    (Sym.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8).eval ((loC s).envAt k g st.data) =
      kWord ((B.a.ctx .deref).gAt (xOf B j s)) := by
  obtain ⟨hgh, hcom, -⟩ := hA.p
  exact loC_val hpre hS8 (loCut s) hA hgh.2.2.2.2 hcom hph

/-- **From a cut with site `s`'s value `v` (`1 ≤ s ≤ 7`, `gpow[x]`'s load), the length tested `≤`**: site `s + 1`'s
start. -/
theorem gA_next (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {Sc : Nat} (hgi : GPowInitSpec B.rt Sc)
    (hSc : Sc + 8 ≤ B.S) {s : Nat} (h1 : 1 ≤ s) (h7 : s ≤ 7) {S0 S1 S2 : SState}
    {σ0 σ1 σ2 : List (Nat × Sym)}
    (hw : run code (jumpTable code) cuts (gC s).i (gC s).S = some
      [⟨[(onceS, true), (leS (.var 43) (nxS (s + 1)), true)], S0, .call GPowInit.gPowInitializeLabel (iC (s + 1)).i⟩,
        ⟨[(onceS, false), (leS (.var 43) (nxS (s + 1)), true)], S1, .at (cC (s + 1)).i⟩,
        ⟨[(leS (.var 43) (nxS (s + 1)), false)], S2, .at (gC (s + 1)).i⟩])
    (he : (callOk2 σ0 [] [] (gC s) (iC (s + 1)) 7 S0 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σ1 (gC s) (cC (s + 1)) 7 S1 dirtyAll && edgeOk2 σ2 (gC s) (gC (s + 1)) 7 S2 dirtyAll) = true)
    (hf : (frameOk1 true S0 && frameOk1 true S1 && frameOk1 true S2) = true) (hrsp : S0.reg .rsp = some (.ptr 0 0))
    (hk : (svKeep σ0 (rowKeep ++ kpOf s) && svKeep σ1 (rowKeep ++ kpOf s) && svKeep σ2 (rowKeep ++ kpOf s)) = true)
    (his : (svIs σ0 (nlOf s (.load 7 0 8) (nxS (s + 1))) &&
      svIs σ1 (nlOf s (.load 7 0 8) (nxS (s + 1)) ++ tIs) &&
      svIs σ2 (nlOf s (.load 7 0 8) (nxS (s + 1)) ++ gIs (nxS (s + 1)) (.var 43) (s + 1 == 9))) = true)
    (hA : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (gC s)
      (AtSite shape sites B s 0) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      SiteIn shape sites B k (s + 1) (gC (s + 1)) (cC (s + 1)) (iC (s + 1)) g st') st := by
  obtain ⟨hgh, hcom, j0, hrow0, hT0, hph0⟩ := hA.p
  have h9 : (s == 9) = false := by simp; omega
  obtain ⟨gb, -, -, hlen, -⟩ := gpow_cut (k := k) hpre hS8 rfl hA hgh.2.2.1
  exact gA_step ix hp hpre hS8 hgi hSc (A := gC s) rfl rfl
    (by show retOf s = iI (s + 1); unfold retOf; simp only [show s < 9 from by omega, ↓reduceIte]) (gCut (s + 1)) (cCut (s + 1)) (iCut (s + 1)) hw he
    hf hrsp hk his (R := fun j => TF B j s g st.data ∧ PhaseF B (xOf B j s) (s == 9) 0 g st.data) hA
    ⟨hgh, hcom, j0, hrow0, hT0, hph0⟩
    (fun j hR => len43 (h9 ▸ hR.2) hlen)
    (fun j hR => ⟨nxS_eval (gCut s).2.1 (by omega) (by omega) hR.1, ofNat_lt64 (ix.x_lt hpre hR.1 _)⟩)
    (next_tf h1 (by omega) fun j hR => ⟨hR.1, gC_v hA h1 hR.1 hR.2,
      fun _ => nxS_eval (gCut s).2.1 (by omega) (by omega) hR.1⟩)

/-- **From a cut `A` with site `s`'s value `v` (`1 ≤ s ≤ 8`), the length `L` tested `>`**: site `s + 1`'s start. -/
theorem nB_next (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {Sc : Nat} (hgi : GPowInitSpec B.rt Sc)
    (hSc : Sc + 8 ≤ B.S) {A : Cut2} (hc : shape.IsCut A = true) {l : List (Nat × Nat)}
    (hrs : A.rs = Block.baseRs shape.fs ++ (23, 24) :: l) {s ph : Nat} (h1 : 1 ≤ s) (h8 : s ≤ 8)
    (hret : A.ret = (iC (s + 1)).i) {v L : Sym}
    (hA : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A
      (AtSite shape sites B s ph) g st)
    {S0 S1 S2 : SState} {σ0 σ1 σ2 : List (Nat × Sym)} {cs : List Nat} {p2 : Nat}
    (hw : run code (jumpTable code) cs A.i A.S = some
      [⟨[(gtS L (nxS (s + 1)), true)], S0, .at (gC (s + 1)).i⟩,
        ⟨[(onceS, true), (gtS L (nxS (s + 1)), false)], S1, .call GPowInit.gPowInitializeLabel (iC (s + 1)).i⟩,
        ⟨[(onceS, false), (gtS L (nxS (s + 1)), false)], S2, .at (cC (s + 1)).i⟩])
    (hv : ∀ j, TF B j s g st.data → PhaseF B (xOf B j s) (s == 9) ph g st.data →
      v.eval (A.envAt k g st.data) = kWord ((B.a.ctx .deref).gAt (xOf B j s)) ∧
        L.eval (A.envAt k g st.data) = BitVec.ofNat 64 B.a.gpow.size)
    (hcall : (∀ j, TF B j s g st.data ∧ PhaseF B (xOf B j s) (s == 9) ph g st.data → Built st.data.dmem) ∨
      (A.born = [] ∧ S1.reg .rsp = some (.ptr 0 0)))
    (he : (edgeOk2 σ0 A (gC (s + 1)) 7 S0 dirtyAll && callOk2 σ1 [] [] A (iC (s + 1)) 7 S1 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σ2 A (cC (s + 1)) p2 S2 dirtyAll) = true) (hp2 : 7 ≤ p2)
    (hf : (frameOk1 true S0 && frameOk1 true S1 && frameOk1 true S2) = true)
    (hk : (svKeep σ0 (rowKeep ++ kpOf s) && svKeep σ1 (rowKeep ++ kpOf s) && svKeep σ2 (rowKeep ++ kpOf s)) = true)
    (his : (svIs σ0 (nlOf s v (nxS (s + 1)) ++ gIs (nxS (s + 1)) L (s + 1 == 9)) &&
      svIs σ1 (nlOf s v (nxS (s + 1))) && svIs σ2 (nlOf s v (nxS (s + 1)))) = true)
    (hT2 : gOf σ2 (A.envAt k g st.data) 40 = (A.envAt k g st.data).load 5 8 8 ∧
      gOf σ2 (A.envAt k g st.data) 41 = (A.envAt k g st.data).load 5 32 8) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      SiteIn shape sites B k (s + 1) (gC (s + 1)) (cC (s + 1)) (iC (s + 1)) g st') st := by
  obtain ⟨hgh, hcom, j0, hrow0, hT0, hph0⟩ := hA.p
  exact nB_step ix hp hpre hS8 hgi hSc hc hret (gCut (s + 1)) (cCut (s + 1)) (iCut (s + 1))
    (R := fun j => TF B j s g st.data ∧ PhaseF B (xOf B j s) (s == 9) ph g st.data) hcall hw he hp2 hf hk his hA
    ⟨hgh, hcom, j0, hrow0, hT0, hph0⟩ hT2 (fun j hR => (hv j hR.1 hR.2).2)
    (fun j hR => ⟨nxS_eval hrs (by omega) (by omega) hR.1, ofNat_lt64 (ix.x_lt hpre hR.1 _)⟩)
    (next_tf h1 h8 fun j hR => ⟨hR.1, (hv j hR.1 hR.2).1, fun _ => nxS_eval hrs (by omega) (by omega) hR.1⟩)

/-- `TABLES` built at site `s`'s cut of phase 3 or 4. -/
theorem built_of {s ph : Nat} (hph : ph = 3 ∨ ph = 4) :
    ∀ j, TF B j s g st.data ∧ PhaseF B (xOf B j s) (s == 9) ph g st.data → Built st.data.dmem := by
  rintro j ⟨-, h⟩
  rcases hph with rfl | rfl
  exacts [h.2.1, h.2.1]

/-- **From the local cell's load**: its limbs, then site 1's start. -/
theorem celB_step (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {Sc : Nat} (hgi : GPowInitSpec B.rt Sc)
    (hSc : Sc + 8 ≤ B.S)
    (hA : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) celB (AtCelB B) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ SiteIn shape sites B k 1 (gC 1) (cC 1) (iC 1) g st') st := by
  obtain ⟨hgh, hcom, j0, ⟨hrow0, hro0⟩, hc0⟩ := hA.p
  have hc : shape.IsCut celB = true := by decide
  obtain ⟨gb, -, hl48, hlen, -⟩ := gpow_cut (k := k) hpre hS8 hc hA hgh.2.2.1
  set E := celB.envAt k g st.data with hE
  refine gA_step (s := 0) ix hp hpre hS8 hgi hSc hc rfl rfl (gCut 1) (cCut 1) (iCut 1) wCelB wCelB_edges
    wCelB_frame wI_rsp.1 (kp := tfKeep.filter fun x => x != 73 && x != 74 && x != 75)
    (nl := [(73, .load 7 0 8), (74, .load 7 8 8), (75, .load 7 16 8)]) (by decide +kernel)
    (by show (_ && _ && svIs _ (_ ++ gIs _ _ (0 + 1 == 9))) = true; decide +kernel)
    (R := fun j => RowAt B j (g 23) st.data ∧ g 90 = g 23 ∧ OpOk B j ∧ g 38 = BitVec.ofNat 64 (row B j).pc ∧
      g 55 = BitVec.ofNat 64 (row B j).fp ∧ g 56 = BitVec.ofNat 64 (opOf B j).1 ∧
      g 57 = BitVec.ofNat 64 (opOf B j).2.1 ∧ g 58 = BitVec.ofNat 64 (opOf B j).2.2.1 ∧ g 91 = modeG B j ∧
      CellIn shape B (cellB B j) (g 87) ∧ g 70 = kWord ((cellW B (cellA B j)).limb 0)) hA
    ⟨hgh, hcom, j0, hrow0, hro0.1, hro0.2.1, hro0.2.2.1, hro0.2.2.2.1, hro0.2.2.2.2.1, hro0.2.2.2.2.2, hc0⟩
    (fun _ _ => hl48) (fun j hR => ⟨hR.2.2.2.1, ofNat_lt64 (wordAt4_lt hR.1.1.1)⟩) ?_
  intro j hR g' d' hk hn hrd
  obtain ⟨hra, g90, hop, g38, g55, g56, g57, g58, g91, hcB, g70⟩ := hR
  have e : ∀ x ∈ tfKeep, x ≠ 73 → x ≠ 74 → x ≠ 75 → g' x = g x := fun x hx h3 h4 h5 =>
    hk x (List.mem_filter.mpr ⟨hx, by simp [h3, h4, h5]⟩)
  have h23 := e 23 (by decide) (by decide) (by decide) (by decide)
  have hb7 : E.base 7 = g 87 := rfl
  have limb : ∀ i : Fin 3, E.load 7 (8 * i.val) 8 = kWord ((cellW B (cellB B j)).limb i) := fun i =>
    cellIn_limb hpre hS8 hc hA hcB hb7 i
  refine ⟨by rw [e 90 (by decide) (by decide) (by decide) (by decide), h23]; exact g90,
    by rw [h23]; exact rowAt_agree hra hrd, hop,
    (e 55 (by decide) (by decide) (by decide) (by decide)).trans g55,
    (e 56 (by decide) (by decide) (by decide) (by decide)).trans g56,
    (e 57 (by decide) (by decide) (by decide) (by decide)).trans g57,
    (e 58 (by decide) (by decide) (by decide) (by decide)).trans g58,
    (e 91 (by decide) (by decide) (by decide) (by decide)).trans g91,
    (e 70 (by decide) (by decide) (by decide) (by decide)).trans g70,
    (hn (73, .load 7 0 8) (by simp)).trans (limb 0), (hn (74, .load 7 8 8) (by simp)).trans (limb 1),
    (hn (75, .load 7 16 8) (by simp)).trans (limb 2), fun s' hs' h1' => absurd hs' (by omega),
    fun _ => (e 38 (by decide) (by decide) (by decide) (by decide)).trans g38⟩

/-- **From `gpow[x]`'s load at sites 1 to 8**: site `s + 1`'s start. -/
theorem gC_next (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {Sc : Nat} (hgi : GPowInitSpec B.rt Sc)
    (hSc : Sc + 8 ≤ B.S) {s : Nat} (h1 : 1 ≤ s) (h8 : s ≤ 8)
    (hA : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (gC s)
      (AtSite shape sites B s 0) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      SiteIn shape sites B k (s + 1) (gC (s + 1)) (cC (s + 1)) (iC (s + 1)) g st') st := by
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gA_next hp hpre hS8 hgi hSc le_rfl (by decide) wG1 wG1_edges wG1_frame wI_rsp.2.1 (by decide +kernel)
      (by decide +kernel) hA
  · exact gA_next hp hpre hS8 hgi hSc (by decide) (by decide) wG2 wG2_edges wG2_frame wI_rsp.2.2.1
      (by decide +kernel) (by decide +kernel) hA
  · exact gA_next hp hpre hS8 hgi hSc (by decide) (by decide) wG3 wG3_edges wG3_frame wI_rsp.2.2.2.1
      (by decide +kernel) (by decide +kernel) hA
  · exact gA_next hp hpre hS8 hgi hSc (by decide) (by decide) wG4 wG4_edges wG4_frame wI_rsp.2.2.2.2.1
      (by decide +kernel) (by decide +kernel) hA
  · exact gA_next hp hpre hS8 hgi hSc (by decide) (by decide) wG5 wG5_edges wG5_frame wI_rsp.2.2.2.2.2.1
      (by decide +kernel) (by decide +kernel) hA
  · exact gA_next hp hpre hS8 hgi hSc (by decide) (by decide) wG6 wG6_edges wG6_frame wI_rsp.2.2.2.2.2.2.1
      (by decide +kernel) (by decide +kernel) hA
  · exact gA_next hp hpre hS8 hgi hSc (by decide) le_rfl wG7 wG7_edges wG7_frame wI_rsp.2.2.2.2.2.2.2.1
      (by decide +kernel) (by decide +kernel) hA
  · obtain ⟨hgh, -⟩ := hA.p
    obtain ⟨gb, -, -, hlen, -⟩ := gpow_cut (k := k) hpre hS8 rfl hA hgh.2.2.1
    exact nB_next hp hpre hS8 hgi hSc rfl rfl (by decide) le_rfl rfl hA wG8
      (fun j hT hph => ⟨gC_v hA (by decide) hT hph, len43 hph hlen⟩)
      (.inr ⟨rfl, wI_rsp.2.2.2.2.2.2.2.2⟩) wG8_edges le_rfl wG8_frame (by decide +kernel) (by decide +kernel)
      (tIs_of (by decide +kernel))

/-- **From after `clmul` at sites 1 to 8**: site `s + 1`'s start. -/
theorem rC_next (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {Sc : Nat} (hgi : GPowInitSpec B.rt Sc)
    (hSc : Sc + 8 ≤ B.S) {s : Nat} (h1 : 1 ≤ s) (h8 : s ≤ 8)
    (hA : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (rC s)
      (AtSite shape sites B s 3) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      SiteIn shape sites B k (s + 1) (gC (s + 1)) (cC (s + 1)) (iC (s + 1)) g st') st := by
  obtain ⟨hgh, -⟩ := hA.p
  obtain ⟨gb, -, hl48, -⟩ := gpow_cut (k := k) hpre hS8 rfl hA hgh.2.2.1
  have hv : ∀ j, TF B j s g st.data → PhaseF B (xOf B j s) (s == 9) 3 g st.data →
      (Block.redS (.var 44) (.var 45)).eval ((rC s).envAt k g st.data) = kWord ((B.a.ctx .deref).gAt (xOf B j s)) ∧
        (Sym.load 3 48 8).eval ((rC s).envAt k g st.data) = BitVec.ofNat 64 B.a.gpow.size :=
    fun j _ hph => ⟨rC_v hph, hl48⟩
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nB_next hp hpre hS8 hgi hSc rfl rfl le_rfl (by decide) rfl hA wR1 hv (.inl (built_of (.inl rfl)))
      wR1_edges le_rfl wR1_frame (by decide +kernel) (by decide +kernel) (tIs_of (by decide +kernel))
  · exact nB_next hp hpre hS8 hgi hSc rfl rfl (by decide) (by decide) rfl hA wR2 hv (.inl (built_of (.inl rfl)))
      wR2_edges le_rfl wR2_frame (by decide +kernel) (by decide +kernel) (tIs_of (by decide +kernel))
  · exact nB_next hp hpre hS8 hgi hSc rfl rfl (by decide) (by decide) rfl hA wR3 hv (.inl (built_of (.inl rfl)))
      wR3_edges le_rfl wR3_frame (by decide +kernel) (by decide +kernel) (tIs_of (by decide +kernel))
  · exact nB_next hp hpre hS8 hgi hSc rfl rfl (by decide) (by decide) rfl hA wR4 hv (.inl (built_of (.inl rfl)))
      wR4_edges le_rfl wR4_frame (by decide +kernel) (by decide +kernel) (tIs_of (by decide +kernel))
  · exact nB_next hp hpre hS8 hgi hSc rfl rfl (by decide) (by decide) rfl hA wR5 hv (.inl (built_of (.inl rfl)))
      wR5_edges le_rfl wR5_frame (by decide +kernel) (by decide +kernel) (tIs_of (by decide +kernel))
  · exact nB_next hp hpre hS8 hgi hSc rfl rfl (by decide) (by decide) rfl hA wR6 hv (.inl (built_of (.inl rfl)))
      wR6_edges le_rfl wR6_frame (by decide +kernel) (by decide +kernel) (tIs_of (by decide +kernel))
  · exact nB_next hp hpre hS8 hgi hSc rfl rfl (by decide) (by decide) rfl hA wR7 hv (.inl (built_of (.inl rfl)))
      wR7_edges le_rfl wR7_frame (by decide +kernel) (by decide +kernel) (tIs_of (by decide +kernel))
  · exact nB_next hp hpre hS8 hgi hSc rfl rfl (by decide) le_rfl rfl hA wR8 hv (.inl (built_of (.inl rfl)))
      wR8_edges le_rfl wR8_frame (by decide +kernel) (by decide +kernel) (tIs_of (by decide +kernel))

/-- **From `TABLES[0][x]`'s load at sites 1 to 8**: site `s + 1`'s start. -/
theorem loC_next (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {Sc : Nat} (hgi : GPowInitSpec B.rt Sc)
    (hSc : Sc + 8 ≤ B.S) {s : Nat} (h1 : 1 ≤ s) (h8 : s ≤ 8)
    (hA : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (loC s)
      (AtSite shape sites B s 4) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      SiteIn shape sites B k (s + 1) (gC (s + 1)) (cC (s + 1)) (iC (s + 1)) g st') st := by
  obtain ⟨hgh, -⟩ := hA.p
  obtain ⟨gb, -, hl48, -⟩ := gpow_cut (k := k) hpre hS8 rfl hA hgh.2.2.1
  have hv : ∀ j, TF B j s g st.data → PhaseF B (xOf B j s) (s == 9) 4 g st.data →
      (Sym.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8).eval ((loC s).envAt k g st.data) =
          kWord ((B.a.ctx .deref).gAt (xOf B j s)) ∧
        (Sym.load 3 48 8).eval ((loC s).envAt k g st.data) = BitVec.ofNat 64 B.a.gpow.size :=
    fun j _ hph => ⟨loC_v hpre hS8 hA hph, hl48⟩
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nB_next hp hpre hS8 hgi hSc rfl rfl le_rfl (by decide) rfl hA wLo1 hv (.inl (built_of (.inr rfl)))
      wLo1_edges (by decide) wLo1_frame (by decide +kernel) (by decide +kernel)
      (tIs_lo (loCut _) hA (by decide +kernel) (by decide +kernel))
  · exact nB_next hp hpre hS8 hgi hSc rfl rfl (by decide) (by decide) rfl hA wLo2 hv (.inl (built_of (.inr rfl)))
      wLo2_edges (by decide) wLo2_frame (by decide +kernel) (by decide +kernel)
      (tIs_lo (loCut _) hA (by decide +kernel) (by decide +kernel))
  · exact nB_next hp hpre hS8 hgi hSc rfl rfl (by decide) (by decide) rfl hA wLo3 hv (.inl (built_of (.inr rfl)))
      wLo3_edges (by decide) wLo3_frame (by decide +kernel) (by decide +kernel)
      (tIs_lo (loCut _) hA (by decide +kernel) (by decide +kernel))
  · exact nB_next hp hpre hS8 hgi hSc rfl rfl (by decide) (by decide) rfl hA wLo4 hv (.inl (built_of (.inr rfl)))
      wLo4_edges (by decide) wLo4_frame (by decide +kernel) (by decide +kernel)
      (tIs_lo (loCut _) hA (by decide +kernel) (by decide +kernel))
  · exact nB_next hp hpre hS8 hgi hSc rfl rfl (by decide) (by decide) rfl hA wLo5 hv (.inl (built_of (.inr rfl)))
      wLo5_edges (by decide) wLo5_frame (by decide +kernel) (by decide +kernel)
      (tIs_lo (loCut _) hA (by decide +kernel) (by decide +kernel))
  · exact nB_next hp hpre hS8 hgi hSc rfl rfl (by decide) (by decide) rfl hA wLo6 hv (.inl (built_of (.inr rfl)))
      wLo6_edges (by decide) wLo6_frame (by decide +kernel) (by decide +kernel)
      (tIs_lo (loCut _) hA (by decide +kernel) (by decide +kernel))
  · exact nB_next hp hpre hS8 hgi hSc rfl rfl (by decide) (by decide) rfl hA wLo7 hv (.inl (built_of (.inr rfl)))
      wLo7_edges (by decide) wLo7_frame (by decide +kernel) (by decide +kernel)
      (tIs_lo (loCut _) hA (by decide +kernel) (by decide +kernel))
  · exact nB_next hp hpre hS8 hgi hSc rfl rfl (by decide) le_rfl rfl hA wLo8 hv (.inl (built_of (.inr rfl)))
      wLo8_edges (by decide) wLo8_frame (by decide +kernel) (by decide +kernel)
      (tIs_lo (loCut _) hA (by decide +kernel) (by decide +kernel))

/-- **From `TABLES` built at site `s`**: a stop, `TABLES[0][x]`'s load or past `clmul`'s call. -/
theorem cC_step (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {Sc : Nat} (hcl : ClmulSpec Sc)
    (hSc : Sc + 8 ≤ B.S) {s : Nat} (h1 : 1 ≤ s) (h9 : s ≤ 9)
    (hA : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (cC s)
      (AtSite shape sites B s 1) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g',
      (At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (loC s)
        (AtSite shape sites B s 4) g' st' ∨
      At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (rC s)
        (AtSite shape sites B s 3) g' st') ∧ g' 26 = g 26) st := by
  have hk45 : ∀ x ∈ sites.keep, x ≠ 44 ∧ x ≠ 45 := (by decide : ∀ x ∈ tfKeep, x ≠ 44 ∧ x ≠ 45)
  have hstop : ∀ st : MachineState, st.pc = Host.addrOf (k + 874) → 8 ≤ (rspOf st.data).toNat →
      Mapped st.data.dmem (rspOf st.data - 8#64) 8 → Eventually (step1 Host.exe) AtStop st :=
    fun _ hpc h8 hmap => stop_site hp (by decide) hpc h8 hmap
  have h0 : 0 < shape.frameSize := by decide
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_step ix hp hpre hS8 hcl hSc le_rfl (cCut 1) (loCut 1) (rCut 1) rfl hk45 hstop h0 wC1 wC1_edges wC1_frame
      wC1_stops wC1_call.1 wC1_call.2 (cK (by decide +kernel)) hA
  · exact c_step ix hp hpre hS8 hcl hSc (by decide) (cCut 2) (loCut 2) (rCut 2) rfl hk45 hstop h0 wC2 wC2_edges
      wC2_frame wC2_stops wC2_call.1 wC2_call.2 (cK (by decide +kernel)) hA
  · exact c_step ix hp hpre hS8 hcl hSc (by decide) (cCut 3) (loCut 3) (rCut 3) rfl hk45 hstop h0 wC3 wC3_edges
      wC3_frame wC3_stops wC3_call.1 wC3_call.2 (cK (by decide +kernel)) hA
  · exact c_step ix hp hpre hS8 hcl hSc (by decide) (cCut 4) (loCut 4) (rCut 4) rfl hk45 hstop h0 wC4 wC4_edges
      wC4_frame wC4_stops wC4_call.1 wC4_call.2 (cK (by decide +kernel)) hA
  · exact c_step ix hp hpre hS8 hcl hSc (by decide) (cCut 5) (loCut 5) (rCut 5) rfl hk45 hstop h0 wC5 wC5_edges
      wC5_frame wC5_stops wC5_call.1 wC5_call.2 (cK (by decide +kernel)) hA
  · exact c_step ix hp hpre hS8 hcl hSc (by decide) (cCut 6) (loCut 6) (rCut 6) rfl hk45 hstop h0 wC6 wC6_edges
      wC6_frame wC6_stops wC6_call.1 wC6_call.2 (cK (by decide +kernel)) hA
  · exact c_step ix hp hpre hS8 hcl hSc (by decide) (cCut 7) (loCut 7) (rCut 7) rfl hk45 hstop h0 wC7 wC7_edges
      wC7_frame wC7_stops wC7_call.1 wC7_call.2 (cK (by decide +kernel)) hA
  · exact c_step ix hp hpre hS8 hcl hSc (by decide) (cCut 8) (loCut 8) (rCut 8) rfl hk45 hstop h0 wC8 wC8_edges
      wC8_frame wC8_stops wC8_call.1 wC8_call.2 (cK (by decide +kernel)) hA
  · exact c_step ix hp hpre hS8 hcl hSc (by decide) (cCut 9) (loCut 9) (rCut 9) rfl hk45 hstop h0 wC9 wC9_edges
      wC9_frame wC9_stops wC9_call.1 wC9_call.2 (cK (by decide +kernel)) hA

/-- **From after `OnceLock::initialize` at site `s`**: `TABLES` built. -/
theorem iC_step (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {s : Nat} (h1 : 1 ≤ s) (h9 : s ≤ 9)
    (hA : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (iC s)
      (AtSite shape sites B s 2) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (cC s)
        (AtSite shape sites B s 1) g' st' ∧ g' 26 = g 26) st := by
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact i_step ix hp hpre hS8 (iCut 1) (cCut 1) wI1 wI1_edges wI1_frame (iK (by decide +kernel)) (by decide +kernel) hA
  · exact i_step ix hp hpre hS8 (iCut 2) (cCut 2) wI2 wI2_edges wI2_frame (iK (by decide +kernel)) (by decide +kernel) hA
  · exact i_step ix hp hpre hS8 (iCut 3) (cCut 3) wI3 wI3_edges wI3_frame (iK (by decide +kernel)) (by decide +kernel) hA
  · exact i_step ix hp hpre hS8 (iCut 4) (cCut 4) wI4 wI4_edges wI4_frame (iK (by decide +kernel)) (by decide +kernel) hA
  · exact i_step ix hp hpre hS8 (iCut 5) (cCut 5) wI5 wI5_edges wI5_frame (iK (by decide +kernel)) (by decide +kernel) hA
  · exact i_step ix hp hpre hS8 (iCut 6) (cCut 6) wI6 wI6_edges wI6_frame (iK (by decide +kernel)) (by decide +kernel) hA
  · exact i_step ix hp hpre hS8 (iCut 7) (cCut 7) wI7 wI7_edges wI7_frame (iK (by decide +kernel)) (by decide +kernel) hA
  · exact i_step ix hp hpre hS8 (iCut 8) (cCut 8) wI8 wI8_edges wI8_frame (iK (by decide +kernel)) (by decide +kernel) hA
  · exact i_step ix hp hpre hS8 (iCut 9) (cCut 9) wI9 wI9_edges wI9_frame (iK (by decide +kernel)) (by decide +kernel) hA

end

end

end ProverAsm.Layout.FillJob.Block.Deref
