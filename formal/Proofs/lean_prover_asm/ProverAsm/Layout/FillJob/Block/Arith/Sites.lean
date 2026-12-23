module

public import ProverAsm.Layout.FillJob.Block.SiteSteps
public import ProverAsm.Layout.FillJob.Block.RowEnd
public import ProverAsm.Layout.FillJob.Block.Arith.Cells

/-!
# `Arith`'s block closure: the nine sites

`Arith`'s sites (`sites`) through the generic kit (`Block.SiteSteps`): their cuts have the shared layout (`gC_cut`,
`cC_cut`, `iC_cut`, `rC_cut`, `loC_cut`), site `s`'s index at its cuts is `idxS s` (`arithIx`). The edge from site
`s`'s value sets it and, from site 5 on, the next site's index, a row field (`nlOf`); site `s + 1`'s row facts follow
(`next_tf`). From the second cell's load the edge sets its limbs (`next_tf0`).

- `celB_step`: from the second cell's load to site 1's start;
- `gC_next`, `rC_next`, `loC_next`: from site `s ≤ 8`'s value to site `s + 1`'s start (`gpow`'s length tested `≤`
  from `gpow[x]`'s load at sites 1 to 7, else `>`);
- `cC_step`, `iC_step`: from `TABLES` built, and after `OnceLock::initialize`, at each site;
- `gC9_step`, `rC9_step`, `loC9_step`: from site 9's value, the row's fifteen values stored, to the end or the next
  row's head (`Block.row_end`).
-/

namespace ProverAsm.Layout.FillJob.Block.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Contract.Layout.GPowInit (GPowInitSpec gPowInitializeLabel)
open ProverAsm.Bus.X64.LayoutTables (ClmulSpec)
open ProverAsm.Model.Witness.Tables (runRows arithRow ternaryOperands FillCtx)

@[expose] public section

/-- Sites 6 to 9's indices' offsets in the row: `ra`, `rb`, `rc`, `bytecode_read`. -/
def rowOff : Nat → Nat
  | 6 => 8
  | 7 => 12
  | 8 => 16
  | _ => 20

/-- Site `n`'s index as the walks test it before its `gpow[x]` load: `idxS n` to site 5, else the row's field. -/
def nxOf (n : Nat) : Sym := if 6 ≤ n then .load 6 (rowOff n) 4 else idxS n

/-- What an edge from site `s`'s value `v` sets: the value; from site 5 on, the next site's index (ghost 38). -/
def nlOf (s : Nat) (v : Sym) : List (Nat × Sym) :=
  (valG s, v) :: (if 6 ≤ s + 1 then [(38, .load 6 (rowOff (s + 1)) 4)] else [])

/-- What such an edge keeps of `TF`'s ghosts. -/
def kpOf (s : Nat) : List Nat := tfKeep.filter fun x => x != valG s && (x != 38 || decide (s + 1 < 6))

/-- What the edge from the second cell's load sets: the cell's limbs. -/
def nl0 : List (Nat × Sym) := [(73, .load 7 0 8), (74, .load 7 8 8), (75, .load 7 16 8)]

/-- What it keeps of `TF`'s ghosts. -/
def kp0 : List Nat := [23, 38, 55, 56, 57, 58, 70, 71, 72, 90]

theorem valG_mem {s : Nat} (h1 : 1 ≤ s) (h8 : s ≤ 8) : valG s ∈ tfKeep := by
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem tfKeep_45 : ∀ x ∈ tfKeep, x ≠ 44 ∧ x ≠ 45 := by decide

/-- A leaf's frame check, for either table. -/
theorem frameOk_eq (isXor : Bool) : (shape isXor).frameOk = frameOk1 := by
  cases isXor <;> rfl

/-! ## The sites' cuts -/

theorem gC_cut (isXor : Bool) (s : Nat) : GCut (shape isXor) (gC s) (idxS s) :=
  ⟨by cases isXor <;> rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cC_cut (isXor : Bool) (s : Nat) : CCut (shape isXor) (cC s) (idxS s) :=
  ⟨by cases isXor <;> rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem iC_cut (isXor : Bool) (s : Nat) : ICut (shape isXor) (iC s) :=
  ⟨by cases isXor <;> rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rC_cut (isXor : Bool) (s : Nat) : ICut (shape isXor) (rC s) :=
  ⟨by cases isXor <;> rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem loC_cut (isXor : Bool) (s : Nat) : LoCut (shape isXor) (loC s) :=
  ⟨by cases isXor <;> rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem loop_cut (isXor : Bool) : LoopCut (shape isXor) loopC :=
  ⟨by cases isXor <;> decide, rfl, rfl, rfl, rfl, rfl⟩

/-- **`arithRow`**, the `Op`'s operands as projections. -/
theorem arithRow_eq (ctx : FillCtx) (r : ProverAsm.Model.Witness.Tables.Xrow) :
    arithRow ctx r = #[ctx.gAt r.pc, ctx.gAt r.fp, ctx.gAt (ternaryOperands (ctx.prog.getD r.pc default)).1,
      ctx.gAt (ternaryOperands (ctx.prog.getD r.pc default)).2.1,
      ctx.gAt (ternaryOperands (ctx.prog.getD r.pc default)).2.2,
      (ctx.limbs (ProverAsm.Model.Witness.Tables.addU32 r.fp (ternaryOperands (ctx.prog.getD r.pc default)).1)).getD 0 0,
      (ctx.limbs (ProverAsm.Model.Witness.Tables.addU32 r.fp (ternaryOperands (ctx.prog.getD r.pc default)).1)).getD 1 0,
      (ctx.limbs (ProverAsm.Model.Witness.Tables.addU32 r.fp (ternaryOperands (ctx.prog.getD r.pc default)).1)).getD 2 0,
      (ctx.limbs (ProverAsm.Model.Witness.Tables.addU32 r.fp
        (ternaryOperands (ctx.prog.getD r.pc default)).2.1)).getD 0 0,
      (ctx.limbs (ProverAsm.Model.Witness.Tables.addU32 r.fp
        (ternaryOperands (ctx.prog.getD r.pc default)).2.1)).getD 1 0,
      (ctx.limbs (ProverAsm.Model.Witness.Tables.addU32 r.fp
        (ternaryOperands (ctx.prog.getD r.pc default)).2.1)).getD 2 0,
      ctx.gAt r.ra, ctx.gAt r.rb, ctx.gAt r.rc, ctx.gAt r.bytecodeRead] := by
  unfold arithRow
  generalize ternaryOperands (ctx.prog.getD r.pc default) = p
  obtain ⟨a, b, c⟩ := p
  rfl

section
variable [Kraken.Labels] {isXor : Bool} {B : Blk}

/-- **Every site's index is below `2^32`**: a field of the row, or an operand of its `Op`. -/
theorem tf_x_lt (hpre : B.Pre (shape isXor)) {j s : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (hT : TF isXor B j s g d) (n : Nat) : xOf isXor B j n < 2 ^ 32 := by
  obtain ⟨-, hra, hok, -⟩ := hT
  obtain ⟨-, -, -, -, ⟨pb, -, -, hops⟩, -⟩ := FillInv.ctxAt_reads hpre.2.1
  obtain ⟨ha, hb, hc⟩ := opOk_tern hok ⟨hok.1, hops _ hok.1⟩
  have hsr := hra.1
  unfold xOf
  split
  · exact Block.wordAt4_lt hsr.1
  · exact Block.wordAt4_lt hsr.2.1
  · exact Block.wordAt4_lt ha
  · exact Block.wordAt4_lt hb
  · exact Block.wordAt4_lt hc
  · exact Block.wordAt4_lt hsr.2.2.1
  · exact Block.wordAt4_lt hsr.2.2.2.1
  · exact Block.wordAt4_lt hsr.2.2.2.2.1
  · exact Block.wordAt4_lt hsr.2.2.2.2.2

/-- **Site `s`'s index at its cuts** (`idxS s`): `fp`, `a`, `b`, `c` at sites 2 to 5, else ghost 38. -/
theorem idxS_eval {j s : Nat} {g : Nat → BitVec 64} {d : MachineData} (E : Env) (hs : 1 ≤ s)
    (hT : TF isXor B j s g d) (hE : E.vars = g) : (idxS s).eval E = BitVec.ofNat 64 (xOf isXor B j s) := by
  obtain ⟨-, -, -, g55, g56, g57, g58, -, -, -, -, -, -, -, g38⟩ := hT
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ 6 ≤ s) with rfl | rfl | rfl | rfl | rfl | h6
  · show E.vars 38 = _
    rw [hE]
    exact g38 (.inl rfl)
  · show E.vars 55 = _
    rw [hE]
    exact g55
  · show E.vars 56 = _
    rw [hE]
    exact g56
  · show E.vars 57 = _
    rw [hE]
    exact g57
  · show E.vars 58 = _
    rw [hE]
    exact g58
  · obtain ⟨n, rfl⟩ : ∃ n, s = n + 6 := ⟨s - 6, by omega⟩
    show E.vars 38 = _
    rw [hE]
    exact g38 (.inr (by omega))

/-- **`Arith`'s sites' indices.** -/
def arithIx (isXor : Bool) : SiteIx (shape isXor) (sites isXor) where
  idx := idxS
  idx_eval := fun E hs hT hE => idxS_eval E hs hT hE
  row90 := fun hT => hT.1
  x_lt := fun hpre hT n => tf_x_lt hpre hT n

/-- **Site `s + 1`'s row facts** from site `s`'s (`1 ≤ s ≤ 8`), its value `v`, and from site 5 on the next index
the row's field. -/
theorem next_tf {s : Nat} (h1 : 1 ≤ s) (h8 : s ≤ 8) {v : Sym} {E : Env} {g : Nat → BitVec 64} {d : MachineData}
    {Q : Nat → Prop} :
    NextTF (sites isXor) B s (fun j => TF isXor B j s g d ∧ Q j ∧
      v.eval E = kWord ((B.a.ctx (.arith isXor)).gAt (xOf isXor B j s)) ∧
      (6 ≤ s + 1 → (Sym.load 6 (rowOff (s + 1)) 4).eval E = BitVec.ofNat 64 (xOf isXor B j (s + 1))))
      (kpOf s) (nlOf s v) E g d := by
  rintro j ⟨hT, -, hv, h38⟩ g' d' hk hn hrd
  obtain ⟨g90, hra, hok, g55, g56, g57, g58, g70, g71, g72, g73, g74, g75, hvals, -⟩ := hT
  have e : ∀ x ∈ tfKeep, x ≠ valG s → (x ≠ 38 ∨ s + 1 < 6) → g' x = g x := fun x hx h1 h2 =>
    hk x (List.mem_filter.mpr ⟨hx, by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨h1, h2⟩⟩)
  have e' : ∀ x ∈ tfKeep, x < 60 ∨ 67 < x → x ≠ 38 → g' x = g x := fun x hx h h' =>
    e x hx (by simp only [valG]; omega) (.inl h')
  refine ⟨by rw [e' 90 (by decide) (by omega) (by omega), e' 23 (by decide) (by omega) (by omega)]; exact g90,
    by rw [e' 23 (by decide) (by omega) (by omega)]; exact rowAt_agree hra hrd, hok,
    (e' 55 (by decide) (by omega) (by omega)).trans g55, (e' 56 (by decide) (by omega) (by omega)).trans g56,
    (e' 57 (by decide) (by omega) (by omega)).trans g57, (e' 58 (by decide) (by omega) (by omega)).trans g58,
    (e' 70 (by decide) (by omega) (by omega)).trans g70, (e' 71 (by decide) (by omega) (by omega)).trans g71,
    (e' 72 (by decide) (by omega) (by omega)).trans g72, (e' 73 (by decide) (by omega) (by omega)).trans g73,
    (e' 74 (by decide) (by omega) (by omega)).trans g74, (e' 75 (by decide) (by omega) (by omega)).trans g75,
    fun s' hs' hs1 => ?_, fun h => ?_⟩
  · rcases Nat.lt_or_ge s' s with hlt | hge
    · rw [e _ (valG_mem hs1 (by omega)) (by simp only [valG]; omega) (.inl (by simp only [valG]; omega))]
      exact hvals s' (by omega) hs1
    · obtain rfl : s' = s := by omega
      rw [hn (valG s', v) (List.mem_cons_self ..)]
      exact hv
  · have h6 : 6 ≤ s + 1 := by omega
    rw [hn (38, .load 6 (rowOff (s + 1)) 4) (by simp [nlOf, h6])]
    exact h38 h6

/-- **The row facts at the second cell's load**, its limbs loaded at `E`. -/
def CelBR (isXor : Bool) (B : Blk) (E : Env) (g : Nat → BitVec 64) (d : MachineData) (j : Nat) : Prop :=
  RowOp isXor B j g d ∧ g 57 = BitVec.ofNat 64 (ops isXor B j).2.1 ∧ g 58 = BitVec.ofNat 64 (ops isXor B j).2.2 ∧
    g 70 = kWord ((cellW B (cellA isXor B j)).limb 0) ∧ g 71 = kWord ((cellW B (cellA isXor B j)).limb 1) ∧
    g 72 = kWord ((cellW B (cellA isXor B j)).limb 2) ∧
    ∀ i : Fin 3, E.load 7 (8 * i.val) 8 = kWord ((cellW B (cellB isXor B j)).limb i)

/-- **Site 1's row facts** from the second cell's load. -/
theorem next_tf0 {E : Env} {g : Nat → BitVec 64} {d : MachineData} :
    NextTF (sites isXor) B 0 (CelBR isXor B E g d) kp0 nl0 E g d := by
  rintro j ⟨⟨-, hra, g90, hok, g38, g55, g56⟩, g57, g58, g70, g71, g72, hl⟩ g' d' hk hn hrd
  have e : ∀ x ∈ kp0, g' x = g x := hk
  exact ⟨by rw [e 90 (by decide), e 23 (by decide)]; exact g90, by rw [e 23 (by decide)]; exact rowAt_agree hra hrd,
    hok, (e 55 (by decide)).trans g55, (e 56 (by decide)).trans g56, (e 57 (by decide)).trans g57,
    (e 58 (by decide)).trans g58, (e 70 (by decide)).trans g70, (e 71 (by decide)).trans g71,
    (e 72 (by decide)).trans g72, (hn (73, .load 7 0 8) (by simp [nl0])).trans (hl 0),
    (hn (74, .load 7 8 8) (by simp [nl0])).trans (hl 1), (hn (75, .load 7 16 8) (by simp [nl0])).trans (hl 2),
    fun s' hs' h1 => absurd hs' (by omega), fun _ => (e 38 (by decide)).trans g38⟩

end

/-! ## The sites' steps -/

section
variable [Host] {k : Nat} {B : Blk} {isXor : Bool} {g : Nat → BitVec 64} {st : MachineState}

/-- **A row field** at a site's cut (row region 6): site `n`'s index, `6 ≤ n ≤ 9`. -/
theorem field_eval {c : Cut2} {l : List (Nat × Nat)} (hrs : c.rs = Block.baseRs (shape isXor).fs ++ (23, 24) :: l)
    {j : Nat} {g' : Nat → BitVec 64} {d : MachineData} (hra : RowAt isXor B j (g' 23) d) {n : Nat} (h6 : 6 ≤ n)
    (h9 : n ≤ 9) : (Sym.load 6 (rowOff n) 4).eval (c.envAt k g' d) = BitVec.ofNat 64 (xOf isXor B j n) := by
  have hsr := hra.1
  have w : ∀ {o v : Nat}, WordAt d.dmem (g' 23 + BitVec.ofNat 64 o) 4 v →
      (c.envAt k g' d).load 6 o 4 = BitVec.ofNat 64 v := fun h =>
    ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (by rw [base6 hrs]; exact h)
  rcases (by omega : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9) with rfl | rfl | rfl | rfl
  · exact w hsr.2.2.1
  · exact w hsr.2.2.2.1
  · exact w hsr.2.2.2.2.1
  · exact w hsr.2.2.2.2.2

/-- **Site `n`'s index as the walks test it**, `2 ≤ n ≤ 9`, at a site's cut. -/
theorem nxOf_eval (hpre : B.Pre (shape isXor)) {c : Cut2} {l : List (Nat × Nat)}
    (hrs : c.rs = Block.baseRs (shape isXor).fs ++ (23, 24) :: l) {j s : Nat} {d : MachineData}
    (hT : TF isXor B j s g d) {n : Nat} (h2 : 2 ≤ n) (h9 : n ≤ 9) :
    (nxOf n).eval (c.envAt k g d) = BitVec.ofNat 64 (xOf isXor B j n) ∧ xOf isXor B j n < 2 ^ 64 := by
  refine ⟨?_, by have := tf_x_lt hpre hT n; omega⟩
  obtain ⟨-, hra, -, g55, g56, g57, g58, -⟩ := hT
  rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | rfl | rfl | h6
  · exact g55
  · exact g56
  · exact g57
  · exact g58
  · simp only [nxOf, h6, ↓reduceIte]
    exact field_eval hrs hra h6 h9

/-- **From the second cell's load**: site 1's start. -/
theorem celB_step (hp : Placed code k) (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S) {Sc : Nat}
    (hgi : GPowInitSpec B.rt Sc) (hSc : Sc + 8 ≤ B.S)
    (hA : At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) celB
      (AtCelB isXor B) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      SiteIn (shape isXor) (sites isXor) B k 1 (gC 1) (cC 1) (iC 1) g st') st := by
  obtain ⟨hgh, hcom, j, hro, e57, e58, hcB, e70, e71, e72⟩ := hA.p
  have hc : (shape isXor).IsCut celB = true := by cases isXor <;> decide
  obtain ⟨gb, -, hl48, -⟩ := gpow_cut hpre hS8 hc hA hgh.2.2.1
  exact gA_step (arithIx isXor) hp hpre hS8 hgi hSc hc rfl rfl (gC_cut isXor 1) (cC_cut isXor 1) (iC_cut isXor 1)
    (s := 0) wCelB wCelB_edges (by rw [frameOk_eq]; exact wCelB_frame) wI_rsp.1 (by decide +kernel)
    (by
      show (svIs σCelB_0 nl0 && svIs σCelB_1 (nl0 ++ tIs) &&
        svIs σCelB_2 (nl0 ++ gIs (.var 38) (.load 3 48 8) false)) = true
      decide +kernel) hA (R := CelBR isXor B (celB.envAt k g st.data) g st.data)
    ⟨hgh, hcom, j, hro.1, hro, e57, e58, e70, e71, e72, fun i => cellIn_limb hpre hS8 hc hA hcB (r := 7) rfl i⟩
    (fun _ _ => hl48)
    (fun j' hR => ⟨hR.1.2.2.2.2.1, by have := Block.wordAt4_lt hR.1.2.1.1.1; show (row isXor B j').pc < 2 ^ 64; omega⟩)
    next_tf0

/-- **From a cut with site `s`'s value `v`, `gpow`'s length `L` tested `≤`** (`1 ≤ s ≤ 8`): site `s + 1`'s start. -/
theorem vA_step (hp : Placed code k) (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S) {Sc : Nat}
    (hgi : GPowInitSpec B.rt Sc) (hSc : Sc + 8 ≤ B.S) {s : Nat} (h1 : 1 ≤ s) (h8 : s ≤ 8) {A : Cut2}
    (hc : (shape isXor).IsCut A = true) (hborn : A.born = []) (hret : A.ret = (iC (s + 1)).i)
    {l : List (Nat × Nat)} (hrs : A.rs = Block.baseRs (shape isXor).fs ++ (23, 24) :: l) {ph : Nat} {v L : Sym}
    {jt : List (Nat × Nat)} {cs : List Nat} {S0 S1 S2 : SState} {σ0 σ1 σ2 : List (Nat × Sym)}
    (hw : run code jt cs A.i A.S = some
      [⟨[(onceS, true), (leS L (nxOf (s + 1)), true)], S0, .call gPowInitializeLabel (iC (s + 1)).i⟩,
        ⟨[(onceS, false), (leS L (nxOf (s + 1)), true)], S1, .at (cC (s + 1)).i⟩,
        ⟨[(leS L (nxOf (s + 1)), false)], S2, .at (gC (s + 1)).i⟩])
    (he : (callOk2 σ0 [] [] A (iC (s + 1)) 7 S0 dirtyAll [(5, 0, 56)] [] && edgeOk2 σ1 A (cC (s + 1)) 7 S1 dirtyAll &&
      edgeOk2 σ2 A (gC (s + 1)) 7 S2 dirtyAll) = true)
    (hf : (frameOk1 true S0 && frameOk1 true S1 && frameOk1 true S2) = true) (hrsp : S0.reg .rsp = some (.ptr 0 0))
    (hk : (svKeep σ0 (rowKeep ++ kpOf s) && svKeep σ1 (rowKeep ++ kpOf s) && svKeep σ2 (rowKeep ++ kpOf s)) = true)
    (his : (svIs σ0 (nlOf s v) && svIs σ1 (nlOf s v ++ tIs) &&
      svIs σ2 (nlOf s v ++ gIs (nxOf (s + 1)) L (s + 1 == 9))) = true)
    (hA : At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A
      (AtSite (shape isXor) (sites isXor) B s ph) g st)
    (hv : ∀ j, Gh (shape isXor) B g → Com (shape isXor) B st.data → TF isXor B j s g st.data →
      PhaseF B (xOf isXor B j s) (s == 9) ph g st.data →
      v.eval (A.envAt k g st.data) = kWord ((B.a.ctx (.arith isXor)).gAt (xOf isXor B j s)) ∧
        L.eval (A.envAt k g st.data) = BitVec.ofNat 64 B.a.gpow.size) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      SiteIn (shape isXor) (sites isXor) B k (s + 1) (gC (s + 1)) (cC (s + 1)) (iC (s + 1)) g st') st := by
  obtain ⟨hgh, hcom, j, hrow, hT, hph⟩ := hA.p
  have hv' := hv j hgh hcom hT hph
  exact gA_step (arithIx isXor) hp hpre hS8 hgi hSc hc hborn hret (gC_cut isXor (s + 1)) (cC_cut isXor (s + 1))
    (iC_cut isXor (s + 1)) hw he (by rw [frameOk_eq]; exact hf) hrsp hk his hA
    (R := fun j => TF isXor B j s g st.data ∧ PhaseF B (xOf isXor B j s) (s == 9) ph g st.data ∧
      v.eval (A.envAt k g st.data) = kWord ((B.a.ctx (.arith isXor)).gAt (xOf isXor B j s)) ∧
      (6 ≤ s + 1 → (Sym.load 6 (rowOff (s + 1)) 4).eval (A.envAt k g st.data) =
        BitVec.ofNat 64 (xOf isXor B j (s + 1))))
    ⟨hgh, hcom, j, hrow, hT, hph, hv'.1, fun h6 => field_eval hrs hT.2.1 h6 (by omega)⟩
    (fun _ _ => hv'.2) (fun j hR => nxOf_eval hpre hrs hR.1 (by omega) (by omega)) (next_tf h1 h8)

/-- **From a cut with site `s`'s value `v`, `gpow`'s length `L` tested `>`** (`1 ≤ s ≤ 8`): site `s + 1`'s start. -/
theorem vB_step (hp : Placed code k) (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S) {Sc : Nat}
    (hgi : GPowInitSpec B.rt Sc) (hSc : Sc + 8 ≤ B.S) {s : Nat} (h1 : 1 ≤ s) (h8 : s ≤ 8) {A : Cut2}
    (hc : (shape isXor).IsCut A = true) (hret : A.ret = (iC (s + 1)).i)
    {l : List (Nat × Nat)} (hrs : A.rs = Block.baseRs (shape isXor).fs ++ (23, 24) :: l) {ph : Nat} {v L : Sym}
    {jt : List (Nat × Nat)} {cs : List Nat} {S0 S1 S2 : SState} {σ0 σ1 σ2 : List (Nat × Sym)}
    (hcall : (∀ j, PhaseF B (xOf isXor B j s) (s == 9) ph g st.data → Built st.data.dmem) ∨
      (A.born = [] ∧ S1.reg .rsp = some (.ptr 0 0)))
    (hw : run code jt cs A.i A.S = some
      [⟨[(gtS L (nxOf (s + 1)), true)], S0, .at (gC (s + 1)).i⟩,
        ⟨[(onceS, true), (gtS L (nxOf (s + 1)), false)], S1, .call gPowInitializeLabel (iC (s + 1)).i⟩,
        ⟨[(onceS, false), (gtS L (nxOf (s + 1)), false)], S2, .at (cC (s + 1)).i⟩])
    {p2 : Nat} (he : (edgeOk2 σ0 A (gC (s + 1)) 7 S0 dirtyAll &&
      callOk2 σ1 [] [] A (iC (s + 1)) 7 S1 dirtyAll [(5, 0, 56)] [] && edgeOk2 σ2 A (cC (s + 1)) p2 S2 dirtyAll) = true)
    (hp2 : 7 ≤ p2) (hf : (frameOk1 true S0 && frameOk1 true S1 && frameOk1 true S2) = true)
    (hk : (svKeep σ0 (rowKeep ++ kpOf s) && svKeep σ1 (rowKeep ++ kpOf s) && svKeep σ2 (rowKeep ++ kpOf s)) = true)
    (his : (svIs σ0 (nlOf s v ++ gIs (nxOf (s + 1)) L (s + 1 == 9)) && svIs σ1 (nlOf s v) &&
      svIs σ2 (nlOf s v)) = true)
    (hA : At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A
      (AtSite (shape isXor) (sites isXor) B s ph) g st)
    (hT2 : gOf σ2 (A.envAt k g st.data) 40 = (A.envAt k g st.data).load 5 8 8 ∧
      gOf σ2 (A.envAt k g st.data) 41 = (A.envAt k g st.data).load 5 32 8)
    (hv : ∀ j, Gh (shape isXor) B g → Com (shape isXor) B st.data → TF isXor B j s g st.data →
      PhaseF B (xOf isXor B j s) (s == 9) ph g st.data →
      v.eval (A.envAt k g st.data) = kWord ((B.a.ctx (.arith isXor)).gAt (xOf isXor B j s)) ∧
        L.eval (A.envAt k g st.data) = BitVec.ofNat 64 B.a.gpow.size) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      SiteIn (shape isXor) (sites isXor) B k (s + 1) (gC (s + 1)) (cC (s + 1)) (iC (s + 1)) g st') st := by
  obtain ⟨hgh, hcom, j, hrow, hT, hph⟩ := hA.p
  have hv' := hv j hgh hcom hT hph
  exact nB_step (arithIx isXor) hp hpre hS8 hgi hSc hc hret (gC_cut isXor (s + 1)) (cC_cut isXor (s + 1))
    (iC_cut isXor (s + 1))
    (R := fun j => TF isXor B j s g st.data ∧ PhaseF B (xOf isXor B j s) (s == 9) ph g st.data ∧
      v.eval (A.envAt k g st.data) = kWord ((B.a.ctx (.arith isXor)).gAt (xOf isXor B j s)) ∧
      (6 ≤ s + 1 → (Sym.load 6 (rowOff (s + 1)) 4).eval (A.envAt k g st.data) =
        BitVec.ofNat 64 (xOf isXor B j (s + 1))))
    (hcall.imp_left fun h j hR => h j hR.2.1) hw he hp2 (by rw [frameOk_eq]; exact hf) hk his hA
    ⟨hgh, hcom, j, hrow, hT, hph, hv'.1, fun h6 => field_eval hrs hT.2.1 h6 (by omega)⟩ hT2
    (fun _ _ => hv'.2) (fun j hR => nxOf_eval hpre hrs hR.1 (by omega) (by omega)) (next_tf h1 h8)

/-- **The value and `gpow`'s length at `gpow[x]`'s load**, site `s ≤ 8`. -/
theorem gC_vl (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S) {s : Nat} (h1 : 1 ≤ s) (h8 : s ≤ 8)
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (gC s) P g st)
    (j : Nat) (hgh : Gh (shape isXor) B g) (_ : Com (shape isXor) B st.data) (hT : TF isXor B j s g st.data)
    (hph : PhaseF B (xOf isXor B j s) (s == 9) 0 g st.data) :
    (Sym.load 7 0 8).eval ((gC s).envAt k g st.data) = kWord ((B.a.ctx (.arith isXor)).gAt (xOf isXor B j s)) ∧
      (Sym.var 43).eval ((gC s).envAt k g st.data) = BitVec.ofNat 64 B.a.gpow.size := by
  obtain ⟨gb, -, -, hlen, -⟩ := gpow_cut hpre hS8 (gC_cut isXor s).1 hA hgh.2.2.1
  refine ⟨gC_val (gC_cut isXor s) hA hph (idxS_eval _ h1 hT rfl), ?_⟩
  have h9 : (s == 9) = false := beq_false_of_ne (by omega)
  apply BitVec.eq_of_toNat_eq
  show (g 43).toNat = _
  rw [hph.2.1 h9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]

/-- **The value and `gpow`'s length after `clmul`.** -/
theorem rC_vl (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S) {s : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (rC s) P g st)
    (j : Nat) (hgh : Gh (shape isXor) B g) (_ : Com (shape isXor) B st.data) (_ : TF isXor B j s g st.data)
    (hph : PhaseF B (xOf isXor B j s) (s == 9) 3 g st.data) :
    (Block.redS (.var 44) (.var 45)).eval ((rC s).envAt k g st.data) =
        kWord ((B.a.ctx (.arith isXor)).gAt (xOf isXor B j s)) ∧
      (Sym.load 3 48 8).eval ((rC s).envAt k g st.data) = BitVec.ofNat 64 B.a.gpow.size := by
  obtain ⟨gb, -, hl48, -⟩ := gpow_cut hpre hS8 (rC_cut isXor s).1 hA hgh.2.2.1
  exact ⟨rC_val (sh := shape isXor) hph _ rfl rfl, hl48⟩

/-- **The value and `gpow`'s length at `TABLES[0][x]`'s load.** -/
theorem loC_vl (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S) {s : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (loC s) P g st)
    (j : Nat) (hgh : Gh (shape isXor) B g) (hcom : Com (shape isXor) B st.data) (_ : TF isXor B j s g st.data)
    (hph : PhaseF B (xOf isXor B j s) (s == 9) 4 g st.data) :
    (Sym.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8).eval ((loC s).envAt k g st.data) =
        kWord ((B.a.ctx (.arith isXor)).gAt (xOf isXor B j s)) ∧
      (Sym.load 3 48 8).eval ((loC s).envAt k g st.data) = BitVec.ofNat 64 B.a.gpow.size := by
  obtain ⟨gb, -, hl48, -⟩ := gpow_cut hpre hS8 (loC_cut isXor s).1 hA hgh.2.2.1
  exact ⟨loC_val hpre hS8 (loC_cut isXor s) hA hgh.2.2.2.2 hcom hph, hl48⟩

/-- The site's start, as the table's steps give it. -/
abbrev SiteInA (isXor : Bool) (B : Blk) (k s : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  SiteIn (shape isXor) (sites isXor) B k s (gC s) (cC s) (iC s) g st

/-- **From `gpow[x]`'s load at sites 1 to 8**: site `s + 1`'s start. -/
theorem gC_next (hp : Placed code k) (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S) {Sc : Nat}
    (hgi : GPowInitSpec B.rt Sc) (hSc : Sc + 8 ≤ B.S) {s : Nat} (h1 : 1 ≤ s) (h8 : s ≤ 8)
    (hA : At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (gC s)
      (AtSite (shape isXor) (sites isXor) B s 0) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ SiteInA isXor B k (s + 1) g st') st := by
  have hc := (gC_cut isXor s).1
  have hv := gC_vl hpre hS8 h1 h8 hA
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact vA_step hp hpre hS8 hgi hSc h1 h8 hc rfl rfl rfl wG1 wG1_edges wG1_frame wI_rsp.2.1
      (by decide +kernel) (by decide +kernel) hA hv
  · exact vA_step hp hpre hS8 hgi hSc h1 h8 hc rfl rfl rfl wG2 wG2_edges wG2_frame wI_rsp.2.2.1
      (by decide +kernel) (by decide +kernel) hA hv
  · exact vA_step hp hpre hS8 hgi hSc h1 h8 hc rfl rfl rfl wG3 wG3_edges wG3_frame wI_rsp.2.2.2.1
      (by decide +kernel) (by decide +kernel) hA hv
  · exact vA_step hp hpre hS8 hgi hSc h1 h8 hc rfl rfl rfl wG4 wG4_edges wG4_frame wI_rsp.2.2.2.2.1
      (by decide +kernel) (by decide +kernel) hA hv
  · exact vA_step hp hpre hS8 hgi hSc h1 h8 hc rfl rfl rfl wG5 wG5_edges wG5_frame wI_rsp.2.2.2.2.2.1
      (by decide +kernel) (by decide +kernel) hA hv
  · exact vA_step hp hpre hS8 hgi hSc h1 h8 hc rfl rfl rfl wG6 wG6_edges wG6_frame wI_rsp.2.2.2.2.2.2.1
      (by decide +kernel) (by decide +kernel) hA hv
  · exact vA_step hp hpre hS8 hgi hSc h1 h8 hc rfl rfl rfl wG7 wG7_edges wG7_frame wI_rsp.2.2.2.2.2.2.2.1
      (by decide +kernel) (by decide +kernel) hA hv
  · exact vB_step hp hpre hS8 hgi hSc h1 h8 hc rfl rfl (.inr ⟨rfl, wI_rsp.2.2.2.2.2.2.2.2⟩) wG8 wG8_edges le_rfl
      wG8_frame (by decide +kernel) (by decide +kernel) hA (tIs_of (by decide +kernel)) hv

/-- **From after `clmul` at sites 1 to 8**: site `s + 1`'s start. -/
theorem rC_next (hp : Placed code k) (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S) {Sc : Nat}
    (hgi : GPowInitSpec B.rt Sc) (hSc : Sc + 8 ≤ B.S) {s : Nat} (h1 : 1 ≤ s) (h8 : s ≤ 8)
    (hA : At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (rC s)
      (AtSite (shape isXor) (sites isXor) B s 3) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ SiteInA isXor B k (s + 1) g st') st := by
  have hc := (rC_cut isXor s).1
  have hv := rC_vl hpre hS8 hA
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact vB_step (ph := 3) hp hpre hS8 hgi hSc h1 h8 hc rfl rfl (.inl fun _ h => h.2.1) wR1 wR1_edges le_rfl wR1_frame
      (by decide +kernel) (by decide +kernel) hA (tIs_of (by decide +kernel)) hv
  · exact vB_step (ph := 3) hp hpre hS8 hgi hSc h1 h8 hc rfl rfl (.inl fun _ h => h.2.1) wR2 wR2_edges le_rfl wR2_frame
      (by decide +kernel) (by decide +kernel) hA (tIs_of (by decide +kernel)) hv
  · exact vB_step (ph := 3) hp hpre hS8 hgi hSc h1 h8 hc rfl rfl (.inl fun _ h => h.2.1) wR3 wR3_edges le_rfl wR3_frame
      (by decide +kernel) (by decide +kernel) hA (tIs_of (by decide +kernel)) hv
  · exact vB_step (ph := 3) hp hpre hS8 hgi hSc h1 h8 hc rfl rfl (.inl fun _ h => h.2.1) wR4 wR4_edges le_rfl wR4_frame
      (by decide +kernel) (by decide +kernel) hA (tIs_of (by decide +kernel)) hv
  · exact vB_step (ph := 3) hp hpre hS8 hgi hSc h1 h8 hc rfl rfl (.inl fun _ h => h.2.1) wR5 wR5_edges le_rfl wR5_frame
      (by decide +kernel) (by decide +kernel) hA (tIs_of (by decide +kernel)) hv
  · exact vB_step (ph := 3) hp hpre hS8 hgi hSc h1 h8 hc rfl rfl (.inl fun _ h => h.2.1) wR6 wR6_edges le_rfl wR6_frame
      (by decide +kernel) (by decide +kernel) hA (tIs_of (by decide +kernel)) hv
  · exact vB_step (ph := 3) hp hpre hS8 hgi hSc h1 h8 hc rfl rfl (.inl fun _ h => h.2.1) wR7 wR7_edges le_rfl wR7_frame
      (by decide +kernel) (by decide +kernel) hA (tIs_of (by decide +kernel)) hv
  · exact vB_step (ph := 3) hp hpre hS8 hgi hSc h1 h8 hc rfl rfl (.inl fun _ h => h.2.1) wR8 wR8_edges le_rfl wR8_frame
      (by decide +kernel) (by decide +kernel) hA (tIs_of (by decide +kernel)) hv

/-- **From `TABLES[0][x]`'s load at sites 1 to 8**: site `s + 1`'s start. -/
theorem loC_next (hp : Placed code k) (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S) {Sc : Nat}
    (hgi : GPowInitSpec B.rt Sc) (hSc : Sc + 8 ≤ B.S) {s : Nat} (h1 : 1 ≤ s) (h8 : s ≤ 8)
    (hA : At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (loC s)
      (AtSite (shape isXor) (sites isXor) B s 4) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ SiteInA isXor B k (s + 1) g st') st := by
  have hc := (loC_cut isXor s).1
  have hv := loC_vl hpre hS8 hA
  have hL := loC_cut isXor s
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact vB_step (ph := 4) hp hpre hS8 hgi hSc h1 h8 hc rfl rfl (.inl fun _ h => h.2.1) wLo1 wLo1_edges (by decide)
      wLo1_frame (by decide +kernel) (by decide +kernel) hA (tIs_lo hL hA (by decide +kernel) (by decide +kernel)) hv
  · exact vB_step (ph := 4) hp hpre hS8 hgi hSc h1 h8 hc rfl rfl (.inl fun _ h => h.2.1) wLo2 wLo2_edges (by decide)
      wLo2_frame (by decide +kernel) (by decide +kernel) hA (tIs_lo hL hA (by decide +kernel) (by decide +kernel)) hv
  · exact vB_step (ph := 4) hp hpre hS8 hgi hSc h1 h8 hc rfl rfl (.inl fun _ h => h.2.1) wLo3 wLo3_edges (by decide)
      wLo3_frame (by decide +kernel) (by decide +kernel) hA (tIs_lo hL hA (by decide +kernel) (by decide +kernel)) hv
  · exact vB_step (ph := 4) hp hpre hS8 hgi hSc h1 h8 hc rfl rfl (.inl fun _ h => h.2.1) wLo4 wLo4_edges (by decide)
      wLo4_frame (by decide +kernel) (by decide +kernel) hA (tIs_lo hL hA (by decide +kernel) (by decide +kernel)) hv
  · exact vB_step (ph := 4) hp hpre hS8 hgi hSc h1 h8 hc rfl rfl (.inl fun _ h => h.2.1) wLo5 wLo5_edges (by decide)
      wLo5_frame (by decide +kernel) (by decide +kernel) hA (tIs_lo hL hA (by decide +kernel) (by decide +kernel)) hv
  · exact vB_step (ph := 4) hp hpre hS8 hgi hSc h1 h8 hc rfl rfl (.inl fun _ h => h.2.1) wLo6 wLo6_edges (by decide)
      wLo6_frame (by decide +kernel) (by decide +kernel) hA (tIs_lo hL hA (by decide +kernel) (by decide +kernel)) hv
  · exact vB_step (ph := 4) hp hpre hS8 hgi hSc h1 h8 hc rfl rfl (.inl fun _ h => h.2.1) wLo7 wLo7_edges (by decide)
      wLo7_frame (by decide +kernel) (by decide +kernel) hA (tIs_lo hL hA (by decide +kernel) (by decide +kernel)) hv
  · exact vB_step (ph := 4) hp hpre hS8 hgi hSc h1 h8 hc rfl rfl (.inl fun _ h => h.2.1) wLo8 wLo8_edges (by decide)
      wLo8_frame (by decide +kernel) (by decide +kernel) hA (tIs_lo hL hA (by decide +kernel) (by decide +kernel)) hv

end

end

end ProverAsm.Layout.FillJob.Block.Arith
