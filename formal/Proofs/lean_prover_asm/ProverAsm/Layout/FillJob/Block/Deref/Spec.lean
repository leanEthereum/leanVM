module

public import ProverAsm.Layout.FillJob.Block.Deref.RowEnd
public import ProverAsm.Layout.FillJob.Block.Deref.Hd
public import ProverAsm.Heavy

/-!
# `DEREF`'s block closure's contract

`derefBlockSpec`: `DerefBlockSpec`, under `OnceLock::initialize`'s and `clmul`'s contracts with stacks of `Sg` and
`Sc` bytes below the block's `S`. The cuts as one table (`node`, `fact`): the start, a row's head, the row's and the
`Op`'s loads, the cells' pages and loads, then each site `s`'s five (`siteCut s p`, index `5 (s - 1) + p + 8`). From
each the run reaches the end, a stop, or a cut of smaller measure (`μ`): the start above every row; at a row's cuts
`60` per row left less the cut's place in the row (`pos`). `Cfg.spec2` from the start (`hd_at`).
-/

namespace ProverAsm.Layout.FillJob.Block.Deref

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Contract.Layout.GPowInit (GPowInitSpec)
open ProverAsm.Bus.X64.LayoutTables (ClmulSpec)
open ProverAsm.Model.Witness.Tables (runRows)

@[expose] public section

/-- Site `s`'s cut of phase `p`: `gpow[x]`'s load, `TABLES` built, after `OnceLock::initialize`, after `clmul`,
`TABLES[0][x]`'s load. -/
def siteCut (s : Nat) : Nat → Cut2
  | 0 => gC s
  | 1 => cC s
  | 2 => iC s
  | 3 => rC s
  | _ => loC s

/-- The cuts. -/
def node : Nat → Cut2
  | 0 => hd
  | 1 => loopC
  | 2 => rowC
  | 3 => opC
  | 4 => pgA
  | 5 => pgB
  | 6 => celA
  | 7 => celB
  | n + 8 => siteCut (n / 5 + 1) (n % 5)

/-- A phase's place in its site: `OnceLock::initialize`'s return, then `gpow[x]`'s load or `TABLES` built, then
the value. -/
def phPos : Nat → Nat
  | 2 => 0
  | 0 => 1
  | 1 => 1
  | _ => 2

/-- A cut's place in its row. -/
def pos : Nat → Nat
  | n + 8 => 7 + 6 * (n / 5) + phPos (n % 5)
  | n => n - 1

theorem phPos_le (p : Nat) : phPos p ≤ 2 := by
  unfold phPos
  split <;> omega

theorem pos_lt (n : Nat) : n < 8 → pos n = n - 1 := by
  intro h
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem node_ix {s p : Nat} (hs : 1 ≤ s) (hp : p < 5) : node (5 * (s - 1) + p + 8) = siteCut s p := by
  show siteCut ((5 * (s - 1) + p) / 5 + 1) ((5 * (s - 1) + p) % 5) = _
  rw [show (5 * (s - 1) + p) / 5 + 1 = s by omega, show (5 * (s - 1) + p) % 5 = p by omega]

theorem pos_ix {s p : Nat} (hp : p < 5) :
    pos (5 * (s - 1) + p + 8) = 7 + 6 * (s - 1) + phPos p := by
  show 7 + 6 * ((5 * (s - 1) + p) / 5) + phPos ((5 * (s - 1) + p) % 5) = _
  rw [show (5 * (s - 1) + p) / 5 = s - 1 by omega, show (5 * (s - 1) + p) % 5 = p by omega]

section
variable [Kraken.Labels] (B : Blk)

/-- The cuts' facts. -/
def fact : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => AtHd B
  | 1 => AtLoop shape B
  | 2 => AtRow B
  | 3 => AtOp B
  | 4 => AtPgA B
  | 5 => AtPgB B
  | 6 => AtCelA B
  | 7 => AtCelB B
  | n + 8 => if n / 5 < 9 then AtSite shape sites B (n / 5 + 1) (n % 5) else fun _ _ => False

/-- The measure: the start above every row; `60` per row left less the cut's place in its row. -/
def μ (n : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  if n = 0 then 3000 else (B.cnt shape - (g 26).toNat) * 60 - pos n

variable {B}

theorem fact_ix {s p : Nat} (hs : 1 ≤ s) (hs9 : s ≤ 9) (hp : p < 5) :
    fact B (5 * (s - 1) + p + 8) = AtSite shape sites B s p := by
  show (if (5 * (s - 1) + p) / 5 < 9 then AtSite shape sites B ((5 * (s - 1) + p) / 5 + 1) ((5 * (s - 1) + p) % 5)
    else fun _ _ => False) = _
  simp only [show ((5 * (s - 1) + p) / 5 < 9) = True from eq_true (by omega), ite_true]
  rw [show (5 * (s - 1) + p) / 5 + 1 = s by omega, show (5 * (s - 1) + p) % 5 = p by omega]

/-- **A row's cut is at a row of the block.** -/
theorem fact_lt {n : Nat} {g : Nat → BitVec 64} {d : MachineData} (hn : n ≠ 0) (h : fact B n g d) :
    (g 26).toNat < B.cnt shape := by
  match n, hn, h with
  | 1, _, ⟨_, _, j, hr⟩ => exact hr.1 ▸ hr.2.1
  | 2, _, ⟨_, _, j, hr, _⟩ => exact hr.1 ▸ hr.2.1
  | 3, _, ⟨_, _, j, hr, _⟩ => exact hr.1 ▸ hr.2.1
  | 4, _, ⟨_, _, j, hr, _⟩ => exact hr.1.1 ▸ hr.1.2.1
  | 5, _, ⟨_, _, j, hr, _⟩ => exact hr.1.1 ▸ hr.1.2.1
  | 6, _, ⟨_, _, j, hr, _⟩ => exact hr.1.1 ▸ hr.1.2.1
  | 7, _, ⟨_, _, j, hr, _⟩ => exact hr.1.1 ▸ hr.1.2.1
  | n + 8, _, h =>
    simp only [fact] at h
    split at h
    · obtain ⟨_, _, j, hr, _⟩ := h
      exact hr.1 ▸ hr.2.1
    · exact h.elim

/-- The cut `n` is the table's: index below `53`. -/
theorem fact_n {n : Nat} {g : Nat → BitVec 64} {d : MachineData} (h : fact B n g d) : n < 53 := by
  match n, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => omega
  | n + 8, h =>
    simp only [fact] at h
    split at h
    · omega
    · exact h.elim

end

section
variable [Host] {B : Blk} {k : Nat} {n : Nat} {g : Nat → BitVec 64} {st st' : MachineState}

/-- At cut `n` of the table. -/
abbrev AtN (B : Blk) (k n : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (node n) (fact B n) g st

/-- What a step reaches from cut `n` with ghosts `g` at `st`. -/
abbrev Next (B : Blk) (k n : Nat) (g : Nat → BitVec 64) (st : MachineState) (st' : MachineState) : Prop :=
  Done shape B k ProverAsm.Contract.Layout.FillPieces.derefTl st' ∨
    ∃ n' g', AtN B k n' g' st' ∧ μ B n' g' st'.data < μ B n g st.data

/-- **A step within a row**: to a later cut of the same row. -/
theorem adv {n' : Nat} {g' : Nat → BitVec 64} (hn : n ≠ 0) (hn' : n' ≠ 0) (hpos : pos n < pos n')
    (hp59 : pos n' ≤ 59) (hlt : (g 26).toNat < B.cnt shape) (h26 : g' 26 = g 26) (h : AtN B k n' g' st') :
    Next B k n g st st' :=
  .inr ⟨n', g', h, by simp only [μ, hn, hn', ite_false, h26]; omega⟩

/-- **A step within a row to one of the cuts before the sites.** -/
theorem adv_lt {n' : Nat} {g' : Nat → BitVec 64} (hn : n ≠ 0) (hn' : n' ≠ 0) (h8 : n' < 8) (hpos : pos n < n' - 1)
    (hlt : (g 26).toNat < B.cnt shape) (h26 : g' 26 = g 26) (h : AtN B k n' g' st') : Next B k n g st st' :=
  adv hn hn' (by rw [pos_lt n' h8]; exact hpos) (by rw [pos_lt n' h8]; omega) hlt h26 h

/-- **A step within a row to site `s`'s cut of phase `p`.** -/
theorem adv_site {s p : Nat} {g' : Nat → BitVec 64} (hs : 1 ≤ s) (hs9 : s ≤ 9) (hp : p < 5) (hn : n ≠ 0)
    (hpos : pos n < 7 + 6 * (s - 1) + phPos p) (hlt : (g 26).toNat < B.cnt shape) (h26 : g' 26 = g 26)
    (h : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (siteCut s p)
      (AtSite shape sites B s p) g' st') :
    Next B k n g st st' :=
  adv (n' := 5 * (s - 1) + p + 8) hn (by omega) (by rw [pos_ix hp]; exact hpos)
    (by rw [pos_ix hp]; have := phPos_le p; omega) hlt h26 (by rw [AtN, node_ix hs hp, fact_ix hs hs9 hp]; exact h)

/-- **A step to site `s`'s start.** -/
theorem adv_in {s : Nat} (hs : 1 ≤ s) (hs9 : s ≤ 9) (hn : n ≠ 0) (hpos : pos n < 7 + 6 * (s - 1))
    (hlt : (g 26).toNat < B.cnt shape) (h : AtStop st' ∨ SiteIn shape sites B k s (gC s) (cC s) (iC s) g st') :
    Next B k n g st st' := by
  rcases h with h | ⟨g', h | h | h, h26⟩
  · exact .inl (.inr h)
  · exact adv_site (p := 0) hs hs9 (by decide) hn (by simp only [phPos]; omega) hlt h26 h
  · exact adv_site (p := 1) hs hs9 (by decide) hn (by simp only [phPos]; omega) hlt h26 h
  · exact adv_site (p := 2) hs hs9 (by decide) hn (by simp only [phPos]; omega) hlt h26 h

/-- **A step to the next row's head.** -/
theorem adv_row {g' : Nat → BitVec 64} (hn : n ≠ 0) (hp59 : pos n ≤ 59) (hlt : (g 26).toNat < B.cnt shape)
    (h26 : (g' 26).toNat = (g 26).toNat + 1) (h : AtN B k 1 g' st') : Next B k n g st st' := by
  refine .inr ⟨1, g', h, ?_⟩
  show (if (1 : Nat) = 0 then 3000 else (B.cnt shape - (g' 26).toNat) * 60 - pos 1) <
    (if n = 0 then 3000 else (B.cnt shape - (g 26).toNat) * 60 - pos n)
  simp only [Nat.one_ne_zero, hn, ite_false, h26]
  show (B.cnt shape - ((g 26).toNat + 1)) * 60 - 0 < (B.cnt shape - (g 26).toNat) * 60 - pos n
  omega

end

section
variable [Host] {k : Nat} {B : Blk}

/-- **From each cut**: the end, a stop, or a cut of smaller measure. -/
theorem deref_step (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {Sg Sc : Nat}
    (hgi : GPowInitSpec B.rt Sg) (hSg : Sg + 8 ≤ B.S) (hcl : ClmulSpec Sc) (hSc : Sc + 8 ≤ B.S) (n : Nat)
    (g : Nat → BitVec 64) (st : MachineState) (hA : AtN B k n g st) : Eventually (step1 Host.exe) (Next B k n g st) st := by
  have hn53 := fact_n hA.p
  match n, hn53, hA with
  | 0, _, hA =>
    refine (hd_step hp hpre hS8 hA).mono fun st' h => h.imp_right fun ⟨g', h'⟩ => ⟨1, g', h', ?_⟩
    have := fact_lt (n := 1) (by decide) h'.p
    have : B.cnt shape ≤ 32 := by unfold Blk.cnt; simp only [runRows]; omega
    simp only [μ, ite_true, show (1 = 0) = False from by decide, ite_false]
    omega
  | 1, _, hA =>
    exact (loop_step hp hpre hS8 hA).mono fun st' h => h.elim .inl fun ⟨_, h', h26⟩ =>
      adv_lt (n' := 2) (by decide) (by decide) (by decide) (by decide) (fact_lt (by decide) hA.p) h26 h'
  | 2, _, hA =>
    exact (row_step hp hpre hS8 hA).mono fun st' h => h.elim .inl fun ⟨_, h', h26⟩ =>
      adv_lt (n' := 3) (by decide) (by decide) (by decide) (by decide) (fact_lt (by decide) hA.p) h26 h'
  | 3, _, hA =>
    exact (op_step hp hpre hS8 hA).mono fun st' h => h.elim .inl fun ⟨_, h', h26⟩ => h'.elim
      (adv_lt (n' := 4) (by decide) (by decide) (by decide) (by decide) (fact_lt (by decide) hA.p) h26) fun h' =>
        h'.elim (adv_lt (n' := 5) (by decide) (by decide) (by decide) (by decide) (fact_lt (by decide) hA.p) h26)
          (adv_lt (n' := 6) (by decide) (by decide) (by decide) (by decide) (fact_lt (by decide) hA.p) h26)
  | 4, _, hA =>
    exact (pgA_step hp hpre hS8 hA).mono fun st' h => h.elim .inl fun ⟨_, h', h26⟩ => h'.elim
      (adv_lt (n' := 5) (by decide) (by decide) (by decide) (by decide) (fact_lt (by decide) hA.p) h26)
      (adv_lt (n' := 6) (by decide) (by decide) (by decide) (by decide) (fact_lt (by decide) hA.p) h26)
  | 5, _, hA =>
    exact (pgB_step hp hpre hS8 hA).mono fun st' h => h.elim .inl fun ⟨_, h', h26⟩ =>
      adv_lt (n' := 6) (by decide) (by decide) (by decide) (by decide) (fact_lt (by decide) hA.p) h26 h'
  | 6, _, hA =>
    exact (celA_step hp hpre hS8 hA).mono fun st' h => h.elim .inl fun ⟨_, h', h26⟩ =>
      adv_lt (n' := 7) (by decide) (by decide) (by decide) (by decide) (fact_lt (by decide) hA.p) h26 h'
  | 7, _, hA =>
    exact (celB_step hp hpre hS8 hgi hSg hA).mono fun st' h =>
      adv_in (s := 1) le_rfl (by decide) (by decide) (by decide) (fact_lt (by decide) hA.p) h
  | n + 8, hn, hA =>
    have hlt := fact_lt (by omega) hA.p
    have hn8 : n + 8 ≠ 0 := by omega
    have h9 : n / 5 < 9 := by omega
    have hA' : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False)
        (siteCut (n / 5 + 1) (n % 5)) (AtSite shape sites B (n / 5 + 1) (n % 5)) g st := by
      have h := hA
      simp only [AtN, node, fact, show (n / 5 < 9) = True from eq_true h9, ite_true] at h
      exact h
    have hpos : pos (n + 8) = 7 + 6 * (n / 5) + phPos (n % 5) := rfl
    generalize n / 5 = t at hA' hpos h9
    generalize hq : n % 5 = q at hA' hpos
    have hq5 : q < 5 := by omega
    match q, hq5, hA', hpos with
    | 0, _, hA', hpos =>
      rcases (by omega : t < 8 ∨ t = 8) with ht | rfl
      · exact (gC_next hp hpre hS8 hgi hSg (s := t + 1) (by omega) (by omega) hA').mono fun st' h =>
          adv_in (s := t + 1 + 1) (by omega) (by omega) hn8 (by simp only [hpos, phPos]; omega) hlt h
      · exact (gC9_step hp hpre hS8 hA').mono fun st' h => h.elim .inl fun ⟨_, h', h26⟩ =>
          adv_row hn8 (by simp only [hpos, phPos]; omega) hlt h26 h'
    | 1, _, hA', hpos =>
      exact (cC_step hp hpre hS8 hcl hSc (s := t + 1) (by omega) (by omega) hA').mono fun st' h =>
        h.elim (fun h => .inl (.inr h)) fun ⟨_, h', h26⟩ => h'.elim
          (fun h' => adv_site (p := 4) (by omega) (by omega) (by decide) hn8 (by simp only [hpos, phPos]; omega)
            hlt h26 h')
          fun h' => adv_site (p := 3) (by omega) (by omega) (by decide) hn8 (by simp only [hpos, phPos]; omega)
            hlt h26 h'
    | 2, _, hA', hpos =>
      exact (iC_step hp hpre hS8 (s := t + 1) (by omega) (by omega) hA').mono fun st' ⟨_, h', h26⟩ =>
        adv_site (p := 1) (by omega) (by omega) (by decide) hn8 (by simp only [hpos, phPos]; omega) hlt h26 h'
    | 3, _, hA', hpos =>
      rcases (by omega : t < 8 ∨ t = 8) with ht | rfl
      · exact (rC_next hp hpre hS8 hgi hSg (s := t + 1) (by omega) (by omega) hA').mono fun st' h =>
          adv_in (s := t + 1 + 1) (by omega) (by omega) hn8 (by simp only [hpos, phPos]; omega) hlt h
      · exact (rC9_step hp hpre hS8 hA').mono fun st' h => h.elim .inl fun ⟨_, h', h26⟩ =>
          adv_row hn8 (by simp only [hpos, phPos]; omega) hlt h26 h'
    | 4, _, hA', hpos =>
      rcases (by omega : t < 8 ∨ t = 8) with ht | rfl
      · exact (loC_next hp hpre hS8 hgi hSg (s := t + 1) (by omega) (by omega) hA').mono fun st' h =>
          adv_in (s := t + 1 + 1) (by omega) (by omega) hn8 (by simp only [hpos, phPos]; omega) hlt h
      · exact (loC9_step hp hpre hS8 hA').mono fun st' h => h.elim .inl fun ⟨_, h', h26⟩ =>
          adv_row hn8 (by simp only [hpos, phPos]; omega) hlt h26 h'

end

/-- **The facts at the start**, from the block's precondition. -/
theorem atHd_start [Kraken.Labels] {B : Blk} (hpre : B.Pre shape) : AtHd B (startG B.y B.m0) B.m0 := by
  obtain ⟨hrbx, -, hrax, h32, h40, h48, h96, -⟩ := hpre.1
  have w : ∀ {o v : Nat}, slotAt B.m0 o v →
      (BitVec.ofNat 64 (wordOf B.m0.dmem (rspOf B.m0 + BitVec.ofNat 64 o) 8)).toNat = v := fun h => by
    rw [h.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h.2 ▸ ProverAsm.Commit.X64.LeafHash.wordOf_lt _ _ (by decide))]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, hrax, w h32, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    show (reg B.m0 .rbx).toNat = _
    have hlt := (reg B.m0 .rbx).isLt
    rw [hrbx] at hlt
    rw [hrbx, BitVec.toNat_ofNat, Blk.start, Nat.mul_comm, Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; exact hlt)]
  · apply BitVec.eq_of_toNat_eq
    show (BitVec.ofNat 64 (wordOf B.m0.dmem (rspOf B.m0 + BitVec.ofNat 64 40) 8)).toNat = _
    rw [w h40, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (dvd_refl _), Blk.start, Nat.mul_comm]
  · show (BitVec.ofNat 64 (wordOf B.m0.dmem (rspOf B.m0 + BitVec.ofNat 64 48) 8)).toNat = _
    rw [w h48, Blk.start, Nat.mul_comm]

/-- **`DEREF`'s block closure's contract**, under `OnceLock::initialize`'s and `clmul`'s with stacks of `Sg` and `Sc`
bytes, each with its return address within the block's `S`. -/
theorem derefBlockSpec [Host] {rt : Runtime} {Sg Sc S : Nat} (hgi : GPowInitSpec rt Sg) (hcl : ClmulSpec Sc)
    (hSg : Sg + 8 ≤ S) (hSc : Sc + 8 ≤ S) : FillJobDeref.DerefBlockSpec rt S := by
  intro k hp T tbs off y a Fresh d0 σ lines t m hpre
  let B : Blk := ⟨rt, S, T, tbs, off, y, a, Fresh, d0, σ, lines, t, m⟩
  have hpre' : B.Pre shape := hpre
  have hS8 : 8 ≤ S := by omega
  exact Cfg.spec2 node (fun _ => fun _ _ => False) (fact B) (μ B)
    (fun n g st h => deref_step hp hpre' hS8 hgi hSg hcl hSc n g st h) (j := 0)
    (hd_at hpre hS8 (atHd_start hpre'))

#guard_axioms derefBlockSpec

end

end ProverAsm.Layout.FillJob.Block.Deref
