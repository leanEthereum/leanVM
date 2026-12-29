module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegD5
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegC4
import ProverAsm.Heavy

/-!
# `layout_of`, directives 416 to 584: the loop over the tables

`step416`: the state after the drops is the loop's head for table 0. `table_step`: one table. `tables_run`: the six
tables, the drop of the empty iterator and the free of the pairs.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Model.Layout
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.CountColumns (CountColumnsSpec)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks BlkAt Same Al8 bxF hbP hbQ Fw inRegions_one inRegions_nil
  inRegions_append inRegions_perm off_off Taus)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Fn.Off (OffTo)
open ProverAsm.Bus.X64.LayoutOf.Tail.Extend (ResCapTo)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The callees of the loop over the tables. -/
structure CalD [Host] (Stp : MachineState → Prop) (rt : Runtime) (Sc : Nat) : Prop where
  ext : ExtTo Stp rt Sc
  cc : CountColumnsSpec
  res : ResCapTo Stp rt Sc 40
  mal : MallocSpec rt Sc
  offs : OffTo Stp rt Sc 0
  dropP : DropPairsTo Stp rt Sc
  free : FreeSpec rt Sc

/-- The state after 584: `push`, `pull` and `count` are the model's. -/
def EndP (rows : Vector Nat 6) (lb lm : Nat) (g0 : Nat → BitVec 64) (hP hQ hC : List Blk) (g : Nat → BitVec 64)
    (d : DataMem) : Prop :=
  KD g0 g ∧ VgB 43 (accD rows lb lm 6).1 hP g d ∧ VgB 46 (accD rows lb lm 6).2.1 hQ g d ∧
    VgB 49 (accD rows lb lm 6).2.2 hC g d

def σ416 : List (Nat × Sym) := [(45, .lit 3), (48, .lit 3), (49, .lit 0), (50, .lit 8), (51, .lit 0), (94, .var 93),
  (95, .bin .add .W64 (.var 93) (.lit 288))]
def r416 := run code J [442] c416.i c416.S
theorem sh416 : shape r416 [([], .at 442)] = true := by decide +kernel
theorem ck416 : eCk [] σ416 c416 (c442 0) (leafS r416 0) limF = true := by decide +kernel
theorem rbS : ∀ t < 5, rebOk (s442 (t + 1)) [] bdA (c442 (t + 1)).regs.tail (wsI ++ [sp 608 (.var 50),
    sp 416 (.lit (16 * (t + 1)))]) = true := by decide +kernel

end

public section

variable {rows : Vector Nat 6} {lb lm n t : Nat} {q : BitVec 64} {g0 g g' : Nat → BitVec 64}
  {hP hQ hC hR bl : List Blk} {d d' : DataMem}

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k nb : Nat} {σ0 : RtState} {m0 : MachineData}
  {st st' : MachineState}

/-- **One table.** -/
theorem table_step (e : TailEnv Stp rt S Sc σ0 m0 k) (C : CalD Stp rt Sc) (hrows : Words6At m0.dmem (reg m0 .rcx) rows)
    (htau : Taus rows g0) (ht : t < 6)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] (c442 t) (fun _ ↦ tblB q hP hQ hC hR ++ bl)
      (TblP rows lb lm q t t g0 hP hQ hC hR) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ hP' hQ' hC' hR' g', AtO (lz rt S σ0 m0) k 9 [1] (endC t)
      (fun _ ↦ tblB q hP' hQ' hC' hR' ++ bl) (TblP rows lb lm q (t + 1) (t + 1) g0 hP' hQ' hC' hR') g' st1) ∨ Stp st1)
        st := by
  refine Eventually.bind (step442 e hrows C.ext htau ht hA) fun st1 h1 ↦ ?_
  rcases h1 with ⟨hP1, a, hR1, g1, h1⟩ | h1
  swap
  · exact .done _ (.inr h1)
  refine Eventually.bind (step481 e hrows C.ext htau ht h1) fun st2 h2 ↦ ?_
  rcases h2 with ⟨hQ1, g2, h2⟩ | h2
  swap
  · exact .done _ (.inr h2)
  refine Eventually.bind (step500 e ht h2) fun st3 ⟨g3, hg, h3⟩ ↦ ?_
  refine Eventually.bind (step503 e C.cc ht hg h3) fun st4 h4 ↦ ?_
  rcases h4 with ⟨g4, h4⟩ | h4
  swap
  · exact .done _ (.inr h4)
  refine Eventually.bind (step504 e C.res ht h4) fun st5 h5 ↦ ?_
  rcases h5 with ⟨hC1, g5, h5⟩ | h5
  swap
  · exact .done _ (.inr h5)
  refine Eventually.bind (step515 e ht h5) fun st6 ⟨h, c, b, g6, h6⟩ ↦ ?_
  have hn := (nT_bd ht).1
  exact (cols_run e hrows C.mal C.offs htau ht (nT t - 1) 0 h g6 st6 (by omega) h6).mono fun st7 h7 ↦
    h7.imp_left fun ⟨hC2, g7, h8⟩ ↦ ⟨_, _, hC2, _, g7, h8⟩

/-- The next table's head without the slice of the last one. -/
theorem next_head (e : TailEnv Stp rt S Sc σ0 m0 k) (ht : t < 5)
    (hA : AtO (lz rt S σ0 m0) k 9 [1] (endC t) (fun _ ↦ tblB q hP hQ hC hR ++ bl)
      (TblP rows lb lm q (t + 1) (t + 1) g0 hP hQ hC hR) g st) :
    ∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] (c442 (t + 1)) (fun _ ↦ tblB q hP hQ hC hR ++ bl)
      (TblP rows lb lm q (t + 1) (t + 1) g0 hP hQ hC hR) g' st := by
  rw [show endC t = s442 (t + 1) from ite_eq_right (by omega)] at hA
  obtain ⟨g', kg, kh, hB⟩ := e.toCs (cs := []) (ret := 481) hA rfl (fun _ h ↦ nomatch h) (by decide) (rbS t ht)
  refine ⟨g', weak (A := c442 (t + 1)) hB fun d hd ↦ hd.move (fun j hj ↦ ?_) fun _ _ ↦ rfl⟩
  have : ∀ j ∈ tblG, 40 ≤ j := by decide
  by_cases h : j < 90
  · exact kg j (this j hj) h
  · exact kh j (by omega)

/-- **All tables.** -/
theorem tables_loop (e : TailEnv Stp rt S Sc σ0 m0 k) (C : CalD Stp rt Sc) (hrows : Words6At m0.dmem (reg m0 .rcx) rows)
    (htau : Taus rows g0) : ∀ (x t : Nat) (hP hQ hC hR : List Blk) (g : Nat → BitVec 64) (st : MachineState),
        t + x = 5 →
      AtO (lz rt S σ0 m0) k (nbT []) [1] (c442 t) (fun _ ↦ tblB q hP hQ hC hR ++ bl)
        (TblP rows lb lm q t t g0 hP hQ hC hR) g st →
      Eventually (step1 Host.exe) (fun st1 ↦ (∃ hP' hQ' hC' hR' g', AtO (lz rt S σ0 m0) k 9 [1] s573
        (fun _ ↦ tblB q hP' hQ' hC' hR' ++ bl) (TblP rows lb lm q 6 6 g0 hP' hQ' hC' hR') g' st1) ∨ Stp st1) st := by
  intro x
  induction x with
  | zero =>
    intro t hP hQ hC hR g st hx hA
    obtain rfl : t = 5 := by omega
    exact table_step e C hrows htau (by decide) hA
  | succ x ih =>
    intro t hP hQ hC hR g st hx hA
    refine Eventually.bind (table_step e C hrows htau (by omega) hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨hP1, hQ1, hC1, hR1, g1, h1⟩ | h1
    · obtain ⟨g2, h2⟩ := next_head e (by omega) h1
      exact ih (t + 1) hP1 hQ1 hC1 hR1 g2 st1 (by omega) h2
    · exact .done _ (.inr h1)

/-- **573 to 584**: the iterator has no more pairs; the pairs' buffer is free. -/
theorem step573 (e : TailEnv Stp rt S Sc σ0 m0 k) (C : CalD Stp rt Sc)
    (hA : AtO (lz rt S σ0 m0) k 9 [1] s573 (fun _ ↦ tblB q hP hQ hC hR ++ bl) (TblP rows lb lm q 6 6 g0 hP hQ hC hR) g
      st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (lz rt S σ0 m0) k 9 [1] c584 (fun _ ↦ hP ++ hQ ++ hC ++ bl)
      (EndP rows lb lm g0 hP hQ hC) g' st1) ∨ Stp st1) st := by
  have hF := hA.facts
  obtain rfl : hR = [] := by
    have := hF.prs
    rwa [List.drop_eq_nil_of_le (Nat.le_of_eq prs_len)] at this
  have k1 := bAnd kM
  refine Eventually.bind (p := fun st1 ↦ (∃ came g', AtO (lz rt S σ0 m0) k 9 [1] c580
    (fun _ ↦ came ++ (tblB q hP hQ hC [] ++ bl)) (fun g d ↦ came = [] ∧ TblP rows lb lm q 6 6 g0 hP hQ hC [] g d) g'
      st1) ∨ Stp st1) ?_ fun st1 h1 ↦ ?_
  · refine At2.walk e.hp hA (cuts := []) (jt := J) (shape1 shM) ⟨rfl, trivial⟩ ⟨fun st1 hh ↦ ?_, trivial⟩
    obtain ⟨hm, hpc⟩ := holds_get hh
    refine AtO.callH (B := c580) (P' := fun came g d ↦ came = [] ∧ TblP rows lb lm q 6 6 g0 hP hQ hC [] g d) e.ok hA hm
      hpc C.dropP k1.1 k1.2 e.hS (gv := []) .rfl (fun a h ↦ (inRegions_nil h).elim) (fun _ _ _ _ hb ↦ nomatch hb) .nil
      (fun a ha ↦ (inRegions_nil ha).elim) (fun a ⟨_, h, _⟩ ↦ nomatch h) (fun _ _ _ ↦ ?_)
      fun σ came d2 H h1 hs _ d' hd' ↦ ⟨h1, ?_⟩
    · rw [show reg st1.data .rsi = _ from hm.regs .rsi _ (regs_get gM (q := (.rsi, .bin .mul .W64
        (.lit 12297829382473034411) (.bin .shr .W64 (.bin .sub .W64 (.var 95) (.var 94)) (.lit 4)))) (by simp))]
      show BinOp.apply .mul .W64 _ (BinOp.apply .shr .W64 (BinOp.apply .sub .W64 (g 95) (g 94)) _) = 0
      rw [hF.g95, hF.g94]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.sub_self]
      simp
    · rw [gC_nil]
      refine (H.box _ fun _ _ _ ↦ rfl).move (fun _ _ ↦ rfl) fun y hy ↦ ?_
      have hy' : InRegions (tblB q hP hQ hC [] ++ bl) y := inRegions_append.mpr (.inl hy)
      exact (hd' y (inRegions_append.mpr (.inr hy')) fun h ↦ (inRegions_nil h).elim).trans (hs y hy')
  rcases h1 with ⟨came, g1, hB⟩ | h1
  swap
  · exact .done _ (.inr h1)
  obtain ⟨rfl, hG⟩ := hB.facts
  have k2 := bAnd kNf
  have hpm : ([] ++ (tblB q hP hQ hC [] ++ bl)).Perm ([(q, 288)] ++ (hP ++ hQ ++ hC ++ bl)) :=
    List.perm_iff_count.mpr fun y ↦ by simp only [tblB, List.count_append, List.count_nil]; omega
  refine At2.walk e.hp hB (cuts := [584]) (jt := J) (shape1 shN) ⟨rfl, trivial⟩ ⟨fun st2 hh ↦ ?_, trivial⟩
  obtain ⟨hm, hpc⟩ := holds_get hh
  refine (AtO.callH (B := c584) (P' := fun came g d ↦ came = [] ∧ EndP rows lb lm g0 hP hQ hC g d) e.ok hB hm hpc
    (freeTo C.free q 288) k2.1 k2.2 e.hS hpm (fun a h ↦ (inRegions_nil h).elim) (fun _ _ _ _ hb ↦ nomatch hb) .nil
    (fun a ha ↦ (inRegions_nil ha).elim) (fun a ⟨_, h, _⟩ ↦ nomatch h) (fun _ _ _ ↦ ?_)
    fun σ came d2 H h1 hs _ d' hd' ↦ ⟨h1, ?_⟩).mono fun st3 h ↦ h.imp_left fun ⟨came, g', hD⟩ ↦ ?_
  · rw [show reg st2.data .rdi = _ from hm.regs .rdi _ (regs_get gN (q := (.rdi, .var 93)) (by simp))]
    exact hG.g93
  · rw [gC_nil]
    obtain ⟨-, w⟩ := H.box _ fun _ _ _ ↦ rfl
    have hd : ∀ {l : List Blk}, l ⊆ hP ++ hQ ++ hC → Agr l st2.data.dmem d' := fun {l} hl y ⟨x, hx, hy⟩ ↦ by
      have hy' : InRegions (hP ++ hQ ++ hC ++ bl) y := ⟨x, List.mem_append_left _ (hl hx), hy⟩
      exact (hd' y (inRegions_append.mpr (.inr hy')) fun h ↦ (inRegions_nil h).elim).trans (hs y hy')
    refine ⟨w.kd, w.push.move rfl rfl rfl (hd fun x hx ↦ ?_), w.pull.move rfl rfl rfl (hd fun x hx ↦ ?_),
      w.count.move rfl rfl rfl (hd fun x hx ↦ ?_)⟩
    · simp only [List.mem_append, hx, true_or]
    · simp only [List.mem_append, hx, true_or, or_true]
    · simp only [List.mem_append, hx, or_true]
  · obtain ⟨rfl, -⟩ := hD.facts
    exact ⟨g', weak hD fun _ h ↦ h.2⟩

/-- **416 to 442**: the loop starts with the framework's blocks. -/
theorem step416 (e : TailEnv Stp rt S Sc σ0 m0 k) {hp B : List Blk}
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] c416 (fun _ ↦ [(q, 288)] ++ hp ++ bxF g0)
      (PrsP (FwK rows lb lm g0) hp B q) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ ∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] (c442 0)
      (fun _ ↦ tblB q (hbP g0 ++ [(g0 44, 160)]) (hbQ g0 ++ [(g0 47, 160)]) [] hp ++ [(g0 42, 48)])
      (TblP rows lb lm q 0 0 g0 (hbP g0 ++ [(g0 44, 160)]) (hbQ g0 ++ [(g0 47, 160)]) [] hp) g' st1) st := by
  obtain ⟨-, σh, Hh⟩ := hA.p
  have hn : ∀ x ∈ bxF g0, x.1 ≠ 0 := fun x hx ↦
    (Hh.apart.2.2 _ (Hh.block (List.mem_append_right _ hx))).2.2.1
  refine At2.walk e.hp hA (cuts := [442]) (jt := J) (shape1 sh416) ⟨trivial, trivial⟩ ⟨fun st1 hh ↦ ?_, trivial⟩
  obtain ⟨hm, hpc⟩ := holds_get hh
  refine .done _ ⟨_, AtO.go (B := c442 0) (σs := σ416) e.ok hA hm hpc ck416 rfl (fun _ ↦ rfl) (List.perm_iff_count.mpr
    fun y ↦ by simp only [tblB, bxF, List.count_append, List.count_cons, List.count_nil]; omega) fun d hd ↦ ?_⟩
  obtain ⟨⟨kg, hw⟩, h2, h3, h4, h5, -⟩ := hd
  have hk : ∀ j ∈ [42, 43, 44, 46, 47, 70, 71, 72, 73, 74, 75, 93], gOf σ416 (c416.envAt k g st.data) j = g j :=
      fun j hj ↦ by
    have : ∀ j ∈ [42, 43, 44, 46, 47, 70, 71, 72, 73, 74, 75, 93], keepG σ416 [] [] j = true := by decide
    exact gOf_other (this j hj)
  have h0 : ∀ j ∈ [42, 43, 44, 46, 47, 70, 71, 72, 73, 74, 75], gOf σ416 (c416.envAt k g st.data) j = g0 j :=
      fun j hj ↦ by
    have : ∀ j ∈ [42, 43, 44, 46, 47, 70, 71, 72, 73, 74, 75], 40 ≤ j ∧ j < 90 := by decide
    refine (hk j ?_).trans (kg j (this j hj).1 (this j hj).2)
    have : ∀ j ∈ [42, 43, 44, 46, 47, 70, 71, 72, 73, 74, 75], j ∈ [42, 43, 44, 46, 47, 70, 71, 72, 73, 74, 75,
        93] := by
      decide
    exact this j hj
  have g94 : gOf σ416 (c416.envAt k g st.data) 94 = q := h5
  have vec : ∀ {j j' : Nat} {bs : List Block} {hb : List Blk}, (gOf σ416 (c416.envAt k g st.data) j).toNat = 4 →
      gOf σ416 (c416.envAt k g st.data) (j + 1) = g0 j' → (gOf σ416 (c416.envAt k g st.data)
          (j + 2)).toNat = bs.length →
      bs.length = 3 → g0 j' ≠ 0 → Al8 (g0 j') → ProverAsm.Bus.X64.LayoutOf.Body.BlksAt d (g0 j') bs hb →
      VgB j bs (hb ++ [(g0 j', 160)]) (gOf σ416 (c416.envAt k g st.data)) d := fun
          {j j' bs hb} a1 a2 a3 a4 a5 a6 a7 ↦ by
    refine ⟨by rw [a1]; decide, ?_, a3⟩
    rw [a1, a2]
    exact ⟨⟨by omega, by decide, a5, a6⟩, hb, rfl, blksAt_iff.mp a7⟩
  refine ⟨⟨h0 42 (by decide), fun j hj ↦ h0 (70 + j) ?_⟩, vec (j' := 44) ?_ (h0 44 (by decide)) rfl rfl (hn (g0 44, 160)
    (by simp [bxF])) hw.ap hw.push, vec (j' := 47) ?_ (h0 47 (by decide)) rfl rfl (hn (g0 47, 160) (by simp [bxF]))
      hw.aq hw.pull, ?_, ?_, ?_, ?_, ?_⟩
  · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [h0 43 (by decide)]
    exact hw.cp
  · rw [h0 46 (by decide)]
    exact hw.cq
  · have e0 : gOf σ416 (c416.envAt k g st.data) 49 = 0 := rfl
    have e1 : gOf σ416 (c416.envAt k g st.data) (49 + 1) = 8 := rfl
    unfold VgB
    rw [e0, e1]
    exact ⟨by decide, ⟨⟨Nat.le_refl 0, by decide, by decide, by decide⟩, [], rfl, rfl⟩, rfl⟩
  · rw [g94, ← h5]
    exact h3
  · rw [g94]
    exact (BitVec.add_zero q).symm
  · show BinOp.apply .add .W64 (g 93) (BitVec.ofNat 64 288) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h5]
  · exact (hk 93 (by decide)).trans h5

/-- **416 to 584.** -/
theorem tables_run (e : TailEnv Stp rt S Sc σ0 m0 k) (C : CalD Stp rt Sc) (hrows : Words6At m0.dmem (reg m0 .rcx) rows)
    (htau : Taus rows g0) {hp B : List Blk}
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] c416 (fun _ ↦ [(q, 288)] ++ hp ++ bxF g0)
      (PrsP (FwK rows lb lm g0) hp B q) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ hP hQ hC g', AtO (lz rt S σ0 m0) k 9 [1] c584
      (fun _ ↦ hP ++ hQ ++ hC ++ [(g0 42, 48)]) (EndP rows lb lm g0 hP hQ hC) g' st1) ∨ Stp st1) st := by
  refine Eventually.bind (step416 e hA) fun st1 ⟨g1, h1⟩ ↦ ?_
  refine Eventually.bind (tables_loop e C hrows htau 5 0 _ _ _ _ g1 st1 rfl h1) fun st2 h2 ↦ ?_
  rcases h2 with ⟨hP, hQ, hC, hR, g2, h2⟩ | h2
  · exact (step573 e C h2).mono fun st3 h3 ↦ h3.imp_left fun ⟨g3, h4⟩ ↦ ⟨hP, hQ, hC, g3, h4⟩
  · exact .done _ (.inr h2)

end

#guard_axioms tables_run

end ProverAsm.Bus.X64.LayoutOf.Tail
