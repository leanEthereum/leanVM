module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Borders
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.Borders
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.CutsC
import ProverAsm.Bus.X64.LayoutOf.Tail.Env
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1840 to 1848: the drop of the tree and the free of the columns' sizes
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks Same leafWord inRegions_one inRegions_nil inRegions_append off_off)
open ProverAsm.Bus.X64.LayoutOf.Fn

set_option linter.unusedSectionVars false
set_option Elab.async false

@[expose] public section

/-- After the drop of the tree. -/
def c1844 : Cut2 := mkT [] bdA 1844 1848 [] [(.r12, .var 90), (.rbx, .var 97), (.r13, .lit 210), (.r14, .lit 210)] []
  (wsS ++ [sp 744 (.var 94), sp 752 (.var 95)])

sym_walk w1840 := run code J [] c1840.i c1840.S
sym_walk w1844 := run code J [] c1844.i c1844.S

theorem ck1840 : kCk [] [] [] [] c1840 c1844 w1840.S0 limF [] = true := by decide +kernel
theorem rg1840 : w1840.S0.reg .rdi = some (.ptr 0 24) := by decide +kernel
theorem wd1840 : ([sp 16 (.var 96), sp 24 (.lit 1), sp 32 (.lit 108)] : List Write).all
    (wordOk [] [] c1840.toCut c1840.toCut w1840.S0) = true := by decide +kernel
theorem ck1844 : kCk [] [] [] [] c1844 c1848 w1844.S0 limF [] = true := by decide +kernel
theorem rg1844 : w1844.S0.reg .rdi = some (.var 90) := by decide +kernel

/-- Between the two calls. -/
def P1844 (P : (Nat → BitVec 64) → DataMem → Prop) (kap : List Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  P g d ∧ KapP kap g d ∧ TotP kap g ∧ PlP kap g d

end

public section

variable {bl : List Blk} {d d' : DataMem} {p : BitVec 64} {n : Nat} {xs kap : List Nat} {g : Nat → BitVec 64}

/-- Words in a block that keeps its bytes. -/
theorem arr8_agr (h : Arr8 d p xs) (hb : (p, n) ∈ bl) (hn : 8 * xs.length ≤ n) (hd : Agr bl d d') : Arr8 d' p xs :=
  fun i hi ↦ ProverAsm.Bus.X64.LayoutTables.UsizeAt.move (h i hi) fun j hj ↦ hd _ ⟨_, hb, by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_base (Nat.lt_of_lt_of_le (show 8 * i + j < 8 * xs.length by omega) hn)⟩

theorem kapP_agr (h : KapP kap g d) (hk : kap.length = 210) (hb : kapB g ∈ bl) (hd : Agr bl d d') : KapP kap g d' :=
  ⟨arr8_agr h.1 hb (by have := h.2.1; omega) hd, h.2⟩

theorem plP_agr (h : PlP kap g d) (hb : (g 97, 5040) ∈ bl) (hd : Agr bl d d') : PlP kap g d' := by
  refine ⟨h.1, fun c hc ↦ ?_⟩
  have hs : Same d d' (off (g 97) (24 * c)) (off (g 97) (24 * c)) 24 := fun i hi ↦ hd _ ⟨_, hb, by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_base (show 24 * c + i < 5040 by omega)⟩
  have hp := h.2 c hc
  generalize plOf kap c = o at hp ⊢
  cases o with
  | none => exact hs.usize (by decide) hp
  | some q => exact ⟨hs.usize (by decide) hp.1, (hs.shift (o := 8) (m := 8) (by decide)).usize (by decide) hp.2.1,
      (hs.shift (o := 16) (m := 8) (by decide)).usize (by decide) hp.2.2⟩

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The blocks of a state named by their ghosts again.** -/
theorem _root_.ProverAsm.Bus.X64.LayoutOf.Fn.AtO.named {z : Pm} {nb : Nat} {wr : List Nat} {A : Cut2} {L : List Blk}
    {bB : (Nat → BitVec 64) → List Blk} {P : (Nat → BitVec 64) → DataMem → Prop} {st : MachineState}
    (hA : AtO z k nb wr A (fun _ ↦ L) P g st) (h : L = bB g) : AtO z k nb wr A bB P g st := by
  subst h
  exact ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

/-- **1840 to 1848.** -/
theorem segJ (e : TailEnv Stp rt S Sc σ0 m0 k) (hdrop : DropMapTo Stp rt Sc) (hfree : FreeSpec rt Sc) :
    SegJ Stp rt S σ0 m0 k := by
  intro kap bl P hk hP g st hA
  have hA := hA.cst
  have hr : rsOk 912 (nbT []) c1840 = true := by decide +kernel
  have hb0 := hA.b0 hr
  have hr0 : (c1840.regions g)[0]? = some ((lz rt S σ0 m0).base, 920) := hA.reg0 hr
  refine Eventually.bind (p := fun st1 ↦ (∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] c1844
    (fun _ ↦ (g' 97, 5040) :: kapB g' :: bl) (P1844 P kap) g' st1) ∨ Stp st1) ?_ fun st1 h ↦
      h.elim (fun ⟨g1, hB⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  · refine At2.walk e.hp hA (cuts := []) (jt := J) w1840 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    obtain ⟨k1, k2⟩ := bAnd ck1840
    have rdi : reg st1.data .rdi = off (lz rt S σ0 m0).base 24 := reg_ptr hm 24 rg1840 hb0
    refine (AtO.callK (B := c1844) (P' := fun came g' d ↦
      came ++ (g 97, 5040) :: kapB g :: bl = (g' 97, 5040) :: kapB g' :: bl ∧ P1844 P kap g' d) e.ok hA hm hpc
      (hdrop (g 96) (lfG g) (kvOf kap)) k1 k2 e.hS (gv := treeBlocks (g 96) (lfG g))
      (rest := (g 97, 5040) :: kapB g :: bl) ?_ (fun a h ↦ (inRegions_nil h).elim) (fun hsp b hb ↦ ?_)
      (List.pairwise_singleton _ _) (fun a ha ↦ (inRegions_nil ha).elim)
      (fun a ⟨_, h, _⟩ ↦ nomatch h) (fun σ H hsp ↦ ?_)
      fun σ came d2 H hq hs _ d' hd' ↦ ?_).mono fun st2 h ↦ h.imp_left fun ⟨came, g', hB⟩ ↦ ?_
    · unfold B1840
      rw [← List.singleton_append (l := treeBlocks _ _ ++ _), ← List.append_assoc]
      exact (List.perm_append_comm.append_right _).trans (.of_eq (List.append_assoc _ _ _))
    · obtain rfl := List.mem_singleton.mp hb
      exact e.ob hsp (o := 24) (by decide) (by decide) (Nat.succ_pos 23) rdi
    · obtain ⟨-, -, -, hT, -⟩ := H.box _ fun _ _ _ ↦ rfl
      rw [rdi]
      refine ⟨leafWord (st := st) (v := .var 96) hm (List.all_eq_true.mp wd1840 _ (by simp [sp])) hr0, ?_, ?_, hT⟩
      · rw [off_off]
        exact leafWord (st := st) (v := .lit 1) hm (List.all_eq_true.mp wd1840 _ (by simp [sp])) hr0
      · rw [off_off]
        exact leafWord (st := st) (v := .lit 108) hm (List.all_eq_true.mp wd1840 _ (by simp [sp])) hr0
    · have hq : came = [] := hq
      subst hq
      obtain ⟨p1, p2, p3, -, p5⟩ := H.box _ fun _ _ _ ↦ rfl
      have hag : Agr ((g 97, 5040) :: kapB g :: bl) st1.data.dmem d' := fun a ha ↦
        (hd' a ha inRegions_nil).trans (hs a ha)
      exact ⟨rfl, hP g g _ d' (fun _ _ _ ↦ rfl) (hag.sub fun b hb ↦ .tail _ (.tail _ hb)) p1,
        kapP_agr p2 hk.1 (.tail _ (.head _)) hag, p3, plP_agr p5 (.head _) hag⟩
    · exact ⟨g', weak (hB.named hB.facts.1) fun _ h ↦ h.2⟩
  · have hB := hB.cst
    refine At2.walk e.hp hB (cuts := []) (jt := J) w1844 ⟨rfl, trivial⟩ ⟨fun st2 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    obtain ⟨k1, k2⟩ := bAnd ck1844
    have rdi : reg st2.data .rdi = g1 90 := hm.regs .rdi _ rg1844
    refine (AtO.callK (B := c1848) (P' := fun came g' d ↦
      came ++ (g1 97, 5040) :: bl = (g' 97, 5040) :: bl ∧ P1848 P kap g' d) e.ok hB hm hpc
      (freeTo hfree (g1 90) (8 * (g1 91).toNat)) k1 k2 e.hS (gv := [kapB g1])
      (rest := (g1 97, 5040) :: bl) (List.Perm.swap ..) (fun a h ↦ (inRegions_nil h).elim) (fun _ _ h ↦ nomatch h) .nil
      (fun a ha ↦ (inRegions_nil ha).elim) (fun a ⟨_, h, _⟩ ↦ nomatch h) (fun _ _ _ ↦ rdi)
      fun σ came d2 H hq hs _ d' hd' ↦ ?_).mono fun st3 h ↦ h.imp_left fun ⟨came, g', hC⟩ ↦
        ⟨g', weak (hC.named hC.facts.1) fun _ h ↦ h.2⟩
    have hq : came = [] := hq
    subst hq
    obtain ⟨p1, -, p3, p5⟩ := H.box _ fun _ _ _ ↦ rfl
    have hag : Agr ((g1 97, 5040) :: bl) st2.data.dmem d' := fun a ha ↦ (hd' a ha inRegions_nil).trans (hs a ha)
    exact ⟨rfl, hP g1 g1 _ d' (fun _ _ _ ↦ rfl) (hag.sub fun b hb ↦ .tail _ hb) p1, p3, plP_agr p5 (.head _) hag⟩

end

#guard_axioms segJ

end ProverAsm.Bus.X64.LayoutOf.Tail
