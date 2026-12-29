module

public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Loops
public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Cuts
public import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFlushesFlushes

/-!
# `drop_glue::<Flushes>` frees the pushes and the pulls

`flushesTo`: the contract, for two `Vec<Vec<Form>>` with no empty tuple, from the placement of the code and of
`drop_glue::<[Form]>`, and from `free`. The two parts are the same code: a loop over the tuples (`rows_loop`), then the
`free` of the buffer.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.FlushesDrop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.DyingNext (gOf_some gOf_cut)
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverX64V3Clmul.Verifier.LayoutFlushesFlushes

@[expose] public section

/-- The function. -/
def flushesLabel : Label := "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCs2L9M1WNSt1a_8verifier6layout7FlushesEBF_"

/-- The cuts' directives. -/
def cuts : List Nat := [21, 26, 30, 31, 36, 48, 53, 57, 58]

/-- The words of the argument at the entry. -/
def σw : List (Nat × Sym) := (List.range 6).map fun i ↦ (30 + i, .load 1 (8 * i) 8)

/-- The words of the argument. -/
def Wd (c1 : Nat) (p1 : BitVec 64) (n1 c2 : Nat) (p2 : BitVec 64) (n2 : Nat) (g : Nat → BitVec 64) : Prop :=
  (g 30).toNat = c1 ∧ g 31 = p1 ∧ (g 32).toNat = n1 ∧ (g 33).toNat = c2 ∧ g 34 = p2 ∧ (g 35).toNat = n2

sym_walk wE := run code (jumpTable code) cuts e1.i e1.S
sym_walk wM := run code (jumpTable code) cuts mid.i mid.S

theorem ckE0 : toOk 64 3 [] e1 (en 0) σw wE.S0 = true := by decide +kernel
theorem ckE1 : toOk 64 3 [] e1 (hd 0) ((40, .load 1 8 8) :: (41, .load 1 16 8) :: σw) wE.S1 = true := by
  decide +kernel
theorem ckM0 : toOk 64 3 [] mid (en 1) [] wM.S0 = true := by decide +kernel
theorem ckM1 : toOk 64 3 [] mid (hd 1) [(40, .var 34), (41, .var 35)] wM.S1 = true := by decide +kernel
theorem ckO : ∀ j < 2, toOk 64 3 [] (hd j) (op j) [] (hd j).S = true := by decide +kernel
theorem ckC : ∀ j < 2, rowCk code cuts 64 [] (op j) (af j) = true := by decide +kernel
theorem ckR : ∀ j < 2, roundCk code cuts 64 3 [] (af j) (fr j) (en j) (hd j) σrows (.var 42) (.var 43) = true := by
  decide +kernel
theorem ckN : optCk code cuts 64 3 [] (en 0) mid mid (.var 30) (.var 31) = true := by decide +kernel
theorem ckZ : endCk code cuts 64 3 [] (en 1) (.var 33) (.var 34) = true := by decide +kernel

end

public section

theorem wd_low {c1 n1 c2 n2 : Nat} {p1 p2 : BitVec 64} : Low (Wd c1 p1 n1 c2 p2 n2) := fun g g' h hw ↦ by
  unfold Wd at hw ⊢
  rw [h 30 (by decide), h 31 (by decide), h 32 (by decide), h 33 (by decide), h 34 (by decide), h 35 (by decide)]
  exact hw

variable [Host] {rt : Runtime} {S Sr k k2 : Nat}

/-- **`drop_glue::<Flushes>`** frees the blocks of the pushes and the pulls. -/
theorem flushesTo {Stp : MachineState → Prop} (hp : Placed code k)
    (hp2 : Placed ProverX64V3Clmul.Verifier.LayoutFormForm2.code k2) (hfree : FreeSpec rt Sr) (hSr : Sr + 144 ≤ S)
    (push pull : List (List FormRs)) (h1 h2 : List Blk) (hne : ∀ r ∈ push ++ pull, r.length ≠ 0) :
    CTo Stp rt S flushesLabel (fun m ↦ [(reg m .rdi, 48)]) (fun _ ↦ []) (h1 ++ h2)
      (fun _ m ↦ RowsE m.dmem (reg m .rdi) push h1 ∧ RowsE m.dmem (off (reg m .rdi) 24) pull h2)
      fun _ came _ ↦ came = [] := by
  intro σ m ⟨hc, ⟨c1, p1, ⟨u1, u2, u3⟩, ok1, f1, e1, hE1⟩, ⟨c2, p2, ⟨v1, v2, v3⟩, ok2, f2, e2, hE2⟩⟩
  subst e1 e2
  rw [show Kraken.label! flushesLabel = Host.addrOf k from hp.label (j := 0) rfl]
  obtain ⟨r0, C⟩ := CallOk.pm (objs := [(.rdi, 48)]) (F := 64) (wl := []) hc (by omega) fun _ h ↦ nomatch h
  have hob := CallOk.obj (F := 64) (r0 := r0) (wr := []) (wl := []) (objs := [(.rdi, 48)]) hc fun _ h ↦ nomatch h
  have hl2 : Loc (f2 ++ bufB p2 24 c2) [] fun d ↦ ArrAt RowE 24 d p2 pull f2 := loc_arr0 rowE_movable ok2.1
  have hl : Loc (f1 ++ bufB p1 24 c1 ++ (f2 ++ bufB p2 24 c2)) []
      fun d ↦ ArrAt RowE 24 d p1 push f1 ∧ ArrAt RowE 24 d p2 pull f2 := (loc_arr0 rowE_movable ok1.1).and hl2
  have hA := AtO.start (k := k) (syms := ["free"]) (ret := 0) (ro := [1]) (cs := []) (bd := [])
    (P := fun _ d ↦ True ∧ (ArrAt RowE 24 d p1 push f1 ∧ ArrAt RowE 24 d p2 pull f2)) C hob (by simp [runtimeSyms])
    (by simp [CstOk]) (by simp) (by show 8 ≤ 64; decide) fun d' hd ↦ ⟨trivial, hl _ _ (fun a ha _ ↦ hd a ha) ⟨hE1, hE2⟩⟩
  have hSr1 : Sr + 64 ≤ S := by omega
  have hSr2 : Sr + 80 + 64 ≤ S := hSr
  -- the pulls
  have fin : ∀ {g st}, AtO (Pm.mk rt S 64 σ m [] (f1 ++ bufB p1 24 c1 ++ (f2 ++ bufB p2 24 c2)) r0) k 3 [] (en 1)
      (fun _ ↦ bufB p2 24 c2) (fun g _ ↦ Wd c1 p1 push.length c2 p2 pull.length g ∧ True) g st →
      Eventually (step1 Host.exe) (fun st2 ↦ (st2.pc = retOf m ∧ rspOf st2.data = rspOf m + 8#64 ∧ ∃ σ2 came,
        Eff rt S σ σ2 (InRegions []) (f1 ++ bufB p1 24 c1 ++ (f2 ++ bufB p2 24 c2)) came m st2.data ∧ came = []) ∨
          Stp st2) st := fun {g st} hB ↦ by
    have hg := (AtO.fact hB).1
    exact (end_free (Q := fun _ ↦ True) hp C hfree (by show Sr ≤ S; omega) ckZ hB hg.2.2.2.1 hg.2.2.2.2.1).mono
      fun st2 ⟨a1, a2, σ2, E⟩ ↦ .inl ⟨a1, a2, σ2, [], E, rfl⟩
  have pulls : ∀ {g st}, AtO (Pm.mk rt S 64 σ m [] (f1 ++ bufB p1 24 c1 ++ (f2 ++ bufB p2 24 c2)) r0) k 3 [] (en 0)
      (fun _ ↦ bufB p1 24 c1 ++ (f2 ++ bufB p2 24 c2)) (fun g d ↦ Wd c1 p1 push.length c2 p2 pull.length g ∧
        ArrAt RowE 24 d p2 pull f2) g st →
      Eventually (step1 Host.exe) (fun st2 ↦ (st2.pc = retOf m ∧ rspOf st2.data = rspOf m + 8#64 ∧ ∃ σ2 came,
        Eff rt S σ σ2 (InRegions []) (f1 ++ bufB p1 24 c1 ++ (f2 ++ bufB p2 24 c2)) came m st2.data ∧ came = []) ∨
          Stp st2) st := fun {g st} hB ↦ by
    have hg := (AtO.fact hB).1
    refine Eventually.bind (opt_free hp C hfree hSr1 ckN hB (fun _ ↦ rfl) (fun _ ↦ rfl) hg.1 hg.2.1 hl2)
      fun st2 h ↦ ?_
    obtain ⟨g, hB⟩ := (or_self_iff.mp h)
    obtain ⟨hg, hE⟩ := AtO.fact hB
    refine At2.walk hp hB (cuts := cuts) (jt := jumpTable code) wM ⟨trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
    · have h0 : pull = [] := List.length_eq_zero_iff.mp ((null_nat hcd.1 hg.2.2.2.2.2).mpr rfl)
      subst h0
      have h0 : f2 = [] := hE
      subst h0
      exact fin (AtO.wk (go_edge (G' := Wd c1 p1 push.length c2 p2 0) (bl' := bufB p2 24 c2) C hB hm hpc ckM0
        (fun _ ↦ rfl) .rfl hl2 (by rw [gOf_nil]; exact hg)) fun _ h ↦ ⟨h.1, trivial⟩)
    · match pull, ok2, hE, hg, hl2, hne with
      | [], _, _, hg, _, _ =>
        exact absurd ((null_nat hcd.1 hg.2.2.2.2.2).mp rfl) Bool.false_ne_true
      | x :: xs, ok2, hE, hg, hl2, hne =>
        have hB := AtO.wk (P' := fun g d ↦ (Wd c1 p1 push.length c2 p2 (x :: xs).length g ∧ g 40 = off p2 (24 * 0) ∧
          (g 41).toNat = xs.length + 1) ∧ (ArrAt RowE 24 d (off p2 (24 * 0)) (x :: xs) f2 ∧ True))
          (go_edge (B := hd 1) (G' := fun g ↦ Wd c1 p1 push.length c2 p2 (x :: xs).length g ∧ g 40 = off p2 (24 * 0) ∧
          (g 41).toNat = xs.length + 1) (bl' := f2 ++ (bufB p2 24 c2 ++ [])) C hB hm hpc ckM1 (fun _ ↦ rfl)
          (by rw [List.append_nil]) hl2 ⟨low_gOf wd_low hg (by decide), hg.2.2.2.2.1.trans off_zero.symm,
            hg.2.2.2.2.2⟩)
          fun _ h ↦ ⟨h.1, by rw [off_zero]; exact h.2, trivial⟩
        refine Eventually.bind (rows_loop (Stp := Stp) hp2 hp C hfree hSr2 wd_low (ckO 1 (by decide))
          (ckC 1 (by decide)) (ckR 1 (by decide)) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun _ ↦ rfl) loc_true xs x 0 f2
          (by have := ok2.1; rw [List.length_cons] at this; omega) (fun r hr ↦ hne r (List.mem_append_right _ hr)) hB)
          fun st2 h ↦ ?_
        rcases h with ⟨g', h⟩ | h
        · rw [List.append_nil] at h
          exact fin h
        · exact .done _ (.inr h)
  -- the pushes
  have hA := AtO.lrn hA 1 [0, 8, 16, 24, 32, 40] (b := reg m .rdi) (n := 48)
    (congrArg (fun x ↦ some (x, 48)) (hA.fixed.regs .rdi)) (by decide)
  have hb1 : (e1.envAt k (startG (Pm.mk rt S 64 σ m [] (f1 ++ bufB p1 24 c1 ++ (f2 ++ bufB p2 24 c2)) r0) ["free"]
      []) m).base 1 = reg m .rdi := hA.fixed.regs .rdi
  have l0 := load_of (o := 0) hb1 (by rw [show off (reg m .rdi) 0 = reg m .rdi from BitVec.add_zero _]; exact u1)
  have l8 := BitVec.eq_of_toNat_eq (load_of (o := 8) hb1 u2)
  have l16 := load_of (o := 16) hb1 u3
  have l24 := load_of (o := 24) hb1 v1
  have l32 := BitVec.eq_of_toNat_eq (load_of (o := 32) hb1 (by rw [Body.off_off] at v2; exact v2))
  have l40 := load_of (o := 40) hb1 (by rw [Body.off_off] at v3; exact v3)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wE ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : push = [] := List.length_eq_zero_iff.mp ((null_nat hcd.1 l16).mpr rfl)
    subst h0
    have h0 : f1 = [] := hE1
    subst h0
    exact pulls (AtO.wk (go_edge (G' := Wd c1 p1 0 c2 p2 pull.length) (bl' := bufB p1 24 c1 ++ (f2 ++ bufB p2 24 c2)) C
      hA hm hpc ckE0 (fun _ ↦ rfl) .rfl hl ⟨l0, l8, l16, l24, l32, l40⟩) fun _ h ↦ ⟨h.1, h.2.2⟩)
  · have h0 : push ≠ [] := fun h ↦
      absurd ((null_nat hcd.1 l16).mp (by rw [h]; rfl)) Bool.false_ne_true
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil h0
    have hB := AtO.wk (P' := fun g d ↦ (Wd c1 p1 (x :: xs).length c2 p2 pull.length g ∧ g 40 = off p1 (24 * 0) ∧
      (g 41).toNat = xs.length + 1) ∧ (ArrAt RowE 24 d (off p1 (24 * 0)) (x :: xs) f1 ∧ ArrAt RowE 24 d p2 pull f2))
      (go_edge (B := hd 0) (G' := fun g ↦ Wd c1 p1 (x :: xs).length c2 p2 pull.length g ∧ g 40 = off p1 (24 * 0) ∧
      (g 41).toNat = xs.length + 1) (bl' := f1 ++ (bufB p1 24 c1 ++ (f2 ++ bufB p2 24 c2))) C hA hm hpc ckE1
      (fun _ ↦ rfl) (by rw [List.append_assoc]) hl ⟨⟨l0, l8, l16, l24, l32, l40⟩, l8.trans off_zero.symm, l16⟩)
      fun _ h ↦ ⟨h.1, by rw [off_zero]; exact h.2⟩
    refine Eventually.bind (rows_loop (Stp := Stp) hp2 hp C hfree hSr2 wd_low (ckO 0 (by decide)) (ckC 0 (by decide))
      (ckR 0 (by decide)) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hl2 xs x 0 f1
      (by have := ok1.1; rw [List.length_cons] at this; omega) (fun r hr ↦ hne r (List.mem_append_left _ hr)) hB)
      fun st2 h ↦ ?_
    rcases h with ⟨g', h⟩ | h
    · exact pulls h
    · exact .done _ (.inr h)

end

#guard_axioms flushesTo

end ProverAsm.Bus.X64.LayoutOf.Tail.FlushesDrop
