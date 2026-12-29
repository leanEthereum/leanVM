module

public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.VecForms.Spec
public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Loops
import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutTableTable2

/-!
# `drop_glue::<Table>` frees the blocks of a table

`dropTableTo`: the contract, from the placement of the prover's copy of the function and of `drop_glue::<Vec<Form>>`,
and from `free`. The function frees each name and the buffers of the names and of the padding. Then for the pushes and
for the pulls it calls the drop of each tuple (`vecs_loop`) and frees the buffer.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks off_off inRegions_append inRegions_nil)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.DyingNext (gOf_some gOf_cut)
open ProverAsm.Bus.X64.LayoutOf.Tail.VecForms (vecFormsLabel vecFormsTo)
open ProverAsm.Model.Layout.Verifier (FormRs TableRs tablesRs)
open ProverX64V3Clmul.Verifier.LayoutTableTable2

@[expose] public section

/-- The cuts' directives. -/
def cuts : List Nat := [21, 26, 27, 32, 37, 43, 49, 51, 56, 62, 68, 70]

/-- The words of the argument at the entry. -/
def σw : List (Nat × Sym) := ((List.range 5).map fun i ↦ (20 + i, .load 1 (8 * i) 8)) ++
  (List.range 6).map fun i ↦ (25 + i, .load 1 (48 + 8 * i) 8)

/-- The next tuple, at the call of the drop. -/
def σvec : List (Nat × Sym) := [(40, .bin .add .W64 (.var 40) (.lit 24)), (41, dec 41)]

/-- The first tuple of the part `j`. -/
def σpre (j : Nat) : List (Nat × Sym) := [(40, .var (26 + 3 * j)), (41, .bin .add .W64 (.var (27 + 3 * j)) (.lit 1))]

/-- The check of the loop over the tuples. -/
def vecCk (L R E : Cut2) : Bool :=
  (match run code (jumpTable code) cuts L.i L.S with
  | some [⟨[(c0, true)], S0, .at i0⟩, ⟨[(c1, false)], S1, .call l i1⟩] =>
    decide (c0 = .cmp .eq .W64 (.var 41) (.lit 1) ∧ c1 = .cmp .eq .W64 (.var 41) (.lit 1) ∧ i0 = E.i ∧ i1 = R.i ∧
      l = vecFormsLabel ∧ L.ret = R.i ∧ S1.reg .rdi = some (.var 40)) &&
      (toOk 64 3 [] L E [] S0 && goOk 64 3 [] L R σvec S1)
  | _ => false) && oneCk code cuts 64 3 [] R L []

sym_walk wE := run code (jumpTable code) cuts e1.i e1.S

theorem ckE0 : toOk 64 3 [] e1 c27 σw wE.S0 = true := by decide +kernel
theorem ckE1 : toOk 64 3 [] e1 hd ((49, .bin .add .W64 (.load 1 8 8) (.lit 8)) :: (41, .load 1 16 8) :: σw) wE.S1 =
    true := by decide +kernel
theorem ckO : toOk 64 3 [] hd op σname hd.S = true := by decide +kernel
theorem ckR : roundCk code cuts 64 3 [] op fr c27 hd σnext (.load 3 0 8) (.load 3 8 8) = true := by decide +kernel
theorem ckN : optCk code cuts 64 3 [] c27 c32 c32 (.var 20) (.var 21) = true := by decide +kernel
theorem ckP : optCk code cuts 64 3 [] c32 (pre 0) (pre 0) (.var 23) (.var 24) = true := by decide +kernel
theorem ckL : ∀ j < 2, vecCk (lp j) (rt j) (en j) = true := by decide +kernel
theorem ckS : ∀ j < 2, oneCk code cuts 64 3 [] (pre j) (lp j) (σpre j) = true := by decide +kernel
theorem ckM : optCk code cuts 64 3 [] (en 0) (pre 1) (pre 1) (.var 25) (.var 26) = true := by decide +kernel
theorem ckZ : endCk code cuts 64 3 [] (en 1) (.var 28) (.var 29) = true := by decide +kernel

/-- The words of the argument. -/
def Wd (cn : Nat) (pn : BitVec 64) (nn cp : Nat) (pp : BitVec 64) (c1 : Nat) (p1 : BitVec 64) (n1 c2 : Nat)
    (p2 : BitVec 64) (n2 : Nat) (g : Nat → BitVec 64) : Prop :=
  (g 20).toNat = cn ∧ g 21 = pn ∧ (g 22).toNat = nn ∧ (g 23).toNat = cp ∧ g 24 = pp ∧ (g 25).toNat = c1 ∧ g 26 = p1 ∧
    (g 27).toNat = n1 ∧ (g 28).toNat = c2 ∧ g 29 = p2 ∧ (g 30).toNat = n2

end

public section

theorem wd_low {cn nn cp c1 n1 c2 n2 : Nat} {pn pp p1 p2 : BitVec 64} : Low (Wd cn pn nn cp pp c1 p1 n1 c2 p2 n2) :=
  fun g g' h hw ↦ by
    unfold Wd at hw ⊢
    rw [h 20 (by decide), h 21 (by decide), h 22 (by decide), h 23 (by decide), h 24 (by decide), h 25 (by decide),
      h 26 (by decide), h 27 (by decide), h 28 (by decide), h 29 (by decide), h 30 (by decide)]
    exact hw

variable [Host] {Stp : MachineState → Prop} {z : Pm} {k kv Sr cap : Nat} {A B L R E : Cut2}
  {W : (Nat → BitVec 64) → Prop} {G G' : (Nat → BitVec 64) → Prop} {Q T : DataMem → Prop} {bl rest : List Blk}
  {p : BitVec 64} {σ : List (Nat × Sym)} {g : Nat → BitVec 64} {st : MachineState}

/-- **The loop over the tuples of a part**: each is dropped. -/
theorem vecs_loop (hp : Placed code k) (hpv : Placed ProverX64V3Clmul.Verifier.LayoutFormVec4.code kv) (hz : z.Ok)
    (hF : z.F = 64) (hfree : FreeSpec z.rt Sr) (hSr : Sr + 96 + 64 ≤ z.S) (hW : Low W) (hck : vecCk L R E = true)
    (hL : ∀ g, blks 3 L g = []) (hR : ∀ g, blks 3 R g = []) (hE : ∀ g, blks 3 E g = []) (lT : Loc rest [] T)
    (xs : List (List FormRs)) :
    ∀ (i : Nat) (h : List Blk) {g : Nat → BitVec 64} {st : MachineState}, i + xs.length ≤ cap →
      AtO z k 3 [] L (fun _ ↦ h ++ (bufB p 24 cap ++ rest))
        (fun g d ↦ (W g ∧ g 40 = off p (24 * i) ∧ (g 41).toNat = xs.length + 1) ∧
          (ArrAt RowE 24 d (off p (24 * i)) xs h ∧ T d)) g st →
      Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtO z k 3 [] E (fun _ ↦ bufB p 24 cap ++ rest)
        (fun g d ↦ W g ∧ T d) g' st2) ∨ Stp st2) st := by
  rw [vecCk, Bool.and_eq_true] at hck
  obtain ⟨ck0, ck1⟩ := hck
  split at ck0
  swap
  · cases ck0
  rename_i c0 S0 i0 c1 S1 l i1 hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ck0
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, hret, r1⟩, h0, h1⟩ := ck0
  have test : ∀ {env : Env} {b : Bool} {n : Nat}, (SBool.cmp .eq .W64 (.var 41) (.lit 1)).eval env = b →
      (env.vars 41).toNat = n + 1 → (n = 0 ↔ b = true) := fun {env b n} h hn ↦ by
    rw [← h]
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, beq_iff_eq]
    rw [← BitVec.toNat_inj, hn]
    show _ ↔ n + 1 = 1
    omega
  induction xs with
  | nil =>
    intro i h g st hic hA
    obtain ⟨⟨hWg, h40, h41⟩, hh, hT⟩ := AtO.fact hA
    have hh : h = [] := hh
    subst hh
    have lT' : Loc (bufB p 24 cap ++ rest) (blks 3 L g) T := by
      rw [hL]
      exact lT.sub fun a h ↦ inRegions_append.mpr (.inr h)
    refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) hw
      ⟨trivial, congrArg (fun x ↦ (Host.addrOf (k + x)).toBitVec) hret, trivial⟩
      ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (.inl ⟨_, go_edge (G' := W) hz (AtO.re hA hT lT') hm hpc (hF ▸ h0) hE .rfl lT'
        (by rw [gOf_nil]; exact hWg)⟩), fun st1 ⟨_, hcd, _⟩ ↦ ?_, trivial⟩
    exact Bool.noConfusion ((test hcd.1 h41).mp rfl)
  | cons x xs ih =>
    intro i h g st hic hA
    obtain ⟨⟨hWg, h40, h41⟩, ⟨ha, h2, e1, hx, h3⟩, hT⟩ := AtO.fact hA
    subst e1
    rw [List.length_cons] at hic h41
    have e : off (off p (24 * i)) 24 = off p (24 * (i + 1)) := by rw [off_off, Nat.mul_succ]
    rw [e] at h3
    have hQ : Loc (h2 ++ (bufB p 24 cap ++ rest)) []
        fun d ↦ ArrAt RowE 24 d (off p (24 * (i + 1))) xs h2 ∧ T d := by
      rw [← List.append_assoc]
      exact (loc_arr rowE_movable (by omega) (fun _ _ ↦ inRegions_nil) fun _ _ ↦ inRegions_nil).and lT
    rw [List.append_assoc] at hA
    have hB := AtO.re (Q' := fun d ↦ RowE d (off p (24 * i)) x ha ∧
      (ArrAt RowE 24 d (off p (24 * (i + 1))) xs h2 ∧ T d)) hA ⟨hx, h3, hT⟩ (by
        rw [hL]
        intro d d' hd ⟨q1, q2⟩
        refine ⟨loc_el (cap := cap) rowE_movable (by omega) d d' (fun a h hn ↦ hd a ?_ hn) q1,
          hQ d d' (fun a h hn ↦ hd a (inRegions_append.mpr (.inr h)) hn) q2⟩
        rcases inRegions_append.mp h with h | h
        · exact inRegions_append.mpr (.inl h)
        · exact inRegions_append.mpr (.inr (inRegions_append.mpr (.inr (inRegions_append.mpr (.inl h))))))
    obtain ⟨-, σ', H⟩ := hB.p
    have hlt : p.toNat + 24 * cap < 2 ^ 64 := (H.apart.2.2 _ (H.block (b := (p, 24 * cap)) (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ (mem_bufB (by omega))))))).2.2.2.2.2
    have he : (off p (24 * i)).toNat = p.toNat + 24 * i := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
    refine At2.walk hp hB (cuts := cuts) (jt := jumpTable code) hw
      ⟨trivial, congrArg (fun x ↦ (Host.addrOf (k + x)).toBitVec) hret, trivial⟩
      ⟨fun st1 ⟨_, hcd, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    · exact absurd ((test hcd.1 h41).mpr rfl) (Nat.succ_ne_zero _)
    have hdi : reg st1.data .rdi = off p (24 * i) := (hm.regs .rdi _ r1).trans h40
    refine Eventually.bind (go_call (Stp := Stp) (B := R) (Sr := Sr + 96)
      (G' := fun g ↦ W g ∧ g 40 = off p (24 * (i + 1)) ∧ (g 41).toNat = xs.length + 1) hz hB hm hpc
      (vecFormsTo hpv hfree (Nat.le_refl _) x ha) (hF ▸ h1) (by omega) (fun b hb ↦ ?_) (List.pairwise_singleton _ _)
      (fun _ H ↦ by rw [hdi]; exact (H.box _ fun _ _ _ ↦ rfl).2.1) (fun a ha ↦ ?_) (by rw [hL]; exact hQ)
      ⟨low_gOf hW hWg (by decide), ?_, ?_⟩) fun st2 h ↦ ?_
    · rw [List.mem_singleton] at hb
      subst hb
      rw [hdi]
      exact ⟨Nat.succ_pos 23, by show (off p (24 * i)).toNat + 24 ≤ 2 ^ 64; omega, fun a ha ↦
        Or.inr (inRegions_append.mpr (.inr (inRegions_append.mpr (.inl (el_in (by omega) hlt ha)))))⟩
    · rw [hL] at ha
      exact (inRegions_nil ha).elim
    · refine (gOf_some rfl).trans ?_
      show BinOp.apply .add .W64 (g 40) (BitVec.ofNat 64 24) = _
      rw [h40]
      show ext .W64 (low .W64 _ + low .W64 _) = _
      rw [low_W64, low_W64, ext_W64]
      exact e
    · rw [gOf_some (v := dec 41) rfl]
      exact dec_nat h41
    rcases h with ⟨g2, hD⟩ | h
    swap
    · exact .done _ (.inr h)
    refine Eventually.bind (one_step
      (G' := fun g ↦ W g ∧ g 40 = off p (24 * (i + 1)) ∧ (g 41).toNat = xs.length + 1) hp hz (hF ▸ ck1) hD hR hL hQ
      (by rw [gOf_nil]; exact (AtO.fact hD).1))
      fun st3 ⟨g3, h⟩ ↦ ?_
    exact ih (i + 1) h2 (by omega) h

/-- **A part**: its tuples, then its buffer or the last step. -/
theorem part_step (hp : Placed code k) (hpv : Placed ProverX64V3Clmul.Verifier.LayoutFormVec4.code kv) (hz : z.Ok)
    (hF : z.F = 64) (hfree : FreeSpec z.rt Sr) (hSr : Sr + 96 + 64 ≤ z.S) (hW : Low W) {j : Nat} (hj : j < 2)
    (lT : Loc rest [] T) {xs : List (List FormRs)} {f : List Blk} (hc : HdrOk cap p xs.length)
    (hw : ∀ g, W g → g (26 + 3 * j) = p ∧ (g (27 + 3 * j)).toNat = xs.length)
    (hA : AtO z k 3 [] (pre j) (fun _ ↦ f ++ (bufB p 24 cap ++ rest))
      (fun g d ↦ W g ∧ (ArrAt RowE 24 d p xs f ∧ T d)) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtO z k 3 [] (en j) (fun _ ↦ bufB p 24 cap ++ rest)
      (fun g d ↦ W g ∧ T d) g' st2) ∨ Stp st2) st := by
  have hWg := (AtO.fact hA).1
  obtain ⟨w1, w2⟩ := hw g hWg
  have hl : Loc (f ++ (bufB p 24 cap ++ rest)) [] fun d ↦ ArrAt RowE 24 d p xs f ∧ T d := by
    rw [← List.append_assoc]
    exact (loc_arr0 rowE_movable hc.1).and lT
  refine Eventually.bind (one_step (G' := fun g ↦ W g ∧ g 40 = off p (24 * 0) ∧ (g 41).toNat = xs.length + 1) hp hz
    (hF ▸ ckS j hj) hA (fun _ ↦ rfl) (fun _ ↦ rfl) hl ⟨low_gOf hW hWg fun q hq ↦ ?_, ?_, ?_⟩) fun st2 ⟨g2, h⟩ ↦
      vecs_loop hp hpv hz hF hfree hSr hW (ckL j hj) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) lT xs 0 f
        (by have := hc.1; omega) (AtO.wk h fun _ h ↦ ⟨h.1, by rw [off_zero]; exact h.2⟩)
  · simp only [σpre, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Nat.le_refl 40
    · exact Nat.le_succ 40
  · exact (gOf_some (v := .var (26 + 3 * j)) rfl).trans (w1.trans off_zero.symm)
  · refine (congrArg BitVec.toNat (gOf_some (v := .bin .add .W64 (.var (27 + 3 * j)) (.lit 1)) rfl)).trans ?_
    show (BinOp.apply .add .W64 (g (27 + 3 * j)) (BitVec.ofNat 64 1)).toNat = _
    have := hc.1
    have := hc.2.1
    rw [ProverAsm.Bus.X64.LayoutOf.DyingNext.add_one (by omega), w2]

/-- **`drop_glue::<Table>`** on what it reads. -/
theorem tableTo {rt : Runtime} {S : Nat} (hp : Placed code k)
    (hpv : Placed ProverX64V3Clmul.Verifier.LayoutFormVec4.code kv) (hfree : FreeSpec rt Sr) (hSr : Sr + 160 ≤ S)
    (t : TableRs) (hb : List Blk) :
    CTo Stp rt S dropTableLabel (fun m ↦ objAt m [(.rdi, 104)]) (fun _ ↦ []) hb
      (fun _ m ↦ TabAt m.dmem (reg m .rdi) t hb) fun _ came _ ↦ came = [] := by
  intro σ m ⟨hc, cp, pp, hn, h1, h2, e, ⟨cn, pn, ⟨w1, w2, w3⟩, okn, fn, en', hEn⟩, x1, x2,
    ⟨c1, p1, ⟨u1, u2, u3⟩, ok1, f1, e1, hE1⟩, ⟨c2, p2, ⟨v1, v2, v3⟩, ok2, f2, e2, hE2⟩⟩
  subst en' e1 e2 e
  rw [show Kraken.label! dropTableLabel = Host.addrOf k from hp.label (j := 0) rfl]
  obtain ⟨r0, C⟩ := CallOk.pm (objs := [(.rdi, 104)]) (F := 64) (wl := []) hc (by omega) fun _ h ↦ nomatch h
  have hob := CallOk.obj (F := 64) (r0 := r0) (wr := []) (wl := []) (objs := [(.rdi, 104)]) hc fun _ h ↦ nomatch h
  generalize hrows : t.flushes.push = push at *
  generalize hrows' : t.flushes.pull = pull at *
  generalize hcols : t.columns = cols at *
  have l2 : Loc (f2 ++ (bufB p2 24 c2 ++ [])) [] fun d ↦ ArrAt RowE 24 d p2 pull f2 ∧ True := by
    rw [← List.append_assoc]
    exact (loc_arr0 rowE_movable ok2.1).and loc_true
  have l1 : Loc (f1 ++ (bufB p1 24 c1 ++ (f2 ++ (bufB p2 24 c2 ++ [])))) []
      fun d ↦ ArrAt RowE 24 d p1 push f1 ∧ (ArrAt RowE 24 d p2 pull f2 ∧ True) := by
    rw [← List.append_assoc]
    exact (loc_arr0 rowE_movable ok1.1).and l2
  have lp' := l1.sub (bs' := bufB pp 24 cp ++ (f1 ++ (bufB p1 24 c1 ++ (f2 ++ (bufB p2 24 c2 ++ []))))) fun a h ↦
    inRegions_append.mpr (.inr h)
  have ln : Loc (fn ++ (bufB pn 24 cn ++ (bufB pp 24 cp ++ (f1 ++ (bufB p1 24 c1 ++ (f2 ++ (bufB p2 24 c2 ++ [])))))))
      [] fun d ↦ ArrAt StrE 24 d pn cols fn ∧
        (ArrAt RowE 24 d p1 push f1 ∧ (ArrAt RowE 24 d p2 pull f2 ∧ True)) := by
    rw [← List.append_assoc]
    exact (loc_arr0 strE_movable okn.1).and lp'
  have eb : fn ++ bufB pn 24 cn ++ (bufB pp 24 cp ++ (f1 ++ bufB p1 24 c1 ++ (f2 ++ bufB p2 24 c2))) =
      fn ++ (bufB pn 24 cn ++ (bufB pp 24 cp ++ (f1 ++ (bufB p1 24 c1 ++ (f2 ++ (bufB p2 24 c2 ++ [])))))) := by
    simp only [List.append_assoc, List.append_nil]
  rw [eb] at C hob ⊢
  have hA := AtO.start (k := k) (syms := ["free"]) (ret := 0) (ro := [1]) (cs := []) (bd := [])
    (P := fun _ d ↦ True ∧ (ArrAt StrE 24 d pn cols fn ∧
      (ArrAt RowE 24 d p1 push f1 ∧ (ArrAt RowE 24 d p2 pull f2 ∧ True)))) C hob (by simp [runtimeSyms])
    (by simp [CstOk]) (by simp) (by show 8 ≤ 64; decide) fun d' hd ↦
      ⟨trivial, ln _ _ (fun a ha _ ↦ hd a ha) ⟨hEn, hE1, hE2, trivial⟩⟩
  have hSr1 : Sr + 64 ≤ S := by omega
  have hSr2 : Sr + 96 + 64 ≤ S := hSr
  let W := Wd cn pn cols.length cp pp c1 p1 push.length c2 p2 pull.length
  have hW : Low W := wd_low
  let z := Pm.mk rt S 64 σ m [] (fn ++ (bufB pn 24 cn ++ (bufB pp 24 cp ++ (f1 ++ (bufB p1 24 c1 ++ (f2 ++
    (bufB p2 24 c2 ++ [])))))) ) r0
  -- from the end of the names on
  have fin : ∀ {g st}, AtO z k 3 [] c27 (fun _ ↦ bufB pn 24 cn ++ (bufB pp 24 cp ++ (f1 ++ (bufB p1 24 c1 ++ (f2 ++
      (bufB p2 24 c2 ++ [])))))) (fun g d ↦ W g ∧ (ArrAt RowE 24 d p1 push f1 ∧ (ArrAt RowE 24 d p2 pull f2 ∧ True)))
      g st →
      Eventually (step1 Host.exe) (fun st2 ↦ Fin z st2 ∨ Stp st2) st := fun {g st} hB ↦ by
    have hg := (AtO.fact hB).1
    refine Eventually.bind (opt_free hp C hfree hSr1 ckN hB (fun _ ↦ rfl) (fun _ ↦ rfl) hg.1 hg.2.1 lp')
      fun _ h ↦ ?_
    obtain ⟨g, hB⟩ := or_self_iff.mp h
    have hg := (AtO.fact hB).1
    refine Eventually.bind (opt_free hp C hfree hSr1 ckP hB (fun _ ↦ rfl) (fun _ ↦ rfl) hg.2.2.2.1 hg.2.2.2.2.1 l1)
      fun _ h ↦ ?_
    obtain ⟨g, hB⟩ := or_self_iff.mp h
    refine Eventually.bind (part_step (Stp := Stp) hp hpv C rfl hfree hSr2 hW (j := 0) (by decide) l2 ok1
      (fun g h ↦ ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩) hB) fun _ h ↦ ?_
    rcases h with ⟨g, hB⟩ | h
    swap
    · exact .done _ (.inr h)
    have hg := (AtO.fact hB).1
    refine Eventually.bind (opt_free hp C hfree hSr1 ckM hB (fun _ ↦ rfl) (fun _ ↦ rfl) hg.2.2.2.2.2.1 hg.2.2.2.2.2.2.1
      l2) fun _ h ↦ ?_
    obtain ⟨g, hB⟩ := or_self_iff.mp h
    refine Eventually.bind (part_step (Stp := Stp) hp hpv C rfl hfree hSr2 hW (j := 1) (by decide) loc_true ok2
      (fun g h ↦ ⟨h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩) hB) fun _ h ↦ ?_
    rcases h with ⟨g, hB⟩ | h
    swap
    · exact .done _ (.inr h)
    have hg := (AtO.fact hB).1
    have hB := AtO.bleq (List.append_nil _) hB
    exact (end_free hp C hfree (by show Sr ≤ S; omega) ckZ hB hg.2.2.2.2.2.2.2.2.1 hg.2.2.2.2.2.2.2.2.2.1).mono
      fun _ h ↦ .inl h
  refine Eventually.mono (p := fun st2 ↦ Fin z st2 ∨ Stp st2) ?_ fun st2 h ↦
    h.imp_left fun ⟨a1, a2, σ2, E⟩ ↦ ⟨a1, a2, σ2, [], E, rfl⟩
  have hA := AtO.lrn hA 1 [0, 8, 16, 24, 32, 48, 56, 64, 72, 80, 88] (b := reg m .rdi) (n := 104)
    (congrArg (fun x ↦ some (x, 104)) (hA.fixed.regs .rdi)) (by decide)
  have hb1 : (e1.envAt k (startG z ["free"] []) m).base 1 = reg m .rdi := hA.fixed.regs .rdi
  have ld : ∀ (o v : Nat), UsizeAt m.dmem (off (reg m .rdi) o) v →
      ((Sym.load 1 o 8).eval (e1.envAt k (startG z ["free"] []) m)).toNat = v := fun o v h ↦ load_of hb1 h
  rw [off_off] at u2 u3 v2 v3
  have hWd : ∀ σs, (∀ q ∈ σw, σs.lookup q.1 = some q.2) → W (gOf σs (e1.envAt k (startG z ["free"] []) m)) :=
      fun σs h ↦ by
    have hj : ∀ {j o v}, (j, Sym.load 1 o 8) ∈ σw → UsizeAt m.dmem (off (reg m .rdi) o) v →
        (gOf σs (e1.envAt k (startG z ["free"] []) m) j).toNat = v := fun {j o v} hq hu ↦
      (congrArg BitVec.toNat (gOf_some (h _ hq))).trans (ld o v hu)
    exact ⟨hj (o := 0) (by decide) (by rw [show off (reg m .rdi) 0 = _ from BitVec.add_zero _]; exact w1),
      BitVec.eq_of_toNat_eq (hj (o := 8) (by decide) w2), hj (o := 16) (by decide) w3, hj (o := 24) (by decide) x1,
      BitVec.eq_of_toNat_eq (hj (o := 32) (by decide) x2), hj (o := 48) (by decide) u1,
      BitVec.eq_of_toNat_eq (hj (o := 56) (by decide) u2), hj (o := 64) (by decide) u3, hj (o := 72) (by decide) v1,
      BitVec.eq_of_toNat_eq (hj (o := 80) (by decide) v2), hj (o := 88) (by decide) v3⟩
  have l8 := BitVec.eq_of_toNat_eq (ld 8 _ w2)
  have l16 := ld 16 _ w3
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wE ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : cols = [] := List.length_eq_zero_iff.mp ((null_nat hcd.1 l16).mpr rfl)
    have hn : fn = [] := by subst h0; exact hEn
    refine fin (AtO.wk (go_edge (G' := W) C hA hm hpc ckE0 (fun _ ↦ rfl) (by rw [hn]; exact .rfl) ln
      (hWd _ (by decide))) fun _ h ↦ ⟨h.1, h.2.2⟩)
  · have h0 : cols ≠ [] := fun h ↦
      absurd ((null_nat hcd.1 l16).mp (by rw [h]; rfl)) Bool.false_ne_true
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil h0
    have hB := AtO.wk (P' := fun g d ↦ (W g ∧ g 49 = off pn (24 * 0 + 8) ∧ (g 41).toNat = xs.length + 1) ∧
      (ArrAt StrE 24 d (off pn (24 * 0)) (x :: xs) fn ∧ (ArrAt RowE 24 d p1 push f1 ∧
        (ArrAt RowE 24 d p2 pull f2 ∧ True))))
      (go_edge (B := hd) (G' := fun g ↦ W g ∧ g 49 = off pn (24 * 0 + 8) ∧ (g 41).toNat = xs.length + 1) C hA hm hpc
        ckE1 (fun _ ↦ rfl) .rfl ln ⟨hWd _ (by decide), ?_, (congrArg BitVec.toNat (gOf_some rfl)).trans l16⟩)
      fun _ h ↦ ⟨h.1, by rw [off_zero]; exact h.2⟩
    · refine Eventually.bind (names_loop hp C hfree hSr1 hW ckO ckR rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun _ ↦ rfl) lp' xs x 0 fn (by have := okn.1; rw [List.length_cons] at this; omega) hB) fun _ ⟨g, h⟩ ↦ fin h
    · refine (gOf_some rfl).trans ?_
      exact (congrArg (BinOp.apply .add .W64 · (BitVec.ofNat 64 8)) l8).trans add_off

/-- **The drop of one table of `tables()` meets its contract.** Open: the placement of the two functions, `free`'s
contract, and the stack. -/
theorem dropTableTo {rt : Runtime} {S : Nat} (hp : Placed code k)
    (hpv : Placed ProverX64V3Clmul.Verifier.LayoutFormVec4.code kv) (hfree : FreeSpec rt Sr) (hSr : Sr + 160 ≤ S) :
    DropTableTo Stp rt S := fun t _ σ m ⟨hc, _, hT⟩ ↦
  let ⟨hb, h1, hpm⟩ := tabAt_of hT
  CTo.perm (tableTo hp hpv hfree hSr t hb) hpm σ m ⟨hc, h1⟩

end

#guard_axioms dropTableTo

end ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop
