module

public import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Put
import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordFromIter

/-!
# A tuple of forms becomes a tuple of coordinates

- `form_step`: from the head of the loop over the forms (`c129`) to the store of the form's coordinate;
- `row_loop`: the loop, to its end (`c513`);
- `row_step`: from the head of the loop over the tuples (`c68`), with the buffer of the tuple.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks off_off Al8 mal mal_ne allocStop_of null_test inRegions_nil leafWord)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.DyingNext (gOf_some gOf_cut sb_not add_eq)
open ProverAsm.Model.Layout (Coord coordTerm)
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverX64V3Clmul.Bus.LeafCoordFromIter

@[expose] public section

/-- The place `y` of 24-byte elements from `x`. -/
abbrev p24 (x y : Nat) : Sym :=
  .bin .add .W64 (.var x) (.bin .mul .W64 (.bin .add .W64 (.var y) (.bin .mul .W64 (.var y) (.lit 2))) (.lit 8))

/-- The place of the form's coordinate. -/
abbrev atC : Sym := .bin .add .W64 (.var 36) (.bin .shl .W64 (.var 38) (.lit 5))

/-- The byte that says that the form has a root. -/
abbrev flS : Sym := .un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.ite (.not (.cmp .eq .W64 (.bin .and .W64 ldS ldS)
  (.lit 0))) (.lit 1) (.lit 0)))

/-- The form's words; `x` is the number of its terms. -/
def σ129 (x : Sym) : List (Nat × Sym) := [(44, ldS), (45, ldG), (41, flS), (40, x)]

/-- The tuple's words and the size of its buffer. -/
def σ68 : List (Nat × Sym) := [(29, .bin .shl .W64 ldG (.lit 5)), (34, ldS), (35, ldG)]

/-- The ghosts of the loop over the tuples, and those of a tuple. -/
def Ro (a0 : BitVec 64) (n : Nat) (res : BitVec 64) (i : Nat) (g : Nat → BitVec 64) : Prop :=
  g 30 = a0 ∧ (g 31).toNat = n ∧ g 32 = res ∧ (g 33).toNat = i
def Ri (fp : BitVec 64) (len : Nat) (g : Nat → BitVec 64) : Prop := g 34 = fp ∧ (g 35).toNat = len

sym_walk w129 := run code (jumpTable code) cuts (pk c129 (p24 34 38) 0 24).i (pk c129 (p24 34 38) 0 24).S
sym_walk w117 := run code (jumpTable code) cuts (pk c117 atC 0 32).i (pk c117 atC 0 32).S
sym_walk w68 := run code (jumpTable code) cuts (pk c68 (p24 30 33) 8 16).i (pk c68 (p24 30 33) 8 16).S
sym_walk w82 := run code (jumpTable code) cuts c82.i c82.S
sym_walk w84 := run code (jumpTable code) cuts c84.i c84.S

theorem k129 : (pkCk 272 c129 (p24 34 38) 0 24 && rdOk 272 c129 lz (p24 34 38) 0 24 (σ129 ldS) w129.S0 &&
    rdOk 272 c129 lz (p24 34 38) 0 24 (σ129 (.load 4 16 8)) w129.S1) = true := by decide +kernel
theorem k117 : (pkCk 272 c117 atC 0 32 && wrOk 272 c117 c513 atC 0 32 [] w117.S0 &&
    wrOk 272 c117 c129 atC 0 32 [(38, inc 38)] w117.S0 &&
    cW.all (wordOk [] [] (pk c117 atC 0 32).toCut (pk c117 atC 0 32).toCut w117.S0)) = true := by decide +kernel
theorem k68 : (pkCk 272 c68 (p24 30 33) 8 16 && rdOk 272 c68 c82 (p24 30 33) 8 16 σ68 w68.S3) = true := by
  decide +kernel
theorem k82 : (callOk2 [] [(.rax, 36)] [] c82 c84 c84.rs.length w82.S0 [(0, 0, 272)] [] [] &&
    callCk 272 4 [1] c82 c84 [] [(.rax, 36)] [] w82.S0 [(0, 0, 272)] []) = true := by decide +kernel
theorem g82 : w82.S0.reg .rdi = some (.var 29) := by decide +kernel
theorem k84 : toOk 272 4 [1] c84 c129 [(38, .lit 0)] w84.S1 = true := by decide +kernel
theorem g84 : w84.S2.reg .rdi = some (.lit 8) := by decide +kernel

end

public section

/-- The fixed ghosts of a form's step. -/
theorem rt_dep {R : (Nat → BitVec 64) → Prop} (hR : Dep [30, 31, 32, 33] R) {fp cb : BitVec 64} {len f : Nat} :
    Dep J0 fun g ↦ R g ∧ Ri fp len g ∧ g 36 = cb ∧ (g 38).toNat = f := fun g g' h ⟨h1, h2, h3, h4⟩ ↦ by
  refine ⟨hR g g' (fun j hj ↦ h j (by revert hj; revert j; decide)) h1, ?_⟩
  unfold Ri at h2 ⊢
  rw [h 34 (by decide), h 35 (by decide), h 36 (by decide), h 38 (by decide)]
  exact ⟨h2, h3, h4⟩

theorem coordRs_eq (f : FormRs) : coordRs f = clC (cT f.terms) := by
  unfold coordRs ProverAsm.Model.Layout.coordOf clC cT
  rfl

theorem take_coords {fs : List FormRs} {f : Nat} (h : f < fs.length) :
    (fs.take (f + 1)).map coordRs = (fs.take f).map coordRs ++ [coordRs fs[f]] := by
  rw [List.take_succ_eq_append_getElem h, List.map_append, List.map_singleton]

variable [Host] {z : Pm} {k k3 Sr : Nat} {T : List Blk} {D : DataMem} {X Y : List Blk} {Qx Qy : DataMem → Prop}
  {R : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A form.** -/
theorem form_step (r : Rd z k T D Y Qy) (hR : Dep J0 R) (hmal : MallocSpec z.rt Sr) (hre : ReallocSpec z.rt Sr)
    (hfree : FreeSpec z.rt Sr) (hp3 : Placed ProverX64V3Clmul.Bus.LeafCoordVec3.code k3) (hSr : Sr + 336 ≤ z.S)
    {a : BitVec 64} {fm : FormRs} (hf : FormIn D T a fm) (hok : ∀ t ∈ fm.terms, TermOk t) (hn : fm.terms.length ≤ 4096)
    (ha : off (g 34) (24 * (g 38).toNat) = a) (hA : AtF z k c129 (fun _ ↦ Y) (fun g d ↦ R g ∧ Qy d) g st) :
    Eventually (step1 Host.exe) (Don z k Y Qy R (coordRs fm)) st := by
  have ck := k129
  simp only [Bool.and_eq_true] at ck
  obtain ⟨⟨c1, c2⟩, c3⟩ := ck
  obtain ⟨hRg, hQ⟩ := AtO.fact hA
  obtain ⟨hin, nd, hfm, hb⟩ := hf
  obtain ⟨g', hA', h60, hne, hU, -⟩ := r.open hA c1 (a := a)
    ((BitVec.add_zero _).trans ((x24_eq (env := c129.envAt k g st.data) (.var 34) (.var 38)).trans ha)) (by decide) hin
  have hU0 : ∀ v, UsizeAt D a v → (ldS.eval ((pk c129 (p24 34 38) 0 24).envAt k g' st.data)).toNat = v := fun v hv ↦
    hU 0 v (by decide) (by rw [show off a 0 = a from BitVec.add_zero a]; exact hv)
  rw [coordRs_eq]
  have hnt := fun {b} (h : (SBool.cmp .eq .W64 (.bin .and .W64 ldS ldS) (.lit 0)).eval
    ((pk c129 (p24 34 38) 0 24).envAt k g' st.data) = b) ↦ null_test ldS h
  refine At2.walk r.hp hA' (cuts := cuts) (jt := jumpTable code) w129 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h0 := (hnt hcd.1).mpr rfl
    cases nd with
    | some n =>
      obtain ⟨h, h1, -, -, h4⟩ := dn_root hfm hb
      exact absurd (BitVec.eq_of_toNat_eq ((hU0 _ h1).symm.trans (congrArg BitVec.toNat h0))) (h4.ne r.hT)
    | none =>
      obtain ⟨-, -, e⟩ := hfm
      rw [e]
      refine form_run (rem := []) r hR hmal hre hfree hp3 hSr (fun _ h ↦ nomatch h) (Nat.zero_le _) (r.leaf (B := lz)
        (σ := σ129 ldS) (G' := fun g ↦ R g ∧ (g 40).toNat = ([] : List Ent).length ∧ (([] : List Ent) ≠ [] → Flg g ∧
          Dn D T (g 44) (g 45).toNat [])) rfl hQ hA' h60 hm hpc c2 rfl ⟨hR.go hRg hne (by decide), ?_,
            fun h ↦ absurd rfl h⟩)
      rw [gOf_some (j := 40) (v := ldS) rfl, h0]
      rfl
  · have h0 := (hnt hcd.1).not.mpr Bool.false_ne_true
    cases nd with
    | none => exact absurd (BitVec.eq_of_toNat_eq ((hU0 0 hfm.1).trans rfl)) h0
    | some n =>
      obtain ⟨h, h1, h2, h3, h4⟩ := dn_root hfm hb
      refine form_run (rem := fm.terms) r hR hmal hre hfree hp3 hSr hok hn (r.leaf (B := lz)
        (σ := σ129 (.load 4 16 8)) (G' := fun g ↦ R g ∧ (g 40).toNat = fm.terms.length ∧ (fm.terms ≠ [] → Flg g ∧
          Dn D T (g 44) (g 45).toNat fm.terms)) rfl hQ hA' h60 hm hpc c3 rfl ⟨hR.go hRg hne (by decide), ?_,
            fun _ ↦ ⟨?_, ?_⟩⟩)
      · rw [gOf_some (j := 40) (v := .load 4 16 8) rfl]
        exact hU 16 _ (by decide) h3
      · unfold Flg
        rw [gOf_some (j := 41) (v := flS) rfl]
        have e : (Sym.ite (.not (.cmp .eq .W64 (.bin .and .W64 ldS ldS) (.lit 0))) (.lit 1) (.lit 0)).eval
            ((pk c129 (p24 34 38) 0 24).envAt k g' st.data) = BitVec.ofNat 64 1 := by
          have h5 : (SBool.not (.cmp .eq .W64 (.bin .and .W64 ldS ldS) (.lit 0))).eval
              ((pk c129 (p24 34 38) 0 24).envAt k g' st.data) = true := by
            rw [sb_not]
            exact congrArg (!·) hcd.1
          show (if _ then _ else _) = _
          rw [h5]
          rfl
        show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64
          ((Sym.ite _ _ _).eval _))) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = false
        rw [e]
        decide
      · rw [gOf_some (j := 44) (v := ldS) rfl, gOf_some (j := 45) (v := ldG) rfl, hU 8 _ (by decide) h2,
          BitVec.eq_of_toNat_eq (hU0 _ h1)]
        exact h4

/-- **The loop over the forms**, from the form `f` to the end. -/
theorem row_loop (r : Rd z k T D X Qx) (hR : Dep [30, 31, 32, 33] R) (hmal : MallocSpec z.rt Sr)
    (hre : ReallocSpec z.rt Sr) (hfree : FreeSpec z.rt Sr) (hp3 : Placed ProverX64V3Clmul.Bus.LeafCoordVec3.code k3)
    (hSr : Sr + 336 ≤ z.S) {fs : List FormRs} {fp cb : BitVec 64} (hrow : RowOk fs)
    (hfs : ∀ i (h : i < fs.length), FormIn D T (off fp (24 * i)) fs[i]) : ∀ (n f : Nat) {hc : List Blk}
    {g : Nat → BitVec 64} {st : MachineState}, f + n + 1 = fs.length →
    AtF z k c129 (fun _ ↦ (cb, 32 * fs.length) :: (hc ++ X)) (fun g d ↦ (R g ∧ Ri fp fs.length g ∧ g 36 = cb ∧
      (g 38).toNat = f) ∧ (ArrAt CoordE 32 d cb ((fs.take f).map coordRs) hc ∧ Qx d)) g st →
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ hc' g', AtF z k c513 (fun _ ↦ (cb, 32 * fs.length) :: (hc' ++ X))
      (fun g d ↦ (R g ∧ Ri fp fs.length g ∧ g 36 = cb) ∧ (ArrAt CoordE 32 d cb (fs.map coordRs) hc' ∧ Qx d)) g' st2) ∨
        AllocStop st2) st := by
  have ck := k117
  simp only [Bool.and_eq_true] at ck
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := ck
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro f hc g st hn hA
    have hlt : f < fs.length := by omega
    have hlen : ((fs.take f).map coordRs).length = f := by rw [List.length_map, List.length_take]; omega
    have rr := Rd.arr (xs := (fs.take f).map coordRs) (p := cb) (h := hc) coordE_movable r
      (cap := fs.length) (by omega) (by omega)
    obtain ⟨⟨-, h34, -, h38⟩, -⟩ := AtO.fact hA
    obtain ⟨hn1, hok1⟩ := hrow.2 fs[f] (List.getElem_mem hlt)
    refine Eventually.bind (form_step rr (rt_dep hR) hmal hre hfree hp3 hSr (hfs f hlt) hok1 hn1
      (by rw [h34.1, h38]) hA) fun st1 h ↦ ?_
    rcases h with ⟨hb, w0, w1, w2, w3, g1, hB⟩ | h
    swap
    · exact .done _ (.inr h)
    have hB := AtO.prm (bl' := (cb, 32 * fs.length) :: ((hc ++ hb) ++ X)) hB (List.perm_iff_count.mpr fun y ↦ by
      simp only [List.count_append, List.count_cons]; omega) rfl
    obtain ⟨⟨⟨hRg, h34, h36, h38⟩, e0, e1, e2, e3⟩, hw, hQ⟩ := AtO.fact hB
    obtain ⟨-, ρ, H⟩ := hB.p
    obtain ⟨-, hbd, he, hin, -⟩ := place_apart (cap := fs.length) (i := f) (s := 32) H hlt (by decide)
    obtain ⟨g2, hB', h60, hne⟩ := pk_open (x := atC) (o := 0) (n := 32) r.hz hB (r.hF.symm ▸ c1)
      (a := off cb (32 * ((fs.take f).map coordRs).length)) (by
        rw [hlen]
        refine (BitVec.add_zero _).trans ?_
        show BinOp.apply .add .W64 (g1 36) (BinOp.apply .shl .W64 (g1 38) (BitVec.ofNat 64 5)) = _
        rw [shl5, add_eq, h36, h38]) (by decide) (by rw [hlen]; omega) fun y hy ↦
          ⟨_, List.mem_cons_self, hin y (by rw [hlen] at hy; exact hy)⟩
    have hrg : ((pk c117 atC 0 32).regions g2)[4]? = some (off cb (32 * ((fs.take f).map coordRs).length), 32) :=
      congrArg (fun x ↦ some (x, 32)) h60
    have hel : ∀ {st2 : MachineState}, Match ((pk c117 atC 0 32).envAt k g2 st1.data) w117.S0 st2.data →
        (∀ y, InRegions hb y → st2.data.dmem.get? y = st1.data.dmem.get? y) →
        CoordE st2.data.dmem (off cb (32 * ((fs.take f).map coordRs).length)) (coordRs fs[f]) hb := fun {st2} hm hs ↦ by
      have hwd : ∀ j < 4, UsizeAt st2.data.dmem (off (off cb (32 * ((fs.take f).map coordRs).length)) (8 * j))
          (g2 (65 + j)).toNat := fun j hj ↦ leafWord (st := st1) (v := .var (65 + j)) hm (List.all_eq_true.mp c4 _
            (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)) hrg
      have h0 := hwd 0 (by decide)
      rw [show off (off cb (32 * ((fs.take f).map coordRs).length)) (8 * 0) = _ from BitVec.add_zero _] at h0
      have hw' := hw.move hs
      rw [← e0, ← e1, ← e2, ← e3, ← hne 65 (by decide), ← hne 66 (by decide), ← hne 67 (by decide),
        ← hne 68 (by decide)] at hw'
      exact wOk_write hw' h0 (hwd 1 (by decide)) (hwd 2 (by decide)) (hwd 3 (by decide))
    have hRn : ∀ σ, noG σ [30, 31, 32, 33, 34, 35, 36] = true → ∀ d : MachineData,
        R (gOf σ ((pk c117 atC 0 32).envAt k g2 d)) ∧ Ri fp fs.length (gOf σ ((pk c117 atC 0 32).envAt k g2 d)) ∧
          gOf σ ((pk c117 atC 0 32).envAt k g2 d) 36 = cb := fun σ hσ d ↦
      Dep.go (js := [30, 31, 32, 33, 34, 35, 36]) (R := fun g ↦ R g ∧ Ri fp fs.length g ∧ g 36 = cb)
        (fun g g' h ⟨h1, h2, h3⟩ ↦ by
          refine ⟨hR g g' (fun j hj ↦ h j (by revert hj; revert j; decide)) h1, ?_⟩
          unfold Ri at h2 ⊢
          rw [h 34 (by decide), h 35 (by decide), h 36 (by decide)]
          exact ⟨h2, h3⟩) ⟨hRg, h34, h36⟩ hne hσ
    have hin1 : ((inc 38).eval ((pk c117 atC 0 32).envAt k g2 st1.data)).toNat = f + 1 :=
      inc_nat ((congrArg BitVec.toNat (hne 38 (by decide))).trans h38) (by omega)
    have hcond : ∀ {b}, (SBool.cmp .eq .W64 (inc 38) (.var 35)).eval ((pk c117 atC 0 32).envAt k g2 st1.data) = b →
        (f + 1 = fs.length ↔ b = true) := fun {b} hb ↦ by
      rw [DropForms.c_eq, hin1, show ((Sym.var 35).eval ((pk c117 atC 0 32).envAt k g2 st1.data)).toNat = fs.length from
        (congrArg BitVec.toNat (hne 35 (by decide))).trans h34.2] at hb
      subst hb
      simp
    refine At2.walk r.hp hB' (cuts := cuts) (jt := jumpTable code) w117 ⟨trivial, trivial, trivial⟩
      ⟨fun st2 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st2 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have hC := leaf_put (B := c513) (σ := []) (v := coordRs fs[f]) (G' := fun g ↦ R g ∧ Ri fp fs.length g ∧ g 36 = cb)
      coordE_movable (by decide) r (by omega) rfl rfl hB' h60 hm hpc c2 hQ (hel hm) (hRn [] (by decide) _)
    rw [← take_coords hlt, List.take_of_length_le (by omega)] at hC
    exact .done _ (.inl ⟨_, _, hC⟩)
  · exact absurd ((hcond hcd.1).mp (by omega)) Bool.false_ne_true
  · exact absurd ((hcond hcd.1).mpr rfl) (by omega)
  · have hC := leaf_put (B := c129) (σ := [(38, inc 38)]) (v := coordRs fs[f]) (G' := fun g ↦ R g ∧ Ri fp fs.length g ∧
      g 36 = cb ∧ (g 38).toNat = f + 1) coordE_movable (by decide) r (by omega) rfl rfl hB' h60 hm hpc c3 hQ (hel hm)
        ⟨(hRn _ (by decide) _).1, (hRn _ (by decide) _).2.1, (hRn _ (by decide) _).2.2, by
          rw [gOf_some (j := 38) (v := inc 38) rfl]; exact hin1⟩
    rw [← take_coords hlt] at hC
    exact ih (f + 1) (by omega) hC

/-- **A tuple**, from the head of the loop over the tuples. -/
theorem row_step (r : Rd z k T D X Qx) (hR : Dep [30, 31, 32, 33] R) (hmal : MallocSpec z.rt Sr)
    (hre : ReallocSpec z.rt Sr) (hfree : FreeSpec z.rt Sr) (hp3 : Placed ProverX64V3Clmul.Bus.LeafCoordVec3.code k3)
    (hSr : Sr + 336 ≤ z.S) {fs : List FormRs} (hrow : RowOk fs) {a : BitVec 64} (hri : RowIn D T a fs)
    (ha : off (g 30) (24 * (g 33).toNat) = a) (hA : AtF z k c68 (fun _ ↦ X) (fun g d ↦ R g ∧ Qx d) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ cb hc g', (cb ≠ 0 ∧ Al8 cb) ∧ AtF z k c513
      (fun _ ↦ (cb, 32 * fs.length) :: (hc ++ X)) (fun g d ↦ (R g ∧ (g 35).toNat = fs.length ∧ g 36 = cb) ∧
        (ArrAt CoordE 32 d cb (fs.map coordRs) hc ∧ Qx d)) g' st2) ∨ AllocStop st2) st := by
  have ck := k68
  rw [Bool.and_eq_true] at ck
  obtain ⟨hRg, hQ⟩ := AtO.fact hA
  obtain ⟨hin, fp, h8, h16, hfs⟩ := hri
  obtain ⟨⟨hp0, hp64⟩, -⟩ := id hrow
  obtain ⟨g1, hA', h60, hne, hU, -⟩ := r.open hA ck.1 (a := off a 8)
    (congrArg (off · 8) ((x24_eq (env := c68.envAt k g st.data) (.var 30) (.var 33)).trans ha)) (by decide)
    (hin.part (by decide) (by decide))
  have v0 := hU 0 _ (by decide) (by rw [show off (off a 8) 0 = _ from BitVec.add_zero _]; exact h8)
  have v8 := hU 8 _ (by decide) (by rw [off_off]; exact h16)
  have vs : ((Sym.bin .shl .W64 ldG (.lit 5)).eval ((pk c68 (p24 30 33) 8 16).envAt k g1 st.data)).toNat =
      32 * fs.length := by
    show (BinOp.apply .shl .W64 (ldG.eval _) (BitVec.ofNat 64 5)).toNat = _
    rw [shl5, v8, BitVec.toNat_ofNat]
    omega
  have hz : ∀ {b}, (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 ldG (.lit 5)) (.bin .shl .W64 ldG (.lit 5)))
      (.lit 0)).eval ((pk c68 (p24 30 33) 8 16).envAt k g1 st.data) = b → b = true → False := fun hb h ↦ by
    have := (null_nat hb vs).mpr h
    omega
  refine Eventually.bind (p := fun st1 ↦ ∃ g', AtF z k c82 (fun _ ↦ X) (fun g d ↦ (R g ∧ Ri fp fs.length g ∧
    (g 29).toNat = 32 * fs.length) ∧ Qx d) g' st1) ?_ fun st1 ⟨g2, hB⟩ ↦ ?_
  · refine At2.walk r.hp hA' (cuts := cuts) (jt := jumpTable code) w68 ⟨rfl, trivial, trivial, trivial, trivial⟩
      ⟨fun st1 ⟨_, hcd, _⟩ ↦ ?_, fun st1 ⟨_, hcd, _⟩ ↦ (hz hcd.2.1 rfl).elim, fun st1 ⟨_, hcd, _⟩ ↦
        (hz hcd.2.1 rfl).elim, fun st1 ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, r.leaf (B := c82) (σ := σ68) (G' := fun g ↦ R g ∧
          Ri fp fs.length g ∧ (g 29).toNat = 32 * fs.length) rfl hQ hA' h60 hm hpc ck.2 rfl ⟨hR.go hRg hne (by decide),
            ⟨(gOf_some (v := ldS) rfl).trans (BitVec.eq_of_toNat_eq v0), (congrArg BitVec.toNat (gOf_some (v := ldG)
              rfl)).trans v8⟩, (congrArg BitVec.toNat (gOf_some (v := .bin .shl .W64 ldG (.lit 5)) rfl)).trans vs⟩⟩,
                trivial⟩
    have hb := hcd.1
    simp only [SBool.eval, Bool.and_eq_true, Bool.not_eq_true'] at hb
    have hb := hb.1
    rw [DyingNext.cmp_ult, vs, show ((Sym.lit 9223372036854775800).eval _).toNat = 9223372036854775800 from
      BitVec.toNat_ofNat _ 64] at hb
    exact absurd (of_decide_eq_false hb) (by omega)
  clear hA hA' hU v0 v8 vs hz h60 hne hRg hQ ck
  -- the buffer
  have ck := k82
  rw [Bool.and_eq_true] at ck
  have h29 := (AtO.fact hB).1.2.2
  refine Eventually.bind (p := fun st2 ↦ ∃ g', AtF z k c84 (fun g ↦ mal (g 36) (32 * fs.length) ++ X) (fun g d ↦
    ((R g ∧ Ri fp fs.length g) ∧ (g 36 ≠ 0 → Al8 (g 36))) ∧ Qx d) g' st2) ?_ fun st2 ⟨g3, hC⟩ ↦ ?_
  · refine At2.walk r.hp hB (cuts := cuts) (jt := jumpTable code) w82 ⟨rfl, trivial⟩ ⟨fun st9 ⟨hm, _, hpc⟩ ↦
      AtO.alloc (sz := 32 * fs.length) r.hz hB hm hpc hmal (by rw [r.hF]; omega) (r.hF.symm ▸ ck.1)
        (r.hF.symm ▸ ck.2) ?_
        (by omega) (fun d2 ↦ ?_) fun d2 d ↦ ?_, trivial⟩
    · rw [show reg st9.data .rdi = _ from hm.regs .rdi _ g82]
      exact h29
    · have : gC [] [(.rax, 36)] [] (c82.envAt k g2 st1.data) d2 36 = reg d2 .rax := rfl
      rw [this]
    · intro g' hal ⟨⟨h1, h2, _⟩, h4⟩
      have hg : ∀ j, j ≠ 36 → g' j = g2 j := fun j hj ↦
        gC_gok [] [(.rax, 36)] [] _ d2 j (by simpa [exOf] using hj)
      refine ⟨⟨⟨hR g2 _ (fun j hj ↦ hg j (by rintro rfl; revert hj; decide)) h1, ?_⟩, hal⟩, h4⟩
      unfold Ri
      rw [hg 34 (by decide), hg 35 (by decide)]
      exact h2
  clear hB h29 ck
  have hal : g3 36 ≠ 0 → Al8 (g3 36) := by
    obtain ⟨-, ρ, H⟩ := hC.p
    exact (H.box _ fun _ _ _ ↦ rfl).1.2
  by_cases h0 : g3 36 = 0
  · refine At2.walk r.hp hC (cuts := cuts) (jt := jumpTable code) w84 ⟨trivial, trivial, rfl, trivial⟩
      ⟨fun st9 ⟨_, hcd, _⟩ ↦ ?_, fun st9 ⟨_, hcd, _⟩ ↦ ?_, fun st9 ⟨hm, _, hpc⟩ ↦ .done _ (.inr (allocStop_of hm hpc
        (.inr ⟨rfl, g84⟩))), trivial⟩
    all_goals
      have hb := hcd.2.1
      dsimp only at hb
      rw [sb_not, Bool.not_eq_true'] at hb
      exact (Bool.false_ne_true ((null_test (.var 36) hb).mp h0)).elim
  obtain ⟨cb, hcb⟩ : ∃ cb, g3 36 = cb := ⟨_, rfl⟩
  have hC : AtF z k c84 (fun _ ↦ (cb, 32 * fs.length) :: ([] ++ X)) (fun g d ↦ ((R g ∧ Ri fp fs.length g) ∧ g 36 = cb) ∧
      (ArrAt CoordE 32 d cb ((fs.take 0).map coordRs) [] ∧ Qx d)) g3 st2 := by
    refine ⟨hC.pc, hC.fixed, hC.wf, hC.m, hC.kept, hC.frame, hC.outer, hC.born, hC.p.1, hC.p.2.imp fun _ H ↦ ?_⟩
    have H : HeldO z (mal (g3 36) (32 * fs.length) ++ X) _ _ _ _ := H
    rw [hcb, mal_ne (hcb ▸ h0)] at H
    exact ⟨H.df, H.hole, H.frame, H.live, H.new, H.opn, fun d hd ↦
      let h := H.box d hd
      ⟨⟨h.1.1, hcb⟩, rfl, h.2⟩⟩
  have hal : Al8 cb := hcb ▸ hal h0
  have rr := Rd.arr (xs := (fs.take 0).map coordRs) (p := cb) (h := []) coordE_movable r (cap := fs.length)
    (by omega) (by rw [List.length_map, List.length_take]; omega)
  obtain ⟨⟨⟨hRg, h34⟩, h36⟩, hQ⟩ := AtO.fact hC
  refine At2.walk r.hp hC (cuts := cuts) (jt := jumpTable code) w84 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st9 ⟨_, hcd, _⟩ ↦ ?_, fun st9 ⟨hm, _, hpc⟩ ↦ ?_, fun st9 ⟨_, hcd, _⟩ ↦ ?_, trivial⟩
  · have := (null_nat (x := .var 35) hcd.1 h34.2).mpr rfl
    omega
  · have hD := rr.edge (B := c129) (σ := [(38, .lit 0)]) (G' := fun g ↦ R g ∧ Ri fp fs.length g ∧ g 36 = cb ∧
      (g 38).toNat = 0) rfl hC hm hpc k84 rfl ⟨hR.go hRg (fun _ _ ↦ rfl) (by decide), ⟨(gOf_cut rfl).trans h34.1,
        (congrArg BitVec.toNat (gOf_cut rfl)).trans h34.2⟩, (gOf_cut rfl).trans h36, (congrArg BitVec.toNat (gOf_some
          (v := .lit 0) rfl)).trans (BitVec.toNat_ofNat 0 64)⟩
    refine (row_loop r hR hmal hre hfree hp3 hSr hrow hfs (fs.length - 1) 0 (by omega) hD).mono fun _ h ↦ h.imp_left
      fun ⟨hc, g', h⟩ ↦ ⟨cb, hc, g', ⟨hcb ▸ h0, hal⟩, AtO.wk h fun _ h ↦ ⟨⟨h.1.1, h.1.2.1.2, h.1.2.2⟩, h.2⟩⟩
  · have hb := hcd.1
    dsimp only at hb
    rw [sb_not, Bool.not_eq_false'] at hb
    exact absurd ((null_test (.var 36) hb).mpr rfl) h0

end

#guard_axioms row_step

end ProverAsm.Bus.X64.LayoutOf.Tail.FromIter
