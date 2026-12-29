module

public import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Push
public import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Empty
import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordFromIter

/-!
# A form becomes a coordinate

- `s502`: a sum with one coordinate gives this coordinate, and its buffer goes;
- `sum_loop`: the loop after the first coefficient that is not zero;
- `form_run`: from a form's root to the store of its coordinate (`Don`). The one stop is a failed allocation.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks off_off Al8 mal mal_ne allocStop_of null_test inRegions_nil inRegions_one
  inRegions_append leafWord)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.DyingNext (gOf_some gOf_cut)
open ProverAsm.Bus.X64.LayoutOf.Tail.EmptyDrop (emptyTo)
open ProverAsm.Model.Layout (Coord coordTerm)
open ProverX64V3Clmul.Bus.LeafCoordFromIter

@[expose] public section

/-- The coordinates of the entries. -/
def cT (rem : List Ent) : List Coord := (rem.filter fun t ↦ t.2 != 0).map coordTerm

/-- One coordinate alone, or the sum of the coordinates. -/
def clC : List Coord → Coord
  | [c] => c
  | cs => .sum cs

/-- **The coordinate `c` is ready**: its words in the ghosts 65 to 68, its blocks beside the others. -/
def Don [Host] (z : Pm) (k : Nat) (rest : List Blk) (Qr : DataMem → Prop) (R : (Nat → BitVec 64) → Prop) (c : Coord)
    (st : MachineState) : Prop :=
  (∃ hb w0 w1 w2 w3 g, AtF z k c117 (fun _ ↦ hb ++ rest) (fun g d ↦ (R g ∧ g 65 = w0 ∧ g 66 = w1 ∧ g 67 = w2 ∧
    g 68 = w3) ∧ (WOk c w0 w1 w2 w3 hb d ∧ Qr d)) g st) ∨ AllocStop st

/-- The one coordinate's words. -/
def σ508 : List (Nat × Sym) := [(65, .load 4 0 8), (66, .load 4 8 8), (67, .load 4 16 8), (68, .load 4 24 8)]

/-- The words of the `Vec` that is dropped. -/
def wsV : List Write := [fw 24 (.var 43), fw 32 (.var 39), fw 40 (.lit 0)]

def σ313 : List (Nat × Sym) := [(43, .lit 4), (42, .lit 1), (41, .lit 1)]

sym_walk w502 := run code (jumpTable code) cuts (pk c502 (.var 39) 0 32).i (pk c502 (.var 39) 0 32).S
sym_walk w508 := run code (jumpTable code) cuts c508.i c508.S
sym_walk w511 := run code (jumpTable code) cuts c511.i c511.S
sym_walk w311 := run code (jumpTable code) cuts c311.i c311.S
sym_walk w313 := run code (jumpTable code) cuts (pk c313 (.var 39) 0 32).i (pk c313 (.var 39) 0 32).S
sym_walk w313n := run code (jumpTable code) cuts c313.i c313.S

theorem k502 : (pkCk 272 c502 (.var 39) 0 32 && rdOk 272 c502 c508 (.var 39) 0 32 σ508 w502.S0) = true := by
  decide +kernel
theorem k508 : (callOk2 [] [] [] c508 c511 c511.rs.length w508.S0 [(0, 0, 272)] [] [] &&
    callCk 272 4 [1] c508 c511 [] [] [] w508.S0 [(0, 0, 272)] [] && rsOk 272 4 c508 &&
    wsV.all (wordOk [] [] c508.toCut c508.toCut w508.S0)) = true := by decide +kernel
theorem g508 : w508.S0.reg .rdi = some (.ptr 0 (24 : Nat)) := by decide +kernel
theorem k511 : toOk 272 4 [1] c511 c117 [] w511.S0 = true := by decide +kernel
theorem k311 : (callOk2 [] [(.rax, 39)] [] c311 c313 c313.rs.length w311.S0 [(0, 0, 272)] [] [] &&
    callCk 272 4 [1] c311 c313 [] [(.rax, 39)] [] w311.S0 [(0, 0, 272)] []) = true := by decide +kernel
theorem g311 : w311.S0.reg .rdi = some (.lit 128) := by decide +kernel
theorem k313 : (pkCk 272 c313 (.var 39) 0 32 && stCk c313 c349 (.var 39) σ313 w313.S1) = true := by decide +kernel
theorem g313 : w313n.S0.reg .rdi = some (.lit 8) := by decide +kernel

end

public section

theorem cT_nz {t : Ent} {rem : List Ent} (h : t.2 ≠ 0) : cT (t :: rem) = coordTerm t :: cT rem := by
  simp [cT, h]

theorem cT_z {t : Ent} {rem : List Ent} (h : t.2 = 0) : cT (t :: rem) = cT rem := by simp [cT, h]

theorem clC_sum {cs : List Coord} (h : cs.length ≠ 1) : clC cs = .sum cs := by
  unfold clC
  split
  · exact absurd rfl h
  · rfl

variable [Host] {z : Pm} {k k3 cap Sr : Nat} {T : List Blk} {D : DataMem} {rest : List Blk} {Qr : DataMem → Prop}
  {R : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState} {q : BitVec 64} {c : Coord}

/-- **A sum with one coordinate.** -/
theorem s502 (r : Rd z k T D rest Qr) (hR : Dep J0 R) (hfree : FreeSpec z.rt Sr)
    (hp3 : Placed ProverX64V3Clmul.Bus.LeafCoordVec3.code k3) (hSr : Sr + 336 ≤ z.S) (h0 : 0 < cap)
    (hA : AtF z k c502 (fun _ ↦ (q, 32 * cap) :: rest) (fun g d ↦ (R g ∧ Bf q cap 1 g) ∧ Bq q [c] Qr d) g st) :
    Eventually (step1 Host.exe) (Don z k rest Qr R c) st := by
  have rb : Rd z k T D ((q, 32 * cap) :: rest) (Bq q [c] Qr) := r.buf h0 h0
  have ck := k502
  rw [Bool.and_eq_true] at ck
  obtain ⟨⟨hRg, h39, h42, h43⟩, hQ⟩ := AtO.fact hA
  obtain ⟨-, ρ, H⟩ := hA.p
  obtain ⟨-, hlt, he, hin, -⟩ := place_apart (cap := cap) (i := 0) (s := 32) H h0 (by decide)
  obtain ⟨g1, hA', h60, hne⟩ := pk_open (x := .var 39) (o := 0) (n := 32) r.hz hA (r.hF.symm ▸ ck.1)
    (a := off q (32 * 0))
    (congrArg (off · 0) h39) (by decide) (by omega) fun y hy ↦ ⟨_, List.mem_cons_self, hin y hy⟩
  obtain ⟨h1, h2, e, hE, -⟩ := hQ.1
  obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp e.symm
  have hb : ((pk c502 (.var 39) 0 32).regions g1)[4]? = some (off q (32 * 0), 32) := congrArg (fun x ↦ some (x, 32)) h60
  have hbs : ((pk c502 (.var 39) 0 32).envAt k g1 st.data).base 4 = off q (32 * 0) :=
    Env.base_eq (env := (pk c502 (.var 39) 0 32).envAt k g1 st.data) hb
  have hld : ∀ o, o + 8 ≤ 32 → UsizeAt st.data.dmem (off q o) ((Sym.load 4 o 8).eval
      ((pk c502 (.var 39) 0 32).envAt k g1 st.data)).toNat := fun o ho ↦ by
    have := usizeAt_load (env := (pk c502 (.var 39) 0 32).envAt k g1 st.data) (r := 4) (o := o) fun i hi ↦ by
      rw [hbs, off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hA'.wf.mapped 4 _ 32 hb (o + i) (by omega)
    rw [hbs, show off q (32 * 0) = q from BitVec.add_zero q] at this
    exact this
  have hw := wOk_read hE (by have := hld 0 (by decide); rwa [show off q 0 = q from BitVec.add_zero q] at this)
    (hld 8 (by decide)) (hld 16 (by decide)) (hld 24 (by decide))
  -- the coordinate's words
  refine Eventually.bind (p := fun st1 ↦ ∃ g', AtF z k c508 (fun _ ↦ (q, 32 * cap) :: rest) (fun g d ↦ ((R g ∧
    Bf q cap 1 g) ∧ ∀ d, WOk c (g 65) (g 66) (g 67) (g 68) [] d) ∧ Bq q [c] Qr d) g' st1) ?_ fun st1 ⟨g2, hB⟩ ↦ ?_
  · refine At2.walk r.hp hA' (cuts := cuts) (jt := jumpTable code) w502 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦
      .done _ ⟨_, rb.leaf (B := c508) (G' := fun g ↦ (R g ∧ Bf q cap 1 g) ∧ ∀ d, WOk c (g 65) (g 66) (g 67) (g 68) [] d)
        rfl hQ hA' h60 hm hpc ck.2 rfl ⟨⟨hR.go hRg hne (by decide),
          (gOf_cut rfl).trans ((hne 39 (by decide)).trans h39),
          (congrArg BitVec.toNat ((gOf_cut rfl).trans (hne 42 (by decide)))).trans h42,
          (congrArg BitVec.toNat ((gOf_cut rfl).trans (hne 43 (by decide)))).trans h43⟩, fun d ↦
            hw.move fun _ h ↦ (inRegions_nil h).elim⟩⟩, trivial⟩
  clear hA hA' hbs hld hw hb h60 hne
  -- the drop
  obtain ⟨⟨⟨hRg, h39, h42, h43⟩, hw⟩, hQ⟩ := AtO.fact hB
  have cl := k508
  simp only [Bool.and_eq_true] at cl
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := cl
  refine Eventually.bind (p := fun st2 ↦ ∃ g', AtF z k c511 (fun _ ↦ rest) (fun g d ↦ (R g ∧ ∀ d,
    WOk c (g 65) (g 66) (g 67) (g 68) [] d) ∧ Qr d) g' st2) ?_ fun st2 ⟨g3, hC⟩ ↦ ?_
  · refine At2.walk r.hp hB (cuts := cuts) (jt := jumpTable code) w508 ⟨rfl, trivial⟩ ⟨fun st9 ⟨hm, _, hpc⟩ ↦ ?_,
      trivial⟩
    have hb0 := hB.reg0 (r.hF.symm ▸ c3)
    have hrdi : reg st9.data .rdi = off z.base 24 :=
      reg_ptr hm 24 g508 (Env.base_eq (env := c508.envAt k g2 st1.data) hb0)
    refine (AtO.callC (B := c511) (Stp := fun _ ↦ False) (bl' := fun _ _ ↦ rest) (P' := fun _ g d ↦ (R g ∧ ∀ d,
      WOk c (g 65) (g 66) (g 67) (g 68) [] d) ∧ Qr d) (rest := rest) r.hz hB hm hpc
      (emptyTo (S := Sr + 64) hp3 hfree (Nat.le_refl _) cap q) (r.hF.symm ▸ c1) (r.hF.symm ▸ c2) (by rw [r.hF]; omega)
      (by rw [bufB_ne (by omega)]; exact .rfl) (fun a h ↦ (inRegions_nil h).elim) (fun hsp b hb ↦ ?_)
      (List.pairwise_singleton _ _) (fun a h ↦ (inRegions_nil h).elim) (fun σ H _ ↦ ?_)
      fun σ came d2 H hc ↦ ?_).mono fun _ h ↦ h.elim (fun ⟨_, g', h⟩ ↦ ⟨g', h⟩) False.elim
    · rw [List.mem_singleton] at hb
      subst hb
      obtain ⟨n1, n2⟩ := Pm.Ok.slot_off r.hz (Sc := Sr + 64) (o := 24) (n := 24) hsp (by rw [r.hF]; omega) (by decide)
        (by rw [r.hF]; decide) (by decide)
      rw [hrdi]
      exact ⟨by show 0 < 24; decide, n1, fun a ha ↦ ⟨.inl (n2 a ha).1, (n2 a ha).2⟩⟩
    · rw [hrdi]
      have hwd : ∀ {o v}, fw o v ∈ wsV → UsizeAt st9.data.dmem (off z.base o)
        (v.eval (c508.envAt k g2 st1.data)).toNat :=
        fun h ↦ leafWord hm (List.all_eq_true.mp c4 _ h) hb0
      have w1 := hwd (o := 24) (v := .var 43) (by simp [wsV])
      have w2 := hwd (o := 32) (v := .var 39) (by simp [wsV])
      have w3 := hwd (o := 40) (v := .lit 0) (by simp [wsV])
      rw [show ((Sym.var 43).eval (c508.envAt k g2 st1.data)).toNat = cap from h43] at w1
      rw [show (Sym.var 39).eval (c508.envAt k g2 st1.data) = q from h39] at w2
      exact ⟨w1, by rw [off_off]; exact w2, by rw [off_off]; exact w3⟩
    · have hc : came = [] := hc
      subst hc
      refine ⟨.rfl, fun hs d hd ↦ ⟨?_, ?_⟩⟩
      · rw [show gC [] [] [] (c508.envAt k g2 st1.data) d2 = g2 from funext fun _ ↦ rfl]
        exact ⟨hRg, hw⟩
      · refine r.hL _ d (fun a ha _ ↦ (hd a ha inRegions_nil).trans (hs a ha ?_)) (H.box _ fun _ _ _ ↦ rfl).2.2
        exact fun ⟨_, h, _⟩ ↦ nomatch h
  · obtain ⟨hG, -⟩ := AtO.fact hC
    refine At2.walk r.hp hC (cuts := cuts) (jt := jumpTable code) w511 ⟨trivial, trivial⟩ ⟨fun st3 ⟨hm, _, hpc⟩ ↦
      .done _ (.inl ⟨[], _, _, _, _, _, AtO.wk (r.edge (B := c117) (σ := []) (G' := fun g ↦ R g ∧ ∀ d,
        WOk c (g 65) (g 66) (g 67) (g 68) [] d) rfl hC hm hpc k511 rfl hG) fun d h ↦ ⟨⟨h.1.1, rfl, rfl, rfl, rfl⟩,
          h.1.2 d, h.2⟩⟩), trivial⟩

/-- **The loop after the first coordinate.** -/
theorem sum_loop (r : Rd z k T D rest Qr) (hR : Dep J0 R) (hre : ReallocSpec z.rt Sr) (hfree : FreeSpec z.rt Sr)
    (hp3 : Placed ProverX64V3Clmul.Bus.LeafCoordVec3.code k3) (hSr : Sr + 336 ≤ z.S) : ∀ (rem : List Ent)
    {q : BitVec 64} {cap : Nat} {cs : List Coord} {g : Nat → BitVec 64} {st : MachineState}, (∀ t ∈ rem, TermOk t) →
    cs.length ≤ cap → 4 ≤ cap → Al8 q → cs.length + rem.length ≤ 4096 →
    AtF z k c349 (fun _ ↦ (q, 32 * cap) :: rest) (fun g d ↦ ((R g ∧ Bf q cap cs.length g) ∧
      (g 40).toNat = rem.length ∧ Flg g ∧ Cl D T (g 50) 0 (g 51).toNat rem) ∧ Bq q cs Qr d) g st →
    Eventually (step1 Host.exe) (Don z k rest Qr R (clC (cs ++ cT rem))) st := by
  intro rem
  induction rem with
  | nil => ?_
  | cons t rem ih => ?_
  all_goals
    intro q cap cs g st hok hcl h4 hal hn hA
    have rb : Rd z k T D ((q, 32 * cap) :: rest) (Bq q cs Qr) := r.buf (by omega) hcl
    have hlt : q ≠ 0 ∧ cap < 2 ^ 59 := by
      obtain ⟨-, ρ, H⟩ := hA.p
      obtain ⟨h0, h, -⟩ := place_apart (cap := cap) (i := 0) (s := 32) H (by omega) (by decide)
      exact ⟨h0, by omega⟩
    have h42 := (AtO.fact hA).1.1.2.2.1
    refine Eventually.bind (s349 rb (((dep_bf (q := q) (cap := cap) (n := cs.length) hR).and (n := 40)).sub (by decide))
      (AtO.wk hA fun _ h ↦ ⟨⟨⟨h.1.1, h.1.2.1⟩, h.1.2⟩, h.2⟩)) fun st1 h ↦ ?_
  · rcases h with ⟨-, h1, g', h⟩ | ⟨-, h1, g', h⟩ | ⟨h, -⟩
    · rw [h42] at h1
      rw [show cT [] = [] from rfl, List.append_nil, clC_sum h1]
      refine .done _ (.inl ⟨[(q, 32 * cap)], _, _, _, _, g', AtO.wk h fun d ⟨⟨⟨⟨h1, h2, h3, h4⟩, _⟩,
        h5, h6, h7, h8⟩, h9,
        h10⟩ ↦ ⟨⟨h1, rfl, rfl, rfl, rfl⟩, ⟨by rw [h5]; rfl, by rw [h8]; exact h3, ⟨?_, ?_, ?_, ?_⟩, [], ?_, ?_⟩, h10⟩⟩)
      · rw [h6, h4]; exact hcl
      · rw [h6, h4]; omega
      · rw [h7, h2]; exact hlt.1
      · rw [h7, h2]; exact hal
      · rw [h6, h4, h7, h2, bufB_ne (by omega)]; rfl
      · rw [h7, h2]; exact h9
    · rw [h42] at h1
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp h1
      exact s502 r hR hfree hp3 hSr (by omega) (AtO.wk h fun _ h ↦ ⟨h.1.1, h.2⟩)
    · exact absurd rfl h
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, g', h⟩
    · cases h
    · cases h
    refine Eventually.bind (ent_step rb kE2 (dep_bf (q := q) (cap := cap) (n := cs.length) hR)
      (by decide) (by decide) h)
      fun st2 ⟨t', rem', e, h⟩ ↦ ?_
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    rw [List.length_cons] at hn
    rcases h with ⟨h0, g2, h⟩ | ⟨h0, g2, h⟩
    · rw [cT_z h0]
      exact ih (fun t ht ↦ hok t (List.mem_cons_of_mem _ ht)) hcl h4 hal (by omega) h
    · refine Eventually.bind (parse rb kP2 h0 (hok t List.mem_cons_self) (dep_rm (D := D) (T := T) (rem := rem) (dep_bf
        (q := q) (cap := cap) (n := cs.length) hR)) (by decide) (by decide) h) fun st3 ⟨g3, h⟩ ↦ ?_
      refine Eventually.bind (push r hR hre (by omega) h4 (by omega) hcl hal h) fun st4 h ↦ ?_
      rcases h with ⟨p, cap', g4, hal', h4', hcl', h⟩ | h
      · have hl : (cs ++ [coordTerm t]).length = cs.length + 1 := by rw [List.length_append, List.length_singleton]
        have := ih (cs := cs ++ [coordTerm t]) (fun t ht ↦ hok t (List.mem_cons_of_mem _ ht))
          (by omega) h4' hal' (by omega)
          (by rw [hl]; exact h)
        rwa [List.append_assoc, List.singleton_append, ← cT_nz h0] at this
      · exact .done _ (.inr h)

/-- **The first coordinate** goes into a new buffer. -/
theorem s311 (r : Rd z k T D rest Qr) (hR : Dep J0 R) (hmal : MallocSpec z.rt Sr) (hre : ReallocSpec z.rt Sr)
    (hfree : FreeSpec z.rt Sr) (hp3 : Placed ProverX64V3Clmul.Bus.LeafCoordVec3.code k3) (hSr : Sr + 336 ≤ z.S)
    {rem : List Ent} {t : Ent} (hok : ∀ t ∈ rem, TermOk t) (hn : rem.length < 4096)
    (hA : AtF z k c311 (fun _ ↦ rest) (fun g d ↦ ((R g ∧ Rm D T rem g) ∧ Cw t g) ∧ Qr d) g st) :
    Eventually (step1 Host.exe) (Don z k rest Qr R (clC (coordTerm t :: cT rem))) st := by
  have ck := k311
  rw [Bool.and_eq_true] at ck
  refine Eventually.bind (p := fun st1 ↦ ∃ g', AtF z k c313 (fun g ↦ mal (g 39) 128 ++ rest) (fun g d ↦ (((R g ∧
    Rm D T rem g) ∧ Cw t g) ∧ (g 39 ≠ 0 → Al8 (g 39))) ∧ Qr d) g' st1) ?_ fun st1 ⟨g1, hB⟩ ↦ ?_
  · refine At2.walk r.hp hA (cuts := cuts) (jt := jumpTable code) w311 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦
      AtO.alloc (sz := 128) r.hz hA hm hpc hmal (by rw [r.hF]; omega) (r.hF.symm ▸ ck.1)
        (r.hF.symm ▸ ck.2) ?_ (by decide)
        (fun d2 ↦ ?_) fun d2 d ↦ ?_, trivial⟩
    · rw [show reg st1.data .rdi = _ from hm.regs .rdi _ g311]
      exact BitVec.toNat_ofNat 128 64
    · have : gC [] [(.rax, 39)] [] (c311.envAt k g st.data) d2 39 = reg d2 .rax := rfl
      rw [this]
    · intro g' hal ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have hg : ∀ j, j ≠ 39 → g' j = g j := fun j hj ↦
        gC_gok [] [(.rax, 39)] [] _ d2 j (by simpa [exOf] using hj)
      refine ⟨⟨⟨⟨hR g _ (fun j hj ↦ hg j (by rintro rfl; revert hj; decide)) h1, ?_⟩, dep_cw g _ (fun j hj ↦ hg j
        (by rintro rfl; revert hj; decide)) h3⟩, hal⟩, h4⟩
      unfold Rm
      rw [hg 40 (by decide), hg 50 (by decide), hg 51 (by decide)]
      exact h2
  clear hA ck
  by_cases h0 : g1 39 = 0
  · refine At2.walk r.hp hB (cuts := cuts) (jt := jumpTable code) w313n ⟨rfl, trivial, trivial⟩
      ⟨fun st2 ⟨hm, _, hpc⟩ ↦ .done _ (.inr (allocStop_of hm hpc (.inr ⟨rfl, g313⟩))), fun st2 ⟨_, hcd, _⟩ ↦ ?_,
        trivial⟩
    exact Bool.noConfusion ((null_test (.var 39) hcd.1).mp h0)
  obtain ⟨q, hq⟩ : ∃ q, g1 39 = q := ⟨_, rfl⟩
  have hB : AtF z k c313 (fun _ ↦ (q, 32 * 4) :: rest) (fun g d ↦ ((((R g ∧ Rm D T rem g) ∧ Cw t g) ∧
      (g 39 ≠ 0 → Al8 (g 39))) ∧ g 39 = q) ∧ Bq q [] Qr d) g1 st1 := by
    refine ⟨hB.pc, hB.fixed, hB.wf, hB.m, hB.kept, hB.frame, hB.outer, hB.born, hB.p.1, hB.p.2.imp fun _ H ↦ ?_⟩
    have H : HeldO z (mal (g1 39) 128 ++ rest) _ _ _ _ := H
    rw [hq, mal_ne (hq ▸ h0)] at H
    exact ⟨H.df, H.hole, H.frame, H.live, H.new, H.opn, fun d hd ↦
      let h := H.box d hd
      ⟨⟨h.1, hq⟩, rfl, h.2⟩⟩
  have rb : Rd z k T D ((q, 32 * 4) :: rest) (Bq q [] Qr) := r.buf (by decide) (by decide)
  have ck := k313
  rw [Bool.and_eq_true] at ck
  obtain ⟨⟨⟨⟨⟨hRg, h40, hc⟩, hw⟩, hal⟩, h39⟩, hQ⟩ := AtO.fact hB
  have hal : Al8 q := hq ▸ hal h0
  obtain ⟨-, ρ, H⟩ := hB.p
  obtain ⟨-, hlt, he, hin, -⟩ := place_apart (cap := 4) (i := 0) (s := 32) H (by decide) (by decide)
  obtain ⟨g2, hB', h60, hne⟩ := pk_open (x := .var 39) (o := 0) (n := 32) r.hz hB (r.hF.symm ▸ ck.1)
    (a := off q (32 * 0))
    (congrArg (off · 0) h39) (by decide) (by omega) fun y hy ↦ ⟨_, List.mem_cons_self, hin y hy⟩
  refine At2.walk r.hp hB' (cuts := cuts) (jt := jumpTable code) w313 ⟨rfl, trivial, trivial⟩
    ⟨fun st2 ⟨_, hcd, _⟩ ↦ ?_, fun st2 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · exact absurd ((hne 39 (by decide)).symm.trans ((null_test (.var 39) hcd.1).mpr rfl)) h0
  · refine sum_loop r hR hre hfree hp3 hSr rem (q := q) (cap := 4) (cs := [coordTerm t]) hok (by simp) (by decide) hal
      (by rw [List.length_singleton]; omega) (leaf_store (A := c313) (B := c349) (σ := σ313)
        (cs := []) (c := coordTerm t)
        (G' := fun g ↦ (R g ∧ Bf q 4 1 g) ∧ (g 40).toNat = rem.length ∧ Flg g ∧ Cl D T (g 50) 0 (g 51).toNat rem) r
          (by decide) rfl rfl hB' h60 hm hpc ck.2 hQ
            (dep_cw g1 g2 (fun j hj ↦ hne j (by rintro rfl; revert hj; decide)) hw)
            ⟨⟨hR.go hRg hne (by decide), (gOf_cut rfl).trans ((hne 39 (by decide)).trans h39), ?_, ?_⟩, ?_, ?_, ?_⟩)
    · rw [gOf_some (j := 42) (v := .lit 1) rfl]
      exact BitVec.toNat_ofNat 1 64
    · rw [gOf_some (j := 43) (v := .lit 4) rfl]
      exact BitVec.toNat_ofNat 4 64
    · exact (congrArg BitVec.toNat ((gOf_cut rfl).trans (hne 40 (by decide)))).trans h40
    · unfold Flg
      rw [gOf_some (j := 41) (v := .lit 1) rfl]
      exact one_flag
    · rw [gOf_cut (j := 50) rfl, gOf_cut (j := 51) rfl, hne 50 (by decide), hne 51 (by decide)]
      exact hc

/-- The empty sum. -/
theorem don_zero (hA : AtF z k c117 (fun _ ↦ rest) (fun g d ↦ (R g ∧ Zro g) ∧ Qr d) g st) :
    Don z k rest Qr R (.sum []) st :=
  .inl ⟨[], _, _, _, _, g, AtO.wk hA fun d ⟨⟨h1, h5, h6, h7, h8⟩, h9⟩ ↦ ⟨⟨h1, rfl, rfl, rfl, rfl⟩, ⟨by rw [h5]; rfl,
    by rw [h8]; rfl, by rw [h6, h7]; exact ⟨⟨by decide, by decide, by decide, by decide⟩, [], rfl, rfl⟩⟩, h9⟩⟩

/-- **The search for the first coordinate**, at an entry. -/
theorem first_loop (r : Rd z k T D rest Qr) (hR : Dep J0 R) (hmal : MallocSpec z.rt Sr) (hre : ReallocSpec z.rt Sr)
    (hfree : FreeSpec z.rt Sr) (hp3 : Placed ProverX64V3Clmul.Bus.LeafCoordVec3.code k3) (hSr : Sr + 336 ≤ z.S) :
    ∀ (rem : List Ent) {g : Nat → BitVec 64} {st : MachineState}, (∀ t ∈ rem, TermOk t) → rem.length ≤ 4096 →
      AtF z k c147 (fun _ ↦ rest) (fun g d ↦ ((R g ∧ (g 40).toNat = rem.length) ∧ Nx D T rem g) ∧ Qr d) g st →
      Eventually (step1 Host.exe) (Don z k rest Qr R (clC (cT rem))) st := by
  intro rem
  induction rem with
  | nil =>
    intro g st _ _ hA
    obtain ⟨_, _, e, -⟩ := (AtO.fact hA).1.2
    cases e
  | cons t rem ih =>
    intro g st hok hn hA
    rw [List.length_cons] at hn
    refine Eventually.bind (ent_step r kE1 hR (by decide) (by decide) hA) fun st2 ⟨t', rem', e, h⟩ ↦ ?_
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    rcases h with ⟨h0, g2, h⟩ | ⟨h0, g2, h⟩
    · rw [cT_z h0]
      refine Eventually.bind (s_ed r ((hR.and (n := 40) (v := rem.length)).sub (by decide)) (AtO.wk h fun _ h ↦
        ⟨⟨⟨h.1.1, h.1.2.1⟩, h.1.2⟩, h.2⟩)) fun st3 h ↦ ?_
      rcases h with ⟨rfl, g3, h⟩ | ⟨-, g3, h⟩
      · exact .done _ (don_zero (AtO.wk h fun _ h ↦ ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩))
      · exact ih (fun t ht ↦ hok t (List.mem_cons_of_mem _ ht)) (by omega) h
    · rw [cT_nz h0]
      have hd : Dep (J0 ++ [40, 50, 51]) fun g ↦ R g ∧ Rm D T rem g := fun g g' h ⟨h1, h2⟩ ↦ by
        refine ⟨hR g g' (fun j hj ↦ h j (List.mem_append_left _ hj)) h1, ?_⟩
        unfold Rm at h2 ⊢
        rw [h 40 (by decide), h 50 (by decide), h 51 (by decide)]
        exact h2
      exact Eventually.bind (parse r kP1 h0 (hok t List.mem_cons_self) hd (by decide) (by decide) h) fun st3 ⟨g3, h⟩ ↦
        s311 r hR hmal hre hfree hp3 hSr (fun t ht ↦ hok t (List.mem_cons_of_mem _ ht)) (by omega) h

/-- **From a form's root to its coordinate.** -/
theorem form_run (r : Rd z k T D rest Qr) (hR : Dep J0 R) (hmal : MallocSpec z.rt Sr) (hre : ReallocSpec z.rt Sr)
    (hfree : FreeSpec z.rt Sr) (hp3 : Placed ProverX64V3Clmul.Bus.LeafCoordVec3.code k3) (hSr : Sr + 336 ≤ z.S)
    {rem : List Ent} (hok : ∀ t ∈ rem, TermOk t) (hn : rem.length ≤ 4096)
    (hA : AtF z k lz (fun _ ↦ rest) (fun g d ↦ (R g ∧ (g 40).toNat = rem.length ∧ (rem ≠ [] → Flg g ∧
      Dn D T (g 44) (g 45).toNat rem)) ∧ Qr d) g st) :
    Eventually (step1 Host.exe) (Don z k rest Qr R (clC (cT rem))) st := by
  refine Eventually.bind (s_lz r ((hR.and (n := 40) (v := rem.length)).sub (by decide)) (AtO.wk hA fun _ h ↦
    ⟨⟨⟨h.1.1, h.1.2.1⟩, h.1.2⟩, h.2⟩)) fun st1 h ↦ ?_
  rcases h with ⟨rfl, g1, h⟩ | ⟨-, g1, h⟩
  · exact .done _ (don_zero (AtO.wk h fun _ h ↦ ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩))
  · exact first_loop r hR hmal hre hfree hp3 hSr rem hok hn h

end

#guard_axioms form_run

end ProverAsm.Bus.X64.LayoutOf.Tail.FromIter
