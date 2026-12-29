module

public import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Store
public import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Grow
public import ProverAsm.Runtime.X64.AllocStop
import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3.StepE
import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordFromIter

/-!
# One more coordinate in the sum

`push`: from the words of a coordinate (`c453`) to the head of the loop (`c349`) with the coordinate in the buffer. A
full buffer doubles first (`c457`, `c467`, `c473`). The one stop is a failed `realloc`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks off_off Same Al8 allocStop_of null_test inRegions_nil inRegions_one)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.DyingNext (gOf_some gOf_cut sb_not add_eq c_zero)
open ProverAsm.Model.Layout (Coord coordTerm)
open ProverX64V3Clmul.Bus.LeafCoordFromIter

@[expose] public section

/-- The sum's buffer, its capacity and its length. -/
def Bf (q : BitVec 64) (cap n : Nat) (g : Nat → BitVec 64) : Prop := g 39 = q ∧ (g 42).toNat = n ∧ (g 43).toNat = cap

/-- The entries that remain, after the place 50/51. -/
def Rm (D : DataMem) (T : List Blk) (rem : List Ent) (g : Nat → BitVec 64) : Prop :=
  (g 40).toNat = rem.length ∧ Cl D T (g 50) 0 (g 51).toNat rem

/-- The ghosts of the tuple and the form, with the sum's, and with those of the place. -/
def J0 : List Nat := [30, 31, 32, 33, 34, 35, 36, 38]
def J3 : List Nat := J0 ++ [39, 42, 43]
def J4 : List Nat := J3 ++ [40, 50, 51]

/-- The coordinate's place. -/
abbrev at42 : Sym := .bin .add .W64 (.var 39) (.bin .shl .W64 (.var 42) (.lit 5))

/-- Twice the capacity, and the new one. -/
abbrev dbl : Sym := .ite (.cmp .eq .W64 (.bin .and .W64 (.var 43) (.var 43)) (.lit 0)) (.lit 1)
  (.bin .add .W64 (.var 43) (.var 43))
abbrev newC : Sym := .ite (.not (.cmp .ult .W64 dbl (.lit 5))) dbl (.lit 4)

def σ481 : List (Nat × Sym) := [(42, inc 42), (41, .lit 1)]

sym_walk w453 := run code (jumpTable code) cuts c453.i c453.S
sym_walk w457 := run code (jumpTable code) cuts c457.i c457.S
sym_walk w467 := run code (jumpTable code) cuts c467.i c467.S
sym_walk w473 := run code (jumpTable code) cuts c473.i c473.S
sym_walk w481 := run code (jumpTable code) cuts (pk c481 at42 0 32).i (pk c481 at42 0 32).S

theorem k453 : (toOk 272 4 [1] c453 c481 [] w453.S0 && toOk 272 4 [1] c453 c457 [] w453.S0) = true := by decide +kernel
theorem k457 : toOk 272 4 [1] c457 c467 [(44, newC)] w457.S1 = true := by decide +kernel
theorem k467 : (callOk2 [] [(.rax, 64)] [] c467 c473 c473.rs.length w467.S0 [(0, 0, 272)] [] [] &&
    callCk 272 4 [1] c467 c473 [] [(.rax, 64)] [] w467.S0 [(0, 0, 272)] []) = true := by decide +kernel
theorem g467 : w467.S0.reg .rdi = some (.var 39) ∧ w467.S0.reg .rsi = some (.bin .shl .W64 (.var 44) (.lit 5)) := by
  decide +kernel
theorem k473 : toOk 272 4 [1] c473 c481 [(39, .var 64), (43, .var 44)] w473.S1 = true := by decide +kernel
theorem g473 : w473.S0.reg .rdi = some (.lit 8) := by decide +kernel
theorem k481 : (pkCk 272 c481 at42 0 32 && stCk c481 c349 at42 σ481 w481.S0) = true := by decide +kernel

end

public section

theorem shl5 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * x.toNat) := by
  have h := StackOffsets.Median3.shl5 x.toNat
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h

theorem Dep.sub {js js' : List Nat} {R : (Nat → BitVec 64) → Prop} (hR : Dep js R) (h : ∀ j ∈ js, j ∈ js') :
  Dep js' R :=
  fun g g' hg ↦ hR g g' fun j hj ↦ hg j (h j hj)

theorem dep_bf {R : (Nat → BitVec 64) → Prop} {q : BitVec 64} {cap n : Nat} (hR : Dep J0 R) :
    Dep J3 fun g ↦ R g ∧ Bf q cap n g := fun g g' h ⟨h1, h2⟩ ↦ by
  refine ⟨hR g g' (fun j hj ↦ h j (List.mem_append_left _ hj)) h1, ?_⟩
  unfold Bf at h2 ⊢
  rw [h 39 (by decide), h 42 (by decide), h 43 (by decide)]
  exact h2

theorem dep_rm {R : (Nat → BitVec 64) → Prop} {D : DataMem} {T : List Blk} {rem : List Ent} (hR : Dep J3 R) :
    Dep J4 fun g ↦ R g ∧ Rm D T rem g := fun g g' h ⟨h1, h2⟩ ↦ by
  refine ⟨hR g g' (fun j hj ↦ h j (List.mem_append_left _ hj)) h1, ?_⟩
  unfold Rm at h2 ⊢
  rw [h 40 (by decide), h 50 (by decide), h 51 (by decide)]
  exact h2

theorem dep_cw {t : Ent} : Dep [65, 66, 67, 68] (Cw t) := fun g g' h h1 d ↦ by
  rw [h 65 (by decide), h 66 (by decide), h 67 (by decide), h 68 (by decide)]
  exact h1 d

variable [Host] {z : Pm} {k cap Sr : Nat} {T : List Blk} {D : DataMem} {rest : List Blk} {Qr : DataMem → Prop}
  {R : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState} {rem : List Ent} {t : Ent}
  {q : BitVec 64} {cs : List Coord}

/-- **The capacity doubles.** -/
theorem newC_eq {env : Env} (h : (env.vars 43).toNat = cap) (h4 : 4 ≤ cap) (hc : cap < 4096) :
    (newC.eval env).toNat = 2 * cap ∧ dbl.eval env = BitVec.ofNat 64 (2 * cap) := by
  have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 43) (.var 43)) (.lit 0)).eval env = false := by
    rw [c_zero, show (Sym.var 43).eval env = env.vars 43 from rfl, h]
    exact decide_eq_false (by omega)
  have h2 : dbl.eval env = BitVec.ofNat 64 (2 * cap) := by
    simp only [Sym.eval, h1, Bool.false_eq_true, ite_false]
    rw [add_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, h, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, h2⟩
  have h3 : (SBool.not (.cmp .ult .W64 dbl (.lit 5))).eval env = true := by
    rw [sb_not]
    simp only [SBool.eval, h2]
    rw [show (Sym.lit 5).eval env = BitVec.ofNat 64 5 from rfl, DyingNext.cmp_ult,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  have h4 : newC.eval env = dbl.eval env := by
    show (if (SBool.not (.cmp .ult .W64 dbl (.lit 5))).eval env then _ else _) = _
    rw [h3]
    rfl
  rw [h4, h2, BitVec.toNat_ofNat]
  omega

omit [Host] in
theorem one_flag : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 1) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0) = false := by decide

/-- **The store**, in a buffer that is not full. -/
theorem s481 (r : Rd z k T D rest Qr) (hR : Dep J0 R) (hlt : cs.length < cap)
    (hA : AtF z k c481 (fun _ ↦ (q, 32 * cap) :: rest) (fun g d ↦ (((R g ∧ Bf q cap cs.length g) ∧ Rm D T rem g) ∧
      Cw t g) ∧ Bq q cs Qr d) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtF z k c349 (fun _ ↦ (q, 32 * cap) :: rest)
      (fun g d ↦ ((R g ∧ Bf q cap (cs.length + 1) g) ∧ (g 40).toNat = rem.length ∧ Flg g ∧
        Cl D T (g 50) 0 (g 51).toNat rem) ∧ Bq q (cs ++ [coordTerm t]) Qr d) g' st2) st := by
  have ck := k481
  rw [Bool.and_eq_true] at ck
  obtain ⟨⟨⟨⟨hRg, h39, h42, h43⟩, h40, hc⟩, hw⟩, hQ⟩ := AtO.fact hA
  obtain ⟨-, ρ, H⟩ := hA.p
  obtain ⟨-, hlt', he, hin, -⟩ := place_apart (cap := cap) (i := cs.length) (s := 32) H hlt (by decide)
  have hx : off (at42.eval (c481.envAt k g st.data)) 0 = off q (32 * cs.length) := by
    refine (BitVec.add_zero _).trans ?_
    show BinOp.apply .add .W64 (g 39) (BinOp.apply .shl .W64 (g 42) (BitVec.ofNat 64 5)) = _
    rw [shl5, add_eq, h39, h42]
  obtain ⟨g', hA', h60, hne⟩ := pk_open r.hz hA (r.hF.symm ▸ ck.1) hx (by decide) (by omega) fun y hy ↦
    ⟨_, List.mem_cons_self, hin y hy⟩
  refine At2.walk r.hp hA' (cuts := cuts) (jt := jumpTable code) w481 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦
    .done _ ⟨_, leaf_store (A := c481) (B := c349) (c := coordTerm t)
      (G' := fun g ↦ (R g ∧ Bf q cap (cs.length + 1) g) ∧
      (g 40).toNat = rem.length ∧ Flg g ∧ Cl D T (g 50) 0 (g 51).toNat rem) r hlt rfl rfl hA' h60 hm hpc ck.2 hQ
        (dep_cw g g' (fun j hj ↦ hne j (by rintro rfl; revert hj; decide)) hw) ?_⟩, trivial⟩
  refine ⟨⟨hR.go hRg hne (by decide), ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (gOf_cut rfl).trans ((hne 39 (by decide)).trans h39)
  · rw [gOf_some (j := 42) (v := inc 42) rfl]
    exact inc_big ((congrArg BitVec.toNat (hne 42 (by decide))).trans h42) (by omega)
  · exact (congrArg BitVec.toNat ((gOf_cut rfl).trans (hne 43 (by decide)))).trans h43
  · exact (congrArg BitVec.toNat ((gOf_cut rfl).trans (hne 40 (by decide)))).trans h40
  · unfold Flg
    rw [gOf_some (j := 41) (v := .lit 1) rfl]
    exact one_flag
  · rw [gOf_cut (j := 50) rfl, gOf_cut (j := 51) rfl, hne 50 (by decide), hne 51 (by decide)]
    exact hc

/-- **The buffer grows.** -/
theorem grow (r : Rd z k T D rest Qr) (hR : Dep J0 R) (hre : ReallocSpec z.rt Sr) (hSr : Sr + 272 ≤ z.S)
    (h4 : 4 ≤ cap) (hb : cap < 4096) (hcl : cs.length ≤ cap)
    (hA : AtF z k c457 (fun _ ↦ (q, 32 * cap) :: rest) (fun g d ↦ (((R g ∧ Bf q cap cs.length g) ∧ Rm D T rem g) ∧
      Cw t g) ∧ Bq q cs Qr d) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ p g', Al8 p ∧ AtF z k c481 (fun _ ↦ (p, 32 * (2 * cap)) :: rest)
      (fun g d ↦ (((R g ∧ Bf p (2 * cap) cs.length g) ∧ Rm D T rem g) ∧ Cw t g) ∧ Bq p cs Qr d) g' st2) ∨
      AllocStop st2) st := by
  have rb : Rd z k T D ((q, 32 * cap) :: rest) (Bq q cs Qr) := r.buf (by omega) hcl
  obtain ⟨⟨⟨⟨hRg, h39, h42, h43⟩, h40, hc⟩, hw⟩, hQ⟩ := AtO.fact hA
  obtain ⟨n1, n2⟩ := newC_eq (env := c457.envAt k g st.data) h43 h4 hb
  -- the new capacity
  refine Eventually.bind (p := fun st1 ↦ ∃ g', AtF z k c467 (fun _ ↦ (q, 32 * cap) :: rest)
    (fun g d ↦ ((R g ∧ (g 39 = q ∧ (g 42).toNat = cs.length ∧ (g 44).toNat = 2 * cap) ∧ Rm D T rem g ∧ Cw t g)) ∧
      Bq q cs Qr d) g' st1) ?_ fun st1 ⟨g1, hB⟩ ↦ ?_
  · refine At2.walk r.hp hA (cuts := cuts) (jt := jumpTable code) w457 ⟨trivial, trivial, trivial⟩
      ⟨fun st1 ⟨_, hcd, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, rb.edge (B := c467) (G' := fun g ↦ R g ∧
        (g 39 = q ∧ (g 42).toNat = cs.length ∧ (g 44).toNat = 2 * cap) ∧ Rm D T rem g ∧ Cw t g) rfl hA hm hpc k457 rfl
          ⟨hR.go hRg (fun _ _ ↦ rfl) (by decide), ⟨(gOf_cut rfl).trans h39, (congrArg BitVec.toNat (gOf_cut rfl)).trans
            h42, (congrArg BitVec.toNat (gOf_some (v := newC) rfl)).trans n1⟩, ⟨(congrArg BitVec.toNat (gOf_cut
              rfl)).trans h40, ?_⟩, dep_cw g _ (fun j hj ↦ gOf_cut ?_) hw⟩⟩, trivial⟩
    · have hb : (SBool.not (.cmp .ult .W64 dbl (.lit 288230376151711743))).eval (c457.envAt k g st.data) = true := by
        have := hcd.1
        simp only [SBool.eval, Bool.and_eq_true] at this
        exact this.1
      rw [sb_not] at hb
      simp only [SBool.eval, n2] at hb
      rw [show (Sym.lit 288230376151711743).eval (c457.envAt k g st.data) = BitVec.ofNat 64 288230376151711743 from rfl,
        DyingNext.cmp_ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hb
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hb
      omega
    · rw [gOf_cut (j := 50) rfl, gOf_cut (j := 51) rfl]
      exact hc
    · revert hj
      revert j
      decide
  clear hA n1 n2 h39 h42 h43 h40 hc hw hQ hRg
  -- `realloc`
  have ck := k467
  rw [Bool.and_eq_true] at ck
  obtain ⟨⟨hRg, ⟨h39, h42, h44⟩, ⟨h40, hc⟩, hw⟩, hQ⟩ := AtO.fact hB
  refine Eventually.bind (p := fun st2 ↦ (∃ g', AtF z k c473 (fun _ ↦ (q, 32 * cap) :: rest) (fun g _ ↦ g 64 = 0) g'
      st2) ∨ ∃ p g', AtF z k c473 (fun _ ↦ (p, 32 * (2 * cap)) :: rest) (fun g d ↦ ((R g ∧ ((g 42).toNat = cs.length ∧
        (g 44).toNat = 2 * cap) ∧ Rm D T rem g ∧ Cw t g) ∧ g 64 = p ∧ p ≠ 0 ∧ Al8 p) ∧
          (ArrAt CoordE 32 d p cs [] ∧ Qr d)) g' st2) ?_ fun st2 h ↦ ?_
  · refine At2.walk r.hp hB (cuts := cuts) (jt := jumpTable code) w467 ⟨rfl, trivial⟩ ⟨fun st9 ⟨hm, _, hpc⟩ ↦
      AtO.regrow (Qe := fun p d ↦ ArrAt CoordE 32 d p cs []) (G' := fun g ↦ R g ∧ ((g 42).toNat = cs.length ∧
        (g 44).toNat = 2 * cap) ∧ Rm D T rem g ∧ Cw t g) r.hz hB hm hpc hre (r.hF.symm ▸ hSr) (r.hF.symm ▸ ck.1)
        (r.hF.symm ▸ ck.2) rfl ((hm.regs .rdi _ g467.1).trans h39) ?_ (by omega) (fun d2 ↦ ?_) r.hL
        fun d d' p hd hs ↦ ?_, trivial⟩
    · refine (congrArg BitVec.toNat (hm.regs .rsi _ g467.2)).trans ?_
      show (BinOp.apply .shl .W64 (g1 44) (BitVec.ofNat 64 5)).toNat = _
      rw [shl5, h44, BitVec.toNat_ofNat]
      omega
    · have hg : ∀ j, j ≠ 64 → gC [] [(.rax, 64)] [] (c467.envAt k g1 st1.data) d2 j = g1 j := fun j hj ↦
        gC_gok [] [(.rax, 64)] [] _ d2 j (by simpa [exOf] using hj)
      refine ⟨hR g1 _ (fun j hj ↦ hg j (by rintro rfl; revert hj; decide)) hRg, ?_, ?_, dep_cw g1 _ (fun j hj ↦ hg j
        (by rintro rfl; revert hj; decide)) hw⟩
      · rw [hg 42 (by decide), hg 44 (by decide)]
        exact ⟨h42, h44⟩
      · unfold Rm
        rw [hg 40 (by decide), hg 50 (by decide), hg 51 (by decide)]
        exact ⟨h40, hc⟩
    · exact hd.move coordE_movable (fun i hi ↦ hs i (by omega)) fun _ h ↦ (inRegions_nil h).elim
  clear hB hQ
  rcases h with ⟨g2, hC⟩ | ⟨p, g2, hC⟩
  · refine At2.walk r.hp hC (cuts := cuts) (jt := jumpTable code) w473 ⟨rfl, trivial, trivial⟩
      ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (.inr (allocStop_of hm hpc (.inr ⟨rfl, g473⟩))), fun st1 ⟨_, hcd, _⟩ ↦ ?_,
        trivial⟩
    have h0 : g2 64 = 0 := by
      obtain ⟨-, ρ, H⟩ := hC.p
      exact H.box _ fun _ _ _ ↦ rfl
    exact Bool.noConfusion ((null_test (.var 64) hcd.1).mp h0)
  · have rp : Rd z k T D ((p, 32 * (2 * cap)) :: rest) (Bq p cs Qr) := r.buf (by omega) (by omega)
    obtain ⟨⟨⟨hRg, ⟨h42, h44⟩, ⟨h40, hc⟩, hw⟩, h64, hp0, hal⟩, -⟩ := AtO.fact hC
    refine At2.walk r.hp hC (cuts := cuts) (jt := jumpTable code) w473 ⟨rfl, trivial, trivial⟩
      ⟨fun st1 ⟨_, hcd, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (.inl ⟨p, _, hal, rp.edge (B := c481) (G' := fun g ↦
        ((R g ∧ Bf p (2 * cap) cs.length g) ∧ Rm D T rem g) ∧ Cw t g) rfl hC hm hpc k473 rfl
          ⟨⟨⟨hR.go hRg (fun _ _ ↦ rfl) (by decide), (gOf_some (v := .var 64) rfl).trans h64, (congrArg BitVec.toNat
            (gOf_cut rfl)).trans h42, (congrArg BitVec.toNat (gOf_some (v := .var 44) rfl)).trans h44⟩, (congrArg
              BitVec.toNat (gOf_cut rfl)).trans h40, ?_⟩, dep_cw g2 _ (fun j hj ↦ gOf_cut ?_) hw⟩⟩), trivial⟩
    · exact absurd (h64.symm.trans ((null_test (.var 64) hcd.1).mpr rfl)) hp0
    · rw [gOf_cut (j := 50) rfl, gOf_cut (j := 51) rfl]
      exact hc
    · revert hj
      revert j
      decide

/-- **One more coordinate.** -/
theorem push (r : Rd z k T D rest Qr) (hR : Dep J0 R) (hre : ReallocSpec z.rt Sr) (hSr : Sr + 272 ≤ z.S)
    (h4 : 4 ≤ cap) (hb : cs.length < 4096) (hcl : cs.length ≤ cap) (hal : Al8 q)
    (hA : AtF z k c453 (fun _ ↦ (q, 32 * cap) :: rest) (fun g d ↦ (((R g ∧ Bf q cap cs.length g) ∧ Rm D T rem g) ∧
      Cw t g) ∧ Bq q cs Qr d) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ p cap' g', Al8 p ∧ 4 ≤ cap' ∧ cs.length + 1 ≤ cap' ∧
      AtF z k c349 (fun _ ↦ (p, 32 * cap') :: rest) (fun g d ↦ ((R g ∧ Bf p cap' (cs.length + 1) g) ∧
        (g 40).toNat = rem.length ∧ Flg g ∧ Cl D T (g 50) 0 (g 51).toNat rem) ∧ Bq p (cs ++ [coordTerm t]) Qr d) g'
          st2) ∨ AllocStop st2) st := by
  have rb : Rd z k T D ((q, 32 * cap) :: rest) (Bq q cs Qr) := r.buf (by omega) hcl
  have ck := k453
  rw [Bool.and_eq_true] at ck
  have hG := (AtO.fact hA).1
  have ht : ∀ {b}, (SBool.not (.cmp .eq .W64 (.var 42) (.var 43))).eval (c453.envAt k g st.data) = b →
      (cs.length = cap ↔ b = false) := fun {b} hb ↦ by
    rw [sb_not, DropForms.c_eq] at hb
    have hb : (!decide ((g 42).toNat = (g 43).toNat)) = b := hb
    rw [hG.1.1.2.2.1, hG.1.1.2.2.2] at hb
    subst hb
    simp
  refine At2.walk r.hp hA (cuts := cuts) (jt := jumpTable code) w453 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have hlt : cs.length < cap := by
      have := (ht hcd.1).not.mpr (by decide)
      omega
    exact (s481 (t := t) (rem := rem) r hR hlt (rb.edge (B := c481) (σ := []) (G' := fun g ↦ ((R g ∧
      Bf q cap cs.length g) ∧ Rm D T rem g) ∧ Cw t g) rfl hA hm hpc ck.1 rfl hG)).mono fun _ ⟨g', h⟩ ↦
        .inl ⟨q, cap, g', hal, h4, hlt, h⟩
  · have he := (ht hcd.1).mpr rfl
    refine Eventually.bind (grow (t := t) (rem := rem) r hR hre hSr h4 (by omega) hcl (rb.edge (B := c457) (σ := [])
      (G' := fun g ↦ ((R g ∧ Bf q cap cs.length g) ∧ Rm D T rem g) ∧ Cw t g) rfl hA hm hpc ck.2 rfl hG)) fun st2 h ↦ ?_
    rcases h with ⟨p, g', hal', h⟩ | h
    · exact (s481 (t := t) (rem := rem) r hR (by omega) h).mono fun _ ⟨g', h⟩ ↦
        .inl ⟨p, 2 * cap, g', hal', by omega, by omega, h⟩
    · exact .done _ (.inr h)

end

#guard_axioms push

end ProverAsm.Bus.X64.LayoutOf.Tail.FromIter
