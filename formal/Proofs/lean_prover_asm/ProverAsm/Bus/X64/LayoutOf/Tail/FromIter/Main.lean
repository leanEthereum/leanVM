module

public import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Row
import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Keep
import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Cuts
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Row
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordFromIter

/-!
# `from_iter` meets its contract

`fromTo : FromTo AllocStop rt S`, from the placement of the code and of `drop_glue::<Vec<Coord>>`, and from `malloc`,
`realloc` and `free`. The code reads the trees of the forms and leaves them. In the proof the function has these blocks,
and at its return it gives them back with their bytes (`eff_keep`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (FormssAt FormssShape)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks off_off Al8 mal mal_ne allocStop_of null_test inRegions_nil
  inRegions_append leafWord)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.DyingNext (gOf_some gOf_cut sb_not mul_eq sub_eq)
open ProverAsm.Model.Layout (Coord)
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverX64V3Clmul.Bus.LeafCoordFromIter

@[expose] public section

/-- The header of a tuple's `Vec`, at its place, and that of the result. -/
def hW : List Write := [⟨4, 0, 8, .var 35⟩, ⟨4, 8, 8, .var 36⟩, ⟨4, 16, 8, .var 35⟩]
def rW : List Write := [⟨1, 0, 8, .var 31⟩, ⟨1, 8, 8, .var 32⟩, ⟨1, 16, 8, .var 31⟩]
def eW : List Write := [⟨1, 0, 8, .lit 0⟩, ⟨1, 8, 8, .lit 8⟩, ⟨1, 16, 8, .lit 0⟩]

/-- The number of the tuples, from the buffer's size. -/
abbrev numS : Sym := .bin .mul .W64 (.lit 12297829382473034411) (.bin .shr .W64 (.var 29) (.lit 3))

/-- The first tuple's place, and the size of the result's buffer. -/
abbrev szS : Sym := .bin .sub .W64 (.var 3) (.var 4)
def σE : List (Nat × Sym) := [(30, .var 4), (29, szS)]

def limR : List (Nat × Nat × Nat) := [(0, 0, 272), (1, 0, 24), (4, 0, 24)]

sym_walk w513 := run code (jumpTable code) cuts (pk c513 (p24 32 33) 0 24).i (pk c513 (p24 32 33) 0 24).S
sym_walk wE := run code (jumpTable code) (13 :: cuts) e0.i e0.S
sym_walk w23 := run code (jumpTable code) cuts c23.i c23.S

theorem k513 : (pkCk 272 c513 (p24 32 33) 0 24 && wrOk 272 c513 c68 (p24 32 33) 0 24 [(33, inc 33)] w513.S0 &&
    hW.all (wordOk [] [] (pk c513 (p24 32 33) 0 24).toCut (pk c513 (p24 32 33) 0 24).toCut w513.S0)) = true := by
  decide +kernel
theorem k513r : (retCk 272 4 [1] (pk c513 (p24 32 33) 0 24) w513.S1 limR && (hW ++ rW).all (wordOk [] []
    (pk c513 (p24 32 33) 0 24).toCut (pk c513 (p24 32 33) 0 24).toCut w513.S1)) = true := by decide +kernel
theorem kE : (retCk 272 4 [1] e0 wE.S0 [(0, 0, 272), (1, 0, 24)] && eW.all (wordOk [] [] e0.toCut e0.toCut wE.S0) &&
    callOk2 σE [(.rax, 32)] [] e0 c23 c23.rs.length wE.S2
      [(0, 0, 272)] [] [] &&
    callCk 272 4 [1] e0 c23 σE [(.rax, 32)] [] wE.S2
      [(0, 0, 272)] []) = true := by decide +kernel
theorem gE : wE.S2.reg .rdi = some (.bin .sub .W64 (.var 3) (.var 4)) := by decide +kernel
theorem k23 : toOk 272 4 [1] c23 c68 [(33, .lit 0), (31, numS)] w23.S1 = true := by decide +kernel
theorem g23 : w23.S0.reg .rdi = some (.lit 8) := by decide +kernel

/-- **The function's return**, with the coordinates `css` in the result. -/
def Rtn [Host] (z : Pm) (T : List Blk) (css : List (List Coord)) (st : MachineState) : Prop :=
  st.pc = retOf z.m0 ∧ rspOf st.data = rspOf z.m0 + 8#64 ∧ ∃ σ2 came,
    Eff z.rt z.S z.σ0 σ2 (InRegions z.wl) T (came ++ T) z.m0 st.data ∧ Eqs T z.m0.dmem st.data.dmem ∧
      VecE TupE 24 st.data.dmem (reg z.m0 .rdi) css came

end

public section

theorem numS_eq [Host] {env : Env} {n : Nat} (h : (env.vars 29).toNat = 24 * n) (hn : n ≤ 64) :
    (numS.eval env).toNat = n := by
  have h3 : (BinOp.apply .shr .W64 (env.vars 29) (BitVec.ofNat 64 3)).toNat = 3 * n := by
    have : BinOp.apply .shr .W64 (env.vars 29) (BitVec.ofNat 64 3) = env.vars 29 >>> 3 := by
      simp [BinOp.apply, low, ext, shiftCount, shiftMask]
    rw [this, BitVec.toNat_ushiftRight, h, Nat.shiftRight_eq_div_pow]
    omega
  show (BinOp.apply .mul .W64 (BitVec.ofNat 64 12297829382473034411) (BinOp.apply .shr .W64 (env.vars 29)
    (BitVec.ofNat 64 3))).toNat = n
  rw [mul_eq, BitVec.toNat_mul, h3, BitVec.toNat_ofNat]
  omega

/-- What is left of a list beside a sublist. -/
theorem sub_perm {α : Type} {l l' : List α} (h : l.Sublist l') : ∃ r, l'.Perm (l ++ r) := by
  induction h with
  | slnil => exact ⟨[], .rfl⟩
  | cons a _ ih => exact ih.elim fun r hp ↦ ⟨a :: r, (hp.cons a).trans List.perm_middle.symm⟩
  | cons_cons a _ ih => exact ih.elim fun r hp ↦ ⟨r, hp.cons a⟩

theorem loc_eqs {T : List Blk} {D : DataMem} : Loc T [] (Eqs T D) := fun _ _ hd h y hy ↦
  (hd y hy inRegions_nil).trans (h y hy)

theorem take_rows {fss : List (List FormRs)} {i : Nat} (h : i < fss.length) :
    coordsRs (fss.take (i + 1)) = coordsRs (fss.take i) ++ [fss[i].map coordRs] := by
  unfold coordsRs
  rw [List.take_succ_eq_append_getElem h, List.map_append, List.map_singleton]

variable [Host] {z : Pm} {k k3 Sr : Nat} {T : List Blk} {D : DataMem} {g : Nat → BitVec 64} {st : MachineState}
  {fss : List (List FormRs)} {a0 res : BitVec 64}

omit [Host] in
theorem tupE_movable : Movable TupE 24 := vecE_movable coordE_movable

/-- **The loop over the tuples**, from the tuple `i` to the return. -/
theorem rows_run (r : Rd z k T D T (Eqs T D)) (hmal : MallocSpec z.rt Sr) (hre : ReallocSpec z.rt Sr)
    (hfree : FreeSpec z.rt Sr) (hp3 : Placed ProverX64V3Clmul.Bus.LeafCoordVec3.code k3) (hSr : Sr + 336 ≤ z.S)
    (hD : D = z.m0.dmem) (hgv : z.gv = T) (hok : fss.length ≤ 64 ∧ ∀ r ∈ fss, RowOk r)
    (hrs : ∀ i (h : i < fss.length), RowIn D T (off a0 (24 * i)) fss[i]) (hal : Al8 res) : ∀ (n i : Nat) {hr : List Blk}
    {g : Nat → BitVec 64} {st : MachineState}, i + n + 1 = fss.length →
    AtF z k c68 (fun _ ↦ (res, 24 * fss.length) :: (hr ++ T)) (fun g d ↦ Ro a0 fss.length res i g ∧
      (ArrAt TupE 24 d res (coordsRs (fss.take i)) hr ∧ Eqs T D d)) g st →
    Eventually (step1 Host.exe) (fun st2 ↦ Rtn z T (coordsRs fss) st2 ∨ AllocStop st2) st := by
  have ck := k513
  simp only [Bool.and_eq_true] at ck
  obtain ⟨⟨c1, c2⟩, c3⟩ := ck
  have ck := k513r
  rw [Bool.and_eq_true] at ck
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro i hr g st hn hA
    have hlt : i < fss.length := by omega
    have hlen : (coordsRs (fss.take i)).length = i := by unfold coordsRs; rw [List.length_map, List.length_take]; omega
    have rr := Rd.arr (xs := coordsRs (fss.take i)) (p := res) (h := hr) tupE_movable r
      (cap := fss.length) (by omega) (by omega)
    obtain ⟨hR0, -⟩ := AtO.fact hA
    have hrow := hok.2 fss[i] (List.getElem_mem hlt)
    have hdR : Dep [30, 31, 32, 33] (Ro a0 fss.length res i) := fun g g' h h1 ↦ by
      unfold Ro at h1 ⊢
      rw [h 30 (by decide), h 31 (by decide), h 32 (by decide), h 33 (by decide)]
      exact h1
    refine Eventually.bind (row_step rr hdR hmal hre hfree hp3 hSr hrow (hrs i hlt) (by rw [hR0.1, hR0.2.2.2]) hA)
      fun st1 h ↦ ?_
    rcases h with ⟨cb, hc, g1, ⟨hcb0, hcba⟩, hB⟩ | h
    swap
    · exact .done _ (.inr h)
    have hB := AtO.wk (P' := fun g d ↦ (Ro a0 fss.length res i g ∧ (g 35).toNat = fss[i].length ∧ g 36 = cb) ∧
      ((ArrAt TupE 24 d res (coordsRs (fss.take i)) hr ∧ Eqs T D d) ∧ ArrAt CoordE 32 d cb (fss[i].map coordRs) hc))
      (AtO.prm (bl' := (res, 24 * fss.length) :: ((hr ++ (hc ++ [(cb, 32 * fss[i].length)])) ++ T)) hB
        (List.perm_iff_count.mpr fun y ↦ by simp only [List.count_append, List.count_cons, List.count_nil]; omega) rfl)
      fun d h ↦ ⟨h.1, h.2.2, h.2.1⟩
    obtain ⟨⟨⟨h30, h31, h32, h33⟩, h35, h36⟩, hQ, hrw⟩ := AtO.fact hB
    obtain ⟨-, ρ, H⟩ := hB.p
    obtain ⟨hr0, hbd, he, hin, -⟩ := place_apart (cap := fss.length) (i := i) (s := 24) H hlt (by decide)
    obtain ⟨g2, hB', h60, hne⟩ := pk_open (x := p24 32 33) (o := 0) (n := 24) r.hz hB (r.hF.symm ▸ c1)
      (a := off res (24 * (coordsRs (fss.take i)).length)) (by
        rw [hlen]
        refine (BitVec.add_zero _).trans ((x24_eq (env := c513.envAt k g1 st1.data) (.var 32) (.var 33)).trans ?_)
        show off (g1 32) (24 * (g1 33).toNat) = _
        rw [h32, h33]) (by decide) (by rw [hlen]; omega) fun y hy ↦
          ⟨_, List.mem_cons_self, hin y (by rw [hlen] at hy; exact hy)⟩
    have hrg : ((pk c513 (p24 32 33) 0 24).regions g2)[4]? =
        some (off res (24 * (coordsRs (fss.take i)).length), 24) := congrArg (fun x ↦ some (x, 24)) h60
    -- the tuple's header
    have hel : ∀ {st2 : MachineState} {S : SState}, Match ((pk c513 (p24 32 33) 0 24).envAt k g2 st1.data) S st2.data →
        hW.all (wordOk [] [] (pk c513 (p24 32 33) 0 24).toCut (pk c513 (p24 32 33) 0 24).toCut S) = true →
        (∀ y, InRegions (hc ++ [(cb, 32 * fss[i].length)]) y → st2.data.dmem.get? y = st1.data.dmem.get? y) →
        TupE st2.data.dmem (off res (24 * (coordsRs (fss.take i)).length)) (fss[i].map coordRs)
          (hc ++ [(cb, 32 * fss[i].length)]) := fun {st2 S} hm hw hs ↦ by
      have hwd : ∀ {o v}, (⟨4, o, 8, v⟩ : Write) ∈ hW → UsizeAt st2.data.dmem
          (off (off res (24 * (coordsRs (fss.take i)).length)) o)
            (v.eval ((pk c513 (p24 32 33) 0 24).envAt k g2 st1.data)).toNat := fun h ↦
        leafWord hm (List.all_eq_true.mp hw _ h) hrg
      have w1 := hwd (o := 0) (v := .var 35) (by simp [hW])
      have w2 := hwd (o := 8) (v := .var 36) (by simp [hW])
      have w3 := hwd (o := 16) (v := .var 35) (by simp [hW])
      have e35 : ((Sym.var 35).eval ((pk c513 (p24 32 33) 0 24).envAt k g2 st1.data)).toNat = fss[i].length :=
        (congrArg BitVec.toNat (hne 35 (by decide))).trans h35
      have e36 : (Sym.var 36).eval ((pk c513 (p24 32 33) 0 24).envAt k g2 st1.data) = cb :=
        (hne 36 (by decide)).trans h36
      rw [e35, show off (off res (24 * (coordsRs (fss.take i)).length)) 0 = _ from BitVec.add_zero _] at w1
      rw [e36] at w2
      rw [e35] at w3
      have hb : BufAt CoordE 32 st1.data.dmem fss[i].length cb (fss[i].map coordRs)
        (hc ++ [(cb, 32 * fss[i].length)]) :=
        ⟨⟨Nat.le_of_eq (List.length_map _), by have := hrow.1.2; omega, hcb0, hcba⟩, hc,
          by rw [bufB_ne (by have := hrow.1.1; omega)], hrw⟩
      exact ⟨_, _, ⟨w1, w2, by rw [List.length_map]; exact w3⟩, hb.move coordE_movable hs⟩
    have hin1 : ((inc 33).eval ((pk c513 (p24 32 33) 0 24).envAt k g2 st1.data)).toNat = i + 1 :=
      inc_nat ((congrArg BitVec.toNat (hne 33 (by decide))).trans h33) (by omega)
    have e31 := (congrArg BitVec.toNat (hne 31 (by decide))).trans h31
    have hcond : ∀ {b}, (SBool.not (.cmp .eq .W64 (inc 33) (.var 31))).eval
        ((pk c513 (p24 32 33) 0 24).envAt k g2 st1.data) = b → (i + 1 = fss.length ↔ b = false) := fun {b} hb ↦ by
      rw [sb_not, DropForms.c_eq, hin1, show
        ((Sym.var 31).eval ((pk c513 (p24 32 33) 0 24).envAt k g2 st1.data)).toNat =
        fss.length from e31] at hb
      subst hb
      simp
    refine At2.walk r.hp hB' (cuts := cuts) (jt := jumpTable code) w513 ⟨trivial, trivial, trivial⟩
      ⟨fun st2 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st2 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · exact absurd ((hcond hcd.1).mp (by omega)) (by decide)
  · -- the return
    obtain ⟨a1, a2, σ2, E, H2⟩ := AtO.ret r.hz hB' hm hpc (r.hF.symm ▸ ck.1)
    have hw := List.all_eq_true.mp ck.2
    have hW' : hW.all (wordOk [] [] (pk c513 (p24 32 33) 0 24).toCut (pk c513 (p24 32 33) 0 24).toCut w513.S1) = true :=
      List.all_eq_true.mpr fun w h ↦ hw w (List.mem_append_left _ h)
    obtain ⟨hE, hT⟩ := put_mem tupE_movable (by decide) r (by omega) H (H2.box _ fun _ _ _ ↦ rfl) hQ (hel hm hW')
    rw [← take_rows hlt, List.take_of_length_le (by omega)] at hE
    have hr1 : ((pk c513 (p24 32 33) 0 24).regions g2)[1]? = some (reg z.m0 .rdi, 24) :=
      congrArg (fun x ↦ some (x, 24)) (hB'.fixed.regs .rdi)
    have hwd : ∀ {o v}, (⟨1, o, 8, v⟩ : Write) ∈ rW → UsizeAt st2.data.dmem (off (reg z.m0 .rdi) o)
        (v.eval ((pk c513 (p24 32 33) 0 24).envAt k g2 st1.data)).toNat := fun h ↦
      leafWord hm (hw _ (List.mem_append_right _ h)) hr1
    have w1 := hwd (o := 0) (v := .var 31) (by simp [rW])
    have w2 := hwd (o := 8) (v := .var 32) (by simp [rW])
    have w3 := hwd (o := 16) (v := .var 31) (by simp [rW])
    rw [show ((Sym.var 31).eval ((pk c513 (p24 32 33) 0 24).envAt k g2 st1.data)).toNat = fss.length from e31] at w1 w3
    rw [show (Sym.var 32).eval ((pk c513 (p24 32 33) 0 24).envAt k g2 st1.data) = res from
      (hne 32 (by decide)).trans h32] at w2
    rw [show off (reg z.m0 .rdi) 0 = _ from BitVec.add_zero _] at w1
    have hl : (coordsRs fss).length = fss.length := List.length_map _
    refine .done _ (.inl ⟨a1, a2, σ2, (hr ++ (hc ++ [(cb, 32 * fss[i].length)])) ++ [(res, 24 * fss.length)],
      ?_, hD ▸ hT,
      fss.length, res, ⟨w1, w2, by rw [hl]; exact w3⟩, ⟨Nat.le_of_eq hl, by have := hok.1; omega, hr0,
        hal⟩, _, by rw [bufB_ne (by omega)], hE⟩)
    rw [hgv] at E
    refine ⟨E.frame, E.saved, E.df, E.hole, ?_, fun b hb a ha ↦ E.new b ?_ a ha⟩
    · obtain ⟨rl, h1, h2⟩ := E.live
      exact ⟨rl, h1, h2.trans (List.perm_iff_count.mpr fun y ↦ by
        simp only [List.count_append, List.count_cons, List.count_nil]; omega)⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      tauto
  · have hC := leaf_put (B := c68) (σ := [(33, inc 33)]) (v := fss[i].map coordRs) (G' := Ro a0 fss.length res (i + 1))
      tupE_movable (by decide) r (by omega) rfl rfl hB' h60 hm hpc c2 hQ (hel hm c3) ⟨(gOf_cut rfl).trans
        ((hne 30 (by decide)).trans h30), (congrArg BitVec.toNat (gOf_cut rfl)).trans e31, (gOf_cut rfl).trans
          ((hne 32 (by decide)).trans h32), (congrArg BitVec.toNat (gOf_some (v := inc 33) rfl)).trans hin1⟩
    rw [← take_rows hlt] at hC
    exact ih (i + 1) (by omega) hC
  · exact absurd ((hcond hcd.1).mpr rfl) (by omega)

/-- **The contract of `from_iter`.** Its one stop is a failed allocation. -/
theorem fromTo {rt : Runtime} {S : Nat} (hp : Placed code k)
    (hp3 : Placed ProverX64V3Clmul.Bus.LeafCoordVec3.code k3) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hS : Sr + 336 ≤ S) : FromTo AllocStop rt S := by
  intro fss s σ m ⟨hc, ⟨t, ht, hts⟩, h16, hsi, hdx, ⟨a, hfa⟩, hlv, hoff⟩
  have hok : fss.length ≤ 64 ∧ ∀ r ∈ fss, RowOk r := rows_ok t ht fss (by
    rcases hts with h | h <;> rw [h] <;> simp only [List.mem_cons, true_or, or_true])
  rw [show Kraken.label! fromLabel = Host.addrOf k from hp.label (j := 0) rfl]
  -- the trees are the function's
  obtain ⟨T, hT0⟩ : ∃ T : List Blk, T = s.blocks.dedup := ⟨_, rfl⟩
  have hTm : ∀ x, x ∈ T ↔ x ∈ s.blocks := fun x ↦ by rw [hT0]; exact List.mem_dedup
  have hsp : T.Subperm σ.live := List.subperm_of_subset (hT0 ▸ List.nodup_dedup s.blocks) fun x hx ↦
    hlv x ((hTm x).mp hx)
  obtain ⟨l1, hl2, hl3⟩ := hsp
  obtain ⟨r1, hl4⟩ := sub_perm hl3
  have hl1 : σ.live.Perm (T ++ r1) := hl4.trans (hl2.append_right _)
  have hT : Blks T := fun b hb ↦ by
    obtain ⟨-, -, h1, -, -, h2⟩ := hc.pre.2.2.1.2.2 b (hlv b ((hTm b).mp hb))
    exact ⟨h1, h2⟩
  have hc' : CallOk rt S σ (objAt m [(.rdi, 24)]) T m := ⟨hc.pre, hc.df, ⟨r1, hl1⟩, hc.rgs, hc.apart,
      fun a ⟨b, hb, h⟩ ↦ by
    obtain ⟨h1, h2⟩ := hoff a ⟨b, (hTm b).mp hb, h⟩
    refine ⟨h1, fun ⟨b', hb', h'⟩ ↦ h2 ?_⟩
    rw [show objAt m [(.rdi, 24)] = [(reg m .rdi, 24)] from rfl, List.mem_singleton] at hb'
    subst hb'
    exact h'⟩
  obtain ⟨r0, C⟩ := CallOk.pm (objs := [(.rdi, 24)]) (F := 272) (wl := [(reg m .rdi, 24)]) hc' (by omega) fun _ h ↦ h
  have hob := CallOk.obj (F := 272) (r0 := r0) (wr := [1]) (wl := [(reg m .rdi, 24)]) (objs := [(.rdi, 24)]) hc'
    fun r hr ↦ ⟨0, _, List.mem_singleton.mp hr, rfl, List.mem_singleton_self _⟩
  obtain ⟨s1, s2, s3, s4⟩ := C.stack
  have s1' : S ≤ (rspOf m).toNat := s1
  have s3' : 272 ≤ S := s3
  obtain ⟨z, hz⟩ : ∃ z, z = Pm.mk rt S 272 σ m [(reg m .rdi, 24)] T r0 := ⟨_, rfl⟩
  have s4' : z.base.toNat = (rspOf m).toNat - 272 := hz ▸ s4
  have hA : ∃ g0, AtF z k e0 (fun _ ↦ T) (fun _ d ↦ True ∧ Eqs T m.dmem d) g0 ⟨m, Host.addrOf k⟩ := by
    subst hz
    refine ⟨_, AtO.start (k := k) (syms := ["malloc", "realloc"]) (ret := 23) (ro := []) (cs := []) (bd := bd)
      (P := fun _ d ↦ True ∧ Eqs T m.dmem d) C hob (by simp [runtimeSyms]) (by simp [CstOk]) (fun q hq ↦ ?_)
      (by show 8 ≤ 272; decide) fun d' hd ↦ ⟨trivial, hd⟩⟩
    simp only [bd, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals
      refine align_ok (e := 4) (b := (Pm.mk rt S 272 σ m [(reg m .rdi, 24)] T r0).base) (Env.base_eq (n := 280) rfl)
        (by decide) ?_
      rw [off, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
  obtain ⟨g0, hA⟩ := hA
  have r : Rd z k T m.dmem T (Eqs T m.dmem) := ⟨hp, hz ▸ C, hz ▸ rfl, hT, loc_eqs, fun _ h ↦ h, fun _ h ↦ h⟩
  have zm : z.m0 = m := hz ▸ rfl
  have zrt : z.rt = rt := hz ▸ rfl
  have zS : z.S = S := hz ▸ rfl
  have hfin : Eventually (step1 Host.exe) (fun st2 ↦ Rtn z T (coordsRs fss) st2 ∨ AllocStop st2)
      ⟨m, Host.addrOf k⟩ := by
    have g3 : g0 3 = off s.buf.ptr (24 * fss.length) :=
      (hA.fixed.regs .rdx).trans ((congrArg (reg · .rdx) zm).trans hdx)
    have g4 : g0 4 = s.buf.ptr := (hA.fixed.regs .rsi).trans ((congrArg (reg · .rsi) zm).trans hsi)
    have hsz : (szS.eval (e0.envAt k g0 m)).toNat = 24 * fss.length := by
      show (BinOp.apply .sub .W64 (g0 3) (g0 4)).toNat = _
      rw [sub_eq, g3, g4, off, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      have := hok.1
      omega
    have hle : ∀ {K : Nat} {b}, K < 2 ^ 64 → (SBool.or (.cmp .ult .W64 szS (.lit K)) (.cmp .eq .W64 szS (.lit K))).eval
        (e0.envAt k g0 m) = b → (24 * fss.length ≤ K ↔ b = true) := fun {K b} hK hb ↦ by
      have e : (Sym.lit K).eval (e0.envAt k g0 m) = BitVec.ofNat 64 K := rfl
      have h1 : (SBool.cmp .ult .W64 szS (.lit K)).eval (e0.envAt k g0 m) = decide (24 * fss.length < K) := by
        rw [← hsz]
        simp only [SBool.eval]
        rw [DyingNext.cmp_ult, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hK]
      have h2 : (SBool.cmp .eq .W64 szS (.lit K)).eval (e0.envAt k g0 m) = decide (24 * fss.length = K) := by
        rw [DropForms.c_eq, hsz, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hK]
      have h3 : ((SBool.cmp .ult .W64 szS (.lit K)).eval (e0.envAt k g0 m) ||
        (SBool.cmp .eq .W64 szS (.lit K)).eval (e0.envAt k g0 m)) = b := hb
      rw [h1, h2] at h3
      subst h3
      rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
      omega
    have hz0 : ∀ {b}, (SBool.cmp .eq .W64 (.var 3) (.var 4)).eval (e0.envAt k g0 m) = b →
        (fss.length = 0 ↔ b = true) := fun {b} hb ↦ by
      rw [DropForms.c_eq] at hb
      have hb : decide ((g0 3).toNat = (g0 4).toNat) = b := hb
      subst hb
      rw [decide_eq_true_iff]
      refine ⟨fun h ↦ by rw [g3, g4, h]; exact congrArg BitVec.toNat (BitVec.add_zero _), fun h ↦ ?_⟩
      have h0 : (szS.eval (e0.envAt k g0 m)).toNat = 0 := by
        show (BinOp.apply .sub .W64 (g0 3) (g0 4)).toNat = 0
        rw [BitVec.eq_of_toNat_eq h, sub_eq, BitVec.sub_self]
        rfl
      omega
    have ck := kE
    simp only [Bool.and_eq_true] at ck
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := ck
    refine At2.walk hp hA (cuts := 13 :: cuts) (jt := jumpTable code) wE ⟨trivial, trivial, rfl, trivial, trivial⟩
      ⟨fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨_, hcd, _⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨_, hcd, _⟩ ↦ ?_,
        trivial⟩
    · -- no tuple
      have h0 : fss = [] := List.length_eq_zero_iff.mp ((hz0 hcd.1).mpr rfl)
      obtain ⟨a1, a2, σ2, E, H2⟩ := AtO.ret r.hz hA hm hpc (r.hF.symm ▸ c1)
      have hr1 : (e0.regions g0)[1]? = some (reg z.m0 .rdi, 24) :=
        congrArg (fun x ↦ some (x, 24)) (hA.fixed.regs .rdi)
      have hwd : ∀ {o v}, (⟨1, o, 8, v⟩ : Write) ∈ eW → UsizeAt st1.data.dmem (off (reg z.m0 .rdi) o)
          (v.eval (e0.envAt k g0 m)).toNat := fun h ↦ leafWord (st := ⟨m, Host.addrOf k⟩) hm
            (List.all_eq_true.mp c2 _ h) hr1
      have w1 := hwd (o := 0) (v := .lit 0) (by simp [eW])
      have w2 := hwd (o := 8) (v := .lit 8) (by simp [eW])
      have w3 := hwd (o := 16) (v := .lit 0) (by simp [eW])
      rw [show off (reg z.m0 .rdi) 0 = _ from BitVec.add_zero _] at w1
      rw [h0]
      refine .done _ (.inl ⟨a1, a2, σ2, [], ?_, zm.symm ▸ (H2.box _ fun _ _ _ ↦ rfl).2, 0, 8, ⟨w1, w2, w3⟩,
        ⟨by decide, by decide, by decide, by decide⟩, [], rfl, rfl⟩)
      rw [show z.gv = T from hz ▸ rfl] at E
      exact E
    · have h1 := (hle (by decide) hcd.1).mpr rfl
      have h2 := (hz0 hcd.2.1).not.mpr (by decide)
      omega
    · -- the result's buffer
      have h2 := (hz0 hcd.2.1).not.mpr (by decide)
      refine Eventually.bind (p := fun st2 ↦ ∃ g', AtF z k c23 (fun g ↦ mal (g 32) (24 * fss.length) ++ T) (fun g d ↦
        (g 30 = s.buf.ptr ∧ (g 29).toNat = 24 * fss.length ∧ (g 32 ≠ 0 → Al8 (g 32))) ∧ Eqs T m.dmem d) g' st2) ?_
        fun st2 ⟨g1, hB⟩ ↦ ?_
      · refine AtO.alloc (σs := σE) (sz := 24 * fss.length) r.hz hA hm hpc (zrt.symm ▸ hmal) (by rw [r.hF, zS]; omega)
          (r.hF.symm ▸ c3) (r.hF.symm ▸ c4) ?_ (by omega) (fun d2 ↦ ?_) fun d2 d ↦ ?_
        · rw [show reg st1.data .rdi = _ from hm.regs .rdi _ gE]
          exact hsz
        · have : gC σE [(.rax, 32)] [] (e0.envAt k g0 m) d2 32 = reg d2 .rax := rfl
          rw [this]
        · intro g' hal ⟨_, hd⟩
          exact ⟨⟨(gC_gok σE [(.rax, 32)] [] _ d2 30 rfl).trans g4,
            (congrArg BitVec.toNat (gC_gok σE [(.rax, 32)] [] _ d2 29 rfl)).trans hsz, hal⟩, hd⟩
      by_cases h0 : g1 32 = 0
      · refine At2.walk hp hB (cuts := cuts) (jt := jumpTable code) w23 ⟨rfl, trivial, trivial⟩
          ⟨fun st9 ⟨hm, _, hpc⟩ ↦ .done _ (.inr (allocStop_of hm hpc (.inr ⟨rfl, g23⟩))), fun st9 ⟨_, hcd, _⟩ ↦ ?_,
            trivial⟩
        exact Bool.noConfusion ((null_test (.var 32) hcd.1).mp h0)
      obtain ⟨res, hres⟩ : ∃ res, g1 32 = res := ⟨_, rfl⟩
      have hB : AtF z k c23 (fun _ ↦ (res, 24 * fss.length) :: ([] ++ T)) (fun g d ↦ ((g 30 = s.buf.ptr ∧
          (g 29).toNat = 24 * fss.length ∧ (g 32 ≠ 0 → Al8 (g 32))) ∧ g 32 = res) ∧
            (ArrAt TupE 24 d res (coordsRs (fss.take 0)) [] ∧ Eqs T m.dmem d)) g1 st2 := by
        refine ⟨hB.pc, hB.fixed, hB.wf, hB.m, hB.kept, hB.frame, hB.outer, hB.born, hB.p.1, hB.p.2.imp fun _ H ↦ ?_⟩
        have H : HeldO z (mal (g1 32) (24 * fss.length) ++ T) _ _ _ _ := H
        rw [hres, mal_ne (hres ▸ h0)] at H
        exact ⟨H.df, H.hole, H.frame, H.live, H.new, H.opn, fun d hd ↦
          let h := H.box d hd
          ⟨⟨h.1, hres⟩, rfl, h.2⟩⟩
      obtain ⟨⟨⟨g30, g29, hal⟩, g32⟩, hQ⟩ := AtO.fact hB
      have rr := Rd.arr (xs := coordsRs (fss.take 0)) (p := res) (h := []) tupE_movable r
        (cap := fss.length) (by omega) (Nat.zero_le _)
      refine At2.walk hp hB (cuts := cuts) (jt := jumpTable code) w23 ⟨rfl, trivial, trivial⟩
        ⟨fun st9 ⟨_, hcd, _⟩ ↦ absurd ((null_test (.var 32) hcd.1).mpr rfl) h0, fun st9 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
      refine rows_run (a0 := s.buf.ptr) (res := res) r (zrt.symm ▸ hmal) (zrt.symm ▸ hre) (zrt.symm ▸ hfree) hp3
        (zS.symm ▸ hS) (congrArg (·.dmem) zm.symm) (hz ▸ rfl) hok
        (rows_in hT (fun x hx ↦ (hTm x).mpr hx) hfa) (hres ▸ hal h0) (fss.length - 1) 0 (by omega)
        (rr.edge (B := c68) (σ := [(33, .lit 0), (31, numS)]) (G' := Ro s.buf.ptr fss.length res 0)
          rfl hB hm hpc k23 rfl
          ⟨(gOf_cut rfl).trans g30, (congrArg BitVec.toNat (gOf_some (v := numS) rfl)).trans (numS_eq g29 hok.1),
            (gOf_cut rfl).trans g32, (congrArg BitVec.toNat (gOf_some (v := .lit 0) rfl)).trans
              (BitVec.toNat_ofNat 0 64)⟩)
    · have h1 := (hle (by decide) hcd.1).not.mpr (by decide)
      have := hok.1
      omega
  refine hfin.mono fun st2 h ↦ h.imp_left fun ⟨a1, a2, σ2, came, E, hE, hv⟩ ↦ ?_
  subst hz
  exact ⟨a1, a2, σ2, came, eff_keep E hE, hv⟩

end

#guard_axioms fromTo

end ProverAsm.Bus.X64.LayoutOf.Tail.FromIter
