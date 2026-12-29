module

public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Flushes
import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutTableTable3

/-!
# `drop_glue::<[Table]>` on the six tables

`dropTablesTo`: the contract, from the placement of the function, of `drop_glue::<Flushes>` and of
`drop_glue::<[Form]>`, and from `free`. The loop's register is the number of the table, so each of its six rounds has
its own cuts. A round (`tab_step`) frees the names, their buffer and the padding's, then calls the drop of the
`Flushes`.

The words of the six tables are in the slice, which the function only reads; `TabV` is what they say, and `TabBd` is the
part of a table that lies in its heap blocks.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.TablesDrop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage (inRange_base)
open ProverAsm.Bus.X64.LayoutTables (TableAt TableShape)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks off_off inRegions_append inRegions_nil scratchRet_of_scratch)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.DyingNext (gOf_some gOf_cut)
open ProverAsm.Bus.X64.LayoutOf.Tail.FlushesDrop (flushesLabel flushesTo)
open ProverAsm.Model.Layout.Verifier (FormRs TableRs tablesRs)
open ProverX64V3Clmul.Verifier.LayoutTableTable3

@[expose] public section

/-! ## A table's words and blocks -/

/-- What the words of a table say, and the heap blocks of its names and tuples. -/
structure TabV where
  cn : Nat
  pn : BitVec 64
  cp : Nat
  pp : BitVec 64
  c1 : Nat
  p1 : BitVec 64
  c2 : Nat
  p2 : BitVec 64
  hn : List Blk
  f1 : List Blk
  f2 : List Blk

/-- The blocks of the pushes and of the pulls. -/
def TabV.b1 (v : TabV) : List Blk := v.f1 ++ bufB v.p1 24 v.c1
def TabV.b2 (v : TabV) : List Blk := v.f2 ++ bufB v.p2 24 v.c2

/-- The blocks. -/
def TabV.blocks (v : TabV) : List Blk :=
  v.hn ++ bufB v.pn 24 v.cn ++ (bufB v.pp 24 v.cp ++ (v.b1 ++ v.b2))

/-- The words at `a`. -/
def TabHd (d : DataMem) (a : BitVec 64) (t : TableRs) (v : TabV) : Prop :=
  HdrAt d a v.cn v.pn t.columns.length ∧ UsizeAt d (off a 24) v.cp ∧ UsizeAt d (off a 32) v.pp.toNat ∧
    HdrAt d (off a 48) v.c1 v.p1 t.flushes.push.length ∧ HdrAt d (off a 72) v.c2 v.p2 t.flushes.pull.length

/-- They make sense. -/
def TabOk (t : TableRs) (v : TabV) : Prop :=
  HdrOk v.cn v.pn t.columns.length ∧ HdrOk v.c1 v.p1 t.flushes.push.length ∧ HdrOk v.c2 v.p2 t.flushes.pull.length

/-- The tuples in their blocks. -/
def RowBd (t : TableRs) (v : TabV) (d : DataMem) : Prop :=
  ArrAt RowE 24 d v.p1 t.flushes.push v.f1 ∧ ArrAt RowE 24 d v.p2 t.flushes.pull v.f2

/-- The table in its blocks. -/
def TabBd (t : TableRs) (v : TabV) (d : DataMem) : Prop := ArrAt StrE 24 d v.pn t.columns v.hn ∧ RowBd t v d

/-- The tables of a list. -/
def Bds (L : List (TableRs × TabV)) (d : DataMem) : Prop := ∀ x ∈ L, TabBd x.1 x.2 d

/-! ## The checks -/

/-- The cuts' directives. -/
def cuts : List Nat := [15, 21, 41, 46, 48, 54, 60]

/-- The words of the table `t` that this function reads. -/
def σh (t : Nat) : List (Nat × Sym) := (List.range 5).map fun i ↦ (30 + i, .load 1 (104 * t + 8 * i) 8)

/-- The first name. -/
def σf (t : Nat) : List (Nat × Sym) :=
  (49, .bin .add .W64 (.load 1 (104 * t + 8) 8) (.lit 8)) :: (41, .load 1 (104 * t + 16) 8) :: σh t

/-- The test of the names' number. -/
abbrev noName (t : Nat) : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.load 1 (104 * t + 16) 8) (.load 1 (104 * t + 16) 8)) (.lit 0)

/-- The check of a round's head. -/
def headCk (t : Nat) : Bool :=
  match run code (jumpTable code) cuts (hd1 t).i (hd1 t).S with
  | some [⟨[(d0, true)], _, .ret _⟩, ⟨[(c0, true), _], S0, .at i0⟩, ⟨[(c1, false), _], S1, .at i1⟩] =>
    decide (d0 = .cmp .eq .W64 (.var 4) (.lit t) ∧ c0 = noName t ∧ c1 = noName t ∧ i0 = (c48 t).i ∧ i1 = (nh t).i) &&
      (toOk 96 3 [] (hd1 t) (c48 t) (σh t) S0 && toOk 96 3 [] (hd1 t) (nh t) (σf t) S1)
  | _ => false

/-- The check of the call of the drop of the `Flushes`. -/
def callFl (t : Nat) : Bool :=
  match run code (jumpTable code) cuts (c15 t).i (c15 t).S with
  | some [⟨[], S0, .call l i⟩] =>
    decide (l = flushesLabel ∧ i = (hd (t + 1)).i ∧ (c15 t).ret = (hd (t + 1)).i ∧
      S0.reg .rdi = some (.ptr 1 ((104 * t + 48 : Nat) : Int))) && goOk 96 3 [] (c15 t) (hd (t + 1)) [] S0
  | _ => false

/-- The check of the loop's end. -/
def lastCk : Bool :=
  match run code (jumpTable code) cuts (hd 6).i (hd 6).S with
  | some [⟨[(d0, true)], S0, .ret a⟩, ⟨[(d1, false)], _, .stuck _⟩] =>
    decide (d0 = .cmp .eq .W64 (.var 4) (.lit 6) ∧ d1 = .cmp .eq .W64 (.var 4) (.lit 6) ∧ a = .var 16) &&
      retCk 96 3 [] (hd 6) S0 [(0, 0, 96)]
  | _ => false

theorem ckE : oneCk code cuts 96 3 [] e0 (hd 0) [] = true := by decide +kernel
theorem ckH : ∀ t < 6, headCk t = true := by decide +kernel
theorem ckO : ∀ t < 6, toOk 96 3 [] (nh t) (op t) σname (nh t).S = true := by decide +kernel
theorem ckR : ∀ t < 6, roundCk code cuts 96 3 [] (op t) (fr t) (c48 t) (nh t) σnext (.load 3 0 8) (.load 3 8 8) =
    true := by decide +kernel
theorem ckN : ∀ t < 6, optCk code cuts 96 3 [] (c48 t) (c54 t) (c54 t) (.var 30) (.var 31) = true := by decide +kernel
theorem ckP : ∀ t < 6, optCk code cuts 96 3 [] (c54 t) (c15 t) (c60 t) (.var 33) (.var 34) = true := by decide +kernel
theorem ckJ : ∀ t < 6, oneCk code cuts 96 3 [] (c60 t) (c15 t) [] = true := by decide +kernel
theorem ckF : ∀ t < 6, callFl t = true := by decide +kernel
theorem ckZ : lastCk = true := by decide +kernel

/-- The words of the table in the ghosts. -/
def Wd (v : TabV) (n : Nat) (g : Nat → BitVec 64) : Prop :=
  (g 30).toNat = v.cn ∧ g 31 = v.pn ∧ (g 32).toNat = n ∧ (g 33).toNat = v.cp ∧ g 34 = v.pp

end

public section

theorem wd_low {v : TabV} {n : Nat} : Low (Wd v n) := fun g g' h hw ↦ by
  unfold Wd at hw ⊢
  rw [h 30 (by decide), h 31 (by decide), h 32 (by decide), h 33 (by decide), h 34 (by decide)]
  exact hw

theorem loc_row {t : TableRs} {v : TabV} (h : TabOk t v) : Loc (v.b1 ++ v.b2) [] (RowBd t v) :=
  (loc_arr0 rowE_movable h.2.1.1).and (loc_arr0 rowE_movable h.2.2.1)

theorem loc_tab {t : TableRs} {v : TabV} (h : TabOk t v) : Loc v.blocks [] (TabBd t v) :=
  (loc_arr0 strE_movable h.1.1).and ((loc_row h).sub fun _ h ↦ inRegions_append.mpr (.inr h))

theorem loc_bds {L : List (TableRs × TabV)} (h : ∀ x ∈ L, TabOk x.1 x.2) : Loc (L.flatMap (·.2.blocks)) [] (Bds L) :=
  fun d d' hd hb x hx ↦ loc_tab (h x hx) d d' (fun a ha hn ↦ hd a (by
    obtain ⟨b, hb, ha⟩ := ha
    exact ⟨b, List.mem_flatMap.mpr ⟨x, hx, hb⟩, ha⟩) hn) (hb x hx)

/-- The tables of the slice, by their words and blocks. -/
theorem tabs_of {d : DataMem} {a : BitVec 64} : ∀ (ts : List TableRs) (ss : List TableShape) (t : Nat),
    ss.length = ts.length → (∀ i (h : i < ts.length) (h' : i < ss.length),
      TableAt d (off a (104 * (t + i))) ts[i] ss[i]) →
    ∃ L : List (TableRs × TabV), L.map (·.1) = ts ∧ (L.flatMap (·.2.blocks)).Perm (ss.flatMap TableShape.blocks) ∧
      (∀ i (h : i < L.length), TabHd d (off a (104 * (t + i))) L[i].1 L[i].2) ∧ (∀ x ∈ L, TabOk x.1 x.2) ∧ Bds L d
  | [], [], _, _, _ => ⟨[], rfl, .rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _),
    fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  | t0 :: ts, s0 :: ss, t, hl, h => by
    have h0 := h 0 (Nat.succ_pos _) (Nat.succ_pos _)
    obtain ⟨hb, ⟨cp, pp, hc, h1, h2, e, ⟨cn, pn, w1, okn, hn, en, hEn⟩, x1, x2, ⟨c1, p1, u1, ok1, f1, e1, hE1⟩,
      ⟨c2, p2, v1, ok2, f2, e2, hE2⟩⟩, hp⟩ := tabAt_of h0
    subst en e1 e2 e
    obtain ⟨L, r1, r2, r3, r4, r5⟩ := tabs_of ts ss (t + 1) (Nat.succ.inj hl) fun i hi hi' ↦ by
      have := h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hi')
      rw [show t + (i + 1) = t + 1 + i by omega] at this
      exact this
    let v : TabV := ⟨cn, pn, cp, pp, c1, p1, c2, p2, hn, f1, f2⟩
    refine ⟨(t0, v) :: L, by rw [List.map_cons, r1], by
      rw [List.flatMap_cons, List.flatMap_cons]; exact hp.append r2, fun i hi ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · match i with
      | 0 => exact ⟨w1, x1, x2, u1, v1⟩
      | i + 1 =>
        rw [show t + (i + 1) = t + 1 + i by omega]
        exact r3 i (Nat.lt_of_succ_lt_succ hi)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨okn, ok1, ok2⟩
      · exact r4 x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hEn, hE1, hE2⟩
      · exact r5 x hx

variable [Host] {Stp : MachineState → Prop} {z : Pm} {k kf k2 Sr : Nat} {rest : List Blk} {T : DataMem → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {a : BitVec 64}

/-- What the slice is for the function: memory that nobody writes. -/
def RoObj (z : Pm) (a : BitVec 64) : Prop :=
  a.toNat + 624 ≤ 2 ^ 64 ∧ ∀ x, InRange a 624 x →
    ¬ z.Src x ∧ ¬ scratchRet z.m0 z.S x ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ x

/-- A word of the slice, in a state of the function. -/
theorem ro_word {bl op : List Blk} {P : DataMem → Prop} {σ : RtState} {d : MachineData} (H : HeldO z bl op P σ d)
    (hwl : z.wl = []) (hr : RoObj z a) {o n : Nat} (ho : o + 8 ≤ 624) (h : UsizeAt z.m0.dmem (off a o) n) :
    UsizeAt d.dmem (off a o) n :=
  ProverAsm.Bus.X64.UsizeAt.of_eq h fun i hi ↦ by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨h1, h2, -⟩ := hr.2 _ (inRange_base (a := a) (show o + i < 624 by omega))
    refine H.same h1 fun h ↦ h.elim (fun h ↦ h2 (scratchRet_of_scratch h)) fun h ↦ ?_
    rw [hwl] at h
    exact inRegions_nil h

/-- **A round**: the table `t` of the slice is dropped. -/
theorem tab_step (hp : Placed code k) (hpf : Placed ProverX64V3Clmul.Verifier.LayoutFlushesFlushes.code kf)
    (hp2 : Placed ProverX64V3Clmul.Verifier.LayoutFormForm2.code k2) (hz : z.Ok) (hF : z.F = 96) (hwl : z.wl = [])
    (hfree : FreeSpec z.rt Sr) (hSr : Sr + 144 + 96 ≤ z.S) (hrdi : reg z.m0 .rdi = a) (hro : RoObj z a)
    (hrsi : (reg z.m0 .rsi).toNat = 6) {t : Nat} (ht : t < 6) {r : TableRs} {v : TabV}
    (hH : TabHd z.m0.dmem (off a (104 * t)) r v) (hok : TabOk r v)
    (hne : ∀ x ∈ r.flushes.push ++ r.flushes.pull, x.length ≠ 0) (lT : Loc rest [] T)
    (hA : AtO z k 3 [] (hd t) (fun _ ↦ v.blocks ++ rest) (fun _ d ↦ True ∧ (TabBd r v d ∧ T d)) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtO z k 3 [] (hd (t + 1)) (fun _ ↦ rest) (fun _ d ↦ True ∧ T d) g'
      st2) ∨ Stp st2) st := by
  obtain ⟨rt, S, F, σ0, m0, wl, gv, r0⟩ := z
  obtain rfl : F = 96 := hF
  obtain rfl : wl = [] := hwl
  let z := Pm.mk rt S 96 σ0 m0 [] gv r0
  have hSr1 : Sr + 96 ≤ S := by
    have : Sr + 144 + 96 ≤ S := hSr
    omega
  obtain ⟨⟨w1, w2, w3⟩, x1, x2, ⟨u1, u2, u3⟩, ⟨y1, y2, y3⟩⟩ := hH
  rw [off_off] at w2 w3 x1 x2 u1 u2 u3 y1 y2 y3
  rw [off_off] at u2 u3 y2 y3
  -- the facts of the blocks
  have l0 : Loc ((v.b1 ++ v.b2) ++ rest) [] fun d ↦ RowBd r v d ∧ T d := (loc_row hok).and lT
  have l1 : Loc (bufB v.pp 24 v.cp ++ ((v.b1 ++ v.b2) ++ rest)) [] fun d ↦ RowBd r v d ∧ T d :=
    l0.sub fun _ h ↦ inRegions_append.mpr (.inr h)
  have l2 : Loc (v.hn ++ (bufB v.pn 24 v.cn ++ (bufB v.pp 24 v.cp ++ ((v.b1 ++ v.b2) ++ rest)))) []
      fun d ↦ ArrAt StrE 24 d v.pn r.columns v.hn ∧ (RowBd r v d ∧ T d) := by
    rw [← List.append_assoc]
    exact (loc_arr0 strE_movable hok.1.1).and l1
  have eb : v.blocks ++ rest = v.hn ++ (bufB v.pn 24 v.cn ++ (bufB v.pp 24 v.cp ++ ((v.b1 ++ v.b2) ++ rest))) := by
    simp only [TabV.blocks, List.append_assoc]
  rw [eb] at hA
  have hA := AtO.wk (P' := fun _ d ↦ True ∧ (ArrAt StrE 24 d v.pn r.columns v.hn ∧ (RowBd r v d ∧ T d))) hA
    fun _ h ↦ ⟨trivial, h.2.1.1, h.2.1.2, h.2.2⟩
  have hreg : ((hd t).regions g)[1]? = some (a, 624) :=
    congrArg (fun x ↦ some (x, 624)) ((hA.fixed.regs .rdi).trans hrdi)
  have hA := AtO.lrn hA 1 ((List.range 5).map fun i ↦ 104 * t + 8 * i) hreg fun o ho ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho
    have := List.mem_range.mp hi
    omega
  have hA : AtO z k 3 [] (hd1 t) _ _ g st := hA
  obtain ⟨-, σ, H⟩ := hA.p
  have hb1 : ((hd1 t).envAt k g st.data).base 1 = a := (hA.fixed.regs .rdi).trans hrdi
  have w1 := load_of hb1 (ro_word H rfl hro (by omega) w1)
  have w2 := BitVec.eq_of_toNat_eq (load_of hb1 (ro_word H rfl hro (by omega) w2))
  have w3 := load_of hb1 (ro_word H rfl hro (by omega) w3)
  have x1 := load_of hb1 (ro_word H rfl hro (by omega) x1)
  have x2 := BitVec.eq_of_toNat_eq (load_of hb1 (ro_word H rfl hro (by omega) x2))
  -- the call of the drop of the `Flushes`
  have fin : ∀ {g st}, AtO z k 3 [] (c15 t) (fun _ ↦ (v.b1 ++ v.b2) ++ rest)
      (fun g d ↦ Wd v r.columns.length g ∧ (RowBd r v d ∧ T d)) g st →
      Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtO z k 3 [] (hd (t + 1)) (fun _ ↦ rest) (fun _ d ↦ True ∧ T d) g'
        st2) ∨ Stp st2) st := fun {g st} hB ↦ by
    have ck := ckF t ht
    unfold callFl at ck
    split at ck
    swap
    · cases ck
    rename_i S0 l i hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ck
    obtain ⟨⟨rfl, rfl, hret, r1⟩, ck⟩ := ck
    refine At2.walk hp hB (cuts := cuts) (jt := jumpTable code) hw
      ⟨congrArg (fun x ↦ (Host.addrOf (k + x)).toBitVec) hret, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    have hdi : reg st1.data .rdi = off a (104 * t + 48) :=
      reg_ptr hm (104 * t + 48) r1 ((hB.fixed.regs .rdi).trans hrdi)
    have he : (off a (104 * t + 48)).toNat = a.toNat + (104 * t + 48) :=
      NativeRustcX64.Sym.toNat_add_ofNat _ _ (by have := hro.1; omega)
    refine (go_call (Stp := Stp) (B := hd (t + 1)) (Sr := Sr + 144) (G' := fun _ ↦ True) hz hB hm hpc
      (flushesTo hpf hp2 hfree (Nat.le_refl _) r.flushes.push r.flushes.pull v.b1 v.b2 hne) (ck) (by omega)
      (fun b hb ↦ ?_) (List.pairwise_singleton _ _) (fun σ H ↦ ?_) (fun a ha ↦ (inRegions_nil ha).elim) lT
      trivial)
    · rw [List.mem_singleton] at hb
      subst hb
      rw [hdi]
      refine ⟨Nat.succ_pos 47, by show (off a (104 * t + 48)).toNat + 48 ≤ 2 ^ 64; have := hro.1; omega, fun x hx ↦
        Or.inl (hro.2 x ?_)⟩
      have hx : InRange (off a (104 * t + 48)) 48 x := hx
      have := hro.1
      rw [NativeRustcX64.Sym.inRange_iff (by omega), he] at hx
      exact (NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega)
    · obtain ⟨-, ⟨q1, q2⟩, -⟩ := H.box _ fun _ _ _ ↦ rfl
      have hw : ∀ {o n}, o + 8 ≤ 624 → UsizeAt z.m0.dmem (off a o) n → UsizeAt st1.data.dmem (off a o) n :=
        fun ho h ↦ ro_word H rfl hro ho h
      rw [hdi]
      refine ⟨⟨v.c1, v.p1, ⟨hw (by omega) u1, ?_, ?_⟩, hok.2.1, v.f1, rfl, q1⟩,
        ⟨v.c2, v.p2, ⟨?_, ?_, ?_⟩, hok.2.2, v.f2, rfl, q2⟩⟩
      · rw [off_off]; exact hw (by omega) u2
      · rw [off_off]; exact hw (by omega) u3
      · rw [off_off]; exact hw (by omega) y1
      · rw [off_off, off_off]; exact hw (by omega) y2
      · rw [off_off, off_off]; exact hw (by omega) y3
  -- the buffers of the names and of the padding
  have bufs : ∀ {g st}, AtO z k 3 [] (c48 t) (fun _ ↦ bufB v.pn 24 v.cn ++ (bufB v.pp 24 v.cp ++ ((v.b1 ++ v.b2) ++
      rest))) (fun g d ↦ Wd v r.columns.length g ∧ (RowBd r v d ∧ T d)) g st →
      Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtO z k 3 [] (hd (t + 1)) (fun _ ↦ rest) (fun _ d ↦ True ∧ T d) g'
        st2) ∨ Stp st2) st := fun {g st} hB ↦ by
    have hg := (AtO.fact hB).1
    refine Eventually.bind (opt_free hp hz hfree hSr1 (ckN t ht) hB (fun _ ↦ rfl) (fun _ ↦ rfl) hg.1 hg.2.1 l1)
      fun _ h ↦ ?_
    obtain ⟨g, hB⟩ := or_self_iff.mp h
    have hg := (AtO.fact hB).1
    refine Eventually.bind (opt_free hp hz hfree hSr1 (ckP t ht) hB (fun _ ↦ rfl) (fun _ ↦ rfl) hg.2.2.2.1
      hg.2.2.2.2 l0) fun _ h ↦ ?_
    rcases h with ⟨g, hB⟩ | ⟨g, hB⟩
    · exact fin hB
    · exact Eventually.bind (one_step hp hz (ckJ t ht) hB (fun _ ↦ rfl) (fun _ ↦ rfl) l0
        (by rw [gOf_nil]; exact (AtO.fact hB).1)) fun _ ⟨g, hB⟩ ↦ fin hB
  -- the head
  have ck := ckH t ht
  unfold headCk at ck
  split at ck
  swap
  · cases ck
  rename_i d0 S2 a2 c0 q0 S0 i0 c1 q1 S1 i1 hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ck
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, h0, h1⟩ := ck
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) hw ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨_, hcd, _⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · exfalso
    have h := ProverAsm.Bus.X64.LayoutOf.DropForms.c_eq.symm.trans hcd.1
    have h := of_decide_eq_true h
    rw [show ((Sym.var 4).eval ((hd1 t).envAt k g st.data)) = reg z.m0 .rsi from hA.fixed.regs .rsi, hrsi] at h
    rw [show (Sym.lit t).eval ((hd1 t).envAt k g st.data) = BitVec.ofNat 64 t from rfl, BitVec.toNat_ofNat] at h
    omega
  · have hn : r.columns = [] := List.length_eq_zero_iff.mp ((null_nat hcd.1 w3).mpr rfl)
    have hh : v.hn = [] := by
      have := (AtO.fact hA).2.1
      rw [hn] at this
      exact this
    exact bufs (AtO.wk (go_edge (σ := σh t) (G' := Wd v r.columns.length) hz hA hm hpc (h0) (fun _ ↦ rfl)
      (by rw [hh]; exact .rfl) l2 ⟨w1, w2, w3, x1, x2⟩) fun _ h ↦ ⟨h.1, h.2.2⟩)
  · have hc0 : r.columns ≠ [] := fun h ↦
      absurd ((null_nat hcd.1 w3).mp (by rw [h]; rfl)) Bool.false_ne_true
    obtain ⟨x, xs, hcol⟩ := List.exists_cons_of_ne_nil hc0
    have hlen : r.columns.length = xs.length + 1 := by rw [hcol, List.length_cons]
    have hB := AtO.wk (P' := fun g d ↦ (Wd v r.columns.length g ∧ g 49 = off v.pn (24 * 0 + 8) ∧
        (g 41).toNat = xs.length + 1) ∧ (ArrAt StrE 24 d (off v.pn (24 * 0)) (x :: xs) v.hn ∧ (RowBd r v d ∧ T d)))
      (go_edge (B := nh t) (σ := σf t) (G' := fun g ↦ Wd v r.columns.length g ∧ g 49 = off v.pn (24 * 0 + 8) ∧
        (g 41).toNat = xs.length + 1) hz hA hm hpc h1 (fun _ ↦ rfl) .rfl l2 ⟨⟨w1, w2, w3, x1, x2⟩, ?_,
          w3.trans hlen⟩)
      fun _ h ↦ ⟨h.1, by rw [off_zero, ← hcol]; exact h.2⟩
    · exact Eventually.bind (names_loop hp hz hfree hSr1 wd_low (ckO t ht) (ckR t ht) rfl (fun _ ↦ rfl)
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) l1 xs x 0 v.hn (by have := hok.1.1; omega) hB) fun _ ⟨g, h⟩ ↦ bufs h
    · exact (congrArg (BinOp.apply .add .W64 · (BitVec.ofNat 64 8)) w2).trans add_off

/-- **The loop**, from the table `t` on. -/
theorem tabs_loop (hp : Placed code k) (hpf : Placed ProverX64V3Clmul.Verifier.LayoutFlushesFlushes.code kf)
    (hp2 : Placed ProverX64V3Clmul.Verifier.LayoutFormForm2.code k2) (hz : z.Ok) (hF : z.F = 96) (hwl : z.wl = [])
    (hfree : FreeSpec z.rt Sr) (hSr : Sr + 144 + 96 ≤ z.S) (hrdi : reg z.m0 .rdi = a) (hro : RoObj z a)
    (hrsi : (reg z.m0 .rsi).toNat = 6) (L : List (TableRs × TabV)) :
    ∀ (t : Nat) {g : Nat → BitVec 64} {st : MachineState}, t + L.length = 6 →
      (∀ i (h : i < L.length), TabHd z.m0.dmem (off a (104 * (t + i))) L[i].1 L[i].2) → (∀ x ∈ L, TabOk x.1 x.2) →
      (∀ x ∈ L, x.1 ∈ tablesRs) →
      AtO z k 3 [] (hd t) (fun _ ↦ L.flatMap (·.2.blocks)) (fun _ d ↦ True ∧ Bds L d) g st →
      Eventually (step1 Host.exe) (fun st2 ↦ Fin z st2 ∨ Stp st2) st := by
  obtain ⟨rt, S, F, σ0, m0, wl, gv, r0⟩ := z
  obtain rfl : F = 96 := hF
  induction L with
  | nil =>
    intro t g st ht _ _ _ hA
    obtain rfl : t = 6 := ht
    have ck := ckZ
    unfold lastCk at ck
    split at ck
    swap
    · cases ck
    rename_i d0 S0 b d1 S1 i hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ck
    obtain ⟨⟨rfl, rfl, rfl⟩, ck⟩ := ck
    refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) hw ⟨trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (.inl ?_), fun st1 ⟨_, hcd, _⟩ ↦ ?_, trivial⟩
    · obtain ⟨a1, a2, σ2, E, -⟩ := AtO.ret hz hA hm hpc (ck)
      exact ⟨a1, a2, σ2, E⟩
    · exfalso
      have h := ProverAsm.Bus.X64.LayoutOf.DropForms.c_eq.symm.trans hcd.1
      have h := of_decide_eq_false h
      rw [show ((Sym.var 4).eval ((hd 6).envAt k g st.data)) = reg m0 .rsi from hA.fixed.regs .rsi, hrsi] at h
      exact h rfl
  | cons x L ih =>
    intro t g st ht hH hok hin hA
    rw [List.length_cons] at ht
    have hr := rows_full x.1 (hin x List.mem_cons_self)
    have hA := AtO.bleq (bl' := x.2.blocks ++ L.flatMap (·.2.blocks)) (by rw [List.flatMap_cons]) hA
    refine Eventually.bind (tab_step (Stp := Stp) (t := t) (r := x.1) (v := x.2) (T := Bds L)
      (rest := L.flatMap (·.2.blocks))
      hp hpf hp2 hz rfl hwl hfree hSr hrdi hro hrsi (by omega) (hH 0 (Nat.succ_pos _)) (hok x List.mem_cons_self) hr
      (loc_bds fun y hy ↦ hok y (List.mem_cons_of_mem _ hy)) (AtO.wk hA fun _ h ↦ ⟨trivial, h.2 x List.mem_cons_self,
        fun y hy ↦ h.2 y (List.mem_cons_of_mem _ hy)⟩)) fun st2 h ↦ ?_
    rcases h with ⟨g', h⟩ | h
    · exact ih (t + 1) (by omega) (fun i hi ↦ by
        have := hH (i + 1) (Nat.succ_lt_succ hi)
        rw [show t + (i + 1) = t + 1 + i by omega] at this
        exact this) (fun y hy ↦ hok y (List.mem_cons_of_mem _ hy)) (fun y hy ↦ hin y (List.mem_cons_of_mem _ hy)) h
    · exact .done _ (.inr h)

omit [Host] in
/-- The number of tables. -/
theorem tables_six : tablesRs.length = 6 := by decide +kernel

/-- **The drop of the slice of all six tables meets its contract.** Open: the placement of the three functions, `free`'s
contract, and the stack. -/
theorem dropTablesTo {rt : Runtime} {S : Nat} (hp : Placed code k)
    (hpf : Placed ProverX64V3Clmul.Verifier.LayoutFlushesFlushes.code kf)
    (hp2 : Placed ProverX64V3Clmul.Verifier.LayoutFormForm2.code k2) (hfree : FreeSpec rt Sr) (hSr : Sr + 240 ≤ S) :
    DropTablesTo Stp rt S := by
  intro ss σ1 m ⟨hc1, h6, hs6, hT⟩
  obtain ⟨L, r1, r2, r3, r4, r5⟩ := tabs_of (d := m.dmem) (a := reg m .rdi) tablesRs ss 0 (hs6.trans tables_six.symm)
    fun i h h' ↦ by
      rw [Nat.zero_add]
      exact hT i h h'
  have hL : L.length = 6 := by
    have := congrArg List.length r1
    rwa [List.length_map, tables_six] at this
  refine CTo.perm (gv := L.flatMap (·.2.blocks)) (objs := fun m ↦ objAt m [(.rdi, 624)]) (wl := fun _ ↦ [])
    (Pre := fun _ m' ↦ m' = m) (Post := fun _ came _ ↦ came = []) (fun σ m' ⟨hc, e⟩ ↦ ?_) r2 σ1 m ⟨hc1, rfl⟩
  subst e
  clear hc1
  rw [show Kraken.label! dropTablesLabel = Host.addrOf k from hp.label (j := 0) rfl]
  obtain ⟨r0, C⟩ := CallOk.pm (objs := [(.rdi, 624)]) (F := 96) (wl := []) hc (by omega) fun _ h ↦ nomatch h
  have hob := CallOk.obj (F := 96) (r0 := r0) (wr := []) (wl := []) (objs := [(.rdi, 624)]) hc fun _ h ↦ nomatch h
  have hA := AtO.start (k := k) (syms := ["free"]) (ret := 0) (ro := [1]) (cs := []) (bd := [])
    (P := fun _ d ↦ True ∧ Bds L d) C hob (by simp [runtimeSyms]) (by simp [CstOk]) (by simp)
    (by show 8 ≤ 96; decide) fun d' hd ↦ ⟨trivial, loc_bds r4 _ _ (fun a ha _ ↦ hd a ha) r5⟩
  obtain ⟨-, o2, o3⟩ := hob.each _ (List.mem_singleton_self _)
  have hro : RoObj (Pm.mk rt S 96 σ m' [] (L.flatMap (·.2.blocks)) r0) (reg m' .rdi) :=
    ⟨o2, fun x hx ↦ (o3 x hx).2⟩
  refine Eventually.bind (one_step (G' := fun _ ↦ True) hp C ckE hA (fun _ ↦ rfl) (fun _ ↦ rfl) (loc_bds r4) trivial)
    fun st2 ⟨g, hB⟩ ↦ ?_
  refine (tabs_loop (Stp := Stp) hp hpf hp2 C rfl rfl hfree (by show Sr + 144 + 96 ≤ S; omega) rfl hro h6 L 0
    (by omega) (fun i h ↦ r3 i h) r4 (fun x hx ↦ ?_) hB).mono fun st2 h ↦
      h.imp_left fun ⟨a1, a2, σ2, E⟩ ↦ ⟨a1, a2, σ2, [], E, rfl⟩
  rw [← r1]
  exact List.mem_map_of_mem hx

end

#guard_axioms dropTablesTo

end ProverAsm.Bus.X64.LayoutOf.Tail.TablesDrop
