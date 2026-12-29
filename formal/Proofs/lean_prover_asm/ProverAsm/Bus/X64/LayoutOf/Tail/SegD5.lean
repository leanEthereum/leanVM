module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegD4
import ProverAsm.Heavy

/-!
# `layout_of`, directives 534 to 559: a column's block at the end of `count`, and the end of the loop

`step534`: the call of `offset_coords`. `step544`: the block. `cols_run`: all columns of the table.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Model.Layout
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks BlkAt Same Al8 leafWord inRegions_one inRegions_nil inRegions_append
  inRegions_perm off_off Taus)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Fn.Off (OffTo OffPre offLabel)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The coordinate moved, with the height and the rows of the block. -/
def MovP (rows : Vector Nat 6) (t i : Nat) (p : BitVec 64) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  BufAt CoordE 32 d (g 117).toNat (g 118) [offsetCoord (baseT t) (.col (colI t i))] [(p, 32)] ∧ (g 119).toNat = 1 ∧
    (g 116).toNat = roT rows t

/-- The cut after the columns of table `t`: the head of the next table, or the end of the loop over the tables. -/
def endC (t : Nat) : Cut2 := if t = 5 then s573 else s442 (t + 1)

theorem shLe : ∀ t < 6, shape (run code J (if t = 5 then [522, 573] else [522, 442]) (o544 t).i (o544 t).S)
    [([(cMore t, true)], .at 522), ([(cMore t, false)], .at (endC t).i)] = true := by decide +kernel
def lfE (t j : Nat) : SState := leafS (run code J (if t = 5 then [522, 573] else [522, 442]) (o544 t).i (o544 t).S) j
theorem lfE_ck : ∀ t < 6, eN 9 σL (o544 t) (s522 t) (lfE t 0) l1 = true ∧
    eN 9 (σN ++ [(108, .lit 0)]) (o544 t) (endC t) (lfE t 1) l1 = true ∧
    (bW t).all (wordOk [] [] (o544 t).toCut (o544 t).toCut (lfE t 0)) = true ∧
    (bW t).all (wordOk [] [] (o544 t).toCut (o544 t).toCut (lfE t 1)) = true := by decide +kernel
theorem endC_nil : ∀ t < 6, (endC t).rs.length = 9 := by decide +kernel

end

public section

variable {rows : Vector Nat 6} {lb lm n t i c : Nat} {q b p : BitVec 64} {g0 g g' : Nat → BitVec 64}
  {hP hQ h hR bl : List Blk} {d d' : DataMem}

theorem blks_nil {A : Cut2} (hA : A.rs.length = 9) (g : Nat → BitVec 64) : blks 9 A g = [] := by
  refine List.drop_eq_nil_of_le ?_
  unfold Cut.regions
  rw [List.length_map, hA]

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k nb : Nat} {σ0 : RtState} {m0 : MachineData}
  {st st' : MachineState}

/-- The coordinate as a `Vec` of one. -/
theorem one_vec {a p : BitVec 64} {x : Coord} (h0 : UsizeAt d a 1) (h1 : UsizeAt d (off a 8) p.toNat)
    (h2 : UsizeAt d (off a 16) 1) (hp : p ≠ 0) (hal : Al8 p) (hx : CoordE d p x []) :
    VecE CoordE 32 d a [x] [(p, 32)] :=
  ⟨1, p, ⟨h0, h1, h2⟩, ⟨Nat.le_refl 1, by decide, hp, hal⟩, [], rfl, arrAt_one hx⟩

/-- **534 to 544**: `offset_coords`. -/
theorem step534 (e : TailEnv Stp rt S Sc σ0 m0 k) (hrows : Words6At m0.dmem (reg m0 .rcx) rows)
    (hoff : OffTo Stp rt Sc 0)
    (ht : t < 6) (hi : i < nT t)
    (hA : AtO (lz rt S σ0 m0) k 9 [1] (s534 t) (fun _ ↦ [(p, 32)] ++ (colB q hP hQ h c b hR ++ bl))
      (fun g d ↦ ColP rows lb lm q t g0 hP hQ h c b hR i g d ∧ NewP t i p g d) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (lz rt S σ0 m0) k 9 [1] (s544 t)
      (fun _ ↦ [(p, 32)] ++ (colB q hP hQ h c b hR ++ bl)) (fun g d ↦ ColP rows lb lm q t g0 hP hQ h c b hR i g d ∧
        MovP rows t i p g d) g' st1) ∨ Stp st1) st := by
  obtain ⟨hF, hp1, hp2, hp3, hp4⟩ := hA.facts
  have hr := rs534 t ht
  have hb0 := hA.b0 hr
  have hR0 : ((s534 t).regions g)[0]? = some ((lz rt S σ0 m0).base, 920) := hA.reg0 hr
  have hk := bAnd (kK t ht)
  obtain ⟨hc1, -⟩ := colI_lt ht hi
  have hbt := (cnt_image t ht).2.2.2
  have hb2 : ((s534 t).envAt k g st.data).base 2 = reg m0 .rcx :=
    (Env.base_eq (env := (s534 t).envAt k g st.data) (n := 48) rfl).trans (hA.fixed.regs .rcx)
  have hro : (((Sym.load 2 (8 * t) 8)).eval ((s534 t).envAt k g st.data)).toNat = roT rows t := by
    obtain ⟨-, σ, H⟩ := hA.p
    exact load_of (env := (s534 t).envAt k g st.data) hb2 (row_at e hrows ht H)
  refine At2.walk e.hp hA (cuts := []) (jt := J) (shape1 (shK t ht)) ⟨rfl, trivial⟩ ⟨fun st1 hh ↦ ?_, trivial⟩
  obtain ⟨hm, hpc⟩ := holds_get hh
  have rdi : reg st1.data .rdi = off (lz rt S σ0 m0).base 248 :=
    reg_ptr hm 248 (regs_get (gK t ht) (q := (.rdi, .ptr 0 248)) (by simp)) hb0
  have rdx : reg st1.data .rdx = off (lz rt S σ0 m0).base 592 :=
    reg_ptr hm 592 (regs_get (gK t ht) (q := (.rdx, .ptr 0 592)) (by simp)) hb0
  have rsi : (reg st1.data .rsi).toNat = baseT t := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ (regs_get (gK t ht) (q := (.rsi, .lit (baseT t))) (by simp))]
    exact ofNat_toNat' (by omega)
  have w : ∀ {o : Nat} {v : Sym}, (⟨0, o, 8, v⟩ : Write) ∈ vW1 →
      UsizeAt st1.data.dmem (off (lz rt S σ0 m0).base o) (v.eval ((s534 t).envAt k g st.data)).toNat := fun h ↦
    leafWord (st := st) hm (List.all_eq_true.mp (wdK t ht) _ h) hR0
  have hlim : ∀ {a}, InLim ((s534 t).envAt k g st.data) [(0, 248, 272)] a ↔
    InRange (off (lz rt S σ0 m0).base 248) 24 a := e.lim (o := 248) (n := 24) hA hr (by decide) (by decide)
  have n1 := slot_num e.ok (o := 248) (n := 24) (by show 248 + 24 ≤ 912; decide) (Nat.succ_pos 23)
  have n2 := slot_num e.ok (o := 592) (n := 24) (by show 592 + 24 ≤ 912; decide) (Nat.succ_pos 23)
  refine (AtO.callH (B := s544 t) (P' := fun came g d ↦ came = [(p, 32)] ∧ ColP rows lb lm q t g0 hP hQ h c b hR i g d ∧
      MovP rows t i p g d) e.ok hA hm hpc (hoff (baseT t) [.col (colI t i)] [(p, 32)]) hk.1 hk.2 e.hS .rfl
    (fun a h ↦ (inRegions_nil h).elim) (fun σ H hsp b hb ↦ ?_) ?_ (fun a ha ↦ ?_)
    (fun a h ↦ e.mine (o := 248) (n := 24) (by decide) (by decide) (hlim.mp h)) (fun σ H hsp ↦ ?_)
    fun σ came d2 H ⟨hq1, hq2⟩ hs _ d' hd' ↦ ?_).mono fun st2 h ↦ h.imp_left fun ⟨came, g', hB⟩ ↦ ?_
  · simp only [objAt, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact e.ob hsp (o := 248) (by decide) (by decide) (Nat.succ_pos 23) rdi
    · exact e.ob hsp (o := 592) (by decide) (by decide) (Nat.succ_pos 23) rdx
  · refine List.pairwise_pair.mpr ?_
    show Apart (reg st1.data .rdi) 24 (reg st1.data .rdx) 24
    rw [rdi, rdx]
    refine apart_of_disjoint n1.1 n2.1 (Nat.succ_pos 23) (Nat.succ_pos 23) fun a h1 h2 ↦ ?_
    have h1 := (n1.2 a).mp h1
    have h2 := (n2.2 a).mp h2
    omega
  · exact hlim.mpr ((congrArg (InRange · 24 a) rdi).mp (inRegions_one.mp ha))
  · obtain ⟨-, z1, z2, z3, z4⟩ := H.box _ fun _ _ _ ↦ rfl
    refine ⟨?_, rsi, ⟨?_, trivial⟩, Nat.le_refl 0, ?_⟩
    · rw [rdx]
      refine one_vec (w (o := 592) (v := .lit 1) (by simp [vW1])) ?_ ?_ z2 z3 z4
      · rw [off_off, ← z1]
        exact w (o := 600) (v := .var 114) (by simp [vW1])
      · rw [off_off]
        exact w (o := 608) (v := .lit 1) (by simp [vW1])
    · show baseT t + colI t i < 2 ^ 64
      omega
    · refine e.image e.img H hsp fun a ha ↦ ?_
      rcases (inRegions_append (l := [(reg st1.data .rdi, 24)] ++ [(reg st1.data .rdx, 24)])).mp ha with h | h
      · rcases inRegions_append.mp h with h | h
        · exact .inl (e.mine (o := 248) (n := 24) (by decide) (by decide) ((congrArg (InRange · 24 a) rdi).mp
            (inRegions_one.mp h)))
        · exact .inl (e.mine (o := 592) (n := 24) (by decide) (by decide) ((congrArg (InRange · 24 a) rdx).mp
            (inRegions_one.mp h)))
      · exact .inr (inRegions_append.mpr (.inl h))
  · subst hq1
    obtain ⟨z0, -⟩ := H.box _ fun _ _ _ ↦ rfl
    have hd : ∀ y, InRegions ([(p, 32)] ++ (colB q hP hQ h c b hR ++ bl)) y → d'.get? y = d2.dmem.get? y := fun y hy ↦
      hd' y hy fun h ↦ (inRegions_nil h).elim
    obtain ⟨cap, pp, ⟨v0, v1, v2⟩, hbuf⟩ := hq2
    rw [rdi] at v0 v1 v2
    rw [off_off] at v1 v2
    have hkp : ∀ j ∈ colG, keepG [(116, Sym.load 2 (8 * t) 8)] [] [(0, 248, 117), (0, 256, 118), (0, 264, 119)] j =
        true := fun j hj ↦ by
      have : ∀ j ∈ colG, j ≠ 116 ∧ j ≠ 117 ∧ j ≠ 118 ∧ j ≠ 119 := by decide
      obtain ⟨a1, a2, a3, a4⟩ := this j hj
      simp [keepG, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4]
    refine ⟨rfl, z0.move (fun j hj ↦ gC_other (hkp j hj)) (fun y hy ↦ ?_) ht (by omega), ?_, ?_, ?_⟩
    · have hy' : InRegions (colB q hP hQ h c b hR ++ bl) y := inRegions_append.mpr (.inl hy)
      exact (hd y (inRegions_append.mpr (.inr hy'))).trans (hs y hy')
    · have e1 : (gC [(116, Sym.load 2 (8 * t) 8)] [] [(0, 248, 117), (0, 256, 118), (0, 264, 119)]
          ((s534 t).envAt k g st.data) d2 117).toNat = cap := by
        unfold gC
        rw [List.find?_nil, List.find?_cons_of_pos (by simp)]
        simp only [hb0]
        exact word_of v0
      have e2 : gC [(116, Sym.load 2 (8 * t) 8)] [] [(0, 248, 117), (0, 256, 118), (0, 264, 119)]
          ((s534 t).envAt k g st.data) d2 118 = pp := by
        unfold gC
        rw [List.find?_nil, List.find?_cons_of_neg (by simp), List.find?_cons_of_pos (by simp)]
        simp only [hb0]
        exact BitVec.eq_of_toNat_eq (word_of v1)
      rw [e1, e2]
      exact hbuf.move coordE_movable fun y hy ↦ hd y (inRegions_append.mpr (.inl hy))
    · unfold gC
      rw [List.find?_nil, List.find?_cons_of_neg (by simp), List.find?_cons_of_neg (by simp),
        List.find?_cons_of_pos (by simp)]
      simp only [hb0]
      exact word_of v2
    · unfold gC
      rw [List.find?_nil, List.find?_cons_of_neg (by simp), List.find?_cons_of_neg (by simp),
        List.find?_cons_of_neg (by simp), List.find?_nil]
      exact hro
  · obtain ⟨rfl, -⟩ := hB.facts
    exact ⟨g', weak hB fun d hd ↦ hd.2⟩

/-- The place of the new block. -/
theorem place_in (hF : ColP rows lb lm q t g0 hP hQ h c b hR i g d) (hi : i < nT t) (hw : b.toNat + 40 * c ≤ 2 ^ 64) :
    0 < 40 ∧ NoWrap (g 113) 40 ∧ ∀ a, InRange (g 113) 40 a → InRange b (40 * c) a := by
  have := hF.room.1
  rw [hF.g113]
  exact ⟨by decide, part_wrap hw (by omega) (by decide), fun a ha ↦ part_in hw (by omega) (by decide) ha⟩

/-- **The facts after the block's words**: `d` has the bytes of `d0` outside the block's place. -/
theorem round_cols (ht : t < 6) (hi : i < nT t) (htau : Taus rows g0) (hw : b.toNat + 40 * c ≤ 2 ^ 64)
    (hF : ColP rows lb lm q t g0 hP hQ h c b hR i g d') (hM : MovP rows t i p g d')
    (hoffb : ∀ y, InRegions (h ++ hP ++ hQ ++ hR ++ [(q, 288)] ++ [(p, 32)]) y → ¬ InRange b (40 * c) y)
    (hd : AgrO (colB q hP hQ h c b hR ++ [(p, 32)]) [(g 113, 40)] d' d)
    (w0 : UsizeAt d (g 113) (g 117).toNat) (w1 : UsizeAt d (off (g 113) 8) (g 118).toNat)
    (w2 : UsizeAt d (off (g 113) 16) (g 119).toNat) (w3 : UsizeAt d (off (g 113) 24) (g (70 + t)).toNat)
    (w4 : UsizeAt d (off (g 113) 32) (g 116).toNat) :
    KD g0 g ∧ VgB 43 (accD rows lb lm (t + 1)).1 hP g d ∧ VgB 46 (accD rows lb lm (t + 1)).2.1 hQ g d ∧
      ArrAt PairE 48 d (g 94) (prs.drop (t + 1)) hR ∧
      ArrAt BlkAt 40 d b ((accD rows lb lm t).2.2 ++ ((colsT t).take (i + 1)).map (cntB t (kaT rows t) (roT rows t)))
        (h ++ [(p, 32)]) := by
  obtain ⟨r1, r2, r3, r4⟩ := hF.room
  obtain ⟨-, -, hin⟩ := place_in hF hi hw
  have ho : ∀ {l : List Blk}, l ⊆ h ++ hP ++ hQ ++ hR ++ [(q, 288)] ++ [(p, 32)] → Agr l d' d := fun {l} hl y ⟨x, hx,
      hy⟩ ↦ by
    have hx' := hl hx
    refine hd y ⟨x, ?_, hy⟩ fun h' ↦ hoffb y ⟨x, hx', hy⟩ (hin y (inRegions_one.mp h'))
    simp only [colB, tblB, List.mem_append] at hx' ⊢
    tauto
  have hcl : (colsT t).length = nT t := (cnt_image t ht).2.1
  have hlen : ((accD rows lb lm t).2.2 ++ ((colsT t).take i).map (cntB t (kaT rows t) (roT rows t))).length =
      (accD rows lb lm t).2.2.length + i := by
    rw [List.length_append, List.length_map, List.length_take, hcl, Nat.min_eq_left (by omega)]
  refine ⟨hF.kd, hF.push.move rfl rfl rfl (ho fun x hx ↦ ?_), hF.pull.move rfl rfl rfl (ho fun x hx ↦ ?_), ?_, ?_⟩
  · simp only [List.mem_append, hx, true_or, or_true]
  · simp only [List.mem_append, hx, true_or, or_true]
  · refine hF.prs.move pairE_movable (fun x hx ↦ ho (l := [(q, 288)]) (fun x hx ↦ ?_) _ (inRegions_one.mpr ?_))
      (ho fun x hx ↦ ?_)
    · simp only [List.mem_append, hx, true_or, or_true]
    · rw [List.length_drop, prs_len] at hx
      show InRange q 288 (off (g 94) x)
      rw [hF.g94, off_off]
      exact inRange_base (by omega)
    · simp only [List.mem_append, hx, true_or, or_true]
  · rw [List.take_add_one, (colI_lt ht hi).2, Option.toList_some, List.map_append, List.map_cons, List.map_nil,
      ← List.append_assoc]
    refine arrAt_append.mpr ⟨h, [(p, 32)], rfl, hF.arr.move blkE_movable (fun x hx ↦ ?_) (ho fun x hx ↦ ?_), ?_⟩
    · rw [hlen] at hx
      have hx' : InRange (off b 0) (40 * ((accD rows lb lm t).2.2.length + i)) (off b x) := by
        rw [show off b 0 = b from BitVec.add_zero b]
        exact inRange_base hx
      refine hd _ (inRegions_append.mpr (.inl ⟨(b, 40 * c), ?_, inRange_base (by omega)⟩)) fun h' ↦ ?_
      · simp only [colB, tblB, List.mem_append, List.mem_singleton, or_true, true_or]
      · have h' := inRegions_one.mp h'
        rw [hF.g113] at h'
        exact part_off hw (o := 0) (by omega) (by omega) (by omega) (Nat.succ_pos 39) (.inl (by omega)) hx' h'
    · simp only [List.mem_append, hx, true_or]
    · rw [hlen, ← hF.g113]
      refine arrAt_one (blkAt_iff.mpr ⟨⟨(g 117).toNat, g 118, ⟨w0, w1, ?_⟩, hM.1.move coordE_movable
          (ho fun x hx ↦ ?_)⟩,
        ?_, ?_⟩)
      · rw [hM.2.1] at w2
        exact w2
      · simp only [List.mem_append, hx, or_true]
      · rw [taus_kd htau hF.kd ht] at w3
        exact w3
      · rw [hM.2.2] at w4
        exact w4

/-- The test for more columns. -/
theorem more_test {env : Env} {b : Bool} (h : (cMore t).eval env = b) (ht : t < 6) (hi : (env.vars 108).toNat = i)
    (hlt : i < nT t) : i + 1 < nT t ↔ b = true := by
  have hn := (nT_bd ht).2
  have e1 : (env.vars 108 + BitVec.ofNat 64 1).toNat = i + 1 := by
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), hi]
  have e2 : (BitVec.ofNat 64 (nT t)).toNat = nT t := ofNat_toNat' (by omega)
  rw [← h]
  simp only [cMore, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq]
  constructor
  · intro h1 h2
    have := congrArg BitVec.toNat h2
    rw [e1, e2] at this
    omega
  · intro h1
    by_contra h2
    exact h1 (BitVec.eq_of_toNat_eq (by rw [e1, e2]; omega))

/-- **544 to the next round, or to the end of the table.** -/
theorem step544 (e : TailEnv Stp rt S Sc σ0 m0 k) (htau : Taus rows g0) (ht : t < 6) (hi : i < nT t)
    (hA : AtO (lz rt S σ0 m0) k 9 [1] (s544 t) (fun _ ↦ [(p, 32)] ++ (colB q hP hQ h c b hR ++ bl))
      (fun g d ↦ ColP rows lb lm q t g0 hP hQ h c b hR i g d ∧ MovP rows t i p g d) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦
      (i + 1 < nT t ∧ ∃ g', AtO (lz rt S σ0 m0) k 9 [1] (s522 t)
        (fun _ ↦ colB q hP hQ (h ++ [(p, 32)]) c b hR ++ bl)
        (ColP rows lb lm q t g0 hP hQ (h ++ [(p, 32)]) c b hR (i + 1)) g' st1) ∨
      (i + 1 = nT t ∧ ∃ hC g', AtO (lz rt S σ0 m0) k 9 [1] (endC t) (fun _ ↦ tblB q hP hQ hC hR ++ bl)
        (TblP rows lb lm q (t + 1) (t + 1) g0 hP hQ hC hR) g' st1)) st := by
  obtain ⟨hF, hM⟩ := hA.facts
  obtain ⟨-, σh, Hh⟩ := hA.p
  have hbm : (b, 40 * c) ∈ [(p, 32)] ++ (colB q hP hQ h c b hR ++ bl) := by
    simp only [colB, tblB, List.mem_append, List.mem_singleton, or_true, true_or]
  have hw : b.toNat + 40 * c ≤ 2 ^ 64 := Hh.wrap hbm
  obtain ⟨o1, o2, o3⟩ := place_in hF hi hw
  have hop : OpIn ([(p, 32)] ++ (colB q hP hQ h c b hR ++ bl)) [(g 113, 40)] := by
    refine ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨o1, o2, fun a ha ↦ ⟨_, hbm, o3 a ha⟩⟩
  have hB := edgeN (B := o544 t) (op' := [(g 113, 40)]) (P' := fun g' d ↦ g' = g ∧
    AgrO ([(p, 32)] ++ (colB q hP hQ h c b hR ++ bl)) [(g 113, 40)] st.data.dmem d) e.ok rfl hA hA.m hA.pc (kLo t ht)
    .rfl rfl fun σ H ↦ ⟨hop, fun d hd ↦ ⟨gOf_nil, hd⟩⟩
  rw [gOf_nil] at hB
  replace hB : AtO (lz rt S σ0 m0) k 9 [1] (o544 t) _ _ g st := hB
  have hr9 : ((o544 t).regions g)[9]? = some (g 113, 40) := rfl
  have hb9 : ((o544 t).envAt k g st.data).base 9 = g 113 :=
    Env.base_eq (env := (o544 t).envAt k g st.data) (n := 40) rfl
  have hoffb : ∀ y, InRegions (h ++ hP ++ hQ ++ hR ++ [(q, 288)] ++ [(p, 32)]) y → ¬ InRange b (40 * c) y :=
    fun y hy h' ↦ Hh.off_other (l := h ++ hP ++ hQ ++ hR ++ [(q, 288)] ++ [(p, 32)]) (r := [(b, 40 * c)] ++ bl)
      (List.perm_iff_count.mpr fun y ↦ by simp only [colB, tblB, List.count_append]; omega) hy
        (inRegions_append.mpr (.inl (inRegions_one.mpr h')))
  obtain ⟨ck0, ck1, wd0, wd1⟩ := lfE_ck t ht
  have hn := nT_bd ht
  -- the facts at a leaf
  have key : ∀ {st1 : MachineState} {Sy : SState}, Match ((o544 t).envAt k g st.data) Sy st1.data →
      (bW t).all (wordOk [] [] (o544 t).toCut (o544 t).toCut Sy) = true → ∀ d1 : DataMem,
      AgrO ([(p, 32)] ++ (colB q hP hQ h c b hR ++ bl)) [(g 113, 40)] st.data.dmem st1.data.dmem →
      (∀ y, InRegions ([(p, 32)] ++ (colB q hP hQ h c b hR ++ bl)) y → d1.get? y = st1.data.dmem.get? y) →
      KD g0 g ∧ VgB 43 (accD rows lb lm (t + 1)).1 hP g d1 ∧ VgB 46 (accD rows lb lm (t + 1)).2.1 hQ g d1 ∧
        ArrAt PairE 48 d1 (g 94) (prs.drop (t + 1)) hR ∧ ArrAt BlkAt 40 d1 b ((accD rows lb lm t).2.2 ++
          ((colsT t).take (i + 1)).map (cntB t (kaT rows t) (roT rows t))) (h ++ [(p, 32)]) := by
    intro st1 Sy hm hwd d1 hag hd1
    have w : ∀ {o : Nat} {v : Sym}, (⟨9, o, 8, v⟩ : Write) ∈ bW t → o + 8 ≤ 40 →
        UsizeAt d1 (off (g 113) o) (v.eval ((o544 t).envAt k g st.data)).toNat := fun {o v} hv ho ↦ by
      refine ProverAsm.Bus.X64.UsizeAt.of_eq (leafWord (st := st) hm (List.all_eq_true.mp hwd _ hv) hr9) fun x hx ↦
        hd1 _ ⟨_, hbm, o3 _ ?_⟩
      show InRange _ _ (off (off _ _) x)
      rw [off_off]
      exact inRange_base (by omega)
    refine round_cols (d' := st.data.dmem) ht hi htau hw hF hM hoffb (fun y hy hn ↦ ?_) ?_
      (w (o := 8) (v := .var 118) (by simp [bW]) (by decide)) (w (o := 16) (v := .var 119) (by simp [bW]) (by decide))
      (w (o := 24) (v := .var (70 + t)) (by simp [bW]) (by decide)) (w (o := 32) (v := .var 116) (by simp [bW])
        (by decide))
    · have hy' : InRegions ([(p, 32)] ++ (colB q hP hQ h c b hR ++ bl)) y := by
        rcases inRegions_append.mp hy with h | h
        · exact inRegions_append.mpr (.inr (inRegions_append.mpr (.inl h)))
        · exact inRegions_append.mpr (.inl h)
      exact (hd1 y hy').trans (hag y hy' hn)
    · have := w (o := 0) (v := .var 117) (by simp [bW]) (by decide)
      rwa [show off (g 113) 0 = g 113 from BitVec.add_zero _] at this
  have hpm : (colB q hP hQ (h ++ [(p, 32)]) c b hR ++ bl).Perm ([(p, 32)] ++ (colB q hP hQ h c b hR ++ bl)) :=
    List.perm_iff_count.mpr fun y ↦ by simp only [colB, tblB, List.count_append]; omega
  refine At2.walk e.hp hB (jt := J) (shape2 (shLe t ht)) ⟨trivial, trivial, trivial⟩ ⟨fun st1 hh ↦ ?_, fun st1 hh ↦ ?_,
    trivial⟩
  · have hmore := (more_test (i := i) hh.2.1.1 ht hF.g108 hi).mpr rfl
    obtain ⟨hm, hpc⟩ := holds_get hh
    refine .done _ (.inl ⟨hmore, _, edgeN (B := s522 t) (op' := []) e.ok rfl hB hm hpc ck0 hpm rfl fun σ H ↦
      ⟨opIn_nil, fun d hd ↦ ?_⟩⟩)
    obtain ⟨-, hag⟩ := H.box _ fun _ _ _ ↦ rfl
    obtain ⟨z1, z2, z3, z4, z5⟩ := key hm wd0 d hag fun y hy ↦ hd y ((inRegions_perm hpm).mpr hy)
      fun h ↦ (inRegions_nil h).elim
    have hkp : ∀ j ∈ tblG ++ [111], gOf σL ((o544 t).envAt k g st.data) j = g j := fun j hj ↦ by
      have : ∀ j ∈ tblG ++ [111], keepG σL [] [] j = true := by decide
      exact gOf_other (this j hj)
    refine ⟨kd_move z1 fun j hj ↦ hkp j ?_, z2.move (hkp 43 (by decide)) (hkp 44 (by decide)) (hkp 45 (by decide))
      fun _ _ ↦ rfl, z3.move (hkp 46 (by decide)) (hkp 47 (by decide)) (hkp 48 (by decide)) fun _ _ ↦ rfl, ?_,
      (hkp 94 (by decide)).trans hF.g94, (hkp 95 (by decide)).trans hF.g95, (hkp 93 (by decide)).trans hF.g93,
      (hkp 111 (by decide)).trans hF.sl, (congrArg BitVec.toNat (hkp 49 (by decide))).trans hF.cap,
      (hkp 50 (by decide)).trans hF.ptr, (congrArg BitVec.toNat (hkp 51 (by decide))).trans hF.len, hF.room, z5, ?_, ?_⟩
    · have : ∀ j ∈ [42, 70, 71, 72, 73, 74, 75], j ∈ tblG ++ [111] := by decide
      exact this j hj
    · rw [hkp 94 (by decide)]
      exact z4
    · show (BinOp.apply .add .W64 (g 108) (BitVec.ofNat 64 1)).toNat = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by rw [hF.g108]; omega), hF.g108]
    · show ((o544 t).envAt k g st.data).base 9 + BitVec.ofInt 64 40 = _
      rw [hb9, hF.g113]
      show off (off b _) 40 = _
      rw [off_off, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.add_assoc]
  · have hlast : ¬ i + 1 < nT t := fun h ↦ Bool.noConfusion ((more_test (i := i) hh.2.1.1 ht hF.g108 hi).mp h)
    have hle : i + 1 = nT t := by omega
    obtain ⟨hm, hpc⟩ := holds_get hh
    refine .done _ (.inr ⟨hle, (h ++ [(p, 32)]) ++ [(b, 40 * c)], _, edgeN (B := endC t) (op' := []) e.ok rfl hB hm hpc
      ck1 hpm (blks_nil (endC_nil t ht) _) fun σ H ↦ ⟨opIn_nil, fun d hd ↦ ?_⟩⟩)
    obtain ⟨-, hag⟩ := H.box _ fun _ _ _ ↦ rfl
    obtain ⟨z1, z2, z3, z4, z5⟩ := key hm wd1 d hag fun y hy ↦ hd y ((inRegions_perm hpm).mpr hy)
      fun h ↦ (inRegions_nil h).elim
    have hkp : ∀ j ∈ [42, 43, 44, 45, 46, 47, 48, 49, 50, 70, 71, 72, 73, 74, 75, 93, 94, 95],
        gOf (σN ++ [(108, .lit 0)]) ((o544 t).envAt k g st.data) j = g j := fun j hj ↦ by
      have : ∀ j ∈ [42, 43, 44, 45, 46, 47, 48, 49, 50, 70, 71, 72, 73, 74, 75, 93, 94, 95],
        keepG (σN ++ [(108, .lit 0)]) [] [] j = true := by decide
      exact gOf_other (this j hj)
    have hcl : (colsT t).length = nT t := (cnt_image t ht).2.1
    have hlist : (accD rows lb lm t).2.2 ++ ((colsT t).take (i + 1)).map (cntB t (kaT rows t) (roT rows t)) =
        (accD rows lb lm (t + 1)).2.2 := by
      rw [accD_succ ht, List.take_of_length_le (by omega)]
    rw [hlist] at z5
    have hln : (accD rows lb lm (t + 1)).2.2.length = (accD rows lb lm t).2.2.length + nT t := by
      rw [← hlist, List.length_append, List.length_map, List.length_take, hcl]
      omega
    obtain ⟨r1, r2, r3, r4⟩ := hF.room
    refine ⟨kd_move z1 fun j hj ↦ hkp j ?_, z2.move (hkp 43 (by decide)) (hkp 44 (by decide)) (hkp 45 (by decide))
      fun _ _ ↦ rfl, z3.move (hkp 46 (by decide)) (hkp 47 (by decide)) (hkp 48 (by decide)) fun _ _ ↦ rfl, ?_, ?_,
      (hkp 94 (by decide)).trans hF.g94, (hkp 95 (by decide)).trans hF.g95, (hkp 93 (by decide)).trans hF.g93⟩
    · have : ∀ j ∈ [42, 70, 71, 72, 73, 74, 75], j ∈ [42, 43, 44, 45, 46, 47, 48, 49, 50, 70, 71, 72, 73, 74, 75, 93,
        94, 95] := by decide
      exact this j hj
    · unfold VgB
      rw [hkp 49 (by decide), hkp 50 (by decide), hF.cap, hF.ptr]
      refine ⟨r2, ⟨⟨by omega, Nat.lt_of_le_of_lt r2 (by decide), r3, r4⟩, h ++ [(p, 32)], ?_, z5⟩, ?_⟩
      · rw [show bufB b 40 c = [(b, 40 * c)] from ite_eq_right (by omega)]
      · show (BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 108) (BitVec.ofNat 64 1)) (g 51)).toNat = _
        simp only [BinOp.apply, low_W64, ext_W64]
        have h1 : (g 108 + BitVec.ofNat 64 1).toNat = i + 1 := by
          rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by rw [hF.g108]; omega), hF.g108]
        have h2 := hF.len
        have h3 := (accD_room (rows := rows) (lb := lb) (lm := lm) ht).2.2
        rw [BitVec.toNat_add, h1, h2, hln]
        omega
    · rw [hkp 94 (by decide)]
      exact z4

/-- **All columns of table `t`.** -/
theorem cols_run (e : TailEnv Stp rt S Sc σ0 m0 k) (hrows : Words6At m0.dmem (reg m0 .rcx) rows)
    (hmal : MallocSpec rt Sc) (hoff : OffTo Stp rt Sc 0) (htau : Taus rows g0) (ht : t < 6) :
    ∀ (x i : Nat) (h : List Blk) (g : Nat → BitVec 64) (st : MachineState), i + x + 1 = nT t →
      AtO (lz rt S σ0 m0) k 9 [1] (s522 t) (fun _ ↦ colB q hP hQ h c b hR ++ bl)
        (ColP rows lb lm q t g0 hP hQ h c b hR i) g st →
      Eventually (step1 Host.exe) (fun st1 ↦ (∃ hC g', AtO (lz rt S σ0 m0) k 9 [1] (endC t)
        (fun _ ↦ tblB q hP hQ hC hR ++ bl) (TblP rows lb lm q (t + 1)
            (t + 1) g0 hP hQ hC hR) g' st1) ∨ Stp st1) st := by
  have round : ∀ {i : Nat} {h : List Blk} {g : Nat → BitVec 64} {st : MachineState}, i < nT t →
      AtO (lz rt S σ0 m0) k 9 [1] (s522 t) (fun _ ↦ colB q hP hQ h c b hR ++ bl)
        (ColP rows lb lm q t g0 hP hQ h c b hR i) g st →
      Eventually (step1 Host.exe) (fun st1 ↦ ((i + 1 < nT t ∧ ∃ h' g', AtO (lz rt S σ0 m0) k 9 [1] (s522 t)
        (fun _ ↦ colB q hP hQ h' c b hR ++ bl) (ColP rows lb lm q t g0 hP hQ h' c b hR (i + 1)) g' st1) ∨
        (i + 1 = nT t ∧ ∃ hC g', AtO (lz rt S σ0 m0) k 9 [1] (endC t) (fun _ ↦ tblB q hP hQ hC hR ++ bl)
          (TblP rows lb lm q (t + 1) (t + 1) g0 hP hQ hC hR) g' st1)) ∨ Stp st1) st := fun hi hA ↦ by
    refine Eventually.bind (step522 e hmal ht hi hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨p, g1, hB⟩ | h1
    swap
    · exact .done _ (.inr h1)
    refine Eventually.bind (step534 e hrows hoff ht hi hB) fun st2 h2 ↦ ?_
    rcases h2 with ⟨g2, hC⟩ | h2
    swap
    · exact .done _ (.inr h2)
    exact (step544 e htau ht hi hC).mono fun st3 h3 ↦ .inl (h3.imp_left fun ⟨h4, g', h5⟩ ↦ ⟨h4, _, g', h5⟩)
  intro x
  induction x with
  | zero =>
    intro i h g st hx hA
    refine (round (by omega) hA).mono fun st1 h1 ↦ h1.imp_left fun h2 ↦ ?_
    rcases h2 with ⟨h3, -⟩ | ⟨-, h3⟩
    · omega
    · exact h3
  | succ x ih =>
    intro i h g st hx hA
    refine Eventually.bind (round (by omega) hA) fun st1 h1 ↦ ?_
    rcases h1 with (⟨-, h', g', hB⟩ | ⟨h3, -⟩) | h1
    · exact ih (i + 1) h' g' st1 (by omega) hB
    · omega
    · exact .done _ (.inr h1)

end

#guard_axioms step534
#guard_axioms round_cols
#guard_axioms step544
#guard_axioms cols_run

end ProverAsm.Bus.X64.LayoutOf.Tail
