module

public import ProverAsm.Bus.X64.LayoutOf.Tail.CkE
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegD6
import ProverAsm.Heavy

/-!
# `layout_of`, directives 584 to 622: the verifier's `tables()` again, and the first six sizes

- `kpE`: the columns' sizes after `j` tables;
- `HdE`: the state of the loop over the tables, `HdE.move`;
- `step584`, `step587`: from 584 to the loop's head.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open LeanVM.Protocol.Verifier ProverAsm.Model.Layout
open ProverAsm.Model.Layout.Verifier (tablesRs)
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks Al8 mal mal_ne null_test leafWord heightsOf inRegions_one inRegions_nil
  inRegions_append inRegions_perm off_off)
open ProverAsm.Bus.X64.LayoutOf.Fn

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The columns' sizes after `j` tables.** -/
def kpE (rows : Vector Nat 6) (lb lm j : Nat) : List Nat :=
  [lm, lm, lm, lm, lb, kaT rows 5 + 6] ++ (List.range j).flatMap fun i ↦ List.replicate (wdT i) (kaT rows i)

/-- The ghosts of the loop. -/
def gsE : List Nat := [90, 91, 124, 125, 126]

/-- **The loop over the tables**: the tables at `q` of capacity `cT`, the sizes at `p` of capacity `c`,
    those of the first
`j` tables done. -/
structure HdE (rows : Vector Nat 6) (lb lm : Nat) (P : (Nat → BitVec 64) → DataMem → Prop) (hT : List Blk)
    (q : BitVec 64) (cT : Nat) (p : BitVec 64) (c j : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop where
  keep : P g d
  g90 : (g 90).toNat = cT
  g91 : g 91 = q
  g124 : (g 124).toNat = c
  g125 : g 125 = p
  g126 : g 126 = off q 624
  tab : ArrAt TableE 104 d q tablesRs hT
  hok : HdrOk cT q 6
  arr : Arr8 d p (kpE rows lb lm j)
  room : lnT j ≤ c
  al : Al8 p

/-- Its blocks. -/
def hdB (hT : List Blk) (q : BitVec 64) (cT : Nat) (p : BitVec 64) (c : Nat) (bl : List Blk) : List Blk :=
  hT ++ [(q, 104 * cT)] ++ [(p, 8 * c)] ++ bl

end

public section

/-! ## The model -/

variable {rows : Vector Nat 6} {lb lm j : Nat}

theorem kpE_len (hj : j ≤ 6) : (kpE rows lb lm j).length = lnT j := by
  have h : (kpE rows lb lm j).length = 6 + ((List.range j).map wdT).sum := by
    simp only [kpE, List.length_append, List.length_cons, List.length_nil, List.length_flatMap, List.length_replicate]
  have : ∀ j ≤ 6, 6 + ((List.range j).map wdT).sum = lnT j := by decide
  rw [h, this j hj]

theorem kpE_succ : kpE rows lb lm (j + 1) = kpE rows lb lm j ++ List.replicate (wdT j) (kaT rows j) := by
  simp only [kpE, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]

theorem ln_succ : ∀ j < 6, lnT (j + 1) = lnT j + wdT j ∧ 0 < wdT j ∧ lnT (j + 1) ≤ 210 ∧ wdT j ≤ 137 := by decide

/-- **The end is the model's list.** -/
theorem kpE_all : kpE rows lb lm 6 = columnKappasRs lm lb (heightsOf rows) := by
  rw [columnKappasRs_eq]
  have hs : tables.map (fun t ↦ (t.opcode, t.width)) = [(0, 15), (1, 15), (2, 8), (3, 15), (4, 14), (5, 137)] := by
    decide +kernel
  have h : ∀ f : Nat × Nat → List Nat, tables.flatMap (fun t ↦ f (t.opcode, t.width)) = [(0, 15), (1, 15), (2, 8), (3,
      15),
      (4, 14), (5, 137)].flatMap f := fun f ↦ by rw [← hs, List.flatMap_map]
  unfold columnKappas
  rw [h fun x ↦ List.replicate x.2 ((heightsOf rows).getD x.1 0)]
  rfl

/-- The tables' numbers of columns and opcodes. -/
theorem tab_nums : ∀ (j : Nat) (h : j < tablesRs.length),
    tablesRs[j].columns.length = wdT j ∧ tablesRs[j].opcode = j := by
  decide +kernel

/-! ## Words and arrays of words -/

variable {d d' : DataMem} {p : BitVec 64}

theorem arr8_move {xs : List Nat} {n : Nat} (h : Arr8 d p xs) (hn : 8 * xs.length ≤ n) (hd : Agr [(p, n)] d d') :
    Arr8 d' p xs := fun i hi ↦ ProverAsm.Bus.X64.UsizeAt.of_eq (h i hi) fun x hx ↦ hd _ (inRegions_one.mpr (by
      show InRange p n (off (off p (8 * i)) x)
      rw [off_off]
      exact inRange_base (by omega)))

theorem arr8_app {xs : List Nat} {w v : Nat} (h : Arr8 d p xs)
    (hv : ∀ i < w, UsizeAt d (off p (8 * (xs.length + i))) v) : Arr8 d p (xs ++ List.replicate w v) := fun i hi ↦ by
  by_cases h1 : i < xs.length
  · rw [List.getElem_append_left h1]
    exact h i h1
  · rw [List.length_append, List.length_replicate] at hi
    rw [List.getElem_append_right (by omega), List.getElem_replicate]
    have := hv (i - xs.length) (by omega)
    rwa [show xs.length + (i - xs.length) = i by omega] at this

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k : Nat} {σ0 : RtState} {m0 : MachineData}
  {bl hT : List Blk} {P : (Nat → BitVec 64) → DataMem → Prop} {g g' : Nat → BitVec 64} {st st' : MachineState}
  {q : BitVec 64} {cT c : Nat}

/-- **A word of an open range** after the code's writes, and in every memory with the same bytes there. -/
theorem openWord {A : Cut2} {Sy : SState} {ws : List Write} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : ws.all (wordOk [] [] A.toCut A.toCut Sy) = true) {r o n : Nat} {b : BitVec 64} {v : Sym}
    (hb : (A.regions g)[r]? = some (b, n)) (hmem : (⟨r, o, 8, v⟩ : Write) ∈ ws) (ho : o + 8 ≤ n)
    (hd : Agr [(b, n)] st'.data.dmem d) : UsizeAt d (off b o) (v.eval (A.envAt k g st.data)).toNat :=
  ProverAsm.Bus.X64.UsizeAt.of_eq (leafWord (st := st) hm (List.all_eq_true.mp hw _ hmem) hb) fun x hx ↦
    hd _ (inRegions_one.mpr (by
      show InRange b n (off (off b o) x)
      rw [off_off]
      exact inRange_base (by omega)))

theorem HdE.move (hP : Keeps 42 bl P) (h : HdE rows lb lm P hT q cT p c j g d) (hj : j ≤ 6) (hg : KG 42 g g')
    (hs : ∀ i ∈ gsE, g' i = g i) (hd : Agr (hdB hT q cT p c bl) d d') : HdE rows lb lm P hT q cT p c j g' d' where
  keep := hP g g' d d' hg (hd.sub fun b hb ↦ List.mem_append_right _ hb) h.keep
  g90 := (congrArg BitVec.toNat (hs 90 (by decide))).trans h.g90
  g91 := (hs 91 (by decide)).trans h.g91
  g124 := (congrArg BitVec.toNat (hs 124 (by decide))).trans h.g124
  g125 := (hs 125 (by decide)).trans h.g125
  g126 := (hs 126 (by decide)).trans h.g126
  tab := arr_agr tableE_movable h.tab (c := cT) h.hok.1 (hd.sub fun b hb ↦ by
    simp only [hdB, List.mem_append] at hb ⊢
    exact .inl (.inl hb))
  hok := h.hok
  arr := arr8_move h.arr (n := 8 * c) (by rw [kpE_len hj]; exact Nat.mul_le_mul_left 8 h.room) (hd.sub fun b hb ↦ by
    simp only [hdB, List.mem_append] at hb ⊢
    exact .inl (.inr hb))
  room := h.room
  al := h.al

/-! ## The steps -/

theorem rb584 : rebOk c584 [] bdA [] wsE = true := by decide +kernel
theorem rs584 : rsOk 912 (nbT []) e584 = true ∧ rsOk 912 (nbT []) (e587 (.var 92)) = true := by decide +kernel
theorem w587 : ∀ w ∈ (e587 (.lit 6)).words, w ∈ (e587 (.var 92)).words ∨ w = sp 256 (.lit 6) := by decide +kernel

/-- **The second call of `tables()`.** -/
theorem step584 (e : TailEnv Stp rt S Sc σ0 m0 k) (hT : TabTo Stp rt Sc) (hP : Keeps 42 bl P)
    (hA : AtO (lz rt S σ0 m0) k 9 [1] c584 (fun _ ↦ bl) P g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ hT g', AtO (lz rt S σ0 m0) k (nbT []) [1] (e587 (.lit 6))
      (fun _ ↦ hT ++ [(g' 91, 104 * (g' 90).toNat)] ++ bl) (fun g d ↦ P g d ∧ TabP hT g d) g' st1) ∨ Stp st1) st := by
  obtain ⟨g1, kg, -, hA⟩ := e.toCs (cs := []) (ret := 587) hA rfl (fun _ h ↦ nomatch h) (by decide) rb584
  replace hA : AtO (lz rt S σ0 m0) k (nbT []) [1] e584 (fun _ ↦ bl) P g1 st :=
    AtO.conv hA rfl .rfl fun d hd ↦ hP g g1 _ d (fun j h1 h2 ↦ kg j (by omega) h2) hd hA.facts
  have hb0 := hA.b0 rs584.1
  refine At2.walk e.hp hA (cuts := []) (jt := J) (shape1 uA) ⟨rfl, trivial⟩ ⟨fun st1 hh ↦ ?_, trivial⟩
  obtain ⟨hm, hpc⟩ := holds_get hh
  obtain ⟨k1, k2⟩ := bAnd vA
  have rdi : reg st1.data .rdi = off (lz rt S σ0 m0).base 248 :=
    reg_ptr hm 248 (regs_get yA (q := (.rdi, .ptr 0 248)) (by simp)) hb0
  have hlim : ∀ {a}, InLim (e584.envAt k g1 st.data) [(0, 248, 272)] a ↔
      InRange (off (lz rt S σ0 m0).base 248) 24 a := e.lim (o := 248) (n := 24) hA rs584.1 (by decide) (by decide)
  refine (AtO.callK (B := e587 (.var 92)) (P' := fun came g d ↦ P g d ∧ (g 92).toNat = 6 ∧ ∃ hT, TabP hT g d ∧
    came.Perm (hT ++ bufT g)) e.ok hA hm hpc hT k1 k2 e.hS (gv := []) (rest := bl) .rfl
    (fun a h ↦ (inRegions_nil h).elim) (fun hsp b hb ↦ ?_) (List.pairwise_singleton _ _) (fun a ha ↦ ?_)
    (fun a ha ↦ e.mine (by decide) (by decide) (hlim.mp ha)) (fun σ H hsp ↦ ?_)
    fun σ came d2 H hq hs _ d' hd' ↦ ?_).mono fun st2 h ↦ h.imp_left fun ⟨came, g', hB⟩ ↦ ?_
  · obtain rfl := List.mem_singleton.mp hb
    exact e.ob hsp (o := 248) (by decide) (by decide) (Nat.succ_pos 23) rdi
  · exact hlim.mpr ((congrArg (InRange · 24 a) rdi).mp (inRegions_one.mp ha))
  · have ha : ∀ a, InRegions [(reg st1.data .rdi, 24)] a → (lz rt S σ0 m0).Mine a ∨ InRegions bl a := fun a h ↦
      .inl (e.mine (o := 248) (n := 24) (by decide) (by decide) ((congrArg (InRange · 24 a) rdi).mp
          (inRegions_one.mp h)))
    exact ⟨(congrArg (·.toNat % 16) hsp).trans e.base_al.1, e.image e.img H hsp ha, e.image e.fmt H hsp ha⟩
  · obtain ⟨sh, rfl, ht⟩ := hq
    rw [rdi] at ht
    obtain ⟨hT, ⟨u0, u1, u2⟩, h1, h2, h3⟩ := tables_buf ht
    rw [off_off] at u1 u2
    have e90 : (gC [] [] [(0, 248, 90), (0, 256, 91), (0, 264, 92)] (e584.envAt k g1 st.data) d2 90).toNat =
        sh.buf.cap := by
      show (word d2.dmem ((e584.envAt k g1 st.data).base 0 + BitVec.ofNat 64 248)).toNat = _
      rw [hb0]
      exact word_of u0
    have e91 : gC [] [] [(0, 248, 90), (0, 256, 91), (0, 264, 92)] (e584.envAt k g1 st.data) d2 91 = sh.buf.ptr := by
      apply BitVec.eq_of_toNat_eq
      show (word d2.dmem ((e584.envAt k g1 st.data).base 0 + BitVec.ofNat 64 256)).toNat = _
      rw [hb0]
      exact word_of u1
    have e92 : (gC [] [] [(0, 248, 90), (0, 256, 91), (0, 264, 92)] (e584.envAt k g1 st.data) d2 92).toNat = 6 := by
      show (word d2.dmem ((e584.envAt k g1 st.data).base 0 + BitVec.ofNat 64 264)).toNat = _
      rw [hb0]
      exact word_of u2
    have hag : Agr (sh.blocks ++ bl) d2.dmem d' := fun a ha ↦ hd' a ha inRegions_nil
    refine ⟨hP g1 _ st1.data.dmem d' (fun j _ hj ↦ gC_low (by decide) hj)
      (fun a ha ↦ (hag a (inRegions_append.mpr (.inr ha))).trans (hs a ha)) (H.box _ fun _ _ _ ↦ rfl), e92, hT, ⟨?_,
          ?_⟩, ?_⟩
    · rw [e90, e91]
      exact h1
    · rw [e91]
      exact arr_agr tableE_movable h2 (c := sh.buf.cap) h1.1 (hag.sub fun b hb ↦
        List.mem_append_left _ (h3.mem_iff.mpr hb))
    · unfold bufT
      rw [e90, e91]
      exact h3
  · obtain ⟨p1, p2, hT, p3, p4⟩ := hB.facts
    refine ⟨hT, g', AtO.conv (A := e587 (.lit 6)) (P := fun g d ↦ P g d ∧ (g 92).toNat = 6 ∧ ∃ hT, TabP hT g d ∧
      came.Perm (hT ++ bufT g)) (AtO.reword (A := e587 (.var 92)) hB (e587 (.lit 6)).words fun w hw ↦ ?_) rfl
      (p4.symm.append_right _) fun d hd ↦ ⟨hP g' g' _ d (fun _ _ _ ↦ rfl)
        (hd.sub fun b hb ↦ List.mem_append_right _ hb) p1, p3.1, ?_⟩⟩
    · refine (w587 w hw).imp_right fun h ↦ ⟨by rw [h]; rfl, ?_⟩
      subst h
      have hw := hB.m.known (sp 256 (.var 92)) (by decide +kernel)
      have hu : UsizeAt st2.data.dmem (off (((e587 (.var 92)).envAt k g' st2.data).base 0) 264) (g' 92).toNat :=
        ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi ↦ by
          have := hw i hi
          rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
      rw [p2] at hu
      exact hu
    · exact arr_agr tableE_movable p3.2 (c := (g' 90).toNat) p3.1.1 (hd.sub fun b hb ↦
        List.mem_append_left _ (p4.mem_iff.mpr hb))

theorem gOf_kg {σs : List (Nat × Sym)} (h : newG σs [] [] = true) {A : Cut2} {d : MachineData} :
    KG 42 g (gOf σs (A.envAt k g d)) := fun _ _ hj ↦ gOf_low h hj

/-- The first six words. -/
theorem first_words {env : Env} (h5 : (env.vars 75).toNat ≤ 30) (hq : ∀ x ∈ wD, UsizeAt d (off p x.off)
    (x.v.eval env).toNat) (h3 : (env.vars 3).toNat = lm) (h4 : (env.vars 4).toNat = lb)
    (h75 : (env.vars 75).toNat = kaT rows 5) : Arr8 d p (kpE rows lb lm 0) := by
  intro i hi
  have w : ∀ {o : Nat} {v : Sym}, (⟨8, o, 8, v⟩ : Write) ∈ wD → UsizeAt d (off p o)
      (v.eval env).toNat := fun hv ↦ hq _ hv
  have hl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
    have : i < 6 := hi
    omega
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← h3]; exact w (o := 0) (v := .var 3) (by simp [wD])
  · rw [← h3]; exact w (o := 8) (v := .var 3) (by simp [wD])
  · rw [← h3]; exact w (o := 16) (v := .var 3) (by simp [wD])
  · rw [← h3]; exact w (o := 24) (v := .var 3) (by simp [wD])
  · rw [← h4]; exact w (o := 32) (v := .var 4) (by simp [wD])
  · have := w (o := 40) (v := .bin .add .W64 (.lit 6) (.var 75)) (by simp [wD])
    rw [show ((Sym.bin .add .W64 (.lit 6) (.var 75)).eval env).toNat = kaT rows 5 + 6 from ?_] at this
    · exact this
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), h75]

/-- **The block of the first six sizes, to the loop's head.** -/
theorem step587 (e : TailEnv Stp rt S Sc σ0 m0 k) (hmal : MallocSpec rt Sc) (hP : Keeps 42 bl P)
    (htau : ∀ g d, P g d → ∀ i < 6, (g (70 + i)).toNat = kaT rows i) (hka : ∀ i < 6, kaT rows i ≤ 30)
    (hlm : (reg m0 .rdx).toNat = lm) (hlb : (reg m0 .rsi).toNat = lb)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] (e587 (.lit 6)) (fun _ ↦ hT ++ [(g 91, 104 * (g 90).toNat)] ++ bl)
      (fun g d ↦ P g d ∧ TabP hT g d) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ p g', AtO (lz rt S σ0 m0) k (nbT []) [1] (e622 0)
      (fun _ ↦ hdB hT (g 91) (g 90).toNat p 6 bl) (fun g' d ↦ HdE rows lb lm P hT (g 91) (g 90).toNat p 6 0 g' d ∧
        g' 123 = off (g 91) (104 * 0)) g' st1) ∨ Stp st1) st := by
  refine Eventually.bind (p := fun st1 ↦ ∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] e592
    (fun g' ↦ mal (g' 125) 48 ++ (hT ++ [(g 91, 104 * (g 90).toNat)] ++ bl)) (fun g' d ↦ (P g' d ∧ TabP hT g' d ∧
      g' 90 = g 90 ∧ g' 91 = g 91) ∧ (g' 125 ≠ 0 → Al8 (g' 125))) g' st1) ?_ fun st1 ⟨g1, hB⟩ ↦ ?_
  · refine At2.walk e.hp hA (cuts := []) (jt := J) (shape1 uB) ⟨rfl, trivial⟩ ⟨fun st1 hh ↦ ?_, trivial⟩
    obtain ⟨hm, hpc⟩ := holds_get hh
    obtain ⟨k1, k2⟩ := bAnd vB
    refine AtO.alloc (j := 125) (sz := 48) e.ok hA hm hpc hmal e.hS k1 k2 ?_ (by decide) (fun d2 ↦ rfl)
      fun d2 d ha hq ↦ ⟨⟨hP g _ d d (fun j _ hj ↦ gC_low (by decide) hj) (fun _ _ ↦ rfl) hq.1, hq.2, rfl, rfl⟩, ha⟩
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (regs_get yB (q := (.rdi, .lit 48)) (by simp))]
    rfl
  have hB := hB.cst
  obtain ⟨⟨-, -, e90, e91⟩, -⟩ := hB.facts
  refine At2.walk e.hp hB (cuts := [594]) (jt := J) (shape2 uC) ⟨rfl, trivial, trivial⟩ ⟨fun st2 hh ↦ ?_,
    fun st2 hh ↦ ?_, trivial⟩
  · obtain ⟨hm, hpc⟩ := holds_get hh
    exact .done _ (.inr (e.stop _ (ProverAsm.Bus.X64.LayoutOf.Body.allocStop_of hm hpc (.inl rfl))))
  have hne : g1 125 ≠ 0 := fun h ↦ Bool.noConfusion ((null_test (.var 125) hh.2.1.1).mp h)
  obtain ⟨hm, hpc⟩ := holds_get hh
  have hbl : mal (g1 125) 48 ++ (hT ++ [(g 91, 104 * (g 90).toNat)] ++ bl) =
      [(g1 125, 48)] ++ (hT ++ [(g 91, 104 * (g 90).toNat)] ++ bl) := by rw [mal_ne hne]
  rw [hbl] at hB
  have hC := edgeN (B := e594) (op' := [(g1 125, 48)]) (P' := fun G d ↦ G = g1 ∧ ∃ d0, (P g1 d0 ∧ TabP hT g1 d0) ∧
    Al8 (g1 125) ∧ AgrO ([(g1 125, 48)] ++ (hT ++ [(g 91, 104 * (g 90).toNat)] ++ bl)) [(g1 125, 48)] d0 d)
      e.ok rfl hB hm hpc vC .rfl rfl fun σ H ↦ ?_
  swap
  · obtain ⟨⟨h1, h2, -⟩, h3⟩ := H.box _ fun _ _ _ ↦ rfl
    obtain ⟨-, hw, -⟩ := H.apart.2.2 _ (H.block (b := (g1 125, 48)) (by simp))
    refine ⟨⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩, fun d hd ↦ ⟨gOf_nil, _, ⟨h1, h2⟩, h3 hne, hd⟩⟩
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨Nat.succ_pos 47, hw, fun a ha ↦ ⟨_, by simp, ha⟩⟩
  rw [gOf_nil] at hC
  replace hC : AtO (lz rt S σ0 m0) k (nbT []) [1] e594 _ _ g1 st2 := hC
  have hr8 : (e594.regions g1)[8]? = some (g1 125, 48) := rfl
  have hb8 : (e594.envAt k g1 st2.data).base 8 = g1 125 :=
    Env.base_eq (env := e594.envAt k g1 st2.data) (n := 48) rfl
  have f3 : g1 3 = reg m0 .rdx := hC.fixed.regs .rdx
  have f4 : g1 4 = reg m0 .rsi := hC.fixed.regs .rsi
  refine At2.walk e.hp hC (cuts := [622]) (jt := J) (shape1 uD) ⟨trivial, trivial⟩ ⟨fun st3 hh ↦ ?_, trivial⟩
  obtain ⟨hm, hpc⟩ := holds_get hh
  have hpm : (hdB hT (g 91) (g 90).toNat (g1 125) 6 bl).Perm
      ([(g1 125, 48)] ++ (hT ++ [(g 91, 104 * (g 90).toNat)] ++ bl)) :=
    List.perm_iff_count.mpr fun y ↦ by
      simp only [hdB, show 8 * 6 = 48 from rfl, List.count_append]
      omega
  refine .done _ (.inl ⟨g1 125, _, edgeN (B := e622 0) (op' := []) (P' := fun g' d ↦
    HdE rows lb lm P hT (g 91) (g 90).toNat (g1 125) 6 0 g' d ∧ g' 123 = off (g 91) (104 * 0)) e.ok rfl hC hm hpc vD hpm
      rfl fun σ H ↦ ⟨opIn_nil, fun d hd ↦ ?_⟩⟩)
  obtain ⟨-, d0, ⟨h1, h2, h2'⟩, h3, hag⟩ := H.box _ fun _ _ _ ↦ rfl
  have hlow : ∀ {j}, j < 90 → gOf σD (e594.envAt k g1 st2.data) j = g1 j := fun hj ↦ gOf_low (by decide) hj
  have h125 : gOf σD (e594.envAt k g1 st2.data) 125 = g1 125 := by
    show (e594.envAt k g1 st2.data).base 8 + BitVec.ofInt 64 0 = _
    rw [hb8]
    exact BitVec.add_zero _
  have hofr : ∀ a, InRegions (hT ++ [(g 91, 104 * (g 90).toNat)] ++ bl) a → ¬ InRegions [(g1 125, 48)] a :=
    fun a ha h ↦ H.off_other (l := [(g1 125, 48)]) (r := hT ++ [(g 91, 104 * (g 90).toNat)] ++ bl) .rfl h ha
  have hr : Agr (hT ++ [(g 91, 104 * (g 90).toNat)] ++ bl) d0 d := fun a ha ↦ by
    have ha' : InRegions ([(g1 125, 48)] ++ (hT ++ [(g 91, 104 * (g 90).toNat)] ++ bl)) a :=
      inRegions_append.mpr (.inr ha)
    exact (hd a ((inRegions_perm hpm).mpr ha') fun h ↦ (inRegions_nil h).elim).trans (hag a ha' (hofr a ha))
  have h75 := htau g1 d0 h1 5 (by decide)
  refine ⟨⟨hP g1 _ d0 d (fun j _ hj ↦ hlow hj) (hr.sub fun b hb ↦ List.mem_append_right _ hb) h1,
    congrArg BitVec.toNat e90, e91, rfl, h125, ?_, ?_, ?_, ?_, Nat.le_refl 6, h3⟩, ?_⟩
  · show BinOp.apply .add .W64 (g1 91) (BitVec.ofNat 64 624) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [e91]
  · rw [e91] at h2'
    refine arr_agr tableE_movable h2' (c := (g 90).toNat) (by rw [← e90]; exact h2.1) (hr.sub fun b hb ↦
      List.mem_append_left _ hb)
  · rw [← e90, ← e91]
    exact h2
  · refine first_words (env := e594.envAt k g1 st2.data) (h75.trans_le (hka 5 (by decide))) (fun x hx ↦ ?_)
      ((congrArg BitVec.toNat f3).trans hlm) ((congrArg BitVec.toNat f4).trans hlb) h75
    have hx' : x.r = 8 ∧ x.n = 8 ∧ x.off + 8 ≤ 48 := by
      have : ∀ x ∈ wD, x.r = 8 ∧ x.n = 8 ∧ x.off + 8 ≤ 48 := by decide
      exact this x hx
    obtain ⟨r, o, n, v⟩ := x
    obtain ⟨rfl, rfl, h4⟩ := hx'
    exact openWord hm wdD hr8 hx h4 fun a ha ↦ hd a ((inRegions_perm hpm).mpr (inRegions_append.mpr (.inl ha)))
      fun h ↦ (inRegions_nil h).elim
  · show g1 91 = _
    rw [e91]
    exact (BitVec.add_zero _).symm

end

#guard_axioms step584
#guard_axioms step587

end ProverAsm.Bus.X64.LayoutOf.Tail
