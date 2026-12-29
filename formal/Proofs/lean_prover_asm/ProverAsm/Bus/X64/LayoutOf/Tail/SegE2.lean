module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegE1
import ProverAsm.Heavy

/-!
# `layout_of`, directives 622 to 710: the copies of one table's height

- `tab_words`: the 13 words of a table;
- `OpT`, `OpT.close`: the state with the table open;
- `callocTo`: `calloc` in the form `CTo`;
- `open622`, `step622`, `step638`: from the loop's head to the new block with the copies.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open LeanVM.Protocol.Verifier ProverAsm.Model.Layout
open ProverAsm.Model.Layout.Verifier (tablesRs TableRs)
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body
    (Blk Eff blks Al8 mal mal_ne null_test leafWord heightsOf inRegions_one inRegions_nil
  inRegions_append inRegions_perm off_off frame_split)
open ProverAsm.Bus.X64.LayoutOf.Fn

set_option linter.unusedSectionVars false

@[expose] public section

/-- The value of word `i` of table `j`. -/
def tbV (j : Nat) (g : Nat → BitVec 64) (i : Nat) : Nat :=
  if i = 2 then wdT j else if i = 12 then j else (g (140 + i)).toNat

/-- **Table `j` open**: the memory is that of `d0` outside the table's 104 bytes. -/
def OpT (rows : Vector Nat 6) (lb lm : Nat) (P : (Nat → BitVec 64) → DataMem → Prop) (hT : List Blk) (q : BitVec 64)
    (cT : Nat) (p : BitVec 64) (c j : Nat) (bl : List Blk) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  ∃ d0, HdE rows lb lm P hT q cT p c j g d0 ∧ g 123 = off q (104 * j) ∧
    (∀ i < 13, UsizeAt d0 (off (off q (104 * j)) (8 * i)) (tbV j g i)) ∧
    AgrO (hdB hT q cT p c bl) [(off q (104 * j), 104)] d0 d

end

public section

variable {rows : Vector Nat 6} {lb lm j : Nat} {d d' : DataMem} {p a : BitVec 64} {hb : List Blk}

/-- **The 13 words of a table.** -/
theorem tab_words {t : TableRs} (h : TableE d a t hb) : ∀ i < 13, ∃ v, UsizeAt d (off a (8 * i)) v ∧
    (i = 2 → v = t.columns.length) ∧ (i = 12 → v = t.opcode) := by
  obtain ⟨s, ⟨⟨⟨a0, a1, a2, -⟩, -⟩, ⟨b0, b1, b2, -⟩, -, ⟨⟨⟨c0, c1, c2, -⟩, -⟩, ⟨⟨e0, e1, e2, -⟩, -⟩⟩, op⟩, -⟩ := h
  rw [off_off] at b1 b2 c1 c2 e0 e1 e2
  rw [off_off] at e1 e2
  intro i hi
  have h0 : ∀ {v}, UsizeAt d a v → UsizeAt d (off a (8 * 0)) v := fun h ↦ by
    rwa [show off a (8 * 0) = a from BitVec.add_zero a]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, h0 a0, fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
  · exact ⟨_, a1, fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
  · exact ⟨_, a2, fun _ ↦ rfl, fun h ↦ (by cases h)⟩
  · exact ⟨_, b0, fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
  · exact ⟨_, b1, fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
  · exact ⟨_, b2, fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
  · exact ⟨_, c0, fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
  · exact ⟨_, c1, fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
  · exact ⟨_, c2, fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
  · exact ⟨_, e0, fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
  · exact ⟨_, e1, fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
  · exact ⟨_, e2, fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
  · exact ⟨_, op, fun h ↦ (by cases h), fun _ ↦ rfl⟩

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k : Nat} {σ0 : RtState} {m0 : MachineData}
  {bl hT : List Blk} {P : (Nat → BitVec 64) → DataMem → Prop} {g g' : Nat → BitVec 64} {st st' : MachineState}
  {q : BitVec 64} {cT c : Nat}

theorem HdE.words (h : HdE rows lb lm P hT q cT p c j g d) (hj : j < 6) : ∀ i < 13, ∃ v,
    UsizeAt d (off (off q (104 * j)) (8 * i)) v ∧ (i = 2 → v = wdT j) ∧ (i = 12 → v = j) := by
  have hl : j < tablesRs.length := by rw [tables_len]; exact hj
  obtain ⟨-, hx, -, -, -, h2, -⟩ := arrAt_get h.tab hl
  obtain ⟨n1, n2⟩ := tab_nums j hl
  rw [n1.symm]
  intro i hi
  obtain ⟨v, h3, h4, h5⟩ := tab_words h2 i hi
  exact ⟨v, h3, h4, fun h ↦ (h5 h).trans n2⟩

theorem OpT.ghosts (hP : Keeps 42 bl P) (h : OpT rows lb lm P hT q cT p c j bl g d) (hj : j ≤ 6) (hg : KG 42 g g')
    (hs : ∀ i ∈ gsE ++ 123 :: (List.range 13).map (140 + ·), g' i = g i) :
    OpT rows lb lm P hT q cT p c j bl g' d := by
  obtain ⟨d0, h1, h2, h3, h4⟩ := h
  refine ⟨d0, h1.move hP hj hg (fun i hi ↦ hs i (List.mem_append_left _ hi)) fun _ _ ↦ rfl,
    (hs 123 (by decide)).trans h2, fun i hi ↦ ?_, h4⟩
  have := h3 i hi
  unfold tbV at this ⊢
  rwa [hs (140 + i) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi,
      rfl⟩)))]

/-- **The table closed**: its words are the same. -/
theorem OpT.close (hP : Keeps 42 bl P) (h : OpT rows lb lm P hT q cT p c j bl g d) (hj : j ≤ 6)
    (hd : Agr (hdB hT q cT p c bl) d d') (hw : ∀ i < 13, UsizeAt d' (off (off q (104 * j)) (8 * i)) (tbV j g i)) :
    HdE rows lb lm P hT q cT p c j g d' ∧ g 123 = off q (104 * j) := by
  obtain ⟨d0, h1, h2, h3, h4⟩ := h
  refine ⟨h1.move hP hj (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) fun a ha ↦ ?_, h2⟩
  by_cases h' : InRegions [(off q (104 * j), 104)] a
  · obtain ⟨x, hx, rfl⟩ := range_offset (inRegions_one.mp h')
    have := same_word (h3 (x / 8) (by omega)) (hw (x / 8) (by omega)) (x % 8) (by omega)
    simp only [off_off] at this ⊢
    rwa [show 104 * j + 8 * (x / 8) + x % 8 = 104 * j + x by omega] at this
  · exact (hd a ha).trans (h4 a ha h')

/-- The table's words at a leaf. -/
theorem open_words {A : Cut2} {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : (tbW j).all (wordOk [] [] A.toCut A.toCut Sy) = true) (hj : j < 6) {b : BitVec 64}
    (hb : (A.regions g)[8]? = some (b, 104)) (hd : Agr [(b, 104)] st'.data.dmem d) :
    ∀ i < 13, UsizeAt d (off b (8 * i)) (tbV j g i) := fun i hi ↦ by
  have hmem : (⟨8, 8 * i, 8, if i = 2 then .lit (wdT j) else if i = 12 then .lit j else .var
      (140 + i)⟩ : Write) ∈ tbW j :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have := openWord (d := d) hm hw hb hmem (by omega) hd
  have hwd : wdT j < 2 ^ 64 := by
    have := (ln_succ j hj).2.2.2
    omega
  unfold tbV
  by_cases h1 : i = 2
  · rw [ite_eq_left h1] at this ⊢
    rwa [show ((Sym.lit (wdT j)).eval (A.envAt k g st.data)).toNat = wdT j from ofNat_toNat' hwd] at this
  · rw [ite_eq_right h1] at this ⊢
    by_cases h2 : i = 12
    · rw [ite_eq_left h2] at this ⊢
      rwa [show ((Sym.lit j).eval (A.envAt k g st.data)).toNat = j from ofNat_toNat' (by omega)] at this
    · rw [ite_eq_right h2] at this ⊢
      exact this

/-- **`calloc`** of one times `n` bytes. -/
theorem callocTo (h : CallocSpec rt S) {n : Nat} (hn : 8 ≤ n) :
    CTo Stp rt S "calloc" (fun _ ↦ []) (fun _ ↦ []) [] (fun _ m ↦ (reg m .rdi).toNat = n ∧ (reg m .rsi).toNat = 1)
      fun _ came m' ↦ came = mal (reg m' .rax) n ∧ (reg m' .rax ≠ 0 → Al8 (reg m' .rax) ∧
        BytesAt m'.dmem (reg m' .rax) (List.replicate n 0)) := by
  intro σ m ⟨hc, h1, h2⟩
  have hnn : (reg m .rdi).toNat * (reg m .rsi).toNat = n := by rw [h1, h2, Nat.mul_one]
  refine (h σ m ⟨hc.pre, by rw [hnn]; omega, hc.df⟩).mono fun st ⟨e1, e2, ⟨σ2, ⟨hpost, hres, hhole⟩, hz⟩, hdf⟩ ↦
    .inl ⟨e1, e2, σ2, mal (reg st.data .rax) n, ?_, rfl, ?_⟩
  · rw [hnn] at hres
    have hE : ∀ came : List Blk, σ2.live.Perm (came ++ σ.live) → (∀ b ∈ came, ∀ a, InRange b.1 b.2 a →
        σ.own a ∨ (m.dmem.get? a).isNone) → Eff rt S σ σ2 (InRegions []) [] came m st.data := fun came h1 h2 ↦
      ⟨frame_split hpost (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) fun q hq ↦ (inRegions_nil hq).elim, hpost.1.1, hdf,
          hhole, ⟨σ.live, .rfl, h1⟩,
        fun b hb a ha ↦ (h2 b hb a ha).imp_right .inl⟩
    rcases hres with ⟨h0, hl⟩ | ⟨h0, hh, -, hl⟩
    · rw [h0, mal, ite_eq_left rfl]
      exact hE [] (by rw [hl]; exact .rfl) fun _ h ↦ nomatch h
    · rw [mal_ne h0]
      refine hE _ (by rw [hl]; exact .rfl) fun b hb a ha ↦ ?_
      obtain rfl := List.mem_singleton.mp hb
      obtain ⟨i, hi, rfl⟩ := range_offset ha
      exact (hh.2.2 i hi).1.imp_right fun h ↦ h.resolve_right id
  · intro h0
    rw [hnn] at hres hz
    rcases hres with ⟨h0', -⟩ | ⟨-, -, hal, -⟩
    · exact absurd h0' h0
    · exact ⟨hal 3 (by decide) (by omega), (hz h0).2⟩

/-! ## The steps -/

theorem HdE.place (h : HdE rows lb lm P hT q cT p c j g d) (hj : j < 6) (hw : q.toNat + 104 * cT ≤ 2 ^ 64) :
    0 < 104 ∧ NoWrap (off q (104 * j)) 104 ∧ ∀ a, InRange (off q (104 * j)) 104 a → InRange q (104 * cT) a := by
  have := h.hok.1
  exact ⟨by decide, part_wrap hw (by omega) (Nat.succ_pos 103), fun a ha ↦ part_in hw (by omega) (Nat.succ_pos 103) ha⟩

/-- **The table opened at the loop's head.** -/
theorem open622 (e : TailEnv Stp rt S Sc σ0 m0 k) (hP : Keeps 42 bl P) (hj : j < 6)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] (e622 j) (fun _ ↦ hdB hT q cT p c bl)
      (fun g d ↦ HdE rows lb lm P hT q cT p c j g d ∧ g 123 = off q (104 * j)) g st) :
    ∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] (p622 j) (fun _ ↦ hdB hT q cT p c bl)
      (OpT rows lb lm P hT q cT p c j bl) g' st := by
  obtain ⟨hF, h123⟩ := hA.facts
  obtain ⟨-, σh, Hh⟩ := hA.p
  have hqm : (q, 104 * cT) ∈ hdB hT q cT p c bl := by simp [hdB]
  obtain ⟨o1, o2, o3⟩ := hF.place hj (Hh.wrap hqm)
  have hop : OpIn (hdB hT q cT p c bl) [(off q (104 * j), 104)] := by
    refine ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨o1, o2, fun a ha ↦ ⟨_, hqm, o3 a ha⟩⟩
  have hB := edgeN (B := o622 j) (op' := [(off q (104 * j), 104)]) (P' := fun _ d ↦
    AgrO (hdB hT q cT p c bl) [(off q (104 * j), 104)] st.data.dmem d) e.ok rfl hA hA.m hA.pc (vEo j hj) .rfl (by
      show [(g 123, 104)] = _
      rw [h123]) fun σ H ↦ ⟨hop, fun d hd ↦ hd⟩
  rw [gOf_nil] at hB
  replace hB : AtO (lz rt S σ0 m0) k (nbT []) [1] (o622 j) (fun _ ↦ hdB hT q cT p c bl)
    (fun _ d ↦ AgrO (hdB hT q cT p c bl) [(off q (104 * j), 104)] st.data.dmem d) g st := hB
  have hg : ∀ i ∈ gsE ++ [123], gOf σEp ((o622 j).envAt k g st.data) i = g i := fun i hi ↦ by
    have : ∀ i ∈ gsE ++ [123], keepG σEp [] [] i = true := by decide
    exact gOf_other (this i hi)
  have hC := edgeN (B := o622 j) (op' := [(off q (104 * j), 104)]) (P' := fun _ d ↦
    AgrO (hdB hT q cT p c bl) [(off q (104 * j), 104)] st.data.dmem d) e.ok rfl hB hB.m hB.pc (vEp j hj) .rfl (by
      show [(gOf σEp ((o622 j).envAt k g st.data) 123, 104)] = _
      rw [hg 123 (by decide), h123]) fun σ H ↦ ⟨hop, fun d hd ↦ hd⟩
  have hb8 : ((o622 j).envAt k g st.data).base 8 = off q (104 * j) :=
    (Env.base_eq (env := (o622 j).envAt k g st.data) (n := 104) rfl).trans h123
  have hv : ∀ i < 13, UsizeAt st.data.dmem (off (off q (104 * j)) (8 * i))
      (tbV j (gOf σEp ((o622 j).envAt k g st.data)) i) := fun i hi ↦ by
    obtain ⟨v, h1, h2, h3⟩ := hF.words hj i hi
    have he : gOf σEp ((o622 j).envAt k g st.data) (140 + i) = (Sym.load 8 (8 * i) 8).eval
        ((o622 j).envAt k g st.data) := by
      have : ∀ i < 13, σEp.lookup (140 + i) = some (.load 8 (8 * i) 8) := by decide
      unfold gOf sv
      rw [this i hi]
      rfl
    unfold tbV
    by_cases c1 : i = 2
    · rw [ite_eq_left c1, ← h2 c1]
      exact h1
    · rw [ite_eq_right c1]
      by_cases c2 : i = 12
      · rw [h3 c2] at h1
        rw [ite_eq_left c2]
        exact h1
      · rw [ite_eq_right c2, he, load_of (env := (o622 j).envAt k g st.data) hb8 h1]
        exact h1
  have hb8' : ((o622 j).envAt k (gOf σEp ((o622 j).envAt k g st.data)) st.data).base 8 = off q (104 * j) :=
    (Env.base_eq (env := (o622 j).envAt k (gOf σEp ((o622 j).envAt k g st.data)) st.data) (n := 104) rfl).trans
      ((hg 123 (by decide)).trans h123)
  have hD := AtO.reword (A := o622 j) hC (p622 j).words fun w hw ↦ (wEp j hj w hw).imp_right fun h ↦ ?_
  swap
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    refine ⟨rfl, ?_⟩
    have hi := List.mem_range.mp hi
    have := hv i hi
    simp only [hb8']
    have hwd : wdT j < 2 ^ 64 := by
      have := (ln_succ j hj).2.2.2
      omega
    unfold tbV at this
    by_cases c1 : i = 2
    · rw [ite_eq_left c1] at this ⊢
      rwa [show ((Sym.lit (wdT j)).eval ((o622 j).envAt k (gOf σEp ((o622 j).envAt k g st.data)) st.data)).toNat = wdT j
        from ofNat_toNat' hwd]
    · rw [ite_eq_right c1] at this ⊢
      by_cases c2 : i = 12
      · rw [ite_eq_left c2] at this ⊢
        rwa [show ((Sym.lit j).eval ((o622 j).envAt k (gOf σEp ((o622 j).envAt k g st.data)) st.data)).toNat = j
          from ofNat_toNat' (by omega)]
      · rw [ite_eq_right c2] at this ⊢
        exact this
  refine ⟨_, weak (A := p622 j) hD fun d hd ↦ ⟨st.data.dmem, hF.move hP (Nat.le_of_lt hj) (gOf_kg (by decide))
    (fun i hi ↦ hg i (List.mem_append_left _ hi)) fun _ _ ↦ rfl, (hg 123 (by decide)).trans h123, hv, hd⟩⟩

/-- What the ghosts of a new block need. -/
theorem keep127 : ∀ i ∈ gsE ++ 123 :: (List.range 13).map (140 + ·), keepG [] [(.rax, 127)] [] i = true := by decide

/-- **After `calloc`**. -/
theorem step653 (e : TailEnv Stp rt S Sc σ0 m0 k) (hcal : CallocSpec rt Sc) (hP : Keeps 42 bl P) (hj : j < 6)
    (h0 : g (70 + j) = 0)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] (b622 j 653 659) (fun _ ↦ hdB hT q cT p c bl)
      (OpT rows lb lm P hT q cT p c j bl) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] (e636 j 659)
        (fun _ ↦ mal (g' 127) (8 * wdT j) ++ hdB hT q cT p c bl) (fun g' d ↦ OpT rows lb lm P hT q cT p c j bl g' d ∧
          (g' (70 + j)).toNat = 0 ∧ (g' 127 ≠ 0 → ∀ i < wdT j, UsizeAt d (off (g' 127) (8 * i)) 0)) g' st1) ∨
      Stp st1) st := by
  obtain ⟨-, hw0, -, hw1⟩ := ln_succ j hj
  obtain ⟨x0, x1⟩ := yE j hj
  refine At2.walk e.hp hA (cuts := []) (jt := J) (shape1 (uE0 j hj)) ⟨rfl, trivial⟩ ⟨fun st1 hh ↦ ?_, trivial⟩
  obtain ⟨hm, hpc⟩ := holds_get hh
  obtain ⟨k1, k2⟩ := bAnd (vE0 j hj)
  have hkg : ∀ d2, KG 42 g (gC [] [(.rax, 127)] [] ((b622 j 653 659).envAt k g st.data) d2) := fun d2 i _ hi ↦
    gC_low (by decide) hi
  have hb8 : blks (nbT []) (b622 j 653 659) g = [(g 123, 104)] := rfl
  refine (AtO.callH (Stp := Stp) (B := e636 j 659) (P' := fun came g' d ↦ came = mal (g' 127) (8 * wdT j) ∧
    OpT rows lb lm P hT q cT p c j bl g' d ∧ (g' (70 + j)).toNat = 0 ∧
      (g' 127 ≠ 0 → ∀ i < wdT j, UsizeAt d (off (g' 127) (8 * i)) 0)) e.ok hA hm hpc
    (callocTo hcal (n := 8 * wdT j) (by omega)) k1 k2 e.hS (gv := []) .rfl (fun a h ↦ ?_)
    (fun _ _ _ _ hb ↦ nomatch hb) .nil (fun a ha ↦ (inRegions_nil ha).elim) (fun a ⟨_, h, _⟩ ↦ nomatch h)
    (fun _ _ _ ↦ ⟨?_, ?_⟩) fun σ came d2 H h1 hs hno d' hd' ↦ ?_).mono fun st2 h ↦ h.imp_left fun ⟨came, g', hB⟩ ↦ ?_
  · obtain ⟨-, σ, H⟩ := hA.p
    exact H.op_byte h
  · rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (regs_get x0 (q := (.rdi, .lit (8 * wdT j))) (by simp))]
    exact ofNat_toNat' (by omega)
  · rw [show reg st1.data .rsi = _ from hm.regs .rsi _ (regs_get x0 (q := (.rsi, .lit 1)) (by simp))]
    rfl
  · have e127 : gC [] [(.rax, 127)] [] ((b622 j 653 659).envAt k g st.data) d2 127 = reg d2 .rax := by
      unfold gC
      rw [List.find?_cons_of_pos (by simp)]
    obtain ⟨h1, h2⟩ := h1
    rw [hb8] at hd'
    have hO : OpT rows lb lm P hT q cT p c j bl g d' := H.box d' fun a ha hn ↦
      (hd' a (inRegions_append.mpr (.inr ha)) hn).trans (hs a ha)
    refine ⟨by rw [e127]; exact h1, hO.ghosts hP (Nat.le_of_lt hj) (hkg d2) fun i hi ↦ gC_other (keep127 i hi), ?_,
      ?_⟩
    · rw [hkg d2 (70 + j) (by omega) (by omega), h0]
      rfl
    · rw [e127]
      intro hne i hi
      obtain ⟨-, hz⟩ := h2 hne
      have hc : ∀ x < 8 * wdT j, d'.get? (off (reg d2 .rax) x) = some 0 := fun x hx ↦ by
        have hin : InRegions came (off (reg d2 .rax) x) := by
          rw [h1, mal_ne hne]
          exact inRegions_one.mpr (inRange_base hx)
        rw [hd' _ (inRegions_append.mpr (.inl hin)) fun h ↦ hno _ hin (H.op_byte h)]
        have := hz x (by rw [List.length_replicate]; exact hx)
        rwa [List.getElem_replicate] at this
      have := ProverAsm.Bus.X64.usizeAt_of_bytes (d := d') (a := off (reg d2 .rax) (8 * i)) (x := 0#64)
        fun x hx ↦ by
          show d'.get? (off (off (reg d2 .rax) (8 * i)) x) = _
          rw [off_off, hc _ (by omega)]
          have : ∀ x < 8, some (0 : UInt8) = some (NativeRustcX64.Sym.byteOf 0#64 x) := by decide
          exact this x hx
      exact this
  · obtain ⟨rfl, -⟩ := hB.facts
    exact ⟨g', weak hB fun d hd ↦ hd.2⟩

/-- **After `malloc`**. -/
theorem step631 (e : TailEnv Stp rt S Sc σ0 m0 k) (hmal : MallocSpec rt Sc) (hP : Keeps 42 bl P) (hj : j < 6)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] (b622 j 631 636) (fun _ ↦ hdB hT q cT p c bl)
      (OpT rows lb lm P hT q cT p c j bl) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ ∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] (e636 j 636)
      (fun _ ↦ mal (g' 127) (8 * wdT j) ++ hdB hT q cT p c bl) (OpT rows lb lm P hT q cT p c j bl) g' st1) st := by
  obtain ⟨-, hw0, -, hw1⟩ := ln_succ j hj
  obtain ⟨x0, x1⟩ := yE j hj
  refine At2.walk e.hp hA (cuts := []) (jt := J) (shape1 (uE1 j hj)) ⟨rfl, trivial⟩ ⟨fun st1 hh ↦ ?_, trivial⟩
  obtain ⟨hm, hpc⟩ := holds_get hh
  obtain ⟨k1, k2⟩ := bAnd (vE1 j hj)
  refine (AtO.alloc (B := e636 j 636) (j := 127) (sz := 8 * wdT j) (bl' := fun g' ↦ mal (g' 127) (8 * wdT j) ++
    hdB hT q cT p c bl) (P' := OpT rows lb lm P hT q cT p c j bl) e.ok hA hm hpc hmal e.hS k1 k2 ?_ (by omega)
    (fun d2 ↦ rfl) fun d2 d _ hq ↦ hq.ghosts hP (Nat.le_of_lt hj) (fun i _ hi ↦ gC_low (by decide) hi)
      fun i hi ↦ gC_other (keep127 i hi)).mono fun st2 ⟨g', hB⟩ ↦ ⟨g', hB.cst⟩
  rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (regs_get x1 (q := (.rdi, .lit (8 * wdT j))) (by simp))]
  exact ofNat_toNat' (by omega)

/-- **The allocation**: zeros when the height is 0. -/
theorem step622 (e : TailEnv Stp rt S Sc σ0 m0 k) (hmal : MallocSpec rt Sc) (hcal : CallocSpec rt Sc)
    (hP : Keeps 42 bl P) (hj : j < 6)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] (p622 j) (fun _ ↦ hdB hT q cT p c bl)
      (OpT rows lb lm P hT q cT p c j bl) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] (e636 j 659)
        (fun _ ↦ mal (g' 127) (8 * wdT j) ++ hdB hT q cT p c bl) (fun g' d ↦ OpT rows lb lm P hT q cT p c j bl g' d ∧
          (g' (70 + j)).toNat = 0 ∧ (g' 127 ≠ 0 → ∀ i < wdT j, UsizeAt d (off (g' 127) (8 * i)) 0)) g' st1) ∨
      (∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] (e636 j 636) (fun _ ↦ mal (g' 127) (8 * wdT j) ++ hdB hT q cT p c bl)
        (OpT rows lb lm P hT q cT p c j bl) g' st1) ∨ Stp st1) st := by
  refine At2.walk e.hp hA (cuts := [631, 653]) (jt := J) (shape2 (uE j hj)) ⟨trivial, trivial, trivial⟩
      ⟨fun st1 hh ↦ ?_,
    fun st1 hh ↦ ?_, trivial⟩
  · have h0 : g (70 + j) = 0 := (null_test (.var (70 + j)) hh.2.1.1).mpr rfl
    obtain ⟨hm, hpc⟩ := holds_get hh
    have hB := edgeN (B := b622 j 653 659) (P' := fun _ d ↦ OpT rows lb lm P hT q cT p c j bl g d) e.ok rfl hA hm hpc
      (vEa j hj) .rfl rfl fun σ H ↦ ⟨H.opn, fun d hd ↦ H.box d hd⟩
    rw [gOf_nil] at hB
    exact (step653 e hcal hP hj h0 (P := P) (weak (A := b622 j 653 659) hB fun _ h ↦ h)).mono fun _ h ↦ h.imp_right .inr
  · obtain ⟨hm, hpc⟩ := holds_get hh
    have hB := edgeN (B := b622 j 631 636) (P' := fun _ d ↦ OpT rows lb lm P hT q cT p c j bl g d) e.ok rfl hA hm hpc
      (vEb j hj) .rfl rfl fun σ H ↦ ⟨H.opn, fun d hd ↦ H.box d hd⟩
    rw [gOf_nil] at hB
    exact (step631 e hmal hP hj (P := P) (weak (A := b622 j 631 636) hB fun _ h ↦ h)).mono fun _ h ↦ .inr (.inl h)

end

#guard_axioms open622
#guard_axioms step622

end ProverAsm.Bus.X64.LayoutOf.Tail
