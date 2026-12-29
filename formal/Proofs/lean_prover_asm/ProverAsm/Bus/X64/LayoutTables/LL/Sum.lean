module

public import ProverAsm.Bus.X64.LayoutTables.LL.Add
public import ProverAsm.Bus.X64.LayoutTables.Arith.AddS

/-!
# `layout_limb`: the sum's loop

The array's elements are records at `64 + 32 i`; the sum is a record at 216, or at 160 as `add` reads it, of height
`0` (`hzS`). Before each `add` the leaf moves the element to 184 and the sum from 216 to 160, or writes
`Form::default()` at 160 for the first (`Held.addEmpty`); the element then is the first record, which `Held.rot`
makes the last (`l_sum`). The steps for the three arrays: `[1, 1, 0]`, `[1, 1, 1]` and `[0, 0, 1]`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.LL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP)
open ProverX64V3Clmul.Verifier.LayoutLayoutLimb

set_option Elab.async false

@[expose] public section

/-- The sum's offsets, of height `0`: 160 (as `add` reads it) and 216 (as `add` writes it). -/
abbrev hzS : List Nat := [160, 216]

/-- **The first record made the last.** -/
theorem gat_rot {q : Nat × FormRs} {fs : List (Nat × FormRs)} {hz : List Nat} {d : DataMem} {fr : BitVec 64}
    {s : GShape} (h : GAt (rL (q :: fs) hz) d fr s) :
    ∃ s', GAt (rL (fs ++ [q]) hz) d fr s' ∧ (s'.blocks (rL (fs ++ [q]) hz)).Perm (s.blocks (rL (q :: fs) hz)) := by
  obtain ⟨t, cols, names, fl, forms, vecs⟩ := s
  obtain ⟨ht, hc, hfl, hl, hfs⟩ := h
  obtain ⟨t0, l0, rfl⟩ : ∃ t0 l0, forms = t0 :: l0 := by
    cases forms with
    | nil => simp at hl
    | cons a l => exact ⟨a, l, rfl⟩
  simp only [List.length_cons] at hl
  refine ⟨⟨t, cols, names, fl, l0 ++ [t0], vecs⟩, ⟨ht, hc, hfl, by simp; omega, fun i hi hi' => ?_⟩, ?_⟩
  · simp only [List.length_append, List.length_singleton] at hi hi'
    rcases Nat.lt_or_ge i fs.length with h1 | h1
    · rw [List.getElem_append_left h1, List.getElem_append_left (show i < l0.length by omega)]
      have := hfs (i + 1) (by simp; omega) (by simp; omega)
      simpa using this
    · obtain rfl : i = fs.length := by omega
      rw [List.getElem_append_right (le_refl _), List.getElem_append_right (show l0.length ≤ fs.length by omega)]
      have := hfs 0 (by simp) (by simp)
      simpa [hl] using this
  · simp only [GShape.blocks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact List.Perm.append_left _ List.perm_append_comm

section
variable [Host] {k : Nat} {rt : Runtime} {S Sa : Nat} {σ0 : RtState} {e o miss : Option Nat} {m0 : MachineData}
  {P : (Nat → BitVec 64) → Prop}

/-- **The facts with the first record made the last.** -/
theorem Held.rot {F : Nat} {Q : (Nat → BitVec 64) → Prop} {q : Nat × FormRs} {fs : List (Nat × FormRs)}
    {hz : List Nat} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData}
    (h : Held rt σ0 m0 F Q (rL (q :: fs) hz) pad g d) : Held rt σ0 m0 F Q (rL (fs ++ [q]) hz) pad g d := by
  obtain ⟨hdf, hQ, hpad, σ, s, hrt, hperm, hnb, hat⟩ := h
  obtain ⟨s', hat', hp⟩ := gat_rot hat
  have hall : (pad ++ s'.blocks (rL (fs ++ [q]) hz)).Perm (pad ++ s.blocks (rL (q :: fs) hz)) :=
    List.Perm.append_left _ hp
  exact ⟨hdf, hQ, hpad, σ, s', hrt, hperm.trans (hall.append_right σ0.live).symm,
    fun x hx => hnb x (hall.mem_iff.mp hx), hat'⟩

/-- **`Form::default()` at the frame's 160 made a record**: root, height and length `0`. -/
theorem Held.addEmpty {Q : (Nat → BitVec 64) → Prop} {fs : List (Nat × FormRs)} {pad : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {d : MachineData} (h : Held rt σ0 m0 544 Q (rL fs hzS) pad g d)
    (h0 : UsizeAt d.dmem (frB 544 m0 + BitVec.ofNat 64 160) 0)
    (h8 : UsizeAt d.dmem (frB 544 m0 + BitVec.ofNat 64 168) 0)
    (h16 : UsizeAt d.dmem (frB 544 m0 + BitVec.ofNat 64 176) 0) :
    Held rt σ0 m0 544 Q (rL (fs ++ [(160, ({} : FormRs))]) hzS) pad g d := by
  have e8 : off (off (frB 544 m0) 160) (24 * 0 + 8) = frB 544 m0 + BitVec.ofNat 64 168 := by
    rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have e16 : off (off (frB 544 m0) 160) 16 = frB 544 m0 + BitVec.ofNat 64 176 := by
    rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.addForm (o := 160) (t := none) (pad' := pad) (by simp [formBlocks]) ⟨h0, by rw [e16]; exact h16, rfl⟩
    fun _ i hi => ⟨0, by obtain rfl : i = 0 := by omega
                         rw [e8]; exact h8, le_refl _⟩

/-- A word `0` a leaf wrote on the frame. -/
theorem zero_word {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d) {b : BitVec 64}
    (hb : env.regions[0]? = some (b, 552)) {o : Nat} (ho : o + 8 ≤ 552) (hw : wrote Sy 0 o (.lit 0) = true) :
    UsizeAt d.dmem (b + BitVec.ofNat 64 o) 0 := by
  have := usize_leaf hm hb ho (wrote_spec hw)
  simpa [Sym.eval] using this

/-- **An `add` of the sum at 160 (`f`) and the element at 184 (`F`)**, after the leaf (`hF`, the element the first
record): their sum a record at 216, the other records `rest` kept. -/
theorem l_sum (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 544 ≤ S) (h : LayoutLimbPre rt S σ0 e o miss m0)
    (hP : PK P) {A B : Cut2} (hAs : Std A = true) (hAd : DirtyOk 544 A = true) (hBl : B.rs.length ≤ 7)
    (hBal : B.aliases = []) (hBb : B.bounds = []) {rest : List (Nat × FormRs)} {f F : FormRs} (hfs : f.Sorted)
    (hlen : (f.add F).terms.length ≤ 11) {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtLL k S σ0 m0 A P0 g st) (h22 : MissG m0 g) (hPg : PL m0 P g)
    (hbl : BlkIn 7 A g []) {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call formAddLabel B.i))
    (hF : Held rt σ0 m0 544 (PL m0 P) (rL ((184, F) :: (rest ++ [(160, f)])) hzS) [] g st1.data)
    (hok : callOk2 [] [] sumRes A B 7 Sy [(0, 0, 544)] addW [] = true) (hlo : LimOk A [(0, 0, 544)] = true)
    (hcv : (A.dirty ++ [(0, 0, 544)] ++ addW).all (coveredP [] (exOf [] sumRes) A B 7) = true)
    (hregs : addRegs Sy = true) (hrec : ∀ q ∈ rest, q.1 + 24 ≤ 160) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtLL k S σ0 m0 B
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL (rest ++ [(216, f.add F)]) hzS) [] g d) g' st2) st1 := by
  simp only [addRegs, Bool.and_eq_true, beq_iff_eq] at hregs
  obtain ⟨⟨⟨hrsp, hrdi⟩, hrsi⟩, hrdx⟩ := hregs
  have hF' : Held rt σ0 m0 544 (PL m0 P) (rL (rest ++ [(160, f), (184, F)]) hzS) [] g st1.data := by
    have := Held.rot hF
    simpa [List.append_assoc] using this
  exact l_add hadd hSa h hAs hAd hBl hBal hfs hA h22 hbl hm hpc hF' (by decide) (by decide) hok hlo hcv hrsp
    hrdi hrsi hrdx (fun q hq w hw => by
      have := hrec q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> simp only <;> omega)
    (fun q hq => by have := hrec q hq; omega) (fun _ => ⟨by decide, hlen⟩)
    (fun d2 q hq => by rw [hBb] at hq; cases hq)
    (fun d2 => keep_gC (by simp) (by simp) (by simp [sumRes]) hP hPg)

/-- The records' map of a leaf that moves the element at `oe` to 184 and the sum from 216 to 160. -/
def ρS (oe : Nat) (o : Nat) : Nat := if o = oe then 184 else if o = 216 then 160 else o

omit [Host] in
theorem ρS_of {oe o : Nat} (h1 : o ≠ oe) (h2 : o ≠ 216) : ρS oe o = o := by simp [ρS, h1, h2]

omit [Host] in
theorem ρS_rest {oe : Nat} {rest : List (Nat × FormRs)} (hrest : ∀ q ∈ rest, q.1 + 24 ≤ 160)
    (hne : ∀ q ∈ rest, q.1 ≠ oe) : (rest.map fun q => (ρS oe q.1, q.2)) = rest := by
  conv_rhs => rw [← List.map_id rest]
  refine List.map_congr_left fun q hq => ?_
  have h1 := hrest q hq
  have h2 := hne q hq
  rw [ρS_of h2 (by omega)]; rfl

/-- **The first `add`**, from `A` (the element `F` at `oe` the first record): the leaf moves the element to 184
and writes `Form::default()` at 160. -/
theorem l_first (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 544 ≤ S) (h : LayoutLimbPre rt S σ0 e o miss m0)
    (hP : PK P) {A B : Cut2} (hAs : Std A = true) (hAd : DirtyOk 544 A = true) (hBl : B.rs.length ≤ 7)
    (hBal : B.aliases = []) (hBb : B.bounds = []) {oe : Nat} {F : FormRs} {rest : List (Nat × FormRs)}
    (hoe : oe + 24 ≤ 160) (hrest : ∀ q ∈ rest, q.1 + 24 ≤ 160) (hne : ∀ q ∈ rest, q.1 ≠ oe)
    (hlen : F.terms.length ≤ 11) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 A (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL ((oe, F) :: rest) hzS) [] g d) g st)
    (hbl : BlkIn 7 A g []) {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call formAddLabel B.i))
    (hok : callOk2 [] [] sumRes A B 7 Sy [(0, 0, 544)] addW [] = true) (hlo : LimOk A [(0, 0, 544)] = true)
    (hwo : WriteOk 7 [] A [(0, 0, 544)] = true)
    (hcv : (A.dirty ++ [(0, 0, 544)] ++ addW).all (coveredP [] (exOf [] sumRes) A B 7) = true)
    (hregs : addRegs Sy = true) (hem : emptyOk Sy = true) (hmv : Tables.movedOk Sy oe 184 = true)
    (hun : (rest.map Prod.fst).all (fun o => untouched Sy 0 o 24) = true) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtLL k S σ0 m0 B
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL (rest ++ [(216, ({} : FormRs).add F)]) hzS) [] g d) g' st2) st1 := by
  have hS : 544 ≤ S := by unfold formAddStack at hSa; omega
  have h22 := hA.p.2.1.1
  have hPg := hA.p.2.1
  have hc := ctx h hS
  have hb0 := (std_cut h hc hA hAs h22).regsOk.frame' (k := k) (d := st.data)
  have hF1 := l_leaf h hS hAs hA h22 hA.p hbl hm (callOk2_within hok) hwo (ρS oe)
    (by
      simp only [List.map_cons, List.all_cons, Bool.and_eq_true]
      refine ⟨by simp [movedRe, ρS, hmv], List.all_eq_true.mpr fun o ho => ?_⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ho
      have h1 := hrest q hq
      have h2 := hne q hq
      have hu := List.all_eq_true.mp hun q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
      simp [movedRe, Tables.movedOk, ρS, h2, show q.1 ≠ 216 by omega, hu])
    (fun q hq => by
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · simp [ρS]; omega
      · have h1 := hrest q hq
        have h2 := hne q hq
        rw [ρS_of h2 (by omega)]; omega)
    (fun q hq hz => by
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · simp [ρS] at hz
      · have h1 := hrest q hq
        have h2 := hne q hq
        rw [ρS_of h2 (by omega)] at hz
        simp at hz; omega)
  rw [List.map_cons, ρS_rest hrest hne, show ρS oe oe = 184 by simp [ρS]] at hF1
  simp only [emptyOk, Bool.and_eq_true] at hem
  obtain ⟨⟨e0, e8⟩, e16⟩ := hem
  have hF2 := Held.addEmpty hF1 (zero_word hm hb0 (by decide) e0) (zero_word hm hb0 (by decide) e8)
    (zero_word hm hb0 (by decide) e16)
  exact l_sum hadd hSa h hP hAs hAd hBl hBal hBb FormRs.empty_sorted
    ((Tables.FormRs.add_length_le _ _).trans (by simp; omega)) hA h22 hPg hbl hm hpc hF2 hok hlo hcv hregs hrest

/-- **A later `add`**, from `A` (the element `F` at `oe` the first record, the sum `f` at 216 the last): the leaf
moves the element to 184 and the sum to 160. -/
theorem l_next (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 544 ≤ S) (h : LayoutLimbPre rt S σ0 e o miss m0)
    (hP : PK P) {A B : Cut2} (hAs : Std A = true) (hAd : DirtyOk 544 A = true) (hBl : B.rs.length ≤ 7)
    (hBal : B.aliases = []) (hBb : B.bounds = []) {oe : Nat} {F f : FormRs} {rest : List (Nat × FormRs)}
    (hoe : oe + 24 ≤ 160) (hrest : ∀ q ∈ rest, q.1 + 24 ≤ 160) (hne : ∀ q ∈ rest, q.1 ≠ oe) (hfs : f.Sorted)
    (hlen : (f.add F).terms.length ≤ 11) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 A
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL ((oe, F) :: (rest ++ [(216, f)])) hzS) [] g d) g st)
    (hbl : BlkIn 7 A g []) {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call formAddLabel B.i))
    (hok : callOk2 [] [] sumRes A B 7 Sy [(0, 0, 544)] addW [] = true) (hlo : LimOk A [(0, 0, 544)] = true)
    (hwo : WriteOk 7 [] A [(0, 0, 544)] = true)
    (hcv : (A.dirty ++ [(0, 0, 544)] ++ addW).all (coveredP [] (exOf [] sumRes) A B 7) = true)
    (hregs : addRegs Sy = true) (hmv : Tables.movedOk Sy oe 184 = true) (hms : movedRe A Sy 216 160 = true)
    (hun : (rest.map Prod.fst).all (fun o => untouched Sy 0 o 24) = true) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtLL k S σ0 m0 B
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL (rest ++ [(216, f.add F)]) hzS) [] g d) g' st2) st1 := by
  have hS : 544 ≤ S := by unfold formAddStack at hSa; omega
  have h22 := hA.p.2.1.1
  have hPg := hA.p.2.1
  have hoe' : oe ≠ 216 := by omega
  have hF1 := l_leaf h hS hAs hA h22 hA.p hbl hm (callOk2_within hok) hwo (ρS oe)
    (List.all_eq_true.mpr fun o ho => by
      simp only [List.map_cons, List.map_append, List.map_nil, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at ho
      rcases ho with rfl | ho | rfl
      · simp [movedRe, ρS, hmv]
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ho
        have h1 := hrest q hq
        have h2 := hne q hq
        have hu := List.all_eq_true.mp hun q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
        simp [movedRe, Tables.movedOk, ρS, h2, show q.1 ≠ 216 by omega, hu]
      · simp [ρS, hoe'.symm, hms])
    (fun q hq => by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | hq | rfl
      · simp [ρS]; omega
      · have h1 := hrest q hq
        have h2 := hne q hq
        rw [ρS_of h2 (by omega)]; omega
      · simp [ρS, hoe'.symm])
    (fun q hq hz => by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | hq | rfl
      · simp [ρS] at hz
      · have h1 := hrest q hq
        have h2 := hne q hq
        rw [ρS_of h2 (by omega)] at hz
        simp at hz; omega
      · simp)
  rw [List.map_cons, List.map_append, ρS_rest hrest hne, show ρS oe oe = 184 by simp [ρS]] at hF1
  simp only [List.map_cons, List.map_nil, show ρS oe 216 = 160 by simp [ρS, hoe'.symm]] at hF1
  exact l_sum hadd hSa h hP hAs hAd hBl hBal hBb hfs hlen hA h22 hPg hbl hm hpc hF1 hok hlo hcv hregs hrest

/-- **The bytes a leaf keeps** (`keptK`) are the cut's. -/
theorem keptK_same {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz Out H c P0 g st (rtRel σ0.own)) {Sy : SState} {d1 : MachineData}
        (hm : Match (c.envAt k g st.data) Sy d1)
    {fr : BitVec 64} {nf : Nat} (hb0 : (c.envAt k g st.data).regions[0]? = some (fr, nf)) {os : Nat}
    (hos : os + 24 ≤ nf) (hc : keptK c Sy os = true) :
    Same st.data.dmem d1.dmem (fr + BitVec.ofNat 64 os) (fr + BitVec.ofNat 64 os) 24 := by
  intro i hi
  obtain ⟨j, t, ht, rfl⟩ : ∃ j t, t < 8 ∧ i = 8 * j + t := ⟨i / 8, i % 8, Nat.mod_lt _ (by decide), by omega⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hc j (List.mem_range.mpr (by omega))) with hu | hk
  · have hs := untouched_same hm hb0 (o := os + 8 * j) (by omega) hu t ht
    rw [addr_add, show os + (8 * j + t) = os + 8 * j + t by omega, ← addr_add]
    exact hs
  obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hk
  simp only [Bool.and_eq_true, beq_iff_eq] at hwc
  obtain ⟨⟨⟨hr, ho⟩, hn⟩, hwr⟩ := hwc
  have h1 := bytes_at hm hb0 (off := os + 8 * j) (w := 8) (by omega) (wrote_spec hwr) t ht
  have h2 := hA.m.known w hw t (by rw [hn]; exact ht)
  rw [hr, Env.base_eq hb0, ho] at h2
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show os + (8 * j + t) = os + 8 * j + t by omega, h1]
  exact h2.symm

/-- **A leaf that keeps the records** (`keptK`), from a `Std` cut. -/
theorem l_keep (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {c : Cut2} (hc : Std c = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 c P0 g st) (h22 : MissG m0 g) {Q : (Nat → BitVec 64) → Prop} {fs : List (Nat × FormRs)}
    {hz : List Nat} {pad : List (BitVec 64 × Nat)} (hF : Held rt σ0 m0 544 Q (rL fs hz) pad g st.data)
    (hbl : BlkIn 7 c g pad) {Sy : SState} {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hwo : WriteOk 7 [] c lim = true)
    (hfs : ∀ q ∈ fs, q.1 + 24 ≤ 552) (hun : (fs.map Prod.fst).all (keptK c Sy) = true) :
    Held rt σ0 m0 544 Q (rL fs hz) pad g d1 := by
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hc h22).regsOk
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have := Held.leafWith hC hA hF hstd hbl hm hw hwo hF.2.2.1 fun s hat hag =>
    ⟨s, hat.reloc id hag (fun q hq => by simp [GRecs.recs] at hq) (fun q hq =>
      keptK_same hA hm hb0 (hfs q hq) (List.all_eq_true.mp hun q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)))
      (fun _ _ h => h), .refl _⟩
  simpa [Arith.reloc_id] using this

/-- **The drop glue of the emptied array**, from `A` (its `start` written `3`, its `end` the cut's `3`), a pure
call (`IntoIterDropEmptySpec`): the records kept. -/
theorem l_glue {Si : Nat} (hid : IntoIterDropEmptySpec Si) (hSi : Si + 544 ≤ S) (h72 : 72 ≤ Si)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {A B : Cut2} (hAs : Std A = true) (hBl : B.rs.length ≤ 7)
    (hBal : B.aliases = []) (hBb : B.bounds = []) (hborn : A.born = []) (hAl : A.rs.length ≤ 7)
    {fs : List (Nat × FormRs)} (hfs : ∀ q ∈ fs, q.1 + 24 ≤ 552) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 A (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL fs hzS) [] g d) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call intoIterDropLabel B.i))
    (hok : callOk2 [] [] [] A B 7 Sy [(0, 0, 544)] [(0, 0, 0)] [] = true) (hwo : WriteOk 7 [] A [(0, 0, 544)] = true)
    (hcv : (A.dirty ++ [(0, 0, 544)] ++ [(0, 0, 0)]).all (coveredP [] (exOf [] []) A B 7) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 40))
    (hit : wrote Sy 0 40 (.lit 3) = true ∧ untouched Sy 0 48 8 = true) (hw48 : ⟨0, 48, 8, .lit 3⟩ ∈ A.words)
    (hun : (fs.map Prod.fst).all (keptK A Sy) = true) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', AtLL k S σ0 m0 B
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL fs hzS) [] g d) g' st2) st1 := by
  have hS : 544 ≤ S := by omega
  have h22 := hA.p.2.1.1
  have hPg := hA.p.2.1
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hAs h22).regsOk
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hbl : ∀ L, BlkIn 7 A g L := fun L => blkIn_short hAl hborn
  have hF1 := l_keep h hS hAs hA h22 hA.p (hbl []) hm (callOk2_within hok) hwo hfs hun
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = frB 544 m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  have hrdi1 : reg st1.data .rdi = frB 544 m0 + BitVec.ofNat 64 40 := (hm.regs .rdi _ hrdi).trans (hstd.ptr 40)
  obtain ⟨-, -, -, σ, s, hrt, -, -, -⟩ := id hF1
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hfb : (frB 544 m0).toNat = (rspOf m0).toNat - 544 := rsp_sub (by omega)
  -- `start` and `end`
  have h40 : UsizeAt st1.data.dmem (frB 544 m0 + BitVec.ofNat 64 40) 3 := by
    have := usize_leaf hm hb0 (by decide) (wrote_spec hit.1)
    simpa [Sym.eval] using this
  have h48 : UsizeAt st1.data.dmem (frB 544 m0 + BitVec.ofNat 64 48) 3 := by
    have hs := untouched_same hm hb0 (by decide) hit.2
    have hk := hA.m.known _ hw48
    have : ∀ i < 8, st1.data.dmem.get? (frB 544 m0 + BitVec.ofNat 64 48 + BitVec.ofNat 64 i) =
        some (byteOf (BitVec.ofNat 64 3) i) := fun i hi => by
      rw [hs i hi, addr_add, ← Env.base_eq hb0]
      exact hk i hi
    simpa using usizeAt_of_bytes this
  refine held_pure (l := intoIterDropLabel) hid hC hSi hBl hBal hA hstd hm hpc hF1
    (fun s _ => hbl _) (o := 0) (len := 0) (by decide) hok hcv hrsp (fun q _ => .inr (Nat.zero_le _))
    (recsIn_rL hfs) (fun d2 q hq => by rw [hBb] at hq; cases hq) ?_ (fun d2 hq => ?_)
    (fun d2 _ => keep_gC (by simp) (by simp) (by simp) hP hPg)
  · refine ⟨(callee_rtPre_rt hC hSi hrsp1 hk0 hrt).1, h72, ⟨?_, ?_⟩, 3, ?_, ?_⟩
    · rw [hrdi1]
      unfold NoWrap
      rw [frame_toNat hC (by decide)]
      omega
    · rw [hrdi1, hrsp1]
      unfold Apart
      rw [frame_toNat hC (by decide), rsp_sub (by rw [hfb]; omega), hfb]
      omega
    · rw [hrdi1]; exact h40
    · rw [hrdi1, off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact h48
  · obtain ⟨hsv, hso, hdf⟩ := hq
    exact ⟨hsv, hso.mono fun a h => .inl h, hdf⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.LL
