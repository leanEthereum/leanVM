module

public import ProverAsm.Bus.X64.LayoutTables.MemoryIfAny.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Memory.Frame
public import ProverAsm.Bus.X64.LayoutTables.Memory.Args
public import ProverAsm.Bus.X64.LayoutTables.Memory.Sum

/-!
# `Flushes::memory_if_any`: the entry state

What `MemoryIfAnyPre` gives: the frame's context (`ctxI`), the constants, the tail's arguments (`rwI_ok`), the address
and the values (`argsI`), the flags (`flag_lab`, `flag_word`); the entry cut (`entry_at`); the regions of a cut
(`regsI`), of the loop's head (`regsL`); the edge to the loop's head (`to_head`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.MemoryIfAny

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Memory
open ProverAsm.Bus.X64.LayoutTables.Tables (coveredP)
open ProverAsm.Bus.X64.LayoutTables.Arith (LabOk litsW litsW_bytes lits_one)

set_option Elab.async false

@[expose] public section

/-- The offsets of the forms of height `0`: the constant, `col(count, 0)`. -/
abbrev hzI : List Nat := [496, 328]

/-- A cut whose first regions are `rs0` and whose label regions are `labsAt`. -/
def Std (c : Cut2) : Bool := c.rs.take 6 == rs0 && c.labels == labsAt

/-- The row with the counter `fc`. -/
abbrev rowI (fA : FormRs) (vs : Vector FormRs 3) (fc : FormRs) : List FormRs :=
  [constant eGen, fA] ++ fc :: vs.toList

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {fl : List Nat}
  {fA : FormRs} {tA : Option Node} {vs : Vector FormRs 3} {tv : List (Option Node)} {m0 : MachineData}

/-- `RowsPost`'s arguments for `memory_if_any`, the counter `fc`. -/
abbrev rwI (m0 : MachineData) (bP bL : Buf) (lP lL : Nat) (fA : FormRs) (tA : Option Node) (vs : Vector FormRs 3)
    (fc : FormRs) : Rw :=
  ⟨reg m0 .rdi, bP, bL, lP, lL, rowI fA vs fc, rowI fA vs (col (reg m0 .r8).toNat 0), formBlocks tA⟩

/-- The frame's context. -/
theorem ctxI (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S) : Ctx 912 S [] σ0 m0 :=
  Ctx.of_pre h.1.1 hS fun _ ha => (not_inRegions_nil ha).elim

/-- The method's arguments. -/
theorem argsOkI (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) :
    ArgsOk σ0 S bP bL [(reg m0 .rdi, 48), (reg m0 .rsi, 8 * fl.length), (reg m0 .rcx, 24), (reg m0 .r9, 72)]
      (formBlocks tA ++ tv.flatMap formBlocks) m0 :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- The constants. -/
theorem constsI (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) :
    ∃ areas, FlushesConstsAt σ0 S areas m0 :=
  ⟨_, h.2.2.2.2.2.2.2.2.2.2.2⟩

theorem rwI_ok (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) {fc : FormRs} :
    (rwI m0 bP bL lP lL fA tA vs fc).Ok σ0 S m0 :=
  rw_ok h.1.1 h.2.1 (argsOkI h) (List.sublist_append_left _ _) fun _ hx => Tables.formBlocks_pos hx

/-- The address and the values. -/
theorem argsI (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) :
    MemArgs S H σ0 (reg m0 .rcx) (reg m0 .r9) fA tA vs tv m0 :=
  mem_args h.1.1 h.2.1 (argsOkI h) (by simp) (by simp) h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.1

/-! ## The flags -/

/-- The flags are at most 34, in a region that does not wrap. -/
theorem flags_len (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) :
    (reg m0 .rdx).toNat = fl.length ∧ fl.length ≤ 34 ∧ (reg m0 .rsi).toNat + 8 * fl.length ≤ 2 ^ 64 :=
  ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, (args_lab (argsOkI h) (r := (reg m0 .rsi, 8 * fl.length)) (by simp)).2.1.1⟩

/-- **Flag `i` is the function's to read.** -/
theorem flag_lab (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) {i : Nat} (hi : i < fl.length) :
    LabOk σ0 S m0 (reg m0 .rsi + BitVec.ofNat 64 (8 * i), 8) := by
  obtain ⟨hmap, ⟨hnw, hap⟩, hown⟩ := args_lab (argsOkI h) (r := (reg m0 .rsi, 8 * fl.length)) (by simp)
  have hnw' : (reg m0 .rsi).toNat + 8 * fl.length ≤ 2 ^ 64 := hnw
  have e : (reg m0 .rsi + BitVec.ofNat 64 (8 * i)).toNat = (reg m0 .rsi).toNat + 8 * i :=
    toNat_add_ofNat _ _ (by omega)
  refine ⟨fun j hj => ?_, ⟨?_, ?_⟩, fun j hj => ?_⟩
  · have := hmap (8 * i + j) (by simp only at hj ⊢; omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · show (reg m0 .rsi + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ 2 ^ 64
    omega
  · unfold Apart at hap ⊢
    simp only at hap ⊢
    rw [e]
    omega
  · have := hown (8 * i + j) (by simp only at hj ⊢; omega)
    rwa [off, BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- Flag `i`'s word. -/
theorem flag_word (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) {i : Nat} (hi : i < fl.length) :
    word m0.dmem (reg m0 .rsi + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 fl[i] ∧ fl[i] < 2 ^ 64 :=
  ⟨word_of_usizeAt (h.2.2.1 i hi), (h.2.2.1 i hi).1⟩

/-! ## The entry -/

/-- **The label regions are the function's to read.** -/
theorem lab_ok (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) :
    ∀ q ∈ labs, LabOk σ0 S m0 (labR q) := by
  obtain ⟨areas, hc⟩ := constsI h
  intro q hq
  simp only [labs, gotLabs, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact got_ok h.1.1 (by simp [runtimeSyms])
  · exact (tab_lab hc (t := (lcpi, wordsLE [0, 0, 8, 0])) (by decide)).2
  · exact gen_ok hc
  · exact one_ok hc

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 912 labs

/-- The label regions' bases at the entry. -/
theorem entry_base {j : Nat} (hj : j < labs.length) :
    (entry.envAt k (g0 m0) m0).base (2 + j) = (Kraken.Labels.label! labs[j].1).toBitVec := by
  have := entry_label_base (rest := [(2, 24)]) (k := k) (m0 := m0) (lw := labW) (ret := 22) (ro := [1, 2, 3, 4, 5])
    (bd := []) (fsz := 912) hj
  rw [show 1 + [(2, 24)].length + j = 2 + j by simp] at this
  exact this

/-- **The label regions' words are their bytes at the entry.** -/
theorem labW_bytes (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) :
    ∀ w ∈ labW, ∀ i < w.n,
      m0.dmem.get? ((entry.envAt k (g0 m0) m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (entry.envAt k (g0 m0) m0)) i) := by
  obtain ⟨areas, hc⟩ := constsI h
  have hbase : ∀ j (hj : j < labs.length), (entry.envAt k (g0 m0) m0).base (2 + j) =
      (Kraken.Labels.label! labs[j].1).toBitVec := fun j hj => entry_base hj
  intro w hw i hi
  simp only [labW, List.mem_append] at hw
  rcases hw with (((hw | hw) | hw) | hw)
  · simp only [gotWords, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    simp only at hi ⊢
    rw [hbase 0 (by decide), Nat.zero_add]
    exact GotSlots.byte h.1.1.2.2.2.2.1 (by simp [runtimeSyms]) hi
  · rw [show w.r = 2 + 1 from litsW_r hw, hbase 1 (by decide)]
    exact litsW_bytes (tab_lab hc (t := (lcpi, wordsLE [0, 0, 8, 0])) (by decide)).1.1.1 lits_one w hw i hi
  · obtain ⟨hes, -⟩ := hc.1 (genLabel, eGen) (by simp)
    rw [show w.r = 2 + 2 from litsW_r hw, hbase 2 (by decide)]
    exact gen_words hes w hw i hi
  · obtain ⟨hes, -⟩ := hc.1 (oneLabel, eNew 1 0 0) (by simp)
    rw [show w.r = 2 + 3 from litsW_r hw, hbase 3 (by decide)]
    exact one_words hes w hw i hi

/-- **At the entry.** -/
theorem entry_at (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hC : Ctx 912 S [] σ0 m0) :
    AtF k 912 S σ0 m0 entry (fun _ d => d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ :=
  entry_lab hC (by decide) (fun q hq => by
    rw [List.mem_singleton] at hq
    subst hq
    show LabOk σ0 S m0 (fixedG m0 912 Reg64.rcx.idx, 24)
    rw [fixedG_reg]
    exact args_lab (argsOkI h) (by simp)) (lab_ok h) (fun i h0 h1 => by
      have h1 : i ≤ 5 := h1
      interval_cases i <;> simp) (labW_bytes h) h.1.2.1

/-! ## The regions of a cut -/

/-- The label regions and the address of a cut are the function's to read. -/
theorem labs_at (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 c P g st) (hc : Std c = true) : ∀ q ∈ rs0.tail, LabOk σ0 S m0 (g q.1, q.2) := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
  have hr : ∀ i < 6, c.rs[i]? = rs0[i]? := fun i hi => by rw [← hc.1, List.getElem?_take, ite_eq_left hi]
  have hl := lab_ok h
  have hb : ∀ {l : Label} {r q n : Nat}, labsAt.lookup l = some r → r < 6 → rs0[r]? = some (q, n) →
      g q = (Kraken.Labels.label! l).toBitVec := fun h1 h2 h3 =>
    lab_base hA (by rw [hc.2]; exact h1) ((hr _ h2).trans h3)
  intro q hq
  simp only [rs0, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · show LabOk σ0 S m0 (g 2, 24)
    rw [show g 2 = reg m0 .rcx from hA.fixed.regs .rcx]
    exact args_lab (argsOkI h) (by simp)
  · show LabOk σ0 S m0 (g 18, 8)
    rw [hb (l := gotLabel "malloc") (r := 2) (n := 8) rfl (by decide) rfl]
    exact hl (gotLabel "malloc", 8) (by decide)
  · show LabOk σ0 S m0 (g 19, 32)
    rw [hb (l := lcpi) (r := 3) (n := 32) rfl (by decide) rfl]
    exact hl (lcpi, 32) (by decide)
  · show LabOk σ0 S m0 (g 20, 24)
    rw [hb (l := genLabel) (r := 4) (n := 24) rfl (by decide) rfl]
    exact hl (genLabel, 24) (by decide)
  · show LabOk σ0 S m0 (g 21, 24)
    rw [hb (l := oneLabel) (r := 5) (n := 24) rfl (by decide) rfl]
    exact hl (oneLabel, 24) (by decide)

/-- **The regions of a `Std` cut** that are not its blocks. -/
theorem regsI (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 c P g st) (hc : Std c = true) : RegsOk 912 6 σ0 S m0 c g :=
  regs_of (ctxI h hS) hA (rs1 := rs0.tail) (by
    simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1) (labs_at h hA hc)

/-- **`.LCPI1188_0` 32-byte aligned** at a cut `c'` with the ghosts of a cut `c`, both `Std`. -/
theorem lcpi_ok (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) {c c' : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 c P g st) (hc : Std c = true) (hc' : c'.rs[3]? = some (19, 32)) {d : MachineData} :
    ∀ q ∈ lcpiAligned, (q.1.eval (c'.envAt k g d)).toNat < q.2 := by
  intro q hq
  rw [lcpiAligned, List.mem_singleton] at hq
  subst hq
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
  have h19 : g 19 = (Kraken.Labels.label! lcpi).toBitVec := lab_base (r := 3) (n := 32) hA (by rw [hc.2]; rfl)
    (by have : (c.rs.take 6)[3]? = rs0[3]? := by rw [hc.1]
        rw [List.getElem?_take, ite_eq_left (by decide)] at this
        exact this)
  obtain ⟨areas, hcs⟩ := constsI h
  have hal := (tab_lab hcs (t := (lcpi, wordsLE [0, 0, 8, 0])) (by decide)).1.1.2
  have hb : (c'.envAt k g d).base 3 = g 19 := by
    apply Env.base_eq (n := 32)
    show (c'.regions g)[3]? = _
    rw [Cut.regions_get, hc']
    rfl
  show (BinOp.apply .and .W64 ((c'.envAt k g d).base 3 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
  rw [Tables.and31_toNat, hb, h19, BitVec.ofInt_ofNat, BitVec.add_zero]
  have : Statement.tableAlign lcpi = 32 := by decide
  rw [this] at hal
  exact Nat.lt_one_iff.mpr hal

/-- The frame's offset `o` 16-byte aligned at a cut. -/
theorem alignI (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S) {c : Cut2}
    {g : Nat → BitVec 64} (h17 : g 17 = frB 912 m0) (hc : c.rs[0]? = some (17, 920)) {o : Nat}
    (ho : o % 16 = 8 ∧ o ≤ 912) {d : MachineData} :
    ∀ q ∈ [alignFactAt 0 o 16], (q.1.eval (c.envAt k g d)).toNat < q.2 :=
  align_ok (ctxI h hS) h.1.2.2.1 (by decide) (os := [o]) (by simpa using ho) (by
    rw [Cut.regions_get, hc]; show some (g 17, 920) = _; rw [h17])

/-! ## The loop's head -/

/-- **The loop's ghosts before flag `i`**: its address, and the flags left. -/
def LG (m0 : MachineData) (n i : Nat) (g : Nat → BitVec 64) : Prop :=
  g 25 = reg m0 .rsi + BitVec.ofNat 64 (8 * i) ∧ g 29 = BitVec.ofNat 64 (n - i)

/-- **The regions of the loop's head** that are not its blocks: the flag is the seventh. -/
theorem regsL (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 cL P g st) {i : Nat} (hi : i < fl.length) (hg : LG m0 fl.length i g) :
    RegsOk 912 7 σ0 S m0 cL g := by
  refine regs_of (ctxI h hS) hA (rs1 := rs0.tail ++ [(25, 8)]) rfl fun q hq => ?_
  rcases List.mem_append.mp hq with hq | hq
  · exact labs_at h hA (by decide) q hq
  · rw [List.mem_singleton] at hq
    subst hq
    show LabOk σ0 S m0 (g 25, 8)
    rw [hg.1]
    exact flag_lab h hi

/-- **To the loop's head before flag `i`**, from a cut `A` with the counter at the frame's `o`: the leaf moves it to 24;
the flag is a new region. -/
theorem to_head (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S) {A : Cut2}
    (hAs : Std A = true) (hAl : A.rs.length ≤ 6) (hAb : A.born = []) {i : Nat} (hi : i < fl.length) {o : Nat}
    {f : FormRs} {P : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 A (fun g d => Held rt σ0 m0 912 P (rF hzI [(o, f)]) [] g d ∧ Occ 912 m0 o d) g st)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + cL.i)) {σs : List (Nat × Sym)}
    (hok : edgeOk2 σs A cL 6 Sy [(0, 0, 912)] = true)
    (hcv : (A.dirty ++ [(0, 0, 912)]).all (covered σs [] A cL) = true) (hwo : WriteOk 6 [] A [(0, 0, 912)] = true)
    (hmv : movedRe A Sy o 24 = true) (ho : o + 24 ≤ 920) (hg : LG m0 fl.length i (gOf σs (A.envAt k g st.data))) :
    AtF k 912 S σ0 m0 cL (fun g d => Held rt σ0 m0 912 (LG m0 fl.length i) (rF hzI [(24, f)]) [] g d ∧
      Occ 912 m0 24 d) (gOf σs (A.envAt k g st.data)) st' := by
  have hC := ctxI h hS
  obtain ⟨hF, hX⟩ := leaf_mv hC hA hA.p.1 (regsI h hS hA hAs) (blkIn_none hAl hAb) hm (edgeOk2_within hok) hwo
    (fun _ => 24) (by simpa using hmv) (by simpa using ho) (by simp)
  have hk : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨hmap, hoff, hown⟩ := flag_lab h hi
  have hmine : ∀ j < 8, Mine [] σ0 S m0 (reg m0 .rsi + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := fun j hj =>
    mine_of_region hC hmap hoff hown (fun _ _ => not_inRegions_nil) hj
  have hrs : ∀ g', cL.regions g' = [(g' 17, 920), (g' 2, 24), (g' 18, 8), (g' 19, 32), (g' 20, 24), (g' 21, 24),
      (g' 25, 8)] := fun _ => rfl
  have h17 : gOf σs (A.envAt k g st.data) 17 = frB 912 m0 := by
    have hσ : σs.all (fun q => decide (18 ≤ q.1)) = true := by
      simp only [edgeOk2, Bool.and_eq_true] at hok; tauto
    have h : gOf σs (A.envAt k g st.data) 17 = g 17 := by
      simp only [gOf, fixed_sv hσ (show 17 < 18 by decide)]; rfl
    exact h.trans (base17 hA)
  refine hA.next hm hpc hok (fun r hr b n hb => ?_) (fun q hq => ?_) (fun q hq => nomatch hq)
    (fun a ha => ha.elim (fun ha => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv ha)) .inr)
    ⟨⟨hF.1, hg, hF.2.2⟩, hX (List.mem_singleton_self _) hA.p.2⟩
  · have hr6 : r = 6 := by
      have := regions_lt (B := cL.toCut) hb
      have hl : cL.rs.length = 7 := rfl
      omega
    subst hr6
    rw [hrs] at hb
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hg.1]
    refine ⟨fun j hj => hk.getRt (hmine j hj).2.1 (hmine j hj).1, hoff.1, fun r2 b2 n2 hne hb2 hro => ?_,
      fun _ j hj => (hmine j hj).not_out hC, fun hb => nomatch hb⟩
    have hr2 : r2 = 0 := by
      have := regions_lt (B := cL.toCut) hb2
      have hl : cL.rs.length = 7 := rfl
      rcases hro with hro | hro
      · exact absurd (by decide) hro
      · have : r2 ∉ [1, 2, 3, 4, 5, 6] := hro
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
        omega
    subst hr2
    rw [hrs, h17] at hb2
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    exact apart_frame hC (F := 912) hoff.2
  · simp only [cL, List.mem_singleton] at hq
    subst hq
    show gOf σs (A.envAt k g st.data) 25 =
      (cL.envAt k (gOf σs (A.envAt k g st.data)) st'.data).base 6 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := gOf σs (A.envAt k g st.data) 25) (n := 8) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]

end

end

end ProverAsm.Bus.X64.LayoutTables.MemoryIfAny
