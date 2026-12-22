module

public import ProverAsm.Layout.X64.Build.Kit

/-!
# The build fragment's start: `BuildPre` is at the cut `c0`

At the fragment's start `m` (`proveBuildLoc`, directive 118), the machine is at `c0` (`start_at`), as a function
entered from `m` with `fsz = 8`, the ghosts `startG (tb + dtpoff) m` (`Build.Kit`). The regions (`buildRegions`)
are what `BuildPre` states of them: the frame (`FragmentFrame`, its return slot from the stack), the execution's
296 bytes and the steps' `Blocks` (`buildReads`: mapped by `ExecAt`'s and `BlocksAt`'s words, off the stack and
apart from the frame), `malloc`'s GOT slot (`GotSlots`, `GotApart`), `IN_TASK`'s byte (`Regions`). The outer memory
`Out` is a parameter, apart from them.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Commit.X64.Keep (word_frameAt inRange_add byteOf_digit)
open ProverAsm.Statement.Build.X64

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat}
  {pool wp cell tb tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : BuildArgs} {m : MachineData}

omit [Kraken.Labels] in
/-- The regions of `buildReads` and `IN_TASK`'s byte are not empty. -/
theorem read_pos {r : BitVec 64 × Nat} (hr : r ∈ buildReads proveBuildLoc m ++ [(tb + dtpoff, 1)]) : 0 < r.2 := by
  simp only [buildReads, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simp

/-- **A region of `buildReads` or `IN_TASK`'s byte is apart from the frame** with its return slot: apart from the
frame's bytes (`BuildPre.apartFrame`) and off the stack, which holds the return slot. -/
theorem read_apart (h : BuildPre rt S σ T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m) (hS : 8 ≤ S)
    {r : BitVec 64 × Nat} (hr : r ∈ buildReads proveBuildLoc m ++ [(tb + dtpoff, 1)]) :
    Apart (rspOf m - BitVec.ofNat 64 8) 2896 r.1 r.2 := by
  obtain ⟨hoff, -, -, hap⟩ := h.read hr
  have hn := read_pos hr
  have hF := h.frame
  have hstk := h.rtPre.1
  have h8 := hF.1
  have hnw : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hfb := Fragment.fragBase_toNat (m := m) h8
  have hsub := Fragment.sub_toNat hstk.1
  refine Fragment.apart_of_disjoint (by decide) hn (by unfold NoWrap; rw [hfb]; omega) hoff.1 fun p h1 h2 => ?_
  rw [inRange_iff (by rw [hfb]; omega), hfb] at h1
  by_cases hp : (rspOf m).toNat ≤ p.toNat
  · have hin : InRange (rspOf m) 2888 p := (inRange_iff hnw).mpr ⟨hp, by omega⟩
    exact hap p ⟨_, List.mem_singleton_self _, hin⟩ ⟨r, List.mem_singleton_self _, h2⟩
  · have hap2 := hoff.2
    rw [inRange_iff hoff.1] at h2
    unfold Apart at hap2
    rw [hsub] at hap2
    omega

/-- **`IN_TASK`'s byte is apart from the execution, the `Blocks` and the program's header** (`BuildPre.regions`,
pairwise). -/
theorem inTask_apart (h : BuildPre rt S σ T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m)
    {r : BitVec 64 × Nat} (hr : r ∈ buildReads proveBuildLoc m) : Apart r.1 r.2 (tb + dtpoff) 1 := by
  have hpw := h.regions.2
  simp only [buildReads, List.cons_append, List.nil_append, List.pairwise_cons] at hpw
  simp only [buildReads, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hpw.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact hpw.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact hpw.2.2.1 _ List.mem_cons_self

/-- **A region off the runtime's GOT slots is apart from each.** -/
theorem got_apart (h : BuildPre rt S σ T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m) {l : Label}
    (hl : l ∈ runtimeSyms) {b : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap b n) (hg : GotApart b n) :
    Apart b n (gotAddr l) 8 := by
  obtain ⟨-, hgnw, -⟩ := h.rtPre.2.2.2.2.1.1 _ hl
  exact Fragment.apart_of_disjoint hn (by decide) hnw hgnw fun p h1 h2 => by
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hgnw h2
    exact hg _ hl i hi h1

/-- **A `dyn Table` vtable's slot** (`TableVtablesAt`): its bytes, the function's address. -/
theorem vslot (h : BuildPre rt S σ T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m) (v : TableVtable)
    (hv : v ∈ tableVtables) (o : Nat) (f : Label)
    (hf : (o, f) ∈ [(tableNCommitted, v.nCommitted), (tablePadding, v.padding), (tableFill, v.fill)]) {i : Nat}
    (hi : i < 8) : m.dmem.get? (addrOf v.vtable + BitVec.ofNat 64 (o + i)) =
      some (NativeRustcX64.Sym.byteOf (Kraken.Labels.label! f).toBitVec i) := by
  obtain ⟨hn, hp, hfl⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv
  have hw : ProverAsm.Runtime.WordAt m.dmem (addrOf v.vtable + BitVec.ofNat 64 o) 8
      (Kraken.Labels.label! f).toBitVec.toNat := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hf
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hn.1
    · exact hp.1
    · exact hfl.1
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, hw.byte hi, byteOf_digit]

/-- **`GLOBAL_COLUMN_BASES`' words** (`TablesAt`): word `k` at `8 k`. -/
theorem cslot (h : BuildPre rt S σ T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m) (k : Nat) (hk : k < 6)
    {i : Nat} (hi : i < 8) : m.dmem.get? (addrOf globalColumnBasesLabel + BitVec.ofNat 64 (8 * k + i)) =
      some (NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 ([6, 21, 36, 44, 59, 73].getD k 0)) i) := by
  have ht : (globalColumnBasesLabel, [6, 21, 36, 44, 59, 73].flatMap LeanVM.Protocol.KeccakHash.wordBytes) ∈
      buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++
        tableFillTables ++ keccakPaddingTables ++ ProverAsm.Statement.Keccak.keccakFTables :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
  have hb := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ht).1
  have hd : ∀ k < 6, ∀ i < 8, ∀ hj : 8 * k + i < ([6, 21, 36, 44, 59, 73].flatMap
      LeanVM.Protocol.KeccakHash.wordBytes).length,
      ([6, 21, 36, 44, 59, 73].flatMap LeanVM.Protocol.KeccakHash.wordBytes)[8 * k + i] =
        NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 ([6, 21, 36, 44, 59, 73].getD k 0)) i := by
    decide
  have hl : ([6, 21, 36, 44, 59, 73].flatMap LeanVM.Protocol.KeccakHash.wordBytes).length = 48 := by decide
  have hj : 8 * k + i < ([6, 21, 36, 44, 59, 73].flatMap LeanVM.Protocol.KeccakHash.wordBytes).length := by
    rw [hl]; omega
  rw [show addrOf globalColumnBasesLabel = (Kraken.label! globalColumnBasesLabel).toBitVec from rfl, hb _ hj,
    hd k hk i hi hj]

end

/-! ## The start -/

section
variable [Host]

theorem c0_env_regions (it : BitVec 64) (m d : MachineData) (k : Nat) :
    (c0.envAt k (startG it m) d).regions = buildRegions it m := rfl

/-- **The fragment's start is at `c0`**: from `BuildPre` (with at least 8 bytes of stack, the return slot below
RSP), at directive 118 of code placed at `k`, as a function entered from `m` with `fsz = 8`, the ghosts `startG`,
an outer memory `Out` apart from the cut's regions, any heap part `H` and facts `P` that hold at the start. -/
theorem start_at {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tb tlsIndex dtpoff : BitVec 64}
    {sc : Scratches} {a : BuildArgs} {m : MachineData} {k : Nat}
    (h : BuildPre rt S σ T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m) (hS : 8 ≤ S)
    (hx : LabHyp tb dtpoff m) {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hOut : ∀ p, Out p → ¬ InRegions (buildRegions (tb + dtpoff) m) p)
    (hP : P (startG (tb + dtpoff) m) m) :
    At2 k m 8 Out H c0 P (startG (tb + dtpoff) m) ⟨m, Host.addrOf (k + c0.i)⟩ := by
  have hF := h.frame
  have hRt := h.rtPre
  have hstk := hRt.1
  have hfm : Mapped m.dmem (rspOf m - BitVec.ofNat 64 8) 2896 := hF.mapped hstk hS
  have hmap : Mapped m.dmem (rspOf m) 2888 := hF.2.2.1
  have h8 := hF.1
  have hnwF : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hnw0 : NoWrap (rspOf m - BitVec.ofNat 64 8) 2896 := hF.noWrap
  have hfb := Fragment.fragBase_toNat (m := m) h8
  -- the GOT slots: their words, not wrapping, apart from the frame (`GotApart`)
  have hgot : ∀ l ∈ "malloc" :: gotS1, l ∈ runtimeSyms := by decide
  have hgs : ∀ l ∈ "malloc" :: gotS1, WordAt m.dmem (gotAddr l) 8 (Kraken.Labels.label! l).toBitVec.toNat ∧
      NoWrap (gotAddr l) 8 ∧ Apart (rspOf m - BitVec.ofNat 64 8) 2896 (gotAddr l) 8 := fun l hl => by
    obtain ⟨hw, hnw, -⟩ := hRt.2.2.2.2.1.1 _ (hgot l hl)
    exact ⟨hw, hnw, Fragment.apart_of_disjoint (by decide) (by decide) hnw0 hnw fun p h1 h2 => by
      obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw h2
      exact hF.gotApart _ (hgot l hl) i hi h1⟩
  -- the regions: the frame, the execution and the `Blocks`, `IN_TASK`'s byte, the GOT slots
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (buildRegions (tb + dtpoff) m)[r]? = some (b, n) →
      (r = 0 ∧ b = rspOf m - BitVec.ofNat 64 8 ∧ n = 2896) ∨ (r = 4 ∧ b = tb + dtpoff ∧ n = 1) ∨
        ((r = 1 ∨ r = 2 ∨ r = 18) ∧ (b, n) ∈ buildReads proveBuildLoc m) ∨
        (r ∈ [3, 5, 6, 7, 8] ∧ ∃ l ∈ "malloc" :: gotS1, b = gotAddr l ∧ n = 8) ∨
        (r ∈ [9, 10, 11, 12, 13, 14, 15, 16, 17] ∧ ∃ q ∈ labR, b = addrOf q.1 ∧ n = q.2.2) := by
    intro r b n hr
    match r, hr with
    | 0, hr => cases hr; exact .inl ⟨rfl, rfl, rfl⟩
    | 1, hr => cases hr; exact .inr (.inr (.inl ⟨.inl rfl, List.mem_cons_self⟩))
    | 2, hr => cases hr; exact .inr (.inr (.inl ⟨.inr (.inl rfl), List.mem_cons_of_mem _ List.mem_cons_self⟩))
    | 3, hr => cases hr; exact .inr (.inr (.inr (.inl ⟨by decide, "malloc", by decide, rfl, rfl⟩)))
    | 4, hr => cases hr; exact .inr (.inl ⟨rfl, rfl, rfl⟩)
    | 5, hr => cases hr; exact .inr (.inr (.inr (.inl ⟨by decide, "free", by decide, rfl, rfl⟩)))
    | 6, hr => cases hr; exact .inr (.inr (.inr (.inl ⟨by decide, "syscall", by decide, rfl, rfl⟩)))
    | 7, hr => cases hr; exact .inr (.inr (.inr (.inl ⟨by decide, "memset", by decide, rfl, rfl⟩)))
    | 8, hr => cases hr; exact .inr (.inr (.inr (.inl ⟨by decide, "memcpy", by decide, rfl, rfl⟩)))
    | 9, hr => cases hr; exact .inr (.inr (.inr (.inr ⟨by decide, (topologyLabel, 80, 20), by decide, rfl, rfl⟩)))
    | 10, hr => cases hr; exact .inr (.inr (.inr (.inr ⟨by decide, (poolLabel, 81, 12), by decide, rfl, rfl⟩)))
    | 11, hr => cases hr; exact .inr (.inr (.inr (.inr ⟨by decide, (globalPanicCountLabel, 82, 8), by decide, rfl, rfl⟩)))
    | 12, hr => cases hr; exact .inr (.inr (.inr (.inr ⟨by decide, (globalColumnBasesLabel, 76, 48), by decide, rfl, rfl⟩)))
    | 13, hr => cases hr; exact .inr (.inr (.inr (.inr ⟨by decide, (arithVtableLabel, 71, 56), by decide, rfl, rfl⟩)))
    | 14, hr => cases hr; exact .inr (.inr (.inr (.inr ⟨by decide, (setVtableLabel, 72, 56), by decide, rfl, rfl⟩)))
    | 15, hr => cases hr; exact .inr (.inr (.inr (.inr ⟨by decide, (derefVtableLabel, 73, 56), by decide, rfl, rfl⟩)))
    | 16, hr => cases hr; exact .inr (.inr (.inr (.inr ⟨by decide, (jumpVtableLabel, 74, 56), by decide, rfl, rfl⟩)))
    | 17, hr => cases hr; exact .inr (.inr (.inr (.inr ⟨by decide, (keccakVtableLabel, 75, 56), by decide, rfl, rfl⟩)))
    | 18, hr =>
      cases hr
      exact .inr (.inr (.inl ⟨.inr (.inr rfl), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩))
    | _ + 19, hr => cases hr
  have hIn : (tb + dtpoff, 1) ∈ buildReads proveBuildLoc m ++ [(tb + dtpoff, 1)] :=
    List.mem_append_right _ List.mem_cons_self
  have hsym : ∀ {x y : BitVec 64} {n n' : Nat}, Apart x n y n' → Apart y n' x n := fun h => by
    unfold Apart at h ⊢; omega
  have hwf : (c0.envAt k (startG (tb + dtpoff) m) m).WFRo := by
    refine ⟨fun r b n hr => ?_, fun r b n hr i hi => ?_, fun r r' b b' n n' hro hne hr hr' => ?_⟩
    · rw [c0_env_regions] at hr
      rcases hreg r b n hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, hm⟩ | ⟨-, l, hl, rfl, rfl⟩ | ⟨-, q, hq, rfl, rfl⟩
      · exact hnw0
      · exact (h.read hIn).1.1
      · exact (h.read (List.mem_append_left _ hm)).1.1
      · exact (hgs l hl).2.1
      · exact (lab_ok h hS hx hq).1
    · rw [c0_env_regions] at hr
      rcases hreg r b n hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, hm⟩ | ⟨-, l, hl, rfl, rfl⟩ | ⟨-, q, hq, rfl, rfl⟩
      · exact hfm i hi
      · exact h.read_mapped hIn i hi
      · exact h.read_mapped (List.mem_append_left _ hm) i hi
      · exact (hgs l hl).1.1 i hi
      · exact (lab_ok h hS hx hq).2.1 i hi
    · rw [c0_env_regions] at hr hr'
      have hro : r ∉ ro1 := hro
      have hpos : ∀ q ∈ labR, 0 < q.2.2 := by decide
      rcases hreg r b n hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h12, -⟩ | ⟨h3, -⟩ | ⟨h9, -⟩
      · rcases hreg r' b' n' hr' with ⟨rfl, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, hm⟩ | ⟨-, l, hl, rfl, rfl⟩ | ⟨-, q, hq, rfl, rfl⟩
        · exact absurd rfl hne
        · exact read_apart h hS hIn
        · exact read_apart h hS (List.mem_append_left _ hm)
        · exact (hgs l hl).2.2
        · have hl := lab_ok h hS hx hq
          exact Fragment.apart_of_disjoint (by decide) (hpos q hq) hnw0 hl.1 fun p h1 h2 =>
            hl.2.2.1 p ⟨_, List.mem_cons_self, h1⟩ ⟨_, List.mem_singleton_self _, h2⟩
      · obtain ⟨hoff, -, hga, -⟩ := h.read hIn
        rcases hreg r' b' n' hr' with ⟨-, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨-, hm⟩ | ⟨-, l, hl, rfl, rfl⟩ | ⟨-, q, hq, rfl, rfl⟩
        · exact hsym (read_apart h hS hIn)
        · exact absurd rfl hne
        · exact hsym (inTask_apart h hm)
        · exact got_apart h (hgot l hl) (by decide) hoff.1 hga
        · have hl := lab_ok h hS hx hq
          exact Fragment.apart_of_disjoint (by decide) (hpos q hq) hoff.1 hl.1 fun p h1 h2 =>
            hl.2.2.1 p ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h1⟩ ⟨_, List.mem_singleton_self _, h2⟩
      · exact absurd (by rcases h12 with rfl | rfl | rfl <;> decide) hro
      · exact absurd (by simp only [ro1, List.mem_cons, List.not_mem_nil, or_false] at h3 ⊢; omega) hro
      · exact absurd (by simp only [ro1, List.mem_cons, List.not_mem_nil, or_false] at h9 ⊢; omega) hro
  have hb : ∀ r b n, (c0.envAt k (startG (tb + dtpoff) m) m).regions[r]? = some (b, n) →
      (c0.envAt k (startG (tb + dtpoff) m) m).base r = b := fun r b n hr => by
    show (((c0.envAt k (startG (tb + dtpoff) m) m).regions[r]?).map (·.1)).getD 0 = b
    rw [hr]; rfl
  have h0 : (c0.envAt k (startG (tb + dtpoff) m) m).regions[0]? = some (rspOf m - BitVec.ofNat 64 8, 2896) := rfl
  have hb0 : (c0.envAt k (startG (tb + dtpoff) m) m).base 0 = rspOf m - BitVec.ofNat 64 8 := hb 0 _ 2896 h0
  have hb1 : (c0.envAt k (startG (tb + dtpoff) m) m).base 1 = proveBuildLoc.exec m := hb 1 _ 296 rfl
  have hb2 : (c0.envAt k (startG (tb + dtpoff) m) m).base 2 = reg m .rbx := hb 2 _ 24 rfl
  -- a frame word's bytes
  have hin : ∀ o, o + 8 ≤ 2888 → ∀ i < 8, m.dmem.get? ((c0.envAt k (startG (tb + dtpoff) m) m).base 0 +
      BitVec.ofNat 64 (o + 8 + i)) = some (NativeRustcX64.Sym.byteOf (word m.dmem (frameAt m o)) i) :=
    fun o ho i hi => by
      rw [hb0, Fragment.fragBase_add m (by omega), show o + 8 + i - 8 = o + i by omega, BitVec.ofNat_add,
        ← BitVec.add_assoc]
      exact get?_of_word (hmap.shift (o := o) (n' := 8) ho) hi
  have hfix : Fixed m 8 (startG (tb + dtpoff) m) :=
    ⟨fun r => by
      show (if r.idx < 18 then fixedG m 8 r.idx else _) = _
      simp only [show r.idx < 18 by cases r <;> decide, ↓reduceIte]
      exact fixedG_reg m 8 r, rfl, BitVec.sub_add_cancel _ _⟩
  refine ⟨rfl, hfix, hwf, Cut2.match_of (fun q hq => ?_) (fun w hw i hi => ?_) (fun q hq => ?_)
    (fun q hq => by simp [c0] at hq) (fun q hq => by simp [c0] at hq)
    (frameAligned_ok h8 hnwF h.2.1 h0),
    Kept.refl _, SameOutside.refl _ _, fun r b n hr _ i hi hO => ?_, fun r hr => by simp [c0] at hr, hP⟩
  · simp only [c0, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf m = (c0.envAt k (startG (tb + dtpoff) m) m).base 0 + BitVec.ofInt 64 8
      rw [hb0]
      exact (BitVec.sub_add_cancel _ _).symm
    · show reg m .rbx = (c0.envAt k (startG (tb + dtpoff) m) m).base 2 + BitVec.ofInt 64 0
      rw [hb2]
      exact (BitVec.add_zero _).symm
    all_goals exact (hfix.regs _).symm
  · have slot : ∀ l ∈ "malloc" :: gotS1, ∀ i < 8, m.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) =
        some (NativeRustcX64.Sym.byteOf (Kraken.Labels.label! l).toBitVec i) := fun l hl i hi => by
      rw [Nat.zero_add, (hgs l hl).1.byte hi, byteOf_digit]
    have hw' : w ∈ inW := hw
    rcases List.mem_append.mp hw' with hw | hw
    swap
    · simp only [labW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cslot h 0 (by decide) hi
      · exact cslot h 1 (by decide) hi
      · exact cslot h 2 (by decide) hi
      · exact cslot h 3 (by decide) hi
      · exact cslot h 4 (by decide) hi
      · exact cslot h 5 (by decide) hi
      · have hv : arithVtable ∈ tableVtables :=
          List.mem_cons_self
        exact vslot h arithVtable hv 24 arithVtable.nCommitted List.mem_cons_self hi
      · have hv : arithVtable ∈ tableVtables :=
          List.mem_cons_self
        exact vslot h arithVtable hv 40 arithVtable.padding (List.mem_cons_of_mem _ List.mem_cons_self) hi
      · have hv : arithVtable ∈ tableVtables :=
          List.mem_cons_self
        exact vslot h arithVtable hv 48 arithVtable.fill (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hi
      · have hv : setVtable ∈ tableVtables :=
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        exact vslot h setVtable hv 24 setVtable.nCommitted List.mem_cons_self hi
      · have hv : setVtable ∈ tableVtables :=
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        exact vslot h setVtable hv 40 setVtable.padding (List.mem_cons_of_mem _ List.mem_cons_self) hi
      · have hv : setVtable ∈ tableVtables :=
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        exact vslot h setVtable hv 48 setVtable.fill (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hi
      · have hv : derefVtable ∈ tableVtables :=
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        exact vslot h derefVtable hv 24 derefVtable.nCommitted List.mem_cons_self hi
      · have hv : derefVtable ∈ tableVtables :=
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        exact vslot h derefVtable hv 40 derefVtable.padding (List.mem_cons_of_mem _ List.mem_cons_self) hi
      · have hv : derefVtable ∈ tableVtables :=
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        exact vslot h derefVtable hv 48 derefVtable.fill (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hi
      · have hv : jumpVtable ∈ tableVtables :=
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self))))
        exact vslot h jumpVtable hv 24 jumpVtable.nCommitted List.mem_cons_self hi
      · have hv : jumpVtable ∈ tableVtables :=
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self))))
        exact vslot h jumpVtable hv 40 jumpVtable.padding (List.mem_cons_of_mem _ List.mem_cons_self) hi
      · have hv : jumpVtable ∈ tableVtables :=
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self))))
        exact vslot h jumpVtable hv 48 jumpVtable.fill (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hi
      · have hv : keccakVtable ∈ tableVtables :=
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))
        exact vslot h keccakVtable hv 24 keccakVtable.nCommitted List.mem_cons_self hi
      · have hv : keccakVtable ∈ tableVtables :=
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))
        exact vslot h keccakVtable hv 40 keccakVtable.padding (List.mem_cons_of_mem _ List.mem_cons_self) hi
      · have hv : keccakVtable ∈ tableVtables :=
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))
        exact vslot h keccakVtable hv 48 keccakVtable.fill (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact slot "malloc" (by decide) i hi
    · exact slot "free" (by decide) i hi
    · exact slot "syscall" (by decide) i hi
    · exact slot "memset" (by decide) i hi
    · exact slot "memcpy" (by decide) i hi
    · show m.dmem.get? ((c0.envAt k (startG (tb + dtpoff) m) m).base 0 + BitVec.ofNat 64 (192 + 8 + i)) =
        some (NativeRustcX64.Sym.byteOf
          ((c0.envAt k (startG (tb + dtpoff) m) m).base 1 + BitVec.ofInt 64 0) i)
      have hex : proveBuildLoc.exec m = word m.dmem (frameAt m 192) := by
        show BitVec.ofNat 64 (frameWord m 192) = _
        rw [← word_frameAt hmap (o := 192) (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hex]
      exact hin 192 (by omega) i hi
    · exact hin 112 (by omega) i hi
  · simp only [c0, labs1, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [c0_regions] at hr
    have hn : n ≤ 2896 := by
      rcases hreg r b n hr with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, hm⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, q, hq, -, rfl⟩
      · omega
      · omega
      · simp only [buildReads, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        omega
      · omega
      · have := (by decide : ∀ q ∈ labR, q.2.2 ≤ 56) q hq
        omega
    exact hOut _ hO ⟨(b, n), List.mem_of_getElem? hr, inRange_add b hi (by omega)⟩

end

end

end ProverAsm.Layout.X64.Build
