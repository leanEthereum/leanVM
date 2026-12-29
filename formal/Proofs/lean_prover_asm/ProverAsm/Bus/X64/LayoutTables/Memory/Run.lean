module

public import ProverAsm.Bus.X64.LayoutTables.Memory.Args
public import ProverAsm.Bus.X64.LayoutTables.Memory.Entry
public import ProverAsm.Bus.X64.LayoutTables.Memory.W2
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Col2

/-!
# `Flushes::memory`: the two rows

From the entry: `constant(SEP_MEM)` at the frame's 32 and the address's copy at 56 (`entry_step` to `b1_step`),
`col(count, 1)` at 128 (`x1_step`), the push row at 104 (`c1_step`), `col(count, 0)` built inline at 80 (`c2_step` to
`b3_step`), the pull row at 152 (`x3_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Memory

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape col_term)
open ProverX64V3Clmul.Verifier.FlushesMemory

set_option Elab.async false

@[expose] public section

/-- The records of a cut: the forms `fs` and the rows `vs`; the forms at the frame's 32, 80 and 128 are of height `0`.
-/
abbrev rM (fs : List (Nat × FormRs)) (vs : List (Nat × List FormRs) := []) : GRecs :=
  { ts := [], cl := [], buf := false, hz := [32, 80, 128], fs := fs, vs := vs }

/-- The row with the counter `col(count, e)`. -/
abbrev rowM (m0 : MachineData) (fA : FormRs) (vs : Vector FormRs 3) (e : Nat) : List FormRs :=
  [constant eGen, fA] ++ col (reg m0 .rdx).toNat e :: vs.toList

/-- The records' bytes on the frame, whatever the forms. -/
local macro "recsIn" : term => `(by simp [RecsIn, Tables.GRecs.recs])

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {fA : FormRs}
  {tA : Option Node} {vs : Vector FormRs 3} {tv : List (Option Node)} {m0 : MachineData}

/-- The frame's context. -/
theorem ctxM (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hS : 208 ≤ S) : Ctx 208 S [] σ0 m0 :=
  Ctx.of_pre h.1.1 hS fun _ ha => (not_inRegions_nil ha).elim

/-- The regions of a cut that are not its blocks. -/
theorem regsM (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hS : 208 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 208 S σ0 m0 c P g st) (hc : Std c = true) : RegsOk 208 6 σ0 S m0 c g :=
  (std_cut h (ctxM h hS) hA hc).regsOk

/-- The address and the values. -/
theorem memArgs (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) :
    MemArgs S H σ0 (reg m0 .rsi) (reg m0 .rcx) fA tA vs tv m0 :=
  mem_args h.1.1 h.2.1 h.2.2.2.2.2.2.1 (by simp) (by simp) h.2.2.1 h.2.2.2.2.1 h.2.2.2.1 h.2.2.2.2.2.1

/-- **`.LCPI1187_0` 32-byte aligned** (`lcpiAligned`) at a cut `c'` with the ghosts of a cut `c`, both `Std`. -/
theorem lcpi_ok (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {c c' : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 208 S σ0 m0 c P g st) (hc : Std c = true) (hc' : Std c' = true) {d : MachineData} :
    ∀ q ∈ lcpiAligned, (q.1.eval (c'.envAt k g d)).toNat < q.2 := by
  intro q hq
  rw [lcpiAligned, List.mem_singleton] at hq
  subst hq
  have h19 := base_lab hA hc (j := 1) (by decide)
  have hal := (tab_ok h (t := (lcpi, wordsLE [0, 0, 8, 0])) (by decide)).1.1.2
  have hb : (c'.envAt k g d).base 3 = g 19 := by
    apply Env.base_eq (n := 32)
    show (c'.regions g)[3]? = _
    rw [region_get hc' (by decide)]
    rfl
  show (BinOp.apply .and .W64 ((c'.envAt k g d).base 3 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
  rw [Tables.and31_toNat, hb, h19, BitVec.ofInt_ofNat, BitVec.add_zero]
  have : Statement.tableAlign lcpi = 32 := by decide
  rw [this] at hal
  exact Nat.lt_one_iff.mpr hal

/-! ## `constant(SEP_MEM)`, the address, `col(count, 1)` -/

/-- **`malloc(544)`**, from the entry to `m1`: the constant's leaf null or a new block. -/
theorem entry_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 208 ≤ S)
    (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 208 S σ0 m0 m1
      (HMal rt σ0 m0 208 (fun _ => True) (rM []) [] 50 544) g' st') ⟨m0, Host.addrOf k⟩ := by
  have hS : 208 ≤ S := by omega
  have hC := ctxM h hS
  have hA : AtF k 208 S σ0 m0 entry (Held rt σ0 m0 208 (fun _ => True) (rM []) []) (g0 m0) ⟨m0, Host.addrOf k⟩ :=
    (entry_at h hC).toRel.reP (held_entry h.1.1 h.1.2.1 trivial)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := entry_regs
  exact a_mal (padF := fun _ => []) (A := entry) (B := m1) (σs := []) (j := 50) (N := 6) (p := 6) hmal hC hSr
    (by decide) rfl rfl hA (regsM h hS hA (by decide)) (fun _ _ => blkIn_none (by decide) rfl) hm hpc entry_call
    (by decide) (by decide) hr1 hr2 (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => trivial)

/-- **The constant's leaf**, from `m1` to `b1`: a null block stops at `handle_alloc_error`; a block is region 6. -/
theorem m1_step (hp : Placed code k) (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hS : 208 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 208 S σ0 m0 m1 (HMal rt σ0 m0 208 (fun _ => True) (rM []) [] 50 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 208 S σ0 m0 b1
      (fun g d => Held rt σ0 m0 208 (fun _ => True) (rM []) [(g 50, 544)] g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wM1 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  have hB := held_blk (A := m1) (B := b1) (ctxM h hS) rfl (by decide) rfl (by decide) (by decide) hA
    (regsM h hS hA (by decide)) hA.p hnz (blkIn_none (by decide) rfl) hm hpc m1_edge m1_within
    (by decide) (lcpi_ok h hA (by decide) (by decide))
  exact ⟨_, hB.reP hB.p⟩

/-- **`constant(SEP_MEM)` and the address copied**, from `b1` to `x1`: the constant a record at the frame's 32, the
address's words the ghosts 22 to 24. -/
theorem b1_step (hp : Placed code k) (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hS : 208 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 208 S σ0 m0 b1 (fun g d => Held rt σ0 m0 208 (fun _ => True) (rM []) [(g 50, 544)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 208 S σ0 m0 x1
      (Held rt σ0 m0 208 (AddrG m0 (reg m0 .rsi)) (rM [(32, constant eGen)]) []) g' st') st := by
  have hC := ctxM h hS
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wB1 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨gOf addrLoads (b1.envAt k g st.data), ?_⟩, trivial⟩
  have hld : ∀ o, o + 8 ≤ 24 → (b1.envAt k g st.data).load 1 o 8 = word m0.dmem (off (reg m0 .rsi) o) := fun o ho =>
    addr_load hC (memArgs h).addr hA (by decide) (ra := 1) (congrArg (fun b => some (b, 24)) (hA.fixed.regs .rsi)) ho
  exact a_const (A := b1) (B := x1) (N := 6) (p := 6) (P := fun _ => True) (r := rM []) (pad := [(g 50, 544)])
    (pad0 := []) hC (by decide) rfl rfl
    (hA.reP hA.p) (regsM h hS hA (by decide))
    (mk_blkIn (rs0 := rs0) (bl := [(50, 544)]) rfl rfl (by decide) (by decide) fun x hx => hx) hm hpc
    (σs := addrLoads) b1_edge b1_within (by decide) (by decide +kernel) (by decide) (by decide) (o := 32) (rl := 6)
    (by omega) rfl eGen (2, 0, 0) (by decide) (by decide) (by decide) b1_const b1_len (by simp)
    (fun _ => ⟨hld 0 (by omega), hld 8 (by omega), hld 16 (by omega)⟩)

/-- The entry's constants. -/
theorem constsM (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) : ∃ areas, FlushesConstsAt σ0 S areas m0 :=
  ⟨_, h.2.2.2.2.2.2.2⟩

/-- **`col(count, 1)`**, from `x1` to `c1`: a record at the frame's 128, of height `0`. -/
theorem x1_step (hp : Placed code k) (hcol : ColSpec rt Sr) (hSr : Sr + 208 ≤ S)
    (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 208 S σ0 m0 x1 (Held rt σ0 m0 208 (AddrG m0 (reg m0 .rsi)) (rM [(32, constant eGen)]) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 208 S σ0 m0 c1
      (Held rt σ0 m0 208 (AddrG m0 (reg m0 .rsi)) (rM ([(32, constant eGen)] ++ [(128, col (reg m0 .rdx).toNat 1)]))
        []) g' st') st := by
  have hS : 208 ≤ S := by omega
  obtain ⟨areas, hcs⟩ := constsM h
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wX1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := x1_regs
  exact a_col (A := x1) (B := c1) (N := 6) (p := 6) (o := 128) (r := rM [(32, constant eGen)]) (e := 1)
    (c := (reg m0 .rdx).toNat) hcol (ctxM h hS)
    hSr h.1.2.2.1 (by decide) hcs (by decide) rfl rfl hA (regsM h hS hA (by decide))
    (fun _ => blkIn_none (by decide) rfl) (by decide) hm hpc (by omega) (by omega) x1_call (by decide) (by decide)
    (by decide +kernel) hr1 hr2
    (congrArg BitVec.toNat ((hm.regs .rsi _ hr3).trans (hA.fixed.regs .rdx)))
    (by rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]; rfl) (le_refl _) x1_writes recsIn recsIn

/-! ## The push row -/

/-- **The first `counted`**, from `c1` to `c2`: the push row a record at the frame's 104. -/
theorem c1_step (hp : Placed code k) (hcnt : CountedClosureSpec rt Sr) (hSc : countedClosureStack Sr H + 208 ≤ S)
    (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 208 S σ0 m0 c1 (Held rt σ0 m0 208 (AddrG m0 (reg m0 .rsi))
      (rM ([(32, constant eGen)] ++ [(128, col (reg m0 .rdx).toNat 1)])) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 208 S σ0 m0 c2
      (Held rt σ0 m0 208 (AddrG m0 (reg m0 .rsi)) (rM [(32, constant eGen)] ([] ++ [(104, rowM m0 fA vs 1)])) [])
        g' st') st := by
  have hS : 208 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := c1_regs
  have hstd := regsM h hS hA (by decide)
  have hF := Held.leaf (ctxM h hS) hA hA.p hstd (blkIn_none (by decide) rfl) hm (callOk2_within c1_call) (by decide)
    c1_writes recsIn
  exact mem_counted (A := c1) (B := c2) (N := 6) (p := 6) (o := 104) (oe := 8) (oc := 128) (op := 32) (jV := 2)
    (memArgs h) hcnt (le_refl _) (ctxM h hS) hSc h.1.2.2.1 (by decide) (by decide) rfl rfl (by decide) (by decide)
    (by decide) (by decide) hA hstd (fun _ => blkIn_none (by decide) rfl) (by decide) hm hpc c1_call (by decide)
    (by decide) (by decide +kernel) hr1 hr2 hr3 hr4 c1_writes recsIn recsIn recsIn c1_words
    (hA.fixed.regs .rcx)
    (HeightsAt.mono (counter_height (rk := rM [(32, constant eGen)]) hF (by decide)) (Nat.zero_le _))

/-! ## `col(count, 0)` and the pull row -/

/-- The records at `c2` to `b3`. -/
abbrev rC2 (m0 : MachineData) (fA : FormRs) (vs : Vector FormRs 3) : GRecs :=
  rM [(32, constant eGen)] ([] ++ [(104, rowM m0 fA vs 1)])

/-- **`malloc(8)`**, from `c2` to `m2`: `col(count, 0)`'s key's buffer null or a new block. -/
theorem c2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 208 ≤ S)
    (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 208 S σ0 m0 c2 (Held rt σ0 m0 208 (AddrG m0 (reg m0 .rsi)) (rC2 m0 fA vs) []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 208 S σ0 m0 m2
      (HMal rt σ0 m0 208 (AddrG m0 (reg m0 .rsi)) (rC2 m0 fA vs) [] 51 8) g' st') st := by
  have hS : 208 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := c2_regs
  exact a_mal (padF := fun _ => []) (A := c2) (B := m2) (σs := []) (j := 51) (N := 6) (p := 6) hmal (ctxM h hS) hSr
    (by decide) rfl rfl hA (regsM h hS hA (by decide)) (fun _ _ => blkIn_none (by decide) rfl) hm hpc c2_call
    (by decide) (by decide) hr1 hr2 (by decide) (by decide) c2_writes recsIn (fun _ => rfl) (fun _ => rfl)
    (fun _ hg => hg)

/-- **The key's buffer**, from `m2` to `b2`: a null block stops at `handle_alloc_error`; a block is region 6. -/
theorem m2_step (hp : Placed code k) (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hS : 208 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 208 S σ0 m0 m2 (HMal rt σ0 m0 208 (AddrG m0 (reg m0 .rsi)) (rC2 m0 fA vs) [] 51 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 208 S σ0 m0 b2
      (fun g d => Held rt σ0 m0 208 (AddrG m0 (reg m0 .rsi)) (rC2 m0 fA vs) [(g 51, 8)] g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wM2 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  have hB := held_blk (A := m2) (B := b2) (ctxM h hS) rfl (by decide) rfl (by decide) (by decide) hA
    (regsM h hS hA (by decide)) hA.p hnz (blkIn_none (by decide) rfl) hm hpc m2_edge m2_within
    (by decide) nofun
  exact ⟨_, hB.reP hB.p⟩

/-- **The key `[count]` and `malloc(544)`**, from `b2` to `m3`: the leaf null or a new block. -/
theorem b2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 208 ≤ S)
    (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 208 S σ0 m0 b2
      (fun g d => Held rt σ0 m0 208 (AddrG m0 (reg m0 .rsi)) (rC2 m0 fA vs) [(g 51, 8)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 208 S σ0 m0 m3
      (fun g d => HMal rt σ0 m0 208 (AddrG m0 (reg m0 .rsi)) (rC2 m0 fA vs) [(g 51, 8)] 52 544 g d) g' st') st := by
  have hS : 208 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wB2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := b2_regs
  exact a_mal (padF := fun g => [(g 51, 8)]) (A := b2) (B := m3) (σs := []) (j := 52) (N := 6) (p := 7)
    (P := AddrG m0 (reg m0 .rsi)) (r := rC2 m0 fA vs) hmal (ctxM h hS) hSr
    (by decide) rfl rfl (hA.reP hA.p) (regsM h hS hA (by decide))
    (fun _ hL => mk_blkIn (rs0 := rs0) (bl := [(51, 8)]) rfl rfl (by decide) (by decide) hL) hm hpc b2_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) b2_writes recsIn (fun _ => rfl) (fun _ => rfl) (fun _ hg => hg)

/-- **The leaf**, from `m3` to `b3`: a null block stops at `handle_alloc_error`; a block is region 7. -/
theorem m3_step (hp : Placed code k) (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hS : 208 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 208 S σ0 m0 m3
      (fun g d => HMal rt σ0 m0 208 (AddrG m0 (reg m0 .rsi)) (rC2 m0 fA vs) [(g 51, 8)] 52 544 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 208 S σ0 m0 b3
      (fun g d => Held rt σ0 m0 208 (AddrG m0 (reg m0 .rsi)) (rC2 m0 fA vs) [(g 51, 8), (g 52, 544)] g d) g' st')
      st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wM3 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  have hnz : g 52 ≠ 0 := fun h0 => by
    have := (zero_test (.var 52) hc.1).mpr h0
    cases this
  have hB := held_blk (A := m3) (B := b3) (ctxM h hS) rfl (by decide) rfl (by decide) (by decide) hA
    (regsM h hS hA (by decide)) hA.p hnz
    (mk_blkIn (rs0 := rs0) (bl := [(51, 8)]) rfl rfl (by decide) (by decide) fun x hx => hx) hm hpc m3_edge m3_within
    (by decide) nofun
  exact ⟨_, hB.reP hB.p⟩

/-- **`col(count, 0)` a record**, from `b3` to `x3`: the leaf writes the form at the frame's 80, the edge drops its
two regions. -/
theorem b3_step (hp : Placed code k) (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hS : 208 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 208 S σ0 m0 b3
      (fun g d => Held rt σ0 m0 208 (AddrG m0 (reg m0 .rsi)) (rC2 m0 fA vs) [(g 51, 8), (g 52, 544)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 208 S σ0 m0 x3
      (Held rt σ0 m0 208 (AddrG m0 (reg m0 .rsi)) (rM ([(32, constant eGen)] ++ [(80, col (reg m0 .rdx).toNat 0)])
        ([] ++ [(104, rowM m0 fA vs 1)])) []) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wB3 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hks : ([Sym.var 3].map fun s => (s.eval (b3.envAt k g st.data)).toNat) = [(reg m0 .rdx).toNat] := by
    show [(g Reg64.rdx.idx).toNat] = _
    rw [hA.fixed.regs .rdx]
  have := a_inline (A := b3) (B := x3) (N := 6) (p := 6) (P := AddrG m0 (reg m0 .rsi)) (r := rC2 m0 fA vs)
    (pad := [(g 51, 8), (g 52, 544)]) (pad0 := []) (ctxM h hS) (by decide) rfl rfl
    (hA.reP hA.p) (regsM h hS hA (by decide))
    (mk_blkIn (rs0 := rs0) (bl := [(51, 8), (52, 544)]) rfl rfl (by decide) (by decide) fun x hx => hx) hm hpc
    b3_edge b3_within (by decide) (by decide +kernel) b3_writes recsIn (o := 80) (rk := 6) (rl := 7) (n := 1)
    (by omega) rfl rfl (by decide) (by decide) (by simp) (ks := [.var 3]) rfl b3_inline b3_len
    (by simpa using List.Perm.swap (g 52, 544) (g 51, 8) [])
  rw [hks, col_term] at this
  exact this

/-- **The second `counted`**, from `x3` to `c3`: the pull row a record at the frame's 152. -/
theorem x3_step (hp : Placed code k) (hcnt : CountedClosureSpec rt Sr) (hSc : countedClosureStack Sr H + 208 ≤ S)
    (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 208 S σ0 m0 x3 (Held rt σ0 m0 208 (AddrG m0 (reg m0 .rsi))
      (rM ([(32, constant eGen)] ++ [(80, col (reg m0 .rdx).toNat 0)]) ([] ++ [(104, rowM m0 fA vs 1)])) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 208 S σ0 m0 c3
      (Held rt σ0 m0 208 (AddrG m0 (reg m0 .rsi)) (rM [(32, constant eGen)]
        ([] ++ [(104, rowM m0 fA vs 1)] ++ [(152, rowM m0 fA vs 0)])) []) g' st') st := by
  have hS : 208 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wX3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := x3_regs
  have hstd := regsM h hS hA (by decide)
  have hF := Held.leaf (ctxM h hS) hA hA.p hstd (blkIn_none (by decide) rfl) hm (callOk2_within x3_call) (by decide)
    x3_writes recsIn
  exact mem_counted (A := x3) (B := c3) (N := 6) (p := 1) (o := 152) (oe := 8) (oc := 80) (op := 32) (jV := 2)
    (memArgs h) hcnt (le_refl _) (ctxM h hS) hSc h.1.2.2.1 (by decide) (by decide) rfl rfl (by decide) (by decide)
    (by decide) (by decide) hA hstd (fun _ => blkIn_none (by decide) rfl) (by decide) hm hpc x3_call (by decide)
    (by decide) (by decide +kernel) hr1 hr2 hr3 hr4 x3_writes recsIn recsIn recsIn x3_words
    (hA.fixed.regs .rcx)
    (HeightsAt.mono (counter_height (rk := rM [(32, constant eGen)] ([] ++ [(104, rowM m0 fA vs 1)])) hF
      (by simp)) (Nat.zero_le _))

end

end

end ProverAsm.Bus.X64.LayoutTables.Memory
