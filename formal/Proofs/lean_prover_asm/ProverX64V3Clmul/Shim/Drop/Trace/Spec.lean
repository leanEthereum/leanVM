module

public import ProverX64V3Clmul.Shim.Drop.Trace.Exec
public import ProverX64V3Clmul.KeccakGkr.SlotDrop.Loop
public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.LibcWitness.Bcmp
public import ProverAsm.Heavy

/-!
# `drop_glue::<Trace>` meets `DropTraceSpec` (x86-64)

The drop frees the trace's blocks (`traceBlocks`) in another order (`runAll`): each `Rows`' chunks,
then their `Vec`'s buffer, then the bytecode counts'. `Shim.Drop.Run` proves the frame, the calls
of `free` and the end; this module adds the registers the run keeps (`Inv`), the chunks' loop
(`loop_spec`), a row (`row_spec`), the rows (`rows_spec`) and the end (`end_spec`), for any
`TCode` whose blocks run as `Facts` says, and assembles `drop_spec`. `dropTrace_spec` and
`dropTrace2_spec` are its two instances.
-/

namespace ProverX64V3Clmul.Shim.Drop.Trace

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverX64V3Clmul.KeccakGkr.SlotDrop (upTo upTo_succ upTo_zero upTo_prefix)

/-! ## The blocks in the order the drop frees them -/

@[expose] public section

/-- Row `j`'s bytes per row. -/
def rsz (j : Nat) : Nat := [24, 24, 16, 24, 24, 176].getD j 0

/-- Row `j` of the trace at `T`. -/
abbrev ra (T : BitVec 64) (j : Nat) : BitVec 64 := off T (32 * j)

/-- A `Rows`' chunks' buffer. -/
abbrev cpOf (d : DataMem) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (wordOf d (off a 8) 8)

/-- A `Rows`' number of chunks. -/
abbrev ncOf (d : DataMem) (a : BitVec 64) : Nat := wordOf d (off a 16) 8

/-- Chunk `i`'s block. -/
abbrev chunk (d : DataMem) (a : BitVec 64) (sz i : Nat) : List Blk := ownedBlock d (off (cpOf d a) (24 * i)) sz

/-- A `Rows`' blocks as the drop frees them: its chunks', then their `Vec`'s. -/
def rowRun (d : DataMem) (a : BitVec 64) (sz : Nat) : List Blk :=
  upTo (chunk d a sz) (ncOf d a) ++ ownedBlock d a 24

/-- The first `j` rows' blocks. -/
def runRows (d : DataMem) (T : BitVec 64) (j : Nat) : List Blk := upTo (fun j ↦ rowRun d (ra T j) (rsz j)) j

/-- **The trace's blocks as the drop frees them.** -/
def runAll (d : DataMem) (T : BitVec 64) : List Blk := runRows d T 6 ++ ownedBlock d (off T 192) 4

/-- What the run needs of the trace's words: each `Rows`' chunks within its `Vec`'s capacity, and
their number a word's. -/
def RowsOk (d : DataMem) (T : BitVec 64) : Prop :=
  ∀ j < 6, ncOf d (ra T j) ≤ wordOf d (ra T j) 8 ∧ ncOf d (ra T j) < 2 ^ 64

end

/-! ## Words, bytes and blocks -/

public section

theorem ra_zero (T : BitVec 64) : ra T 0 = T := BitVec.add_zero T

/-- An 8-byte `usize` is the word there. -/
theorem wordOf_of_usizeAt {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) : wordOf d a 8 = n := by
  obtain ⟨hn, hb⟩ := h
  have hl : (LeanVM.Protocol.KeccakHash.wordBytes n.toUInt64).length = 8 := by simp [LeanVM.Protocol.KeccakHash.wordBytes]
  have hw : n.toUInt64.toNat = n := by simp [Nat.mod_eq_of_lt hn]
  have hbyte : ∀ i < 8, ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat = n / 256 ^ i % 256 := by
    intro i hi
    rw [hb i (by omega), Option.getD_some]
    simp only [LeanVM.Protocol.KeccakHash.wordBytes, List.getElem_map, List.getElem_range, UInt64.toNat_toUInt8,
      UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, hw]
    have h1 : (8 * i).toUInt64.toNat % 64 = 8 * i := by simp [Nat.toUInt64]; omega
    rw [h1, Nat.pow_mul]
  unfold wordOf
  rw [List.map_congr_left (g := fun i ↦ n / 256 ^ i % 256 * 256 ^ i)
    (fun i hi ↦ by rw [hbyte i (List.mem_range.mp hi)]), digits_sum,
    Nat.mod_eq_of_lt (by rw [show (256 : Nat) ^ 8 = 2 ^ 64 from rfl]; exact hn)]

/-- Digit `i` of a little-endian sum of digits below `256`. -/
private theorem digit_sum (f : Nat → Nat) (hf : ∀ j, f j < 256) : ∀ n, ∀ i < n,
    ((List.range n).map fun j ↦ f j * 256 ^ j).sum / 256 ^ i % 256 = f i
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi => by
    have hlt : ∀ n, ((List.range n).map fun j ↦ f j * 256 ^ j).sum < 256 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, Nat.pow_succ]
        have h1 : f n * 256 ^ n ≤ 255 * 256 ^ n := Nat.mul_le_mul_right _ (by have := hf n; omega)
        generalize 256 ^ n = X at *
        generalize f n * X = Y at *
        omega
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hin : i = n
    · subst hin
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (n := i) (by decide : 0 < 256)),
        Nat.div_eq_of_lt (hlt i), Nat.zero_add, Nat.mod_eq_of_lt (hf i)]
    · have hi' : i < n := by omega
      have hp : 256 ^ n = 256 ^ i * 256 ^ (n - i) := by
        rw [← Nat.pow_add]; congr 1; omega
      obtain ⟨e, he⟩ : ∃ e, n - i = e + 1 := ⟨n - i - 1, by omega⟩
      have hq : f n * 256 ^ n = 256 ^ i * (256 * (256 ^ e * f n)) := by
        rw [hp, he, Nat.pow_succ, Nat.mul_comm (256 ^ e) 256, Nat.mul_comm (f n), Nat.mul_assoc, Nat.mul_assoc 256]
      rw [hq, Nat.add_mul_div_left _ _ (Nat.pow_pos (n := i) (by decide : 0 < 256)), Nat.add_mul_mod_self_left]
      exact digit_sum f hf n i hi'

/-- The bytes of an 8-byte word `x`. -/
theorem bytes_of_wordAt {d : DataMem} {a x : BitVec 64} (h : WordAt d a 8 x.toNat) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i) := by
  intro i hi
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h.1 i hi)
  have hw := h.2
  unfold wordOf at hw
  have hd := digit_sum (fun i ↦ ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat)
    (fun _ ↦ UInt8.toNat_lt _) 8 i hi
  rw [hw, hb] at hd
  simp only [Option.getD_some] at hd
  rw [hb, Sym.byteOf, Option.some.injEq]
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', Nat.pow_mul, ← hd]

theorem mem_ownedBlock {d : DataMem} {a : BitVec 64} {e : Nat} {b : Blk} (h : b ∈ ownedBlock d a e) :
    b = (BitVec.ofNat 64 (wordOf d (off a 8) 8), e * wordOf d a 8) ∧ wordOf d a 8 ≠ 0 := by
  by_cases h0 : wordOf d a 8 = 0
  · simp [ownedBlock, h0] at h
  · simp only [ownedBlock, h0, ↓reduceIte, List.mem_singleton] at h
    exact ⟨h, h0⟩

theorem ownedBlock_zero {d : DataMem} {a : BitVec 64} {e : Nat} (h : wordOf d a 8 = 0) : ownedBlock d a e = [] := by
  simp [ownedBlock, h]

theorem ownedBlock_ne {d : DataMem} {a : BitVec 64} {e : Nat} (h : wordOf d a 8 ≠ 0) :
    ownedBlock d a e = [(BitVec.ofNat 64 (wordOf d (off a 8) 8), e * wordOf d a 8)] := by
  simp [ownedBlock, h]

theorem pos_of_mem_ownedBlock {d : DataMem} {a : BitVec 64} {e : Nat} (he : 0 < e) {b : Blk}
    (h : b ∈ ownedBlock d a e) : 0 < b.2 := by
  obtain ⟨rfl, h0⟩ := mem_ownedBlock h
  exact Nat.mul_pos he (Nat.pos_of_ne_zero h0)

theorem pos_of_mem_rowsBlocks {d : DataMem} {a : BitVec 64} {sz : Nat} (hsz : 0 < sz) {b : Blk}
    (h : b ∈ rowsBlocks d a sz) : 0 < b.2 := by
  unfold rowsBlocks at h
  rcases List.mem_append.mp h with h | h
  · exact pos_of_mem_ownedBlock (by decide) h
  · obtain ⟨i, -, h⟩ := List.mem_flatMap.mp h
    exact pos_of_mem_ownedBlock hsz h

theorem pos_of_mem_traceBlocks {d : DataMem} {T : BitVec 64} {b : Blk} (h : b ∈ traceBlocks d T) : 0 < b.2 := by
  unfold traceBlocks at h
  simp only [List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h <;>
    first
    | exact pos_of_mem_rowsBlocks (by decide) h
    | exact pos_of_mem_ownedBlock (by decide) h

theorem rowRun_perm (d : DataMem) (a : BitVec 64) (sz : Nat) : (rowRun d a sz).Perm (rowsBlocks d a sz) :=
  List.perm_append_comm

theorem upTo_six (bl : Nat → List Blk) : upTo bl 6 = bl 0 ++ bl 1 ++ bl 2 ++ bl 3 ++ bl 4 ++ bl 5 := by
  simp only [upTo_succ, upTo_zero, List.nil_append]

/-- **The drop frees the trace's blocks**, in another order. -/
theorem runAll_perm (d : DataMem) (T : BitVec 64) : (runAll d T).Perm (traceBlocks d T) := by
  unfold runAll runRows traceBlocks
  rw [upTo_six]
  have e0 : rowsBlocks d (ra T 0) (rsz 0) = rowsBlocks d T 24 := by rw [ra_zero]; rfl
  refine List.Perm.append (List.Perm.append (List.Perm.append (List.Perm.append (List.Perm.append
    (List.Perm.append ?_ (rowRun_perm _ _ _)) (rowRun_perm _ _ _)) (rowRun_perm _ _ _))
    (rowRun_perm _ _ _)) (rowRun_perm _ _ _)) (List.Perm.refl _)
  exact e0 ▸ rowRun_perm _ _ _

/-- Erasing the blocks of two orderings of a list. -/
theorem foldl_erase_perm {l₁ l₂ : List Blk} (h : l₁.Perm l₂) :
    ∀ L : List Blk, l₁.foldl List.erase L = l₂.foldl List.erase L := by
  induction h with
  | nil => intro _; rfl
  | cons _ _ ih => intro L; exact ih _
  | swap x y l => intro L; simp only [List.foldl_cons]; rw [List.erase_comm]
  | trans _ _ ih₁ ih₂ => intro L; exact (ih₁ L).trans (ih₂ L)

/-- The first `j` rows' blocks, then row `j`'s, lie at the start of the drop's. -/
theorem runRows_pfx {d : DataMem} {T : BitVec 64} {j : Nat} (hj : j < 6) :
    runRows d T j ++ rowRun d (ra T j) (rsz j) <+: runAll d T := by
  have h : runRows d T j ++ rowRun d (ra T j) (rsz j) = runRows d T (j + 1) := (upTo_succ _ j).symm
  rw [h]
  exact (upTo_prefix _ (show j + 1 ≤ 6 by omega)).trans (List.prefix_append _ _)

/-- `RowsOk` from the trace's `TraceAt`. -/
theorem rowsOk_of {d : DataMem} {T : BitVec 64} {tr : ProverAsm.Model.Witness.Tables.Trace} {bc : Array Nat}
    {n : Nat} (h : TraceAt d T tr bc n) : RowsOk d T := by
  have hv : ∀ {α : Type} {sz : Nat} {f : DataMem → BitVec 64 → α → Prop} {a : BitVec 64} {rows : Array α},
      RowsAt sz f d a rows → ncOf d a ≤ wordOf d a 8 ∧ ncOf d a < 2 ^ 64 := by
    intro α sz f a rows hr
    obtain ⟨-, cp, nc, ⟨cap, h0, -, h2, hle, -⟩, -⟩ := hr
    rw [ncOf, wordOf_of_usizeAt h0, wordOf_of_usizeAt h2]
    exact ⟨hle, h2.1⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := h
  intro j hj
  match j, hj with
  | 0, _ => rw [ra_zero]; exact hv h0
  | 1, _ => exact hv h1
  | 2, _ => exact hv h2
  | 3, _ => exact hv h3
  | 4, _ => exact hv h4
  | 5, _ => exact hv h5

/-- A test of a word against zero, by `testq`. -/
theorem tz_eval [Kraken.Labels] {env : Env} {o w : Nat} (hl : env.load 1 o 8 = BitVec.ofNat 64 w) (hw : w < 2 ^ 64) :
    (tz o).eval env = decide (w = 0) := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, hl, BitVec.and_self]
  by_cases h : w = 0
  · subst h; rfl
  · have : BitVec.ofNat 64 w ≠ BitVec.ofNat 64 0 := fun e ↦ h (by
      have := congrArg BitVec.toNat e
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.zero_mod] at this)
    rw [decide_eq_false h]
    exact beq_false_of_ne this

/-- A test of a word against zero, by `cmpq $0`. -/
theorem cz_eval [Kraken.Labels] {env : Env} {o w : Nat} (hl : env.load 1 o 8 = BitVec.ofNat 64 w) (hw : w < 2 ^ 64) :
    (cz o).eval env = decide (w = 0) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hl]
  by_cases h : w = 0
  · subst h; rfl
  · have : BitVec.ofNat 64 w ≠ BitVec.ofNat 64 0 := fun e ↦ h (by
      have := congrArg BitVec.toNat e
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.zero_mod] at this)
    rw [decide_eq_false h]
    exact beq_false_of_ne this

theorem sl_len {code : List Directive} {a n : Nat} (h : a + n ≤ code.length) : (sl code a n).length = n := by
  simp only [sl, List.length_take, List.length_drop]
  omega

theorem addr_eq [Host] {st : MachineState} {x y : Nat} (h : st.pc = Host.addrOf x) (e : x = y) :
    st.pc = Host.addrOf y := e ▸ h

theorem sl_in [Host] {code : List Directive} {k a n : Nat} (hp : Placed code k) (h : a + n ≤ code.length)
    (hn : 0 < n) : (sl code a n).IsInfixAt Host.prog (k + a) :=
  (show (sl code a n).IsInfixAt code a from List.take_prefix _ _).trans hp.1
    (List.ne_nil_of_length_pos (by rw [sl_len h]; exact hn))

end

/-! ## The run -/

public section
variable [Host] {C : TCode} {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {m0 mp : MachineData}

/-- The trace's region, the drop's one object. -/
abbrev tObj (m0 : MachineData) : List Blk := [(reg m0 .rdi, 224)]

omit [Host] in
theorem tObj_mem (m0 : MachineData) : (reg m0 .rdi, 224) ∈ tObj m0 := List.mem_singleton_self _

/-- The environment of the trace's blocks: the frame, the trace and `free`'s GOT slot. -/
abbrev tEnv [Kraken.Labels] (m0 m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m [frm tF m0, (reg m0 .rdi, 224), (gotAddr "free", 8)] (fun _ ↦ 0) ret

/-- The environment of a chunk's `Vec` at `c`. -/
abbrev lEnv (m0 m : MachineData) (c ret : BitVec 64) : Env := Env.ofMachine m [frm tF m0, (c, 24)] (fun _ ↦ 0) ret

/-- The environment of the frame alone. -/
abbrev nEnv (m0 m : MachineData) : Env := Env.ofMachine m [frm tF m0] (fun _ ↦ 0) 0

/-- **The run's invariant**: `Tail` with the blocks `d` given back, the trace in RBX, RBP kept. -/
structure Inv (rt : Runtime) (S : Nat) (σ : RtState) (m0 mp : MachineData) (d : List Blk) (st : MachineState) :
    Prop where
  tail : Tail tF rt S σ (runAll m0.dmem (reg m0 .rdi)) m0 mp d st
  rbx : st.data.regs.get64 .rbx = reg m0 .rdi
  rbp : st.data.regs.get64 .rbp = m0.regs.get64 .rbp

section
variable (V : Pre tF rt S σ (tObj m0) (runAll m0.dmem (reg m0 .rdi)) m0) (P : Pushed tF rt S σ m0 mp)
include V


theorem _root_.ProverX64V3Clmul.Shim.Drop.Pre.tWithin {o n : Nat} (h : o + n ≤ 224) (hn : 0 < n) :
    Within (reg m0 .rdi + BitVec.ofNat 64 o) n (reg m0 .rdi) 224 :=
  within_add (V.obj _ (tObj_mem m0)).2.1 h hn

theorem _root_.ProverX64V3Clmul.Shim.Drop.Pre.got0 : ∀ i < 8, m0.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
    some (Sym.byteOf (Kraken.label! "free").toBitVec i) :=
  bytes_of_wordAt (V.pre.2.2.2.2.1.1 "free" (by decide)).1

/-- The trace's environment is well formed. -/
theorem _root_.ProverX64V3Clmul.Shim.Drop.Pre.tEnv_wf {m : MachineData} (hk : Kept m0.dmem m.dmem) (ret : BitVec 64) : (tEnv m0 m ret).WF := by
  have hW : Within (reg m0 .rdi) 224 (reg m0 .rdi) 224 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have ho := V.area_obj (st := ⟨m, 0⟩) hk (tObj_mem m0) hW (by decide)
  have hg := V.area_got (st := ⟨m, 0⟩) hk
  refine wf_of_list (fun x hx ↦ ?_)
    (.cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨V.frm_mapped (st := ⟨m, 0⟩) hk, V.frm_noWrap⟩
    · exact ho.1
    · exact hg.1
  · rcases List.mem_cons.mp he with rfl | he
    · exact ho.2
    · rw [List.mem_singleton] at he
      subst he
      exact hg.2
  · rw [List.mem_singleton] at he
    subst he
    exact V.apart_og (tObj_mem m0) hW (by simp)

/-- A chunk's environment is well formed. -/
theorem _root_.ProverX64V3Clmul.Shim.Drop.Pre.lEnv_wf {m : MachineData} (hk : Kept m0.dmem m.dmem) {b : Blk}
    (hb : b ∈ runAll m0.dmem (reg m0 .rdi)) {c : BitVec 64} (hc : Within c 24 b.1 b.2) (ret : BitVec 64) :
    (lEnv m0 m c ret).WF := by
  have ha := V.area_blk (st := ⟨m, 0⟩) hk hb hc (by decide)
  refine wf_of_list (fun x hx ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨V.frm_mapped (st := ⟨m, 0⟩) hk, V.frm_noWrap⟩
    · exact ha.1
  · rw [List.mem_singleton] at he
    subst he
    exact ha.2

/-- The frame's environment is well formed. -/
theorem _root_.ProverX64V3Clmul.Shim.Drop.Pre.nEnv_wf {m : MachineData} (hk : Kept m0.dmem m.dmem) : (nEnv m0 m).WF :=
  wf_of_list (fun x hx ↦ by
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨V.frm_mapped (st := ⟨m, 0⟩) hk, V.frm_noWrap⟩)
    (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)

omit V in
theorem match_t {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 tF.P)
    (hb : m.regs.get64 .rbx = reg m0 .rdi)
    (hg : ∀ i < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
      some (Sym.byteOf (Kraken.label! "free").toBitVec i)) (ret : BitVec 64) :
    Match (tEnv m0 m ret) tS m := by
  have hm := match_ofMachine (m := m) (regions := [frm tF m0, (reg m0 .rdi, 224), (gotAddr "free", 8)])
    (vars := fun _ ↦ 0) (ret := ret) (sregions := [56, 224, 8])
    (known := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) (labels := []) (bounds := [])
    (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨hr.trans frm8.symm, hb.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩
  apply hm.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free")
  intro i hi
  simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval] using hg i hi

omit V in
theorem match_l {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 tF.P) {c ret : BitVec 64}
    (h12 : m.regs.get64 .r12 = c + BitVec.ofInt 64 8) (h13 : m.regs.get64 .r13 = (Kraken.label! "free").toBitVec) :
    Match (lEnv m0 m c ret) lS m :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, h12, h13, trivial⟩ trivial trivial trivial

omit V in
theorem match_n {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 tF.P) : Match (nEnv m0 m) nS m :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial trivial trivial

section
variable {d : List Blk} {st : MachineState}

include P in
/-- The GOT slot of `free` at a state of the run. -/
theorem Inv.got (I : Inv rt S σ m0 mp d st) : ∀ i < 8, st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
    some (Sym.byteOf (Kraken.label! "free").toBitVec i) := fun i hi ↦
  (I.tail.get_got V P hi).trans (V.got0 i hi)

include P in
theorem Inv.match_t (I : Inv rt S σ m0 mp d st) (ret : BitVec 64) : Match (tEnv m0 st.data ret) tS st.data :=
  ProverX64V3Clmul.Shim.Drop.Trace.match_t I.tail.rsp I.rbx (I.got V P) ret

include P in
/-- A word of the trace at a state of the run: its entry value. -/
theorem Inv.tload (I : Inv rt S σ m0 mp d st) {o : Nat} (ho : o + 8 ≤ 224) (ret : BitVec 64) :
    (tEnv m0 st.data ret).load 1 o 8 = BitVec.ofNat 64 (wordOf m0.dmem (off (reg m0 .rdi) o) 8) := by
  have hW := V.tWithin ho (by decide)
  refine LibcWitness.load_of_wordAt ⟨?_, I.tail.wordOf_obj V P (tObj_mem m0) hW⟩
  exact (V.area_obj (I.tail.kept P) (tObj_mem m0) hW (by decide)).1.1

include P in
/-- A word of a block not given back at a state of the run: its entry value. -/
theorem Inv.lload (I : Inv rt S σ m0 mp d st) {b : Blk} (hb : b ∈ runAll m0.dmem (reg m0 .rdi)) (hbd : b ∉ d)
    {c : BitVec 64} (hc : Within c 24 b.1 b.2) {o : Nat} (ho : o + 8 ≤ 24) (ret : BitVec 64) :
    (lEnv m0 st.data c ret).load 1 o 8 = BitVec.ofNat 64 (wordOf m0.dmem (off c o) 8) := by
  have hb2 := (V.blk hb).2.2
  have hW : Within (c + BitVec.ofNat 64 o) 8 b.1 b.2 := by
    have h1 := within_add (hc.noWrap hb2) ho (by decide)
    unfold Within at h1 hc ⊢
    omega
  refine LibcWitness.load_of_wordAt ⟨?_, I.tail.wordOf_blk V P hb hbd hW⟩
  exact (V.area_blk (I.tail.kept P) hb hW (by decide)).1.1

end
end

/-! ## The chunks' loop, a row, the rows, the end -/

section
variable {C : TCode} (hC : Facts C) (hp : Placed C.code k) (hdk : DfKept) (hfree : FreeSpec rt Sf)
  (hSf : Sf ≤ S) (V : Pre tF rt S σ (tObj m0) (runAll m0.dmem (reg m0 .rdi)) m0) (P : Pushed tF rt S σ m0 mp)
  (hok : RowsOk m0.dmem (reg m0 .rdi))

omit [Host] in
/-- A register a block keeps (`Same`). -/
theorem kept_of_same [Kraken.Labels] {env : Env} {S0 S' : SState} {m m' : MachineData} {rs : List Reg64}
    (hm : Match env S0 m) (hm' : Match env S' m') (hs : Same rs S0 S') {r : Reg64} (hr : r ∈ rs) :
    m'.regs.get64 r = m.regs.get64 r :=
  reg_kept hm hm' (hs r hr).1 (hs r hr).2

/-- **In the chunks' loop** of row `j`, at chunk `i`: `Inv` with the first `i` chunks given back,
R12 eight bytes into chunk `i`'s `Vec`, R13 `free`, R14 the chunks' buffer, R15 the chunks left. -/
structure LoopInv (rt : Runtime) (S : Nat) (σ : RtState) (m0 mp : MachineData) (j i : Nat) (st : MachineState) :
    Prop extends Inv rt S σ m0 mp (runRows m0.dmem (reg m0 .rdi) j ++
      upTo (chunk m0.dmem (ra (reg m0 .rdi) j) (rsz j)) i) st where
  r12 : st.data.regs.get64 .r12 = off (cpOf m0.dmem (ra (reg m0 .rdi) j)) (24 * i) + BitVec.ofInt 64 8
  r13 : st.data.regs.get64 .r13 = (Kraken.label! "free").toBitVec
  r14 : st.data.regs.get64 .r14 = cpOf m0.dmem (ra (reg m0 .rdi) j)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (ncOf m0.dmem (ra (reg m0 .rdi) j) - i)
  il : i < ncOf m0.dmem (ra (reg m0 .rdi) j)

/-- The end of row `j`'s chunks' loop. -/
abbrev LoopDone (rt : Runtime) (S : Nat) (σ : RtState) (m0 mp : MachineData) (k j : Nat) (st : MachineState) :
    Prop :=
  st.pc = Host.addrOf (k + (rs j + 19)) ∧
    Inv rt S σ m0 mp (runRows m0.dmem (reg m0 .rdi) j ++
      upTo (chunk m0.dmem (ra (reg m0 .rdi) j) (rsz j)) (ncOf m0.dmem (ra (reg m0 .rdi) j))) st ∧
    st.data.regs.get64 .r14 = cpOf m0.dmem (ra (reg m0 .rdi) j)

include V in
/-- Row `j`'s chunks' `Vec`, when there are chunks: its block, in the drop's after the chunks'. -/
theorem _root_.ProverX64V3Clmul.Shim.Drop.Pre.outer {j : Nat} (hj : j < 6) (hok : RowsOk m0.dmem (reg m0 .rdi))
    (hpos : 0 < ncOf m0.dmem (ra (reg m0 .rdi) j)) :
    ownedBlock m0.dmem (ra (reg m0 .rdi) j) 24 =
        [(cpOf m0.dmem (ra (reg m0 .rdi) j), 24 * wordOf m0.dmem (ra (reg m0 .rdi) j) 8)] ∧
      (cpOf m0.dmem (ra (reg m0 .rdi) j), 24 * wordOf m0.dmem (ra (reg m0 .rdi) j) 8) ∈
        runAll m0.dmem (reg m0 .rdi) ∧
      ∀ i ≤ ncOf m0.dmem (ra (reg m0 .rdi) j),
        (cpOf m0.dmem (ra (reg m0 .rdi) j), 24 * wordOf m0.dmem (ra (reg m0 .rdi) j) 8) ∉
          runRows m0.dmem (reg m0 .rdi) j ++ upTo (chunk m0.dmem (ra (reg m0 .rdi) j) (rsz j)) i := by
  have hle := (hok j hj).1
  have hcap : wordOf m0.dmem (ra (reg m0 .rdi) j) 8 ≠ 0 := by
    unfold ncOf at hpos hle
    omega
  have hown := ownedBlock_ne (e := 24) hcap
  have hpfx := runRows_pfx (d := m0.dmem) (T := reg m0 .rdi) hj
  rw [rowRun, hown] at hpfx
  refine ⟨hown, hpfx.subset (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)), fun i hi ↦ ?_⟩
  obtain ⟨t, ht⟩ := upTo_prefix (chunk m0.dmem (ra (reg m0 .rdi) j) (rsz j)) hi
  refine notin_of_pfx (r := t ++ [_]) ?_ V.nodup (List.mem_append_right _ List.mem_cons_self)
  rw [List.append_assoc, ← List.append_assoc (upTo _ i), ht]
  exact hpfx

/-- A chunk's `Vec` within the chunks' buffer. -/
theorem _root_.ProverX64V3Clmul.Shim.Drop.Pre.chunk_within (V : Pre tF rt S σ (tObj m0) (runAll m0.dmem (reg m0 .rdi)) m0) {j i : Nat} (hj : j < 6)
    (hok : RowsOk m0.dmem (reg m0 .rdi)) (hi : i < ncOf m0.dmem (ra (reg m0 .rdi) j)) :
    Within (off (cpOf m0.dmem (ra (reg m0 .rdi) j)) (24 * i)) 24 (cpOf m0.dmem (ra (reg m0 .rdi) j))
      (24 * wordOf m0.dmem (ra (reg m0 .rdi) j) 8) := by
  obtain ⟨-, hob, -⟩ := V.outer hj hok (by omega)
  have hle := (hok j hj).1
  unfold ncOf at hi hle
  exact within_add (V.blk hob).2.2 (by omega) (by decide)

include hC hp hdk hfree hSf V P hok in
/-- **The chunks' loop of row `j`**, from chunk `i` on: every chunk's buffer given back. -/
theorem loop_spec {j : Nat} (hj : j < 6) : ∀ n i st, ncOf m0.dmem (ra (reg m0 .rdi) j) - i = n →
    LoopInv rt S σ m0 mp j i st → st.pc = Host.addrOf (k + (rs j + 13)) →
    Eventually (step1 Host.exe) (LoopDone rt S σ m0 mp k j) st := by
  obtain ⟨hlen, l9, l13, l19, -, -, -, htest, hcall, hjmp, hinc, -, -⟩ := hC.1 j hj
  have hlen' := hC.2.1
  have hnc := (hok j hj).2
  intro n
  induction n with
  | zero => intro i st hn L; have := L.il; omega
  | succ n ih =>
  intro i st hn L hpc
  have hil := L.il
  obtain ⟨-, hob, hobd⟩ := V.outer hj hok (by omega)
  have hc := V.chunk_within hj hok hil
  have hobd' : ((cpOf m0.dmem (ra (reg m0 .rdi) j)), 24 * wordOf m0.dmem (ra (reg m0 .rdi) j) 8) ∉ (runRows m0.dmem (reg m0 .rdi) j) ++ (upTo (chunk m0.dmem (ra (reg m0 .rdi) j) (rsz j))) i := hobd i (by omega)
  -- The move on (`+9`), from chunk `i` done.
  have inc : ∀ st5, Inv rt S σ m0 mp ((runRows m0.dmem (reg m0 .rdi) j) ++ (upTo (chunk m0.dmem (ra (reg m0 .rdi) j) (rsz j))) (i + 1)) st5 → st5.data.regs.get64 .r12 = (off (cpOf m0.dmem (ra (reg m0 .rdi) j)) (24 * i)) + BitVec.ofInt 64 8 →
      st5.data.regs.get64 .r13 = (Kraken.label! "free").toBitVec → st5.data.regs.get64 .r14 = (cpOf m0.dmem (ra (reg m0 .rdi) j)) →
      st5.data.regs.get64 .r15 = BitVec.ofNat 64 ((ncOf m0.dmem (ra (reg m0 .rdi) j)) - i) → st5.pc = Host.addrOf (k + (rs j + 9)) →
      Eventually (step1 Host.exe) (LoopDone rt S σ m0 mp k j) st5 := by
    intro st5 I5 h12 h13 h14 h15 hpc5
    obtain ⟨S', x, hx, rfl, hmem, hsame, h15', h12'⟩ := hinc
    have hm := match_n (m0 := m0) I5.tail.rsp
    refine I5.tail.test hdk (sl_in hp (by omega) (by decide)) hx (V.nEnv_wf (I5.tail.kept P)) hm rfl hmem
      (hsame .rsp (by simp)) hpc5 fun st6 B6 hm6 _ hpc6 ↦ ?_
    have kp : ∀ r ∈ [Reg64.rsp, .rbx, .rbp, .r13, .r14], st6.data.regs.get64 r = st5.data.regs.get64 r :=
      fun r hr ↦ kept_of_same hm hm6 hsame hr
    have I6 : Tail tF rt S σ (runAll m0.dmem (reg m0 .rdi)) m0 mp ((runRows m0.dmem (reg m0 .rdi) j) ++ (upTo (chunk m0.dmem (ra (reg m0 .rdi) j) (rsz j))) (i + 1)) st6 →
        Inv rt S σ m0 mp ((runRows m0.dmem (reg m0 .rdi) j) ++ (upTo (chunk m0.dmem (ra (reg m0 .rdi) j) (rsz j))) (i + 1)) st6 := fun B ↦
      ⟨B, (kp .rbx (by simp)).trans I5.rbx, (kp .rbp (by simp)).trans I5.rbp⟩
    have hcond : (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0)).eval (nEnv m0 st5.data) =
        decide (i + 1 = (ncOf m0.dmem (ra (reg m0 .rdi) j))) := by
      simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h15]
      rw [show (ncOf m0.dmem (ra (reg m0 .rdi) j)) - i = ((ncOf m0.dmem (ra (reg m0 .rdi) j)) - (i + 1)) + 1 by omega, BitVec.ofNat_add]
      simp only [BitVec.add_sub_cancel]
      by_cases h : i + 1 = (ncOf m0.dmem (ra (reg m0 .rdi) j))
      · simp [h]
      · have : BitVec.ofNat 64 ((ncOf m0.dmem (ra (reg m0 .rdi) j)) - (i + 1)) ≠ 0#64 := fun e ↦ by
          have := congrArg BitVec.toNat e
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega)] at this
          omega
        simp [h, this]
    rw [hcond] at hpc6
    by_cases hend : i + 1 = (ncOf m0.dmem (ra (reg m0 .rdi) j))
    · simp only [hend, decide_true, ↓reduceIte] at hpc6
      refine .done _ ⟨by rw [hpc6]; exact hp.label l19, ?_, (kp .r14 (by simp)).trans h14⟩
      rw [← hend]
      exact I6 B6
    · simp only [hend, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc6
      refine ih (i + 1) st6 (by omega)
        { toInv := I6 B6
          r12 := by
            rw [hm6.regs .r12 _ h12']
            simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h12]
            show BitVec.ofNat 64 24 + ((cpOf m0.dmem (ra (reg m0 .rdi) j)) + BitVec.ofNat 64 (24 * i) + BitVec.ofInt 64 8) =
              (cpOf m0.dmem (ra (reg m0 .rdi) j)) + BitVec.ofNat 64 (24 * (i + 1)) + BitVec.ofInt 64 8
            rw [show 24 * (i + 1) = 24 * i + 24 by omega, BitVec.ofNat_add]
            generalize BitVec.ofNat 64 (24 * i) = y
            generalize BitVec.ofInt 64 8 = z
            generalize BitVec.ofNat 64 24 = w
            bv_omega
          r13 := (kp .r13 (by simp)).trans h13
          r14 := (kp .r14 (by simp)).trans h14
          r15 := by
            rw [hm6.regs .r15 _ h15']
            simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h15]
            rw [show (ncOf m0.dmem (ra (reg m0 .rdi) j)) - i = ((ncOf m0.dmem (ra (reg m0 .rdi) j)) - (i + 1)) + 1 by omega, BitVec.ofNat_add]
            simp
          il := by omega } (addr_eq hpc6 (by rw [sl_len (by omega)]; omega))
  -- Chunk `i`'s capacity's test (`+13`).
  obtain ⟨S', x, hx, rfl, hmem, hsame⟩ := htest
  have hm := match_l (m0 := m0) (ret := 0) L.tail.rsp L.r12 L.r13
  have hcap0 := L.lload V P hob hobd' hc (o := 0) (by decide) 0
  rw [show off (off (cpOf m0.dmem (ra (reg m0 .rdi) j)) (24 * i)) 0 = (off (cpOf m0.dmem (ra (reg m0 .rdi) j)) (24 * i)) from BitVec.add_zero (off (cpOf m0.dmem (ra (reg m0 .rdi) j)) (24 * i))] at hcap0
  refine L.tail.test hdk (sl_in hp (by omega) (by decide)) hx (V.lEnv_wf (L.tail.kept P) hob hc 0) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 B1 hm1 hd1 hpc1 ↦ ?_
  have kp : ∀ r ∈ lRegs, st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ kept_of_same hm hm1 hsame hr
  have I1 : Inv rt S σ m0 mp ((runRows m0.dmem (reg m0 .rdi) j) ++ (upTo (chunk m0.dmem (ra (reg m0 .rdi) j) (rsz j))) i) st1 :=
    ⟨B1, (kp .rbx (by simp)).trans L.rbx, (kp .rbp (by simp)).trans L.rbp⟩
  rw [cz_eval hcap0 (LibcWitness.wordOf_lt _ _)] at hpc1
  have hch : (upTo (chunk m0.dmem (ra (reg m0 .rdi) j) (rsz j))) (i + 1) = (upTo (chunk m0.dmem (ra (reg m0 .rdi) j) (rsz j))) i ++ chunk m0.dmem (ra (reg m0 .rdi) j) (rsz j) i := upTo_succ _ i
  by_cases hz : wordOf m0.dmem (off (cpOf m0.dmem (ra (reg m0 .rdi) j)) (24 * i)) 8 = 0
  · -- No buffer: on to the move.
    simp only [hz, decide_true, ↓reduceIte] at hpc1
    have hch' : (upTo (chunk m0.dmem (ra (reg m0 .rdi) j) (rsz j))) (i + 1) = (upTo (chunk m0.dmem (ra (reg m0 .rdi) j) (rsz j))) i := by rw [hch, chunk, ownedBlock_zero hz, List.append_nil]
    exact inc st1 (by rw [hch']; exact I1) ((kp .r12 (by simp)).trans L.r12) ((kp .r13 (by simp)).trans L.r13)
      ((kp .r14 (by simp)).trans L.r14) ((kp .r15 (by simp)).trans L.r15) (by rw [hpc1]; exact hp.label l9)
  · -- The buffer given back (`+16`), then the jump (`+18`) to the move.
    simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [sl_len (by omega)] at hpc1
    let b : Blk := (BitVec.ofNat 64 (wordOf m0.dmem (off (off (cpOf m0.dmem (ra (reg m0 .rdi) j)) (24 * i)) 8) 8), rsz j * wordOf m0.dmem (off (cpOf m0.dmem (ra (reg m0 .rdi) j)) (24 * i)) 8)
    have hcb : chunk m0.dmem (ra (reg m0 .rdi) j) (rsz j) i = [b] := ownedBlock_ne hz
    obtain ⟨t, ht⟩ := upTo_prefix (chunk m0.dmem (ra (reg m0 .rdi) j) (rsz j)) (show i + 1 ≤ (ncOf m0.dmem (ra (reg m0 .rdi) j)) by omega)
    have hpb : (runRows m0.dmem (reg m0 .rdi) j) ++ (upTo (chunk m0.dmem (ra (reg m0 .rdi) j) (rsz j))) i ++ b :: (t ++ [((cpOf m0.dmem (ra (reg m0 .rdi) j)), 24 * wordOf m0.dmem (ra (reg m0 .rdi) j) 8)]) <+: runAll m0.dmem (reg m0 .rdi) := by
      have := runRows_pfx (d := m0.dmem) (T := (reg m0 .rdi)) hj
      rw [rowRun, (V.outer hj hok (by omega)).1, ← ht, hch, hcb] at this
      simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using this
    obtain ⟨S'', x', hx', rfl, hmem', hrsp', hkeep', hrdi'⟩ := hcall
    have hm1' := match_l (m0 := m0) (ret := (Host.addrOf (k + (rs j + 16) + (sl C.code (rs j + 16) 2).length)).toBitVec)
      B1.rsp ((kp .r12 (by simp)).trans L.r12) ((kp .r13 (by simp)).trans L.r13)
    have hdv : (Sym.load 1 8 8).eval (lEnv m0 st1.data (off (cpOf m0.dmem (ra (reg m0 .rdi) j)) (24 * i))
        (Host.addrOf (k + (rs j + 16) + (sl C.code (rs j + 16) 2).length)).toBitVec) = b.1 :=
      I1.lload V P hob hobd' hc (o := 8) (by decide) _
    refine B1.call V P hdk hSf hfree (sl_in hp (by omega) (by decide)) hx' (V.lEnv_wf (B1.kept P) hob hc _) rfl
      hm1' rfl rfl hmem' hrsp' hkeep' hrdi' hdv (addr_eq hpc1 (by omega)) hpb fun st3 B3 hpc3 hsv3 _ ↦ ?_
    have kc : ∀ r, calleeSaved r = true → st3.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦
      (hsv3.1 r hr).trans (kp r (by cases r <;> simp_all [calleeSaved, lRegs]))
    obtain ⟨S3, x3, hx3, rfl, hmem3, hsame3⟩ := hjmp
    have hm3 := match_n (m0 := m0) B3.rsp
    refine B3.jump hdk (sl_in hp (by omega) (by decide)) hx3 (V.nEnv_wf (B3.kept P)) hm3 rfl hmem3
      (hsame3 .rsp (by simp)) (addr_eq hpc3 (by rw [sl_len (by omega)]; omega)) fun st4 B4 hm4 _ hpc4 ↦ ?_
    have k4 : ∀ r, calleeSaved r = true → st4.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦
      (kept_of_same hm3 hm4 hsame3 (by cases r <;> simp_all [calleeSaved, lRegs])).trans (kc r hr)
    refine inc st4 ⟨by rw [hch, hcb, ← List.append_assoc]; exact B4, (k4 .rbx rfl).trans L.rbx, (k4 .rbp rfl).trans L.rbp⟩
      ((k4 .r12 rfl).trans L.r12) ((k4 .r13 rfl).trans L.r13) ((k4 .r14 rfl).trans L.r14) ((k4 .r15 rfl).trans L.r15)
      (by rw [hpc4]; exact hp.label l9)

include hC hp hdk hfree hSf V P in
/-- **The end of row `j`** (`+19`): its chunks' `Vec`'s buffer given back, on to the next row. -/
theorem outer_spec {j : Nat} (hj : j < 6) (st : MachineState) (hst : LoopDone rt S σ m0 mp k j st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + (rs j + 24)) ∧
      Inv rt S σ m0 mp (runRows m0.dmem (reg m0 .rdi) (j + 1)) st') st := by
  obtain ⟨hlen, -, -, -, l24, -, -, -, -, -, -, hotest, hocall⟩ := hC.1 j hj
  obtain ⟨hpc, I, h14⟩ := hst
  have hrow : runRows m0.dmem (reg m0 .rdi) (j + 1) = runRows m0.dmem (reg m0 .rdi) j ++ rowRun m0.dmem (ra (reg m0 .rdi) j) (rsz j) := upTo_succ _ j
  obtain ⟨S', x, hx, rfl, hmem, hsame⟩ := hotest
  have hm := I.match_t V P 0
  have hcap : (tEnv m0 st.data 0).load 1 (ro j) 8 = BitVec.ofNat 64 (wordOf m0.dmem (ra (reg m0 .rdi) j) 8) :=
    I.tload V P (o := ro j) (by unfold ro; omega) 0
  refine I.tail.test hdk (sl_in hp (by omega) (by decide)) hx (V.tEnv_wf (I.tail.kept P) 0) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rsp, .rbx, .rbp, .r14], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ kept_of_same hm hm1 hsame hr
  rw [cz_eval hcap (LibcWitness.wordOf_lt _ _)] at hpc1
  by_cases hz : wordOf m0.dmem (ra (reg m0 .rdi) j) 8 = 0
  · simp only [hz, decide_true, ↓reduceIte] at hpc1
    refine .done _ ⟨by rw [hpc1]; exact hp.label l24, ?_, (kp .rbx (by simp)).trans I.rbx,
      (kp .rbp (by simp)).trans I.rbp⟩
    rw [hrow, rowRun, ownedBlock_zero hz, List.append_nil]
    exact B1
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [sl_len (by omega)] at hpc1
    let ob : Blk := (cpOf m0.dmem (ra (reg m0 .rdi) j), 24 * wordOf m0.dmem (ra (reg m0 .rdi) j) 8)
    have hown : ownedBlock m0.dmem (ra (reg m0 .rdi) j) 24 = [ob] := ownedBlock_ne hz
    have I1 : Inv rt S σ m0 mp _ st1 := ⟨B1, (kp .rbx (by simp)).trans I.rbx, (kp .rbp (by simp)).trans I.rbp⟩
    have hpb : runRows m0.dmem (reg m0 .rdi) j ++ upTo (chunk m0.dmem (ra (reg m0 .rdi) j) (rsz j)) (ncOf m0.dmem (ra (reg m0 .rdi) j)) ++ ob :: [] <+:
        runAll m0.dmem (reg m0 .rdi) := by
      have := runRows_pfx (d := m0.dmem) (T := (reg m0 .rdi)) hj
      rwa [rowRun, hown, ← List.append_assoc] at this
    obtain ⟨S'', x', hx', rfl, hmem', hrsp', hkeep', hrdi'⟩ := hocall
    refine B1.call V P hdk hSf hfree (sl_in hp (by omega) (by decide)) hx' (V.tEnv_wf (B1.kept P) _) rfl
      (I1.match_t V P _) rfl rfl hmem' hrsp' hkeep' hrdi'
      (by show st1.data.regs.get64 .r14 = ob.1; exact (kp .r14 (by simp)).trans h14) (addr_eq hpc1 (by omega)) hpb
      fun st3 B3 hpc3 hsv3 _ ↦ .done _ ⟨?_, ?_, (hsv3.1 .rbx rfl).trans I1.rbx, (hsv3.1 .rbp rfl).trans I1.rbp⟩
    · exact addr_eq hpc3 (by rw [sl_len (by omega)]; omega)
    · rw [hrow, rowRun, hown, ← List.append_assoc]
      exact B3

include hC hp hdk hfree hSf V P hok in
/-- **Row `j`**, from its head's branch: its chunks' and their `Vec`'s buffers given back. -/
theorem row_spec {j : Nat} (hj : j < 6) (st : MachineState)
    (I : Inv rt S σ m0 mp (runRows m0.dmem (reg m0 .rdi) j) st)
    (h14 : st.data.regs.get64 .r14 = cpOf m0.dmem (ra (reg m0 .rdi) j))
    (h15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (ncOf m0.dmem (ra (reg m0 .rdi) j)))
    (hpc : st.pc = if ncOf m0.dmem (ra (reg m0 .rdi) j) = 0 then Host.addrOf (k + (rs j + 19))
      else Host.addrOf (k + (rs j + 5))) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + (rs j + 24)) ∧
      Inv rt S σ m0 mp (runRows m0.dmem (reg m0 .rdi) (j + 1)) st') st := by
  obtain ⟨hlen, -, l13, -, -, -, hsetup, -, -, -, -, -, -⟩ := hC.1 j hj
  by_cases hz : ncOf m0.dmem (ra (reg m0 .rdi) j) = 0
  · simp only [hz, ↓reduceIte] at hpc
    refine outer_spec hC hp hdk hfree hSf V P hj st ⟨hpc, ?_, h14⟩
    rw [hz, upTo_zero, List.append_nil]
    exact I
  · simp only [hz, ↓reduceIte] at hpc
    obtain ⟨S', x, hx, rfl, hmem, hsame, h12', h13'⟩ := hsetup
    have hm := I.match_t V P 0
    refine I.tail.jump hdk (sl_in hp (by omega) (by decide)) hx (V.tEnv_wf (I.tail.kept P) 0) hm rfl hmem
      (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
    have kp : ∀ r ∈ [Reg64.rsp, .rbx, .rbp, .r14, .r15], st1.data.regs.get64 r = st.data.regs.get64 r :=
      fun r hr ↦ kept_of_same hm hm1 hsame hr
    refine Eventually.bind (loop_spec hC hp hdk hfree hSf V P hok hj _ 0 st1 rfl
      { toInv := ⟨by rw [upTo_zero, List.append_nil]; exact B1, (kp .rbx (by simp)).trans I.rbx,
          (kp .rbp (by simp)).trans I.rbp⟩
        r12 := by
          rw [hm1.regs .r12 _ h12']
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h14]
          show cpOf m0.dmem (ra (reg m0 .rdi) j) + BitVec.ofNat 64 8 =
            cpOf m0.dmem (ra (reg m0 .rdi) j) + BitVec.ofNat 64 (24 * 0) + BitVec.ofInt 64 8
          rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 by decide, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl,
            BitVec.add_zero]
        r13 := by rw [hm1.regs .r13 _ h13']; rfl
        r14 := (kp .r14 (by simp)).trans h14
        r15 := (kp .r15 (by simp)).trans h15
        il := Nat.pos_of_ne_zero hz } (by rw [hpc1]; exact hp.label l13))
      fun st2 h2 ↦ outer_spec hC hp hdk hfree hSf V P hj st2 h2

include hC hp hdk hfree hSf V P hok in
/-- **Rows `j` to `5`**, from row `j`'s head (`0 < j`). -/
theorem rows_spec : ∀ n j st, 6 - j = n → 0 < j → j ≤ 6 →
    Inv rt S σ m0 mp (runRows m0.dmem (reg m0 .rdi) j) st → st.pc = Host.addrOf (k + rs j) →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + rs 6) ∧
      Inv rt S σ m0 mp (runRows m0.dmem (reg m0 .rdi) 6) st') st := by
  intro n
  induction n with
  | zero =>
    intro j st hn _ hj6 I hpc
    have : j = 6 := by omega
    subst this
    exact .done _ ⟨hpc, I⟩
  | succ n ih =>
  intro j st hn hj0 hj6 I hpc
  have hj : j < 6 := by omega
  obtain ⟨hlen, -, -, l19, -, hhead, -, -, -, -, -, -, -⟩ := hC.1 j hj
  obtain ⟨S', x, hx, rfl, hmem, hsame, h14', h15'⟩ := hhead hj0
  have hm := I.match_t V P 0
  have e8 : (tEnv m0 st.data 0).load 1 (ro j + 8) 8 = cpOf m0.dmem (ra (reg m0 .rdi) j) := by
    rw [I.tload V P (o := ro j + 8) (by unfold ro; omega) 0, cpOf, ra, off, off, add_add_ofNat]
  have e16 : (tEnv m0 st.data 0).load 1 (ro j + 16) 8 = BitVec.ofNat 64 (ncOf m0.dmem (ra (reg m0 .rdi) j)) := by
    rw [I.tload V P (o := ro j + 16) (by unfold ro; omega) 0, ncOf, ra, off, off, add_add_ofNat]
  refine I.tail.test hdk (sl_in hp (by omega) (by decide)) hx (V.tEnv_wf (I.tail.kept P) 0) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rsp, .rbx, .rbp], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ kept_of_same hm hm1 hsame hr
  rw [tz_eval e16 (hok j hj).2, sl_len (by omega)] at hpc1
  refine Eventually.bind (row_spec hC hp hdk hfree hSf V P hok hj st1
    ⟨B1, (kp .rbx (by simp)).trans I.rbx, (kp .rbp (by simp)).trans I.rbp⟩
    (by rw [hm1.regs .r14 _ h14']; exact e8) (by rw [hm1.regs .r15 _ h15']; exact e16) ?_)
    fun st2 ⟨hpc2, I2⟩ ↦ ih (j + 1) st2 (by omega) (by omega) (by omega) I2
      (addr_eq hpc2 (by simp only [rs]; omega))
  rw [hpc1]
  by_cases hz : ncOf m0.dmem (ra (reg m0 .rdi) j) = 0
  · simp only [hz, decide_true, ↓reduceIte]
    exact hp.label l19
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc]

include hC hp hdk hfree hSf V P in
/-- **The end** (`150`): the bytecode counts' buffer given back by a tail call of `free`, or the
return. -/
theorem end_spec (st : MachineState) (I : Inv rt S σ m0 mp (runRows m0.dmem (reg m0 .rdi) 6) st)
    (hpc : st.pc = Host.addrOf (k + rs 6)) :
    Eventually (step1 Host.exe) (Done tF rt S σ (runAll m0.dmem (reg m0 .rdi)) m0) st := by
  obtain ⟨hlen, -, l160, -, htest, hcall, hret⟩ := hC.2
  obtain ⟨S', x, hx, rfl, hmem, hsame⟩ := htest
  have hm := I.match_t V P 0
  refine I.tail.test hdk (sl_in hp (by omega) (by decide)) hx (V.tEnv_wf (I.tail.kept P) 0) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rsp, .rbx, .rbp], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ kept_of_same hm hm1 hsame hr
  have I1 : Inv rt S σ m0 mp _ st1 := ⟨B1, (kp .rbx (by simp)).trans I.rbx, (kp .rbp (by simp)).trans I.rbp⟩
  have hcov : ∀ {Sx : SState}, Sx.reg .rbp = some (.reg .rbp) → Cover tF m0 st1 Sx := by
    intro Sx hbp
    show ∀ r, calleeSaved r = true → _
    intro r hr
    cases r <;> first
      | exact absurd hr (by decide)
      | exact .inr ⟨I1.rbp, hbp⟩
      | exact .inl ⟨8, List.mem_cons_self⟩
      | exact .inl ⟨16, List.mem_cons_of_mem _ List.mem_cons_self⟩
      | exact .inl ⟨24, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      | exact .inl ⟨32, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
      | exact .inl ⟨40, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
  rw [cz_eval (I.tload V P (o := 192) (by decide) 0) (LibcWitness.wordOf_lt _ _)] at hpc1
  by_cases hz : wordOf m0.dmem (off (reg m0 .rdi) 192) 8 = 0
  · simp only [hz, decide_true, ↓reduceIte] at hpc1
    have hall : runRows m0.dmem (reg m0 .rdi) 6 = runAll m0.dmem (reg m0 .rdi) := by rw [runAll, ownedBlock_zero hz, List.append_nil]
    have B1' := B1
    rw [hall] at B1'
    obtain ⟨SR, xR, hxR, rfl, hmemR, hrspR, hsvR, hbpR⟩ := hret
    exact ret_done V P hdk B1' (rest := [((reg m0 .rdi), 224), (gotAddr "free", 8)]) (sl_in hp (by omega) (by decide)) hxR
      (V.tEnv_wf (B1.kept P) 0) (I1.match_t V P 0) hmemR hrspR hsvR (hcov hbpR) (by rw [hpc1]; exact hp.label l160)
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [sl_len (by omega)] at hpc1
    obtain ⟨SC, xC, hxC, rfl, hmemC, hrspC, hsvC, hbpC, hrdiC⟩ := hcall
    have hall : runRows m0.dmem (reg m0 .rdi) 6 ++ [(BitVec.ofNat 64 (wordOf m0.dmem (off (off (reg m0 .rdi) 192) 8) 8),
        4 * wordOf m0.dmem (off (reg m0 .rdi) 192) 8)] = runAll m0.dmem (reg m0 .rdi) := by rw [runAll, ownedBlock_ne hz]
    refine free_done V P hdk hSf hfree hall B1 (rest := [((reg m0 .rdi), 224), (gotAddr "free", 8)])
      (sl_in hp (by omega) (by decide)) hxC (V.tEnv_wf (B1.kept P) 0) (I1.match_t V P 0) hmemC hrspC hsvC
      (hcov hbpC) hrdiC ?_ hpc1
    show (tEnv m0 st1.data 0).load 1 200 8 = _
    rw [I1.tload V P (by decide) 0, off, off, add_add_ofNat]

end

/-! ## The contract -/

section
variable {C : TCode}

/-- The drop's precondition from `DropTracePre`, its stack `S - 48` for `free`. -/
theorem pre_of {S : Nat} (hS : 48 ≤ S) (h : DropTracePre rt S σ m0) :
    Pre tF rt (S - 48) σ (tObj m0) (runAll m0.dmem (reg m0 .rdi)) m0 := by
  obtain ⟨hrt, hdf, -, hmap, ⟨hreg, hpw⟩, hbl⟩ := h
  have eS : S - 48 + tF.P + 8 = S := by show S - 48 + 40 + 8 = S; omega
  have hperm := runAll_perm m0.dmem (reg m0 .rdi)
  have hst : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
    have h1 := hrt.1.1
    have h2 := hrt.1.2.1
    unfold NoWrap
    rw [toNat_sub_of_le h1]
    omega
  have offByte : ∀ {a : BitVec 64} {n : Nat}, OffStack m0 S a n → ∀ i < n,
      ¬ scratchRet m0 (S - 48 + tF.P + 8) (a + BitVec.ofNat 64 i) := fun ho i hi ↦ by
    rw [eS]
    exact Apart.not_inRange ho.2 ho.1 hst hi
  obtain ⟨hTo, hTown, hTg⟩ := hreg _ List.mem_cons_self
  have hpw' := List.pairwise_cons.mp hpw
  refine
    { ok := ⟨by decide, by decide⟩
      pre := by rw [eS]; exact hrt
      df := hdf
      obj := fun o ho ↦ ?_
      objsApart := List.pairwise_singleton _ _
      live := fun b hb ↦ (hbl b (hperm.subset hb)).1
      nodup := hperm.nodup_iff.mpr (hpw'.2.imp_of_mem fun {b b'} hb _ hap e ↦ by
        subst e
        have := pos_of_mem_traceBlocks hb
        unfold Apart at hap
        omega)
      blocks := fun b hb i hi ↦ ⟨offByte (hreg b (List.mem_cons_of_mem _ (hperm.subset hb))).1 i hi,
        fun o ho ↦ by
          rw [List.mem_singleton] at ho
          subst ho
          exact Apart.not_inRange (apart_symm (hpw'.1 b (hperm.subset hb)))
            (hreg b (List.mem_cons_of_mem _ (hperm.subset hb))).1.1 hTo.1 hi⟩ }
  rw [List.mem_singleton] at ho
  subst ho
  exact ⟨hmap, hTo.1, fun i hi ↦ ⟨hTown i hi, offByte hTo i hi⟩, hTg⟩

/-- `DropTracePost` from the run's `Post`. -/
theorem post_of {S : Nat} (hS : 48 ≤ S) {m' : MachineData}
    (h : Post tF rt (S - 48) σ (runAll m0.dmem (reg m0 .rdi)) m0 m') : DropTracePost rt S σ m0 m' := by
  obtain ⟨σ', hpost, hl, hdf⟩ := h
  have eS : S - 48 + tF.P + 8 = S := by show S - 48 + 40 + 8 = S; omega
  have hperm := runAll_perm m0.dmem (reg m0 .rdi)
  have hG : InBlocks (runAll m0.dmem (reg m0 .rdi)) = InRegions (traceBlocks m0.dmem (reg m0 .rdi)) :=
    funext fun p ↦ propext ⟨fun ⟨b, hb, h⟩ ↦ ⟨b, hperm.subset hb, h⟩, fun ⟨b, hb, h⟩ ↦ ⟨b, hperm.symm.subset hb, h⟩⟩
  refine ⟨σ', ?_, ?_, hdf⟩
  · rw [← hG, ← eS]
    exact hpost
  · rw [hl]
    exact foldl_erase_perm hperm _

/-- **`drop_glue::<Trace>` meets its contract**, for a `TCode` whose blocks run as `Facts` says,
placed at `k`, using `free`'s contract with `Sf ≤ S - 48` bytes of stack. -/
theorem drop_spec (hC : Facts C) (hp : Placed C.code k) (hdk : DfKept) (hfree : FreeSpec rt Sf)
    (hS : Sf + 48 ≤ S) (σ : RtState) :
    Spec (Kraken.label! C.entry) (DropTracePre rt S σ) (DropTracePost rt S σ) := by
  intro m0 hpre
  have V := pre_of (by omega) hpre
  obtain ⟨-, -, ⟨tr, bc, n, hTr⟩, -⟩ := hpre
  have hok := rowsOk_of hTr
  have hSf : Sf ≤ S - 48 := by omega
  obtain ⟨hlen, l0, -, hent, -, -, -⟩ := hC.2
  obtain ⟨-, -, -, l19, -, -, -, -, -, -, -, -, -⟩ := hC.1 0 (by decide)
  rw [hp.label l0]
  refine Eventually.bind (?_ : Eventually (step1 Host.exe) (Done tF rt (S - 48) σ (runAll m0.dmem (reg m0 .rdi)) m0)
    ⟨m0, Host.addrOf (k + 0)⟩) fun st h ↦ by
      obtain ⟨hpc, hrsp, hpost⟩ := h
      exact .done _ ⟨hpc, hrsp, post_of (by omega) hpost⟩
  -- The prologue (`0` to `11`): the pushes, the trace in RBX, row `0`'s head.
  obtain ⟨S1, x, hx, rfl, hfind, hwr, hrsp1, hrbx1, hrbp1, h14', h15'⟩ := hent
  let env0 : Env := Env.ofMachine m0 [frm tF m0, ((reg m0 .rdi), 224)] (fun _ ↦ 0) 0
  have hW8 := V.area_obj (st := ⟨m0, 0⟩) (fun _ h ↦ h) (tObj_mem m0) (V.tWithin (o := 8) (n := 8) (by decide) (by decide)) (by decide)
  have hW16 := V.area_obj (st := ⟨m0, 0⟩) (fun _ h ↦ h) (tObj_mem m0) (V.tWithin (o := 16) (n := 8) (by decide) (by decide))
    (by decide)
  have hT224 : Within (reg m0 .rdi) 224 (reg m0 .rdi) 224 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hTa := V.area_obj (st := ⟨m0, 0⟩) (fun _ h ↦ h) (tObj_mem m0) hT224 (by decide)
  have hwf : env0.WF := wf_of_list (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨V.frm_mapped (st := ⟨m0, 0⟩) (fun _ h ↦ h), V.frm_noWrap⟩
      · exact hTa.1)
    (.cons (fun e he ↦ by rw [List.mem_singleton] at he; subst he; exact hTa.2)
      (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  have hm0 : Match env0 eS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨((frame_rsp (m := m0) (rest := [((reg m0 .rdi), 224)]) (tF.P + 8) 0).trans (BitVec.add_zero _)).symm,
        (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have e8 : env0.load 1 8 8 = cpOf m0.dmem (ra (reg m0 .rdi) 0) := by
    rw [ra_zero]
    exact LibcWitness.load_of_wordAt ⟨hW8.1.1, rfl⟩
  have e16 : env0.load 1 16 8 = BitVec.ofNat 64 (ncOf m0.dmem (ra (reg m0 .rdi) 0)) := by
    rw [ra_zero]
    exact LibcWitness.load_of_wordAt ⟨hW16.1.1, rfl⟩
  refine df_then hdk (exec_then (R := fun st ↦ Match env0 S1 st.data ∧
      PcOk env0 (.cond (tz 16) (C.lbl 5)) (Host.addrOf (k + 0 + (sl C.code 0 11).length)) st)
    (sl_in hp (by omega) (by decide)) hx hwf (fun _ h ↦ by cases h) hm0 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have P := V.pushed hwf hm1 hfind hwr hrsp1
  have I0 : Inv rt (S - 48) σ m0 st1.data (runRows m0.dmem (reg m0 .rdi) 0) st1 :=
    ⟨⟨P.rsp, hdf1.trans V.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.nil_prefix⟩,
      by rw [hm1.regs .rbx _ hrbx1]; exact BitVec.add_zero _, by rw [hm1.regs .rbp _ hrbp1]; rfl⟩
  simp only [PcOk] at hpc1
  rw [tz_eval e16 (hok 0 (by decide)).2, sl_len (by omega)] at hpc1
  refine Eventually.bind (row_spec hC hp hdk hfree hSf V P hok (j := 0) (by decide) st1 I0
    (by rw [hm1.regs .r14 _ h14']; exact e8) (by rw [hm1.regs .r15 _ h15']; exact e16) ?_)
    fun st2 ⟨hpc2, I2⟩ ↦ Eventually.bind (rows_spec hC hp hdk hfree hSf V P hok _ 1 st2 rfl (by decide)
      (by decide) I2 hpc2) fun st3 ⟨hpc3, I3⟩ ↦ end_spec hC hp hdk hfree hSf V P st3 I3 hpc3
  rw [hpc1]
  by_cases hz : ncOf m0.dmem (ra (reg m0 .rdi) 0) = 0
  · simp only [hz, decide_true, ↓reduceIte]
    exact hp.label l19
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact congrArg Host.addrOf (by simp only [rs])

end

end

/-! ## The two instances -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat}

theorem specOrStop_of {entry : Int64} {Pr : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : Spec entry Pr Q) : SpecOrStop entry Pr Q :=
  fun m hm ↦ Eventually.bind (h m hm) fun _ hs ↦ .done _ (.inl hs)

/-- **`drop_glue::<Trace>` meets `DropTraceSpec`**, placed at `k` as `Execute.TraceTraceTrace`. -/
theorem dropTrace_spec (hp : Placed ProverX64V3Clmul.Execute.TraceTraceTrace.code k) (hdk : DfKept)
    (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : DropTraceSpec rt S :=
  fun σ ↦ specOrStop_of (drop_spec (C := code1) facts1 hp hdk hfree hS σ)

/-- **`drop_glue::<Trace>`'s second copy**, `Execute.TraceTraceTrace2`, meets the same contract at its
entry. -/
theorem dropTrace2_spec (hp : Placed ProverX64V3Clmul.Execute.TraceTraceTrace2.code k) (hdk : DfKept)
    (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) (σ : RtState) :
    SpecOrStop (Kraken.label! ProverX64V3Clmul.Execute.TraceTraceTrace2.entryLabel) (DropTracePre rt S σ)
      (DropTracePost rt S σ) :=
  specOrStop_of (drop_spec (C := code2) facts2 hp hdk hfree hS σ)

end

#guard_axioms dropTrace_spec
#guard_axioms dropTrace2_spec

end ProverX64V3Clmul.Shim.Drop.Trace
