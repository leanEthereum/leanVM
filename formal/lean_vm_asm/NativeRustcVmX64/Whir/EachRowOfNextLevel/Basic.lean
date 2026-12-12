module

public import NativeRustcVmX64.Whir.EachRowOfNextLevel.Exec
public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Frame
public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Model
public import NativeRustcVmX64.Whir.RowsMove
public import NativeRustcVmX64.Code.Vm.EachRowOfNextLevel.Names

/-!
# `each_row` with `next_level`'s closure: frame, invariant, exits (x86-64)

The 2496 bytes below the entry's RSP (`fb`, region 0's base; the body's `X(%rsp)` is region 0's
`X + 8`): `[16]`, `[24]` the query weights' address and count, `[32]` the batched value's address,
`[40]` the queries' end, `[48]` the table's address (1440), `[56]`, `[64]` the high part's count
and address, `[72]` `μ`'s address, `[80]` the index, `[88]` the rounds' address, `[96]` the
`Rows`' address (`Low`); in an iteration `[104]`, `[112]` the folded row, `[120]` the next query's
number; `novel_eval`'s result at 128, the table's `Option` and then the lanes from 152, the
`What`s at 1176, the table's count at 1432 and its pairs from 1440 (`Low`), the leaf from 1936,
the pushes from 2448 (`slots`), the return address at 2496, the stack arguments at 2504, 2512.
Memory changes in the stack and the batched value at `bOf` (`FR`).

A query's row is its leaf (`Rows::leaf`): the code stops at the first query without one, and
otherwise sums the rows' terms over the leaves `leafWords` (each query's leaf). The loop's
invariant at `NativeRustcVmX64.Vm.EachRowOfNextLevel.label_3` (`Inv j`): the queries before `j` have
leaves, the batched value the partial sum of `j` rows, R14 query `j`'s address, RBX `j`. The exits
(`exit_at`) return the leaves' `isSome` in AL; `exit_13` all leaves found, `exit_14` none for a
query.
-/

namespace NativeRustcVmX64.Whir.EachRowOfNextLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVmX64.Vm.EachRowOfNextLevel
open NativeRustcVm (WordAt WordsAt EWAt EWsAt BufWordsAt Region)
open NativeRustcVm.Transcript (off rowsBytes queryCap maxLeafWords)

@[expose] public section

/-- The pushed registers' slots. -/
def slots : List (Nat × Reg64) :=
  [(2448, .rbx), (2456, .r12), (2464, .r13), (2472, .r14), (2480, .r15), (2488, .rbp)]

/-- The frame's base. -/
abbrev fb (m0 : MachineData) : BitVec 64 := stackBelow m0 2496

/-- The batched value's address. -/
abbrev bOf (m0 : MachineData) : BitVec 64 := nextEnv m0 3

/-- Between the prologue and the epilogue, RSP at offset `o`. -/
abbrev FR (m0 : MachineData) (o : Nat) (m : MachineData) : Prop :=
  EachRow.Fr m0 2496 eachRowNextStack slots (InRange (bOf m0) 16) o m

/-- The queries. -/
abbrev qsOf (m0 : MachineData) : Array UInt64 := (eachRowArgs m0).1

/-- The high part. -/
abbrev highOf (m0 : MachineData) : Array EW := slice m0 (nextEnv m0 1) (nextEnv m0 2)

/-- The query weights. -/
abbrev qwOf (m0 : MachineData) : Array EW := slice m0 (nextEnv m0 4) (nextEnv m0 5)

/-- The table `subspace_table` computes. -/
abbrev tableOf (m0 : MachineData) : Array (UInt64 × UInt64) := subspaceTable (reg m0 .r8).toNat

/-- The queries' leaves, `none` when one has none. -/
abbrev leavesOf (rows : RowsW) (m0 : MachineData) : Option (Array (Array UInt64)) :=
  (qsOf m0).mapM rows.leaf

/-- Each query's leaf (empty when it has none). -/
abbrev leafWords (rows : RowsW) (m0 : MachineData) : Array (Array UInt64) :=
  (qsOf m0).map fun q ↦ (rows.leaf q).getD #[]

/-- The batched value after `j` rows. -/
abbrev parOf (rows : RowsW) (m0 : MachineData) (j : Nat) : EW :=
  EachRow.nextPartial (reg m0 .rdi).toNat (reg m0 .r8).toNat (eachRowArgs m0).2 (highOf m0)
    (qsOf m0) (leafWords rows m0) (qwOf m0) j

/-- The batched value of the leaves `words`. -/
abbrev batOf (m0 : MachineData) (words : Array (Array UInt64)) : EW :=
  batchedOf (reg m0 .rdi).toNat (reg m0 .r8).toNat (eachRowArgs m0).2 (highOf m0) (qsOf m0) words
    (qwOf m0)

/-- The queries' end. -/
abbrev qEnd (m0 : MachineData) : BitVec 64 :=
  reg m0 .rsi + BitVec.ofNat 64 (8 * (reg m0 .rdx).toNat)

/-- **The frame's locals** kept by the loop. -/
structure Low (m0 : MachineData) (d : DataMem) : Prop where
  w16 : WordAt d (fb m0 + BitVec.ofNat 64 16) (UInt64.ofBitVec (nextEnv m0 4))
  w24 : WordAt d (fb m0 + BitVec.ofNat 64 24) (UInt64.ofBitVec (nextEnv m0 5))
  w32 : WordAt d (fb m0 + BitVec.ofNat 64 32) (UInt64.ofBitVec (nextEnv m0 3))
  w40 : WordAt d (fb m0 + BitVec.ofNat 64 40) (UInt64.ofBitVec (qEnd m0))
  w48 : WordAt d (fb m0 + BitVec.ofNat 64 48) (UInt64.ofBitVec (fb m0 + BitVec.ofNat 64 1440))
  w56 : WordAt d (fb m0 + BitVec.ofNat 64 56) (UInt64.ofBitVec (nextEnv m0 2))
  w64 : WordAt d (fb m0 + BitVec.ofNat 64 64) (UInt64.ofBitVec (nextEnv m0 1))
  w72 : WordAt d (fb m0 + BitVec.ofNat 64 72) (UInt64.ofBitVec (nextEnv m0 0))
  w80 : WordAt d (fb m0 + BitVec.ofNat 64 80) (UInt64.ofBitVec (reg m0 .rdi))
  w88 : WordAt d (fb m0 + BitVec.ofNat 64 88) (UInt64.ofBitVec (reg m0 .r9))
  w96 : WordAt d (fb m0 + BitVec.ofNat 64 96) (UInt64.ofBitVec (reg m0 .rcx))
  tab : BufPairsAt d (fb m0 + BitVec.ofNat 64 1432) rootCap (tableOf m0).toList

/-- **The loop's invariant** at `NativeRustcVmX64.Vm.EachRowOfNextLevel.label_3`, before row
`j`. -/
structure Inv (rows : RowsW) (m0 : MachineData) (j : Nat) (m : MachineData) : Prop where
  fr : FR m0 8 m
  low : Low m0 m.dmem
  hjq : j < (qsOf m0).size
  ok : ∀ i (hi : i < (qsOf m0).size), i < j → (rows.leaf (qsOf m0)[i]).isSome
  bat : EWAt m.dmem (bOf m0) (parOf rows m0 j)
  r14 : reg m .r14 = reg m0 .rsi + BitVec.ofNat 64 (8 * j)
  rbx : reg m .rbx = BitVec.ofNat 64 j
  r13 : reg m .r13 = fb m0 + BitVec.ofNat 64 1936
  r12 : reg m .r12 = fb m0 + BitVec.ofNat 64 1440
  r15 : reg m .r15 = BitVec.ofNat 64 (tableOf m0).size

/-- The end: back at the caller with the contract's postcondition. -/
def Done (rows : RowsW) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ EachRowNextPost rows m0 st.data

/-- The precondition, by name. -/
structure Ctx [Labels] (a : Region) (q : BitVec 64) (rows : RowsW) (m0 : MachineData) : Prop where
  stk : StackOk m0 eachRowNextStack
  args : ArgsOk m0 2
  rowsAt : NativeRustcVm.Transcript.RowsAt m0.dmem (reg m0 .rcx) a q rows
  rin : WhirIn m0 (reg m0 .rcx) rowsBytes eachRowNextStack
  ain : WhirIn m0 a.addr a.size eachRowNextStack
  pin : WhirIn m0 q (8 * queryCap) eachRowNextStack
  qin : WhirIn m0 (reg m0 .rsi) (8 * (reg m0 .rdx).toNat) eachRowNextStack
  mu : (reg m0 .r8).toNat ≤ stackCap
  nr : (stackArg m0 0).toNat ≤ roundCap
  rdin : WhirIn m0 (reg m0 .r9) (roundBytes * (stackArg m0 0).toNat) eachRowNextStack
  envin : WhirIn m0 (stackArg m0 1) 48 eachRowNextStack
  muin : WhirIn m0 (nextEnv m0 0) 8 eachRowNextStack
  muw : NativeRustcVm.wordOf m0.dmem (nextEnv m0 0) = .ofBitVec (reg m0 .r8)
  hlen : (nextEnv m0 2).toNat ≤ laneCap
  hin : WhirIn m0 (nextEnv m0 1) (16 * (nextEnv m0 2).toNat) eachRowNextStack
  qwin : WhirIn m0 (nextEnv m0 4) (16 * (nextEnv m0 5).toNat) eachRowNextStack
  bin : WhirIn m0 (bOf m0) 16 eachRowNextStack
  b0 : EWAt m0.dmem (bOf m0) 0
  bargs : Apart (bOf m0) 16 (rspOf m0 + 8#64) 16
  benv : Apart (bOf m0) 16 (stackArg m0 1) 48
  bmu : Apart (bOf m0) 16 (nextEnv m0 0) 8
  brows : Apart (bOf m0) 16 (reg m0 .rcx) rowsBytes
  barea : Apart (bOf m0) 16 a.addr a.size
  bpos : Apart (bOf m0) 16 q (8 * queryCap)
  bq : Apart (bOf m0) 16 (reg m0 .rsi) (8 * (reg m0 .rdx).toNat)
  brd : Apart (bOf m0) 16 (reg m0 .r9) (roundBytes * (stackArg m0 0).toNat)
  bh : Apart (bOf m0) 16 (nextEnv m0 1) (16 * (nextEnv m0 2).toNat)
  bqw : Apart (bOf m0) 16 (nextEnv m0 4) (16 * (nextEnv m0 5).toNat)
  got : GotAt m0 eachRowNextStack [(reg m0 .rcx, rowsBytes), (a.addr, a.size), (q, 8 * queryCap),
    (reg m0 .rsi, 8 * (reg m0 .rdx).toNat), (reg m0 .r9, roundBytes * (stackArg m0 0).toNat),
    (stackArg m0 1, 48), (nextEnv m0 0, 8), (nextEnv m0 1, 16 * (nextEnv m0 2).toNat),
    (nextEnv m0 4, 16 * (nextEnv m0 5).toNat), (bOf m0, 16), (rspOf m0 + 8#64, 16)]
    ["memcpy", "memset"]

end

/-! ## The leaves -/

public section

theorem listMapM_some {α β : Type} {f : α → Option β} (d : β) :
    ∀ {l : List α}, (∀ x ∈ l, (f x).isSome) → l.mapM f = some (l.map fun x ↦ (f x).getD d)
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (by simp))
    rw [List.mapM_cons, hy, listMapM_some d (fun z hz ↦ h z (by simp [hz]))]
    simp [hy]

theorem listMapM_none {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {x : α}, x ∈ l → f x = none → l.mapM f = none
  | [], _, hx, _ => by simp at hx
  | y :: l, x, hx, hn => by
    rw [List.mapM_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hn]
    · cases f y <;> simp [listMapM_none hx hn]

/-- Every element with an image: `mapM` the images. -/
theorem arrMapM_some {α β : Type} {f : α → Option β} (d : β) {a : Array α}
    (h : ∀ i (hi : i < a.size), (f a[i]).isSome) :
    a.mapM f = some (a.map fun x ↦ (f x).getD d) := by
  rw [Array.mapM_eq_mapM_toList, listMapM_some d]
  · rw [← Array.toList_map]; rfl
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simpa using h i (by simpa using hi)

/-- An element without an image: `mapM` fails. -/
theorem arrMapM_none {α β : Type} {f : α → Option β} {a : Array α} {j : Nat} (hj : j < a.size)
    (h : f a[j] = none) : a.mapM f = none := by
  rw [Array.mapM_eq_mapM_toList, listMapM_none (x := a[j]) (by simp) h]
  rfl

/-- A leaf has at most `MAX_LEAF_WORDS` words. -/
theorem leaf_size {rows : RowsW} {p : UInt64} {ws : Array UInt64} {d : DataMem} {r : BitVec 64}
    {a : Region} {q : BitVec 64} (hr : NativeRustcVm.Transcript.RowsAt d r a q rows)
    (h : rows.leaf p = some ws) : ws.size ≤ maxLeafWords := by
  unfold RowsW.leaf at h
  cases hk : rows.positions.findIdx? (· == p) with
  | none => rw [hk] at h; cases h
  | some k =>
    rw [hk] at h
    cases h
    have := hr.width_le
    simp [RowsW.leafAt]
    omega

end

public section

theorem stack_eq : eachRowNextStack = 3648 := rfl

theorem slots_cs : ∀ r, calleeSaved r = true → ∃ p ∈ slots, p.2 = r := by
  intro r hr
  cases r <;> simp_all [calleeSaved, slots]

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData}

theorem rv [Labels] {env : Env} {S : SState} {m : MachineData} {r : Reg64} {v : Sym}
    (hm : Match env S m) (h : S.reg r = some v) : reg m r = v.eval env :=
  hm.regs r v h

/-- A callee-saved register kept. -/
theorem sv {m m' : MachineData} (h : Saved m m') (r : Reg64) (hc : calleeSaved r = true) :
    reg m' r = reg m r :=
  h.1 r hc

section
variable [Labels]

theorem ctx (hpre : EachRowNextPre a q rows m0) : Ctx a q rows m0 := by
  obtain ⟨⟨stk, args, rowsAt, rin, ain, pin, qin, mu, nr, rdin⟩, envin, muin, muw, hlen, hin, qwin,
    bin, b0, bargs, benv, bmu, brows, barea, bpos, bq, brd, bh, bqw, got⟩ := hpre
  exact ⟨stk, args, rowsAt, rin, ain, pin, qin, mu, nr, rdin, envin, muin, muw, hlen, hin, qwin,
    bin, b0, bargs, benv, bmu, brows, barea, bpos, bq, brd, bh, bqw, got⟩

/-- The layout. -/
theorem lay (c : Ctx a q rows m0) : EachRow.Lay m0 2496 16 eachRowNextStack :=
  ⟨c.stk, by decide, by decide, c.args.1, c.args.2⟩

/-- The inputs and batched output protected from the loader slots do not wrap. -/
theorem Ctx.got_nw (c : Ctx a q rows m0) :
    ∀ x ∈ [(reg m0 .rcx, rowsBytes), (a.addr, a.size), (q, 8 * queryCap),
      (reg m0 .rsi, 8 * (reg m0 .rdx).toNat), (reg m0 .r9, roundBytes * (stackArg m0 0).toNat),
      (stackArg m0 1, 48), (nextEnv m0 0, 8), (nextEnv m0 1, 16 * (nextEnv m0 2).toNat),
      (nextEnv m0 4, 16 * (nextEnv m0 5).toNat), (bOf m0, 16), (rspOf m0 + 8#64, 16)],
      NoWrap x.1 x.2 := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c.rin.1.2
  · exact c.ain.1.2
  · exact c.pin.1.2
  · exact c.qin.1.2
  · exact c.rdin.1.2
  · exact c.envin.1.2
  · exact c.muin.1.2
  · exact c.hin.1.2
  · exact c.qwin.1.2
  · exact c.bin.1.2
  · have ht := (lay c).top
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

/-- The batched value is not in the stack, nor in region 0. -/
theorem notB (c : Ctx a q rows m0) {o : Nat} (ho : o < 2520) :
    ¬InRange (bOf m0) 16 (fb m0 + BitVec.ofNat 64 o) := by
  have hl := lay c
  have hb := c.bin
  have hS : 3648 ≤ (rspOf m0).toNat := hl.sp
  have := hl.top; have := c.args.2
  have e := hl.addr (o := o) (by omega)
  have hba := c.bargs
  unfold Apart at hba
  rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)] at hba
  have := hb.2
  unfold OffStack Apart at this
  rw [hl.baseN, stack_eq] at this
  rw [Sym.inRange_iff hb.1.2, e]
  omega

/-- An input apart from the batched value: no byte of it is an output. -/
theorem notB_in (c : Ctx a q rows m0) {x : BitVec 64} {n : Nat}
    (hin : WhirIn m0 x n eachRowNextStack) (hap : Apart (bOf m0) 16 x n) :
    ∀ i < n, ¬InRange (bOf m0) 16 (x + BitVec.ofNat 64 i) :=
  fun _ hi ↦ NativeRustcVmX64.Arrays.not_inRange_of_apart (NativeRustcVmX64.Arrays.apart_symm hap)
    hin.1.2 c.bin.1.2 hi

/-- A frame word kept by a change in the batched value. -/
theorem keepWB (c : Ctx a q rows m0) {d d' : DataMem}
    (hs : SameOutside d d' (InRange (bOf m0) 16)) {o : Nat} {w : UInt64} (ho : o + 8 ≤ 2520)
    (h : WordAt d (fb m0 + BitVec.ofNat 64 o) w) : WordAt d' (fb m0 + BitVec.ofNat 64 o) w :=
  EachRow.keep_frameR hs (fun i hi ↦ notB c (by rw [NativeRustcVm.length_wordBytes] at hi; omega))
    h

/-- The frame alone, as an environment. -/
theorem frame_env (c : Ctx a q rows m0) {m : MachineData} (hfr : FR m0 8 m)
    (ret : BitVec 64) :
    (EachRow.envE m0 m 2496 16 [] (fun _ ↦ 0) ret).WF ∧
      Match (EachRow.envE m0 m 2496 16 [] (fun _ ↦ 0) ret) frameS m :=
  ⟨EachRow.envE_wf (lay c) le_rfl hfr.kept (fun _ h ↦ by cases h) (List.pairwise_singleton _ _),
    match_ofMachine ⟨rfl, trivial⟩ ⟨hfr.match_rsp, trivial⟩ trivial trivial trivial⟩

/-- An environment with one input region, region 0 without the arguments. -/
theorem env1 (c : Ctx a q rows m0) {m : MachineData} {o : Nat} (hfr : FR m0 o m)
    {x : BitVec 64} {n : Nat} (hin : WhirIn m0 x n eachRowNextStack) (ret : BitVec 64) :
    (EachRow.envE m0 m 2496 0 [(x, n)] (fun _ ↦ 0) ret).WF :=
  EachRow.envE_wf (lay c) (Nat.zero_le _) hfr.kept
    (by
      simp only [List.mem_singleton]
      rintro y rfl
      exact ⟨fun i hi ↦ hfr.kept _ (hin.1.1 i hi), hin.1.2⟩)
    (List.pairwise_pair.mpr ((lay c).apart0 hin.2))

omit [Labels] in
/-- **The locals kept** by a change outside them. -/
theorem Low.keepR {R : BitVec 64 → Prop} {d d' : DataMem} (h : Low m0 d)
    (hs : SameOutside d d' R)
    (hR : ∀ o, 8 ≤ o → o < 104 ∨ (1432 ≤ o ∧ o < 1936) → ¬R (fb m0 + BitVec.ofNat 64 o)) :
    Low m0 d' := by
  have kw : ∀ {o : Nat} {w : UInt64}, 8 ≤ o → o + 8 ≤ 104 →
      WordAt d (fb m0 + BitVec.ofNat 64 o) w → WordAt d' (fb m0 + BitVec.ofNat 64 o) w :=
    fun h8 ho hw ↦ EachRow.keep_frameR hs (fun i hi ↦ hR _ (by omega)
      (by rw [NativeRustcVm.length_wordBytes] at hi; omega)) hw
  obtain ⟨hl', hw, hp⟩ := h.tab
  refine ⟨kw (by decide) (by decide) h.w16, kw (by decide) (by decide) h.w24,
    kw (by decide) (by decide) h.w32, kw (by decide) (by decide) h.w40,
    kw (by decide) (by decide) h.w48, kw (by decide) (by decide) h.w56,
    kw (by decide) (by decide) h.w64, kw (by decide) (by decide) h.w72,
    kw (by decide) (by decide) h.w80, kw (by decide) (by decide) h.w88,
    kw (by decide) (by decide) h.w96, hl',
    EachRow.keep_frameR hs (fun i hi ↦ hR _ (by omega)
      (by rw [NativeRustcVm.length_wordBytes] at hi; omega)) hw, ?_⟩
  have e : off (fb m0 + BitVec.ofNat 64 1432) 8 = fb m0 + BitVec.ofNat 64 1440 :=
    NativeRustcVm.addr_add_add _ _ _
  rw [e] at hp ⊢
  have : (tableOf m0).toList.length ≤ 31 := hl'
  refine EachRow.keep_frameR hs (fun i hi ↦ hR _ (by omega) ?_) hp
  rw [NativeRustcVm.length_wordsBytes, EachRow.length_pairWords] at hi
  omega

/-- `Hit … lo hi` from `104`, below `1432` or from `1936`, misses the locals. -/
theorem hitR (c : Ctx a q rows m0) {lo hi : Nat} (hlh : lo ≤ hi) (hlo : 104 ≤ lo)
    (hhi : hi ≤ 1432 ∨ (1936 ≤ lo ∧ hi ≤ 2496)) :
    ∀ o, 8 ≤ o → o < 104 ∨ (1432 ≤ o ∧ o < 1936) →
      ¬EachRow.Hit m0 2496 eachRowNextStack lo hi (fb m0 + BitVec.ofNat 64 o) :=
  fun _ h8 ho ↦ (lay c).not_hit hlh (by omega) h8 (by omega)

/-- `InRange (bOf m0) 16` misses the locals. -/
theorem bR (c : Ctx a q rows m0) :
    ∀ o, 8 ≤ o → o < 104 ∨ (1432 ≤ o ∧ o < 1936) →
      ¬InRange (bOf m0) 16 (fb m0 + BitVec.ofNat 64 o) :=
  fun _ _ ho ↦ notB c (by omega)

/-- The batched value kept by a step changing memory in `Hit`. -/
theorem bat_hit (c : Ctx a q rows m0) {lo hi : Nat} (hlh : lo ≤ hi) (hhi : hi ≤ 2496)
    {d d' : DataMem} (hs : SameOutside d d' (EachRow.Hit m0 2496 eachRowNextStack lo hi)) {x : EW}
    (h : EWAt d (bOf m0) x) : EWAt d' (bOf m0) x :=
  NativeRustcVm.BytesAt.of_sameOutside h hs fun i hi' hq ↦ by
    have hl := lay c
    have hst := hl.hit_stack hlh hhi hq
    rw [NativeRustcVm.length_ewBytes] at hi'
    have := c.bin.2
    exact NativeRustcVmX64.Arrays.not_inRange_of_apart
      (by unfold OffStack Apart at this; unfold Apart; omega) c.bin.1.2
      (by have := hl.sp; have := (rspOf m0).isLt; unfold NoWrap; rw [hl.baseN]; omega) hi' hst

/-- **A stack argument** loaded through region 0 in a body. -/
theorem argW (c : Ctx a q rows m0) {o : Nat} {m : MachineData} (hfr : FR m0 o m)
    {rest : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} (i : Nat)
    (hi : i < 2) :
    (EachRow.envE m0 m 2496 16 rest vars ret).load 0 (2496 + 8 + 8 * i) 8 = stackArg m0 i :=
  EachRow.load_arg i fun j hj ↦ hfr.args_same (lay c) (fun x hx h ↦ by
    have := c.bargs
    have := c.bin.1.2
    have := c.args.2
    have hx' : x < 16 := hx
    rw [Sym.inRange_iff c.bin.1.2] at h
    unfold Apart at *
    rw [toNat_add_ofNat _ _ (by rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by have := (rspOf m0).isLt; omega)]; omega),
      BitVec.toNat_add, show (8#64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by have := (rspOf m0).isLt; omega)] at h
    rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by have := (rspOf m0).isLt; omega)] at *
    omega) _ (by omega)

end

variable [Host] {k : Nat}

/-- **The exit** at `NativeRustcVmX64.Vm.EachRowOfNextLevel.label_15`: AL the leaves' `isSome`,
the batched value theirs when they exist. -/
theorem exit_at (hp : Placed code k) (c : Ctx a q rows m0) {m : MachineData}
    (hfr : FR m0 8 m) (hal : boolRet m = (okWord (leavesOf rows m0).isSome).toNat)
    (hb : ∀ words, leavesOf rows m0 = some words → EWAt m.dmem (bOf m0) (batOf m0 words)) :
    Eventually (step1 Host.exe) (Done rows m0)
      ⟨m, Host.addrOf (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b26Offset)⟩ := by
  obtain ⟨hwf, hm⟩ := frame_env c hfr 0
  have hk26 : b26.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b26Offset) :=
    b26_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk26 run_b26 hwf (fun _ h ↦ by cases h) hm fun st' hm' hpc' ↦ .done _ ?_
  obtain ⟨hpc'', hrsp, hsv, hso⟩ := EachRow.Fr.exit (lay c) hfr hwf hm' hpc'
    (fun _ h ↦ by cases h) (by decide) slots_cs rfl fun j hj h ↦ by
      have := c.bin
      have hs := this.2
      unfold OffStack Apart at hs
      rw [(lay c).baseN] at hs
      rw [Sym.inRange_iff this.1.2, toNat_add_ofNat _ _ (by have := (lay c).ok.2.1; omega)] at h
      omega
  have hd : st'.data.dmem = m.dmem := hm'.dmem_eq hwf rfl
  refine ⟨hpc'', hrsp, ?_, fun words hw ↦ by rw [hd]; exact hb words hw,
    fun x hx ↦ hso x fun h ↦ hx (h.elim .inr fun h' ↦ .inl ⟨_, List.mem_singleton_self _, h'⟩),
    hsv⟩
  show (st'.data.regs.get64 .rax).toNat % 256 = _
  rw [hm'.regs .rax _ rfl]
  exact hal

/-- **The exit** from `NativeRustcVmX64.Vm.EachRowOfNextLevel.label_13`: every query has a
leaf. -/
theorem exit_13 (hp : Placed code k) (c : Ctx a q rows m0) {m : MachineData}
    (hfr : FR m0 8 m) (hok : ∀ i (hi : i < (qsOf m0).size), (rows.leaf (qsOf m0)[i]).isSome)
    (hb : EWAt m.dmem (bOf m0) (batOf m0 (leafWords rows m0))) :
    Eventually (step1 Host.exe) (Done rows m0)
      ⟨m, Host.addrOf (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b27Offset)⟩ := by
  have hl : leavesOf rows m0 = some (leafWords rows m0) := arrMapM_some #[] hok
  obtain ⟨hwf, hm⟩ := frame_env c hfr 0
  have hk27 : b27.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b27Offset) :=
    b27_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk27 run_b27 hwf (fun _ h ↦ by cases h) hm fun st hm1 hpc1 ↦ ?_
  obtain ⟨d, pc⟩ := st
  simp only [PcOk] at hpc1
  subst hpc1
  rw [show Labels.label NativeRustcVmX64.Vm.EachRowOfNextLevel.label_15 =
    Host.addrOf (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b26Offset) from
    hp.label NativeRustcVmX64.Vm.EachRowOfNextLevel.label_15_at]
  have hd : d.dmem = m.dmem := hm1.dmem_eq hwf rfl
  refine exit_at hp c (hfr.ofBlock hwf hm1 rfl (by decide)) ?_ fun words hw ↦ ?_
  · rw [hl]
    show (d.regs.get64 .rax).toNat % 256 = 1
    rw [hm1.regs .rax _ rfl]
    exact NativeRustcVmX64.Arrays.merge_one_mod _
  · rw [hl] at hw
    cases hw
    rw [hd]
    exact hb

/-- **The exit** from `NativeRustcVmX64.Vm.EachRowOfNextLevel.label_14`: query `j` has no
leaf. -/
theorem exit_14 (hp : Placed code k) (c : Ctx a q rows m0) {m : MachineData}
    (hfr : FR m0 8 m) {j : Nat} (hj : j < (qsOf m0).size) (hn : rows.leaf (qsOf m0)[j] = none) :
    Eventually (step1 Host.exe) (Done rows m0)
      ⟨m, Host.addrOf (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b25Offset)⟩ := by
  have hl : leavesOf rows m0 = none := arrMapM_none hj hn
  obtain ⟨hwf, hm⟩ := frame_env c hfr 0
  have hk25 : b25.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b25Offset) :=
    b25_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk25 run_b25 hwf (fun _ h ↦ by cases h) hm fun st hm1 hpc1 ↦ ?_
  obtain ⟨d, pc⟩ := st
  simp only [PcOk] at hpc1
  subst hpc1
  rw [show k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b25Offset + b25.length =
    k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b26Offset from by
      rw [Nat.add_assoc, NativeRustcVmX64.Vm.EachRowOfNextLevel.b25_next]]
  refine exit_at hp c (hfr.ofBlock hwf hm1 rfl (by decide)) ?_ fun words hw ↦ ?_
  · rw [hl]
    show (d.regs.get64 .rax).toNat % 256 = 0
    rw [hm1.regs .rax _ rfl]
    rfl
  · rw [hl] at hw
    cases hw

end

end NativeRustcVmX64.Whir.EachRowOfNextLevel
