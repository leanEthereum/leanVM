module

public import ProverAsm.Layout.X64.Build.S4Fill
public import ProverAsm.Bus.X64.Kit

/-!
# The tables' loop (S4): `TableFillPre` at table `t`'s fill call

At the leaf of table `t`'s `fill` call (from `cPd t`), the context `fa4` (its windows table `t`'s, its height
`2^{taus[t]}`, the build's arguments) meets `TableFillPre`:

- the `FillCtx`'s words at `1344(%rsp)` from the leaf (`ctx4`, `ctxWord`), the windows' slices from `WinsAt`;
- what the cut does not carry yet is `Ctx4`, a named hypothesis: `g_powers`' buffer (ghosts 22, 26), the `KECCAK`
  input lanes (ghosts 204, 62), the program's buffer and length (ghosts 221, 21), the height's shift (ghost
  `44 + t`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Tables (TableKind)
open ProverAsm.Model.Witness.Columns (Buf Win Bufs tableWin)
open ProverX64V3Clmul.Prove.CpuProveExecution
open LeanVM.Protocol.Verifier (tableWidths keccakIn keccakOut)

set_option Elab.async false

@[expose] public section

/-! ## The `FillCtx`'s words -/

/-- **A word a leaf holds whole** (`wordIs8`), written or one of its cut's known words, is a `usize`. -/
theorem usize_wordIs8 [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d) {r : Nat}
    {b : BitVec 64} {n : Nat} (hr : env.regions[r]? = some (b, n)) {o : Nat} (hn : o + 8 ≤ n) {s : Sym}
    (hw : wordIs8 Sy r o s = true) : UsizeAt d.dmem (b + BitVec.ofNat 64 o) (s.eval env).toNat := by
  refine ProverAsm.Bus.X64.usizeAt_of_bytes fun u hu => ?_
  have h := beq_iff_eq.mp (List.all_eq_true.mp hw u (List.mem_range.mpr hu))
  rw [addr_add, hm.mem r b n hr (o + u) (by omega), findWrite_append] at *
  unfold memByte
  cases hf : findWrite r (o + u) Sy.mem with
  | some q =>
    rw [hf, Option.some_or] at h
    cases h
    rfl
  | none =>
    rw [hf, Option.none_or] at h
    rw [← memByte_known hm.known hr]
    unfold memByte
    rw [h]

/-- The `FillCtx`'s words' offsets in the frame. -/
theorem ctxWords_fst (t : Nat) :
    (ctxWords t).map (·.1) = [1352, 1360, 1368, 1376, 1384, 1392, 1400, 1408, 1416, 1424, 1432, 1440, 1448] := rfl

/-- **A word of the `FillCtx`** at a leaf that passes `ctx4`, region 0 the frame from `b`. -/
theorem ctx_word [Kraken.Labels] {t : Nat} {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d)
    {b : BitVec 64} (h0 : env.regions[0]? = some (b, 2896)) (hc : ctx4 t Sy = true) {o : Nat} {s : Sym}
    (hq : (o, s) ∈ ctxWords t) : UsizeAt d.dmem (b + BitVec.ofNat 64 o) (s.eval env).toNat := by
  have ho : o ∈ (ctxWords t).map (·.1) := List.mem_map_of_mem (f := (·.1)) hq
  rw [ctxWords_fst] at ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  exact usize_wordIs8 hm h0 (by omega) (List.all_eq_true.mp hc _ hq)

/-- `IN_TASK` clear at a leaf that passes `inTask0`, region 4 `IN_TASK`'s byte at `it`. -/
theorem inTask_zero [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d)
    {it : BitVec 64} (h4 : env.regions[4]? = some (it, 1)) (hi : inTask0 Sy = true) :
    ProverAsm.Runtime.WordAt d.dmem it 1 0 := by
  have h := beq_iff_eq.mp hi
  have hb : d.dmem.get? it = some 0 := by
    have := hm.mem 4 it 1 h4 0 (by omega)
    rw [BitVec.add_zero] at this
    rw [this]
    unfold memByte
    rw [findWrite_append] at h
    cases hf : findWrite 4 0 Sy.mem with
    | some q =>
      rw [hf, Option.some_or] at h
      cases h
      simp [Sym.eval, Sym.byteOf]
    | none =>
      rw [hf, Option.none_or] at h
      rw [← memByte_known hm.known h4]
      unfold memByte
      rw [h]
      simp [Sym.eval, Sym.byteOf]
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [show i = 0 by omega, BitVec.add_zero, hb]
    rfl
  · simp only [Std.ExtHashMap.get?_eq_getElem?] at hb
    simp [wordOf, hb]

theorem usize_cast {d : DataMem} {a : BitVec 64} {x y : Nat} (h : UsizeAt d a x) (e : x = y) : UsizeAt d a y :=
  e ▸ h

/-- **The `FillCtx`'s words** at `c`: the padding row's `Vec` (`pp`, the row's length its capacity), the trace's
address `ta`, the memory's `ma`, `gpow`'s `gb` and length, the instructions' `pb` and count, the `KECCAK` input
lanes' `ib` and count, the height. -/
def CtxWords (d : DataMem) (c : BitVec 64) (kind : TableKind) (fa : FillArgs) (pp ta ma gb pb ib : BitVec 64) : Prop :=
  UsizeAt d c kind.padding.size ∧ UsizeAt d (off c 8) pp.toNat ∧ UsizeAt d (off c 16) kind.padding.size ∧
    UsizeAt d (off c 24) ta.toNat ∧ UsizeAt d (off c 32) ma.toNat ∧ UsizeAt d (off c 40) gb.toNat ∧
    UsizeAt d (off c 48) fa.gpow.size ∧ UsizeAt d (off c 56) pb.toNat ∧ UsizeAt d (off c 64) fa.prog.size ∧
    UsizeAt d (off c 72) ib.toNat ∧ UsizeAt d (off c 80) fa.inputs.size ∧ UsizeAt d (off c 88) fa.height

/-- **The `FillCtx`** from its words and what they point to. -/
theorem fillCtxAt_of {d : DataMem} {c : BitVec 64} {kind : TableKind} {fa : FillArgs} {pp ta ma gb pb ib : BitVec 64}
    (hw : CtxWords d c kind fa pp ta ma gb pb ib)
    (hpp : KsAt d pp kind.padding.toList ∧ pp ≠ 0 ∧ pp.toNat % 8 = 0)
    (htr : TraceAt d ta fa.trace fa.bytecodeCount fa.counts) (hce : CellsAt d ma fa.mem fa.pages fa.pagesBuf)
    (hgp : KsAt d gb fa.gpow.toList) (hpr : ∀ i (h : i < fa.prog.size), OpAt d (off pb (48 * i)) fa.prog[i])
    (hin : KsAt d ib fa.inputs.toList) : FillCtxAt d c kind fa := by
  obtain ⟨h0, h8, h16, h24, h32, h40, h48, h56, h64, h72, h80, h88⟩ := hw
  obtain ⟨hks, hne, hal⟩ := hpp
  have hsz : 8 * kind.padding.size < 2 ^ 64 := by
    have := hks.1
    unfold NoWrap at this
    rw [Array.length_toList] at this
    have := pp.toNat_pos_of_ne_zero hne
    omega
  exact ⟨⟨pp, ⟨_, h0, h8, h16, Nat.le_refl _, by omega, hne, hal⟩, hks⟩, ⟨ta, h24, htr⟩, ⟨ma, h32, hce⟩,
    ⟨gb, h40, h48, hgp⟩, ⟨pb, h56, h64, hpr⟩, ⟨ib, h72, h80, hin⟩, h88⟩

/-- `CtxWords` is read from the context's 96 bytes. -/
theorem CtxWords.agree {d d' : DataMem} {c : BitVec 64} {kind : TableKind} {fa : FillArgs}
    {pp ta ma gb pb ib : BitVec 64} (h : CtxWords d c kind fa pp ta ma gb pb ib)
    (hag : ∀ q, InRange c 96 q → d'.get? q = d.get? q) : CtxWords d' c kind fa pp ta ma gb pb ib := by
  obtain ⟨h0, h8, h16, h24, h32, h40, h48, h56, h64, h72, h80, h88⟩ := h
  exact ⟨usizeAt_agree h0 (ag_base hag (by omega)), usize_ag hag h8 (by omega), usize_ag hag h16 (by omega),
    usize_ag hag h24 (by omega), usize_ag hag h32 (by omega), usize_ag hag h40 (by omega),
    usize_ag hag h48 (by omega), usize_ag hag h56 (by omega), usize_ag hag h64 (by omega),
    usize_ag hag h72 (by omega), usize_ag hag h80 (by omega), usize_ag hag h88 (by omega)⟩

/-- **The `FillCtx`'s words at `1344(%rsp)`** (the frame from `b`, `1352` into region 0) at a leaf that passes
`ctx4`: the padding row's `Vec` (ghosts 223 to 225), the trace and the memory (in the execution, region 1), `gpow`
(22, 26), the instructions (221, 21), the `KECCAK` input lanes (204 and `50 << g 62`) and the height
(`1 << g (44 + t)`), each `fa`'s. -/
theorem ctxWords4 [Kraken.Labels] {t : Nat} {env : Env} {Sy : SState} {d : MachineData}
    (hm : Match env Sy d) {b : BitVec 64} (h0 : env.regions[0]? = some (b, 2896)) (hc : ctx4 t Sy = true)
    {fa : FillArgs}
    (h223 : (Sym.var 223).eval env = BitVec.ofNat 64 (kindOf t).padding.size)
    (h225 : (Sym.var 225).eval env = BitVec.ofNat 64 (kindOf t).padding.size)
    (hpsz : (kindOf t).padding.size < 2 ^ 64)
    (hgp : ((Sym.var 26).eval env).toNat = fa.gpow.size) (hpr : ((Sym.var 21).eval env).toNat = fa.prog.size)
    (hin : ((Sym.bin .shl .W64 (.lit 50) (.var 62)).eval env).toNat = fa.inputs.size)
    (hh : ((Sym.bin .shl .W64 (.lit 1) (.var (44 + t))).eval env).toNat = fa.height) :
    CtxWords d.dmem (b + BitVec.ofNat 64 1352) (kindOf t) fa ((Sym.var 224).eval env) ((Sym.ptr 1 56).eval env)
      ((Sym.ptr 1 0).eval env) ((Sym.var 22).eval env) ((Sym.var 221).eval env) ((Sym.var 204).eval env) := by
  have w : ∀ {o : Nat} {s : Sym}, (o, s) ∈ ctxWords t → ∀ k, o = 1352 + k →
      UsizeAt d.dmem (off (b + BitVec.ofNat 64 1352) k) (s.eval env).toNat := fun hq k hk => by
    rw [off, add_ofNat_add, ← hk]
    exact ctx_word hm h0 hc hq
  have hp : (BitVec.ofNat 64 (kindOf t).padding.size).toNat = (kindOf t).padding.size := Nat.mod_eq_of_lt hpsz
  refine ⟨?_, w (o := 1360) (s := .var 224) (by simp [ctxWords]) 8 rfl,
    usize_cast (w (o := 1368) (s := .var 225) (by simp [ctxWords]) 16 rfl) (by rw [h225, hp]),
    w (o := 1376) (s := .ptr 1 56) (by simp [ctxWords]) 24 rfl, w (o := 1384) (s := .ptr 1 0) (by simp [ctxWords]) 32 rfl,
    w (o := 1392) (s := .var 22) (by simp [ctxWords]) 40 rfl,
    usize_cast (w (o := 1400) (s := .var 26) (by simp [ctxWords]) 48 rfl) hgp,
    w (o := 1408) (s := .var 221) (by simp [ctxWords]) 56 rfl,
    usize_cast (w (o := 1416) (s := .var 21) (by simp [ctxWords]) 64 rfl) hpr,
    w (o := 1424) (s := .var 204) (by simp [ctxWords]) 72 rfl,
    usize_cast (w (o := 1432) (s := .bin .shl .W64 (.lit 50) (.var 62)) (by simp [ctxWords]) 80 rfl) hin,
    usize_cast (w (o := 1440) (s := .bin .shl .W64 (.lit 1) (.var (44 + t))) (by simp [ctxWords]) 88 rfl) hh⟩
  have := w (o := 1352) (s := .var 223) (by simp [ctxWords]) 0 rfl
  rw [off, BitVec.add_zero] at this
  exact usize_cast this (by rw [h223, hp])

/-! ## The windows' slices -/

/-- Table `t`'s windows are among the `N_COLUMNS`. -/
theorem col_lt {t i : Nat} (ht : t < 6) (hi : i < tableWidths.getD t 0) :
    LeanVM.Protocol.Verifier.globalColumnBases.getD t 0 + i < nCols := by
  rw [ProverAsm.Model.Witness.Columns.tableWidths_eq] at hi
  rw [ProverAsm.Model.Witness.Columns.globalColumnBases_eq, show nCols = 210 from rfl]
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at hi ⊢ <;> omega

theorem columnBases_eq : columnBases = LeanVM.Protocol.Verifier.globalColumnBases :=
  ProverAsm.Model.Witness.Columns.globalColumnBases_eq.symm

/-- **Table `t`'s windows' slices** at `16 · GLOBAL_COLUMN_BASES[t]` into the windows at `wa` (`WinsAt`, mapped):
window `i`'s address its word, its length the model's. -/
theorem windowsAt4 {d : DataMem} {wa : BitVec 64} {ba : BufAddrs} {wins : Array Win} (hwa : WinsAt d wa ba wins)
    (hmap : Mapped d wa (16 * nCols)) {t : Nat} (ht : t < 6) :
    WindowsAt d (off wa (16 * columnBases.getD t 0)) (winsOf d wa wins t) := by
  intro i hi
  have hi' : i < tableWidths.getD t 0 := by simpa [winsOf, nc_width ht] using hi
  have hc := col_lt ht hi'
  rw [columnBases_eq]
  set cb := LeanVM.Protocol.Verifier.globalColumnBases.getD t 0
  have e : ∀ k, off (off wa (16 * cb)) (16 * i + k) = off wa (16 * (cb + i) + k) := fun k => by
    simp only [off]
    rw [add_ofNat_add, Nat.mul_add, Nat.add_assoc]
  simp only [winsOf, List.getElem_map, List.getElem_range]
  refine ⟨?_, ?_⟩
  · have hm : Mapped d (off wa (16 * (cb + i))) 8 := fun j hj => by
      rw [off, add_ofNat_add]
      exact hmap _ (by omega)
    have hlt : wordOf d (off wa (16 * (cb + i))) 8 < 2 ^ 64 := wordOf_lt d _ 8
    have := ProverAsm.Bus.X64.usizeAt_of_wordAt ⟨hm, rfl⟩ hlt
    rw [show (16 * i : Nat) = 16 * i + 0 from rfl, e 0, Nat.add_zero]
    unfold winAddr
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  · rw [e 8]
    have hcs : cb + i < wins.size := by rw [hwa.1]; exact hc
    have := (hwa.2 (cb + i) hcs).1
    rwa [show tableWin wins t i = wins[cb + i] from by
      rw [show tableWin wins t i = wins.getD (cb + i) Win.empty from rfl, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hcs, Option.getD_some]]

/-! ## The context -/

/-- Table `t`'s receiver's bytes the fill reads: `Arith`'s `is_xor` byte for `XOR` (`t = 0`) and `MUL` (`t = 1`);
none for the zero-sized others. -/
def selfTables (t : Nat) : List (Label × List UInt8) :=
  if t = 0 then [(".Lanon.fa7bb112913a791c48da4d7d7df50f96.255", [1])]
  else if t = 1 then [(".Lanon.d74135bdccc798679365a46b1d65ca28.126", [0])] else []

/-- **Table `t`'s fill's arguments** at its call, `d` the memory there: the build's trace, memory, `gpow`
(`gPowers` of the span), instructions and `KECCAK` input lanes, the height `2^{taus[t]}`, table `t`'s windows
(`winsOf`), and the bytes they are read from: the `FillCtx`'s 96 at `1344(%rsp)`, the windows' slices, the
execution's 296 and the trace's blocks, the memory's pages and their `Vec`'s buffer, `gpow`'s buffer (ghost 22),
the instructions (221), the `KECCAK` input lanes (204), the padding row (224) and the receiver's bytes
(`selfTables`). -/
def fa4 [Kraken.Labels] (a : BuildArgs) (M : Model4) (t : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : DataMem) :
    FillArgs where
  trace := a.trace
  bytecodeCount := a.bytecodeCount
  counts := a.counts
  mem := a.mem
  pages := a.pages
  pagesBuf := a.pagesBuf
  gpow := ProverAsm.Model.Witness.Columns.gPowers a.run.span
  prog := a.prog
  inputs := keccakInputsOf a.blocks (stepsOf a)
  height := 2 ^ a.layout.taus.toList.getD t 0
  windows := winsOf d (g 173) M.wins t
  reads q := InRange (Fragment.fragBase m0 + BitVec.ofNat 64 1352) 96 q ∨
    InRange (off (g 173) (16 * columnBases.getD t 0)) (16 * (kindOf t).nCommittedColumns) q ∨
    InRange (proveBuildLoc.exec m0) 296 q ∨ InRegions (traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56)) q ∨
    InRange a.pagesBuf (8 * a.mem.pages.size) q ∨ (∃ p < a.mem.pages.size, InRange (a.pages p) (32 * 2 ^ 16) q) ∨
    InRange (g 22) (8 * a.run.span) q ∨ InRange (g 221) (48 * a.prog.size) q ∨
    InRange (g 204) (8 * (keccakInputsOf a.blocks (stepsOf a)).size) q ∨
    InRange (g 224) (8 * (kindOf t).padding.size) q ∨ InRegions (ProverAsm.Statement.tableRegions (selfTables t)) q

/-- The windows' slices are read from their bytes. -/
theorem windowsAt_agree {d d' : DataMem} {o : BitVec 64} {ws : List (BitVec 64 × Nat)} (h : WindowsAt d o ws)
    (hag : ∀ q, InRange o (16 * ws.length) q → d'.get? q = d.get? q) : WindowsAt d' o ws := fun i hi =>
  ⟨usize_ag hag (h i hi).1 (by omega), usize_ag hag (h i hi).2 (by omega)⟩

/-- The bytes of the build's arguments `fa4` reads (the execution's, the trace's blocks, the memory's pages and their
`Vec`'s buffer, the instructions at `pb`), as at the start `m0`. -/
def ArgReads (a : BuildArgs) (m0 : MachineData) (pb q : BitVec 64) : Prop :=
  InRange (proveBuildLoc.exec m0) 296 q ∨ InRegions (traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56)) q ∨
    InRange a.pagesBuf (8 * a.mem.pages.size) q ∨ (∃ p < a.mem.pages.size, InRange (a.pages p) (32 * 2 ^ 16) q) ∨
    InRange pb (48 * a.prog.size) q

/-- **The context is read from `fa4`'s bytes**: a memory `d'` that agrees with `d` on them holds the `FillCtx` and
the windows' slices; `d` holds the context's words, the padding row, `gpow`, the `KECCAK` input lanes and the
windows' slices, and agrees with the start `m0` on the arguments' bytes (`ArgReads`), where they are. -/
theorem fa4_det [Kraken.Labels] {a : BuildArgs} {M : Model4} {t : Nat} {m0 : MachineData} {g : Nat → BitVec 64}
    {d : DataMem} (hw : CtxWords d (Fragment.fragBase m0 + BitVec.ofNat 64 1352) (kindOf t) (fa4 a M t m0 g d)
      (g 224) (off (proveBuildLoc.exec m0) 56) (proveBuildLoc.exec m0) (g 22) (g 221) (g 204))
    (hpp : KsAt d (g 224) (kindOf t).padding.toList ∧ g 224 ≠ 0 ∧ (g 224).toNat % 8 = 0)
    (htr : TraceAt m0.dmem (off (proveBuildLoc.exec m0) 56) a.trace a.bytecodeCount a.counts)
    (hce : CellsAt m0.dmem (proveBuildLoc.exec m0) a.mem a.pages a.pagesBuf)
    (hpr : ∀ i (h : i < a.prog.size), OpAt m0.dmem (off (g 221) (48 * i)) a.prog[i])
    (h0 : ∀ q, ArgReads a m0 (g 221) q → d.get? q = m0.dmem.get? q)
    (hgp : KsAt d (g 22) (ProverAsm.Model.Witness.Columns.gPowers a.run.span).toList)
    (hin : KsAt d (g 204) (keccakInputsOf a.blocks (stepsOf a)).toList)
    (hwa : WindowsAt d (off (g 173) (16 * columnBases.getD t 0)) (winsOf d (g 173) M.wins t))
    {d' : DataMem} (hag : ∀ p, (fa4 a M t m0 g d).reads p → d'.get? p = d.get? p) :
    FillCtxAt d' (Fragment.fragBase m0 + BitVec.ofNat 64 1352) (kindOf t) (fa4 a M t m0 g d) ∧
      WindowsAt d' (off (g 173) (16 * columnBases.getD t 0)) (fa4 a M t m0 g d).windows := by
  have ag0 : ∀ q, ArgReads a m0 (g 221) q → d'.get? q = m0.dmem.get? q := fun q hq => by
    refine (hag q ?_).trans (h0 q hq)
    rcases hq with hq | hq | hq | hq | hq
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr (.inl hq))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl hq)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))
  refine ⟨fillCtxAt_of (hw.agree fun q hq => hag q (.inl hq)) ⟨ksAt_agree hpp.1 fun i hi => hag _ (.inr (.inr (.inr
    (.inr (.inr (.inr (.inr (.inr (.inr (.inl (inR _ (by simpa using hi)))))))))))), hpp.2⟩
    (traceAt_agree htr fun q hq => ag0 q (hq.elim (fun hq => .inl ?_) fun hq => .inr (.inl hq)))
    (cellsAt_agree hce fun q hq => ag0 q ?_)
    (ksAt_agree hgp fun i hi => hag _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl (inR _ (by
      simpa [fa4, ProverAsm.Model.Witness.Columns.gPowers] using hi))))))))))
    (fun i hi => opAt_agree (hpr i hi) fun q hq => ag0 q (.inr (.inr (.inr (.inr ?_)))))
    (ksAt_agree hin fun i hi => hag _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (inR _ (by
      simpa [fa4] using hi)))))))))))),
    windowsAt_agree hwa fun q hq => hag q (.inr (.inl (by simpa [fa4, winsOf] using hq)))⟩
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    rw [off, add_ofNat_add]
    exact inR _ (by omega)
  · rcases hq with hq | hq | hq
    · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      exact .inl (inR _ (by omega))
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inl hq)))
  · change i < a.prog.size at hi
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    rw [off, add_ofNat_add]
    have : 48 * (i + 1) ≤ 48 * a.prog.size := Nat.mul_le_mul_left _ (by omega)
    exact inR _ (by omega)

end

end ProverAsm.Layout.X64.Build
