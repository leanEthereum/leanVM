module

public import ProverAsm.Layout.FillJob.Tramp.Piece

/-!
# The fills' trampolines: the column loop's edges

After the block's piece (`c730`) the trampoline streams the buffer's columns into the windows, column `c` into window
`c`. This module has the column loop's edges that copy nothing:

- the windows' bookkeeping (`WinOk`): skipping an empty window (`winOk_skip`), a column's bytes all copied
  (`winOk_colDone`), the last column passed (`winOk_task`), a copy of the model's bytes (`winOk_copy`);
- `Ok.edgeB`: an edge writing only the frame below the buffer keeps the memory facts, the windows and the buffer;
- the loop's conditions (`eval_cC`, `eval_cT`, `eval_cW`);
- `c730_step`, into the first column; `Ok.colAdv`, to the next column; `Ok.taskAdv`, to the next task's head;
  `Ok.toExit`, to the epilogue.
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind runRows Buf)
open LeanVM.Parameters (K)

public section

/-! ## The windows written -/

/-- `WinMem` depends on `W` only at the windows of the height's bytes. -/
theorem WinMem.congr {kind : TableKind} {a : FillArgs} {W W' : Nat → Nat → Prop} {dS d : DataMem}
    (h : WinMem kind a W dS d)
    (hW : ∀ i < a.windows.length, (winAt a i).2 ≠ 0 → ∀ o < 8 * a.height, (W i o ↔ W' i o)) :
    WinMem kind a W' dS d := by
  intro i hi hne o ho
  rw [h i hi hne o ho]
  by_cases hw : W i o
  · simp only [hw, (hW i hi hne o ho).1 hw, ↓reduceIte]
  · have hw' : ¬ W' i o := fun h' ↦ hw ((hW i hi hne o ho).2 h')
    simp only [hw, hw', ↓reduceIte]

variable {x : Ctx}

/-- **An empty window**: its column is passed. -/
theorem winOk_skip {t c : Nat} {d : DataMem} (h : WinOk x t c 0 d) (he : (winAt x.a c).2 = 0) :
    WinOk x t (c + 1) 0 d :=
  WinMem.congr h fun i _ hne o _ ↦ by
    have : i ≠ c := fun e ↦ hne (e ▸ he)
    simp only [Ctx.Wr]
    omega

/-- **A column's bytes all copied**: task `t`'s `8 L` bytes of window `c`. -/
theorem winOk_colDone {t c : Nat} {d : DataMem} (h : WinOk x t c (8 * x.L t) d) : WinOk x t (c + 1) 0 d :=
  WinMem.congr h fun i _ _ o ho ↦ by
    have hL : x.L t = min 32 (x.a.height - 32 * t) := rfl
    simp only [Ctx.Wr, hL]
    omega

/-- **The last column passed**: the next task's head. -/
theorem winOk_task {t n : Nat} {d : DataMem} (hlen : x.a.windows.length = n) (h : WinOk x t n 0 d) :
    WinOk x (t + 1) 0 0 d :=
  WinMem.congr h fun i hi _ o _ ↦ by
    simp only [Ctx.Wr]
    omega

/-- **A copy of the model's bytes** into window `c`, its task-`t` bytes `[n, n + len)`, the other bytes of the
windows of the height kept. -/
theorem winOk_copy (hl : FillLayout x.kind x.a) {t c n len : Nat} {d d' : DataMem} (ht : x.cl.start ≤ t)
    (hn : n + len ≤ 256) (hup : 256 * t + n + len ≤ 8 * x.a.height) (h : WinOk x t c n d)
    (hc : c < x.a.windows.length) (hcne : x.a.windows[c].2 ≠ 0)
    (hnew : ∀ j < len, d'.get? (x.a.windows[c].1 + BitVec.ofNat 64 (256 * t + n + j)) =
      some (want x.kind x.a c (256 * t + n + j)))
    (hold : ∀ p, InRegions (fillColRegions x.kind x.a) p →
      (∀ j < len, p ≠ x.a.windows[c].1 + BitVec.ofNat 64 (256 * t + n + j)) → d'.get? p = d.get? p) :
    WinOk x t c (n + len) d' := by
  refine winMem_step hl h hc hcne (lo := 256 * t + n) (up := 256 * t + n + len)
    (fun i o ↦ by simp only [Ctx.Wr]; omega) (fun o h1 h2 ↦ ?_) fun i hi hne o ho hno ↦ ?_
  · have := hnew (o - (256 * t + n)) (by omega)
    rwa [show 256 * t + n + (o - (256 * t + n)) = o by omega] at this
  · refine hold _ (fillColRegions_of hi hne ho hl) fun j hj e ↦ hno ?_
    obtain ⟨e1, e2⟩ := win_unique hl hi hc hne hcne ho (by omega) e
    exact ⟨e1, by omega, by omega⟩

/-! ## The buffer's bytes -/

theorem length_toBytes (w : K) : (K.toBytes w).length = 8 := length_wordBytes8 _

/-- Byte `i` of words laid out as bytes. -/
theorem flatMap_toBytes_getElem? : ∀ (xs : List K) {i : Nat}, i < 8 * xs.length →
    (xs.flatMap K.toBytes)[i]? = some ((K.toBytes (xs.getD (i / 8) 0)).getD (i % 8) 0)
  | [], i, hi => by simp at hi
  | w :: xs, i, hi => by
    rw [List.flatMap_cons]
    by_cases h8 : i < 8
    · rw [List.getElem?_append_left (by rw [length_toBytes]; exact h8), show i / 8 = 0 by omega,
        List.getD_cons_zero, show i % 8 = i by omega, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [length_toBytes]; exact h8), Option.getD_some]
    · rw [List.getElem?_append_right (by rw [length_toBytes]; omega), length_toBytes,
        flatMap_toBytes_getElem? xs (i := i - 8) (by simp at hi; omega),
        show i / 8 = (i - 8) / 8 + 1 by omega, List.getD_cons_succ, show (i - 8) % 8 = i % 8 by omega]

/-- **A buffer's byte**: byte `i` of column `c`. -/
theorem bufAt_get {N : Nat} {d : DataMem} {b : BitVec 64} {B : Buf N} (h : BufAt d b B) {c : Nat} (hc : c < N)
    {i : Nat} (hi : i < 256) :
    d.get? (b + BitVec.ofNat 64 (256 * c + i)) = some ((K.toBytes (B[c].toList.getD (i / 8) 0)).getD (i % 8) 0) := by
  have hr : runRows = 32 := rfl
  have hlen : i < (B[c].toList.flatMap K.toBytes).length := by
    rw [length_ksBytes, Vector.length_toList, hr]; omega
  rw [show 256 * c + i = 8 * runRows * c + i by rw [hr], ← add_add_ofNat, (h c hc).2 i hlen]
  have e := flatMap_toBytes_getElem? B[c].toList (i := i) (by rw [Vector.length_toList, hr]; omega)
  rw [List.getElem?_eq_getElem hlen] at e
  exact e

/-- **The model's byte of a window**, as the buffer of its block holds it. -/
theorem want_eq {kind : TableKind} {a : FillArgs} {c t i : Nat} (hc : c < kind.nCommittedColumns) (hi : i < 256) :
    want kind a c (256 * t + i) =
      (K.toBytes ((blockOut kind a t)[c].toList.getD (i / 8) 0)).getD (i % 8) 0 := by
  unfold want
  rw [show (256 * t + i) / 256 = t by omega, show (256 * t + i) / 8 % 32 = i / 8 by omega,
    show (256 * t + i) % 8 = i % 8 by omega, Vector.getElem?_eq_getElem hc, Option.getD_some]
  simp only [List.getD_eq_getElem?_getD, Vector.getElem?_toList]

/-! ## Values -/

theorem lookup_none {σ : List (Nat × Sym)} {j : Nat} (h : ∀ p ∈ σ, p.1 ≠ j) : σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    have ha : a ≠ j := h (a, b) (by simp)
    simp only [List.lookup, show (j == a) = false from beq_false_of_ne (Ne.symm ha)]
    exact ih fun q hq ↦ h q (by simp [hq])

section
variable [Kraken.Labels]

/-- A ghost `σ` does not set. -/
theorem gOf_var {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : ∀ p ∈ σ, p.1 ≠ j) : gOf σ env j = env.vars j := by
  simp only [gOf, sv, lookup_none h, Option.getD_none]
  rfl

end

theorem beq_toNat (a b : BitVec 64) : (a == b) = decide (a.toNat = b.toNat) := by
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun e ↦ h (BitVec.eq_of_toNat_eq e)
    simp [h, this]

theorem add_one_toNat {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + BitVec.ofNat 64 1).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt h]

theorem neg_add_ofNat {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 64) :
    (0#64 - BitVec.ofNat 64 a) + BitVec.ofNat 64 b = BitVec.ofNat 64 (b - a) := by
  rw [BitVec.zero_sub, BitVec.add_comm, ← BitVec.sub_eq_add_neg]
  exact sub_ofNat hab hb

/-- `a << 3` at 32 bits, `a` below `2 ^ 29`. -/
theorem eval_shl32 [Kraken.Labels] {env : Env} (a : Sym) (h : (a.eval env).toNat < 2 ^ 29) :
    (Sym.bin .shl .W32 a (.lit 3)).eval env = BitVec.ofNat 64 (8 * (a.eval env).toNat) := by
  have hsc : shiftCount .W32 (BitVec.ofNat 64 3) = 3 := by decide
  show BinOp.apply .shl .W32 (a.eval env) (BitVec.ofNat 64 3) = _
  simp only [BinOp.apply, hsc]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.eval env) <<< 3)).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show (a.eval env).toNat < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show (a.eval env).toNat * 2 ^ 3 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show (a.eval env).toNat * 2 ^ 3 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 8 * (a.eval env).toNat < 2 ^ 64 by omega)]
  omega

/-- A byte the environment loads. -/
theorem load_of_byte [Kraken.Labels] {env : Env} {r off v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 1 v) :
    env.load r off 1 = BitVec.ofNat 64 v := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, ← h.2, ProverAsm.Runtime.LibcWitness.wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

section
variable [Kraken.Labels] {O : Offs}

/-- **The column loop's last column**: `cC` is `col + 1 = nCols`. -/
theorem eval_cC {env : Env} (h35 : (env.vars 35).toNat < O.nCols) (hn : O.nCols < 2 ^ 64) :
    (cC O).eval env = decide ((env.vars 35).toNat + 1 = O.nCols) := by
  show (BinOp.apply .add .W64 (env.vars 35) (BitVec.ofNat 64 1) == BitVec.ofNat 64 O.nCols) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [beq_toNat, add_one_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- **The claim's last task**: `cT` is `t + 1 = stop`. -/
theorem eval_cT {env : Env} (h25 : (env.vars 25).toNat + 1 < 2 ^ 64) :
    cT.eval env = decide ((env.vars 25).toNat + 1 = (env.vars 26).toNat) := by
  show (BinOp.apply .add .W64 (env.vars 25) (BitVec.ofNat 64 1) == env.vars 26) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [beq_toNat, add_one_toNat h25]

end

/-! ## Edges -/

section
variable [Host] {O : Offs} {k : Nat}

/-- **An edge writing the frame below the buffer** keeps the memory facts, the windows and the buffer. -/
theorem Ok.edgeB (hx : Ok O x) (hb : BufOk O) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}
    (hA : At2 k x.m0 O.fsz (x.Out O) NoH A P g st) (h0 : (A.regions g)[0]? = some (x.fr O, O.fsz + 8))
    (hm : Match (A.envAt k g st.data) S st'.data) (hw : writesWithin S (limB O) = true)
    {t c n : Nat} (hM : MemOk x st.data) (hW : WinOk x t c n st.data.dmem) {B : Buf x.kind.nCommittedColumns}
    (hB : BufAt st.data.dmem (x.rsp O + BitVec.ofNat 64 O.buf) B) :
    MemOk x st'.data ∧ WinOk x t c n st'.data.dmem ∧ BufAt st'.data.dmem (x.rsp O + BitVec.ofNat 64 O.buf) B := by
  have h0E : (A.envAt k g st.data).regions[0]? = some (x.fr O, O.fsz + 8) := h0
  have hbi := hb.bufIn
  have hlimB : ∀ q ∈ limB O, q.1 = 0 ∧ q.2.2 ≤ O.buf + 8 := fun q hq ↦ by
    simp only [limB, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_refl _⟩
  have hsIn := frameWritesIn h0E hm hA.wf hlimB hw
  have hs : SameOutside st.data.dmem st'.data.dmem (fun a ↦ scratchRet x.m0 x.S a) :=
    hsIn.mono fun _ ⟨_, hi, e⟩ ↦ e ▸ (hx.frameByte (by omega)).1
  obtain ⟨hM', hW'⟩ := hx.stackChange hM hW (hm.kept_ro hA.wf) hs (hm.df.trans hM.df)
  exact ⟨hM', hW', hx.bufKeep hb hB hsIn fun _ h ↦ h⟩

omit [Host] in
theorem limB_ok (hb : BufOk O) : ∀ q ∈ limB O, q.1 = 0 ∧ q.2.2 ≤ O.fsz := fun q hq ↦ by
  have := hb.bufIn
  simp only [limB, List.mem_singleton] at hq; subst hq; exact ⟨rfl, by dsimp only; omega⟩

/-- The column loop's regions: the environment's and the column's entry. -/
theorem Ok.colRegs_ok (hx : Ok O x) {c : Nat} (hc : c < O.nCols) :
    ∀ q ∈ envRegs O x ++ [colReg x c], RegOk O x q := fun q hq ↦ by
  rcases List.mem_append.mp hq with h | h
  · exact hx.envRegs_ok q h
  · rw [List.mem_singleton.mp h]; exact hx.colReg_ok hc

theorem roC_ok {c : Nat} : ∀ r, 0 < r → r ≤ (envRegs O x ++ [colReg x c]).length → r ∈ roC := fun r h1 h2 ↦ by
  have h2' : r ≤ 7 := by simpa [envRegs] using h2
  simp only [roC, List.mem_cons, List.not_mem_nil, or_false]; omega

theorem roT_ok : ∀ r, 0 < r → r ≤ (envRegs O x).length → r ∈ roT := fun r h1 h2 ↦ by
  have h2' : r ≤ 6 := by simpa [envRegs] using h2
  simp only [roT, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- The aliases of a column's cut. -/
theorem colCut_aliases {c : Cut2} (hal : c.aliases = envAliases ++ colAliases) {g : Nat → BitVec 64}
    {d : MachineData} {col : Nat}
    (hreg : c.regions g = (x.fr O, O.fsz + 8) :: (envRegs O x ++ [colReg x col])) (hg : RegG O x g)
    (h35 : g 35 = BitVec.ofNat 64 col) (h36 : g 36 = x.y.wo + BitVec.ofNat 64 (16 * col)) :
    ∀ q ∈ c.aliases, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hal] at hq
  rcases List.mem_append.mp hq with h | h
  · exact envAliases_ok hreg hg q h
  · exact colAliases_ok hreg hg h35 h36 q h

/-- **Into the first column**: from the piece's end, column `0` with nothing of it copied. -/
theorem c730_step {code : List Directive} (hp : Placed code k) (hw : WalksOk O code (jumpTable code))
    (hb : BufOk O) (hx : Ok O x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 O.fsz (x.Out O) NoH (c730 O) (P730 O x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 O.fsz (x.Out O) NoH (c761 O) (P761 O x) g' st' ∧
      g' 25 = g 25 ∧ col g' = 0) st := by
  obtain ⟨⟨hR, hT, hM, hW⟩, hG, hBuf⟩ := hA.p
  obtain ⟨S, hrun, hok⟩ := hw.w730
  have hreg := regions_rsT (c := c730 O) rfl hR
  have h0 : ((c730 O).regions g)[0]? = some (x.fr O, O.fsz + 8) := by rw [hreg]; rfl
  refine At2.walk hp hA hrun ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  set E := (c730 O).envAt k g st.data with hE
  have h0E : E.regions[0]? = some (x.fr O, O.fsz + 8) := h0
  obtain ⟨hM', hW', hBuf'⟩ := hx.edgeB hb hA h0 hm (edgeOk2_writes hok) hM hW hBuf
  have hg' : ∀ j, j < 35 → gOf (σC0 O) E j = g j := fun j hj ↦ by
    refine (gOf_var fun p hp ↦ ?_).trans rfl
    simp only [σC0, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  set g' := gOf (σC0 O) E with hg'def
  have hR' : RegG O x g' := by
    obtain ⟨h17, h18, h5, h20, h21, h22, h23, h24, h26⟩ := hR
    simp (disch := decide) only [RegG, BaseG, hg']
    exact ⟨h17, h18, h5, h20, h21, h22, h23, h24, h26⟩
  have hT' : TaskG x g' := by simp (disch := decide) only [TaskG, hg']; exact hT
  have e25 : g' 25 = g 25 := hg' 25 (by decide)
  have tlt := hx.task_lt hT.2.1
  have hrr : runRows = 32 := rfl
  rw [hrr] at tlt
  have hhn : x.a.height < 2 ^ 64 := hx.inv.1.2.2.2.2.2.1.1
  have hL : x.L (g 25).toNat = min 32 (x.a.height - 32 * (g 25).toNat) := rfl
  have h35 : g' 35 = BitVec.ofNat 64 0 := rfl
  have h36 : g' 36 = x.y.wo + BitVec.ofNat 64 (16 * 0) := by
    rw [show g' 36 = g 24 from rfl, hR.2.2.2.2.2.2.2.1]; simp
  have h37 : g' 37 = x.rsp O + BitVec.ofNat 64 (O.buf + 32 + 256 * 0) := by
    show (Sym.ptr 0 (O.buf + 40)).eval E = _
    rw [show ((O.buf : Int) + 40) = ((O.buf + 40 : Nat) : Int) by push_cast; rfl, eval_ptr h0E, Ctx.rsp,
      show (8#64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
    congr 2
    omega
  have h38 : g' 38 = BitVec.ofNat 64 (8 * x.L (g 25).toNat) := by
    have hrem : remS'.eval E = BitVec.ofNat 64 (x.a.height - 32 * (g 25).toNat) := by
      show BinOp.apply .add .W64 (g 28) (g 32) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hT.2.2.2.1, hG.1]
      exact neg_add_ofNat (by omega) hhn
    have hite : Sym.eval E (.ite (.not (.cmp .ult .W64 remS' (.lit 32))) (.lit 32) remS') =
        BitVec.ofNat 64 (min 32 (x.a.height - 32 * (g 25).toNat)) := by
      simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64]
      rw [hrem, eval_min32 (by omega)]
    show (Sym.bin .shl .W32 (.ite (.not (.cmp .ult .W64 remS' (.lit 32))) (.lit 32) remS') (.lit 3)).eval E = _
    rw [eval_shl32 _ (by rw [hite, BitVec.toNat_ofNat]; omega), hite, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), hL]
  have h39 : g' 39 = BitVec.ofNat 64 (8 * x.L (g 25).toNat) := by
    show (Sym.bin .shl .W64 (.var 33) (.lit 3)).eval E = _
    rw [eval_shl _ (by decide), show (Sym.var 33).eval E = g 33 from rfl, hG.2, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by rw [hL]; omega)]
    rfl
  have hC : ColG O x g' := ⟨by rw [h35]; exact hx.colsPos, h36, h37, by rw [e25]; exact h38, by rw [e25]; exact h39⟩
  have hreg' := regions_rsC (c := c761 O) rfl hR' h36
  have hW'' : WinOk x (tk g') (col g') 0 st'.data.dmem := by
    rw [show tk g' = tk g by simp only [tk, e25], show col g' = 0 by simp only [col, h35]; rfl]; exact hW'
  have hBuf'' : BufAt st'.data.dmem (x.rsp O + BitVec.ofNat 64 O.buf) (blockOut x.kind x.a (tk g')) := by
    rw [show tk g' = tk g by simp only [tk, e25]]; exact hBuf'
  refine .done _ ⟨g', hx.next (B := c761 O) (σ := σC0 O) hA hm hpc (p := 7) (by decide) hok (limB_ok hb) h0
    (fun q hq ↦ by simpa [c730, base] using hq) rfl rfl hreg' (hx.colRegs_ok hx.colsPos) roC_ok
    (colCut_aliases rfl hreg' hR' h35 h36) rfl
    ⟨hR', hT', hC, hM', hW'', hBuf''⟩,
    e25, by simp only [col, h35]; rfl⟩

end

end

end ProverAsm.Contract.Layout.FillTramp
