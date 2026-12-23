module

public import ProverAsm.Layout.FillJob.Tramp.Col

/-!
# The fills' trampolines: leaving a column

From a column's head (`c761`, its window empty) or the end of its copy (`c755`), at column `c` of task `t`, the
windows done through column `c` (`ColAt`):

- `Ok.colAdv`: the next column's head (`σC`);
- `Ok.taskAdv`: after the last column, the next task's head (`σN`);
- `Ok.toExit`: after the last column of the claim's last task, the epilogue (`c814`).
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind runRows Buf)

public section

theorem neg_step {a s c : Nat} (hc : BitVec.ofNat 64 c = 0#64 - BitVec.ofNat 64 s) :
    BitVec.ofNat 64 c + (0#64 - BitVec.ofNat 64 a) = 0#64 - BitVec.ofNat 64 (a + s) := by
  rw [hc, BitVec.zero_sub, BitVec.zero_sub, BitVec.zero_sub, BitVec.ofNat_add, BitVec.neg_add, BitVec.add_comm, BitVec.sub_eq_add_neg]

theorem ofNat_toNat64 (a : BitVec 64) : a = BitVec.ofNat 64 a.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Kraken.Labels]

/-- **The facts at a column's cut** that leaving it uses: column `c` of task `t` done. -/
structure ColAt (O : Offs) (x : Ctx) (A : Cut2) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rs : A.rs = rsC O
  dirty : A.dirty = [(0, 0, O.fsz)]
  R : RegG O x g
  T : TaskG x g
  C : ColG O x g
  M : MemOk x d
  W : WinOk x (tk g) (col g + 1) 0 d.dmem
  buf : BufAt d.dmem (x.rsp O + BitVec.ofNat 64 O.buf) (blockOut x.kind x.a (tk g))

variable {O : Offs} {x : Ctx}

theorem Ok.nCols_lt (hx : Ok O x) (hb : BufOk O) : O.nCols < 2 ^ 56 := by
  have := hb.bufIn; have := hx.frame_ok.1; unfold NoWrap at this; omega

theorem Ok.stop_lt (hx : Ok O x) : x.cl.stop < 2 ^ 64 := by rw [← hx.rdx]; exact BitVec.isLt _

/-- The leaves' last-column condition, at a column's cut. -/
theorem Ok.lastCol (hx : Ok O x) (hb : BufOk O) {g : Nat → BitVec 64} (hC : ColG O x g) {env : Env}
    (hv : env.vars = g) : (cC O).eval env = decide (col g + 1 = O.nCols) := by
  have := hx.nCols_lt hb
  rw [eval_cC (by rw [hv]; exact hC.1) (by omega), hv]

/-- The leaves' last-task condition, at a column's cut. -/
theorem Ok.lastTask (hx : Ok O x) {g : Nat → BitVec 64} (hR : RegG O x g) (hT : TaskG x g) {env : Env}
    (hv : env.vars = g) : cT.eval env = decide (tk g + 1 = x.cl.stop) := by
  have := hx.stop_lt
  have h2 := hT.2.1
  rw [eval_cT (by rw [hv]; omega), hv, hR.2.2.2.2.2.2.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]

end

section
variable [Host] {O : Offs} {x : Ctx} {k : Nat}

/-- **To the next column's head.** -/
theorem Ok.colAdv (hx : Ok O x) (hb : BufOk O) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}
    (hA : At2 k x.m0 O.fsz (x.Out O) NoH A P g st) (hc : ColAt O x A g st.data)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + O.i761))
    (hok : edgeOk2 σC A (c761 O) 7 S (limB O) = true) (hcc : col g + 1 < O.nCols) :
    At2 k x.m0 O.fsz (x.Out O) NoH (c761 O) (P761 O x) (gOf σC (A.envAt k g st.data)) st' ∧
      tk (gOf σC (A.envAt k g st.data)) = tk g ∧ col (gOf σC (A.envAt k g st.data)) = col g + 1 := by
  obtain ⟨hrs, hd, hR, hT, hC, hM, hW, hBuf⟩ := hc
  have hreg := regions_rsC hrs hR hC.2.1
  have h0 : (A.regions g)[0]? = some (x.fr O, O.fsz + 8) := by rw [hreg]; rfl
  set E := A.envAt k g st.data with hE
  obtain ⟨hM', hW', hBuf'⟩ := hx.edgeB hb hA h0 hm (edgeOk2_writes hok) hM hW hBuf
  have hg' : ∀ j, (j < 35 ∨ 37 < j) → gOf σC E j = g j := fun j hj ↦ by
    refine (gOf_var fun p hp ↦ ?_).trans rfl
    simp only [σC, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> dsimp only <;> omega
  set g' := gOf σC E with hg'def
  have hR' : RegG O x g' := by
    obtain ⟨h17, h18, h5, h20, h21, h22, h23, h24, h26⟩ := hR
    simp (disch := decide) only [RegG, BaseG, hg']
    exact ⟨h17, h18, h5, h20, h21, h22, h23, h24, h26⟩
  have hT' : TaskG x g' := by simp (disch := decide) only [TaskG, hg']; exact hT
  have e25 : g' 25 = g 25 := hg' 25 (by decide)
  have hn := hx.nCols_lt hb
  have hcl := hC.1
  have ecol : col g = (g 35).toNat := rfl
  have hc64 : col g + 1 < 2 ^ 64 := by omega
  have h35v : (Sym.bin .add .W64 (.var 35) (.lit 1)).eval E = BitVec.ofNat 64 (col g + 1) := by
    show BinOp.apply .add .W64 (g 35) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [add_one_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64, ecol]
  have h35 : g' 35 = BitVec.ofNat 64 (col g + 1) := h35v
  have hcol' : col g' = col g + 1 := by
    show (g' 35).toNat = _
    rw [h35, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]
  have h36 : g' 36 = x.y.wo + BitVec.ofNat 64 (16 * (col g + 1)) := by
    show BinOp.apply .add .W64 (g 24) ((Sym.bin .shl .W64 (.bin .add .W64 (.var 35) (.lit 1)) (.lit 4)).eval E) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [eval_shl _ (by decide), h35v, hR.2.2.2.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]
    rfl
  have h37 : g' 37 = x.rsp O + BitVec.ofNat 64 (O.buf + 32 + 256 * (col g + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 256) (g 37) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hC.2.2.1, BitVec.add_comm, add_add_ofNat,
      show O.buf + 32 + 256 * (g 35).toNat + 256 = O.buf + 32 + 256 * (col g + 1) by omega]
  have hC' : ColG O x g' := ⟨show col g' < O.nCols by omega, by rw [← hcol'] at h36; exact h36,
    by rw [← hcol'] at h37; exact h37, by rw [e25, hg' 38 (by decide)]; exact hC.2.2.2.1,
    by rw [e25, hg' 39 (by decide)]; exact hC.2.2.2.2⟩
  have htk : tk g' = tk g := by simp only [tk, e25]
  have h36' : g' 36 = x.y.wo + BitVec.ofNat 64 (16 * col g') := by rw [hcol']; exact h36
  have h35' : g' 35 = BitVec.ofNat 64 (col g') := by rw [hcol']; exact h35
  have hreg' := regions_rsC (c := c761 O) rfl hR' h36'
  refine ⟨hx.next (B := c761 O) (σ := σC) hA hm hpc (p := 7) (by decide) hok (limB_ok hb) h0
    (fun q hq ↦ by rw [hd] at hq; exact List.mem_singleton.mp hq) rfl rfl hreg'
    (hx.colRegs_ok (by rw [hcol']; exact hcc)) roC_ok (colCut_aliases rfl hreg' hR' h35' h36') rfl
    ⟨hR', hT', hC', hM', by rw [htk, hcol']; exact hW', by rw [htk]; exact hBuf'⟩, htk, hcol'⟩

/-- The windows after a task's last column. -/
theorem Ok.winLast (hx : Ok O x) {t c : Nat} {d : DataMem} (hlast : c + 1 = O.nCols) (h : WinOk x t (c + 1) 0 d) :
    WinOk x (t + 1) 0 0 d :=
  winOk_task (n := c + 1) (by rw [hlast, hx.nCols]; exact hx.inv.2.2.2.1) h

/-- **To the next task's head.** -/
theorem Ok.taskAdv (hx : Ok O x) (hb : BufOk O) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}
    (hA : At2 k x.m0 O.fsz (x.Out O) NoH A P g st) (hc : ColAt O x A g st.data)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + O.i47))
    (hok : edgeOk2 σN A (c47 O) 7 S (limB O) = true) (hlast : col g + 1 = O.nCols)
    (hnext : tk g + 1 < x.cl.stop) :
    At2 k x.m0 O.fsz (x.Out O) NoH (c47 O) (P47 O x) (gOf σN (A.envAt k g st.data)) st' ∧
      tk (gOf σN (A.envAt k g st.data)) = tk g + 1 := by
  obtain ⟨hrs, hd, hR, hT, hC, hM, hW, hBuf⟩ := hc
  have hreg := regions_rsC hrs hR hC.2.1
  have h0 : (A.regions g)[0]? = some (x.fr O, O.fsz + 8) := by rw [hreg]; rfl
  set E := A.envAt k g st.data with hE
  obtain ⟨hM', hW', -⟩ := hx.edgeB hb hA h0 hm (edgeOk2_writes hok) hM hW hBuf
  have hg' : ∀ j, j ≠ 25 → j < 27 → gOf σN E j = g j := fun j h1 h2 ↦ by
    refine (gOf_var fun p hp ↦ ?_).trans rfl
    simp only [σN, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  set g' := gOf σN E with hg'def
  have hR' : RegG O x g' := by
    obtain ⟨h17, h18, h5, h20, h21, h22, h23, h24, h26⟩ := hR
    simp (disch := decide) only [RegG, BaseG, hg']
    exact ⟨h17, h18, h5, h20, h21, h22, h23, h24, h26⟩
  obtain ⟨hs, hlt, h27, h28, h29, h30, h31⟩ := hT
  have tlt := hx.task_lt hnext
  have hrr : runRows = 32 := rfl
  rw [hrr] at tlt
  have hhn : x.a.height < 2 ^ 64 := hx.inv.1.2.2.2.2.2.1.1
  have e25 : g' 25 = BitVec.ofNat 64 ((g 25).toNat + 1) := by
    show BinOp.apply .add .W64 (g 25) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [ofNat_toNat64 (g 25), ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have etk : tk g = (g 25).toNat := rfl
  have hst := hx.stop_lt
  have htk' : (g' 25).toNat = (g 25).toNat + 1 := by
    rw [e25, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htk : tk g' = tk g + 1 := htk'
  have hT' : TaskG x g' := by
    refine ⟨by rw [htk']; omega, by rw [htk']; omega, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [htk']
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 27) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h27, ← BitVec.ofNat_add]; congr 1; omega
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (g 28) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h28, neg_step (s := 32) (by decide)]; congr 2
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 256) (g 29) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h29, ← BitVec.ofNat_add]; congr 1; omega
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551360) (g 30) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h30, neg_step (s := 256) (by decide)]; congr 2
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 256) (g 31) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h31, ← BitVec.ofNat_add]; congr 1; omega
  have hreg' := regions_rsT (c := c47 O) rfl hR'
  refine ⟨hx.next (B := c47 O) (σ := σN) hA hm hpc (p := 7) (by decide) hok (limB_ok hb) h0
    (fun q hq ↦ by rw [hd] at hq; exact List.mem_singleton.mp hq) rfl rfl hreg' hx.envRegs_ok roT_ok
    (fun q hq ↦ envAliases_ok (E := []) (by rw [List.append_nil]; exact hreg') hR' q (by simpa [c47, base] using hq))
    rfl ⟨hR', hT', hM', by rw [htk]; exact hx.winLast hlast hW'⟩, htk⟩

/-- **To the epilogue**, after the claim's last task's last column. -/
theorem Ok.toExit (hx : Ok O x) (hb : BufOk O) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}
    (hA : At2 k x.m0 O.fsz (x.Out O) NoH A P g st) (hc : ColAt O x A g st.data)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + O.i814))
    (hok : edgeOk2 [] A (c814 O) 7 S (limB O) = true) (hlast : col g + 1 = O.nCols)
    (hend : tk g + 1 = x.cl.stop) :
    At2 k x.m0 O.fsz (x.Out O) NoH (c814 O) (P814 x) (gOf [] (A.envAt k g st.data)) st' := by
  obtain ⟨hrs, hd, hR, hT, hC, hM, hW, hBuf⟩ := hc
  have hreg := regions_rsC hrs hR hC.2.1
  have h0 : (A.regions g)[0]? = some (x.fr O, O.fsz + 8) := by rw [hreg]; rfl
  obtain ⟨hM', hW', -⟩ := hx.edgeB hb hA h0 hm (edgeOk2_writes hok) hM hW hBuf
  have hR' : RegG O x (gOf [] (A.envAt k g st.data)) := hR
  have hreg' := regions_rsT (c := c814 O) rfl hR'
  refine hx.next (B := c814 O) (σ := []) hA hm hpc (p := 7) (by decide) hok (limB_ok hb) h0
    (fun q hq ↦ by rw [hd] at hq; exact List.mem_singleton.mp hq) rfl rfl hreg' hx.envRegs_ok roT_ok
    (fun q hq ↦ by cases hq) rfl ⟨hM', ?_⟩
  rw [← hend]
  exact hx.winLast hlast hW'

end

end

end ProverAsm.Contract.Layout.FillTramp
