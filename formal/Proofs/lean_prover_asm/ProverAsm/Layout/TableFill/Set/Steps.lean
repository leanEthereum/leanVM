module

public import ProverAsm.Layout.TableFill.Set.Walks
public import ProverAsm.Layout.TableFill.Tls
public import ProverAsm.Layout.FillJob.Block.Buf

/-!
# `SetTable::fill`: from the head to `__tls_get_addr`'s return

`toJ`: from the head, the run reaches a stop or the windows' checks' end (`cJ`) with every window tested
(`WinSite.headStep`, then `WinSite.chain`). `toT`: from `cJ`, `__tls_get_addr`'s return (`cT`, `tls_call`), the
thread's block in ghost `63`; the padding row's `panic_bounds_check` unreachable (the padding row `8` words long).
Memory since the entry is the call's stack and the bytes the fill writes (`MemAt`) all the way. The ghosts: the trace's rows' count and its rows' word's
address from the head on (`GX`), the padding row's words and the tasks' count at `cT` (`GT`); `TP`, the facts at `cT`.
-/

namespace ProverAsm.Layout.TableFill.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Contract.Layout
open ProverX64V3Clmul.Witness.TableFill (code)
open ProverAsm.Model.Witness.Tables (runRows)

@[expose] public section

section
variable [Kraken.Labels]

/-- **The trace's ghosts** from the head on: the table's rows' count (`61`), the trace's rows' word's address
(`62`, the closure's second word). -/
def GX (c : Call) (g : Nat → BitVec 64) : Prop :=
  g 61 = BitVec.ofNat 64 c.a.trace.set.size ∧
    ∃ ta : BitVec 64, UsizeAt c.m0.dmem (off c.ctx 24) ta.toNat ∧ g 62 = BitVec.ofNat 64 64 + ta

/-- **The ghosts at `__tls_get_addr`'s return**: the padding row's words (`80 + j`), the tasks' count (`64`). -/
def GT (c : Call) (g : Nat → BitVec 64) : Prop :=
  (∀ j < 8, g (80 + j) = kWord (c.kind.padding.getD j 0)) ∧
    g 64 = BitVec.ofNat 64 ((c.a.height + runRows - 1) / runRows)

/-- **The facts at `__tls_get_addr`'s return** (`cT`). -/
def TP (c : Call) (Sr : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  AfterTls c Sr 63 g d ∧ WinsP W.G c 8 none g ∧ GX c g ∧ GT c g

/-- The ghosts after `__tls_get_addr`'s call but its result and those `σJ` sets. -/
theorem gC_J {env : Env} {d : MachineData} {j : Nat} (h63 : j ≠ 63) :
    gC σJ [(.rax, 63)] [] env d j = (sv σJ j).eval env := by
  have h : ([(Reg64.rax, 63)] : List (Reg64 × Nat)).find? (fun q => q.2 == j) = none := by
    simp only [List.find?_cons, List.find?_nil]
    rw [show ((63 : Nat) == j) = false from by simp; omega]
  simp only [gC, h, List.find?_nil]

omit [Kraken.Labels] in
theorem sv_J_pad {j : Nat} (hj : j < 8) : sv σJ (80 + j) = .load 9 (8 * j) 8 := by
  interval_cases j <;> rfl

omit [Kraken.Labels] in
theorem sv_J_other {j : Nat} (h64 : j ≠ 64) (h80 : j < 80 ∨ 88 ≤ j) : sv σJ j = .var j := by
  unfold sv
  rw [lookup_none fun q hq => ?_]
  · rfl
  simp only [σJ, List.mem_cons, List.mem_map, List.mem_range] at hq
  rcases hq with rfl | ⟨i, hi, rfl⟩
  · exact Ne.symm h64
  · show 80 + i ≠ j
    omega

/-- The ghosts `σJ` and the result leave: the head's, the windows', the trace's. -/
theorem gJ_keep {env : Env} {d : MachineData} {j : Nat} (h63 : j ≠ 63) (h64 : j ≠ 64) (h80 : j < 80 ∨ 88 ≤ j) :
    gC σJ [(.rax, 63)] [] env d j = env.vars j := by
  rw [gC_J h63, sv_J_other h64 h80]
  rfl

/-- **The tasks' count** of a height `h`: `⌈h / 32⌉`. -/
theorem tasks_eval {env : Env} {h : Nat} (hh : h < 2 ^ 64) (hv : env.vars 60 = BitVec.ofNat 64 h) :
    tasksS.eval env = BitVec.ofNat 64 ((h + runRows - 1) / runRows) := by
  have hs : (Sym.bin .shr .W64 (.var 60) (.lit 5)).eval env = BitVec.ofNat 64 (h / 2 ^ 5) := by
    show BinOp.apply .shr .W64 (env.vars 60) (BitVec.ofNat 64 5) = _
    rw [hv, ProverX64V3Clmul.Trace.shr_apply hh 5 (by decide)]
  have hm : (Sym.bin .and .W32 (.un .trunc .W32 (.var 60)) (.lit 31)).eval env = BitVec.ofNat 64 (h % 32) := by
    show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (env.vars 60)) (BitVec.ofNat 64 31) = _
    rw [hv]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
      Width.bits]
    rw [show (31 % 2 ^ 64 % 2 ^ 32 : Nat) = 2 ^ 5 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hc : (SBool.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 (.var 60)) (.lit 31)) (.lit 1)).eval env =
      decide (h % 32 < 1) := by
    show CmpOp.apply .ult .W64 _ (BitVec.ofNat 64 1) = _
    rw [hm, ProverX64V3Clmul.Trace.ult_apply (by omega) (by decide)]
  have e : tasksS.eval env = BinOp.apply .sub .W64 (BinOp.apply .sub .W64
      ((Sym.bin .shr .W64 (.var 60) (.lit 5)).eval env) (BitVec.ofNat 64 18446744073709551615))
      (if (SBool.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 (.var 60)) (.lit 31)) (.lit 1)).eval env
        then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) := rfl
  rw [e, hs, hc]
  apply BitVec.eq_of_toNat_eq
  have hq : h / 2 ^ 5 < 2 ^ 59 := by omega
  by_cases h0 : h % 32 < 1
  · simp only [h0, decide_true, ↓reduceIte, BinOp.apply, ext, low, BitVec.toNat_setWidth,
      BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, runRows]
    omega
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, BinOp.apply, ext, low,
      BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, runRows]
    omega

end

section
variable [Host] {k : Nat} {c : Call} (he : Entry c) (hk : c.kind = .set) (hS : O.fsz ≤ c.S)
include he hk hS

omit [Host] he hS in
theorem pad_size : c.kind.padding.size = 8 := by rw [hk]; rfl

/-- **The trace's ghosts at the head**, from the head's walk's `xH`. -/
theorem gx_head {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) head P g st) (g' : Nat → BitVec 64)
    (hx : ∀ q ∈ W.xH, g' q.1 = q.2.eval (W.head.envAt k g st.data)) : GX c g' := by
  obtain ⟨ta, hta, htr⟩ := he.ctxAt.2.1
  have hrows : UsizeAt c.m0.dmem (off (off ta 64) 24) c.a.trace.set.size := htr.2.2.1.2.1
  have hAd : ∀ q ∈ head.dirty, q = (0, 0, O.fsz) ∨ q = (10, 0, 8) := fun q hq => by
    simp [head, c1] at hq; exact .inl hq
  let env := head.envAt k g st.data
  have hl1 : env.load 1 24 8 = ta := by
    rw [ctx_word he hS hA rfl rfl hAd (by decide) hta, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hal := hA.m.aliases (.load 1 24 8) 8 (-(O.rowsLen : Int)) rfl
  have hb8 : env.base 8 = off (off ta 64) 24 := by
    have e : (Sym.load 1 24 8).eval env = env.load 1 24 8 := rfl
    rw [e, hl1] at hal
    rw [hal, off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofInt 64 _)]
    rw [show BitVec.ofInt 64 (-(O.rowsLen : Int)) + BitVec.ofNat 64 64 + BitVec.ofNat 64 24 = 0#64 by decide,
      BitVec.add_zero]
  have hl8 : env.load 8 0 8 = BitVec.ofNat 64 c.a.trace.set.size := by
    refine load_usize (by rw [hb8, BitVec.add_zero]) (fun i hi => ?_) hrows
    have hrd := he.rowsReads ta hta i hi
    rw [hk] at hrd
    have ea : off (off ta 64) 24 + BitVec.ofNat 64 i = off ta (traceRowsOff .set + 24 + i) := by
      simp only [off, addr_add]; rfl
    rw [ea]
    refine reads_eq he hS hA rfl rfl hAd hrd ?_
    rw [← ea]
    exact usize_mapped hrows i hi
  refine ⟨?_, ta, hta, ?_⟩
  · rw [hx (61, .load 8 0 8) (by simp [W])]
    exact hl8
  · rw [hx (62, .bin .add .W64 (.lit 64) (.load 1 24 8)) (by simp [W])]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (env.load 1 24 8) = _
    rw [hl1, ProverX64V3Clmul.Trace.add_apply]

/-- **The padding row's word `j`** at a cut with the head's regions, aliases and dirty ranges. -/
theorem pad_load {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st) (hsh : HeadShape O A) {j : Nat} (hj : j < 8) :
    (A.envAt k g st.data).load 9 (8 * j) 8 = kWord (c.kind.padding.getD j 0) := by
  obtain ⟨⟨pp, ⟨-, -, hpp, -⟩, hks⟩, -⟩ := he.ctxAt
  let env := A.envAt k g st.data
  have hl8 : env.load 1 8 8 = pp := by
    rw [ctx_word he hS hA hsh.rs hsh.al hsh.dirty (by decide) hpp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hal := hA.m.aliases (.load 1 8 8) 9 0 (by rw [show A.S.aliases = A.aliases from rfl, hsh.al]; rfl)
  have hb9 : env.base 9 = pp := by
    have e : (Sym.load 1 8 8).eval env = env.load 1 8 8 := rfl
    rw [e, hl8, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at hal
    exact hal.symm
  have hsz := pad_size (c := c) hk
  have hjl : j < c.kind.padding.toList.length := by rw [Array.length_toList, hsz]; exact hj
  have hget : c.kind.padding.getD j 0 = c.kind.padding.toList[j] := by
    rw [Array.getElem_toList]; simp [Array.getD, show j < c.kind.padding.size by rw [hsz]; exact hj]
  rw [hget]
  refine ProverAsm.Layout.FillJob.Block.load8_of_bytes fun u hu => ?_
  have hb := (ProverAsm.Layout.FillJob.Block.ksAt_iff hks.1).mp hks j hjl u hu
  rw [hb9]
  have ea : pp + BitVec.ofNat 64 (8 * j + u) = off pp (8 * j + u) := rfl
  rw [ea] at hb ⊢
  refine (reads_eq he hS hA hsh.rs hsh.al hsh.dirty (he.padReads pp hpp _ (by rw [hsz]; omega)) ?_).trans hb
  rw [hb]; rfl

/-- `GX` and memory since the entry, across the windows' edges. -/
theorem gx_stable : XStable O c W.G (fun g d => MemAt c d ∧ GX c g) := by
  intro g g' d d' hg hfs ⟨hm, h61, ta, hta, h62⟩
  have hn : c.n = 8 := by simp [Call.n, hk, ProverAsm.Model.Witness.Tables.TableKind.nCommittedColumns]
  have keep : ∀ i, 60 < i → i < 70 → i ≠ 50 + 8 → g' i = g i := fun i h1 h2 _ => hg i fun j hj => by
    rw [hn] at hj; simp only [W]; omega
  refine ⟨MemAt.step he hS hm hfs, by rw [keep 61 (by decide) (by decide) (by decide), h61], ta, hta, ?_⟩
  rw [keep 62 (by decide) (by decide) (by decide), h62]

end

variable [Host] {k : Nat} {c : Call} (he : Entry c) (hk : c.kind = .set) (hS : O.fsz ≤ c.S)
  (hp : Placed code k)
include he hk hS hp

omit [Host] he hS hp in
theorem n_eq : c.n = 8 := by simp [Call.n, hk, ProverAsm.Model.Witness.Tables.TableKind.nCommittedColumns]

omit [Host] he hS hp in
theorem offsOk : OffsOk O c := ⟨by rw [n_eq hk]; rfl, by decide, by rw [hk]; rfl, by rw [hk]; rfl⟩

omit he hk hS in
/-- The stop calls' sites reach a stop. -/
theorem stop_sites : ∀ d ∈ stops, ∀ st : MachineState, st.pc = Host.addrOf (k + d) → 8 ≤ (rspOf st.data).toNat →
    Mapped st.data.dmem (rspOf st.data - 8#64) 8 → Eventually (step1 Host.exe) AtStop st :=
  fun d hd _ hpc h8 hmap => stop_site hp (List.all_eq_true.mp stops_ok d hd) hpc h8 hmap

/-- **From the head to the windows' checks' end**. -/
theorem toJ {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) head P g st) (hmem : MemAt c st.data) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cJ
      (fun g d => WinsP W.G c 8 none g ∧ MemAt c d ∧ GX c g) g' st') st := by
  have hn : W.n = c.n := (n_eq hk).symm
  have hG : W.G.Ok c.n := by rw [n_eq hk]; decide
  refine Eventually.bind (W.headStep he hS W_ok hn hG (offsOk hk).rows hp headWalk (stop_sites hp)
    (X := fun g d => MemAt c d ∧ GX c g) hA
    fun g' d hx hfs => ⟨MemAt.step he hS hmem hfs, gx_head he hk hS hA g' hx⟩) fun st1 h => ?_
  rcases h with h | ⟨ne, g1, h⟩
  · exact .done _ (.inl h)
  · exact W.chain he hS W_ok hn hG hp walks (stop_sites hp) (gx_stable he hk hS) 7 1 ne g1
      st1 rfl (by decide) (by decide) h

/-- **From the windows' checks' end to `__tls_get_addr`'s return**: ghost `63` the thread's block. -/
theorem toT {Sr : Nat} (hSr : Sr + O.fsz ≤ c.S) (htls : TlsGetAddrSpec c.rt Sr c.tb)
    (hplt : PltJmp "__tls_get_addr") {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cJ (fun g d => WinsP W.G c 8 none g ∧ MemAt c d ∧ GX c g)
      g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cT
      (TP c Sr) g' st') st := by
  have hsh : HeadShape O cJ := ⟨rfl, rfl, rfl, fun q hq => by simp [cJ] at hq; exact .inl hq⟩
  have hTsh : HeadShape O cT := ⟨rfl, rfl, rfl, fun q hq => by
    simp only [cT, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq⟩
  obtain ⟨hW, -, h61, ta, hta, h62⟩ := hA.p
  have hW8 : ∀ i < 8, WinDone W.G c g i := hW.2.1
  have hh : c.a.height < 2 ^ 64 := he.ctxAt.2.2.2.2.2.2.1
  refine hA.walk hp wJ ⟨trivial, show (Host.addrOf (k + 266)).toBitVec = _ from rfl, trivial⟩ ⟨fun st1 hl => ?_, fun st1 hl => ?_, trivial⟩
  · -- the padding row's `panic_bounds_check` (571): its leaf's condition, the padding row shorter than `8`, is false
    obtain ⟨-, hcs, -⟩ := hl
    exfalso
    have hv := condOk_eval hcs (v := true) (b := (SBool.cmp .ult .W64 (.load 1 16 8) (.lit 7)).or
      (.cmp .eq .W64 (.load 1 16 8) (.lit 7))) (by decide)
    obtain ⟨⟨pp, ⟨-, -, -, hlen, -⟩, -⟩, -⟩ := he.ctxAt
    have hl16 := ctx_word he hS hA hsh.rs hsh.al hsh.dirty (by decide) hlen
    rw [pad_size hk] at hl16
    change (CmpOp.apply .ult .W64 ((cJ.envAt k g st.data).load 1 16 8) (BitVec.ofNat 64 7) ||
      CmpOp.apply .eq .W64 ((cJ.envAt k g st.data).load 1 16 8) (BitVec.ofNat 64 7)) = true at hv
    rw [hl16, ProverX64V3Clmul.Trace.ult_apply (by decide) (by decide),
      ProverX64V3Clmul.Trace.eq_apply (by decide) (by decide)] at hv
    simp at hv
  · obtain ⟨hm, -, hpc⟩ := hl
    refine (tls_call he hS (offsOk hk) hSr htls hplt hA hsh hTsh rfl hA.p.2.1 hm hpc wJ_1regs.1 wJ_1regs.2
      (fun q hq => (show ∀ q ∈ σJ, 26 ≤ q.1 by decide) q hq) (by decide)
      (fun q hq => by simp only [frF, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq)
      wJ_1 wJ_1cov fun _ σ' hpost hlive hdf hmem h63 => ⟨⟨_, σ', hmem, hpost, hlive, hdf, h63⟩, ?_, ?_, ?_⟩).mono
      fun _ h => .inr ⟨_, h⟩
    · refine ⟨by rw [gJ_keep (by decide) (by decide) (by decide)]; exact hW.1, fun i hi => ?_, fun _ h => by cases h⟩
      have ht : W.G.t + i = 30 + i := rfl
      have ha : W.G.a + i = 50 + i := rfl
      exact (hW8 i hi).congr (by rw [ht]; exact gJ_keep (by omega) (by omega) (by omega))
        (by rw [ha]; exact gJ_keep (by omega) (by omega) (by omega))
    · exact ⟨by rw [gJ_keep (by decide) (by decide) (by decide)]; exact h61, ta, hta,
        by rw [gJ_keep (by decide) (by decide) (by decide)]; exact h62⟩
    · refine ⟨fun j hj => ?_, ?_⟩
      · rw [gC_J (by omega), sv_J_pad hj]
        exact pad_load he hk hS hA hsh hj
      · rw [gC_J (by decide), show sv σJ 64 = tasksS from rfl]
        exact tasks_eval hh hW.1

end

end ProverAsm.Layout.TableFill.Set
