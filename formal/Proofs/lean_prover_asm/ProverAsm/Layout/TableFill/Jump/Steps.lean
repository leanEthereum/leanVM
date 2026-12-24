module

public import ProverAsm.Layout.TableFill.Jump.WalksB
public import ProverAsm.Layout.TableFill.Jump.WalksC
public import ProverAsm.Layout.TableFill.Memcpy
public import ProverAsm.Layout.TableFill.End
public import ProverAsm.Layout.TableFill.Set.Steps

/-!
# `JumpTable::fill`'s contract, from its dispatch's

`toHead`: the prologue's walk takes the entry to the head. `toJ`: from the head, the run reaches a stop or the windows'
checks' end (`cJ`) with every window tested (`WinSite.headStep`, then `WinSite.chain`). `toT`: from `cJ`, a stop (the
padding row's `panic_bounds_check`) or, through `memcpy` of the padding block (`frame_memcpy`, `At2.copied`) and
`__tls_get_addr` (`tls_call`), `__tls_get_addr`'s return (`cT`). Memory since the entry is the call's stack and the
bytes the fill writes (`MemAt`) all the way. The ghosts: the trace's rows' count, its rows' address and the context's
words the closure copies from the head on (`GX`), the padding row's words and the tasks' count at `cT` (`GT`); `TP`, the
facts at `cT`. Then the dispatch (`FillDisp`, `Jump.Head`'s `jumpDisp`) and the return (`fill_exit`): `run`.
-/

namespace ProverAsm.Layout.TableFill.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Contract.Layout
open ProverX64V3Clmul.Witness.TableFill3 (code)

@[expose] public section

section
variable [Kraken.Labels]

/-- **The trace's ghosts** from the head on: the table's rows' count (`61`), the table's rows' address (`62`, the
closure's first word), the context's words at `32` (the memory, `65`), `56` and `64` (the instructions' slice, `66`
and `67`), which the closure copies. -/
def GX (c : Call) (g : Nat → BitVec 64) : Prop :=
  g 61 = BitVec.ofNat 64 (fillRows c.kind c.a.trace) ∧
    (∃ ta : BitVec 64, UsizeAt c.m0.dmem (off c.ctx 24) ta.toNat ∧ g 62 = BitVec.ofNat 64 (traceRowsOff c.kind) + ta) ∧
    UsizeAt c.m0.dmem (off c.ctx 32) (g 65).toNat ∧ UsizeAt c.m0.dmem (off c.ctx 56) (g 66).toNat ∧
    UsizeAt c.m0.dmem (off c.ctx 64) (g 67).toNat

/-- **The ghosts at `__tls_get_addr`'s return**: the padding row's words (`160 + j`), the tasks' count (`64`). -/
def GT (c : Call) (g : Nat → BitVec 64) : Prop :=
  (∀ j < 14, g (160 + j) = kWord (c.kind.padding.getD j 0)) ∧
    g 64 = BitVec.ofNat 64 ((c.a.height + ProverAsm.Model.Witness.Tables.runRows - 1) /
      ProverAsm.Model.Witness.Tables.runRows)

/-- **The facts at `__tls_get_addr`'s return** (`cT`). -/
def TP (c : Call) (Sr : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  AfterTls c Sr 63 g d ∧ WinsP W.G c 14 none g ∧ GX c g ∧ GT c g

omit [Kraken.Labels] in
theorem sv_J_pad {j : Nat} (hj : j < 14) : sv σJ (160 + j) = .load 9 (8 * j) 8 := by
  interval_cases j <;> rfl

omit [Kraken.Labels] in
theorem sv_J_other {j : Nat} (h : j < 160 ∨ 174 ≤ j) : sv σJ j = .var j := by
  unfold sv
  rw [lookup_none fun q hq => ?_]
  · rfl
  simp only [σJ, List.mem_map, List.mem_range] at hq
  obtain ⟨i, hi, rfl⟩ := hq
  show 160 + i ≠ j
  omega

/-- The ghosts after `__tls_get_addr`'s call but its result and the tasks' count. -/
theorem gC_T_keep {env : Env} {d : MachineData} {j : Nat} (h63 : j ≠ 63) (h64 : j ≠ 64) :
    gC σT [(.rax, 63)] [] env d j = env.vars j := by
  have h : ([(Reg64.rax, 63)] : List (Reg64 × Nat)).find? (fun q => q.2 == j) = none := by
    simp only [List.find?_cons, List.find?_nil]
    rw [show ((63 : Nat) == j) = false from by simp; omega]
  simp only [gC, h, List.find?_nil]
  unfold sv
  rw [lookup_none fun q hq => by
    simp only [σT, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact Ne.symm h64]
  rfl

theorem gC_T_tasks {env : Env} {d : MachineData} : gC σT [(.rax, 63)] [] env d 64 = Set.tasksS.eval env := by
  have h : ([(Reg64.rax, 63)] : List (Reg64 × Nat)).find? (fun q => q.2 == 64) = none := by decide
  simp only [gC, h, List.find?_nil]
  rfl

end

variable [Host] {k : Nat} {c : Call} (he : Entry c) (hk : c.kind = .jump) (hS : O.fsz ≤ c.S)
  (hp : Placed code k)
include he hk hS hp

omit [Host] he hS hp in
theorem n_eq : c.n = 14 := by simp [Call.n, hk, ProverAsm.Model.Witness.Tables.TableKind.nCommittedColumns]

omit [Host] he hS hp in
theorem offsOk : OffsOk O c := ⟨by rw [n_eq hk]; rfl, by decide, by rw [hk]; rfl, by rw [hk]; rfl⟩

omit hp in
/-- **The trace's ghosts at the head**, from the head's walk's `xH`. -/
theorem gx_head {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) head P g st) (g' : Nat → BitVec 64)
    (hx : ∀ q ∈ W.xH, g' q.1 = q.2.eval (W.head.envAt k g st.data)) : GX c g' := by
  obtain ⟨-, ⟨ta, hta, -⟩, ⟨ma, hma, -⟩, -, ⟨pb, hpb, hps, -⟩, -⟩ := he.ctxAt
  have hAd : ∀ q ∈ head.dirty, q = (0, 0, O.fsz) ∨ q = (10, 0, 8) := fun q hq => by
    simp [head, c1] at hq; exact .inl hq
  have word : ∀ {o v : Nat}, o + 8 ≤ 96 → UsizeAt c.m0.dmem (off c.ctx o) v →
      UsizeAt c.m0.dmem (off c.ctx o) ((head.envAt k g st.data).load 1 o 8).toNat := fun ho hv => by
    rw [ctx_word he hS hA rfl rfl hAd ho hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv.1]
    exact hv
  refine ⟨?_, ⟨ta, hta, ?_⟩, ?_, ?_, ?_⟩
  · rw [hx (61, .load 8 0 8) (by simp [W])]
    exact rowsCount_word he hS hA rfl rfl hAd (offsOk hk).rows
  · rw [hx (62, .bin .sub .W64 (.load 1 24 8) (.lit 18446744073709551488)) (by simp [W]), hk]
    show BinOp.apply .sub .W64 ((head.envAt k g st.data).load 1 24 8) (BitVec.ofNat 64 18446744073709551488) =
      BitVec.ofNat 64 128 + ta
    rw [ctx_word he hS hA rfl rfl hAd (by decide) hta, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.sub_eq_add_neg, BitVec.add_comm,
      show -(BitVec.ofNat 64 18446744073709551488) = BitVec.ofNat 64 128 by decide]
  · rw [hx (65, .load 1 32 8) (by simp [W])]
    exact word (by decide) hma
  · rw [hx (66, .load 1 56 8) (by simp [W])]
    exact word (by decide) hpb
  · rw [hx (67, .load 1 64 8) (by simp [W])]
    exact word (by decide) hps

omit hp in
/-- `GX` and memory since the entry, across the windows' edges. -/
theorem gx_stable : XStable O c W.G (fun g d => MemAt c d ∧ GX c g) := by
  intro g g' d d' hg hfs ⟨hm, h61, ⟨ta, hta, h62⟩, h65, h66, h67⟩
  have hn : c.n = 14 := n_eq hk
  have keep : ∀ i, 60 < i → i < 70 → g' i = g i := fun i h1 h2 => hg i fun j hj => by
    rw [hn] at hj; simp only [W]; omega
  refine ⟨MemAt.step he hS hm hfs, by rw [keep 61 (by decide) (by decide), h61], ⟨ta, hta, ?_⟩, ?_, ?_, ?_⟩
  · rw [keep 62 (by decide) (by decide), h62]
  · rwa [keep 65 (by decide) (by decide)]
  · rwa [keep 66 (by decide) (by decide)]
  · rwa [keep 67 (by decide) (by decide)]

/-- **The prologue**: from the entry to the head, memory since the entry `MemAt`. -/
theorem toHead : Eventually (step1 Host.exe) (fun st => ∃ g, At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) head
    (fun _ d => MemAt c d) g st) ⟨c.m0, Host.addrOf k⟩ := by
  have hO := offsOk hk
  have hA := entry_at (k := k) he hS hO.n hO.pos (os := slots) (by decide) (H := fun _ _ => False)
    (P := fun _ d => MemAt c d) (MemAt.entry he)
  refine hA.walk hp wE ⟨trivial, trivial⟩ ⟨fun st1 hl => .done _ ⟨_, head_at he hS hO.n hO.pos hO.pad
    hO.rows hA hl.1 hl.2.2 (ex := σx) (by decide) wE_0
    wE_cov fun hfs => MemAt.step he hS (MemAt.entry he) hfs⟩, trivial⟩

/-- **From the head to the windows' checks' end**. -/
theorem toJ {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) head P g st) (hmem : MemAt c st.data) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cJ
      (fun g d => WinsP W.G c 14 none g ∧ MemAt c d ∧ GX c g) g' st') st := by
  have hn : W.n = c.n := (n_eq hk).symm
  have hG : W.G.Ok c.n := by rw [n_eq hk]; decide
  refine Eventually.bind (W.headStep he hS W_ok hn hG (offsOk hk).rows hp headWalk
    (fun _ hd => absurd hd List.not_mem_nil) (X := fun g d => MemAt c d ∧ GX c g) hA
    fun g' d hx hfs => ⟨MemAt.step he hS hmem hfs, gx_head he hk hS hA g' hx⟩) fun st1 h => ?_
  rcases h with h | ⟨ne, g1, h⟩
  · exact .done _ (.inl h)
  · exact W.chain he hS W_ok hn hG hp walks (fun _ hd => absurd hd List.not_mem_nil) (gx_stable he hk hS) 13 1 ne
      g1 st1 rfl (by decide) (by decide) h

/-- **From the windows' checks' end to `__tls_get_addr`'s return**: ghost `63` the thread's block. -/
theorem toT {Sr : Nat} (hSr : Sr + O.fsz ≤ c.S) (hmc : MemcpySpec Sr) (htls : TlsGetAddrSpec c.rt Sr c.tb)
    (hplt : PltJmp "__tls_get_addr") {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cJ (fun g d => WinsP W.G c 14 none g ∧ MemAt c d ∧ GX c g)
      g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cT
      (TP c Sr) g' st') st := by
  have hO := offsOk hk
  have hsh : HeadShape O cJ := ⟨rfl, rfl, rfl, fun q hq => by simp [cJ] at hq; exact .inl hq⟩
  have hMsh : HeadShape O cM := ⟨rfl, rfl, rfl, fun q hq => by
    simp only [cM, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq⟩
  have hMsh' : HeadShape O cM' := ⟨rfl, rfl, rfl, hMsh.4⟩
  have hTsh : HeadShape O cT := ⟨rfl, rfl, rfl, fun q hq => by
    simp only [cT, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq⟩
  obtain ⟨hW, -, h61, hx62, h65, h66, h67⟩ := hA.p
  have hh : c.a.height < 2 ^ 64 := he.ctxAt.2.2.2.2.2.2.1
  have hlv := wJ_ok
  rw [wJ] at hlv
  refine hA.walk hp wJ (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hlv lf hlf
    simp only [jLeafOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> trivial
  · intro st1 hl
    obtain ⟨hm, hcs, hpc⟩ := hl
    have h := List.all_eq_true.mp hlv lf hlf
    simp only [jLeafOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨-, hps⟩ | ⟨hst, hSJ⟩
    · exact (pad_panic he hS hA hsh.rs hsh.al hsh.dirty hO.pad hcs hps).elim
    · rw [hst] at hpc
      rw [hSJ] at hm
      obtain ⟨hrdi, hrsi, hrdx, hrsp⟩ := wJ_regs
      -- the ghosts across `memcpy`'s edge: the padding row's words new (`σJ`), the others kept
      have e : ∀ j, j < 160 ∨ 174 ≤ j → gOf σJ (cJ.envAt k g st.data) j = g j := fun j hj => by
        unfold gOf; rw [sv_J_other hj]; rfl
      have hW' : WinsP W.G c 14 none (gOf σJ (cJ.envAt k g st.data)) :=
        ⟨by rw [e _ (by decide)]; exact hW.1, fun i hi =>
          (hW.2.1 i hi).congr (e _ (by simp only [W]; omega)) (e _ (by simp only [W]; omega)), fun _ h => by cases h⟩
      have hX' : GX c (gOf σJ (cJ.envAt k g st.data)) := by
        refine ⟨by rw [e _ (by decide)]; exact h61, ?_, by rw [e _ (by decide)]; exact h65,
          by rw [e _ (by decide)]; exact h66, by rw [e _ (by decide)]; exact h67⟩
        obtain ⟨ta, hta, h62⟩ := hx62
        exact ⟨ta, hta, by rw [e _ (by decide)]; exact h62⟩
      have hpad' : ∀ j < 14, gOf σJ (cJ.envAt k g st.data) (160 + j) = kWord (c.kind.padding.getD j 0) :=
        fun j hj => by
          unfold gOf
          rw [sv_J_pad hj]
          exact padWord_load he hS hA hsh.rs hsh.al hsh.dirty (by rw [hO.pad]; exact hj)
      refine (frame_memcpy he hS hO hSr hmc hA hsh hMsh rfl hA.p.2.1 hm hpc hrdi hrsi hrdx hrsp (by decide)
        (by decide) (by decide) (by decide) (by decide) (fun q hq => (show ∀ q ∈ σJ, 26 ≤ q.1 by decide) q hq)
        (fun q hq => by simp only [frF, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq) wJ_call wJ_cov
        (P' := fun g d => (MemAt c d ∧ FrameCopied O c 448 4032 3584 d) ∧ WinsP W.G c 14 none g ∧ GX c g ∧
          ∀ j < 14, g (160 + j) = kWord (c.kind.padding.getD j 0))
        fun _ h1 h2 => ⟨⟨h1, h2⟩, hW', hX', hpad'⟩).bind
        fun st2 hA2 => ?_
      have hA2' := ProverAsm.Layout.TableFill.At2.copied (O := O) (c := c) hA2
        (rsH_base hMsh.rs _ st2.data (r := 0) (j := 17) (n := O.fsz + 8) rfl ▸
          eq_sub_of_add_eq hA2.fixed.base) hA2.p.1.2 offBlock
      rw [cM'_words] at hA2'
      change At2 _ _ _ _ _ cM' _ _ _ at hA2'
      refine hA2'.walk hp wM ⟨show (Host.addrOf (k + 356)).toBitVec = _ from rfl, trivial⟩
        ⟨fun st3 hl => ?_, trivial⟩
      obtain ⟨hm3, -, hpc3⟩ := hl
      obtain ⟨-, hW2, ⟨h61', ⟨ta', hta', h62'⟩, h65', h66', h67'⟩, hpad2⟩ := hA2'.p
      refine (tls_call he hS hO hSr htls hplt hA2' hMsh' hTsh rfl hA2'.p.1.1 hm3 hpc3 wM_regs.1 wM_regs.2
        (fun q hq => by simp only [σT, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; decide)
        (by decide) (fun q hq => by simp only [fr, List.mem_cons, List.not_mem_nil, or_false] at hq; exact .inl hq)
        wM_1 wM_cov fun _ σ' hpost hlive hdf hmem h63 => ⟨⟨_, σ', hmem, hpost, hlive, hdf, h63⟩, ?_, ?_, ?_⟩).mono
        fun _ h => .inr ⟨_, h⟩
      · refine ⟨by rw [gC_T_keep (by decide) (by decide)]; exact hW2.1, fun i hi => ?_, fun _ h => by cases h⟩
        exact (hW2.2.1 i hi).congr (gC_T_keep (by simp only [W]; omega) (by simp only [W]; omega))
          (gC_T_keep (by simp only [W]; omega) (by simp only [W]; omega))
      · simp only [GX, gC_T_keep (j := 61) (by decide) (by decide), gC_T_keep (j := 62) (by decide) (by decide),
          gC_T_keep (j := 65) (by decide) (by decide), gC_T_keep (j := 66) (by decide) (by decide),
          gC_T_keep (j := 67) (by decide) (by decide)]
        exact ⟨h61', ⟨ta', hta', h62'⟩, h65', h66', h67'⟩
      · refine ⟨fun j hj => by rw [gC_T_keep (by omega) (by omega)]; exact hpad2 j hj, ?_⟩
        rw [gC_T_tasks]
        exact Set.tasks_eval hh hW2.1

end

@[expose] public section

variable [Host] {k : Nat}

section
variable {c : Call} (he : Entry c) (hk : c.kind = .jump) (hS : O.fsz ≤ c.S) (hp : Placed code k)
include he hk hS hp

/-- **The fill's run**, under `memcpy`'s and `__tls_get_addr`'s contracts and the dispatch's: a stop or the return
with `TableFillPost`. -/
theorem run {Sr : Nat} (hSr : Sr + O.fsz ≤ c.S) (hmc : MemcpySpec Sr) (htls : TlsGetAddrSpec c.rt Sr c.tb)
    (hplt : PltJmp "__tls_get_addr") (hd : FillDisp k O cT cD c (TP c Sr)) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
      TableFillPost c.rt c.S c.σ c.T c.pool c.wp c.cell c.tb c.sc c.kind c.a c.m0 st.data) ∨ AtStop st)
      ⟨c.m0, Host.addrOf k⟩ := by
  refine (toHead he hk hS hp).bind fun st1 ⟨_, h1⟩ => ?_
  refine (toJ he hk hS hp h1 h1.p).bind fun st2 h2 => ?_
  rcases h2 with h2 | ⟨_, h2⟩
  · exact .done _ (.inr h2)
  refine (toT he hk hS hp hSr hmc htls hplt h2).bind fun st3 h3 => ?_
  rcases h3 with h3 | ⟨_, h3⟩
  · exact .done _ (.inr h3)
  refine (hd _ _ h3).bind fun st4 h4 => ?_
  rcases h4 with h4 | ⟨_, h4⟩
  · exact .done _ (.inr h4)
  exact h4.walk hp wD ⟨trivial, trivial⟩ ⟨fun st5 hl => .done _ (.inl (fill_exit h4 hl.1 hl.2.2 wD_exit)),
    trivial⟩

end

end

end ProverAsm.Layout.TableFill.Jump
