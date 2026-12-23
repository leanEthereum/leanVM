module

public import ProverAsm.Layout.TableFill.Deref.WalksB
public import ProverAsm.Layout.TableFill.Deref.WalksC
public import ProverAsm.Layout.TableFill.Memcpy
public import ProverAsm.Layout.TableFill.End

/-!
# `DerefTable::fill`'s contract, from its dispatch's

`toHead`: the prologue's walk takes the entry to the head. `toJ`: from the head, the run reaches a stop or the windows'
checks' end (`cJ`) with every window tested (`WinSite.headStep`, then `WinSite.chain`). `toT`: from `cJ`, a stop (the
padding row's `panic_bounds_check`) or, through `memcpy` of the padding block (`frame_memcpy`, `At2.copied`) and
`__tls_get_addr` (`tls_call`), `__tls_get_addr`'s return (`cT`). Memory since the entry is the call's stack and the
bytes the fill writes (`MemAt`) all the way. Then the dispatch (`FillDisp`, a hypothesis until lane B's kit fits) and
the return (`fill_exit`): `deref_spec`.
-/

namespace ProverAsm.Layout.TableFill.Deref

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Contract.Layout
open ProverX64V3Clmul.Witness.TableFill2 (code)

@[expose] public section

variable [Host] {k : Nat} {c : Call} (he : Entry c) (hk : c.kind = .deref) (hS : O.fsz ≤ c.S)
  (hp : Placed code k)
include he hk hS hp

omit [Host] he hS hp in
theorem n_eq : c.n = 15 := by simp [Call.n, hk, ProverAsm.Model.Witness.Tables.TableKind.nCommittedColumns]

omit [Host] he hS hp in
theorem offsOk : OffsOk O c := ⟨by rw [n_eq hk]; rfl, by decide, by rw [hk]; rfl, by rw [hk]; rfl⟩

omit he hk hS in
/-- The stop calls' sites reach a stop. -/
theorem stop_sites : ∀ d ∈ stops, ∀ st : MachineState, st.pc = Host.addrOf (k + d) → 8 ≤ (rspOf st.data).toNat →
    Mapped st.data.dmem (rspOf st.data - 8#64) 8 → Eventually (step1 Host.exe) AtStop st :=
  fun d hd _ hpc h8 hmap => stop_site hp (List.all_eq_true.mp stops_ok d hd) hpc h8 hmap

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
      (fun g d => WinsP W.G c 15 none g ∧ MemAt c d) g' st') st := by
  have hn : W.n = c.n := (n_eq hk).symm
  have hG : W.G.Ok c.n := by rw [n_eq hk]; decide
  refine Eventually.bind (W.headStep he hS W_ok hn hG hp headWalk (stop_sites hp) (X := fun _ d => MemAt c d) hA
    fun _ d _ hfs => MemAt.step he hS hmem hfs) fun st1 h => ?_
  rcases h with h | ⟨ne, g1, h⟩
  · exact .done _ (.inl h)
  · exact W.chain he hS W_ok hn hG hp walks (stop_sites hp) (fun _ _ _ _ _ hfs hm => MemAt.step he hS hm hfs) 14 1 ne
      g1 st1 rfl (by decide) (by decide) h

/-- **From the windows' checks' end to `__tls_get_addr`'s return**: ghost `63` the thread's block. -/
theorem toT {Sr : Nat} (hSr : Sr + O.fsz ≤ c.S) (hmc : MemcpySpec Sr) (htls : TlsGetAddrSpec c.rt Sr c.tb)
    (hplt : PltJmp "__tls_get_addr") {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cJ (fun g d => WinsP W.G c 15 none g ∧ MemAt c d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cT
      (AfterTls c Sr 63) g' st') st := by
  have hO := offsOk hk
  have hsh : HeadShape O cJ := ⟨rfl, rfl, rfl, fun q hq => by simp [cJ] at hq; exact .inl hq⟩
  have hMsh : HeadShape O cM := ⟨rfl, rfl, rfl, fun q hq => by
    simp only [cM, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq⟩
  have hMsh' : HeadShape O cM' := ⟨rfl, rfl, rfl, hMsh.4⟩
  have hTsh : HeadShape O cT := ⟨rfl, rfl, rfl, fun q hq => by
    simp only [cT, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq⟩
  have hlv := wJ_ok
  rw [wJ] at hlv
  refine hA.walk hp wJ (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hlv lf hlf
    simp only [jLeafOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> trivial
  · intro st1 hl
    obtain ⟨hm, -, hpc⟩ := hl
    have h := List.all_eq_true.mp hlv lf hlf
    simp only [jLeafOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hst, hrsp⟩ | ⟨hst, hSJ⟩
    · rw [hst] at hpc
      exact (fill_stop (W := W) hA rfl (by decide) hm hrsp (stop_sites hp 666 (by decide)) hpc).mono
        fun _ h => .inl h
    · rw [hst] at hpc
      rw [hSJ] at hm
      obtain ⟨hrdi, hrsi, hrdx, hrsp⟩ := wJ_regs
      refine (frame_memcpy he hS hO hSr hmc hA hsh hMsh rfl hA.p.2 hm hpc hrdi hrsi hrdx hrsp (by decide)
        (by decide) (by decide) (by decide) (by decide) (fun q hq => (show ∀ q ∈ σJ, 26 ≤ q.1 by decide) q hq)
        (fun q hq => by simp only [frF, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq) wJ_call wJ_cov
        (P' := fun _ d => MemAt c d ∧ FrameCopied O c 448 4288 3840 d) fun _ h1 h2 => ⟨h1, h2⟩).bind
        fun st2 hA2 => ?_
      have hA2' := ProverAsm.Layout.TableFill.At2.copied (O := O) (c := c) hA2
        (rsH_base hMsh.rs _ st2.data (r := 0) (j := 17) (n := O.fsz + 8) rfl ▸
          eq_sub_of_add_eq hA2.fixed.base) hA2.p.2 offBlock
      rw [cM'_words] at hA2'
      change At2 _ _ _ _ _ cM' _ _ _ at hA2'
      refine hA2'.walk hp wM ⟨show (Host.addrOf (k + 372)).toBitVec = _ from rfl, trivial⟩
        ⟨fun st3 hl => ?_, trivial⟩
      obtain ⟨hm3, -, hpc3⟩ := hl
      exact (tls_call he hS hO hSr htls hplt hA2' hMsh' hTsh rfl hA2'.p.1 hm3 hpc3 wM_regs.1 wM_regs.2
        (fun q hq => by simp only [σT, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; decide)
        (by decide) (fun q hq => by simp only [fr, List.mem_cons, List.not_mem_nil, or_false] at hq; exact .inl hq)
        wM_1 wM_cov fun _ σ' hpost hlive hdf hmem h63 => ⟨_, σ', hmem, hpost, hlive, hdf, h63⟩).mono
        fun _ h => .inr ⟨_, h⟩

end

@[expose] public section

variable [Host] {k : Nat}

section
variable {c : Call} (he : Entry c) (hk : c.kind = .deref) (hS : O.fsz ≤ c.S) (hp : Placed code k)
include he hk hS hp

/-- **The fill's run**, under `memcpy`'s and `__tls_get_addr`'s contracts and the dispatch's: a stop or the return
with `TableFillPost`. -/
theorem run {Sr : Nat} (hSr : Sr + O.fsz ≤ c.S) (hmc : MemcpySpec Sr) (htls : TlsGetAddrSpec c.rt Sr c.tb)
    (hplt : PltJmp "__tls_get_addr") (hd : FillDisp k O cT cD c (AfterTls c Sr 63)) :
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

/-- **`DerefTable::fill`'s contract** (`TableFillSpec`'s clause for `DEREF`), under `memcpy`'s and `__tls_get_addr`'s
contracts with `Sr` bytes of stack and its dispatch's (`FillDisp`). -/
theorem deref_spec (hp : Placed code k) {rt : Runtime} {S Sr : Nat} (hSr : Sr + O.fsz ≤ S) {cell tb : BitVec 64}
    (hmc : MemcpySpec Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hd : ∀ c : Call, Entry c → c.rt = rt → c.S = S → c.tb = tb → c.kind = .deref → FillDisp k O cT cD c (AfterTls c Sr 63))
    (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : ProverAsm.Statement.Commit.X64.Scratches) (a : FillArgs) :
    SpecOrStop (Kraken.label! ProverAsm.Statement.Build.X64.derefVtable.fill)
      (TableFillPre rt S σ T pool wp cell tb sc .deref a) (TableFillPost rt S σ T pool wp cell tb sc .deref a) := by
  intro m hpre
  have hl : Kraken.label! ProverAsm.Statement.Build.X64.derefVtable.fill = Host.addrOf (k + 0) :=
    hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  let c : Call := ⟨rt, S, σ, T, pool, wp, cell, tb, sc, .deref, a, m⟩
  have he : Entry c := Entry.of_pre hpre
  exact run he rfl (show O.fsz ≤ S by omega) hp hSr hmc htls hplt (hd c he rfl rfl rfl rfl)

end

end ProverAsm.Layout.TableFill.Deref
