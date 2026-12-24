module

public import ProverAsm.Layout.TableFill.Arith.WalksF2
public import ProverAsm.Layout.TableFill.Arith.WalksFC
public import ProverAsm.Layout.TableFill.Arith.WalksF
public import ProverAsm.Layout.TableFill.Arith.Gx
public import ProverAsm.Layout.TableFill.End

/-!
# `Arith::fill`'s run, `is_xor` `false`

`DEREF`'s (`Layout.TableFill.Deref.Steps`) on `Arith`'s cuts: `toHeadF` by `Arith.entry_at` and `Arith.head_at`, then
`toJF`, `toTF` and, from the dispatch (`FillDisp`), `runF`.
-/

namespace ProverAsm.Layout.TableFill.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Contract.Layout
open ProverX64V3Clmul.Witness.TableFill5 (code)

@[expose] public section

variable [Host] {k : Nat} {c : Call} (he : Entry c) (hk : c.kind = .arith false) (hS : (O false).fsz ≤ c.S)
  (hp : Placed code k)
include he hk hS hp

omit [Host] he hS hp in
theorem offsOkF : OffsOk (O false) c := ⟨by rw [n_eq hk]; rfl, by decide, by rw [hk]; rfl, by rw [hk]; rfl⟩

/-- **The prologue**: from the entry to the head, memory since the entry `MemAt`. -/
theorem toHeadF (hrd : Off c (reg c.m0 .rdi)) : Eventually (step1 Host.exe) (fun st => ∃ g,
    At2 k c.m0 (O false).fsz (Out (O false) c) (fun _ _ => False) (head false)
    (fun _ d => MemAt c d) g st) ⟨c.m0, Host.addrOf k⟩ := by
  have hO := offsOkF hk
  have hA := Arith.entry_at (k := k) he hk hS hrd (H := fun _ _ => False)
    (P := fun _ d => MemAt c d) (MemAt.entry he)
  refine hA.walk hp wEF ⟨trivial, trivial⟩ ⟨fun st1 hl => .done _ ⟨_, Arith.head_at he hS hO.n hO.pos hO.pad
    hO.rows hA hl.1 hl.2.2 (ex := Deref.σx) (by decide) wEF_0
    wEF_cov fun hfs => MemAt.step he hS (MemAt.entry he) hfs⟩, trivial⟩

/-- **From the head to the windows' checks' end**. -/
theorem toJF {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 (O false).fsz (Out (O false) c) (fun _ _ => False) (head false) P g st) (hmem : MemAt c st.data) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k c.m0 (O false).fsz (Out (O false) c) (fun _ _ => False) (cJ false)
      (fun g d => WinsP (W false).G c 15 none g ∧ MemAt c d ∧ Deref.GX c g) g' st') st := by
  have hn : (W false).n = c.n := (n_eq hk).symm
  have hG : (W false).G.Ok c.n := by rw [n_eq hk]; decide
  refine Eventually.bind ((W false).headStep he hS W_okF hn hG (offsOkF hk).rows hp headWalkF
    (fun _ hd => absurd hd List.not_mem_nil) (X := fun g d => MemAt c d ∧ Deref.GX c g) hA
    fun g' d hx hfs => ⟨MemAt.step he hS hmem hfs, gx_head he hk hS hA g' hx⟩) fun st1 h => ?_
  rcases h with h | ⟨ne, g1, h⟩
  · exact .done _ (.inl h)
  · exact (W false).chain he hS W_okF hn hG hp walksF (fun _ hd => absurd hd List.not_mem_nil)
      (gx_stable he hk hS) 14 1 ne
      g1 st1 rfl (by decide) (by decide) h

/-- **From the windows' checks' end to `__tls_get_addr`'s return**: ghost `63` the thread's block. -/
theorem toTF {Sr : Nat} (hSr : Sr + (O false).fsz ≤ c.S) (hmc : MemcpySpec Sr) (htls : TlsGetAddrSpec c.rt Sr c.tb)
    (hplt : PltJmp "__tls_get_addr") {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 (O false).fsz (Out (O false) c) (fun _ _ => False) (cJ false)
      (fun g d => WinsP (W false).G c 15 none g ∧ MemAt c d ∧ Deref.GX c g) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k c.m0 (O false).fsz (Out (O false) c) (fun _ _ => False) (cT false)
      (Deref.TP c Sr) g' st') st := by
  have hO := offsOkF hk
  have hsh : HeadShape (O false) (cJ false) := ⟨rfl, rfl, rfl, fun q hq => by simp [cJ] at hq; exact .inl hq⟩
  have hMsh : HeadShape (O false) (cM false) := ⟨rfl, rfl, rfl, fun q hq => by
    simp only [cM, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq⟩
  have hMsh' : HeadShape (O false) (cM' false) := ⟨rfl, rfl, rfl, hMsh.4⟩
  have hTsh : HeadShape (O false) (cT false) := ⟨rfl, rfl, rfl, fun q hq => by
    simp only [cT, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq⟩
  obtain ⟨hW, -, h61, ta, hta, h62⟩ := hA.p
  have hh : c.a.height < 2 ^ 64 := he.ctxAt.2.2.2.2.2.2.1
  have hlv := wJF_ok
  rw [wJF] at hlv
  refine hA.walk hp wJF (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf => ?_)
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
      obtain ⟨hrdi, hrsi, hrdx, hrsp⟩ := wJF_regs
      -- the ghosts across `memcpy`'s edge: the padding row's words new (`σJ`), the others kept
      have e : ∀ j, j < 160 ∨ 175 ≤ j → gOf Deref.σJ ((cJ false).envAt k g st.data) j = g j := fun j hj => by
        unfold gOf; rw [Deref.sv_J_other hj]; rfl
      have hW' : WinsP (W false).G c 15 none (gOf Deref.σJ ((cJ false).envAt k g st.data)) :=
        ⟨by rw [e _ (by decide)]; exact hW.1, fun i hi =>
          (hW.2.1 i hi).congr (e _ (by simp only [W]; omega)) (e _ (by simp only [W]; omega)), fun _ h => by cases h⟩
      have hX' : Deref.GX c (gOf Deref.σJ ((cJ false).envAt k g st.data)) :=
        ⟨by rw [e _ (by decide)]; exact h61, ta, hta, by rw [e _ (by decide)]; exact h62⟩
      have hpad' : ∀ j < 15, gOf Deref.σJ ((cJ false).envAt k g st.data) (160 + j) = kWord (c.kind.padding.getD j 0) :=
        fun j hj => by
          unfold gOf
          rw [Deref.sv_J_pad hj]
          exact padWord_load he hS hA hsh.rs hsh.al hsh.dirty (by rw [hO.pad]; exact hj)
      refine (frame_memcpy he hS hO hSr hmc hA hsh hMsh rfl hA.p.2.1 hm hpc hrdi hrsi hrdx hrsp (by decide)
        (by decide) (by decide) (by decide) (by decide) (fun q hq => (show ∀ q ∈ Deref.σJ, 26 ≤ q.1 by decide) q hq)
        (fun q hq => by simp only [frF, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq) wJF_call wJF_cov
        (P' := fun g d => (MemAt c d ∧ FrameCopied (O false) c 448 4288 3840 d) ∧ WinsP (W false).G c 15 none g ∧
          Deref.GX c g ∧ ∀ j < 15, g (160 + j) = kWord (c.kind.padding.getD j 0))
        fun _ h1 h2 => ⟨⟨h1, h2⟩, hW', hX', hpad'⟩).bind
        fun st2 hA2 => ?_
      have hA2' := ProverAsm.Layout.TableFill.At2.copied (O := O false) (c := c) hA2
        (rsH_base hMsh.rs _ st2.data (r := 0) (j := 17) (n := (O false).fsz + 8) rfl ▸
          eq_sub_of_add_eq hA2.fixed.base) hA2.p.1.2 Deref.offBlock
      rw [cM'_words false] at hA2'
      change At2 _ _ _ _ _ (cM' false) _ _ _ at hA2'
      refine hA2'.walk hp wMF ⟨show (Host.addrOf (k + 375)).toBitVec = _ from rfl, trivial⟩
        ⟨fun st3 hl => ?_, trivial⟩
      obtain ⟨hm3, -, hpc3⟩ := hl
      obtain ⟨-, hW2, ⟨h61', ta', hta', h62'⟩, hpad2⟩ := hA2'.p
      refine (tls_call he hS hO hSr htls hplt hA2' hMsh' hTsh rfl hA2'.p.1.1 hm3 hpc3 wMF_regs.1 wMF_regs.2
        (fun q hq => by simp only [Deref.σT, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; decide)
        (by decide) (fun q hq => by simp only [fr, List.mem_cons, List.not_mem_nil, or_false] at hq; exact .inl hq)
        wMF_1 wMF_cov fun _ σ' hpost hlive hdf hmem h63 => ⟨⟨_, σ', hmem, hpost, hlive, hdf, h63⟩, ?_, ?_, ?_⟩).mono
        fun _ h => .inr ⟨_, h⟩
      · refine ⟨by rw [Deref.gC_T_keep (by decide) (by decide)]; exact hW2.1, fun i hi => ?_, fun _ h => by cases h⟩
        exact (hW2.2.1 i hi).congr (Deref.gC_T_keep (by simp only [W]; omega) (by simp only [W]; omega))
          (Deref.gC_T_keep (by simp only [W]; omega) (by simp only [W]; omega))
      · exact ⟨by rw [Deref.gC_T_keep (by decide) (by decide)]; exact h61', ta', hta',
          by rw [Deref.gC_T_keep (by decide) (by decide)]; exact h62'⟩
      · refine ⟨fun j hj => by rw [Deref.gC_T_keep (by omega) (by omega)]; exact hpad2 j hj, ?_⟩
        rw [Deref.gC_T_tasks]
        exact Set.tasks_eval hh hW2.1

end

@[expose] public section

variable [Host] {k : Nat}

section
variable {c : Call} (he : Entry c) (hk : c.kind = .arith false) (hS : (O false).fsz ≤ c.S) (hp : Placed code k)
include he hk hS hp

/-- **The fill's run**, under `memcpy`'s and `__tls_get_addr`'s contracts and the dispatch's: a stop or the return
with `TableFillPost`. -/
theorem runF {Sr : Nat} (hSr : Sr + (O false).fsz ≤ c.S) (hmc : MemcpySpec Sr) (htls : TlsGetAddrSpec c.rt Sr c.tb)
    (hplt : PltJmp "__tls_get_addr") (hrd : Off c (reg c.m0 .rdi))
    (hd : FillDisp k (O false) (cT false) (cD false) c (Deref.TP c Sr)) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
      TableFillPost c.rt c.S c.σ c.T c.pool c.wp c.cell c.tb c.sc c.kind c.a c.m0 st.data) ∨ AtStop st)
      ⟨c.m0, Host.addrOf k⟩ := by
  refine (toHeadF he hk hS hp hrd).bind fun st1 ⟨_, h1⟩ => ?_
  refine (toJF he hk hS hp h1 h1.p).bind fun st2 h2 => ?_
  rcases h2 with h2 | ⟨_, h2⟩
  · exact .done _ (.inr h2)
  refine (toTF he hk hS hp hSr hmc htls hplt h2).bind fun st3 h3 => ?_
  rcases h3 with h3 | ⟨_, h3⟩
  · exact .done _ (.inr h3)
  refine (hd _ _ h3).bind fun st4 h4 => ?_
  rcases h4 with h4 | ⟨_, h4⟩
  · exact .done _ (.inr h4)
  exact h4.walk hp wDF ⟨trivial, trivial⟩ ⟨fun st5 hl => .done _ (.inl (fill_exit h4 hl.1 hl.2.2 wDF_exit)),
    trivial⟩

end

end

end ProverAsm.Layout.TableFill.Arith
