module

public import ProverAsm.Layout.TableFill.Arith.WalksF2
public import ProverAsm.Layout.TableFill.Arith.WalksFC
public import ProverAsm.Layout.TableFill.Arith.WalksF
public import ProverAsm.Layout.TableFill.Arith.Entry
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

omit he hk hS in
/-- The stop calls' sites reach a stop. -/
theorem stop_sitesF : ∀ d ∈ stops, ∀ st : MachineState, st.pc = Host.addrOf (k + d) → 8 ≤ (rspOf st.data).toNat →
    Mapped st.data.dmem (rspOf st.data - 8#64) 8 → Eventually (step1 Host.exe) AtStop st :=
  fun d hd _ hpc h8 hmap => stop_site hp (List.all_eq_true.mp stops_ok d hd) hpc h8 hmap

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
      (fun g d => WinsP (W false).G c 15 none g ∧ MemAt c d) g' st') st := by
  have hn : (W false).n = c.n := (n_eq hk).symm
  have hG : (W false).G.Ok c.n := by rw [n_eq hk]; decide
  refine Eventually.bind ((W false).headStep he hS W_okF hn hG hp headWalkF (stop_sitesF hp)
    (X := fun _ d => MemAt c d) hA
    fun _ d _ hfs => MemAt.step he hS hmem hfs) fun st1 h => ?_
  rcases h with h | ⟨ne, g1, h⟩
  · exact .done _ (.inl h)
  · exact (W false).chain he hS W_okF hn hG hp walksF (stop_sitesF hp)
      (fun _ _ _ _ _ hfs hm => MemAt.step he hS hm hfs) 14 1 ne
      g1 st1 rfl (by decide) (by decide) h

/-- **From the windows' checks' end to `__tls_get_addr`'s return**: ghost `63` the thread's block. -/
theorem toTF {Sr : Nat} (hSr : Sr + (O false).fsz ≤ c.S) (hmc : MemcpySpec Sr) (htls : TlsGetAddrSpec c.rt Sr c.tb)
    (hplt : PltJmp "__tls_get_addr") {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 (O false).fsz (Out (O false) c) (fun _ _ => False) (cJ false)
      (fun g d => WinsP (W false).G c 15 none g ∧ MemAt c d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k c.m0 (O false).fsz (Out (O false) c) (fun _ _ => False) (cT false)
      (AfterTls c Sr 63) g' st') st := by
  have hO := offsOkF hk
  have hsh : HeadShape (O false) (cJ false) := ⟨rfl, rfl, rfl, fun q hq => by simp [cJ] at hq; exact .inl hq⟩
  have hMsh : HeadShape (O false) (cM false) := ⟨rfl, rfl, rfl, fun q hq => by
    simp only [cM, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq⟩
  have hMsh' : HeadShape (O false) (cM' false) := ⟨rfl, rfl, rfl, hMsh.4⟩
  have hTsh : HeadShape (O false) (cT false) := ⟨rfl, rfl, rfl, fun q hq => by
    simp only [cT, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq⟩
  have hlv := wJF_ok
  rw [wJF] at hlv
  refine hA.walk hp wJF (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hlv lf hlf
    simp only [jLeafOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> trivial
  · intro st1 hl
    obtain ⟨hm, -, hpc⟩ := hl
    have h := List.all_eq_true.mp hlv lf hlf
    simp only [jLeafOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hst, hrsp⟩ | ⟨hst, hSJ⟩
    · rw [hst] at hpc
      exact (fill_stop (W := W false) hA rfl (by decide) hm hrsp (stop_sitesF hp 669 (by decide)) hpc).mono
        fun _ h => .inl h
    · rw [hst] at hpc
      rw [hSJ] at hm
      obtain ⟨hrdi, hrsi, hrdx, hrsp⟩ := wJF_regs
      refine (frame_memcpy he hS hO hSr hmc hA hsh hMsh rfl hA.p.2 hm hpc hrdi hrsi hrdx hrsp (by decide)
        (by decide) (by decide) (by decide) (by decide) (fun q hq => (show ∀ q ∈ Deref.σJ, 26 ≤ q.1 by decide) q hq)
        (fun q hq => by simp only [frF, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq) wJF_call wJF_cov
        (P' := fun _ d => MemAt c d ∧ FrameCopied (O false) c 448 4288 3840 d) fun _ h1 h2 => ⟨h1, h2⟩).bind
        fun st2 hA2 => ?_
      have hA2' := ProverAsm.Layout.TableFill.At2.copied (O := O false) (c := c) hA2
        (rsH_base hMsh.rs _ st2.data (r := 0) (j := 17) (n := (O false).fsz + 8) rfl ▸
          eq_sub_of_add_eq hA2.fixed.base) hA2.p.2 Deref.offBlock
      rw [cM'_words false] at hA2'
      change At2 _ _ _ _ _ (cM' false) _ _ _ at hA2'
      refine hA2'.walk hp wMF ⟨show (Host.addrOf (k + 375)).toBitVec = _ from rfl, trivial⟩
        ⟨fun st3 hl => ?_, trivial⟩
      obtain ⟨hm3, -, hpc3⟩ := hl
      exact (tls_call he hS hO hSr htls hplt hA2' hMsh' hTsh rfl hA2'.p.1 hm3 hpc3 wMF_regs.1 wMF_regs.2
        (fun q hq => by simp only [Deref.σT, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; decide)
        (by decide) (fun q hq => by simp only [fr, List.mem_cons, List.not_mem_nil, or_false] at hq; exact .inl hq)
        wMF_1 wMF_cov fun _ σ' hpost hlive hdf hmem h63 => ⟨_, σ', hmem, hpost, hlive, hdf, h63⟩).mono
        fun _ h => .inr ⟨_, h⟩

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
    (hd : FillDisp k (O false) (cT false) (cD false) c (AfterTls c Sr 63)) :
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
