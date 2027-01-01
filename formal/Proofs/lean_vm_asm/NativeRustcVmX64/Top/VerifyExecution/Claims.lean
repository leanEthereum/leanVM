module

public import NativeRustcVmX64.Spec.Tables
public import NativeRustcVmX64.Spec.Whir
public import NativeRustcVm.Top.Same
public import NativeRustcVmX64.Top.VerifyExecution.Eval

/-! `verify_execution` appends the tables' column claims at `b10` and tests success at `b11`. -/

namespace NativeRustcVmX64.Top.VerifyExecution

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyExecution NativeRustcVmX64.Transcript
open NativeRustcVmX64.Top NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region WordAt)
open NativeRustcVm.Top (walkKeccak workLayoutOff workOodOff workBusOff workEvalsOff workClaimsOff
  workKeccakOff workRingOff workScalesOff workWhirOff workScratchOff workAreaBytes BytecodeClaimAt)
open NativeRustcVm.Layout (LayoutWAt ClaimsWAt OodAt claimCap claimsBytes)
open NativeRustcVm.Tables (TableEvalsAt tableEvalsBytes)
open LeanVM.Protocol.Verifier (opKeccak keccakInw keccakInputWords)

public section

/-- The state handed to the Keccak check, the tables' column claims appended. -/
abbrev KeccakCont [Host] (k : Nat) (a : Region) (m0 : MachineData) (bus : BusResultW)
    (L : LayoutW) (rate : Nat) (ood : StackClaimW) : Prop :=
  ∀ {st : MachineState}, At m0 st.data → st.pc = Host.addrOf (k + b12Offset) →
    (reg st.data .r13).toNat = rate → reg st.data .rbp = off (reg m0 .r8) workEvalsOff →
    WordAt st.data.dmem (off (fb m0) 40) (UInt64.ofBitVec (reg m0 .rdx)) →
    BytecodeClaimAt st.data.dmem (reg m0 .r8) bus →
    ∀ {s : TState}, TStateAt st.data.dmem (reg m0 .rdi) a s → s.roots.size ≤ 1 → OpenOk a s →
    LayoutWAt st.data.dmem (off (reg m0 .r8) workLayoutOff) L →
    ∀ {ev : Array (Array EW × Array EW)},
      TableEvalsAt st.data.dmem (off (reg m0 .r8) workEvalsOff) ev →
      (ev.getD opKeccak (#[], #[])).1.size = L.tableLogHeights.getD opKeccak 0 →
      keccakInw + keccakInputWords ≤ (ev.getD opKeccak (#[], #[])).2.size →
      ∀ {cs : Array ColumnClaimW}, ClaimsWAt st.data.dmem (off (reg m0 .r8) workClaimsOff) cs →
        OodAt st.data.dmem (off (reg m0 .r8) workOodOff) ood →
        Eventually (step1 Host.exe)
          (Done a m0 ((walkKeccak (progOf m0 (reg m0 .rsi) (reg m0 .rdx)) bus L rate ood cs ev).run s)) st

variable [Host] {k : Nat}

/-- **The tables' column claims**, from `b10`: they fit, so verification continues. -/
theorem callClaims (hp : Placed code k)
    (htc : ∀ evals cs, Spec (Labels.label NativeRustcVmX64.Vm.TableColumnClaims.entryLabel)
      (TableColumnClaimsPre evals cs) (TableColumnClaimsPost evals cs))
    {a : Region} {m0 : MachineData} (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b10Offset)) {rate : Nat} (hrate : (reg st.data .r13).toNat = rate)
    (hrbp : reg st.data .rbp = off (reg m0 .r8) workEvalsOff)
    (hn : WordAt st.data.dmem (off (fb m0) 40) (UInt64.ofBitVec (reg m0 .rdx)))
    {s : TState} (hts : TStateAt st.data.dmem (reg m0 .rdi) a s) (hroots : s.roots.size ≤ 1)
    (hop : OpenOk a s) {L : LayoutW} (hL : LayoutWAt st.data.dmem (off (reg m0 .r8) workLayoutOff) L)
    {bus : BusResultW} (hbus : BytecodeClaimAt st.data.dmem (reg m0 .r8) bus)
    {ev : Array (Array EW × Array EW)} (hev : TableEvalsAt st.data.dmem (off (reg m0 .r8) workEvalsOff) ev)
    (hsh : ev.size = 6 ∧ ∀ t < 6, (ev.getD t (#[], #[])).2.size = NativeVm.Math.Tables.widths.getD t 0 ∧
      (ev.getD t (#[], #[])).1.size = L.tableLogHeights.getD t 0)
    {cs : Array ColumnClaimW} (hcl : ClaimsWAt st.data.dmem (off (reg m0 .r8) workClaimsOff) cs) (hcs : cs.size = 5)
    {ood : StackClaimW} (hood : OodAt st.data.dmem (off (reg m0 .r8) workOodOff) ood)
    (cont : KeccakCont k a m0 bus L rate ood) :
    Eventually (step1 Host.exe) (Done a m0
      ((walkKeccak (progOf m0 (reg m0 .rsi) (reg m0 .rdx)) bus L rate ood (cs ++ tableColumnClaims ev) ev).run s)) st := by
  have hN : tableColumnClaimsStack ≤ 17568 := by decide
  have hsz := NativeVm.Math.Tables.tableColumnClaims_size hsh.1 fun t ht ↦ (hsh.2 t ht).1
  have hfits : cs.size + (tableColumnClaims ev).size ≤ claimCap := by rw [hcs, hsz]; decide
  refine callBlock hp g h b10_in_code (by simp [b10]) exit_b10 ok_b10.1 (by decide) (by decide) hpc
    fun st1 hm1 hC hk1 hs1 hpc1 ↦ ?_
  obtain ⟨-, hrdi, hrsi, hkr⟩ := ok_b10
  have kr : ∀ r ∈ [Reg64.r13, .rbp], reg st1.data r = reg st.data r :=
    fun r hr ↦ hm1.regs r (.reg r) (by simpa using List.all_eq_true.mp hkr r hr)
  have eRdi : reg st1.data .rdi = off (reg m0 .r8) workEvalsOff := (hm1.regs .rdi _ hrdi).trans hrbp
  have eRsi : reg st1.data .rsi = off (reg m0 .r8) workClaimsOff := (hm1.regs .rsi _ hrsi).trans (wptr workClaimsOff)
  have hsW : ∀ {o n : Nat}, o + n ≤ lit% workAreaBytes →
      NativeRustcVm.Layout.Same st.data.dmem st1.data.dmem (off (reg m0 .r8) o) n :=
    fun hle ↦ g.keep (hs1.mono fun _ hq ↦ hq.chg) (by decide) hle (Or.inr (Nat.zero_le _))
  have hev1 := NativeRustcVm.Top.TableEvalsAt.of_same hev (hsW (by decide +kernel))
  have hcl1 := NativeRustcVm.Tables.ClaimsWAt.of_same hcl (hsW (by decide))
  have hRd := hC.rodataAt g hN
  have hpre : TableColumnClaimsPre ev cs st1.data := by
    unfold TableColumnClaimsPre
    simp only [eRdi, eRsi]
    refine ⟨hC.stackOk g hN, ⟨hC.readable g (by decide +kernel) (by decide +kernel),
      hC.offStack g (by decide +kernel) (by decide +kernel) hN, ?_⟩, hev1, hC.readable g (by decide +kernel) (by decide +kernel),
      hC.offStack g (by decide) (by decide) hN, hcl1,
      ⟨hRd.bytesAt .keccakVirtual, hRd.noWrap .keccakVirtual, hRd.apart .keccakVirtual⟩,
      g.wRod (by decide) (by decide) .keccakVirtual⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq]
    exact g.apartW (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine call_then hpc1 (htc ev cs) hpre fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hok, hres, hch, hsv⟩ := hpost
  unfold Changes at hch
  simp only [eRsi] at hres hch
  have hch' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem _ := hch
  have hR : ∀ q, (NativeRustcVm.InRange (off (reg m0 .r8) workClaimsOff) claimsBytes q ∨
      NativeRustcVm.InRange (stackBelow st1.data tableColumnClaimsStack) tableColumnClaimsStack q) →
      ChgS m0 40 workClaimsOff workKeccakOff q := by
    rintro q (hq | hq)
    · have hb := g.inW (by decide) (by decide) hq
      rw [Nat.add_assoc, show workClaimsOff + claimsBytes = workKeccakOff from rfl] at hb
      exact Or.inr hb
    · exact Or.inl (by have := hC.inS g hN hq; omega)
  have h2 := hC.ret g hsv hrsp2 hch' (by decide) (by decide) fun q hq ↦ (hR q hq).chg
  have hs2 : NativeRustcVm.SameOutside st.data.dmem st2.data.dmem (ChgS m0 40 workClaimsOff workKeccakOff) :=
    (hs1.trans (hch'.mono hR)).mono fun _ hq ↦ chgS_join (by decide) (by decide) hq
  have hs2' := hs2.mono fun _ hq ↦ hq.chg
  have hsW2 : ∀ {o n : Nat}, o + n ≤ workClaimsOff →
      NativeRustcVm.Layout.Same st.data.dmem st2.data.dmem (off (reg m0 .r8) o) n :=
    fun hle ↦ g.keep hs2' (by decide) (hle.trans (by decide)) (Or.inl hle)
  have hts2 := g.keepT hts (kept_trans hk1 hsv.2) hs2 (by decide) (by decide)
  refine branch hp g b11_in_code (by simp [b11]) (by simp) h2
    (hpc2.trans (by rw [Nat.add_assoc, b10_next])) hok (fun hb ↦ by simp [hfits] at hb) ?_
  intro st3 _ h3 hd hk hpc3
  have krate : reg st3.data .r13 = reg st.data .r13 :=
    ((hk .r13 (by simp)).trans (hsv.1 .r13 rfl)).trans (kr .r13 (by simp))
  have hrate3 := (congrArg BitVec.toNat krate).trans hrate
  have hrbp3 := ((hk .rbp (by simp)).trans (hsv.1 .rbp rfl)).trans ((kr .rbp (by simp)).trans hrbp)
  have hk5 := hsh.2 opKeccak (by decide)
  have hk2 : keccakInw + keccakInputWords ≤ (ev.getD opKeccak (#[], #[])).2.size := by
    rw [hk5.1]
    decide
  exact cont h3 (hpc3.trans (by rw [Nat.add_assoc, b11_next])) hrate3 hrbp3
    (by rw [hd]; exact g.keepFrame hs2' (by decide) (by decide) (by decide) hn)
    (by rw [hd]; exact hbus.of_same (hsW2 (by decide +kernel)))
    (by rw [hd]; exact hts2) hroots hop
    (by rw [hd]; exact NativeRustcVm.Tables.LayoutWAt.of_same hL (hsW2 (by decide)))
    (by rw [hd]; exact NativeRustcVm.Top.TableEvalsAt.of_same hev (hsW2 (by decide +kernel))) hk5.2 hk2
    (by rw [hd]; exact hres hfits)
    (by rw [hd]; exact NativeRustcVm.Top.OodAt.of_same hood (hsW2 (by decide)))

end
end NativeRustcVmX64.Top.VerifyExecution
