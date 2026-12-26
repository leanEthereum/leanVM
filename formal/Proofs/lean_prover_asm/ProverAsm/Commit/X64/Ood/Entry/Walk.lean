module

public import ProverAsm.Commit.X64.Ood.Entry.Cut
public import ProverAsm.Commit.X64.Ood.Sample
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Ood.Entry.Cut
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The way from `commit_keeping` to `ood_sample`: the walk to `add_root`'s call

`call_at`: from any state at 3673 whose frame is data memory, the machine reaches `add_root`'s entry with the
`ProverState`'s address in RDI, the root's in RSI and the return address 3677. RSP is 8 lower, RBP, R13, R14 and the
direction flag are as before, and only the callees' return slot changed.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk wA := run code [] [3677] cA.i cA.S

/-- The call's registers: the `ProverState` at `960`, the root at `2688`, RSP the callees' return slot, and the
registers kept; the walk writes the return slot. -/
theorem wA_ok : (wA.S0.reg .rdi = some (.ptr 0 968) ∧ wA.S0.reg .rsi = some (.ptr 0 2696) ∧
    wA.S0.reg .rsp = some (.ptr 0 0)) ∧ (wA.S0.reg .rbp = some (.var Reg64.rbp.idx) ∧
    wA.S0.reg .r13 = some (.var Reg64.r13.idx) ∧ wA.S0.reg .r14 = some (.var Reg64.r14.idx)) ∧
    writesWithin wA.S0 [(0, 0, 8)] = true := by
  decide +kernel

section
variable [Host] {k : Nat} {m : MachineData}

/-- **A state at 3673 is at the cut `cA`**, the frame with the return slot data memory. -/
theorem start_cA (h8 : 8 ≤ (rspOf m).toNat) (hnw : NoWrap (rspOf m) 2888)
    (hmap : Mapped m.dmem (Fragment.fragBase m) 2896) :
    At2 k m 8 (fun _ => False) (fun _ _ => False) cA (fun _ d => d = m) (startG m) ⟨m, Host.addrOf (k + cA.i)⟩ := by
  have hwf : (cA.envAt k (startG m) m).WFRo := by
    refine ⟨fun r b n hr => ?_, fun r b n hr i hi => ?_, fun r r' b b' n n' _ hne hr hr' => ?_⟩
    · match r, hr with
      | 0, hr =>
        cases hr
        show (rspOf m - BitVec.ofNat 64 8).toNat + 2896 ≤ 2 ^ 64
        rw [Fragment.fragBase_toNat (m := m) h8]
        unfold NoWrap at hnw
        omega
    · match r, hr with
      | 0, hr => cases hr; exact hmap i hi
    · match r, r', hr, hr' with
      | 0, 0, _, _ => exact absurd rfl hne
  have hb0 : (cA.envAt k (startG m) m).base 0 = rspOf m - BitVec.ofNat 64 8 := rfl
  have hfix : Fixed m 8 (startG m) :=
    ⟨fun r => by
      show (if r.idx < 18 then fixedG m 8 r.idx else _) = _
      simp only [show r.idx < 18 by cases r <;> decide, ↓reduceIte]
      exact fixedG_reg m 8 r, rfl, BitVec.sub_add_cancel _ _⟩
  refine ⟨rfl, hfix, hwf, Cut2.match_of (fun q hq => ?_) (fun w hw => by simp [cA] at hw)
    (fun q hq => by simp [cA] at hq) (fun q hq => by simp [cA] at hq) (fun q hq => by simp [cA] at hq)
    (fun q hq => by simp [cA] at hq), Kept.refl _, SameOutside.refl _ _, fun _ _ _ _ _ _ _ h => h.elim,
    fun r hr => by simp [cA] at hr, rfl⟩
  simp only [cA, keepR, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · show rspOf m = (cA.envAt k (startG m) m).base 0 + BitVec.ofInt 64 8
    rw [hb0]
    exact (BitVec.sub_add_cancel _ _).symm
  · exact (hfix.regs .rbp).symm
  · exact (hfix.regs .r13).symm
  · exact (hfix.regs .r14).symm

/-- **From 3673 to `add_root`'s entry.** -/
theorem call_at (hp : Placed code k) (h8 : 8 ≤ (rspOf m).toNat) (hnw : NoWrap (rspOf m) 2888)
    (hmap : Mapped m.dmem (Fragment.fragBase m) 2896) {R : MachineState → Prop}
    (cont : ∀ m2 : MachineData, rspOf m2 = Fragment.fragBase m → retOf m2 = Host.addrOf (k + 3677) →
      reg m2 .rdi = frameAt m 960 → reg m2 .rsi = frameAt m 2688 → reg m2 .rbp = reg m .rbp →
      reg m2 .r13 = reg m .r13 → reg m2 .r14 = reg m .r14 → m2.df = m.df → Kept m.dmem m2.dmem →
      SameOutside m.dmem m2.dmem (InRange (Fragment.fragBase m) 8) →
      Eventually (step1 Host.exe) R
        ⟨m2, Kraken.Labels.label! ProverAsm.Statement.TranscriptTier.addRootSym⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + 3673)⟩ := by
  have hA := start_cA (k := k) h8 hnw hmap
  refine At2.walk (cuts := [3677]) (jt := []) hp hA wA ⟨rfl, trivial⟩ ⟨fun s hs => ?_, trivial⟩
  have hm : Match (cA.envAt k (startG m) m) wA.S0 s.data := hs.1
  have hpc : s.pc = Kraken.Labels.label! ProverAsm.Statement.TranscriptTier.addRootSym := hs.2.2.1
  have hret : retOf s.data = Host.addrOf (k + 3677) := hs.2.2.2
  obtain ⟨⟨rdi, rsi, rsp⟩, ⟨rbp, r13, r14⟩, hwr⟩ := wA_ok
  have h0 : (cA.envAt k (startG m) m).regions[0]? = some (Fragment.fragBase m, 2896) :=
    Fragment.region0 hA (size := 2888) rfl m
  have hb0 : (cA.envAt k (startG m) m).base 0 = Fragment.fragBase m := Fragment.base17 hA
  have ptr : ∀ {r : Reg64} {o : Nat}, 8 ≤ o → wA.S0.reg r = some (.ptr 0 o) → reg s.data r = frameAt m (o - 8) :=
    fun ho hr => by
      have := hm.regs _ _ hr
      simp only [Sym.eval] at this
      rw [hb0] at this
      exact this.trans (Fragment.fragBase_add m ho)
  obtain ⟨d, pc⟩ := s
  simp only at hpc hret hm
  subst hpc
  refine cont d ?_ hret (ptr (o := 968) (by decide) rdi) (ptr (o := 2696) (by decide) rsi)
    ((hm.regs _ _ rbp).trans (hA.fixed.regs .rbp)) ((hm.regs _ _ r13).trans (hA.fixed.regs .r13))
    ((hm.regs _ _ r14).trans (hA.fixed.regs .r14)) hm.df (hm.kept_ro hA.wf)
    ((hm.sameOutside_within hA.wf hwr).mono fun a ha => retSlot_of_inLim h8 hnw h0 ha)
  have := hm.regs _ _ rsp
  simp only [Sym.eval] at this
  rw [hb0] at this
  exact this.trans (BitVec.add_zero _)

end

end

end ProverAsm.Commit.X64.Ood.Entry
