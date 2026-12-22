module

public import ProverAsm.Commit.X64.Ood.Cuts
public import ProverAsm.Commit.X64.Keep.Start
public import ProverAsm.Runtime.Fragment
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# The fragment's start: `OodPre` is at the cut `c0`

At the fragment's start `m` (`proveOodLoc`, directive 3677), the machine is at `c0` (`start_at`), as a function
entered from `m` with `fsz = 8`: ghost 17, region 0's base, is RSP − 8, so that frame slot `o(%rsp)` is offset
`o + 8` of region 0 (`Ood.Cuts`). The ghosts (`startG`): below 18 the fixed ones (`fixedG`); 18 and 19 the live-in
frame words `120` (`log_n`) and `160` (the stack's buffer). The one region is the frame (`FragmentFrame`, its return
slot from the stack, `StackOk` with at least 8 bytes). The outer memory `Out` is a parameter, apart from it.
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

@[expose] public section

/-- The ghosts at the start `m`: the fixed ones, the live-in frame words. -/
def startG (m : MachineData) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG m 8 j else
  match j with
  | 18 => word m.dmem (frameAt m 120)
  | 19 => word m.dmem (frameAt m 160)
  | _ => 0

/-- The region of every cut up to the append at the start `m`: the frame from RSP − 8. -/
def oodRegions (m : MachineData) : List (BitVec 64 × Nat) := [(rspOf m - BitVec.ofNat 64 8, 2896)]

theorem c0_regions (m : MachineData) : c0.regions (startG m) = oodRegions m := rfl

section
variable [Host]

theorem c0_env_regions (m d : MachineData) (k : Nat) :
    (c0.envAt k (startG m) d).regions = oodRegions m := rfl

/-- **The fragment's start is at `c0`**: from `OodPre` (with at least 8 bytes of stack, the return slot below RSP),
at directive 3677 of code placed at `k`, as a function entered from `m` with `fsz = 8`, the ghosts `startG m`, an
outer memory `Out` apart from the frame, any heap part `H` and facts `P` that hold at the start. -/
theorem start_at {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tlsIndex dtpoff : BitVec 64}
    {sc : Scratches} {sponge : Sponge} {proof : List UInt8} {buf : BitVec 64} {cap0 : Nat} {stack : List K}
    {m : MachineData} {k : Nat}
    (h : OodPre rt S σ T pool wp cell tlsIndex dtpoff sc proveOodLoc sponge proof buf cap0 stack m) (hS : 8 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hOut : ∀ p, Out p → ¬ InRegions (oodRegions m) p) (hP : P (startG m) m) :
    At2 k m 8 Out H c0 P (startG m) ⟨m, Host.addrOf (k + c0.i)⟩ := by
  obtain ⟨-, -, hF, hRt, -⟩ := h
  have hstk := hRt.1
  have hfm : Mapped m.dmem (rspOf m - BitVec.ofNat 64 8) 2896 := hF.mapped hstk hS
  have hmap : Mapped m.dmem (rspOf m) 2888 := hF.2.2.1
  have hnw : NoWrap (rspOf m) 2888 := hF.2.1
  have h8 := hF.1
  have hwf : (c0.envAt k (startG m) m).WFRo := by
    refine ⟨fun r b n hr => ?_, fun r b n hr i hi => ?_, fun r r' b b' n n' _ hne hr hr' => ?_⟩
    · match r, hr with
      | 0, hr =>
        cases hr
        show (rspOf m - BitVec.ofNat 64 8).toNat + 2896 ≤ 2 ^ 64
        rw [Fragment.fragBase_toNat (m := m) h8]
        unfold NoWrap at hnw
        omega
    · match r, hr with
      | 0, hr => cases hr; exact hfm i hi
    · match r, r', hr, hr' with
      | 0, 0, _, _ => exact absurd rfl hne
  have hb0 : (c0.envAt k (startG m) m).base 0 = rspOf m - BitVec.ofNat 64 8 := rfl
  -- a live-in frame word's bytes
  have hin : ∀ o, o + 8 ≤ 2888 → ∀ i < 8, m.dmem.get? ((c0.envAt k (startG m) m).base 0 +
      BitVec.ofNat 64 (o + 8 + i)) = some (byteOf (word m.dmem (frameAt m o)) i) := fun o ho i hi => by
    rw [hb0, Fragment.fragBase_add m (by omega), show o + 8 + i - 8 = o + i by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc]
    exact get?_of_word (hmap.shift (o := o) (n' := 8) ho) hi
  have hfix : Fixed m 8 (startG m) :=
    ⟨fun r => by
      show (if r.idx < 18 then fixedG m 8 r.idx else _) = _
      simp only [show r.idx < 18 by cases r <;> decide, ↓reduceIte]
      exact fixedG_reg m 8 r, rfl, BitVec.sub_add_cancel _ _⟩
  refine ⟨rfl, hfix, hwf, Cut2.match_of (fun q hq => ?_) (fun w hw i hi => ?_) (fun q hq => by simp [c0] at hq)
    (fun q hq => by simp [c0] at hq) (fun q hq => by simp [c0] at hq) (fun q hq => by simp [c0] at hq),
    Kept.refl _, SameOutside.refl _ _, fun r b n hr _ i hi hO => ?_, fun r hr => by simp [c0] at hr, hP⟩
  · simp only [c0, keepR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · show rspOf m = (c0.envAt k (startG m) m).base 0 + BitVec.ofInt 64 8
      rw [hb0]
      exact (BitVec.sub_add_cancel _ _).symm
    · exact (hfix.regs .rbp).symm
    · exact (hfix.regs .r13).symm
    · exact (hfix.regs .r14).symm
  · simp only [c0, inW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hin 120 (by omega) i hi
    · exact hin 160 (by omega) i hi
  · rw [c0_regions] at hr
    match r, hr with
    | 0, hr =>
      cases hr
      exact hOut _ hO ⟨_, List.mem_singleton_self _, Keep.inRange_add _ hi (by omega)⟩

end

end

end ProverAsm.Commit.X64.Ood
