module

public import ProverAsm.Commit.X64.RunLayers.Quad.Kit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Quad.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3

/-!
# The radix-4 closure: its panic blocks

Each panic block (`panics`) loads its arguments and calls `slice_index_fail` or `panic_fmt`, a stop
entry. The cuts' walks stop at the block's label, so that each walk's calls return to its cut's
`ret`; from there a walk of its own, from a cut that knows only RSP, 8 into 48 bytes of the stack
(the block reads at most `24(%rsp)` and pushes the return address below RSP), reaches the call
(`stop_of`). `At2.stop` is that from a cut's leaf, RSP 8 into a region of the cut.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverAsm.Commit.X64.RunLayers.Lone (rsp_sub)
open ProverX64V3Clmul.Ntt.RunLayersClosure3

set_option Elab.async false

@[expose] public section

/-- A panic block's cut at directive `i`, its call returning to `ret`: RSP 8 into region `0`, 48
bytes of the stack. -/
def pcut (i ret : Nat) : Cut :=
  { i, rs := [(0, 48)], regs := [(.rsp, .ptr 0 8)], words := [], ret }

end

sym_walk wP109 := run code (jumpTable code) [] 109 (pcut 109 113).S
sym_walk wP1441 := run code (jumpTable code) [] 1441 (pcut 1441 1447).S
sym_walk wP1447 := run code (jumpTable code) [] 1447 (pcut 1447 1454).S
sym_walk wP1454 := run code (jumpTable code) [] 1454 (pcut 1454 1458).S
sym_walk wP1458 := run code (jumpTable code) [] 1458 (pcut 1458 1464).S
sym_walk wP1464 := run code (jumpTable code) [] 1464 (pcut 1464 1470).S
sym_walk wP1470 := run code (jumpTable code) [] 1470 (pcut 1470 1476).S
sym_walk wP1476 := run code (jumpTable code) [] 1476 (pcut 1476 1482).S
sym_walk wP1482 := run code (jumpTable code) [] 1482 (pcut 1482 1486).S
sym_walk wP1486 := run code (jumpTable code) [] 1486 (pcut 1486 1489).S
sym_walk wP1489 := run code (jumpTable code) [] 1489 (pcut 1489 1496).S
sym_walk wP1496 := run code (jumpTable code) [] 1496 (pcut 1496 1500).S
sym_walk wP1500 := run code (jumpTable code) [] 1500 (pcut 1500 1505).S
sym_walk wP1505 := run code (jumpTable code) [] 1505 (pcut 1505 1509).S

public section

section
variable [Host] {k : Nat}

/-- **A panic block reaches a stop entry**, from any machine whose 48 bytes from 8 below RSP are
data memory, not wrapping. -/
theorem stop_of (hp : Placed code k) {i ret : Nat} {cs : List (SBool × Bool)} {S' : SState}
    {l : Label} (hw : run code (jumpTable code) [] i (pcut i ret).S = some [⟨cs, S', .call l ret⟩])
    (hl : l ∈ stopEntries) {m : MachineData} (hnw : (rspOf m - 8#64).toNat + 48 ≤ 2 ^ 64)
    (hmap : Mapped m.dmem (rspOf m - 8#64) 48) :
    Eventually (step1 Host.exe) AtStop ⟨m, Host.addrOf (k + i)⟩ := by
  let g : Nat → BitVec 64 := fun _ => rspOf m - 8#64
  have hR : (pcut i ret).regions g = [(rspOf m - 8#64, 48)] := rfl
  have hwf : ((pcut i ret).envAt k g m).WFRo := by
    refine ⟨fun r b n h => ?_, fun r b n h => ?_, fun r r' b b' n n' _ hne h h' => ?_⟩
    · match r, h with
      | 0, h => cases h; exact hnw
    · match r, h with
      | 0, h => cases h; exact hmap
    · match r, r', h, h' with
      | 0, 0, _, _ => exact absurd rfl hne
  have hm : Match ((pcut i ret).envAt k g m) (pcut i ret).S m := by
    refine Cut.match_of (fun p hp => ?_) (fun w hw => by simp [pcut] at hw)
      (fun p hp => by simp [pcut] at hp) (fun p hp => by simp [pcut] at hp)
      (fun p hp => by simp [pcut] at hp)
    simp only [pcut, List.mem_singleton] at hp
    subst hp
    show rspOf m = ((pcut i ret).env g m _).base 0 + BitVec.ofInt 64 8
    rw [Env.base_eq (b := rspOf m - 8#64) (n := 48) rfl]
    simp only [BitVec.ofInt_ofNat]
    exact (BitVec.sub_add_cancel _ _).symm
  exact walk_then hp hw hwf ⟨rfl, trivial⟩ rfl hm
    ⟨fun st h => .done _ (h.2.2.call_stop fun st h => ⟨l, hl, h⟩), trivial⟩

/-- **A leaf at a panic block** reaches a stop entry, given RSP 8 into a region of the cut, with 40
bytes above it. -/
theorem At2.stop {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {S : SState} (hA : At2 k m0 fsz Out H A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hp : Placed code k) {i ret : Nat} {cs : List (SBool × Bool)} {S' : SState} {l : Label}
    (hw : run code (jumpTable code) [] i (pcut i ret).S = some [⟨cs, S', .call l ret⟩])
    (hl : l ∈ stopEntries) (hpc : st'.pc = Host.addrOf (k + i)) {r o : Nat}
    (hrsp : S.reg .rsp = some (.ptr r o)) {b : BitVec 64} {n : Nat}
    (hr : (A.regions g)[r]? = some (b, n)) (ho : 8 ≤ o) (hon : o + 40 ≤ n) :
    Eventually (step1 Host.exe) AtStop st' := by
  have hb : (A.envAt k g st.data).regions[r]? = some (b, n) := hr
  have hnw := hA.wf.noWrap r b n hb
  have hk := hm.kept_ro hA.wf
  have hrs : rspOf st'.data = b + BitVec.ofNat 64 o := by
    rw [rspOf, hm.regs _ _ hrsp]
    show (A.envAt k g st.data).base r + BitVec.ofInt 64 (o : Int) = _
    rw [Env.base_eq hb, BitVec.ofInt_natCast]
  have he : rspOf st'.data - 8#64 = b + BitVec.ofNat 64 (o - 8) := by
    rw [hrs]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      rsp_sub (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega
  obtain ⟨d, pc⟩ := st'
  simp only at hpc
  subst hpc
  refine stop_of hp hw hl (by rw [he, toNat_add_ofNat _ _ (by omega)]; omega) fun j hj => ?_
  rw [he, addr_add]
  exact hk _ (hA.wf.mapped r b n hb _ (by omega))

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
