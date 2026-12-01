module

public import X86.Pilot.DRdGeo
public import X86.Pilot.DRdMul
public import X86.Pilot.ADEqT
import all X86.Pilot.DRdWalks
public meta import X86.Code.F.Deferred_round_58de4d22
public meta import X86.Sym

/-!
# `round`: the entry and the loop's head

The entry (`w0`) spills the arguments and the saves into the frame and reaches the loop's head (31) with no pair
summed (`entry`); `u`'s two elements exclude the empty loop's leaf. At the head (`L31 i`), pairs `0..i` of `u` and `m`
are summed (`accM`) in R15:RBX (`g1`) and R14:R12 (`g_inf`).
-/

namespace X86.Pilot.DRd

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)
open X86.Pilot.DRdWalks X86.Code.F.Deferred_round_58de4d22
open X86.Pilot.LayerMulAdd (tV tVal tV_val)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-- Pairs `0..i` of `roundMsg`'s sums. -/
def accM (g : V) (u mm : List V) (i : Nat) : V × V :=
  (List.range i).foldl (fun (acc : V × V) i =>
    let (u0, u1) := (u.getD (2 * i) 0, u.getD (2 * i + 1) 0)
    let (m0, m1) := (mm.getD (2 * i) 0, mm.getD (2 * i + 1) 0)
    (acc.1 ^^^ mulF128 g u1 m1, acc.2 ^^^ mulF128 g (u0 ^^^ u1) (m0 ^^^ m1))) (0, 0)

theorem roundMsg_eq (g : V) (u mm : List V) : roundMsg g u mm = accM g u mm (u.length / 2) := rfl

theorem accM_succ (g : V) (u mm : List V) (i : Nat) : accM g u mm (i + 1) =
    ((accM g u mm i).1 ^^^ mulF128 g (u.getD (2 * i + 1) 0) (mm.getD (2 * i + 1) 0),
      (accM g u mm i).2 ^^^ mulF128 g (u.getD (2 * i) 0 ^^^ u.getD (2 * i + 1) 0)
        (mm.getD (2 * i) 0 ^^^ mm.getD (2 * i + 1) 0)) := by
  unfold accM
  rw [List.range_succ, List.foldl_append]
  rfl

/-- Element `j` of a vector. -/
theorem vecV_getD (d : DataMem) (v : BitVec 64) {j : Nat} (hj : j < lenAt d v) :
    (vecV d v).getD j 0 = word128 d (ptrAt d v + BitVec.ofNat 64 (16 * j)) := by
  simp only [vecV, elV, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some]

theorem lcpi26 : ((X86.Code.image.find ".LCPI.Leaves_4f5325c5.5").map fun p => usizes p.1) = some 16 := by decide +kernel
theorem lcpi298 : ((X86.Code.image.find ".LCPI.Leaves_4f5325c5.5").map fun p => usizes p.1) = some 16 := by decide +kernel
theorem rcSize : ((X86.Code.image.find KeccakF.rcL).map fun p => usizes p.1) = some 192 := by decide +kernel

/-- Two ranges of a layout, as numbers. -/
macro "lay_ap " h:term:max i:num j:num " as " x:ident : tactic => `(tactic| (
  have $x := Lay.ap $h (i := $i) (j := $j) (by decide) (by simp [blks, hdrs])
  simp only [Fx, blks, hdrs, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem_cons_succ,
    List.getElem_cons_zero, SepR] at $x:ident))

section
variable [XHostV] [AllocModel]

/-- `G_SPILL` at `.LCPI.Leaves_4f5325c5.5`. -/
def T26 : BitVec 64 := (Labels.label ".LCPI.Leaves_4f5325c5.5").toBitVec

/-- The loop's head with pairs `0..i` summed. -/
structure L31 (k K : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 31)
  lt : i < lenAt m.dmem (uOf m) / 2
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  cf : CallFrame m (B m) (ws m) st.data
  ut : SameOutside m.dmem st.data.dmem (InRange (B m) 152)
  rcx : reg st.data .rcx = ptrAt m.dmem (uOf m)
  rdx : reg st.data .rdx = ptrAt m.dmem (mOf m)
  rsi : reg st.data .rsi = word m.dmem (mOf m + BitVec.ofNat 64 16)
  rdi : (reg st.data .rdi).toNat = 2 * ((lenAt m.dmem (uOf m) + 1) / 2)
  rax : (reg st.data .rax).toNat = 2 * (lenAt m.dmem (uOf m) / 2)
  r8 : reg st.data .r8 = BitVec.ofNat 64 (2 * i)
  r9 : reg st.data .r9 = BitVec.ofNat 64 (12 + 16 * i)
  mm0 : st.data.zmms.get512 .mm0 = tVal
  r15 : reg st.data .r15 = ADModel.lo (accM gS (vecV m.dmem (uOf m)) (vecV m.dmem (mOf m)) i).1
  rbx : reg st.data .rbx = ADModel.hi (accM gS (vecV m.dmem (uOf m)) (vecV m.dmem (mOf m)) i).1
  r14 : reg st.data .r14 = ADModel.lo (accM gS (vecV m.dmem (uOf m)) (vecV m.dmem (mOf m)) i).2
  r12 : reg st.data .r12 = ADModel.hi (accM gS (vecV m.dmem (uOf m)) (vecV m.dmem (mOf m)) i).2

variable {K : Nat} {m : MachineData}

/-- The entry's environment. -/
abbrev E0 (k : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(B m, 160), (T26, 16), (uOf m, 24), (mOf m, 24)] (fun _ => 0) (Host.addrOf (k + 124)).toBitVec

theorem t26_bytes (hpre : Pre K m) : BytesAt m.dmem T26 ImageFacts.gSpill :=
  Loaded.bytesAt (l := ".LCPI.Leaves_4f5325c5.5") hpre.rd.img (by decide +kernel)

theorem t26_tbl (hpre : Pre K m) : NoWrap T26 16 ∧ T26.toNat % 16 = 0 :=
  hpre.rd.tbl ".LCPI.Leaves_4f5325c5.5" (by simp)

/-- `u`'s length word is at least two. -/
theorem nu2 (hpre : Pre K m) : 2 ≤ (nuW m).toNat := hpre.u2

end

end

end X86.Pilot.DRd
