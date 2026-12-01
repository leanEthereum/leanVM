module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Code.F.Keccak_lanes_of_cells_4e45055c
public meta import X86.Code.F.Keccak_lanes_of_cells_4e45055c
public meta import X86.Sym

/-!
# Pilot: `keccak::lanes_of_cells`, a Keccak state from its thirteen VM cells

`lanes_of_cells(odd, cells)` (`crates/stable_prover/lean_vm_core/src/keccak.rs`): the 25 lanes, each the limb of the
cell `CELL_LANES[odd]` places it in, else zero. The table is read-only data the walks know (`cellBytes`, its encoding
of `cellLanes`); one walk per layout, the loop unrolled, decided together.
-/

namespace X86.Pilot.LanesOfCells

open X86.Sym X86.Code.F.Keccak_lanes_of_cells_4e45055c

@[expose] public section

/-- `CELL_LANES[odd]`: each cell's low and high limbs' lanes. -/
def cellLanes : Bool → List (Option Nat × Option Nat)
  | false => (List.range 8).map (fun c => (some (2 * c), some (2 * c + 1))) ++ [(some 16, none)] ++
      (List.range 4).map (fun c => (some (17 + 2 * c), some (18 + 2 * c)))
  | true => [(none, some 0)] ++ (List.range 12).map (fun c => (some (2 * c + 1), some (2 * c + 2)))

/-- The table's bytes: per layout, per cell, the two limbs as (tag, lane) words. -/
def cellBytes : List UInt8 :=
  ([false, true].flatMap fun odd => (cellLanes odd).flatMap fun (lo, hi) =>
    [lo.isSome.toNat, lo.getD 0, hi.isSome.toNat, hi.getD 0]).flatMap fun w =>
      (List.range 8).map fun i => UInt8.ofNat (w / 2 ^ (8 * i))

/-- The table's words, for the walks. -/
def cellKnown : List Write :=
  ([false, true].flatMap fun odd => (cellLanes odd).flatMap fun (lo, hi) =>
    [lo.isSome.toNat, lo.getD 0, hi.isSome.toNat, hi.getD 0]).zipIdx.map fun (w, i) => ⟨3, 8 * i, 8, .lit w⟩

theorem cellKnown_ok : knownOk 3 cellBytes cellKnown = true := by decide +kernel

theorem cellBytes_length : cellBytes.length = 832 := by decide +kernel

/-- Where lane `l` comes from: the offset of the last limb `cellLanes odd` places it in. -/
def laneSrc (odd : Bool) (l : Nat) : Option Nat :=
  (cellLanes odd).zipIdx.foldl (fun acc (p, c) =>
    let acc := if p.1 = some l then some (16 * c) else acc
    if p.2 = some l then some (16 * c + 8) else acc) none

def laneSym (odd : Bool) (l : Nat) : Sym :=
  match laneSrc odd l with
  | some o => .load 1 o 8
  | none => .lit 0

/-- The table's label. -/
def tL : Label := ".Lanon.faeefca68b26"

/-- At the entry, layout `odd`: the output (region 0), the cells (region 1), the return address (region 2), the table
(region 3). -/
def P (odd : Bool) : SState :=
  (init [200, 208, 8, 832] [(.rdi, .ptr 0 0), (.rdx, .ptr 1 0), (.rsp, .ptr 2 0), (.rsi, .lit odd.toNat)]
    [(tL, 3)]).withKnownList cellKnown

def pW (odd : Bool) : Option (List Leaf) := run code jumps [] 0 (P odd)

/-- Layout `odd`'s walk returns each lane from its cell's limb. -/
def pOk (odd : Bool) : Bool :=
  match pW odd with
  | some [lf] => lf.stop == .ret (.load 2 0 8) && ((List.range 25).all fun l => loadSym lf.S.mem 0 (8 * l) 8 == laneSym odd l) &&
      lf.S.reg .rsp == some (.ptr 2 8) && csOk lf.S && writesWithin lf.S [(0, 0, 200)] && lf.S.regions == [200, 208, 8, 832]
  | _ => false

theorem p_ok : pOk false = true ∧ pOk true = true := by decide +kernel

theorem src_ok : ([false, true].all fun b => (List.range 25).all fun l => (laneSrc b l).all (· + 8 ≤ 208)) = true := by
  decide +kernel

def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def cellsOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
def oddOf (m : MachineData) : Bool := (m.regs.get64 .rsi).toNat == 1

section
variable [XHostV]

def lab : BitVec 64 := (Labels.label tL).toBitVec

/-- The precondition: `odd` a Boolean; the output, the cells, the return address and the table data memory, apart,
not wrapping; the table's bytes. -/
structure Pre (m : MachineData) : Prop where
  odd : (m.regs.get64 .rsi).toNat < 2
  oMap : Mapped m.dmem (outOf m) 200
  oNw : NoWrap (outOf m) 200
  cMap : Mapped m.dmem (cellsOf m) 208
  cNw : NoWrap (cellsOf m) 208
  kMap : Mapped m.dmem (rspOf m) 8
  kNw : NoWrap (rspOf m) 8
  tAt : BytesAt m.dmem lab cellBytes
  tNw : NoWrap lab 832
  oc : Apart (outOf m) 200 (cellsOf m) 208
  ok : Apart (outOf m) 200 (rspOf m) 8
  ot : Apart (outOf m) 200 lab 832
  ck : Apart (cellsOf m) 208 (rspOf m) 8
  ct : Apart (cellsOf m) 208 lab 832
  kt : Apart (rspOf m) 8 lab 832

/-- The postcondition: each lane the limb `CELL_LANES[odd]` places it in, else zero; every other byte as it was but
the output; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ l < 25, word m'.dmem (outOf m + BitVec.ofNat 64 (8 * l)) =
      match laneSrc (oddOf m) l with
      | some o => word m.dmem (cellsOf m + BitVec.ofNat 64 o)
      | none => 0) ∧
    SameOutside m.dmem m'.dmem (InRange (outOf m) 200) ∧ Saved m m'

/-- **The contract**: placed anywhere, `lanes_of_cells` places each lane from its cell. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hb : m.regs.get64 .rsi = BitVec.ofNat 64 (oddOf m).toNat := by
    have := hpre.odd
    apply BitVec.eq_of_toNat_eq
    unfold oddOf
    rcases (show (m.regs.get64 .rsi).toNat = 0 ∨ (m.regs.get64 .rsi).toNat = 1 by omega) with h | h <;> rw [h] <;> rfl
  have hok : pOk (oddOf m) = true := by cases oddOf m; exact p_ok.1; exact p_ok.2
  have hsrc : ∀ l < 25, ∀ o, laneSrc (oddOf m) l = some o → o + 8 ≤ 208 := by
    intro l hl o ho
    have h := src_ok
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    have h' := (by cases oddOf m; exact h.1 l hl; exact h.2 l hl : (laneSrc (oddOf m) l).all (· + 8 ≤ 208) = true)
    rw [ho] at h'
    simpa using h'
  unfold pOk at hok
  split at hok
  next lf hlf =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
    obtain ⟨⟨⟨⟨⟨hstop, hw⟩, hsp⟩, hcs⟩, hww⟩, hreg⟩ := hok
    have hmapT : Mapped m.dmem lab 832 := fun i hi => by
      rw [hpre.tAt i (by rw [cellBytes_length]; exact hi)]
      rfl
    let E := Env.ofMachine m [(outOf m, 200), (cellsOf m, 208), (rspOf m, 8), (lab, 832)] (fun _ => 0) 0
    have hwf : E.WF := Env.wf_of ⟨⟨hpre.oMap, hpre.oNw⟩, ⟨hpre.cMap, hpre.cNw⟩, ⟨hpre.kMap, hpre.kNw⟩,
      ⟨hmapT, hpre.tNw⟩, trivial⟩ (by simp [E, hpre.oc, hpre.ok, hpre.ot, hpre.ck, hpre.ct, hpre.kt])
    have hm : Match E (P (oddOf m)) m := by
      have h0 : Match E (init [200, 208, 8, 832] [(.rdi, .ptr 0 0), (.rdx, .ptr 1 0), (.rsp, .ptr 2 0),
          (.rsi, .lit (oddOf m).toNat)] [(tL, 3)]) m :=
        match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
          ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
          hb, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
      exact h0.withKnownTable (r := 3) hpre.tAt cellKnown_ok
    refine walk_then hp hlf hwf ⟨by simp only [hstop]; trivial, trivial⟩ rfl hm
      ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
    rw [hstop] at hpc'
    obtain ⟨hpcR, hspR⟩ := hm'.ret_frame (r := 2) (sz := 8) rfl hpre.kMap (by decide) rfl hsp hpc'
    refine ⟨hpcR, hspR, fun l hl => ?_, ?_, hm'.calleeSaved hcs, hm'.kept hwf, hm'.df⟩
    · rw [hm'.word hwf (r := 0) (o := 8 * l) (sz := 200) (by rw [hreg]; rfl) rfl (by omega), hw l hl]
      unfold laneSym
      split
      · rename_i o ho
        exact load_eq (r := 1) rfl hpre.cMap (hsrc l hl o ho)
      · rfl
    · have h := hm'.sameOutside_range hwf hww (r := 0) (sz := 200) (lo := 0) (hi := 200) rfl hpre.oNw (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
  next => exact absurd hok Bool.false_ne_true

end

end

end X86.Pilot.LanesOfCells
