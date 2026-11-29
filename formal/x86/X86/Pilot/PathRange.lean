module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Code.F.Scheme_path_range
public meta import X86.Code.F.Scheme_path_range
public meta import X86.Sym

/-!
# Pilot: `lean_sphincs::scheme::path_range`, a layer's path among a signature's nodes

`path_range(layer) = start..start + LAYER_HEIGHTS[layer]`, `start` the heights below (`crates/lean_sphincs/src/scheme.rs`),
the heights a read-only table. One walk per layer (three), each unrolling the sum.
-/

namespace X86.Pilot.PathRange

open X86.Sym X86.Code.F.Scheme_path_range

@[expose] public section

/-- The heights' label. -/
def hL : Label := ".Lanon.2a5b96b8005186808ee6a69cd09d91e1.1"

/-- The heights, as their table's words. -/
def heightsKnown : List Write := [⟨1, 0, 8, .lit 8⟩, ⟨1, 8, 8, .lit 8⟩, ⟨1, 16, 8, .lit 10⟩]

/-- At the entry, layer `v`: the return address (region 0), the heights (region 1). -/
def P (v : Nat) : SState := (init [8, 24] [(.rsp, .ptr 0 0), (.rdi, .lit v)] [(hL, 1)]).withKnownList heightsKnown

/-- Layer `v`'s walk. -/
def pW (v : Nat) : Option (List Leaf) := run code jumps [] 0 (P v)

/-- `LAYER_HEIGHTS`. -/
def heights : List Nat := [8, 8, 10]
def startH (v : Nat) : Nat := (heights.take v).sum
def finH (v : Nat) : Nat := startH v + heights.getD v 0

/-- The heights' bytes, little-endian words. -/
def heightBytes : List UInt8 := [8, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]

theorem known_ok : knownOk 1 heightBytes heightsKnown = true := by decide

/-- Layer `v`'s walk returns the range. -/
def pOk (v : Nat) : Bool :=
  match pW v with
  | some [lf] => lf.stop == .ret (.load 0 0 8) && lf.S.reg .rax == some (.lit (startH v)) &&
      lf.S.reg .rdx == some (.lit (finH v)) && lf.S.reg .rsp == some (.ptr 0 8) && csOk lf.S && lf.S.mem == []
  | _ => false

theorem p_ok : ∀ v < 3, pOk v = true := by decide +kernel

section
variable [Host]

def lab : BitVec 64 := (Labels.label hL).toBitVec

/-- The precondition: a layer below 3, the heights' table, the return address. -/
structure Pre (m : MachineData) : Prop where
  lt : (m.regs.get64 .rdi).toNat < 3
  hAt : BytesAt m.dmem lab heightBytes
  hNw : NoWrap lab 24
  kMap : Mapped m.dmem (rspOf m) 8
  kNw : NoWrap (rspOf m) 8
  hk : Apart lab 24 (rspOf m) 8

def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax = BitVec.ofNat 64 (startH (m.regs.get64 .rdi).toNat) ∧
    m'.regs.get64 .rdx = BitVec.ofNat 64 (finH (m.regs.get64 .rdi).toNat) ∧ m'.dmem = m.dmem ∧ Saved m m'

/-- **The contract**: placed anywhere, `path_range` returns layer `layer`'s range. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  obtain ⟨v, hv⟩ : ∃ v, v = (m.regs.get64 .rdi).toNat := ⟨_, rfl⟩
  have hv3 : v < 3 := hv ▸ hpre.lt
  have h := p_ok v hv3
  unfold pOk at h
  split at h
  next lf hlf =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hstop, hax⟩, hdx⟩, hsp⟩, hcs⟩, hmem⟩ := h
    let E := Env.ofMachine m [(rspOf m, 8), (lab, 24)] (fun _ => 0) 0
    have hmapL : Mapped m.dmem lab 24 := fun i hi => by
      rw [hpre.hAt i (by simp only [heightBytes, List.length_cons, List.length_nil]; omega)]
      rfl
    have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hmapL, hpre.hNw⟩, trivial⟩
      (by simp [E, Apart] at *; have := hpre.hk; unfold Apart at this; omega)
    have hm : Match E (P v) m := by
      have h0 : Match E (init [8, 24] [(.rsp, .ptr 0 0), (.rdi, .lit v)] [(hL, 1)]) m :=
        match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
          (show m.regs.get64 .rdi = (Sym.lit v).eval E from BitVec.eq_of_toNat_eq (by
            show (m.regs.get64 .rdi).toNat = (BitVec.ofNat 64 v).toNat
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact hv.symm)), trivial⟩
          ⟨rfl, trivial⟩ trivial trivial
      exact h0.withKnownTable (r := 1) hpre.hAt known_ok
    refine walk_then hp hlf hwf ⟨by simp only [hstop]; trivial, trivial⟩ rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
    rw [hstop] at hpc'
    have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hmem
    refine ⟨?_, ?_, ?_, ?_, hd, hm'.calleeSaved hcs, hd ▸ Kept.refl _, hm'.df⟩
    · rw [show st'.pc = _ from hpc', show (Sym.load 0 0 8).eval E = E.load 0 0 8 from rfl,
        load_eq (r := 0) rfl hpre.kMap (by decide), BitVec.add_zero]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp,
        show (Sym.ptr 0 8).eval E = rspOf m + BitVec.ofNat 64 8 from eval_ptr rfl 8]
    · rw [hm'.regs .rax _ hax, ← hv]
      rfl
    · rw [hm'.regs .rdx _ hdx, ← hv]
      rfl
  next => exact absurd h Bool.false_ne_true

end

end

end X86.Pilot.PathRange
