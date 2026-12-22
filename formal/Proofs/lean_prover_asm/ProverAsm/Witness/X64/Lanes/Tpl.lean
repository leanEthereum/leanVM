module

public import Elf.X64.Sym.Walk
public import ProverAsm.Witness.X64.Lanes.Template
public import Elf.X64.Sym.Cfg.Frame

/-!
# Templates of the executor's state from machine facts

A walk starts from a symbolic state that some machine state satisfies. `Tpl` is such a state's
description: the regions' sizes and which are read only, the registers, labels, bounds and aliases
(`initRo`'s arguments), the words of memory it knows and the vector registers' lanes.

- `Tpl.S`: the symbolic state; `Tpl.env m regions vars ret`: the environment of the machine state
  `m` with the regions' bases and sizes `regions` and the ghosts `vars`;
- `Tpl.match_of`: the machine state is what the template says when each register, label, bound,
  alias, known word and vector register holds;
- `Tpl.wf_of`: the environment is well formed when each region is mapped and does not wrap, and each
  writable region is apart from every other.
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- A template of a symbolic state. -/
structure Tpl where
  sizes : List Nat
  ro : List Nat := []
  regs : List (Reg64 × Sym) := []
  labels : List (Label × Nat) := []
  bounds : List (Sym × Nat) := []
  aliases : List (Sym × Nat × Int) := []
  known : List Write := []
  vregs : List (RegMm × List Sym) := []

/-- The template's symbolic state. -/
def Tpl.S (t : Tpl) : SState :=
  { initRo t.ro t.sizes t.regs t.labels t.bounds t.aliases with known := t.known, vregs := t.vregs }

section
variable [Kraken.Labels]

/-- The template's environment at `m`: the regions `regions`, the ghosts `vars`, the return address
`ret`. -/
def Tpl.env (t : Tpl) (m : MachineData) (regions : List (BitVec 64 × Nat))
    (vars : Nat → BitVec 64) (ret : BitVec 64 := 0) : Env :=
  { Env.ofMachine m regions vars ret with roRegions := t.ro }

end

end

public section

variable [Kraken.Labels]

/-- **The machine state is what the template says.** -/
theorem Tpl.match_of {t : Tpl} {m : MachineData} {regions : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} (hr : RegionsOk t.sizes regions)
    (hregs : ∀ p ∈ t.regs, m.regs.get64 p.1 = p.2.eval (t.env m regions vars ret))
    (hlabels : ∀ p ∈ t.labels, (t.env m regions vars ret).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hbounds : ∀ p ∈ t.bounds, (p.1.eval (t.env m regions vars ret)).toNat < p.2)
    (haliases : ∀ p ∈ t.aliases, p.1.eval (t.env m regions vars ret) =
      (t.env m regions vars ret).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hknown : ∀ w ∈ t.known, ∀ i < w.n,
      m.dmem.get? ((t.env m regions vars ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (t.env m regions vars ret)) i))
    (hv : ∀ p ∈ t.vregs, VecOk (t.env m regions vars ret) p.2 (m.zmms.get512 p.1)) :
    Match (t.env m regions vars ret) t.S m := by
  have hall : ∀ {α : Type} {P : α → Prop} {l : List α}, (∀ a ∈ l, P a) → AllOf P l := by
    intro α P l h
    induction l with
    | nil => trivial
    | cons a l ih => exact ⟨h a List.mem_cons_self, ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)⟩
  have h0 := match_ofMachine_ro (m := m) (regions := regions) (vars := vars) (ret := ret)
    (ro := t.ro) (sregions := t.sizes) (known := t.regs) (labels := t.labels) (bounds := t.bounds)
    (aliases := t.aliases) hr (hall hregs) (hall hlabels) (hall hbounds) (hall haliases)
  refine { h0 with known := hknown, vregs := fun r ls hl ↦ ?_ }
  have hl' : vlookup r t.vregs = some ls := hl
  exact hv (r, ls) (vlookup_mem hl')
where
  vlookup_mem {r : RegMm} {ls : List Sym} : ∀ {l : List (RegMm × List Sym)},
      vlookup r l = some ls → (r, ls) ∈ l
    | [], h => by cases h
    | (r', ls') :: l, h => by
      unfold vlookup at h
      split at h
      · rename_i hr; subst hr; cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (vlookup_mem h)

/-- An alignment fact from the base's alignment. -/
theorem align_bound {env : Env} {r k : Nat} (hk : k ≤ 64) (h : (env.base r).toNat % 2 ^ k = 0) :
    ((alignFact r (2 ^ k)).1.eval env).toNat < (alignFact r (2 ^ k)).2 := by
  simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat,
    BitVec.toNat_and, BitVec.toNat_ofNat]
  have hp : 2 ^ k - 1 < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk; omega
  rw [Nat.mod_eq_of_lt hp, Nat.and_two_pow_sub_one_eq_mod]
  simpa [BitVec.ofInt, Int.toNat] using h

omit [Kraken.Labels] in
/-- **The template's environment is well formed.** -/
theorem Tpl.wf_of {t : Tpl} {m : MachineData} {regions : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hmap : ∀ e ∈ regions, Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2)
    (hd : ∀ (r r' : Nat) (b b' : BitVec 64) (n n' : Nat), r ∉ t.ro → r ≠ r' →
      regions[r]? = some (b, n) → regions[r']? = some (b', n') → Apart b n b' n') :
    (t.env m regions vars ret).WFRo := by
  refine Env.wf_of_ro ?_ hd
  show AllOf _ regions
  clear hd
  induction regions with
  | nil => trivial
  | cons a l ih => exact ⟨hmap a List.mem_cons_self, ih fun b hb ↦ hmap b (List.mem_cons_of_mem _ hb)⟩

end

end ProverAsm.Witness.X64.Lanes
