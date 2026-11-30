module

public import X86.Pilot.PutModel
public import X86.Pilot.ExecScalarsMemSpec
public import X86.Pilot.LogBelowEntry

/-!
# `cpu::execute::Mem::put`: the contract

`put(&mut self, cell: u32, v: F128) -> Res<()>` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`): `store`
the cell; if it was linked, a work list (`todo: Vec<u32>`, `malloc(4)`, `grow_one`, `free`) pops each cell, looks up
its chain (`WordMap::get` on `links`), empties it (`(NO_EDGE, NO_EDGE)`) and `store`s every edge's cell, pushing the
linked ones. `self` in RDI, the cell in ESI, `v` in RDX and RCX; the result in RAX, `0` for `Ok(())`, else the box.

The precondition is `Mem::put`'s at a call from `execute_scalars` (`ExecScalarsMemSpec.MemCallAt`), the stack aligned,
the `Mem`'s blocks apart from its header, and the propagation as the binary runs it defined (`fit`: every chain and
edge index in range, within the model's fuel). The postcondition is `ExecScalarsMemSpec.PutPost`. Also here: the
model's count of linked cells (`lc`), which bounds the work list, and the work list as the model's (`todoL`).
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec

@[expose] public section

def storeL : Label := "_RNvMs6_NtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu7executeNtB5_3Mem5store"
def getL : Label := "_RNvMNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu5hintsNtB2_7WordMap3get"
def goL : Label := "_RNvMs7_NtCsaWpKMZoDXGk_5alloc7raw_vecINtB5_6RawVecmE8grow_oneCsaLbVFTWdKgj_3isa"

def MOf (m : MachineData) : BitVec 64 := reg m .rdi
def cOf (m : MachineData) : Nat := (reg m .rsi).toNat
def vOf (m : MachineData) : W2 := (reg m .rdx, reg m .rcx)

/-- The frame (the walks' region 0, 120 bytes): a callee's return address, the locals, the pushes, then the return
address. -/
def F (m : MachineData) : BitVec 64 := R 112 m
/-- The pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(64, reg m .rbx), (72, reg m .r12), (80, reg m .r13), (88, reg m .r14), (96, reg m .r15), (104, reg m .rbp),
    (112, word m.dmem (rspOf m))]

/-- What `put` computes, as the binary runs it. -/
def R0 (m : MachineData) : Option (Except FaultW MemW) := putE (memOf m.dmem (MOf m)) (cOf m) (vOf m)

section
variable [AllocModel]

/-- The precondition: see the module doc. -/
structure Pre (m : MachineData) : Prop where
  call : MemCallAt m (MOf m)
  al : (rspOf m).toNat % 16 = 8
  c32 : cOf m < 2 ^ 32
  hdr : ∀ b ∈ memBlocks m.dmem (MOf m), b.2 ≠ 0 → Apart b.1 b.2 (MOf m) 144
  fit : R0 m ≠ none

/-- The postcondition: `ExecScalarsMemSpec.PutPost`. -/
abbrev Post (m m' : MachineData) : Prop := PutPost m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

/-! ## The model's linked cells and work list -/

/-- The linked cells among the `u32`s. -/
def lc (mw : MemW) : Nat := (List.range (2 ^ 32)).countP fun c => decide ((mw.cell c).st = 1)

theorem countP_upd {f g : Nat → Bool} {p : Nat} (hfg : ∀ x, x ≠ p → f x = g x) (hg : g p = false) :
    ∀ B, (List.range B).countP g + (if p < B ∧ f p = true then 1 else 0) = (List.range B).countP f := by
  intro B
  induction B with
  | zero => simp
  | succ B ih =>
    rw [List.range_succ, List.countP_append, List.countP_append, List.countP_cons, List.countP_cons,
      List.countP_nil, List.countP_nil, ← ih]
    by_cases hB : B = p
    · subst hB
      have h1 : ¬B < B := Nat.lt_irrefl B
      have h2 : B < B + 1 := Nat.lt_succ_self B
      simp only [hg, h1, h2, false_and, true_and, ↓reduceIte, Bool.false_eq_true]
      cases f B <;> simp
    · rw [hfg B hB]
      by_cases h1 : p < B
      · have h2 : p < B + 1 := by omega
        by_cases hf : f p = true <;> simp [h1, h2, hf] <;> omega
      · have h2 : ¬p < B + 1 := by omega
        simp [h1, h2]

/-- **A `store` lowers the linked count by one exactly when the cell was linked.** -/
theorem lc_store {m m' : MemW} {p : Nat} {v : W2} {lk : Bool} (h : m.store p v = .ok (lk, m')) (hp : p < 2 ^ 32) :
    lc m' + (if lk then 1 else 0) = lc m := by
  unfold MemW.store at h
  simp only at h
  split at h
  · cases h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have e := countP_upd (f := fun c => decide ((m.cell c).st = 1))
      (g := fun c => decide ((((m.ensure p).setCell p { (m.ensure p).cell p with w := v, st := 2 }).cell c).st = 1))
      (p := p) (fun x hx => by simp [MemW.setCell, MemW.ensure, upd, hx]) (by simp [MemW.setCell, upd])
      (2 ^ 32)
    unfold lc
    rw [← e]
    congr 1
    by_cases hc : (m.cell p).st = 1 <;> simp [MemW.ensure, hc, hp]

theorem lc_le (mw : MemW) : lc mw ≤ 2 ^ 32 := by
  unfold lc
  exact Nat.le_trans List.countP_le_length (by simp)

/-- The work list: element `i` of the `u32`s at `P` is the model's `n - 1 - i`th, the last pushed first. -/
def todoL (d : DataMem) (P : BitVec 64) (n : Nat) : List Nat :=
  (List.range n).reverse.map fun i => u32 d (at' P (4 * i))

theorem todoL_succ (d : DataMem) (P : BitVec 64) (n : Nat) :
    todoL d P (n + 1) = u32 d (at' P (4 * n)) :: todoL d P n := by
  unfold todoL
  rw [List.range_succ, List.reverse_append]
  rfl

/-- The work list through a change keeping its first `n` elements. -/
theorem todoL_congr {d d' : DataMem} {P P' : BitVec 64} {n : Nat}
    (h : ∀ i < n, u32 d' (at' P' (4 * i)) = u32 d (at' P (4 * i))) : todoL d' P' n = todoL d P n := by
  unfold todoL
  exact List.map_congr_left fun i hi => h i (by simpa using hi)

/-- The rest of the propagation after a chain's walk. -/
def contW (v : W2) (f : Nat) : Option (Except FaultW (List Nat × MemW)) → Option (Except FaultW MemW)
  | none => none
  | some (.error x) => some (.error x)
  | some (.ok (t, m)) => spreadE v f t m

/-- `mget` on the decoded links: `WordMap::get`'s state. -/
theorem mget_links [AllocModel] {d : DataMem} {h : BitVec 64} (hk : GPowX.MapOk d h) (key : BitVec 64) :
    mget (mapOf d h) key = (LogBelow.getS (GPowX.stOf d h) key).map BitVec.toNat := by
  unfold mget mapOf LogBelow.getS Dlog.getM GPowX.stOf
  dsimp only
  by_cases hn : GPowX.mN d h = 0
  · simp only [hn, ↓reduceIte, Option.map_none]
  · simp only [hn, ↓reduceIte]
    have hp := hk.pow hn
    have hl : GPowX.mN d h < 2 ^ 64 := Nat.lt_of_le_of_lt hk.big (by decide)
    rw [GetOrInsert.slotT_congr (u := fun j => if j < GPowX.mN d h then GetOrInsert.view d (GPowX.mP d h) j else none)
      (t := GetOrInsert.view d (GPowX.mP d h)) hp (by omega) hl fun i hi => by simp only [hi, ↓reduceIte]]
    have hlt := GetOrInsert.slotT_lt (t := GetOrInsert.view d (GPowX.mP d h)) (key := key) hp (by omega) hl
    simp only [hlt, ↓reduceIte]
    rcases GetOrInsert.view d (GPowX.mP d h) (GetOrInsert.slotT (GetOrInsert.view d (GPowX.mP d h)) (GPowX.mN d h) key)
      with _ | ⟨k, v⟩ <;> rfl

end

end X86.Pilot.Put
