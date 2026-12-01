module

public import X86.Pilot.ExecScalarsJt

/-!
# `cpu::execute::execute_scalars`: the read-only tables placed by the image

`ImgOk m`: the image loaded, each item at its address in the binary (`AtBinary`), and every item apart from the stack
window, the allocator's registry and the program's bytes the fetch reads, as the end statement's `Args` states them
(`stackImage`, `gImage`). `jtOk_img` derives `JtOk` from it: each table's placement (no wrap, apart, aligned, below
`2^32`) from its item's address in the binary, decided (`itemOk`, `apartI`, `alignI`).
-/

namespace X86.Pilot.ExecScalarsImg

open X86 X86.Alloc X86.AllocModel X86.Code X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsJt

@[expose] public section

/-- The item at `l` found, ending below `2 ^ 64`, at least `n > 0` bytes. -/
noncomputable def itemOk (l : Label) (n : Nat) : Bool :=
  match image.find l with
  | some (ds, a) => decide (a + usizes ds < 2 ^ 64) && decide (n ≤ usizes ds) && decide (0 < n)
  | none => false

/-- The item at `l` found, ending below `2 ^ 64` after `n` bytes (its directives not evaluated). -/
noncomputable def addrI (l : Label) (n : Nat) : Bool :=
  match image.find l with
  | some (_, a) => decide (a + n < 2 ^ 64)
  | none => false

/-- The item at `l`, ending below `2 ^ 64`, at least `n` bytes. -/
def ItemP (l : Label) (n : Nat) : Prop :=
  ∃ ds a, image.find l = some (ds, a) ∧ a + usizes ds < 2 ^ 64 ∧ n ≤ usizes ds

/-- The items at `l` and `l'` apart over `n` and `n'` bytes. -/
noncomputable def apartI (l l' : Label) (n n' : Nat) : Bool :=
  match image.find l, image.find l' with
  | some (_, a), some (_, b) => decide (a + n ≤ b ∨ b + n' ≤ a)
  | _, _ => false

/-- The item at `l` ends by `2 ^ 32` after `n` bytes. -/
noncomputable def lowI (l : Label) (n : Nat) : Bool :=
  match image.find l with
  | some (_, a) => decide (a + n ≤ 2 ^ 32)
  | none => false

/-- The item at `l` is `16`-byte aligned. -/
noncomputable def alignI (l : Label) : Bool :=
  match image.find l with
  | some (_, a) => decide (a < 2 ^ 64 ∧ a % 2 ^ 4 = 0)
  | none => false

theorem item_of {l : Label} {n : Nat} (h : itemOk l n = true) : ItemP l n := by
  unfold itemOk at h
  split at h
  · rename_i ds a hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨ds, a, hf, h.1.1, h.1.2⟩
  · cases h

theorem addr_of {l : Label} {n : Nat} (h : addrI l n = true) :
    ∃ ds a, image.find l = some (ds, a) ∧ a + n < 2 ^ 64 := by
  unfold addrI at h
  split at h
  · rename_i ds a hf
    simp only [decide_eq_true_eq] at h
    exact ⟨ds, a, hf, h⟩
  · cases h

theorem usizes_of : ∀ {ds : List Directive} {bs : List UInt8}, constBytes ds = some bs → usizes ds = bs.length
  | [], bs, h => by cases h; rfl
  | .label _ :: ds, bs, h => by
    have := usizes_of (ds := ds) h
    simp only [usizes, List.map_cons, List.sum_cons, usize] at this ⊢
    omega
  | .byteArray arr :: ds, bs, h => by
    obtain ⟨bs', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    have := usizes_of h1
    simp only [usizes, List.map_cons, List.sum_cons, usize] at this ⊢
    rw [this, List.length_append, Array.length_toList]
    rfl
  | .instr _ :: _, _, h => by cases h
  | .word _ _ :: _, _, h => by cases h

/-- A large item: its size from its bytes, its address decided alone. -/
theorem big_of {l : Label} {bs : List UInt8} (hc : (image.find l).bind (constBytes ·.1) = some bs)
    (ha : addrI l bs.length = true) : ItemP l bs.length := by
  obtain ⟨ds, a, hf, hlt⟩ := addr_of ha
  rw [hf] at hc
  have hu := usizes_of (ds := ds) hc
  exact ⟨ds, a, hf, by omega, by omega⟩

variable [XHostV]

theorem lab_nat (hb : image.AtBinary) {l : Label} {ds : List Directive} {a : Nat} (hf : image.find l = some (ds, a))
    (ha : a < 2 ^ 64) : (Labels.label l).toBitVec.toNat = a := by
  rw [DataTree.All.find hb hf, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]; omega

theorem nw_of (hb : image.AtBinary) {l : Label} {n : Nat} (h : ItemP l n) :
    NoWrap (Labels.label l).toBitVec n := by
  obtain ⟨ds, a, hf, h1, h2⟩ := h
  rw [NoWrap, lab_nat hb hf (by omega)]
  omega

/-- An item's part apart from a range every item is apart from. -/
theorem ap_of {B : BitVec 64} {nB : Nat}
    (hA : image.All fun l ds _ => Apart (Labels.label l).toBitVec (usizes ds) B nB) {l : Label} {n : Nat}
    (h : ItemP l n) : Apart (Labels.label l).toBitVec n B nB := by
  obtain ⟨ds, a, hf, -, h2⟩ := h
  exact (DataTree.All.find hA hf).mono h2 (Nat.le_refl _)

theorem apart_of (hb : image.AtBinary) {l l' : Label} {n n' : Nat} (h : apartI l l' n n' = true)
    (h1 : addrI l 0 = true) (h2 : addrI l' 0 = true) :
    Apart (Labels.label l).toBitVec n (Labels.label l').toBitVec n' := by
  obtain ⟨ds, a, hf, ha⟩ := addr_of h1
  obtain ⟨ds', b, hf', hb'⟩ := addr_of h2
  unfold apartI at h
  rw [hf, hf'] at h
  simp only [decide_eq_true_eq] at h
  rw [Apart, lab_nat hb hf (by omega), lab_nat hb hf' (by omega)]
  exact h

theorem low_of (hb : image.AtBinary) {l : Label} {n : Nat} (h : lowI l n = true) (h1 : addrI l 0 = true) :
    (Labels.label l).toBitVec.toNat + n ≤ 2 ^ 32 := by
  obtain ⟨ds, a, hf, ha⟩ := addr_of h1
  unfold lowI at h
  rw [hf] at h
  simp only [decide_eq_true_eq] at h
  rw [lab_nat hb hf (by omega)]
  exact h

theorem al_of (hb : image.AtBinary) {l : Label} (h : alignI l = true) : (Labels.label l).toBitVec.toNat % 16 = 0 := by
  unfold alignI at h
  split at h
  · rename_i ds a hf
    refine DataTree.AtBinary.aligned hb (k := 4) ?_
    rw [hf]
    exact congrArg some h
  · cases h

variable [AllocModel]

/-- **The image's placement** the loop's tables need: loaded, each item at its address in the binary, every item apart
from the stack window, the allocator's registry, the program's header and its records. -/
structure ImgOk (m : MachineData) : Prop where
  img : ImageLoaded m
  atB : image.AtBinary
  w : image.All fun l ds _ => Apart (Labels.label l).toBitVec (usizes ds) (Wn m) nWn
  g : image.All fun l ds _ => Apart (Labels.label l).toBitVec (usizes ds) base size
  p : image.All fun l ds _ => Apart (Labels.label l).toBitVec (usizes ds) (progP m) 24
  r : ∀ pc < (ctx m).nops, image.All fun l ds _ => Apart (Labels.label l).toBitVec (usizes ds) (opA m pc) 40

omit [XHostV] [AllocModel] in
theorem data_size (b : ByteArray) : b.data.size = b.size := by cases b; rfl

omit [XHostV] [AllocModel] in
omit [XHostV] [AllocModel] in
theorem pairs : apartI GPow.loL GPow.hiL 524288 524288 = true ∧
    apartI ".Lswitch.4c146abcf72c"
      ".Lanon.f689912efc3e" 3 416 = true ∧ lowI MemCell.Ld 24 = true ∧
    alignI ".LCPI.Leaves_4f5325c5.5" = true ∧ alignI F128Inv.tL = true ∧ addrI GPow.loL 0 = true ∧ addrI GPow.hiL 0 = true ∧
    addrI ".Lswitch.4c146abcf72c" 0 = true ∧
    addrI ".Lanon.f689912efc3e" 0 = true ∧ addrI MemCell.Ld 0 = true := by
  decide +kernel

end

end X86.Pilot.ExecScalarsImg
