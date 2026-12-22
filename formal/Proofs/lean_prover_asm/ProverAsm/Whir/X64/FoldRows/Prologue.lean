module

public import ProverAsm.Whir.X64.FoldRows.Div
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.FoldRows.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirLanesFoldRows

/-!
# `fold_rows`: the capacity and the block

The `div`s (`d64_step`, `d32_step`); the capacity `⌈n / 2w⌉ · w` (`q_step`, `cp_step`), above
`isize::MAX / 24` a call of `capacity_overflow`, a stop entry; `malloc(24 · cap)` through the GOT
when it is not zero (`c5_step`), a null block ending at `handle_error` (`pm_step`); the `Vec` about
to be stored (`vs`).
-/

namespace ProverAsm.Whir.X64.FoldRows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64.Coarsen (rsp_sub RtAt NewBlk unm_of_kept)
open ProverX64V3Clmul.Whir.WhirLanesFoldRows

set_option Elab.async false

@[expose] public section

sym_walk wQ64 := run code (jumpTable code) cuts q64.i q64.S

sym_walk wQ32 := run code (jumpTable code) cuts q32.i q32.S

sym_walk wCp := run code (jumpTable code) cuts cp.i cp.S


/-! ## The capacity -/

/-- The capacity: `⌈n / 2w⌉ · w`, the model's output length. -/
def capOf (n w : Nat) : Nat := (n + 2 * w - 1) / (2 * w) * w

/-- `isize::MAX / 24`, rounded as the code compares. -/
def lmax : Nat := 384307168202282326

/-- The ceiling of a quotient from the quotient and the remainder. -/
theorem ceil_div (n d : Nat) (hd : 0 < d) :
    n / d + (if n % d = 0 then 0 else 1) = (n + d - 1) / d := by
  obtain ⟨q, rm, hrm, rfl⟩ : ∃ q rm, rm < d ∧ n = d * q + rm :=
    ⟨n / d, n % d, Nat.mod_lt _ hd, (Nat.div_add_mod n d).symm⟩
  have hq : (d * q + rm) / d = q := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hrm, Nat.zero_add]
  have hr : (d * q + rm) % d = rm := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrm]
  rw [hq, hr]
  by_cases h0 : rm = 0
  · subst h0
    simp only [ite_true]
    rw [show d * q + 0 + d - 1 = (d - 1) + d * q by omega, Nat.add_mul_div_left _ _ hd,
      Nat.div_eq_of_lt (by omega)]
    omega
  · simp only [h0, ite_false]
    rw [show d * q + rm + d - 1 = (rm - 1) + d * (q + 1) by rw [Nat.mul_add, Nat.mul_one]; omega,
      Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (by omega)]
    omega

/-- The capacity is at most `n / 2 + w`. -/
theorem capOf_le (n w : Nat) (hw : 0 < w) : capOf n w ≤ n / 2 + w := by
  unfold capOf
  rw [← ceil_div n (2 * w) (by omega)]
  have h1 : n / (2 * w) * w ≤ n / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_assoc, Nat.mul_comm w 2]
    exact Nat.div_mul_le_self n (2 * w)
  split <;> rw [Nat.add_mul] <;> omega

/-- The model's output: `capOf` elements. -/
theorem foldRows_length (rows : List E) (w : Nat) (r : E) :
    (ProverAsm.Model.Whir.Induce.foldRows rows.toArray w r).toList.length = capOf rows.length w := by
  simp [ProverAsm.Model.Whir.Induce.foldRows, capOf]

/-! ## The facts of the cuts -/

/-- At the capacity's computation: the quotient in R12 (ghost 23), the remainder (21); for the 32-bit
`div`, `n` below `2^32`. -/
def PCp (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (n w : Nat) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ RtAt rt σ0 m0 σ0 d ∧ (g 23).toNat = n / (2 * w) ∧
    (g 21).toNat = n % (2 * w)

/-- The capacity (ghost 24) below `lmax`. -/
def PC5 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (n w : Nat) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ RtAt rt σ0 m0 σ0 d ∧ (g 24).toNat = capOf n w ∧ capOf n w < lmax

/-- After `malloc(24 · cap)`: RAX (ghost 25) null with the live blocks as they were, or a new live
block of `24 · cap` bytes. -/
def PPm (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (n w : Nat) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ (g 24).toNat = capOf n w ∧ 0 < capOf n w ∧ capOf n w < lmax ∧
    ∃ σ1, RtAt rt σ0 m0 σ1 d ∧ ((g 25 = 0 ∧ σ1.live = σ0.live) ∨
      (g 25 ≠ 0 ∧ σ1.live = (g 25, 24 * capOf n w) :: σ0.live ∧
        NewBlk σ0 m0 σ1 d (g 25) (24 * capOf n w) ∧ (g 25).toNat % 16 = 0))

/-- The model's output. -/
abbrev outOf (rows : List E) (w : Nat) (r : E) : List E :=
  (ProverAsm.Model.Whir.Induce.foldRows rows.toArray w r).toList

/-- **The `Vec` so far**, at `p`, capacity `cap`, the first `len` outputs: the runtime at some `σ`
that keeps the entry's live blocks, and when `cap` is not zero, its block, one the runtime handed
out during the call, live with the entry's. -/
def VInv (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (rows : List E) (w : Nat) (r : E)
    (cap : Nat) (p : BitVec 64) (len : Nat) (d : MachineData) : Prop :=
  ∃ σ, RtAt rt σ0 m0 σ d ∧ KeepsLive σ0 σ ∧ p ≠ 0 ∧ p.toNat % 8 = 0 ∧ len ≤ cap ∧
    EsAt d.dmem p ((outOf rows w r).take len) ∧
    (0 < cap → σ.live = (p, 24 * cap) :: σ0.live ∧ NewBlk σ0 m0 σ d p (24 * cap))

/-- The `Vec` about to be stored: capacity (ghost 24), pointer (25), empty. -/
def PVs (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (rows : List E) (w : Nat) (r : E) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ (g 24).toNat = capOf rows.length w ∧ capOf rows.length w < lmax ∧
    VInv rt σ0 m0 rows w r (capOf rows.length w) (g 25) 0 d

/-! ## The executor's arithmetic at 64 bits -/

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, low, ext]

theorem sub64 (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by
  simp [BinOp.apply, low, ext]

theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply, low, ext]

theorem and64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp [BinOp.apply, low, ext]

theorem eq64 (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by
  simp [CmpOp.apply, low]

theorem ult64 (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp [CmpOp.apply, low, BitVec.ult]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {rows : List E} {w : Nat} {r : E}
  {m0 : MachineData}

/-- The rows fit: `24 n` bytes do not wrap. -/
theorem rows_lt (hpre : FoldRowsPre rt S σ0 rows w r m0) : 24 * rows.length < 2 ^ 64 + 1 := by
  obtain ⟨-, -, -, -, -, hes, -⟩ := pre_parts hpre
  have := hes.1
  unfold NoWrap at this
  have := (reg m0 .rsi).isLt
  omega

/-! ## The `div`s -/

/-- `2w` as the cuts hold it. -/
theorem w2_eval (hpre : FoldRowsPre rt S σ0 rows w r m0) {g : Nat → BitVec 64}
    (h2 : g 2 = reg m0 .rcx) : (g 2 + g 2).toNat = 2 * w := by
  obtain ⟨-, -, -, -, -, -, -, hw, -, hw2, -⟩ := pre_parts hpre
  rw [h2]; exact w2_toNat hw2 hw

/-- **The 64-bit `div`.** -/
theorem d64_step (hp : Placed code k) (hpre : FoldRowsPre rt S σ0 rows w r m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) d64 (PD rt σ0 m0 rows.length w false) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) q64 (PQ rt σ0 m0 rows.length w false) g' st') st := by
  obtain ⟨-, -, -, -, -, -, hlen, -, hw0, -⟩ := pre_parts hpre
  have h2 : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hw2 := w2_eval hpre h2
  have erax : reg st.data .rax = g 3 := hA.m.regs .rax (.var 3) rfl
  have erdx : reg st.data .rdx = 0#64 := hA.m.regs .rdx (.lit 0) rfl
  have erbp : reg st.data .rbp = g 2 + g 2 := by
    rw [show reg st.data .rbp = _ from hA.m.regs .rbp w2 rfl]; exact add64 _ _
  refine div_step (B := q64) (wd := .W64) (Or.inr rfl) hp hpre hA (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide) (by decide +kernel) rfl rfl
    (by rw [erdx]; rfl) (by rw [erbp, low_W64]; intro h; rw [h] at hw2; simp at hw2; omega) ?_ ?_
  · rw [erax, erbp]; unfold udivW; rw [low_W64, low_W64, hw2, h3, hlen]
  · rw [erax, erbp]; unfold umodW; rw [low_W64, low_W64, hw2, h3, hlen]

/-- **The 32-bit `div`.** -/
theorem d32_step (hp : Placed code k) (hpre : FoldRowsPre rt S σ0 rows w r m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) d32 (PD rt σ0 m0 rows.length w true) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) q32 (PQ rt σ0 m0 rows.length w true) g' st') st := by
  obtain ⟨-, -, -, -, -, -, hlen, -, hw0, -⟩ := pre_parts hpre
  obtain ⟨hn32, hw32⟩ := hA.p.2.2 rfl
  have h2 : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hw2 := w2_eval hpre h2
  have erax : reg st.data .rax = UnOp.apply .trunc .W32 (g 3) := hA.m.regs .rax _ rfl
  have erdx : reg st.data .rdx = 0#64 := hA.m.regs .rdx (.lit 0) rfl
  have erbp : reg st.data .rbp = g 2 + g 2 := by
    rw [show reg st.data .rbp = _ from hA.m.regs .rbp w2 rfl]; exact add64 _ _
  have hl1 : (low .W32 (UnOp.apply .trunc .W32 (g 3))).toNat = rows.length := by
    simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth, Width.bits]
    rw [h3, hlen, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mod_mod]
    exact Nat.mod_eq_of_lt hn32
  have hl2 : (low .W32 (g 2 + g 2)).toNat = 2 * w := by
    simp only [low, BitVec.toNat_setWidth, Width.bits]; rw [hw2]; exact Nat.mod_eq_of_lt hw32
  have hne : low .W32 (reg st.data .rbp) ≠ 0 := by
    rw [erbp]; intro h
    have h' := congrArg BitVec.toNat h
    rw [hl2] at h'
    simp at h'
    omega
  refine div_step (B := q32) (wd := .W32) (Or.inl rfl) hp hpre hA (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide) (by decide +kernel) rfl rfl
    (by rw [erdx]; rfl) hne ?_ ?_
  · rw [erax, erbp]; unfold udivW; rw [hl1, hl2]
  · rw [erax, erbp]; unfold umodW; rw [hl1, hl2]


/-! ## The quotient in R12 -/

/-- **After the 64-bit `div`**: the quotient in R12. -/
theorem q64_step (hp : Placed code k) (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) q64 (PQ rt σ0 m0 rows.length w false) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) cp (PCp rt σ0 m0 rows.length w) g' st') st := by
  obtain ⟨hdf, hrt, h20, h21, -⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQ64 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact .done _ ⟨_, hA.next (B := cp) hm hpc (σ := [(23, .var 20)]) (p := 5) (lim := [])
    (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨(df_leaf hm).trans hdf, rtAt_frame hpre hS hA (by decide +kernel) hm (lim := []) rfl rfl hrt,
      h20, h21⟩⟩

/-- **After the 32-bit `div`**: the quotient in R12. -/
theorem q32_step (hp : Placed code k) (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) q32 (PQ rt σ0 m0 rows.length w true) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) cp (PCp rt σ0 m0 rows.length w) g' st') st := by
  obtain ⟨hdf, hrt, h20, h21, hn32⟩ := hA.p
  have hn := hn32 rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQ32 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine .done _ ⟨_, hA.next (B := cp) hm hpc (σ := [(23, .un .trunc .W32 (.var 20))]) (p := 5) (lim := [])
    (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨(df_leaf hm).trans hdf, rtAt_frame hpre hS hA (by decide +kernel) hm (lim := []) rfl rfl hrt,
      ?_, h21⟩⟩
  show (UnOp.apply .trunc .W32 (g 20)).toNat = _
  simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth, Width.bits]
  have hq : rows.length / (2 * w) < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn
  rw [h20, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (by omega)]

end

end

end ProverAsm.Whir.X64.FoldRows