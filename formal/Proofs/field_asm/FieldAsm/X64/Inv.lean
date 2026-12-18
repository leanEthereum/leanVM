module

public import FieldAsm.X64.Table
import Kraken.X64.Parser

/-!
# The `K` inverse

`k_inv_avx.s` runs `Spec`'s addition chain: products by `k_mul_avx.s`'s body, copies to `xmm6` and `xmm7`, and three
table blocks.
-/

@[expose] public section

namespace FieldAsm.X64

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.X64

/-- `k_mul_avx.s`'s body with second operand `y`: `xmm0 ← xmm0 * y`. -/
def prodBlock (y : RegMm) : Program := ⸨prog|
  vpclmulqdq  $0x00, %❰(AvxReg.xmm y : AvxReg .W128)❱, %xmm0, %xmm2
  vpunpckhqdq %xmm2, %xmm2, %xmm3
  vpsrlq      $60, %xmm3, %xmm1
  vpshufb     %xmm1, %xmm4, %xmm1
  vpsllq      $1, %xmm3, %xmm5
  vpxor       %xmm5, %xmm3, %xmm3
  vpsllq      $3, %xmm3, %xmm5
  vpxor       %xmm2, %xmm1, %xmm1
  vpxor       %xmm3, %xmm1, %xmm1
  vpxor       %xmm5, %xmm1, %xmm0
⸩

/-- The product block multiplies `xmm0`'s low word by `y`'s. -/
theorem wp_prod [Host] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    (y : RegMm) (a b : K) (s : MachineData) (h0 : low (xmm s .mm0) = bits a) (h1 : low (xmm s y) = bits b)
    (h4 : xmm s .mm4 = spill)
    (hk : ∀ s', low (xmm s' .mm0) = bits (a * b) → Keeps kMulWrites s s' → Program.wp rest Q E s') :
    Program.wp (prodBlock y ++ rest) Q E s := by
  obtain ⟨u, h0⟩ := exists_eq_q2 h0
  obtain ⟨v, h1⟩ := exists_eq_q2 h1
  simp only [prodBlock, List.cons_append, List.nil_append]
  repeat field_step
  refine hk _ ?_ (by field_keeps)
  simp only [xmm, bits] at h0 h1 h4 ⊢
  field_eval [h0, h1, h4]
  rw [spill_fold_eq_reduceBV]
  field_limb

/-- `vmovdqu %xmm0, %r`. -/
def copy (r : RegMm) : Program := ⸨prog| vmovdqu %xmm0, %❰(AvxReg.xmm r : AvxReg .W128)❱ ⸩

/-- The copy writes `xmm0` to `r`. -/
theorem wp_copy [Host] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    (r : RegMm) (s : MachineData)
    (hk : ∀ s', xmm s' r = xmm s .mm0 → Keeps [r] s s' → Program.wp rest Q E s') :
    Program.wp (copy r ++ rest) Q E s := by
  simp only [copy, List.cons_append, List.nil_append]
  field_step
  refine hk _ ?_ (by field_keeps)
  simp only [xmm, get_setAvxReg, ite_true]

/-- A vector register the frame keeps reads the same. -/
theorem xmm_eq_of_get512 {s s' : MachineData} {r : RegMm} (h : s'.zmms.get512 r = s.zmms.get512 r) :
    xmm s' r = xmm s r := by
  simp only [xmm, RegZmms.get, AvxReg.base, h]

/-- A write of a general register, as `set64`. -/
theorem regs_setReg (s : MachineData) (r : Reg64) (v : BitVec 64) :
    (s.setReg (.low r .W64) v).regs = s.regs.set64 r v := rfl

end FieldAsm.X64

namespace FieldAsm.Statement.X64

/-- `Keeps`' frame is within `KeepsGprs`'. -/
theorem Keeps.keepsGprs {w : List RegMm} {s s' : MachineData} (g : List Reg64) (h : Keeps w s s') :
    KeepsGprs g w s s' :=
  ⟨fun r _ => by rw [h.1], h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

namespace KeepsGprs

/-- Nothing has changed yet. -/
theorem refl (g : List Reg64) (w : List RegMm) (s : MachineData) : KeepsGprs g w s s :=
  ⟨fun _ _ => rfl, rfl, rfl, fun _ _ => rfl⟩

/-- A frame within a larger one. -/
theorem mono {g g' : List Reg64} {w w' : List RegMm} {s s' : MachineData} (h : KeepsGprs g w s s')
    (hg : ∀ r ∈ g, r ∈ g') (hw : ∀ r ∈ w, r ∈ w') : KeepsGprs g' w' s s' :=
  ⟨fun r hr => h.1 r fun h => hr (hg r h), h.2.1, h.2.2.1, fun r hr => h.2.2.2 r fun h => hr (hw r h)⟩

/-- Two runs in one frame. -/
theorem trans {g : List Reg64} {w : List RegMm} {s s' s'' : MachineData} (h : KeepsGprs g w s s')
    (h' : KeepsGprs g w s' s'') : KeepsGprs g w s s'' :=
  ⟨fun r hr => by rw [h'.1 r hr, h.1 r hr], by rw [h'.2.1, h.2.1], by rw [h'.2.2.1, h.2.2.1],
    fun r hr => by rw [h'.2.2.2 r hr, h.2.2.2 r hr]⟩

/-- A write of a listed vector register keeps the frame. -/
theorem set {g : List Reg64} {w : List RegMm} {s s' : MachineData} {r : RegMm} {v : BitVec 128}
    (h : KeepsGprs g w s s') (hr : r ∈ w) : KeepsGprs g w s (s'.setAvxReg (.xmm r) v) :=
  h.trans (Keeps.keepsGprs g (Keeps.set (Keeps.refl w s') hr))

/-- A write of a listed general register keeps the frame. -/
theorem setReg {g : List Reg64} {w : List RegMm} {s s' : MachineData} {r : Reg64} {v : BitVec 64}
    (h : KeepsGprs g w s s') (hr : r ∈ g) : KeepsGprs g w s (s'.setReg (.low r .W64) v) :=
  ⟨fun r' hr' => by
    have hne : r ≠ r' := fun e => hr' (e ▸ hr)
    rw [← h.1 r' hr', FieldAsm.X64.regs_setReg, FieldAsm.X64.get64_set64, ite_eq_right_iff.2 fun e => absurd e hne],
    h.2.1, h.2.2.1, h.2.2.2⟩

end KeepsGprs

end FieldAsm.Statement.X64

namespace FieldAsm.X64

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.X64

/-- Two runs that keep the inverse's frame, the second within a `Keeps`'. -/
theorem keepsGprs_keeps {s₀ s s' : MachineData} {ws : List RegMm} (h : KeepsGprs kInvGprs kInvWrites s₀ s)
    (h' : Keeps ws s s') (hws : ∀ r ∈ ws, r ∈ kInvWrites) : KeepsGprs kInvGprs kInvWrites s₀ s' :=
  h.trans ((h'.keepsGprs kInvGprs).mono (fun _ h => h) hws)

/-- Two runs that keep the inverse's frame. -/
theorem keepsGprs_trans {s₀ s s' : MachineData} {ws : List RegMm} (h : KeepsGprs kInvGprs kInvWrites s₀ s)
    (h' : KeepsGprs kInvGprs ws s s') (hws : ∀ r ∈ ws, r ∈ kInvWrites) :
    KeepsGprs kInvGprs kInvWrites s₀ s' :=
  h.trans (h'.mono (fun _ h => h) hws)

/-- Between steps of the chain: `xmm0`, `xmm6` and `xmm7` hold `x.1`, `x.2.1` and `x.2.2`, in the inverse's frame. -/
structure InvState (s₀ s : MachineData) (x : K × K × K) : Prop where
  x0 : low (xmm s .mm0) = bits x.1
  x6 : low (xmm s .mm6) = bits x.2.1
  x7 : low (xmm s .mm7) = bits x.2.2
  keep : KeepsGprs kInvGprs kInvWrites s₀ s

/-- A step's code, on `(xmm0, xmm6, xmm7)`. -/
def stepCode : ChainStep → Program
  | .sq => prodBlock .mm0
  | .mulA => prodBlock .mm6
  | .mulT => prodBlock .mm7
  | .keep => copy .mm7
  | .table j => tableBlock j

/-- A step's code runs the step on `(xmm0, xmm6, xmm7)`. -/
theorem wp_stepCode [Host] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    (s₀ : MachineData) (h4 : xmm s₀ .mm4 = spill) (hP : Powers s₀.dmem (s₀.regs.get64 .rdi)) (t : ChainStep)
    (x : K × K × K) (s : MachineData) (hs : InvState s₀ s x)
    (hk : ∀ s', InvState s₀ s' (t.run x) → Program.wp rest Q E s') :
    Program.wp (stepCode t ++ rest) Q E s := by
  obtain ⟨x0, x6, x7⟩ := x
  have h4s : xmm s .mm4 = spill := by rw [xmm_eq_of_get512 (hs.keep.2.2.2 .mm4 (by simp)), h4]
  have hPs : Powers s.dmem (s.regs.get64 .rdi) := by
    rw [hs.keep.1 .rdi (by simp), hs.keep.2.2.1]
    exact hP
  have hlow {s' : MachineData} {r : RegMm} {b : BitVec 64} (h : s'.zmms.get512 r = s.zmms.get512 r)
      (hb : low (xmm s r) = b) : low (xmm s' r) = b := by rw [xmm_eq_of_get512 h, hb]
  have prod (y : RegMm) (b : K) (hy : low (xmm s y) = bits b)
      (hk : ∀ s', InvState s₀ s' (x0 * b, x6, x7) → Program.wp rest Q E s') :
      Program.wp (prodBlock y ++ rest) Q E s :=
    wp_prod y x0 b s hs.x0 hy h4s fun s' h0 h' => hk s' ⟨h0, hlow (h'.2.2.2.2 .mm6 (by simp)) hs.x6,
      hlow (h'.2.2.2.2 .mm7 (by simp)) hs.x7, keepsGprs_keeps hs.keep h' (by simp)⟩
  cases t with
  | sq => exact prod .mm0 x0 hs.x0 hk
  | mulA => exact prod .mm6 x6 hs.x6 hk
  | mulT => exact prod .mm7 x7 hs.x7 hk
  | keep =>
    exact wp_copy .mm7 s fun s' h7 h' => hk s'
      ⟨hlow (h'.2.2.2.2 .mm0 (by simp)) hs.x0, hlow (h'.2.2.2.2 .mm6 (by simp)) hs.x6, by rw [h7]; exact hs.x0,
        keepsGprs_keeps hs.keep h' (by simp)⟩
  | table j =>
    exact wp_table j x0 s hs.x0 hPs fun s' h0 h' => hk s'
      ⟨h0, hlow (h'.2.2.2 .mm6 (by simp)) hs.x6, hlow (h'.2.2.2 .mm7 (by simp)) hs.x7,
        keepsGprs_trans hs.keep h' (by simp)⟩

/-- Steps' code runs the steps in order. -/
theorem wp_steps [Host] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    (s₀ : MachineData) (h4 : xmm s₀ .mm4 = spill) (hP : Powers s₀.dmem (s₀.regs.get64 .rdi)) :
    ∀ (ts : List ChainStep) (x : K × K × K) (s : MachineData), InvState s₀ s x →
      (∀ s', InvState s₀ s' (ts.foldl (fun x t => t.run x) x) → Program.wp rest Q E s') →
      Program.wp (ts.flatMap stepCode ++ rest) Q E s
  | [], _, _, hs, hk => hk _ hs
  | t :: ts, x, s, hs, hk => by
    rw [List.flatMap_cons, List.append_assoc]
    exact wp_stepCode s₀ h4 hP t x s hs fun s' hs' => wp_steps s₀ h4 hP ts _ s' hs' hk

/-- `k_inv_avx.s` is the copy of `a` to `xmm6`, then the chain. -/
theorem kInvAvx_eq : Code.X64.kInvAvx = copy .mm6 ++ (invChain.flatMap stepCode ++ []) := by
  decide +kernel

/-- `k_inv_avx.s` computes the `K` inverse. -/
theorem k_inv_avx : KInv Code.X64.kInvAvx kInvGprs kInvWrites := by
  intro _ a s h0 h4 hP
  rw [Runs, kInvAvx_eq]
  refine wp_copy .mm6 s fun s' h6 h' => ?_
  have hs : InvState s s' (a, a, ⟨.ofBitVec (low (xmm s' .mm7))⟩) :=
    ⟨by rw [xmm_eq_of_get512 (h'.2.2.2.2 .mm0 (by simp)), h0], by rw [h6, h0], rfl,
      keepsGprs_keeps ⟨fun _ _ => rfl, rfl, rfl, fun _ _ => rfl⟩ h' (by simp)⟩
  exact wp_steps s h4 hP invChain _ s' hs fun s'' hs'' => wp_nil ⟨by rw [hs''.x0, invChain_run], hs''.keep⟩

end FieldAsm.X64
