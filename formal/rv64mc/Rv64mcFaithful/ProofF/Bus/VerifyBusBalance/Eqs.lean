/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Eqs

  **Part B10 of `verify_bus_balance`, the equalities** (wave B2), labels 728 to 744: `pt.map some` written into the
  equalities' buffer, from `Eq0` to `Eqs` (label 745).

  ## Main definitions

  * `EqL`: label 737, the loop's head after `j` entries
  * `Eqs`: label 745, every entry written

  ## Main results

  * `l_body`, `l_loop`, `eq0_eqs`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Layer

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`EqL`, label 737**: `Eq0` with `j` of the `|pt|` entries `some pt[k]` written; the cursors `x10` (an entry's
second limb) and `x11` (the point's), the end in `x12`, the tag `1` in `x15`, `|pt|` in `x16`, the combiner's low
limb at `sp + 0xa0`. -/
structure EqL (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole)
    (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E) (ti : Model.TState) (vp : Word)
    (vc : Nat) (eqp : Word) (j : Nat) : Prop where
  eq0 : Eq0 env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc L vs pt ti vp vc eqp
  j_lt : j < pt.length
  x10 : regs .x10 = eqp + BitVec.ofNat 64 (24 * j + 16)
  x11 : regs .x11 = m.getMem (spOf R0 + 0x120#64) + BitVec.ofNat 64 (16 * j + 8)
  x12 : regs .x12 = eqp + BitVec.ofNat 64 (24 * pt.length + 16)
  x15 : regs .x15 = 1#64
  x16 : regs .x16 = BitVec.ofNat 64 pt.length
  comb_lo : m.getMem (spOf R0 + 0xa0#64) = (Model.limbs ti.sponge.sample.1).1
  ents : ∀ k (hk : k < j), OptEAtH m (eqp + BitVec.ofNat 64 (24 * k)) (some (Model.limbs pt[k]))

/-- **`Eqs`, label 745**: `Eq0` with every entry written, `|pt|` in `x16`, the combiner's low limb at `sp + 0xa0`. -/
structure Eqs (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole)
    (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E) (ti : Model.TState) (vp : Word)
    (vc : Nat) (eqp : Word) : Prop where
  eq0 : Eq0 env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc L vs pt ti vp vc eqp
  x16 : regs .x16 = BitVec.ofNat 64 pt.length
  comb_lo : m.getMem (spOf R0 + 0xa0#64) = (Model.limbs ti.sponge.sample.1).1
  ents : ∀ k (hk : k < pt.length), OptEAtH m (eqp + BitVec.ofNat 64 (24 * k)) (some (Model.limbs pt[k]))

/-- An offset taken back, as the code's negative immediates do. -/
theorem off_sub {a : Word} {x y c : Nat} (d : Nat) (hc : c + d = 2 ^ 64) (hd : x = y + d) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 c = a + BitVec.ofNat 64 y := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

/-- **Entry `j` written** (`some pt[j]`: the tag, the two limbs), the entries before it kept. -/
theorem ent_write {M : MachineState} {eqp : Word} {pt : List E} {j : Nat} (hb : eqp.toNat + 24 * pt.length < 2 ^ 64)
    (hj : j < pt.length)
    (hents : ∀ k (hk : k < j), OptEAtH M (eqp + BitVec.ofNat 64 (24 * k)) (some (Model.limbs pt[k]))) :
    ∀ k (hk : k < j + 1), OptEAtH (((M.setMem (eqp + BitVec.ofNat 64 (24 * j)) 1#64).setMem
      (eqp + BitVec.ofNat 64 (24 * j + 8)) (Model.limbs pt[j]).1).setMem (eqp + BitVec.ofNat 64 (24 * j + 16))
      (Model.limbs pt[j]).2) (eqp + BitVec.ofNat 64 (24 * k)) (some (Model.limbs pt[k])) := by
  intro k hk
  have e : ∀ x, x < 24 * pt.length → (eqp + BitVec.ofNat 64 x).toNat = eqp.toNat + x := fun x hx =>
    toNat_add_ofNat (by omega)
  have a0 : eqp + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 GenF.Layouts.OptionE.tagOffset =
      eqp + BitVec.ofNat 64 (24 * k) := by simp [GenF.Layouts.OptionE.tagOffset]
  have a8 : eqp + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 GenF.Layouts.OptionE.Some.f0 +
      BitVec.ofNat 64 GenF.Layouts.E.c0 = eqp + BitVec.ofNat 64 (24 * k + 8) := by
    simp only [GenF.Layouts.OptionE.Some.f0, GenF.Layouts.E.c0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have a16 : eqp + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 GenF.Layouts.OptionE.Some.f0 +
      BitVec.ofNat 64 GenF.Layouts.E.c1 = eqp + BitVec.ofNat 64 (24 * k + 16) := by
    simp only [GenF.Layouts.OptionE.Some.f0, GenF.Layouts.E.c1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hk' : k < pt.length := by omega
  unfold OptEAtH EAtH
  rw [a0, a8, a16]
  by_cases hkj : k = j
  · subst hkj
    refine ⟨?_, ?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e _ (by omega), e _ (by omega)]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e _ (by omega), e _ (by omega)]; omega)),
        MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e _ (by omega), e _ (by omega)]; omega)),
        MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_eq]
  · have hkl : k < j := by omega
    obtain ⟨t0, t8, t16⟩ := hents k hkl
    rw [a0, a8, a16] at *
    refine ⟨?_, ?_, ?_⟩
    all_goals rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e _ (by omega), e _ (by omega)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e _ (by omega), e _ (by omega)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e _ (by omega), e _ (by omega)]; omega))]
    · exact t0
    · exact t8
    · exact t16

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **`Eq0` across writes into the equalities' buffer**, the registers it names kept. -/
theorem eq0_keep {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {vp : Word} {vc : Nat} {eqp : Word} {M M' : MachineState} {regs' : Reg → Word}
    (h : Eq0 env l t bs live0 R0 m0 τ0 live regs M bL wb w b sh ct tc Ly vs pt ti vp vc eqp) {W : Word → Prop}
    (hf : FrameW W M M') (hW : ∀ x, W x → InB (vBuf GenF.Layouts.OptionE.byteSize eqp pt.length) x)
    (r2 : regs' .x2 = regs .x2) (r8 : regs' .x8 = regs .x8) (r9 : regs' .x9 = regs .x9)
    (r18 : regs' .x18 = regs .x18) (r19 : regs' .x19 = regs .x19) (r20 : regs' .x20 = regs .x20)
    (r21 : regs' .x21 = regs .x21) (r22 : regs' .x22 = regs .x22) (r23 : regs' .x23 = regs .x23)
    (r24 : regs' .x24 = regs .x24) (r25 : regs' .x25 = regs .x25) (r26 : regs' .x26 = regs .x26)
    (r27 : regs' .x27 = regs .x27) :
    Eq0 env l t bs live0 R0 m0 τ0 live regs' M' bL wb w b sh ct tc Ly vs pt ti vp vc eqp ∧
      ∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.lk.heap.budget
  have hp := h.lk.heap.perm
  have hex : ∀ e ∈ vBuf GenF.Layouts.OptionE.byteSize eqp pt.length, e ∈ live := fun e he =>
    hp.symm.subset (List.mem_append_left _ (List.mem_append_right _ he))
  have kf : ∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => hf _ fun hw => by
      obtain ⟨e, he, h3, h4⟩ := hW _ hw
      obtain ⟨c1, c2, -⟩ := allocAt_block hA (hex e he)
      rw [V.frame_toNat hc] at h3 h4; omega
  refine ⟨⟨V.lk_keep h.lk hf (fun x hx => .inr (.inr (.inr (hW x hx)))) (r2.trans h.lk.fr.sp) r25 r27 r26 r21 r19,
    by rw [r18]; exact h.eqp, (kf 0xb0 (by decide)).trans h.vp, by rw [kf 0xb8 (by decide)]; exact h.vcap,
    (kf 0x80 (by decide)).trans h.e80, (kf 0x1f8 (by decide)).trans h.e1f8, h.values_len,
    by rw [r8]; exact h.point_len, by rw [r9, r20]; exact h.claim, by rw [r23, r22]; exact h.comb,
    r24.trans h.x24, V.tr_lk hA hp (fun e he => List.mem_append_right _ he) h.transcript h.lk.fr.proof hf
      (fun x hx => .inr (.inr (hW x hx))), h.model⟩, kf⟩

/-- **`Eq0` across a store to a frame word** `sp + c` of `FWL` that `Eq0` does not read. -/
theorem eq0_store {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {vp : Word} {vc : Nat} {eqp : Word} {M : MachineState} {regs' : Reg → Word} {c : Nat}
    (v : Word) (h : Eq0 env l t bs live0 R0 m0 τ0 live regs M bL wb w b sh ct tc Ly vs pt ti vp vc eqp)
    (h8 : c % 8 = 0) (hc : c ∉ lwList) (hr : c + 8 ≤ 0x218 ∨ 0x2d8 ≤ c) (h2 : c + 8 ≤ 0x568)
    (hd : c ≠ 0xb0 ∧ c ≠ 0xb8 ∧ c ≠ 0x80 ∧ c ≠ 0x1f8)
    (r2 : regs' .x2 = regs .x2) (r8 : regs' .x8 = regs .x8) (r9 : regs' .x9 = regs .x9)
    (r18 : regs' .x18 = regs .x18) (r19 : regs' .x19 = regs .x19) (r20 : regs' .x20 = regs .x20)
    (r21 : regs' .x21 = regs .x21) (r22 : regs' .x22 = regs .x22) (r23 : regs' .x23 = regs .x23)
    (r24 : regs' .x24 = regs .x24) (r25 : regs' .x25 = regs .x25) (r26 : regs' .x26 = regs .x26)
    (r27 : regs' .x27 = regs .x27) :
    Eq0 env l t bs live0 R0 m0 τ0 live regs' (M.setMem (spOf R0 + BitVec.ofNat 64 c) v) bL wb w b sh ct tc Ly vs pt ti
      vp vc eqp := by
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.lk.heap.budget
  have hf : FrameW (· = spOf R0 + BitVec.ofNat 64 c) M (M.setMem (spOf R0 + BitVec.ofNat 64 c) v) :=
    (FrameW.refl _ M).setMem rfl
  have hF := V.fwl_c h8 hc hr h2
  have kf : ∀ d, d < 0x5d0 → d ≠ c → (M.setMem (spOf R0 + BitVec.ofNat 64 c) v).getMem (spOf R0 + BitVec.ofNat 64 d) =
      M.getMem (spOf R0 + BitVec.ofNat 64 d) := fun d hd hdc =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [V.frame_toNat hd, V.frame_toNat (by omega)]; omega))
  refine ⟨V.lk_keep h.lk hf (fun x hx => hx ▸ .inr (.inl hF)) (r2.trans h.lk.fr.sp) r25 r27 r26 r21 r19,
    by rw [r18]; exact h.eqp, (kf 0xb0 (by decide) (by omega)).trans h.vp,
    by rw [kf 0xb8 (by decide) (by omega)]; exact h.vcap,
    (kf 0x80 (by decide) (by omega)).trans h.e80, (kf 0x1f8 (by decide) (by omega)).trans h.e1f8, h.values_len,
    by rw [r8]; exact h.point_len, by rw [r9, r20]; exact h.claim, by rw [r23, r22]; exact h.comb,
    r24.trans h.x24, V.tr_lk hA h.lk.heap.perm (fun e he => List.mem_append_right _ he) h.transcript
      h.lk.fr.proof hf (fun x hx => .inr (.inl (hx ▸ hF))), h.model⟩

end Vx

set_option maxHeartbeats 1000000 in
/-- **The loop's body** (labels 737 to 744): entry `j` written from the point's `pt[j]`; to the head with `j + 1`, or
to label 745 after the last. -/
theorem l_body (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {bL wb : List Hole}
    {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E} {ti : Model.TState} {vp : Word}
    {vc : Nat} {eqp : Word} {j : Nat}
    (h : EqL env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti vp vc eqp j)
    (hk : ∀ regs' m', EqL env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti vp vc eqp (j + 1) →
      Run p i Q ret top rest m0 1474 regs' m')
    (hx : ∀ regs' m', Eqs env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti vp vc eqp →
      Run p i Q ret top rest m0 1490 regs' m') :
    Run p i Q ret top rest m0 1474 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hj := h.j_lt
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.eq0.lk.heap.budget
  have hperm := h.eq0.lk.heap.perm
  -- the equalities' block
  have hn0 : pt.length ≠ 0 := by omega
  have hbE : (⟨eqp.toNat, alignSize (24 * pt.length)⟩ : Hole) ∈ vBuf GenF.Layouts.OptionE.byteSize eqp pt.length := by
    simp [vBuf, hn0, GenF.Layouts.OptionE.byteSize]
  obtain ⟨c1, c2, -⟩ := allocAt_block hA (hperm.symm.subset (List.mem_append_left _ (List.mem_append_right _ hbE)))
  have hle := le_alignSize (24 * pt.length)
  dsimp only at c1 c2
  have he8 := h.eq0.eqp.2
  have eE : ∀ x, x ≤ 24 * pt.length + 16 → (eqp + BitVec.ofNat 64 x).toNat = eqp.toNat + x := fun x hx =>
    toNat_add_ofNat (by omega)
  -- the point's block
  have hB := h.eq0.lk.lc.point.1
  have hE := h.eq0.lk.lc.point.2
  generalize hPt : m.getMem (spOf R0 + 0x120#64) = Pt at hB hE
  rcases hB with ⟨-, h0⟩ | ⟨hin, hlc, hP8⟩
  · omega
  have hc0 : (m.getMem (spOf R0 + 0xc0#64)).toNat ≠ 0 := by omega
  have hbP : (⟨Pt.toNat, alignSize (16 * (m.getMem (spOf R0 + 0xc0#64)).toNat)⟩ : Hole) ∈
      eBuf Pt (m.getMem (spOf R0 + 0xc0#64)).toNat := by simp [eBuf, vBuf, hc0]
  obtain ⟨d1, d2, -⟩ := allocAt_block hA (hin _ hbP)
  have hle' := le_alignSize (16 * (m.getMem (spOf R0 + 0xc0#64)).toNat)
  dsimp only at d1 d2
  have eP : ∀ x, x ≤ 16 * pt.length → (Pt + BitVec.ofNat 64 x).toNat = Pt.toNat + x := fun x hx =>
    toNat_add_ofNat (by omega)
  obtain ⟨l0, l8⟩ := hE j hj
  have a0 : Pt + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 GenF.Layouts.E.c0 = Pt + BitVec.ofNat 64 (16 * j) := by
    simp [GenF.Layouts.E.c0]
  have a8 : Pt + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 GenF.Layouts.E.c1 = Pt + BitVec.ofNat 64 (16 * j + 8) := by
    simp only [GenF.Layouts.E.c1, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [a0] at l0
  rw [a8] at l8
  have eA0 : eqp + BitVec.ofNat 64 (24 * j + 16) + 18446744073709551600#64 = eqp + BitVec.ofNat 64 (24 * j) :=
    off_sub 16 (by norm_num) rfl
  have eA1 : eqp + BitVec.ofNat 64 (24 * j + 16) + 18446744073709551608#64 = eqp + BitVec.ofNat 64 (24 * j + 8) :=
    off_sub 8 (by norm_num) rfl
  have eP0 : Pt + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64 = Pt + BitVec.ofNat 64 (16 * j) :=
    off_sub 8 (by norm_num) rfl
  have hR : regs .x10 = eqp + BitVec.ofNat 64 (24 * j + 16) ∧ regs .x11 = Pt + BitVec.ofNat 64 (16 * j + 8) ∧
      regs .x12 = eqp + BitVec.ofNat 64 (24 * pt.length + 16) ∧ regs .x15 = 1#64 :=
    ⟨h.x10, hPt ▸ h.x11, h.x12, h.x15⟩
  have wE : ∀ x, x + 8 ≤ 24 * pt.length → inWindow (eqp + BitVec.ofNat 64 x) 8 = true := fun x hx =>
    hw.heap (by rw [eE x (by omega)]; omega) (by rw [eE x (by omega)]; omega)
  have wP : ∀ x, x + 8 ≤ 16 * pt.length → inWindow (Pt + BitVec.ofNat 64 x) 8 = true := fun x hx =>
    hw.heap (by rw [eP x (by omega)]; omega) (by rw [eP x (by omega)]; omega)
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [1474, 1490] with [hL]
  all_goals try simp only [eA0, eA1, eP0, l0, l8]
  all_goals try first
    | exact wE _ (by omega)
    | exact wP _ (by omega)
    | (rw [eE _ (by omega)]; omega)
    | (rw [eP _ (by omega)]; omega)
    | exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt (wE _ (by omega)) (by decide)
  all_goals subst hP
  all_goals
    have e10 : eqp + BitVec.ofNat 64 (24 * j + 16) + 24#64 = eqp + BitVec.ofNat 64 (24 * (j + 1) + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
    have e11 : Pt + BitVec.ofNat 64 (16 * j + 8) + 16#64 = Pt + BitVec.ofNat 64 (16 * (j + 1) + 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
    have iW : ∀ x, x + 8 ≤ 24 * pt.length →
        InB (vBuf GenF.Layouts.OptionE.byteSize eqp pt.length) (eqp + BitVec.ofNat 64 x) := fun x hx =>
      ⟨_, hbE, by dsimp only; rw [eE x (by omega)]; omega, by dsimp only; rw [eE x (by omega)]; omega⟩
    have hf : FrameW (InB (vBuf GenF.Layouts.OptionE.byteSize eqp pt.length)) m
        (((m.setMem (eqp + BitVec.ofNat 64 (24 * j)) 1#64).setMem (eqp + BitVec.ofNat 64 (24 * j + 8))
          (Model.limbs pt[j]).1).setMem (eqp + BitVec.ofNat 64 (24 * j + 16)) (Model.limbs pt[j]).2) :=
      (((FrameW.refl _ m).setMem (iW _ (by omega))).setMem (iW _ (by omega))).setMem (iW _ (by omega))
    obtain ⟨-, kf⟩ := V.eq0_keep h.eq0 hf (fun _ hx => hx) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hb : eqp.toNat + 24 * pt.length < 2 ^ 64 := by
      have := env.staticLo.isLt; omega
    have hents := ent_write hb hj h.ents
    have ePt := (kf 0x120 (by decide)).trans hPt
    have ea0 := (kf 0xa0 (by decide)).trans h.comb_lo
  · rw [e10] at hc ⊢
    rw [e11]
    have hj1 : j + 1 < pt.length := by
      refine Nat.lt_of_le_of_ne (by omega) fun he => hc ?_
      rw [he]
    refine hk _ _ ⟨?_, hj1, rfl, by rw [ePt]; rfl, rfl, rfl, h.x16, ea0, hents⟩
      (by simp only [MachineState.code_setMem]; exact hcd)
    refine (V.eq0_keep h.eq0 hf (fun _ hx => hx) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1 <;> rfl
  · rw [e10] at hc
    have hj1 : j + 1 = pt.length := by
      have := congrArg BitVec.toNat hc
      rw [eE _ (by omega), eE _ (by omega)] at this; omega
    refine hx _ _ ⟨?_, h.x16, ea0, fun k hk' => hents k (by omega)⟩
      (by simp only [MachineState.code_setMem]; exact hcd)
    refine (V.eq0_keep h.eq0 hf (fun _ hx => hx) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1 <;> rfl

set_option maxHeartbeats 1000000 in
/-- **The loop's entry** (labels 728 to 736): the tag and `|pt|` set, the combiner's low limb stored; to the head with
no entry written, or to label 745 for an empty point. -/
theorem l_entry (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {bL wb : List Hole}
    {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E} {ti : Model.TState} {vp : Word}
    {vc : Nat} {eqp : Word}
    (h : Eq0 env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti vp vc eqp)
    (hk : ∀ regs' m', EqL env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti vp vc eqp 0 →
      Run p i Q ret top rest m0 1474 regs' m')
    (hx : ∀ regs' m', Eqs env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti vp vc eqp →
      Run p i Q ret top rest m0 1490 regs' m') :
    Run p i Q ret top rest m0 1456 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have h16 := V.al
  have hs := V.sp_toNat
  have hlim := V.lim
  have hsp := h.lk.fr.sp
  have hx8 := h.point_len
  have hc23 : regs .x23 = (Model.limbs ti.sponge.sample.1).1 := congrArg Prod.fst h.comb
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x18 = eqp ∧
      regs .x8 = BitVec.ofNat 64 pt.length := ⟨hsp.trans V.sp_eq, h.eqp.1, hx8.1⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [1474, 1490] with [hL]
  all_goals subst hP
  all_goals
    have ea : top + 18446744073709550288#64 = spOf R0 + BitVec.ofNat 64 0xa0 := by
      rw [V.sp_eq, BitVec.add_assoc]; rfl
    have kq : ∀ d, d < 0x5d0 → d ≠ 0xa0 →
        (m.setMem (spOf R0 + BitVec.ofNat 64 0xa0) (regs .x23)).getMem (spOf R0 + BitVec.ofNat 64 d) =
          m.getMem (spOf R0 + BitVec.ofNat 64 d) := fun d hd hdc =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [V.frame_toNat hd, V.frame_toNat (by omega)]; omega))
    have d3 : (0xa0 : Nat) ∉ lwList := by decide
    rw [ea]
  · have hn : pt.length = 0 := by
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      omega
    refine hx _ _ ⟨?_, rfl, by rw [MachineState.getMem_setMem_eq]; exact hc23, fun k hk' => by omega⟩
      (by simp only [MachineState.code_setMem]; exact hcd)
    refine V.eq0_store (c := 0xa0) _ h (by decide) d3 (by decide) (by decide) (by decide)
      hR_1.symm hR_3.symm rfl hR_2.symm rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · have hn : pt.length ≠ 0 := fun he => hc (by rw [he])
    have e120 : top + 18446744073709550416#64 = spOf R0 + BitVec.ofNat 64 0x120 := by
      rw [V.sp_eq, BitVec.add_assoc]; rfl
    have e1f8 : top + 18446744073709550632#64 = spOf R0 + BitVec.ofNat 64 0x1f8 := by
      rw [V.sp_eq, BitVec.add_assoc]; rfl
    rw [e120, e1f8, h.e1f8]
    refine hk _ _ ⟨?_, by omega, rfl, by rw [kq 0x120 (by decide) (by decide)]; rfl,
      by show eqp + 16#64 + _ = _; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm], rfl, rfl,
      by rw [MachineState.getMem_setMem_eq]; exact hc23, fun k hk' => by omega⟩
      (by simp only [MachineState.code_setMem]; exact hcd)
    refine V.eq0_store (c := 0xa0) _ h (by decide) d3 (by decide) (by decide) (by decide)
      hR_1.symm hR_3.symm rfl hR_2.symm rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- **The loop** (labels 737 to 744), from any `EqL` to label 745. -/
theorem l_loop (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {bL wb : List Hole}
    {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E} {ti : Model.TState} {vp : Word}
    {vc : Nat} {eqp : Word}
    (hx : ∀ regs' m', Eqs env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti vp vc eqp →
      Run p i Q ret top rest m0 1490 regs' m') :
    ∀ d j regs m, pt.length - j = d →
      EqL env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti vp vc eqp j →
      Run p i Q ret top rest m0 1474 regs m := by
  intro d
  induction d with
  | zero => intro j regs m hd h; have := h.j_lt; omega
  | succ d ih => intro j regs m hd h; exact l_body V h (fun r' m' h' => ih (j + 1) r' m' (by omega) h') hx

/-- **The equalities** (labels 728 to 744): from `Eq0` to `Eqs` at label 745. -/
theorem eq0_eqs (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {bL wb : List Hole}
    {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E} {ti : Model.TState} {vp : Word}
    {vc : Nat} {eqp : Word}
    (h : Eq0 env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti vp vc eqp)
    (hx : ∀ regs' m', Eqs env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti vp vc eqp →
      Run p i Q ret top rest m0 1490 regs' m') :
    Run p i Q ret top rest m0 1456 regs m :=
  l_entry V h (fun r' m' h' => l_loop V hx _ 0 r' m' rfl h') hx

end Rv64mc.ProofF.Bus.VerifyBusBalance
