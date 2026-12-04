/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA10

  **Part A10 of `verify_stacked_opening`** (labels 885 to 916, 745 to 798): from C7a at query `k`, `lambda^k v`'s three
  carry-less products, `what` dropped (its capacity `cw` in `0x300` freeing `alignSize (8 cw)`), the product reduced
  and added into `batched`, to the loop's head at query `k + 1` (C7) or its exit (C8).

  ## Main results

  * `nf_stk`: `NF` kept by a leaf callee's stack writes.
  * `nf_free`: `NF` after `what`'s free, its slots kept.
  * `a10_s1`: C7a to `N904` (labels 885 to 903), the three products.
  * `a10_s2`: `N904` to `N745` (labels 904 to 916), `what` freed.
  * `a10_s3`: `N745` to C7 at query `k + 1` or C8 (labels 745 to 798), the reduction and the sum.
  * `a10_proof`: the part's goal `A10Goal`.
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA9
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA13
import Rv64mcFaithful.ProofF.Multilinear.Dot

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)
open Rv64mc.Spec.Field

/-! ## The states -/

/-- The budget after query `k`. -/
abbrev d10 (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (al : List E) (k : Nat) : Nat :=
  readsP X cfg ℓ al + (k + 1) * queryNFP (foldOf cfg ℓ) (X.logN - al.length)

/-- **The query loop's slots** at query `k`: `b` in `0x1e0`, `0x1e8`, `16 (|queries| - k)` in `0x1a8`, `0x1b0`,
`8 (|queries| - k)` in `0x1b8`, the cursors in `0x198`, `0x1a0`, `0x1c0`. -/
def Q10 (X : Ctx) (R : Reads) (k : Nat) (b : E) (r : Reg → Word) (M : MachineState) : Prop :=
  ESl X M 0x1e0 0x1e8 b ∧ M.getMem (X.at_ 0x1a8) = BitVec.ofNat 64 (16 * (R.queries.length - k)) ∧
    M.getMem (X.at_ 0x1b0) = M.getMem (X.at_ 0x1a8) ∧
    M.getMem (X.at_ 0x1b8) = BitVec.ofNat 64 (8 * (R.queries.length - k)) ∧
    CursAt X r M k (.sl 0x198) (.sl 0x1a0) (.sl 0x1c0)

/-- `lambda^k v`'s three products in `x19`, `x22`; `x26`, `x25`; `x20`, `x21`. -/
abbrev Kara10 (X : Ctx) (r : Reg → Word) (M : MachineState) (R : Reads) (k : Nat) (v : E) : Prop :=
  KaraAt X r M (R.qw.getD k 0) v (.rg .x19, .rg .x22) (.rg .x26, .rg .x25) (.rg .x20, .rg .x21)

/-- **After the three products** (label 904): C7a's `NF`, `what`'s capacity `cw` in `x13` and its buffer at `x18`
owning `bWh`, `Kara10`, `Q10`; the rest `batchedRest (k + 1)` from `b + lambda^k v`. -/
def N904 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (k : Nat) (b v : E)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  k < R.queries.length ∧
    (∃ bWh cw, NF X cfg sc ℓ s c al rs sub R bWh (d10 X cfg ℓ al k) t' r M ∧ r .x13 = BitVec.ofNat 64 cw ∧
      8 * cw < 2 ^ 64 ∧ BufH (r .x18) (8 * cw) bWh) ∧
    Kara10 X r M R k v ∧ Q10 X R k b r M ∧
    Rest X (batchedRest X cfg sc ℓ s c al rs sub R (k + 1) (b + R.qw.getD k 0 * v)) t' ∧
    PRest X (batchedRestFail X cfg sc ℓ s c al rs sub R (k + 1) (b + R.qw.getD k 0 * v)) t'

/-- **`what` dropped** (label 745): `NF` without it, `Kara10`, `Q10`, `ALLOC` in `x8`, `8 (|queries| - k)` in
`x23`; the rest as at `N904`. -/
def N745 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (R : Reads) (k : Nat) (b v : E)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  k < R.queries.length ∧ NF X cfg sc ℓ s c al rs sub R [] (d10 X cfg ℓ al k) t' r M ∧
    Kara10 X r M R k v ∧ Q10 X R k b r M ∧ r .x8 = BitVec.ofNat 64 X.env.alloc.heap ∧
    r .x23 = BitVec.ofNat 64 (8 * (R.queries.length - k)) ∧
    Rest X (batchedRest X cfg sc ℓ s c al rs sub R (k + 1) (b + R.qw.getD k 0 * v)) t' ∧
    PRest X (batchedRestFail X cfg sc ℓ s c al rs sub R (k + 1) (b + R.qw.getD k 0 * v)) t'

/-! ## Keeping the states -/

theorem q10_keep {X : Ctx} {R : Reads} {k : Nat} {b : E} {r r' : Reg → Word} {M M' : MachineState}
    (h : Q10 X R k b r M) (hs : ∀ o, o < 0x380 → M'.getMem (X.at_ o) = M.getMem (X.at_ o)) :
    Q10 X R k b r' M' := by
  obtain ⟨⟨e1, e2⟩, h1, h2, h3, c1, c2, c3⟩ := h
  simp only [Pl.get] at c1 c2 c3
  refine ⟨⟨(hs _ (by decide)).trans e1, (hs _ (by decide)).trans e2⟩, (hs _ (by decide)).trans h1, ?_,
    (hs _ (by decide)).trans h3, ?_, ?_, ?_⟩
  · rw [hs 0x1b0 (by decide), hs 0x1a8 (by decide)]; exact h2
  · simp only [Pl.get]; rw [hs 0x198 (by decide), hs 0x148 (by decide)]; exact c1
  · simp only [Pl.get]; rw [hs 0x1a0 (by decide), hs 0x118 (by decide)]; exact c2
  · simp only [Pl.get]; rw [hs 0x1c0 (by decide), hs 0x2f0 (by decide)]; exact c3

theorem kara_keep {X : Ctx} {R : Reads} {k : Nat} {v : E} {r r' : Reg → Word} {M M' : MachineState}
    (h : Kara10 X r M R k v) (r19 : r' .x19 = r .x19) (r22 : r' .x22 = r .x22) (r26 : r' .x26 = r .x26)
    (r25 : r' .x25 = r .x25) (r20 : r' .x20 = r .x20) (r21 : r' .x21 = r .x21) : Kara10 X r' M' R k v := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := h
  simp only [Pl.get] at a1 a2 b1 b2 c1 c2
  exact ⟨⟨r19.trans a1, r22.trans a2⟩, ⟨r26.trans b1, r25.trans b2⟩, ⟨r20.trans c1, r21.trans c2⟩⟩

/-- **`NF` kept by a leaf callee's stack writes.** -/
theorem nf_stk {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {ex : List Hole} {δ : Nat}
    {t' : Model.TState} {r r' : Reg → Word} {M m : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (h16 : (X.regs .x2).toNat % 16 = 0) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hN : NF X cfg sc ℓ s c al rs sub R ex δ t' r M)
    (hk : ∀ a, ¬ StackW X.env X.sp (fun _ => False) a → m.getMem a = M.getMem a) (hc : m.code = M.code)
    (h2 : r' .x2 = X.sp) : NF X cfg sc ℓ s c al rs sub R ex δ t' r' m := by
  obtain ⟨lv, hL⟩ := nfl_of hN
  have hL2 := hL
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, g, -, -, -, -, hAt, -, -, hhi, -⟩, -⟩ := hL2
  have := nfl_keep (exn := []) (lv' := lv) hlo hhi2 h16 hae hP hL (fun a ha => hk a fun h => ha (stk_step hlo h))
    (fun o ho => stk_slot hlo hhi2 hk (nfSlots_ne o ho).1) hc h2 (stk_alloc hAt hk) (List.Perm.refl _)
    (by simp) hhi
  rw [List.append_nil] at this
  exact nf_of_nfl this

/-- **`NF` after `what`'s free**, the block `bw` its only extra, and the frame's slots kept. -/
theorem nf_free {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {δ : Nat}
    {t' : Model.TState} {r r2 : Reg → Word} {M m1 : MachineState} {lv : List Hole} {g' : LHeap} {bw : Hole}
    {a w : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (h16 : (X.regs .x2).toNat % 16 = 0) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hN : NFL X cfg sc ℓ s c al rs sub R [bw] δ t' r M lv) (ha : a = BitVec.ofNat 64 X.env.alloc.heap)
    (hk : ∀ x, ¬ StepW X.env (lv.erase bw) X.sp x → m1.getMem x = M.getMem x)
    (hA2 : AllocAt X.env.alloc (m1.setMem a w) g' (lv.erase bw)) (hc : m1.code = M.code) (h2 : r2 .x2 = X.sp) :
    NF X cfg sc ℓ s c al rs sub R [] δ t' r2 (m1.setMem a w) ∧
      ∀ o, o < 0x380 → (m1.setMem a w).getMem (X.at_ o) = M.getMem (X.at_ o) := by
  subst ha
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  have hsl0 := X.env.stackLimit.isLt
  have hs0 : 0 < X.env.alloc.statSize := by rw [hae]; decide
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hN' := hN
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, g, -, -, -, -, hA, hperm, -, hhi, -⟩, -⟩ := hN'
  have hnd := canon_nodup hA.1.2.2.1
  have hbw : bw ∈ lv := hperm.mem_iff.2 (by simp)
  have hheapW : StepW X.env lv (X.regs .x2) (BitVec.ofNat 64 X.env.alloc.heap) :=
    StepW.static (by rw [hAd]) (by rw [hAd]; omega)
  have hkM : ∀ x, ¬ StepW X.env lv (X.regs .x2) x → (∀ c ∈ [bw], ¬ c.Mem x.toNat) →
      (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w).getMem x = M.getMem x := fun x hx hb => by
    rw [MachineState.getMem_setMem_ne (fun e => hx (by rw [e]; exact hheapW))]
    exact hk x fun h => (stepW_erase h (by omega)).elim hx (hb bw (by simp))
  have hcs : ∀ o, o < 0x380 → (X.at_ o).toNat = (X.regs .x2).toNat - 0x380 + o := fun o ho => by
    have e := Ctx.at_toNat hlo hhi2 ho
    unfold Ctx.at_ at e ⊢; omega
  have hsl2 : ∀ o, o < 0x380 →
      (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => by
    rw [MachineState.getMem_setMem_ne (ne_tn' (by rw [hcs o ho, hAd]; omega))]
    exact hk _ (slot_nW hlo hhi2 ho)
  have hbt : X.env.alloc.bottom ≤ X.env.alloc.top := by rw [hae]; decide
  have hhi' : g'.list.hi ≤ g.list.hi := by
    have e1 := hA.1.1
    have e2 := hA.1.2.1
    have e3 := hA2.1.1
    have e4 := hA2.1.2.1
    have := GhostOk.bottom_le_hi hA.1 hbt
    have := hA.1.2.2.1.hi_le_top
    exact hA2.1.2.2.1.hi_le (by omega) (by omega) fun c hc => hA.1.2.2.1.stop_le_hi (List.mem_of_mem_erase hc)
  have hlv' : (lv.erase bw).Perm (lv.filter fun b => b ∉ [bw]) := by
    rw [hnd.erase_eq_filter]
    exact List.Perm.of_eq (List.filter_congr fun x _ => by by_cases h : x = bw <;> simp [h])
  have hc2 : (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w).code = M.code := by
    simp only [MachineState.code_setMem, hc]
  have hL := nfl_keepG (ex := []) (own := [bw]) (δ' := δ) hlo hhi2 h16 hae hP hN hkM
    (fun o ho => hsl2 o (nfSlots_ne o ho).1) hc2 h2 hA2 hlv' (by omega)
  exact ⟨nf_of_nfl hL, hsl2⟩

/-- **`N904` from the third product's return** after C7a and the first two. -/
theorem n904_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads} {k : Nat} {b v : E}
    {t' : Model.TState} {r r' : Reg → Word} {M m1 m2 m3 : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000)
    (h16 : (X.regs .x2).toNat % 16 = 0) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hC : C7aAt X cfg sc ℓ s c al rs sub R k b v t' r M)
    (hk1 : ∀ a, ¬ StackW X.env X.sp (fun _ => False) a → m1.getMem a = M.getMem a) (hc1 : m1.code = M.code)
    (hk2 : ∀ a, ¬ StackW X.env X.sp (fun _ => False) a → m2.getMem a = m1.getMem a) (hc2 : m2.code = m1.code)
    (hk3 : ∀ a, ¬ StackW X.env X.sp (fun _ => False) a → m3.getMem a = m2.getMem a) (hc3 : m3.code = m2.code)
    (r2 : r' .x2 = X.sp) (r18 : r' .x18 = r .x18) (r13 : r' .x13 = m3.getMem (X.at_ 0x300))
    (hK : Kara10 X r' m3 R k v) : N904 X cfg sc ℓ s c al rs sub R k b v t' r' m3 := by
  obtain ⟨hk, ⟨bWh, hN, cw, hcw, hle, -, hfit, hbuf, -⟩, -, -, -, hQ1, hQ2, hQ3, hQ4, hQ5, hRs, hPRs⟩ := hC
  have hkk : ∀ a, ¬ StackW X.env X.sp (fun _ => False) a → m3.getMem a = M.getMem a := fun a ha =>
    (hk3 a ha).trans ((hk2 a ha).trans (hk1 a ha))
  have hs : ∀ o, o < 0x380 → m3.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => stk_slot hlo hhi2 hkk ho
  refine ⟨hk, ⟨bWh, cw, nf_stk hlo hhi2 h16 hae hP hN hkk (hc3.trans (hc2.trans hc1)) r2,
    r13.trans ((hs _ (by decide)).trans hcw), by omega, by rw [r18]; exact hbuf⟩, hK,
    q10_keep ⟨hQ1, hQ2, hQ3, hQ4, hQ5⟩ hs, hRs, hPRs⟩

/-! ## The counters -/

theorem dec8 {q k : Nat} (hk : k < q) :
    BitVec.ofNat 64 (8 * (q - k)) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (8 * (q - (k + 1))) := by
  rw [show 8 * (q - k) = 8 * (q - (k + 1)) + 8 by omega, ← BitVec.ofNat_add_ofNat, BitVec.add_assoc,
    show (BitVec.ofNat 64 8 + 0xfffffffffffffff8#64 : Word) = 0#64 by decide, BitVec.add_zero]

theorem dec16 {q k : Nat} (hk : k < q) :
    BitVec.ofNat 64 (16 * (q - k)) + 0xfffffffffffffff0#64 = BitVec.ofNat 64 (16 * (q - (k + 1))) := by
  rw [show 16 * (q - k) = 16 * (q - (k + 1)) + 16 by omega, ← BitVec.ofNat_add_ofNat, BitVec.add_assoc,
    show (BitVec.ofNat 64 16 + 0xfffffffffffffff0#64 : Word) = 0#64 by decide, BitVec.add_zero]

theorem curs (a : Word) (j k : Nat) :
    a + BitVec.ofNat 64 (j * k) + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j * (k + 1)) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_succ]

/-! ## The runs -/

/-- Facts hidden from the executor's closers. -/
@[irreducible] def Stash10 (p : Prop) : Prop := p

theorem Stash10.mk {p : Prop} (h : p) : Stash10 p := by unfold Stash10; exact h

theorem Stash10.out {p : Prop} (h : Stash10 p) : p := by unfold Stash10 at h; exact h

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
/-- **`lambda^k v`'s three products** (labels 885 to 903). -/
theorem a10_s1 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R k b v (hH : Hyp env p i L n need X Q ret top)
    (k904 : ∀ t' r M, N904 X cfg sc ℓ s c al rs sub R k b v t' r M → AtV p i Q ret top rest 1808 r M)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) (hC : C7aAt X cfg sc ℓ s c al rs sub R k b v t' r M) :
    AtV p i Q ret top rest 1770 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have h16 : (X.regs .x2).toNat % 16 = 0 := by rw [hx2]; exact F.al
  have hae := F.hae
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hC' := hC
  obtain ⟨-, ⟨bWh, hN, -⟩, -, ⟨h9, h24⟩, ⟨h20, h21⟩, -⟩ := hC'
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩, -⟩, -⟩ := hN
  have h2 : r .x2 = X.sp := hV.1.1
  have hcode : M.code = X.m.code := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  have hSt : X.env.Static M := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have stash := Stash10.mk (And.intro hC <| And.intro hE <| And.intro hS <| And.intro hV <| And.intro hae hP)
  clear hC hE hS hV hae hP hcode
  have hR := h2
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1808] with [hL] using [F.hCl]
  obtain ⟨hC, -, -, -, hae, hP⟩ := Stash10.out stash
  refine k904 _ _ _ (n904_of hlo hhi2 h16 hae hP hC hret1_14 hret1_18 hret2_14 hret2_18 hret3_14 hret3_18
    (Tactic.rf_get_x2 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x13 ..) ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩)
  all_goals simp only [Pl.get, Tactic.rf_get_x19, Tactic.rf_get_x22, Tactic.rf_get_x26, Tactic.rf_get_x25,
    Tactic.rf_get_x20, Tactic.rf_get_x21, h20, h21, h9, h24, lo128, hi128,
    BitVec.xor_comm (Model.limbs (R.qw.getD k 0)).2, BitVec.xor_comm (Model.limbs v).2]

set_option rv_sym.heap true in
/-- **`what` dropped** (labels 904 to 916). -/
theorem a10_s2 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R k b v (hH : Hyp env p i L n need X Q ret top)
    (k745 : ∀ t' r M, N745 X cfg sc ℓ s c al rs sub R k b v t' r M → AtV p i Q ret top rest 1490 r M)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) (hC : N904 X cfg sc ℓ s c al rs sub R k b v t' r M) :
    AtV p i Q ret top rest 1808 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have h16 : (X.regs .x2).toNat % 16 = 0 := by rw [hx2]; exact F.al
  have hae := F.hae
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨hk1, ⟨bWh, cw, hN, h13, hcw, hbuf⟩, hK, hQ, hRs, hPRs⟩ := hC
  obtain ⟨lv, hNL⟩ := nfl_of hN
  have hNL2 := hNL
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _, _, bV, bS, bR, bF, bA, bG, g, -, -, hV, -, hA, hperm, -, -, -⟩, -⟩ := hNL2
  have h2 : r .x2 = X.sp := hV.1.1
  have hcode : M.code = X.m.code := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  have hSt : X.env.Static M := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h120 : M.getMem (X.sp + 288#64) = BitVec.ofNat 64 X.env.alloc.heap := hV.2.1.2.2
  have h1b8 : M.getMem (X.sp + 440#64) = BitVec.ofNat 64 (8 * (R.queries.length - k)) := hQ.2.2.2.1
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rcases hbuf with ⟨h0, rfl⟩ | ⟨hpos, bw, rfl, hba, hbs⟩
  · have stash := Stash10.mk (And.intro hN <| And.intro hK <| And.intro hQ <| And.intro hRs <| And.intro hPRs <|
      And.intro hNL <| And.intro hE <| And.intro hS <| hV)
    clear hN hK hQ hRs hPRs hNL hE hS hV hA hperm
    have hR := And.intro h2 h13
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [1490, 1814] with [hL]
    all_goals obtain ⟨hN, hK, hQ, hRs, hPRs, -⟩ := Stash10.out stash
    · exact k745 _ _ _ ⟨hk1, nf_regs hN (Tactic.rf_get_x2 ..), kara_keep hK (Tactic.rf_get_x19 ..)
        (Tactic.rf_get_x22 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x20 ..)
        (Tactic.rf_get_x21 ..), q10_keep hQ fun _ _ => rfl, by rw [Tactic.rf_get_x8]; exact h120,
        by rw [Tactic.rf_get_x23]; exact h1b8, hRs, hPRs⟩
    · exact absurd (by rw [show cw = 0 by omega]) hc
  · have hb : bw ∈ lv := hperm.mem_iff.2 (by simp)
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := F.hD.site hae (b := bw) (lv := lv) hb rfl hd' (A := M.getMem (X.sp + 288#64))
      (by rw [h120]; exact hAd)
    have stash := Stash10.mk (And.intro hK <| And.intro hQ <| And.intro hRs <| And.intro hPRs <|
      And.intro hNL <| And.intro hE <| And.intro hS <| And.intro hV <| And.intro hae hP)
    clear hN hK hQ hRs hPRs hNL hE hS hV hperm hae hP
    have hR := And.intro h2 h13
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [1490] with [hL] using [hgD]
    · exact absurd (ofNat_ne0 (by omega) hc) (by omega)
    · exact ⟨hA⟩
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
      rw [shlN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hbs]
      norm_num
    · obtain ⟨hK, hQ, hRs, hPRs, hNL, -, -, -, hae, hP⟩ := Stash10.out stash
      obtain ⟨hNF, hsl⟩ := nf_free hlo hhi2 h16 hae hP hNL h120 hret1_14 hret1_18.get hret1_19
        (Tactic.rf_get_x2 ..)
      exact k745 _ _ _ ⟨hk1, hNF, kara_keep hK (Tactic.rf_get_x19 ..) (Tactic.rf_get_x22 ..)
        (Tactic.rf_get_x26 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..),
        q10_keep hQ hsl, by rw [Tactic.rf_get_x8]; exact h120, by rw [Tactic.rf_get_x23]; exact h1b8, hRs, hPRs⟩

set_option rv_sym.heap true in
/-- **The product reduced and added into `batched`** (labels 745 to 798): to C7 at query `k + 1` or C8. -/
theorem a10_s3 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R k b v (hH : Hyp env p i L n need X Q ret top)
    (k7 : ∀ t' r M, C7At X cfg sc ℓ s c al rs sub R (k + 1) (b + R.qw.getD k 0 * v) t' r M →
      AtV p i Q ret top rest 1598 r M)
    (k8 : ∀ t' r M, C8At X cfg sc ℓ s c al rs sub R (b + R.qw.getD k 0 * v) t' r M → AtV p i Q ret top rest 1838 r M)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) (hC : N745 X cfg sc ℓ s c al rs sub R k b v t' r M) :
    AtV p i Q ret top rest 1490 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  obtain ⟨hk1, hN, ⟨⟨k19, k22⟩, ⟨k26, k25⟩, ⟨k20, k21⟩⟩, ⟨⟨e1, e2⟩, q1, q2, q3, c1, c2, c3⟩, h8, h23, hRs, hPRs⟩ := hC
  have hN' := hN
  obtain ⟨hsub, hℓ, ⟨bRd, bSub, bH, bHi, bO, bQ, bW, bWd, hLv, hRd, hSb, hRA⟩, hrl, hCf, hc, hRp, hJ,
    ⟨-, -, -, l4⟩, hal, hgl, hql, hhl, hol, hwl, hwl'⟩ := hN'
  obtain ⟨-, -, bV, bS, bR, bF, bA, bG, hV, -⟩ := hLv
  have h2 : r .x2 = X.sp := hV.1.1
  have hcode : M.code = X.m.code := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  have hq := q_bound hRA
  simp only [Pl.get, Ctx.at_] at k19 k22 k26 k25 k20 k21 e1 e2 q1 q2 q3 c1 c2 c3 l4
  replace k19 : r .x19 = lo128 _ := k19
  replace k22 : r .x22 = hi128 _ := k22
  replace k26 : r .x26 = lo128 _ := k26
  replace k25 : r .x25 = hi128 _ := k25
  replace k20 : r .x20 = lo128 _ := k20
  replace k21 : r .x21 = hi128 _ := k21
  have stash := Stash10.mk (And.intro hN <| And.intro hRs <| And.intro hPRs <| And.intro hE <| And.intro hS <|
    And.intro hV hRA)
  clear hN hRs hPRs hE hS hV hRA hRd hSb hrl hCf hc hRp hJ hsub hwl'
  have hR := h2
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [1598, 1838] with [hL]
  all_goals obtain ⟨hN, hRs, hPRs, -, -, -, -⟩ := Stash10.out stash
  · rw [h23, dec8 hk1] at hc
    have hq1 : R.queries.length = k + 1 := by have := ofNat_ne0 (by omega) hc; omega
    have hd : ((R.queries.zip R.words).zip R.qw).drop (k + 1) = [] :=
      List.drop_eq_nil_of_le (by simp only [List.length_zip, qw_len, hwl]; omega)
    refine k8 t' _ _ ⟨?_, ⟨?_, ?_⟩, by rw [Tactic.rf_get_x9]; exact l4, Tactic.rf_get_x24 ..,
      by rw [Tactic.rf_get_x28]; exact h8, ?_, ?_⟩
    · rw [← reads_level hℓ hal, ← hql, hq1]
      exact nf_regs hN (Tactic.rf_get_x2 ..)
    rotate_left 2
    · unfold batchedRest at hRs
      rw [hd] at hRs
      exact hRs
    · unfold batchedRestFail at hPRs
      rw [hd] at hPRs
      exact hPRs
    all_goals
      simp only [Tactic.rf_get_x8, Tactic.rf_get_x27, k19, k22, k26, k25, k20, k21, e1, e2,
        Multilinear.Dot.limbs_add_mul, eMul_eq_halves]
      field_norm
      generalize Model.clmul (Model.limbs (R.qw.getD k 0)).1 (Model.limbs v).1 = P0
      generalize Model.clmul (Model.limbs (R.qw.getD k 0)).2 (Model.limbs v).2 = P1
      generalize Model.clmul ((Model.limbs (R.qw.getD k 0)).1 ^^^ (Model.limbs (R.qw.getD k 0)).2) _ = PM
      ac_rfl
  · have hk2 : k + 1 < R.queries.length := by
      refine Nat.lt_of_not_le fun h => hc ?_
      rw [h23, dec8 hk1, show R.queries.length - (k + 1) = 0 by omega]
    refine k7 t' _ _ ⟨nf_regs hN (Tactic.rf_get_x2 ..), hk2, ⟨?_, ?_⟩, fun h => absurd h (Nat.succ_ne_zero k),
      by rw [Tactic.rf_get_x9]; exact l4, Tactic.rf_get_x24 .., by rw [Tactic.rf_get_x28]; exact h8,
      by rw [Tactic.rf_get_x23, h23]; exact dec8 hk1, by rw [Tactic.rf_get_x10, q1]; exact dec16 hk1,
      by rw [Tactic.rf_get_x12, Tactic.rf_get_x10, q2], ⟨?_, ?_, ?_⟩, hRs, hPRs⟩
    rotate_left 2
    · simp only [Pl.get, Ctx.at_, Tactic.rf_get_x30]
      rw [c1]
      exact curs _ 8 k
    · simp only [Pl.get, Ctx.at_, Tactic.rf_get_x29]
      rw [c2]
      exact curs _ 16 k
    · simp only [Pl.get, Ctx.at_, Tactic.rf_get_x7]
      rw [c3]
      exact curs _ 16 k
    all_goals
      simp only [Tactic.rf_get_x8, Tactic.rf_get_x27, k19, k22, k26, k25, k20, k21, e1, e2,
        Multilinear.Dot.limbs_add_mul, eMul_eq_halves]
      field_norm
      generalize Model.clmul (Model.limbs (R.qw.getD k 0)).1 (Model.limbs v).1 = P0
      generalize Model.clmul (Model.limbs (R.qw.getD k 0)).2 (Model.limbs v).2 = P1
      generalize Model.clmul ((Model.limbs (R.qw.getD k 0)).1 ^^^ (Model.limbs (R.qw.getD k 0)).2) _ = PM
      ac_rfl

/-- **A10**: from C7a at query `k` to C7 at query `k + 1` or C8. -/
theorem a10_proof : A10Goal env p i L n need := by
  intro X Q ret top rest cfg sc ℓ s c al rs sub R k b v hH k7 k8 t' r M hC
  refine a10_s1 X Q ret top rest cfg sc ℓ s c al rs sub R k b v hH (fun t' r M h => ?_) t' r M hC
  refine a10_s2 X Q ret top rest cfg sc ℓ s c al rs sub R k b v hH (fun t' r M h => ?_) t' r M h
  exact a10_s3 X Q ret top rest cfg sc ℓ s c al rs sub R k b v hH k7 k8 t' r M h

end Rv64mc.ProofF.Whir.StackedOpening

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a10_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.StackedOpening.a10_proof
