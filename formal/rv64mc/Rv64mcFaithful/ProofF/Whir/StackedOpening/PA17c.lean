import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA17b

/-!
# A17, third run: the equalities' free and the checked test (labels 1828 to 1845)

`a17_fr` runs from label 1828 (`S1828`) through the free of `vec![None; μ]` and the test of the transcript's
`checked` to label 1846 (`S1846`, checked) or 1961 (`U1961`, unchecked).
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)

/-! ## The free and the test: frames, the transcript's `checked` byte -/

/-- The transcript's `checked` byte is in a window (the transcript on the caller's stack or in the heap). -/
theorem trbyte_win {X : Ctx} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hst : 0xa0000000 ≤ X.env.stackLimit.toNat)
    (hwin : 0x10000000 ≤ X.env.alloc.bottom ∧ X.env.alloc.top ≤ 0x78000000) :
    inWindow (X.regs .x10 + 352#64) 1 = true := by
  have hD := hP.1.2.1
  unfold DstOk at hD
  simp only [GenF.Layouts.Transcript.byteSize] at hD
  have e : (X.regs .x10 + 352#64).toNat = (X.regs .x10).toNat + 352 := toNat_add_ofNat (by omega)
  refine inWindow_iff.2 ?_
  rw [e]
  omega

/-- **The `checked` byte loaded and widened**: `0` exactly when unchecked. -/
theorem checked_zero {X : Ctx} {M : MachineState} {t : Model.TState} (hT : Tr X M t) :
    (BitVec.zeroExtend 64 (M.getByte (X.regs .x10 + 352#64)) = 0#64) ↔ t.checked = false := by
  have h := hT.1.checked
  simp only [GenF.Layouts.Transcript.checked] at h
  rw [show (352#64 : Word) = BitVec.ofNat 64 352 from rfl, h]
  cases t.checked <;> decide

/-- A frame slot other than `0x1d8` is outside a step's set at `X.sp` and that slot. -/
theorem fr_slot {X : Ctx} {lv : List Hole} {M M' : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (htop : X.env.alloc.top ≤ X.env.stackLimit.toNat)
    (hk : FrameW (fun a => StepW X.env lv X.sp a ∨ a = X.at_ 0x1d8) M M') {o : Nat} (ho : o + 8 ≤ 0x380)
    (hne : o ≠ 0x1d8) : M'.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  refine hk _ fun h => ?_
  have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
  have e' := Ctx.at_toNat hlo hhi (o := 0x1d8) (by omega)
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hss := X.env.stat_le_stack
  rcases h with (h | h | h | ⟨h1, h2, -⟩) | h
  · omega
  · exact h
  · omega
  · omega
  · have := congrArg BitVec.toNat h
    omega

/-- **`K17`, the transcript and `tail` after the equalities' free** (labels 1828 to 1845): from a step's frame at
`X.sp` and the store to `0x1d8`, the allocator at `lv'` without the equalities' blocks `bO`. -/
theorem fr_keep {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {wo : Bool} {bO bTl : List Hole}
    {δ : Nat} {g g' g0 : LHeap} {lv lv' : List Hole} {r r' : Reg → Word} {M M' : MachineState} {tail : List E}
    {t2 : Model.TState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (htop : X.env.alloc.top ≤ X.env.stackLimit.toNat)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hae : X.env.alloc = AllocEnv.image)
    (hA0 : AllocAt X.env.alloc X.m g0 X.live)
    (hK : K17 X cfg sc ℓ s al rs sub F wo (bO ++ bTl) δ g lv r M) (hTr : Tr X M t2)
    (hTl : BodyAtH GenF.Layouts.E.byteSize EEl M tail.length (M.getMem (X.at_ 0xc8)) tail bTl)
    (hk : FrameW (fun a => StepW X.env lv' X.sp a ∨ a = X.at_ 0x1d8) M M')
    (hA' : AllocAt X.env.alloc M' g' lv') (hhi' : g'.list.hi ≤ g.list.hi) (hlk : ∀ b ∈ lv, b ∉ bO → b ∈ lv')
    (hperm : ∀ L, lv.Perm (L ++ (bO ++ bTl) ++ X.live) → lv'.Perm (L ++ bTl ++ X.live))
    (e2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e20 : r' .x20 = r .x20) (e24 : r' .x24 = r .x24)
    (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) (hc : M'.code = M.code) :
    K17 X cfg sc ℓ s al rs sub F wo bTl δ g' lv' r' M' ∧ Tr X M' t2 ∧
      BodyAtH GenF.Layouts.E.byteSize EEl M' tail.length (M'.getMem (X.at_ 0xc8)) tail bTl ∧
      ∀ o, o + 8 ≤ 0x380 → o ≠ 0x1d8 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  obtain ⟨bRd, bSub, bFo, bQ, bWd, qc, bV, bS, bR, bF, bA, bG, -, -, hAt, hpm, hfr, hhi0, -⟩ := id hK
  have hsl := fun o (ho : o + 8 ≤ 0x380) (hne : o ≠ 0x1d8) => fr_slot hlo hhi htop hk ho hne
  have hsp : X.sp.toNat ≤ (X.regs .x2).toNat := by
    have : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
    omega
  have hpm' := hperm _ hpm
  have hlv' : ∀ b ∈ X.live, b ∈ lv' := fun b hb => hpm'.symm.subset (List.mem_append_right _ hb)
  have hfw : FrameW (fun a => StepW X.env lv' (X.regs .x2) a ∨ ((X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M M' := hk.mono fun a h => by
    rcases h with h | rfl
    · exact .inl (StepW.mono h (fun b hb => hb) hsp)
    · exact .inl (slot_step hlo hhi (by decide))
  have hkey : ∀ o ∈ k17Slots, o + 8 ≤ 0x380 ∧ o ≠ 0x1d8 := by decide
  refine ⟨k17_keep hlo hP hK hA'.1 (fun b hb hn => hlk b hb fun h => hn (List.mem_append_left _ h)) hfw
    (fun o ho => hsl o (hkey o ho).1 (hkey o ho).2) hA' hperm
    (fun b hb => hfr b (List.mem_append_right _ (List.mem_append_right _ hb))) (by omega) e2 e8 (fun _ => e20) e24
    e26 e27 hc,
    tr_keep (by omega) hae hP hA0 (hk.mono fun a h => by
      rcases h with h | rfl
      · exact StepW.mono h hlv' hsp
      · exact slot_step hlo hhi (by decide)) hTr, ?_, hsl⟩
  rw [hsl _ (by decide) (by decide)]
  refine BodyAtH.agree hTl (by decide) (fun b hb => own_agreeT hA'.1 (by omega) hlv' hP.2.2.1 hfw
    (hpm'.symm.subset (List.mem_append_left _ (List.mem_append_right _ hb)))
    (hfr b (List.mem_append_right _ (List.mem_append_right _ hb)))) fun p x h1 h3 he => ?_
  simp only [EEl, EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at he h1 h3 ⊢
  exact ⟨(agree_word h3 (k := 0) (by omega) (by omega) (by omega)).trans he.1,
    (agree_word h3 (k := 8) (by omega) (by omega) (by omega)).trans he.2⟩

/-- The live set after freeing the equalities' block `b`. -/
theorem perm_erase1 {lv bTl live : List Hole} {b : Hole} :
    ∀ L, lv.Perm (L ++ ([b] ++ bTl) ++ live) → (lv.erase b).Perm (L ++ bTl ++ live) := fun L h =>
  (h.erase b).trans (List.perm_iff_count.2 fun a => by
    simp only [List.count_erase, List.count_append, List.count_cons, List.count_nil]
    split_ifs <;> omega)

/-- **The free's frame**: the store to `0x1d8`, `deallocate` (a step's set at `X.sp` without `b`), the store to
`used`. -/
theorem fr_frame {X : Ctx} {lv' : List Hole} {M m1 : MachineState} {v w : Word}
    (h : FrameW (StepW X.env lv' X.sp) (M.setMem (X.at_ 0x1d8) v) m1) :
    FrameW (fun a => StepW X.env lv' X.sp a ∨ a = X.at_ 0x1d8) M
      (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) := by
  have hs : StepW X.env lv' X.sp (BitVec.ofNat 64 X.env.alloc.heap) := by
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    have hs0 : 0 < X.env.alloc.statSize := by
      have := (X.env.alloc_fields.2.2.1 X.env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
    exact StepW.static (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  exact (((FrameW.refl _ M).setMem (.inr rfl)).trans h fun a h => .inl h).setMem (.inl hs)

/-- The word stored to `0x1d8` survives `deallocate` and the store to `used`. -/
theorem w1d8_of {X : Ctx} {lv' : List Hole} {M m1 : MachineState} {v w : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (htop : X.env.alloc.top ≤ X.env.stackLimit.toNat)
    (h : FrameW (StepW X.env lv' X.sp) (M.setMem (X.at_ 0x1d8) v) m1) :
    (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w).getMem (X.at_ 0x1d8) = v := by
  have e := Ctx.at_toNat hlo hhi (o := 0x1d8) (by omega)
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hss := X.env.stat_le_stack
  have := X.env.stackLimit.isLt
  rw [MachineState.getMem_setMem_ne (fun h' => by
    have := congrArg BitVec.toNat h'; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega)]
  rw [h _ fun h' => by rcases h' with h' | h' | h' | ⟨h1, h2, -⟩ <;> first | exact h' | omega]
  exact MachineState.getMem_setMem_eq ..

/-- **`S1846` (checked) or `U1961` (unchecked) after the equalities' free.** -/
theorem fr_exit {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {bO bTl : List Hole}
    {g g' g0 : LHeap} {lv lv' : List Hole} {r r' : Reg → Word} {M M' : MachineState} {tail : List E} {c' : E}
    {t2 : Model.TState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (htop : X.env.alloc.top ≤ X.env.stackLimit.toNat)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hae : X.env.alloc = AllocEnv.image)
    (hA0 : AllocAt X.env.alloc X.m g0 X.live)
    (hK : K17 X cfg sc ℓ s al rs sub F (!t2.checked) (bO ++ bTl) (scP X cfg ℓ al) g lv r M) (hTr : Tr X M t2)
    (hTl : BodyAtH GenF.Layouts.E.byteSize EEl M tail.length (M.getMem (X.at_ 0xc8)) tail bTl)
    (w68 : M.getMem (X.at_ 0x68) = BitVec.ofNat 64 tail.length) (hlen : tail.length = X.logN - al.length)
    (hEc : ESl X M 0x2d8 0x2e0 c') (r18 : r .x18 = M.getMem (X.at_ 0x40))
    (hRun : X.run = (afterSumcheck cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded tail c').run t2)
    (hPR : vsoFail X.t X.d X.cs X.regs ↔ afterSumcheckFail cfg (basisRust X.cs sc) s.glued al tail t2)
    (hk : FrameW (fun a => StepW X.env lv' X.sp a ∨ a = X.at_ 0x1d8) M M')
    (hA' : AllocAt X.env.alloc M' g' lv') (hhi' : g'.list.hi ≤ g.list.hi) (hlk : ∀ b ∈ lv, b ∉ bO → b ∈ lv')
    (hperm : ∀ L, lv.Perm (L ++ (bO ++ bTl) ++ X.live) → lv'.Perm (L ++ bTl ++ X.live))
    (w1d8 : M'.getMem (X.at_ 0x1d8) = M.getMem (X.at_ 0x2e0))
    (e2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e20 : r' .x20 = r .x20) (e24 : r' .x24 = r .x24)
    (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) (e18 : r' .x18 = r .x18)
    (e19 : r' .x19 = (if t2.checked then 1#64 else 0#64)) (e21 : r' .x21 = M.getMem (X.at_ 0x2d8))
    (e22 : r' .x22 = BitVec.ofNat 64 tail.length) (e23 : r' .x23 = BitVec.ofNat 64 X.env.alloc.heap)
    (e25 : r' .x25 = X.regs .x10) (hc : M'.code = M.code) :
    (t2.checked = true → S1846 X cfg sc ℓ s al rs sub F tail c' t2 r' M') ∧
      (t2.checked = false → U1961 X r' M') ∧ Tr X M' t2 := by
  obtain ⟨hK', hTr', hTl', hsl⟩ := fr_keep hlo hhi htop hP hae hA0 hK hTr hTl hk hA' hhi' hlk hperm e2 e8 e20 e24
    e26 e27 hc
  have hTl'' : BodyAtH GenF.Layouts.E.byteSize EEl M' tail.length (M'.getMem (X.at_ 0xc8)) tail bTl := hTl'
  refine ⟨fun hck => ?_, fun hck => ?_, hTr'⟩
  · rw [hck] at hK' e19
    exact ⟨g', lv', bTl, hK', hTr', hck, e22, hTl'', (hsl _ (by decide) (by decide)).trans w68, hlen,
      e21.trans hEc.1, w1d8.trans hEc.2, e19, e23, e25, hRun, hPR⟩
  · rw [hck] at hK' e19
    exact ⟨t2, cfg, sc, ℓ, s, al, rs, sub, F, tail, _, g', lv', bTl, hK', e22, hTl'', e19,
      e18.trans (r18.trans (hsl _ (by decide) (by decide)).symm), e23, run_unchecked hRun hck, hTr'⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
theorem a17_fr {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    {tail : List E} {c' : E} {t2 : Model.TState} {r : Reg → Word} {M : MachineState}
    (k : ∀ r M, S1846 X cfg sc ℓ s al rs sub F tail c' t2 r M → AtV p i Q ret top rest 3692 r M)
    (kU : ∀ r M, U1961 X r M → AtV p i Q ret top rest 3922 r M)
    (hS1 : S1828 X cfg sc ℓ s al rs sub F tail c' t2 r M) :
    AtV p i Q ret top rest 3656 r M := by
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  obtain ⟨g, lv, bO, bTl, hK, hO, hTr, r22, hTl, w68, hlen, hEc, r9, r18, r19, r23, r25, hRun, hPR⟩ := hS1
  obtain ⟨bRd, bSub, bFo, bQ, bWd, qc, bV, bS, bR, bF, bA, bG, hV, hLc, hAt, hpm, hfr, hhi, hRd, hSb, hFo, r27,
    hQ, hWd, w1e0, hRp, hJ, hLl⟩ := id hK
  have hFr := hV.1
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have htop : X.env.alloc.top ≤ X.env.stackLimit.toNat := by have := hwf; omega
  have hp := Fx.hp
  have hL := Fx.hL
  have hae := Fx.hae
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, -, hle, hlt, hend, hbuf, heb, hel, rfl⟩ := id hO
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hss := X.env.stat_le_stack
  have kS : ∀ o, o < 0x380 → Auto.KeepA X.env g (X.at_ o) := fun o ho => by
    have := Ctx.at_toNat hlo hhi2 ho
    exact Auto.keepA_out hAt.1 ⟨.inr (by omega), .inr (by omega)⟩
  obtain ⟨g0, hA0, -⟩ := hEn.1.2.2.2.1.2
  have hwin : 0x10000000 ≤ X.env.alloc.bottom ∧ X.env.alloc.top ≤ 0x78000000 := by
    have := hwf; constructor <;> omega
  have hTw := trbyte_win hP hlo (by have := hwf; omega) hwin
  have hfl : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    exact (hel k (by omega) hk).2
  rw [hfl, List.append_nil] at hK
  have hcap' : M.getMem (X.sp + 680#64) = BitVec.ofNat 64 cap := by rw [← hcap, X.at_add]; rfl
  have hptr' : M.getMem (X.at_ 688) = ptr := by rw [← hptr, X.at_add]; rfl
  rcases hbuf with ⟨hc0, rfl⟩ | ⟨hc0, b, rfl, hba, hbs⟩
  · -- capacity zero: nothing freed
    have hcz : M.getMem (X.sp + 680#64) = 0#64 := by
      rw [hcap']; simp only [GenF.Layouts.OptionE.byteSize] at hc0; rw [show cap = 0 by omega]
    have stash := Stash.mk (And.intro hK <| And.intro hTr <| And.intro hEn <| And.intro hS <|
      And.intro hP <| And.intro hTl <| And.intro hEc <| And.intro hRun <| And.intro hPR <| And.intro k <|
      And.intro kU hA0)
    clear hK hO hTr hEn hS hP hTl hEc hRun hPR k kU hV hLc hpm hfr hRd hSb hFo hQ hWd w1e0 hRp hJ hLl hFr hel hA0
    have hR := And.intro h2 (And.intro r9 (And.intro r19 (And.intro r22 (And.intro r23 r25))))
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [3692, 3922] with [hL] using []
    all_goals obtain ⟨hK, hTr, hEn, hS, hP, hTl, hEc, hRun, hPR, k, kU, hA0⟩ := stash.out
    · exact hTw
    · obtain ⟨-, hU, hTr'⟩ := fr_exit hlo hhi2 htop hP hae hA0 hK hTr hTl w68 hlen hEc r18 hRun hPR
        ((FrameW.refl _ M).setMem (.inr rfl)) (Auto.allocAt_setMem hAt (kS 0x1d8 (by decide))) le_rfl
        (fun b hb _ => hb) (fun L h => by simpa using h) (MachineState.getMem_setMem_eq ..)
        (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..)
        (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..)
        (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..)
        MachineState.code_setMem
      exact kU _ _ (hU ((checked_zero hTr').1 hc))
    · obtain ⟨hS6, -, hTr'⟩ := fr_exit hlo hhi2 htop hP hae hA0 hK hTr hTl w68 hlen hEc r18 hRun hPR
        ((FrameW.refl _ M).setMem (.inr rfl)) (Auto.allocAt_setMem hAt (kS 0x1d8 (by decide))) le_rfl
        (fun b hb _ => hb) (fun L h => by simpa using h) (MachineState.getMem_setMem_eq ..)
        (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..)
        (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..)
        (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..)
        MachineState.code_setMem
      refine k _ _ (hS6 ?_)
      cases h : t2.checked
      · exact absurd ((checked_zero hTr').2 h) hc
      · rfl
    · exact absurd hcz ‹¬M.getMem (X.sp + 680#64) = 0#64›
  · have hcne : M.getMem (X.sp + 680#64) ≠ 0#64 := fun h => by
      rw [hcap'] at h
      have := congrArg BitVec.toNat h
      simp only [GenF.Layouts.OptionE.byteSize] at hc0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
      simp at this
      omega
    have h24 : (BitVec.ofNat 64 cap <<< 4 + BitVec.ofNat 64 cap <<< 3).toNat = 24 * cap := by
      simp only [GenF.Layouts.OptionE.byteSize] at hend
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.reducePow]
      omega
    have hb : b ∈ lv := hpm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (by simp)))
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hAt.1.2.2.1 hb
    have hgD := Fx.hD.site hae (b := b) (lv := lv) hb rfl hd' hAd
    have hfh := Auto.free_hi hAt.1 hb hd'
    have stash := Stash.mk (And.intro hK <| And.intro hTr <| And.intro hEn <| And.intro hS <|
      And.intro hP <| And.intro hTl <| And.intro hEc <| And.intro hRun <| And.intro hPR <| And.intro k <|
      And.intro kU hA0)
    clear hK hO hTr hEn hS hP hTl hEc hRun hPR k kU hV hLc hpm hfr hRd hSb hFo hQ hWd w1e0 hRp hJ hLl hFr hel hA0
    have hR := And.intro h2 (And.intro r9 (And.intro r19 (And.intro r22 (And.intro r23 r25))))
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [3692, 3922] with [hL] using [hgD]
    all_goals obtain ⟨hK, hTr, hEn, hS, hP, hTl, hEc, hRun, hPR, k, kU, hA0⟩ := stash.out
    · exact hTw
    · exact absurd ‹M.getMem (X.sp + 680#64) = 0#64› hcne
    · exact absurd ‹M.getMem (X.sp + 680#64) = 0#64› hcne
    · exact ⟨Auto.allocAt_setMem hAt (kS 0x1d8 (by decide))⟩
    · show alignSize (M.getMem (X.sp + 680#64) <<< 4 + M.getMem (X.sp + 680#64) <<< 3).toNat = b.size
      rw [hcap', h24, hbs]
    · exact hTw
    · obtain ⟨hA'⟩ := hret1_18
      obtain ⟨-, hU, hTr'⟩ := fr_exit hlo hhi2 htop hP hae hA0 hK hTr hTl w68 hlen hEc r18 hRun hPR
        (fr_frame hret1_14) hA' hfh (fun b' hb' hn => (List.mem_erase_of_ne (by simpa using hn)).2 hb')
        perm_erase1 (w1d8_of hlo hhi2 htop hret1_14) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
        (Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
        (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..)
        (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..)
        (MachineState.code_setMem.trans (hret1_19.trans MachineState.code_setMem))
      exact kU _ _ (hU ((checked_zero hTr').1 hc))
    · obtain ⟨hA'⟩ := hret1_18
      obtain ⟨hS6, -, hTr'⟩ := fr_exit hlo hhi2 htop hP hae hA0 hK hTr hTl w68 hlen hEc r18 hRun hPR
        (fr_frame hret1_14) hA' hfh (fun b' hb' hn => (List.mem_erase_of_ne (by simpa using hn)).2 hb')
        perm_erase1 (w1d8_of hlo hhi2 htop hret1_14) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
        (Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
        (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..)
        (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..)
        (MachineState.code_setMem.trans (hret1_19.trans MachineState.code_setMem))
      refine k _ _ (hS6 ?_)
      cases h : t2.checked
      · exact absurd ((checked_zero hTr').2 h) hc
      · rfl

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a17_fr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a17_fr

end Rv64mc.ProofF.Whir.StackedOpening
