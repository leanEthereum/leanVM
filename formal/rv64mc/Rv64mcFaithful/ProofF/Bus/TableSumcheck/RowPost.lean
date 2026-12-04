/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowPost

  **`table_sumcheck`'s rows loop, second half of a row** (labels 1132 to 1161): from `RP k` through `rw_ns` and
  `rw_push`: `next_scalars`' `Err` to label 1378 (`RE`), else the row pushed and `RW (k + 1)` at label 1101, or at
  label 1167 after the last row.

  ## Main definitions

  * `RE`

  ## Main results

  * `pushM_keep`, `rw_post`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowPre
import Rv64mcFaithful.ProofF.Bus.BusLayout.Basic

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **The push writes the row's 48 bytes and the header's length only.** -/
theorem pushM_keep {M : MachineState} {top d y : Word} {r : Reg → Word} (hd : d.toNat + 48 < 2 ^ 64)
    (h1 : ¬ (d.toNat ≤ y.toNat ∧ y.toNat < d.toNat + 48)) (h2 : y.toNat ≠ (top + 18446744073709551504#64).toNat) :
    (pushM M top d r).getMem y = M.getMem y := by
  have e : ∀ o : Nat, o < 48 → (d + BitVec.ofNat 64 o).toNat = d.toNat + o := fun o ho => toNat_add_ofNat (by omega)
  have e8 : (d + 8#64).toNat = d.toNat + 8 := e 8 (by omega)
  have e16 : (d + 16#64).toNat = d.toNat + 16 := e 16 (by omega)
  have e24 : (d + 24#64).toNat = d.toNat + 24 := e 24 (by omega)
  have e32 : (d + 32#64).toNat = d.toNat + 32 := e 32 (by omega)
  have e40 : (d + 40#64).toNat = d.toNat + 40 := e 40 (by omega)
  unfold pushM
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat h2)]
  repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

/-- **The push's six words and the length**, `d` apart from the header's length. -/
theorem pushM_read {M : MachineState} {top d : Word} {r : Reg → Word} (hd : d.toNat + 48 < 2 ^ 64)
    (h2 : ¬ (d.toNat ≤ (top + 18446744073709551504#64).toNat ∧ (top + 18446744073709551504#64).toNat < d.toNat + 48)) :
    (pushM M top d r).getMem d = r .x18 ∧ (pushM M top d r).getMem (d + 8#64) = r .x20 ∧
      (pushM M top d r).getMem (d + 16#64) = r .x18 ∧ (pushM M top d r).getMem (d + 24#64) = r .x27 ∧
      (pushM M top d r).getMem (d + 32#64) = r .x25 ∧ (pushM M top d r).getMem (d + 40#64) = r .x9 ∧
      (pushM M top d r).getMem (top + 18446744073709551504#64) = r .x8 + 1#64 := by
  have e : ∀ o : Nat, o < 48 → (d + BitVec.ofNat 64 o).toNat = d.toNat + o := fun o ho => toNat_add_ofNat (by omega)
  have e8 : (d + 8#64).toNat = d.toNat + 8 := e 8 (by omega)
  have e16 : (d + 16#64).toNat = d.toNat + 16 := e 16 (by omega)
  have e24 : (d + 24#64).toNat = d.toNat + 24 := e 24 (by omega)
  have e32 : (d + 32#64).toNat = d.toNat + 32 := e 32 (by omega)
  have e40 : (d + 40#64).toNat = d.toNat + 40 := e 40 (by omega)
  unfold pushM
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, MachineState.getMem_setMem_eq⟩ <;>
    (repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]) <;>
    exact MachineState.getMem_setMem_eq

/-- **After `next_scalars`' `Err`** (label 1378), at row `k` (`x = Z[k]`): `RW k`'s facts, the prefix's block `pb` in
use (`lv'` a permutation of `pb ++ lv`), the scratch holding the `Err` niche and `StreamExhausted`, the Model's
`next_scalars` failing without a panic; the prefix's size in `s3` and the error's words in `s9`, `s1`. -/
def RE (env : EnvH) (Out : Word → Prop) (live : List Hole) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (c : Rf) (k : Nat) (x : Model.TableRust × Nat) (r : Reg → Word) (M : MachineState) (lv' lv : List Hole)
    (t : Model.TState) (rows : List (List E × List E)) (ebs : List (List Hole)) (pw : Word) (pb : List Hole) : Prop :=
  r .x2 = top + 18446744073709551040#64 ∧ r .x8 = BitVec.ofNat 64 k ∧ r .x21 = c.H + BitVec.ofNat 64 (8 * k) ∧
    r .x22 = c.A ∧ r .x23 = BitVec.ofNat 64 (48 * k) ∧ r .x24 = c.Tb + BitVec.ofNat 64 (80 * k + 72) ∧
    r .x26 = c.rp ∧ r .x18 = BitVec.ofNat 64 x.2 ∧ r .x20 = pw ∧
    Mx env Out live lv' (rtau c k + allocP (GenF.Layouts.E.byteSize * x.2) + collectP x.1.width) top ret regs m M ∧
    lv'.Perm (pb ++ lv) ∧ (∀ b ∈ c.lv0, b ∈ lv) ∧ (∀ b ∈ pb, b ∉ lv) ∧
    (∀ y, ¬ (Yw env top c c.lv0 0 y ∨ Out y) → M.getMem y = c.M0.getMem y) ∧
    M.getMem (top + 18446744073709551504#64) = BitVec.ofNat 64 k ∧
    lv.Perm (ebs.flatten ++ c.lv0) ∧ (∀ b ∈ ebs.flatten, b ∉ c.lv0) ∧
    RowsOk M c.rp rows ebs ∧ rows.length = k ∧ rowsK c.pt c.Z c.t₁ k = some (rows, t) ∧
    BufH pw (16 * x.2) pb ∧
    M.getMem (top + 18446744073709551448#64) = 18446744073709551615#64 ∧
    M.getMem (top + 18446744073709551448#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0) =
      BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag ∧
    (Model.TM.nextScalars x.1.width).run t = none ∧ ¬ nextScalarsFail x.1.width t ∧
    (r .x19).toNat = 16 * x.2 ∧ r .x25 = M.getMem (top + 18446744073709551456#64) ∧
    r .x9 = M.getMem (top + 18446744073709551464#64)

theorem ofNat_add_ofNat' (a : Word) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  simp only [BitVec.add_assoc, BitVec.ofNat_add]

/-- **Labels 1132 to 1161**: from `RP k` through `next_scalars` to label 1378 with `RE k` on its `Err`; else the row
`(pt.take h, vs)` pushed, to label 1101 with `RW (k + 1)`, or to label 1167 after the last row. The stop is
`next_scalars`'. -/
theorem rw_post (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {nN : Nat}
    (hNS : NextScalarsC env p L.nextScalars.idx nN) (hroomN : env.stackLimit.toNat + 0x240 + nN ≤ top.toNat)
    {Out : Word → Prop} {live : List Hole} {regs : Reg → Word} {m : MachineState} {c : Rf}
    (hc : RwH env top Out live c) (hx2 : regs .x2 = top)
    {k : Nat} (hk : k < c.Z.length) {r : Reg → Word} {M : MachineState} {lv : List Hole} {t : Model.TState}
    {rows : List (List E × List E)} {ebs : List (List Hole)} {pw : Word} {pb : List Hole}
    (hR : RP env Out live top ret regs m c k c.Z[k] r M lv t rows ebs pw pb)
    (hstop : ∀ fr st r' m', r' .x10 = 2 → (¬ Room env.alloc (rtau c k + allocP (GenF.Layouts.E.byteSize * c.Z[k].2))
      (collectP c.Z[k].1.width) ∨ nextScalarsFail c.Z[k].1.width t) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (herr : ∀ r' M' lv', RE env Out live top ret regs m c k c.Z[k] r' M' lv' lv t rows ebs pw pb →
      At p i Q ret top rest 2756 r' M')
    (hnext : ∀ r' M' lv' t' rows' ebs', k + 1 < c.Z.length →
      RW env Out live top ret regs m c (k + 1) r' M' lv' t' rows' ebs' → At p i Q ret top rest 2202 r' M')
    (hdone : ∀ r' M' lv' t' rows' ebs', k + 1 = c.Z.length → r' .x11 = BitVec.ofNat 64 c.Z.length →
      RW env Out live top ret regs m c (k + 1) r' M' lv' t' rows' ebs' → At p i Q ret top rest 2334 r' M') :
    At p i Q ret top rest 2264 r M := by
  obtain ⟨r2, r8, r21, r22, r23, r24, r26, r10, r18, r20, hMx, hl0, hpbn, hK, h112, hperm, hen, hRo, hlen, hT, hpa,
    hrk, hpf, h19⟩ := hR
  have hlv : ∀ b ∈ live, b ∈ pb ++ lv := fun b hb => List.mem_append_right _ (hl0 b (hc.hl0 b hb))
  have hl0' : ∀ b ∈ c.lv0, b ∈ pb ++ lv := fun b hb => List.mem_append_right _ (hl0 b hb)
  have hW := hMx.2.2.2.2.1
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  have hlay := env.layout
  have hr := hc.room
  have hrb := hMx.blk (hl0' _ hc.rb0)
  have hrbs := hc.rbs
  have hzT := hc.zT
  have hT64 := hc.T64
  have hrba := hc.rba
  obtain ⟨⟨g, hA, hτ⟩, -⟩ := id hMx
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have t440 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have t448 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have t488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have t416 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega)
  have t504 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
  have mTW : M.getMem (top + 18446744073709551440#64) = c.TW := by
    rw [hK _ (frame_nX hc ⟨hrb.1, hrb.2.1⟩ hW (by omega) (by omega) (by omega) (by omega)), hc.mTW]
  obtain ⟨mw, ww, aw⟩ := hc.hW k hk M hMx.2.2.2.1
  -- a block in use is not written by a step
  have nStep : ∀ (lv' : List Hole) (b : Hole), b ∈ lv' → env.alloc.bottom ≤ b.addr →
      b.addr + b.size ≤ env.alloc.top → ∀ y : Word, b.Mem y.toNat →
      ¬ StepW env lv' (top + 18446744073709551040#64) y := fun lv' b hb hb1 hb2 y hy => by
    simp only [Hole.Mem, Hole.stop] at hy
    rintro (⟨h1, -⟩ | h | ⟨h1, h2⟩ | ⟨-, -, hp⟩)
    · omega
    · exact h
    · rcases f2 with f2 | f2 <;> omega
    · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
  -- a block in use, not the caller's, is off `Out`
  have nOut : ∀ b ∈ pb ++ lv, b ∉ live → ∀ x : Word, b.Mem x.toNat → ¬ Out x := fun b hb hbl x hx hO => by
    have hbb := hMx.blk hb
    simp only [Hole.Mem, Hole.stop] at hx
    rcases (hc.hOs x hO).2.2 with h | ⟨b', hb', hm⟩
    · exact h ⟨by omega, by omega⟩
    · have hd := Layout.live_disj hA hb (hlv _ hb') fun e => hbl (e ▸ hb')
      simp only [Hole.Mem, Hole.stop] at hm
      simp only [Disj, Hole.stop] at hd
      omega
  refine rw_ns hp hL hNS hroomN hc.h16 hMx hx2 r2 mTW (by rw [r10]; exact mw) (width_lt _) (by rw [r10]; exact ww)
    (by rw [r10]; exact aw) (by rw [hK _ hc.trX, hc.mtr]) hc.trW (hc.hTS M (pb ++ lv) t hl0' hT hpa) hstop ?_
  intro r' M' lv' g' pc e2 e8 e18 e19 e20 e21 e22 e23 e24 e26 e27 e25 e9 hpc1 hpc2 hfr hA' hPR hst' hcode hpost
  have hhi := BusLayout.hi_le_of_postRel hA.1 hτ hA'.1 hPR env.alloc_ok.2.1
  have hMx' := hMx.call (sp := top + 18446744073709551040#64) hx2 (by omega) hlv (by rw [t040]; omega) (fun a ha => by
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [GenF.Layouts.ResultVecE.byteSize] at h2; exact .inl ⟨by omega, by omega⟩
      · exact .inr (hc.hOt a h1 h2)) (fun y hy => (hc.hOs y hy).1) hfr hA' hhi hst' hcode
  -- what `next_scalars` keeps
  have hKN : ∀ y : Word, ¬ (Yw env top c (pb ++ lv) k y ∨ Out y) → M'.getMem y = M.getMem y := fun y hy =>
    hfr y fun h => hy (by
      rcases h with h | h | h | ⟨h1, h2, hp⟩
      · exact .inl (.inl (.inl h))
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [GenF.Layouts.ResultVecE.byteSize] at h2; exact .inl (.inr (.inl ⟨by omega, by omega⟩))
        · exact .inr (hc.hOt y h1 h2)
      · exact .inl (.inl (.inr (.inr (.inl h))))
      · exact .inl (.inl (.inr (.inr (.inr ⟨h1, h2, hp⟩)))))
  have hK0 : ∀ y : Word, ¬ (Yw env top c c.lv0 0 y ∨ Out y) → M'.getMem y = c.M0.getMem y := fun y hy =>
    (hKN y fun h => hy (by
      rcases h with h | h
      · exact .inl (h.mono hl0' (Nat.zero_le _))
      · exact .inr h)).trans (hK y hy)
  have hfN : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat →
      ¬ (top.toNat - 168 ≤ y.toNat ∧ y.toNat < top.toNat - 144) → M'.getMem y = M.getMem y := fun y h1 h2 h3 =>
    hfr y (by
      rintro (⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩)
      · omega
      · rcases h with ⟨h4, h5⟩ | ⟨h4, h5⟩
        · simp only [GenF.Layouts.ResultVecE.byteSize] at h5; omega
        · exact hc.hOf y (hc.hOt y h4 h5) ⟨by omega, h2⟩
      · omega
      · omega)
  have hRoN : RowsOk M' c.rp rows ebs := by
    refine hRo.keep hKN (by omega) (fun x h1 h2 => ?_) fun b hb x h1 h2 => ?_
    · rintro ((h | h | h | ⟨h3, h4⟩) | h)
      · exact nStep _ c.rb (hl0' _ hc.rb0) hrb.1 hrb.2.1 x (by simp only [Hole.Mem, Hole.stop]; omega) h
      · omega
      · omega
      · omega
      · exact nOut c.rb (hl0' _ hc.rb0) hc.rbl x (by simp only [Hole.Mem, Hole.stop]; omega) h
    · have hbl : b ∈ lv := hperm.mem_iff.2 (List.mem_append_left _ hb)
      have hbb := hMx.blk (List.mem_append_right _ hbl)
      have hd := Layout.live_disj hA (List.mem_append_right _ hbl) (hl0' _ hc.rb0)
        fun e => hen b hb (e ▸ hc.rb0)
      simp only [Disj, Hole.stop] at hd
      rintro ((h | h | h | ⟨h3, h4⟩) | h)
      · exact nStep _ b (List.mem_append_right _ hbl) hbb.1 hbb.2.1 x (by simp only [Hole.Mem, Hole.stop]; omega) h
      · omega
      · omega
      · omega
      · exact nOut b (List.mem_append_right _ hbl) (fun h' => hen b hb (hc.hl0 _ h')) x
          (by simp only [Hole.Mem, Hole.stop]; omega) h
  have m112 : M'.getMem (top + 18446744073709551504#64) = BitVec.ofNat 64 k := by
    rw [hfN _ (by omega) (by omega) (by omega)]; exact h112
  rcases hns : (Model.TM.nextScalars c.Z[k].1.width).run t with _ | ⟨vs, t'⟩ <;>
    simp only [NsPost, hns] at hpost
  · -- `Err`
    obtain ⟨hperm', ⟨-, htag⟩, hse, hnf⟩ := hpost
    simp only [GenF.Layouts.ResultVecE.tagOffset, BitVec.add_zero, GenF.Layouts.ResultVecE.Err.tag] at htag
    have hpc : pc = 2756 := hpc1 htag
    subst hpc
    exact herr r' M' lv' ⟨e2, e8.trans r8, e21.trans r21, e22.trans r22, e23.trans r23, e24.trans r24,
      e26.trans r26, e18.trans r18, e20.trans r20, hMx', hperm', hl0, hpbn, hK0, m112, hperm, hen, hRoN, hlen, hrk,
      hpf.1, htag, hse, hns, hnf, by rw [e19]; exact h19, e25, e9⟩
  · -- `Ok`: the push
    obtain ⟨bufs, hperm', hbn, hRV, hcap, hT', hpa'⟩ := hpost
    simp only [GenF.Layouts.Vec.cap, BitVec.add_zero] at hcap
    have hpc : pc = 2290 := hpc2 fun e => collectCap_ne _ (hcap.symm.trans e)
    subst hpc
    have hrbl' : c.rb ∈ lv' := hPR.1 _ (hl0' _ hc.rb0) (by simp)
    have hlv' : ∀ b ∈ live, b ∈ lv' := fun b hb => hPR.1 _ (hlv b hb) (by simp)
    have hd : r' .x26 + r' .x23 = c.rp + BitVec.ofNat 64 (48 * k) := by rw [e26, e23, r26, r23]
    have hdn : (c.rp + BitVec.ofNat 64 (48 * k)).toNat = c.rp.toNat + 48 * k := toNat_add_ofNat (by omega)
    have mT : M'.getMem (top + 18446744073709551488#64) = BitVec.ofNat 64 c.T := by
      rw [hfN _ (by omega) (by omega) (by omega),
        hK _ (frame_nX hc ⟨hrb.1, hrb.2.1⟩ hW (by omega) (by omega) (by omega) (by omega)), hc.mT]
    have mZ : M'.getMem (top + 18446744073709551416#64) = BitVec.ofNat 64 c.Z.length := by
      rw [hfN _ (by omega) (by omega) (by omega),
        hK _ (frame_nX hc ⟨hrb.1, hrb.2.1⟩ hW (by omega) (by omega) (by omega) (by omega)), hc.mZ]
    have x8 : r' .x8 = BitVec.ofNat 64 k := e8.trans r8
    refine rw_push hp hL hc.room hc.h16 hMx' hx2 hlv' hc.hOs e2 hrbl' hc.rbl (by rw [hd, hdn]; omega)
      (by rw [hd, hdn]; omega) (by rw [hd, hdn]; have := hrb.2.2; omega)
      (fun h => absurd (h.trans mT) (by rw [x8]; exact ofNat_ne (by omega) (by omega) (by omega))) ?_
    intro hne pc' r'' hp1 hp2 f11 f2 f8 f9 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 hMp
    rw [hd] at hMp ⊢
    set d := c.rp + BitVec.ofNat 64 (48 * k) with hdD
    set hh := c.Z[k].2 with hhh
    have hnk := hc.zn k hk
    have hnb := hc.nb
    have hvs : vs.length = c.Z[k].1.width := nextScalars_length _ hns
    have hdd : d.toNat + 48 < 2 ^ 64 := by rw [hdn]; omega
    obtain ⟨p0, p8, p16, p24, p32, p40, p112⟩ := pushM_read (M := M') (r := r') hdd (by rw [hdn, t504]; omega)
    have hPF : FrameW (fun y => (d.toNat ≤ y.toNat ∧ y.toNat < d.toNat + 48) ∨ y.toNat = top.toNat - 112) M'
        (pushM M' top d r') := fun y hy =>
      pushM_keep hdd (fun h => hy (.inl h)) (by rw [t504]; exact fun h => hy (.inr h))
    -- a block in use other than the rows' buffer and not the caller's is kept
    have nYO : ∀ b ∈ pb ++ lv, b ≠ c.rb → b ∉ live → ∀ x : Word, b.Mem x.toNat →
        ¬ (Yw env top c (pb ++ lv) k x ∨ Out x) := fun b hb hne hbl x hx => by
      have hbb := hMx.blk hb
      have hdj := Layout.live_disj hA hb (hl0' _ hc.rb0) hne
      simp only [Hole.Mem, Hole.stop] at hx
      simp only [Disj, Hole.stop] at hdj
      rintro ((h | h | h | ⟨h3, h4⟩) | h)
      · exact nStep _ b hb hbb.1 hbb.2.1 x (by simp only [Hole.Mem, Hole.stop]; omega) h
      · omega
      · omega
      · omega
      · exact nOut b hb hbl x (by simp only [Hole.Mem, Hole.stop]; omega) h
    have hKP : ∀ y : Word, ¬ (Yw env top c (pb ++ lv) k y ∨ Out y) → (pushM M' top d r').getMem y = M.getMem y :=
      fun y hy => (hPF y (by
        rintro (⟨h1, h2⟩ | h)
        · exact hy (.inl (.inr (.inr (.inr ⟨by omega, by omega⟩))))
        · exact hy (.inl (.inr (.inr (.inl h)))))).trans (hKN y hy)
    have hA'' := hMx'.1
    obtain ⟨g'', hAg, -⟩ := hA''
    -- the new row's addresses
    have a0 : d + BitVec.ofNat 64 GenF.Layouts.VecEVecE.f0 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = d := by simp
    have a8 : d + BitVec.ofNat 64 GenF.Layouts.VecEVecE.f0 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = d + 8#64 := by
      simp
    have a16 : d + BitVec.ofNat 64 GenF.Layouts.VecEVecE.f0 + BitVec.ofNat 64 GenF.Layouts.Vec.len = d + 16#64 := by
      simp
    have b0 : d + BitVec.ofNat 64 GenF.Layouts.VecEVecE.f1 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = d + 24#64 := by
      simp
    have b8 : d + BitVec.ofNat 64 GenF.Layouts.VecEVecE.f1 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = d + 32#64 := by
      rw [BitVec.add_assoc]; rfl
    have b16 : d + BitVec.ofNat 64 GenF.Layouts.VecEVecE.f1 + BitVec.ofNat 64 GenF.Layouts.Vec.len = d + 40#64 := by
      rw [BitVec.add_assoc]; rfl
    have hPY : ∀ x : Word, ¬ Yw env top c c.lv0 0 x →
        ¬ ((d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 48) ∨ x.toNat = top.toNat - 112) := fun x hx => by
      rintro (⟨h1, h2⟩ | h)
      · exact hx (.inr (.inr (.inr ⟨by omega, by omega⟩)))
      · exact hx (.inr (.inr (.inl h)))
    have hrow : RowAtH (pushM M' top d r') d (c.pt.take hh, vs) (pb ++ bufs) := by
      refine ⟨pb, bufs, ?_, ?_, rfl⟩
      · have hlt : ((c.pt.take hh).map Model.limbs).length = hh := by
          simp only [List.length_map, List.length_take, hc.ptn]; omega
        refine ⟨hh, pw, pb, List.replicate hh [], ?_, ?_, ?_, hlt.le, by omega, hpf.2.1, hpf.1,
          by rw [List.length_replicate, hlt], fun j hj hj' => ⟨?_, by simp⟩, by simp⟩
        · rw [a0, p0, e18, r18]
        · rw [a8, p8, e20, r20]
        · rw [a16, p16, e18, r18, hlt]
        · have hjh : j < hh := hlt ▸ hj
          rcases hpf.1 with ⟨h0, -⟩ | ⟨-, b, hpb, hba, hbs⟩
          · omega
          subst hpb
          have hbm : b ∈ [b] ++ lv := by simp
          have hbl : b ∉ lv := hpbn b (by simp)
          have hbne : b ≠ c.rb := fun e => hbl (e ▸ hl0 _ hc.rb0)
          have hbli : b ∉ live := fun h => hbl (hl0 _ (hc.hl0 _ h))
          have hal := le_alignSize (16 * hh)
          have hpw := hpf.2.1
          have hkw : ∀ o, o < 16 → (pushM M' top d r').getMem (pw + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) =
              M.getMem (pw + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) := fun o ho => by
            have ea : (pw + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o).toNat = pw.toNat + 16 * j + o := by
              rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
            exact hKP _ (nYO b hbm hbne hbli _ (by simp only [Hole.Mem, Hole.stop]; rw [ea]; omega))
          obtain ⟨q0, q1⟩ := hpf.2.2 j hjh
          have hx : ((c.pt.take hh).map Model.limbs)[j] = Model.limbs (c.pt.getD j 0) := by
            rw [List.getElem_map, List.getElem_take, List.getD_eq_getElem]
          rw [hx]
          exact ⟨(hkw 0 (by decide)).trans q0, (hkw 8 (by decide)).trans q1⟩
      · refine EVecAtH.move hRV (by rw [b0, p24, e27]; simp) (by rw [b8, p32, e25, BitVec.add_assoc]; rfl)
          (by rw [b16, p40, e9, BitVec.add_assoc]; rfl) fun b hb x h1 h2 => hPF x ?_
        have hb' : b ∈ lv' := hperm'.mem_iff.2 (List.mem_append_left _ hb)
        have hbb := hMx'.blk hb'
        have hdj := Layout.live_disj hAg hb' hrbl' fun e => hbn b hb (e ▸ hl0' _ hc.rb0)
        simp only [Disj, Hole.stop] at hdj
        rintro (⟨h3, h4⟩ | h3) <;> omega
    have hRoP : RowsOk (pushM M' top d r') c.rp rows ebs := by
      refine hRoN.keep hPF (by omega) (fun x h1 h2 => by rintro (⟨h3, h4⟩ | h3) <;> omega) fun b hb x h1 h2 => ?_
      have hbl : b ∈ lv := hperm.mem_iff.2 (List.mem_append_left _ hb)
      have hbb := hMx.blk (List.mem_append_right _ hbl)
      have hdj := Layout.live_disj hA (List.mem_append_right _ hbl) (hl0' _ hc.rb0) fun e => hen b hb (e ▸ hc.rb0)
      simp only [Disj, Hole.stop] at hdj
      rintro (⟨h3, h4⟩ | h3) <;> omega
    have hRows : RowsOk (pushM M' top d r') c.rp (rows ++ [(c.pt.take hh, vs)]) (ebs ++ [pb ++ bufs]) := by
      refine ⟨by simp [hRoP.1], fun j hj hj' => ?_⟩
      by_cases hjk : j < rows.length
      · rw [List.getElem_append_left hjk, List.getElem_append_left (hRoP.1 ▸ hjk)]
        exact hRoP.2 j hjk _
      · have hjk' : j = rows.length := by simp at hj; omega
        subst hjk'
        have g1 : (rows ++ [(c.pt.take hh, vs)])[rows.length] = (c.pt.take hh, vs) := by simp
        have g2 : (ebs ++ [pb ++ bufs])[rows.length]'hj' = pb ++ bufs := by simp [hRoP.1]
        rw [g1, g2, hlen]
        refine ⟨hrow, ?_, ?_⟩
        · have hlt' : (c.pt.take hh).length = hh := by simp only [List.length_take, hc.ptn]; omega
          rw [a0, p0, e18, r18, hlt']
        · rw [b0, p24, e27, hcap, hvs]
    have hP : lv'.Perm ((ebs ++ [pb ++ bufs]).flatten ++ c.lv0) := by
      refine (hperm'.trans ((List.Perm.refl bufs).append ((List.Perm.refl pb).append hperm))).trans ?_
      rw [List.flatten_append]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      exact List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega
    have hen' : ∀ b ∈ (ebs ++ [pb ++ bufs]).flatten, b ∉ c.lv0 := fun b hb => by
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hb
      rcases hb with hb | hb | hb
      · exact hen b hb
      · exact fun h => hpbn b hb (hl0 b h)
      · exact fun h => hbn b hb (hl0' b h)
    have hτ' : rtau c (k + 1) = rtau c k + allocP (GenF.Layouts.E.byteSize * hh) + collectP c.Z[k].1.width := by
      rw [rtau_succ c hk]; unfold rcost; rw [← hhh]; omega
    have hRW : RW env Out live top ret regs m c (k + 1) r'' (pushM M' top d r') lv' t' (rows ++ [(c.pt.take hh, vs)])
        (ebs ++ [pb ++ bufs]) := by
      refine ⟨f2, by rw [f8, x8, ← BitVec.ofNat_add], (by
          rw [f21, e21, r21, ofNat_add_ofNat']
          exact congrArg (fun z => c.H + BitVec.ofNat 64 z) (by omega)),
        f22.trans (e22.trans r22),
        by rw [f23, e23, r23, ← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega),
        by rw [f24, e24, r24, ofNat_add_ofNat']; exact congrArg (fun z => c.Tb + BitVec.ofNat 64 z) (by omega),
        f26.trans (e26.trans r26), hτ' ▸ hMp, fun b hb => hPR.1 _ (hl0' b hb) (by simp),
        fun y hy => (hPF y (hPY y fun h => hy (.inl h))).trans (hK0 y hy),
        by rw [p112, x8, ← BitVec.ofNat_add], hP, hen', hRows, by simp [hlen], ?_, ?_, rowsK_succ_some hk hrk hns⟩
      · refine hT'.keep hPF (fun x h1 h2 => hPY x (hc.hTY x (.inl ⟨h1, h2⟩))) (fun x h1 h2 => ?_)
          fun b hb x h1 h2 => hPY x (hc.hTY x (.inr (.inr ⟨b, hb, h1, h2⟩)))
        rw [hpa', hpa] at h1 h2; exact hPY x (hc.hTY x (.inr (.inl ⟨h1, h2⟩)))
      · have hn := hT'.nowrap
        have e : (c.trp + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat = c.trp.toNat + 328 :=
          toNat_add_ofNat (by
            simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Transcript.proof] at hn ⊢; omega)
        unfold proofAddr at hpa hpa' ⊢
        rw [hPF _ (hPY _ (hc.hTY _ (.inl ⟨by rw [e]; omega,
          by rw [e]; simp only [GenF.Layouts.Transcript.byteSize]; omega⟩))), hpa', hpa]
    by_cases hlast : k + 1 = c.Z.length
    · have hpc' : pc' = 2334 := hp2 (by rw [mZ, x8, ← BitVec.ofNat_add, hlast])
      subst hpc'
      exact hdone _ _ _ _ _ _ hlast (by rw [f11 rfl, x8, ← BitVec.ofNat_add, hlast]) hRW
    · have hpc' : pc' = 2202 := hp1 (by
        rw [mZ, x8, ← BitVec.ofNat_add]; exact ofNat_ne (by omega) (by omega) (Ne.symm hlast))
      subst hpc'
      exact hnext _ _ _ _ _ _ (by omega) hRW

end Rv64mc.ProofF.Bus.TableSumcheck
