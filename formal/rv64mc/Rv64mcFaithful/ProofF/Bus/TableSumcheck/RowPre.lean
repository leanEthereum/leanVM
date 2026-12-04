/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowPre

  **`table_sumcheck`'s rows loop, first half of a row** (labels 1101 to 1131): from the cut `RW k` (label 1101) through
  `rw_alloc` and `rw_cp` (or `rw_h0` for a zero height) to `next_scalars`' call (label 1132), the row's point prefix
  `pt.take h` written into a new block (`RP`).

  ## Main definitions

  * `RwH`, `RW`, `PfxOk`, `RP`

  ## Main results

  * `rw_pre`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowCut
import Rv64mc.Proof.Transcript.Bytes
import Rv64mcFaithful.ProofF.Shared.Lemmas.Transcript

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

/-- **The rows loop's fixed facts** at its entry memory `c.M0`: the frame's slots it reads (the point's pointer and
length, the rows' capacity, the zip's length, the widths' table), the transcript's word, the rows' buffer and the
point's block in use, the inputs it reads (heights, opcodes, widths) outside its writes, the transcript outside them
too, and `Out` the transcript's, off the stack. -/
structure RwH (env : EnvH) (top : Word) (Out : Word → Prop) (live : List Hole) (c : Rf) : Prop where
  h16 : top.toNat % 16 = 0
  room : env.stackLimit.toNat + 0x240 ≤ top.toNat
  hl0 : ∀ b ∈ live, b ∈ c.lv0
  hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
    ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
    (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat)
  hOf : ∀ y, Out y → ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat)
  hOt : ∀ y : Word, c.trp.toNat ≤ y.toNat → y.toNat < c.trp.toNat + GenF.Layouts.Transcript.byteSize → Out y
  rb0 : c.rb ∈ c.lv0
  rbl : c.rb ∉ live
  rba : c.rb.addr = c.rp.toNat
  rbs : 48 * c.T ≤ c.rb.size
  zT : c.Z.length ≤ c.T
  T64 : c.T < 2 ^ 64
  mT : c.M0.getMem (top + 18446744073709551488#64) = BitVec.ofNat 64 c.T
  mZ : c.M0.getMem (top + 18446744073709551416#64) = BitVec.ofNat 64 c.Z.length
  mn : c.M0.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 c.n
  nb : c.n ≤ 0x0555555555555555
  zn : ∀ j (h : j < c.Z.length), c.Z[j].2 ≤ c.n
  ptn : c.pt.length = c.n
  mP : c.M0.getMem (top + 18446744073709551072#64) = c.P
  bP0 : 0 < c.n → c.bP ∈ c.lv0
  bPa : 0 < c.n → c.bP.addr = c.P.toNat
  bPs : 16 * c.n ≤ c.bP.size
  pt0 : ∀ j, j < c.n → EAtH c.M0 (c.P + BitVec.ofNat 64 (16 * j)) (Model.limbs (c.pt.getD j 0))
  ptX : ∀ y : Word, c.P.toNat ≤ y.toNat → y.toNat < c.P.toNat + 16 * c.n → ¬ (Yw env top c c.lv0 0 y ∨ Out y)
  ptR : ∀ j (h : j < c.Z.length), ReadOk env (top + 18446744073709551040#64) c.P (16 * c.Z[j].2)
  hH : ∀ j (h : j < c.Z.length), c.M0.getMem (c.H + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 c.Z[j].2 ∧
    ¬ (Yw env top c c.lv0 0 (c.H + BitVec.ofNat 64 (8 * j)) ∨ Out (c.H + BitVec.ofNat 64 (8 * j))) ∧
    inWindow (c.H + BitVec.ofNat 64 (8 * j)) 8 = true ∧ (c.H + BitVec.ofNat 64 (8 * j)).toNat % 8 = 0
  hO : ∀ j (h : j < c.Z.length),
    c.M0.getMem (c.Tb + BitVec.ofNat 64 (80 * j + 72)) = BitVec.ofNat 64 c.Z[j].1.opcode ∧ c.Z[j].1.opcode ≤ 5 ∧
    ¬ (Yw env top c c.lv0 0 (c.Tb + BitVec.ofNat 64 (80 * j + 72)) ∨ Out (c.Tb + BitVec.ofNat 64 (80 * j + 72))) ∧
    inWindow (c.Tb + BitVec.ofNat 64 (80 * j + 72)) 8 = true ∧ (c.Tb + BitVec.ofNat 64 (80 * j + 72)).toNat % 8 = 0
  mTW : c.M0.getMem (top + 18446744073709551440#64) = c.TW
  hW : ∀ j (h : j < c.Z.length) (M : MachineState), env.Static M →
    M.getMem (c.TW + BitVec.ofNat 64 c.Z[j].1.opcode <<< 3) = BitVec.ofNat 64 c.Z[j].1.width ∧
    inWindow (c.TW + BitVec.ofNat 64 c.Z[j].1.opcode <<< 3) 8 = true ∧
    (c.TW + BitVec.ofNat 64 c.Z[j].1.opcode <<< 3).toNat % 8 = 0
  mtr : c.M0.getMem (top + 24#64) = c.trp
  trX : ¬ (Yw env top c c.lv0 0 (top + 24#64) ∨ Out (top + 24#64))
  trW : inWindow (top + 24#64) 8 = true
  hTY : ∀ x : Word, (c.trp.toNat ≤ x.toNat ∧ x.toNat < c.trp.toNat + GenF.Layouts.Transcript.byteSize) ∨
    ((proofAddr c.M0 c.trp).toNat / 8 * 8 ≤ x.toNat ∧
      x.toNat < (proofAddr c.M0 c.trp).toNat + GenF.Layouts.Proof.byteSize) ∨
    (∃ b ∈ c.bs, b.addr / 8 * 8 ≤ x.toNat ∧ x.toNat < b.addr + b.size) → ¬ Yw env top c c.lv0 0 x
  hTS : ∀ (M : MachineState) (lv : List Hole) (t : Model.TState), (∀ b ∈ c.lv0, b ∈ lv) →
    TranscriptAtH env M c.trp t c.bs → proofAddr M c.trp = proofAddr c.M0 c.trp →
    TranscSlotPre env lv c.bs (top + 18446744073709551040#64) c.trp (top + 18446744073709551448#64)
      GenF.Layouts.ResultVecE.byteSize t M

/-- **The cut `RW k`** (label 1101): the registers, `Mx` with the first `k` rows' blocks in use and the top
`rtau c k`, the entry memory kept outside the loop's writes and `Out`, the header's length `k`, the rows written,
the transcript `t` after them (`rowsK`). -/
def RW (env : EnvH) (Out : Word → Prop) (live : List Hole) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (c : Rf) (k : Nat) (r : Reg → Word) (M : MachineState) (lv : List Hole) (t : Model.TState)
    (rows : List (List E × List E)) (ebs : List (List Hole)) : Prop :=
  r .x2 = top + 18446744073709551040#64 ∧ r .x8 = BitVec.ofNat 64 k ∧ r .x21 = c.H + BitVec.ofNat 64 (8 * k) ∧
    r .x22 = c.A ∧ r .x23 = BitVec.ofNat 64 (48 * k) ∧ r .x24 = c.Tb + BitVec.ofNat 64 (80 * k + 72) ∧
    r .x26 = c.rp ∧ Mx env Out live lv (rtau c k) top ret regs m M ∧ (∀ b ∈ c.lv0, b ∈ lv) ∧
    (∀ y, ¬ (Yw env top c c.lv0 0 y ∨ Out y) → M.getMem y = c.M0.getMem y) ∧
    M.getMem (top + 18446744073709551504#64) = BitVec.ofNat 64 k ∧
    lv.Perm (ebs.flatten ++ c.lv0) ∧ (∀ b ∈ ebs.flatten, b ∉ c.lv0) ∧
    RowsOk M c.rp rows ebs ∧ rows.length = k ∧
    TranscriptAtH env M c.trp t c.bs ∧ proofAddr M c.trp = proofAddr c.M0 c.trp ∧
    rowsK c.pt c.Z c.t₁ k = some (rows, t)

/-- **A row's point prefix** `pt.take h` at `pw`, owning `pb`, its header not yet written. -/
def PfxOk (M : MachineState) (pw : Word) (h : Nat) (pt : List E) (pb : List Hole) : Prop :=
  BufH pw (16 * h) pb ∧ pw.toNat + 16 * h < 2 ^ 64 ∧
    ∀ j, j < h → EAtH M (pw + BitVec.ofNat 64 (16 * j)) (Model.limbs (pt.getD j 0))

/-- **Before `next_scalars`** (label 1132), at row `k` (`x = Z[k]`): `RW k`'s facts, the opcode in `a0`, the
height in `s2`, the prefix `pt.take h` at `s4` owning `pb` (new), its size `16 h` in `s3`. -/
def RP (env : EnvH) (Out : Word → Prop) (live : List Hole) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (c : Rf) (k : Nat) (x : Model.TableRust × Nat) (r : Reg → Word) (M : MachineState) (lv : List Hole)
    (t : Model.TState) (rows : List (List E × List E)) (ebs : List (List Hole)) (pw : Word) (pb : List Hole) : Prop :=
  r .x2 = top + 18446744073709551040#64 ∧ r .x8 = BitVec.ofNat 64 k ∧ r .x21 = c.H + BitVec.ofNat 64 (8 * k) ∧
    r .x22 = c.A ∧ r .x23 = BitVec.ofNat 64 (48 * k) ∧ r .x24 = c.Tb + BitVec.ofNat 64 (80 * k + 72) ∧
    r .x26 = c.rp ∧ r .x10 = BitVec.ofNat 64 x.1.opcode ∧ r .x18 = BitVec.ofNat 64 x.2 ∧ r .x20 = pw ∧
    Mx env Out live (pb ++ lv) (rtau c k + allocP (GenF.Layouts.E.byteSize * x.2)) top ret regs m M ∧
    (∀ b ∈ c.lv0, b ∈ lv) ∧ (∀ b ∈ pb, b ∉ lv) ∧
    (∀ y, ¬ (Yw env top c c.lv0 0 y ∨ Out y) → M.getMem y = c.M0.getMem y) ∧
    M.getMem (top + 18446744073709551504#64) = BitVec.ofNat 64 k ∧
    lv.Perm (ebs.flatten ++ c.lv0) ∧ (∀ b ∈ ebs.flatten, b ∉ c.lv0) ∧
    RowsOk M c.rp rows ebs ∧ rows.length = k ∧
    TranscriptAtH env M c.trp t c.bs ∧ proofAddr M c.trp = proofAddr c.M0 c.trp ∧
    rowsK c.pt c.Z c.t₁ k = some (rows, t) ∧ PfxOk M pw x.2 c.pt pb ∧ (r .x19).toNat = 16 * x.2

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **A frame slot the loop does not write** reads as at the loop's entry. -/
theorem frame_nX {Out : Word → Prop} {live : List Hole} {c : Rf} (hc : RwH env top Out live c)
    (hrb : env.alloc.bottom ≤ c.rb.addr ∧ c.rb.addr + c.rb.size ≤ env.alloc.top) {M : MachineState}
    (hW : WindowsH env top M)
    {y : Word} (h1 : top.toNat - 576 ≤ y.toNat) (h2 : y.toNat < top.toNat)
    (h3 : ¬ (top.toNat - 168 ≤ y.toNat ∧ y.toNat < top.toNat - 144)) (h4 : y.toNat ≠ top.toNat - 112) :
    ¬ (Yw env top c c.lv0 0 y ∨ Out y) := by
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  have hlay := env.layout
  have hr := hc.room
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  intro hh
  rcases hh with (h | h | h | ⟨-, h⟩) | h
  · rcases h with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
    · omega
    · exact h
    · omega
    · omega
  · exact h3 h
  · exact h4 h
  · omega
  · exact hc.hOf y h ⟨by omega, h2⟩

/-- **Labels 1101 to 1131**: from `RW k` (`k` below the zip's length) to `next_scalars`' call with `RP k`; the stop
`halt` without `Room` for the prefix. -/
theorem rw_pre (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_6.addr = 0xa0002008#64) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) {nM : Nat} (hMC : MemcpyGH env p L.memcpy.idx nM)
    (hroomM : env.stackLimit.toNat + 0x240 + nM ≤ top.toNat)
    {Out : Word → Prop} {live : List Hole} {regs : Reg → Word} {m : MachineState} {c : Rf}
    (hc : RwH env top Out live c) (hx2 : regs .x2 = top) (hA : c.A = L.d_ALLOCATOR_6.hi + L.d_ALLOCATOR_6.lo)
    {k : Nat} (hk : k < c.Z.length) {r : Reg → Word} {M : MachineState} {lv : List Hole} {t : Model.TState}
    {rows : List (List E × List E)} {ebs : List (List Hole)}
    (hR : RW env Out live top ret regs m c k r M lv t rows ebs)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ 0 < c.Z[k].2 ∧ ¬ Room env.alloc (rtau c k) (alignSize (16 * c.Z[k].2)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hnext : ∀ r' M' pw pb, RP env Out live top ret regs m c k c.Z[k] r' M' lv t rows ebs pw pb →
      At p i Q ret top rest 2264 r' M') :
    At p i Q ret top rest 2202 r M := by
  obtain ⟨r2, r8, r21, r22, r23, r24, r26, hMx, hl0, hK, h112, hperm, hen, hRo, hlen, hT, hpa, hrk⟩ := hR
  have hl : ∀ b ∈ live, b ∈ lv := fun b hb => hl0 b (hc.hl0 b hb)
  have hW := hMx.2.2.2.2.1
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  have hlay := env.layout
  have hr := hc.room
  have hrb := hMx.blk (hl0 _ hc.rb0)
  have hrbs := hc.rbs
  have hzT := hc.zT
  have hbPs := hc.bPs
  have hrba := hc.rba
  have hnk := hc.zn k hk
  obtain ⟨mh0, hHx, wh, ah⟩ := hc.hH k hk
  obtain ⟨mo0, hop, hOx, wo, ao⟩ := hc.hO k hk
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have t112 : (top + 18446744073709551112#64).toNat = top.toNat - 504 := toNat_neg rfl (by omega)
  have t072 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := toNat_neg rfl (by omega)
  have t504 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
  have mh : M.getMem (r .x21) = BitVec.ofNat 64 c.Z[k].2 := by rw [r21, hK _ hHx, mh0]
  have mn : M.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 c.n := by
    rw [hK _ (frame_nX hc ⟨hrb.1, hrb.2.1⟩ hW (by omega) (by omega) (by omega) (by omega)), hc.mn]
  have mP : M.getMem (top + 18446744073709551072#64) = c.P := by
    rw [hK _ (frame_nX hc ⟨hrb.1, hrb.2.1⟩ hW (by omega) (by omega) (by omega) (by omega)), hc.mP]
  have mo : M.getMem (r .x24) = BitVec.ofNat 64 c.Z[k].1.opcode := by rw [r24, hK _ hOx, mo0]
  -- a block in use is not written by a step, and lies off the stack
  have nStep : ∀ (lv' : List Hole) (b : Hole), b ∈ lv' → env.alloc.bottom ≤ b.addr →
      b.addr + b.size ≤ env.alloc.top → ∀ y : Word, b.Mem y.toNat →
      ¬ StepW env lv' (top + 18446744073709551040#64) y := fun lv' b hb hb1 hb2 y hy => by
    simp only [Hole.Mem, Hole.stop] at hy
    rintro (⟨h1, -⟩ | h | ⟨h1, h2⟩ | ⟨-, -, hp⟩)
    · omega
    · exact h
    · rcases f2 with f2 | f2 <;> omega
    · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
  refine rw_alloc hp hL hae hDA hF hH hc.room hc.h16 hMx hx2 hl r2 (r22.trans hA) mh mn hnk hc.nb (r21 ▸ wh)
    (r21 ▸ ah) hstop ?_ ?_
  · -- a zero height
    intro hc0 r' e2 e8 e9 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27
    refine rw_h0 hp hL hc.room hc.h16 hW e2 (by rw [e24]; exact mo) hop (by rw [e24, r24]; exact wo)
      (by rw [e24, r24]; exact ao) fun r'' f2 f10 f20 f8 f9 f18 f19 f21 f22 f23 f24 f25 f26 f27 => ?_
    refine hnext r'' M 8#64 [] ⟨f2, f8.trans (e8.trans r8), f21.trans (e21.trans r21), f22.trans (e22.trans r22),
      f23.trans (e23.trans r23), f24.trans (e24.trans r24), f26.trans (e26.trans r26), f10,
      f18.trans (e18.trans (by rw [hc0])), f20, ?_, hl0, fun _ h => absurd h List.not_mem_nil, hK, h112, hperm,
      hen, hRo, hlen, hT, hpa, hrk, ⟨by rw [hc0]; exact BufH.nil _, by rw [hc0]; decide, fun j hj => by omega⟩,
      by rw [f19, e19, hc0]; rfl⟩
    simpa [hc0, allocP] using hMx
  · -- the prefix's block, then `memcpy`
    intro fp r' M' hpos e2 e8 e9 e18 e19 e20 e10 e11 e12 e21 e22 e23 e24 e25 e26 e27 fa fb ft hMx' hfr
    set hh := c.Z[k].2 with hhh
    set fH : Hole := ⟨fp.toNat, alignSize (16 * hh)⟩ with hfH
    have hn0 : 0 < c.n := by omega
    have hbP := hMx.blk (hl0 _ (hc.bP0 hn0))
    have hbPa := hc.bPa hn0
    have hal := le_alignSize (16 * hh)
    obtain ⟨⟨g', hA', -⟩, -⟩ := id hMx'
    have hnd := hMx'.nodup
    have hfbl : fH ∉ lv := (List.nodup_cons.1 hnd).1
    have hdj : ∀ b ∈ lv, Disj fH b := fun b hb =>
      Layout.live_disj hA' (List.mem_cons_self ..) (List.mem_cons_of_mem _ hb) fun e => hfbl (e ▸ hb)
    have h16c : (BitVec.ofNat 64 hh <<< 4).toNat = 16 * hh := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    -- the loop's writes cover the allocation's and the copy's
    have hnS : ∀ y : Word, ¬ Yw env top c c.lv0 0 y →
        ¬ StackW env (top + 18446744073709551040#64)
          (fun a => fp.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < fp.toNat + 16 * hh) y := fun y hy => by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hy (.inl (.inl ⟨h1, h2⟩))
      · exact hy (.inl (StepW.of_new (b := fH) fb ft (fun b hb => hdj b (hl0 b hb))
          (by simp only [hfH, Hole.Mem, Hole.stop]; omega)))
    have hnA : ∀ y : Word, ¬ Yw env top c c.lv0 0 y → M'.getMem y = M.getMem y := fun y hy =>
      hfr y fun h => hy (by
        rcases h with h | h
        · exact .inl (stepW_lv h hl0)
        · exact .inr (.inl h))
    have hfx : (fp.toNat + 16 * hh) / 8 * 8 = fp.toNat + 16 * hh := by omega
    have hfd : fp.toNat / 8 * 8 = fp.toNat := by omega
    have nY24 : ¬ Yw env top c c.lv0 0 (r .x24) := by rw [r24]; exact fun h => hOx (.inl h)
    refine rw_cp hp hL hMC hroomM hc.h16 hMx'.2.2.2.2.1 hMx'.2.2.2.1 e2 ?_ ?_ ?_ (by rw [e24, hnA _ nY24, mo])
      hop (by rw [e24, r24]; exact wo) (by rw [e24, r24]; exact ao) (by rw [e10, e12, h16c, e24]; exact hnS _ nY24)
      fun r'' M'' f2 f10 f8 f9 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 hby hrest hfw hst hcode => ?_
    · rw [e11, mP, e12, h16c]; exact hc.ptR k hk
    · rw [e10, e12, h16c]; exact .inr (.inr ⟨by omega, by omega⟩)
    · rw [e10, e11, e12, h16c, mP]
      have hd := hdj _ (hl0 _ (hc.bP0 hn0))
      simp only [hfH, Disj, Hole.stop] at hd
      omega
    rw [e10, e11, e12, h16c, mP] at hby
    rw [e10, e12, h16c] at hfw
    obtain ⟨⟨g0, hA0, -⟩, -⟩ := id hMx
    have hYS : ∀ y : Word, ¬ Yw env top c lv k y → ¬ StackW env (top + 18446744073709551040#64)
        (fun a => fp.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < fp.toNat + 16 * hh) y := fun y hy => by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hy (.inl (.inl ⟨h1, h2⟩))
      · exact hy (.inl (StepW.of_new (b := fH) fb ft hdj (by simp only [hfH, Hole.Mem, Hole.stop]; omega)))
    have hKL : ∀ y : Word, ¬ Yw env top c lv k y → M''.getMem y = M.getMem y := fun y hy =>
      (hfw y (hYS y hy)).trans (hfr y fun h => hy (by
        rcases h with h | h
        · exact .inl h
        · exact .inr (.inl h)))
    have hKK : ∀ y : Word, ¬ Yw env top c c.lv0 0 y → M''.getMem y = M.getMem y := fun y hy =>
      hKL y fun h => hy (h.mono hl0 (Nat.zero_le _))
    have hfW : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat →
        ¬ (top.toNat - 168 ≤ y.toNat ∧ y.toNat < top.toNat - 144) → M''.getMem y = M.getMem y := fun y h1 h2 h3 =>
      (hfw y (by rintro (⟨-, h⟩ | ⟨-, h⟩) <;> omega)).trans
        (hfr y (by rintro ((⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩) | h) <;> omega))
    -- a block in use other than the rows' buffer is off the loop's writes
    have nYb : ∀ b ∈ lv, b ≠ c.rb → ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size →
        ¬ Yw env top c lv k x := fun b hb hne x h1 h2 => by
      have hbb := hMx.blk hb
      have hd := Layout.live_disj hA0 hb (hl0 _ hc.rb0) hne
      simp only [Disj, Hole.stop] at hd
      rintro (h | h | h | ⟨h3, h4⟩)
      · exact nStep lv b hb hbb.1 hbb.2.1 x (by simp only [Hole.Mem, Hole.stop]; omega) h
      · omega
      · omega
      · omega
    have hap : allocP (GenF.Layouts.E.byteSize * hh) = alignSize (16 * hh) := by
      unfold allocP
      split
      · simp only [GenF.Layouts.E.byteSize] at *; omega
      · rfl
    have hsl := env.stackLimit.isLt
    have hadd : ∀ (a : Word) (x y z : Nat), a + BitVec.ofNat 64 x + BitVec.ofNat 64 y + BitVec.ofNat 64 z =
        a + BitVec.ofNat 64 (x + y + z) := fun a x y z => by simp only [BitVec.add_assoc, BitVec.ofNat_add]
    have hel : ∀ o, o < 16 → o % 8 = 0 → ∀ j, j < hh →
        M''.getMem (fp + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) =
          c.M0.getMem (c.P + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) := fun o ho ho8 j hj => by
      have hPa : c.P.toNat % 8 = 0 := by rw [← hbPa]; exact hbP.2.2
      have ep : (c.P + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o).toNat = c.P.toNat + 16 * j + o := by
        rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
      have ef : (fp + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o).toNat = fp.toNat + 16 * j + o := by
        rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
      rw [Proof.Transcript.getMem_of_bytes (m' := M'') (m := M') (by rw [ef]; omega) (by rw [ep]; omega)
        fun kk hkk => by rw [hadd, hadd]; exact hby _ (by omega)]
      rw [hnA _ fun h => hc.ptX _ (by rw [ep]; omega) (by rw [ep]; omega) (.inl h),
        hK _ (hc.ptX _ (by rw [ep]; omega) (by rw [ep]; omega))]
    refine hnext r'' M'' fp [fH] ⟨f2, f8.trans (e8.trans r8), f21.trans (e21.trans r21), f22.trans (e22.trans r22),
      f23.trans (e23.trans r23), f24.trans (e24.trans r24), f26.trans (e26.trans r26), f10, f18.trans e18,
      f20.trans e20, ?_, hl0, fun b hb => by rw [List.mem_singleton.1 hb]; exact hfbl,
      fun y hy => (hKK y fun h => hy (.inl h)).trans (hK y hy), ?_, hperm, hen, ?_, hlen, ?_, ?_, hrk, ?_,
      by rw [f19, e19, h16c]⟩
    · rw [hap]
      refine hMx'.write (W := StackW env (top + 18446744073709551040#64)
        (fun a => fp.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < fp.toNat + 16 * hh)) hx2 (by omega)
        (fun b hb => List.mem_cons_of_mem _ (hl b hb)) hc.hOs ?_ hfw hst hcode
      rintro y (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact .inl ⟨h1, by omega⟩
      · exact .inr (.inr ⟨fH, List.mem_cons_self .., fun h => hfbl (hl _ h),
          by simp only [hfH, Hole.Mem, Hole.stop]; omega⟩)
    · rw [hfW _ (by omega) (by omega) (by omega)]; exact h112
    · have hrp : c.rp.toNat + 48 * rows.length < 2 ^ 64 := by omega
      refine hRo.keep hKL hrp (fun x h1 h2 => ?_) fun b hb x h1 h2 => ?_
      · rintro (h | h | h | ⟨h3, h4⟩)
        · exact nStep lv c.rb (hl0 _ hc.rb0) hrb.1 hrb.2.1 x (by simp only [Hole.Mem, Hole.stop]; omega) h
        · omega
        · omega
        · omega
      · have hbl : b ∈ lv := hperm.mem_iff.2 (List.mem_append_left _ hb)
        exact nYb b hbl (fun e => hen b hb (e ▸ hc.rb0)) x h1 h2
    · refine hT.keep hKK (fun x h1 h2 => hc.hTY x (.inl ⟨h1, h2⟩)) (fun x h1 h2 => ?_)
        fun b hb x h1 h2 => hc.hTY x (.inr (.inr ⟨b, hb, h1, h2⟩))
      rw [hpa] at h1 h2; exact hc.hTY x (.inr (.inl ⟨h1, h2⟩))
    · have hn := hT.nowrap
      unfold proofAddr at hpa ⊢
      have e : (c.trp + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat = c.trp.toNat + 328 :=
        toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Transcript.proof] at hn ⊢; omega)
      rw [hKK _ (hc.hTY _ (.inl ⟨by rw [e]; omega, by rw [e]; simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)),
        hpa]
    · refine ⟨.inr ⟨by omega, fH, rfl, rfl, rfl⟩, by omega, fun j hj => ?_⟩
      have hjn : j < c.n := by omega
      obtain ⟨p0, p1⟩ := hc.pt0 j hjn
      refine ⟨?_, ?_⟩
      · have := hel 0 (by omega) rfl j hj
        simp only [GenF.Layouts.E.c0] at p0 ⊢
        rw [this, p0]
      · have := hel 8 (by omega) rfl j hj
        simp only [GenF.Layouts.E.c1] at p1 ⊢
        rw [this, p1]

end Rv64mc.ProofF.Bus.TableSumcheck
