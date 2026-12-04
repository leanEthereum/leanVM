/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.MidTerm

  **`table_sumcheck` from the weights to the epilogue** (labels 1063 to 1520, `campaign/faithful/maps/
  table_sumcheck.md`): `mid_join`'s two exits to label 1167, with no row (`min T h = 0`) or after the rows loop,
  each run through `tm_join`, with the frame's words, the weights and the transcript carried from the memory `M5` at
  label 1063 across `rw_head` (`HJ`) and the rows loop (`RW`); after the rows, `TmK`'s exits by `tmk_rw`.

  ## Main results

  * `wt_keep`, `hj_fr`, `hj_kT`, `rw_fr`, `rw_zero`, `ns_join`, `mid_term`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TermJoin
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.MidJoin
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.NsPost
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmkAll

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.ProofF.Shared.Contracts (DotC ClmulC ESliceH)
open Rv64mc.Spec.Transcript (Apart)
open Rv64mc.ProofF.Layout.TableConstraints (ConstraintsC)
open Rv64mc.ProofF.Layout.FormEval (FormEvalC)
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {top : Word}

/-- **The weights kept** where their bytes are. -/
theorem wt_keep {M M' : MachineState} {wp : Word} {ws : List E} (h : WtAt M wp ws)
    (hk : ∀ y : Word, wp.toNat ≤ y.toNat → y.toNat < wp.toNat + 16 * ws.length → M'.getMem y = M.getMem y)
    (hb : wp.toNat + 16 * ws.length < 2 ^ 64) : WtAt M' wp ws := by
  intro j hj
  obtain ⟨w0, w1⟩ := h j hj
  have t0 : (wp + BitVec.ofNat 64 (16 * j)).toNat = wp.toNat + 16 * j := toNat_off (by omega)
  have t8 : (wp + BitVec.ofNat 64 (16 * j) + 8#64).toNat = wp.toNat + 16 * j + 8 := by
    rw [BitVec.toNat_add, t0]; simp only [BitVec.toNat_ofNat]; omega
  exact ⟨(hk _ (by omega) (by omega)).trans w0, (hk _ (by omega) (by omega)).trans w1⟩

section HJ

variable {Out : Word → Prop} {live lv : List Hole} {τ : Nat} {ret : Word} {regs : Reg → Word}
  {m M M' : MachineState} {T h : Nat} {rp : Word}

/-- **`rw_head` keeps the frame below `0x178`** and every block in use. -/
theorem hj_fr (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) {Mw : MachineState} (hW : WindowsH env top Mw)
    (hJ : HJ env Out live lv τ top ret regs m M T h rp M') :
    (∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 200 → M'.getMem y = M.getMem y) ∧
      ∀ b ∈ lv, env.alloc.bottom ≤ b.addr → b.addr + b.size ≤ env.alloc.top → ∀ y : Word, b.Mem y.toNat →
        M'.getMem y = M.getMem y := by
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, hk⟩ := hJ
  refine ⟨fun y h1 h2 => hk y ?_, fun b hb hb1 hb2 y hm => hk y ?_⟩
  · rintro ((⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩) | ⟨h3, -⟩)
    · omega
    · exact h
    · omega
    · omega
    · omega
  · simp only [Hole.Mem, Hole.stop] at hm
    rintro ((⟨h0, h⟩ | h | ⟨h3, h4⟩ | ⟨-, -, hp⟩) | ⟨h3, -⟩)
    · omega
    · exact h
    · omega
    · exact hp ⟨b, hb, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
    · omega

/-- **`rw_head` keeps what a callee entered at `top` keeps.** -/
theorem hj_kT (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (hl : ∀ b ∈ live, b ∈ lv)
    (hJ : HJ env Out live lv τ top ret regs m M T h rp M') :
    ∀ y, ¬ MayWriteH env.stackLimit env.alloc live [] top (fun _ => False) y → M'.getMem y = M.getMem y := by
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, hk⟩ := hJ
  intro y hy
  refine hk y ?_
  rintro (h | ⟨h1, h2⟩)
  · rcases stepW_lv h hl with ⟨h1, h2⟩ | h | h | h
    · exact hy (.inl ⟨h1, by omega⟩)
    · exact h.elim
    · exact hy (.inr (.inr (.inl h)))
    · exact hy (.inr (.inr (.inr h)))
  · exact hy (.inl ⟨by omega, by omega⟩)

end HJ

/-- **The rows loop keeps the frame** outside its spills and the header's length, and every block in use at its
entry but the rows' buffer, off `Out`. -/
theorem rw_fr (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) {M M0 : MachineState} (hW : WindowsH env top M0)
    {c : Rf} {Out : Word → Prop} (hOf : ∀ y, Out y → ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat))
    (hk : ∀ y, ¬ (Yw env top c c.lv0 0 y ∨ Out y) → M.getMem y = M0.getMem y)
    (hrb : env.alloc.bottom ≤ c.rb.addr ∧ c.rb.addr + c.rb.size ≤ env.alloc.top)
    (hblk : ∀ b ∈ c.lv0, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top) :
    (∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat →
      ¬ (top.toNat - 168 ≤ y.toNat ∧ y.toNat < top.toNat - 144) → y.toNat ≠ top.toNat - 112 →
      M.getMem y = M0.getMem y) ∧
    ∀ b ∈ c.lv0, Disj b c.rb → ∀ y : Word, b.Mem y.toNat → ¬ Out y → M.getMem y = M0.getMem y := by
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  refine ⟨fun y h1 h2 h3 h4 => hk y ?_, fun b hb hd y hm hO => hk y ?_⟩
  · rintro (((⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩) | h | h | ⟨h5, h6⟩) | h)
    · omega
    · exact h
    · omega
    · omega
    · exact h3 h
    · exact h4 h
    · omega
    · exact hOf y h ⟨by omega, by omega⟩
  have := hblk b hb
  · simp only [Disj, Hole.Mem, Hole.stop] at hm hd
    rintro (((⟨h0, h⟩ | h | ⟨h3, h4⟩ | ⟨-, -, hp⟩) | h | h | ⟨h5, h6⟩) | h)
    · omega
    · exact h
    · omega
    · exact hp ⟨b, hb, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
    · omega
    · omega
    · omega
    · exact hO h

/-- **`RW 0` at the rows loop's entry**, for registers chosen to match: the memory `M0` itself, no row, the
transcript at the sumcheck's exit. -/
theorem rw_zero {Out : Word → Prop} {live : List Hole} {ret : Word} {regs : Reg → Word} {m : MachineState}
    {tables : List Model.TableRust} {heights : List Nat} {rp pp TW A : Word} {pt : List E}
    {t₁ : Model.TState} {bs lv0 : List Hole} {τ0 : Nat} {M0 : MachineState} {k : Nat} (hk : k = 0)
    (hM : Mx env Out live lv0 τ0 top ret regs m M0) (h112 : M0.getMem (top + 18446744073709551504#64) = 0#64)
    (hT : TranscriptAtH env M0 (trAddr regs m) t₁ bs) :
    ∃ r, RW env Out live top ret regs m (rf0 regs m tables heights rp pp TW A pt t₁ bs lv0 τ0 M0) k r M0 lv0 t₁
      [] [] := by
  subst hk
  have e : rtau (rf0 regs m tables heights rp pp TW A pt t₁ bs lv0 τ0 M0) 0 = τ0 := by simp [rtau, rf0]
  refine ⟨fun x => match x with
      | .x2 => top + 18446744073709551040#64
      | .x8 => BitVec.ofNat 64 0
      | .x21 => regs .x13 + BitVec.ofNat 64 (8 * 0)
      | .x22 => A
      | .x23 => BitVec.ofNat 64 (48 * 0)
      | .x24 => regs .x11 + BitVec.ofNat 64 (80 * 0 + 72)
      | .x26 => rp
      | _ => 0#64,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, e ▸ hM, fun _ h => h, fun _ _ => rfl, h112, List.Perm.refl _, by simp,
    ⟨rfl, fun _ h => absurd h (by simp)⟩, rfl, hT, rfl, rowsK_zero ..⟩

section Ns

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- **`next_scalars`' `Err` at row `k` to the return** (labels 1378 to 1535): `ns_tail` at `RE k`'s memory `M`,
for the loop's data `c` entered with the rows' buffer `⟨rp, alignSize (48 T)⟩` and the weights' block over `lv3`;
the frame's words read at `M5` and carried by `hj_fr` and `rw_fr`, the drop's facts for the `k` rows written, the
tail's blocks with the prefix's block in flight; at label 1520 `ns_post`, the blocks left in use by `ns_mem`. -/
theorem ns_join (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA6 : L.d_ALLOCATOR_6.addr = 0xa0002008#64) (hDA11 : L.d_ALLOCATOR_11.addr = 0xa0002008#64)
    (hDA12 : L.d_ALLOCATOR_12.addr = 0xa0002008#64) (hDA13 : L.d_ALLOCATOR_13.addr = 0xa0002008#64)
    (hDA14 : L.d_ALLOCATOR_14.addr = 0xa0002008#64) (hDA8b : L.d_c48_17b0761f_at8_2.addr = 0xa0002010#64)
    {nDe : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nDe)
    (hroomDe : env.stackLimit.toNat + 0x240 + nDe ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {live : List Hole} {regs : Reg → Word} {m : MachineState} (hx2 : regs .x2 = top) {bs : List Hole}
    {t : Model.TState}
    (hpre : TranscSlotPre env live bs top (trAddr regs m) (regs .x10) GenF.Layouts.ResultTableEvaluations.byteSize t
      m)
    (hOf : ∀ y, TrOut regs m y → ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat))
    {T h : Nat} (hT58 : T < 2 ^ 58) {wp pp : Word} {n τ : Nat} {lv3 : List Hole} (hl3 : ∀ b ∈ live, b ∈ lv3)
    (hn60 : n ≤ 0x0555555555555555)
    (hpp : 0 < n → (⟨pp.toNat, alignSize (16 * n)⟩ : Hole) ∈ lv3 ∧ (⟨pp.toNat, alignSize (16 * n)⟩ : Hole) ∉ live)
    {M5 : MachineState}
    (w536 : M5.getMem (top + 18446744073709551080#64) = regs .x10)
    (w528 : M5.getMem (top + 18446744073709551088#64) = BitVec.ofNat 64 (16 * T))
    (w520 : M5.getMem (top + 18446744073709551096#64) = wp)
    (w552 : M5.getMem (top + 18446744073709551064#64) = BitVec.ofNat 64 n)
    (w544 : M5.getMem (top + 18446744073709551072#64) = pp)
    {rp : Word} {M0 : MachineState}
    (hJ : HJ env (TrOut regs m) live (⟨wp.toNat, alignSize (16 * T)⟩ :: lv3) τ top ret regs m M5 T h rp M0)
    {c : Rf} (hc0 : c.lv0 = ⟨rp.toNat, alignSize (48 * T)⟩ :: ⟨wp.toNat, alignSize (16 * T)⟩ :: lv3)
    (hcb : c.rb = ⟨rp.toNat, alignSize (48 * T)⟩) (hcM : c.M0 = M0) (hcr : c.rp = rp)
    (hcA : c.A = L.d_ALLOCATOR_6.hi + L.d_ALLOCATOR_6.lo)
    {k : Nat} {x : Model.TableRust × Nat} {r : Reg → Word} {M : MachineState} {lv' lv : List Hole}
    {t' : Model.TState} {rows : List (List E × List E)} {ebs : List (List Hole)} {pw : Word} {pb : List Hole}
    (hRE : RE env (TrOut regs m) live top ret regs m c k x r M lv' lv t' rows ebs pw pb)
    {τ0 D : Nat} {tables : List Model.TableRust} {heights : List Nat} {busForms : List (List Form)}
    {cps fps eqp : List E} {target : E}
    (hkp : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ0 D
      (TableSumcheckPost env tables heights busForms cps fps eqp target t bs live [] τ0 regs m r' m') m')
      (HeapW env live [] TableSumcheckOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hlnd : live.Nodup) {ch : List E} {cE : E} {t₁ : Model.TState}
    (hrun : (Model.TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, cE), t₁))
    (hcZ : c.Z = tables.zip heights) (hcp : c.pt = ch.reverse) (hct : c.t₁ = t₁) (hTt : tables.length = T)
    (hT0 : 0 < T) (hkZ : k < (tables.zip heights).length) (hx : x = (tables.zip heights)[k])
    (hlv3 : ∀ b ∈ lv3, b ∈ live ∨ 0 < n ∧ b = ⟨pp.toNat, alignSize (16 * n)⟩)
    (w512 : M5.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 T) :
    At p i Q ret top rest 2756 r M := by
  obtain ⟨r2, r8, -, r22, -, -, -, r18, r20, hMx, hperm', hl0, hpbn, hkr, -, hperm, hnl, hR, hrl, hrk, hBuf, -, htg,
    hns, hnf, h19, h25, -⟩ := hRE
  have hkT : k ≤ T := by simp only [List.length_zip] at hkZ; omega
  have hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat := by omega
  have hW := hMx.2.2.2.2.1
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  obtain ⟨i1, -⟩ := imgFacts hae
  obtain ⟨-, j1, j2, j128, j120, -, -, hM0, -⟩ := id hJ
  obtain ⟨⟨g0, hA0, -⟩, -⟩ := id hM0
  have hnd3 := hM0.nodup
  have hjf := hj_fr hroom hW hJ
  rw [hcM] at hkr
  rw [hcr] at hR
  have hle48 := le_alignSize (48 * T)
  have hrf := rw_fr hroom hM0.2.2.2.2.1 hOf hkr (by rw [hcb]; exact ⟨j1, j2⟩)
    (fun b hb => (hM0.blk (by rw [hc0] at hb; exact hb)).imp_right And.left)
  have kp : ∀ {cc : Word} {kk : Nat}, cc.toNat + kk = 2 ^ 64 → 200 < kk → kk ≤ 576 →
      M.getMem (top + cc) = M5.getMem (top + cc) := fun hc h1 h2 => by
    have t := toNat_neg (t := top) hc (by omega)
    exact (hrf.1 _ (by omega) (by omega) (by omega) (by omega)).trans (hjf.1 _ (by omega) (by omega))
  have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have t120 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := toNat_neg rfl (by omega)
  have f128 := (hrf.1 _ (by omega) (by omega) (by omega) (by omega)).trans j128
  have f120 := (hrf.1 _ (by omega) (by omega) (by omega) (by omega)).trans j120
  have f536 := (kp (cc := 18446744073709551080#64) (kk := 536) rfl (by omega) (by omega)).trans w536
  have f528 := (kp (cc := 18446744073709551088#64) (kk := 528) rfl (by omega) (by omega)).trans w528
  have f520 := (kp (cc := 18446744073709551096#64) (kk := 520) rfl (by omega) (by omega)).trans w520
  have f552 := (kp (cc := 18446744073709551064#64) (kk := 552) rfl (by omega) (by omega)).trans w552
  have f544 := (kp (cc := 18446744073709551072#64) (kk := 544) rfl (by omega) (by omega)).trans w544
  -- the blocks
  have hli : ∀ b ∈ c.lv0, b ∈ lv := hl0
  rw [hc0] at hli hnl
  have hlv : ∀ b ∈ lv, b ∈ lv' := fun b hb => hperm'.symm.subset (List.mem_append_right _ hb)
  have hl : ∀ b ∈ live, b ∈ lv := fun b hb => hli b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hl3 b hb)))
  have hblk : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0 :=
    fun b hb => hMx.blk (hlv b (hl b hb))
  have hOut := out_safe hpre rfl rfl
  have hOs : ∀ y, TableSumcheckOut regs m y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat) := by
    intro y hy
    rcases hOut y hy with h | ⟨b, hb, hm⟩
    · exact ⟨by omega, by omega, .inl (by omega)⟩
    · have := hblk b hb
      have hm' := hm
      simp only [Hole.Mem, Hole.stop] at hm'
      exact ⟨by omega, by omega, .inr ⟨b, hb, hm⟩⟩
  have hS := tslot_mk hW hroom hpre
  have h22 : (r .x22).toNat = env.alloc.heap := by
    rw [r22, hcA, hL.d_ALLOCATOR_6.trans hDA6, i1]; rfl
  set pB : Hole := ⟨(r .x20).toNat, alignSize (r .x19).toNat⟩ with hpB
  have hpb : r .x18 ≠ 0#64 → pB ∈ pb := fun h0 => by
    rcases hBuf with ⟨h1, -⟩ | ⟨-, b, rfl, ha, hs⟩
    · exact absurd (show r .x18 = 0#64 by rw [r18, show x.2 = 0 by omega]) h0
    · rw [hpB, r20, h19, ← ha, ← hs]; exact List.mem_singleton.2 rfl
  have hrbn : (⟨rp.toNat, alignSize (48 * T)⟩ : Hole) ∉ live :=
    fun h' => (List.nodup_cons.1 hnd3).1 (List.mem_cons_of_mem _ (hl3 _ h'))
  have hdj : ∀ b ∈ live, Disj b c.rb := fun b hb => by
    rw [hcb]
    exact Layout.live_disj hA0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hl3 b hb)))
      (List.mem_cons_self ..) fun e => hrbn (e ▸ hb)
  have e456 : top + 18446744073709551448#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0 =
      top + 18446744073709551456#64 := by
    simp only [GenF.Layouts.ResultVecE.Err.f0]; bv_omega
  have hst : M.getMem (top + 18446744073709551456#64) =
      BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag := by rw [← e456]; exact htg
  have hpb1 : ∀ b ∈ pb, r .x18 ≠ 0#64 ∧ b = pB := fun b hb => by
    rcases hBuf with ⟨-, rfl⟩ | ⟨h0, b', rfl, ha, hs⟩
    · exact absurd hb List.not_mem_nil
    · rw [List.mem_singleton] at hb
      subst hb
      refine ⟨fun e => ?_, by rw [hpB, r20, h19, ← ha, ← hs]⟩
      have h19' := (r .x19).isLt
      rw [r18] at e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      omega
  have hwbn : (⟨wp.toNat, alignSize (16 * T)⟩ : Hole) ∉ live :=
    fun h' => (List.nodup_cons.1 (List.nodup_cons.1 hnd3).2).1 (hl3 _ h')
  have f512 := (kp (cc := 18446744073709551104#64) (kk := 512) rfl (by omega) (by omega)).trans w512
  have hndi : lv.Nodup := (List.nodup_append.1 (hperm'.nodup_iff.1 hMx.nodup)).2.1
  obtain ⟨eD, hov, ha8, ha32, hw, hDd, hDl, hrw, hsr, hro⟩ := drop_facts hW hroom hR (rb := c.rb)
    (by rw [hcb]) (by rw [hcb]; simp only; omega) (by rw [hcb]; exact hM0.blk (List.mem_cons_self ..)) hndi hperm
    (by rw [hc0]; exact hnl) (by rw [hc0]; exact fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hl3 b hb)))
    (by rw [hc0, hcb]; exact List.mem_cons_self ..) hdj hOut hS.o0 hS.o8
  rw [hrl] at eD hov hw hrw hsr hro
  have hB := tailB_mk (M := M) (top := top) (live := live) (lv := lv') (D := blkL (r .x18) pB ++ ebs.flatten) hT58
    hn60 hnd3 (fun b hb => hlv b (hli b hb)) (fun b hb => ?_) hl3 hpp f128 f520 f552 f544
  · refine ns_tail hp hL hae hDA11 hDA12 hDA13 hDA14 hDA8b hDe hroomDe h16 (hMx.mono fun _ h => .inr h) hx2
      (fun b hb => hlv b (hl b hb)) hOs f536 hS r2 h22
      (fun h0 => ⟨hperm'.symm.subset (List.mem_append_left _ (hpb h0)), fun h' => hpbn _ (hpb h0) (hl _ h')⟩)
      f120 f528 r8 (by omega) hov ha8 ha32 hw (by rw [eD]; exact hDd) (fun b hb => ?_) (fun kk hkk y hy => ?_)
      (fun kk hkk y hy => ⟨(hsr kk hkk y hy).1, (hsr kk hkk y hy).2, fun e => hro kk hkk y hy (e ▸ hS.o16)⟩)
      (by rw [eD]; exact hB) fun r' M' e2 hM' s0 s8 _ => ns_post hp hL hroom h16 hx2 hkp hrun hkZ
        (by rw [← hcZ, ← hcp, ← hct]; exact hrk) (by rw [← hx]; exact hns) (by rw [← hx]; exact hnf) e2 hM' hlnd
        (fun b => by
          rw [eD]
          exact ns_mem hT0 hT58 hn60 hMx.nodup hperm' hpbn hpb1 hpb (hc0 ▸ hperm) (fun b hb => (hDl b hb).2) hl3
            hlv3 (fun h0 => (hpp h0).2) hrbn hwbn f128 f512 f520 f552 f544 b)
        s0 (s8.trans (h25.trans hst))
    · rw [eD] at hb
      obtain ⟨h1, h2⟩ := hDl b hb
      exact ⟨hlv b h1, h2, fun h0 e => hpbn _ (hpb h0) (by rw [hpB, ← e]; exact h1)⟩
    · obtain ⟨c', hc', hcD, hm⟩ := hrw kk hkk y hy
      exact ⟨c', hlv c' hc', by rw [eD]; exact hcD, fun h0 e => hpbn _ (hpb h0) (by rw [hpB, ← e]; exact hc'), hm⟩
  · rcases List.mem_append.1 hb with hb | hb
    · unfold blkL at hb
      split at hb
      · exact absurd hb List.not_mem_nil
      · rw [List.mem_singleton.1 hb]
        exact fun h' => hpbn _ (hpb ‹_›) (hli _ h')
    · exact hnl b hb

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.ns_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ns_join

end Ns

section Mid

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- **From `ok_mid`'s continuation to the epilogue**: `mid_join`, its exits to label 1167 with no row or after the
rows loop each run through `tm_join`, and its exit at label 1378 through `ns_join` to the return (`hkp`), with the
frame's words read at `M5` from `M3`, `M1` and the entry, carried to the exit by `hj_fr` and `rw_fr`, and the weights
`ws` at `M5` likewise. After the rows, the terminal's exits are `tmk_rw`'s (from `HJ` and `RW`, the weights the
Model's, the claim `cE`'s limbs and the budget `hbudT`) and its stops `hKd`'s (`TmS`); with no row likewise,
from `RW 0` (`rw_zero`) and `hKz`. -/
theorem mid_term (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA5 : L.d_ALLOCATOR_5.addr = 0xa0002008#64) (hDA6 : L.d_ALLOCATOR_6.addr = 0xa0002008#64)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx) {nM nN : Nat}
    (hMC : MemcpyGH env p L.memcpy.idx nM) (hNS : NextScalarsC env p L.nextScalars.idx nN)
    (hroomM : env.stackLimit.toNat + 0x240 + nM ≤ top.toNat) (hroomN : env.stackLimit.toNat + 0x240 + nN ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {live : List Hole} {regs : Reg → Word} {m : MachineState}
    (hx2 : regs .x2 = top)
    (hOs : ∀ y, TrOut regs m y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat))
    (hOf : ∀ y, TrOut regs m y → ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat))
    {tables : List Model.TableRust} {heights : List Nat} {t : Model.TState} {bs : List Hole}
    (hpre : TranscSlotPre env live bs top (trAddr regs m) (regs .x10) GenF.Layouts.ResultTableEvaluations.byteSize t
      m)
    (hT : tables.length < 2 ^ 58)
    (hU : UsizeSliceH env top (regs .x13) (regs .x14) heights m)
    (hKh : KeptH env live [] top (regs .x13) (usizeBytes * heights.length))
    (hAh : heights = [] ∨ Apart (regs .x13) (usizeBytes * heights.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hKt : tables = [] ∨ (regs .x11).toNat % 8 = 0 ∧
      KeptH env live [] top (regs .x11) (GenF.Layouts.Table.byteSize * tables.length))
    (hRt : tables = [] ∨ ReadAtH live top (regs .x11) (GenF.Layouts.Table.byteSize * tables.length))
    (hop : ∀ k (h : k < tables.length), tables[k].opcode < 6 ∧
      m.getMem (regs .x11 + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * k + GenF.Layouts.Table.opcode)) =
        BitVec.ofNat 64 tables[k].opcode)
    (hAt : tables = [] ∨ Apart (regs .x11) (GenF.Layouts.Table.byteSize * tables.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hTr : (regs .x11).toNat + GenF.Layouts.Table.byteSize * tables.length < 2 ^ 64)
    (h32 : top.toNat + 32 ≤ 0xc0000000) (hAs : Apart top 32 (trAddr regs m) GenF.Layouts.Transcript.byteSize)
    (hTW : ∀ k, k < 6 → (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo + BitVec.ofNat 64 (8 * k),
      BitVec.ofNat 64 (Model.tableWidthsRust.getD k 0)) ∈ env.data ∧
      inWindow (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo + BitVec.ofNat 64 (8 * k)) 8 = true ∧
      (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0)
    (hn : maxHeight heights ≤ 0x0555555555555555) {ch : List E} (hch : ch.length = maxHeight heights)
    {t₁ : Model.TState} {M' : MachineState} (hTs : TranscriptAtH env M' (trAddr regs m) t₁ bs)
    (hqs : proofAddr M' (trAddr regs m) = proofAddr m (trAddr regs m)) {τ2 : Nat}
    {pp wp : Word} {r'' : Reg → Word} {M3 M1 M5 : MachineState} {lv3 : List Hole} (hT0 : 0 < tables.length)
    (e2 : r'' .x2 = top + 18446744073709551040#64) (e22 : r'' .x22 = BitVec.ofNat 64 heights.length)
    (hkT : ∀ y, ¬ StepW env live (top + 18446744073709551040#64) y → (y.toNat < top.toNat - 576 ∨ top.toNat ≤ y.toNat) →
      M3.getMem y = M'.getMem y)
    (hfr3 : ∀ y : Word, top.toNat - 536 ≤ y.toNat → y.toNat < top.toNat - 416 → y.toNat ≠ top.toNat - 504 →
      M3.getMem y = (mem1 m top ret regs).getMem y)
    (hM3 : Mx env (TrOut regs m) live lv3 τ2 top ret regs m M3)
    (hl3 : ∀ b ∈ live, b ∈ lv3) (hpp : 0 < maxHeight heights →
      (⟨pp.toNat, alignSize (16 * maxHeight heights)⟩ : Hole) ∈ lv3 ∧
      (⟨pp.toNat, alignSize (16 * maxHeight heights)⟩ : Hole) ∉ live)
    (hpw : ∀ j (h : j < ch.reverse.length), M3.getMem (pp + BitVec.ofNat 64 (16 * j)) = (Model.limbs ch.reverse[j]).1 ∧
      M3.getMem (pp + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs ch.reverse[j]).2)
    (m40 : M3.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 tables.length)
    (mn : M3.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 ch.reverse.length)
    (mP : M3.getMem (top + 18446744073709551072#64) = pp)
    (m98 : M3.getMem (top + 18446744073709551192#64) = regs .x13)
    (hwb : env.alloc.bottom ≤ wp.toNat) (hwt : wp.toNat + alignSize (16 * tables.length) ≤ env.alloc.top)
    (hM1 : Mx env (TrOut regs m) live (⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
      (τ2 + alignSize (16 * tables.length)) top ret regs m M1)
    (hk1 : ∀ y, ¬ StepW env lv3 (top + 18446744073709551040#64) y → y.toNat ≠ top.toNat - 168 →
      y.toNat ≠ top.toNat - 160 → y.toNat ≠ top.toNat - 152 → y.toNat ≠ top.toNat - 528 →
      y.toNat ≠ top.toNat - 576 → y.toNat ≠ top.toNat - 520 → M1.getMem y = M3.getMem y)
    (m30 : M1.getMem (top + 18446744073709551088#64) = BitVec.ofNat 64 (16 * tables.length))
    (hFr : FrW env top wp tables.length M1 M5)
    (hko : ∀ o : Word, (o.toNat < 0x78 ∨ (0x88 ≤ o.toNat ∧ o.toNat < 0xa0)) →
      M5.getMem (top + 18446744073709551040#64 + o) = M1.getMem (top + 18446744073709551040#64 + o))
    (hstopR : ∀ fr st r' m', r' .x10 = 2 ∧ 0 < tables.length ∧
      ¬ Room env.alloc (τ2 + alignSize (16 * tables.length))
      (alignSize (48 * tables.length)) → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstopA : ∀ k (hk : k < (tables.zip heights).length) fr st r' m', r' .x10 = 2 ∧
      0 < (tables.zip heights)[k].2 ∧ ¬ Room env.alloc (τ2 + alignSize (16 * tables.length) +
        alignSize (48 * tables.length) +
        (((tables.zip heights).take k).map rcost).sum) (alignSize (16 * (tables.zip heights)[k].2)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstopN : ∀ k (hk : k < (tables.zip heights).length) rows t', rowsK ch.reverse (tables.zip heights) t₁ k =
      some (rows, t') → ∀ fr st r' m', r' .x10 = 2 →
      (¬ Room env.alloc (τ2 + alignSize (16 * tables.length) + alignSize (48 * tables.length) +
        (((tables.zip heights).take k).map rcost).sum + allocP (GenF.Layouts.E.byteSize * (tables.zip heights)[k].2))
        (collectP (tables.zip heights)[k].1.width) ∨ nextScalarsFail (tables.zip heights)[k].1.width t') →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hDA7 : L.d_ALLOCATOR_7.addr = 0xa0002008#64) (hDA8 : L.d_ALLOCATOR_8.addr = 0xa0002008#64)
    (hDA9 : L.d_ALLOCATOR_9.addr = 0xa0002008#64) (hDA10 : L.d_ALLOCATOR_10.addr = 0xa0002008#64)
    (hDA11 : L.d_ALLOCATOR_11.addr = 0xa0002008#64) (hDA12 : L.d_ALLOCATOR_12.addr = 0xa0002008#64)
    (hDA13 : L.d_ALLOCATOR_13.addr = 0xa0002008#64) (hDA14 : L.d_ALLOCATOR_14.addr = 0xa0002008#64)
    (hDA8a : L.d_c48_17b0761f_at8_1.addr = 0xa0002010#64) (hDA8b : L.d_c48_17b0761f_at8_2.addr = 0xa0002010#64)
    {nC nD nDe nE nCl : Nat} (hC : ConstraintsC env p L.constraints.idx nC)
    (hD : DotC env p L.dot.idx nD) (hDe : DeallocSpecTC env p L.deallocate.idx nDe)
    (hE : FormEvalC env p L.evaluate.idx nE) (hCl : ClmulC env p L.clmul.idx nCl)
    (hroomC : env.stackLimit.toNat + 0x240 + nC ≤ top.toNat)
    (hroomD : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (hroomDe : env.stackLimit.toNat + 0x240 + nDe ≤ top.toNat)
    (hroomE : env.stackLimit.toNat + 0x240 + nE ≤ top.toNat)
    (hroomCl : env.stackLimit.toNat + 0x240 + nCl ≤ top.toNat)
    {busForms : List (List Form)} {cps fps : List E}
    (hx16 : regs .x16 = BitVec.ofNat 64 busForms.length)
    (hTf : (regs .x15).toNat + GenF.Layouts.Vec.byteSize * busForms.length < 2 ^ 64)
    (hKf : busForms = [] ∨ (regs .x15).toNat % 8 = 0 ∧
      KeptH env live [] top (regs .x15) (GenF.Layouts.Vec.byteSize * busForms.length))
    (hRf : busForms = [] ∨ ReadAtH live top (regs .x15) (GenF.Layouts.Vec.byteSize * busForms.length))
    (hfm : ∀ k (h : k < busForms.length), ∃ bk,
      FormsAtH m (regs .x15 + BitVec.ofNat 64 (GenF.Layouts.Vec.byteSize * k)) busForms[k] bk ∧
        ∀ b ∈ bk, b ∈ live ∧ b.addr % 8 = 0)
    (hAf : busForms = [] ∨ Apart (regs .x15) (GenF.Layouts.Vec.byteSize * busForms.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hAb : ∀ k (h : k < busForms.length), ∀ bk,
      FormsAtH m (regs .x15 + BitVec.ofNat 64 (GenF.Layouts.Vec.byteSize * k)) busForms[k] bk →
        ∀ b ∈ bk, Apart (BitVec.ofNat 64 b.addr) b.size (trAddr regs m) GenF.Layouts.Transcript.byteSize)
    (hcps : ESliceH env top (regs .x17) (regs .x28) cps m)
    (hKc : KeptH env live [] top (regs .x17) (GenF.Layouts.E.byteSize * cps.length))
    (hAc : cps = [] ∨ Apart (regs .x17) (GenF.Layouts.E.byteSize * cps.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hfps : ESliceH env top (regs .x29) (regs .x30) fps m)
    (hKp : KeptH env live [] top (regs .x29) (GenF.Layouts.E.byteSize * fps.length))
    (hAp : fps = [] ∨ Apart (regs .x29) (GenF.Layouts.E.byteSize * fps.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hsum : (tables.map (·.nConstraints)).sum ≤ cps.length)
    (hNC : ∀ k, k < 6 → (L.d_c48_401b839e.hi + L.d_c48_401b839e.lo + BitVec.ofNat 64 (8 * k),
      BitVec.ofNat 64 (Model.nConstraintsRust.getD k 0)) ∈ env.data ∧
      inWindow (L.d_c48_401b839e.hi + L.d_c48_401b839e.lo + BitVec.ofNat 64 (8 * k)) 8 = true ∧
      (L.d_c48_401b839e.hi + L.d_c48_401b839e.lo + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0)
    {ws : List E} {cl : Word × Word}
    (m520 : M1.getMem (top + 18446744073709551096#64) = wp)
    (m576 : M1.getMem (top + 18446744073709551040#64) = regs .x16)
    (hwt5 : WtAt M5 wp ws) (hwl : ws.length = tables.length)
    (m552 : M3.getMem (top + 18446744073709551064#64) = BitVec.ofNat 64 (maxHeight heights))
    (m560 : M3.getMem (top + 18446744073709551056#64) = cl.1)
    (m568 : M3.getMem (top + 18446744073709551048#64) = cl.2)
    {τ0 D : Nat} {eqp : List E} {target : E}
    (hkp : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ0 D
      (TableSumcheckPost env tables heights busForms cps fps eqp target t bs live [] τ0 regs m r' m') m')
      (HeapW env live [] TableSumcheckOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hlnd : live.Nodup) {cE : E}
    (hrun : (Model.TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, cE), t₁))
    (hlv3 : ∀ b ∈ lv3, b ∈ live ∨ 0 < maxHeight heights ∧
      b = ⟨pp.toNat, alignSize (16 * maxHeight heights)⟩)
    (hKz : ∀ (rp : Word) (M0 : MachineState), 0 < tables.length → min tables.length heights.length = 0 →
      HJ env (TrOut regs m) live (⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
        (τ2 + alignSize (16 * tables.length)) top ret regs m M5 tables.length heights.length rp M0 →
      ∀ bss, TmS env p L Q top regs m M0 tables [] busForms ws cps fps wp rp
        (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: ⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
        (τ2 + alignSize (16 * tables.length) + alignSize (48 * tables.length)) t₁.checked bss)
    (hKd : ∀ (rp : Word) (M0 : MachineState), 0 < min tables.length heights.length →
      HJ env (TrOut regs m) live (⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
        (τ2 + alignSize (16 * tables.length)) top ret regs m M5 tables.length heights.length rp M0 →
      ∀ r' Mr lv' t' rows ebs, r' .x11 = BitVec.ofNat 64 (tables.zip heights).length →
      RW env (TrOut regs m) live top ret regs m (rf0 regs m tables heights rp pp
        (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo) (L.d_ALLOCATOR_6.hi + L.d_ALLOCATOR_6.lo) ch.reverse t₁ bs
        (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: ⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
        (τ2 + alignSize (16 * tables.length) + alignSize (48 * tables.length)) M0)
        (tables.zip heights).length r' Mr lv' t' rows ebs →
      ∀ bss, TmS env p L Q top regs m Mr tables rows busForms ws cps fps wp rp lv'
        (rtau (rf0 regs m tables heights rp pp
        (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo) (L.d_ALLOCATOR_6.hi + L.d_ALLOCATOR_6.lo) ch.reverse t₁ bs
        (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: ⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
        (τ2 + alignSize (16 * tables.length) + alignSize (48 * tables.length)) M0) (tables.zip heights).length)
        t'.checked bss)
    (hws : ws = Model.tableWeightsRust tables.length heights eqp ch.reverse) (hcl : cl = Model.limbs cE)
    (hbudT : 0 < tables.length → τ2 + alignSize (16 * tables.length) + alignSize (48 * tables.length) +
      ((tables.zip heights).map rcost).sum + ((tables.zip busForms).map tcostT).sum ≤ τ0 + D) :
    At p i Q ret top rest 2126 r'' M5 := by
  have hW1 := hM1.2.2.2.2.1
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW1
  have hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat := by omega
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  set wb : Hole := ⟨wp.toNat, alignSize (16 * tables.length)⟩ with hwbd
  have hle16 := le_alignSize (16 * tables.length)
  have hwn : wb ∉ lv3 := (List.nodup_cons.1 hM1.nodup).1
  obtain ⟨⟨g1, hA1, -⟩, -⟩ := id hM1
  have hl5 : ∀ b ∈ live, b ∈ wb :: lv3 := fun b hb => List.mem_cons_of_mem _ (hl3 b hb)
  have hblk : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0 :=
    fun b hb => hM1.blk (hl5 b hb)
  have hwO : ∀ y : Word, wb.Mem y.toNat → ¬ TrOut regs m y := fun y hy hO => by
    obtain ⟨-, -, h | ⟨b, hb, hm⟩⟩ := hOs y hO
    · simp only [Hole.Mem, Hole.stop, hwbd] at hy; omega
    · have hd := Layout.live_disj hA1 (List.mem_cons_self ..) (hl5 b hb) (fun e => hwn (e ▸ hl3 b hb))
      simp only [Disj, Hole.stop, Hole.Mem, hwbd] at hd hy hm; omega
  -- the frame's words at `M5`
  have kS : ∀ {c : Word} {k : Nat}, c.toNat + k = 2 ^ 64 → k ≤ 0x240 → k ≠ 528 → k ≠ 576 → k ≠ 520 →
      (576 - k < 0x78 ∨ (0x88 ≤ 576 - k ∧ 576 - k < 0xa0)) → M5.getMem (top + c) = M3.getMem (top + c) :=
    fun hc hk hk2 hk3 hk4 hk5 => k51f hroom hW1 hk1 hko hc hk hk2 hk3 hk4 hk5
  have kF : ∀ {c : Word} {k : Nat}, c.toNat + k = 2 ^ 64 → 416 < k → k ≤ 536 → k ≠ 504 → k ≠ 528 → k ≠ 520 →
      (576 - k < 0x78 ∨ (0x88 ≤ 576 - k ∧ 576 - k < 0xa0)) →
      M5.getMem (top + c) = (mem1 m top ret regs).getMem (top + c) := fun hc h1 h2 h3 h4 h5 h6 => by
    have t := toNat_neg (t := top) hc (by omega)
    exact (kS hc (by omega) h4 (by omega) h5 h6).trans (hfr3 _ (by omega) (by omega) (by omega))
  have mr := mem1_read m top ret regs
  have w440 := (kF (c := 18446744073709551176#64) (k := 440) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).trans mr.2.2.2.2.2.2.2.1
  have w464 := (kF (c := 18446744073709551152#64) (k := 464) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).trans mr.2.2.2.1
  have w472 := (kF (c := 18446744073709551144#64) (k := 472) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).trans mr.2.2.2.2.1
  have w480 := (kF (c := 18446744073709551136#64) (k := 480) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).trans mr.2.2.2.2.2.1
  have w488 := (kF (c := 18446744073709551128#64) (k := 488) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).trans mr.2.1
  have w496 := (kF (c := 18446744073709551120#64) (k := 496) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).trans mr.2.2.1
  have w536 := (kF (c := 18446744073709551080#64) (k := 536) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).trans mr.2.2.2.2.2.2.2.2.1
  have w552 := (kS (c := 18446744073709551064#64) (k := 552) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega)).trans m552
  have w544 := (kS (c := 18446744073709551072#64) (k := 544) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega)).trans mP
  have w560 := (kS (c := 18446744073709551056#64) (k := 560) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega)).trans m560
  have w568 := (kS (c := 18446744073709551048#64) (k := 568) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega)).trans m568
  have w512 := (kS (c := 18446744073709551104#64) (k := 512) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega)).trans m40
  have w528 : M5.getMem (top + 18446744073709551088#64) = BitVec.ofNat 64 (16 * tables.length) := by
    have e : top + 18446744073709551088#64 = top + 18446744073709551040#64 + BitVec.ofNat 64 0x30 := by
      rw [BitVec.add_assoc]; rfl
    rw [e, hko _ (by rw [BitVec.toNat_ofNat]; omega), ← e]; exact m30
  have w520 : M5.getMem (top + 18446744073709551096#64) = wp := by
    have e : top + 18446744073709551096#64 = top + 18446744073709551040#64 + BitVec.ofNat 64 0x38 := by
      rw [BitVec.add_assoc]; rfl
    rw [e, hko _ (by rw [BitVec.toNat_ofNat]; omega), ← e]; exact m520
  have w576 : M5.getMem (top + 18446744073709551040#64) = regs .x16 := by
    have h := hko 0#64 (by simp only [BitVec.toNat_ofNat]; omega)
    rw [BitVec.add_zero] at h
    exact h.trans m576
  -- `tm_join` at a memory keeping `M5`'s frame words
  have tmj : ∀ (rp : Word) (Mr : MachineState) (lv' : List Hole) (τ' : Nat) (rows : List (List E × List E))
      (ebs : List (List Hole)) (t' : Model.TState) (r : Reg → Word),
      Mx env (TrOut regs m) live lv' τ' top ret regs m Mr →
      lv'.Perm (ebs.flatten ++ ((⟨rp.toNat, alignSize (48 * tables.length)⟩ : Hole) :: wb :: lv3)) →
      (∀ b ∈ ebs.flatten, b ∉ (⟨rp.toNat, alignSize (48 * tables.length)⟩ : Hole) :: wb :: lv3) →
      RowsOk Mr rp rows ebs → rows.length ≤ tables.length → TranscriptAtH env Mr (trAddr regs m) t' bs →
      WtAt Mr wp ws →
      (∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 200 → Mr.getMem y = M5.getMem y) →
      Mr.getMem (top + 18446744073709551488#64) = BitVec.ofNat 64 tables.length →
      Mr.getMem (top + 18446744073709551496#64) = rp →
      Mr.getMem (top + 18446744073709551416#64) = BitVec.ofNat 64 rows.length →
      r .x2 = top + 18446744073709551040#64 → r .x11 = BitVec.ofNat 64 rows.length →
      (∀ bss, TmK env p i L Q ret top rest live regs m Mr tables rows busForms ws cps fps wp rp lv' τ' t' cl bss) →
      At p i Q ret top rest 2334 r Mr := by
    intro rp Mr lv' τ' rows ebs t' r hMr hperm hnl hR hrT hTx hwr kf f128 f120 f200 h2 h11 hK
    have kp : ∀ {c : Word} {k : Nat}, c.toNat + k = 2 ^ 64 → 200 < k → k ≤ 576 →
        Mr.getMem (top + c) = M5.getMem (top + c) := fun hc h1 h2 => by
      have t := toNat_neg (t := top) hc (by omega)
      exact kf _ (by omega) (by omega)
    exact tm_join hp hL hae hDA7 hDA8 hDA9 hDA10 hDA11 hDA12 hDA13 hDA14 hDA8a hDA8b hF hH hC hD hDe hE hCl hroomC
      hroomD hroomDe hroomE hroomCl h16 hx2 hAs h32 hpre hT hKt hRt hop hAt hTr hx16 hTf hKf hRf hfm hAf hAb hcps
      hKc hAc hfps hKp hAp hsum hNC hMr hl3 hperm hnl hR hrT hn hpp hTx hwr hwl
      ((kp (k := 440) rfl (by omega) (by omega)).trans w440) ((kp (k := 464) rfl (by omega) (by omega)).trans w464)
      ((kp (k := 472) rfl (by omega) (by omega)).trans w472) ((kp (k := 520) rfl (by omega) (by omega)).trans w520)
      ((kp (k := 480) rfl (by omega) (by omega)).trans w480) ((kp (k := 496) rfl (by omega) (by omega)).trans w496)
      ((kp (k := 488) rfl (by omega) (by omega)).trans w488) ((kp (k := 528) rfl (by omega) (by omega)).trans w528)
      ((kp (k := 576) rfl (by omega) (by omega)).trans w576) ((kp (k := 536) rfl (by omega) (by omega)).trans w536)
      ((kp (k := 552) rfl (by omega) (by omega)).trans w552) ((kp (k := 544) rfl (by omega) (by omega)).trans w544)
      ((kp (k := 560) rfl (by omega) (by omega)).trans w560) ((kp (k := 568) rfl (by omega) (by omega)).trans w568)
      f128 f120 f200 h2 h11 hK
  have hwb16 : wp.toNat + 16 * ws.length < 2 ^ 64 := by omega
  have hwm : ∀ y : Word, wp.toNat ≤ y.toNat → y.toNat < wp.toNat + 16 * ws.length → wb.Mem y.toNat :=
    fun y h1 h2 => by simp only [Hole.Mem, Hole.stop, hwbd]; omega
  have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have t120 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := toNat_neg rfl (by omega)
  have t200 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega)
  have hop6 : ∀ tb ∈ tables, tb.opcode < 6 := fun tb htb => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 htb
    exact (hop k hk).1
  refine mid_join hp hL hae hDA5 hDA6 hF hH hMC hNS hroomM hroomN h16 hx2 hOs hOf hpre hT hU hKh hAh hKt hRt hop
    hAt hTr h32 hAs hTW hn hch hTs hqs hT0 e2 e22 hkT hfr3 hM3 hl3 hpp hpw m40 mn mP m98 hwb hwt hM1 hk1 m30 hFr hko
    hstopR hstopA hstopN ?_ (fun rp M0 hmin hJ k hk r Mr lv' lv t' rows ebs pw pb hRE =>
      ns_join hp hL hae hDA6 hDA11 hDA12 hDA13 hDA14 hDA8b hDe hroomDe h16 hx2 hpre hOf hT hl3 hn hpp w536 w528 w520
        w552 w544 hJ rfl rfl rfl rfl rfl hRE hkp hlnd hrun rfl rfl rfl rfl hT0 hk rfl hlv3 w512) ?_
  · intro rp r' M0 hT0' hz0 e2' _ e11 hJ hT5 hq5
    obtain ⟨-, -, -, j128, j120, j112, j200, hM0, -⟩ := id hJ
    have hjf := hj_fr hroom hW1 hJ
    have hT0M : TranscriptAtH env M0 (trAddr regs m) t₁ bs := by
      refine hT5.keep (W := fun y => MayWriteH env.stackLimit env.alloc live [] top (fun _ => False) y)
        (fun y hy => hj_kT hroom hl5 hJ y hy) (fun x h1 h2 => prot_tr hae hpre hW1 hblk x (.inl ⟨h1, h2⟩))
        (fun x h1 h2 => ?_) fun b hb x h1 h2 => prot_tr hae hpre hW1 hblk x (.inr (.inr ⟨b, hb, h1, h2⟩))
      rw [hq5] at h1 h2
      exact prot_tr hae hpre hW1 hblk x (.inr (.inl ⟨h1, h2⟩))
    have hpq : proofAddr M0 (trAddr regs m) = proofAddr m (trAddr regs m) := by
      have hTn := hTs.nowrap
      unfold proofAddr at hq5 ⊢
      have e : (trAddr regs m + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat =
          (trAddr regs m).toNat + 328 :=
        toNat_add_ofNat (by
          simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Transcript.proof] at hTn ⊢; omega)
      have h1 : (trAddr regs m).toNat ≤ (trAddr regs m + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat := by
        rw [e]; omega
      have h2 : (trAddr regs m + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat <
          (trAddr regs m).toNat + GenF.Layouts.Transcript.byteSize := by
        rw [e]; simp only [GenF.Layouts.Transcript.byteSize]; omega
      rw [hj_kT hroom hl5 hJ _ (prot_tr hae hpre hW1 hblk _ (.inl ⟨h1, h2⟩)), hq5]
    have kz : ∀ {c : Word} {k : Nat}, c.toNat + k = 2 ^ 64 → 200 < k → k ≤ 576 →
        M0.getMem (top + c) = M5.getMem (top + c) := fun hc h1 h2 => by
      have t := toNat_neg (t := top) hc (by omega)
      exact hjf.1 _ (by omega) (by omega)
    have e : rtau (rf0 regs m tables heights rp pp 0#64 0#64 ch.reverse t₁ bs
        (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: ⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
        (τ2 + alignSize (16 * tables.length) + alignSize (48 * tables.length)) M0) (tables.zip heights).length =
        τ2 + alignSize (16 * tables.length) + alignSize (48 * tables.length) := by
      rw [List.length_zip, hz0]; simp [rtau, rf0]
    obtain ⟨r0, hRW0⟩ := rw_zero (tables := tables) (heights := heights) (rp := rp) (pp := pp) (TW := 0#64)
      (A := 0#64) (pt := ch.reverse) (k := (tables.zip heights).length) (by rw [List.length_zip, hz0]) hM0 j112 hT0M
    refine tmj rp M0 _ _ [] [] t₁ r' hM0 (by simp [hwbd]) (by simp) ⟨rfl, fun j h => absurd h (by simp)⟩ (Nat.zero_le _)
      hT0M (wt_keep hwt5 (fun y h1 h2 => hjf.2 wb (List.mem_cons_self ..) hwb (by omega) y (hwm y h1 h2)) hwb16)
      hjf.1 j128 j120 (by rw [j200, hz0]; rfl) e2' (by rw [e11]; rfl) fun bss => ?_
    have h := tmk_rw hp hL hae hroom h16 hx2 hpre hkp hrun hop6 hsum hws hwl hcl hT hn hl3 hlv3 hpp hlnd hJ hpq hRW0
      j128 j120 ((kz (k := 512) rfl (by omega) (by omega)).trans w512)
      ((kz (k := 520) rfl (by omega) (by omega)).trans w520) ((kz (k := 552) rfl (by omega) (by omega)).trans w552)
      ((kz (k := 544) rfl (by omega) (by omega)).trans w544) (hbudT hT0') hT0'
      (by rw [e]; exact hKz rp M0 hT0' hz0 hJ bss)
    rwa [e] at h
  · intro rp M0 hmin hJ r' Mr lv' t' rows ebs e11 hRW hq5
    obtain ⟨-, -, -, j128, j120, -, j200, hM0, -⟩ := id hJ
    obtain ⟨⟨g0, hA0, -⟩, -⟩ := id hM0
    have hjf := hj_fr hroom hW1 hJ
    obtain ⟨e2', -, -, -, -, -, -, hMr, -, hkr, -, hperm, hnl, hR, hrl, hTx, -, -⟩ := id hRW
    have hrb : env.alloc.bottom ≤ rp.toNat ∧ rp.toNat + alignSize (48 * tables.length) ≤ env.alloc.top :=
      ⟨hJ.2.1, hJ.2.2.1⟩
    have hnd0 := (List.nodup_cons.1 hM0.nodup).1
    have hrf := rw_fr hroom hM0.2.2.2.2.1 hOf hkr hrb
      (fun b hb => (hM0.blk hb).imp_right And.left)
    have hdj : Disj wb ⟨rp.toNat, alignSize (48 * tables.length)⟩ :=
      Layout.live_disj hA0 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
        (fun e => hnd0 (e ▸ List.mem_cons_self ..))
    have hzl : rows.length = min tables.length heights.length := by rw [hrl, List.length_zip]
    have kr : ∀ {c : Word} {k : Nat}, c.toNat + k = 2 ^ 64 → 200 < k → k ≤ 576 →
        Mr.getMem (top + c) = M5.getMem (top + c) := fun hc h1 h2 => by
      have t := toNat_neg (t := top) hc (by omega)
      exact (hrf.1 _ (by omega) (by omega) (by omega) (by omega)).trans (hjf.1 _ (by omega) (by omega))
    have hpq : proofAddr M0 (trAddr regs m) = proofAddr m (trAddr regs m) := by
      have hTn := hTs.nowrap
      unfold proofAddr at hq5 ⊢
      have e : (trAddr regs m + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat =
          (trAddr regs m).toNat + 328 :=
        toNat_add_ofNat (by
          simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Transcript.proof] at hTn ⊢; omega)
      have h1 : (trAddr regs m).toNat ≤ (trAddr regs m + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat := by
        rw [e]; omega
      have h2 : (trAddr regs m + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat <
          (trAddr regs m).toNat + GenF.Layouts.Transcript.byteSize := by
        rw [e]; simp only [GenF.Layouts.Transcript.byteSize]; omega
      rw [hj_kT hroom hl5 hJ _ (prot_tr hae hpre hW1 hblk _ (.inl ⟨h1, h2⟩)), hq5]
    refine tmj rp Mr lv' _ rows ebs t' r' hMr hperm hnl hR (by omega) hTx ?_ ?_ ?_ ?_ ?_ e2' (by rw [e11, hrl])
      fun bss => tmk_rw hp hL hae hroom h16 hx2 hpre hkp hrun hop6 hsum hws hwl hcl hT hn hl3 hlv3 hpp hlnd hJ hpq
        hRW ((hrf.1 _ (by omega) (by omega) (by omega) (by omega)).trans j128)
        ((hrf.1 _ (by omega) (by omega) (by omega) (by omega)).trans j120)
        ((kr (k := 512) rfl (by omega) (by omega)).trans w512) ((kr (k := 520) rfl (by omega) (by omega)).trans w520)
        ((kr (k := 552) rfl (by omega) (by omega)).trans w552) ((kr (k := 544) rfl (by omega) (by omega)).trans w544)
        (hbudT hT0) hT0 (hKd rp M0 hmin hJ r' Mr lv' t' rows ebs e11 hRW bss)
    · refine wt_keep (wt_keep hwt5 (fun y h1 h2 => hjf.2 wb (List.mem_cons_self ..) hwb (by omega) y (hwm y h1 h2))
        hwb16) (fun y h1 h2 => hrf.2 wb (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hdj y (hwm y h1 h2)
          (hwO y (hwm y h1 h2))) hwb16
    · exact fun y h1 h2 => (hrf.1 y (by omega) (by omega) (by omega) (by omega)).trans (hjf.1 y h1 h2)
    · exact (hrf.1 _ (by omega) (by omega) (by omega) (by omega)).trans j128
    · exact (hrf.1 _ (by omega) (by omega) (by omega) (by omega)).trans j120
    · rw [hrf.1 _ (by omega) (by omega) (by omega) (by omega), j200, hzl]

end Mid

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.mid_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mid_term

end Rv64mc.ProofF.Bus.TableSumcheck
