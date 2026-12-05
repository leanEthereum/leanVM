/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.OkCopy

  **The rest of part B38 of `verify_bus_balance`** (wave B2), labels 3401 to 3447: from `So1`, the `BusResult`
  assembled at `sp + 0x3c0` (15 stores), copied into the result slot (`memcpy` of 120 bytes), the bytecode
  sumcheck's point freed; to `OkOut` at 3448. With `sout_so1` (labels 3395 to 3400) and B39 (`OkTail`), `SOut` to
  the return.

  ## Main definitions

  * `OkR a`: labels 3434 and 3436, the result at `a`, before the point's free

  ## Main results

  * `okVbb_run`: the Model's `verify_bus_balance` from the side loop's end
  * `okSt`, `okMc`, `okSlot`: labels 3401 to 3434, the copy, the free
  * `sOutOk`: `SOut` to `OkOut` (part B38)
  * `sOut`: `SOut` to the return
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.OkTail
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SOutOk
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FailSplit
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Wts

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Drop.Bus (DropSidesC DropBusLayoutC)

/-! ### The Model at the end -/

section

variable {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState}

theorem okBind_eq {α β : Type} {x : Model.TM α} {f : α → Model.TM β} {t t' : Model.TState} {a : α}
    {r : Option (β × Model.TState)} (h : x.run t = some (a, t')) (h' : (f a).run t' = r) : (x >>= f).run t = r := by
  simp [StateT.run_bind, h, h']

theorem okOf {α : Type} {o : Option α} {a : α} {t : Model.TState} (h : o = some a) :
    (Model.TM.ofOption o).run t = some (a, t) := by
  subst h; rfl

/-- `verify_bus_balance` from `memRun`'s values on is `vbbRest`. -/
theorem okRest_eq {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    {r : Option (Model.BusResultRust × Model.TState)}
    (h : (memRun l).run t = some ((w, b, ct, pt, tv), tm)) (hr : (vbbRest l bc w b pt tv).run tm = r) :
    (Model.verifyBusBalanceRust l bc).run t = r := by
  obtain ⟨tw, tg, hw, hg, hc, rfl⟩ := mem_dec h
  obtain ⟨tg', t2, hg1, hs, rfl, rfl⟩ := wts_dec hw
  unfold Model.verifyBusBalanceRust
  rw [← bind_assoc]
  exact okBind_eq hg1 (okBind_eq hs (okBind_eq (TranscriptStep.sample_run _) (okBind_eq hg (okBind_eq hc hr))))

/-- **The Model's `verify_bus_balance`** after the three sides: the claims, `bytecode_point`, the point, the forms
and the totals, at the transcript the checks left. -/
theorem okVbb_run {V : Bcv} {tb : Model.TState} {fp0 fp1 : List E} {fs : List (List Form)} {ts : List E}
    (h : SidesModel l bc t V tb fp0 fp1 3 fs ts) :
    (Model.verifyBusBalanceRust l bc).run t = some (⟨V.mid.claims l, V.bpoint l, V.mid.pt, fs, ts⟩, tb) := by
  obtain ⟨hc, h0, h1, hs⟩ := h
  obtain ⟨tm, t1, t2, t3, t4, t5, hm, hn, hmf, hbf, hsh, hsc, hbv, hchk⟩ := chkd_dec hc
  refine okRest_eq hm ?_
  simp only [sidesTo, sideArgs, Option.bind_eq_bind] at hs
  unfold vbbRest
  refine okBind_eq hn (okBind_eq hmf (okBind_eq hbf (okBind_eq hsh (okBind_eq hsc (okBind_eq hbv
    (okBind_eq hchk ?_))))))
  simp only [Bcv.fp0, Bcv.fp1, Mid.mi, Mid.bi] at h0 h1
  rcases e0 : Model.sideRust l.tables V.mid.pt V.mid.tv (forms0 l) 0 l.push (Model.busLayoutRust (fwRows l) l.push) fp0
    V.mid.w V.mid.b with _ | ⟨f1, s0⟩
  · simp [e0] at hs
  rcases e1 : Model.sideRust l.tables V.mid.pt V.mid.tv f1 1 l.pull (Model.busLayoutRust (fwRows l) l.pull) fp1
    V.mid.w V.mid.b with _ | ⟨f2, s1⟩
  · simp [e0, e1] at hs
  rcases e2 : Model.sideRust l.tables V.mid.pt V.mid.tv f2 2 l.count (Model.busLayoutRust [] l.count) [] [1] 0
    with _ | ⟨f3, s2⟩
  · simp [e0, e1, e2] at hs
  simp [e0, e1, e2] at hs
  obtain ⟨rfl, rfl⟩ := hs
  simp only [forms0, fwRows] at e0 e1
  refine okBind_eq (okOf h0) (okBind_eq (okOf h1) (okBind_eq (okOf e0) (okBind_eq (okOf e1)
    (okBind_eq (okOf e2) ?_))))
  rfl

/-- **The tree values are three, the bytecode sumcheck's point four long** (`sout_so1`'s premises). -/
theorem okLens {V : Bcv} {tb : Model.TState} (h : (chkdRun l bc).run t = some (V, tb)) :
    V.mid.tv.length ≤ 3 ∧ V.slot.length ≤ 4 := by
  obtain ⟨_, _, _, _, _, _, hm, -, -, -, -, hsc, -⟩ := chkd_dec h
  have hs := TableSumcheck.sumcheck_length hsc
  simp only [List.length_replicate] at hs
  exact ⟨(mem_tvlen hm).le, hs.le⟩

end

/-! ### Vectors moved -/

section

variable {M M' : MachineState}

/-- The three header words at `a'` in `M'` those at `a` in `M`. -/
abbrev okHM (M M' : MachineState) (a a' : Word) : Prop :=
  ∀ o ∈ [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len],
    M'.getMem (a' + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o)

theorem okClaims_mv {a a' : Word} {cs : List ColumnClaim} {bs : List Hole} (h : ColumnClaimsAtH M a cs bs)
    (hh : okHM M M' a a') (hb : BKs M M' bs) : ColumnClaimsAtH M' a' cs bs := by
  refine Layout.VecAtH.move (sz := 48) (El := ColumnClaimAtH) (fun _ _ p _ _ he hp hk hb' => ?_) (by decide) h
    (hh _ (by simp)) (hh _ (by simp)) (hh _ (by simp)) hb.inB
  refine ColumnClaimAtH.move he (by omega) (by omega) (fun j hj => ?_) (BKs.ofInB hb')
  have e : (p + BitVec.ofNat 64 (8 * j)).toNat = p.toNat + 8 * j := toNat_add_ofNat (by omega)
  exact hk _ (by omega) (by omega)

theorem okFormVecs_mv {a a' : Word} {fss : List (List Form)} {bs : List Hole} (h : FormVecsAtH M a fss bs)
    (hh : okHM M M' a a') (hb : BKs M M' bs) : FormVecsAtH M' a' fss bs := by
  refine Layout.VecAtH.move (sz := 24) (El := FormsAtH) (fun _ _ p _ _ he hp hk hb' => ?_) (by decide) h
    (hh _ (by simp)) (hh _ (by simp)) (hh _ (by simp)) hb.inB
  refine forms_keep he (fun o ho => ?_) (BKs.ofInB hb')
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons, List.not_mem_nil,
    or_false] at ho ⊢
  have e : ∀ o, o < 24 → (p + BitVec.ofNat 64 o).toNat = p.toNat + o := fun o ho => toNat_add_ofNat (by omega)
  rcases ho with rfl | rfl | rfl <;> exact hk _ (by rw [e _ (by decide)]; omega) (by rw [e _ (by decide)]; omega)

/-- **A `BusResult` gathered** at `a` from five vectors at `a1` to `a5`, their headers' words copied. -/
theorem okBusResult_of {a a1 a2 a3 a4 a5 : Word} {r : Model.BusResultRust} {b1 b2 b3 b4 b5 : List Hole}
    (h1 : ColumnClaimsAtH M a1 r.claims b1) (h2 : EVecAtH M a2 (r.bytecodePoint.map Model.limbs) b2)
    (h3 : EVecAtH M a3 (r.point.map Model.limbs) b3) (h4 : FormVecsAtH M a4 r.forms b4)
    (h5 : EVecAtH M a5 (r.totals.map Model.limbs) b5)
    (e1 : okHM M M' a1 (a + BitVec.ofNat 64 GenF.Layouts.BusResult.claims))
    (e2 : okHM M M' a2 (a + BitVec.ofNat 64 GenF.Layouts.BusResult.bytecode_point))
    (e3 : okHM M M' a3 (a + BitVec.ofNat 64 GenF.Layouts.BusResult.point))
    (e4 : okHM M M' a4 (a + BitVec.ofNat 64 GenF.Layouts.BusResult.forms))
    (e5 : okHM M M' a5 (a + BitVec.ofNat 64 GenF.Layouts.BusResult.totals))
    (hb : BKs M M' (b1 ++ b2 ++ b3 ++ b4 ++ b5)) : BusResultAtH M' a r (b1 ++ b2 ++ b3 ++ b4 ++ b5) :=
  ⟨b1, b2, b3, b4, b5, okClaims_mv h1 e1 fun b h => hb b (by simp [h]),
    EVecAtH.move h2 e2 fun b h => hb b (by simp [h]), EVecAtH.move h3 e3 fun b h => hb b (by simp [h]),
    okFormVecs_mv h4 e4 fun b h => hb b (by simp [h]), EVecAtH.move h5 e5 fun b h => hb b (by simp [h]), rfl⟩

/-- **A `BusResult` moved** with its 15 words. -/
theorem okBusResult_mv {a a' : Word} {r : Model.BusResultRust} {brs : List Hole} (h : BusResultAtH M a r brs)
    (hw : ∀ j, j < 15 → M'.getMem (a' + BitVec.ofNat 64 (8 * j)) = M.getMem (a + BitVec.ofNat 64 (8 * j)))
    (hb : BKs M M' brs) : BusResultAtH M' a' r brs := by
  obtain ⟨b1, b2, b3, b4, b5, h1, h2, h3, h4, h5, rfl⟩ := h
  have hh : ∀ c, c ≤ 96 → c % 8 = 0 → okHM M M' (a + BitVec.ofNat 64 c) (a' + BitVec.ofNat 64 c) :=
    fun c hc h8 o ho => by
      simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons, List.not_mem_nil,
        or_false] at ho
      rw [ofNat_add2, ofNat_add2]
      have := hw ((c + o) / 8) (by omega)
      rwa [show 8 * ((c + o) / 8) = c + o by omega] at this
  exact okBusResult_of h1 h2 h3 h4 h5 (hh _ (by decide) (by decide)) (hh _ (by decide) (by decide))
    (hh _ (by decide) (by decide)) (hh _ (by decide) (by decide)) (hh _ (by decide) (by decide)) hb

end

/-- The 15 words labels 3407 to 3430 store, as (destination, source) frame offsets: the claims, `bytecode_point`,
the point, the forms, the totals. -/
def okMoves : List (Nat × Nat) :=
  [(0x3c0, 0x308), (0x3c8, 0x310), (0x3d0, 0x318), (0x3d8, 0x350), (0x3e0, 0x358), (0x3e8, 0x360), (0x3f0, 0x2d8),
    (0x3f8, 0x2e0), (0x400, 0x2e8), (0x408, 0x3a8), (0x410, 0x3b0), (0x418, 0x3b8), (0x420, 0x390), (0x428, 0x398),
    (0x430, 0x3a0)]

/-- The frame words from offset `lo` to `hi`. -/
def okFW (R0 : Reg → Word) (lo hi : Nat) (x : Word) : Prop :=
  (spOf R0).toNat + lo ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + hi

/-- `memcpy`'s write set into the result slot, called at `sp'`: its stack and the slot. -/
abbrev okRW (env : EnvH) (R0 : Reg → Word) (sp' : Word) : Word → Prop :=
  StackW env sp' fun a => (R0 .x10).toNat ≤ a.toNat ∧
    a.toNat < (R0 .x10).toNat + GenF.Layouts.ResultBusResult.byteSize

/-- The blocks `OkR` owns: the sumcheck point's, `Kept`'s, the tree values', `memory`'s, the result's. -/
def okOwn (bL wb bm brs : List Hole) (R0 : Reg → Word) (m : MachineState) : List Hole :=
  eBuf (m.getMem (spOf R0 + 0xb8#64)) (m.getMem (spOf R0 + 0xb0#64)).toNat ++
    (bL ++ wb ++ eBuf (m.getMem (spOf R0 + 0x140#64)) (vcapOf R0 m) ++ bm ++ brs)

theorem okOwn_congr {bL wb bm brs : List Hole} {R0 : Reg → Word} {m m' : MachineState}
    (h : ∀ c ∈ [0x140, 0xc0, 0xb8, 0xb0],
      m'.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c)) :
    okOwn bL wb bm brs R0 m' = okOwn bL wb bm brs R0 m := by
  have h1 := h 0x140 (by simp)
  have h2 := h 0xc0 (by simp)
  have h3 := h 0xb8 (by simp)
  have h4 := h 0xb0 (by simp)
  unfold okOwn vcapOf
  rw [h1, h2, h3, h4]

theorem okHeap_frw {env : EnvH} {live0 : List Hole} {τ0 : Nat} {W : Word → Prop} {live own : List Hole}
    {spent : Nat} {M M' : MachineState} (h : HeapAt env live0 τ0 live M own spent) (hf : FrameW W M M')
    (hW : ∀ x, W x → ¬ StepW env live env.stackLimit x) : HeapAt env live0 τ0 live M' own spent := by
  obtain ⟨τ, ⟨g, hA, ho, hhi⟩, hτ⟩ := h.budget
  exact ⟨h.perm, ⟨τ, g, allocAt_frameW hA hf hW, ho, hhi⟩, ⟨τ, ⟨g, allocAt_frameW hA hf hW, ho, hhi⟩, hτ⟩⟩

variable (env : EnvH) (l : Model.LayoutRust) (bc : Model.BytecodeRust) (t : Model.TState) (bs live0 : List Hole)
  (τ0 : Nat) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (regs : Reg → Word) (m : MachineState)

/-- **`OkR a`, labels 3434 and 3436**: the `BusResult` `r` at `a` (owning `brs`) and its first claims' capacity
four; `memory`, the tree values, the weights, the sumcheck point (capacity four) still owned. -/
structure OkR (a : Word) (bL wb bm brs : List Hole) (V : Bcv) (tb : Model.TState) (r : Model.BusResultRust)
    (tr : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  res : m.getMem (spOf R0 + 0x10#64) = R0 .x10
  alloc : regs .x26 = allocW env ∧ regs .x27 = allocW env + 8#64 ∧ m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64
  result : BusResultAtH m a r brs
  claims_cap : m.getMem a = 4#64
  rest : EVecAtH m (spOf R0 + 0x2f0#64) (V.mid.mem.map Model.limbs) bm ∧
    BufLive live (m.getMem (spOf R0 + 0x140#64)) 3 (vcapOf R0 m) ∧ WeightsAt R0 m V.mid.w wb
  slot : m.getMem (spOf R0 + 0xb0#64) = 4#64
  layouts : LayoutsAt l (spOf R0) m bL
  heap : HeapAt env live0 τ0 live m (okOwn bL wb bm brs R0 m) (spentTo l bc 20)
  transcript : TranscriptAtH env m (R0 .x12) tr bs
  model : (chkdRun l bc).run t = some (V, tb) ∧ (Model.verifyBusBalanceRust l bc).run t = some (r, tr)
  no_fail : ¬ VerifyBusBalanceFail l bc t

variable {env l bc t bs live0 τ0 R0 m0 live regs m}
variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-! ### Writes into the frame and into the slot -/

section

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **Frame stores from `lo` to `hi`**: the other frame words and every block in use kept. -/
theorem Vx.okFW_agr {lo hi : Nat} {lv : List Hole} {M M' : MachineState} {g : Rv64mc.Heap.Llff.LHeap}
    (hf : FrameW (okFW R0 lo hi) M M') (hA : AllocAt env.alloc M g lv) :
    Agr R0 lv (fun c => lo ≤ c ∧ c < hi) M M' := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  refine ⟨fun c hc hw => hf _ fun ⟨h1, h2⟩ => hw ?_, fun b hb y h1 h2 => hf _ fun ⟨h3, h4⟩ => ?_⟩
  · rw [V.frame_toNat hc] at h1 h2; omega
  · obtain ⟨-, c2, -⟩ := allocAt_block hA hb
    simp only [Hole.stop] at h2; omega

/-- **`memcpy` into the slot keeps the frame's words.** -/
theorem Vx.okRes_keep {M M' : MachineState} (hf : FrameW (okRW env R0 (spOf R0)) M M') {x : Word}
    (h1 : (spOf R0).toNat ≤ x.toNat) (h2 : x.toNat < top.toNat) : M'.getMem x = M.getMem x :=
  hf x fun hw => by
    rcases hw with ⟨-, h⟩ | ⟨h3, h4⟩
    · omega
    · have := V.res_off h3 h4; omega

/-- **`memcpy` into the slot keeps the cut's own blocks.** -/
theorem Vx.okRes_blk {lv own : List Hole} {M M' : MachineState} {g : Rv64mc.Heap.Llff.LHeap}
    (hA : AllocAt env.alloc M g lv) (hp : lv.Perm (own ++ live0)) (hf : FrameW (okRW env R0 (spOf R0)) M M') :
    BKs M M' own := by
  intro b hb y h1 h2
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hbl : b ∈ lv := hp.symm.subset (List.mem_append_left _ hb)
  obtain ⟨c1, c2, -⟩ := allocAt_block hA hbl
  simp only [Hole.stop] at h2
  refine hf y fun hw => ?_
  rcases hw with ⟨h3, -⟩ | ⟨h3, h4⟩
  · omega
  · obtain ⟨-, ⟨-, -, -, -, -, -, ho, -⟩, -⟩ := V.pre
    exact off_own hp hA ho h3 h4 b hb ⟨h1, h2⟩

/-- **`memcpy`'s write set is no later step's.** -/
theorem Vx.okRes_step {lv : List Hole} (hl : ∀ b ∈ live0, b ∈ lv) :
    ∀ x, okRW env R0 (spOf R0) x → ¬ StepW env lv env.stackLimit x := fun x hx => by
  have hlim := V.lim
  rcases hx with ⟨h1, -⟩ | ⟨h3, h4⟩
  · exact notStep_frame (Nat.le_refl _) (Nat.le_refl _) h1
  · exact V.notStep_res hl (by omega) h3 h4

/-- **`Fr` across `memcpy` into the slot.** -/
theorem Vx.okRes_fr {regs regs' : Reg → Word} {M M' : MachineState} (h : Fr env live0 R0 m0 regs M)
    (hf : FrameW (okRW env R0 (spOf R0)) M M') (hx2 : regs' .x2 = spOf R0) : Fr env live0 R0 m0 regs' M' := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have hlim := V.lim
  refine ⟨hx2, h.frame.trans hf fun a ha => ?_, Saved.keep' h.saved (by omega) fun a h1 h2 =>
    V.okRes_keep hf (by omega) (by omega), ?_⟩
  · rcases ha with ⟨h1, h2⟩ | h3
    · exact .inl ⟨h1, by rw [V.x2]; omega⟩
    · exact .inr (.inr (.inr (.inl h3)))
  · unfold proofAddr
    rw [hf _ fun hw => ?_]
    · exact h.proof
    have hn := (V.pre.2.1.2.1.1).nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at hn
    have e : (R0 .x12 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat =
        (R0 .x12).toNat + GenF.Layouts.Transcript.proof :=
      toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)
    rcases hw with ⟨h1, h2⟩ | ⟨h3, h4⟩
    · refine V.notStep_ta (lv := live0) (fun _ hb => hb) (sp' := spOf R0) (by omega) ?_ ?_ (.inl ⟨h1, h2⟩)
      · rw [e]; omega
      · rw [e]; simp only [GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.byteSize]; omega
    · exact V.res_proof h3 h4 rfl

/-- **The transcript across `memcpy` into the slot**: the slot lies apart from it, its proof and its blocks. -/
theorem Vx.okRes_tr {lv : List Hole} {M M' : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {t' : Model.TState}
    (htr : TranscriptAtH env M (R0 .x12) t' bs) (hpa : proofAddr M (R0 .x12) = proofAddr m0 (R0 .x12))
    (hA : AllocAt env.alloc M g lv) (hl : ∀ b ∈ live0, b ∈ lv) (hf : FrameW (okRW env R0 (spOf R0)) M M') :
    TranscriptAtH env M' (R0 .x12) t' bs := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  obtain ⟨-, ⟨-, -, -, -, -, hal, -, hap, hpp, hbb⟩, -⟩ := V.pre
  simp only [Apart, GenF.Layouts.ResultBusResult.byteSize, GenF.Layouts.Transcript.byteSize,
    GenF.Layouts.Proof.byteSize] at hap hpp
  refine htr.keep hf (fun x h1 h2 hw => ?_) (fun x h1 h2 hw => ?_) (fun b hb x h1 h2 hw => ?_)
  · rcases hw with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact V.notStep_ta hl (by omega) h1 h2 (.inl ⟨h3, h4⟩)
    · simp only [GenF.Layouts.ResultBusResult.byteSize, GenF.Layouts.Transcript.byteSize] at h2 h4; omega
  · have hal' := htr.proof.aligned
    rw [hpa] at h1 h2 hal'
    have hr := V.pre.2.1.2.1.2.2.1
    simp only [GenF.Layouts.Proof.byteSize] at h2 hr
    rcases hw with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [V.x2] at hr; unfold ReadOk at hr; omega
    · simp only [GenF.Layouts.ResultBusResult.byteSize] at h4; omega
  · have hbl := hl b (V.pre.2.1.1 b hb)
    obtain ⟨c1, c2, c3⟩ := allocAt_block hA hbl
    have hab := hbb b hb
    have e : (BitVec.ofNat 64 b.addr).toNat = b.addr := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := env.stackLimit.isLt; omega)
    simp only [Apart, e, GenF.Layouts.ResultBusResult.byteSize] at hab
    rcases hw with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · omega
    · simp only [GenF.Layouts.ResultBusResult.byteSize] at h4; omega

/-! ### Labels 3401 to 3434 -/

/-- **`So1` to `OkR (sp + 0x3c0)`**: the 15 stores of `okMoves` (`hmv`) in the frame from `0x3c0` to `0x438`. -/
theorem Vx.ok_st {bL wb bp bm bk bb bfm bt : List Hole} {Vb : Bcv} {tb : Model.TState} {fp0 fp1 : List E}
    {fs : List (List Form)} {ts : List E}
    (h : So1 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfm bt Vb tb fp0 fp1 fs ts)
    (hnf : ¬ VerifyBusBalanceFail l bc t) {M1 : MachineState} {regs' : Reg → Word}
    (hf : FrameW (okFW R0 0x3c0 0x438) m M1)
    (hmv : ∀ c c', (c, c') ∈ okMoves →
      M1.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c'))
    (hx2 : regs' .x2 = spOf R0) (hx26 : regs' .x26 = regs .x26) (hx27 : regs' .x27 = regs .x27) :
    OkR env l bc t bs live0 τ0 R0 m0 live regs' M1 (spOf R0 + 0x3c0#64) bL wb bm (bk ++ bb ++ bp ++ bfm ++ bt) Vb tb
      ⟨Vb.mid.claims l, Vb.bpoint l, Vb.mid.pt, fs, ts⟩ tb := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have hlim := V.lim
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hown : ∀ b ∈ sideOwn bL wb bp bm bk bb [] bfm bt R0 m, b ∈ live := fun b hb =>
    h.heap.perm.symm.subset (List.mem_append_left _ hb)
  have hag := V.okFW_agr hf hA
  have hw : ∀ c, c < 0x3c0 → M1.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => hag.word (by omega) (by omega)
  have sub : ∀ X : List Hole, (∀ b ∈ X, b ∈ sideOwn bL wb bp bm bk bb [] bfm bt R0 m) → BKs m M1 X :=
    fun X hX b hb => hag.2 b (hown b (hX b hb))
  have e : ∀ c c', (c, c') ∈ okMoves → (c + 8, c' + 8) ∈ okMoves → (c + 16, c' + 16) ∈ okMoves →
      okHM m M1 (spOf R0 + BitVec.ofNat 64 c') (spOf R0 + BitVec.ofNat 64 c) := fun c c' h0 h8 h16 o ho => by
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons, List.not_mem_nil,
      or_false] at ho
    rw [ofNat_add2, ofNat_add2]
    rcases ho with rfl | rfl | rfl
    · exact hmv _ _ h0
    · exact hmv _ _ h8
    · exact hmv _ _ h16
  obtain ⟨hkept, hmem, hcl, hslot, hbpt, -⟩ := h.rest
  have hfw : ∀ x, okFW R0 0x3c0 0x438 x → (spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568 :=
    fun x hx => by unfold okFW at hx; omega
  refine ⟨V.fr_keep h.fr hf (fun x hx => .inr (.inl (hfw x hx))) hl0 (Nat.le_refl _) hx2,
    (hw 0x10 (by decide)).trans h.sd.res,
    ⟨hx26.trans h.sd.alloc.1, hx27.trans h.sd.alloc.2, (hw 0x150 (by decide)).trans h.sd.alloc_slots.2⟩,
    okBusResult_of hcl.1 hbpt.1 hkept.point.1 h.forms.1 h.totals.1.1
      (by rw [ofNat_add2]; exact e _ _ (by decide) (by decide) (by decide))
      (by rw [ofNat_add2]; exact e _ _ (by decide) (by decide) (by decide))
      (by rw [ofNat_add2]; exact e _ _ (by decide) (by decide) (by decide))
      (by rw [ofNat_add2]; exact e _ _ (by decide) (by decide) (by decide))
      (by rw [ofNat_add2]; exact e _ _ (by decide) (by decide) (by decide))
      (sub _ fun b hb => by
        simp only [List.mem_append] at hb
        simp only [sideOwn, bpOwn, clOwn, List.mem_append]
        tauto),
    (hmv 0x3c0 0x308 (by decide)).trans hcl.2.1,
    ⟨evec_keep hmem.1 (hag.hk (c := 0x2f0) (by decide) (by decide))
      (sub _ fun b hb => by simp [sideOwn, bpOwn, clOwn, hb]), ?_,
      ⟨evec_keep hkept.weights.1 (hag.hk (c := 0x2c0) (by decide) (by decide))
        (sub _ fun b hb => by simp [sideOwn, bpOwn, clOwn, hb]), (hw 0x2c0 (by decide)).trans hkept.weights.2.1,
        by rw [hw 0x2c8 (by decide)]; exact hkept.weights.2.2⟩⟩,
    (hw 0xb0 (by decide)).trans hslot.1, LayoutsAt.keep h.layouts (by omega) fun x hx => ?_,
    (okHeap_frw h.heap hf fun x hx => notStep_frame (Nat.le_refl _) (Nat.le_refl _) (by
      have := hfw x hx; omega)).perm_own ?_,
    V.tr_keep h.transcript h.fr.proof hA hf (fun x hx => .inr (hfw x hx)) hl0 (Nat.le_refl _),
    ⟨h.model.1, okVbb_run h.model⟩, hnf⟩
  · unfold vcapOf; rw [hw 0x140 (by decide), hw 0xc0 (by decide)]; exact hkept.values.1
  · rcases hx with ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
    · have ex : x = spOf R0 + BitVec.ofNat 64 (x.toNat - (spOf R0).toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [V.frame_toNat (by omega)]; omega
      rw [ex]; exact hw _ (by omega)
    · exact hag.2 b (hown b (by simp [sideOwn, bpOwn, clOwn, hb])) x h1 h2
  · rw [okOwn_congr fun c hc => hw c (by simp at hc; omega)]
    simp only [sideOwn, bpOwn, clOwn, okOwn, vcapOf, List.flatten_nil, List.append_nil]
    rw [List.perm_iff_count]; intro a; simp only [List.count_append]; omega

/-! ### The copy, label 3435 -/

/-- **`OkR (sp + 0x3c0)` to `OkR (R0 .x10)`**: `memcpy`'s 120 bytes into the slot. -/
theorem Vx.ok_mc {bL wb bm brs : List Hole} {Vb : Bcv} {tb : Model.TState} {r : Model.BusResultRust}
    {tr : Model.TState}
    (h : OkR env l bc t bs live0 τ0 R0 m0 live regs m (spOf R0 + 0x3c0#64) bL wb bm brs Vb tb r tr)
    {M' : MachineState} {regs' : Reg → Word}
    (hby : ∀ k, k < 120 →
      M'.getByte (R0 .x10 + BitVec.ofNat 64 k) = m.getByte (spOf R0 + 0x3c0#64 + BitVec.ofNat 64 k))
    (hf : FrameW (okRW env R0 (spOf R0)) m M') (hx2 : regs' .x2 = spOf R0) (hx26 : regs' .x26 = regs .x26)
    (hx27 : regs' .x27 = regs .x27) :
    OkR env l bc t bs live0 τ0 R0 m0 live regs' M' (R0 .x10) bL wb bm brs Vb tb r tr := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have hlim := V.lim
  have h16 := V.al
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hw : ∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => V.okRes_keep hf (by rw [V.frame_toNat hc]; omega) (by rw [V.frame_toNat hc]; omega)
  have hb := V.okRes_blk hA h.heap.perm hf
  have hag : Agr R0 (okOwn bL wb bm brs R0 m) (fun _ => False) m M' := ⟨fun c hc _ => hw c hc, hb⟩
  have sub : ∀ X : List Hole, (∀ b ∈ X, b ∈ okOwn bL wb bm brs R0 m) → BKs m M' X :=
    fun X hX b hb' => hb b (hX b hb')
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  obtain ⟨-, ⟨-, -, -, -, -, hal, -⟩, -⟩ := V.pre
  have e0 := V.frame_toNat (c := 0x3c0) (by decide)
  have hcp : ∀ j, j < 15 → M'.getMem (R0 .x10 + BitVec.ofNat 64 (8 * j)) =
      m.getMem (spOf R0 + 0x3c0#64 + BitVec.ofNat 64 (8 * j)) := fun j hj =>
    getMem_copy (n := 120) hal (by rw [e0]; omega) (by omega) (by rw [e0]; omega) (by omega) hby
  have hc0 := hcp 0 (by decide)
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero] at hc0
  obtain ⟨hmem, hval, hwts⟩ := h.rest
  refine ⟨V.okRes_fr h.fr hf hx2, (hw 0x10 (by decide)).trans h.res,
    ⟨hx26.trans h.alloc.1, hx27.trans h.alloc.2.1, (hw 0x150 (by decide)).trans h.alloc.2.2⟩,
    okBusResult_mv h.result hcp (sub _ fun b hb' => by simp [okOwn, hb']), hc0.trans h.claims_cap,
    ⟨evec_keep hmem (hag.hk (c := 0x2f0) (by decide) (by decide)) (sub _ fun b hb' => by simp [okOwn, hb']),
      by unfold vcapOf; rw [hw 0x140 (by decide), hw 0xc0 (by decide)]; exact hval,
      ⟨evec_keep hwts.1 (hag.hk (c := 0x2c0) (by decide) (by decide)) (sub _ fun b hb' => by simp [okOwn, hb']),
        (hw 0x2c0 (by decide)).trans hwts.2.1, by rw [hw 0x2c8 (by decide)]; exact hwts.2.2⟩⟩,
    (hw 0xb0 (by decide)).trans h.slot, LayoutsAt.keep h.layouts (by omega) fun x hx => ?_, ?_,
    V.okRes_tr h.transcript h.fr.proof hA hl0 hf, h.model, h.no_fail⟩
  · rcases hx with ⟨h1, h2⟩ | ⟨b, hb', h1, h2⟩
    · exact V.okRes_keep hf (by omega) (by omega)
    · exact hb b (by simp [okOwn, hb']) x h1 h2
  · rw [okOwn_congr fun c hc => hw c (by simp at hc; omega)]
    exact okHeap_frw h.heap hf (V.okRes_step hl0)

/-! ### The point's free, labels 3436 to 3447 -/

/-- **The sumcheck point's buffer freed**: `deallocate`'s frame over the rest, then `used` lowered. -/
theorem OkR.free {bL wb bm brs : List Hole} {Vb : Bcv} {tb : Model.TState} {r : Model.BusResultRust}
    {tr : Model.TState} (h : OkR env l bc t bs live0 τ0 R0 m0 live regs m (R0 .x10) bL wb bm brs Vb tb r tr)
    {B : Hole} (hB : eBuf (m.getMem (spOf R0 + 0xb8#64)) (m.getMem (spOf R0 + 0xb0#64)).toNat = [B])
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc m g live) {τ : Nat}
    (hτg : g.list.hi ≤ τ) (hτ : τ ≤ τ0 + spentTo l bc 20)
    {l' : HoleList} (hdl : g.list.deallocate B.addr B.size = some l')
    {M : MachineState} {sp' A v : Word} {regs' : Reg → Word}
    (hf : FrameW (StepW env (live.erase B) sp') m M) (hsp : sp'.toNat ≤ (spOf R0).toNat) (hAd : A = allocW env)
    (hA' : AllocAtS env (M.setMem A v) ⟨l', g.used - B.size⟩ (live.erase B))
    (hx2 : regs' .x2 = spOf R0) (hx26 : regs' .x26 = allocW env) (hx27 : regs' .x27 = allocW env + 8#64) :
    OkOut env l t bs live0 R0 m0 τ0 (live.erase B) regs' (M.setMem A v) bc bL wb bm brs Vb tb r tr := by
  have hst := env.stat_le_stack
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hheap := h.heap
  unfold okOwn at hheap
  rw [hB, List.singleton_append] at hheap
  have hb : B ∈ live := hheap.perm.symm.subset (List.mem_cons_self ..)
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  obtain ⟨i1, -⟩ := imgFacts V.hae
  have hfA : FrameW (StepW env (live.erase B) sp') m (M.setMem A v) :=
    hf.setMem (by rw [hAd]; exact StepW.static (by simp [allocW, i1]) (by simp [allocW, i1]; omega))
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  have hkeep : ∀ x : Word, (spOf R0).toNat ≤ x.toNat → (M.setMem A v).getMem x = m.getMem x := fun x hx =>
    hfA x (notStep_frame (by omega) hsp hx)
  have kf : ∀ c, c < 0x5d0 → (M.setMem A v).getMem (spOf R0 + BitVec.ofNat 64 c) =
      m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc => hkeep _ (by rw [V.frame_toNat hc]; omega)
  have hheap' : HeapAt env live0 τ0 (live.erase B) (M.setMem A v)
      (bL ++ wb ++ eBuf ((M.setMem A v).getMem (spOf R0 + 0x140#64)) (vcapOf R0 (M.setMem A v)) ++ bm ++ brs)
      (spentTo l bc 20) := by
    unfold vcapOf
    rw [kf 0x140 (by decide), kf 0xc0 (by decide)]
    exact HeapAt.free hheap rfl ⟨τ, ⟨_, hA'.get, by simp, (free_hi hA.1 hb hdl).trans hτg⟩, hτ⟩
  have hin : ∀ c ∈ bL ++ wb ++ eBuf ((M.setMem A v).getMem (spOf R0 + 0x140#64)) (vcapOf R0 (M.setMem A v)) ++
      bm ++ brs, c ∈ live.erase B := fun c hc => hheap'.perm.symm.subset (List.mem_append_left _ hc)
  have hl : ∀ c ∈ live0, c ∈ live.erase B := fun c hc => hheap'.perm.symm.subset (List.mem_append_right _ hc)
  have nb : ∀ c ∈ live.erase B, ∀ y : Word, c.addr ≤ y.toNat → y.toNat < c.stop →
      (M.setMem A v).getMem y = m.getMem y := fun c hc y h3 h4 => hfA y (notStep_block hA'.get hc h3 h4)
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have hres : ∀ x : Word, (R0 .x10).toNat ≤ x.toNat → x.toNat < (R0 .x10).toNat + 120 →
      (M.setMem A v).getMem x = m.getMem x :=
    fun x h1 h2 => hfA x (V.notStep_res hl (by omega) h1 (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega))
  have hnd := hheap'.perm.nodup_iff.1 (canon_nodup hA'.get.1.2.2.1)
  have hk140 := kf 0x140 (by decide)
  have hkc0 := kf 0xc0 (by decide)
  obtain ⟨hmem, hval, hwts⟩ := h.rest
  refine ⟨V.fr_step h.fr hfA hl hsp hx2, (kf 0x10 (by decide)).trans h.res,
    ⟨hx26, hx27, (kf 0x150 (by decide)).trans h.alloc.2.2⟩,
    ⟨busResult_keep h.result (by omega) hres fun c hc => nb c (hin c (by simp [hc])),
      fun c hc => hin c (by simp [hc]), (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.1⟩,
    ⟨evec_keep hmem (fun o ho => by
      simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons, List.not_mem_nil,
        or_false] at ho
      rw [ofNat_add2]; exact kf _ (by omega)) fun c hc => nb c (hin c (by simp [hc])), ?_, ?_⟩,
    LayoutsAt.keep h.layouts (by omega) fun x hx => ?_, hheap',
    V.okTr h.transcript h.fr.proof hA'.get hfA hl hsp, h.model, ?_, h.no_fail⟩
  · unfold vcapOf; rw [hk140, hkc0]
    rcases hval with h0 | ⟨_, h2, h3⟩
    · exact .inl h0
    · refine .inr ⟨fun c hc => hin c ?_, h2, h3⟩
      unfold vcapOf; rw [hk140, hkc0]; simp [hc]
  · refine ⟨evec_keep hwts.1 (fun o ho => ?_) fun c hc => nb c (hin c (by simp [hc])),
      (kf 0x2c0 (by decide)).trans hwts.2.1, by rw [kf 0x2c8 (by decide)]; exact hwts.2.2⟩
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons, List.not_mem_nil,
      or_false] at ho
    rw [ofNat_add2]; exact kf _ (by omega)
  · rcases hx with ⟨h1, h2⟩ | ⟨b, hb', h1, h2⟩
    · exact hkeep _ (by omega)
    · exact nb b (hin b (by simp [hb'])) x h1 h2
  · show (M.setMem A v).getMem (R0 .x10 + BitVec.ofNat 64 0 + BitVec.ofNat 64 0) = 4#64
    rw [show R0 .x10 + BitVec.ofNat 64 0 + BitVec.ofNat 64 0 = R0 .x10 by simp, hres _ (Nat.le_refl _) (by omega)]
    exact h.claims_cap

end

/-- A word stored at `top + c1` is not read back at `top + c2 ≠ top + c1`. -/
theorem okGs_ne {M : MachineState} {top c1 c2 v : Word} (h : c1 ≠ c2) :
    (M.setMem (top + c1) v).getMem (top + c2) = M.getMem (top + c2) :=
  MachineState.getMem_setMem_ne fun e => h (by simpa using e.symm)

set_option maxHeartbeats 220000 in -- one executor run over the `BusResult`'s header stores
set_option rv_sym.heap true in
/-- **Labels 3401 to 3433**: the claims', `bytecode_point`'s, the point's, the totals' and the forms' headers stored
at `sp + 0x3c0` (a `BusResult`), `memcpy`'s arguments set. -/
theorem okSt (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb bfm bt : List Hole} {Vb : Bcv} {tb : Model.TState} {fp0 fp1 : List E}
    {fs : List (List Form)} {ts : List E}
    (h : So1 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfm bt Vb tb fp0 fp1 fs ts)
    (hnf : ¬ VerifyBusBalanceFail l bc t)
    (hk : ∀ regs' m', regs' .x10 = R0 .x10 → regs' .x11 = spOf R0 + 0x3c0#64 → regs' .x12 = 120#64 →
      OkR env l bc t bs live0 τ0 R0 m0 live regs' m' (spOf R0 + 0x3c0#64) bL wb bm (bk ++ bb ++ bp ++ bfm ++ bt) Vb
        tb ⟨Vb.mid.claims l, Vb.bpoint l, Vb.mid.pt, fs, ts⟩ tb → Run p i Q ret top rest m0 6868 regs' m') :
    Run p i Q ret top rest m0 6802 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hstk := V.stk
  have hs := V.sp_toNat
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  have key : ∀ k : Word, 18446744073709551616 - 0x210 ≤ k.toNat → k.toNat < 18446744073709551616 - 0x198 →
      okFW R0 0x3c0 0x438 (top + k) := fun k h1 h2 => by
    unfold okFW; rw [BitVec.toNat_add]; omega
  have h10 : m.getMem (top + 18446744073709550144#64) = R0 .x10 := by
    rw [← h.sd.res, V.sp_eq, BitVec.add_assoc]; rfl
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [6868] with [hL]
  subst hP
  refine hk _ _ (by rw [Tactic.rf_get_x10]; exact h10) (by rw [Tactic.rf_get_x11, V.sp_eq, BitVec.add_assoc]; rfl)
    (by rw [Tactic.rf_get_x12]) (V.ok_st h hnf ?_ ?_ (by rw [Tactic.rf_get_x2, V.sp_eq]) (by rw [Tactic.rf_get_x26])
      (by rw [Tactic.rf_get_x27])) (by simp only [MachineState.code_setMem]; exact hcd)
  · iterate 15 refine FrameW.setMem ?_ (key _ (by decide) (by decide))
    exact FrameW.refl _ _
  · intro c c' hc
    simp only [okMoves, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals rw [V.sp_eq, BitVec.add_assoc, BitVec.add_assoc]
    all_goals simp (disch := decide) only [BitVec.reduceAdd, okGs_ne, MachineState.getMem_setMem_eq]

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.okSt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms okSt

set_option rv_sym.heap true in
/-- **Labels 3434 and 3435**: `memcpy(slot, sp + 0x3c0, 120)`. -/
theorem okMc (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nM : Nat}
    (hM : MemcpyGH env p L.memcpy.idx nM) (hnM : 0x5d0 + nM ≤ need) {bL wb bm brs : List Hole} {Vb : Bcv}
    {tb : Model.TState} {r : Model.BusResultRust} {tr : Model.TState}
    (hx10 : regs .x10 = R0 .x10) (hx11 : regs .x11 = spOf R0 + 0x3c0#64) (hx12 : regs .x12 = 120#64)
    (h : OkR env l bc t bs live0 τ0 R0 m0 live regs m (spOf R0 + 0x3c0#64) bL wb bm brs Vb tb r tr)
    (hk : ∀ regs' m', OkR env l bc t bs live0 τ0 R0 m0 live regs' m' (R0 .x10) bL wb bm brs Vb tb r tr →
      Run p i Q ret top rest m0 6872 regs' m') :
    Run p i Q ret top rest m0 6868 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hstk := V.stk
  have hs := V.sp_toNat
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [6872] with [hL, hnM] using [hM]
  all_goals subst hP
  all_goals obtain ⟨-, ⟨-, -, -, -, hd, hal, -⟩, -⟩ := V.pre
  all_goals rw [V.x2] at hd
  all_goals simp only [DstOk, GenF.Layouts.ResultBusResult.byteSize] at hd
  all_goals have hsl := V.slot_lt
  all_goals simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  all_goals have e0 := V.frame_toNat (c := 0x3c0) (by decide)
  all_goals have hwt := V.win.top_le
  all_goals have hsg := hw.stackLimit_ge
  all_goals have hlay := env.layout
  all_goals have hao := env.alloc_ok.2.2.1
  all_goals have hst := env.stat_le_stack
  · exact V.static h.fr.frame
  · rw [hx11, hx12, ← V.sp_eq]; right
    refine ⟨inWindow_iff.2 (.inr ⟨?_, ?_⟩), .inr ?_⟩ <;> (try simp only [BitVec.toNat_ofNat]) <;> rw [e0] <;> omega
  · rw [hx10, hx12, ← V.sp_eq]; simp only [BitVec.toNat_ofNat]; omega
  · rw [hx10, hx11, hx12, e0]; simp only [BitVec.toNat_ofNat]; omega
  · refine hk _ _ (V.ok_mc h (fun k hk => ?_) (fun a ha => hret1_14 a fun hw' => ha ?_)
      (by rw [Tactic.rf_get_x2, V.sp_eq]) (by rw [Tactic.rf_get_x26])
      (by rw [Tactic.rf_get_x27])) (hret1_18.trans hcd)
    · have := hret1_16 k (by rw [hx12]; simpa using hk)
      rwa [hx10, hx11] at this
    · rcases hw' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, by rw [V.sp_eq]; exact h2⟩
      · rw [hx10] at h1; rw [hx10, hx12] at h2
        simp only [BitVec.toNat_ofNat] at h2
        exact .inr ⟨by omega, by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega⟩

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.okMc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms okMc

set_option rv_sym.heap true in
/-- **Labels 3436 to 3447**: the sumcheck point (capacity four) freed, `used` lowered. -/
theorem okSlot (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL wb bm brs : List Hole}
    {Vb : Bcv} {tb : Model.TState} {r : Model.BusResultRust} {tr : Model.TState}
    (h : OkR env l bc t bs live0 τ0 R0 m0 live regs m (R0 .x10) bL wb bm brs Vb tb r tr)
    (hk : ∀ live' regs' m', OkOut env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bm brs Vb tb r tr →
      Run p i Q ret top rest m0 6896 regs' m') :
    Run p i Q ret top rest m0 6872 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hae := V.hae
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have hAW8 : allocW env + 8#64 = 0xa0002010#64 := by rw [hAW]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧ regs .x27 = 0xa0002010#64 :=
    ⟨h.fr.sp.trans V.sp_eq, h.alloc.1.trans hAW, h.alloc.2.1.trans hAW8⟩
  have k150 : m.getMem (top + 18446744073709550464#64) = 0xa0002010#64 := by
    rw [← hAW8, ← h.alloc.2.2, V.sp_eq, BitVec.add_assoc]; rfl
  have hst := V.static h.fr.frame
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have e0 : spOf R0 + 0xb0#64 = top + 18446744073709550304#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e8 : spOf R0 + 0xb8#64 = top + 18446744073709550312#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hz4 : m.getMem (top + 18446744073709550304#64) = 4#64 := e0 ▸ h.slot
  have hz' : (m.getMem (top + 18446744073709550304#64)).toNat ≠ 0 := by rw [hz4]; decide
  have hB : eBuf (m.getMem (spOf R0 + 0xb8#64)) (m.getMem (spOf R0 + 0xb0#64)).toNat =
      [⟨(m.getMem (top + 18446744073709550312#64)).toNat,
        alignSize (16 * (m.getMem (top + 18446744073709550304#64)).toNat)⟩] := by
    simp only [e0, e8, eBuf, vBuf, hz', ite_false]
  have hsh : (m.getMem (top + 18446744073709550304#64) <<< 4).toNat =
      16 * (m.getMem (top + 18446744073709550304#64)).toNat := by
    rw [hz4]; decide
  have hb : (⟨(m.getMem (top + 18446744073709550312#64)).toNat,
      alignSize (16 * (m.getMem (top + 18446744073709550304#64)).toNat)⟩ : Hole) ∈ live :=
    h.heap.perm.symm.subset (by unfold okOwn; rw [hB]; simp)
  obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
  have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
  have hA' := AllocAtS.intro hA
  rv_introT hR
  rv_symTH hp stop [6896] with [hL, hnD, k150] using [hgD]
  · exfalso; rw [hz4] at hc; exact absurd hc (by decide)
  · rw [hsh]
  · exact hk _ _ _ (h.free V hB hA hτg hτ hd hret1_14 (by rw [V.sp_eq]) hAW.symm hret1_18
      (by rw [Tactic.rf_get_x2, V.sp_eq]) (by rw [Tactic.rf_get_x26, hAW]) (by rw [Tactic.rf_get_x27, hAW8]))
      (MachineState.code_setMem.trans (hret1_19.trans hcd))

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.okSlot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms okSlot

/-- **Part B38**: `SOut` (label 3395) to `OkOut` (3448), the result `BusResult` the Model's. -/
theorem sOutOk (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nS nM nD : Nat}
    (hDS : DropSidesC env p L.dropGlueEnumerateIntoIteHf1b15719.idx nS) (hnS : 0x5d0 + nS ≤ need)
    (hM : MemcpyGH env p L.memcpy.idx nM) (hnM : 0x5d0 + nM ≤ need)
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb bp bm bk bb bfm bt : List Hole} {Vb : Bcv} {tb : Model.TState} {fp0 fp1 : List E}
    {fs : List (List Form)} {ts : List E}
    (h : SOut env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfm bt Vb tb fp0 fp1 fs ts)
    (hk : ∀ live' regs' m', OkOut env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bm (bk ++ bb ++ bp ++ bfm ++ bt)
      Vb tb ⟨Vb.mid.claims l, Vb.bpoint l, Vb.mid.pt, fs, ts⟩ tb → Run p i Q ret top rest m0 6896 regs' m') :
    Run p i Q ret top rest m0 6790 regs m :=
  sout_so1 V hDS hnS (okLens h.model.1).1 (okLens h.model.1).2 h fun _ _ _ h1 =>
    okSt V h1 (not_vbbFail h.model.1 h.model.2.1 h.model.2.2.1 h.early h.sides_ok) fun _ _ hx10 hx11 hx12 h2 =>
      okMc V hM hnM hx10 hx11 hx12 h2 fun _ _ h3 => okSlot V hDe hnD h3 hk

/-- **Parts B38 and B39**: `SOut` (label 3395) to the return. -/
theorem sOut (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nS nM nD nB : Nat}
    (hDS : DropSidesC env p L.dropGlueEnumerateIntoIteHf1b15719.idx nS) (hnS : 0x5d0 + nS ≤ need)
    (hM : MemcpyGH env p L.memcpy.idx nM) (hnM : 0x5d0 + nM ≤ need)
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    (hDB : DropBusLayoutC env p L.dropGlueBusLayout.idx nB) (hnB : 0x5d0 + nB ≤ need)
    {bL wb bp bm bk bb bfm bt : List Hole} {Vb : Bcv} {tb : Model.TState} {fp0 fp1 : List E}
    {fs : List (List Form)} {ts : List E}
    (h : SOut env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfm bt Vb tb fp0 fp1 fs ts) :
    Run p i Q ret top rest m0 6790 regs m :=
  sOutOk V hDS hnS hM hnM hDe hnD h fun _ _ _ h1 => okOut V hDe hnD hDB hnB h1

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.sOutOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sOutOk

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.sOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sOut

end Rv64mc.ProofF.Bus.VerifyBusBalance
