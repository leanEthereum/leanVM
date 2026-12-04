/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.POkFree

  **Part K of `verify_keccak`, the frees after the `Ok`** (labels 1128 to 1173, then 1028 to 1033 and the
  epilogue): the inputs' slot and `low` freed, the current and the first claim dropped
  (`drop_glue::<keccak::Claim>`), `lanes` and the segment's samples freed, and the return with `VkPost`'s `some`
  side: the openings in the result's slot owning their three new blocks.

  ## Main definitions

  * `OkW`: the `Ok` written, the invariant of the frees
  * `D1128`, `D1138`, `D1150`, `D1153`, `D1156`, `D1167`: the frees' cuts

  ## Main results

  * `post_ok`: the return's post from `OkW` and the openings' blocks alone in use
  * `ok_free`, `ok_drop`: a free, a claim's drop, keep `OkW`
  * `k1128`, `k1138`, `k1150`, `k1153`, `k1156`, `k1167`: the frees, to the return
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PCheck
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PLayer
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PPoint

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

/-! ## The `Ok` written -/

/-- **The `Ok` written**: the frame, `x23` the allocator, `x26` its hole list, the Model's `some` with the openings
at `t10` and no panic, the transcript at `t10`, the openings in the result's slot owning `bufs`, its first word not
the niche. -/
def OkW (X : Ctx) (V : Vals) (t10 : Model.TState) (bufs : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ r .x23 = allocA ∧ r .x26 = holesA ∧ ReqOk X ∧
    (Model.verifyKeccakRust X.shape X.inst X.output).run X.t = some (V.opening X, t10) ∧
    ¬ vkFail X.shape X.inst X.output X.t ∧ Tr X t10 M ∧ KeccakOpeningsAtH M X.res (V.opening X) bufs ∧
    M.getMem X.res ≠ errTag

/-- **The return's post** from `OkW`, the openings' blocks the only ones of the call still in use. -/
theorem post_ok {X : Ctx} (G : Geo X) {V : Vals} {t10 : Model.TState} {bufs : List Hole} {r : Reg → Word}
    {M : MachineState} (hO : OkW X V t10 bufs r M) (hH : Heap X bufs (vkP X.ls) M) :
    HeapPost X.env.alloc X.live [] X.τ (vkPR X.regs X.m)
      (VkPost X.env X.t X.bs X.inst X.output X.live [] X.τ X.regs X.m r M) M := by
  obtain ⟨-, -, -, hq, hrun, -, hTr, hK, hne⟩ := hO
  obtain ⟨⟨g, hat, -⟩, -, hbs, -⟩ := hH
  refine ⟨g, bufs ++ X.live, hat, ⟨fun b hb _ => List.mem_append_right _ hb, fun b hb hbl => ?_⟩, ?_⟩
  · rcases List.mem_append.1 hb with hb | hb
    · rw [vkPR_eq G hq]; exact (hbs b hb).2.1
    · exact absurd hb hbl
  · unfold VkPost
    rw [show shapeOf X.regs = X.shape from rfl, hrun]
    exact ⟨hne, ⟨bufs, List.Perm.refl _, fun b hb => (hbs b hb).1, hK, fun b hb => (hbs b hb).2.2⟩, hTr.1, hTr.2⟩

/-- **The openings kept** by a change missing their 88 bytes and their blocks. -/
theorem openings_keep {M M' : MachineState} {a : Word} {o : Model.KeccakOpenings} {bs : List Hole}
    {W : Word → Prop} (h : KeccakOpeningsAtH M a o bs) (hf : FrameW W M M') (ha : a.toNat + 88 ≤ 2 ^ 64)
    (hs : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + 88 → ¬ W x)
    (hb : ∀ b ∈ bs, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) :
    KeccakOpeningsAtH M' a o bs := by
  have t : ∀ j k : Nat, j + k < 88 → (a + BitVec.ofNat 64 j + BitVec.ofNat 64 k).toNat = a.toNat + j + k :=
    fun j k hjk => by
      rw [Rv64mc.toNat_add_ofNat (by rw [Rv64mc.toNat_add_ofNat (by omega)]; omega),
        Rv64mc.toNat_add_ofNat (by omega)]
  have hv : ∀ j, j + 24 ≤ 88 →
      ¬ W (a + BitVec.ofNat 64 j + BitVec.ofNat 64 GenF.Layouts.Vec.cap) ∧
      ¬ W (a + BitVec.ofNat 64 j + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) ∧
      ¬ W (a + BitVec.ofNat 64 j + BitVec.ofNat 64 GenF.Layouts.Vec.len) := fun j hj => by
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]
    exact ⟨hs _ (by rw [t j 0 (by omega)]; omega) (by rw [t j 0 (by omega)]; omega),
      hs _ (by rw [t j 8 (by omega)]; omega) (by rw [t j 8 (by omega)]; omega),
      hs _ (by rw [t j 16 (by omega)]; omega) (by rw [t j 16 (by omega)]; omega)⟩
  have hbb : ∀ {bs' : List Hole}, (∀ b ∈ bs', b ∈ bs) →
      ∀ b ∈ bs', ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x :=
    fun h' b hb' => hb b (h' b hb')
  obtain ⟨bp, bsl, bo, h1, h2, h3, rfl⟩ := h
  refine ⟨bp, bsl, bo, EVecAtH.keep h1 hf (hv _ (by decide)) (hbb fun b hb => by simp [hb]),
    EVecAtH.keep h2 hf (hv _ (by decide)) (hbb fun b hb => by simp [hb]), ?_, rfl⟩
  rcases ho : o.outputs with _ | ⟨pt, w⟩ <;> rw [ho] at h3 <;>
    simp only [GenF.Layouts.KeccakOpenings.outputs, GenF.Layouts.Vec.byteSize] at h3 ⊢
  · refine ⟨?_, h3.2⟩
    rw [hf _ (hs _ (by rw [Rv64mc.toNat_add_ofNat (by omega)]; omega)
      (by rw [Rv64mc.toNat_add_ofNat (by omega)]; omega))]
    exact h3.1
  · obtain ⟨h3, h4⟩ := h3
    refine ⟨EVecAtH.keep h3 hf (hv _ (by decide)) (hbb fun b hb => by simp [hb]), ?_⟩
    obtain ⟨w0, w1⟩ := h4
    simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1] at w0 w1 ⊢
    refine ⟨?_, ?_⟩
    · rw [hf _ (hs _ (by rw [t _ 0 (by decide)]; omega) (by rw [t _ 0 (by decide)]; omega))]; exact w0
    · rw [hf _ (hs _ (by rw [t _ 8 (by decide)]; omega) (by rw [t _ 8 (by decide)]; omega))]; exact w1

/-- The result's slot is outside a step's write set. -/
theorem res_notW {X : Ctx} (DG : Drops.Geo X) {lv : List Hole} {x : Word} (h1 : X.res.toNat ≤ x.toNat)
    (h2 : x.toNat < X.res.toNat + 88) : ¬ StepW X.env lv X.sp x := fun h => by
  have hres := DG.res
  have := DG.stk
  have := DG.room
  have := sp_toNat DG.top
  rcases DG.stepW h with h | h | h <;> omega

/-- **`OkW` kept by a step** at `sp` keeping the openings' blocks and the entry's. -/
theorem OkW.keep {X : Ctx} (G : Geo X) (DG : Drops.Geo X) {V : Vals} {t10 : Model.TState} {bufs lv : List Hole}
    {g : LHeap} {r r' : Reg → Word} {M M' : MachineState} (hO : OkW X V t10 bufs r M)
    (hg : GhostOk X.env.alloc g lv) (hb : ∀ c ∈ bufs, c ∈ lv) (hlv : ∀ c ∈ X.live, c ∈ lv)
    (hk : FrameW (StepW X.env lv X.sp) M M') (hc : M'.code = M.code) (h2 : r' .x2 = X.sp)
    (h23 : r' .x23 = allocA) (h26 : r' .x26 = holesA) : OkW X V t10 bufs r' M' := by
  obtain ⟨hFr, -, -, hq, hrun, hnf, hTr, hK, hne⟩ := hO
  have hres := DG.res
  refine ⟨Fr.keep_gen G hFr hk (fun a h => stepW_fr G (h.mono hlv (le_refl _))) hc h2, h23, h26, hq, hrun, hnf,
    tr_keep_step G DG hlv hTr hk, openings_keep hK hk (by omega) (fun x h1 h2 => res_notW DG h1 h2)
      (fun c hc x h1 h2 => DG.notW_blk hg (hb c hc) x h1 h2), ?_⟩
  rw [hk _ (res_notW DG (le_refl _) (by omega))]; exact hne

/-- **One free keeps `OkW`**: from the heap with `b` first, the site's `deallocate` frame and post at `m1` and the
`used` store, `OkW`, the heap without `b`, and a step's frame over the blocks left in use. -/
theorem ok_free {X : Ctx} (G : Geo X) (DG : Drops.Geo X) {V : Vals} {t10 : Model.TState} {bufs : List Hole}
    {b : Hole} {bs : List Hole} {δ : Nat} {r : Reg → Word} {M m1 : MachineState} {g : LHeap} {l' : HoleList}
    {used' : Nat} {v : Word} (hO : OkW X V t10 bufs r M) (hbs : ∀ c ∈ bufs, c ∈ bs) (hH : Heap X (b :: bs) δ M)
    (hat : AllocAt X.env.alloc M g (b :: bs ++ X.live)) (hhi : g.list.hi ≤ X.τ + δ)
    (hd : g.list.deallocate b.addr b.size = some l') (hf : FrameW (StepW X.env (bs ++ X.live) X.sp) M m1)
    (hc : m1.code = M.code) (hA : AllocAtS X.env (m1.setMem allocA v) ⟨l', used'⟩ (bs ++ X.live)) :
    (∀ r' : Reg → Word, r' .x2 = X.sp → r' .x23 = allocA → r' .x26 = holesA →
      OkW X V t10 bufs r' (m1.setMem allocA v)) ∧ Heap X bs δ (m1.setMem allocA v) ∧
      FrameW (StepW X.env (bs ++ X.live) X.sp) M (m1.setMem allocA v) := by
  obtain ⟨-, hnd, hbs', hlv⟩ := hH
  have hsA : StepW X.env (bs ++ X.live) X.sp allocA :=
    StepW.static (by rw [DG.hae]; decide) (by rw [DG.hae]; decide)
  have hf2 : FrameW (StepW X.env (bs ++ X.live) X.sp) M (m1.setMem allocA v) := hf.setMem hsA
  have hlv2 : ∀ c ∈ X.live, c ∈ bs ++ X.live := fun c hc => List.mem_append_right _ hc
  have hg := hA.get.1
  refine ⟨fun r' h2 h23 h26 => OkW.keep G DG hO hg (fun c hc => List.mem_append_left _ (hbs c hc)) hlv2 hf2
    (by rw [MachineState.code_setMem, hc]) h2 h23 h26,
    ⟨⟨_, hA.get, le_trans (free_hi hat.1 (List.mem_cons_self ..) hd) hhi⟩, hnd.of_cons,
      fun c hc => hbs' c (List.mem_cons_of_mem _ hc), fun c hc a ha => ?_⟩, hf2⟩
  simp only [Hole.Mem, Hole.stop] at ha
  exact (hf2 _ (DG.notW_blk hg (hlv2 c hc) a (by omega) (by omega))).trans (hlv c hc a (by
    simp only [Hole.Mem, Hole.stop]; omega))


/-- **`OkW` reads `x2`, `x23`, `x26`.** -/
theorem OkW.regs {X : Ctx} {V : Vals} {t10 : Model.TState} {bufs : List Hole} {r r' : Reg → Word}
    {M : MachineState} (h : OkW X V t10 bufs r M) (h2 : r' .x2 = X.sp) (h23 : r' .x23 = allocA)
    (h26 : r' .x26 = holesA) : OkW X V t10 bufs r' M := by
  obtain ⟨⟨hEnt, -, hr⟩, -, -, rest⟩ := h
  exact ⟨⟨hEnt, h2, hr⟩, h23, h26, rest⟩

theorem append_diff_self : ∀ (A B : List Hole), (A ++ B).diff A = B
  | [], B => by simp
  | a :: A, B => by rw [List.diff_cons, List.cons_append, List.erase_cons_head, append_diff_self A B]

/-- **A heap contract's write set at `sp` owning `bD`**, the blocks `bs` apart from `bD`, is a step's keeping
`bs`. -/
theorem heapW_step {X : Ctx} {bD bs : List Hole} {regs : Reg → Word} {m : MachineState} {a : Word}
    (h2 : regs .x2 = X.sp) (hap : ∀ c ∈ bs, c ∉ bD)
    (h : HeapW X.env (bD ++ bs) bD (fun _ _ _ => False) regs m a) : StepW X.env bs X.sp a := by
  rcases h with h | h | h | ⟨h1, h3, hp⟩
  · exact .inl (by rw [h2] at h; exact h)
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h3, fun ⟨c, hc, _, hm⟩ => hp ⟨c, List.mem_append_right _ hc, hap c hc, hm⟩⟩))

/-- **A claim's drop keeps `OkW`**: from the heap with the claim's blocks `bD` first, the drop's frame and post at
`m1`, `OkW`, the heap without `bD`, and a step's frame over the blocks left in use. -/
theorem ok_drop {X : Ctx} (G : Geo X) (DG : Drops.Geo X) {V : Vals} {t10 : Model.TState} {bufs bD bs : List Hole}
    {δ : Nat} {r regs : Reg → Word} {M m m1 : MachineState} (hO : OkW X V t10 bufs r M)
    (hbs : ∀ c ∈ bufs, c ∈ bs) (hH : Heap X (bD ++ bs) δ M)
    (hpost : HeapPost X.env.alloc (bD ++ bs ++ X.live) bD (X.τ + δ) 0
      (Drop.VecVecForm.DropPost (bD ++ bs ++ X.live) bD) m1)
    (hf : FrameW (HeapW X.env (bD ++ bs ++ X.live) bD (fun _ _ _ => False) regs m) M m1)
    (h2r : regs .x2 = X.sp) (hc : m1.code = M.code) :
    (∀ r' : Reg → Word, r' .x2 = X.sp → r' .x23 = allocA → r' .x26 = holesA → OkW X V t10 bufs r' m1) ∧
      Heap X bs δ m1 ∧ FrameW (StepW X.env (bs ++ X.live) X.sp) M m1 := by
  obtain ⟨⟨g, hat, hhi⟩, hnd, hown, hlv⟩ := hH
  rw [List.append_assoc] at hat hpost hf
  have hap : ∀ c ∈ bs ++ X.live, c ∉ bD := fun c hc hcD => by
    rcases List.mem_append.1 hc with hc | hc
    · exact List.disjoint_of_nodup_append hnd hcD hc
    · exact (hown c (List.mem_append_left _ hcD)).1 hc
  have hf' : FrameW (StepW X.env (bs ++ X.live) X.sp) M m1 := fun a ha => hf a fun h => ha (heapW_step h2r hap h)
  obtain ⟨h', live', hA', hr, hlive, -⟩ := hpost
  rw [append_diff_self] at hlive
  subst hlive
  have hbt : X.env.alloc.bottom ≤ X.env.alloc.top := by have := X.env.alloc_ok; unfold AllocEnv.Ok at this; omega
  have hhi2 : h'.list.hi ≤ X.τ + δ := by
    by_cases hroom : X.τ + δ + 0 ≤ X.env.alloc.top
    · have := PostRel.hi_le (τ := X.τ + δ) (D := 0) hat.1 hhi hA'.1 hr hroom
        (le_trans (by have := GhostOk.bottom_le_hi hat.1 hbt; have := hat.1.1; omega) hhi)
      omega
    · have h1 := hA'.1.2.2.1.hi_le_top
      have h2 := hA'.1.2.1
      omega
  have hlv2 : ∀ c ∈ X.live, c ∈ bs ++ X.live := fun c hc => List.mem_append_right _ hc
  have hg := hA'.1
  refine ⟨fun r' e2 e23 e26 => OkW.keep G DG hO hg (fun c hc => List.mem_append_left _ (hbs c hc)) hlv2 hf' hc
    e2 e23 e26, ⟨⟨h', hA', hhi2⟩, (List.nodup_append.1 hnd).2.1, fun c hc => hown c (List.mem_append_right _ hc),
    fun c hc a ha => ?_⟩, hf'⟩
  simp only [Hole.Mem, Hole.stop] at ha
  exact (hf' _ (DG.notW_blk hg (hlv2 c hc) a (by omega) (by omega))).trans (hlv c hc a (by
    simp only [Hole.Mem, Hole.stop]; omega))

/-! ## Label 1167: the segment's samples freed, the return -/

/-- **Label 1167, the segment's samples left** (`x8 = sbits`, `x9 = 16 sbits`). -/
def D1167 (X : Ctx) (V : Vals) (t10 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bufs, OkW X V t10 bufs r M ∧ Heap X (bS ++ bufs) (vkP X.ls) M ∧ SegB X M bS ∧ r .x8 = 1#64 ∧
    r .x9 = 16#64

set_option rv_sym.heap true in
/-- **Label 1167**: the segment's samples freed (through label 1028), the epilogue, the return. -/
theorem k1167 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals}
    {t10 : Model.TState} (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hk : Rets X p Q ret rest) {r : Reg → Word} {M : MachineState} (h : D1167 X V t10 r M) :
    AtO p i Q ret X.top rest 2334 r M := by
  obtain ⟨bS, bufs, hO, hH, ⟨hbS, h58, h78⟩, h8, h9⟩ := h
  have G := Geo.of he F hE
  have DG := Drops.Geo.of he F hO.1.1
  subst he
  have hroom := DG.room
  have hsp := sp_toNat DG.top
  have hal := DG.al
  have hwin := DG.win
  have hstkD : X.env.stackLimit.toNat + 80 ≤ X.sp.toNat := by omega
  have hWs : WindowsH X.env X.sp M := (hwin.after hO.1.2.2.2.2.2).callee (by omega)
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hp := F.hp
  have hL := F.hL
  have hae := DG.hae
  rcases hbS with ⟨h0, -⟩ | ⟨-, blk, rfl, hba, hbsz⟩
  · omega
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := blk) (lv := blk :: (bufs ++ X.live)) (List.mem_cons_self ..)
    (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (blk :: (bufs ++ X.live)) := AllocAtS.intro hat
  have hR := And.intro hO.1.2.1 (And.intro h8 (And.intro h9 (And.intro hO.2.2.1 hO.2.1)))
  replace hO : True → OkW X V t10 bufs r M := fun _ => hO
  replace G : True → Geo X := fun _ => G
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [186] through [2056] with [hL] using [hgD]
  · exact (hO trivial).1.2.2.2.2.1
  · rw [hae]; rfl
  · exact hba.symm
  any_goals decide
  · exact (hwin.after (hret1_19.trans (hO trivial).1.2.2.2.2.2)).noCodeAt (by decide) (by decide)
  obtain ⟨hO', hH', -⟩ := ok_free (G trivial) DG (hO trivial) (fun c hc => hc) hH hat hhi hd' hret1_14 hret1_19
    hret1_18
  exact ret93 rfl F hE hk (hO' _ rfl rfl rfl).1 (post_ok (G trivial) (hO' _ rfl rfl rfl) hH')

/-! ## Label 1156: `lanes` freed -/

/-- **Label 1156, `lanes` left** (its pointer in `x27`), then the segment's samples. -/
def D1156 (X : Ctx) (V : Vals) (t10 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bufs, OkW X V t10 bufs r M ∧ Heap X (bL ++ bS ++ bufs) (vkP X.ls) M ∧ LanesB X M bL ∧
    r .x27 = M.getMem (X.at_ 0xc0) ∧ SegB X M bS ∧ r .x8 = 1#64 ∧ r .x9 = 16#64

set_option rv_sym.heap true in
/-- **Label 1156**: `lanes` freed where it has a block, to 1167. -/
theorem k1156 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals}
    {t10 : Model.TState} (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hk : Rets X p Q ret rest) {r : Reg → Word} {M : MachineState} (h : D1156 X V t10 r M) :
    AtO p i Q ret X.top rest 2312 r M := by
  obtain ⟨bS, bL, bufs, hO, hH, ⟨es, hLV⟩, h27, hSB, h8, h9⟩ := h
  have G := Geo.of he F hE
  have DG := Drops.Geo.of he F hO.1.1
  subst he
  have hroom := DG.room
  have hsp := sp_toNat DG.top
  have hal := DG.al
  have hwin := DG.win
  have hstkD : X.env.stackLimit.toNat + 80 ≤ X.sp.toNat := by omega
  have hWs : WindowsH X.env X.sp M := (hwin.after hO.1.2.2.2.2.2).callee (by omega)
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hp := F.hp
  have hL := F.hL
  have hae := DG.hae
  have hEB := evec_eb hLV
  rw [show X.at_ (184 + 8) = X.at_ 0xc0 from rfl, ← h27] at hEB
  have hR := And.intro hO.1.2.1 (And.intro h8 (And.intro h9 (And.intro hO.2.2.1 (And.intro hO.2.1 h27))))
  by_cases h0 : M.getMem (X.at_ 0xb8) = 0#64
  · rw [h0] at hEB
    rw [eb_zero hEB] at hH
    have hH : Heap X (bS ++ bufs) (vkP X.ls) M := by simpa using hH
    replace hO : True → OkW X V t10 bufs r M := fun _ => hO
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [2334] with [hL]
    · exact k1167 rfl F hE hk ⟨bS, bufs, (hO trivial).regs rfl rfl rfl, hH, hSB, rfl, rfl⟩
    exact absurd h0 hc
  obtain ⟨blk, rfl, hba, hbsz⟩ := eb_one hEB h0
  have hH : Heap X (blk :: (bS ++ bufs)) (vkP X.ls) M := by simpa using hH
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := blk) (lv := blk :: (bS ++ bufs ++ X.live)) (List.mem_cons_self ..)
    (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (blk :: (bS ++ bufs ++ X.live)) := AllocAtS.intro hat
  replace hO : True → OkW X V t10 bufs r M := fun _ => hO
  replace G : True → Geo X := fun _ => G
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2334] with [hL] using [hgD]
  · exact absurd hc h0
  · exact (hO trivial).1.2.2.2.2.1
  · rw [hae]; rfl
  · exact hbsz.symm
  any_goals decide
  · exact (hwin.after (hret1_19.trans (hO trivial).1.2.2.2.2.2)).noCodeAt (by decide) (by decide)
  obtain ⟨hO', hH', hf2⟩ := ok_free (G trivial) DG (hO trivial) (fun c hc => List.mem_append_right _ hc) hH hat
    hhi hd' hret1_14 hret1_19 hret1_18
  exact k1167 rfl F hE hk ⟨bS, bufs, hO' _ rfl rfl rfl, hH', DG.segB hf2 hSB, rfl, rfl⟩

/-! ## Labels 1150 and 1153: the current claim and the first dropped -/

/-- **A drop's stop is `verify_keccak`'s**: no `Room` for nothing above `vkP` is none for `vkPR`. -/
theorem stop_drop {X : Ctx} (G : Geo X) {Q : State rvIsa → Prop} {p : Lprog (Op Reg) Reg} {regs : Reg → Word}
    {m : MachineState} (hq : ReqOk X) (hst : Stops X p Q) :
    ∀ (fr : Frame) (st : List Frame) (r' : rvIsa.Reg → Word) (m' : rvIsa.M),
      HeapStop X.env.alloc (X.τ + vkP X.ls) 0 regs m r' m' →
      rvIsa.accept p stmtCtx { «stack» := fr :: st, regs := r', m := m' } →
        Q { «stack» := fr :: st, regs := r', m := m' } := fun fr st r' m' hs hacc =>
  hst fr st r' m' ⟨hs.1, .inl fun h => hs.2 (by unfold Room at h ⊢; rw [vkPR_eq G hq] at h; omega)⟩ hacc

/-- **Label 1153, the first claim left** (at `0xd0`), then `lanes`, the segment's samples. -/
def D1153 (X : Ctx) (V : Vals) (t10 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bufs, OkW X V t10 bufs r M ∧ Heap X (bF ++ bL ++ bS ++ bufs) (vkP X.ls) M ∧ FirstB X M bF ∧
    LanesB X M bL ∧ r .x27 = M.getMem (X.at_ 0xc0) ∧ SegB X M bS ∧ r .x8 = 1#64 ∧ r .x9 = 16#64

set_option rv_sym.heap true in
/-- **Label 1153**: the first claim dropped, to 1156. -/
theorem k1153 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals}
    {t10 : Model.TState} (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hst : Stops X p Q) (hk : Rets X p Q ret rest) {r : Reg → Word} {M : MachineState} (h : D1153 X V t10 r M) :
    AtO p i Q ret X.top rest 2306 r M := by
  obtain ⟨bS, bL, bF, bufs, hO, hH, ⟨⟨c, hC⟩, -, -⟩, hLB, h27, hSB, h8, h9⟩ := h
  have G := Geo.of he F hE
  have DG := Drops.Geo.of he F hO.1.1
  subst he
  have hroom := F.room n.claimDrop (by simp [Needs.all])
  have hsp := sp_toNat DG.top
  have hal := DG.al
  have hwin := DG.win
  have hWs : WindowsH X.env X.sp M := (hwin.after hO.1.2.2.2.2.2).callee (by omega)
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hp := F.hp
  have hL := F.hL
  have hae := DG.hae
  have hCd := F.hCd
  simp only [List.append_assoc] at hH
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  have hR := And.intro hO.1.2.1 (And.intro h8 (And.intro h9 (And.intro hO.2.2.1 (And.intro hO.2.1 h27))))
  replace hO : True → OkW X V t10 bufs r M := fun _ => hO
  replace G : True → Geo X := fun _ => G
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2312] with [hL] using [hCd c bF (bF ++ (bL ++ (bS ++ bufs)) ++ X.live) bF (X.τ + vkP X.ls)]
  · exact (hO trivial).1.2.2.2.2.1
  · exact hC
  · have := (G trivial).hi
    left; rw [(G trivial).fr (by norm_num)]; simp only [GenF.Layouts.KeccakClaim.byteSize]; omega
  · exact (List.nodup_append.1 hnd).1
  · exact fun b hb => hb
  · exact ⟨g, hat, fun b hb => List.mem_append_left _ (List.mem_append_left _ hb), hhi⟩
  · exact stop_drop (G trivial) (hO trivial).2.2.2.1 hst
  obtain ⟨hO', hH', hf2⟩ := ok_drop (G trivial) DG (hO trivial) (bs := bL ++ (bS ++ bufs))
    (fun c hc => by simp [hc]) hH hret1_16 hret1_14 rfl hret1_17
  have hg := hH'.1.choose_spec.1.1
  refine k1156 rfl F hE hk ⟨bS, bL, bufs, hO' _ rfl rfl rfl, by simpa only [List.append_assoc] using hH',
    DG.lanesB hg (fun c hc => by simp [hc]) hf2 hLB, (Tactic.rf_get_x27 ..).trans (DG.slot hf2 (by norm_num)).symm,
    DG.segB hf2 hSB, rfl, rfl⟩

/-- **Label 1150, the current claim left** (at `0x128`), then the first, `lanes`, the segment's samples. -/
def D1150 (X : Ctx) (V : Vals) (t10 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bufs, OkW X V t10 bufs r M ∧ Heap X (bC ++ bF ++ bL ++ bS ++ bufs) (vkP X.ls) M ∧ CurB X M bC ∧
    FirstB X M bF ∧ LanesB X M bL ∧ r .x27 = M.getMem (X.at_ 0xc0) ∧ SegB X M bS ∧ r .x8 = 1#64 ∧ r .x9 = 16#64

set_option rv_sym.heap true in
/-- **Label 1150**: the current claim dropped, to 1153. -/
theorem k1150 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals}
    {t10 : Model.TState} (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hst : Stops X p Q) (hk : Rets X p Q ret rest) {r : Reg → Word} {M : MachineState} (h : D1150 X V t10 r M) :
    AtO p i Q ret X.top rest 2300 r M := by
  obtain ⟨bS, bL, bF, bC, bufs, hO, hH, ⟨c, hC⟩, hFB, hLB, h27, hSB, h8, h9⟩ := h
  have G := Geo.of he F hE
  have DG := Drops.Geo.of he F hO.1.1
  subst he
  have hroom := F.room n.claimDrop (by simp [Needs.all])
  have hsp := sp_toNat DG.top
  have hal := DG.al
  have hwin := DG.win
  have hWs : WindowsH X.env X.sp M := (hwin.after hO.1.2.2.2.2.2).callee (by omega)
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hp := F.hp
  have hL := F.hL
  have hae := DG.hae
  have hCd := F.hCd
  simp only [List.append_assoc] at hH
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  have hR := And.intro hO.1.2.1 (And.intro h8 (And.intro h9 (And.intro hO.2.2.1 (And.intro hO.2.1 h27))))
  replace hO : True → OkW X V t10 bufs r M := fun _ => hO
  replace G : True → Geo X := fun _ => G
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2306] with [hL]
    using [hCd c bC (bC ++ (bF ++ (bL ++ (bS ++ bufs))) ++ X.live) bC (X.τ + vkP X.ls)]
  · exact (hO trivial).1.2.2.2.2.1
  · exact hC
  · have := (G trivial).hi
    left; rw [(G trivial).fr (by norm_num)]; simp only [GenF.Layouts.KeccakClaim.byteSize]; omega
  · exact (List.nodup_append.1 hnd).1
  · exact fun b hb => hb
  · exact ⟨g, hat, fun b hb => List.mem_append_left _ (List.mem_append_left _ hb), hhi⟩
  · exact stop_drop (G trivial) (hO trivial).2.2.2.1 hst
  obtain ⟨hO', hH', hf2⟩ := ok_drop (G trivial) DG (hO trivial) (bs := bF ++ (bL ++ (bS ++ bufs)))
    (fun c hc => by simp [hc]) hH hret1_16 hret1_14 rfl hret1_17
  have hg := hH'.1.choose_spec.1.1
  refine k1153 rfl F hE hst hk ⟨bS, bL, bF, bufs, hO' _ rfl rfl rfl, by simpa only [List.append_assoc] using hH',
    DG.firstB hg (fun c hc => by simp [hc]) hf2 hFB, DG.lanesB hg (fun c hc => by simp [hc]) hf2 hLB,
    (Tactic.rf_get_x27 ..).trans (DG.slot hf2 (by norm_num)).symm, DG.segB hf2 hSB, rfl, rfl⟩

/-! ## Labels 1128 and 1138: the inputs' slot and `low` freed -/

/-- **Label 1138, `low` left** (`x18` its capacity, `0x80` its pointer), then the claims, `lanes`, the segment's. -/
def D1138 (X : Ctx) (V : Vals) (t10 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bLow bufs, OkW X V t10 bufs r M ∧ Heap X (bLow ++ bC ++ bF ++ bL ++ bS ++ bufs) (vkP X.ls) M ∧
    EB (M.getMem (X.at_ 0x80)) (r .x18) bLow ∧ CurB X M bC ∧ FirstB X M bF ∧ LanesB X M bL ∧
    r .x27 = M.getMem (X.at_ 0xc0) ∧ SegB X M bS

set_option maxHeartbeats 404000 in -- one executor run: the conditional free and its allocator site
set_option rv_sym.heap true in
/-- **Label 1138**: the segment's numbers loaded, `low` freed where it has a block, to 1150. -/
theorem k1138 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals}
    {t10 : Model.TState} (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hst : Stops X p Q) (hk : Rets X p Q ret rest) {r : Reg → Word} {M : MachineState} (h : D1138 X V t10 r M) :
    AtO p i Q ret X.top rest 2276 r M := by
  obtain ⟨bS, bL, bF, bC, bLow, bufs, hO, hH, hEB, hCB, hFB, hLB, h27, hSB⟩ := h
  have G := Geo.of he F hE
  have DG := Drops.Geo.of he F hO.1.1
  subst he
  have hroom := DG.room
  have hsp := sp_toNat DG.top
  have hal := DG.al
  have hwin := DG.win
  have hstkD : X.env.stackLimit.toNat + 80 ≤ X.sp.toNat := by omega
  have hWs : WindowsH X.env X.sp M := (hwin.after hO.1.2.2.2.2.2).callee (by omega)
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hp := F.hp
  have hL := F.hL
  have hae := DG.hae
  have hR := And.intro hO.1.2.1 (And.intro hO.2.2.1 (And.intro hO.2.1 h27))
  by_cases h0 : r .x18 = 0#64
  · rw [h0] at hEB
    rw [eb_zero hEB] at hH
    have hH : Heap X (bC ++ bF ++ bL ++ bS ++ bufs) (vkP X.ls) M := by simpa using hH
    replace hO : True → OkW X V t10 bufs r M := fun _ => hO
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [2300] with [hL, h0]
    · refine k1150 (V := V) (t10 := t10) rfl F hE hst hk ⟨bS, bL, bF, bC, bufs, (hO trivial).regs rfl rfl rfl, hH,
        hCB, hFB, hLB, Tactic.rf_get_x27 .., hSB, ?_, ?_⟩
      · exact (Tactic.rf_get_x8 ..).trans hSB.2.2
      · exact (Tactic.rf_get_x9 ..).trans hSB.2.1
    · exact absurd h0 hc
  obtain ⟨blk, rfl, hba, hbsz⟩ := eb_one hEB h0
  have hH : Heap X (blk :: (bC ++ bF ++ bL ++ bS ++ bufs)) (vkP X.ls) M := by simpa using hH
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := blk) (lv := blk :: (bC ++ bF ++ bL ++ bS ++ bufs ++ X.live))
    (List.mem_cons_self ..) (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (blk :: (bC ++ bF ++ bL ++ bS ++ bufs ++ X.live)) := AllocAtS.intro hat
  replace hO : True → OkW X V t10 bufs r M := fun _ => hO
  replace G : True → Geo X := fun _ => G
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2300] with [hL, h0] using [hgD]
  · exact absurd hc h0
  · exact (hO trivial).1.2.2.2.2.1
  · rw [hae]; rfl
  · exact hba.symm
  any_goals decide
  · exact (hwin.after (hret1_19.trans (hO trivial).1.2.2.2.2.2)).noCodeAt (by decide) (by decide)
  obtain ⟨hO', hH', hf2⟩ := ok_free (G trivial) DG (hO trivial) (fun c hc => List.mem_append_right _ hc) hH hat
    hhi hd' hret1_14 hret1_19 hret1_18
  have hg := hH'.1.choose_spec.1.1
  obtain ⟨c, hC⟩ := hCB
  refine k1150 (V := V) (t10 := t10) rfl F hE hst hk ⟨bS, bL, bF, bC, bufs, hO' _ rfl rfl rfl, hH',
    ⟨c, DG.claim hg (fun c hc => by simp [hc]) hf2 (by norm_num) hC⟩, DG.firstB hg (fun c hc => by simp [hc]) hf2 hFB,
    DG.lanesB hg (fun c hc => by simp [hc]) hf2 hLB, (Tactic.rf_get_x27 ..).trans (DG.slot hf2 (by norm_num)).symm,
    DG.segB hf2 hSB, ?_, ?_⟩
  · exact (Tactic.rf_get_x8 ..).trans hSB.2.2
  · exact (Tactic.rf_get_x9 ..).trans hSB.2.1

/-- **Label 1128, the inputs' slot left** (`x19` its capacity, `x9` its pointer), then `low`, the claims, `lanes`,
the segment's samples. -/
def D1128 (X : Ctx) (V : Vals) (t10 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bLow bIs bufs, OkW X V t10 bufs r M ∧
    Heap X (bIs ++ bLow ++ bC ++ bF ++ bL ++ bS ++ bufs) (vkP X.ls) M ∧ EB (r .x9) (r .x19) bIs ∧
    EB (M.getMem (X.at_ 0x80)) (r .x18) bLow ∧ CurB X M bC ∧ FirstB X M bF ∧ LanesB X M bL ∧
    r .x27 = M.getMem (X.at_ 0xc0) ∧ SegB X M bS

set_option rv_sym.heap true in
/-- **Label 1128**: the inputs' slot freed where it has a block, to 1138. -/
theorem k1128 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals}
    {t10 : Model.TState} (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hst : Stops X p Q) (hk : Rets X p Q ret rest) {r : Reg → Word} {M : MachineState} (h : D1128 X V t10 r M) :
    AtO p i Q ret X.top rest 2256 r M := by
  obtain ⟨bS, bL, bF, bC, bLow, bIs, bufs, hO, hH, hEB, hLow, hCB, hFB, hLB, h27, hSB⟩ := h
  have G := Geo.of he F hE
  have DG := Drops.Geo.of he F hO.1.1
  subst he
  have hroom := DG.room
  have hsp := sp_toNat DG.top
  have hal := DG.al
  have hwin := DG.win
  have hstkD : X.env.stackLimit.toNat + 80 ≤ X.sp.toNat := by omega
  have hWs : WindowsH X.env X.sp M := (hwin.after hO.1.2.2.2.2.2).callee (by omega)
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hp := F.hp
  have hL := F.hL
  have hae := DG.hae
  have hR := And.intro hO.1.2.1 (And.intro hO.2.2.1 (And.intro hO.2.1 h27))
  by_cases h0 : r .x19 = 0#64
  · rw [h0] at hEB
    rw [eb_zero hEB] at hH
    have hH : Heap X (bLow ++ bC ++ bF ++ bL ++ bS ++ bufs) (vkP X.ls) M := by simpa using hH
    replace hO : True → OkW X V t10 bufs r M := fun _ => hO
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [2276] with [hL, h0]
    · exact k1138 (V := V) (t10 := t10) rfl F hE hst hk ⟨bS, bL, bF, bC, bLow, bufs, (hO trivial).regs rfl rfl rfl,
        hH, hLow, hCB, hFB, hLB, Tactic.rf_get_x27 .., hSB⟩
    · exact absurd h0 hc
  obtain ⟨blk, rfl, hba, hbsz⟩ := eb_one hEB h0
  have hH : Heap X (blk :: (bLow ++ bC ++ bF ++ bL ++ bS ++ bufs)) (vkP X.ls) M := by simpa using hH
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := blk) (lv := blk :: (bLow ++ bC ++ bF ++ bL ++ bS ++ bufs ++ X.live))
    (List.mem_cons_self ..) (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (blk :: (bLow ++ bC ++ bF ++ bL ++ bS ++ bufs ++ X.live)) := AllocAtS.intro hat
  replace hO : True → OkW X V t10 bufs r M := fun _ => hO
  replace G : True → Geo X := fun _ => G
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2276] with [hL, h0] using [hgD]
  · exact absurd hc h0
  · exact (hO trivial).1.2.2.2.2.1
  · rw [hae]; rfl
  any_goals decide
  · exact (hwin.after (hret1_19.trans (hO trivial).1.2.2.2.2.2)).noCodeAt (by decide) (by decide)
  obtain ⟨hO', hH', hf2⟩ := ok_free (G trivial) DG (hO trivial) (fun c hc => List.mem_append_right _ hc) hH hat
    hhi hd' hret1_14 hret1_19 hret1_18
  have hg := hH'.1.choose_spec.1.1
  obtain ⟨c, hC⟩ := hCB
  refine k1138 (V := V) (t10 := t10) rfl F hE hst hk ⟨bS, bL, bF, bC, bLow, bufs, hO' _ rfl rfl rfl, hH', ?_,
    ⟨c, DG.claim hg (fun c hc => by simp [hc]) hf2 (by norm_num) hC⟩, DG.firstB hg (fun c hc => by simp [hc]) hf2 hFB,
    DG.lanesB hg (fun c hc => by simp [hc]) hf2 hLB, (Tactic.rf_get_x27 ..).trans (DG.slot hf2 (by norm_num)).symm,
    DG.segB hf2 hSB⟩
  rw [DG.slot hf2 (by norm_num)]; exact hLow

end Rv64mc.ProofF.Keccak.VerifyKeccak
