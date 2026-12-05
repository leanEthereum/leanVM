/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideSelR5

  **Part B32's exits** (wave B2), labels 2863 to 2879: from `P4` to the block loop's head `BInv` at block `0`, or
  to `Sum` (label 3320) when side `k` has no block.

  ## Main results

  * `WtsKept`: records `k` to `2`'s weights kept by every memory agreeing with the side loop's off `Wr32`
  * `wtsKept_of`, `wtsKept_sinv`: `WtsKept` from the weights' locations, and so from `SInv`'s records
  * `Vx.kc_mk`: what the side loop keeps, from a state of part B32
  * `Vx.p4_exit`, `Vx.exit_heap`: `P4` after the exit's frame stores, the block loop's blocks and budget
  * `Vx.sum_mk`, `Vx.binv_mk`: `Sum` and `BInv 0` from `P4`
  * `Vx.b32_exit`, `Vx.b32`: labels 2863 to 2879, and part B32 from `SInv k`
  * `Vx.b32_step`: `Vx.b32` in the shape of `side_step`'s premise `b32`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideSelR4
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.B31Base

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Shared.Contracts (DotC)
open Rv64mc.ProofF.Bus.Selectors Rv64mc.ProofF.Bus.Shifted

/-- **The weights of records `k` to `2` kept** by every memory that agrees with `mC` off `Wr32` and on `liveC`'s
blocks and keeps the static data: what the exits read the weights through, from `RecordAt`'s locations (`wloc`). -/
def WtsKept (env : EnvH) (l : Model.LayoutRust) (R0 : Reg → Word) (V : Bcv) (fp0 fp1 : List E) (k : Nat)
    (liveC : List Hole) (mC : MachineState) : Prop :=
  ∀ i, k ≤ i → i < 3 → ∀ M, Agr R0 liveC Wr32 mC M → env.Static M →
    EsAt M (mC.getMem (recA R0 i + 48#64)) (sideArgs l V.mid.w V.mid.b fp0 fp1 i).2.2.2.1

/-- **A `Vec<E>`'s blocks are its buffer**, at its pointer, of its capacity. -/
theorem evec_eBuf {M : MachineState} {a : Word} {es : List (Word × Word)} {bs : List Hole} (h : EVecAtH M a es bs) :
    bs = eBuf (M.getMem (a + 8#64)) (M.getMem a).toNat := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, -, -, hcl, -, hb, hel, he, rfl⟩ := h
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, BitVec.add_zero] at hc hp
  have hebs : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact (he j (hel ▸ hj) hj).2
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hp, hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl, hebs,
    List.append_nil]
  rcases hb with ⟨h0, rfl⟩ | ⟨h0, b, rfl, hba, hbs⟩
  · simp only [GenF.Layouts.E.byteSize] at h0
    simp [eBuf, vBuf, show cap = 0 by omega]
  · simp only [GenF.Layouts.E.byteSize] at h0 hbs
    cases b
    simp only at hba hbs
    simp [eBuf, vBuf, show cap ≠ 0 by omega, hba, hbs]

/-- `Rest` over more blocks in use. -/
theorem rest_mono {l : Model.LayoutRust} {R0 : Reg → Word} {lv lv' : List Hole} {M : MachineState}
    {wb bp bm bk bb : List Hole} {B : Bcv}
    (h : Rest l R0 lv M wb bp bm bk bb B) (hs : ∀ b ∈ lv, b ∈ lv') : Rest l R0 lv' M wb bp bm bk bb B := by
  have bl : ∀ {p : Word} {n c : Nat}, BufLive lv p n c → BufLive lv' p n c := fun h =>
    h.imp id fun ⟨a, b, c⟩ => ⟨fun x hx => hs x (a x hx), b, c⟩
  obtain ⟨⟨hw, hp, hv1, hv2⟩, hm, ⟨hc1, hc2, hc3⟩, ⟨hs1, hs2, hs3⟩, hb, hvl⟩ := h
  exact ⟨⟨hw, hp, bl hv1, hv2⟩, hm, ⟨hc1, hc2, fun b hb => hs b (hc3 b hb)⟩, ⟨hs1, bl hs2, hs3⟩, hb, hvl⟩

/-- A frame word outside `Wr32`. -/
theorem nWr {c : Nat} (h1 : c < 0x4c8) (h2 : c ∉ wr32L) : ¬ Wr32 c := fun hw => by
  rcases hw with hw | hw
  · exact h2 hw
  · omega

/-- **The records from `k + 1` kept** by an agreeing memory that keeps their weights. -/
theorem recs_keep {env : EnvH} {l : Model.LayoutRust} {R0 : Reg → Word} {m0 mC M : MachineState} {w : List E} {b : E}
    {fp0 fp1 : List E} {k : Nat} {bfs : List (List Hole)} {liveC : List Hole}
    (h : RecordsAt env l R0 m0 mC w b fp0 fp1 k bfs) (ag : Agr R0 liveC Wr32 mC M)
    (hb : ∀ x ∈ bfs.flatten, x ∈ liveC)
    (hw : ∀ i, k + 1 ≤ i → i < 3 → EsAt M (mC.getMem (recA R0 i + 48#64)) (sideArgs l w b fp0 fp1 i).2.2.2.1) :
    RecordsAt env l R0 m0 M w b fp0 fp1 (k + 1) bfs.tail := by
  obtain ⟨h3, hl, hr⟩ := h
  refine ⟨(ag.word (c := 0x3c8) (by decide) (by decide)).trans h3, by rw [List.length_tail, hl]; omega,
    fun i hi => ?_⟩
  have hi' : i + 1 < bfs.length := by rw [List.length_tail] at hi; omega
  have e : k + (i + 1) = k + 1 + i := by omega
  have hR := hr (i + 1) hi'
  rw [e] at hR
  rw [List.getElem_tail]
  have hk : k + 1 + i < 3 := by rw [List.length_tail, hl] at hi; omega
  have nw : ∀ o, o < 80 → ¬ Wr32 (0x3d0 + 80 * (k + 1 + i) + o) := fun o ho =>
    nWr (by omega) (by simp only [wr32L, List.mem_cons, List.not_mem_nil, or_false]; omega)
  have wo : ∀ o, o + 8 ≤ 80 → M.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * (k + 1 + i)) + BitVec.ofNat 64 o) =
      mC.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * (k + 1 + i)) + BitVec.ofNat 64 o) := fun o ho => by
    rw [ofNat_add2]; exact ag.word (by omega) (nw o (by omega))
  obtain ⟨hv, h0, h24, h32, h40, h56, hes, hsb, hl01, hl2⟩ := hR
  have hbi : ∀ x ∈ bfs[i + 1], x ∈ liveC := fun x hx => hb x (List.mem_flatten.2 ⟨_, List.getElem_mem _, hx⟩)
  refine ⟨evec_keep hv (ag.hk (by omega) ⟨nw 0 (by omega), nw 8 (by omega), nw 16 (by omega)⟩) (ag.blk hbi),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hi2 => ?_, fun hi2 => ?_⟩
  · exact (ag.word (by omega) (nw 0 (by omega))).trans h0
  · exact (wo 24 (by omega)).trans h24
  · exact (wo 32 (by omega)).trans h32
  · exact (wo 40 (by omega)).trans h40
  · exact (wo 56 (by omega)).trans h56
  · rw [wo 48 (by omega)]; exact hw _ (by omega) hk
  · rw [wo 64 (by omega), wo 72 (by omega)]; exact hsb
  · rw [wo 48 (by omega), hl01 hi2]; exact (ag.word (c := 0x2c8) (by decide) (nWr (by decide) (by decide))).symm
  · rw [wo 48 (by omega)]; exact hl2 hi2

/-- **A `Vec<E>`'s elements** from its pointer word. -/
theorem evec_esAt {M : MachineState} {a : Word} {es : List E} {bs : List Hole}
    (h : EVecAtH M a (es.map Model.limbs) bs) : EsAt M (M.getMem (a + 8#64)) es := by
  obtain ⟨cap, ptr, buf, ebs, -, hp, -, -, -, -, -, he, hel, -⟩ := h
  intro k hk
  have := (hel k (by simpa using hk) (by simp at he; omega)).1
  rw [show a + 8#64 = a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr from rfl, hp]
  simpa [GenF.Layouts.E.byteSize] using this

/-- **`WtsKept` from the weights' locations**: records `k` to `1` point at the weights' buffer, owned by `wb` among
`liveC`'s blocks, and record `2`'s weights are read from every memory that keeps the static data. -/
theorem wtsKept_of {env : EnvH} {l : Model.LayoutRust} {R0 : Reg → Word} {liveC : List Hole} {mC : MachineState}
    {wb bp bm bk bb : List Hole} {B : Bcv} {fp0 fp1 : List E} {k : Nat}
    (hR : Rest l R0 liveC mC wb bp bm bk bb B) (hwb : ∀ b ∈ wb, b ∈ liveC)
    (h01 : ∀ i, k ≤ i → i < 2 → mC.getMem (recA R0 i + 48#64) = mC.getMem (spOf R0 + 0x2c8#64))
    (h2 : ∀ M, env.Static M → EsAt M (mC.getMem (recA R0 2 + 48#64)) (sideArgs l B.mid.w B.mid.b fp0 fp1 2).2.2.2.1) :
    WtsKept env l R0 B fp0 fp1 k liveC mC := by
  intro i hki hi3 M ag hst
  rcases (by omega : i < 2 ∨ i = 2) with hi | rfl
  · have hW := evec_keep hR.kept.weights.1 (ag.hk (by decide) ⟨nWr (by decide) (by decide),
      nWr (by decide) (by decide), nWr (by decide) (by decide)⟩) (ag.blk hwb)
    have hE := evec_esAt hW
    rw [BitVec.add_assoc, show (0x2c0#64 : Word) + 8#64 = BitVec.ofNat 64 0x2c8 from rfl,
      ag.word (by decide) (nWr (by decide) (by decide))] at hE
    rw [h01 i hki hi]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact hE
  · exact h2 M hst

/-- **`WtsKept` at `SInv`**, from its records' weights' locations (`RecordAt`'s last two conjuncts). -/
theorem wtsKept_sinv {env : EnvH} {l : Model.LayoutRust} {t : Model.TState} {bs live0 : List Hole} {R0 : Reg → Word}
    {m0 : MachineState} {τ0 : Nat} {liveC : List Hole} {regsC : Reg → Word} {mC : MachineState}
    {bc : Model.BytecodeRust} {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E}
    (h : SInv env l t bs live0 R0 m0 τ0 liveC regsC mC bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts) :
    WtsKept env l R0 B fp0 fp1 k liveC mC := by
  have hk3 := h.model.2
  have loc : ∀ i, k ≤ i → i < 3 →
      (i < 2 → mC.getMem (recA R0 i + 48#64) = mC.getMem (spOf R0 + 0x2c8#64)) ∧
      (i = 2 → ∀ M, env.Static M → EsAt M (mC.getMem (recA R0 i + 48#64))
        (sideArgs l B.mid.w B.mid.b fp0 fp1 i).2.2.2.1) := fun i hki hi => by
    have hR := h.records.2.2 (i - k) (by rw [h.records.2.1]; omega)
    rw [show k + (i - k) = i by omega] at hR
    obtain ⟨-, -, -, -, -, -, -, -, h1, h2⟩ := hR
    exact ⟨h1, fun h => (h2 h).2.2⟩
  exact wtsKept_of h.rest (fun b hb => h.heap.perm.symm.subset (List.mem_append_left _
    (restOwn_sub b (by simp [restOwn, hb])))) (fun i hki hi => (loc i hki (by omega)).1 hi)
    ((loc 2 (by omega) (by omega)).2 rfl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

variable (env : EnvH) (l : Model.LayoutRust) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole)
  (regs : Reg → Word) (m : MachineState) in
/-- **What every exit of part B32 keeps of `SInv`**: the side loop's head, the records from `k + 1` (owning
`bfs.tail`), the layouts, `Rest`, the forms, the totals. -/
structure Kc (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm bt : List Hole) (V : Bcv)
    (fp0 fp1 : List E) (k : Nat) (fs : List (List Form)) (ts : List E) : Prop where
  sd : SideHd env R0 m0 regs m l
  records : RecordsAt env l R0 m0 m V.mid.w V.mid.b fp0 fp1 (k + 1) bfs.tail
  layouts : LayoutsAt l (spOf R0) m bL
  rest : Rest l R0 live m wb bp bm bk bb V
  forms : FormsAt l R0 live m fs (fcAt l k).2 bfm
  totals : TotalsAt R0 m ts bt

/-- **`Kc` from a state of part B32.** -/
theorem Vx.kc_mk (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {own : List Hole} {D : Nat}
    (G : Gs env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      own D) :
    Kc env l R0 m0 live regs m bL wb bp bm bk bb bfs bfm bt B fp0 fp1 k fs ts := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have sb := G.sub
  have ag := G.agr
  have hmod := G.h.model.1
  have w : ∀ c, c < 0x4c8 → c ∉ wr32L → m.getMem (spOf R0 + BitVec.ofNat 64 c) =
      mC.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c h1 h2 => ag.word (by omega) (nWr h1 h2)
  have hown : ∀ x ∈ sideOwn bL wb bp bm bk bb bfs bfm bt R0 mC, x ∈ liveC := sb.2.1
  have hW := wtsKept_sinv G.h
  refine ⟨⟨(w 0x10 (by decide) (by decide)).trans G.h.sd.res, G.alloc,
      ⟨(w 0x128 (by decide) (by decide)).trans G.h.sd.tables.1, (w 0x130 (by decide) (by decide)).trans
        G.h.sd.tables.2⟩,
      ⟨(w 0x68 (by decide) (by decide)).trans G.h.sd.alloc_slots.1,
        (w 0x150 (by decide) (by decide)).trans G.h.sd.alloc_slots.2⟩⟩,
    recs_keep G.h.records ag (fun x hx => hown x (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hx)))) (fun j hj hj3 => hW j (by omega) hj3 m ag (V.static G.fr.frame)),
    LayoutsAt.keep G.h.layouts (by omega) fun x hx => ?_, ?_, ?_,
    TotalsAt.keep G.h.totals ag ⟨nWr (by decide) (by decide), nWr (by decide) (by decide),
      nWr (by decide) (by decide)⟩ (fun x hx => hown x (List.mem_append_right _ hx))⟩
  · rcases hx with ⟨h1, h2⟩ | ⟨b, hb', h1, h2⟩
    · have ex : x = spOf R0 + BitVec.ofNat 64 (x.toNat - (spOf R0).toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [V.frame_toNat (by omega)]; omega
      rw [ex]; exact ag.word (by omega) (nWr (by omega) (by
        simp only [wr32L, List.mem_cons, List.not_mem_nil, or_false]; omega))
    · exact ag.2 b (hown b (by simp [sideOwn, bpOwn, clOwn, hb'])) x h1 h2
  · obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := G.h.heap.budget
    exact rest_mono (G.h.rest.keep hA (by rw [(chkd_lens hmod.1).1]) (by rw [(chkd_lens hmod.1).2.1]) ag
      (fun c hc => nWr (by simp [restOffs] at hc; omega) (by simp [restOffs, wr32L] at hc ⊢; omega))
      (fun b hb => hown b (restOwn_sub b hb))).1 sb.1
  · have hbfm : ∀ x ∈ bfm, x ∈ liveC := fun x hx => hown x (List.mem_append_left _ (List.mem_append_right _ hx))
    have hsh := (shp_sidesTo hmod.2.2.2).1
    have hfc := (shp_fcAt l k).2
    refine ⟨⟨formVecs_keep G.h.forms.forms.1 (ag.hk (by decide) ⟨nWr (by decide) (by decide),
      nWr (by decide) (by decide), nWr (by decide) (by decide)⟩) (ag.blk hbfm), fun x hx => sb.1 x (hbfm x hx),
      (w 0x3a8 (by decide) (by decide)).trans G.h.forms.forms.2.2⟩, ?_⟩
    refine B31.b31_capsKeep G.h.forms.forms.1 G.h.forms.caps (by rw [hfc.1, hsh.1]) (fun j hj hj' => ?_)
      (by rw [BitVec.add_assoc]; exact w 0x3b0 (by decide) (by decide)) (ag.blk hbfm)
    rw [hfc.2 j hj, hsh.2 j hj']

/-- A `Vec<E>`'s length below `2^64`. -/
theorem evec_lt {M : MachineState} {a : Word} {es : List (Word × Word)} {bs : List Hole} (h : EVecAtH M a es bs) :
    es.length < 2 ^ 64 := by
  obtain ⟨cap, -, -, -, -, -, -, hle, hcl, -⟩ := h
  omega

/-- **The block loop's own blocks**: part B32's, with record `k`'s buffer moved out of the records'. -/
theorem loop_perm {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {R0 : Reg → Word}
    {k : Nat} {M : MachineState} {live live0 own : List Hole}
    (hp : live.Perm (sideOwn bL wb bp bm bk bb bfs bfm bt R0 M ++ own ++ live0)) (hb : 0 < bfs.length)
    (ho : own.Perm (eBuf (M.getMem (spOf R0 + 0xf8#64)) (M.getMem (spOf R0 + 0x4d8#64)).toNat ++
      eBuf (M.getMem (spOf R0 + 0x178#64)) (M.getMem (spOf R0 + 0x4f0#64)).toNat ++
      eBuf (M.getMem (spOf R0 + 0xd0#64)) (M.getMem (spOf R0 + 0x508#64)).toNat))
    (h0 : bfs[0] = eBuf (M.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k) + 8#64))
      (M.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k))).toNat) :
    live.Perm (loopOwn bL wb bp bm bk bb bfs.tail bfm bt k R0 M ++ live0) := by
  obtain ⟨b0, bt', rfl⟩ : ∃ b0 bt', bfs = b0 :: bt' := ⟨bfs[0], bfs.tail, by
    cases bfs with
    | nil => simp at hb
    | cons a r => rfl⟩
  simp only [List.getElem_cons_zero] at h0
  subst h0
  refine hp.trans (List.perm_iff_count.2 fun x => ?_)
  have := List.perm_iff_count.1 ho x
  simp only [sideOwn, loopOwn, List.flatten_cons, List.tail_cons, List.count_append] at this ⊢
  omega

/-- Side `k`'s selectors and `known`. -/
abbrev svOf (fsel tsel : List E) (kn : E) : SideVals := ⟨fsel, tsel, kn⟩

/-- **Side `k`'s `sideVals`** from `P4`'s Model facts. -/
theorem sideVals_p4 {l : Model.LayoutRust} {B : Bcv} {fp0 fp1 : List E} {k : Nat} {fsel tsel : List E} {kn : E}
    (h1 : (fwOf l B fp0 fp1 k).mapM (·.eqAbove B.mid.pt) = some fsel)
    (h2 : (tabOf l B fp0 fp1 k).mapM (·.eqAbove B.mid.pt) = some tsel)
    (h3 : Model.dotRust fsel (shOf l B fp0 fp1 k) = some kn) :
    sideVals B.mid.pt (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.1 (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 = some (svOf fsel tsel kn) := by
  simp only [fwOf, tabOf, shOf] at h1 h2 h3
  simp only [sideVals, h1, h2, h3, Option.bind_eq_bind, Option.bind_some]
  rfl

/-- **What `P4` gives at an exit**: the state after frame stores of `W ⊆ wr32L` that miss every word it reads. -/
theorem Vx.p4_exit (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {fb : List Hole} {fsel : List E} {tb' : List Hole} {tsel : List E} {sb' : List Hole} {kn : E}
    (h : P4 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      fb fsel tb' tsel sb' kn) {W : Nat → Prop} (hW : ∀ c, W c → c ∈ wr32L)
    (hR : ∀ c ∈ [0x4d8, 0x4e0, 0x4e8, 0x4f0, 0x4f8, 0x500, 0x508, 0x510, 0x518, 0x170, 0xd8, 0xe0, 0xe8, 0xf8, 0xd0,
      0x108, 0x100, 0x120, 0x4c8, 0x4d0, 0x168, 0x3b0, 0x3b8], ¬ W c)
    {M' : MachineState} (hf : FrameW (FSb R0 W) m M') {regs' : Reg → Word}
    (r2 : regs' .x2 = spOf R0) (r24 : regs' .x24 = regs .x24) (r26 : regs' .x26 = regs .x26)
    (r27 : regs' .x27 = regs .x27) :
    Gs env l t bs live0 R0 m0 τ0 live regs' M' bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      (fb ++ tb' ++ sb') (d3Of l B fp0 fp1 k) ∧
    (∀ c ∈ [0x4d8, 0x4e0, 0x4e8, 0x4f0, 0x4f8, 0x500, 0x508, 0x510, 0x518, 0x170, 0xd8, 0xe0, 0xe8, 0xf8, 0xd0,
      0x108, 0x100, 0x120, 0x4c8, 0x4d0, 0x168, 0x3b0, 0x3b8], M'.getMem (spOf R0 + BitVec.ofNat 64 c) =
        m.getMem (spOf R0 + BitVec.ofNat 64 c)) ∧
    EVecAtH M' (spOf R0 + 0x4d8#64) (fsel.map Model.limbs) fb ∧
    EVecAtH M' (spOf R0 + 0x4f0#64) (tsel.map Model.limbs) tb' ∧
    EVecAtH M' (spOf R0 + 0x508#64) ((shOf l B fp0 fp1 k).map Model.limbs) sb' := by
  have G := h.g
  have sb := G.sub
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := G.heap.budget
  have ag := Vx.blk_agr V hA (fun _ h => h) (Nat.le_refl _) (hf.mono fun x hx => .inr hx)
  have hfb : ∀ b ∈ fb, b ∈ live := fun b hb => sb.2.2.1 b (List.mem_append_left _ (List.mem_append_left _ hb))
  have htb : ∀ b ∈ tb', b ∈ live := fun b hb => sb.2.2.1 b (List.mem_append_left _ (List.mem_append_right _ hb))
  have hsb : ∀ b ∈ sb', b ∈ live := fun b hb => sb.2.2.1 b (List.mem_append_right _ hb)
  have w : ∀ c ∈ [0x4d8, 0x4e0, 0x4e8, 0x4f0, 0x4f8, 0x500, 0x508, 0x510, 0x518, 0x170, 0xd8, 0xe0, 0xe8, 0xf8, 0xd0,
      0x108, 0x100, 0x120, 0x4c8, 0x4d0, 0x168, 0x3b0, 0x3b8], M'.getMem (spOf R0 + BitVec.ofNat 64 c) =
        m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc =>
    ag.word (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; omega) (hR c hc)
  refine ⟨Vx.gs_store V G (hf.mono fun x ⟨c, hc, h1, h2⟩ => ⟨c, .inl (hW c hc), h1, h2⟩) r2 r24 r26 r27, w,
    evec_keep h.fvec.2.1 (ag.hk (by decide) ⟨hR _ (by simp), hR _ (by simp), hR _ (by simp)⟩) (ag.blk hfb),
    evec_keep h.tvec.2.1 (ag.hk (by decide) ⟨hR _ (by simp), hR _ (by simp), hR _ (by simp)⟩) (ag.blk htb),
    evec_keep h.shifted (ag.hk (by decide) ⟨hR _ (by simp), hR _ (by simp), hR _ (by simp)⟩) (ag.blk hsb)⟩

/-- **The heap at an exit**: the block loop's own blocks, spent within side `k`'s budget less its blocks' and the
totals' growth. -/
theorem Vx.exit_heap (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {fb tb' sb' : List Hole} {fsel tsel : List E}
    (G : Gs env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      (fb ++ tb' ++ sb') (d3Of l B fp0 fp1 k))
    (fv : EVecAtH m (spOf R0 + 0x4d8#64) (fsel.map Model.limbs) fb)
    (tv : EVecAtH m (spOf R0 + 0x4f0#64) (tsel.map Model.limbs) tb')
    (sv : EVecAtH m (spOf R0 + 0x508#64) ((shOf l B fp0 fp1 k).map Model.limbs) sb')
    (c1 : m.getMem (spOf R0 + 0xf8#64) = m.getMem (spOf R0 + 0x4e0#64))
    (c2 : m.getMem (spOf R0 + 0x178#64) = m.getMem (spOf R0 + 0x4f8#64))
    (c3 : m.getMem (spOf R0 + 0xd0#64) = m.getMem (spOf R0 + 0x510#64)) :
    live.Perm (loopOwn bL wb bp bm bk bb bfs.tail bfm bt k R0 m ++ live0) ∧
      ∃ τ, HeapPre env.alloc live [] τ m ∧ τ ≤ τ0 + spentTo l bc (17 + k) +
        allocP (16 * (if k < 2 then 3 else 0)) + allocP (16 * (sideBlocks l k).length) +
          allocP (16 * (if k < 2 then 3 else 0)) := by
  have hk3 := G.h.model.2
  have hmod := G.h.model.1
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have wC : ∀ c, c < 0x4c8 → c ∉ wr32L → m.getMem (spOf R0 + BitVec.ofNat 64 c) =
      mC.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c h1 h2 => G.agr.word (by omega) (nWr h1 h2)
  have eS : sideOwn bL wb bp bm bk bb bfs bfm bt R0 mC = sideOwn bL wb bp bm bk bb bfs bfm bt R0 m :=
    (sideOwn_congr fun c hc => wC c (by simp at hc; omega) (by
      simp only [wr32L, List.mem_cons, List.not_mem_nil, or_false]; simp at hc; omega)).symm
  have hp := G.heap.perm
  rw [eS] at hp
  have hbl := G.h.records.2.1
  obtain ⟨hrec, -⟩ := G.h.records.2.2 0 (by rw [hbl]; omega)
  simp only [Nat.add_zero] at hrec
  have nw : ∀ o, o < 80 → ¬ Wr32 (0x3d0 + 80 * k + o) := fun o ho =>
    nWr (by omega) (by simp only [wr32L, List.mem_cons, List.not_mem_nil, or_false]; omega)
  have h0 := evec_eBuf hrec
  rw [show mC.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k) + 8#64) =
      m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k) + 8#64) by
    rw [ofNat_add2]; exact (G.agr.word (by omega) (nw 8 (by omega))).symm,
    show mC.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k)) =
      m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k)) from
    (G.agr.word (by omega) (by simpa using nw 0 (by omega))).symm] at h0
  refine ⟨loop_perm hp (by rw [hbl]; omega) ?_ h0, ?_⟩
  · rw [evec_eBuf fv, evec_eBuf tv, evec_eBuf sv]
    have e1 : spOf R0 + 0x4d8#64 + 8#64 = spOf R0 + 0x4e0#64 := by rw [BitVec.add_assoc]; rfl
    have e2 : spOf R0 + 0x4f0#64 + 8#64 = spOf R0 + 0x4f8#64 := by rw [BitVec.add_assoc]; rfl
    have e3 : spOf R0 + 0x508#64 + 8#64 = spOf R0 + 0x510#64 := by rw [BitVec.add_assoc]; rfl
    rw [e1, e2, e3, c1, c2, c3]
  · obtain ⟨τ, hpre, hle⟩ := G.heap.budget
    refine ⟨τ, hpre, ?_⟩
    simp only [d3Of] at hle
    rw [fwOf_len, tabOf_len, fp_len hmod.2.1 hmod.2.2.1] at hle
    omega

/-- **`Sum` from `P4` on the skip edge** (label 2869 to 3320, no block): the table selectors' pointer stored at
`sp + 0x178`, their length in `a1`. -/
theorem Vx.sum_mk (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {fb : List Hole} {fsel : List E} {tb' : List Hole} {tsel : List E} {sb' : List Hole} {kn : E}
    (h : P4 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      fb fsel tb' tsel sb' kn) (hn : sideBlocks l k = [])
    {M' : MachineState} (hf : FrameW (FSb R0 (· = 0x178)) m M')
    (i178 : M'.getMem (spOf R0 + 0x178#64) = m.getMem (spOf R0 + 0x4f8#64)) {regs' : Reg → Word}
    (r2 : regs' .x2 = spOf R0) (r24 : regs' .x24 = regs .x24) (r26 : regs' .x26 = regs .x26)
    (r27 : regs' .x27 = regs .x27) (r11 : regs' .x11 = m.getMem (spOf R0 + 0x500#64)) :
    Sum env l t bs live0 R0 m0 τ0 live regs' M' bc bL wb bp bm bk bb bfs.tail bfm bt B tb fp0 fp1 k fs ts
      (svOf fsel tsel kn) fs 0 := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  obtain ⟨G, w, fv, tv, sv⟩ := Vx.p4_exit V h (W := (· = 0x178)) (fun c hc => by subst hc; decide)
    (fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; omega) hf r2 r24 r26 r27
  have K := Vx.kc_mk V G
  have hk3 := G.h.model.2
  have hmod := G.h.model.1
  have sb := G.sub
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := G.heap.budget
  have hfb : ∀ b ∈ fb, b ∈ live := fun b hb => sb.2.2.1 b (List.mem_append_left _ (List.mem_append_left _ hb))
  have htb : ∀ b ∈ tb', b ∈ live := fun b hb => sb.2.2.1 b (List.mem_append_left _ (List.mem_append_right _ hb))
  obtain ⟨fl, -, -, fel⟩ := pvec_blk hA V.hae fv hfb (by decide) (sp := spOf R0)
  obtain ⟨tl, -, -, tel⟩ := pvec_blk hA V.hae tv htb (by decide) (sp := spOf R0)
  simp only [List.length_map] at fl fel tl tel
  have e4e0 : spOf R0 + 0x4d8#64 + 8#64 = spOf R0 + 0x4e0#64 := by rw [BitVec.add_assoc]; rfl
  have e4e8 : spOf R0 + 0x4d8#64 + 16#64 = spOf R0 + 0x4e8#64 := by rw [BitVec.add_assoc]; rfl
  have e4f8 : spOf R0 + 0x4f0#64 + 8#64 = spOf R0 + 0x4f8#64 := by rw [BitVec.add_assoc]; rfl
  have e500 : spOf R0 + 0x4f0#64 + 16#64 = spOf R0 + 0x500#64 := by rw [BitVec.add_assoc]; rfl
  rw [e4e0] at fel
  rw [e4e8] at fl
  rw [e4f8] at tel
  rw [e500] at tl
  have flt := evec_lt fv
  have tlt := evec_lt tv
  simp only [List.length_map] at flt tlt
  have hfl := mapM_len _ h.fvec.1
  have htl := mapM_len _ h.tvec.1
  have wC : ∀ c, c < 0x4c8 → c ∉ wr32L → M'.getMem (spOf R0 + BitVec.ofNat 64 c) =
      mC.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c h1 h2 => G.agr.word (by omega) (nWr h1 h2)
  have nw : ∀ o, o < 80 → 0x3d0 + 80 * k + o ∉ wr32L := fun o ho => by
    simp only [wr32L, List.mem_cons, List.not_mem_nil, or_false]; omega
  obtain ⟨hpm, τ', hpre, hle⟩ := Vx.exit_heap V G fv tv sv ((w 0xf8 (by simp)).trans (h.cp.1.trans
    (w 0x4e0 (by simp)).symm)) (i178.trans (w 0x4f8 (by simp)).symm)
    ((w 0xd0 (by simp)).trans (h.cp.2.2.trans (w 0x510 (by simp)).symm))
  refine ⟨G.fr, K.sd, G.x24, ?_, ⟨?_, .inr fun j hj => ?_⟩, .inr fun j hj => ?_, ?_, ?_, ?_,
    (w 0x170 (by simp)).trans h.words.1, ⟨?_, ?_⟩, K.records, K.layouts, K.rest, ?_, K.totals,
    ⟨hpm, G.heap.allocator, τ', hpre, ?_⟩, G.tr, ?_, G.h.early, G.h.sides_ok, ?_⟩
  · rw [r11, ← w 0x500 (by simp)]; exact tl
  · rw [w 0xe8 (by simp), h.cp.2.1, ← w 0x4e8 (by simp)]; exact fl
  · rw [w 0xf8 (by simp), h.cp.1, ← w 0x4e0 (by simp)]; simpa using fel j (by simpa using hj)
  · rw [i178, ← w 0x4f8 (by simp)]; simpa using tel j (by simpa using hj)
  · show fsel.length ≤ _
    rw [w 0x4d8 (by simp), h.fvec.2.2, BitVec.toNat_ofNat, ← hfl, Nat.mod_eq_of_lt flt]
  · show tsel.length ≤ _
    rw [w 0x4f0 (by simp), h.tvec.2.2, BitVec.toNat_ofNat, ← htl, Nat.mod_eq_of_lt tlt]
  · show _ = Model.limbs (kn + 0)
    rw [add_zero, w 0x108 (by simp), w 0x100 (by simp)]; exact h.known.2
  · rw [w 0xd8 (by simp), h.d8, ofNat_add2, wC _ (by omega) (nw 8 (by omega)), ← ofNat_add2]
  · rw [w 0xe0 (by simp), h.words.2.2.2.2.1, wC _ (by omega) (by simpa using nw 0 (by omega))]
  · rw [fcAt_succ, hn]; exact K.forms
  · have := side_budget l bc hk3
    omega
  · refine ⟨hmod, hk3, sideVals_p4 h.fvec.1 h.tvec.1 h.known.1, ?_⟩
    simp [blocksTo, hn]
  · intro b' hb'
    rw [hn] at hb'
    simp at hb'

/-- The frame words labels 2863 to 2879 write on the loop edge. -/
def Wx (c : Nat) : Prop :=
  c = 0x178 ∨ c = 0xc8 ∨ c = 0x158 ∨ c = 0x160 ∨ c = 0x118 ∨ c = 0x110 ∨ c = 0x148 ∨ c = 0x138

instance : DecidablePred Wx := fun _ => by unfold Wx; infer_instance

/-- **`BInv` at block `0` from `P4` on the loop edge** (labels 2863 to 2879, some block): the table selectors at
`sp + 0x178` (length `sp + 0xc8`), the forms' pointer and length, the weights one word in, the side and the count. -/
theorem Vx.binv_mk (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {fb : List Hole} {fsel : List E} {tb' : List Hole} {tsel : List E} {sb' : List Hole} {kn : E}
    (h : P4 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      fb fsel tb' tsel sb' kn) (hn : sideBlocks l k ≠ [])
    {M' : MachineState} (hf : FrameW (FSb R0 Wx) m M')
    (i178 : M'.getMem (spOf R0 + 0x178#64) = m.getMem (spOf R0 + 0x4f8#64))
    (ic8 : M'.getMem (spOf R0 + 0xc8#64) = m.getMem (spOf R0 + 0x500#64))
    (i158 : M'.getMem (spOf R0 + 0x158#64) = m.getMem (spOf R0 + 0x3b0#64))
    (i160 : M'.getMem (spOf R0 + 0x160#64) = m.getMem (spOf R0 + 0x3b8#64))
    (i118 : M'.getMem (spOf R0 + 0x118#64) = regs .x8 + 8#64)
    (i110 : M'.getMem (spOf R0 + 0x110#64) = m.getMem (spOf R0 + 0x120#64) + 1#64)
    (i148 : M'.getMem (spOf R0 + 0x148#64) = regs .x24)
    (i138 : M'.getMem (spOf R0 + 0x138#64) = BitVec.ofNat 64 (sideBlocks l k).length) {regs' : Reg → Word}
    (r2 : regs' .x2 = spOf R0) (r24 : regs' .x24 = regs .x24) (r26 : regs' .x26 = regs .x26)
    (r27 : regs' .x27 = regs .x27) (r23 : regs' .x23 = 0#64)
    (r22 : regs' .x22 = BitVec.ofNat 64 (sideBlocks l k).length) (r13 : regs' .x13 = 0#64)
    (r25 : regs' .x25 = 0#64) :
    BInv env l t bs live0 R0 m0 τ0 live regs' M' bc bL wb bp bm bk bb bfs.tail bfm bt B tb fp0 fp1 k fs ts
      (svOf fsel tsel kn) 0 fs 0 := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  obtain ⟨G, w, fv, tv, sv⟩ := Vx.p4_exit V h (W := Wx) (fun c hc => by
      simp only [Wx] at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; simp only [Wx]; omega) hf
    r2 r24 r26 r27
  have K := Vx.kc_mk V G
  have hk3 := G.h.model.2
  have hmod := G.h.model.1
  have sb := G.sub
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := G.heap.budget
  have hfb : ∀ b ∈ fb, b ∈ live := fun b hb => sb.2.2.1 b (List.mem_append_left _ (List.mem_append_left _ hb))
  have htb : ∀ b ∈ tb', b ∈ live := fun b hb => sb.2.2.1 b (List.mem_append_left _ (List.mem_append_right _ hb))
  obtain ⟨fl, -, -, fel⟩ := pvec_blk hA V.hae fv hfb (by decide) (sp := spOf R0)
  obtain ⟨tl, -, -, tel⟩ := pvec_blk hA V.hae tv htb (by decide) (sp := spOf R0)
  simp only [List.length_map] at fl fel tl tel
  have e4e0 : spOf R0 + 0x4d8#64 + 8#64 = spOf R0 + 0x4e0#64 := by rw [BitVec.add_assoc]; rfl
  have e4e8 : spOf R0 + 0x4d8#64 + 16#64 = spOf R0 + 0x4e8#64 := by rw [BitVec.add_assoc]; rfl
  have e4f8 : spOf R0 + 0x4f0#64 + 8#64 = spOf R0 + 0x4f8#64 := by rw [BitVec.add_assoc]; rfl
  have e500 : spOf R0 + 0x4f0#64 + 16#64 = spOf R0 + 0x500#64 := by rw [BitVec.add_assoc]; rfl
  rw [e4e0] at fel
  rw [e4e8] at fl
  rw [e4f8] at tel
  rw [e500] at tl
  have flt := evec_lt fv
  have tlt := evec_lt tv
  simp only [List.length_map] at flt tlt
  have hfl := mapM_len _ h.fvec.1
  have htl := mapM_len _ h.tvec.1
  rw [tabOf_len] at htl
  have hmin : min tsel.length (sideBlocks l k).length = (sideBlocks l k).length := by rw [← htl]; simp
  have hpos : 0 < (sideBlocks l k).length := List.length_pos_iff.2 hn
  have wC : ∀ c, c < 0x4c8 → c ∉ wr32L → M'.getMem (spOf R0 + BitVec.ofNat 64 c) =
      mC.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c h1 h2 => G.agr.word (by omega) (nWr h1 h2)
  have nw : ∀ o, o < 80 → 0x3d0 + 80 * k + o ∉ wr32L := fun o ho => by
    simp only [wr32L, List.mem_cons, List.not_mem_nil, or_false]; omega
  have hbl := G.h.records.2.1
  obtain ⟨-, -, h24, -, -, h56, -, h64, hl01, hl2⟩ := G.h.records.2.2 0 (by rw [hbl]; omega)
  simp only [Nat.add_zero] at h24 h56 h64 hl01 hl2
  obtain ⟨hpm, τ', hpre, hle⟩ := Vx.exit_heap V G fv tv sv ((w 0xf8 (by simp)).trans (h.cp.1.trans
    (w 0x4e0 (by simp)).symm)) (i178.trans (w 0x4f8 (by simp)).symm)
    ((w 0xd0 (by simp)).trans (h.cp.2.2.trans (w 0x510 (by simp)).symm))
  have hsh := (shp_sidesTo hmod.2.2.2).1
  refine ⟨G.fr, K.sd, G.x24, by rw [r23], ⟨by rw [r22, hmin], by rw [hmin]; exact hpos⟩,
    by rw [r13, r25, Model.limbs_zero]; rfl, ⟨⟨?_, .inr fun j hj => ?_⟩, ⟨?_, .inr fun j hj => ?_⟩, ?_, ?_, ?_, ?_,
      ⟨fun hk2 => ?_, fun hk2 => ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, K.records, K.layouts, K.rest,
    ?_, K.totals, hpm, G.heap.allocator, ⟨τ', hpre, ?_⟩, G.tr,
    ⟨hmod, hk3, sideVals_p4 h.fvec.1 h.tvec.1 h.known.1, ?_⟩, G.h.early,
    G.h.sides_ok, fun b' hb' => by simp at hb'⟩
  · rw [w 0xe8 (by simp), h.cp.2.1, ← w 0x4e8 (by simp)]; exact fl
  · rw [w 0xf8 (by simp), h.cp.1, ← w 0x4e0 (by simp)]; simpa using fel j (by simpa using hj)
  · rw [ic8, ← w 0x500 (by simp)]; exact tl
  · rw [i178, ← w 0x4f8 (by simp)]; simpa using tel j (by simpa using hj)
  · show fsel.length ≤ _
    rw [w 0x4d8 (by simp), h.fvec.2.2, BitVec.toNat_ofNat, ← hfl, Nat.mod_eq_of_lt flt]
  · show tsel.length ≤ _
    rw [w 0x4f0 (by simp), h.tvec.2.2, BitVec.toNat_ofNat, tabOf_len, ← htl, Nat.mod_eq_of_lt tlt]
  · rw [w 0x108 (by simp), w 0x100 (by simp)]; exact h.known.2
  · rw [w 0x4c8 (by simp), w 0x4d0 (by simp), h.words.2.2.1, h.words.2.2.2.1]; exact h64
  · rw [i118, BitVec.add_sub_cancel, h.rg.1, hl01 hk2, wC 0x2c8 (by decide) (by decide)]
  · rw [i118, BitVec.add_sub_cancel, h.rg.1]; exact hl2 hk2
  · rw [w 0x120 (by simp), h.words.2.1]; exact h56
  · rw [i118, BitVec.add_sub_cancel, h.rg.1]
    exact wtsKept_sinv G.h k (Nat.le_refl _) hk3 M' G.agr (V.static G.fr.frame)
  · rw [i148, ← r24]; exact G.x24
  · rw [i138, hmin]
  · rw [i158, ← w 0x3b0 (by simp)]
  · rw [i160, ← w 0x3b8 (by simp), ← hsh.1]
    rw [show spOf R0 + 952#64 = spOf R0 + 0x3a8#64 + BitVec.ofNat 64 GenF.Layouts.Vec.len by
      rw [BitVec.add_assoc]; rfl]
    exact K.forms.forms.1.len_eq
  · rw [w 0x168 (by simp), h.words.2.2.2.2.2]; exact h24
  · exact (w 0x170 (by simp)).trans h.words.1
  · rw [w 0xd8 (by simp), h.d8, ofNat_add2, wC _ (by omega) (nw 8 (by omega)), ← ofNat_add2]
  · rw [w 0xe0 (by simp), h.words.2.2.2.2.1, wC _ (by omega) (by simpa using nw 0 (by omega))]
  · rw [i110, w 0x120 (by simp)]
  · simpa [capsTo] using K.forms
  · have := side_budget l bc hk3
    simp only [List.take_zero, List.foldl_nil, List.drop_zero]
    omega
  · simp [blocksTo]

/-- **Labels 2863 to 2879**: from `P4` to `Sum` at 3320 when side `k` has no block, else to `BInv 0` at 2930. Both
bounds of the block count (`x22`, the smaller of the table selectors' and the blocks' counts) are `|blocks|`. -/
theorem Vx.b32_exit (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {fb : List Hole} {fsel : List E} {tb' : List Hole} {tsel : List E} {sb' : List Hole} {kn : E}
    (h : P4 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      fb fsel tb' tsel sb' kn)
    (hS : ∀ regs' m', Sum env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk bb bfs.tail bfm bt B tb fp0 fp1 k
      fs ts (svOf fsel tsel kn) fs 0 → Run p i Q ret top rest m0 6640 regs' m')
    (hB : ∀ regs' m', BInv env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk bb bfs.tail bfm bt B tb fp0 fp1 k
      fs ts (svOf fsel tsel kn) 0 fs 0 → Run p i Q ret top rest m0 5860 regs' m') :
    Run p i Q ret top rest m0 5726 regs m := by
  intro hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have hR : regs .x2 = top + 18446744073709550128#64 := h.g.fr.sp.trans V.sp_eq
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.g.heap.budget
  have htb : ∀ b ∈ tb', b ∈ live := fun b hb =>
    h.g.sub.2.2.1 b (List.mem_append_left _ (List.mem_append_right _ hb))
  obtain ⟨tl, -, -, -⟩ := pvec_blk hA V.hae h.tvec.2.1 htb (by decide) (sp := spOf R0)
  have htl := mapM_len _ h.tvec.1
  rw [tabOf_len] at htl
  have tlt := evec_lt h.tvec.2.1
  rw [List.length_map, htl] at tlt
  have e500 : m.getMem (spOf R0 + 1280#64) = BitVec.ofNat 64 (sideBlocks l k).length := by
    rw [show spOf R0 + 1280#64 = spOf R0 + 0x4f0#64 + 16#64 by rw [BitVec.add_assoc]; rfl, tl, List.length_map, htl]
  have hk3 := h.g.h.model.2
  obtain ⟨-, -, -, h32, -⟩ := h.g.h.records.2.2 0 (by rw [h.g.h.records.2.1]; omega)
  have h32' : mC.getMem (recA R0 k + 32#64) = BitVec.ofNat 64 (sideArgs l B.mid.w B.mid.b fp0 fp1 k).1.length := h32
  rw [sideArgs_blocks] at h32'
  have e9 : regs .x9 = BitVec.ofNat 64 (sideBlocks l k).length := h.rg.2.trans h32'
  have hz : ∀ {x : Word}, x = BitVec.ofNat 64 (sideBlocks l k).length → x = 0#64 → sideBlocks l k = [] :=
    fun e1 e2 => by
      have := congrArg BitVec.toNat (e1.symm.trans e2)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt tlt] at this
      exact List.length_eq_zero_iff.1 this
  have hnz : ∀ {x : Word}, x = BitVec.ofNat 64 (sideBlocks l k).length → ¬ x = 0#64 → sideBlocks l k ≠ [] :=
    fun e1 e2 he => e2 (by rw [e1, he]; rfl)
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [6640, 5860] with [hL] using []
  all_goals subst hP
  all_goals simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero] at *
  · refine hS _ _ (Vx.sum_mk V h (hz e500 hc) (FrameW.setMem (FrameW.refl _ _) (Vx.blk_fsw V (by decide)
      (by decide))) (by simp only [MachineState.getMem_setMem_eq]) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x11 ..))
      (by simpa only [MachineState.code_setMem] using hcd)
  · refine hB _ _ (Vx.binv_mk V h (hnz e500 hc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x23 ..)
      ((Tactic.rf_get_x22 ..).trans e500) (Tactic.rf_get_x13 ..) (Tactic.rf_get_x25 ..))
      (by simpa only [MachineState.code_setMem] using hcd)
    · iterate 8 refine FrameW.setMem ?_ (Vx.blk_fsw V (by decide) (by decide))
      exact FrameW.refl _ _
    all_goals simp (disch := decide) only [blk_gs_ne, MachineState.getMem_setMem_eq]
    exact e500
  · refine hS _ _ (Vx.sum_mk V h (hz e9 hc) (FrameW.setMem (FrameW.refl _ _) (Vx.blk_fsw V (by decide)
      (by decide))) (by simp only [MachineState.getMem_setMem_eq]) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x11 ..))
      (by simpa only [MachineState.code_setMem] using hcd)
  · refine hB _ _ (Vx.binv_mk V h (hnz e9 hc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x23 ..)
      ((Tactic.rf_get_x22 ..).trans e9) (Tactic.rf_get_x13 ..) (Tactic.rf_get_x25 ..))
      (by simpa only [MachineState.code_setMem] using hcd)
    · iterate 8 refine FrameW.setMem ?_ (Vx.blk_fsw V (by decide) (by decide))
      exact FrameW.refl _ _
    all_goals simp (disch := decide) only [blk_gs_ne, MachineState.getMem_setMem_eq]
    exact e9

/-- **Part B32**, labels 2797 to 2879: from `SInv k` to `Sum` (side `k` has no block) or to `BInv 0`, given the
three calls' contracts. -/
theorem Vx.b32 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nS nH nD : Nat}
    (hSel : SelectorsC env p L.asSpecFromIterNestedEMapH0a73a2e7_FromIter.idx nS) (hnS : 0x5d0 + nS ≤ need)
    (hSh : ShiftedC env p L.asSpecFromIterNestedEMapHe708b3b5_FromIter.idx nH) (hnH : 0x5d0 + nH ≤ need)
    (hDot : DotC env p L.dot.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E}
    (h : SInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts)
    (hS : ∀ live' regs' m' fsel tsel kn, Sum env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs.tail
      bfm bt B tb fp0 fp1 k fs ts (svOf fsel tsel kn) fs 0 → Run p i Q ret top rest m0 6640 regs' m')
    (hB : ∀ live' regs' m' fsel tsel kn, BInv env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs.tail
      bfm bt B tb fp0 fp1 k fs ts (svOf fsel tsel kn) 0 fs 0 → Run p i Q ret top rest m0 5860 regs' m') :
    Run p i Q ret top rest m0 5594 regs m :=
  Vx.b32_p4 V hSel hnS hSh hnH hDot hnD h fun _ _ _ _ _ _ _ _ _ h4 =>
    Vx.b32_exit V h4 (hS _ · · _ _ _) (hB _ · · _ _ _)

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.Vx.b32' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Vx.b32

/-- **Part B32 in the shape of `side_step`'s premise `b32`**: from every `SInv k`, to its continuations at `BInv 0`
and at `Sum`. -/
theorem Vx.b32_step (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nS nH nD : Nat}
    (hSel : SelectorsC env p L.asSpecFromIterNestedEMapH0a73a2e7_FromIter.idx nS) (hnS : 0x5d0 + nS ≤ need)
    (hSh : ShiftedC env p L.asSpecFromIterNestedEMapHe708b3b5_FromIter.idx nH) (hnH : 0x5d0 + nH ≤ need)
    (hDot : DotC env p L.dot.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {fp0 fp1 : List E} {k : Nat}
    {fs : List (List Form)} {ts : List E} :
    ∀ live regs m bfs bfm bt, SInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0
      fp1 k fs ts →
      (∀ live' regs' m' bfs' S, BInv env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs' bfm bt B tb
        fp0 fp1 k fs ts S 0 fs 0 → Run p i Q ret top rest m0 5860 regs' m') →
      (∀ live' regs' m' bfs' S fn pr, Sum env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs' bfm bt B
        tb fp0 fp1 k fs ts S fn pr → Run p i Q ret top rest m0 6640 regs' m') →
      Run p i Q ret top rest m0 5594 regs m :=
  fun _ _ _ _ _ _ h kB kS => Vx.b32 V hSel hnS hSh hnH hDot hnD h (fun _ _ _ _ _ _ hs => kS _ _ _ _ _ _ _ hs)
    fun _ _ _ _ _ _ hb => kB _ _ _ _ _ hb

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.Vx.b32_step' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Vx.b32_step

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.wtsKept_sinv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wtsKept_sinv

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.Vx.binv_mk' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Vx.binv_mk

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.Vx.sum_mk' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Vx.sum_mk

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
