/-
  Rv64mcFaithful.ProofF.Walk.P8Common

  **What part P8 shares between its segments** (the public claims, labels 709 to 840): the frame slots P8 writes
  (`O8`: the public point's pointer at `0xc0`, the transcript's sponge at `0xf8`, the claims' header, the public
  point, `next`'s item, the claim's copy, the clone and `multilinear_eval`'s result from `0x328` to `0x3c0`, the zip
  at `0x418`), what every state of P8 carries unchanged (`Fix8`: `Md`, the root, the OOD sample) and its keeping by
  a run within `WS` over `O8` (`Ok.fix8_keep`), a claims' buffer (`Cut.ClaimBuf`) from and to its `Vec`, kept, one
  claim longer, and the heap at a cut through stores into its blocks and an own allocation; P8's write sets, and
  `committed(0)` read from the layout.

  ## Main definitions

  * `O8`, `Fix8`

  ## Main results

  * `Cut.Md.keep8`, `Cut.Md.pub8`, `Ok.fix8_keep`, `Fix8.pub8`, `Fix8.bk8`
  * `Cut.ClaimBuf.of_vec8`, `Cut.ClaimBuf.to_vec8`, `Cut.ClaimBuf.keep8`, `Cut.ClaimBuf.push8`
  * `heapAt_disj8`, `heapAt_mem8`, `heapAt_blk8`, `heapAt_oc8`, `heapAt_own8`
  * `ws8_mw`, `ws8_stk`, `ws8_set`, `plc8`, `claims_keep8`
  * `O8.out`
-/

import Rv64mcFaithful.ProofF.Walk.P8Model
import Rv64mcFaithful.ProofF.Walk.P6Common
import Rv64mcFaithful.ProofF.Walk.P5Common
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.Shared.Lemmas.Store

namespace Rv64mc.ProofF.Walk

/-- **The frame slots part P8 writes**, from `sp`: the public point's pointer at `0xc0`, the transcript's sponge
(`sample`, label 711), `0x328` to `0x3c0` (the claims' header, the public point, `next`'s item, the claim's copy,
the clone, `multilinear_eval`'s result), the zip at `0x418` to `0x478`. -/
def O8 (sp a : Word) : Prop :=
  (sp.toNat + 0xc0 ≤ a.toNat ∧ a.toNat < sp.toNat + 0xc8) ∨
    (sp.toNat + 0xf8 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x240) ∨
    (sp.toNat + 0x328 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x3c0) ∨
    (sp.toNat + 0x418 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x478)

end Rv64mc.ProofF.Walk

namespace Rv64mc.ProofF.Walk.Cut

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
  LeanVM.Protocol.Compile
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK vec_move evec_move formVecs_move layout_move)
open Rv64mc.ProofF.Layout (InBlocks addN)
open Rv64mc.ProofF.Bus.TableSumcheck (RowAtH RowsAtH)
open LeanVM.Protocol.Verifier (ColumnClaim)

variable {M M' : MachineState} {R0 : Reg → Word} {env : EnvH} {bc : Model.BytecodeRust} {pi : List (BitVec 8)}
  {pf : Proof} {bbs pbs live0 : List Hole} {m0 : MachineState} {τ0 : Nat}

/-- **`Md` kept** by a memory that agrees on the frame below the saves outside P8's slots (`O8`) and on the blocks
held, with the frame re-established. -/
theorem Md.keep8 {regs regs' : Reg → Word} {v : V} {k : Bk}
    (h : Md env bc pi pf bbs pbs live0 R0 m0 τ0 regs M v k)
    (hfr : Fr env bc pi pf bbs pbs live0 R0 m0 τ0 regs' M')
    (hsp : (spOf R0).toNat + 0x620 ≤ 2 ^ 64)
    (hbR : ∀ b ∈ k.bR, b.addr + b.size ≤ 2 ^ 64)
    (hK : ∀ y : Word, (spOf R0).toNat ≤ y.toNat → y.toNat < (spOf R0).toNat + 0x5b8 → ¬ O8 (spOf R0) y →
      M'.getMem y = M.getMem y)
    (hB : BK M M' k.toM) :
    Md env bc pi pf bbs pbs live0 R0 m0 τ0 regs' M' v k := by
  obtain ⟨-, hslot, ⟨he8, hf0⟩, ⟨p40, p60, p68⟩, hann, hrows, hrate, hhv, hbus, hxi, ⟨hevs, e30, e38, eb8⟩, hlay,
    hwd⟩ := h
  have kw : ∀ o, o + 8 ≤ 0x5b8 → (o + 8 ≤ 0xc0 ∨ (0xc8 ≤ o ∧ o + 8 ≤ 0xf8) ∨ (0x240 ≤ o ∧ o + 8 ≤ 0x328) ∨
      (0x3c0 ≤ o ∧ o + 8 ≤ 0x418) ∨ 0x478 ≤ o) → M'.getMem (sl R0 o) = M.getMem (sl R0 o) :=
    fun o h1 h2 => hK _ (by rw [sl_toNat' hsp (by omega)]; omega) (by rw [sl_toNat' hsp (by omega)]; omega)
      (by unfold O8; rw [sl_toNat' hsp (by omega)]; omega)
  have wk : ∀ o n, o + n ≤ 0x5b8 → ((0x240 ≤ o ∧ o + n ≤ 0x328) ∨ 0x478 ≤ o) → n % 8 = 0 →
      WK M M' (sl R0 o) (sl R0 o) n :=
    fun o n h1 h2 h8 o' h3 h4 => by rw [sl, addN]; exact kw _ (by omega) (by omega)
  have hBR : BK M M' k.bR := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toM, Bk.toB, hb], hm⟩
  have hBL : BK M M' k.bL := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toM, Bk.toB, hb], hm⟩
  have hBB : BK M M' k.bB := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toM, Bk.toB, hb], hm⟩
  have hBX : BK M M' k.bX := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toM, Bk.toB, hb], hm⟩
  have hBE : BK M M' k.bE := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toM, Bk.toB, hb], hm⟩
  refine ⟨hfr, (kw 0xb0 (by omega) (by omega)).trans hslot,
    ⟨(kw 0xe8 (by omega) (by omega)).trans he8, (kw 0xf0 (by omega) (by omega)).trans hf0⟩, ?_, ?_, ?_,
    (kw 0x90 (by omega) (by omega)).trans hrate, ?_, ?_,
    evec_move hxi (wk _ _ (by omega) (by omega) (by omega)) hBX, ⟨rows_move6 hevs
      (wk _ _ (by omega) (by omega) (by omega)) hBE, ?_, (kw 0x38 (by omega) (by omega)).trans e38, ?_⟩,
    layout_move hlay (wk _ _ (by omega) (by omega) (by omega)) hBL, ?_⟩
  · rw [kw 0x40 (by omega) (by omega), kw 0x2e8 (by omega) (by omega), kw 0x60 (by omega) (by omega),
      kw 0x2b8 (by omega) (by omega), kw 0x68 (by omega) (by omega), kw 0x300 (by omega) (by omega)]
    exact ⟨p40, p60, p68⟩
  · rw [kw 0x50 (by omega) (by omega), kw 0x48 (by omega) (by omega)]; exact hann
  · rw [kw 0x88 (by omega) (by omega)]
    refine hrows.keep hBR ?_
    obtain ⟨-, hbuf, -⟩ := hrows
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, hbe, hba, hbs⟩
    · omega
    · have := hbR b (by rw [hbe]; exact List.mem_singleton_self _)
      have := le_alignSize 48
      omega
  · rw [kw 0x58 (by omega) (by omega), kw 0xa8 (by omega) (by omega)]; exact hhv
  · obtain ⟨b2, b3, b4, b5, h2, h3, h4, h5, he⟩ := hbus
    rw [he] at hBB
    exact ⟨b2, b3, b4, b5, evec_move h2 (wk _ _ (by omega) (by omega) (by omega)) hBB.left.left.left,
      evec_move h3 (wk _ _ (by omega) (by omega) (by omega)) hBB.left.left.right,
      formVecs_move h4 (wk _ _ (by omega) (by omega) (by omega)) hBB.left.right,
      evec_move h5 (wk _ _ (by omega) (by omega) (by omega)) hBB.right, he⟩
  · rw [kw 0x30 (by omega) (by omega), kw 0x318 (by omega) (by omega)]; exact e30
  · rw [kw 0xb8 (by omega) (by omega), kw 0x318 (by omega) (by omega)]; exact eb8
  · obtain ⟨w3, w2, w1, w0⟩ := hwd
    exact ⟨(kw 0xc8 (by omega) (by omega)).trans w3, (kw 0xd0 (by omega) (by omega)).trans w2,
      (kw 0xd8 (by omega) (by omega)).trans w1, (kw 0xe0 (by omega) (by omega)).trans w0⟩

/-- **`Md` does not read step 5's values.** -/
theorem Md.pub8 {regs : Reg → Word} {v : V} {k : Bk} (h : Md env bc pi pf bbs pbs live0 R0 m0 τ0 regs M v k)
    (pi' : List (BitVec 8)) (pc : E) (m0p : Model.PlacementRust) (t : Model.TState) :
    Md env bc pi pf bbs pbs live0 R0 m0 τ0 regs M (v.pub8 pi' pc m0p t) k :=
  let ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h
  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩

/-! ## A claims' buffer -/

/-- **A claims' buffer from the `Vec`** at `a`: its capacity word, pointer word and length word. -/
theorem ClaimBuf.of_vec8 {a : Word} {cs : List ColumnClaim} {bs : List Hole} (h : ColumnClaimsAtH M a cs bs) :
    ∃ c, c < 2 ^ 64 ∧ M.getMem a = BitVec.ofNat 64 c ∧ M.getMem (a + 16#64) = BitVec.ofNat 64 cs.length ∧
      ClaimBuf M (M.getMem (a + 8#64)) c cs bs := by
  obtain ⟨c, ptr, buf, ebs, hc, hp, hl, hle, hlt, hpl, hbuf, hel, hE, rfl⟩ := h
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero] at hc hp hl
  refine ⟨c, hlt, hc, hl, ?_⟩
  change M.getMem (a + BitVec.ofNat 64 8) = ptr at hp
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hp]
  exact ⟨buf, ebs, hle, hlt, hpl, hbuf, hel, hE, rfl⟩

/-- **The `Vec` from a claims' buffer** and the three header words. -/
theorem ClaimBuf.to_vec8 {a ptr : Word} {c : Nat} {cs : List ColumnClaim} {bs : List Hole}
    (h : ClaimBuf M ptr c cs bs) (hc : M.getMem a = BitVec.ofNat 64 c) (hp : M.getMem (a + 8#64) = ptr)
    (hl : M.getMem (a + 16#64) = BitVec.ofNat 64 cs.length) : ColumnClaimsAtH M a cs bs := by
  obtain ⟨buf, ebs, hle, hlt, hpl, hbuf, hel, hE, rfl⟩ := h
  exact ⟨c, ptr, buf, ebs, by simpa using hc, hp, hl, hle, hlt, hpl, hbuf, hel, hE, rfl⟩

/-- **A claims' buffer kept** by a memory agreeing on its blocks. -/
theorem ClaimBuf.keep8 {ptr : Word} {c : Nat} {cs : List ColumnClaim} {bs : List Hole}
    (h : ClaimBuf M ptr c cs bs) (hb : BK M M' bs) : ClaimBuf M' ptr c cs bs := by
  obtain ⟨buf, ebs, hle, hlt, hpl, hbuf, hel, hE, rfl⟩ := h
  simp only [GenF.Layouts.ColumnClaim.byteSize] at hpl hbuf hE ⊢
  refine ⟨buf, ebs, hle, hlt, hpl, hbuf, hel, fun k hk hk' => ?_, rfl⟩
  have hck : 48 * k + 48 ≤ 48 * c := by omega
  have ex : (ptr + BitVec.ofNat 64 (48 * k)).toNat = ptr.toNat + 48 * k := toNat_add_ofNat (by omega)
  show ColumnClaimAtH M' (ptr + BitVec.ofNat 64 (48 * k)) _ _
  refine (hE k hk hk').move (by omega) (by omega) (fun j hj => ?_) fun b hb' y h1 h2 =>
    hb y ⟨b, List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.getElem_mem hk', hb'⟩), h1, h2⟩
  have ey : (ptr + BitVec.ofNat 64 (48 * k) + BitVec.ofNat 64 (8 * j)).toNat = ptr.toNat + 48 * k + 8 * j := by
    rw [toNat_add_ofNat (by omega), ex]
  obtain ⟨b, hb', hm⟩ := buf_in hbuf (by omega) (by rw [ey]; omega) (by rw [ey]; omega)
  exact hb _ ⟨b, List.mem_append_left _ hb', hm⟩

/-- **One more claim in a claims' buffer**: a memory agreeing outside the claim's 48 bytes at slot `|cs|`, inside
the buffer's block, holding the claim there owning `bN`; the buffer's blocks pairwise apart and distinct. -/
theorem ClaimBuf.push8 {ptr : Word} {c : Nat} {cs : List ColumnClaim} {bs bN : List Hole} {cl : ColumnClaim}
    (h : ClaimBuf M ptr c cs bs) (hlt : cs.length < c)
    (hk : ∀ y : Word, ¬ (ptr.toNat + 48 * cs.length ≤ y.toNat ∧ y.toNat < ptr.toNat + 48 * cs.length + 48) →
      M'.getMem y = M.getMem y)
    (hD : ∀ b ∈ bs, ∀ b' ∈ bs, ∀ x : Nat, b.Mem x → b'.Mem x → b = b') (hnd : bs.Nodup)
    (hcl : ColumnClaimAtH M' (ptr + BitVec.ofNat 64 (48 * cs.length)) cl bN) :
    ClaimBuf M' ptr c (cs ++ [cl]) (bs ++ bN) := by
  obtain ⟨buf, ebs, hle, hc64, hpl, hbuf, hel, hE, rfl⟩ := h
  simp only [GenF.Layouts.ColumnClaim.byteSize] at hpl hbuf hE ⊢
  rcases hbuf with ⟨h0, -⟩ | ⟨-, bb, rfl, hba, hbs⟩
  · omega
  have hal := le_alignSize (48 * c)
  have hpt : ∀ b ∈ ebs.flatten, ∀ x : Nat, b.Mem x → ¬ bb.Mem x := fun b hb x h1 h2 => by
    have e := hD b (List.mem_append_right _ hb) bb (List.mem_append_left _ (List.mem_singleton_self _)) x h1 h2
    subst e
    exact (List.nodup_append.1 hnd).2.2 _ (List.mem_singleton_self _) _ hb rfl
  refine ⟨[bb], ebs ++ [bN], by simp; omega, hc64, hpl,
    .inr ⟨by simp only [GenF.Layouts.ColumnClaim.byteSize]; omega, bb, rfl, hba, hbs⟩, by simp [hel],
    fun k hkk hk' => ?_, by simp⟩
  show ColumnClaimAtH M' (ptr + BitVec.ofNat 64 (48 * k)) _ _
  rcases Nat.lt_or_ge k cs.length with hkl | hkl
  · have hck : 48 * k + 48 ≤ 48 * cs.length := by omega
    have ex : (ptr + BitVec.ofNat 64 (48 * k)).toNat = ptr.toNat + 48 * k := toNat_add_ofNat (by omega)
    rw [List.getElem_append_left hkl, List.getElem_append_left (by omega)]
    refine (hE k hkl (by omega)).move (by omega) (by omega) (fun j hj => hk _ ?_) fun b hb' y h1 h2 => hk y ?_
    · rw [toNat_add_ofNat (by omega), ex]; omega
    · have hb'' : b ∈ ebs.flatten := List.mem_flatten.2 ⟨_, List.getElem_mem (by omega), hb'⟩
      intro hy
      exact hpt b hb'' y.toNat ⟨h1, h2⟩ (by simp only [Hole.Mem, Hole.stop]; omega)
  · obtain rfl : k = cs.length := by simp at hkk; omega
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    rw [List.getElem_append_right (by omega)]
    simpa [hel] using hcl

end Rv64mc.ProofF.Walk.Cut

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link)
open Rv64mc.ProofF.Multilinear.ExtendClaims (BK)
open Rv64mc.ProofF.Layout (InBlocks)

variable {V : Ent} {L : Link} {need : Nat}

/-- **What every state of P8 carries unchanged**: `Md`, the root, the OOD sample. -/
structure Fix8 (V : Ent) (v : Cut.V) (k : Cut.Bk) (r : Reg → Word) (M : MachineState) : Prop where
  md : Cut.Md V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M v k
  root : DigestAtH M (Cut.sl V.R0 0x260) v.root
  ood : Cut.OodAt V.R0 M v.ood k.bO

/-- `O8`'s slots lie in the frame below the saves. -/
theorem O8.out {a : Word} (h : O8 V.sp a) : V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8 := by
  unfold O8 at h; omega

/-- `Fix8` does not read step 5's values. -/
theorem Fix8.pub8 {v : Cut.V} {k : Cut.Bk} {r : Reg → Word} {M : MachineState} (h : Fix8 V v k r M)
    (pc : LeanVM.Parameters.E) (m0p : Model.PlacementRust) (t : Model.TState) : Fix8 V (v.pub8 V.pi pc m0p t) k r M :=
  ⟨h.md.pub8 V.pi pc m0p t, h.root, h.ood⟩

/-- `Fix8` does not read the claims', the public point's or later blocks. -/
theorem Fix8.bk8 {v : Cut.V} {k : Cut.Bk} {r : Reg → Word} {M : MachineState} (h : Fix8 V v k r M)
    (xC xP : List Hole) : Fix8 V v { k with bC := xC, bP := xP } r M :=
  let ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, b, c⟩ := h
  ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, b, c⟩

/-- **`Fix8` kept** by a run within `WS` over slots in `O8` whose protected blocks include `k.toM` and the
entry's, the blocks `k.toM` held at a cut. -/
theorem Ok.fix8_keep (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {r r' : Reg → Word} {M M' : MachineState}
    {lv lvp own : List Hole} {j oc : Nat} {out : Word → Prop} (hF : Fix8 V v k r M)
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hown : ∀ b ∈ k.toM, b ∈ own)
    (hf : FrameW (WS V lvp out) M M') (hout : ∀ a, out a → O8 V.sp a) (hlvp : ∀ b ∈ k.toM ++ V.live, b ∈ lvp)
    (h2 : r' .x2 = V.sp) (hst : V.env.Static M') (hcd : M'.code = M.code) : Fix8 V v k r' M' := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have hsp : Cut.spOf V.R0 = V.sp := hO.sp_eq
  have hfr' := hO.fr_ws (fun a ha => O8.out (hout a ha)) hF.md.fr hf
    (fun b hb => hlvp b (List.mem_append_right _ hb)) h2 hst hcd
  have hK : ∀ y : Word, V.sp.toNat ≤ y.toNat → y.toNat < V.sp.toNat + 0x5b8 → ¬ O8 V.sp y →
      M'.getMem y = M.getMem y := fun y h1 _ h3 => hf y (hO.mw_frame h1 fun ho => h3 (hout y ho))
  have hB : BK M M' k.toM := fun y ⟨b, hb, hm⟩ => by
    have hi := (hH.fresh b (hown b hb)).2
    unfold InHeapB at hi
    simp only [Hole.Mem, Hole.stop] at hm
    refine hf y ?_
    rintro (h | h | h | ⟨-, -, h⟩)
    · omega
    · have := O8.out (hout y h); omega
    · omega
    · exact h ⟨b, hlvp b (List.mem_append_left _ hb), List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
  have hsl : ∀ o, o < 0x620 → (Cut.sl V.R0 o).toNat = V.sp.toNat + o := fun o ho => by
    rw [hO.sl_eq]; exact hO.sl_toNat ho
  refine ⟨hF.md.keep8 hfr' (by rw [hsp]; omega) (fun b hb => heapAt_bnd hH b (hown b (by simp [Cut.Bk.toM,
    Cut.Bk.toB, hb]))) (by rw [hsp]; exact hK) hB, ?_, ?_⟩
  · exact Rv64mc.Proof.Transcript.digest_keep hF.root fun y h1 h2 => hK y (by
      rw [toNat_alignToDword, hsl _ (by omega)] at h1; omega) (by rw [hsl _ (by omega)] at h2; omega) (by
      unfold O8; rw [toNat_alignToDword, hsl _ (by omega)] at h1; rw [hsl _ (by omega)] at h2; omega)
  · exact hF.ood.keep (fun o ho => hK _ (by simp at ho; rw [hsl _ (by omega)]; omega)
      (by simp at ho; rw [hsl _ (by omega)]; omega) (by simp at ho; unfold O8; rw [hsl _ (by omega)]; omega))
      (fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Cut.Bk.toM, Cut.Bk.toB, hb], hm⟩)

/-! ## The heap at a cut -/

/-- **The blocks in use at a cut are pairwise apart.** -/
theorem heapAt_disj8 {M : MachineState} {lv own : List Hole} {j oc : Nat}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) :
    ∀ b ∈ lv, ∀ b' ∈ lv, ∀ x : Nat, b.Mem x → b'.Mem x → b = b' := fun b hb b' hb' x h1 h2 => by
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.budget
  exact hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hb) (List.mem_append_right _ hb') h1 h2

/-- A block a cut holds is in use. -/
theorem heapAt_mem8 {M : MachineState} {lv own : List Hole} {j oc : Nat}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) {b : Hole} (hb : b ∈ own) : b ∈ lv :=
  h.perm.symm.subset (List.mem_append_left _ hb)

/-- **The heap at a cut kept** by stores into the blocks it holds. -/
theorem heapAt_blk8 {M M' : MachineState} {W : Word → Prop} {lv own : List Hole} {j oc : Nat}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hc : FrameW W M M')
    (hW : ∀ a, W a → ∃ b ∈ own, b.Mem a.toNat) :
    Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M' own j oc := by
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  obtain ⟨hp, hf, hn, ⟨τ, ⟨g, hA, hown, hτ⟩, hbu⟩, hch⟩ := h
  refine ⟨hp, hf, hn, ⟨τ, ⟨g, Rv64mc.ProofF.Auto.allocAt_frame hA hc fun a ha => ?_, hown, hτ⟩, hbu⟩, hch⟩
  obtain ⟨b, hb, hm⟩ := hW a ha
  have hi := (hf b hb).2
  unfold InHeapB at hi
  simp only [Hole.Mem, Hole.stop] at hm
  exact Rv64mc.ProofF.Auto.keepA_live hA.1 (by omega) (hp.symm.subset (List.mem_append_left _ hb))
    (by simp only [Hole.Mem, Hole.stop]; omega)

/-- **The heap at a cut with a larger charge** still within `walk`'s own buffers. -/
theorem heapAt_oc8 {M : MachineState} {lv own : List Hole} {j oc oc' : Nat}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hle : oc ≤ oc')
    (hw : oc' ≤ walkOwnP V.bc V.pi V.pf) : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc' := by
  obtain ⟨hp, hf, hn, ⟨τ, hH, hbu⟩, -⟩ := h
  exact ⟨hp, hf, hn, ⟨τ, hH, by omega⟩, hw⟩

/-- **The heap at a cut after an own allocation** of the new blocks `bufs` (a callee's post's allocator and
`PostRel` for `D` bytes), charged to the cut's own buffers. -/
theorem heapAt_own8 {M M' : MachineState} {lv lv' own bufs : List Hole} {j oc τ D : Nat} {g' : LHeap}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hτ : HeapPre V.env.alloc lv [] τ M)
    (hb : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf j + oc)
    (hA' : AllocAt V.env.alloc M' g' lv') (hr : PostRel lv [] τ D lv') (hperm : lv'.Perm (bufs ++ lv))
    (hnew : ∀ b ∈ bufs, b ∉ lv) (hw : oc + D ≤ walkOwnP V.bc V.pi V.pf) :
    Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv' M' (own ++ bufs) j (oc + D) := by
  obtain ⟨g, hA, -, hgτ⟩ := hτ
  have hhi := post_hi hA.1 hgτ hA'.1 hr V.env.alloc_ok.2.1
  have hp : lv'.Perm ((own ++ bufs) ++ V.live) := hperm.trans ((h.perm.append_left bufs).trans (by
    rw [← List.append_assoc]; exact List.perm_append_comm.append_right _))
  refine ⟨hp, fun b hb => ?_, (List.nodup_append.1 (hp.nodup_iff.1 (canon_nodup hA'.1.2.2.1))).1,
    ⟨g'.list.hi, ⟨g', hA', by simp, le_refl _⟩, by omega⟩, hw⟩
  rcases List.mem_append.1 hb with hb | hb
  · exact h.fresh b hb
  · refine ⟨fun hl => hnew b hb (h.perm.symm.subset (List.mem_append_right _ hl)), ?_⟩
    have := hA'.1.2.2.1.block b (hperm.symm.subset (List.mem_append_left _ hb))
    rw [hA'.1.1, hA'.1.2.1] at this
    unfold InHeapB; simp only [Hole.stop] at this; omega

/-! ## Write sets -/

/-- **A heap-using call inside a segment's write set**: entered at or below `sp`, its `out` in the segment's, the
blocks it protects including the cut's. -/
theorem ws8_mw {lv lv' : List Hole} {sp' : Word} {out out' : Word → Prop} {M M1 M2 : MachineState}
    (h : FrameW (WS V lv out) M M1)
    (h2 : FrameW (MayWriteH V.env.stackLimit V.env.alloc lv' [] sp' out') M1 M2) (hsp : sp'.toNat ≤ V.sp.toNat)
    (hout : ∀ a, out' a → out a) (hlv : ∀ b ∈ lv, b ∈ lv') : FrameW (WS V lv out) M M2 :=
  h.trans h2 fun a ha => by
    rcases ha with ha | ha | ha | ⟨h1, h2, h3⟩
    · exact .inl ⟨ha.1, by omega⟩
    · exact .inr (.inl (hout a ha))
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 ⟨b, hlv b hb, by simp, hm⟩⟩))

/-- **A stack-only call inside a segment's write set**: its stack below `sp`, its `out` in the segment's. -/
theorem ws8_stk {lv : List Hole} {sp' : Word} {out out' : Word → Prop} {M M1 M2 : MachineState}
    (h : FrameW (WS V lv out) M M1) (h2 : FrameW (StackW V.env sp' out') M1 M2)
    (hsp : sp'.toNat ≤ V.sp.toNat) (hout : ∀ a, out' a → out a) : FrameW (WS V lv out) M M2 :=
  h.trans h2 fun a ha => by
    rcases ha with ha | ha
    · exact .inl ⟨ha.1, by omega⟩
    · exact .inr (.inl (hout a ha))

/-- **A store into a segment's slots.** -/
theorem ws8_set {lv : List Hole} {out : Word → Prop} {M M1 : MachineState} (h : FrameW (WS V lv out) M M1)
    {a : Word} (ha : out a) (w : Word) : FrameW (WS V lv out) M (M1.setMem a w) :=
  h.setMem (.inr (.inl ha))

/-! ## The layout's and the claims' reads -/

/-- **`committed(0)` read from a layout** whose blocks lie in the heap, its placements' header at `pa`: the length
word `0` gives `None`; otherwise placement `0`'s slot is in a window, in the heap and aligned, its tag's low bit
`0` exactly for `None`, and `committed 0` there. -/
theorem plc8 {env : EnvH} {top : Word} {m M : MachineState} (hW : WindowsH env top m) {a pa bc : Word}
    {l : Model.LayoutRust} {bL : List Hole} (hLA : LayoutAtH M a l bc bL) (hLm : ∀ b ∈ bL, InHeapB env b)
    (hpa : a + BitVec.ofNat 64 GenF.Layouts.Layout.placements = pa) :
    (M.getMem (pa + 16#64) = 0#64 → l.committed 0 = none) ∧
    (M.getMem (pa + 16#64) ≠ 0#64 →
      inWindow (M.getMem (pa + 8#64)) 24 = true ∧ (M.getMem (pa + 8#64)).toNat + 24 ≤ env.alloc.top ∧
      (M.getMem (pa + 8#64)).toNat % 8 = 0 ∧ (M.getMem (M.getMem (pa + 8#64)) &&& 1#64 = 0#64 ↔ l.committed 0 = none) ∧
      OptPlacementAtH M (M.getMem (pa + 8#64)) (l.committed 0)) := by
  obtain ⟨b, hv, hsub⟩ := hLA.placements
  rw [hpa] at hv
  have hlen := hv.len_eq
  obtain ⟨cap, buf, hc, hle, hlt, hpw, hbuf, hpre⟩ := hv.header
  simp only [GenF.Layouts.Vec.len, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.cap] at hlen hc hpw hbuf
  have hl64 : l.placements.length < 2 ^ 64 := by omega
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [hlen] at h0
    have : l.placements.length = 0 := by
      have := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64] at this; simpa using this
    simp [Model.LayoutRust.committed, List.length_eq_zero_iff.1 this]
  · have hpos : 0 < l.placements.length := by
      rcases Nat.eq_zero_or_pos l.placements.length with h | h
      · exact absurd (by rw [hlen, h]) h0
      · exact h
    have he := hv.elem hpos
    simp only [GenF.Layouts.Vec.ptr, Nat.mul_zero, BitVec.add_zero] at he
    have hcm : l.committed 0 = l.placements[0] := by
      simp [Model.LayoutRust.committed, List.getD, List.getElem?_eq_getElem hpos]
    rw [hcm]
    obtain ⟨-, blk, rfl, hba, hbs⟩ := hbuf.resolve_left (by simp only [GenF.Layouts.OptionPlacement.byteSize]; omega)
    have hi := hLm blk (hsub.subset (hpre.subset (List.mem_singleton_self _)))
    unfold InHeapB at hi
    have hal := le_alignSize (GenF.Layouts.OptionPlacement.byteSize * cap)
    simp only [GenF.Layouts.OptionPlacement.byteSize] at hal hbs hpw he
    refine ⟨hW.heap (by omega) (by omega), by omega, by omega, ?_, he⟩
    rcases hpk : l.placements[0] with _ | pl <;> rw [hpk] at he
    · simp only [OptPlacementAtH, GenF.Layouts.OptionPlacement.tagOffset, BitVec.add_zero] at he
      simp [he]
    · obtain ⟨ht, -⟩ := he
      simp only [GenF.Layouts.OptionPlacement.tagOffset, BitVec.add_zero] at ht
      simp [ht]

/-- **A claims' `Vec` kept** by a memory agreeing on its header's three words and its blocks. -/
theorem claims_keep8 {M M' : MachineState} {a : Word} {cs : List LeanVM.Protocol.Verifier.ColumnClaim}
    {bs : List Hole} (h : ColumnClaimsAtH M a cs bs) (h0 : M'.getMem a = M.getMem a)
    (h8 : M'.getMem (a + 8#64) = M.getMem (a + 8#64)) (h16 : M'.getMem (a + 16#64) = M.getMem (a + 16#64))
    (hb : BK M M' bs) : ColumnClaimsAtH M' a cs bs := by
  obtain ⟨c, -, hc, hl, hB⟩ := Cut.ClaimBuf.of_vec8 h
  exact Cut.ClaimBuf.to_vec8 (hB.keep8 hb) (h0.trans hc) h8 (h16.trans hl)

end Rv64mc.ProofF.Walk

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.Cut.Md.keep8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.Md.keep8

/-- info: 'Rv64mc.ProofF.Walk.Cut.Md.pub8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.Md.pub8

/-- info: 'Rv64mc.ProofF.Walk.Cut.ClaimBuf.of_vec8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.ClaimBuf.of_vec8

/-- info: 'Rv64mc.ProofF.Walk.Cut.ClaimBuf.to_vec8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.ClaimBuf.to_vec8

/-- info: 'Rv64mc.ProofF.Walk.Cut.ClaimBuf.keep8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.ClaimBuf.keep8

/-- info: 'Rv64mc.ProofF.Walk.Cut.ClaimBuf.push8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.ClaimBuf.push8

/-- info: 'Rv64mc.ProofF.Walk.O8.out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.O8.out

/-- info: 'Rv64mc.ProofF.Walk.Fix8.pub8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Fix8.pub8

/-- info: 'Rv64mc.ProofF.Walk.Fix8.bk8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Fix8.bk8

/-- info: 'Rv64mc.ProofF.Walk.Ok.fix8_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Ok.fix8_keep

/-- info: 'Rv64mc.ProofF.Walk.heapAt_disj8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.heapAt_disj8

/-- info: 'Rv64mc.ProofF.Walk.heapAt_mem8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.heapAt_mem8

/-- info: 'Rv64mc.ProofF.Walk.heapAt_blk8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.heapAt_blk8

/-- info: 'Rv64mc.ProofF.Walk.heapAt_oc8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.heapAt_oc8

/-- info: 'Rv64mc.ProofF.Walk.heapAt_own8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.heapAt_own8

/-- info: 'Rv64mc.ProofF.Walk.ws8_mw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.ws8_mw

/-- info: 'Rv64mc.ProofF.Walk.ws8_stk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.ws8_stk

/-- info: 'Rv64mc.ProofF.Walk.ws8_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.ws8_set

/-- info: 'Rv64mc.ProofF.Walk.plc8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.plc8

/-- info: 'Rv64mc.ProofF.Walk.claims_keep8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.claims_keep8
