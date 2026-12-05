/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideGrow

  **Part B37's totals push** (wave B2), labels 3340 to 3364 and 3387 to 3394: `tree_values[side]` read (the bound
  check at 3341 never fails, `side < 3`), the totals grown on side `0` (capacity `0` to four, `RawVec::grow_one` at
  3391), side `k`'s total pushed; to 3365.

  ## Main results

  * `heapAt_grow0`: `HeapAt` across a grow from capacity `0`
  * `push_val`: the pushed limbs are side `k`'s total's
  * `Vx.b37_push`: the run, from `Tl` at 3340 to `Tl` at 3365 with the total pushed
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideFree

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Auto (AllocAtS GrowNew GrowHdr GrowHdrW)
open Rv64mc.ProofF.Alloc.Hyps (GrowOneSpecT oldBlocks growLive)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`HeapAt` across a grow from capacity `0`**: the new block in use, owned between `A` and `B`. -/
theorem heapAt_grow0 {A B : List Hole} {spent τ ptr nc al sz q : Nat} {g g' : Rv64mc.Heap.Llff.LHeap}
    {M M' : MachineState} (h : HeapAt env live0 τ0 live M (A ++ B) spent) (hτ : τ ≤ τ0 + spent)
    (hN : GrowNew env g live τ 0 ptr nc al sz q g' M') :
    HeapAt env live0 τ0 (growLive live 0 ptr sz q nc) M' (A ++ ⟨q, alignSize (sz * nc)⟩ :: B)
      (spent + alignSize (sz * nc)) := by
  have hp : (growLive live 0 ptr sz q nc).Perm ((A ++ ⟨q, alignSize (sz * nc)⟩ :: B) ++ live0) := by
    simp only [growLive, ↓reduceIte]
    rw [List.append_assoc, List.cons_append]
    exact (h.perm.cons _).trans (by rw [List.append_assoc]; exact List.perm_middle.symm)
  exact ⟨hp, ⟨τ + alignSize (sz * nc), g', hN.mem, by simp, hN.top⟩,
    ⟨τ + alignSize (sz * nc), ⟨g', hN.mem, by simp, hN.top⟩, by omega⟩⟩

/-- `Model.limbs` of a sum is the limbs' XOR. -/
theorem limbs_add' (b f : E) :
    Model.limbs (b + f) = ((Model.limbs b).1 ^^^ (Model.limbs f).1, (Model.limbs b).2 ^^^ (Model.limbs f).2) := by
  rw [← Model.eAdd_eq]; rfl

/-- **The pushed limbs** (labels 3351 to 3361): `known + pr` from the accumulator, the selectors' sum, one and
`tree_values[side]`, side `k`'s total. -/
theorem push_val {x10 x11 a0 a1 t0 t1 : Word} {sel kp tv : E} (hx : (x10, x11) = Model.limbs sel)
    (ha : (a0, a1) = Model.limbs kp) (ht : (t0, t1) = Model.limbs tv) :
    (((a0 ^^^ x10) ^^^ t0) ^^^ 1#64, (x11 ^^^ a1) ^^^ t1) = Model.limbs (tv + kp + (sel + 1)) := by
  rw [limbs_add', limbs_add', limbs_add', Model.limbs_one, ← hx, ← ha, ← ht]
  simp only [Model.eOne, Prod.mk.injEq]
  constructor <;> ac_rfl

/-- **A frame word a call does not name** is kept. -/
theorem Vx.call_keep (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {lv own : List Hole}
    {out : Word → Prop} {M M1 : MachineState}
    (hf : FrameW (MayWriteH env.stackLimit env.alloc lv own (spOf R0) out) M M1) {c : Nat} (hc : c < 0x5d0)
    (ho : ¬ out (spOf R0 + BitVec.ofNat 64 c)) :
    M1.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  have hlay := env.layout
  have hst := env.stat_le_stack
  have hao := env.alloc_ok.2.2.1
  have e := V.frame_toNat (R0 := R0) hc
  refine hf _ ?_
  rintro (h | h | h | ⟨h1, h2, -⟩)
  · omega
  · exact ho h
  · omega
  · omega

/-- **The blocks a push may not write**: those in use but the totals', holding `Tl`'s other blocks and the entry's. -/
theorem tl_lv {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fn : List (List Form)} {ts' : List E} {bt own : List Hole}
    {spent : Nat} {S : SideVals} {pr : E} {tsN : List E}
    (h : Tl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn ts' bt own spent S pr
      tsN) {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc m g live) :
    (∀ x ∈ sideOwn bL wb bp bm bk bb bfs bfm [] R0 m, x ∈ live.filter (· ∉ bt)) ∧
      (∀ x ∈ live0, x ∈ live.filter (· ∉ bt)) ∧ (∀ x ∈ live.filter (· ∉ bt), x ∈ live) ∧
      (∀ x ∈ live.filter (· ∉ bt), x ∉ bt) := by
  have e : sideOwn bL wb bp bm bk bb bfs bfm bt R0 m = sideOwn bL wb bp bm bk bb bfs bfm [] R0 m ++ bt := by
    simp [sideOwn]
  have hp := h.heap.perm
  rw [e] at hp
  have hnd := hp.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have d1 := (List.nodup_append.1 (hnd.sublist ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _)))).2.2
  have d2 := (List.nodup_append.1 (hnd.sublist (((List.sublist_append_right _ bt).trans
    (List.sublist_append_left _ own)).append (List.Sublist.refl live0)))).2.2
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => (List.mem_filter.1 hx).1, fun x hx => ?_⟩
  · refine List.mem_filter.2 ⟨hp.symm.subset (by simp [hx]), decide_eq_true fun hb => d1 x hx x hb rfl⟩
  · refine List.mem_filter.2 ⟨hp.symm.subset (by simp [hx]), decide_eq_true fun hb => d2 x hb x hx rfl⟩
  · exact of_decide_eq_true (List.mem_filter.1 hx).2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 300000 in -- one executor run: the total's push past the grown or kept buffer
set_option rv_sym.heap true in
/-- **Labels 3350 to 3364**: from the totals of capacity four at `M1` (grown or not), side `k`'s total pushed; to
3365, the shifted fingerprints' capacity in `x13`. -/
theorem Vx.b37_pushRun (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fn : List (List Form)} {ts : List E} {bt : List Hole} {spent : Nat}
    {S : SideVals} {pr : E}
    (h : Tl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn ts bt
      (shB R0 m ++ rcB R0 m) spent S pr ts)
    {lv : List Hole} (hlv : ∀ x ∈ sideOwn bL wb bp bm bk bb bfs bfm [] R0 m, x ∈ lv)
    (h0 : ∀ x ∈ live0, x ∈ lv)
    (hsub : ∀ x ∈ lv, x ∈ live) {M1 : MachineState}
    (hf1 : FrameW (fun x => StepW env lv (spOf R0) x ∨ FSb R0 Wt x) m M1) {live1 bt1 : List Hole} {spent1 : Nat}
    (hlv1 : ∀ x ∈ lv, x ∈ live1) (hdis : ∀ x ∈ lv, x ∉ bt1)
    (hT1 : EVecAtH M1 (spOf R0 + 0x390#64) (ts.map Model.limbs) bt1) (hc1 : M1.getMem (spOf R0 + 0x390#64) = 4#64)
    (hH1 : HeapAt env live0 τ0 live1 M1 (sideOwn bL wb bp bm bk bb bfs bfm bt1 R0 M1 ++ (shB R0 m ++ rcB R0 m))
      spent1) (hsp : spent1 ≤ spentTo l bc (18 + k))
    (hown : ∀ c ∈ [0xd0, 0x508, 0xd8, 0xe0], M1.getMem (spOf R0 + BitVec.ofNat 64 c) =
      m.getMem (spOf R0 + BitVec.ofNat 64 c))
    (hacc : (M1.getMem (spOf R0 + 0x108#64), M1.getMem (spOf R0 + 0x100#64)) = Model.limbs (S.known + pr))
    {regs1 : Reg → Word} (r2 : regs1 .x2 = spOf R0) (r24 : regs1 .x24 = regs .x24) (r26 : regs1 .x26 = regs .x26)
    (r27 : regs1 .x27 = regs .x27) (hx : (regs1 .x10, regs1 .x11) = Model.limbs ((S.fsel ++ S.tsel).foldl (· + ·) 0))
    (ht : (regs1 .x18, regs1 .x8) = Model.limbs (B.mid.tv.getD k 0))
    (h9 : regs1 .x9 = M1.getMem (spOf R0 + 0x3a0#64))
    (hk : ∀ live' regs' m' bt' spent', spent' ≤ spentTo l bc (18 + k) →
      Tl env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn
      (ts ++ [sideTot B.mid.tv k S pr]) bt' (shB R0 m' ++ rcB R0 m') spent' S pr ts →
      regs' .x13 = m'.getMem (spOf R0 + 0x508#64) → Run p i Q ret top rest m0 6730 regs' m') :
    Run p i Q ret top rest m0 6700 regs1 M1 := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top M1 := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have e3a0 : spOf R0 + 0x3a0#64 = top + 18446744073709551056#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs1 .x2 = top + 18446744073709550128#64 ∧ regs1 .x9 = M1.getMem (top + 18446744073709551056#64) :=
    ⟨r2.trans V.sp_eq, h9.trans (by rw [e3a0])⟩
  have hv : (((M1.getMem (spOf R0 + 0x108#64) ^^^ regs1 .x10) ^^^ regs1 .x18) ^^^ 1#64,
      (regs1 .x11 ^^^ M1.getMem (spOf R0 + 0x100#64)) ^^^ regs1 .x8) = Model.limbs (sideTot B.mid.tv k S pr) := by
    rw [push_val hx hacc ht, sideTot]
    congr 1
    ring
  have hk3 := h.model.2.1
  have htl := h.model.2.2
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have P2 := (Vx.push_tl V h hlv h0 hsub hf1 hlv1 hdis hT1 hc1 hH1 hv h.fr.sp rfl rfl rfl).2
  obtain ⟨τ1, ⟨g1, hA1, -, -⟩, -⟩ := hH1.budget
  have hT1' := hT1
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, hlen, -, hlt, -, hbuf, -, -, hbt⟩ := hT1'
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero, BitVec.add_assoc,
    BitVec.reduceAdd, List.length_map, GenF.Layouts.E.byteSize] at hcap hptr hlen hbuf
  have ec : cap = 4 := by
    have := congrArg BitVec.toNat (hcap.symm.trans hc1)
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  subst ec
  rcases hbuf with ⟨h0', -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  have hb1 : b ∈ live1 := hH1.perm.symm.subset (by simp [sideOwn, hbt])
  obtain ⟨c1, c2, c3⟩ := allocAt_block hA1 hb1
  have hal := le_alignSize (16 * 4)
  rw [hbs] at c2
  have eA : (ptr + BitVec.ofNat 64 ts.length <<< 4).toNat = ptr.toNat + 16 * ts.length := shl4 (by omega)
  have eA8 : (ptr + BitVec.ofNat 64 ts.length <<< 4 + 8#64).toNat = ptr.toNat + 16 * ts.length + 8 := by
    rw [BitVec.toNat_add, eA]; simp only [BitVec.toNat_ofNat]; omega
  have w0 : inWindow (M1.getMem (spOf R0 + 920#64) + M1.getMem (spOf R0 + 928#64) <<< 4) 8 = true := by
    rw [hptr, hlen]; exact hw.heap (by rw [eA]; omega) (by rw [eA]; omega)
  have w1 : inWindow (M1.getMem (spOf R0 + 920#64) + M1.getMem (spOf R0 + 928#64) <<< 4 + 8#64) 8 = true := by
    rw [hptr, hlen]; exact hw.heap (by rw [eA8]; omega) (by rw [eA8]; omega)
  have a0 : (M1.getMem (spOf R0 + 920#64) + M1.getMem (spOf R0 + 928#64) <<< 4).toNat % 8 = 0 := by
    rw [hptr, hlen, eA]; omega
  have a1 : (M1.getMem (spOf R0 + 920#64) + M1.getMem (spOf R0 + 928#64) <<< 4 + 8#64).toNat % 8 = 0 := by
    rw [hptr, hlen, eA8]; omega
  have n0 := hw.noCodeAt w0 (by decide)
  have n1 : ∀ v, noCodeAt (M1.setMem (M1.getMem (spOf R0 + 920#64) + M1.getMem (spOf R0 + 928#64) <<< 4) v)
      (M1.getMem (spOf R0 + 920#64) + M1.getMem (spOf R0 + 928#64) <<< 4 + 8#64) 8 = true :=
    fun v => (V.win.after (by simp only [MachineState.code_setMem]; exact hcd)).noCodeAt w1 (by decide)
  rv_introT hR
  rv_symTH hp stop [6730] with [hL]
  all_goals simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero] at *
  all_goals try first | exact w0 | exact w1 | exact a0 | exact a1 | exact n0 | exact n1 _
  refine hk _ _ _ _ _ hsp ((Vx.push_tl V h hlv h0 hsub hf1 hlv1 hdis hT1 hc1 hH1 hv (Tactic.rf_get_x2 ..)
    ((Tactic.rf_get_x24 ..).trans r24) ((Tactic.rf_get_x26 ..).trans r26) ((Tactic.rf_get_x27 ..).trans r27)).1.own_eq
    ?_) ?_ (by simpa only [MachineState.code_setMem] using hcd)
  · simp only [shB, rcB, P2 0xd0 (by decide) (by decide), P2 0x508 (by decide) (by decide),
      P2 0xd8 (by decide) (by decide), P2 0xe0 (by decide) (by decide), hown 0xd0 (by simp), hown 0x508 (by simp),
      hown 0xd8 (by simp), hown 0xe0 (by simp)]
  · rw [Tactic.rf_get_x13, P2 0x508 (by decide) (by decide)]

/-- **`tree_values[side]`'s two words** lie in the heap's window, aligned. -/
theorem tv_win {M : MachineState} {ptr : Word} {k vcap : Nat} (hw : WindowsH env top M) (hk : k < 3)
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g live) (hb : BufLive live ptr 3 vcap) :
    inWindow (ptr + BitVec.ofNat 64 (16 * k)) 8 = true ∧ (ptr + BitVec.ofNat 64 (16 * k)).toNat % 8 = 0 ∧
      inWindow (ptr + BitVec.ofNat 64 (16 * k) + 8#64) 8 = true ∧
      (ptr + BitVec.ofNat 64 (16 * k) + 8#64).toNat % 8 = 0 := by
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  rcases hb with ⟨-, h3⟩ | ⟨hin, h3, h8⟩
  · omega
  have hc0 : vcap ≠ 0 := by omega
  have eB : eBuf ptr vcap = [⟨ptr.toNat, alignSize (16 * vcap)⟩] := by simp [eBuf, vBuf, hc0]
  obtain ⟨c1, c2, -⟩ := allocAt_block hA (hin _ (by rw [eB]; exact List.mem_singleton_self _))
  have hal := le_alignSize (16 * vcap)
  dsimp only at c1 c2
  have e0 : (ptr + BitVec.ofNat 64 (16 * k)).toNat = ptr.toNat + 16 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e8 : (ptr + BitVec.ofNat 64 (16 * k) + 8#64).toNat = ptr.toNat + 16 * k + 8 := by
    rw [BitVec.toNat_add, e0]; simp only [BitVec.toNat_ofNat]; omega
  exact ⟨hw.heap (by omega) (by omega), by omega, hw.heap (by omega) (by omega), by omega⟩

set_option maxRecDepth 8000 in
set_option rv_sym.heap true in
/-- **Labels 3340 to 3349 for side `k ≥ 1`**: the totals already of capacity four; to the push at 3350. -/
theorem Vx.b37_push1 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fn : List (List Form)} {ts : List E} {bt : List Hole} {spent : Nat}
    {S : SideVals} {pr : E}
    (h : Tl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn ts bt
      (shB R0 m ++ rcB R0 m) spent S pr ts) (hk1 : k ≠ 0) (hsp : spent ≤ spentTo l bc (18 + k))
    (hx : (regs .x10, regs .x11) = Model.limbs ((S.fsel ++ S.tsel).foldl (· + ·) 0))
    (hk : ∀ live' regs' m' bt' spent', spent' ≤ spentTo l bc (18 + k) →
      Tl env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn
      (ts ++ [sideTot B.mid.tv k S pr]) bt' (shB R0 m' ++ rcB R0 m') spent' S pr ts →
      regs' .x13 = m'.getMem (spOf R0 + 0x508#64) → Run p i Q ret top rest m0 6730 regs' m') :
    Run p i Q ret top rest m0 6680 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hk3 := h.model.2.1
  have htl := h.model.2.2
  have htv := (chkd_lens h.model.1.1).1
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hts : ts ≠ [] := fun e => hk1 (by rw [← htl, e]; rfl)
  have hc4 : m.getMem (spOf R0 + 912#64) = 4#64 := by have := h.totals.2; simpa [hts] using this
  have hl4 : m.getMem (spOf R0 + 928#64) = BitVec.ofNat 64 k := by
    obtain ⟨_, _, _, _, -, -, hlen, -⟩ := h.totals.1
    simp only [GenF.Layouts.Vec.len, BitVec.add_assoc, BitVec.reduceAdd, List.length_map, htl] at hlen
    exact hlen
  have hval := h.rest.kept.values
  have W := tv_win hw hk3 hA hval.1
  rw [← h.k16] at W
  have LV := tl_lv h hA
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x24 = BitVec.ofNat 64 k :=
    ⟨h.fr.sp.trans V.sp_eq, h.side⟩
  rv_introT hR
  rv_symTH hp stop [6700, 6774, 7190] with [hL]
  all_goals simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero] at *
  all_goals try first | exact W.1 | exact W.2.1 | exact W.2.2.1 | exact W.2.2.2
  · rw [h.rest.values_len] at hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    omega
  · rw [hc4, hl4] at hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    omega
  · have hE := hval.2 k (by omega)
    simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero] at hE
    rw [← h.k16] at hE
    exact Vx.b37_pushRun V h LV.1 LV.2.1 LV.2.2.1 (FrameW.refl _ _) (fun _ hx => LV.2.2.1 _ hx) LV.2.2.2 h.totals.1 hc4
      h.heap hsp (fun _ _ => rfl) h.acc (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x24 ..).trans h.side.symm)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (by rw [Tactic.rf_get_x10, Tactic.rf_get_x11]; exact hx)
      (by rw [Tactic.rf_get_x18, Tactic.rf_get_x8, hE.1, hE.2, List.getD_eq_getElem _ _ (by omega)])
      (Tactic.rf_get_x9 ..) hk hcd

set_option maxRecDepth 8000 in
set_option maxHeartbeats 250000 in -- one executor run: the totals grown through the `grow_one` call
set_option rv_sym.heap true in
/-- **Labels 3340 to 3349 and 3387 to 3394 for side `0`**: the totals grown from capacity `0` to four
(`RawVec::grow_one`, 3391); to the push at 3350. -/
theorem Vx.b37_push0 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nG : Nat}
    (hG : GrowOneSpecT env 8 16 p L.rawVecE_GrowOne.idx nG) (hnG : 0x5d0 + nG ≤ need)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {fn : List (List Form)} {ts : List E} {bt : List Hole} {spent : Nat}
    {S : SideVals} {pr : E}
    (h : Tl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 0 fn ts bt
      (shB R0 m ++ rcB R0 m) spent S pr ts) (hsp : spent + alignSize (16 * 4) ≤ spentTo l bc 18)
    (hx : (regs .x10, regs .x11) = Model.limbs ((S.fsel ++ S.tsel).foldl (· + ·) 0))
    (hk : ∀ live' regs' m' bt' spent', spent' ≤ spentTo l bc (18 + 0) →
      Tl env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 0 fn
      (ts ++ [sideTot B.mid.tv 0 S pr]) bt' (shB R0 m' ++ rcB R0 m') spent' S pr ts →
      regs' .x13 = m'.getMem (spOf R0 + 0x508#64) → Run p i Q ret top rest m0 6730 regs' m') :
    Run p i Q ret top rest m0 6680 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hx2 := V.x2
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := hw.top_le
  have hae := V.hae
  have htl := h.model.2.2
  have htv := (chkd_lens h.model.1.1).1
  have e0 : ts = [] := List.eq_nil_of_length_eq_zero htl
  subst e0
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have hc0 : m.getMem (spOf R0 + 912#64) = 0#64 := by have := h.totals.2; simpa using this
  obtain ⟨cap, ptr, buf, ebs, hcap, -, hlen, -, hlt, -, hbuf, hebl, -, hbt⟩ := h.totals.1
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.len, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd,
    List.length_map, List.length_nil] at hcap hlen hebl
  have ec : cap = 0 := by
    have := congrArg BitVec.toNat (hcap.symm.trans hc0)
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  subst ec
  have ebt : bt = [] := by
    rcases hbuf with ⟨-, rfl⟩ | ⟨h0, -⟩
    · rw [hbt, List.length_eq_zero_iff.1 hebl]; rfl
    · omega
  subst ebt
  have hval := h.rest.kept.values
  have W := tv_win (k := 0) hw (by decide) hA hval.1
  rw [← h.k16] at W
  have LV := tl_lv h hA
  have g390 := hdr_win V (nD := 0) (c := 0x390) V.need hw (by decide) (by decide)
  have g398 := hdr_win V (nD := 0) (c := 0x398) V.need hw (by decide) (by decide)
  have e390 : top + 18446744073709551040#64 = spOf R0 + 0x390#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e398 : top + 18446744073709551048#64 = spOf R0 + 0x398#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hown : oldBlocks 0 (m.getMem (top + 18446744073709551048#64)).toNat 16 = [] := by simp [oldBlocks]
  have hg := hG.siteHdr hae (g := g) (lv := live) hτg (a := top + 18446744073709551040#64) (cap := 0)
    (ptr := (m.getMem (top + 18446744073709551048#64)).toNat) (s := 16) (n := 4) hown
  have t912 : (spOf R0 + 912#64).toNat = (spOf R0).toNat + 0x390 := V.frame_toNat (c := 0x390) (by decide)
  have t920 : (spOf R0 + 920#64).toNat = (spOf R0 + 912#64).toNat + 8 := by
    rw [show (920#64 : Word) = BitVec.ofNat 64 0x398 from rfl, V.frame_toNat (by decide), t912]
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x24 = 0#64 := ⟨h.fr.sp.trans V.sp_eq, h.side⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [6700, 7190] with [hL, hnG] using [hg]
  all_goals subst hP
  all_goals simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero] at *
  all_goals try first | exact W.1 | exact W.2.1 | exact W.2.2.1 | exact W.2.2.2
  · rw [h.rest.values_len] at hc
    exact absurd hc (by decide)
  · have := V.stk; omega
  · exact V.static h.fr.frame
  · exact AllocAtS.intro hA
  · refine ⟨rfl, ?_, ?_, rfl, ?_⟩
    · show memNat m (spOf R0 + 912#64).toNat = 0
      rw [memNat_word rfl, hc0]; rfl
    · show memNat m ((spOf R0 + 912#64).toNat + 8) = (m.getMem (spOf R0 + 920#64)).toNat
      rw [← t920, memNat_word rfl]
    · show max (2 * memNat m (spOf R0 + 912#64).toNat) 4 = 4
      rw [memNat_word rfl, hc0]; rfl
  · exact .inl ⟨by omega, by omega⟩
  · simp
  · intro fr st r' m' hs' hacc
    have hB : spent + alignSize (16 * 4) ≤ vbbP l bc := by
      have := spentTo_side l bc (k := 1) (by decide)
      have := spentTo_side l bc (k := 2) (by decide)
      have := spentTo_twenty l bc
      simp only [Nat.reduceAdd] at *
      omega
    exact V.hstop fr st r' m' ⟨hs'.1, .inl (stop_room hs'.2 hτ hB)⟩ hacc
  · obtain ⟨q, g', hN, hm4, hmq, -⟩ := hret1_16
    have hfr : FrameW (MayWriteH env.stackLimit env.alloc live [] (spOf R0)
        (fun x => x = spOf R0 + 912#64 ∨ x = spOf R0 + 912#64 + 8)) m m1 := fun a ha => hret1_14 a (by
      simp only [GrowHdrW, HeapW, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2]; exact ha)
    have e8 : spOf R0 + 912#64 + 8 = spOf R0 + BitVec.ofNat 64 0x398 := by rw [BitVec.add_assoc]; rfl
    have kp : ∀ c, c < 0x5d0 → c ≠ 0x390 → c ≠ 0x398 →
        m1.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc h1 h2 =>
      Vx.call_keep V hfr hc fun ho => by
        have tc := V.frame_toNat (R0 := R0) hc
        rcases ho with e | e
        · have := congrArg BitVec.toNat e; omega
        · rw [e8] at e; have := congrArg BitVec.toNat e
          rw [V.frame_toNat (c := 0x398) (by decide)] at this; omega
    have hf1 : FrameW (fun x => StepW env (live.filter (· ∉ [])) (spOf R0) x ∨ FSb R0 Wt x) m m1 := fun x hx =>
      hfr x (by
        rintro (h1 | h1 | h1 | ⟨h1, h2, h3⟩)
        · exact hx (.inl (.inl h1))
        · rcases h1 with rfl | rfl
          · exact hx (.inr (Vx.blk_fsw V (c := 0x390) (by decide) (by decide)))
          · rw [e8] at hx; exact hx (.inr (Vx.blk_fsw V (c := 0x398) (by decide) (by decide)))
        · exact hx (.inl (.inr (.inr (.inl h1))))
        · exact hx (.inl (.inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ =>
            h3 ⟨b, LV.2.2.1 b hb, by simp, hm⟩⟩)))))
    have hq64 : q + 64 ≤ env.alloc.top := le_trans (Nat.add_le_add_left (le_alignSize (16 * 4)) q) hN.hi
    have eq : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat]; omega
    have w0 : m1.getMem (spOf R0 + 912#64) = 4#64 := by
      apply BitVec.eq_of_toNat_eq; rw [← memNat_word rfl, hm4]; rfl
    have w8 : m1.getMem (spOf R0 + 920#64) = BitVec.ofNat 64 q := by
      apply BitVec.eq_of_toNat_eq; rw [← memNat_word t920, hmq, eq]
    have w16 : m1.getMem (spOf R0 + 928#64) = m.getMem (spOf R0 + 928#64) := kp 0x3a0 (by decide) (by decide)
      (by decide)
    have hT1 : EVecAtH m1 (spOf R0 + 0x390#64) (([] : List E).map Model.limbs) [⟨q, alignSize (16 * 4)⟩] := by
      refine ⟨4, BitVec.ofNat 64 q, [⟨q, alignSize (16 * 4)⟩], [],
        by simpa only [GenF.Layouts.Vec.cap, BitVec.add_zero] using w0,
        by simpa only [GenF.Layouts.Vec.ptr, BitVec.add_assoc, BitVec.reduceAdd] using w8, ?_, by simp, by decide,
        by simp only [GenF.Layouts.E.byteSize]; omega,
        .inr ⟨by decide, ⟨q, alignSize (16 * 4)⟩, rfl, eq.symm, rfl⟩,
        rfl,
        fun k hk => absurd hk (by simp), by simp⟩
      simp only [GenF.Layouts.Vec.len, BitVec.add_assoc, BitVec.reduceAdd, List.map_nil, List.length_nil]
      rw [w16, hlen]
    have eS : sideOwn bL wb bp bm bk bb bfs bfm [⟨q, alignSize (16 * 4)⟩] R0 m1 =
        sideOwn bL wb bp bm bk bb bfs bfm [] R0 m ++ [⟨q, alignSize (16 * 4)⟩] := by
      refine (sideOwn_congr fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> exact kp _ (by decide) (by decide) (by decide)).trans ?_
      simp [sideOwn]
    have H := heapAt_grow0 (A := sideOwn bL wb bp bm bk bb bfs bfm [] R0 m) (B := shB R0 m ++ rcB R0 m)
      (by simpa only [sideOwn, List.append_nil] using h.heap) hτ hN
    have hE := hval.2 0 (by omega)
    simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero] at hE
    rw [← h.k16] at hE
    refine Vx.b37_pushRun V h LV.1 LV.2.1 LV.2.2.1 hf1
      (live1 := growLive live 0 (m.getMem (spOf R0 + 920#64)).toNat 16 q 4) (fun x hx => by
        simp only [growLive, ↓reduceIte]; exact List.mem_cons_of_mem _ (LV.2.2.1 x hx))
      (fun x hx hq => hN.fresh (by rw [List.mem_singleton.1 hq] at hx; exact LV.2.2.1 _ hx)) hT1 w0
      (by rw [eS]; simpa only [List.append_assoc, List.singleton_append] using H) (by simpa using hsp)
      (fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> exact kp _ (by decide) (by decide) (by decide))
      (by rw [kp 0x108 (by decide) (by decide) (by decide), kp 0x100 (by decide) (by decide) (by decide)]
          exact h.acc)
      (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x24 ..).trans h.side.symm) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
      (by rw [Tactic.rf_get_x10, Tactic.rf_get_x11]; exact hx)
      (by rw [Tactic.rf_get_x18, Tactic.rf_get_x8, hE.1, hE.2, List.getD_eq_getElem _ _ (by omega)])
      ((Tactic.rf_get_x9 ..).trans w16.symm) hk (hret1_17.trans hcd)
  · exact absurd (by rw [hlen, hc0]) hc

/-- **Labels 3340 to 3364 and 3387 to 3394**: from `Tl` at 3340, the totals grown on side `0` (the grow site at 3391
within `spentTo 18`), side `k`'s total pushed; to 3365 with the spent amount within `spentTo (18 + k)`. -/
theorem Vx.b37_push (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nG : Nat}
    (hG : GrowOneSpecT env 8 16 p L.rawVecE_GrowOne.idx nG) (hnG : 0x5d0 + nG ≤ need)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fn : List (List Form)} {ts : List E} {bt : List Hole} {S : SideVals} {pr : E}
    (h : Tl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn ts bt
      (shB R0 m ++ rcB R0 m) (spentTo l bc (18 + k) - alignSize (4 * GenF.Layouts.E.byteSize)) S pr ts)
    (hx : (regs .x10, regs .x11) = Model.limbs ((S.fsel ++ S.tsel).foldl (· + ·) 0))
    (hk : ∀ live' regs' m' bt' spent', spent' ≤ spentTo l bc (18 + k) →
      Tl env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn
      (ts ++ [sideTot B.mid.tv k S pr]) bt' (shB R0 m' ++ rcB R0 m') spent' S pr ts →
      regs' .x13 = m'.getMem (spOf R0 + 0x508#64) → Run p i Q ret top rest m0 6730 regs' m') :
    Run p i Q ret top rest m0 6680 regs m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine Vx.b37_push0 V hG hnG h ?_ hx hk
    have := spentTo_side l bc (k := 0) (by decide)
    simp only [sideP, GenF.Layouts.E.byteSize, Nat.reduceMul, Nat.reduceAdd] at this ⊢
    omega
  · exact Vx.b37_push1 V h (by omega) (Nat.sub_le _ _) hx hk

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.Vx.b37_push' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Vx.b37_push

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
