/-
  Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Push

  **The claim built and the vector made room for** (labels 58 to 65 and 79 to 85): the claim's value and the `Eq`
  tag stored at `sp`, then, where the vector is full, `do_reserve_and_handle(self, len, 1, 80)`
  (`GrowSpecT.siteHdr`); to label 66 (`I66`) or the reserve's stop.
-/

import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Call

namespace Rv64mc.ProofF.Multilinear.ExtendClaims

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Auto (AllocAtS GrowNew GrowHdr GrowHdrW)
open Rv64mc.ProofF.Shared.Contracts (ClaimArrH capTo growsP claimCost extendP ExtendClaimsPre ExtendClaimsFail
  StackPointPre stackPointP ESliceH capTo_room capTo_full)
open Rv64mc.GenF.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat} {top : Word}
  {R0 : Reg → Word} {m0 : MachineState} {cs : List (Model.StackWeightRust × E)} {claims : List ColumnClaim}
  {l : Model.LayoutRust} {cbs : List (List Hole)} {bc : Word} {lbs live own : List Hole} {τ : Nat}
  {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- **The claim's value and tag stored** at `sp + 64` and `sp`: what the loop keeps, `stack_point`'s result at
`sp + 8`, the allocator. -/
theorem Fx.stores (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {g : LHeap}
    {lv bufs spb : List Hole} {M M2 : MachineState} {xs : List (Model.StackWeightRust × E)} {es : List (Word × Word)}
    (hK : Saved top R0 m0 M) (hF : FrameW (HeapW env live own XOut R0 m0) m0 M)
    (hA : AllocAt env.alloc M g lv) (hperm : lv.Perm (spb ++ (bufs ++ live.diff own)))
    (hSC : StackClaimsAtH M (R0 .x10) xs bufs) (hvec : EVecAtH M (top + 0xffffffffffffff68#64) es spb)
    (hF2 : FrameW (fun y => top.toNat - 160 ≤ y.toNat ∧ y.toNat < top.toNat - 152 ∨
      top.toNat - 96 ≤ y.toNat ∧ y.toNat < top.toNat - 80) M M2) :
    Saved top R0 m0 M2 ∧ FrameW (HeapW env live own XOut R0 m0) m0 M2 ∧ AllocAt env.alloc M2 g lv ∧
      StackClaimsAtH M2 (R0 .x10) xs bufs ∧ memNat M2 (R0 .x10).toNat = memNat M (R0 .x10).toNat ∧
      EVecAtH M2 (top + 0xffffffffffffff68#64) es spb ∧
      (∀ o, o < 24 → M2.getMem (R0 .x10 + BitVec.ofNat 64 o) = M.getMem (R0 .x10 + BitVec.ofNat 64 o)) := by
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have ht := F.room
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hW
  have hlv : ∀ b ∈ live, b ∉ own → b ∈ lv := fun b hb ho =>
    hperm.mem_iff.2 (List.mem_append_right _ (List.mem_append_right _ (List.mem_diff_of_mem hb ho)))
  have hbl : ∀ b ∈ bufs, b ∈ lv := fun b hb =>
    hperm.mem_iff.2 (List.mem_append_right _ (List.mem_append_left _ hb))
  have hsb : ∀ b ∈ spb, b ∈ lv := fun b hb => hperm.mem_iff.2 (List.mem_append_left _ hb)
  have e152 : (top + 0xffffffffffffff68#64).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
  have e160 : (top + 0xffffffffffffff60#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  obtain ⟨hK2, hF2', hSC2, hc2⟩ := F.keepStep (Out := fun _ _ y => top.toNat - 160 ≤ y.toNat ∧
    y.toNat < top.toNat - 152 ∨ top.toNat - 96 ≤ y.toNat ∧ y.toNat < top.toNat - 80)
    (r := fun _ => top + 0xffffffffffffff60#64) hA hlv hbl (by rw [e160]; omega)
    (fun y h => by rcases h with h | h <;> omega) hK hF hSC (hF2.mono fun a h => .inr (.inl h))
  refine ⟨hK2, hF2', allocAt_keep hA hF2 fun a h => by rcases h with h | h <;> omega, hSC2, hc2,
    evec_move hvec (fun o ho _ => hF2 _ fun h => ?_) fun y ⟨b, hb, hm⟩ => hF2 y fun h => ?_, fun o ho => hF2 _ ?_⟩
  · simp only at h; rw [toNat_add_ofNat (by omega), e152] at h; omega
  · obtain ⟨b1, b2, -⟩ := allocAt_block hA (hsb b hb)
    simp only [Hole.Mem, Hole.stop] at hm
    rcases h with h | h <;> omega
  · obtain ⟨-, hs⟩ := F.self
    obtain ⟨w0, -⟩ := F.selfWin
    have := win_end w0
    intro h
    rw [toNat_add_ofNat (by omega)] at h
    rcases hs with ⟨h1, -⟩ | ⟨b, hb, -, hb1, hb2⟩
    · rcases h with h | h <;> omega
    · obtain ⟨b1, b2, -⟩ := F.blk hb
      simp only [Hole.stop] at hb2
      rcases h with h | h <;> omega

/-- **The claims' vector's header words**: capacity (as `memNat`), pointer, length, its buffer. -/
theorem sc_hdr {M : MachineState} {a : Word} {xs : List (Model.StackWeightRust × E)} {bs : List Hole}
    (h : StackClaimsAtH M a xs bs) :
    ∃ (cap : Nat) (ptr : Word) (buf : List Hole) (ebs : List (List Hole)), M.getMem a = BitVec.ofNat 64 cap ∧
      memNat M a.toNat = cap ∧ M.getMem (a + 8#64) = ptr ∧
      M.getMem (a + 16#64) = BitVec.ofNat 64 xs.length ∧ xs.length ≤ cap ∧ cap < 2 ^ 64 ∧
      ptr.toNat + 80 * cap < 2 ^ 64 ∧ BufH ptr (80 * cap) buf ∧ bs = buf ++ ebs.flatten := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, hl, hle, hlt, hov, hbuf, -, -, hbs⟩ := h
  simp only [GenF.Layouts.Vec.cap, BitVec.add_zero] at hc
  refine ⟨cap, ptr, buf, ebs, hc, ?_, hp, hl, hle, hlt, hov, hbuf, hbs⟩
  unfold memNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- **The vector's length** after the first `j` claims. -/
theorem len_preC {l : Model.LayoutRust} {claims : List ColumnClaim} {j : Nat} :
    (cs ++ preC l claims j).length = lenC l claims cs.length j := by
  simp only [List.length_append, lenC]

/-- **Claim `j`'s value**, in any memory framed since the entry. -/
theorem Fx.val (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {M : MachineState}
    (hF : FrameW (HeapW env live own XOut R0 m0) m0 M) {j : Nat} (hj : j < claims.length) :
    M.getMem (m0.getMem (R0 .x11) + BitVec.ofNat 64 (48 * j) + 32#64) = (Model.limbs claims[j].value).1 ∧
      M.getMem (m0.getMem (R0 .x11) + BitVec.ofNat 64 (48 * j) + 40#64) = (Model.limbs claims[j].value).2 := by
  obtain ⟨-, hcl, hcs⟩ := F.arr_at hF
  obtain ⟨-, -, -, h0, h8⟩ := hcs j hj (hcl ▸ hj)
  simp only [GenF.Layouts.ColumnClaim.value, GenF.Layouts.ColumnClaim.byteSize, GenF.Layouts.E.c0,
    GenF.Layouts.E.c1, BitVec.add_zero] at h0 h8
  rw [BitVec.add_assoc] at h8
  exact ⟨h0, h8⟩

/-- **The three stores at label 58**: the value at `sp + 64`, `sp + 72`, the tag at `sp`, a frame of those words. -/
theorem frame3 (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {M : MachineState}
    (v1 v2 v3 : Word) :
    FrameW (fun y => top.toNat - 160 ≤ y.toNat ∧ y.toNat < top.toNat - 152 ∨
      top.toNat - 96 ≤ y.toNat ∧ y.toNat < top.toNat - 80) M
      (((M.setMem (top + 0xffffffffffffffa0#64) v1).setMem (top + 0xffffffffffffffa8#64) v2).setMem
        (top + 0xffffffffffffff60#64) v3) := by
  have ht := F.room
  have e96 : (top + 0xffffffffffffffa0#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  have e88 : (top + 0xffffffffffffffa8#64).toNat = top.toNat - 88 := toNat_neg rfl (by omega)
  have e160 : (top + 0xffffffffffffff60#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  exact (((FrameW.refl _ M).setMem (.inr ⟨by omega, by omega⟩)).setMem (.inr ⟨by omega, by omega⟩)).setMem
    (.inl ⟨by omega, by omega⟩)

/-- **No regrowth** (label 65, `len ≠ cap`): to `I66` with the claim built at `sp`. -/
theorem Fx.nogrow (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {j : Nat}
    {c : ColumnClaim} {pl : Model.PlacementRust} {R R1 : Reg → Word} {M : MachineState}
    (hI : I58 env top R0 m0 cs claims l live own τ j c pl R M)
    (h2 : R1 .x2 = top + 0xffffffffffffff60#64) (h8 : R1 .x8 = R .x8) (h9 : R1 .x9 = R .x9)
    (h19 : R1 .x19 = R .x19) (h20 : R1 .x20 = R .x20) (h21 : R1 .x21 = R .x21) (h22 : R1 .x22 = R .x22)
    (hsv : Sv R0 R1) (h18 : R1 .x18 = M.getMem (R .x8 + 16#64))
    (hc : ¬ M.getMem (R .x8 + 16#64) = M.getMem (R .x8)) :
    I66 env top R0 m0 cs claims l live own τ j c pl R1
      (((M.setMem (top + 0xffffffffffffffa0#64) (M.getMem (R .x18 + 32#64))).setMem (top + 0xffffffffffffffa8#64)
        (M.getMem (R .x18 + 40#64))).setMem (top + 0xffffffffffffff60#64) (R .x21)) := by
  obtain ⟨hcj, hpl, hnf, hst, e18, e22, g, lv, bufs, spb, hA, hperm, hSC, hbufs, hspb, hhi, hcap, hvec⟩ := hI
  obtain ⟨r2, r8, r9, r19, r20, r21, rsv, hK, hF, hS, hcd⟩ := hst
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hcj
  have ht := F.room
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have e96 : (top + 0xffffffffffffffa0#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  have e88 : (top + 0xffffffffffffffa8#64).toNat = top.toNat - 88 := toNat_neg rfl (by omega)
  have e160 : (top + 0xffffffffffffff60#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  have hF2 := frame3 F (M := M) (M.getMem (R .x18 + 32#64)) (M.getMem (R .x18 + 40#64)) (R .x21)
  generalize hM2 : ((M.setMem (top + 0xffffffffffffffa0#64) (M.getMem (R .x18 + 32#64))).setMem
    (top + 0xffffffffffffffa8#64) (M.getMem (R .x18 + 40#64))).setMem (top + 0xffffffffffffff60#64) (R .x21) = M2
    at hF2 ⊢
  have hv96 : M2.getMem (top + 0xffffffffffffffa0#64) = M.getMem (R .x18 + 32#64) := by
    rw [← hM2]; simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  have hv88 : M2.getMem (top + 0xffffffffffffffa8#64) = M.getMem (R .x18 + 40#64) := by
    rw [← hM2]; simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  have hv160 : M2.getMem (top + 0xffffffffffffff60#64) = R .x21 := by
    rw [← hM2]; simp only [MachineState.getMem_setMem_eq]
  have hcd2 : M2.code = m0.code := by rw [← hM2]; simp only [MachineState.code_setMem]; exact hcd
  have hS2 : env.Static M2 := by
    rw [← hM2]
    rv_staticTH
  obtain ⟨hK2, hF2', hA2, hSC2, hc2, hvec2, -⟩ := F.stores hK hF hA hperm hSC hvec hF2
  obtain ⟨cap, ptr, buf, ebs, hcw, hcm, -, hlw, hle, hlt, -⟩ := sc_hdr hSC
  rw [len_preC] at hlw hle
  rw [r8] at hc
  rw [hcw, hlw] at hc
  have hlt' : lenC l claims cs.length j < cap := by
    rcases Nat.lt_or_ge (lenC l claims cs.length j) cap with h | h
    · exact h
    · exact absurd (by rw [show lenC l claims cs.length j = cap by omega]) hc
  have hgd := getD_some hpl
  obtain ⟨-, hlen1, hsp1⟩ := spent_succ_some (cap := memNat m0 (R0 .x10).toNat) (len := cs.length) hcj hgd
  rw [hcm] at hcap
  obtain ⟨hct, hgr⟩ := capTo_room GenF.Layouts.StackClaim.byteSize (c := memNat m0 (R0 .x10).toNat)
    (n := lenC l claims cs.length j) (by rw [← hcap]; exact hlt')
  have hsj : spent l claims (memNat m0 (R0 .x10).toNat) cs.length (j + 1) =
      spent l claims (memNat m0 (R0 .x10).toNat) cs.length j + claimCost l claims[j] := by
    rw [hsp1, hgr]; unfold spent; omega
  obtain ⟨v1, v2⟩ := F.val hF hj
  rw [← e18] at v1 v2
  refine ⟨hcj, hpl, hnf, ⟨h2, h8.trans r8, h9.trans r9, h19.trans r19, h20.trans r20, h21.trans r21, hsv, hK2, hF2',
    hS2, hcd2⟩, h22.trans e22, ?_, g, lv, bufs, spb, hA2, hperm, hSC2, fun b hb => ?_, fun b hb => ?_, ?_, ?_, ?_,
    hvec2, hv160.trans r21, hv96.trans v1, hv88.trans v2⟩
  · rw [h18, r8, hlw]
  · refine ⟨(hbufs b hb).1, fun h => ?_⟩
    have := (hbufs b hb).2 h
    omega
  · refine ⟨(hspb b hb).1, fun h => ?_⟩
    have := (hspb b hb).2 h
    omega
  · omega
  · rw [hc2, hcm, hlen1, hct, hcap]
  · rw [hc2, hcm]; exact hlt'

theorem oldBlocks_eq {ptr : Word} {cap : Nat} {buf : List Hole} (h : BufH ptr (80 * cap) buf) :
    oldBlocks cap ptr.toNat 80 = buf := by
  unfold oldBlocks
  rcases h with ⟨h0, rfl⟩ | ⟨h0, b, rfl, hb1, hb2⟩
  · simp [show cap = 0 by omega]
  · simp only [show cap ≠ 0 by omega, ↓reduceIte, List.cons.injEq, and_true]
    rw [← hb1, ← hb2]

/-- **`self`'s header is apart from a block new since the entry or owned**, with the loop's unowned blocks in use. -/
theorem Fx.hdr_apart (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {M : MachineState}
    {g : LHeap} {lv : List Hole} (hA : AllocAt env.alloc M g lv) (hlv : ∀ b ∈ live, b ∉ own → b ∈ lv) {b : Hole}
    (hb : b ∈ lv) (hn : b ∉ live ∨ b ∈ own) :
    (R0 .x10).toNat + 24 ≤ b.addr ∨ b.stop ≤ (R0 .x10).toNat := by
  have hW := F.win
  have ht := F.room
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hW
  obtain ⟨b1, b2, -⟩ := allocAt_block hA hb
  obtain ⟨-, hs⟩ := F.self
  rcases hs with ⟨h1, -⟩ | ⟨c, hc, hco, hc1, hc2⟩
  · exact .inr (by simp only [Hole.stop]; omega)
  · have hne : c ≠ b := by rintro rfl; exact hn.elim (· hc) (hco ·)
    rcases Layout.live_disj hA (hlv c hc hco) hb hne with h | h
    · exact .inl (by simp only [Hole.stop] at h hc2; omega)
    · exact .inr (by simp only [Hole.stop] at h hc2 ⊢; omega)

/-- **A grow's write set at `self`'s header is within the loop's**, its old buffer one of `self`'s. -/
theorem growW_sub {lv buf : List Hole} {Rc : Reg → Word} {M2 : MachineState} {x : Word} (h2 : R0 .x2 = top)
    (hr2 : (Rc .x2).toNat ≤ top.toNat) (hlv : ∀ b ∈ live, b ∉ own → b ∈ lv) (hbuf : ∀ b ∈ buf, b ∉ live ∨ b ∈ own)
    (he8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8)
    (h : GrowHdrW env lv buf (R0 .x10) Rc M2 x) : HeapW env live own XOut R0 m0 x := by
  rcases h with h | h | h | ⟨h1, h3, hp⟩
  · exact .inl ⟨h.1, by rw [h2]; omega⟩
  · refine .inr (.inl ?_)
    show (R0 .x10).toNat ≤ x.toNat ∧ x.toNat < (R0 .x10).toNat + 24
    rcases h with rfl | rfl
    · omega
    · have he8' : (R0 .x10 + 8).toNat = (R0 .x10).toNat + 8 := he8
      rw [he8']; omega
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr ⟨h1, h3, fun ⟨b, hb, ho, hm⟩ => hp ⟨b, hlv b hb ho, fun hbb => ?_, hm⟩⟩))
    exact (hbuf b hbb).elim (· hb) (ho ·)

theorem notGrowW {lv buf : List Hole} {a : Word} {Rc : Reg → Word} {M2 : MachineState} {y : Word}
    (hs : ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < (Rc .x2).toNat)) (hne : y ≠ a ∧ y ≠ a + 8)
    (hst : ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize))
    (hp : ¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ Prot lv buf y.toNat) :
    ¬ GrowHdrW env lv buf a Rc M2 y := by
  rintro (h | h | h | ⟨h1, h2, h3⟩)
  · exact hs h
  · rcases h with h | h
    · exact hne.1 h
    · exact hne.2 h
  · exact hst h
  · rcases hp with hp | hp
    · exact hp ⟨h1, h2⟩
    · exact h3 hp

/-- **After the regrowth** (label 66 from label 85): `I66` over the new buffer, its old elements' bytes copied. -/
theorem Fx.grown (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {j : Nat}
    {pl : Model.PlacementRust} {R R1 Rc : Reg → Word} {M M2 m1 : MachineState} {g : LHeap}
    {lv bufs spb : List Hole} {cap : Nat} {ptr : Word} {buf : List Hole} {ebs : List (List Hole)}
    (hj : j < claims.length) (hpl : l.placements[claims[j].column]? = some (some pl)) (hnf : NF l claims (j + 1))
    (hst : St env top R0 m0 live own R M)
    (e22 : R .x22 = m0.getMem (R0 .x11) + BitVec.ofNat 64 (48 * (j + 1)))
    (hA : AllocAt env.alloc M g lv) (hperm : lv.Perm (spb ++ (bufs ++ live.diff own)))
    (hSC : StackClaimsAtH M (R0 .x10) (cs ++ preC l claims j) bufs)
    (hbufs : ∀ b ∈ bufs, (b ∉ live ∨ b ∈ own) ∧
      (b ∉ live → b.stop ≤ τ + spent l claims (memNat m0 (R0 .x10).toNat) cs.length j))
    (hspb : ∀ b ∈ spb, (b ∉ live ∨ b ∈ own) ∧
      (b ∉ live → b.stop ≤ τ + spent l claims (memNat m0 (R0 .x10).toNat) cs.length j + claimCost l claims[j]))
    (hcap : memNat M (R0 .x10).toNat = capTo (memNat m0 (R0 .x10).toNat) (lenC l claims cs.length j))
    (hvec : EVecAtH M (top + 0xffffffffffffff68#64) ((pl.stackPoint claims[j].point l.stackLog).map Model.limbs) spb)
    (hcw : M.getMem (R0 .x10) = BitVec.ofNat 64 cap) (hcm : memNat M (R0 .x10).toNat = cap)
    (hpw : M.getMem (R0 .x10 + 8#64) = ptr)
    (hlw : M.getMem (R0 .x10 + 16#64) = BitVec.ofNat 64 (lenC l claims cs.length j))
    (hlt : cap < 2 ^ 64) (hpo64 : ptr.toNat + 80 * cap < 2 ^ 64) (hbuf : BufH ptr (80 * cap) buf)
    (hbs : bufs = buf ++ ebs.flatten) (hlc : lenC l claims cs.length j = cap)
    (hF2 : FrameW (fun y => top.toNat - 160 ≤ y.toNat ∧ y.toNat < top.toNat - 152 ∨
      top.toNat - 96 ≤ y.toNat ∧ y.toNat < top.toNat - 80) M M2)
    (hv96 : M2.getMem (top + 0xffffffffffffffa0#64) = (Model.limbs claims[j].value).1)
    (hv88 : M2.getMem (top + 0xffffffffffffffa8#64) = (Model.limbs claims[j].value).2)
    (hv160 : M2.getMem (top + 0xffffffffffffff60#64) = 0x8000000000000000#64)
    (h2 : R1 .x2 = top + 0xffffffffffffff60#64) (h8 : R1 .x8 = R .x8) (h9 : R1 .x9 = R .x9)
    (h19 : R1 .x19 = R .x19) (h20 : R1 .x20 = R .x20) (h21 : R1 .x21 = R .x21) (h22 : R1 .x22 = R .x22)
    (hsv : Sv R0 R1) (h18 : R1 .x18 = BitVec.ofNat 64 (lenC l claims cs.length j))
    (hr2 : Rc .x2 = top + 0xffffffffffffff60#64)
    (hfr : ∀ a, ¬ GrowHdrW env lv buf (R0 .x10) Rc M2 a → m1.getMem a = M2.getMem a) (hS1 : env.Static m1)
    (hpo : ∃ q g', GrowNew env g lv (τ + spent l claims (memNat m0 (R0 .x10).toNat) cs.length j + claimCost l claims[j])
      cap ptr.toNat (max (2 * cap) 4) 8 80 q g' m1 ∧ memNat m1 (R0 .x10).toNat = max (2 * cap) 4 ∧
      memNat m1 ((R0 .x10).toNat + 8) = q ∧ Copied M2 m1 ptr.toNat q (80 * cap))
    (hcd1 : m1.code = m0.code) :
    I66 env top R0 m0 cs claims l live own τ j claims[j] pl R1 m1 := by
  obtain ⟨r2, r8, r9, r19, r20, r21, rsv, hK, hF, hS, hcd⟩ := hst
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have ht := F.room
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hW
  have e160 : (top + 0xffffffffffffff60#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  obtain ⟨hK2, hF2', hA2, hSC2, hc2, hvec2, hhd⟩ := F.stores hK hF hA hperm hSC hvec hF2
  obtain ⟨q, g', hG, hcm1, hqm, hcp⟩ := hpo
  have hnd := Rv64mc.ProofF.Heap.canon_nodup hA.1.2.2.1
  have hlv : ∀ b ∈ live, b ∉ own → b ∈ lv := fun b hb ho =>
    hperm.mem_iff.2 (List.mem_append_right _ (List.mem_append_right _ (List.mem_diff_of_mem hb ho)))
  have hbl : ∀ b ∈ bufs, b ∈ lv := fun b hb =>
    hperm.mem_iff.2 (List.mem_append_right _ (List.mem_append_left _ hb))
  have hsb : ∀ b ∈ spb, b ∈ lv := fun b hb => hperm.mem_iff.2 (List.mem_append_left _ hb)
  have hndb : (spb ++ bufs).Nodup := by
    have := (hperm.nodup_iff.1 hnd)
    rw [← List.append_assoc] at this
    exact this.of_append_left
  subst hbs
  have hbn : ∀ b ∈ buf, b ∉ live ∨ b ∈ own := fun b hb => (hbufs b (List.mem_append_left _ hb)).1
  obtain ⟨sw, -, -, se8, se16⟩ := F.selfWin
  have sal := F.self.1
  have hsend := win_end sw
  -- a word kept by the grow
  have kp : ∀ y : Word, ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 160) →
      y.toNat ≠ (R0 .x10).toNat → y.toNat ≠ (R0 .x10).toNat + 8 →
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) →
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ Prot lv buf y.toNat) →
      m1.getMem y = M2.getMem y := fun y h1 h2 h3 h4 h5 => hfr y (notGrowW (by rw [hr2, e160]; exact h1)
        ⟨fun h => h2 (by rw [h]), fun h => h3 (by rw [h]; exact se8)⟩ h4 h5)
  -- a word of a block new or owned, other than the old buffer
  have kb : ∀ b ∈ lv, b ∉ buf → (b ∉ live ∨ b ∈ own) → ∀ y : Word, b.Mem y.toNat → m1.getMem y = M2.getMem y :=
    fun b hb hbb hn y hm => by
      obtain ⟨b1, b2, -⟩ := allocAt_block hA hb
      have hap := F.hdr_apart hA hlv hb hn
      simp only [Hole.Mem, Hole.stop] at hm hap
      exact kp y (by omega) (by omega) (by omega) (by omega) (.inr ⟨b, hb, hbb, hm⟩)
  -- a word of the frame
  have ks : ∀ y : Word, top.toNat - 160 ≤ y.toNat → y.toNat < top.toNat - 64 → m1.getMem y = M2.getMem y :=
    fun y h1 h2 => by
      obtain ⟨-, hs⟩ := F.self
      have hx : (R0 .x10).toNat + 24 ≤ top.toNat - 64 → (R0 .x10).toNat + 24 ≤ env.alloc.top := fun _ => by
        rcases hs with ⟨h, -⟩ | ⟨c, hc, -, -, hc2⟩
        · omega
        · obtain ⟨-, c2, -⟩ := F.blk hc; simp only [Hole.stop] at hc2; omega
      rcases hs with ⟨h, -⟩ | ⟨c, hc, -, -, hc2⟩
      · exact kp y (by omega) (by omega) (by omega) (by omega) (.inl (by omega))
      · obtain ⟨-, c2, -⟩ := F.blk hc
        simp only [Hole.stop] at hc2
        exact kp y (by omega) (by omega) (by omega) (by omega) (.inl (by omega))
  -- `self`'s length word
  have hl1 : m1.getMem (R0 .x10 + 16#64) = BitVec.ofNat 64 (lenC l claims cs.length j) := by
    rw [← hlw, ← show M2.getMem (R0 .x10 + BitVec.ofNat 64 16) = M.getMem (R0 .x10 + BitVec.ofNat 64 16) from
      hhd 16 (by omega)]
    obtain ⟨-, hs⟩ := F.self
    rcases hs with ⟨h, -⟩ | ⟨c, hc, hco, hc1, hc2⟩
    · exact kp _ (by rw [se16]; omega) (by rw [se16]; omega) (by rw [se16]; omega) (by rw [se16]; omega)
        (.inl (by rw [se16]; omega))
    · obtain ⟨c1, c2, -⟩ := F.blk hc
      simp only [Hole.stop] at hc2
      exact kp _ (by rw [se16]; omega) (by rw [se16]; omega) (by rw [se16]; omega) (by rw [se16]; omega)
        (.inr ⟨c, hlv c hc hco, fun h => (hbn c h).elim (· hc) (hco ·),
          by simp only [Hole.Mem, Hole.stop]; rw [se16]; omega⟩)
  -- the new capacity and buffer
  have hov := hG.noOvf
  unfold GrowOvf at hov
  have hq1 := hG.lo
  have hq2 := hG.hi
  have hq8 := hG.al8
  have hasz := le_alignSize (80 * max (2 * cap) 4)
  have hnc : max (2 * cap) 4 < 2 ^ 64 := by omega
  have hc1 : m1.getMem (R0 .x10) = BitVec.ofNat 64 (max (2 * cap) 4) := by
    unfold memNat at hcm1
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hcm1
    exact BitVec.eq_of_toNat_eq (by rw [hcm1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnc])
  have hp1 : m1.getMem (R0 .x10 + 8#64) = BitVec.ofNat 64 q := by
    unfold memNat at hqm
    have e : BitVec.ofNat 64 ((R0 .x10).toNat + 8) = R0 .x10 + 8#64 :=
      BitVec.eq_of_toNat_eq (by rw [se8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    rw [e] at hqm
    exact BitVec.eq_of_toNat_eq (by rw [hqm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  -- the model's numbers
  have hcl : capTo (memNat m0 (R0 .x10).toNat) (lenC l claims cs.length j) = lenC l claims cs.length j := by
    rw [← hcap, hcm, hlc]
  obtain ⟨hct, hgr⟩ := capTo_full GenF.Layouts.StackClaim.byteSize hcl
  have hgd := getD_some hpl
  obtain ⟨-, hlen1, hsp1⟩ := spent_succ_some (cap := memNat m0 (R0 .x10).toNat) (len := cs.length)
    (List.getElem?_eq_some_iff.2 ⟨hj, rfl⟩) hgd
  have hsj : spent l claims (memNat m0 (R0 .x10).toNat) cs.length (j + 1) =
      spent l claims (memNat m0 (R0 .x10).toNat) cs.length j + claimCost l claims[j] +
        alignSize (80 * max (2 * cap) 4) := by
    rw [hsp1, hgr]; unfold spent; simp only [hlc, GenF.Layouts.StackClaim.byteSize]; omega
  -- the vector over the new buffer
  have hbd : (buf ++ ebs.flatten).Nodup := hndb.of_append_right
  have hpa : 0 < cap → ptr.toNat % 8 = 0 := fun h0 => by
    rcases hbuf with ⟨h, -⟩ | ⟨-, b, rfl, hb1, -⟩
    · omega
    · rw [← hb1]; exact (allocAt_block hA (hbl b (List.mem_append_left _ (List.mem_singleton_self b)))).2.2
  have ea : ∀ (w : Word) (x : Nat), w + BitVec.ofNat 64 x = BitVec.ofNat 64 (w.toNat + x) := fun w x => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]
  have hlen : (cs ++ preC l claims j).length = cap := by rw [len_preC, hlc]
  have hSCn := StackClaimsAtH.grow (nb := ⟨q, alignSize (80 * max (2 * cap) 4)⟩) (nc := max (2 * cap) 4)
    (q := BitVec.ofNat 64 q) hSC2
    ((hhd 0 (by omega)).trans (by rw [show R0 .x10 + BitVec.ofNat 64 0 = R0 .x10 from BitVec.add_zero _]; exact hcw))
    hlt ((hhd 8 (by omega)).trans hpw) hbuf
    (by rw [show R0 .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = R0 .x10 from BitVec.add_zero _]; exact hc1) hp1
    (by rw [len_preC]; exact hl1) (by omega) hnc (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    (.inr ⟨by omega, _, rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], rfl⟩)
    (fun k hk o ho h8 => by
      rw [hlen] at hk
      have a1 : BitVec.ofNat 64 q + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 o =
          BitVec.ofNat 64 (q + (80 * k + o)) := by
        rw [addK_addK]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      have a2 : ptr + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 o = BitVec.ofNat 64 (ptr.toNat + (80 * k + o)) := by
        rw [addK_addK, ea]
      rw [a1, a2]
      exact word_of_bytes_nat hq8 (hpa (by omega)) (by omega) hpo64 (by omega) (by omega) hcp)
    (fun y ⟨b, hb, hm⟩ => kb b (hbl b (List.mem_append_right _ hb))
      (fun h => List.disjoint_of_nodup_append hbd h hb) (hbufs b (List.mem_append_right _ hb)).1 y hm)
  have e152 : (top + 0xffffffffffffff68#64).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
  have e96 : (top + 0xffffffffffffffa0#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  have e88 : (top + 0xffffffffffffffa8#64).toNat = top.toNat - 88 := toNat_neg rfl (by omega)
  have hsd : ∀ b ∈ spb, b ∉ buf := fun b hb h =>
    List.disjoint_of_nodup_append hndb hb (List.mem_append_left _ h)
  -- the live set
  have hperm' : (growLive lv cap ptr.toNat 80 q (max (2 * cap) 4)).Perm
      (spb ++ (([⟨q, alignSize (80 * max (2 * cap) 4)⟩] ++ ebs.flatten) ++ live.diff own)) := by
    unfold growLive
    rcases hbuf with ⟨h0, rfl⟩ | ⟨h0, ob, rfl, hb1, hb2⟩
    · simp only [show cap = 0 by omega, ↓reduceIte, List.nil_append, List.cons_append]
      exact (hperm.cons _).trans List.perm_middle.symm
    · simp only [show cap ≠ 0 by omega, ↓reduceIte, List.cons_append, List.nil_append]
      have hob : ob ∈ lv := hbl ob (List.mem_append_left _ (List.mem_singleton_self ob))
      have hne : (⟨q, alignSize (80 * max (2 * cap) 4)⟩ : Hole) ≠ ⟨ptr.toNat, alignSize (80 * cap)⟩ := by
        intro h; apply hG.fresh; rw [h, ← hb1, ← hb2]; exact hob
      rw [List.erase_cons_tail (by simpa using hne)]
      refine List.Perm.trans (List.Perm.cons _ ?_) List.perm_middle.symm
      have h1 : lv.Perm (ob :: (spb ++ (ebs.flatten ++ live.diff own))) := by
        refine hperm.trans ?_
        simp only [List.cons_append]
        exact List.perm_middle
      have := h1.erase ob
      rw [List.erase_cons_head] at this
      rw [show (⟨ptr.toNat, alignSize (80 * cap)⟩ : Hole) = ob by rw [← hb1, ← hb2]]
      exact this
  refine ⟨List.getElem?_eq_some_iff.2 ⟨hj, rfl⟩, hpl, hnf, ⟨h2, h8.trans r8, h9.trans r9, h19.trans r19,
    h20.trans r20, h21.trans r21, hsv, keep_frame hK2 hfr (by omega) fun a h => ?_,
    FrameW.trans hF2' hfr fun a h => growW_sub F.h2 (by rw [hr2, e160]; omega) hlv hbn se8 h, hS1, hcd1⟩,
    h22.trans e22, h18, g', _, _, spb, hG.mem, hperm', hSCn, fun b hb => ?_, fun b hb => ?_, ?_, ?_, ?_,
    evec_move hvec2 (fun o ho _ => ks _ (by rw [toNat_add_ofNat (by omega), e152]; omega)
      (by rw [toNat_add_ofNat (by omega), e152]; omega))
      (fun y ⟨b, hb, hm⟩ => kb b (hsb b hb) (hsd b hb) (hspb b hb).1 y hm),
    (ks _ (by omega) (by omega)).trans hv160 |>.trans r21.symm |>.trans r21, (ks _ (by omega) (by omega)).trans hv96,
    (ks _ (by omega) (by omega)).trans hv88⟩
  · rcases h with h | h | h | ⟨h1, h3, -⟩
    · rw [hr2, e160] at h; exact .inl (by omega)
    · obtain ⟨-, hs⟩ := F.self
      have hx : (R0 .x10).toNat ≤ a.toNat ∧ a.toNat ≤ (R0 .x10).toNat + 8 := by
        rcases h with rfl | rfl
        · omega
        · have he8' : (R0 .x10 + 8).toNat = (R0 .x10).toNat + 8 := se8
          rw [he8']; omega
      rcases hs with ⟨hs, -⟩ | ⟨c, hc, -, -, hc2⟩
      · exact .inr (by omega)
      · obtain ⟨-, c2, -⟩ := F.blk hc; simp only [Hole.stop] at hc2; exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
  · rcases List.mem_append.1 hb with hb | hb
    · rw [List.mem_singleton.1 hb]
      have hfr' := hG.fresh
      refine ⟨?_, fun hnl => ?_⟩
      · by_cases ho : (⟨q, alignSize (80 * max (2 * cap) 4)⟩ : Hole) ∈ own
        · exact .inr ho
        · exact .inl fun hl => hfr' (hlv _ hl ho)
      · have := hG.rel.2 _ hG.live hfr'
        omega
    · refine ⟨(hbufs b (List.mem_append_right _ hb)).1, fun h => ?_⟩
      have := (hbufs b (List.mem_append_right _ hb)).2 h
      omega
  · refine ⟨(hspb b hb).1, fun h => ?_⟩
    have := (hspb b hb).2 h
    omega
  · have := hG.top; omega
  · rw [hcm1, hlen1, hct, hlc]
  · rw [hcm1, hlc]; omega

/-- **A full vector's regrowth in the model**: claim `j` charged `stack_point`'s and the regrowth's allocations. -/
theorem grow_spent {l : Model.LayoutRust} {claims : List ColumnClaim} {j : Nat} {c : ColumnClaim}
    {pl : Model.PlacementRust} {C0 cap : Nat} (hc : claims[j]? = some c)
    (hgd : l.placements.getD c.column none = some pl) (hcl : capTo C0 (lenC l claims cs.length j) = cap)
    (hlc : lenC l claims cs.length j = cap) :
    spent l claims C0 cs.length (j + 1) = spent l claims C0 cs.length j + claimCost l c +
      alignSize (80 * max (2 * cap) 4) := by
  obtain ⟨-, hgr⟩ := capTo_full GenF.Layouts.StackClaim.byteSize (hcl.trans hlc.symm)
  obtain ⟨-, -, hsp1⟩ := spent_succ_some (cap := C0) (len := cs.length) hc hgd
  rw [hsp1, hgr]; unfold spent; simp only [hlc, GenF.Layouts.StackClaim.byteSize]; omega

set_option rv_sym.heap true in
theorem push58 (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {j : Nat}
    {c : ColumnClaim} {pl : Model.PlacementRust} {R : Reg → Word} {M : MachineState}
    (hI : I58 env top R0 m0 cs claims l live own τ j c pl R M)
    (hstop : ∀ fr st r' m', r' .x10 = 2 →
      (¬ Room env.alloc τ (extendP l claims (memNat m0 (R0 .x10).toNat) cs.length) ∨ ExtendClaimsFail claims l) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ R M, I66 env top R0 m0 cs claims l live own τ j c pl R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hI' := hI
  obtain ⟨hcj, hpl, hnf, hst, h18, h22, g, lv, bufs, spb, hA, hperm, hSC, hbufs, hspb, hhi, hcap, hvec⟩ := hI
  obtain ⟨h2, h8, h9, h19, h20, h21, hsv, hK, hF, hS, hcd⟩ := id hst
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have ht := F.room
  have hal := F.al
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hcj
  obtain ⟨-, hb, hne⟩ := F.arr
  rcases hne with h0 | ⟨p8, pwa, -, -⟩
  · subst h0; simp at hj
  have pend := win_end pwa
  have e18 : (R .x18).toNat = (m0.getMem (R0 .x11)).toNat + 48 * j := by rw [h18, toNat_add_ofNat (by omega)]
  have e32 : (R .x18 + 32#64).toNat = (R .x18).toNat + 32 := toNat_add_ofNat (by omega)
  have e40 : (R .x18 + 40#64).toNat = (R .x18).toNat + 40 := toNat_add_ofNat (by omega)
  have w32 : inWindow (R .x18 + 32#64) 8 = true := by rw [h18]; exact F.claimWin hj (by omega)
  have w40 : inWindow (R .x18 + 40#64) 8 = true := by rw [h18]; exact F.claimWin hj (by omega)
  obtain ⟨s0, s8, s16, se8, se16⟩ := F.selfWin
  have sal := F.self.1
  obtain ⟨cap, ptr, buf, ebs, hcw, hcm, hpw, hlw, hle, hlt, hov, hbuf, hbs⟩ := sc_hdr hSC
  have hg := F.hR.siteHdr F.hae (g := g) (lv := lv) hhi (a := R0 .x10) (cap := cap) (ptr := ptr.toNat) (s := 80)
    (n := max (2 * cap) 4) (oldBlocks_eq hbuf)
  have hlv : ∀ b ∈ live, b ∉ own → b ∈ lv := fun b hb ho =>
    hperm.mem_iff.2 (List.mem_append_right _ (List.mem_append_right _ (List.mem_diff_of_mem hb ho)))
  have hbl : ∀ b ∈ bufs, b ∈ lv := fun b hb =>
    hperm.mem_iff.2 (List.mem_append_right _ (List.mem_append_left _ hb))
  have hF3 := frame3 F (M := M) (M.getMem (R .x18 + 32#64)) (M.getMem (R .x18 + 40#64)) (R .x21)
  obtain ⟨-, -, hA2, -, hc2, -, hhd⟩ := F.stores hK hF hA hperm hSC hvec hF3
  rw [len_preC] at hlw hle
  obtain ⟨v1, v2⟩ := F.val hF hj
  rw [← h18] at v1 v2
  have e96 : (top + 0xffffffffffffffa0#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  have e88 : (top + 0xffffffffffffffa8#64).toNat = top.toNat - 88 := toNat_neg rfl (by omega)
  have e160 : (top + 0xffffffffffffff60#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  have hlcE : M.getMem (R .x8 + 16#64) = M.getMem (R .x8) → lenC l claims cs.length j = cap := fun hc => by
    rw [h8, hcw, hlw] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt] at this
    exact this
  have hgd := getD_some hpl
  rv_introT h2
  rv_symTH hp stop [132] with [hL] using [hg]
  · exact w32
  · exact w40
  · rw [h8]; exact s0
  · rw [h8]; exact s16
  · exact Rv64mc.ProofF.Auto.AllocAtS.intro hA2
  · have hlc := hlcE hc
    refine ⟨h8, ?_, ?_, rfl, ?_⟩
    · show memNat _ (R .x8).toNat = cap
      rw [h8, hc2, hcm]
    · show memNat _ ((R .x8).toNat + 8) = ptr.toNat
      have e : BitVec.ofNat 64 ((R0 .x10).toNat + 8) = R0 .x10 + BitVec.ofNat 64 8 :=
        BitVec.eq_of_toNat_eq (by rw [se8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := win_end s8; omega)])
      unfold memNat; rw [h8, e, hhd 8 (by omega)]; exact congrArg BitVec.toNat hpw
    · show max (max (2 * memNat _ (R .x8).toNat) ((M.getMem (R .x8 + 16#64)).toNat + (1#64 : Word).toNat)) 4 =
        max (2 * cap) 4
      rw [h8, hc2, hcm, hlw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.one_mod]
      omega
  · obtain ⟨-, hs⟩ := F.self
    rcases hs with ⟨h, h'⟩ | ⟨c, hc, hco, hc1, hc2⟩
    · exact .inl ⟨by omega, by omega⟩
    · refine .inr ⟨c, hlv c hc hco, fun hb => ?_, hc1, by omega⟩
      rw [hbs] at hbufs
      exact ((hbufs c (List.mem_append_left _ hb)).1).elim (· hc) (hco ·)
  · intro b hb; exact hbl b (by rw [hbs]; exact List.mem_append_left _ hb)
  · intro fr st r' m' ⟨h10', hr⟩
    have hlc := hlcE hc
    have hsj := grow_spent (cap := cap) hcj hgd (by rw [← hcap, hcm]) hlc
    have := spent_le (l := l) (claims := claims) (cap := memNat m0 (R0 .x10).toNat) (len := cs.length) (j := j + 1)
    refine hstop fr st r' m' h10' (.inl fun hroom => hr ?_)
    unfold Room at hroom ⊢
    omega
  · have hlc := hlcE hc
    exact hk _ _ (F.grown hj hpl hnf hst h22 hA hperm hSC hbufs hspb hcap hvec hcw hcm hpw hlw hlt hov hbuf hbs hlc
      hF3 (by rw [← v1]; simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq])
      (by rw [← v2]; simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq])
      (by simp only [MachineState.getMem_setMem_eq]; exact h21) rfl rfl rfl rfl rfl rfl rfl hsv
      (by show M.getMem (R .x8 + 16#64) = _; rw [h8, hlw]) rfl (by rw [h8] at hret1_14; exact hret1_14) hret1_15
      hret1_16 (hret1_17.trans (by simp only [MachineState.code_setMem]; exact hcd)))
  · exact hk _ _ (F.nogrow hI' rfl rfl rfl rfl rfl rfl rfl hsv rfl hc)

end Rv64mc.ProofF.Multilinear.ExtendClaims
