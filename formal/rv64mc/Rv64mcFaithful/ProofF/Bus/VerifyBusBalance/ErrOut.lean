/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrOut

  **Part B4 of `verify_bus_balance`** (wave B2), labels 186 to the return: an `Err` before the weights (`ErrOut`)
  written into the slot (186, 187), the three `BusLayout`s' six placement buffers freed (188 to 253, one inlined
  `deallocate` each, skipped for an empty one: `ErrFree k` after `k` of them), and the epilogue (254 to 268, which
  `OkOut`'s part B39 also jumps to: `Ret`), the return with `VerifyBusBalancePost`'s `Err` arm.

  ## Main definitions

  * `Ret`, `ErrFree`, `freeOffs`, `plBuf`

  ## Main results

  * `epilogue`: `Ret` to the return
  * `err_store`, `free0` to `free5`, `ErrFree.toRet`: the parts from `ErrOut`
  * `errOut`: part B4, from `ErrOut` to the return
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Common

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)

variable (env : EnvH) (l : Model.LayoutRust) (bc : Model.BytecodeRust) (t : Model.TState) (bs live0 : List Hole)
  (τ0 : Nat) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (regs : Reg → Word) (m : MachineState)

/-- **`Ret`, label 254** (the epilogue, from `ErrFree 6` and `OkOut`'s part): the frame, and the contract's heap
post with its `Post` already holding of the memory. -/
structure Ret : Prop where
  fr : Fr env live0 R0 m0 regs m
  post : HeapPost env.alloc live0 [] τ0 (vbbP l bc) (VerifyBusBalancePost env l bc t bs live0 [] τ0 R0 m0 regs m) m

/-- **The six placement `Vec`s' headers** in the frame, in the order labels 188 to 253 free them: count's framework
and tables, pull's, push's. -/
def freeOffs : List Word := [0x288#64, 0x2a0#64, 0x250#64, 0x268#64, 0x218#64, 0x230#64]

/-- The buffer of the `Vec<Placement>` whose header is at `sp + o`: none at capacity `0`. -/
def plBuf (M : MachineState) (sp o : Word) : List Hole := vBuf 16 (M.getMem (sp + o + 8#64)) (M.getMem (sp + o)).toNat

/-- **`ErrFree k`, label `188 + 11 k`**: the `Err` written into the slot, the first `k` placement buffers freed;
each other header's capacity at most `2^60` (its `16 cap` bytes a word), its buffer in use. -/
structure ErrFree (k : Nat) : Prop where
  fr : Fr env live0 R0 m0 regs m
  model : (Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t
  alloc : regs .x26 = allocW env
  tag : m.getMem (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.tagOffset) =
    BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.tag
  word : ErrWordOk m (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0)
  caps : ∀ o ∈ freeOffs.drop k, 16 * (m.getMem (spOf R0 + o)).toNat < 2 ^ 64
  heap : HeapAt env live0 τ0 live m ((freeOffs.drop k).flatMap (plBuf m (spOf R0))) (vbbP l bc)

variable {env l bc t bs live0 τ0 R0 m0 live regs m}
variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The epilogue** (labels 254 to 268): the saves restored, the return. -/
theorem epilogue (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (h : Ret env l bc t bs live0 τ0 R0 m0 regs m) : Run p i Q ret top rest m0 508 regs m := by
  intro hc
  have hp := V.hp
  have hL := V.hL
  have hk := V.hk
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  have hw : WindowsH env top m := V.win.after hc
  have hlim := V.lim
  have h16 := V.al
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27⟩ := Saved.read V.x2 h.fr.saved
  rv_introT hR
  rv_symTH hp with [hL]
  · exact ⟨rfl, by rw [Tactic.rf_get_x8, s8], by rw [Tactic.rf_get_x9, s9], by rw [Tactic.rf_get_x18, s18],
      by rw [Tactic.rf_get_x19, s19], by rw [Tactic.rf_get_x20, s20], by rw [Tactic.rf_get_x21, s21],
      by rw [Tactic.rf_get_x22, s22], by rw [Tactic.rf_get_x23, s23], by rw [Tactic.rf_get_x24, s24],
      by rw [Tactic.rf_get_x25, s25], by rw [Tactic.rf_get_x26, s26], by rw [Tactic.rf_get_x27, s27]⟩
  · exact fun a ha => h.fr.frame a fun hw => ha (vw_heapW hw)
  · exact V.static h.fr.frame
  · exact h.post

/-- **The buffers named by headers whose words are kept** are the same. -/
theorem plBufs_keep {M M' : MachineState} {sp : Word} {os : List Word}
    (h : ∀ o ∈ os, M'.getMem (sp + o) = M.getMem (sp + o) ∧ M'.getMem (sp + o + 8#64) = M.getMem (sp + o + 8#64)) :
    os.flatMap (plBuf M' sp) = os.flatMap (plBuf M sp) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    obtain ⟨h1, h2⟩ := h o (List.mem_cons_self ..)
    simp only [List.flatMap_cons, plBuf, h1, h2]
    rw [ih fun o' ho' => h o' (List.mem_cons_of_mem _ ho')]

/-- Each header of `freeOffs` is a frame word, its two words at least `sp`. -/
theorem freeOffs_le {o : Word} (ho : o ∈ freeOffs) : 0x218 ≤ o.toNat ∧ o.toNat + 16 ≤ 0x2b0 := by
  simp only [freeOffs, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

section

variable {V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0}

/-- A header's two words of the frame, as numbers. -/
theorem hdr_toNat (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {o : Word}
    (ho : o ∈ freeOffs) : (spOf R0 + o).toNat = (spOf R0).toNat + o.toNat ∧
      (spOf R0 + o + 8#64).toNat = (spOf R0).toNat + o.toNat + 8 := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have := freeOffs_le ho
  have e : (spOf R0 + o).toNat = (spOf R0).toNat + o.toNat := by rw [BitVec.toNat_add]; omega
  refine ⟨e, ?_⟩
  rw [BitVec.toNat_add, e]; simp only [BitVec.toNat_ofNat]; omega

/-- **An empty header skipped**: nothing to free. -/
theorem ErrFree.skip {k : Nat} {o : Word} (h : ErrFree env l bc t live0 τ0 R0 m0 live regs m k)
    (hd : freeOffs.drop k = o :: freeOffs.drop (k + 1)) (hz : m.getMem (spOf R0 + o) = 0#64) {regs' : Reg → Word}
    (hx2 : regs' .x2 = spOf R0) (hx26 : regs' .x26 = allocW env) :
    ErrFree env l bc t live0 τ0 R0 m0 live regs' m (k + 1) := by
  have hheap := h.heap
  rw [hd, List.flatMap_cons] at hheap
  have e : plBuf m (spOf R0) o = [] := by simp [plBuf, vBuf, hz]
  rw [e, List.nil_append] at hheap
  exact ⟨{ h.fr with sp := hx2 }, h.model, hx26, h.tag, h.word,
    fun o' ho' => h.caps o' (by rw [hd]; exact List.mem_cons_of_mem _ ho'), hheap⟩

/-- **A nonempty header's buffer**: `[B]`, its `16 cap` bytes a word. -/
theorem ErrFree.blk {k : Nat} {o : Word} (h : ErrFree env l bc t live0 τ0 R0 m0 live regs m k)
    (hd : freeOffs.drop k = o :: freeOffs.drop (k + 1)) (hz : ¬ m.getMem (spOf R0 + o) = 0#64) :
    plBuf m (spOf R0) o = [⟨(m.getMem (spOf R0 + o + 8#64)).toNat, alignSize (16 * (m.getMem (spOf R0 + o)).toNat)⟩] ∧
      16 * (m.getMem (spOf R0 + o)).toNat < 2 ^ 64 := by
  have hz' : (m.getMem (spOf R0 + o)).toNat ≠ 0 := fun e => hz (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  exact ⟨by simp only [plBuf, vBuf, hz', ite_false], h.caps o (by rw [hd]; exact List.mem_cons_self ..)⟩

/-- **A nonempty header's buffer freed**: `deallocate`'s frame over the rest, then `used` lowered. -/
theorem ErrFree.free (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {k : Nat} {o : Word}
    (h : ErrFree env l bc t live0 τ0 R0 m0 live regs m k)
    (hd : freeOffs.drop k = o :: freeOffs.drop (k + 1)) {B : Hole} (hB : plBuf m (spOf R0) o = [B])
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc m g live) {τ : Nat} (hτg : g.list.hi ≤ τ)
    (hτ : τ ≤ τ0 + vbbP l bc)
    {l' : HoleList} (hdl : g.list.deallocate B.addr B.size = some l')
    {M : MachineState} {sp' A v : Word} {regs' : Reg → Word}
    (hf : FrameW (StepW env (live.erase B) sp') m M) (hsp : sp'.toNat ≤ (spOf R0).toNat) (hAd : A = allocW env)
    (hA' : AllocAtS env (M.setMem A v) ⟨l', g.used - B.size⟩ (live.erase B))
    (hx2 : regs' .x2 = spOf R0) (hx26 : regs' .x26 = allocW env) :
    ErrFree env l bc t live0 τ0 R0 m0 (live.erase B) regs' (M.setMem A v) (k + 1) := by
  have hst := env.stat_le_stack
  have hlay := env.layout
  have hheap := h.heap
  rw [hd, List.flatMap_cons, hB, List.singleton_append] at hheap
  have hb : B ∈ live := hheap.perm.symm.subset (List.mem_cons_self ..)
  have hl : ∀ c ∈ live0, c ∈ live.erase B := fun c hc => by
    have e := hheap.perm.erase B
    simp only [List.cons_append, List.erase_cons_head] at e
    exact e.symm.subset (List.mem_append_right _ hc)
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
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have hres : ∀ x : Word, (R0 .x10).toNat ≤ x.toNat →
      x.toNat < (R0 .x10).toNat + GenF.Layouts.ResultBusResult.byteSize → (M.setMem A v).getMem x = m.getMem x :=
    fun x h1 h2 => hfA x (V.notStep_res hl (by omega) h1 h2)
  have hdrop : ∀ o' ∈ freeOffs.drop (k + 1), (M.setMem A v).getMem (spOf R0 + o') = m.getMem (spOf R0 + o') ∧
      (M.setMem A v).getMem (spOf R0 + o' + 8#64) = m.getMem (spOf R0 + o' + 8#64) := fun o' ho' => by
    have := hdr_toNat V (List.mem_of_mem_drop ho')
    exact ⟨hkeep _ (by omega), hkeep _ (by omega)⟩
  refine ⟨V.fr_step h.fr hfA hl hsp hx2, h.model, hx26, ?_, ?_, fun o' ho' => ?_, ?_⟩
  · rw [hres _ (by simp) (by simp)]; exact h.tag
  · unfold ErrWordOk
    have e : (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0).toNat =
        (R0 .x10).toNat + GenF.Layouts.ResultBusResult.Err.f0 :=
      toNat_add_ofNat (by simp only [GenF.Layouts.ResultBusResult.Err.f0]; omega)
    rw [hres _ (by rw [e]; omega)
      (by rw [e]; simp only [GenF.Layouts.ResultBusResult.byteSize, GenF.Layouts.ResultBusResult.Err.f0]; omega)]
    exact h.word
  · rw [(hdrop o' ho').1]; exact h.caps o' (by rw [hd]; exact List.mem_cons_of_mem _ ho')
  · rw [plBufs_keep hdrop]
    exact HeapAt.free hheap rfl ⟨τ, ⟨_, hA'.get, by simp, (free_hi hA.1 hb hdl).trans hτg⟩, hτ⟩

end

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)

set_option hygiene false in
/-- **One conditional free** `k` (labels `188 + 11 k` to `198 + 11 k`): the header's words at `sp + o`
(`top + c0`, `top + c8`), skipped at capacity `0`, else `deallocate`'s site and `used` lowered; to `pc'`. -/
local macro "vbb_free " o:term ", " c0:term ", " c8:term ", " k:term ", " pc:num : tactic => `(tactic| (
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hae := V.hae
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 :=
    ⟨h.fr.sp.trans V.sp_eq, h.alloc.trans hAW⟩
  have hst := V.static h.fr.frame
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have hd0 : freeOffs.drop $k = $o :: freeOffs.drop ($k + 1) := rfl
  have e0 : spOf R0 + $o = top + $c0 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e8 : spOf R0 + $o + 8#64 = top + $c8 := by rw [e0, BitVec.add_assoc]; rfl
  by_cases hz : m.getMem (top + $c0) = 0#64
  · rv_introT hR
    rv_symTH hp stop [$pc] with [hL]
    · exact hk _ _ _ (h.skip hd0 (by rw [e0]; exact hz) (by rw [Tactic.rf_get_x2, V.sp_eq])
        (by rw [Tactic.rf_get_x26, hAW])) hcd
    · exact absurd hz (by assumption)
  · obtain ⟨hB, hcap⟩ := h.blk hd0 (by rw [e0]; exact hz)
    rw [e0] at hcap
    have hsh : (m.getMem (top + $c0) <<< 4).toNat = 16 * (m.getMem (top + $c0)).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    rw [e8, e0] at hB
    have hb : (⟨(m.getMem (top + $c8)).toNat, alignSize (16 * (m.getMem (top + $c0)).toNat)⟩ : Hole) ∈ live :=
      h.heap.perm.symm.subset (List.mem_append_left _ (by
        rw [hd0, List.flatMap_cons, hB]; exact List.mem_append_left _ (List.mem_singleton_self _)))
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hA' := AllocAtS.intro hA
    rv_introT hR
    rv_symTH hp stop [$pc] with [hL] using [hgD]
    · exact absurd hc hz
    · rw [hsh]
    · exact hk _ _ _ (h.free V hd0 hB hA hτg hτ hd hret1_14 (by rw [V.sp_eq]) hAW.symm hret1_18
        (by rw [Tactic.rf_get_x2, V.sp_eq]) (by rw [Tactic.rf_get_x26, hAW]))
        (MachineState.code_setMem.trans (hret1_19.trans hcd))))

set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The count framework's buffer freed** (labels 188 to 198). -/
theorem free0 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    (h : ErrFree env l bc t live0 τ0 R0 m0 live regs m 0)
    (hk : ∀ live' regs' m', ErrFree env l bc t live0 τ0 R0 m0 live' regs' m' 1 →
      Run p i Q ret top rest m0 398 regs' m') :
    Run p i Q ret top rest m0 376 regs m := by
  vbb_free 0x288#64, 18446744073709550776#64, 18446744073709550784#64, 0, 398

set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The count tables' buffer freed** (labels 199 to 209). -/
theorem free1 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    (h : ErrFree env l bc t live0 τ0 R0 m0 live regs m 1)
    (hk : ∀ live' regs' m', ErrFree env l bc t live0 τ0 R0 m0 live' regs' m' 2 →
      Run p i Q ret top rest m0 420 regs' m') :
    Run p i Q ret top rest m0 398 regs m := by
  vbb_free 0x2a0#64, 18446744073709550800#64, 18446744073709550808#64, 1, 420

set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The pull framework's buffer freed** (labels 210 to 220). -/
theorem free2 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    (h : ErrFree env l bc t live0 τ0 R0 m0 live regs m 2)
    (hk : ∀ live' regs' m', ErrFree env l bc t live0 τ0 R0 m0 live' regs' m' 3 →
      Run p i Q ret top rest m0 442 regs' m') :
    Run p i Q ret top rest m0 420 regs m := by
  vbb_free 0x250#64, 18446744073709550720#64, 18446744073709550728#64, 2, 442

set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The pull tables' buffer freed** (labels 221 to 231). -/
theorem free3 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    (h : ErrFree env l bc t live0 τ0 R0 m0 live regs m 3)
    (hk : ∀ live' regs' m', ErrFree env l bc t live0 τ0 R0 m0 live' regs' m' 4 →
      Run p i Q ret top rest m0 464 regs' m') :
    Run p i Q ret top rest m0 442 regs m := by
  vbb_free 0x268#64, 18446744073709550744#64, 18446744073709550752#64, 3, 464

set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The push framework's buffer freed** (labels 232 to 242). -/
theorem free4 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    (h : ErrFree env l bc t live0 τ0 R0 m0 live regs m 4)
    (hk : ∀ live' regs' m', ErrFree env l bc t live0 τ0 R0 m0 live' regs' m' 5 →
      Run p i Q ret top rest m0 486 regs' m') :
    Run p i Q ret top rest m0 464 regs m := by
  vbb_free 0x218#64, 18446744073709550664#64, 18446744073709550672#64, 4, 486

set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The push tables' buffer freed** (labels 243 to 253). -/
theorem free5 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    (h : ErrFree env l bc t live0 τ0 R0 m0 live regs m 5)
    (hk : ∀ live' regs' m', ErrFree env l bc t live0 τ0 R0 m0 live' regs' m' 6 →
      Run p i Q ret top rest m0 508 regs' m') :
    Run p i Q ret top rest m0 486 regs m := by
  vbb_free 0x230#64, 18446744073709550688#64, 18446744073709550696#64, 5, 508

/-- **The layouts own the six placement buffers** (in `freeOffs`' order, up to a permutation), each `16 cap` bytes
a word. -/
theorem layouts_bufs {sp : Word} {M : MachineState} {bL : List Hole} (h : LayoutsAt l sp M bL) :
    bL.Perm (freeOffs.flatMap (plBuf M sp)) ∧ ∀ o ∈ freeOffs, 16 * (M.getMem (sp + o)).toNat < 2 ^ 64 := by
  obtain ⟨b0, b1, b2, rfl, h0, h1, h2⟩ := h
  obtain ⟨e0, c0, c0'⟩ := busLayout_bufs h0
  obtain ⟨e1, c1, c1'⟩ := busLayout_bufs h1
  obtain ⟨e2, c2, c2'⟩ := busLayout_bufs h2
  rw [show (0x218#64 : Word) + 24#64 = 0x230#64 from rfl] at e0 c0'
  rw [show (0x250#64 : Word) + 24#64 = 0x268#64 from rfl] at e1 c1'
  rw [show (0x288#64 : Word) + 24#64 = 0x2a0#64 from rfl] at e2 c2'
  refine ⟨?_, ?_⟩
  · subst e0 e1 e2
    have key : ∀ A B C : List Hole, (A ++ B ++ C).Perm (C ++ (B ++ A)) := fun A B C =>
      List.perm_append_comm.trans (List.Perm.append_left C List.perm_append_comm)
    simpa only [freeOffs, List.flatMap_cons, List.flatMap_nil, List.append_nil, plBuf, List.append_assoc]
      using key (vBuf 16 _ _ ++ vBuf 16 _ _) (vBuf 16 _ _ ++ vBuf 16 _ _) (vBuf 16 _ _ ++ vBuf 16 _ _)
  · simp only [freeOffs, List.mem_cons, List.not_mem_nil, or_false]
    rintro o (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [c2, c2', c1, c1', c0, c0']

/-- **`HeapAt`'s own blocks up to a permutation.** -/
theorem HeapAt.perm_own {own own' : List Hole} {spent : Nat} (h : HeapAt env live0 τ0 live m own spent)
    (hp : own.Perm own') : HeapAt env live0 τ0 live m own' spent :=
  ⟨h.perm.trans (List.Perm.append_right _ hp), h.allocator, h.budget⟩

/-- **`ErrOut` with the `Err` in the slot is `ErrFree 0`.** -/
theorem ErrOut.toFree (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {bL : List Hole}
    (h : ErrOut env l t live0 R0 m0 τ0 live regs m bc bL) {regs' : Reg → Word} (hx2 : regs' .x2 = spOf R0)
    (hx26 : regs' .x26 = allocW env) :
    ErrFree env l bc t live0 τ0 R0 m0 live regs'
      ((m.setMem (R0 .x10) (regs .x11)).setMem (R0 .x10 + 8#64) (regs .x10)) 0 := by
  have hsl := V.slot_lt
  have hs := V.sp_toNat
  have hlim := V.lim
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have n8 : R0 .x10 ≠ R0 .x10 + 8#64 := Tactic.ne_of_toNat (by omega)
  have o0 := V.res_off (x := R0 .x10) (Nat.le_refl _) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have o8 := V.res_off (x := R0 .x10 + 8#64) (by omega) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have hkf : ∀ a : Word, (spOf R0).toNat ≤ a.toNat → a.toNat < top.toNat →
      ((m.setMem (R0 .x10) (regs .x11)).setMem (R0 .x10 + 8#64) (regs .x10)).getMem a = m.getMem a := fun a h1 h2 => by
    rw [MachineState.getMem_setMem_ne (by rintro rfl; omega), MachineState.getMem_setMem_ne (by rintro rfl; omega)]
  have hl : ∀ c ∈ live0, c ∈ live := fun c hc => h.heap.perm.symm.subset (List.mem_append_right _ hc)
  obtain ⟨hpb, hcaps⟩ := layouts_bufs h.common.layouts
  have hdr : ∀ o ∈ freeOffs, ((m.setMem (R0 .x10) (regs .x11)).setMem (R0 .x10 + 8#64) (regs .x10)).getMem
      (spOf R0 + o) = m.getMem (spOf R0 + o) ∧ ((m.setMem (R0 .x10) (regs .x11)).setMem (R0 .x10 + 8#64)
      (regs .x10)).getMem (spOf R0 + o + 8#64) = m.getMem (spOf R0 + o + 8#64) := fun o ho => by
    have := hdr_toNat V ho
    have := freeOffs_le ho
    exact ⟨hkf _ (by omega) (by omega), hkf _ (by omega) (by omega)⟩
  refine ⟨⟨hx2, ?_, ?_, ?_⟩, h.common.model, hx26, ?_, ?_, fun o ho => ?_, ?_⟩
  · have hb : GenF.Layouts.ResultBusResult.byteSize = 120 := rfl
    exact frameW_res (frameW_res h.common.fr.frame (Nat.le_refl _) (by omega)) (by omega) (by omega)
  · exact Saved.keep' h.common.fr.saved (by have := V.win.top_le; omega) fun a h1 h2 => hkf a (by omega) (by omega)
  · unfold proofAddr
    have hb : GenF.Layouts.ResultBusResult.byteSize = 120 := rfl
    rw [MachineState.getMem_setMem_ne (V.res_proof (by omega) (by omega)).symm,
      MachineState.getMem_setMem_ne (V.res_proof (Nat.le_refl _) (by omega)).symm]
    exact h.common.fr.proof
  · simp only [GenF.Layouts.ResultBusResult.tagOffset, BitVec.add_zero]
    rw [MachineState.getMem_setMem_ne n8, MachineState.getMem_setMem_eq]
    exact h.tag
  · unfold ErrWordOk
    rw [show (BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0 : Word) = 8#64 from rfl,
      MachineState.getMem_setMem_eq]
    exact h.word
  · rw [(hdr o (List.mem_of_mem_drop ho)).1]; exact hcaps o (List.mem_of_mem_drop ho)
  · rw [List.drop_zero, plBufs_keep hdr]
    have hst := h.heap.store (sp := spOf R0) (x := R0 .x10) (v := regs .x11) (V.notStep_res hl (by omega)
      (Nat.le_refl _) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega))
    exact (hst.store (sp := spOf R0) (x := R0 .x10 + 8#64) (v := regs .x10) (V.notStep_res hl (by omega)
      (by omega) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega))).perm_own hpb

set_option maxHeartbeats 200000 in
set_option rv_sym.heap true in
/-- **The `Err` written into the slot** (labels 186, 187): the tag, then the payload's discriminant. -/
theorem err_store (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {bL : List Hole}
    (h : ErrOut env l t live0 R0 m0 τ0 live regs m bc bL)
    (hk : ∀ regs' m', ErrFree env l bc t live0 τ0 R0 m0 live regs' m' 0 → Run p i Q ret top rest m0 376 regs' m') :
    Run p i Q ret top rest m0 372 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x25 = R0 .x10 :=
    ⟨h.common.fr.sp.trans V.sp_eq, h.res⟩
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have w0 := V.res_win (x := R0 .x10) (Nat.le_refl _) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have w8 := V.res_win (x := R0 .x10 + 8#64) (by omega) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have w0' : inWindow (R0 .x10 + 0#64) 8 = true := by rw [BitVec.add_zero]; exact w0
  have hal : (R0 .x10).toNat % 8 = 0 := V.pre.2.1.2.2.2.2.2.1
  have hal8 : (R0 .x10 + 8#64).toNat % 8 = 0 := by omega
  have hF := ErrOut.toFree V h (regs' := Tactic.rf (regs .x0) (regs .x1) (top + 18446744073709550128#64)
    (regs .x3) (regs .x4) (regs .x5) (regs .x6) (regs .x7) (regs .x8) (regs .x9) (regs .x10) (regs .x11) (regs .x12)
    (regs .x13) (regs .x14) (regs .x15) (regs .x16) (regs .x17) (regs .x18) (regs .x19) (regs .x20) (regs .x21)
    (regs .x22) (regs .x23) (regs .x24) (R0 .x10) (regs .x26) (regs .x27) (regs .x28) (regs .x29) (regs .x30)
    (regs .x31)) (by rw [Tactic.rf_get_x2, V.sp_eq]) (by rw [Tactic.rf_get_x26]; exact h.common.alloc)
  have hk' := hk _ _ hF
  clear hk h hF
  generalize R0 .x10 = s at hR w0 w8 w0' hal hal8 hk'
  rv_introT hR
  rv_symTH hp stop [376] with [hL]
  · exact w0
  · exact hw.noCodeAt w0 (by decide)
  · exact w8
  · exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt w8 (by decide)
  · exact hk' (by simp only [MachineState.code_setMem]; exact hcd)

/-- **All six freed is `Ret`**: the live set the entry's, `VerifyBusBalancePost`'s `Err` arm. -/
theorem ErrFree.toRet (h : ErrFree env l bc t live0 τ0 R0 m0 live regs m 6) :
    Ret env l bc t bs live0 τ0 R0 m0 regs m := by
  have hp : live.Perm live0 := by simpa [freeOffs] using h.heap.perm
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  refine ⟨h.fr, g, live, hA, ⟨fun b hb _ => hp.symm.subset hb, fun b hb hn => absurd (hp.subset hb) hn⟩,
    h.model.2, ?_⟩
  rw [h.model.1]
  exact ⟨hp, h.tag, h.word⟩

/-- **Part B4**: from `ErrOut` (label 186), the `Err` in the slot, the six placement buffers freed, the return with
`VerifyBusBalancePost`'s `Err` arm. -/
theorem errOut (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole}
    (h : ErrOut env l t live0 R0 m0 τ0 live regs m bc bL) : Run p i Q ret top rest m0 372 regs m :=
  err_store V h fun _ _ h0 => free0 V hDe hnD h0 fun _ _ _ h1 => free1 V hDe hnD h1 fun _ _ _ h2 =>
    free2 V hDe hnD h2 fun _ _ _ h3 => free3 V hDe hnD h3 fun _ _ _ h4 => free4 V hDe hnD h4 fun _ _ _ h5 =>
    free5 V hDe hnD h5 fun _ _ _ h6 => epilogue V h6.toRet

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.errOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms errOut

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.epilogue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms epilogue

end Rv64mc.ProofF.Bus.VerifyBusBalance
