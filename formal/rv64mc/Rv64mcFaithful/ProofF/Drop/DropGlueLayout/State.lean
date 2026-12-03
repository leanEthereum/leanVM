/-
  Rv64mcFaithful.ProofF.Drop.DropGlueLayout.State

  The states of `drop_glue::<Layout>` between its parts. Its frame is 64 bytes (`ra` and `s0` to `s5`); `s0` holds
  the `Layout`'s address, `s1` the tables' buffer, `s4` the allocator's static. The heap's state is `HS`
  (`DropGlueVecVecForm/State.lean`), the blocks still to free a suffix of `layoutB`.

  * `LFx`: the fixed facts (template, links, the three callees' contracts at one stack need `needC`).
  * `LSt`: `sp`, `s4`, the frame's words as after the prologue (`M1`), the memory outside the write set as at the
    entry, the static data, the code. `lst_step` keeps it across a call whose changes lie in `MayWriteH` at the
    callee's stack top (`top - 64`): a free (`free_mw`) or a sub-drop (`hs_sub`).
  * `lhdr_kept`: a word of the `Layout`'s 192 bytes reads as at the entry.

  ## Main definitions

  * `LFx`, `LSt`, `LAt`

  ## Main results

  * `lst_step`, `free_mw`, `lhdr_kept`, `lhs_block`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueLayout.Sub
import Rv64mcFaithful.ProofF.Drop.DropGlueLayoutDefs
import Rv64mc.GenF.Tmpl.Core.Ptr.DropGlueLayout

namespace Rv64mc.ProofF.Drop.VecVecForm

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared (allocA Wr HS hs_next hs_read free_step)

/-- `drop_glue::<Layout>`'s fixed facts. -/
structure LFx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : GenF.Core.Ptr.DropGlueLayout.Link) (needC : Nat)
    (top : Word) (m0 : MachineState) : Prop where
  hp : p[i]? = some (GenF.Core.Ptr.DropGlueLayout.tmpl L)
  hL : L.WF p
  hD : DeallocSpecTC env p L.deallocate.idx needC
  hVV : DropSpecT env p L.dropGlueVecVecForm.idx needC
  hBB : DropBBSpecT env p L.dropGlueVecBusBlock.idx needC
  hae : env.alloc = AllocEnv.image
  room : env.stackLimit.toNat + 64 + needC ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0

/-- `s6` to `s11`, which the drop never writes, as at the entry `R0`. -/
def Keep (R0 r : Reg → Word) : Prop :=
  r .x22 = R0 .x22 ∧ r .x23 = R0 .x23 ∧ r .x24 = R0 .x24 ∧ r .x25 = R0 .x25 ∧ r .x26 = R0 .x26 ∧
    r .x27 = R0 .x27

/-- The state facts of `drop_glue::<Layout>`: `sp`, `s4` the allocator's static, `s0` the `Layout`'s address `a`, `s1`
its tables' buffer `Pw`, `s6` to `s11` as at the entry, the frame's words, the frame, the static data, the code. -/
def LSt (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (a Pw : Word) (R0 r : Reg → Word)
    (M : MachineState) : Prop :=
  r .x2 = top + 0xffffffffffffffc0#64 ∧ r .x20 = 0xa0002008#64 ∧ r .x8 = a ∧ r .x9 = Pw ∧ Keep R0 r ∧
    (∀ a : Word, top.toNat - 64 ≤ a.toNat → a.toNat < top.toNat → M.getMem a = M1.getMem a) ∧
    FrameW (Wr env top live own) m0 M ∧ env.Static M ∧ M.code = m0.code

/-- The state at `pc` of the drop of a `Layout`. -/
abbrev LAt (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

variable {env : EnvH} {live own : List Hole} {m0 M1 : MachineState} {top : Word}

theorem sp64 (h : env.stackLimit.toNat + 64 ≤ top.toNat) :
    (top + 0xffffffffffffffc0#64).toNat = top.toNat - 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **The state across a call** whose changes lie in the caller's write set at the callee's stack top. -/
theorem lst_step {a Pw : Word} {R0 r : Reg → Word} {M M' : MachineState}
    (hroom : env.stackLimit.toNat + 64 ≤ top.toNat) (hst : LSt env top live own m0 M1 a Pw R0 r M)
    (hw : ∀ a, M'.getMem a ≠ M.getMem a →
      MayWriteH env.stackLimit env.alloc live own (top + 0xffffffffffffffc0#64) (fun _ => False) a)
    (hS : env.Static M') (hc : M'.code = M.code) :
    ∀ r' : Reg → Word, r' .x2 = top + 0xffffffffffffffc0#64 → r' .x20 = 0xa0002008#64 → r' .x8 = a →
      r' .x9 = Pw → Keep R0 r' → LSt env top live own m0 M1 a Pw R0 r' M' := by
  obtain ⟨-, -, -, -, -, hfr, hF, -, hcode⟩ := hst
  have hsp := sp64 hroom
  have hl := env.layout
  have ho := env.alloc_ok
  unfold AllocEnv.Ok at ho
  have hss := env.stat_le_stack
  refine fun r' h2 h20 h8 h9 hk => ⟨h2, h20, h8, h9, hk, fun a h1 h2' => ?_, FrameW.trans hF (fun a ha => ?_) fun _
      h => h, hS, ?_⟩
  · rw [← hfr a h1 h2']
    by_contra hne
    rcases hw a hne with h | h | h | ⟨h3, h4, -⟩
    · omega
    · exact h
    · omega
    · omega
  · by_contra hne
    refine ha ?_
    rcases hw a hne with h | h | h | h
    · exact .inl ⟨h.1, by omega⟩
    · exact h.elim
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · rw [hc, hcode]

/-- **A free's changes in the caller's write set**: `free_step`'s, the freed block owned. -/
theorem free_mw {M M' : MachineState} {lv : List Hole} {b : Hole} {sp : Word} (hbo : b ∈ own)
    (hlo : ∀ c ∈ live, c ∉ own → c ∈ lv)
    (hw : ∀ a, M'.getMem a ≠ M.getMem a →
      (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨
      (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∨
      (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ c ∈ lv.erase b, ¬ c.Mem a.toNat)) :
    ∀ a, M'.getMem a ≠ M.getMem a → MayWriteH env.stackLimit env.alloc live own sp (fun _ => False) a := by
  intro a ha
  rcases hw a ha with h | h | ⟨h1, h2, h3⟩
  · exact .inl h
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨c, hc, hco, hm⟩ =>
      h3 c ((List.mem_erase_of_ne fun e => hco (by rw [e]; exact hbo)).2 (hlo c hc hco)) hm⟩))

/-- **A word of the `Layout`'s 192 bytes is kept**: on the caller's stack, or in a block in use it does not free. -/
theorem lhdr_kept {M : MachineState} {h : LHeap} {lv rem B : List Hole} (hlive : live.Nodup) {a : Nat}
    (hat : AllocAt env.alloc M h lv)
    (hhdr : LHdrAt live B top a) (hF : FrameW (Wr env top live own) m0 M) (hd : lv.diff rem = live.diff B)
    (hkp : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m0.getMem a)
    (hlim : env.alloc.top ≤ top.toNat) (hst : env.alloc.heap + env.alloc.statSize ≤ top.toNat) {o : Nat}
    (ho : o < 192) : M.getMem (BitVec.ofNat 64 (a + o)) = m0.getMem (BitVec.ofNat 64 (a + o)) := by
  rcases hhdr.2 with ⟨h1, h2⟩ | ⟨b, hb, hbB, h1, h2⟩
  · have e : (BitVec.ofNat 64 (a + o)).toNat = a + o := by rw [BitVec.toNat_ofNat]; omega
    exact hF _ fun hw => by rcases hw with h | h | h | h <;> first | exact h | (rw [e] at h; omega)
  · have hb' : b ∈ lv.diff rem := by rw [hd]; exact (hlive.mem_sdiff_iff).2 ⟨hb, hbB⟩
    have hk := hat.1.2.2.1.block b (List.diff_subset _ _ hb')
    have ht := hat.1.2.1
    have tl := top.isLt
    simp only [Hole.stop] at hk h2
    have e : (BitVec.ofNat 64 (a + o)).toNat = a + o := by rw [BitVec.toNat_ofNat]; omega
    exact hkp b (List.diff_subset _ _ hb') _ (by rw [e]; simp only [Hole.Mem, Hole.stop]; omega)

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Core.Ptr.DropGlueLayout.Link} {needC : Nat}

/-- **A free site of the drop of a `Layout` closes a part**: after `deallocate` and the `used` update, the state and
the heap's state without the freed block. -/
theorem lfree_site (F : LFx env p i L needC top m0) {a Pw : Word} {R0 r regsC r1 : Reg → Word} {M m1 : MachineState}
    {h : LHeap} {lv : List Hole} {b : Hole} {rem fin : List Hole} (hst : LSt env top live own m0 M1 a Pw R0 r M)
    (hat : AllocAt env.alloc M h lv) (hn : (b :: rem).Nodup) (hin : ∀ c ∈ b :: rem, c ∈ lv ∧ c ∈ own)
    (hd : lv.diff (b :: rem) = fin) (hlo : ∀ c ∈ live, c ∉ own → c ∈ lv)
    (hkp : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m0.getMem a)
    (hC2 : regsC .x2 = top + 0xffffffffffffffc0#64) (h10 : regsC .x10 = 0xa0002010#64)
    (h11 : (regsC .x11).toNat = b.addr) (h13 : alignSize (regsC .x13).toNat = b.size)
    (hf : ∀ a, ¬ DeallocW env h.list regsC M a → m1.getMem a = M.getMem a)
    (hpost : DeallocPost h.list regsC M r1 m1) (hS1 : env.Static m1) (hc1 : m1.code = M.code) :
    (∀ r' : Reg → Word, r' .x2 = top + 0xffffffffffffffc0#64 → r' .x20 = 0xa0002008#64 → r' .x8 = a →
      r' .x9 = Pw → Keep R0 r' → LSt env top live own m0 M1 a Pw R0 r' (m1.setMem allocA (m1.getMem allocA - r1
          .x11))) ∧
      HS env live own m0 (m1.setMem allocA (m1.getMem allocA - r1 .x11)) rem fin := by
  have hroom := F.room
  have hb : b ∈ lv := (hin b (by simp)).1
  obtain ⟨hA, hw⟩ := free_step F.hae hat hb h10 h11 h13 hf hpost
  rw [hC2] at hw
  have hsp := sp64 (env := env) (top := top) (by omega)
  obtain ⟨hHS, -⟩ := hs_next (sp := top + 0xffffffffffffffc0#64) (top := top) (by rw [hsp]; omega) hat hn hin hd
    hlo hkp hA hw
  have hsl := env.stat_le_stack
  have hok := env.alloc_ok
  have hlay := env.layout
  unfold AllocEnv.Ok at hok
  have hae := F.hae
  rw [hae] at hsl hok hlay
  simp only [AllocEnv.image] at hsl hok hlay
  refine ⟨lst_step (by omega) hst (free_mw (hin b (by simp)).2 hlo hw) (env.static_setMem hS1 ?_) ?_, hHS⟩
  · have : allocA.toNat = 2684362760 := rfl
    rw [this]; omega
  · rw [MachineState.code_setMem, hc1]

/-- **A header inside a block still to free reads as at the entry.** -/
theorem agH_of_hs {M : MachineState} {rem fin : List Hole} (hH : HS env live own m0 M rem fin) {c : Hole}
    (hc : c ∈ rem) {x : Nat} (h1 : c.addr ≤ x) (h2 : x + 24 ≤ c.stop) (h3 : c.stop < 2 ^ 64) : AgH M m0 x := by
  have g : ∀ o, o < 24 → memNat M (x + o) = memNat m0 (x + o) := fun o ho => by
    unfold memNat
    rw [hs_read hH hc (a := BitVec.ofNat 64 (x + o)) (by simp only [Hole.Mem, BitVec.toNat_ofNat]; omega)]
  exact ⟨by simpa using g 0 (by omega), g 8 (by omega), g 16 (by omega)⟩

end Rv64mc.ProofF.Drop.VecVecForm
