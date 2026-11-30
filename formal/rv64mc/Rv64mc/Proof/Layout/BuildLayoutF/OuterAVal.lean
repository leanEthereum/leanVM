/-
  Rv64mc.Proof.Layout.BuildLayoutF.OuterAVal

  The blocks' values (`VF`, `BlkR`) across `extend_trusted`'s calls in table `k`'s body (labels 241, 256), which
  write the target `t`'s header and buffer: another vector's blocks kept (`VF.oth`), the target's old blocks moved to
  its buffer after the call and its new blocks appended (`VF.tgt`), a new block's values from `extend_trusted`'s
  `NewBlock` (`blkR_new`), and `XF` across a store into the frame (`XF.slot`). The calls are named by `q`: `push`
  (`false`) and `pull` (`true`), with their target (`tgt`), source (`src`), the source's coordinates (`fsK`) and
  the blocks they add (`blksK`, `addB`).

  ## Main definitions

  * `tgt`, `src`, `fsK`, `blksK`, `addB`

  ## Main results

  * `midOf_addB`, `tab_opcode`, `BlkR.keepT`, `VF.oth`, `VF.tgt`, `blkR_new`, `vf3_step`, `VF.keepV`, `XF.slot`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.Inv

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Proof.Layout.BuildLayoutT (SF Off3 InB VI hP hQ hC)
open Rv64mc.Proof.Layout.ExtendTrustedT (bufHi)
open Rv64mc.Proof.Layout.FormInKeep (CoordsIn coordsIn_move)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne)
open Rv64mc.Proof.Layout.AddScaledVals (add_add)
open LeanVM.Protocol.Verifier (BusBlock Form)

variable {env : Env}

/-! ## The two calls -/

/-- The target of table `k`'s call `q`: `push`'s header (`false`) or `pull`'s (`true`). -/
def tgt (q : Bool) (top : Word) : Word := if q then hQ top else hP top

/-- The source of table `k`'s call `q`: the table's `push` or `pull` vector of `Vec<Form>`s. -/
def src (q : Bool) (B : Word) (k : Nat) : Word :=
  if q then B + BitVec.ofNat 64 (80 * k + 24) + 24#64 else B + BitVec.ofNat 64 (80 * k + 24)

/-- The source's coordinates in the Model. -/
def fsK (q : Bool) (k : Nat) : List (List Form) :=
  if q then (tablesRust.getD k default).flushes.pull else (tablesRust.getD k default).flushes.push

/-- The blocks table `k`'s call `q` adds. -/
def blksK (rows : List (BitVec 64)) (k : Nat) (q : Bool) : List BusBlock :=
  (fsK q k).map (blkOf (tablesRust.getD k default) ((hsOf rows).getD k 0) (rows.getD k 0#64))

/-- `xs` appended to `push` (`false`) or `pull` (`true`). -/
def addB (q : Bool) (bp : List BusBlock × List BusBlock × List BusBlock) (xs : List BusBlock) :
    List BusBlock × List BusBlock × List BusBlock :=
  if q then (bp.1, bp.2.1 ++ xs, bp.2.2) else (bp.1 ++ xs, bp.2.1, bp.2.2)

/-- **`midOf` is the two calls' blocks added.** -/
theorem midOf_addB (rows : List (BitVec 64)) (k : Nat) :
    midOf rows k = addB true (addB false (bpOf rows k) (blksK rows k false)) (blksK rows k true) := rfl

/-- The tables' opcodes are their indices. -/
theorem tab_opcode {k : Nat} (hk : k < 6) : (tablesRust.getD k default).opcode = k := by
  rcases k with _ | _ | _ | _ | _ | _ | k
  all_goals first | rfl | omega

/-! ## Blocks across a call writing `t` -/

/-- **A block's values kept across a call writing `t`'s buffer**: its six words copied to `a'`, every word below
    `NEXT` off `t`'s buffer kept, `NEXT` no lower, `Off3` kept below `NEXT`. -/
theorem BlkR.keepT {N : Nat} {M M' : MachineState} {P Q C t a a' : Word} {b : BusBlock}
    (h : BlkR env N M P Q C a b)
    (hw : ∀ o, o < 6 → M'.getMem (a' + BitVec.ofNat 64 (8 * o)) = M.getMem (a + BitVec.ofNat 64 (8 * o)))
    (ht : ∀ x, Off3 M P Q C x → ¬ InB M t x)
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat → ¬ InB M t x → M'.getMem x = M.getMem x)
    (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hoff : ∀ x : Word, x.toNat < (env.next M).toNat → Off3 M P Q C x → Off3 M' P Q C x) :
    BlkR env N M' P Q C a' b := by
  obtain ⟨⟨lo, hi, h1, h2, hc, ho⟩, w24, w32, w40⟩ := h
  refine ⟨⟨lo, hi, h1, by omega, coordsIn_move hc (fun j hj => hw j (by omega))
      fun x hx1 hx2 => hk x (by omega) (ht x (ho x hx1 hx2)),
    fun x hx1 hx2 => hoff x (by omega) (ho x hx1 hx2)⟩, ?_, ?_, ?_⟩
  · exact (hw 3 (by omega)).trans w24
  · exact (hw 4 (by omega)).trans w32
  · exact (hw 5 (by omega)).trans w40

/-- **Another vector across a call writing `t`**: its header kept, its buffer apart from `t`'s. -/
theorem VF.oth {N N' : Nat} {M X : MachineState} {P Q C t w : Word} {bs : List BusBlock}
    (hv : VF env N M P Q C w bs) (hvi : VI env N' M P Q C w (vecLen M w).toNat)
    (hd : ∀ x, InB M w x → ¬ InB M t x) (ht : ∀ x, Off3 M P Q C x → ¬ InB M t x)
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat → ¬ InB M t x → X.getMem x = M.getMem x)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hp : vecPtr X w = vecPtr M w) (hl : vecLen X w = vecLen M w)
    (hoff : ∀ x : Word, x.toNat < (env.next M).toNat → Off3 M P Q C x → Off3 X P Q C x) :
    VF env N X P Q C w bs := by
  obtain ⟨hlen, hB⟩ := hv
  refine ⟨by rw [hl]; exact hlen, fun j hj => ?_⟩
  obtain ⟨e, hlt, hnx⟩ := BuildLayoutT.VI.blk_lt hvi (j := j) (by omega)
  have hN := (env.next M).isLt
  rw [hp]
  refine (hB j hj).keepT (fun o ho => hk _ ?_ (hd _ ⟨?_, ?_⟩)) ht hk hn hoff <;>
    rw [toNat_add_ofNat (by omega), e] <;> omega

/-- **The target across the call**: its old blocks' six words at its buffer after the call (`KW6`), its new blocks
    after them. -/
theorem VF.tgt {N : Nat} {M X : MachineState} {P Q C t : Word} {bs new : List BusBlock}
    (hv : VF env N M P Q C t bs) (hlen : (vecLen X t).toNat = bs.length + new.length)
    (hK6 : ExtendTrustedF.KW6 M t (vecPtr X t) X) (ht : ∀ x, Off3 M P Q C x → ¬ InB M t x)
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat → ¬ InB M t x → X.getMem x = M.getMem x)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hoff : ∀ x : Word, x.toNat < (env.next M).toNat → Off3 M P Q C x → Off3 X P Q C x)
    (hnew : ∀ i (h : i < new.length),
      BlkR env N X P Q C (vecPtr X t + BitVec.ofNat 64 (48 * (bs.length + i))) new[i]) :
    VF env N X P Q C t (bs ++ new) := by
  obtain ⟨hlen0, hB⟩ := hv
  refine ⟨by rw [hlen, List.length_append], fun j hj => ?_⟩
  rw [List.length_append] at hj
  by_cases hjb : j < bs.length
  · rw [List.getElem_append_left hjb]
    refine (hB j hjb).keepT (fun o ho => ?_) ht hk hn hoff
    rw [add_add, add_add]
    exact hK6 j (by omega) o ho
  · obtain ⟨i, rfl⟩ : ∃ i, j = bs.length + i := ⟨j - bs.length, by omega⟩
    have hi : i < new.length := by omega
    simpa only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] using hnew i hi

/-- **A new block's values** from `extend_trusted`'s `NewBlock`: its coordinates `fs`, its three words the
    captures' targets' at the call. -/
theorem blkR_new {N : Nat} {M X : MachineState} {P Q C : Word} {r : Reg → Word} {A : Word} {fs : List Form}
    {b : BusBlock} (hnb : ExtendTrustedF.NewBlock env M X r A fs) (hN : N ≤ (env.next M).toNat)
    (hoffN : ∀ x : Word, (env.next M).toNat ≤ x.toNat → ¬ InB X (r .x10) x → Off3 X P Q C x)
    (hc : b.coordinates = fs) (h24 : M.getMem (M.getMem (r .x11 + 16#64)) = BitVec.ofNat 64 b.logRows)
    (h32 : M.getMem (M.getMem (r .x11 + 24#64)) = BitVec.ofNat 64 b.rows)
    (h40 : M.getMem (M.getMem (r .x11 + 32#64) + 0x48#64) = BitVec.ofNat 64 b.owner) :
    BlkR env N X P Q C A b := by
  obtain ⟨⟨lo, hi, h1, h2, hcI, hap⟩, w24, w32, w40⟩ := hnb
  simp only [Layouts.BusBlock.coordinates, Layouts.BusBlock.log_rows, Layouts.BusBlock.rows,
    Layouts.BusBlock.owner] at hcI w24 w32 w40
  rw [show BitVec.ofNat 64 0 = (0#64 : Word) from rfl, BitVec.add_zero] at hcI
  refine ⟨⟨lo, hi, by omega, h2, by rw [hc]; exact hcI, fun x hx1 hx2 => hoffN x (by omega) fun hb => ?_⟩,
    w24.trans h24, w32.trans h32, w40.trans h40⟩
  unfold InB at hb; unfold bufHi at hap hb; omega

/-- **The three vectors' values after a call writing `t`** (a `Step`), given as a permutation `t`, `o1`, `o2` of
    `P`, `Q`, `C`: the target's old blocks moved and its new ones appended, the other two kept. -/
theorem vf3_step {N : Nat} {M X : MachineState} {P Q C t o1 o2 : Word} {bs bs1 bs2 new : List BusBlock}
    (h : BuildLayoutT.Step env N M X t o1 o2)
    (hperm : ∀ (Y : MachineState) x, Off3 Y P Q C x ↔ (¬ InB Y t x ∧ ¬ InB Y o1 x ∧ ¬ InB Y o2 x))
    (v1 : VI env N M P Q C o1 (vecLen M o1).toNat) (v2 : VI env N M P Q C o2 (vecLen M o2).toNat)
    (d1 : BuildLayoutT.Disj M t o1) (d2 : BuildLayoutT.Disj M t o2)
    (ft : VF env N M P Q C t bs) (f1 : VF env N M P Q C o1 bs1) (f2 : VF env N M P Q C o2 bs2)
    (hlen : (vecLen X t).toNat = (vecLen M t).toNat + new.length) (hK6 : ExtendTrustedF.KW6 M t (vecPtr X t) X)
    (hnew : (∀ x : Word, (env.next M).toNat ≤ x.toNat → ¬ InB X t x → Off3 X P Q C x) →
      ∀ i (hi : i < new.length),
        BlkR env N X P Q C (vecPtr X t + BitVec.ofNat 64 (48 * ((vecLen M t).toNat + i))) new[i]) :
    VF env N X P Q C t (bs ++ new) ∧ VF env N X P Q C o1 bs1 ∧ VF env N X P Q C o2 bs2 := by
  have i1 := h.inB h.o1
  have i2 := h.inB h.o2
  have ht : ∀ x, Off3 M P Q C x → ¬ InB M t x := fun x hx => ((hperm M x).1 hx).1
  have hoff : ∀ x : Word, x.toNat < (env.next M).toNat → Off3 M P Q C x → Off3 X P Q C x := fun x hx ho => by
    obtain ⟨a, b, c⟩ := (hperm M x).1 ho
    exact (hperm X x).2 ⟨h.off_t hx a, fun hb => b ((i1 x).1 hb), fun hb => c ((i2 x).1 hb)⟩
  have hoffN : ∀ x : Word, (env.next M).toNat ≤ x.toNat → ¬ InB X t x → Off3 X P Q C x := fun x hx hb => by
    refine (hperm X x).2 ⟨hb, fun h' => ?_, fun h' => ?_⟩
    · have h1 := (i1 x).1 h'
      unfold InB bufHi at h1
      rcases v1.buf with h0 | ⟨-, h0, -⟩
      · omega
      · unfold bufHi at h0; omega
    · have h1 := (i2 x).1 h'
      unfold InB bufHi at h1
      rcases v2.buf with h0 | ⟨-, h0, -⟩
      · omega
      · unfold bufHi at h0; omega
  have hl' : (vecLen M t).toNat = bs.length := ft.1
  refine ⟨ft.tgt (by rw [hlen, hl']) hK6 ht h.ag h.nx hoff fun i hi => ?_,
    f1.oth v1 (fun x hx => d1.symm.not_inB hx) ht h.ag h.nx (by rw [vecPtr_eq, vecPtr_eq, h.o1.2.1])
      (by rw [vecLen_eq, vecLen_eq, h.o1.2.2]) hoff,
    f2.oth v2 (fun x hx => d2.symm.not_inB hx) ht h.ag h.nx (by rw [vecPtr_eq, vecPtr_eq, h.o2.2.1])
      (by rw [vecLen_eq, vecLen_eq, h.o2.2.2]) hoff⟩
  rw [← hl']
  exact hnew hoffN i hi

/-! ## `XF` across a store into the frame -/

/-- **A vector's values kept** by a memory agreeing below `NEXT`, its header's pointer and length kept, from `VI`. -/
theorem VF.keepV {N N' : Nat} {M M' : MachineState} {P Q C h : Word} {bs : List BusBlock}
    (hv : VF env N M P Q C h bs) (hvi : VI env N' M P Q C h (vecLen M h).toNat)
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat → M'.getMem x = M.getMem x)
    (hn : (env.next M).toNat ≤ (env.next M').toNat) (hp : vecPtr M' h = vecPtr M h) (hl : vecLen M' h = vecLen M h)
    (hoff : ∀ x : Word, x.toNat < (env.next M).toNat → Off3 M P Q C x → Off3 M' P Q C x) :
    VF env N M' P Q C h bs :=
  hv.keep (fun j hj => by
    obtain ⟨-, hlt, hnx⟩ := BuildLayoutT.VI.blk_lt hvi (j := j) (by have := hv.1; omega)
    omega) hk hn hp hl hoff

/-- **`XF` across a store into the frame** above `sp + 0xa0`, with `SF`. -/
theorem XF.slot {ret top : Word} {regs : Reg → Word} {m MT M : MachineState} {B hc hp hl : Word}
    {bc : BytecodeRust} {rows : List (BitVec 64)} {bp : List BusBlock × List BusBlock × List BusBlock}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) {c v : Word} (hc1 : 18446744073709551232 ≤ c.toNat)
    (hS : SF env top ret regs m MT B hc hp hl M) (h : XF env top regs bc rows MT B hp hl M bp) :
    XF env top regs bc rows MT B hp hl (M.setMem (top + c) v) bp := by
  obtain ⟨g1, g2, g3, g4, g5, g6, fP, fQ, fC⟩ := h
  obtain ⟨vP, vQ, vC, -⟩ := hS.2.2.2.2.2
  have := c.isLt
  have hlay := env.layout
  have hnx := hS.1.1.2.1
  have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
  have hN : env.next (M.setMem (top + c) v) = env.next M := BuildLayoutT.next_slot hlim (by omega)
  have rd : ∀ d : Word, 18446744073709551072 ≤ d.toNat → d.toNat < 18446744073709551232 →
      (M.setMem (top + c) v).getMem (top + d) = M.getMem (top + d) := fun d h1 h2 => by
    have := d.isLt
    exact get_ne (by rw [e, BitVec.toNat_add]; omega)
  have g : ∀ d : Word, 18446744073709551072 ≤ d.toNat → d.toNat < 18446744073709551216 →
      (M.setMem (top + c) v).getMem (top + d + 8#64) = M.getMem (top + d + 8#64) ∧
      (M.setMem (top + c) v).getMem (top + d + 16#64) = M.getMem (top + d + 16#64) := fun d h1 h2 => by
    have := d.isLt
    have ed : (top + d).toNat = top.toNat - (2 ^ 64 - d.toNat) := by rw [BitVec.toNat_add]; omega
    exact ⟨get_ne (by rw [e, toNat_add_ofNat (by omega), ed]; omega),
      get_ne (by rw [e, toNat_add_ofNat (by omega), ed]; omega)⟩
  have hk : ∀ x : Word, x.toNat < (env.next M).toNat → (M.setMem (top + c) v).getMem x = M.getMem x :=
    fun x hx => get_ne (by omega)
  have iP := fun x => BuildLayoutT.InB.congr (x := x) (M := M) (M' := M.setMem (top + c) v) (h := hP top)
    (by rw [vecCap_eq, vecCap_eq]; exact rd _ (by decide) (by decide))
    (by rw [vecPtr_eq, vecPtr_eq]; exact (g _ (by decide) (by decide)).1)
  have iQ := fun x => BuildLayoutT.InB.congr (x := x) (M := M) (M' := M.setMem (top + c) v) (h := hQ top)
    (by rw [vecCap_eq, vecCap_eq]; exact rd _ (by decide) (by decide))
    (by rw [vecPtr_eq, vecPtr_eq]; exact (g _ (by decide) (by decide)).1)
  have iC := fun x => BuildLayoutT.InB.congr (x := x) (M := M) (M' := M.setMem (top + c) v) (h := hC top)
    (by rw [vecCap_eq, vecCap_eq]; exact rd _ (by decide) (by decide))
    (by rw [vecPtr_eq, vecPtr_eq]; exact (g _ (by decide) (by decide)).1)
  have hoff : ∀ x : Word, x.toNat < (env.next M).toNat → Off3 M (hP top) (hQ top) (hC top) x →
      Off3 (M.setMem (top + c) v) (hP top) (hQ top) (hC top) x := fun x _ ⟨o1, o2, o3⟩ =>
    ⟨fun h => o1 ((iP x).1 h), fun h => o2 ((iQ x).1 h), fun h => o3 ((iC x).1 h)⟩
  refine ⟨g1, g2, g3, g4, g5, by rw [rd _ (by decide) (by decide)]; exact g6, ?_, ?_, ?_⟩
  · exact fP.keepV vP hk (by rw [hN]) (by rw [vecPtr_eq, vecPtr_eq]; exact (g _ (by decide) (by decide)).1)
      (by rw [vecLen_eq, vecLen_eq]; exact (g _ (by decide) (by decide)).2) hoff
  · exact fQ.keepV vQ hk (by rw [hN]) (by rw [vecPtr_eq, vecPtr_eq]; exact (g _ (by decide) (by decide)).1)
      (by rw [vecLen_eq, vecLen_eq]; exact (g _ (by decide) (by decide)).2) hoff
  · exact fC.keepV vC hk (by rw [hN]) (by rw [vecPtr_eq, vecPtr_eq]; exact (g _ (by decide) (by decide)).1)
      (by rw [vecLen_eq, vecLen_eq]; exact (g _ (by decide) (by decide)).2) hoff

end Rv64mc.Proof.Layout.BuildLayoutF
