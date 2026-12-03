/-
  Rv64mcFaithful.ProofF.Transcript.NextScalars.Exit

  **The two exits every path of `next_scalars` ends in**: the epilogue (label 135: the thirteen saves restored,
  `sp += 160`, the return into `NextScalarsC`'s continuation, from `Ret`), and the `Ok` header (label 127: the
  capacity, the pointer and the length stored at `sret`, then the epilogue). The header's stores keep the allocator
  (the slot is unwritten at entry), the transcript, the `Proof` and the blocks (all apart from the slot), and make the
  `Vec<E>` of the scalars read, its capacity `collectCap count` beside its length (`vecAt_okMem`).

  ## Main definitions

  * `okMem`: the header's three stores

  ## Main results

  * `okMem_keep`, `vecAt_okMem`, `top_add_toNat`, `saves_keep`, `ok_ret`, `ret_ok`, `ok_exit`
-/

import Rv64mcFaithful.ProofF.Transcript.NextScalars.Caps

namespace Rv64mc.ProofF.Transcript.NextScalars

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared
open Rv64mc.GenF.Verifier.Transcript.Transcript.NextScalars (Link tmpl)
open Rv64mc.ProofF.Runtime.FromElemOpt (keepA_of_unw apart_of_unw heapW_of_blk)

set_option rv_sym.heap true in
/-- **The epilogue** (labels 135 to 149): the thirteen saves restored, `sp += 160`, the return. -/
theorem ret_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {live bs : List Hole} {τ : Nat} {t : Model.TState} {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Lprog.Frame} {regs : Reg → Word} {m : MachineState}
    (h2 : regs .x2 = top) (hroom : env.stackLimit.toNat + 160 ≤ top.toNat)
    (hal : top.toNat % 16 = 0)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m _ m' => Post env t bs live τ regs m m')
      (HeapW env live [] Out) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {R : Reg → Word} {M : MachineState} (hR : Ret env live bs τ ret top regs m t R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 270, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hx2, ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩, hP, hFr, hSt, hW, hcd⟩ := hR
  have hFW : FrameW (HeapW env live [] Out regs m) m M := hFr
  clear hFr
  rv_introT hx2
  rv_symTH hp
  · exact ⟨rfl, by rw [Tactic.rf_get_x8]; exact s2, by rw [Tactic.rf_get_x9]; exact s3,
      by rw [Tactic.rf_get_x18]; exact s4, by rw [Tactic.rf_get_x19]; exact s5, by rw [Tactic.rf_get_x20]; exact s6,
      by rw [Tactic.rf_get_x21]; exact s7, by rw [Tactic.rf_get_x22]; exact s8, by rw [Tactic.rf_get_x23]; exact s9,
      by rw [Tactic.rf_get_x24]; exact s10, by rw [Tactic.rf_get_x25]; exact s11,
      by rw [Tactic.rf_get_x26]; exact s12, by rw [Tactic.rf_get_x27]; exact s13⟩
  · exact hP

/-- **The `Ok` header's three stores** at `a`: the capacity `c`, the pointer `q`, the length `l`. -/
abbrev okMem (M : MachineState) (a c q l : Word) : MachineState :=
  ((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) l

/-- The header's stores write the 24 bytes from `a` only. -/
theorem okMem_keep {M : MachineState} {a c q l y : Word} (ha : a.toNat + 24 ≤ 2 ^ 64)
    (hy : ¬ (a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 24)) : (okMem M a c q l).getMem y = M.getMem y := by
  have e : ∀ k : Nat, k < 24 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_lt (by omega)
  have ne : ∀ k : Nat, k < 24 → y ≠ a + BitVec.ofNat 64 k := fun k hk h => by
    have := congrArg BitVec.toNat h; rw [e k hk] at this; omega
  rw [MachineState.getMem_setMem_ne (ne 16 (by omega)), MachineState.getMem_setMem_ne (ne 8 (by omega)),
    MachineState.getMem_setMem_ne (by simpa using ne 0 (by omega))]

/-- **The header's stores make a `Vec<E>` of capacity `cap`**: `es` from `q` in `M` (outside the header), the
buffer of `16 cap` bytes `BufH`. -/
theorem vecAt_okMem {M : MachineState} {a q : Word} {es : List (Word × Word)} {bs : List Hole} {cap : Nat}
    (ha : a.toNat + 24 ≤ 2 ^ 64) (hc : es.length ≤ cap) (hcap : cap < 2 ^ 60) (hq : q.toNat + 16 * cap < 2 ^ 64)
    (hb : BufH q (16 * cap) bs)
    (he : ∀ k (h : k < es.length), EAtH M (q + BitVec.ofNat 64 (16 * k)) es[k])
    (hap : ∀ k, k < es.length → (q.toNat + 16 * k + 16 ≤ a.toNat ∨ a.toNat + 24 ≤ q.toNat + 16 * k)) :
    EVecAtH (okMem M a (BitVec.ofNat 64 cap) q (BitVec.ofNat 64 es.length)) a es bs := by
  have r0 : (okMem M a (BitVec.ofNat 64 cap) q (BitVec.ofNat 64 es.length)).getMem
      (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 cap := by
    simp
  have r1 : (okMem M a (BitVec.ofNat 64 cap) q (BitVec.ofNat 64 es.length)).getMem
      (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = q := by
    simp [GenF.Layouts.Vec.ptr]
  have r2 : (okMem M a (BitVec.ofNat 64 cap) q (BitVec.ofNat 64 es.length)).getMem
      (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 es.length := by
    simp [GenF.Layouts.Vec.len]
  refine ⟨cap, q, bs, List.replicate es.length [], r0, r1, r2, hc, by omega, by omega, hb,
    by simp, fun k h _ => ⟨?_, by simp⟩, by simp⟩
  obtain ⟨h0, h1⟩ := he k h
  have hk := hap k h
  have hq' : (q + BitVec.ofNat 64 (16 * k)).toNat = q.toNat + 16 * k := toNat_add_lt (by omega)
  have hq8 : (q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 GenF.Layouts.E.c1).toNat = q.toNat + 16 * k + 8 := by
    rw [toNat_add_lt (by simp only [GenF.Layouts.E.c1]; omega), hq']
  refine ⟨?_, ?_⟩
  · rw [okMem_keep ha (by simp only [GenF.Layouts.E.c0, BitVec.add_zero]; rw [hq']; omega)]; exact h0
  · rw [okMem_keep ha (by rw [hq8]; omega)]; exact h1

/-- A word `top + c` below `top`, `c` read as `-(2 ^ 64 - c)`. -/
theorem top_add_toNat {top c : Word} (h : 2 ^ 64 - c.toNat ≤ top.toNat) :
    (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by
  rw [BitVec.toNat_add]; have := c.isLt; omega

/-- The saves through a run that keeps them. -/
theorem saves_keep {ret top : Word} {regs : Reg → Word} {M M' : MachineState} (hS : Saves ret top regs M)
    (hk : ∀ c : Word, 2 ^ 64 - 104 ≤ c.toNat → M'.getMem (top + c) = M.getMem (top + c)) :
    Saves ret top regs M' := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hS
  exact ⟨(hk _ (by decide)).trans s1, (hk _ (by decide)).trans s2, (hk _ (by decide)).trans s3,
    (hk _ (by decide)).trans s4, (hk _ (by decide)).trans s5, (hk _ (by decide)).trans s6,
    (hk _ (by decide)).trans s7, (hk _ (by decide)).trans s8, (hk _ (by decide)).trans s9,
    (hk _ (by decide)).trans s10, (hk _ (by decide)).trans s11, (hk _ (by decide)).trans s12,
    (hk _ (by decide)).trans s13⟩

/-- **What the `Ok` header leaves** (`Ret` but the stack pointer): the saves, the contract's heap post with the
buffer new and in use, the frame. -/
theorem ok_ret {env : EnvH} {live bs : List Hole} {τ : Nat} {t : Model.TState} {ret top : Word}
    {regs : Reg → Word} {m : MachineState} (C : Cx env live bs top regs m) {n : Nat} {xs : List E}
    {tn : Model.TState} {g' : LHeap} {Qw : Word} (hn : (regs .x12).toNat = n) (h1 : 1 ≤ n)
    (hrun : (Model.TM.nextScalars n).run t = some (xs, tn)) {M : MachineState}
    (hS : Saves ret top regs M) (hT : TranscriptAtH env M (regs .x11) tn bs)
    (h328 : M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64)) (hB : Buf env live τ n g' Qw xs M)
    (hF : Frame env live top regs m M) :
    Saves ret top regs (okMem M (regs .x10) (BitVec.ofNat 64 (collectCap n)) Qw (regs .x12)) ∧
      Post env t bs live τ regs m (okMem M (regs .x10) (BitVec.ofNat 64 (collectCap n)) Qw (regs .x12)) ∧
      Frame env live top regs m (okMem M (regs .x10) (BitVec.ofNat 64 (collectCap n)) Qw (regs .x12)) := by
  obtain ⟨hW, hroom, -, -, -, -, hs8, hsw, hsst, hsa, hq8, -, -, hqsa, -, hbsa, -, -, -, huS⟩ := C
  obtain ⟨hFr, hSt, hW', hcd⟩ := hF
  obtain ⟨hA, hhi, hfresh, hQ8, hQb, hQt, hlen, hel⟩ := hB
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, -⟩ := hW.winFacts
  have hly := env.layout
  have hc := le_collectCap h1 (hn ▸ (regs .x12).isLt)
  have ha : (regs .x10).toNat + 24 ≤ 2 ^ 64 := by omega
  generalize hMf : okMem M (regs .x10) (BitVec.ofNat 64 (collectCap n)) Qw (regs .x12) = Mf
  have hK : ∀ y : Word, ¬ ((regs .x10).toNat ≤ y.toNat ∧ y.toNat < (regs .x10).toNat + 24) →
      Mf.getMem y = M.getMem y := fun y hy => by rw [← hMf]; exact okMem_keep ha hy
  have hFW : FrameW (fun y => (regs .x10).toNat ≤ y.toNat ∧ y.toNat < (regs .x10).toNat + 24) M Mf := hK
  have hcode : Mf.code = M.code := by rw [← hMf]; simp only [MachineState.code_setMem]
  refine ⟨saves_keep hS fun c hc' => hK _ (by rw [top_add_toNat (by omega)]; omega), ?_, ?_⟩
  rotate_left
  -- the frame
  · refine ⟨fun y hy => by rw [hK y fun h => hy (HeapW.out (.inl h)), hFr y hy], ?_, hW'.after hcode,
      hcode.trans hcd⟩
    exact env.static_frameW hSt hFW fun a h => by omega
  -- the post
  have hbk := hA.1.2.2.1.block _ (List.mem_cons_self ..)
  have hstop := hA.1.2.2.1.stop_le_hi (List.mem_cons_self ..)
  simp only [Hole.stop] at hstop hbk
  have hal := le_alignSize (16 * collectCap n)
  have hcap : collectCap n < 2 ^ 60 := by omega
  have hks : ∀ y : Word, (regs .x10).toNat ≤ y.toNat → y.toNat < (regs .x10).toNat + 24 → Auto.KeepA env g' y :=
    fun y h1 h2 => keepA_of_unw hA.1 (fun b hb => List.mem_cons_of_mem _ hb) (huS y h1 h2)
  have hAf : AllocAt env.alloc Mf g' (⟨Qw.toNat, alignSize (16 * collectCap n)⟩ :: live) := by
    rw [← hMf]
    exact Auto.allocAt_setMem (Auto.allocAt_setMem (Auto.allocAt_setMem hA (hks _ le_rfl (by omega)))
      (hks _ (by rw [toNat_add_lt (by omega)]; omega) (by rw [toNat_add_lt (by omega)]; omega)))
      (hks _ (by rw [toNat_add_lt (by omega)]; omega) (by rw [toNat_add_lt (by omega)]; omega))
  have hap := apart_of_unw huS (by decide) ha (q := Qw.toNat) (n := alignSize (16 * collectCap n))
    fun y h1 h2 => heapW_of_blk hA.1 h1 h2
  have h328' : Mf.getMem (regs .x11 + 328#64) = M.getMem (regs .x11 + 328#64) := by
    have := hT.nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at this
    exact hK _ (by rw [toNat_add_lt (by omega)]; omega)
  refine ⟨g', _, hAf, ⟨fun b hb _ => List.mem_cons_of_mem _ hb, fun b hb hbl => ?_⟩, ?_⟩
  · rcases List.mem_cons.1 hb with rfl | hb
    · simp only [Hole.stop, hn]; omega
    · exact absurd hb hbl
  show match (Model.TM.nextScalars (regs .x12).toNat).run t with
    | some (vs, t') => _ | none => _
  rw [hn, hrun]
  refine ⟨[⟨Qw.toNat, alignSize (16 * collectCap n)⟩], List.Perm.refl _, by simpa using hfresh, ?_, ?_, ?_, ?_⟩
  · have hx : regs .x12 = BitVec.ofNat 64 (xs.map Model.limbs).length := by
      apply BitVec.eq_of_toNat_eq; rw [List.length_map, hlen, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [← hMf, hx]
    exact vecAt_okMem ha (by simp; omega) hcap (by omega) (.inr ⟨by omega, _, rfl, rfl, rfl⟩)
      (fun k hk => by simp only [List.getElem_map]; exact hel k (by simpa using hk))
      fun k hk => by simp only [List.length_map] at hk; omega
  · rw [← hMf]; simp
  · refine hT.keep hFW (fun x h1 h2 hx => by simp only [GenF.Layouts.Transcript.byteSize] at h2; omega)
      (fun x h1 h2 hx => ?_) fun b hb x h1 h2 hx => ?_
    · simp only [proofAddr, GenF.Layouts.Transcript.proof, GenF.Layouts.Proof.byteSize] at h1 h2
      rw [show (BitVec.ofNat 64 328 : Word) = 328#64 from rfl, h328] at h1 h2
      omega
    · have := hbsa b hb
      omega
  · simp only [proofAddr, GenF.Layouts.Transcript.proof]
    exact h328'.trans h328

set_option rv_sym.heap true in
/-- **The `Ok` header** (labels 127 to 130, then `ret_ok`): from the scalars' buffer, its capacity in `a0`, its
pointer in `s6`, the count in `s1`, to the contract's return. -/
theorem ok_exit {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {live bs : List Hole} {τ : Nat} {t : Model.TState} {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Lprog.Frame} {regs : Reg → Word} {m : MachineState}
    (h2 : regs .x2 = top) (C : Cx env live bs top regs m)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m _ m' => Post env t bs live τ regs m m')
      (HeapW env live [] Out) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {n : Nat} {xs : List E} {tn : Model.TState} {g' : LHeap} {Qw : Word} (hn : (regs .x12).toNat = n) (h1 : 1 ≤ n)
    (hrun : (Model.TM.nextScalars n).run t = some (xs, tn)) {R : Reg → Word} {M : MachineState}
    (hR : R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x12 ∧
      R .x10 = BitVec.ofNat 64 (collectCap n) ∧ R .x22 = Qw)
    (hS : Saves ret top regs M) (hT : TranscriptAtH env M (regs .x11) tn bs)
    (h328 : M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64)) (hB : Buf env live τ n g' Qw xs M)
    (hF : Frame env live top regs m M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 254, ret, top⟩ :: rest, R, M⟩ := by
  have hret := ok_ret C hn h1 hrun hS hT h328 hB hF
  obtain ⟨hW, hroom, hal, -, -, -, hs8, hsw, hsst, -, -, -, -, -, -, -, -, -, -, huS⟩ := C
  obtain ⟨hFr, hSt, hW', hcd⟩ := hF
  rv_introT hR
  rv_symTH hp stop [270]
  exact ret_ok hp h2 hroom hal hk ⟨by rw [Tactic.rf_get_x2], hret⟩

end Rv64mc.ProofF.Transcript.NextScalars
