/-
  Rv64mcFaithful.ProofF.Layout.Flushes.MemoryCols.Mem

  **`memory_cols`' `memory` call** (labels 63 to 87): the two limbs laid out as the array `sp` (the first from
  `sp + 48`, the second from the slot `sp + 192`), then `Flushes::memory(self, address, count, &limbs)` through
  `MemoryC` (`ContractTH.call`), from `S4` to `S5`: the `Flushes` is `FlushesRust.memoryCols f address count cols`,
  `address`' blocks freed, the limbs in place for the drops.

  ## Main definitions

  * `S5`

  ## Main results

  * `s4_vals`, `mem_call`, `mem_step`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.MemoryCols.Limb2

namespace Rv64mc.ProofF.Layout.Flushes.MemoryCols

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Layout.Flushes.MemoryCols (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC needM needD : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes} {address : Form}
  {cols : List Word} {ebs abs : List Hole} {Q : State rvIsa → Prop} {rest : List Frame}

/-- **The state after the `memory` call** (label 88): the `Flushes` at `a0` the method's result, owning the new
buffers `bufs` and the kept `ebs`; the blocks in use `bufs` beside the limbs' `cbs1 ++ cbs0` and the entry's
unowned ones; the bound at `τ` plus the peak; the memory written only where `memory_cols` may write; the limbs at
`sp` and `sp + 24`. -/
structure S5 (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live own : List Hole) (τ : Nat)
    (f : Flushes) (address : Form) (cols : List Word) (ebs cbs0 cbs1 : List Hole) (R : Reg → Word)
    (M : MachineState) (g : LHeap) (lv : List Hole) : Prop where
  r2 : R .x2 = spOf top
  r21 : R .x21 = 0xa0002008#64
  r22 : R .x22 = R0 .x22
  r23 : R .x23 = R0 .x23
  r24 : R .x24 = R0 .x24
  r25 : R .x25 = R0 .x25
  r26 : R .x26 = R0 .x26
  r27 : R .x27 = R0 .x27
  mem : AllocAt env.alloc M g lv
  post : ∃ bufs bs, FlushesAtH M (R0 .x10)
      (Model.FlushesRust.memoryCols f address (R0 .x12).toNat (cols.map BitVec.toNat)) bs ∧
    bs.Perm (bufs ++ ebs) ∧ lv.Perm (bufs ++ (cbs1 ++ cbs0 ++ live).diff own) ∧ ∀ b ∈ bufs, b ∉ live ∨ b ∈ own
  stops : ∀ b ∈ lv, b ∉ live → b.stop ≤ τ + PF f address cols R0
  hi : g.list.hi ≤ τ + PF f address cols R0
  cnew : ∀ b ∈ cbs1 ++ cbs0, b ∉ live
  cnd : (cbs1 ++ cbs0 ++ live).Nodup
  frame : FrameW (HeapW env live own FlushesOut R0 m0) m0 M
  saved : Saved top ret R0 M
  static : env.Static M
  code : M.code = m0.code
  f0 : ∃ v, FormAtH M (spOf top) v cbs0
  f1 : ∃ v, FormAtH M (spOf top + 24#64) v cbs1

/-- **The limbs laid out** by stores within the frame's words below the saved registers: `HC` kept, the first limb
at `sp`, the second at `sp + 24`. -/
theorem s4_vals (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    {cbs0 cbs1 : List Hole} {v1 : Form} {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : S4 env top ret R0 m0 live τ cols cbs0 cbs1 v1 R M g lv) {M1 : MachineState}
    (hfr : FrameW (fun a => top.toNat - 272 ≤ a.toNat ∧ a.toNat < top.toNat - 56) M M1) (hcd : M1.code = M.code)
    (h0 : M1.getMem (top + 18446744073709551344#64) = M.getMem (top + 18446744073709551392#64))
    (h8 : M1.getMem (top + 18446744073709551352#64) = M.getMem (top + 18446744073709551400#64))
    (h16 : M1.getMem (top + 18446744073709551360#64) = M.getMem (top + 18446744073709551408#64))
    (h24 : M1.getMem (top + 18446744073709551368#64) = M.getMem (top + 18446744073709551536#64))
    (h32 : M1.getMem (top + 18446744073709551376#64) = M.getMem (top + 18446744073709551544#64))
    (h40 : M1.getMem (top + 18446744073709551384#64) = M.getMem (top + 18446744073709551552#64)) :
    HC env top ret R0 m0 live τ (D4 cols) (cbs1 ++ cbs0) M1 g lv ∧
      ∃ h : 0 < cols.length, memColsValues (cols.map BitVec.toNat) = [Model.colRust (cols[0]'h).toNat 0, v1] ∧
        FormAtH M1 (spOf top) (Model.colRust (cols[0]'h).toNat 0) cbs0 ∧ FormAtH M1 (spOf top + 24#64) v1 cbs1 := by
  have hw := F.win
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hstk := F.stkC
  have hsl := hw.stackLimit_ge
  have hH := hS.hc
  refine ⟨⟨allocAt_keep hH.mem hfr fun a ha => ⟨by omega, by omega⟩, hH.perm, hH.new, hH.hi,
    fun a ha => (hfr a fun h => ha (StepW.stack (by omega) (by omega))).trans (hH.frame a ha),
    saved_keep (by omega) hH.saved fun a h1 _ => hfr a fun h => by omega,
    env.static_frameW hH.static hfr fun a ha => .inr (by have := env.layout; omega), hcd.trans hH.code⟩, ?_⟩
  have kb : ∀ bs, (∀ b ∈ bs, b ∈ cbs1 ++ cbs0) → ∀ y, InBlocks bs y → M1.getMem y = M.getMem y :=
    fun bs hbs y ⟨b, hb, hm⟩ => hfr y fun h => by
      have hbl : b ∈ lv := hH.perm.mem_iff.2 (List.mem_append_left _ (hbs b hb))
      have hk := hH.mem.1.2.2.1.block b hbl
      have e2 := hH.mem.1.2.1
      simp only [Hole.Mem, Hole.stop] at hk hm
      omega
  obtain ⟨hl, hv, hF⟩ := hS.col0
  have q : ∀ c d : Word, spOf top + c = top + d → spOf top + c + 8#64 = top + (d + 8#64) ∧
      spOf top + c + 16#64 = top + (d + 16#64) := fun c d e => by rw [e, BitVec.add_assoc, BitVec.add_assoc]; simp
  have a0 : spOf top + 0#64 = top + 18446744073709551344#64 := by rw [spOf, BitVec.add_zero]
  have a24 : spOf top + 24#64 = top + 18446744073709551368#64 := by rw [spOf, BitVec.add_assoc]; rfl
  have a48 : spOf top + 48#64 = top + 18446744073709551392#64 := by rw [spOf, BitVec.add_assoc]; rfl
  have a192 : spOf top + 192#64 = top + 18446744073709551536#64 := by rw [spOf, BitVec.add_assoc]; rfl
  obtain ⟨b8, b16⟩ := q _ _ a0
  obtain ⟨c8, c16⟩ := q _ _ a24
  obtain ⟨d8, d16⟩ := q _ _ a48
  obtain ⟨e8, e16⟩ := q _ _ a192
  rw [BitVec.add_zero] at b8 b16
  refine ⟨hl, hv, formAtH_move hF (by rw [a48, h0]) (by rw [b8, d8]; exact h8) (by rw [b16, d16]; exact h16)
    (kb _ fun b hb => List.mem_append_right _ hb),
    formAtH_move hS.col1 (by rw [a24, a192, h24]) (by rw [c8, e8]; exact h32) (by rw [c16, e16]; exact h40)
    (kb _ fun b hb => List.mem_append_left _ hb)⟩

/-- **The `memory` call itself** (pc 175), its arguments in `R'`, the limbs at `sp` and `sp + 24`. -/
theorem mem_call (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    (hstop : Stop env p Q τ f address cols R0 m0)
    {cbs0 cbs1 : List Hole} {v0 v1 : Form} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hH : HC env top ret R0 m0 live τ (D4 cols) (cbs1 ++ cbs0) M g lv)
    (hv : memColsValues (cols.map BitVec.toNat) = [v0, v1]) (hF0 : FormAtH M (spOf top) v0 cbs0)
    (hF1 : FormAtH M (spOf top + 24#64) v1 cbs1) {R' : Reg → Word}
    (h1 : R' .x1 = L.s3.hi) (h2 : R' .x2 = spOf top) (h10 : R' .x10 = R0 .x10) (h11 : R' .x11 = R0 .x11)
    (h12 : R' .x12 = R0 .x12) (h13 : R' .x13 = spOf top) (h21 : R' .x21 = 0xa0002008#64)
    (h22 : R' .x22 = R0 .x22) (h23 : R' .x23 = R0 .x23) (h24 : R' .x24 = R0 .x24) (h25 : R' .x25 = R0 .x25)
    (h26 : R' .x26 = R0 .x26) (h27 : R' .x27 = R0 .x27)
    (hk : ∀ R' M' g' lv', S5 env top ret R0 m0 live own τ f address cols ebs cbs0 cbs1 R' M' g' lv' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 176, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 175, ret, top⟩ :: rest, R', M⟩ := by
  have hw := F.win
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hstk := F.stkM
  have hal := F.al
  have hsl := hw.stackLimit_ge
  have eS : (spOf top).toNat = top.toNat - 272 := toNat_neg rfl (by omega)
  have e24 : (spOf top + 24#64).toNat = top.toNat - 248 := by rw [toNat_add_ofNat (by omega), eS]; omega
  have u : ∀ r : Reg, r ≠ .x1 → updReg R' .x1 (L.base + 0x160#64) r = R' r := fun r h => Concat.upd_ne h
  have hpk := d4_peak (f := f) (address := address) (cols := cols) (R0 := R0)
  obtain ⟨hown, hnd, hFA, hHa, hFa, -⟩ := F.pre
  rw [F.hsp] at hFA hHa
  obtain ⟨h0, hA0, hown0, hτ0⟩ := F.hheap
  obtain ⟨hHF, ⟨bs0, hF0', hbs0⟩, hKept⟩ := hFA
  -- the blocks
  have hlvnd : lv.Nodup := canon_nodup hH.mem.1.2.2.1
  have hnd2 : (cbs1 ++ cbs0 ++ live).Nodup := hH.perm.nodup_iff.1 hlvnd
  have hlive : ∀ b ∈ live, b ∈ lv := fun b hb => hH.perm.mem_iff.2 (List.mem_append_right _ hb)
  have hnb : ∀ b ∈ cbs1 ++ cbs0, b ∈ lv := fun b hb => hH.perm.mem_iff.2 (List.mem_append_left _ hb)
  have hncb : ∀ b ∈ cbs1 ++ cbs0, b ∉ live := fun b hb => (hH.new b hb).1
  have hfBo : ∀ b ∈ flushesBufs m0 (R0 .x10).toNat, b ∈ own := fun b hb => hown ▸ List.mem_append_left _ hb
  have habo : ∀ b ∈ abs, b ∈ own := fun b hb => hown ▸ List.mem_append_right _ hb
  have habl : ∀ b ∈ abs, b ∈ live := fun b hb => hown0 b (habo b hb)
  -- the `Flushes`' header kept, so its buffers are as at entry
  have hm : ∀ o1 o2 : Nat, o1 + o2 < 48 →
      memNat M ((R0 .x10).toNat + o1 + o2) = memNat m0 ((R0 .x10).toNat + o1 + o2) := fun o1 o2 ho => by
    have hxb : (R0 .x10).toNat + 48 ≤ 0xc0000000 := by
      rcases hHF.2 with ⟨-, h⟩ | ⟨b, hb, -, -, h⟩
      · exact h
      · have := F.live_bound hb; simp only [Hole.stop, GenF.Layouts.Flushes.byteSize] at this h; omega
    unfold memNat
    rw [F.keep_hdr hH.frame hHF (by rw [BitVec.toNat_ofNat]; omega)
      (by rw [BitVec.toNat_ofNat]; simp only [GenF.Layouts.Flushes.byteSize]; omega)]
  have hfB : flushesBufs M (R0 .x10).toNat = flushesBufs m0 (R0 .x10).toNat := by
    unfold flushesBufs; rw [hm _ _ (by decide), hm _ _ (by decide), hm _ _ (by decide), hm _ _ (by decide)]
  have hdr : ∀ a n, HdrH live own top a n → HdrH lv own (spOf top) a n :=
    fun a n h => ⟨h.1, h.2.imp (fun h' => ⟨by rw [eS]; omega, h'.2⟩)
      fun ⟨b, hb, hbo, h3, h4⟩ => ⟨b, hlive b hb, hbo, h3, h4⟩⟩
  have hkl : ∀ (b : Hole) (y : Word), b ∈ live → b.addr ≤ y.toNat → y.toNat < b.addr + b.size →
      M.getMem y = m0.getMem y := fun b y hb h1 h3 =>
    F.keep_live hH.frame hb (by simp only [Hole.Mem, Hole.stop]; omega)
  have hFa1 : FormAtH M (R0 .x11) address abs := by
    have hxa : (R0 .x11).toNat + 24 ≤ 0xc0000000 := by
      rcases hHa.2 with ⟨-, h⟩ | ⟨b, hb, -, -, h⟩
      · exact h
      · have := F.live_bound hb; simp only [Hole.stop, GenF.Layouts.Form.byteSize] at this h; omega
    refine formAtH_congr hFa (fun o ho => ?_) fun y ⟨b, hb, hm⟩ => hkl b y (habl b hb) hm.1 hm.2
    have e : ((R0 .x11) + BitVec.ofNat 64 o).toNat = (R0 .x11).toNat + o := toNat_add_ofNat (by omega)
    exact F.keep_hdr hH.frame hHa (by rw [e]; omega) (by rw [e]; simp only [GenF.Layouts.Form.byteSize]; omega)
  have hF1' : FlushesAtH M (R0 .x10) f bs0 := by
    refine Memory.flushes_keep (W := fun a => M.getMem a ≠ m0.getMem a) (fun _ h => Classical.not_not.1 h)
      (fun o ho h => h ?_) hF0' fun b hb x h3 h4 h => h ?_
    · have hxb : (R0 .x10).toNat + 48 ≤ 0xc0000000 := by
        rcases hHF.2 with ⟨-, h⟩ | ⟨b, hb, -, -, h⟩
        · exact h
        · have := F.live_bound hb; simp only [Hole.stop, GenF.Layouts.Flushes.byteSize] at this h; omega
      have e : ((R0 .x10) + BitVec.ofNat 64 o).toNat = (R0 .x10).toNat + o := toNat_add_ofNat (by omega)
      exact F.keep_hdr hH.frame hHF (by rw [e]; omega) (by rw [e]; simp only [GenF.Layouts.Flushes.byteSize]; omega)
    · rcases List.mem_append.1 (hbs0.mem_iff.1 hb) with h' | h'
      · exact hkl b x (hown0 b (hfBo b h')) h3 h4
      · exact hkl b x (hKept b h').1 h3 h4
  have hvals : FormSliceAtH M (spOf top) (memColsValues (cols.map BitVec.toNat)) (cbs0 ++ cbs1) := by
    have h := FormSliceAtH.cons hF1 (FormSliceAtH.nil (p := spOf top + 24#64 + 24#64)) (by rw [e24]; simp; omega)
    rw [List.append_nil] at h
    rw [hv]
    exact FormSliceAtH.cons hF0 h (by rw [eS]; simp; omega)
  have hown' : own = flushesBufs M (R0 .x10).toNat ++ abs := by rw [hfB]; exact hown
  refine ContractTH.call (F.hmem f address (memColsValues (cols.map BitVec.toNat)) ebs abs (cbs0 ++ cbs1))
    (live := lv) (own := own) (τ := τ + D4 cols)
    F.hp (by body_at) (callee_site F.hL.memory F.hL.s3 h1) (by rw [h2, eS]; omega) hH.static
    (by rw [h2, eS]; omega) (by rw [h2]; exact (hw.after hH.code).callee (by rw [eS]; omega)) hH.mem
    (fun b hb => hlive b (hown0 b hb)) hH.hi ?_ ?_ ?_
  · unfold MemoryPre
    rw [u .x2 (by decide), u .x10 (by decide), u .x11 (by decide), u .x13 (by decide), h2, h10, h11, h13]
    refine ⟨hown', hnd, ⟨hdr _ _ hHF, ⟨bs0, hF1', by rw [hfB]; exact hbs0⟩, fun b hb => ?_⟩, hdr _ _ hHa, hFa1,
      by simp [memColsValues], ?_, hvals, fun b hb => ?_⟩
    · obtain ⟨k1, k2, k3⟩ := hKept b hb
      exact ⟨hlive b k1, k2, k3⟩
    · rw [eS]; exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
    · have hb' : b ∈ cbs1 ++ cbs0 := by
        rcases List.mem_append.1 hb with h | h
        · exact List.mem_append_right _ h
        · exact List.mem_append_left _ h
      exact ⟨hnb b hb', fun ho => hncb b hb' (hown0 b ho)⟩
  · intro fr st r' m' ⟨h10', hr⟩
    refine hstop fr st r' m' ⟨h10', fun hroom => hr ?_⟩
    rw [u .x12 (by decide), h12]
    unfold Room at hroom ⊢
    omega
  · intro r' m' g' lv' hA' hrel ⟨bufs, bs, hF', hbs, hperm, hfresh⟩ habi hfr' hst' hcode'
    rw [u .x10 (by decide), u .x12 (by decide), h10, h12] at hF'
    rw [h2] at habi
    obtain ⟨a2, -, -, -, -, -, a21, a22, a23, a24, a25, a26, a27⟩ := Concat.abiRegs_upd habi
    have hstops : ∀ b ∈ lv', b ∉ live → b.stop ≤ τ + PF f address cols R0 := fun b hb hbl => by
      by_cases hbv : b ∈ lv
      · rcases List.mem_append.1 (hH.perm.mem_iff.1 hbv) with h | h
        · have := (hH.new b h).2; omega
        · exact absurd h hbl
      · have := hrel.2 b hb hbv
        rw [u .x12 (by decide), h12] at this
        omega
    have hnoS : ∀ x : Word, env.stackLimit.toNat ≤ x.toNat → x.toNat < top.toNat →
        ¬ FlushesOut (updReg R' .x1 (L.base + 0x160#64)) M x := fun x h3 h4 hx => by
      unfold FlushesOut at hx
      rw [u .x10 (by decide), h10] at hx
      rcases hHF.2 with ⟨h5, -⟩ | ⟨b, hb, -, -, h5⟩
      · omega
      · have := F.live_bound hb; simp only [Hole.stop, GenF.Layouts.Flushes.byteSize] at this h5 hx; omega
    have hkeep : ∀ a : Word, top.toNat - 272 ≤ a.toNat → a.toNat < top.toNat → m'.getMem a = M.getMem a :=
      fun a h3 h4 => HeapW.keeps hfr' (by rw [u .x2 (by decide), h2, eS]; omega) (hnoS a (by omega) h4)
        (by omega) (by omega)
    have hkb : ∀ b ∈ cbs1 ++ cbs0, ∀ y, b.Mem y.toNat → m'.getMem y = M.getMem y := fun b hb y hm =>
      hfr' _ (Memory.notW_blk hw hH.mem (hnb b hb) (fun ho => hncb b hb (hown0 b ho)) hm fun h => by
        unfold FlushesOut at h
        rw [u .x10 (by decide), h10] at h
        exact Memory.notOut_blk hH.mem (by omega) hlive hHF (hnb b hb) (.inr (hncb b hb)) hm h)
    have kf : ∀ (a : Word) (v : Form) (bs : List Hole), (∀ b ∈ bs, b ∈ cbs1 ++ cbs0) →
        top.toNat - 272 ≤ a.toNat → a.toNat + 24 ≤ top.toNat - 56 → FormAtH M a v bs → FormAtH m' a v bs :=
      fun a v bs hbs h3 h4 hf => formAtH_congr hf (fun o ho => by
          have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat (by omega)
          exact hkeep _ (by rw [e]; omega) (by rw [e]; omega))
        fun y ⟨b, hb, hm⟩ => hkb b (hbs b hb) y hm
    refine hk r' m' g' lv'
      { r2 := a2, r21 := a21.trans h21, r22 := a22.trans h22, r23 := a23.trans h23, r24 := a24.trans h24,
        r25 := a25.trans h25, r26 := a26.trans h26, r27 := a27.trans h27, mem := hA',
        post := ⟨bufs, bs, hF', hbs, hperm.trans ((hH.perm.diff_right own).append_left bufs),
          fun b hb => (hfresh b hb).imp_left fun h h' => h (hlive b h')⟩, stops := hstops,
        hi := Concat.hi_le_new env.alloc_ok.2.1 hA0 hτ0 hA' hstops fun b _ hbl => (F.live_bound hbl).2.2.1,
        cnew := hncb, cnd := hnd2, frame := ?_,
        saved := saved_keep (by omega) hH.saved fun a h3 h4 => hkeep a (by omega) h4,
        static := hst', code := hcode'.trans hH.code,
        f0 := ⟨v0, kf _ _ _ (fun b hb => List.mem_append_right _ hb) (by rw [eS]) (by rw [eS]; omega) hF0⟩,
        f1 := ⟨v1, kf _ _ _ (fun b hb => List.mem_append_left _ hb) (by rw [e24]; omega) (by rw [e24]; omega) hF1⟩ }
    have h1' : FrameW (HeapW env live own FlushesOut R0 m0) m0 M := fun a ha =>
      hH.frame a fun hs => ha (hs.heapW (fun b hb _ => hb) (by rw [F.hsp]))
    refine FrameH.trans h1' hfr' (fun a ⟨b, hb, hbo, hm⟩ => ⟨b, hlive b hb, hbo, hm⟩)
      (by rw [u .x2 (by decide), h2, F.hsp, eS]; omega) fun a ha => .inr (.inl ?_)
    unfold FlushesOut at ha ⊢
    rwa [u .x10 (by decide), h10] at ha

set_option hygiene false in
/-- Two of the layout's stores apart. -/
local macro "nevV" : tactic => `(tactic| (
  apply Tactic.ne_of_toNat; rw [tn _ (by decide), tn _ (by decide)]; simp only [BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **The limbs laid out and the `memory` call** (labels 63 to 87): from `S4` at pc 126 to `S5` at pc 176. -/
theorem mem_step (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    (hstop : Stop env p Q τ f address cols R0 m0)
    {cbs0 cbs1 : List Hole} {v1 : Form} {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : S4 env top ret R0 m0 live τ cols cbs0 cbs1 v1 R M g lv)
    (hk : ∀ R' M' g' lv', S5 env top ret R0 m0 live own τ f address cols ebs cbs0 cbs1 R' M' g' lv' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 176, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkC
  have hw := F.win
  have hal := F.al
  have hWs : WindowsH env top M := hw.after hS.hc.code
  have hsl := hw.stackLimit_ge
  have htop := hw.top_le
  have tn : ∀ c : Word, 18446744073709551344 ≤ c.toNat → (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) :=
    fun c h => toNat_neg (by omega) (by omega)
  have hR := hS.r2
  unfold spOf at hR
  rv_introT hR
  rv_symTH hp stop [175] with [hL]
  obtain ⟨hHC, hl, hv, hF0, hF1⟩ := s4_vals F hS (M1 := (((((((((M.setMem (top + 18446744073709551416#64)
      (M.getMem (top + 18446744073709551536#64))).setMem (top + 18446744073709551424#64)
      (M.getMem (top + 18446744073709551544#64))).setMem (top + 18446744073709551432#64)
      (M.getMem (top + 18446744073709551552#64))).setMem (top + 18446744073709551512#64)
      (M.getMem (top + 18446744073709551536#64))).setMem (top + 18446744073709551376#64)
      (M.getMem (top + 18446744073709551544#64))).setMem (top + 18446744073709551384#64)
      (M.getMem (top + 18446744073709551552#64))).setMem (top + 18446744073709551344#64)
      (M.getMem (top + 18446744073709551392#64))).setMem (top + 18446744073709551352#64)
      (M.getMem (top + 18446744073709551400#64))).setMem (top + 18446744073709551360#64)
      (M.getMem (top + 18446744073709551408#64))).setMem (top + 18446744073709551368#64)
      (M.getMem (top + 18446744073709551536#64)))
    (by rv_frameTH) (by simp only [MachineState.code_setMem])
    (by simp (disch := nevV) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq])
    (by simp (disch := nevV) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq])
    (by simp (disch := nevV) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq])
    (MachineState.getMem_setMem_eq ..)
    (by simp (disch := nevV) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq])
    (by simp (disch := nevV) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq])
  exact mem_call F hstop hHC hv hF0 hF1 (Tactic.rf_get_x1 ..) (Tactic.rf_get_x2 ..)
    ((Tactic.rf_get_x10 ..).trans hS.r18) ((Tactic.rf_get_x11 ..).trans hS.r9) ((Tactic.rf_get_x12 ..).trans hS.r8)
    (Tactic.rf_get_x13 ..) ((Tactic.rf_get_x21 ..).trans hS.r21) ((Tactic.rf_get_x22 ..).trans hS.r22)
    ((Tactic.rf_get_x23 ..).trans hS.r23) ((Tactic.rf_get_x24 ..).trans hS.r24) ((Tactic.rf_get_x25 ..).trans hS.r25)
    ((Tactic.rf_get_x26 ..).trans hS.r26) ((Tactic.rf_get_x27 ..).trans hS.r27) hk

end Rv64mc.ProofF.Layout.Flushes.MemoryCols
