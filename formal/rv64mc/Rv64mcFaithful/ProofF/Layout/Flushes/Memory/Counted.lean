/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Memory.Counted

  **`memory`'s `counted` call** (labels 52 to 59, pc 104 to pc 120): the arguments `(self, &[constant(GEN),
  address], col, count, values, 2)` set, then `Flushes::counted` through `CountedC` (`ContractTH.call`), from `S2`
  to `S3`: the `Flushes` is `FlushesRust.memory f address count values`, its old buffers and the column's blocks
  replaced by the new buffers `bufs`; the constant's buffer and `address` (its header in the frame, its blocks in
  use) kept for the drops.

  ## Main definitions

  * `S3`

  ## Main results

  * `notOut_blk`: a block owned or new is apart from the `Flushes` header
  * `flushes_keep`: a `Flushes` kept where its header and blocks are
  * `counted_step`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Memory.Col
import Rv64mcFaithful.ProofF.Layout.Flushes.Lemmas

namespace Rv64mc.ProofF.Layout.Flushes.Memory

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Layout.Flushes.Memory (Link tmpl)

/-- **The state after the `counted` call** (label 60): the `Flushes` at `a0` the method's result, owning the new
buffers `bufs` and the kept `ebs`; the blocks in use `bufs` beside the constant's buffer and the entry's but the
`Flushes`' old buffers; the bound at `τ + P`; the memory written only where `memory` may write; the constant's
buffer and `address` in place. -/
structure S3 (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live own : List Hole) (τ : Nat)
    (f : Flushes) (address : Form) (values : List Form) (ebs abs : List Hole) (q P : Nat) (R : Reg → Word)
    (M : MachineState) (g : LHeap) (lv : List Hole) : Prop where
  r2 : R .x2 = spOf top
  r8 : R .x8 = 0xa0002010#64
  r9 : R .x9 = BitVec.ofNat 64 q
  r22 : R .x22 = 0xa0002008#64
  r24 : R .x24 = R0 .x24
  r25 : R .x25 = R0 .x25
  r26 : R .x26 = R0 .x26
  r27 : R .x27 = R0 .x27
  mem : AllocAt env.alloc M g lv
  post : ∃ bufs bs, FlushesAtH M (R0 .x10) (Model.FlushesRust.memory f address (R0 .x12).toNat values) bs ∧
    bs.Perm (bufs ++ ebs) ∧ lv.Perm (bufs ++ ((⟨q, 40⟩ : Hole) :: live).diff (flushesBufs m0 (R0 .x10).toNat)) ∧
    ∀ b ∈ bufs, b ∉ live ∨ b ∈ own
  stops : ∀ b ∈ lv, b ∉ live → b.stop ≤ τ + P
  hi : g.list.hi ≤ τ + P
  fresh : (⟨q, 40⟩ : Hole) ∉ live
  qlo : env.alloc.bottom ≤ q
  qhi : q + 40 ≤ env.alloc.top
  q8 : q % 8 = 0
  frame : FrameW (HeapW env live own FlushesOut R0 m0) m0 M
  saved : Saved top ret R0 M
  static : env.Static M
  code : M.code = m0.code
  cap0 : M.getMem (BitVec.ofNat 64 q) = 0#64
  addr : FormAtH M (spOf top + 24#64) address abs

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC needK needD : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes} {address : Form}
  {values : List Form} {ebs abs vbs : List Hole}

/-- **A `Flushes` kept by a frame** that misses its six header words and its blocks (`Tables/Free.lean`'s
`flushes_keepG`, restated here to keep `tables` out of the imports). -/
theorem flushes_keep {M M' : MachineState} {W : Word → Prop} {a : Word} (hf : FrameW W M M')
    (hh : ∀ o, o < 48 → ¬ W (a + BitVec.ofNat 64 o)) {f : Flushes} {bs : List Hole} (hF : FlushesAtH M a f bs)
    (hbs : ∀ b ∈ bs, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) :
    FlushesAtH M' a f bs := by
  obtain ⟨b1, b2, h1, h2, rfl⟩ := hF
  have hb : ∀ (o : Nat) (fss : List (List Form)) (bs' : List Hole), o + 24 ≤ 48 → (∀ b ∈ bs', b ∈ b1 ++ b2) →
      FormVecsAtH M (a + BitVec.ofNat 64 o) fss bs' → FormVecsAtH M' (a + BitVec.ofNat 64 o) fss bs' :=
    fun o fss bs' ho hbs' h => by
      have nw : ∀ k, k < 24 → ¬ W (a + BitVec.ofNat 64 o + BitVec.ofNat 64 k) := fun k hk => by
        rw [addN]; exact hh _ (by omega)
      exact VecAtH.keep h hf ⟨nw _ (by decide), nw _ (by decide), nw _ (by decide)⟩
        (fun b hb => hbs b (hbs' b hb))
        fun _ _ _ _ hw hb' he => he.keep hf ⟨hw 0 (by decide), hw 8 (by decide), hw 16 (by decide)⟩ hb'
  exact ⟨b1, b2, hb _ _ _ (by decide) (fun b h => List.mem_append_left _ h) h1,
    hb _ _ _ (by decide) (fun b h => List.mem_append_right _ h) h2, rfl⟩

/-- **A block owned by the entry or not in use there is apart from a header where `HdrH` says.** -/
theorem notOut_blk {M : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt env.alloc M g lv)
    (hstk : env.alloc.top ≤ top.toNat) (hlv : ∀ b ∈ live, b ∈ lv) {a n : Nat} (hH : HdrH live own top a n)
    {b : Hole} (hb : b ∈ lv) (hbo : b ∈ own ∨ b ∉ live) {x : Nat} (hx : b.Mem x) : ¬ (a ≤ x ∧ x < a + n) := by
  have hk := hA.1.2.2.1.block b hb
  have e2 := hA.1.2.1
  simp only [Hole.Mem, Hole.stop] at hx hk
  rintro ⟨h1, h3⟩
  rcases hH.2 with ⟨h4, -⟩ | ⟨c, hc, hco, h4, h5⟩
  · omega
  · have hne : b ≠ c := by rintro rfl; rcases hbo with h | h <;> contradiction
    have hd := live_disj hA hb (hlv c hc) hne
    simp only [Disj, Hole.stop] at hd h5
    omega

/-- **The `counted` call itself** (pc 119), its arguments in `R'`. -/
theorem counted_call (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    {Q : State rvIsa → Prop} {rest : List Frame}
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (memoryP f.push.length f.pull.length address (R0 .x12).toNat values)
      R0 m0 r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    {q : Nat} {cbs : List Hole} {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : S2 env top ret R0 m0 live τ address abs q cbs R M g lv) {R' : Reg → Word}
    (h1 : R' .x1 = L.s2.hi) (h2 : R' .x2 = spOf top) (h10 : R' .x10 = R0 .x10) (h11 : R' .x11 = spOf top)
    (h12 : R' .x12 = spOf top + 48#64) (h13 : R' .x13 = R0 .x12) (h14 : R' .x14 = R0 .x13) (h15 : R' .x15 = 2#64)
    (h8 : R' .x8 = R .x8) (h9 : R' .x9 = R .x9) (h22 : R' .x22 = R .x22) (h24 : R' .x24 = R .x24)
    (h25 : R' .x25 = R .x25) (h26 : R' .x26 = R .x26) (h27 : R' .x27 = R .x27)
    (hk : ∀ R' M' g' lv', S3 env top ret R0 m0 live own τ f address values ebs abs q
      (memoryP f.push.length f.pull.length address (R0 .x12).toNat values) R' M' g' lv' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 120, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 119, ret, top⟩ :: rest, R', M⟩ := by
  have hw := F.win
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hstk := F.stkK
  have hal := F.al
  have hsl := hw.stackLimit_ge
  have eS : (spOf top).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
  have e48 : (spOf top + 48#64).toNat = top.toNat - 96 := by rw [toNat_add_ofNat (by omega), eS]; omega
  have e24 : (spOf top + 24#64).toNat = top.toNat - 120 := by rw [toNat_add_ofNat (by omega), eS]; omega
  have a40 : alignSize 40 = 40 := by decide
  have u : ∀ r : Reg, r ≠ .x1 → updReg R' .x1 (L.base + 0xf0#64) r = R' r := fun r h => Concat.upd_ne h
  obtain ⟨hown, hnd, hFA, hHa, hFa, hvl, hHv, hFv, hvb⟩ := F.pre
  rw [F.hsp] at hFA hHa hHv
  obtain ⟨h0, hA0, hown0, hτ0⟩ := F.hheap
  obtain ⟨hHF, ⟨bs0, hF0, hbs0⟩, hKept⟩ := hFA
  -- the blocks
  have hlvnd : lv.Nodup := canon_nodup hS.mem.1.2.2.1
  have hnd2 : (cbs ++ (⟨q, 40⟩ : Hole) :: live).Nodup := hS.perm.nodup_iff.1 hlvnd
  have hlive : ∀ b ∈ live, b ∈ lv := fun b hb =>
    hS.perm.mem_iff.2 (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
  have hqlv : (⟨q, 40⟩ : Hole) ∈ lv := hS.perm.mem_iff.2 (List.mem_append_right _ (List.mem_cons_self ..))
  have hcbs : ∀ b ∈ cbs, b ∈ lv := fun b hb => hS.perm.mem_iff.2 (List.mem_append_left _ hb)
  have hfBo : ∀ b ∈ flushesBufs m0 (R0 .x10).toNat, b ∈ own := fun b hb => hown ▸ List.mem_append_left _ hb
  have habo : ∀ b ∈ abs, b ∈ own := fun b hb => hown ▸ List.mem_append_right _ hb
  have hfBl : ∀ b ∈ flushesBufs m0 (R0 .x10).toNat, b ∈ live := fun b hb => hown0 b (hfBo b hb)
  have habl : ∀ b ∈ abs, b ∈ live := fun b hb => hown0 b (habo b hb)
  -- the `Flushes`' header kept, so its buffers are as at entry
  have hxb : (R0 .x10).toNat + 48 ≤ 0xc0000000 := by
    rcases hHF.2 with ⟨-, h⟩ | ⟨b, hb, -, -, h⟩
    · exact h
    · have := F.live_bound hb; simp only [Hole.stop, GenF.Layouts.Flushes.byteSize] at this h; omega
  have hm : ∀ o1 o2 : Nat, o1 + o2 < 48 →
      memNat M ((R0 .x10).toNat + o1 + o2) = memNat m0 ((R0 .x10).toNat + o1 + o2) := fun o1 o2 ho => by
    unfold memNat
    rw [F.keep_hdr hS.frame hHF (by rw [BitVec.toNat_ofNat]; omega)
      (by rw [BitVec.toNat_ofNat]; simp only [GenF.Layouts.Flushes.byteSize]; omega)]
  have hfB : flushesBufs M (R0 .x10).toNat = flushesBufs m0 (R0 .x10).toNat := by
    unfold flushesBufs; rw [hm _ _ (by decide), hm _ _ (by decide), hm _ _ (by decide), hm _ _ (by decide)]
  have hncb : ∀ b ∈ cbs, b ∉ live := fun b hb hl => (hS.cnew b hb).1 (List.mem_cons_of_mem _ hl)
  have hnown : ∀ b ∈ live, b ∉ own → b ∉ flushesBufs M (R0 .x10).toNat ++ cbs := fun b hb hbo h => by
    rw [hfB] at h
    rcases List.mem_append.1 h with h | h
    · exact hbo (hfBo b h)
    · exact hncb b h hb
  have hdr : ∀ a n, HdrH live own top a n → HdrH lv (flushesBufs M (R0 .x10).toNat ++ cbs) (spOf top) a n :=
    fun a n h => ⟨h.1, h.2.imp (fun h' => ⟨by rw [eS]; omega, h'.2⟩)
      fun ⟨b, hb, hbo, h3, h4⟩ => ⟨b, hlive b hb, hnown b hb hbo, h3, h4⟩⟩
  have hownd : (flushesBufs M (R0 .x10).toNat ++ cbs).Nodup := by
    rw [hfB]
    refine List.nodup_append.2 ⟨(List.nodup_append.1 (hown ▸ hnd)).1, (List.nodup_append.1 hnd2).1, ?_⟩
    intro a ha b hb e
    subst e
    exact hncb a hb (hfBl a ha)
  have hownin : ∀ b ∈ flushesBufs M (R0 .x10).toNat ++ cbs, b ∈ lv := fun b hb => by
    rw [hfB] at hb
    rcases List.mem_append.1 hb with h | h
    · exact hlive b (hfBl b h)
    · exact hcbs b h
  have hqo : (⟨q, 40⟩ : Hole) ∉ flushesBufs M (R0 .x10).toNat ++ cbs := fun h => by
    rw [hfB] at h
    rcases List.mem_append.1 h with h | h
    · exact hS.fresh (hfBl _ h)
    · exact (hS.cnew _ h).1 (List.mem_cons_self ..)
  have habo' : ∀ b ∈ abs, b ∉ flushesBufs M (R0 .x10).toNat ++ cbs := fun b hb h => by
    rw [hfB] at h
    rcases List.mem_append.1 h with h | h
    · exact (List.nodup_append.1 (hown ▸ hnd)).2.2 b h b hb rfl
    · exact hncb b h (habl b hb)
  -- the slices
  have hkl : ∀ (b : Hole) (y : Word), b ∈ live → b.addr ≤ y.toNat → y.toNat < b.addr + b.size →
      M.getMem y = m0.getMem y := fun b y hb h1 h3 =>
    F.keep_live hS.frame hb (by simp only [Hole.Mem, Hole.stop]; omega)
  have hvals : FormSliceAtH M (R0 .x13) values vbs := by
    obtain ⟨ebv, hp, harr, rfl⟩ := formSliceAtH_arr hFv
    refine FormSliceAtH.of_arr hp (harr.keepF hp fun y hy => ?_)
    rcases hy with ⟨h3, h4⟩ | ⟨b, hb, hm⟩
    · exact F.keep_hdr hS.frame hHv h3 (by rw [hvl] at h4; simp only [GenF.Layouts.Form.byteSize]; omega)
    · exact hkl b y (hvb b hb).1 hm.1 hm.2
  have hpre : FormSliceAtH M (spOf top) [Model.constantRust gen, address] ([⟨q, 40⟩] ++ abs) := by
    have h := FormSliceAtH.cons hS.addr (FormSliceAtH.nil (p := spOf top + 24#64 + 24#64)) (by
      rw [e24]; simp; omega)
    rw [List.append_nil] at h
    exact FormSliceAtH.cons hS.cst h (by rw [eS]; simp; omega)
  have hF1 : FlushesAtH M (R0 .x10) f bs0 := by
    refine flushes_keep (W := fun a => M.getMem a ≠ m0.getMem a) (fun _ h => Classical.not_not.1 h)
      (fun o ho h => h ?_) hF0 fun b hb x h3 h4 h => h ?_
    · have e : ((R0 .x10) + BitVec.ofNat 64 o).toNat = (R0 .x10).toNat + o := toNat_add_ofNat (by omega)
      exact F.keep_hdr hS.frame hHF (by rw [e]; omega) (by rw [e]; simp only [GenF.Layouts.Flushes.byteSize]; omega)
    · rcases List.mem_append.1 (hbs0.mem_iff.1 hb) with h' | h'
      · exact hkl b x (hfBl b h') h3 h4
      · exact hkl b x (hKept b h').1 h3 h4
  have hP : 40 + colP + countedP f.push.length f.pull.length [Model.constantRust gen, address]
      (Model.colRust (R0 .x12).toNat 1) (R0 .x12).toNat values =
      memoryP f.push.length f.pull.length address (R0 .x12).toNat values := by
    unfold memoryP; simp only [GenF.Layouts.VecUsizeE.byteSize, a40]
  refine ContractTH.call (F.hcnt f [Model.constantRust gen, address] (Model.colRust (R0 .x12).toNat 1) values ebs
    ([⟨q, 40⟩] ++ abs) cbs vbs) (live := lv) (own := flushesBufs M (R0 .x10).toNat ++ cbs) (τ := τ + (40 + colP))
    F.hp rfl (callee_site F.hL.counted F.hL.s2 h1) (by rw [h2, eS]; omega) hS.static (by rw [h2, eS]; omega)
    (by rw [h2]; exact (hw.after hS.code).callee (by rw [eS]; omega)) hS.mem hownin hS.hi ?_ ?_ ?_
  · unfold CountedPre
    rw [u .x2 (by decide), u .x10 (by decide), u .x11 (by decide), u .x12 (by decide), u .x14 (by decide),
      u .x15 (by decide), h2, h10, h11, h12, h14, h15]
    refine ⟨rfl, hownd, ⟨hdr _ _ hHF, ⟨bs0, hF1, by rw [hfB]; exact hbs0⟩, fun b hb => ?_⟩, rfl, ?_, hpre,
      fun b hb => ?_, ?_, hS.col, by rw [hvl], .inr (hdr _ _ (by rw [hvl]; exact hHv)), hvals,
      fun b hb => ⟨hlive b (hvb b hb).1, hnown b (hvb b hb).1 (hvb b hb).2⟩⟩
    · obtain ⟨k1, k2, k3⟩ := hKept b hb
      exact ⟨hlive b k1, hnown b k1 k2, k3⟩
    · rw [eS]; exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
    · rcases List.mem_append.1 hb with h | h
      · rw [List.mem_singleton] at h; subst h; exact ⟨hqlv, hqo⟩
      · exact ⟨hlive b (habl b h), habo' b h⟩
    · rw [e48]; exact ⟨by omega, .inl ⟨by rw [eS]; omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
  · intro fr st r' m' ⟨h10', hr⟩
    refine hstop fr st r' m' ⟨h10', fun hroom => hr ?_⟩
    rw [u .x13 (by decide), h13]
    unfold Room at hroom ⊢
    omega
  · intro r' m' g' lv' hA' hrel ⟨bufs, bs, hF', hbs, hperm, hfresh⟩ habi hfr' hst' hcode'
    rw [u .x10 (by decide), u .x13 (by decide), h10, h13] at hF'
    rw [h2] at habi
    obtain ⟨a2, a8, a9, -, -, -, -, a22, -, a24, a25, a26, a27⟩ := Concat.abiRegs_upd habi
    rw [h8] at a8; rw [h9] at a9; rw [h22] at a22; rw [h24] at a24; rw [h25] at a25; rw [h26] at a26
    rw [h27] at a27
    have hq40 : (⟨q, 40⟩ : Hole).stop ≤ τ + (40 + colP) := by
      have := hS.mem.1.2.2.1.stop_le_hi hqlv; have := hS.hi; omega
    -- the live set
    have hdiff : (lv.diff (flushesBufs M (R0 .x10).toNat ++ cbs)).Perm
        (((⟨q, 40⟩ : Hole) :: live).diff (flushesBufs m0 (R0 .x10).toNat)) := by
      have hql := (List.nodup_append.1 hnd2).2.1
      refine (List.perm_ext_iff_of_nodup hlvnd.diff hql.diff).2 fun b => ?_
      rw [hlvnd.mem_sdiff_iff, hql.mem_sdiff_iff, hfB, List.mem_append, hS.perm.mem_iff, List.mem_append]
      constructor
      · rintro ⟨h | h, hn⟩
        · exact absurd (.inr h) hn
        · exact ⟨h, fun h' => hn (.inl h')⟩
      · rintro ⟨h, hn⟩
        refine ⟨.inr h, ?_⟩
        rintro (h' | h')
        · exact hn h'
        · exact (hS.cnew b h').1 h
    have hstops : ∀ b ∈ lv', b ∉ live → b.stop ≤ τ + memoryP f.push.length f.pull.length address
        (R0 .x12).toNat values := fun b hb hbl => by
      rw [← hP]
      by_cases hbv : b ∈ lv
      · rcases List.mem_append.1 (hS.perm.mem_iff.1 hbv) with h | h
        · have := (hS.cnew b h).2; omega
        · rcases List.mem_cons.1 h with rfl | h
          · omega
          · exact absurd h hbl
      · have := hrel.2 b hb hbv
        rw [u .x13 (by decide), h13] at this
        omega
    have hnoS : ∀ x : Word, env.stackLimit.toNat ≤ x.toNat → x.toNat < top.toNat →
        ¬ FlushesOut (updReg R' .x1 (L.base + 0xf0#64)) M x := fun x h3 h4 hx => by
      unfold FlushesOut at hx
      rw [u .x10 (by decide), h10] at hx
      rcases hHF.2 with ⟨h5, -⟩ | ⟨b, hb, -, -, h5⟩
      · omega
      · have := F.live_bound hb; simp only [Hole.stop, GenF.Layouts.Flushes.byteSize] at this h5 hx; omega
    have hnoB : ∀ b ∈ lv, (b ∈ own ∨ b ∉ live) → ∀ x : Word, b.Mem x.toNat →
        ¬ FlushesOut (updReg R' .x1 (L.base + 0xf0#64)) M x := fun b hb hbo x hx h => by
      unfold FlushesOut at h
      rw [u .x10 (by decide), h10] at h
      exact notOut_blk hS.mem (by omega) hlive hHF hb hbo hx h
    have hkeep : ∀ a : Word, top.toNat - 144 ≤ a.toNat → a.toNat < top.toNat → m'.getMem a = M.getMem a :=
      fun a h3 h4 => HeapW.keeps hfr' (by rw [u .x2 (by decide), h2, eS]; omega) (hnoS a (by omega) h4)
        (by omega) (by omega)
    refine hk r' m' g' lv'
      { r2 := a2, r8 := a8.trans hS.r8, r9 := a9.trans hS.r9, r22 := a22.trans hS.r22, r24 := a24.trans hS.r24,
        r25 := a25.trans hS.r25, r26 := a26.trans hS.r26, r27 := a27.trans hS.r27, mem := hA',
        post := ⟨bufs, bs, hF', hbs, hperm.trans (hdiff.append_left bufs), fun b hb => ?_⟩, stops := hstops,
        hi := Concat.hi_le_new env.alloc_ok.2.1 hA0 hτ0 hA' hstops fun b _ hbl => (F.live_bound hbl).2.2.1,
        fresh := hS.fresh, qlo := hS.qlo, qhi := hS.qhi, q8 := hS.q8, frame := ?_,
        saved := saved_keep (by omega) hS.saved fun a h3 h4 => hkeep a (by omega) h4,
        static := hst', code := hcode'.trans hS.code, cap0 := ?_, addr := ?_ }
    · rcases hfresh b hb with h | h
      · exact .inl fun h' => h (hlive b h')
      · rw [hfB] at h
        rcases List.mem_append.1 h with h | h
        · exact .inr (hfBo b h)
        · exact .inl (hncb b h)
    · have h1' : FrameW (HeapW env live own FlushesOut R0 m0) m0 M := fun a ha =>
        hS.frame a fun hs => ha (hs.heapW (fun b hb _ => hb) (by rw [F.hsp]))
      refine FrameH.trans h1' hfr' (fun a ⟨b, hb, hbo, hm⟩ => ⟨b, hlive b hb, hnown b hb hbo, hm⟩)
        (by rw [u .x2 (by decide), h2, F.hsp, eS]; omega) fun a ha => .inr (.inl ?_)
      unfold FlushesOut at ha ⊢
      rwa [u .x10 (by decide), h10] at ha
    · rw [← hS.cap0]
      have hx : (⟨q, 40⟩ : Hole).Mem (BitVec.ofNat 64 q).toNat := by
        simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; have := hS.qhi; omega
      exact hfr' _ (notW_blk hw hS.mem hqlv hqo hx (hnoB _ hqlv (.inr hS.fresh) _ hx))
    · refine formAtH_congr hS.addr (fun o ho => ?_) fun y ⟨b, hb, hm⟩ => ?_
      · have e : (spOf top + 24#64 + BitVec.ofNat 64 o).toNat = top.toNat - 120 + o := by
          rw [toNat_add_ofNat (by rw [e24]; omega), e24]
        exact hkeep _ (by rw [e]; omega) (by rw [e]; omega)
      · exact hfr' _ (notW_blk hw hS.mem (hlive b (habl b hb)) (habo' b hb) hm
          (hnoB b (hlive b (habl b hb)) (.inl (habo b hb)) y hm))

set_option rv_sym.heap true in
/-- **The `counted` call**: from `S2` at pc 104, the arguments set, to `S3` at pc 120; the callee's stop is
`memory`'s. -/
theorem counted_step (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    {Q : State rvIsa → Prop} {rest : List Frame}
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (memoryP f.push.length f.pull.length address (R0 .x12).toNat values)
      R0 m0 r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    {q : Nat} {cbs : List Hole} {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : S2 env top ret R0 m0 live τ address abs q cbs R M g lv)
    (hk : ∀ R' M' g' lv', S3 env top ret R0 m0 live own τ f address values ebs abs q
      (memoryP f.push.length f.pull.length address (R0 .x12).toNat values) R' M' g' lv' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 120, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hR := And.intro hS.r2 (And.intro hS.r18 (And.intro hS.r19 hS.r20))
  rv_introT hR
  rv_symTH hp stop [119] with [hL]
  exact counted_call F hstop hS (Tactic.rf_get_x1 ..) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..)
    (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (Tactic.rf_get_x14 ..)
    (Tactic.rf_get_x15 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x22 ..)
    (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) hk

end Rv64mc.ProofF.Layout.Flushes.Memory
