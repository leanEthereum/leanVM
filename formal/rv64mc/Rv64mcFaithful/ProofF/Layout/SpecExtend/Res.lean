/-
  Rv64mcFaithful.ProofF.Layout.SpecExtend.Res

  **The outer loop's first state after the reserve** (`cap - len < n`): `do_reserve_and_handle` grew the buffer to
  `nc = max (max (2 cap) (len + n)) 4` elements at `q` (`GrowNew`), the old elements copied there, every word outside
  the grow's write set kept.

  ## Main results

  * `res_ou`
-/

import Rv64mcFaithful.ProofF.Layout.SpecExtend.NoRes
import Rv64mcFaithful.ProofF.Auto.Site

namespace Rv64mc.ProofF.Layout.SpecExtend

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.ProofF.Auto
open Rv64mc.GenF.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend (Link tmpl)

/-- **The reserve's write set** at the call (`sp = top - 176`): its stack, the header's two words, the allocator's
static, and the heap outside the blocks in use the call does not own. -/
abbrev ResW (env : EnvH) (top : Word) (R0 : Reg → Word) (live own : List Hole) (a : Word) : Prop :=
  MayWriteH env.stackLimit env.alloc live own (top + 18446744073709551440#64)
    (fun a => a = R0 .x10 ∨ a = R0 .x10 + 8#64) a

/-- **After the reserve**: the outer loop's first state over the new buffer. -/
theorem res_ou {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM needR : Nat} {top ret : Word}
    {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {fs src : List Form}
    {ebsL : List (List Hole)} {sbs : List Hole}
    (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) {h : LHeap} {cap ptr : Nat}
    (hcapm : memNat m0 (R0 .x10).toNat = cap) (hptm : (m0.getMem (R0 .x10 + 8#64)).toNat = ptr)
    (hlen : m0.getMem (R0 .x10 + 16#64) = BitVec.ofNat 64 fs.length)
    (hpn : ptr + 24 * cap < 2 ^ 64)
    (harr : ArrH 24 FormAtH m0 (m0.getMem (R0 .x10 + 8#64)) fs ebsL) (hle : fs.length ≤ cap)
    {Mc : MachineState} (hfr : FrameW (FrR top) m0 Mc) (hsv : Saved top ret R0 Mc)
    (s24 : Mc.getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 src.length)
    (s32 : Mc.getMem (top + 18446744073709551472#64) = R0 .x11) (hroom : ¬ src.length ≤ cap - fs.length)
    {nc q : Nat} (hnc : nc = max (max (2 * cap) (fs.length + src.length)) 4) {g' : LHeap} {m1 : MachineState}
    (hG : GrowNew env h live τ cap ptr nc 8 24 q g' m1) (hcm : memNat m1 (R0 .x10).toNat = nc)
    (hqm : memNat m1 ((R0 .x10).toNat + 8) = q) (hcp : Copied Mc m1 ptr q (24 * cap))
    (hf : ∀ a, ¬ ResW env top R0 live own a → m1.getMem a = Mc.getMem a) (hS1 : env.Static m1) {M2 : MachineState}
    (hk : ∀ y : Word, y.toNat ≠ top.toNat - 168 → y.toNat ≠ top.toNat - 160 → M2.getMem y = m1.getMem y)
    (hcode2 : M2.code = m0.code) :
    OuT env top ret m0 R0 live own τ (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) fs src ebsL sbs 0
      nc (BitVec.ofNat 64 q) [⟨q, alignSize (24 * nc)⟩] [] g' (growLive live cap ptr 24 q nc)
      M2 := by
  have hw := F.win
  have hstk : env.stackLimit.toNat + 176 ≤ top.toNat := by have := F.stk; omega
  have hn1 : 2 * cap ≤ nc := by omega
  have hn2 : fs.length + src.length ≤ nc := by omega
  have hnc4 : 4 ≤ nc := by omega
  have hncT : True → nc = max (max (2 * cap) (fs.length + src.length)) 4 := fun _ => hnc
  clear hnc
  have htp := hw.top_le
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hat : env.alloc.top ≤ env.stackLimit.toNat := by omega
  obtain ⟨hh, hA, hown, hτ⟩ := F.hheap
  have hnd := F.nodup
  have hcan := hA.1.2.2.1
  have eb := hA.1.1
  have et := hA.1.2.1
  obtain ⟨hs8, hsw⟩ := F.self_where
  have hx : (R0 .x10).toNat + 24 ≤ 0xc0000000 := by rcases hsw with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
  have hxs : top.toNat ≤ (R0 .x10).toNat ∨ (R0 .x10).toNat + 24 ≤ env.alloc.top := by
    rcases hsw with ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega
  have hhdr : top.toNat ≤ (R0 .x10).toNat ∨
      ∃ c ∈ live, c ∉ own ∧ c.addr ≤ (R0 .x10).toNat ∧ (R0 .x10).toNat + 24 ≤ c.stop := by
    rcases hsw with ⟨h, -⟩ | ⟨-, -, c, hc⟩
    · exact .inl h
    · exact .inr ⟨c, hc⟩
  clear hsw hs8
  have hown' : own = oldBlocks cap ptr 24 := by
    rw [F.hown, hcapm]
    have : memNat m0 ((R0 .x10).toNat + 8) = ptr := by
      rw [← hptm]; unfold memNat
      congr 2
    rw [this]
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (k := 8) (by omega)
  have e16 : (R0 .x10 + 16#64).toNat = (R0 .x10).toNat + 16 := toNat_add_ofNat (k := 16) (by omega)
  have hkf : ∀ y : Word, (y.toNat < top.toNat - 176 ∨ top.toNat ≤ y.toNat) → Mc.getMem y = m0.getMem y :=
    fun y hy => hfr y fun ⟨h1, h2⟩ => by omega
  have hheap : ∀ b ∈ live, b.stop ≤ env.alloc.top := fun b hb => by
    obtain ⟨-, -, -, -, h2⟩ := hcan.block b hb
    omega
  have hheapL : ∀ b ∈ live, env.alloc.bottom ≤ b.addr := fun b hb => by
    obtain ⟨-, -, -, h1, -⟩ := hcan.block b hb
    omega
  have hsa : env.alloc.heap + env.alloc.statSize ≤ env.alloc.bottom ∨ env.alloc.top ≤ env.alloc.heap :=
    env.alloc_ok.2.2.1
  have hq := hG.hi
  have hqlo := hG.lo
  have hal := le_alignSize' (24 * nc)
  have hnc64 : nc < 2 ^ 64 := by omega
  have hq64 : q < 2 ^ 64 := by omega
  -- words the reserve keeps: its stack is below `top - 176`, it writes the header's first two words
  have nP : ∀ a : Word, (∃ c ∈ live, c ∉ own ∧ c.Mem a.toNat) → a ≠ R0 .x10 → a ≠ R0 .x10 + 8#64 →
      ¬ ResW env top R0 live own a := fun a ⟨c, hc, hco, hm⟩ h1 h2 hW => by
    have h5 := hheap c hc
    have h6 := hheapL c hc
    simp only [Hole.Mem, Hole.stop] at hm h5
    rcases hW with ⟨h3, h4⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, hp⟩
    · omega
    · exact h.elim h1 h2
    · omega
    · exact hp ⟨c, hc, hco, hm⟩
  have nS : ∀ a : Word, top.toNat - 176 ≤ a.toNat → a ≠ R0 .x10 → a ≠ R0 .x10 + 8#64 →
      ¬ ResW env top R0 live own a := fun a ha h1 h2 hW => by
    have e176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
    rcases hW with ⟨h3, h⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, -⟩
    · omega
    · exact h.elim h1 h2
    · omega
    · omega
  have hk1 : ∀ y : Word, top.toNat - 176 ≤ y.toNat → y.toNat < top.toNat → m1.getMem y = Mc.getMem y := by
    intro y h1 h2
    refine hf y (nS y h1 ?_ ?_)
    · intro e; have := congrArg BitVec.toNat e; clear hhdr hsa; omega
    · intro e; have := congrArg BitVec.toNat e; rw [e8] at this; clear hhdr hsa; omega
  -- the header's third word, and anything in a block in use not owned, is kept by the reserve and the prologue
  have hkP : ∀ y : Word, (∃ c ∈ live, c ∉ own ∧ c.Mem y.toNat) → y ≠ R0 .x10 → y ≠ R0 .x10 + 8#64 →
      m1.getMem y = m0.getMem y := fun y hy h1 h2 => by
    rw [hf y (nP y hy h1 h2)]
    obtain ⟨c, hc, -, hm⟩ := hy
    have := hheap c hc
    simp only [Hole.Mem, Hole.stop] at hm this
    exact hkf y (.inl (by omega))
  have hkT : ∀ y : Word, top.toNat ≤ y.toNat → y ≠ R0 .x10 → y ≠ R0 .x10 + 8#64 →
      m1.getMem y = m0.getMem y :=
    fun y hy h1 h2 => by rw [hf y (nS y (by omega) h1 h2)]; exact hkf y (.inr hy)
  have hne16 : R0 .x10 + 16#64 ≠ R0 .x10 := fun e => by have := congrArg BitVec.toNat e; rw [e16] at this; omega
  have hne16' : R0 .x10 + 16#64 ≠ R0 .x10 + 8#64 := fun e => by
    have := congrArg BitVec.toNat e; rw [e16, e8] at this; omega
  have hl1 : m1.getMem (R0 .x10 + 16#64) = BitVec.ofNat 64 fs.length := by
    rw [← hlen]
    rcases hhdr with h | ⟨c, hc, hco, hc1, hc2⟩
    · exact hkT _ (by rw [e16]; omega) hne16 hne16'
    · exact hkP _ ⟨c, hc, hco, by simp only [Hole.Mem, Hole.stop] at hc2 ⊢; rw [e16]; omega⟩ hne16 hne16'
  have hc1 : m1.getMem (R0 .x10) = BitVec.ofNat 64 nc := by
    apply BitVec.eq_of_toNat_eq
    rw [← hcm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hcm]; exact hnc64)]
    unfold memNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hp1 : m1.getMem (R0 .x10 + 8#64) = BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq
    rw [← hqm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hqm]; exact hq64)]
    unfold memNat; congr 2
  have hq8 := hG.al8
  have hqb : BufH (BitVec.ofNat 64 q) (24 * nc) [⟨q, alignSize (24 * nc)⟩] :=
    .inr ⟨by omega, _, rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq64], rfl⟩
  have hqt : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq64]
  have hnew : (⟨q, alignSize (24 * nc)⟩ : Hole) ∈ growLive live cap ptr 24 q nc := hG.live
  have hfresh : (⟨q, alignSize (24 * nc)⟩ : Hole) ∉ live := hG.fresh
  have hres : reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length = alignSize (24 * nc) := by
    rw [hcapm, hncT trivial]; unfold reserveP; simp only [hroom, ↓reduceIte]
  -- words outside the header kept since entry: on the caller's stack, or in a block in use not owned
  have hkA : ∀ y : Word, ((R0 .x10).toNat + 24 ≤ y.toNat ∨ y.toNat < (R0 .x10).toNat) →
      (top.toNat ≤ y.toNat ∨ ∃ c ∈ live, c ∉ own ∧ c.Mem y.toNat) → m1.getMem y = m0.getMem y := by
    intro y hy hw'
    have n1 : y ≠ R0 .x10 := fun e => by have := congrArg BitVec.toNat e; omega
    have n2 : y ≠ R0 .x10 + 8#64 := fun e => by have := congrArg BitVec.toNat e; rw [e8] at this; omega
    rcases hw' with h | h
    · exact hkT y h n1 n2
    · exact hkP y h n1 n2
  have hkE : ∀ (bs : List Hole), (∀ b ∈ bs, b ∈ live ∧ b ∉ own ∧
      ((R0 .x10).toNat + 24 ≤ b.addr ∨ b.stop ≤ (R0 .x10).toNat)) → ∀ y, InBlocks bs y →
      m1.getMem y = m0.getMem y := fun bs hbs y ⟨b, hb, hm⟩ => by
    obtain ⟨h1, h2, h3⟩ := hbs b hb
    refine hkA y ?_ (.inr ⟨b, h1, h2, hm⟩)
    simp only [Hole.Mem, Hole.stop] at hm h3
    omega
  have hown1 : ∀ b ∈ own, b ∈ live := hown
  refine ou_start F (?_ : Saved top ret R0 m1) ?_ ?_ hc1 hp1 hl1 (by omega) hnc64 (by rw [hqt]; omega) hqb ?_ ?_
    hG.mem ?_ ?_ ?_ ?_ ?_ ?_ hk ?_ hcode2
  · obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ := hsv
    have hs : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → k ≤ 104 →
        m1.getMem (top + c) = Mc.getMem (top + c) :=
      fun c k hc hk' => by
        have := toNat_neg (t := top) hc (by omega)
        exact hk1 _ (by rw [this]; omega) (by rw [this]; omega)
    exact ⟨(hs _ 8 rfl (by omega)).trans v1, (hs _ 16 rfl (by omega)).trans v2, (hs _ 24 rfl (by omega)).trans v3,
      (hs _ 32 rfl (by omega)).trans v4, (hs _ 40 rfl (by omega)).trans v5, (hs _ 48 rfl (by omega)).trans v6,
      (hs _ 56 rfl (by omega)).trans v7, (hs _ 64 rfl (by omega)).trans v8, (hs _ 72 rfl (by omega)).trans v9,
      (hs _ 80 rfl (by omega)).trans v10, (hs _ 88 rfl (by omega)).trans v11, (hs _ 96 rfl (by omega)).trans v12,
      (hs _ 104 rfl (by omega)).trans v13⟩
  · have := toNat_neg (t := top) (c := 18446744073709551464#64) (k := 152) rfl (by omega)
    exact (hk1 _ (by rw [this]; omega) (by rw [this]; omega)).trans s24
  · have := toNat_neg (t := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
    exact (hk1 _ (by rw [this]; omega) (by rw [this]; omega)).trans s32
  · -- the old elements, copied to the new buffer
    rcases Nat.eq_zero_or_pos fs.length with h0 | h0
    · exact ⟨harr.1, fun k hk _ => absurd hk (by omega)⟩
    have hc0 : cap ≠ 0 := by omega
    have hob : (⟨ptr, alignSize (24 * cap)⟩ : Hole) ∈ own := by
      rw [hown']; simp [oldBlocks, hc0]
    have hpl := hown1 _ hob
    obtain ⟨-, hp8, -, -, hpt⟩ := hcan.block _ hpl
    have hp8' : 8 ∣ ptr := hp8
    have hpt' : ptr + alignSize (24 * cap) ≤ _ := hpt
    have hla := le_alignSize' (24 * cap)
    have hfl : 24 * fs.length ≤ 24 * cap := Nat.mul_le_mul_left 24 hle
    have hMc : ArrH 24 FormAtH Mc (m0.getMem (R0 .x10 + 8#64)) fs ebsL := by
      refine harr.keepF (by rw [hptm]; omega) fun y hy => hkf y (.inl ?_)
      rcases hy with ⟨h1, h2⟩ | ⟨b, hb, hm⟩
      · rw [hptm] at h1 h2; omega
      · have := hheap b (F.hebs b hb).1
        simp only [Hole.Mem, Hole.stop] at hm this
        omega
    refine arr_copied hMc hle (by rw [hptm]; omega) (by rw [hqt]; omega) (by rw [hptm]; omega)
      (by rw [hqt]; omega) (by rw [hptm, hqt]; exact hcp) fun y ⟨b, hb, hm⟩ => ?_
    obtain ⟨h1, h2, h3⟩ := F.hebs b hb
    have n1 : y ≠ R0 .x10 := fun e => by
      have := congrArg BitVec.toNat e; simp only [Hole.Mem, Hole.stop] at hm h3; omega
    have n2 : y ≠ R0 .x10 + 8#64 := fun e => by
      have := congrArg BitVec.toNat e; rw [e8] at this; simp only [Hole.Mem, Hole.stop] at hm h3; omega
    exact hf y (nP y ⟨b, h1, h2, hm⟩ n1 n2)
  · -- the source slice
    obtain ⟨ebs, hn, harrS, rfl⟩ := formSliceAtH_arr F.hsl
    have hend := F.hend
    have harrS' := harrS.keepF hn fun y hy => by
      rcases hy with ⟨h1, h2⟩ | hy
      · have hne : 0 < src.length := by omega
        have hap : (R0 .x10).toNat + 24 ≤ y.toNat ∨ y.toNat < (R0 .x10).toNat := by
          rcases F.happ with h | h | h
          · rw [h] at hne; exact absurd hne (by simp)
          · omega
          · omega
        refine hkA y hap ?_
        rcases F.hsrc with h | ⟨-, ⟨h3, -⟩ | ⟨b, hb, hbo, h3, h4⟩⟩
        · omega
        · exact .inl (by omega)
        · exact .inr ⟨b, hb, hbo, by simp only [Hole.Mem, Hole.stop] at h4 ⊢; omega⟩
      · exact hkE _ F.hsbs y hy
    exact ⟨ebs, hn, harrS'.1, harrS'.2, rfl⟩
  · rw [hown']; exact growLive_perm (by rw [← hown']; exact hown1) hfresh
  · rw [hres]; exact hG.top
  · intro b hb
    rw [List.mem_singleton] at hb
    subst hb
    exact ⟨.inl hfresh, fun _ => by rw [hres]; exact hG.rel.2 _ hnew hfresh⟩
  · intro b hb
    rw [List.mem_singleton] at hb
    subst hb
    rcases hhdr with h | ⟨c, hc, hco, hc1, hc2⟩
    · exact .inr (by simp only [Hole.stop]; omega)
    · have hcg : c ∈ growLive live cap ptr 24 q nc := hG.rel.1 c hc (by rw [← hown']; exact hco)
      have hne : (⟨q, alignSize (24 * nc)⟩ : Hole) ≠ c := fun e => hfresh (e ▸ hc)
      have := live_disj hG.mem hnew hcg hne
      simp only [Disj, Hole.stop] at this hc2 ⊢
      omega
  · intro a ha
    have hst : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) := fun h =>
      ha (.inl (by rw [F.hsp]; exact h))
    have hout : ¬ ((R0 .x10).toNat ≤ a.toNat ∧ a.toNat < (R0 .x10).toNat + 24) := fun h => ha (.inr (.inl h))
    have e176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
    have hnr : ¬ ResW env top R0 live own a := fun hW => by
      rcases hW with ⟨h1, h2⟩ | h | h | h
      · rw [e176] at h2; exact hst ⟨h1, by omega⟩
      · rcases h with e | e <;> have := congrArg BitVec.toNat e
        · exact hout ⟨by omega, by omega⟩
        · rw [e8] at this; exact hout ⟨by omega, by omega⟩
      · exact ha (.inr (.inr (.inl h)))
      · exact ha (.inr (.inr (.inr h)))
    rw [hf a hnr]
    exact hkf a (by omega)
  · rw [hcapm]; unfold specExtendCap; simp only [hroom, ↓reduceIte]; exact hncT trivial
  · exact EnvH.static_frameW (W := fun a : Word => a.toNat = top.toNat - 168 ∨ a.toNat = top.toNat - 160) hS1
      (fun a ha => hk a (fun h => ha (.inl h)) (fun h => ha (.inr h))) fun a h =>
        .inr (by rcases h with h | h <;> omega)

end Rv64mc.ProofF.Layout.SpecExtend
