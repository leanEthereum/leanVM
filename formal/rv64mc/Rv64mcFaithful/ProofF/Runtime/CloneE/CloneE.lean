import Rv64mcFaithful.ProofF.Runtime.CloneE.Defs
import Rv64mcFaithful.ProofF.Runtime.VecPost
import Rv64mc.GenF.Tmpl.Alloc.Vec.VecE.AsClone.Clone

namespace Rv64mc.ProofF.Runtime.CloneE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (ESliceH EListAtH)
open Rv64mc.ProofF.Bus.Shifted (mem0 mem0_frame mem0_read)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocAt_setMem)
open Rv64mc.GenF.Alloc.Vec.VecE.AsClone.Clone (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM : Nat}

set_option rv_sym.heap true in
theorem run (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hae : env.alloc = AllocEnv.image) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hC : MemcpyGH env p L.memcpy.idx needM) (hH : HaltH env p L.halt.idx) (g : LHeap) (live : List Hole)
    (τ : Nat) (xs : List LeanVM.Parameters.E) :
    HoldsTH env p i (80 + needM)
      (fun regs m => ESliceH env (regs .x2) (regs .x11) (regs .x12) xs m ∧
        OffFree env live (regs .x11) (eB * xs.length) ∧ SretOk env live regs ∧
        (xs = [] ∨ Apart (regs .x10) vecB (regs .x11) (eB * xs.length)) ∧ eB * xs.length ≤ 2 ^ 63 - 1 ∧
        AllocAtS env m g live ∧ g.list.hi ≤ τ)
      (fun regs _ _ m' => HeapPost env.alloc live [] τ (alignSize (eB * (regs .x12).toNat))
        (fun live' => ∃ b : Hole, live'.Perm (b :: live) ∧ b ∉ live ∧
          b.size = alignSize (eB * xs.length) ∧
          m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = BitVec.ofNat 64 b.addr ∧
          m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 xs.length ∧
          EVecAtH m' (regs .x10) (xs.map Model.limbs) (if xs = [] then [] else [b])) m')
      (HeapW env live [] fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + vecB)
      (fun regs m r' m' => HeapStop env.alloc τ (alignSize (eB * (regs .x12).toNat)) regs m r' m') := by
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have hs := hF.site hae (g := g) (lv := live) (τ := g.list.hi) le_rfl eA
  rv_autoTH hp with [hL] using [hs, hC, hH]
  all_goals obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hpre_18.winFacts
  all_goals clear hpre_17
  all_goals have hgk : GhostOk env.alloc g live := hpre_15.get.1
  all_goals have hly := env.layout
  all_goals have hn64 : xs.length < 2 ^ 64 := by simp only [eB, GenF.Layouts.E.byteSize] at hpre_14; omega
  all_goals have hx : (regs .x12).toNat = xs.length := by rw [hpre_5, BitVec.toNat_ofNat]; omega
  all_goals have hsh : (BitVec.ofNat 64 xs.length <<< 4).toNat = 16 * xs.length := (by
    rw [shl4_eq, BitVec.toNat_ofNat]; simp only [eB, GenF.Layouts.E.byteSize] at hpre_14; omega)
  all_goals have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_neg rfl (by omega)
  all_goals have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_neg rfl (by omega)
  all_goals have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_neg rfl (by omega)
  all_goals have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := toNat_neg rfl (by omega)
  all_goals have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := toNat_neg rfl (by omega)
  all_goals have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := toNat_neg rfl (by omega)
  all_goals have e56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 := toNat_neg rfl (by omega)
  all_goals have e64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := toNat_neg rfl (by omega)
  all_goals have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  all_goals have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  -- the allocator through the six saves
  · exact ⟨allocAt_keep hpre_15.get (mem0_frame (env := env) (by omega)) fun a ha => ⟨by omega, by omega⟩⟩
  -- the request's size
  · rw [hsh]; simp only [eB, GenF.Layouts.E.byteSize] at hpre_14; show 16 * _ + 8 ≤ _; omega
  -- `Err`: no room
  · rw [hsh, show (8#64).toNat = 8 from rfl] at hret1_16
    rw [hx]
    exact galloc_none_not_room hgk hpre_16 ⟨1, rfl⟩ (AffErr.of_eq hret1_16 (w := top + 18446744073709551552#64)
      (by omega) hc)
  all_goals rw [hsh, show (8#64).toNat = 8 from rfl] at hret1_16
  all_goals obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := top + 18446744073709551552#64) (by omega) hc
  all_goals have hq := hN.ptr (top + 18446744073709551544#64) rfl
  all_goals have hAN := hN.done (top + 18446744073709551560#64) (by omega)
  all_goals have hql := hAN.lo
  all_goals have hqh := hAN.hi
  all_goals have hq8 := hAN.al8
  all_goals have hal := le_alignSize (16 * xs.length)
  all_goals obtain ⟨hs8, hwhere⟩ := Runtime.sret_where ⟨hpre_10, hpre_11, hpre_12⟩ hpre_2
  all_goals have hlvb : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top := fun b hb => (by
    have hk := hgk.2.2.1.block b hb
    have := hgk.1
    have := hgk.2.1
    exact ⟨by omega, by omega⟩)
  all_goals have hdj : ∀ b ∈ live, q + alignSize (16 * xs.length) ≤ b.addr ∨ b.stop ≤ q := fun b hb => (by
    have := disj_head hAN.mem.1.2.2.1 hb
    simpa only [Disj, Hole.stop] using this)
  -- the source, when nonempty: off the new block
  all_goals have hsrc : xs ≠ [] → (regs .x11).toNat + 16 * xs.length ≤ q ∨
      q + alignSize (16 * xs.length) ≤ (regs .x11).toNat := fun hne => (by
    have hpos := List.length_pos_iff.2 hne
    rcases hpre_9 with h | ⟨h1, -⟩ | ⟨b, hb, h1, h2⟩
    · simp only [eB, GenF.Layouts.E.byteSize] at h; omega
    · simp only [eB, GenF.Layouts.E.byteSize] at h1; omega
    · have := hdj b hb
      simp only [eB, GenF.Layouts.E.byteSize, Hole.stop] at *; omega)
  -- `memcpy`'s source readable
  · rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
    · left; rw [hsh, h0]
    · right
      have hne : xs ≠ [] := List.ne_nil_of_length_pos hpos
      obtain ⟨h8, hw, hloc⟩ := hpre_8.resolve_left hne
      rw [hsh]
      have ea : (regs .x11).toNat / 8 * 8 = (regs .x11).toNat := by omega
      have eb : ((regs .x11).toNat + 16 * xs.length + 7) / 8 * 8 = (regs .x11).toNat + 16 * xs.length := by omega
      rw [ea, eb, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.add_sub_cancel_left]
      refine ⟨hw, ?_⟩
      rw [e80]; rw [hpre_2] at hloc
      exact hloc.imp_right fun h => Nat.le_trans (Nat.sub_le _ _) h
  -- `memcpy`'s destination: the new block
  · rw [hq, hsh]; exact .inr (.inr (dst_ok hq8 hql (le_trans (Nat.add_le_add_left hal q) hqh)))
  -- the two ranges apart
  · rw [hq, hsh]
    rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
    · omega
    · have := hsrc (List.ne_nil_of_length_pos hpos); omega
  all_goals have hst : env.stackLimit.toNat + 80 ≤ top.toNat := le_trans (by omega) hpre_3
  all_goals have ht48 : 48 ≤ top.toNat := le_trans (by omega) hst
  all_goals obtain ⟨hsT, hs24⟩ := sret_loc hgk hwhere
  all_goals have hqt : q + 16 * xs.length ≤ env.alloc.top := le_trans (Nat.add_le_add_left hal q) hqh
  all_goals have hsv := saves_keep hst eA hs24 hsT hqt hq hq8 hsh hret1_14 hret3_14 (BitVec.ofNat 64 xs.length)
  -- `ra` and the saved registers
  · rw [Tactic.rf_get_x1, hsv _ (save_rng e8 (by decide) (by decide) ht48).1 (save_rng e8 (by decide) (by decide)
      ht48).2]
    exact (mem0_read ht48).1
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [Tactic.rf_get_x8, hsv _ (save_rng e16 (by decide) (by decide) ht48).1
        (save_rng e16 (by decide) (by decide) ht48).2]
      exact (mem0_read ht48).2.1
    · rw [Tactic.rf_get_x9, hsv _ (save_rng e24 (by decide) (by decide) ht48).1
        (save_rng e24 (by decide) (by decide) ht48).2]
      exact (mem0_read ht48).2.2.1
    · rw [Tactic.rf_get_x18, hsv _ (save_rng e32 (by decide) (by decide) ht48).1
        (save_rng e32 (by decide) (by decide) ht48).2]
      exact (mem0_read ht48).2.2.2.1
    · rw [Tactic.rf_get_x19, hsv _ (save_rng e40 (by decide) (by decide) ht48).1
        (save_rng e40 (by decide) (by decide) ht48).2]
      exact (mem0_read ht48).2.2.2.2.1
    · rw [Tactic.rf_get_x20, hsv _ (save_rng e48 (by decide) (by decide) ht48).1
        (save_rng e48 (by decide) (by decide) ht48).2]
      exact (mem0_read ht48).2.2.2.2.2
  -- the frame
  · exact frame hpre_2 rfl hst eA hs24 hq hq8 hsh
      (fun y h1 h2 => hAN.stepW ⟨h1, lt_of_lt_of_le h2 (Nat.add_le_add_left hal q)⟩) hret1_14 hret3_14 _
  -- the post
  · rw [hx]
    exact post hAN hpre_16 hst hq hsh hs24 (hwhere.imp_left And.left) hret3_14 hret3_16 fun hne =>
      src_keep hpre_2 hst eA hs24 hret1_14 hgk hne ⟨hpre_5, ⟨hpre_6, hpre_7⟩, hpre_8⟩ hpre_9 hpre_13

/-- **`<Vec<E> as Clone>::clone` meets `CloneEC`**, with its 80 bytes of frame above `memcpy`'s `needM`. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hae : env.alloc = AllocEnv.image) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hC : MemcpyGH env p L.memcpy.idx needM) (hH : HaltH env p L.halt.idx) {need : Nat} (hn : 80 + needM ≤ need) :
    CloneEC env p i need := by
  intro xs live own τ
  refine HoldsTH.of_forall (fun x => (run hp hL hD hae hF hC hH x live τ xs).mono_need hn)
    fun _ _ _ _ ⟨hpre, g, hat, hown, hτ⟩ => ?_
  obtain ⟨rfl, hE, ho, hs, hap, hb⟩ := hpre
  exact ⟨g, ⟨hE, ho, hs, hap, hb, ⟨hat⟩, hτ⟩, fun _ _ h => h, fun _ h => h, fun _ _ h => h⟩

end Rv64mc.ProofF.Runtime.CloneE

/-- info: 'Rv64mc.ProofF.Runtime.CloneE.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Runtime.CloneE.total
