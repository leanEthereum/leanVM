/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.FReserve

  **A `do_reserve_and_handle` call inside a frame** (`reserve_call`): a vector's header in the scratch slots
  `[o, o + 16)`, its buffer a `BufW sz El` owning its old block, grown to `rsvCap`'s capacity through
  `GrowSpecT.contractTH` and `Frame.base_callO` (the old block swapped for the new in `BaseG` at the bound raised by
  `rsvC`), the elements moved by the byte copy (`Copied`), the callee's `GrowStop` to the part's `Stops`.

  ## Main results

  * in `FReserve`: `bufH_old`, `growLive_perm'`, `copied_at`, `rsv_eq`, `reserve_call`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.FCH
import Rv64mcFaithful.ProofF.Shared.Lemmas.Bytes

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (sl)
open Rv64mc.ProofF.Layout.Frame (KpO)
open Rv64mc.ProofF.Layout (InBlocks)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK)

namespace FReserve

/-- **A buffer as `BufH` names it** is the block `oldBlocks` of its capacity and pointer. -/
theorem bufH_old {ptr : Word} {sz cap : Nat} {buf : List Hole} (h : BufH ptr (sz * cap) buf) (hsz : 0 < sz) :
    buf = oldBlocks cap ptr.toNat sz := by
  unfold oldBlocks
  rcases h with ⟨h0, rfl⟩ | ⟨h0, b, rfl, hb1, hb2⟩
  · have : cap = 0 := by rcases Nat.mul_eq_zero.1 h0 with h | h <;> omega
    simp [this]
  · have : cap ≠ 0 := by rintro rfl; simp at h0
    simp only [this, ite_false]
    cases b
    simp_all

/-- **A grow's live set** is the new buffer and the entry's without the old one. -/
theorem growLive_perm' {live : List Hole} {cap ptr sz q nc : Nat}
    (hold : ∀ b ∈ oldBlocks cap ptr sz, b ∈ live) (hnb : (⟨q, alignSize (sz * nc)⟩ : Hole) ∉ live) :
    (growLive live cap ptr sz q nc).Perm ([⟨q, alignSize (sz * nc)⟩] ++ live.diff (oldBlocks cap ptr sz)) := by
  by_cases hc : cap = 0
  · simp [growLive, oldBlocks, hc]
  · have hb := hold ⟨ptr, alignSize (sz * cap)⟩ (by simp [oldBlocks, hc])
    have hne : (⟨q, alignSize (sz * nc)⟩ : Hole) ≠ ⟨ptr, alignSize (sz * cap)⟩ := fun e => hnb (e ▸ hb)
    simp only [growLive, oldBlocks, hc, ite_false, List.singleton_append, List.diff_cons, List.diff_nil]
    rw [List.erase_cons_tail (by simpa using hne)]

/-- **An aligned word inside a byte copy** is the source's. -/
theorem copied_at {M M' : MachineState} {ptr q : Word} {n : Nat} (hc : Copied M M' ptr.toNat q.toNat n)
    (hp8 : ptr.toNat % 8 = 0) (hq8 : q.toNat % 8 = 0) (hpn : ptr.toNat + n < 2 ^ 64) (hqn : q.toNat + n < 2 ^ 64)
    {j : Nat} (hj8 : j % 8 = 0) (hj : j + 8 ≤ n) :
    M'.getMem (q + BitVec.ofNat 64 j) = M.getMem (ptr + BitVec.ofNat 64 j) := by
  have hb : ∀ k, k < n → M'.getByte (q + BitVec.ofNat 64 k) = M.getByte (ptr + BitVec.ofNat 64 k) :=
    fun k hk => by
      have e : ∀ w : Word, w.toNat + k < 2 ^ 64 → w + BitVec.ofNat 64 k = BitVec.ofNat 64 (w.toNat + k) :=
        fun w _ => by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [e q (by omega), e ptr (by omega)]
      exact hc k hk
  exact word_of_bytes hq8 hp8 hqn hpn hj8 hj hb

/-- `rsvCap` and `rsvC` where the room is short. -/
theorem rsv_eq {sz c l n : Nat} (h : ¬ n ≤ c - l) :
    rsvCap c l n = max (max (2 * c) (l + n)) 4 ∧ rsvC sz c l n = alignSize (sz * rsvCap c l n) := by
  unfold rsvCap rsvC; simp only [h, ite_false, and_self]

/-- **A `do_reserve_and_handle` call** (`DoReserveSpecT`) of the vector whose header is at the scratch slot `sp + o`
(capacity `cap`, pointer `ptr`), its buffer `BufW sz El` holding `xs` and owning `bs` (its old block `oldBlocks`, owned
by the call, and its elements' blocks in `Bo`), for `n` more elements where the room is short: at
`D + rsvC sz cap xs.length n`, the old block swapped for the new `⟨q, alignSize (sz * rsvCap ..)⟩`, the header holding
`rsvCap`'s capacity and `q`, the elements moved with their blocks `E` (`bs` but the old block); the callee's
stop is the part's at the same bound. -/
theorem reserve_call {Λ : Frame.Lay} {V : Frame.Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg}
    (hC : Frame.Ctx Λ V need fd) {f nC : Nat} (hCC : DoReserveSpecT V.env V.p f nC) (hn : Λ.fs + nC ≤ need)
    {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop}
    (hEl : ∀ M M' p p' x eb, El M p x eb → WK M M' p p' sz → (∀ y, InBlocks eb y → M'.getMem y = M.getMem y) →
      El M' p' x eb)
    (hsz : 0 < sz) (hsz8 : sz % 8 = 0) {cap n : Nat} {ptr : Word} {xs : List α} {bs : List Hole}
    (hroom : ¬ n ≤ cap - xs.length) (hn64 : n < 2 ^ 64) (hsz64 : sz < 2 ^ 64) {D : Nat}
    (hS : Frame.Stops V (D + rsvC sz cap xs.length n)) {Bo : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole}
    (hB : Frame.BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D (Bo ++ oldBlocks cap ptr.toNat sz) r M g lv)
    (hV : BufW sz El M ptr cap xs bs) (hbs : ∀ b ∈ bs, b ∈ Bo ∨ b ∈ oldBlocks cap ptr.toNat sz) (hnd : bs.Nodup)
    {pc : Nat} {rv : Word} {tgt : Target Reg} (hi : fd.body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some f) {o : Nat} (ho1 : Λ.lo ≤ o) (ho2 : o + 16 ≤ Λ.hi) (ho8 : o % 8 = 0)
    (hcap : M.getMem (sl V.sp o) = BitVec.ofNat 64 cap) (hptr : M.getMem (sl V.sp (o + 8)) = ptr)
    (h10 : r .x10 = sl V.sp o) (h11 : r .x11 = BitVec.ofNat 64 xs.length) (h12 : r .x12 = BitVec.ofNat 64 n)
    (h13 : r .x13 = BitVec.ofNat 64 sz)
    (hk : ∀ r' M' g' lv' (q : Word), Frame.BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ (D + rsvC sz cap xs.length n)
      (Bo ++ [⟨q.toNat, alignSize (sz * rsvCap cap xs.length n)⟩]) r' M' g' lv' →
      M'.getMem (sl V.sp o) = BitVec.ofNat 64 (rsvCap cap xs.length n) → M'.getMem (sl V.sp (o + 8)) = q →
      (∃ E : List Hole, (∀ b ∈ E, b ∈ Bo) ∧ bs = oldBlocks cap ptr.toNat sz ++ E ∧
        BufW sz El M' q (rsvCap cap xs.length n) xs (⟨q.toNat, alignSize (sz * rsvCap cap xs.length n)⟩ :: E)) →
      AbiRegs V.sp r r' → KpO Λ V Bo o 16 M M' → Frame.At V (pc + 1) r' M') :
    Frame.At V pc r M := by
  have hfr := hC.fr
  have hal := hC.al
  have h16 := hC.fs16
  have hh := hC.hifs
  have h2 := hB.hsp
  obtain ⟨erc, erC⟩ := FReserve.rsv_eq (sz := sz) hroom
  obtain ⟨buf, ebs, hle, hc64, hpn, hbuf, hlen, hE, rfl⟩ := hV
  have hbo := bufH_old hbuf hsz
  subst hbo
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = sl V.sp o := (Concat.upd_ne (by decide)).trans h10
  have u11 : (updReg r .x1 rv .x11).toNat = xs.length := by
    rw [Concat.upd_ne (by decide), h11, BitVec.toNat_ofNat]; omega
  have u12 : (updReg r .x1 rv .x12).toNat = n := by rw [Concat.upd_ne (by decide), h12, BitVec.toNat_ofNat]; omega
  have u13 : (updReg r .x1 rv .x13).toNat = sz := by rw [Concat.upd_ne (by decide), h13, BitVec.toNat_ofNat]; omega
  have e10 := Frame.sl_toNat hC (o := o) (by omega)
  have e18 := Frame.sl_toNat hC (o := o + 8) (by omega)
  have es : ∀ j, j < Λ.fs → BitVec.ofNat 64 (V.sp.toNat + j) = sl V.sp j := fun j hj =>
    BitVec.eq_of_toNat_eq (by rw [Frame.sl_toNat hC hj, BitVec.toNat_ofNat]; omega)
  have hcapE : hdrCap (updReg r .x1 rv) M = cap := by
    unfold hdrCap memNat; rw [u10, e10, es o (by omega), hcap, BitVec.toNat_ofNat]; omega
  have hptrE : hdrPtr (updReg r .x1 rv) M = ptr.toNat := by
    unfold hdrPtr memNat; rw [u10, e10, show V.sp.toNat + o + 8 = V.sp.toNat + (o + 8) by omega,
      es (o + 8) (by omega), hptr]
  have hown : ∀ b ∈ oldBlocks cap ptr.toNat sz, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ (List.mem_append_right _ hb))
  have hOut : ∀ a, (fun (regs : Reg → Word) (_ : MachineState) (a : Word) => a = regs .x10 ∨ a = regs .x10 + 8)
      (updReg r .x1 rv) M a → V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + 16 := fun a ha => by
    rcases ha with rfl | rfl
    · rw [u10, e10]; omega
    · rw [u10, show (8 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), e10]; omega
  have hpk : alignSize ((updReg r .x1 rv .x13).toNat * max (max (2 * hdrCap (updReg r .x1 rv) M)
      ((updReg r .x1 rv .x11).toNat + (updReg r .x1 rv .x12).toNat)) 4) = rsvC sz cap xs.length n := by
    rw [u13, hcapE, u11, u12, erC, erc]
  unfold Frame.At
  refine ContractTH.call (GrowSpecT.contractTH hCC hC.hae) (live := lv) (own := oldBlocks cap ptr.toNat sz)
    (τ := V.τ + D) hC.hp hi hc (by rw [h2]; omega) hB.static (by rw [h2]; omega)
    (by rw [h2]; exact hC.winSp hB.code) hB.heap.1 hown hB.heap.2.2.2
    ⟨⟨by decide, by beta_reduce; rw [u13]; exact hsz, ?_, ?_⟩, ?_⟩
    ?_ ?_
  · beta_reduce; rw [u2, u10, e10, hcapE, hptrE, u13]
    exact ⟨by omega, .inl ⟨by omega, by omega⟩⟩
  · beta_reduce; rw [hcapE, hptrE, u13]; exact hown
  · beta_reduce; rw [hcapE, hptrE, u13]; exact fun b hb => hb
  · intro fr st r' m' ⟨h10', hr⟩
    refine hS fr st r' m' ⟨h10', fun hroom' => hr ?_⟩
    rw [hpk]; unfold Room at *; omega
  · intro r' m' g' live' hA' hrel ⟨⟨hlive, hfresh⟩, hcm, hcp⟩ habi hfr' hst' hcode'
    beta_reduce at hlive hfresh hcp hcm hrel
    have hq : (m'.getMem (sl V.sp (o + 8))).toNat = memNat m' ((updReg r .x1 rv .x10).toNat + 8) := by
      unfold memNat; rw [u10, e10, show V.sp.toNat + o + 8 = V.sp.toNat + (o + 8) by omega, es (o + 8) (by omega)]
    generalize hqd : m'.getMem (sl V.sp (o + 8)) = q at hq
    rw [← hq] at hlive hfresh hcp
    rw [u13, hcapE, u11, u12, ← erc] at hlive hfresh
    rw [hpk] at hrel
    rw [hptrE] at hlive
    rw [hcapE, hptrE, u13] at hcp
    rw [hcapE, u11, u12, ← erc] at hcm
    unfold memNat at hcm
    rw [u10, e10, es o (by omega)] at hcm
    rw [h2] at habi
    have habi' := Concat.abiRegs_upd habi
    have hperm := growLive_perm' hown hfresh
    rw [← hlive] at hperm
    have hnbl : (⟨q.toNat, alignSize (sz * rsvCap cap xs.length n)⟩ : Hole) ∈ live' :=
      hperm.symm.subset (List.mem_append_left _ (List.mem_singleton_self _))
    have hbd := Frame.blk_bd hC hA' hnbl
    simp only at hbd
    have hal' := le_alignSize (sz * rsvCap cap xs.length n)
    have hc4 : 4 ≤ rsvCap cap xs.length n := by rw [erc]; omega
    have hc2 : 2 * cap ≤ rsvCap cap xs.length n := by rw [erc]; omega
    have hcl : xs.length + n ≤ rsvCap cap xs.length n := by rw [erc]; omega
    have hsc : sz * cap ≤ sz * rsvCap cap xs.length n := Nat.mul_le_mul_left sz (by omega)
    have hs1 : rsvCap cap xs.length n ≤ sz * rsvCap cap xs.length n := Nat.le_mul_of_pos_left _ hsz
    obtain ⟨hB', hK⟩ := Frame.base_callO hC hB u2 hOut ho1 ho2 hA' hrel (bufs := [⟨q.toNat, _⟩]) hperm
      (fun b hb => .inl (by rw [List.mem_singleton.1 hb]; exact hfresh)) hfr' hst' hcode' habi.1
      (hC.kr r r' habi' hB.kr)
    have hEB : ∀ c ∈ ebs.flatten, c ∈ Bo := fun c hc =>
      (hbs c (List.mem_append_right _ hc)).resolve_right fun ho =>
        (List.nodup_append.1 hnd).2.2 c ho c hc rfl
    refine hk r' m' g' live' q hB' (BitVec.eq_of_toNat_eq ?_) hqd ⟨ebs.flatten, hEB, rfl, ⟨_, ebs, by omega, by omega,
      by omega, .inr ⟨by omega, _, rfl, rfl, rfl⟩, hlen, fun k hk1 hk2 => hEl _ _ _ _ _ _ (hE k hk1 hk2) ?_ ?_, rfl⟩⟩
      habi' hK
    · rw [hcm, BitVec.toNat_ofNat]; omega
    · have hk3 : k + 1 ≤ cap := by omega
      have hm := Nat.mul_le_mul_left sz hk3
      rw [Nat.mul_succ] at hm
      have hb0 : (⟨ptr.toNat, alignSize (sz * cap)⟩ : Hole) ∈ lv :=
        hown _ (by simp [oldBlocks, show cap ≠ 0 by omega])
      have hpd := Frame.blk_bd hC hB.heap.1 hb0
      simp only at hpd
      intro o' ho' ho8'
      have h8 : (sz * k + o') % 8 = 0 := by rw [Nat.add_mod, Nat.mul_mod, hsz8]; simp [ho8']
      have : o' + 8 ≤ sz := by omega
      rw [addK_addK, addK_addK]
      exact copied_at hcp hpd.2.2.2 hbd.2.2.2 (by omega) (by omega) h8 (by omega)
    · intro y ⟨c, hc, hm⟩
      exact hK.2 c (hEB c (List.mem_flatten.2 ⟨_, List.getElem_mem hk2, hc⟩)) y hm

end FReserve

end Rv64mc.ProofF.Layout.BuildLayout
