/-
  Rv64mc.Proof.Layout.BuildLayoutT.OuterHeap

  What `build_layout`'s outer loop keeps of its three vectors of `BusBlock`s (`V3`) across a call that writes one of
  them, the target `t` (`extend_trusted` on `push` or `pull`, `reserve` on `count`): its header and its buffer at
  entry, every other word below `NEXT` kept, its buffer after the call the entry's or allocated by the call (`Step`).
  `VI.oth`: another vector, its header kept; `VI.tgt`: the target, from its old blocks' coordinate words copied to
  the buffer after the call (`KW3`) and its new blocks; `Step.v3`: the three and their buffers apart.

  ## Main definitions

  * `KW3`, `Step`

  ## Main results

  * `VI.hdr_in`, `VI.oth`, `VI.tgt`, `Disj.symm`, `Disj.not_inB`, `Step.inB`, `Step.off_t`, `Step.v3`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.Inv

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT)
open Rv64mc.Proof.Layout.ExtendTrustedT (InFoot bufHi VecFormT.foot_lt VecFormT.move')
open Rv64mc.Proof.Layout.PairT (KeptOrFresh)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)

variable {env : Env}

/-- **The first `n` blocks' coordinate words** (their first three words) at `P'` in `m'` those at the buffer of
    the vector at `t` in `m`. -/
def KW3 (m : MachineState) (t P' : Word) (m' : MachineState) (n : Nat) : Prop :=
  ∀ i, i < n →
    m'.getMem (P' + BitVec.ofNat 64 (48 * i)) = m.getMem (vecPtr m t + BitVec.ofNat 64 (48 * i)) ∧
    m'.getMem (P' + BitVec.ofNat 64 (48 * i) + 8#64) = m.getMem (vecPtr m t + BitVec.ofNat 64 (48 * i) + 8#64) ∧
    m'.getMem (P' + BitVec.ofNat 64 (48 * i) + 16#64) = m.getMem (vecPtr m t + BitVec.ofNat 64 (48 * i) + 16#64)

variable {N : Nat} {m m' : MachineState} {P Q C : Word}

/-- A block's 24 coordinate bytes inside the vector's buffer, below `NEXT`. -/
theorem VI.hdr_in {t : Word} {n j : Nat} (hv : VI env N m P Q C t n) (hj : j < n) (b : Word)
    (h1 : (vecPtr m t + BitVec.ofNat 64 (48 * j)).toNat ≤ b.toNat)
    (h2 : b.toNat < (vecPtr m t + BitVec.ofNat 64 (48 * j)).toNat + 24) :
    InB m t b ∧ b.toNat < (env.next m).toNat := by
  obtain ⟨e, hlt, hnx⟩ := VI.blk_lt hv hj
  unfold InB; omega

/-- **Another vector across the call**: its header kept, every word below `NEXT` off the target's buffer kept, its
    blocks' footprints still off the three buffers. -/
theorem VI.oth {o t : Word} {n : Nat} (hv : VI env N m P Q C o n)
    (hn : (env.next m).toNat ≤ (env.next m').toNat)
    (h0 : m'.getMem o = m.getMem o) (h8 : m'.getMem (o + 8#64) = m.getMem (o + 8#64))
    (h16 : m'.getMem (o + 16#64) = m.getMem (o + 16#64))
    (hag : ∀ x : Word, x.toNat < (env.next m).toNat → ¬ InB m t x → m'.getMem x = m.getMem x)
    (ht : ∀ x, Off3 m P Q C x → ¬ InB m t x) (hd : ∀ x, InB m o x → ¬ InB m t x)
    (hoff : ∀ x : Word, x.toNat < (env.next m).toNat → Off3 m P Q C x → Off3 m' P Q C x) :
    VI env N m' P Q C o n := by
  have hv0 := hv
  obtain ⟨hV, hnc, hb, hB⟩ := hv
  have ec : vecCap m' o = vecCap m o := by rw [vecCap_eq, vecCap_eq, h0]
  have ep : vecPtr m' o = vecPtr m o := by rw [vecPtr_eq, vecPtr_eq, h8]
  refine ⟨CloneFormsT.vecT_copy hV hV.1 hV.2.1.2.1 hn h0 h8 h16, by rw [ec]; exact hnc, by rw [ec, ep]; exact hb,
    fun j hj => ?_⟩
  obtain ⟨hf, ho⟩ := hB j hj
  rw [ep]
  have hfk : ∀ x, InFoot m (vecPtr m o + BitVec.ofNat 64 (48 * j)) x → m'.getMem x = m.getMem x :=
    fun x hx => hag x (VecFormT.foot_lt hf hx) (ht x (ho x hx))
  obtain ⟨hf', hsub⟩ := ExtendTrustedT.VecFormT.keep' hf hn (fun b h1 h2 => by
    obtain ⟨hi, hl⟩ := hv0.hdr_in hj b h1 h2
    exact hag b hl (hd b hi)) hfk
  exact ⟨hf', fun b hb' => hoff b (VecFormT.foot_lt hf (hsub b hb')) (ho b (hsub b hb'))⟩

/-- **The target across the call**: its old blocks moved (`KW3`), its new blocks given. -/
theorem VI.tgt {t : Word} {n n' : Nat} (hv : VI env N m P Q C t n)
    (hV' : VecT env m' t 48) (hn' : n' ≤ (vecCap m' t).toNat)
    (hb' : ((vecCap m' t).toNat = 0 ∧ (vecPtr m' t).toNat ≤ 8) ∨ N ≤ (vecPtr m' t).toNat)
    (hn : (env.next m).toNat ≤ (env.next m').toNat) (hE : (env.next m').toNat ≤ env.heapEnd.toNat)
    (hK : KW3 m t (vecPtr m' t) m' n)
    (hag : ∀ x : Word, x.toNat < (env.next m).toNat → ¬ InB m t x → m'.getMem x = m.getMem x)
    (ht : ∀ x, Off3 m P Q C x → ¬ InB m t x)
    (hoff : ∀ x : Word, x.toNat < (env.next m).toNat → Off3 m P Q C x → Off3 m' P Q C x)
    (hnew : ∀ j, n ≤ j → j < n' → VecFormT env m' (vecPtr m' t + BitVec.ofNat 64 (48 * j)) ∧
      ∀ b, InFoot m' (vecPtr m' t + BitVec.ofNat 64 (48 * j)) b → Off3 m' P Q C b) :
    VI env N m' P Q C t n' := by
  refine ⟨hV', hn', hb', fun j hj => ?_⟩
  by_cases hjn : j < n
  · obtain ⟨hf, ho⟩ := hv.2.2.2 j hjn
    obtain ⟨k0, k8, k16⟩ := hK j hjn
    have hlay := env.layout
    rcases PairFormT.vecT_bufCap hV' with h0 | ⟨g1, g2, g3⟩
    · omega
    · unfold Env.Live at g2
      have e : (vecPtr m' t + BitVec.ofNat 64 (48 * j)).toNat = (vecPtr m' t).toNat + 48 * j :=
        toNat_add_ofNat (by have := env.heapEnd.isLt; omega)
      obtain ⟨hf', hsub⟩ := VecFormT.move' hf hn (.inl ⟨by omega, by omega⟩) (by omega) k0 k8 k16
        fun x hx => hag x (VecFormT.foot_lt hf hx) (ht x (ho x hx))
      exact ⟨hf', fun b hb => hoff b (VecFormT.foot_lt hf (hsub b hb)) (ho b (hsub b hb))⟩
  · exact hnew j (by omega) hj


theorem Disj.symm {M : MachineState} {a b : Word} (h : Disj M a b) : Disj M b a := by
  unfold Disj at *; omega

/-- A word in one buffer is off another apart from it. -/
theorem Disj.not_inB {M : MachineState} {a b x : Word} (h : Disj M a b) (hx : InB M a x) : ¬ InB M b x := by
  unfold Disj InB bufHi at *; omega

/-- **What a call writing the vector `t` keeps**: `NEXT` no lower and within the heap, `N` at most `NEXT` at entry,
    every word below `NEXT` off `t`'s buffer kept, `t`'s buffer the entry's or allocated since, the other two
    vectors' headers `o1`, `o2` kept. -/
structure Step (env : Env) (N : Nat) (M m' : MachineState) (t o1 o2 : Word) : Prop where
  nx : (env.next M).toNat ≤ (env.next m').toNat
  he : (env.next m').toNat ≤ env.heapEnd.toNat
  nb : N ≤ (env.next M).toNat
  ag : ∀ x : Word, x.toNat < (env.next M).toNat → ¬ InB M t x → m'.getMem x = M.getMem x
  kf : KeptOrFresh env M m' t
  o1 : m'.getMem o1 = M.getMem o1 ∧ m'.getMem (o1 + 8#64) = M.getMem (o1 + 8#64) ∧
    m'.getMem (o1 + 16#64) = M.getMem (o1 + 16#64)
  o2 : m'.getMem o2 = M.getMem o2 ∧ m'.getMem (o2 + 8#64) = M.getMem (o2 + 8#64) ∧
    m'.getMem (o2 + 16#64) = M.getMem (o2 + 16#64)

/-- `InB` of a vector whose header the call kept. -/
theorem Step.inB {M : MachineState} {t o1 o2 : Word} (_h : Step env N M m' t o1 o2) {o : Word}
    (ho : m'.getMem o = M.getMem o ∧ m'.getMem (o + 8#64) = M.getMem (o + 8#64) ∧
      m'.getMem (o + 16#64) = M.getMem (o + 16#64)) (x : Word) : InB m' o x ↔ InB M o x :=
  InB.congr (by rw [vecCap_eq, vecCap_eq, ho.1]) (by rw [vecPtr_eq, vecPtr_eq, ho.2.1])

/-- Below `NEXT` at entry, off `t`'s buffer then, off it after. -/
theorem Step.off_t {M : MachineState} {t o1 o2 : Word} (h : Step env N M m' t o1 o2) {x : Word}
    (hx : x.toNat < (env.next M).toNat) (hb : ¬ InB M t x) : ¬ InB m' t x := by
  rcases h.kf with ⟨e1, e2⟩ | e
  · rwa [InB.congr e2 e1]
  · unfold InB; omega

/-- **The three vectors after a call writing `t`**, given as a permutation `t`, `o1`, `o2` of `P`, `Q`, `C`. -/
theorem Step.v3 {M : MachineState} {t o1 o2 : Word} {n n' n1 n2 : Nat} (h : Step env N M m' t o1 o2)
    (hperm : ∀ (X : MachineState) x, Off3 X P Q C x ↔ (¬ InB X t x ∧ ¬ InB X o1 x ∧ ¬ InB X o2 x))
    (vt : VI env N M P Q C t n) (v1 : VI env N M P Q C o1 n1) (v2 : VI env N M P Q C o2 n2)
    (d1 : Disj M t o1) (d2 : Disj M t o2) (d12 : Disj M o1 o2)
    (hV' : VecT env m' t 48) (hn' : n' ≤ (vecCap m' t).toNat) (hK : KW3 M t (vecPtr m' t) m' n)
    (hnew : ∀ j, n ≤ j → j < n' → VecFormT env m' (vecPtr m' t + BitVec.ofNat 64 (48 * j)) ∧
      ∀ b, InFoot m' (vecPtr m' t + BitVec.ofNat 64 (48 * j)) b →
        (env.next M).toNat ≤ b.toNat ∧ ¬ InB m' t b) :
    VI env N m' P Q C t n' ∧ VI env N m' P Q C o1 n1 ∧ VI env N m' P Q C o2 n2 ∧ Disj m' t o1 ∧ Disj m' t o2 ∧
      Disj m' o1 o2 := by
  have i1 := h.inB h.o1
  have i2 := h.inB h.o2
  have ht : ∀ x, Off3 M P Q C x → ¬ InB M t x := fun x hx => ((hperm M x).1 hx).1
  have hoff : ∀ x : Word, x.toNat < (env.next M).toNat → Off3 M P Q C x → Off3 m' P Q C x := fun x hx ho => by
    obtain ⟨a, b, c⟩ := (hperm M x).1 ho
    exact (hperm m' x).2 ⟨h.off_t hx a, by rwa [i1], by rwa [i2]⟩
  have b1 := v1.buf
  have b2 := v2.buf
  have hb' : ((vecCap m' t).toNat = 0 ∧ (vecPtr m' t).toNat ≤ 8) ∨ N ≤ (vecPtr m' t).toNat := by
    rcases h.kf with ⟨e1, e2⟩ | e
    · rw [e1, e2]; exact vt.2.2.1
    · exact .inr (by have := h.nb; omega)
  have c1 : vecCap m' o1 = vecCap M o1 := by rw [vecCap_eq, vecCap_eq, h.o1.1]
  have p1 : vecPtr m' o1 = vecPtr M o1 := by rw [vecPtr_eq, vecPtr_eq, h.o1.2.1]
  have c2 : vecCap m' o2 = vecCap M o2 := by rw [vecCap_eq, vecCap_eq, h.o2.1]
  have p2 : vecPtr m' o2 = vecPtr M o2 := by rw [vecPtr_eq, vecPtr_eq, h.o2.2.1]
  have dt : ∀ {o : Word}, vecCap m' o = vecCap M o → vecPtr m' o = vecPtr M o →
      ((vecCap M o).toNat = 0 ∨ bufHi M o ≤ (env.next M).toNat) → Disj M t o → Disj m' t o := by
    intro o ec ep hb hd
    unfold Disj bufHi at *
    rw [ec, ep]
    rcases h.kf with ⟨e1, e2⟩ | e
    · rw [e1, e2]; exact hd
    · omega
  have bb : ∀ {o : Word} {k : Nat}, VI env N M P Q C o k →
      (vecCap M o).toNat = 0 ∨ bufHi M o ≤ (env.next M).toNat :=
    fun hv => by rcases hv.buf with h0 | ⟨-, h2, -⟩ <;> [exact .inl h0; exact .inr h2]
  refine ⟨vt.tgt hV' hn' hb' h.nx h.he hK h.ag ht hoff fun j h1 h2 => ?_,
    v1.oth h.nx h.o1.1 h.o1.2.1 h.o1.2.2 h.ag ht (fun x hx => (d1.symm).not_inB hx) hoff,
    v2.oth h.nx h.o2.1 h.o2.2.1 h.o2.2.2 h.ag ht (fun x hx => (d2.symm).not_inB hx) hoff,
    dt c1 p1 (bb v1) d1, dt c2 p2 (bb v2) d2, ?_⟩
  · obtain ⟨hf, hb⟩ := hnew j h1 h2
    refine ⟨hf, fun b hb' => (hperm m' b).2 ⟨(hb b hb').2, ?_, ?_⟩⟩
    · rw [i1]; unfold InB; have := (hb b hb').1; rcases bb v1 with h0 | h0 <;> unfold bufHi at * <;> omega
    · rw [i2]; unfold InB; have := (hb b hb').1; rcases bb v2 with h0 | h0 <;> unfold bufHi at * <;> omega
  · unfold Disj bufHi at *; rw [c1, p1, c2, p2]; exact d12

end Rv64mc.Proof.Layout.BuildLayoutT
