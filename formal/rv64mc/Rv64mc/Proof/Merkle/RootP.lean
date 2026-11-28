/-
  Rv64mc.Proof.Merkle.RootP

  `MerklePath::root` against its contract with the leaf aligned (`Root.specAl`), over `hash_leaf`'s
  (`HashLeaf.specAl`), `hash_pair`'s (`HashPair.specS`, read as `pairM`: the two digests taken from memory, so that
  one contract serves both sides) and `memcpy`'s partial contracts. The leaf's hash is written at `sp`; the loop
  (`loop`, head at instruction 248, by strong induction on the siblings left) hashes the sibling in on the side
  the position's bit chooses into `sp + 32` and repacks those 32 bytes into four doublewords at `sp` (`repack`, the
  compiler's byte loads and shifts, `HashPairP.pk`), so that after `j` levels `sp` holds `climbTo P j`, the Model's
  fold over the first `j` siblings; the exit (`exit_ok`, instruction 262) copies it to the slot. Every byte apart
  from the stack, `NEXT` and what was allocated is kept from the entry (`KeepA`): `hash_leaf`'s allocation and keep,
  `hash_pair`'s keep and the stores into the frame.

  ## Main definitions

  * `readDigest`, `PairPre`, `PairPost`, `KeepA`, `ExitInv`, `climbTo`, `LInv`

  ## Main results

  * `pairM`, `exit_ok`, `repack`, `climbTo_succ`, `climbTo_length`, `keepA_call`, `sib_at`, `loop`, `ok`
-/

import Rv64mc.Spec.Merkle.MerkleAligned
import Rv64mc.Proof.Merkle.HashPairP
import Rv64mc.Proof.Merkle.RootT
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Merkle.RootP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash Rv64mc.Spec.Merkle
open Rv64mc.Gen.Verifier.Merkle.MerklePath.Root (Link tmpl)
open Rv64mc.Spec.Transcript (ArrayAt)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- The `32` bytes from `a`. -/
def readDigest (m : MachineState) (a : Word) : List (BitVec 8) :=
  (List.range 32).map fun k => m.getByte (a + BitVec.ofNat 64 k)

/-- `hash_pair`'s precondition with no ghosts: the slot, and both digests owned. -/
def PairPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  DigestSlot env m (regs .x2) (regs .x10) ∧
    env.Owned m (regs .x2) (regs .x11) Layouts.Digest.byteSize ∧
    env.Owned m (regs .x2) (regs .x12) Layouts.Digest.byteSize

/-- `hash_pair`'s postcondition, the digests those in memory at entry. -/
def PairPost (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  DigestPostS env (regs .x2) m (regs .x10) m'
    (Model.hashPairRust (readDigest m (regs .x11)) (readDigest m (regs .x12)))

theorem readDigest_at {m : MachineState} {a : Word} (h : a.toNat + 32 < 2 ^ 64) :
    DigestAt m a (readDigest m a) :=
  ⟨by simp [readDigest], by simp [readDigest]; omega, fun k hk => by simp [readDigest]⟩

theorem readDigest_eq {m : MachineState} {a : Word} {d : List (BitVec 8)} (h : DigestAt m a d) :
    readDigest m a = d := by
  obtain ⟨hl, hw, hb⟩ := h
  simp only [Layouts.Digest.byteSize] at hl
  apply List.ext_getElem (by simp [readDigest, hl])
  intro k h1 h2
  simp only [readDigest, List.getElem_map, List.getElem_range]
  exact hb k h2

/-- `hash_pair`'s contract with the digests read from memory, no ghosts. -/
theorem pairM {need : Nat} (h : HashPair.specS env p i need) :
    Holds env p i need (PairPre env) (PairPost env) fun regs _ => DigestOut (regs .x10) := by
  intro G n Q ret top rest regs m hpre hk
  obtain ⟨he, hs, hst, hn, ⟨hd, h1, h2⟩, hal⟩ := hpre
  have d1 : DigestAt m (regs .x11) (readDigest m (regs .x11)) := readDigest_at h1.2
  have d2 : DigestAt m (regs .x12) (readDigest m (regs .x12)) := readDigest_at h2.2
  have hP : HashPair.Pre env (readDigest m (regs .x11)) (readDigest m (regs .x12)) regs m := ⟨hd, d1, d2, h1, h2⟩
  have h3 := h (readDigest m (regs .x11)) (readDigest m (regs .x12)) G n Q ret top rest regs m
    ⟨he, hs, hst, hn, hP, hal⟩
  exact h3 fun r' m' ⟨ha, hf, hs', hq⟩ => hk r' m' ⟨ha, hf, hs', hq⟩

/-- Every byte apart from the stack below `top`, `NEXT`'s bytes and what was allocated since `m` as in `m`. -/
def KeepA (env : Env) (top : Word) (m M : MachineState) : Prop :=
  ∀ b, OffStack env top b 1 → ¬ InRange env.nextAddr 8 b →
    ¬ ((env.next m).toNat ≤ b.toNat ∧ b.toNat < (env.next M).toNat) → M.getByte b = m.getByte b

/-- The state at the copy of the digest to the slot (instruction 262): the digest `d` at the stack pointer. -/
def ExitInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (d : List (BitVec 8))
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551504#64 ∧ R .x8 = regs .x10 ∧
    env.Frame top Tactic.F m M ∧ env.Static M ∧
    M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧
    R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    BytesAt M (top + 18446744073709551504#64) d ∧ KeepA env top m M

set_option rv_sym.heap true in
/-- From the copy of the digest to the slot: `memcpy`, the return. -/
theorem exit_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needC : Nat} (hnC : 112 + needC ≤ need)
    (hcp : MemcpySpec env p L.memcpy.idx needC) {d : List (BitVec 8)} (hd : d.length = 32)
    {G : State rvIsa → Prop} {n : Nat} {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', Holds.post env (fun regs m _ m' => DigestPostA env (regs .x2) m (regs .x10) m' d)
      (fun regs _ => DigestOut (regs .x10)) ret top regs m r' m' → rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩)
    (hsp : regs .x2 = top) (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hs : DigestSlot env m top (regs .x10)) :
    ∀ R M, ExitInv env ret top regs m d R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 262, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  rv_intro hinv
  rv_sym hp with [hL, (by omega : env.stackLimit.toNat + 112 ≤ top.toNat)] using [hcp]
  refine ⟨?_, ?_, hret1_15, ?_, ?_⟩
  · rv_close
  · rv_close
  · have := hs.2
    rw [toNat_alignToDword] at this
    refine ⟨by rw [hd]; simp only [Layouts.Digest.byteSize] at this; omega, fun k hk => ?_⟩
    rw [hret1_17 k (by rw [hd] at hk; simpa using hk)]
    exact hinv_18.2 k hk
  · intro b hb ho hn ha
    rw [hsp] at ho
    have h1 := hret1_14.1
    rw [hret1_18 b hb (ho.imp_right fun h => by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    exact hinv_19 b ho hn fun h => ha ⟨h.1, by omega⟩

/-- **The digest at `sp + 32` repacked into four doublewords at `sp`** (the loop's tail, from `hash_pair`'s return
    to the four stores). -/
theorem repack {M1 : MachineState} {top : Word} {h : List (BitVec 8)}
    (hb : DigestAt M1 (top + 18446744073709551536#64) h) (ht : 112 ≤ top.toNat) (hal : top.toNat % 8 = 0) :
    BytesAt ((((M1.setMem (top + 18446744073709551504#64)
      (HashPairP.pk (M1.getByte (top + 18446744073709551536#64)) (M1.getByte (top + 18446744073709551537#64))
        (M1.getByte (top + 18446744073709551538#64)) (M1.getByte (top + 18446744073709551539#64))
        (M1.getByte (top + 18446744073709551540#64)) (M1.getByte (top + 18446744073709551541#64))
        (M1.getByte (top + 18446744073709551542#64)) (M1.getByte (top + 18446744073709551543#64)))).setMem
      (top + 18446744073709551512#64)
      (HashPairP.pk (M1.getByte (top + 18446744073709551544#64)) (M1.getByte (top + 18446744073709551545#64))
        (M1.getByte (top + 18446744073709551546#64)) (M1.getByte (top + 18446744073709551547#64))
        (M1.getByte (top + 18446744073709551548#64)) (M1.getByte (top + 18446744073709551549#64))
        (M1.getByte (top + 18446744073709551550#64)) (M1.getByte (top + 18446744073709551551#64)))).setMem
      (top + 18446744073709551520#64)
      (HashPairP.pk (M1.getByte (top + 18446744073709551552#64)) (M1.getByte (top + 18446744073709551553#64))
        (M1.getByte (top + 18446744073709551554#64)) (M1.getByte (top + 18446744073709551555#64))
        (M1.getByte (top + 18446744073709551556#64)) (M1.getByte (top + 18446744073709551557#64))
        (M1.getByte (top + 18446744073709551558#64)) (M1.getByte (top + 18446744073709551559#64)))).setMem
      (top + 18446744073709551528#64)
      (HashPairP.pk (M1.getByte (top + 18446744073709551560#64)) (M1.getByte (top + 18446744073709551561#64))
        (M1.getByte (top + 18446744073709551562#64)) (M1.getByte (top + 18446744073709551563#64))
        (M1.getByte (top + 18446744073709551564#64)) (M1.getByte (top + 18446744073709551565#64))
        (M1.getByte (top + 18446744073709551566#64)) (M1.getByte (top + 18446744073709551567#64))))
      (top + 18446744073709551504#64) h := by
  have e1 : top + 18446744073709551537#64 = top + 18446744073709551536#64 + 1#64 := by rw [BitVec.add_assoc]; rfl
  have e2 : top + 18446744073709551538#64 = top + 18446744073709551536#64 + 2#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : top + 18446744073709551539#64 = top + 18446744073709551536#64 + 3#64 := by rw [BitVec.add_assoc]; rfl
  have e4 : top + 18446744073709551540#64 = top + 18446744073709551536#64 + 4#64 := by rw [BitVec.add_assoc]; rfl
  have e5 : top + 18446744073709551541#64 = top + 18446744073709551536#64 + 5#64 := by rw [BitVec.add_assoc]; rfl
  have e6 : top + 18446744073709551542#64 = top + 18446744073709551536#64 + 6#64 := by rw [BitVec.add_assoc]; rfl
  have e7 : top + 18446744073709551543#64 = top + 18446744073709551536#64 + 7#64 := by rw [BitVec.add_assoc]; rfl
  have e8 : top + 18446744073709551544#64 = top + 18446744073709551536#64 + 8#64 := by rw [BitVec.add_assoc]; rfl
  have e9 : top + 18446744073709551545#64 = top + 18446744073709551536#64 + 9#64 := by rw [BitVec.add_assoc]; rfl
  have e10 : top + 18446744073709551546#64 = top + 18446744073709551536#64 + 10#64 := by rw [BitVec.add_assoc]; rfl
  have e11 : top + 18446744073709551547#64 = top + 18446744073709551536#64 + 11#64 := by rw [BitVec.add_assoc]; rfl
  have e12 : top + 18446744073709551548#64 = top + 18446744073709551536#64 + 12#64 := by rw [BitVec.add_assoc]; rfl
  have e13 : top + 18446744073709551549#64 = top + 18446744073709551536#64 + 13#64 := by rw [BitVec.add_assoc]; rfl
  have e14 : top + 18446744073709551550#64 = top + 18446744073709551536#64 + 14#64 := by rw [BitVec.add_assoc]; rfl
  have e15 : top + 18446744073709551551#64 = top + 18446744073709551536#64 + 15#64 := by rw [BitVec.add_assoc]; rfl
  have e16 : top + 18446744073709551552#64 = top + 18446744073709551536#64 + 16#64 := by rw [BitVec.add_assoc]; rfl
  have e17 : top + 18446744073709551553#64 = top + 18446744073709551536#64 + 17#64 := by rw [BitVec.add_assoc]; rfl
  have e18 : top + 18446744073709551554#64 = top + 18446744073709551536#64 + 18#64 := by rw [BitVec.add_assoc]; rfl
  have e19 : top + 18446744073709551555#64 = top + 18446744073709551536#64 + 19#64 := by rw [BitVec.add_assoc]; rfl
  have e20 : top + 18446744073709551556#64 = top + 18446744073709551536#64 + 20#64 := by rw [BitVec.add_assoc]; rfl
  have e21 : top + 18446744073709551557#64 = top + 18446744073709551536#64 + 21#64 := by rw [BitVec.add_assoc]; rfl
  have e22 : top + 18446744073709551558#64 = top + 18446744073709551536#64 + 22#64 := by rw [BitVec.add_assoc]; rfl
  have e23 : top + 18446744073709551559#64 = top + 18446744073709551536#64 + 23#64 := by rw [BitVec.add_assoc]; rfl
  have e24 : top + 18446744073709551560#64 = top + 18446744073709551536#64 + 24#64 := by rw [BitVec.add_assoc]; rfl
  have e25 : top + 18446744073709551561#64 = top + 18446744073709551536#64 + 25#64 := by rw [BitVec.add_assoc]; rfl
  have e26 : top + 18446744073709551562#64 = top + 18446744073709551536#64 + 26#64 := by rw [BitVec.add_assoc]; rfl
  have e27 : top + 18446744073709551563#64 = top + 18446744073709551536#64 + 27#64 := by rw [BitVec.add_assoc]; rfl
  have e28 : top + 18446744073709551564#64 = top + 18446744073709551536#64 + 28#64 := by rw [BitVec.add_assoc]; rfl
  have e29 : top + 18446744073709551565#64 = top + 18446744073709551536#64 + 29#64 := by rw [BitVec.add_assoc]; rfl
  have e30 : top + 18446744073709551566#64 = top + 18446744073709551536#64 + 30#64 := by rw [BitVec.add_assoc]; rfl
  have e31 : top + 18446744073709551567#64 = top + 18446744073709551536#64 + 31#64 := by rw [BitVec.add_assoc]; rfl
  have hsp : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23,
    e24, e25, e26, e27, e28, e29, e30, e31]
  refine ⟨by rw [hb.1, hsp]; simp only [Layouts.Digest.byteSize]; omega, fun k hk => ?_⟩
  have hk' : k < 32 := by rw [hb.1] at hk; exact hk
  exact HashPairP.left_bytes hb (by rw [hsp]; omega) (by rw [hsp]; omega) (by rw [BitVec.add_assoc]; rfl)
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) hk'

/-- The digest after the path's first `j` levels. -/
def climbTo (P : Model.MerklePathRust) (j : Nat) : List (BitVec 8) :=
  (P.siblings.zipIdx.take j).foldl (Model.rootStep P.leafIndex) (Model.hashLeafRust P.leaf)

theorem climbTo_zero (P : Model.MerklePathRust) : climbTo P 0 = Model.hashLeafRust P.leaf := by
  simp [climbTo]

theorem climbTo_succ (P : Model.MerklePathRust) {j : Nat} (hj : j < P.siblings.length) :
    climbTo P (j + 1) = Model.rootStep P.leafIndex (climbTo P j) (P.siblings[j], j) := by
  simp [climbTo, List.take_add_one, List.getElem?_zipIdx, List.getElem?_eq_getElem hj]

theorem climbTo_length (P : Model.MerklePathRust) : climbTo P P.siblings.length = P.root := by
  simp [climbTo, Model.MerklePathRust.root, List.take_of_length_le]

/-- A Keccak-256 digest has 32 bytes. -/
theorem length_keccakHashRust (d : List (BitVec 8)) : (Model.keccakHashRust d).length = 32 := by
  simp [Model.keccakHashRust, List.length_flatMap, Model.length_toLeBytes]

theorem length_climbTo (P : Model.MerklePathRust) (j : Nat) : (climbTo P j).length = 32 := by
  unfold climbTo
  generalize P.siblings.zipIdx.take j = l
  induction l using List.reverseRecOn with
  | nil => exact length_keccakHashRust _
  | append_singleton l a _ =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Model.rootStep]
    split <;> exact length_keccakHashRust _

/-- The shift amount `j & 63` the loop computes. -/
theorem shamt (j : Nat) : (BitVec.ofNat 64 j &&& 63#64).toNat = j % 64 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (63#64).toNat = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)]

theorem keepA_refl (env : Env) (top : Word) (m : MachineState) : KeepA env top m m := fun _ _ _ _ => rfl

/-- A store into the stack below `top` keeps `KeepA`. -/
theorem keepA_store {top a v : Word} {m M : MachineState} (h : KeepA env top m M)
    (hlo : env.stackLimit.toNat ≤ a.toNat)
    (hhi : a.toNat + 8 ≤ top.toNat) (ht : top.toNat % 8 = 0) : KeepA env top m (M.setMem a v) := by
  have hl := env.layout
  have hn : env.next (M.setMem a v) = env.next M :=
    Tactic.next_setMem fun he => by rw [he] at hlo; omega
  intro b hb hnb ha
  rw [hn] at ha
  rw [getByte_setMem_ne fun he => by
    have := congrArg BitVec.toNat he
    rw [toNat_alignToDword] at this
    unfold OffStack at hb
    omega]
  exact h b hb hnb ha

/-- A call below `top` whose writes apart from its stack are allocations, `NEXT` and a digest in the stack keeps
    `KeepA`. -/
theorem keepA_call {top sp d : Word} {m M M1 : MachineState} (h : KeepA env top m M)
    (hn : (env.next M).toNat ≤ (env.next M1).toNat) (hsp : sp.toNat ≤ top.toNat)
    (hd : env.stackLimit.toNat ≤ d.toNat) (hdt : d.toNat + 32 ≤ top.toNat)
    (hk : ∀ b, ¬ InRange d Layouts.Digest.byteSize b → OffStack env sp b 1 → ¬ InRange env.nextAddr 8 b →
      ¬ ((env.next m).toNat ≤ b.toNat ∧ b.toNat < (env.next M1).toNat) → M1.getByte b = M.getByte b) :
    KeepA env top m M1 := by
  intro b hb hnb ha
  have hd' : ¬ InRange d Layouts.Digest.byteSize b := fun hr => by
    unfold InRange at hr; unfold OffStack at hb; simp only [Layouts.Digest.byteSize] at hr; omega
  rw [hk b hd' (hb.imp_right fun h => by omega) hnb ha]
  exact h b hb hnb fun h' => ha ⟨h'.1, by omega⟩

/-- Sibling `j`, live at entry, read through `KeepA`. -/
theorem sib_at {top q : Word} {m M : MachineState} {sibs : List (List (BitVec 8))} (h : KeepA env top m M)
    (hsib : ArrayAt Layouts.Digest.byteSize DigestAt m q sibs)
    (hql : env.Live m q (Layouts.Digest.byteSize * sibs.length)) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    {j : Nat} (hj : j < sibs.length) : DigestAt M (q + BitVec.ofNat 64 (Layouts.Digest.byteSize * j)) sibs[j] := by
  obtain ⟨hlen, hw, hb⟩ := hsib j hj
  have hl := env.layout
  have hlj := Spec.Transcript.ArrayAt.live_elem hql hj
  refine ⟨hlen, hw, fun k hk => ?_⟩
  rw [← hb k hk]
  unfold Env.Live at hlj hql
  simp only [Layouts.Digest.byteSize] at hlj hlen hk hql ⊢
  have := (env.next m).isLt
  have hq : (q + BitVec.ofNat 64 (32 * j)).toNat = q.toNat + 32 * j := toNat_add_lt (by omega)
  have hA : (q + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 k).toNat = q.toNat + 32 * j + k := by
    rw [toNat_add_lt (by omega), hq]
  apply h
  · unfold OffStack; rw [hA]; omega
  · unfold InRange; rw [hA]; omega
  · rw [hA]; omega

/-- One level of the climb, the two digests named. -/
theorem next_digest {P : Model.MerklePathRust} {j : Nat} (hj : j < P.siblings.length) {cur sib : List (BitVec 8)}
    (hcur : cur = climbTo P j) (hsib : sib = P.siblings[j]) :
    climbTo P (j + 1) = if P.leafIndex >>> (BitVec.ofNat 64 j &&& 63#64).toNat &&& 1#64 = 0#64 then
      Model.hashPairRust cur sib else Model.hashPairRust sib cur := by
  subst hcur hsib
  rw [climbTo_succ P hj, Model.rootStep, shamt]

/-- The loop's head (instruction 248) with `j` of the `n` siblings at `q` hashed in, `j < n`. -/
def LInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P : Model.MerklePathRust) (q : Word)
    (n j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551504#64 ∧ R .x8 = regs .x10 ∧
    R .x9 = q + BitVec.ofNat 64 (32 * j) ∧ R .x19 = BitVec.ofNat 64 j ∧ R .x20 = BitVec.ofNat 64 n ∧
    R .x18 = P.leafIndex ∧ j < n ∧
    env.Frame top Tactic.F m M ∧ env.Static M ∧
    M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧
    R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    BytesAt M (top + 18446744073709551504#64) (climbTo P j) ∧ KeepA env top m M

set_option hygiene false in
/-- `KeepA` after a pass: `hash_pair`'s keep, then the four stores of the digest's words. -/
local macro "keep_a" hf:ident hk:ident : tactic => `(tactic| (
  refine keepA_store (keepA_store (keepA_store (keepA_store (keepA_call hinv_24 ($hf).1 ?_ ?_ ?_
    fun b hb ho _ _ => $hk b hb ho) ?_ ?_ ht8) ?_ ?_ ht8) ?_ ?_ ht8) ?_ ?_ ht8
  all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))

set_option hygiene false in
/-- The digest after a pass: `hash_pair`'s, repacked at the stack pointer. -/
local macro "digest_a" hb:ident : tactic => `(tactic| (
  first
    | rw [next_digest hinv_7 hcur hsj, ite_eq_right_of_eq_false _ _ (eq_false hc_1)]
    | rw [next_digest hinv_7 hcur hsj, ite_eq_left_of_eq_true _ _ (eq_true hc_1)]
  exact repack ⟨length_keccakHashRust _, $hb⟩ h112 ht8))

set_option hygiene false in
/-- A saved register's slot (`c`, `k` bytes below the stack top) after `hash_pair` (call 1 or 2 by the path; its
    `out` the digest at `sp + 32`), read through its keep. -/
local macro "slot_k" k:num c:term:max h:ident : tactic => `(tactic| (
  first
    | (rw [keep1_1 _ (RootT.slot_facts (c := $c) (e := 18446744073709551536#64) (k := $k) (d := 80) (by decide)
          (by decide) h112 (by decide) (by decide) (by decide) (by decide) hal).1
        (RootT.slot_facts (c := $c) (e := 18446744073709551536#64) (k := $k) (d := 80) (by decide) (by decide) h112
          (by decide) (by decide) (by decide) (by decide) hal).2]
       exact $h)
    | (rw [keep2_1 _ (RootT.slot_facts (c := $c) (e := 18446744073709551536#64) (k := $k) (d := 80) (by decide)
          (by decide) h112 (by decide) (by decide) (by decide) (by decide) hal).1
        (RootT.slot_facts (c := $c) (e := 18446744073709551536#64) (k := $k) (d := 80) (by decide) (by decide) h112
          (by decide) (by decide) (by decide) (by decide) hal).2]
       exact $h)))

set_option hygiene false in
/-- The six saved registers' slots. -/
local macro "slots_k" : tactic => `(tactic| (
  first
    | slot_k 8 18446744073709551608#64 hinv_10
    | slot_k 16 18446744073709551600#64 hinv_11
    | slot_k 24 18446744073709551592#64 hinv_12
    | slot_k 32 18446744073709551584#64 hinv_13
    | slot_k 40 18446744073709551576#64 hinv_14
    | slot_k 48 18446744073709551568#64 hinv_15))

/- Both paths of a pass (the sibling on either side), each through `hash_pair`, the digest's 32 byte loads and its
   four stores, and both exits, in one run: the default heartbeats do not cover it. -/
set_option maxHeartbeats 520000 in
set_option rv_sym.heap true in
/-- **The loop**, from its head: one sibling hashed in, then back to the head or to the copy. -/
theorem loop (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needP needC : Nat} (hnP : 112 + needP ≤ need)
    (hnC : 112 + needC ≤ need) (hpm : Holds env p L.hashPair.idx needP (PairPre env) (PairPost env)
      fun regs _ => DigestOut (regs .x10))
    (hcp : MemcpySpec env p L.memcpy.idx needC) {P : Model.MerklePathRust}
    {G : State rvIsa → Prop} {n : Nat} {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', Holds.post env (fun regs m _ m' => DigestPostA env (regs .x2) m (regs .x10) m' P.root)
      (fun regs _ => DigestOut (regs .x10)) ret top regs m r' m' → rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩)
    (hsp : regs .x2 = top) (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hs : DigestSlot env m top (regs .x10))
    {q : Word} (hsib : ArrayAt Layouts.Digest.byteSize DigestAt m q P.siblings)
    (hql : env.Live m q (Layouts.Digest.byteSize * P.siblings.length)) :
    ∀ k j R M, j + k + 1 = P.siblings.length → LInv env ret top regs m P q P.siblings.length j R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 248, ret, top⟩ :: rest, R, M⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro j R M hj hinv
  rv_intro hinv
  rv_sym hp stop [248, 262] through [48, 54] with [hL, (by omega : env.stackLimit.toNat + 112 ≤ top.toNat)]
    using [hpm, hcp]
  all_goals
    have hl := env.layout
    have h112 : 112 ≤ top.toNat := by omega
    have ht8 : top.toNat % 8 = 0 := by omega
    have hFn := hinv_8.1
    have hsibj := sib_at hinv_24 hsib hql hnx hinv_7
    simp only [Layouts.Digest.byteSize] at hsibj hql
    have hql' := hql
    unfold Env.Live at hql'
    have hnl : P.siblings.length < 2 ^ 64 := by have := (env.next m).isLt; omega
    have hq : (q + BitVec.ofNat 64 (32 * j)).toNat = q.toNat + 32 * j := toNat_add_lt (by omega)
    have hcur : readDigest M (top + 18446744073709551504#64) = climbTo P j :=
      readDigest_eq ⟨length_climbTo P j, hinv_23⟩
    have hsj : readDigest M (q + BitVec.ofNat 64 (32 * j)) = P.siblings[j] := readDigest_eq hsibj
  all_goals try (simp only [Layouts.Digest.byteSize]; first | exact Or.inl (by omega) | omega)
  all_goals first
    | (have hjn : j + 1 = P.siblings.length := by
        rw [Transcript.ofNat_succ] at hc
        have := congrArg BitVec.toNat hc
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hnl] at this
        exact this
       refine exit_ok hp hL hnC hcp (climbTo_length P ▸ length_climbTo P _) hk hsp hstk hal hnx hs _ _
         ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?bytes, ?keep⟩
       case bytes => rw [← climbTo_length P, ← hjn]; first | digest_a hret1_16 | digest_a hret2_16
       case keep => first | keep_a hret1_14 hret1_17 | keep_a hret2_14 hret2_17
       all_goals rv_close
       all_goals slots_k)
    | (have hk0 : k ≠ 0 := by
        rintro rfl; exact hc (by rw [Transcript.ofNat_succ, show j + 1 = P.siblings.length by omega])
       refine ih (k - 1) (by omega) (j + 1) _ _ (by omega)
         ⟨?_, ?_, ?x9, ?x19, ?_, ?_, ?jn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?bytes, ?keep⟩
       case x9 => exact RootT.cur_step q j
       case x19 => exact Transcript.ofNat_succ j
       case jn => omega
       case bytes => first | digest_a hret1_16 | digest_a hret2_16
       case keep => first | keep_a hret1_14 hret1_17 | keep_a hret2_14 hret2_17
       all_goals rv_close
       all_goals slots_k)

set_option hygiene false in
/-- A saved register's slot after `hash_leaf` (call 1; its `out` the digest at `sp`), read through the prologue's
    stores. -/
local macro "slot_l" k:num c:term:max : tactic => `(tactic| (
  rw [keep1_1 _ (RootT.slot_facts (c := $c) (e := 18446744073709551504#64) (k := $k) (d := 112) (by decide)
      (by decide) h112 (by decide) (by decide) (by decide) (by decide) hpre_13).1
    (RootT.slot_facts (c := $c) (e := 18446744073709551504#64) (k := $k) (d := 112) (by decide) (by decide) h112
      (by decide) (by decide) (by decide) (by decide) hpre_13).2]
  simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]))

set_option hygiene false in
/-- The six saved registers' slots after `hash_leaf`. -/
local macro "slots_l" : tactic => `(tactic| (
  first
    | slot_l 8 18446744073709551608#64
    | slot_l 16 18446744073709551600#64
    | slot_l 24 18446744073709551592#64
    | slot_l 32 18446744073709551584#64
    | slot_l 40 18446744073709551576#64
    | slot_l 48 18446744073709551568#64))

set_option rv_sym.heap true in
/-- **`MerklePath::root` keeps its contract with the leaf aligned**, with its 112-byte frame and its callees'
    stack. -/
theorem ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needL needP needC : Nat} (hnL : 112 + needL ≤ need) (hnP : 112 + needP ≤ need)
    (hnC : 112 + needC ≤ need)
    (hhl : HashLeaf.specAl env p L.hashLeaf.idx needL) (hhp : HashPair.specS env p L.hashPair.idx needP)
    (hcp : MemcpySpec env p L.memcpy.idx needC) : Root.specAl env p i need := by
  intro o
  have hpm := pairM hhp
  rv_auto hp stop [262, 248] with [hL] using [hhl (Model.MerklePathRust.ofOpening o).leaf, hpm, hcp]
  all_goals
    obtain ⟨lp, lc, hlv, hll⟩ := id hpre_8
    have hlp : MachineState.getMem m (regs .x11 + 8#64) = lp := by
      simpa [vecPtr, Layouts.Vec.ptr, Layouts.MerklePath.leaf] using hlv.ptr_eq
  · simpa [vecLen, Layouts.Vec.len, Layouts.MerklePath.leaf] using hlv.len_eq
  · rw [hlp]
    have hw := hlv.elems
    rv_close
  · rw [hlp]
    rv_close
  · simpa [vecPtr, Layouts.Vec.ptr, Layouts.MerklePath.leaf] using hpre_12
  all_goals
    have hl := env.layout
    have h112 : 112 ≤ top.toNat := by omega
    have ht8 : top.toNat % 8 = 0 := by omega
    have hs : DigestSlot env m top (regs .x10) := ⟨hpre_2 ▸ hpre_6, hpre_7⟩
    obtain ⟨q, sc, hsv, hsl⟩ := id hpre_9
    have hq : MachineState.getMem m (regs .x11 + 32#64) = q := by
      simpa [vecPtr, Layouts.Vec.ptr, Layouts.MerklePath.siblings, BitVec.add_assoc] using hsv.ptr_eq
    have hsn : MachineState.getMem m (regs .x11 + 40#64) =
        BitVec.ofNat 64 (Model.MerklePathRust.ofOpening o).siblings.length := by
      simpa [vecLen, Layouts.Vec.len, Layouts.MerklePath.siblings, BitVec.add_assoc] using hsv.len_eq
    have hsl' := hsl
    unfold Env.Live at hsl'
    simp only [Layouts.Digest.byteSize] at hsl'
    have hnl : (Model.MerklePathRust.ofOpening o).siblings.length < 2 ^ 64 := by
      have := (env.next m).isLt; omega
    have hkA : KeepA env top m m1 := by
      refine keepA_call (keepA_store (keepA_store (keepA_store (keepA_store (keepA_store (keepA_store
        (keepA_refl env top m) ?_ ?_ ht8) ?_ ?_ ht8) ?_ ?_ ht8) ?_ ?_ ht8) ?_ ?_ ht8) ?_ ?_ ht8) hret1_14.1 ?_ ?_ ?_
        hret1_17
      all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · -- no siblings
    have h0 : (Model.MerklePathRust.ofOpening o).siblings.length = 0 := by
      rw [hsn] at hc
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl] at this
      exact this
    refine exit_ok hp hL hnC hcp (climbTo_length _ ▸ length_climbTo _ _) hk hpre_2 hpre_3 hpre_13 hpre_5 hs _ _
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?bytes, hkA⟩
    case bytes => rw [← climbTo_length, h0, climbTo_zero]; exact hret1_16
    all_goals rv_close
    all_goals slots_l
  · -- into the loop
    have hn0 : (Model.MerklePathRust.ofOpening o).siblings.length ≠ 0 := fun h0 => hc (by rw [hsn, h0])
    have hsib := hsv.elems
    refine loop hp hL hnP hnC hpm hcp hk hpre_2 hpre_3 hpre_13 hpre_5 hs hsib hsl
      ((Model.MerklePathRust.ofOpening o).siblings.length - 1) 0 _ _ (by omega)
      ⟨?_, ?_, ?x9, ?_, ?x20, ?x18, ?jn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?bytes, hkA⟩
    case x9 => simp [Tactic.rf, hq]
    case x20 =>
      simp only [Tactic.rf]
      rw [hsn, RootT.cnt_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]; exact hn0)
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]
    case x18 => simpa [Tactic.rf, Layouts.MerklePath.leaf_index] using hpre_10
    case jn => omega
    case bytes => rw [climbTo_zero]; exact hret1_16
    all_goals rv_close
    all_goals slots_l

end Rv64mc.Proof.Merkle.RootP

/-- info: 'Rv64mc.Proof.Merkle.RootP.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Merkle.RootP.ok
