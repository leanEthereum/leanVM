/-
  Rv64mc.Proof.Bytecode.CountingSortPairsB

  `counting_sort::<(u64, u16), group_by_word::{closure#2}>(items, 256, key)` never aborts (`total`): its total
  contract `CountingSortPairsT.SpecT` with no stopping set and every sorted element one of the items (`PostB`,
  `ElemsFrom`: its word and its `u16` at `+ 8`, what `group_by_word` needs of its positions), under `PreB`:
  `CountingSortPairsT.PreT`, the result's slot at or above the stack pointer (a caller's frame, so apart from the
  items), and `Fits` of `csBudget`, the `starts` block's `2056` bytes and the sorted copy's `16 n`, each with `7`
  bytes of rounding.

  The one abort `Fits` does not rule out is the placing loop's bounds check on `sorted[starts[k]]`. It passes
  because the parts track what the `starts` block holds (`StartsB.StartsAt`) against the items' keys (`keyOf`, read
  from the entry's memory, which the run keeps: `item_keep`): after the counting loop the counts (`cntG`), after the
  prefix sums the keys below (`preG`), in the placing loop those and the keys `k` placed so far (`plcG`), which is
  below the item count while an item of key `k` is still to be placed (`StartsB.place_lt`). `memset`'s byte contract
  gives the zeroed block; `NEXT` stays at the block's end until the copy's `alloc` (`CommonB`). The copy starts as the
  items (`memcpy`'s bytes, `dword_of_bytes`) and each placing step writes an item over one element (`elems_step`).

  ## Main definitions

  * `csBudget`, `PreB`, `itemW`, `itemH`, `ElemsFrom`, `PostB`, `SpecB`, `keyOf`, `CommonB`, `LInv1B`, `LInv2B`,
    `LInv3B`

  ## Main results

  * `item_keep`, `elems_step`, `exitB`, `loop1`, `loop2`, `loop3`, `tail`, `total`, `preB_lower`
-/

import Rv64mc.Proof.Bytecode.CountingSortPairsT
import Rv64mc.Proof.Bytecode.StartsB
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.MemsetBytesT
import Rv64mc.Proof.Runtime.MemcpyNextB
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Bytecode.CountingSortPairsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.MemsetBytesT (MemsetSpecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Bytecode.CountingSortUsizeT (word_ok hdr_keep hdr_keep0)
open Rv64mc.Proof.Runtime.VecHdrT (copyOut_in post_ok)
open Rv64mc.Proof.Bytecode.CountingSortPairsT
open Rv64mc.Proof.Bytecode.StartsB
open Rv64mc.Gen.Verifier.Bytecode.CountingSortTU64U16EGroupByWordClosure2 (Link tmpl)

/-- The heap this `counting_sort` may use: the `starts` block and the sorted copy, each rounded up. -/
def csBudget (regs : Reg → Word) (_m : MachineState) : Nat := 16 * (regs .x12).toNat + 2070

/-- The precondition with no abort: `PreT`, the result's slot at or above the stack pointer, and `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧ Fits env csBudget regs m

/-- Item `j`'s word in `m`. -/
def itemW (m : MachineState) (regs : Reg → Word) (j : Nat) : Word := m.getMem (regs .x11 + BitVec.ofNat 64 (16 * j))

/-- Item `j`'s `u16` in `m`, at `+ 8`. -/
def itemH (m : MachineState) (regs : Reg → Word) (j : Nat) : BitVec 16 :=
  m.getHalfword (regs .x11 + BitVec.ofNat 64 (16 * j) + 8#64)

/-- **Every element of the `n` from `P` in `M` is one of the items in `m`**: its word and its `u16`. -/
def ElemsFrom (m M : MachineState) (regs : Reg → Word) (P : Word) : Prop :=
  ∀ c, c < (regs .x12).toNat → ∃ j, j < (regs .x12).toNat ∧
    M.getMem (P + BitVec.ofNat 64 (16 * c)) = itemW m regs j ∧
    M.getHalfword (P + BitVec.ofNat 64 (16 * c) + 8#64) = itemH m regs j

/-- The postcondition with no abort: `SpecT`'s, a vector of the items' length, and every element one of the
    items. -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  ClonePostT env 16 regs m r' m' ∧ ElemsFrom m m' regs (vecPtr m' (regs .x10))

/-- **This `counting_sort` with no abort**: a vector of the items' length, every element one of the items. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) SretVecOut

/-- Item `j`'s key in `m`: the byte of its word the pass sorts on. -/
def keyOf (m : MachineState) (regs : Reg → Word) (j : Nat) : Nat :=
  ((m.getMem (regs .x11 + BitVec.ofNat 64 (16 * j)) >>> (regs .x13 <<< 61 >>> 58 &&& 63#64).toNat) &&&
    255#64).toNat

/-- Word `K` of the block at its offset. -/
theorem addrK (S K : Word) : S + K <<< 3 = S + BitVec.ofNat 64 (8 * K.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

/-- Word `K + 1` of the block at its offset. -/
theorem addrK1 (S K : Word) : S + K <<< 3 + 8#64 = S + BitVec.ofNat 64 (8 * (K.toNat + 1)) := by
  rw [addrK, BitVec.add_assoc, add_ofNat, Nat.mul_succ]

/-- **The items are kept**: a word below `NEXT` at the entry, in a frame whose `out` is the result's slot at or above
    the stack pointer. -/
theorem item_keep {env : Env} {m M : MachineState} {top a : Word} {regs : Reg → Word}
    (hF : env.Frame top (SretVecOut regs m) m M) (hsr : top.toNat ≤ (regs .x10).toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (ha : a.toNat < (env.next m).toNat) : M.getMem a = m.getMem a := by
  refine hF.2.2 a fun h => ?_
  have hlay := env.layout
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ | h | ⟨h1, -⟩
  · omega
  · omega
  · rw [h] at ha; omega
  · omega

/-- Item `j`'s word, at the counting and placing loops' pointer. -/
theorem item_word {env : Env} {m M : MachineState} {top x : Word} {regs : Reg → Word} {j : Nat}
    (hF : env.Frame top (SretVecOut regs m) m M) (hsr : top.toNat ≤ (regs .x10).toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hI : Items env m regs) (hj : j < (regs .x12).toNat) (hx : x.toNat = (regs .x11).toNat + 16 * j) :
    M.getMem x = m.getMem (regs .x11 + BitVec.ofNat 64 (16 * j)) := by
  have e : x = regs .x11 + BitVec.ofNat 64 (16 * j) := by
    apply BitVec.eq_of_toNat_eq; rw [hx, toNat_add_ofNat (by have := hI.2.1; omega)]
  subst e
  exact item_keep hF hsr hlim hnx (by rw [toNat_add_ofNat (by have := hI.2.1; omega)]; have := hI.2.1; omega)

theorem align_self {a : Word} (h : a.toNat % 8 = 0) : alignToDword a = a :=
  BitVec.eq_of_toNat_eq (by rw [toNat_alignToDword]; omega)

theorem byteOffset_zero {a : Word} (h : a.toNat % 8 = 0) : byteOffset a = 0 := by
  rw [byteOffset_eq_toNat_mod]; exact h

/-- Halfwords at two aligned addresses whose doublewords agree. -/
theorem half_of_dword {m M : MachineState} {a b : Word} (ha : a.toNat % 8 = 0) (hb : b.toNat % 8 = 0)
    (h : M.getMem a = m.getMem b) : M.getHalfword a = m.getHalfword b := by
  simp only [MachineState.getHalfword, align_self ha, align_self hb, byteOffset_zero ha, byteOffset_zero hb, h]

/-- Doublewords at two aligned addresses whose bytes agree. -/
theorem dword_of_bytes {m M : MachineState} {a b : Word} (ha : a.toNat % 8 = 0) (hb : b.toNat % 8 = 0)
    (h : ∀ k, k < 8 → M.getByte (a + BitVec.ofNat 64 k) = m.getByte (b + BitVec.ofNat 64 k)) :
    M.getMem a = m.getMem b :=
  eq_of_forall_extractByte fun k hk => by rw [← getByte_aligned ha hk, ← getByte_aligned hb hk]; exact h k hk

theorem extract_replace0 (w : Word) (h : BitVec 16) : extractHalfword (replaceHalfword w 0 h) 0 = h := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [extractHalfword, replaceHalfword, hi]

/-- The halfword the placing loop stores: the item's, through its sign extension. -/
theorem half_ext (h : BitVec 16) : BitVec.truncate 16 ((UnOp.sext Width.b2).eval (BitVec.zeroExtend 64 h)) = h := by
  simp only [UnOp.eval, Width.bits, BitVec.truncate_eq_setWidth]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_signExtend, hi]
  intro; omega

/-- **One placing step keeps `ElemsFrom`**: element `v` becomes item `j`; the store into the block apart. -/
theorem elems_step {m M : MachineState} {regs : Reg → Word} {P A Sa it w : Word} {h : BitVec 16} {v j : Nat}
    (hE : ElemsFrom m M regs P) (hP8 : P.toNat % 8 = 0) (hPn : P.toNat + 16 * (regs .x12).toNat < 2 ^ 64)
    (hv : v < (regs .x12).toNat) (eA : A.toNat = P.toNat + 16 * v) (hj : j < (regs .x12).toNat)
    (hit : it = itemW m regs j) (hh : h = itemH m regs j) (hSa : Sa.toNat + 8 ≤ P.toNat) :
    ElemsFrom m (((M.setMem A it).setMem (A + 8#64) (replaceHalfword ((M.setMem A it).getMem (A + 8#64))
      (byteOffset (A + 8#64) / 2) h)).setMem Sa w) regs P := by
  intro c hc
  have ea : (P + BitVec.ofNat 64 (16 * c)).toNat = P.toNat + 16 * c := toNat_add_ofNat (by omega)
  have ea8 : (P + BitVec.ofNat 64 (16 * c) + 8#64).toNat = P.toNat + 16 * c + 8 := by
    rw [toNat_add_ofNat (by omega), ea]
  have eA8 : (A + 8#64).toNat = P.toNat + 16 * v + 8 := by rw [toNat_add_ofNat (by omega), eA]
  have a8 : (P + BitVec.ofNat 64 (16 * c) + 8#64).toNat % 8 = 0 := by rw [ea8]; omega
  by_cases e : c = v
  · subst e
    have hA : P + BitVec.ofNat 64 (16 * c) = A := BitVec.eq_of_toNat_eq (by rw [ea, eA])
    refine ⟨j, hj, ?_, ?_⟩
    · rw [hA, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq, hit]
    · rw [← hh, hA]
      rw [hA] at a8
      simp only [MachineState.getHalfword, align_self a8, byteOffset_zero a8]
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
      exact extract_replace0 _ h
  · obtain ⟨j', hj', h1, h2⟩ := hE c hc
    refine ⟨j', hj', ?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact h1
    · rw [← h2]
      simp only [MachineState.getHalfword, align_self a8]
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

set_option rv_sym.heap true in
/-- **The return**, from instruction 174, the result's header written: `exit` with `PostB`. -/
theorem exitB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top S : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostB env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + 80 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0) :
    ∀ R M, Common env m top ret S regs R M → (∀ r, PostB env regs m r M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hPost
  have hlay := env.layout
  rv_introT hI
  rv_symT hp with [_hL]
  exact ⟨⟨rfl, hI_16, hI_17, hI_18, hI_19, hI_20, hI_21, hI_22, hI_23, rfl, rfl, rfl, rfl⟩, hI_24, hI_25, hPost _⟩

/-- What every part after `memset` keeps, beyond `Common`: `NEXT` at the block's end, the block at most `7` bytes
    above the entry's `NEXT`. -/
def CommonB (env : Env) (m : MachineState) (top ret S : Word) (regs : Reg → Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Common env m top ret S regs R M ∧ (env.next M).toNat ≤ S.toNat + 2056 ∧ S.toNat ≤ (env.next m).toNat + 7

/-- The counting loop's head with `k + 1` items left, the block holding the first `j` items' counts. -/
def LInv1B (env : Env) (m : MachineState) (top ret S : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  CommonB env m top ret S regs R M ∧ R .x9 = regs .x11 ∧ R .x21 = regs .x13 ∧
    R .x10 = (regs .x13 <<< 61) >>> 58 ∧
    ∃ j, j + k + 1 = (regs .x12).toNat ∧ (R .x11).toNat = (regs .x11).toNat + 16 * j ∧
      StartsAt 256 M S (cntG (keyOf m regs) j)

/-- The prefix sums' head with `k + 1` words left, the first `j` words summed. -/
def LInv2B (env : Env) (m : MachineState) (top ret S : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  CommonB env m top ret S regs R M ∧ R .x9 = regs .x11 ∧ R .x21 = regs .x13 ∧ R .x11 = S + 2056#64 ∧
    ∃ j, j + k + 1 = 256 ∧ (R .x10).toNat = S.toNat + 8 + 8 * j ∧
      StartsAt 256 M S (preG (keyOf m regs) (regs .x12).toNat j)

/-- The placing loop's head with `k + 1` items left, the first `j` placed. -/
def LInv3B (env : Env) (m : MachineState) (top ret S P : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Common env m top ret S regs R M ∧ R .x21 = P ∧ R .x11 = (regs .x13 <<< 61) >>> 58 ∧
    (env.next m).toNat ≤ P.toNat ∧ P.toNat + 16 * (regs .x12).toNat ≤ (env.next M).toNat ∧ P.toNat % 8 = 0 ∧
    M.getMem (regs .x10) = regs .x12 ∧ M.getMem (regs .x10 + 8#64) = P ∧ M.getMem (regs .x10 + 16#64) = regs .x12 ∧
    S.toNat + 2056 ≤ P.toNat ∧ ElemsFrom m M regs P ∧
    ∃ j, j + k + 1 = (regs .x12).toNat ∧ (R .x9).toNat = (regs .x11).toNat + 16 * j ∧
      StartsAt 256 M S (plcG (keyOf m regs) (regs .x12).toNat j)

/-- A word of the block from its offset. -/
theorem addr_eq {S x : Word} {b : Nat} (hS : S.toNat + 2056 < 2 ^ 64) (hb : b ≤ 256)
    (hx : x.toNat = S.toNat + 8 * b) : x = S + BitVec.ofNat 64 (8 * b) :=
  BitVec.eq_of_toNat_eq (by rw [hx, addr_toNat hS hb])

set_option rv_sym.heap true in
/-- **The prefix sums**, from their head to instruction 100. -/
theorem loop2 {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {need : Nat} (hn : 80 ≤ need)
    {Q : State rvIsa → Prop} {ret top S : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m)
    (hk3 : ∀ R M, (CommonB env m top ret S regs R M ∧ R .x9 = regs .x11 ∧ R .x21 = regs .x13 ∧
      StartsAt 256 M S (plcG (keyOf m regs) (regs .x12).toNat 0)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInv2B env m top ret S regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 88, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv2B env m top ret S regs) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨⟨-, -, -, -, -, -, -, -, -, -, -, hS1, hS2, hS8, hsl, hF, hSt, hcode⟩, hnB, hSB⟩, -, -, -, j, hj, hx10,
    hst⟩ := id hI
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hS : S.toNat + 2056 < 2 ^ 64 := by omega
  have e8 : (R .x10 + 18446744073709551608#64).toNat = (R .x10).toNat - 8 :=
    Runtime.CloneT.toNat_add_neg (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  have e10 : (R .x10 + 8#64).toNat = (R .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e11 : (S + 2056#64).toNat = S.toNat + 2056 := toNat_add_ofNat (by omega)
  obtain ⟨m1, m2, m3, m4, m5⟩ := store8 (a := R .x10) (v := MachineState.getMem M (R .x10) +
    MachineState.getMem M (R .x10 + 18446744073709551608#64)) (by omega) hF hSt hcode hsl (by omega) (by omega)
  have eA := addr_eq (x := R .x10) (b := j + 1) hS (by omega) (by omega)
  have eB : R .x10 + 18446744073709551608#64 = S + BitVec.ofNat 64 (8 * j) :=
    addr_eq hS (by omega) (by rw [e8]; omega)
  have hst' : StartsAt 256 (M.setMem (R .x10) (MachineState.getMem M (R .x10) +
      MachineState.getMem M (R .x10 + 18446744073709551608#64))) S (preG (keyOf m regs) (regs .x12).toNat (j + 1)) := by
    rw [eB, eA, hst (j + 1) (by omega), hst j (by omega), add_ofNat]
    exact (hst.store hS (by omega)).congr fun c _ => preG_step _ _ j c
  rv_introT hI
  rv_symT hp stop [88, 100] with [_hL]
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [e10, e11]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hS1,
      by rw [m5]; exact hS2, hS8, m1, m2, m3, m4⟩, by rw [m5]; exact hnB, hSB⟩, rfl, rfl, rfl, j + 1, by omega, ?_,
      hst'⟩
    simp only [Tactic.rf]; rw [e10]; omega
  · have hj255 : j = 255 := by
      have := congrArg BitVec.toNat hc
      rw [e10, e11] at this
      omega
    subst hj255
    exact hk3 _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hS1, by rw [m5]; exact hS2, hS8, m1, m2,
      m3, m4⟩, by rw [m5]; exact hnB, hSB⟩, rfl, rfl, hst'.congr fun c hc => plcG_zero _ hc⟩

set_option rv_sym.heap true in
/-- **The counting loop**, from its head to the prefix sums' head. -/
theorem loop1 {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {need : Nat} (hn : 80 ≤ need)
    {Q : State rvIsa → Prop} {ret top S : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (hI0 : Items env m regs) (hsr : top.toNat ≤ (regs .x10).toNat)
    (hk2 : ∀ R M, LInv2B env m top ret S regs 255 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 88, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInv1B env m top ret S regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv1B env m top ret S regs) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨⟨-, -, -, -, -, -, -, -, -, -, -, hS1, hS2, hS8, hsl, hF, hSt, hcode⟩, hnB, hSB⟩, -, -, -, j, hj, hx11,
    hst⟩ := id hI
  have hI0' := hI0
  obtain ⟨a1, a2, a3⟩ := hI0
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have hS1' : 0x10000000 ≤ S.toNat := by omega
  have hS : S.toNat + 2056 < 2 ^ 64 := by omega
  have hs : (regs .x12 <<< 4).toNat = 16 * (regs .x12).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have e22 : (regs .x11 + regs .x12 <<< 4).toNat = (regs .x11).toNat + 16 * (regs .x12).toNat := by
    rw [BitVec.toNat_add, hs]; omega
  have e16 : (R .x11 + 16#64).toNat = (R .x11).toNat + 16 := toNat_add_ofNat (by omega)
  have hkey : (MachineState.getMem M (R .x11) >>> (regs .x13 <<< 61 >>> 58 &&& 63#64).toNat &&& 255#64).toNat =
      keyOf m regs j := by
    rw [item_word hF hsr (by omega) hnx hI0' (by omega) hx11]; rfl
  rv_introT hI
  rv_symT hp stop [62, 88] with [_hL]
  · exact (start1_ok hS1' hS2 hS8 hnM hW1 (byte_le _)).1
  · exact (start1_ok hS1' hS2 hS8 hnM hW1 (byte_le _)).2.1
  · exact (start1_ok hS1' hS2 hS8 hnM hW1 (byte_le _)).1
  · exact (start1_ok hS1' hS2 hS8 hnM hW1 (byte_le _)).2.1
  all_goals
    have hK := byte_le (MachineState.getMem M (R .x11) >>> (regs .x13 <<< 61 >>> 58 &&& 63#64).toNat)
    have eA := (start1_ok hS1' hS2 hS8 hnM hW1 hK).2.2
    obtain ⟨m1, m2, m3, m4, m5⟩ := store8 (v := MachineState.getMem M (S + (MachineState.getMem M (R .x11) >>>
      (regs .x13 <<< 61 >>> 58 &&& 63#64).toNat &&& 255#64) <<< 3 + 8#64) + 1#64) (by omega) hF hSt hcode hsl
      (by rw [eA]; omega) (by rw [eA]; omega)
    have hst' : StartsAt 256 (M.setMem (S + (MachineState.getMem M (R .x11) >>> (regs .x13 <<< 61 >>> 58 &&&
        63#64).toNat &&& 255#64) <<< 3 + 8#64) (MachineState.getMem M (S + (MachineState.getMem M (R .x11) >>>
        (regs .x13 <<< 61 >>> 58 &&& 63#64).toNat &&& 255#64) <<< 3 + 8#64) + 1#64)) S
        (cntG (keyOf m regs) (j + 1)) := by
      rw [addrK1, hst _ (by omega), add_ofNat]
      refine (hst.store hS (by omega)).congr fun c _ => ?_
      rw [hkey]
      exact cntG_step _ j c
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [e16, e22]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hS1,
      by rw [m5]; exact hS2, hS8, m1, m2, m3, m4⟩, by rw [m5]; exact hnB, hSB⟩, rfl, rfl, rfl, j + 1, by omega, ?_,
      hst'⟩
    simp only [Tactic.rf]; rw [e16]; omega
  · have hjn : j + 1 = (regs .x12).toNat := by
      have := congrArg BitVec.toNat hc
      rw [e16, e22] at this
      omega
    refine hk2 _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hS1, by rw [m5]; exact hS2, hS8, m1, m2,
      m3, m4⟩, by rw [m5]; exact hnB, hSB⟩, rfl, rfl, rfl, 0, by omega,
      by simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)], ?_⟩
    exact hst'.congr fun c _ => by rw [← hjn]; exact preG_zero _ _ c

set_option rv_sym.heap true in
/-- **The placing loop**, from its head to the return: the bounds check on `sorted[starts[k]]` passes. -/
theorem loop3 {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hn : 80 ≤ need) (hnP : 80 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top S P : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostB env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hI0 : Items env m regs)
    (hown : env.Owned m top (regs .x10) 24) (hwin : InWin env (regs .x10) 24)
    (hal : (regs .x10).toNat % 8 = 0) (hsr : top.toNat ≤ (regs .x10).toNat) :
    ∀ k R M, LInv3B env m top ret S P regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv3B env m top ret S P regs) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, hS1, hS2, hS8, hsl, hF, hSt, hcode⟩, -, -, hP1, hP2, hP8, hh0, hh8, hh16,
    hSP, hEl, j, hj, hx9, hst⟩ := id hI
  have hI0' := hI0
  obtain ⟨a1, a2, a3⟩ := hI0
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have hS1' : 0x10000000 ≤ S.toNat := by omega
  have hP1' : 0x10000000 ≤ P.toNat := by omega
  have hS : S.toNat + 2056 < 2 ^ 64 := by omega
  have hK := byte_le (MachineState.getMem M (R .x9) >>> (regs .x13 <<< 61 >>> 58 &&& 63#64).toNat)
  have hK' : (MachineState.getMem M (R .x9) >>> (regs .x13 <<< 61 >>> 58 &&& 63#64).toNat &&& 255#64).toNat < 257 := by
    omega
  have eS := (word_ok (c := 257) hS1' (by omega) hS8 hnM hW1 hK').2.2
  have hkey : (MachineState.getMem M (R .x9) >>> (regs .x13 <<< 61 >>> 58 &&& 63#64).toNat &&& 255#64).toNat =
      keyOf m regs j := by
    rw [item_word hF hsr (by omega) hnx hI0' (by omega) hx9]; rfl
  have hv : MachineState.getMem M (S + (MachineState.getMem M (R .x9) >>> (regs .x13 <<< 61 >>> 58 &&&
      63#64).toNat &&& 255#64) <<< 3) = BitVec.ofNat 64 (plcG (keyOf m regs) (regs .x12).toNat j (keyOf m regs j)) := by
    rw [addrK, hst _ (by omega), hkey]
  have hvn : plcG (keyOf m regs) (regs .x12).toNat j (keyOf m regs j) < (regs .x12).toNat :=
    place_lt (keyOf m regs) (by omega)
  have hv64 : plcG (keyOf m regs) (regs .x12).toNat j (keyOf m regs j) < 2 ^ 64 := by omega
  have hst3 : ∀ A A' v v' : Word, S.toNat + 2056 ≤ A.toNat → S.toNat + 2056 ≤ A'.toNat →
      StartsAt 256 (((M.setMem A v).setMem A' v').setMem (S + (MachineState.getMem M (R .x9) >>> (regs .x13 <<< 61 >>>
        58 &&& 63#64).toNat &&& 255#64) <<< 3) (((M.setMem A v).setMem A' v').getMem (S + (MachineState.getMem M
        (R .x9) >>> (regs .x13 <<< 61 >>> 58 &&& 63#64).toNat &&& 255#64) <<< 3) + 1#64)) S
        (plcG (keyOf m regs) (regs .x12).toNat (j + 1)) := by
    intro A A' v v' hA hA'
    have h1 := (hst.store_ne hS (a := A) (v := v) (.inr hA)).store_ne hS (a := A') (v := v') (.inr hA')
    rw [addrK, h1 _ (by omega), add_ofNat, hkey]
    exact (h1.store hS (by omega)).congr fun c _ => plcG_step _ _ j c
  have hiw : MachineState.getMem M (R .x9) = itemW m regs j :=
    item_word hF hsr (by omega) hnx hI0' (by omega) hx9
  have hih : BitVec.truncate 16 ((UnOp.sext Width.b2).eval (BitVec.zeroExtend 64
      (MachineState.getHalfword M (R .x9 + 8#64)))) = itemH m regs j := by
    have ej : (regs .x11 + BitVec.ofNat 64 (16 * j)).toNat = (regs .x11).toNat + 16 * j :=
      toNat_add_ofNat (by omega)
    have e9w : R .x9 = regs .x11 + BitVec.ofNat 64 (16 * j) := BitVec.eq_of_toNat_eq (by rw [hx9, ej])
    have ej8 : (regs .x11 + BitVec.ofNat 64 (16 * j) + 8#64).toNat = (regs .x11).toNat + 16 * j + 8 := by
      rw [toNat_add_ofNat (by omega), ej]
    rw [half_ext, e9w]
    exact half_of_dword (by rw [ej8]; omega) (by rw [ej8]; omega)
      (item_keep hF hsr (by omega) hnx (by rw [ej8]; omega))
  rv_introT hI
  rv_symT hp stop [130, 174] with [hL] using [hpb]
  -- the bounds check on `sorted[starts[k]]`: `starts[k]` is below the item count
  all_goals try
    (guard_target = False
     rw [hv] at hc
     have h' := BitVec.le_def.1 hc
     rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64] at h'
     omega)
  · exact (elt16_ok hP1' hP2 hP8 hnM hW1 (BitVec.lt_def.1 hc)).1
  · exact (elt16_ok hP1' hP2 hP8 hnM hW1 (BitVec.lt_def.1 hc)).2.1
  · exact (elt16_ok hP1' hP2 hP8 hnM hW1 (BitVec.lt_def.1 hc)).2.2.2.1
  · have := (elt16_ok hP1' hP2 hP8 hnM hW1 (BitVec.lt_def.1 hc)).2.2.2.2.1; omega
  all_goals
    have hC := BitVec.lt_def.1 hc_1
    obtain ⟨-, -, eA, -, hA8, eA8⟩ := elt16_ok hP1' hP2 hP8 hnM hW1 hC
    rw [setHalfword_eq hA8]
    obtain ⟨m1, m2, m3, m4, m5⟩ := store8 (a := P + MachineState.getMem M (S + (MachineState.getMem M (R .x9) >>>
      (regs .x13 <<< 61 >>> 58 &&& 63#64).toNat &&& 255#64) <<< 3) <<< 4) (v := MachineState.getMem M (R .x9))
      (by omega) hF hSt hcode hsl (by rw [eA]; omega) (by rw [eA]; omega)
    have nH := fun v => store8 (v := v) (by omega) m2 m3 m4 m1 (by rw [eA8]; omega) (by rw [eA8, m5]; omega)
    have k1 := hdr_keep hown (by omega) hnM (by rw [eA]; omega) (by rw [eA]; omega)
    have k10 := hdr_keep0 hown (by omega) hnM (by rw [eA]; omega) (by rw [eA]; omega)
    have k2 := hdr_keep hown (by omega) (by rw [m5]; exact hnM) (by rw [eA8]; omega) (by rw [eA8, m5]; omega)
    have k20 := hdr_keep0 hown (by omega) (by rw [m5]; exact hnM) (by rw [eA8]; omega) (by rw [eA8, m5]; omega)
    have nX := fun v w => store8 (v := w) (by omega) (nH v).2.1 (nH v).2.2.1 (nH v).2.2.2.1 (nH v).1
      (by rw [eS]; omega) (by rw [eS, (nH v).2.2.2.2, m5]; omega)
    have k3 := fun v => hdr_keep (M := (M.setMem (P + MachineState.getMem M (S + (MachineState.getMem M (R .x9) >>>
      (regs .x13 <<< 61 >>> 58 &&& 63#64).toNat &&& 255#64) <<< 3) <<< 4) (MachineState.getMem M (R .x9))).setMem
      (P + MachineState.getMem M (S + (MachineState.getMem M (R .x9) >>> (regs .x13 <<< 61 >>> 58 &&& 63#64).toNat
      &&& 255#64) <<< 3) <<< 4 + 8#64) v) hown (by omega) (by rw [(nH v).2.2.2.2, m5]; exact hnM) (by rw [eS]; omega)
      (by rw [eS, (nH v).2.2.2.2, m5]; omega)
    have k30 := fun v => hdr_keep0 (M := (M.setMem (P + MachineState.getMem M (S + (MachineState.getMem M (R .x9) >>>
      (regs .x13 <<< 61 >>> 58 &&& 63#64).toNat &&& 255#64) <<< 3) <<< 4) (MachineState.getMem M (R .x9))).setMem
      (P + MachineState.getMem M (S + (MachineState.getMem M (R .x9) >>> (regs .x13 <<< 61 >>> 58 &&& 63#64).toNat
      &&& 255#64) <<< 3) <<< 4 + 8#64) v) hown (by omega) (by rw [(nH v).2.2.2.2, m5]; exact hnM) (by rw [eS]; omega)
      (by rw [eS, (nH v).2.2.2.2, m5]; omega)
    have e9 : (R .x9 + 16#64).toNat = (R .x9).toNat + 16 := toNat_add_ofNat (by omega)
    have hs : (regs .x12 <<< 4).toNat = 16 * (regs .x12).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have e22 : (regs .x11 + regs .x12 <<< 4).toNat = (regs .x11).toNat + 16 * (regs .x12).toNat := by
      rw [BitVec.toNat_add, hs]; omega
    have hEl' := fun w => elems_step (Sa := S + (MachineState.getMem M (R .x9) >>> (regs .x13 <<< 61 >>> 58 &&&
      63#64).toNat &&& 255#64) <<< 3) (w := w) (j := j) hEl hP8 (by omega) hC eA (by omega) hiw hih
      (by rw [eS]; omega)
  · -- back to the head
    have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [e9, e22]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hS1,
      by rw [(nX _ _).2.2.2.2, (nH _).2.2.2.2, m5]; exact hS2, hS8, (nX _ _).1, (nX _ _).2.1, (nX _ _).2.2.1,
      (nX _ _).2.2.2.1⟩, rfl, rfl, hP1, by rw [(nX _ _).2.2.2.2, (nH _).2.2.2.2, m5]; exact hP2, hP8, ?_, ?_, ?_,
      hSP, ?_, j + 1, by omega, ?_, hst3 _ _ _ _ (by rw [eA]; omega) (by rw [eA8]; omega)⟩
    · rw [k30, k20, k10]; exact hh0
    · rw [k3 _ _ 8 (by omega), k2 _ 8 (by omega), k1 _ 8 (by omega)]; exact hh8
    · rw [k3 _ _ 16 (by omega), k2 _ 16 (by omega), k1 _ 16 (by omega)]; exact hh16
    · exact hEl' _
    · simp only [Tactic.rf]; rw [e9]; omega
  · -- past the last item
    have hn8 : (regs .x12).toNat * 16 < 2 ^ 63 := by omega
    refine exitB hp hL hk (by omega) hW h16 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hS1,
      by rw [(nX _ _).2.2.2.2, (nH _).2.2.2.2, m5]; exact hS2, hS8, (nX _ _).1, (nX _ _).2.1, (nX _ _).2.2.1,
      (nX _ _).2.2.2.1⟩ fun r => ⟨post_ok hwin hal ?_ ?_ ?_
      (.inr ⟨hP1', hP1, by rw [(nX _ _).2.2.2.2, (nH _).2.2.2.2, m5]; omega, hP8⟩) hn8, ?_⟩
    · rw [k30, k20, k10]; exact hh0
    · rw [k3 _ _ 8 (by omega), k2 _ 8 (by omega), k1 _ 8 (by omega)]; exact hh8
    · rw [k3 _ _ 16 (by omega), k2 _ 16 (by omega), k1 _ 16 (by omega)]; exact hh16
    · unfold vecPtr
      rw [show (BitVec.ofNat 64 Layouts.Vec.ptr : Word) = BitVec.ofNat 64 8 from rfl, k3 _ _ 8 (by omega),
        k2 _ 8 (by omega), k1 _ 8 (by omega), hh8]
      exact hEl' _

set_option rv_sym.heap true in
/-- **From instruction 100**: the sorted copy (`alloc` within the budget, `memcpy`) and the result's header, then
    the placing loop; or, with no items, the empty result. -/
theorem tail {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needM needP needH : Nat} (hn : 80 ≤ need) (hnA : 80 + needA ≤ need)
    (hnC : 80 + needM ≤ need) (hnP : 80 + needP ≤ need) (hnH : 80 + needH ≤ need)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top S : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostB env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hB : BufT env m (regs .x12) (regs .x11) 16)
    (hown : env.Owned m top (regs .x10) 24) (hwin : InWin env (regs .x10) 24) (hal8 : (regs .x10).toNat % 8 = 0)
    (hsr : top.toNat ≤ (regs .x10).toNat) (hfit : Fits env csBudget regs m) :
    ∀ R M, (CommonB env m top ret S regs R M ∧ R .x9 = regs .x11 ∧ R .x21 = regs .x13 ∧
      StartsAt 256 M S (plcG (keyOf m regs) (regs .x12).toNat 0)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  obtain ⟨⟨⟨-, -, -, -, -, -, -, -, -, -, -, hS1, hS2, hS8, hsl, hF, hSt, hcode⟩, hnB, hSB⟩, -, -, hst0⟩ := id hI
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have hS : S.toNat + 2056 < 2 ^ 64 := by omega
  unfold Fits csBudget at hfit
  have t80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := off rfl (by omega)
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by have := hown.2; omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by have := hown.2; omega)
  have hs : (regs .x12 <<< 4).toNat = 16 * (regs .x12).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rcases hB with h | ⟨-, h2, -⟩
    · rw [h]
    · unfold Env.Live at h2; omega
  rv_introT hI
  rv_symT hp stop [130, 174] with [hL] using [hal, hcp, hpb, hhe]
  · -- no items: the empty result
    have hn0 : (regs .x12).toNat = 0 := by rw [hc]; rfl
    obtain ⟨s1, f1, st1, c1, nx1, r0, r8, r16⟩ := hdr3 (v0 := 0#64) (v1 := 8#64) (v2 := 0#64) (by omega) hown hwin
      (fun b hb => hb) hI_24 hI_25 hI_26 ⟨hI_15, hI_16, hI_17, hI_18, hI_19, hI_20, hI_21, hI_22, hI_23⟩
    exact exitB hp hL hk (by omega) hW h16 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hI_12,
      by rw [nx1]; exact hI_13, hI_14, s1, f1, st1, c1⟩ fun r =>
      ⟨post_ok hwin hal8 (by rw [r0, hc]) r8 (by rw [r16, hc]) (.inl hn0) (by omega), fun c hc => by omega⟩
  · -- `alloc`'s `Fits`: the sorted copy's share of the budget
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hs]; omega
  all_goals
    have hn0 : (regs .x12).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq h)
    obtain ⟨a1, a2, a3⟩ : 0x10000000 ≤ (regs .x11).toNat ∧
        (regs .x11).toNat + (regs .x12).toNat * 16 ≤ (env.next m).toNat ∧ (regs .x11).toNat % 8 = 0 := by
      rcases hB with h | ⟨h1, h2, h3⟩
      · exact absurd h hn0
      · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
    have hn1 := hret1_14.1
    have hn2 := hret1_14.2.1
    clear hret1_19
  · -- `memcpy`'s ranges
    clear hst0 hfit hnB hSB hsr hI_27 hI_28
    rw [hs]
    refine .inr ⟨.inl ⟨by omega, by omega⟩, .inl (by omega), ?_, .inl (by omega)⟩
    rw [inWindow_iff]; omega
  · -- the placing loop from its first item
    clear hfit hnB hSB hI_27 hI_28
    have hF1 : env.Frame top (SretVecOut regs m) m m1 := Tactic.frame_callF hI_24 hret1_14 (by rw [t80]; omega)
    have hsl1 : Slots m1 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => keep1_1 a (BitVec.le_def.2 (by rw [t80]; omega)))
      ⟨hI_15, hI_16, hI_17, hI_18, hI_19, hI_20, hI_21, hI_22, hI_23⟩
    obtain ⟨s2, f2, st2, c2, nx2, r0, r8, r16⟩ := hdr3 (v0 := regs .x12) (v1 := r1 .x10) (v2 := 0#64) (by omega)
      hown hwin (fun b hb => hb) hF1 hret1_15 (hret1_20.trans hI_26) hsl1
    have hcout : ∀ b, CopyOut (updReg (Tactic.rf (r1 .x0) L.s3.hi (top + 18446744073709551536#64) (r1 .x3) (r1 .x4)
        (r1 .x5) (r1 .x6) (r1 .x7) (regs .x12) (regs .x11) (r1 .x10) (regs .x11) (regs .x12 <<< 4) (r1 .x13)
        (r1 .x14) (r1 .x15) (r1 .x16) (r1 .x17) S (regs .x10) (regs .x12 <<< 4) (r1 .x10)
        (regs .x11 + regs .x12 <<< 4) (regs .x13 <<< 61) (regs .x24) (regs .x25) (regs .x26) (regs .x27) (r1 .x28)
        (r1 .x29) (r1 .x30) (r1 .x31)) .x1 (L.base + 252#64))
        (((m1.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64) (r1 .x10)).setMem (regs .x10 + 16#64) 0#64) b →
        (r1 .x10).toNat ≤ b.toNat ∧ b.toNat < (r1 .x10).toNat + 16 * (regs .x12).toNat :=
      fun b hb => copyOut_in (by exact rfl) (by exact hs) hret1_17 hb
    have hn3 := hret3_14.1
    rw [nx2] at hn3
    have hF3 : env.Frame top (SretVecOut regs m) m m3 := f2.trans hret3_14 (by rw [t80]; omega) fun b hb =>
      Or.inr (Or.inl ⟨by have := hcout b hb; omega, by have := hcout b hb; omega⟩)
    have hsl3 : Slots m3 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => keep3_1 a (BitVec.le_def.2 (by rw [t80]; omega)) fun hb => by
        have := hcout a hb; omega) s2
    have hk3 : ∀ a : Word, ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24) →
        MachineState.getMem m3 a = _ := fun a ha => keep3_2 a
      (by rw [nx2]; rcases hown.1 with h | h <;> [exact .inl (by omega); exact .inr (by rw [t80]; omega)])
      fun hb => by have := hcout a hb; rcases hown.1 with h | h <;> omega
    obtain ⟨s4, f4, st4, c4, nx4⟩ := out_store (v := regs .x12) (b := regs .x10 + 16#64) (by omega)
      ⟨by omega, by simp only [Layouts.Vec.byteSize]; omega⟩ (Runtime.MemsetT.InWin.sub hwin (by omega) (by omega))
      (by rcases hown.1 with h | h <;> omega) hF3 hret3_15 (by rw [hret3_19, c2]) hsl3
    have q0 : MachineState.getMem (MachineState.setMem m3 (regs .x10 + 16#64) (regs .x12)) (regs .x10) = regs .x12 := by
      rw [MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
        hk3 _ ⟨by omega, by omega⟩, r0]
    have q8 : MachineState.getMem (MachineState.setMem m3 (regs .x10 + 16#64) (regs .x12)) (regs .x10 + 8#64) =
        r1 .x10 := by
      rw [MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
        hk3 _ ⟨by omega, by omega⟩, r8]
    have sA : StartsAt 256 m1 S (plcG (keyOf m regs) (regs .x12).toNat 0) :=
      hst0.keep fun b hb => keep1_2 _ (.inl (by rw [addr_toNat hS hb]; omega))
    have hx10 : S.toNat + 2056 ≤ (regs .x10).toNat := by omega
    have sB := ((sA.store_ne hS (a := regs .x10) (v := regs .x12) (.inr hx10)).store_ne hS (a := regs .x10 + 8#64)
      (v := r1 .x10) (.inr (by rw [e8]; omega))).store_ne hS (a := regs .x10 + 16#64) (v := 0#64)
      (.inr (by rw [e16]; omega))
    have sC : StartsAt 256 m3 S (plcG (keyOf m regs) (regs .x12).toNat 0) :=
      sB.keep fun b hb => keep3_2 _ (.inl (by rw [nx2, addr_toNat hS hb]; omega)) fun hb' => by
        have := hcout _ hb'; rw [addr_toNat hS hb] at this; omega
    have sD := sC.store_ne hS (a := regs .x10 + 16#64) (v := regs .x12) (.inr (by rw [e16]; omega))
    have hPn : (r1 .x10).toNat + 16 * (regs .x12).toNat < 2 ^ 32 := by omega
    have hIn : (regs .x11).toNat + 16 * (regs .x12).toNat < 2 ^ 32 := by omega
    have hd : ∀ c, c < (regs .x12).toNat → ∀ d, d ≤ 8 → d % 8 = 0 →
        (MachineState.setMem m3 (regs .x10 + 16#64) (regs .x12)).getMem (r1 .x10 + BitVec.ofNat 64 (16 * c + d)) =
          m.getMem (regs .x11 + BitVec.ofNat 64 (16 * c + d)) := by
      intro c hc d hd8 hd0
      have eP : (r1 .x10 + BitVec.ofNat 64 (16 * c + d)).toNat = (r1 .x10).toNat + (16 * c + d) :=
        toNat_add_ofNat (by omega)
      have eI : (regs .x11 + BitVec.ofNat 64 (16 * c + d)).toNat = (regs .x11).toNat + (16 * c + d) :=
        toNat_add_ofNat (by omega)
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eP, e16]; omega)),
        dword_of_bytes (m := ((m1.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64) (r1 .x10)).setMem
          (regs .x10 + 16#64) 0#64) (b := regs .x11 + BitVec.ofNat 64 (16 * c + d))
          (by rw [eP]; omega) (by rw [eI]; omega) fun k hk => by
            rw [BitVec.add_assoc, BitVec.add_assoc, add_ofNat]
            exact hret3_17 _ (by rw [hs]; omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eI, e16]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eI, e8]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eI]; omega)),
        keep1_2 _ (.inl (by rw [eI]; omega))]
      exact item_keep hI_24 hsr (by omega) hnx (by rw [eI]; omega)
    refine loop3 (S := S) (P := r1 .x10) hp hL hn hnP hpb hk hstop hstk hnx hW h16 ⟨a1, by omega, a3⟩ hown hwin hal8
      hsr ((regs .x12).toNat - 1) _ _
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hI_12, by rw [nx4]; omega, hI_14, s4, f4, st4, c4⟩, rfl,
        rfl, by omega, by rw [nx4]; omega, hret1_17, q0, q8, MachineState.getMem_setMem_eq, by omega, ?_, 0,
        by omega, by simp only [Tactic.rf]; omega, sD⟩
    intro c hc
    refine ⟨c, hc, ?_, ?_⟩
    · have := hd c hc 0 (by omega) (by omega)
      rw [Nat.add_zero] at this
      exact this
    · have hc8 : r1 .x10 + BitVec.ofNat 64 (16 * c) + 8#64 = r1 .x10 + BitVec.ofNat 64 (16 * c + 8) := by
        rw [BitVec.add_assoc, add_ofNat]
      have hi8 : regs .x11 + BitVec.ofNat 64 (16 * c) + 8#64 = regs .x11 + BitVec.ofNat 64 (16 * c + 8) := by
        rw [BitVec.add_assoc, add_ofNat]
      unfold itemH
      rw [hc8, hi8]
      exact half_of_dword (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
        (hd c hc 8 (by omega) (by omega))

set_option rv_sym.heap true in
/-- **This `counting_sort` never aborts**, with 80 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needS needM needP needH : Nat} (hnA : 80 + needA ≤ need) (hnS : 80 + needS ≤ need)
    (hnC : 80 + needM ≤ need) (hnP : 80 + needP ≤ need) (hnH : 80 + needH ≤ need)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hms : MemsetSpecT env p L.memset.idx needS)
    (hcp : MemcpySpecT env p L.memcpy.idx needM) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hhe : Aborts env p L.handleError.idx needH) : SpecB env p i need := by
  rv_autoT hp stop [62, 88] with [hL] using [hal, hms, hhe]
  · -- `alloc`'s `Fits`: the `starts` block's share of the budget
    have h : (env.next m).toNat + (16 * (regs .x12).toNat + 2070) ≤ env.heapEnd.toNat := hpre_12
    simp only [Fits, allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    have h2056 : (2056#64 : Word).toNat = 2056 := rfl
    rw [h2056]
    obtain ⟨-, -, hn0, -, -⟩ := saved_ok (out := SretVecOut regs m) (ret := ret) (regs := regs)
      (show env.stackLimit.toNat + 80 ≤ top.toNat by omega) hpre_5 hpre_4
    simp only [saved] at hn0
    rw [hn0]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (by decide) (Nat.le_add_left 2070 _)) _) h
  all_goals
    have hlay := env.layout
    rw [hpre_2] at hpre_6
    have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
    obtain ⟨hF0, hS0, hn0, hsl0, hc0⟩ := saved_ok (out := SretVecOut regs m) (ret := ret) (regs := regs) hlim hpre_5
      hpre_4
    simp only [saved] at hF0 hS0 hn0 hsl0 hc0
    have t80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := off rfl (by omega)
    have h2056 : (2056#64 : Word).toNat = 2056 := rfl
    rw [h2056] at hret1_18
    have hW1 := hpre_14.heapEnd_le
    have hge := hpre_14.next_ge
    have hn1 := hret1_14.1
    have hn2 := hret1_14.2.1
    have hF1 := Tactic.frame_callF hF0 hret1_14 (by rw [t80]; omega)
    have hsl1 : Slots m1 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => keep1_1 a (BitVec.le_def.2 (by rw [t80]; omega))) hsl0
    have hcout : ∀ b, CopyOut (updReg (Tactic.rf (r1 .x0) L.s1.hi (top + 18446744073709551536#64) (r1 .x3) (r1 .x4)
        (r1 .x5) (r1 .x6) (r1 .x7) (regs .x12) (regs .x11) (r1 .x10) (0#64) (2056#64) (r1 .x13) (r1 .x14) (r1 .x15)
        (r1 .x16) (r1 .x17) (r1 .x10) (regs .x10) (2056#64) (regs .x13) (regs .x22) (regs .x23) (regs .x24)
        (regs .x25) (regs .x26) (regs .x27) (r1 .x28) (r1 .x29) (r1 .x30) (r1 .x31)) .x1 (L.base + 100#64)) m1 b →
        (r1 .x10).toNat ≤ b.toNat ∧ b.toNat < (r1 .x10).toNat + 2056 :=
      fun b hb => copyOut_in (by exact rfl) (by exact h2056) hret1_17 hb
    have hn3 := hret3_14.1
    have hF3 := hF1.trans hret3_14 (by rw [t80]; omega) fun b hb =>
      Or.inr (Or.inl ⟨by have := hcout b hb; omega, by have := hcout b hb; omega⟩)
    have hsl3 : Slots m3 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => keep3_1 a (BitVec.le_def.2 (by rw [t80]; omega)) fun hb => by
        have := hcout a hb; omega) hsl1
    have hc3 := hret3_19.trans (hret1_20.trans hc0)
    have hB : BufT env m (regs .x12) (regs .x11) 16 := hpre_10
    have hown : env.Owned m top (regs .x10) 24 := ⟨hpre_6, hpre_7⟩
    have hsr : top.toNat ≤ (regs .x10).toNat := by rw [← hpre_2]; exact hpre_11
    have hS7 : (r1 .x10).toNat ≤ (env.next m).toNat + 7 := by
      have h19 := hret1_19
      simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, h2056] at h19
      omega
    clear hret1_19
    have hS64 : (r1 .x10).toNat + 2056 < 2 ^ 64 := by omega
    have hnx3 : env.next m3 = env.next m1 := by
      have hnal := hpre_14.nextAddr_aligned
      unfold Env.next
      refine getMem_eq_of_bytes hnal fun k hk => hret3_18 _ fun hr => ?_
      have hk' : (env.nextAddr + BitVec.ofNat 64 k).toNat = env.nextAddr.toNat + k := toNat_add_lt (by omega)
      unfold InRange at hr
      rw [hk', h2056] at hr
      omega
    have hz : StartsAt 256 m3 (r1 .x10) (fun _ => 0) :=
      starts_zero hret1_17 hS64 fun k hk => (hret3_17 k (by rw [h2056]; exact hk)).trans rfl
    have hfin := tail (S := r1 .x10) hp hL (by omega) hnA hnC hnP hnH hal hcp hpb hhe hk hstop hpre_3 hpre_5 hpre_14
      hpre_13 hB hown hpre_8 hpre_9 hsr hpre_12
    have h2 := loop2 hp hL (by omega) hpre_3 hpre_14 hfin
    have hS2 : (r1 .x10).toNat + 2056 ≤ (env.next m3).toNat := by omega
  · -- no items: the prefix sums
    have hn0 : (regs .x12).toNat = 0 := by rw [hc]; rfl
    exact h2 255 _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hret1_16, hS2, hret1_17, hsl3, hF3,
      hret3_15, hc3⟩, by rw [hnx3]; omega, hS7⟩, rfl, rfl, rfl, 0, rfl,
      by simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)], hz.congr fun c _ => by simp [hn0, preG, below, cnt]⟩
  · -- the counting loop from its first item
    have hn0' : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    have hB' := hB.resolve_left hn0'
    unfold Env.Live at hB'
    exact loop1 hp hL (by omega) hpre_3 hpre_5 hpre_14 ⟨hB'.1, by omega, hB'.2.2⟩ hsr (h2 255)
      ((regs .x12).toNat - 1) _ _
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hret1_16, hS2, hret1_17, hsl3, hF3, hret3_15, hc3⟩,
        by rw [hnx3]; omega, hS7⟩, rfl, rfl, rfl, 0, by omega, by simp only [Tactic.rf]; omega,
        hz.congr fun c _ => by simp [cntG, cnt]⟩

/-- `PreB` at the heap end `hE = NEXT + csBudget`: the result's slot on the stack, so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + csBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hp, hw, ha, hb⟩, hsr, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  refine ⟨⟨hp, Runtime.WinB.InWin.lower hw (.inr (by rw [ht] at hsr; omega)) hn (by omega), ha, hb⟩, hsr, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

end Rv64mc.Proof.Bytecode.CountingSortPairsB

/-- info: 'Rv64mc.Proof.Bytecode.CountingSortPairsB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.CountingSortPairsB.total
