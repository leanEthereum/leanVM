/-
  Rv64mc.Proof.Layout.ColumnKappasVals

  The values `column_kappas` computes, and what each step of it keeps of them. `kapsOf` is `Model.columnKappasRust`
  over the tables' opcodes (`columnKappasRust_eq`): the five leading kappas, then each table's height repeated its
  width. The result's vector, at `ColumnKappasT`'s header `top - 152`, holds the kappas so far (`Res`); a table's
  scratch vector `vec![h; w]` holds `w` copies of its height (`Rep`). They are kept by a call that writes nothing
  below `NEXT` but a header (`res_frame`, `rep_frame`), by `reserve` of the result (`res_grown`), extended by
  `memcpy` of the scratch words and the length's store (`res_copy`), and read back at `sret` (`res_sret`). The
  words of `TABLE_WIDTHS` are `Model.tableWidthsRust`'s (`width_val`); a word whose bytes are zero is zero
  (`getMem_zero`).

  ## Main definitions

  * `kapsOf`, `Res`, `Rep`

  ## Main results

  * `columnKappasRust_eq`, `kapsOf_take_succ`, `res_keep`, `res_frame`, `res_store`, `rep_store`, `rep_frame`,
    `res_grown`, `res_copy`, `res_init`, `res_sret`, `width_val`, `getMem_zero`, `entry_keep`
-/

import Rv64mc.Proof.Layout.ColumnKappasT
import Rv64mc.Proof.Runtime.GrownWords
import Rv64mc.Spec.Layout.Repr

namespace Rv64mc.Proof.Layout.ColumnKappasVals

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.ColumnKappasT (RV MemOk)
open Rv64mc.Gen.Verifier.Layout.ColumnKappas (d_c48_a47cc263_words)

/-! ## The Model -/

/-- **The kappas** of the tables with opcodes `ops`, after the five leading ones. -/
def kapsOf (lm lb ks : Nat) (hs ops : List Nat) : List Nat :=
  ops.foldl (fun acc o => acc ++ List.replicate (Model.tableWidthsRust.getD o 0) (hs.getD o 0)) [lm, lm, lm, lb, ks]

theorem columnKappasRust_eq (ts : List Model.TableRust) (lm lb : Nat) (hs : List Nat) :
    Model.columnKappasRust ts lm lb hs =
      kapsOf lm lb ((Model.keccakShapeOf hs).logSteps + 6) hs (ts.map (·.opcode)) := by
  unfold Model.columnKappasRust kapsOf
  dsimp only
  rw [List.foldl_map]
  have e : (Model.keccakShapeOf hs).slotBits = 6 := by
    rw [Model.keccakShapeOf, Model.keccakDepthRust, Model.slotBits_twelve, Model.qkeccakSlotBits_eq]
  rw [e]
  rfl

theorem kapsOf_take_succ (lm lb ks : Nat) (hs ops : List Nat) {j : Nat} (hj : j < ops.length) :
    kapsOf lm lb ks hs (ops.take (j + 1)) =
      kapsOf lm lb ks hs (ops.take j) ++ List.replicate (Model.tableWidthsRust.getD ops[j] 0) (hs.getD ops[j] 0) := by
  unfold kapsOf
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append]
  rfl

theorem kapsOf_take_length (lm lb ks : Nat) (hs ops : List Nat) :
    kapsOf lm lb ks hs (ops.take ops.length) = kapsOf lm lb ks hs ops := by
  rw [List.take_length]

/-! ## Words -/

/-- **A doubleword whose eight bytes are zero is zero**, at an aligned address. -/
theorem getMem_zero {m : MachineState} {a : Word} (ha : a.toNat % 8 = 0)
    (h : ∀ k, k < 8 → m.getByte (a + BitVec.ofNat 64 k) = 0#8) : m.getMem a = 0#64 :=
  eq_of_forall_extractByte fun k hk => by
    rw [← getByte_aligned ha hk, h k hk]
    interval_cases k <;> rfl

/-- **`TABLE_WIDTHS[op]`** is `Model.tableWidthsRust`'s. -/
theorem width_val {env : Env} {M : MachineState} {D : DataRef}
    (hdata : DataRef.InData env [(D, d_c48_a47cc263_words)]) (hS : env.Static M) {op : Word} (hop : op.toNat < 6) :
    M.getMem (D.hi + D.lo + op <<< 3) = BitVec.ofNat 64 (Model.tableWidthsRust.getD op.toNat 0) := by
  have e : op <<< 3 = BitVec.ofNat 64 (8 * op.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  have hl : d_c48_a47cc263_words.length = 6 := rfl
  rw [e, (hdata.words (List.mem_singleton_self _)).get hS op.toNat (by rw [hl]; omega)]
  rcases (by omega : op.toNat = 0 ∨ op.toNat = 1 ∨ op.toNat = 2 ∨ op.toNat = 3 ∨ op.toNat = 4 ∨ op.toNat = 5) with
    h | h | h | h | h | h <;> simp only [h] <;> rfl

/-- **What `column_kappas` leaves of the caller's memory below `NEXT`**: every word apart from `sret`. -/
theorem entry_keep {env : Env} {m M : MachineState} {top ret a : Word} {regs : Reg → Word}
    (hM : MemOk env m top ret regs M) (ha : a.toNat < (env.next m).toNat)
    (hs : a.toNat < (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ a.toNat) : M.getMem a = m.getMem a :=
  hM.2.1.getMem_below_next (by have := hM.2.1.1; have := hM.2.1.2.1; omega) ha fun h => by
    unfold SretVecOut InRange Layouts.Vec.byteSize at h; omega

/-! ## The result -/

theorem es {top : Word} {c : Word} {k : Nat} (hc : c.toNat + k = 2 ^ 64) (hk : k ≤ top.toNat) :
    (top + c).toNat = top.toNat - k :=
  Runtime.CloneT.toNat_add_neg hc hk

theorem elem_toNat {P : Word} {j c : Nat} (hj : j < c) (hb : P.toNat + 8 * c < 2 ^ 64) :
    (P + BitVec.ofNat 64 (8 * j)).toNat = P.toNat + 8 * j :=
  toNat_add_ofNat (by omega)

/-- **The kappas `L`** in the result's vector at `top - 152`: its length word `|L|`, element `j` the word `L[j]`. -/
def Res (M : MachineState) (top : Word) (L : List Nat) : Prop :=
  (M.getMem (top + 18446744073709551480#64)).toNat = L.length ∧
    ∀ j (h : j < L.length),
      M.getMem (M.getMem (top + 18446744073709551472#64) + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 L[j]

/-- **`n` copies of `v`** from `s`. -/
def Rep (M : MachineState) (s : Word) (n : Nat) (v : Word) : Prop :=
  ∀ j, j < n → M.getMem (s + BitVec.ofNat 64 (8 * j)) = v

theorem rv_bound {env : Env} {m M : MachineState} {top : Word} (hV : RV env m top M) :
    (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551464#64)).toNat <
      2 ^ 64 := by
  have := (env.next M).isLt; have := hV.2.2.2.2.1; omega

/-- **`Res` kept** by a memory that agrees on the header and on every heap word below `NEXT`. -/
theorem res_keep {env : Env} {m M M' : MachineState} {top : Word} {L : List Nat} (hV : RV env m top M)
    (hB : Res M top L)
    (h2 : M'.getMem (top + 18446744073709551472#64) = M.getMem (top + 18446744073709551472#64))
    (h3 : M'.getMem (top + 18446744073709551480#64) = M.getMem (top + 18446744073709551480#64))
    (hk : ∀ a : Word, 0x10000000 ≤ a.toNat → a.toNat + 8 ≤ (env.next M).toNat → M'.getMem a = M.getMem a) :
    Res M' top L := by
  have hb := rv_bound hV
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hV
  obtain ⟨b1, b2⟩ := hB
  refine ⟨by rw [h3]; exact b1, fun j hj => ?_⟩
  have e := elem_toNat (j := j) (by omega) hb
  rw [h2, hk _ (by omega) (by omega)]
  exact b2 j hj

/-- A call's frame keeps every heap word below `NEXT` outside `out`, which misses the heap. -/
theorem frame_heap {env : Env} {M M' : MachineState} {t : Word} {out : Word → Prop}
    (hF : env.Frame t out M M') (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hout : ∀ a : Word, out a → env.heapEnd.toNat ≤ a.toNat) :
    ∀ a : Word, a.toNat + 8 ≤ (env.next M).toNat → M'.getMem a = M.getMem a := by
  have hlay := env.layout
  refine fun a ha2 => hF.2.2 a fun hw => ?_
  rcases hw with ⟨h1, -⟩ | ⟨h1, -⟩ | h1 | h1
  · omega
  · omega
  · rw [h1] at ha2; omega
  · have := hout a h1; omega

theorem res_frame {env : Env} {m M M' : MachineState} {top t : Word} {out : Word → Prop} {L : List Nat}
    (hV : RV env m top M) (hB : Res M top L) (hF : env.Frame t out M M')
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat) (hout : ∀ a : Word, out a → env.heapEnd.toNat ≤ a.toNat)
    (h2 : M'.getMem (top + 18446744073709551472#64) = M.getMem (top + 18446744073709551472#64))
    (h3 : M'.getMem (top + 18446744073709551480#64) = M.getMem (top + 18446744073709551480#64)) :
    Res M' top L :=
  res_keep hV hB h2 h3 fun a _ ha => frame_heap hF hnM hout a ha

theorem rep_frame {env : Env} {M M' : MachineState} {t s v : Word} {n : Nat} {out : Word → Prop}
    (hR : Rep M s n v) (hS : s.toNat + 8 * n ≤ (env.next M).toNat) (hF : env.Frame t out M M')
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat) (hout : ∀ a : Word, out a → env.heapEnd.toNat ≤ a.toNat) :
    Rep M' s n v := fun j hj => by
  have := (env.next M).isLt
  rw [frame_heap hF hnM hout _ (by rw [elem_toNat hj (by omega)]; omega)]
  exact hR j hj

/-- **A store past the result's buffer keeps `Res`**, the store in the heap. -/
theorem res_store {env : Env} {m M : MachineState} {top a v : Word} {L : List Nat}
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hV : RV env m top M) (hB : Res M top L)
    (ha1 : (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551464#64)).toNat ≤
      a.toNat) (ha2 : a.toNat < env.heapEnd.toNat) :
    Res (M.setMem a v) top L := by
  have hlay := env.layout
  have hb := rv_bound hV
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hV
  obtain ⟨b1, b2⟩ := hB
  have e136 := es (top := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega)
  have e144 := es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  have g144 : (M.setMem a v).getMem (top + 18446744073709551472#64) = M.getMem (top + 18446744073709551472#64) :=
    MachineState.getMem_setMem_ne (ne _ _ (by omega))
  refine ⟨by rw [MachineState.getMem_setMem_ne (ne _ _ (by omega))]; exact b1, fun j hj => ?_⟩
  have e := elem_toNat (j := j) (c := (M.getMem (top + 18446744073709551464#64)).toNat) (by omega) hb
  rw [g144, MachineState.getMem_setMem_ne (ne _ _ (by omega))]
  exact b2 j hj

/-- **One more copy**: the store of `v` at word `i` from `s`. -/
theorem rep_store {M : MachineState} {s a v : Word} {i : Nat} (hR : Rep M s i v) (ha : a.toNat = s.toNat + 8 * i)
    (hb : s.toNat + 8 * (i + 1) < 2 ^ 64) : Rep (M.setMem a v) s (i + 1) v := fun j hj => by
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  have e := elem_toNat (P := s) (j := j) (c := i + 1) hj hb
  by_cases hji : j < i
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by omega))]; exact hR j hji
  · rw [show s + BitVec.ofNat 64 (8 * j) = a from BitVec.eq_of_toNat_eq (by rw [e, ha]; omega),
      MachineState.getMem_setMem_eq]

/-- **`reserve` of the result keeps `Res`** in its new buffer, the length kept. -/
theorem res_grown {env : Env} {m M M' : MachineState} {top : Word} {L : List Nat} {need : Nat}
    (hV : RV env m top M) (hB : Res M top L)
    (hG : Grown env M M' (top + 18446744073709551464#64) need 8)
    (hneed : (M.getMem (top + 18446744073709551464#64)).toNat ≤ need) (hV' : RV env m top M')
    (h3 : M'.getMem (top + 18446744073709551480#64) = M.getMem (top + 18446744073709551480#64)) :
    Res M' top L := by
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hV
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hV'
  obtain ⟨b1, b2⟩ := hB
  have hN := (env.next M).isLt
  have hN' := (env.next M').isLt
  have g1 := hG.1
  simp only [ColumnKappasT.cap_at] at g1
  refine ⟨by rw [h3]; exact b1, fun j hj => ?_⟩
  have hw := Runtime.GrownWords.Grown.word (o := 8 * j) hG (by rw [ColumnKappasT.ptr_at]; exact v6)
    (by rw [ColumnKappasT.ptr_at]; exact w6) (by omega) (by rw [ColumnKappasT.cap_at]; omega)
    (by rw [ColumnKappasT.ptr_at, ColumnKappasT.cap_at]; omega)
    (by rw [ColumnKappasT.ptr_at, ColumnKappasT.cap_at]; omega)
  rw [ColumnKappasT.ptr_at] at hw
  rw [hw]
  exact b2 j hj

/-- **`memcpy` of the scratch's `n` words into the result's spare room, then the length's store**: the kappas
    extended by the `n` copies. -/
theorem res_copy {env : Env} {m M m1 : MachineState} {top s v : Word} {L : List Nat} {n : Nat} {h : Nat}
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hV : RV env m top M) (hB : Res M top L) (hR : Rep M s n (BitVec.ofNat 64 h))
    (hs1 : 0x10000000 ≤ s.toNat) (hs2 : s.toNat + 8 * n ≤ (env.next M).toNat) (hs3 : s.toNat % 8 = 0)
    (hroom : (M.getMem (top + 18446744073709551480#64)).toNat + n ≤ (M.getMem (top + 18446744073709551464#64)).toNat)
    (hcp : ∀ k, k < 8 * n →
      m1.getByte (M.getMem (top + 18446744073709551472#64) + M.getMem (top + 18446744073709551480#64) <<< 3 +
        BitVec.ofNat 64 k) = M.getByte (s + BitVec.ofNat 64 k))
    (hfr : ∀ b, ¬ InRange (M.getMem (top + 18446744073709551472#64) + M.getMem (top + 18446744073709551480#64) <<< 3)
      (8 * n) b → (0x10000000 ≤ b.toNat ∧ b.toNat < env.heapEnd.toNat) → m1.getByte b = M.getByte b)
    (h2 : m1.getMem (top + 18446744073709551472#64) = M.getMem (top + 18446744073709551472#64))
    (hv : v.toNat = (M.getMem (top + 18446744073709551480#64)).toNat + n) :
    Res (m1.setMem (top + 18446744073709551480#64) v) top (L ++ List.replicate n h) := by
  have hlay := env.layout
  have hb := rv_bound hV
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hV
  obtain ⟨b1, b2⟩ := hB
  have e136 := es (top := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega)
  have e144 := es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  have hl3 : (M.getMem (top + 18446744073709551480#64) <<< 3).toNat =
      8 * (M.getMem (top + 18446744073709551480#64)).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have eD : (M.getMem (top + 18446744073709551472#64) + M.getMem (top + 18446744073709551480#64) <<< 3).toNat =
      (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551480#64)).toNat := by
    rw [BitVec.toNat_add, hl3]; omega
  have g144 : (m1.setMem (top + 18446744073709551480#64) v).getMem (top + 18446744073709551472#64) =
      M.getMem (top + 18446744073709551472#64) := by
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), h2]
  refine ⟨by rw [MachineState.getMem_setMem_eq, hv, b1]; simp, fun j hj => ?_⟩
  rw [g144]
  simp only [List.length_append, List.length_replicate] at hj
  have e := elem_toNat (j := j) (c := (M.getMem (top + 18446744073709551464#64)).toNat) (by omega) hb
  have ha8 : (M.getMem (top + 18446744073709551472#64) + BitVec.ofNat 64 (8 * j)).toNat % 8 = 0 := by
    rw [e]; omega
  rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [e]; omega))]
  have ek : ∀ q : Word, ∀ o k : Nat, q.toNat + o + k < 2 ^ 64 →
      q + BitVec.ofNat 64 o + BitVec.ofNat 64 k = q + BitVec.ofNat 64 (o + k) := fun q o k hq => by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega),
      toNat_add_ofNat (by omega)]
    omega
  by_cases hjl : j < L.length
  · rw [List.getElem_append_left hjl, ← b2 j hjl]
    refine Runtime.GrownWords.getMem_eq_of_getByte ha8 ha8 fun k hk => hfr _ ?_ ?_
    · unfold InRange; rw [toNat_add_ofNat (by rw [e]; omega), e, eD]; omega
    · rw [toNat_add_ofNat (by rw [e]; omega), e]; omega
  · have hjl' : j - L.length < n := by omega
    rw [List.getElem_append_right (by omega), List.getElem_replicate, ← hR (j - L.length) hjl']
    refine Runtime.GrownWords.getMem_eq_of_getByte ha8
      (by rw [elem_toNat hjl' (by omega)]; omega) fun k hk => ?_
    have h1 := hcp (8 * (j - L.length) + k) (by omega)
    have ea : M.getMem (top + 18446744073709551472#64) + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 k =
        M.getMem (top + 18446744073709551472#64) + M.getMem (top + 18446744073709551480#64) <<< 3 +
          BitVec.ofNat 64 (8 * (j - L.length) + k) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat (by rw [e]; omega), e, toNat_add_ofNat (by rw [eD]; omega), eD]
      omega
    rw [ea, h1, ek _ _ _ (by omega)]

/-- **The result's first block**: the five leading kappas at the fresh block `P`, its header written. -/
theorem res_init {env : Env} {M : MachineState} {top P v0 v1 v2 : Word} {lm lb ks : Nat}
    (h0 : v0 = BitVec.ofNat 64 lm) (h1 : v1 = BitVec.ofNat 64 lb) (h2 : v2 = BitVec.ofNat 64 ks)
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hP2 : P.toNat + 40 ≤ env.heapEnd.toNat) :
    Res ((((((((M.setMem P v0).setMem (P + 8#64) v0).setMem (P + 16#64) v0).setMem (P + 24#64) v1).setMem
      (P + 32#64) v2).setMem (top + 18446744073709551464#64) 5#64).setMem (top + 18446744073709551472#64) P).setMem
      (top + 18446744073709551480#64) 5#64) top [lm, lm, lm, lb, ks] := by
  subst h0 h1 h2
  have hlay := env.layout
  have e152 := es (top := top) (c := 18446744073709551464#64) (k := 152) rfl (by omega)
  have e144 := es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have e136 := es (top := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  have ek : ∀ k : Nat, k ≤ 32 → (P + BitVec.ofNat 64 k).toNat = P.toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  refine ⟨by rw [MachineState.getMem_setMem_eq]; rfl, fun j hj => ?_⟩
  have r144 : ((((((((M.setMem P (BitVec.ofNat 64 lm)).setMem (P + 8#64) (BitVec.ofNat 64 lm)).setMem (P + 16#64)
      (BitVec.ofNat 64 lm)).setMem (P + 24#64) (BitVec.ofNat 64 lb)).setMem (P + 32#64)
      (BitVec.ofNat 64 ks)).setMem (top + 18446744073709551464#64) 5#64).setMem (top + 18446744073709551472#64)
      P).setMem (top + 18446744073709551480#64) 5#64).getMem (top + 18446744073709551472#64) = P := by
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
  rw [r144]
  simp only [List.length_cons, List.length_nil] at hj
  have ej : (P + BitVec.ofNat 64 (8 * j)).toNat = P.toNat + 8 * j := toNat_add_ofNat (by omega)
  rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
    MachineState.getMem_setMem_ne (ne _ _ (by omega))]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.mul_zero, BitVec.add_zero]
    repeat rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [ek _ (by omega)]; omega))]
    rw [MachineState.getMem_setMem_eq]; rfl
  · repeat rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [ek _ (by omega), ek _ (by omega)]; omega))]
    rw [MachineState.getMem_setMem_eq]; rfl
  · repeat rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [ek _ (by omega), ek _ (by omega)]; omega))]
    rw [MachineState.getMem_setMem_eq]; rfl
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [ek _ (by omega), ek _ (by omega)]; omega)),
      MachineState.getMem_setMem_eq]; rfl
  · rw [MachineState.getMem_setMem_eq]; rfl

/-- **The result's three stores keep the kappas**, at a slot the caller owns: as `UsizesAt` at the pointer. -/
theorem res_sret {env : Env} {m M : MachineState} {top s : Word} {L : List Nat} {v0 v1 v2 : Word}
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hV : RV env m top M) (hB : Res M top L) (hown : env.Owned m top s 24) :
    Spec.Layout.UsizesAt (((M.setMem s v0).setMem (s + 8#64) v1).setMem (s + 16#64) v2)
      (M.getMem (top + 18446744073709551472#64)) L := by
  have hb := rv_bound hV
  obtain ⟨v1', v2', v3, v4, v5, v6⟩ := hV
  obtain ⟨b1, b2⟩ := hB
  have hlay := env.layout
  have h24 := hown.2
  have e8 : (s + 8#64).toNat = s.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (s + 16#64).toNat = s.toNat + 16 := toNat_add_ofNat (by omega)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  refine ⟨by simp only [List.length_map]; omega, fun k hk => ?_⟩
  simp only [List.length_map] at hk
  have e := elem_toNat (j := k) (c := (M.getMem (top + 18446744073709551464#64)).toNat) (by omega) hb
  have hsep : ∀ d, d ≤ 16 → (M.getMem (top + 18446744073709551472#64) + BitVec.ofNat 64 (8 * k)).toNat ≠ s.toNat + d :=
    fun d hd => by rcases hown.1 with h | h <;> omega
  rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [e16]; exact hsep 16 (by omega))),
    MachineState.getMem_setMem_ne (ne _ _ (by rw [e8]; exact hsep 8 (by omega))),
    MachineState.getMem_setMem_ne (ne _ _ (by simpa using hsep 0 (by omega))), List.getElem_map]
  exact b2 k hk

end Rv64mc.Proof.Layout.ColumnKappasVals
