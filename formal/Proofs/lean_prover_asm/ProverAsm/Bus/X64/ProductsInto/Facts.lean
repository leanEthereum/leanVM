module

public import ProverAsm.Bus.X64.ProductsInto.Defs
public import ProverAsm.Bus.X64.ProductsInto.Cuts
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Model.Gkr.Products.Levels

/-!
# `gkr::products_into`: what its cuts carry

- the memory the function may change (`W`): the stack below the entry's RSP and the output slice;
  `Mem` that memory is as at the entry elsewhere;
- the outer memory (`Out`, for `At2`): the stack below the frame; the output slice is the frame's
  heap part (`Hout`);
- the local area's base (`LocOk`): 64-aligned, at most 63 bytes below the frame's 48;
- bytes: the input's (`inByte`), an element's, an `F192x8`'s;
- the rows of the output written (`RowsOk`).
-/

namespace ProverAsm.Bus.X64.ProductsInto

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-! ## Memory -/

/-- The table's address. -/
abbrev tblAddr [Kraken.Labels] : BitVec 64 := (Kraken.label! ".LCPI308_0").toBitVec

/-- The kernel's table's address. -/
abbrev ktblAddr [Kraken.Labels] : BitVec 64 := (Kraken.label! kernelTable.1).toBitVec

/-- The table's word `i` at the entry. -/
def tblWord [Kraken.Labels] (m0 : MachineData) (i : Nat) : BitVec 64 :=
  BitVec.ofInt 64 (Int.ofBytes ((List.range 8).map fun j =>
    (m0.dmem.get? (tblAddr + BitVec.ofNat 64 (8 * i + j))).getD 0))

/-- The stack below the frame: `At2`'s outer memory. -/
def Out (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 48) a

/-- The output slice. -/
def outR (cur : List E) (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (reg m0 .rdx) (24 * (cur.length / 4)) a

/-- The frame's heap part: the output slice. -/
def Hout (cur : List E) (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ => outR cur m0

/-- The memory the function may change: the stack below the entry's RSP and the output slice. -/
def W (S : Nat) (cur : List E) (m0 : MachineData) (a : BitVec 64) : Prop :=
  scratch m0 S a ∨ outR cur m0 a

/-- Memory as at the entry outside `W`. -/
def Mem (S : Nat) (cur : List E) (m0 : MachineData) (d : MachineData) : Prop :=
  SameOutside m0.dmem d.dmem (W S cur m0)

/-- The local area's base: 64-aligned, its 3584 bytes below the frame's 48, at most 63 bytes
lower. -/
def LocOk (m0 : MachineData) (l : BitVec 64) : Prop :=
  l.toNat % 64 = 0 ∧ l.toNat + 3632 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat ≤ l.toNat + 3695

/-- The bytes `[b, b + n)`, `b + n` not wrapping. -/
def RangeIn (b : BitVec 64) (n : Nat) (R : BitVec 64 → Prop) : Prop :=
  ∀ a : BitVec 64, b.toNat ≤ a.toNat → a.toNat < b.toNat + n → R a

/-! ## Bytes -/

/-- The input's bytes. -/
def inByte (cur : List E) (q : Nat) : UInt8 := (cur.flatMap E.toBytes).getD q 0

/-- Limb `k` of `x` as a word. -/
def limbW (x : E) (k : Fin 3) : BitVec 64 := (x.limb k).lane.toBitVec

/-- The model's output: entry `i` the product of the input's four-tuple `i`. -/
def prodRow (cur : List E) (i : Nat) : E := ProverAsm.Model.Gkr.prod4 cur.toArray i

/-- Rows `j` with `R j` of the output hold their products. -/
def RowsOk (cur : List E) (m0 : MachineData) (R : Nat → Prop) (d : DataMem) : Prop :=
  ∀ j < cur.length / 4, R j → BytesAt d (reg m0 .rdx + BitVec.ofNat 64 (24 * j)) (prodRow cur j).toBytes

/-- Group `j` of block `B`'s eight runs: lane `p` the input's element `64 B + 8 p + j`. -/
def grp (cur : List E) (B j : Nat) : Fin 8 → E := fun p ↦ cur.getD (64 * B + 8 * p.1 + j) 0

/-! ## Byte lists -/

theorem flatMap_getElem?_uniform {α β : Type} {L : Nat} (f : α → List β)
    (hf : ∀ x, (f x).length = L) (xs : List α) {j t : Nat} (ht : t < L) :
    (xs.flatMap f)[L * j + t]? = xs[j]?.bind fun x ↦ (f x)[t]? := by
  induction xs generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero,
        Option.bind_some]
      rw [List.getElem?_append_left (by rw [hf]; exact ht)]
    | succ j =>
      simp only [List.flatMap_cons, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by rw [hf, Nat.mul_succ]; omega), hf,
        show L * (j + 1) + t - L = L * j + t by rw [Nat.mul_succ]; omega]
      exact ih

theorem flatMap_length_uniform {α β : Type} {L : Nat} (f : α → List β) (hf : ∀ x, (f x).length = L)
    (xs : List α) : (xs.flatMap f).length = L * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, hf, ih, List.length_cons]; ring

theorem bytesAt_of_get? {d : DataMem} {a : BitVec 64} {bs : List UInt8}
    (h : ∀ i < bs.length, d.get? (a + BitVec.ofNat 64 i) = bs[i]?) : BytesAt d a bs :=
  fun i hi => by rw [h i hi, List.getElem?_eq_getElem hi]

theorem BytesAt.get? {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) {i : Nat}
    (hi : i < bs.length) : d.get? (a + BitVec.ofNat 64 i) = bs[i]? := by
  rw [h i hi, List.getElem?_eq_getElem hi]

theorem K.toBytes_length (a : K) : a.toBytes.length = 8 := by
  simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]

theorem E.toBytes_length (x : E) : x.toBytes.length = 24 := by
  simp [E.toBytes, K.toBytes_length]

theorem K.toBytes_getElem? (a : K) {t : Nat} (ht : t < 8) :
    a.toBytes[t]? = some (byteOf a.lane.toBitVec t) := by
  have e : a.toBytes = (List.range 8).map (byteOf a.lane.toBitVec) := by
    rw [K.toBytes, ← NativeRustcX64.Hasher.wordBytes_ofBitVec]
  rw [e, List.getElem?_map, List.getElem?_range ht]; rfl

theorem E.toBytes_getElem? (x : E) {k t : Nat} (hk : k < 3) (ht : t < 8) :
    x.toBytes[8 * k + t]? = some (byteOf (limbW x ⟨k, hk⟩) t) := by
  unfold E.toBytes limbW
  have h0 := K.toBytes_length (x.limb 0)
  have h1 := K.toBytes_length (x.limb 1)
  match k, hk with
  | 0, _ =>
    rw [List.getElem?_append_left (by simp [K.toBytes_length]; omega),
      List.getElem?_append_left (by omega), show 8 * 0 + t = t by omega, K.toBytes_getElem? _ ht]
    rfl
  | 1, _ =>
    rw [List.getElem?_append_left (by simp [K.toBytes_length]; omega),
      List.getElem?_append_right (by omega), h0, show 8 * 1 + t - 8 = t by omega,
      K.toBytes_getElem? _ ht]
    rfl
  | 2, _ =>
    rw [List.getElem?_append_right (by simp only [List.length_append, K.toBytes_length]; omega),
      List.length_append, h0, h1, show 8 * 2 + t - (8 + 8) = t by omega, K.toBytes_getElem? _ ht]
    rfl

/-- Byte `24 e + 8 k + t` of the input is byte `t` of limb `k` of element `e`. -/
theorem inBytes_getElem? (cur : List E) {e k t : Nat} (he : e < cur.length) (hk : k < 3) (ht : t < 8) :
    (cur.flatMap E.toBytes)[24 * e + (8 * k + t)]? = some (byteOf (limbW cur[e] ⟨k, hk⟩) t) := by
  rw [flatMap_getElem?_uniform E.toBytes E.toBytes_length cur (by omega),
    List.getElem?_eq_getElem he, Option.bind_some, E.toBytes_getElem? _ hk ht]

/-- An element's bytes from its limbs'. -/
theorem bytesAt_of_limbs {d : DataMem} {a : BitVec 64} {x : E}
    (h : ∀ k (hk : k < 3), ∀ t < 8,
      d.get? (a + BitVec.ofNat 64 (8 * k + t)) = some (byteOf (limbW x ⟨k, hk⟩) t)) :
    BytesAt d a x.toBytes := by
  refine bytesAt_of_get? fun q hq => ?_
  rw [E.toBytes_length] at hq
  have e := E.toBytes_getElem? x (k := q / 8) (t := q % 8) (by omega) (by omega)
  have hq' : 8 * (q / 8) + q % 8 = q := Nat.div_add_mod q 8
  rw [hq'] at e
  have := h (q / 8) (by omega) (q % 8) (by omega)
  rw [hq'] at this
  rw [this, e]

theorem finRange_getElem? {n i : Nat} (hi : i < n) : (List.finRange n)[i]? = some ⟨i, hi⟩ := by
  simp [hi]

theorem x8Bytes_getElem? (v : Fin 8 → E) {h k i t : Nat} (hh : h < 2) (hk : k < 3) (hi : i < 4)
    (ht : t < 8) :
    (x8Bytes v)[96 * h + (32 * k + (8 * i + t))]? =
      some (byteOf (limbW (v ⟨4 * h + i, by omega⟩) ⟨k, hk⟩) t) := by
  have l3 : ∀ (h' : Fin 2) (k' : Fin 3), ((List.finRange 4).flatMap fun i' : Fin 4 =>
      K.toBytes ((v ⟨4 * h'.1 + i'.1, by omega⟩).limb k')).length = 32 := fun _ _ => by
    rw [flatMap_length_uniform _ (fun _ => K.toBytes_length _)]; simp
  have l2 : ∀ h' : Fin 2, ((List.finRange 3).flatMap fun k' : Fin 3 =>
      (List.finRange 4).flatMap fun i' : Fin 4 =>
        K.toBytes ((v ⟨4 * h'.1 + i'.1, by omega⟩).limb k')).length = 96 := fun h' => by
    rw [flatMap_length_uniform _ (l3 h')]; simp
  unfold x8Bytes
  rw [flatMap_getElem?_uniform _ l2 _ (by omega), finRange_getElem? hh, Option.bind_some,
    flatMap_getElem?_uniform _ (l3 _) _ (by omega), finRange_getElem? hk, Option.bind_some,
    flatMap_getElem?_uniform _ (fun _ => K.toBytes_length _) _ ht, finRange_getElem? hi,
    Option.bind_some]
  exact K.toBytes_getElem? _ ht

theorem x8Bytes_length (v : Fin 8 → E) : (x8Bytes v).length = 192 := by
  unfold x8Bytes
  rw [flatMap_length_uniform (L := 96) _ (fun _ => by
    rw [flatMap_length_uniform (L := 32) _ (fun _ => by
      rw [flatMap_length_uniform (L := 8) _ (fun _ => K.toBytes_length _), List.length_finRange]),
      List.length_finRange]), List.length_finRange]

/-- An `F192x8` from its limbs' bytes. -/
theorem x8At_of {d : DataMem} {a : BitVec 64} {v : Fin 8 → E}
    (hb : ∀ h k i t (hh : h < 2) (hk : k < 3) (hi : i < 4), t < 8 →
      d.get? (a + BitVec.ofNat 64 (96 * h + (32 * k + (8 * i + t)))) =
        some (byteOf (limbW (v ⟨4 * h + i, by omega⟩) ⟨k, hk⟩) t)) : X8At d a v := by
  refine bytesAt_of_get? fun q hq => ?_
  rw [x8Bytes_length] at hq
  have e := x8Bytes_getElem? v (h := q / 96) (k := q % 96 / 32) (i := q % 32 / 8) (t := q % 8)
    (by omega) (by omega) (by omega) (by omega)
  have hq' : 96 * (q / 96) + (32 * (q % 96 / 32) + (8 * (q % 32 / 8) + q % 8)) = q := by omega
  have := hb (q / 96) (q % 96 / 32) (q % 32 / 8) (q % 8) (by omega) (by omega) (by omega) (by omega)
  rw [hq'] at e this
  rw [this, e]

/-- An `F192x8`'s limbs' bytes. -/
theorem X8At.byte {d : DataMem} {a : BitVec 64} {v : Fin 8 → E} (hx : X8At d a v) {h k i t : Nat}
    (hh : h < 2) (hk : k < 3) (hi : i < 4) (ht : t < 8) :
    d.get? (a + BitVec.ofNat 64 (96 * h + (32 * k + (8 * i + t)))) =
      some (byteOf (limbW (v ⟨4 * h + i, by omega⟩) ⟨k, hk⟩) t) := by
  rw [BytesAt.get? hx (by rw [x8Bytes_length]; omega), x8Bytes_getElem? v hh hk hi ht]

/-! ## The model -/

theorem prodRow_eq (cur : List E) (i : Nat) :
    prodRow cur i = cur.getD (4 * i) 0 * cur.getD (4 * i + 1) 0 *
      (cur.getD (4 * i + 2) 0 * cur.getD (4 * i + 3) 0) := by
  simp only [prodRow, ProverAsm.Model.Gkr.prod4, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getD_eq_getElem?_getD]

/-- **The model's output** as its rows' products. -/
theorem mulPairsA_twice (cur : List E) :
    (mulPairsA (mulPairsA cur.toArray)).toList = (List.range (cur.length / 4)).map (prodRow cur) := by
  apply List.ext_getElem
  · simp only [Array.length_toList, ProverAsm.Model.Gkr.size_mulPairsA, List.size_toArray,
      List.length_map, List.length_range]; omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    have hs : (mulPairsA cur.toArray).size = cur.length / 2 := by
      rw [ProverAsm.Model.Gkr.size_mulPairsA, List.size_toArray]
    rw [Array.getElem_eq_getD 0, ProverAsm.Model.Gkr.getD_mulPairsA _ (by rw [hs]; omega),
      ProverAsm.Model.Gkr.getD_mulPairsA _ (by simp; omega),
      ProverAsm.Model.Gkr.getD_mulPairsA _ (by simp; omega), prodRow, ProverAsm.Model.Gkr.prod4]
    rw [show 2 * (2 * i) = 4 * i by omega, show 2 * (2 * i + 1) = 4 * i + 2 by omega]

/-- **The kernel's lanes are the block's rows**: lane `p` of the product of groups `4 κ … 4 κ + 3`
is row `16 B + 2 p + κ`. -/
theorem prodX8_grp (cur : List E) (B κ : Nat) (p : Fin 8) :
    prodX8 (grp cur B (4 * κ)) (grp cur B (4 * κ + 1)) (grp cur B (4 * κ + 2)) (grp cur B (4 * κ + 3)) p =
      prodRow cur (16 * B + 2 * p.1 + κ) := by
  rw [prodRow_eq cur]
  simp only [prodX8, grp]
  have e : ∀ j < 4, 64 * B + 8 * p.1 + (4 * κ + j) = 4 * (16 * B + 2 * p.1 + κ) + j := fun j _ => by omega
  rw [show 64 * B + 8 * p.1 + 4 * κ = 4 * (16 * B + 2 * p.1 + κ) by omega, e 1 (by omega),
    e 2 (by omega), e 3 (by omega)]

/-! ## The entry state -/

section
variable [Host] {S : Nat} {cur : List E} {m0 : MachineData}

/-- The entry state, unpacked. -/
theorem pre_parts (hpre : ProductsIntoPre S cur m0) :
    m0.df = false ∧ StackOk m0 S ∧
      RodataPre S productsIntoRodata
        [(reg m0 .rdi, 24 * cur.length), (reg m0 .rdx, 24 * (cur.length / 4))] m0 ∧
      (reg m0 .rsi).toNat = cur.length ∧ EsAt m0.dmem (reg m0 .rdi) cur ∧
      (reg m0 .rcx).toNat = cur.length / 4 ∧ Mapped m0.dmem (reg m0 .rdx) (24 * (cur.length / 4)) ∧
      OffStack m0 S (reg m0 .rdi) (24 * cur.length) ∧
      OffStack m0 S (reg m0 .rdx) (24 * (cur.length / 4)) ∧
      Apart (reg m0 .rdi) (24 * cur.length) (reg m0 .rdx) (24 * (cur.length / 4)) ∧
      GotAt m0 S [(reg m0 .rdi, 24 * cur.length), (reg m0 .rdx, 24 * (cur.length / 4))] ["memcpy"] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := hpre
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- The input slice's bytes are below `2 ^ 63`. -/
theorem len_bound (hpre : ProductsIntoPre S cur m0) : 24 * cur.length < 2 ^ 63 :=
  hpre.2.2.2.2.2.2.2.2.2.2.2

theorem stack_facts (hpre : ProductsIntoPre S cur m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨(pre_parts hpre).2.1.1, (pre_parts hpre).2.1.2.1⟩

theorem rsp_sub_toNat (hpre : ProductsIntoPre S cur m0) {n : Nat} (hn : n ≤ S) :
    (rspOf m0 - BitVec.ofNat 64 n).toNat = (rspOf m0).toNat - n :=
  ProverAsm.Commit.X64.toNat_sub_ofNat (by have := (stack_facts hpre).1; omega)

theorem scratch_iff (hpre : ProductsIntoPre S cur m0) {a : BitVec 64} :
    scratch m0 S a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  have := stack_facts hpre
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub_toNat hpre le_rfl]; omega), rsp_sub_toNat hpre le_rfl]
  omega

theorem out_iff (hpre : ProductsIntoPre S cur m0) {a : BitVec 64} :
    outR cur m0 a ↔ (reg m0 .rdx).toNat ≤ a.toNat ∧
      a.toNat < (reg m0 .rdx).toNat + 24 * (cur.length / 4) := by
  have := (pre_parts hpre).2.2.2.2.2.2.2.2.1.1
  unfold NoWrap at this
  exact inRange_iff this

theorem Out_iff (hpre : ProductsIntoPre S cur m0) (hS : 48 ≤ S) {a : BitVec 64} :
    Out S m0 a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 48 := by
  have := stack_facts hpre
  unfold Out
  rw [inRange_iff (by rw [rsp_sub_toNat hpre le_rfl]; omega), rsp_sub_toNat hpre le_rfl]
  omega

/-- The stack and the output slice are apart. -/
theorem out_not_scratch (hpre : ProductsIntoPre S cur m0) {a : BitVec 64} (h : outR cur m0 a) :
    ¬scratchRet m0 S a := by
  obtain ⟨hnw, hap⟩ := (pre_parts hpre).2.2.2.2.2.2.2.2.1
  have := stack_facts hpre
  rw [out_iff hpre] at h
  unfold scratchRet
  unfold Apart at hap
  rw [rsp_sub_toNat hpre le_rfl] at hap
  rw [inRange_iff (by rw [rsp_sub_toNat hpre le_rfl]; omega), rsp_sub_toNat hpre le_rfl]
  omega

/-- A range of the stack below the frame is scratch. -/
theorem rangeIn_scratch0 (hpre : ProductsIntoPre S cur m0) {b : BitVec 64} {n : Nat}
    (h1 : (rspOf m0).toNat - S ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m0).toNat) :
    RangeIn b n (scratch m0 S) :=
  fun _ ha1 ha2 => (scratch_iff hpre).mpr ⟨by omega, by omega⟩

/-- A range of the stack below the frame is `W`. -/
theorem rangeIn_scratch (hpre : ProductsIntoPre S cur m0) {b : BitVec 64} {n : Nat}
    (h1 : (rspOf m0).toNat - S ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m0).toNat) :
    RangeIn b n (W S cur m0) :=
  fun a ha1 ha2 => .inl (rangeIn_scratch0 hpre h1 h2 a ha1 ha2)

/-- The output slice is not scratch. -/
theorem out_not_scratch0 (hpre : ProductsIntoPre S cur m0) {a : BitVec 64} (h : outR cur m0 a) :
    ¬scratch m0 S a := by
  obtain ⟨hnw, hap⟩ := (pre_parts hpre).2.2.2.2.2.2.2.2.1
  have := stack_facts hpre
  rw [out_iff hpre] at h
  rw [scratch_iff hpre]
  unfold Apart at hap
  rw [rsp_sub_toNat hpre le_rfl] at hap
  omega

/-! ## Writes -/

/-- **A leaf keeps `Mem`** when its writes are in `W`. -/
theorem mem_leaf {env : Env} {Sy : SState} {d d' : MachineData} (hM : Mem S cur m0 d)
    (h0 : env.mem0 = d.dmem) (hm : Match env Sy d') (hwf : env.WFRo)
    {lim : List (Nat × Nat × Nat)} (hlim : writesWithin Sy lim = true)
    (hW : ∀ a, InLim env lim a → W S cur m0 a) : Mem S cur m0 d' := by
  have := hm.sameOutside_within hwf hlim
  rw [h0] at this
  exact (hM.trans this).mono fun a h => h.elim id (hW a)

omit [Host] in
/-- `InLim` by ranges. -/
theorem inLim_of {env : Env} {lim : List (Nat × Nat × Nat)} {R : BitVec 64 → Prop}
    (h : ∀ q ∈ lim, ∀ b sz, env.regions[q.1]? = some (b, sz) → RangeIn (b + BitVec.ofNat 64 q.2.1)
      (q.2.2 - q.2.1) R) (hnw : ∀ q ∈ lim, ∀ b sz, env.regions[q.1]? = some (b, sz) →
        b.toNat + q.2.2 < 2 ^ 64) {a : BitVec 64} (ha : InLim env lim a) : R a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have := hnw q hq b sz hb
  exact h q hq b sz hb a (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    (by rw [toNat_add_ofNat _ _ (by omega)]; omega)

/-- The rows written so far, across writes apart from the output slice. -/
theorem RowsOk.frame {R : Nat → Prop} {d d' : DataMem} (h : RowsOk cur m0 R d) {X : BitVec 64 → Prop}
    (hs : SameOutside d d' X) (hx : ∀ a, X a → ¬outR cur m0 a) (hpre : ProductsIntoPre S cur m0) :
    RowsOk cur m0 R d' := by
  intro j hj hR q hq
  rw [hs _ fun h' => hx _ h' ?_]
  · exact h j hj hR q hq
  · rw [E.toBytes_length] at hq
    have := (pre_parts hpre).2.2.2.2.2.2.2.2.1.1
    unfold NoWrap at this
    rw [out_iff hpre, BitVec.add_assoc, ← BitVec.ofNat_add,
      toNat_add_ofNat _ _ (by omega)]
    omega

end

/-! ## The stack -/

section
variable [Host] {S : Nat} {cur : List E} {m0 : MachineData}

/-- A range apart from the stack is not outer memory nor scratch. -/
theorem apart_stack (hpre : ProductsIntoPre S cur m0) {b : BitVec 64} {n : Nat}
    (hap : Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) (hnw : NoWrap b n) {i : Nat}
    (hi : i < n) : ¬Out S m0 (b + BitVec.ofNat 64 i) ∧ ¬scratch m0 S (b + BitVec.ofNat 64 i) := by
  have := stack_facts hpre
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [rsp_sub_toNat hpre le_rfl] at hap
  unfold Out scratch
  rw [inRange_iff (by rw [rsp_sub_toNat hpre le_rfl]; omega),
    inRange_iff (by rw [rsp_sub_toNat hpre le_rfl]; omega), rsp_sub_toNat hpre le_rfl,
    toNat_add_ofNat _ _ (by omega)]
  omega

/-- A range of the stack: data memory at the entry. -/
theorem stack_mapped (hpre : ProductsIntoPre S cur m0) {b : BitVec 64} {n : Nat}
    (h1 : (rspOf m0).toNat - S ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m0).toNat + 8) :
    Mapped m0.dmem b n := by
  have hs := (pre_parts hpre).2.1
  have := stack_facts hpre
  intro i hi
  have e : b + BitVec.ofNat 64 i = rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (b.toNat - ((rspOf m0).toNat - S) + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by rw [rsp_sub_toNat hpre le_rfl]; omega),
      rsp_sub_toNat hpre le_rfl]
    omega
  rw [e]
  exact hs.2.2 _ (by omega)

/-- The stack of a callee entered at `d`, its `n` bytes below the frame's local area. -/
theorem stackOk_below (hpre : ProductsIntoPre S cur m0) {d : MachineData} (hk : Kept m0.dmem d.dmem) {n : Nat}
    (h1 : (rspOf m0).toNat - S + n ≤ (rspOf d).toNat) (h2 : (rspOf d).toNat + 8 ≤ (rspOf m0).toNat) :
    StackOk d n := by
  have := stack_facts hpre
  have e : (rspOf d - BitVec.ofNat 64 n).toNat = (rspOf d).toNat - n := ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  exact ⟨by omega, by omega, fun i hi => hk _
    (stack_mapped hpre (b := rspOf d - BitVec.ofNat 64 n) (n := n + 8) (by rw [e]; omega)
      (by rw [e]; omega) i hi)⟩

/-- The got slot: apart from the stack and the slices. -/
theorem got_facts (hpre : ProductsIntoPre S cur m0) :
    NoWrap (gotAddr "memcpy") 8 ∧ Apart (gotAddr "memcpy") 8 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      Apart (gotAddr "memcpy") 8 (reg m0 .rdi) (24 * cur.length) ∧
      Apart (gotAddr "memcpy") 8 (reg m0 .rdx) (24 * (cur.length / 4)) := by
  obtain ⟨-, hnw, hap, har⟩ := (pre_parts hpre).2.2.2.2.2.2.2.2.2.2.1 "memcpy" (by simp)
  exact ⟨hnw, hap, har (reg m0 .rdi, _) (by simp), har (reg m0 .rdx, _) (by simp)⟩

/-- The table: its bytes, 32-aligned, apart from the stack and the slices. -/
theorem tbl_facts (hpre : ProductsIntoPre S cur m0) :
    TableAt m0 S (".LCPI308_0", reduceNibbles ++ reduceNibbles) ∧
      RegionsApart [(tblAddr, 32)]
        [(reg m0 .rdi, 24 * cur.length), (reg m0 .rdx, 24 * (cur.length / 4))] := by
  obtain ⟨-, -, ⟨ht, hap⟩, -⟩ := pre_parts hpre
  refine ⟨ht _ (by simp [productsIntoRodata]), fun p hp => hap p ?_⟩
  obtain ⟨x, hx, h⟩ := hp
  exact ⟨x, by simp only [List.mem_singleton] at hx; subst hx; simp [tableRegions, productsIntoRodata,
    reduceNibbles], h⟩

/-- The kernel's table: its bytes, 32-aligned, apart from the stack and the slices. -/
theorem ktbl_facts (hpre : ProductsIntoPre S cur m0) :
    TableAt m0 S kernelTable ∧
      RegionsApart [(ktblAddr, 32)]
        [(reg m0 .rdi, 24 * cur.length), (reg m0 .rdx, 24 * (cur.length / 4))] := by
  obtain ⟨-, -, ⟨ht, hap⟩, -⟩ := pre_parts hpre
  refine ⟨ht _ (by simp [productsIntoRodata, kernelTable]), fun p hp => hap p ?_⟩
  obtain ⟨x, hx, h⟩ := hp
  exact ⟨x, by simp only [List.mem_singleton] at hx; subst hx; simp [tableRegions, productsIntoRodata,
    reduceNibbles, ktblAddr, kernelTable], h⟩

/-- The kernel's table's facts, unpacked. -/
theorem ktbl_parts (hpre : ProductsIntoPre S cur m0) :
    NoWrap ktblAddr 32 ∧ Apart ktblAddr 32 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      Mapped m0.dmem ktblAddr 32 ∧ ktblAddr.toNat % 32 = 0 := by
  obtain ⟨⟨hb, ⟨hm, hnw, hap⟩, hal⟩, -⟩ := ktbl_facts hpre
  simp only [kernelTable, List.length_append, reduceNibbles, List.length_cons, List.length_nil] at hm hnw hap
  exact ⟨hnw, hap, hm, by simpa [tableAlign, kernelTable, ktblAddr] using hal⟩

/-- The kernel's table is not memory the function may change. -/
theorem ktbl_not_W (hpre : ProductsIntoPre S cur m0) {i : Nat} (hi : i < 32) :
    ¬W S cur m0 (ktblAddr + BitVec.ofNat 64 i) := by
  obtain ⟨htn, hta, -, -⟩ := ktbl_parts hpre
  have hsf := stack_facts hpre
  unfold NoWrap at htn
  unfold Apart at hta
  rw [rsp_sub_toNat hpre le_rfl] at hta
  have ht : (ktblAddr + BitVec.ofNat 64 i).toNat = ktblAddr.toNat + i := toNat_add_ofNat _ _ (by omega)
  rintro (hw | hw)
  · rw [scratch_iff hpre, ht] at hw; omega
  · exact (ktbl_facts hpre).2 _ ⟨_, List.mem_singleton_self _, (inRange_iff htn).mpr (by rw [ht]; omega)⟩
      ⟨(reg m0 .rdx, 24 * (cur.length / 4)), by simp, hw⟩

/-- The kernel's table at a callee's entry `d` with `Sk` bytes of stack below the frame's. -/
theorem ktbl_at (hpre : ProductsIntoPre S cur m0) {d : MachineData} (hM : Mem S cur m0 d)
    (hk : Kept m0.dmem d.dmem) {Sk : Nat} (h1 : (rspOf m0).toNat - S + Sk ≤ (rspOf d).toNat)
    (h2 : (rspOf d).toNat + 8 ≤ (rspOf m0).toNat) : TableAt d Sk kernelTable := by
  obtain ⟨⟨hb, -, hal⟩, -⟩ := ktbl_facts hpre
  obtain ⟨htn, hta, htm, -⟩ := ktbl_parts hpre
  have hsf := stack_facts hpre
  have hlen : (kernelTable.2).length = 32 := by simp [kernelTable, reduceNibbles]
  have e : (stackOf d Sk).toNat = (rspOf d).toNat - Sk := ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  unfold NoWrap at htn
  unfold Apart at hta
  rw [rsp_sub_toNat hpre le_rfl] at hta
  refine ⟨fun i hi => ?_, ⟨?_, ?_, ?_⟩, hal⟩
  · rw [hM _ (ktbl_not_W hpre (by rw [hlen] at hi; exact hi))]
    exact hb i hi
  · rw [hlen]; exact fun i hi => hk _ (htm i hi)
  · rw [hlen]; exact htn
  · rw [hlen]; change Apart ktblAddr 32 (stackOf d Sk) (Sk + 8); unfold Apart; rw [e]; omega

/-- The table is apart from the output slice, when that is not empty. -/
theorem tbl_apart_out (hpre : ProductsIntoPre S cur m0) (h0 : 0 < cur.length / 4) :
    Apart tblAddr 32 (reg m0 .rdx) (24 * (cur.length / 4)) := by
  have htn : NoWrap tblAddr 32 := by
    obtain ⟨⟨-, ⟨-, hnw, -⟩, -⟩, -⟩ := tbl_facts hpre
    simpa [reduceNibbles] using hnw
  have hnw := (pre_parts hpre).2.2.2.2.2.2.2.2.1.1
  unfold NoWrap at htn hnw
  by_contra h
  obtain ⟨a, ha1, ha2⟩ := common_of_not_apart (by decide) (by omega) h
  exact (tbl_facts hpre).2 a ⟨_, List.mem_singleton_self _, (inRange_iff htn).mpr ha1⟩
    ⟨(reg m0 .rdx, 24 * (cur.length / 4)), by simp, (inRange_iff hnw).mpr ha2⟩

/-- The table is apart from the input slice, when that is not empty. -/
theorem tbl_apart_in (hpre : ProductsIntoPre S cur m0) (h0 : 0 < cur.length) :
    Apart tblAddr 32 (reg m0 .rdi) (24 * cur.length) := by
  have htn : NoWrap tblAddr 32 := by
    obtain ⟨⟨-, ⟨-, hnw, -⟩, -⟩, -⟩ := tbl_facts hpre
    simpa [reduceNibbles] using hnw
  have hnw := (pre_parts hpre).2.2.2.2.2.2.2.1.1
  unfold NoWrap at htn hnw
  by_contra h
  obtain ⟨a, ha1, ha2⟩ := common_of_not_apart (by decide) (by omega) h
  exact (tbl_facts hpre).2 a ⟨_, List.mem_singleton_self _, (inRange_iff htn).mpr ha1⟩
    ⟨(reg m0 .rdi, 24 * cur.length), by simp, (inRange_iff hnw).mpr ha2⟩

/-- Where a run of `products_into` ends: the return with `ProductsIntoPost`, or a stop entry. -/
def Done (S : Nat) (cur : List E) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ProductsIntoPost S cur m0 st.data) ∨
    AtStop st

/-- **The return's contract**, from the memory, the registers and every row written. -/
theorem post_of (hpre : ProductsIntoPre S cur m0) {d : MachineData} (hM : Mem S cur m0 d) (hdf : d.df = false)
    (hrax : reg d .rax = reg m0 .rdx) (hrdx : (reg d .rdx).toNat = cur.length / 4)
    (hrows : RowsOk cur m0 (fun _ => True) d.dmem) (hs : Saved m0 d) :
    ProductsIntoPost S cur m0 d := by
  have hnw := (pre_parts hpre).2.2.2.2.2.2.2.2.1.1
  refine ⟨hdf, hrax, hrdx, ⟨?_, ?_⟩, hM.mono fun a h => h.elim .inr .inl, hs⟩
  · rw [mulPairsA_twice, List.length_map, List.length_range]; exact hnw
  · rw [mulPairsA_twice]
    intro q hq
    rw [flatMap_length_uniform _ E.toBytes_length, List.length_map, List.length_range] at hq
    have hj : q / 24 < cur.length / 4 := by omega
    have h1 := hrows (q / 24) hj trivial (q % 24) (by rw [E.toBytes_length]; omega)
    rw [addr_add, show 24 * (q / 24) + q % 24 = q by omega] at h1
    have e1 : (((List.range (cur.length / 4)).map (prodRow cur)).flatMap E.toBytes)[q]? =
        (prodRow cur (q / 24)).toBytes[q % 24]? := by
      rw [show q = 24 * (q / 24) + q % 24 by omega, flatMap_getElem?_uniform _ E.toBytes_length _
        (by omega), List.getElem?_map, List.getElem?_range hj]
      simp only [Option.map_some, Option.bind_some]
      rw [show (24 * (q / 24) + q % 24) / 24 = q / 24 by omega,
        show (24 * (q / 24) + q % 24) % 24 = q % 24 by omega]
    rw [h1]
    rw [List.getElem?_eq_getElem, List.getElem?_eq_getElem] at e1
    exact e1.symm

/-- The table's facts, unpacked. -/
theorem tbl_parts (hpre : ProductsIntoPre S cur m0) :
    NoWrap tblAddr 32 ∧ Apart tblAddr 32 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      Mapped m0.dmem tblAddr 32 ∧ tblAddr.toNat % 32 = 0 := by
  obtain ⟨⟨hb, ⟨hm, hnw, hap⟩, hal⟩, -⟩ := tbl_facts hpre
  simp only [List.length_append, reduceNibbles, List.length_cons, List.length_nil] at hm hnw hap
  exact ⟨hnw, hap, hm, by simpa [tableAlign] using hal⟩

/-- The table is not memory the function may change. -/
theorem tbl_not_W (hpre : ProductsIntoPre S cur m0) {i : Nat} (hi : i < 32) :
    ¬W S cur m0 (tblAddr + BitVec.ofNat 64 i) := by
  obtain ⟨htn, hta, -, -⟩ := tbl_parts hpre
  have hsf := stack_facts hpre
  unfold NoWrap at htn
  unfold Apart at hta
  rw [rsp_sub_toNat hpre le_rfl] at hta
  have ht : (tblAddr + BitVec.ofNat 64 i).toNat = tblAddr.toNat + i := toNat_add_ofNat _ _ (by omega)
  rintro (hw | hw)
  · rw [scratch_iff hpre, ht] at hw; omega
  · exact (tbl_facts hpre).2 _ ⟨_, List.mem_singleton_self _, (inRange_iff htn).mpr (by rw [ht]; omega)⟩
      ⟨(reg m0 .rdx, 24 * (cur.length / 4)), by simp, hw⟩

/-- A walk's load of the table's word `i` is the entry's. -/
theorem load_tbl (hpre : ProductsIntoPre S cur m0) {d : MachineData} (hM : Mem S cur m0 d) {env : Sym.Env}
    (h0 : env.mem0 = d.dmem) (hb : env.base 2 = tblAddr) {i : Nat} (hi : i < 4) :
    env.load 2 (8 * i) 8 = tblWord m0 i := by
  unfold Sym.Env.load tblWord
  rw [h0, hb]
  congr 2
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [hM _ (tbl_not_W hpre (by omega))]

end

/-! ## The executor's arithmetic at 64 bits -/

theorem badd (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, low, ext]

theorem bsub (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by
  simp [BinOp.apply, low, ext]

theorem bmul (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply, low, ext]

theorem band (x y : BitVec 64) : BinOp.apply .and .W64 x y = x &&& y := by
  simp [BinOp.apply, low, ext]

theorem bshr (x : BitVec 64) {n : Nat} (hn : n < 64) :
    BinOp.apply .shr .W64 x (BitVec.ofNat 64 n) = x >>> n := by
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, BitVec.setWidth_eq]
  congr 1
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, show (2 : Nat) ^ Width.W8.bits = 256 from rfl]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (show n < 2 ^ 6 by omega)

theorem bshl (x : BitVec 64) {n : Nat} (hn : n < 64) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 n) = x <<< n := by
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, BitVec.setWidth_eq]
  congr 1
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, show (2 : Nat) ^ Width.W8.bits = 256 from rfl]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (show n < 2 ^ 6 by omega)

/-- `(x + 2x) << 7`, the store-back's offset of block `x`: `384 x`. -/
theorem shl7_m3 (x : BitVec 64) (h : 384 * x.toNat < 2 ^ 64) :
    (x + x * BitVec.ofNat 64 2) <<< 7 = BitVec.ofNat 64 (384 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have e2 : (2 : Nat) % 2 ^ 64 = 2 := rfl
  rw [e2, Nat.mod_eq_of_lt (show x.toNat * 2 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show x.toNat + x.toNat * 2 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (x.toNat + x.toNat * 2) * 2 ^ 7 < 2 ^ 64 by
      have : (x.toNat + x.toNat * 2) * 2 ^ 7 = 384 * x.toNat := by ring
      omega),
    Nat.mod_eq_of_lt (show 384 * x.toNat < 2 ^ 64 by omega)]
  ring

/-- Multiplying by the inverse of 3 divides an exact multiple of 3. -/
theorem mul_inv3 (x : Nat) (h : 3 * x < 2 ^ 64) :
    BitVec.ofNat 64 (3 * x) * BitVec.ofNat 64 12297829382473034411 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show 12297829382473034411 < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega)]
  omega

theorem bult (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp [CmpOp.apply, low, BitVec.ult]

theorem beq64 (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by
  simp [CmpOp.apply, low]

/-- The tail's start: the count of outputs rounded down to 16, below `2 ^ 57`. -/
theorem mask_and (x : BitVec 64) :
    (BitVec.ofNat 64 144115188075855856 &&& x).toNat = x.toNat % 2 ^ 57 - x.toNat % 16 := by
  have e1 : x.toNat % 2 ^ 57 - x.toNat % 16 = ((x.toNat % 2 ^ 57) >>> 4) <<< 4 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have : x.toNat % 2 ^ 57 % 16 = x.toNat % 16 := Nat.mod_mod_of_dvd _ (by decide)
    omega
  have e2 : (BitVec.ofNat 64 144115188075855856).toNat = (2 ^ 53 - 1) <<< 4 := by decide
  rw [BitVec.toNat_and, e1, e2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  by_cases h4 : 4 ≤ i
  · by_cases h57 : i < 57
    · simp [h4, h57, show 4 + (i - 4) = i by omega, show i - 4 < 53 by omega]
    · simp [h4, h57, show 4 + (i - 4) = i by omega, show ¬ i - 4 < 53 by omega]
  · simp [h4]

/-! ## The local area -/

/-- Rounding down to 64. -/
theorem and_neg64 (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 18446744073709551552).toNat = x.toNat - x.toNat % 64 := by
  have hx := x.isLt
  have e1 : x.toNat - x.toNat % 64 = (x.toNat >>> 6) <<< 6 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  have e2 : (BitVec.ofNat 64 18446744073709551552).toNat = (2 ^ 58 - 1) <<< 6 := by decide
  rw [BitVec.toNat_and, e1, e2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases h6 : 6 ≤ i
  · by_cases h64 : i < 64
    · simp [h6, show i - 6 < 58 by omega, show 6 + (i - 6) = i by omega]
    · have : x.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h6, this, show ¬ i - 6 < 58 by omega, show 6 + (i - 6) = i by omega]
  · simp [h6]

section
variable [Host] {S : Nat} {cur : List E} {m0 : MachineData}

/-- The realigned RSP is a local area's base. -/
theorem locOk_realign (hpre : ProductsIntoPre S cur m0) (hS : 3704 ≤ S) :
    LocOk m0 (((rspOf m0 - BitVec.ofNat 64 48) &&& BitVec.ofNat 64 18446744073709551552) -
      BitVec.ofNat 64 3584) := by
  have := stack_facts hpre
  have h48 := rsp_sub_toNat hpre (n := 48) (by omega)
  have ha := and_neg64 (rspOf m0 - BitVec.ofNat 64 48)
  rw [h48] at ha
  have hl : (((rspOf m0 - BitVec.ofNat 64 48) &&& BitVec.ofNat 64 18446744073709551552) -
      BitVec.ofNat 64 3584).toNat = (rspOf m0).toNat - 48 - ((rspOf m0).toNat - 48) % 64 - 3584 := by
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [ha]; omega), ha]
  unfold LocOk
  rw [hl]
  omega

/-- The local area and the return slot: on the stack below the frame, apart from the GOT slot,
the table and the slices. -/
theorem loc_range (hpre : ProductsIntoPre S cur m0) (hS : 3704 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) :
    (rspOf m0).toNat - S ≤ l.toNat - 8 ∧ l.toNat + 3584 ≤ (rspOf m0).toNat - 48 ∧ 8 ≤ l.toNat := by
  have := stack_facts hpre
  obtain ⟨_, h2, h3⟩ := hl
  omega

/-- A callee's scratch stack, entered from the local area: the stack below the frame. -/
theorem below_loc (hpre : ProductsIntoPre S cur m0) (hS : 3704 ≤ S) {Sm : Nat} (hSm : Sm + 3704 ≤ S)
    {l : BitVec 64} (hl : LocOk m0 l) {d : MachineData} (hrsp : rspOf d = l - BitVec.ofNat 64 8)
    {a : BitVec 64} (h : scratch d Sm a) : (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < l.toNat - 8 := by
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hl
  obtain ⟨-, -, hl3⟩ := id hl
  have hsf := stack_facts hpre
  have l8 : (l - BitVec.ofNat 64 8).toNat = l.toNat - 8 := ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  unfold scratch at h
  rw [hrsp] at h
  have e : (l - BitVec.ofNat 64 8 - BitVec.ofNat 64 Sm).toNat = l.toNat - 8 - Sm := by
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [l8]; omega), l8]
  rw [inRange_iff (by rw [e]; omega), e] at h
  omega

/-- A range of the stack below the frame: data memory, apart from the frame, the GOT slot and the
table, outer memory. -/
theorem stack_fresh (hpre : ProductsIntoPre S cur m0) (hS : 48 ≤ S) {d : MachineData}
    (hk : Kept m0.dmem d.dmem) {b : BitVec 64} {n : Nat} (h1 : (rspOf m0).toNat - S ≤ b.toNat)
    (h2 : b.toNat + n ≤ (rspOf m0).toNat - 48) :
    Mapped d.dmem b n ∧ NoWrap b n ∧ Apart b n (rspOf m0 - BitVec.ofNat 64 48) 56 ∧
      Apart b n (gotAddr "memcpy") 8 ∧
      (Apart tblAddr 32 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) → NoWrap tblAddr 32 →
        Apart b n tblAddr 32) ∧
      ∀ i < n, Out S m0 (b + BitVec.ofNat 64 i) := by
  have := stack_facts hpre
  have h48 := rsp_sub_toNat hpre hS
  obtain ⟨hgn, hga, -, -⟩ := got_facts hpre
  unfold Apart at hga ⊢
  unfold NoWrap at hgn ⊢
  rw [rsp_sub_toNat hpre le_rfl] at hga
  refine ⟨fun i hi => hk _ (stack_mapped hpre (by omega) (by omega) i hi), by omega,
    by rw [h48]; omega, by omega, fun hta htn => ?_, fun i hi => ?_⟩
  · rw [rsp_sub_toNat hpre le_rfl] at hta; omega
  · rw [Out_iff hpre hS, toNat_add_ofNat _ _ (by omega)]; omega

end

/-! ## The cuts' common facts -/

/-- What every cut from `f` on carries: memory as at the entry outside `W`, the direction flag
clear, the local area at ghost 20 and the return slot 8 below it. -/
structure Base [Kraken.Labels] (S : Nat) (cur : List E) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop where
  mem : Mem S cur m0 d
  df : d.df = false
  loc : LocOk m0 (g 20)
  ret : g 21 = g 20 - BitVec.ofNat 64 8

/-- At `o`: block `b` (ghost 22) of the `nb` (ghost 25), its inputs at ghost 24, R14 ghost 23
1360 bytes in; the rows of the blocks before it written. -/
structure Po [Kraken.Labels] (S : Nat) (cur : List E) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop extends Base S cur m0 g d where
  blk : (g 22).toNat < cur.length / 64
  nbw : g 25 = BitVec.ofNat 64 (cur.length / 64)
  inb : g 24 = reg m0 .rdi + BitVec.ofNat 64 (1536 * (g 22).toNat)
  r14 : g 23 = g 24 + BitVec.ofNat 64 1360
  rows : RowsOk cur m0 (· < 16 * (g 22).toNat) d.dmem

/-- At `t`: row `i` (ghost 27) of the tail, its output's address (ghost 28), the outputs' end
(ghost 29), the table's words in YMM0 (ghosts 30 to 33); the rows before it and the vertical
part's written. -/
structure Pt [Kraken.Labels] (S : Nat) (cur : List E) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop extends Base S cur m0 g d where
  row : (g 27).toNat ≤ cur.length / 4
  r9 : g 28 = reg m0 .rdx + BitVec.ofNat 64 (24 * (g 27).toNat)
  rbx : g 29 = reg m0 .rdx + BitVec.ofNat 64 (24 * (cur.length / 4))
  tbl : ∀ i < 4, g (30 + i) = tblWord m0 i
  rows : RowsOk cur m0 (fun j => j < (g 27).toNat ∨ j < 16 * (cur.length / 64)) d.dmem

/-- After `memcpy`: as at `o`, and the block's eight groups at local `1984` (`grp`), `F192x8`s. -/
structure Pmc [Kraken.Labels] (S : Nat) (cur : List E) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop extends Base S cur m0 g d where
  blk : (g 22).toNat < cur.length / 64
  nbw : g 25 = BitVec.ofNat 64 (cur.length / 64)
  r14 : g 23 = reg m0 .rdi + BitVec.ofNat 64 (1536 * (g 22).toNat) + BitVec.ofNat 64 1360
  rows : RowsOk cur m0 (· < 16 * (g 22).toNat) d.dmem
  tr : ∀ j < 8, X8At d.dmem (g 20 + BitVec.ofNat 64 (1984 + 192 * j)) (grp cur (g 22).toNat j)

/-- At `b`: row `i` (ghost 27) of the tail, four times it in RDI (ghost 34), its tuple at ghost 35,
its output at ghost 28; as at `t`. -/
structure Pb [Kraken.Labels] (S : Nat) (cur : List E) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop extends Base S cur m0 g d where
  row : (g 27).toNat < cur.length / 4
  r9 : g 28 = reg m0 .rdx + BitVec.ofNat 64 (24 * (g 27).toNat)
  rbx : g 29 = reg m0 .rdx + BitVec.ofNat 64 (24 * (cur.length / 4))
  tbl : ∀ i < 4, g (30 + i) = tblWord m0 i
  rdi : g 34 = BitVec.ofNat 64 (4 * (g 27).toNat)
  inb : g 35 = reg m0 .rdi + BitVec.ofNat 64 (96 * (g 27).toNat)
  rows : RowsOk cur m0 (fun j => j < (g 27).toNat ∨ j < 16 * (cur.length / 64)) d.dmem

/-- After the kernel's first call: the products of groups 0 to 3 at local 64, groups 4 to 7 still
at 2752. -/
structure Pk1 [Kraken.Labels] (S : Nat) (cur : List E) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop extends Base S cur m0 g d where
  blk : (g 22).toNat < cur.length / 64
  nbw : g 25 = BitVec.ofNat 64 (cur.length / 64)
  r14 : g 23 = reg m0 .rdi + BitVec.ofNat 64 (1536 * (g 22).toNat) + BitVec.ofNat 64 1360
  rows : RowsOk cur m0 (· < 16 * (g 22).toNat) d.dmem
  hi : ∀ j < 4, X8At d.dmem (g 20 + BitVec.ofNat 64 (2752 + 192 * j)) (grp cur (g 22).toNat (4 + j))
  p0 : X8At d.dmem (g 20 + BitVec.ofNat 64 64)
    (prodX8 (grp cur (g 22).toNat 0) (grp cur (g 22).toNat 1) (grp cur (g 22).toNat 2)
      (grp cur (g 22).toNat 3))

/-- After the kernel's second call: the products of groups 0 to 3 at local 64, of groups 4 to 7 at
256. -/
structure Pk2 [Kraken.Labels] (S : Nat) (cur : List E) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop extends Base S cur m0 g d where
  blk : (g 22).toNat < cur.length / 64
  nbw : g 25 = BitVec.ofNat 64 (cur.length / 64)
  r14 : g 23 = reg m0 .rdi + BitVec.ofNat 64 (1536 * (g 22).toNat) + BitVec.ofNat 64 1360
  rows : RowsOk cur m0 (· < 16 * (g 22).toNat) d.dmem
  p0 : X8At d.dmem (g 20 + BitVec.ofNat 64 64)
    (prodX8 (grp cur (g 22).toNat 0) (grp cur (g 22).toNat 1) (grp cur (g 22).toNat 2)
      (grp cur (g 22).toNat 3))
  p1 : X8At d.dmem (g 20 + BitVec.ofNat 64 256)
    (prodX8 (grp cur (g 22).toNat 4) (grp cur (g 22).toNat 5) (grp cur (g 22).toNat 6)
      (grp cur (g 22).toNat 7))

/-! ## The transpose -/

/-- The block's eight groups, `F192x8`s one after the other: the transpose's bytes. -/
def trBytes (cur : List E) (B : Nat) : List UInt8 := (List.range 8).flatMap fun j ↦ x8Bytes (grp cur B j)

theorem trBytes_length (cur : List E) (B : Nat) : (trBytes cur B).length = 1536 := by
  rw [trBytes, flatMap_length_uniform _ fun _ => x8Bytes_length _]; simp

/-- The transpose's word `y` is the block's input word `tOff y`. -/
def tOff (y : Nat) : Nat := 24 * (8 * (4 * (y % 24 / 12) + y % 4) + y / 24) + 8 * (y % 12 / 4)

/-- Byte `q` of the transpose: byte `tOff (q / 8) + q % 8` of the block's inputs. -/
theorem trBytes_getElem? (cur : List E) {B q : Nat} (hB : B < cur.length / 64) (hq : q < 1536) :
    (trBytes cur B)[q]? = (cur.flatMap E.toBytes)[1536 * B + tOff (q / 8) + q % 8]? := by
  have e1 : q = 192 * (q / 192) + (96 * (q % 192 / 96) + (32 * (q % 96 / 32) + (8 * (q % 32 / 8) + q % 8))) := by
    omega
  rw [trBytes, e1, flatMap_getElem?_uniform _ (fun _ => x8Bytes_length _) _ (by omega),
    List.getElem?_range (by omega), Option.bind_some,
    x8Bytes_getElem? _ (by omega) (by omega) (by omega) (by omega), ← e1]
  have he : 64 * B + 8 * (4 * (q % 192 / 96) + q % 32 / 8) + q / 192 < cur.length := by omega
  have e2 : 1536 * B + tOff (q / 8) + q % 8 =
      24 * (64 * B + 8 * (4 * (q % 192 / 96) + q % 32 / 8) + q / 192) + (8 * (q % 96 / 32) + q % 8) := by
    unfold tOff; omega
  rw [e2, inBytes_getElem? cur he (by omega) (by omega)]
  simp only [grp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, Option.getD_some]

/-! ## Cuts from `f` on -/

section
variable [Host] {k S : Nat} {cur : List E} {m0 : MachineData}

theorem regions_base {c : Cut2} (hc : c.rs.take 5 = baseRs) (g : Nat → BitVec 64) (d : MachineData) :
    (c.envAt k g d).regions[0]? = some (g 17, 56) ∧ (c.envAt k g d).regions[1]? = some (g 18, 8) ∧
      (c.envAt k g d).regions[2]? = some (g 19, 32) ∧
      (c.envAt k g d).regions[3]? = some (g 20, 3584) ∧ (c.envAt k g d).regions[4]? = some (g 21, 8) := by
  have e : ∀ r < 5, (c.envAt k g d).regions[r]? = (baseRs.map fun p => (g p.1, p.2))[r]? := by
    intro r hr
    show (c.regions g)[r]? = _
    rw [Cut.regions_get, ← hc, List.getElem?_map, List.getElem?_take_of_lt hr]
  exact ⟨e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide)⟩

/-- **The writes of a walk from a cut from `f` on**, in its dirty ranges, are scratch. -/
theorem scratch_dirty (hpre : ProductsIntoPre S cur m0) (hS : 3704 ≤ S) {c : Cut2} (hc : c.rs.take 5 = baseRs)
    {g : Nat → BitVec 64} (hf : Fixed m0 48 g) (hl : LocOk m0 (g 20))
    (h21 : g 21 = g 20 - BitVec.ofNat 64 8) {d : MachineData} {a : BitVec 64}
    (h : InLim (c.envAt k g d) dirtyB a) : scratch m0 S a := by
  obtain ⟨h0, -, -, h3, h4⟩ := regions_base (k := k) hc g d
  have hsf := stack_facts hpre
  have h48 := rsp_sub_toNat hpre (n := 48) (by omega)
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hf.base_eq
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hl
  have l8 : (g 20 - BitVec.ofNat 64 8).toNat = (g 20).toNat - 8 := ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  refine inLim_of (fun q hq b sz hb => ?_) (fun q hq b sz hb => ?_) h
  · simp only [dirtyB, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> dsimp only at hb ⊢
    · rw [h0] at hb; cases hb
      rw [h17, BitVec.add_zero]
      exact rangeIn_scratch0 hpre (by rw [h48]; omega) (by rw [h48]; omega)
    · rw [h3] at hb; cases hb
      rw [BitVec.add_zero]
      exact rangeIn_scratch0 hpre (by omega) (by omega)
    · rw [h4] at hb; cases hb
      rw [h21, BitVec.add_zero]
      exact rangeIn_scratch0 hpre (by rw [l8]; omega) (by rw [l8]; omega)
  · simp only [dirtyB, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> dsimp only at hb ⊢
    · rw [h0] at hb; cases hb; rw [h17, h48]; omega
    · rw [h3] at hb; cases hb; omega
    · rw [h4] at hb; cases hb; rw [h21, l8]; omega

/-- **The writes of a walk from a cut from `f` on**, in its dirty ranges, are `W`. -/
theorem W_dirty (hpre : ProductsIntoPre S cur m0) (hS : 3704 ≤ S) {c : Cut2} (hc : c.rs.take 5 = baseRs)
    {g : Nat → BitVec 64} (hf : Fixed m0 48 g) (hl : LocOk m0 (g 20))
    (h21 : g 21 = g 20 - BitVec.ofNat 64 8) {d : MachineData} {a : BitVec 64}
    (h : InLim (c.envAt k g d) dirtyB a) : W S cur m0 a :=
  .inl (scratch_dirty hpre hS hc hf hl h21 h)

/-- A leaf of a walk from a cut from `f` on keeps `Base`'s memory. -/
theorem mem_dirty (hpre : ProductsIntoPre S cur m0) (hS : 3704 ≤ S) {c : Cut2} (hc : c.rs.take 5 = baseRs)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 48 (Out S m0) (Hout cur m0) c P g st) (hB : Base S cur m0 g st.data)
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hlim : writesWithin Sy dirtyB = true) :
    Mem S cur m0 st'.data :=
  mem_leaf hB.mem rfl hm hA.wf hlim fun _ h => W_dirty hpre hS hc hA.fixed hB.loc hB.ret h

/-- A leaf of a walk from a cut from `f` on changes only scratch memory. -/
theorem same_dirty (hpre : ProductsIntoPre S cur m0) (hS : 3704 ≤ S) {c : Cut2} (hc : c.rs.take 5 = baseRs)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 48 (Out S m0) (Hout cur m0) c P g st) (hB : Base S cur m0 g st.data)
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hlim : writesWithin Sy dirtyB = true) :
    SameOutside st.data.dmem st'.data.dmem (scratch m0 S) :=
  (hm.sameOutside_within hA.wf hlim).mono fun _ h => scratch_dirty hpre hS hc hA.fixed hB.loc hB.ret h

/-- The return slot's alias. -/
theorem alias_ret {c : Cut2} (hc : c.rs.take 5 = baseRs) {g : Nat → BitVec 64}
    (h21 : g 21 = g 20 - BitVec.ofNat 64 8) (d : MachineData) :
    (Sym.ptr 3 (-8)).eval (c.envAt k g d) =
      (c.envAt k g d).base 4 + BitVec.ofInt 64 0 := by
  obtain ⟨-, -, -, h3, h4⟩ := regions_base (k := k) hc g d
  show (c.envAt k g d).base 3 + BitVec.ofInt 64 (-8) = _
  rw [Env.base_eq h3, Env.base_eq h4, h21, show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide,
    BitVec.sub_eq_add_neg, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- The local area's and the table's alignment. -/
theorem alignB_ok {c : Cut2} (hc : c.rs.take 5 = baseRs) {g : Nat → BitVec 64}
    (hl : LocOk m0 (g 20)) (h19 : g 19 = tblAddr) (htal : tblAddr.toNat % 32 = 0)
    (d : MachineData) : ∀ q ∈ alignB, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  obtain ⟨-, -, h2, h3, -⟩ := regions_base (k := k) hc g d
  have hal : ∀ (r : Nat) (b : BitVec 64) (sz n : Nat), (c.envAt k g d).regions[r]? = some (b, sz) →
      b.toNat % 2 ^ n = 0 → n ≤ 6 →
      ((Sym.bin .and .W64 (.ptr r 0) (.lit (2 ^ n - 1))).eval (c.envAt k g d)).toNat < 1 :=
    fun r b sz n hb hbn hn => by
      show (BinOp.apply .and .W64 ((c.envAt k g d).base r + BitVec.ofInt 64 0)
        (BitVec.ofNat 64 (2 ^ n - 1))).toNat < 1
      rw [Env.base_eq hb]
      simp only [BinOp.apply, low, ext, BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.setWidth_eq]
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        have : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega); omega),
        Nat.and_two_pow_sub_one_eq_mod]
      omega
  obtain ⟨hl64, -, -⟩ := hl
  intro q hq
  simp only [alignB, alignFact, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact hal 3 _ _ 6 h3 hl64 le_rfl
  · exact hal 3 _ _ 5 h3 (by omega) (by omega)
  · exact hal 3 _ _ 4 h3 (by omega) (by omega)
  · exact hal 2 _ _ 5 h2 (by rw [h19]; exact htal) (by omega)
  · exact hal 2 _ _ 4 h2 (by rw [h19]; omega) (by omega)

/-- The table's base ghost, at a cut that places it. -/
theorem g19_of {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {Out' : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {fsz : Nat} (hA : At2 k m0 fsz Out' H c P g st) (hc : c.rs.take 5 = baseRs)
    (hlab : c.S.labels.lookup ".LCPI308_0" = some 2) : g 19 = tblAddr := by
  obtain ⟨-, -, h2, -, -⟩ := regions_base (k := k) hc g st.data
  rw [← Env.base_eq h2]
  exact hA.m.labels _ _ hlab

end

/-! ## The slices -/

section
variable [Host] {k S : Nat} {cur : List E} {m0 : MachineData}

/-- A range apart from the stack is apart from a range of it. -/
theorem apart_of_stack (hpre : ProductsIntoPre S cur m0) {b b2 : BitVec 64} {n n2 : Nat}
    (hap : Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) (h1 : (rspOf m0).toNat - S ≤ b2.toNat)
    (h2 : b2.toNat + n2 ≤ (rspOf m0).toNat + 8) : Apart b n b2 n2 := by
  unfold Apart at hap ⊢
  rw [rsp_sub_toNat hpre le_rfl] at hap
  omega

/-- A block's offset in the output, `384 B`, does not wrap. -/
theorem blk_bound (hpre : ProductsIntoPre S cur m0) {B : Nat} (h : B < cur.length / 64) : 384 * B < 2 ^ 64 := by
  have := (pre_parts hpre).2.2.2.2.1.1
  unfold NoWrap at this
  omega

/-- A part of the input: data memory, not wrapping, apart from the stack, not `W`. -/
theorem input_part (hpre : ProductsIntoPre S cur m0) (hS : 48 ≤ S) {o n : Nat} (hn : 0 < n)
    (h : o + n ≤ 24 * cur.length) :
    Mapped m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) n ∧ NoWrap (reg m0 .rdi + BitVec.ofNat 64 o) n ∧
      Apart (reg m0 .rdi + BitVec.ofNat 64 o) n (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      ∀ i < n, ¬W S cur m0 (reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
        ¬Out S m0 (reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, ⟨hnw, hb⟩, -, -, ⟨-, hap⟩, ⟨hnw2, hap2⟩, hio, -⟩ := pre_parts hpre
  have hsf := stack_facts hpre
  unfold NoWrap at hnw hnw2
  unfold Apart at hap hap2 hio
  rw [rsp_sub_toNat hpre le_rfl] at hap hap2
  have ho : (reg m0 .rdi + BitVec.ofNat 64 o).toNat = (reg m0 .rdi).toNat + o :=
    toNat_add_ofNat _ _ (by omega)
  refine ⟨fun i hi => ?_, by unfold NoWrap; rw [ho]; omega, by unfold Apart; rw [ho, rsp_sub_toNat hpre le_rfl]; omega,
    fun i hi => ⟨fun hw => ?_, fun hout => ?_⟩⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, hb (o + i) (by
      rw [flatMap_length_uniform _ E.toBytes_length]; omega)]
    rfl
  · have ht : (reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (reg m0 .rdi).toNat + o + i := by
      rw [toNat_add_ofNat _ _ (by omega), ho]
    rcases hw with hw | hw
    · rw [scratch_iff hpre, ht] at hw; omega
    · rw [out_iff hpre, ht] at hw; omega
  · rw [Out_iff hpre hS, toNat_add_ofNat _ _ (by omega), ho] at hout; omega

/-- A part of the output: data memory, not wrapping, apart from the stack and the input, `W`. -/
theorem output_part (hpre : ProductsIntoPre S cur m0) (hS : 48 ≤ S) {o n : Nat} (hn : 0 < n)
    (h : o + n ≤ 24 * (cur.length / 4)) :
    Mapped m0.dmem (reg m0 .rdx + BitVec.ofNat 64 o) n ∧ NoWrap (reg m0 .rdx + BitVec.ofNat 64 o) n ∧
      Apart (reg m0 .rdx + BitVec.ofNat 64 o) n (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      RangeIn (reg m0 .rdx + BitVec.ofNat 64 o) n (outR cur m0) ∧
      ∀ i < n, ¬Out S m0 (reg m0 .rdx + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, -, hm, -, ⟨hnw2, hap2⟩, -, -⟩ := pre_parts hpre
  have hsf := stack_facts hpre
  unfold NoWrap at hnw2
  unfold Apart at hap2
  rw [rsp_sub_toNat hpre le_rfl] at hap2
  have ho : (reg m0 .rdx + BitVec.ofNat 64 o).toNat = (reg m0 .rdx).toNat + o :=
    toNat_add_ofNat _ _ (by omega)
  refine ⟨fun i hi => ?_, by unfold NoWrap; rw [ho]; omega, by unfold Apart; rw [ho, rsp_sub_toNat hpre le_rfl]; omega,
    fun a h1 h2 => ?_, fun i hi hout => ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega)
  · rw [out_iff hpre]; omega
  · rw [Out_iff hpre hS, toNat_add_ofNat _ _ (by omega), ho] at hout; omega

end

end

end ProverAsm.Bus.X64.ProductsInto
