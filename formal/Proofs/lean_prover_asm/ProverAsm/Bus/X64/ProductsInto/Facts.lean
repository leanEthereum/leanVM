module

public import ProverAsm.Bus.X64.ProductsInto.Defs
public import ProverAsm.Bus.X64.ProductsInto.Cuts
public import ProverAsm.Bus.X64.Coarsen.Kit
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
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Coarsen LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-! ## Memory -/

/-- The table's address. -/
abbrev tblAddr [Kraken.Labels] : BitVec 64 := (Kraken.label! ".LCPI308_0").toBitVec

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
theorem pre_parts (hpre : PIPre S cur m0) :
    m0.df = false ∧ StackOk m0 S ∧
      RodataPre S productsIntoRodata
        [(reg m0 .rdi, 24 * cur.length), (reg m0 .rdx, 24 * (cur.length / 4))] m0 ∧
      (reg m0 .rsi).toNat = cur.length ∧ EsAt m0.dmem (reg m0 .rdi) cur ∧
      (reg m0 .rcx).toNat = cur.length / 4 ∧ Mapped m0.dmem (reg m0 .rdx) (24 * (cur.length / 4)) ∧
      OffStack m0 S (reg m0 .rdi) (24 * cur.length) ∧
      OffStack m0 S (reg m0 .rdx) (24 * (cur.length / 4)) ∧
      Apart (reg m0 .rdi) (24 * cur.length) (reg m0 .rdx) (24 * (cur.length / 4)) ∧
      GotAt m0 S [(reg m0 .rdi, 24 * cur.length), (reg m0 .rdx, 24 * (cur.length / 4))] ["memcpy"] := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, h11⟩ := hpre
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem stack_facts (hpre : PIPre S cur m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨(pre_parts hpre).2.1.1, (pre_parts hpre).2.1.2.1⟩

theorem rsp_sub_toNat (hpre : PIPre S cur m0) {n : Nat} (hn : n ≤ S) :
    (rspOf m0 - BitVec.ofNat 64 n).toNat = (rspOf m0).toNat - n :=
  rsp_sub (by have := (stack_facts hpre).1; omega)

theorem scratch_iff (hpre : PIPre S cur m0) {a : BitVec 64} :
    scratch m0 S a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  have := stack_facts hpre
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub_toNat hpre le_rfl]; omega), rsp_sub_toNat hpre le_rfl]
  omega

theorem out_iff (hpre : PIPre S cur m0) {a : BitVec 64} :
    outR cur m0 a ↔ (reg m0 .rdx).toNat ≤ a.toNat ∧
      a.toNat < (reg m0 .rdx).toNat + 24 * (cur.length / 4) := by
  have := (pre_parts hpre).2.2.2.2.2.2.2.2.1.1
  unfold NoWrap at this
  exact inRange_iff this

theorem Out_iff (hpre : PIPre S cur m0) (hS : 48 ≤ S) {a : BitVec 64} :
    Out S m0 a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 48 := by
  have := stack_facts hpre
  unfold Out
  rw [inRange_iff (by rw [rsp_sub_toNat hpre le_rfl]; omega), rsp_sub_toNat hpre le_rfl]
  omega

/-- The stack and the output slice are apart. -/
theorem out_not_scratch (hpre : PIPre S cur m0) {a : BitVec 64} (h : outR cur m0 a) :
    ¬scratchRet m0 S a := by
  obtain ⟨hnw, hap⟩ := (pre_parts hpre).2.2.2.2.2.2.2.2.1
  have := stack_facts hpre
  rw [out_iff hpre] at h
  unfold scratchRet
  unfold Apart at hap
  rw [rsp_sub_toNat hpre le_rfl] at hap
  rw [inRange_iff (by rw [rsp_sub_toNat hpre le_rfl]; omega), rsp_sub_toNat hpre le_rfl]
  omega

/-- A range of the stack below the frame is `W`. -/
theorem rangeIn_scratch (hpre : PIPre S cur m0) {b : BitVec 64} {n : Nat}
    (h1 : (rspOf m0).toNat - S ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m0).toNat) :
    RangeIn b n (W S cur m0) :=
  fun a ha1 ha2 => .inl ((scratch_iff hpre).mpr ⟨by omega, by omega⟩)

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
    (hs : SameOutside d d' X) (hx : ∀ a, X a → ¬outR cur m0 a) (hpre : PIPre S cur m0) :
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
theorem apart_stack (hpre : PIPre S cur m0) {b : BitVec 64} {n : Nat}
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
theorem stack_mapped (hpre : PIPre S cur m0) {b : BitVec 64} {n : Nat}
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

/-- The got slot: apart from the stack and the slices. -/
theorem got_facts (hpre : PIPre S cur m0) :
    NoWrap (gotAddr "memcpy") 8 ∧ Apart (gotAddr "memcpy") 8 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      Apart (gotAddr "memcpy") 8 (reg m0 .rdi) (24 * cur.length) ∧
      Apart (gotAddr "memcpy") 8 (reg m0 .rdx) (24 * (cur.length / 4)) := by
  obtain ⟨-, hnw, hap, har⟩ := (pre_parts hpre).2.2.2.2.2.2.2.2.2.2.1 "memcpy" (by simp)
  exact ⟨hnw, hap, har (reg m0 .rdi, _) (by simp), har (reg m0 .rdx, _) (by simp)⟩

end

/-! ## The executor's arithmetic at 64 bits -/

theorem badd (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, low, ext]

theorem bsub (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by
  simp [BinOp.apply, low, ext]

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
theorem locOk_realign (hpre : PIPre S cur m0) (hS : 3704 ≤ S) :
    LocOk m0 (((rspOf m0 - BitVec.ofNat 64 48) &&& BitVec.ofNat 64 18446744073709551552) -
      BitVec.ofNat 64 3584) := by
  have := stack_facts hpre
  have h48 := rsp_sub_toNat hpre (n := 48) (by omega)
  have ha := and_neg64 (rspOf m0 - BitVec.ofNat 64 48)
  rw [h48] at ha
  have hl : (((rspOf m0 - BitVec.ofNat 64 48) &&& BitVec.ofNat 64 18446744073709551552) -
      BitVec.ofNat 64 3584).toNat = (rspOf m0).toNat - 48 - ((rspOf m0).toNat - 48) % 64 - 3584 := by
    rw [rsp_sub (by rw [ha]; omega), ha]
  unfold LocOk
  rw [hl]
  omega

/-- The local area and the return slot: on the stack below the frame, apart from the GOT slot,
the table and the slices. -/
theorem loc_range (hpre : PIPre S cur m0) (hS : 3704 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) :
    (rspOf m0).toNat - S ≤ l.toNat - 8 ∧ l.toNat + 3584 ≤ (rspOf m0).toNat - 48 ∧ 8 ≤ l.toNat := by
  have := stack_facts hpre
  obtain ⟨_, h2, h3⟩ := hl
  omega

/-- A range of the stack below the frame: data memory, apart from the frame, the GOT slot and the
table, outer memory. -/
theorem stack_fresh (hpre : PIPre S cur m0) (hS : 48 ≤ S) {d : MachineData}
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

end

end ProverAsm.Bus.X64.ProductsInto
