module

public import NativeRustcX64.TreeFold.Step
public import NativeRustcX64.TreeFold.Words

/-!
# The address and the children `b1` writes (x86-64)

From the loop state at `b1` (`Inv m0 z z cur`), the 22 bytes at the frame's offset 42 are the level's
address (`adr_bytes`), and the 36 bytes at 88 its children (`children_bytes`).
-/

namespace NativeRustcX64.TreeFold

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Hasher NativeRustcX64.KeccakF
  NativeRustcX64.Sphincs.TreeFold

public section

variable [Labels] {env : Env} {m0 m st : MachineData} {z : Nat} {cur : List UInt8}

omit [Labels] in
theorem leafIdx_lt (m : MachineData) : leafIdx m < 2 ^ 32 := by
  have := leNat_lt (bytesOf m.dmem (kAt m + 16#64) 4)
  rw [length_bytesOf] at this
  exact this

omit [Labels] in
theorem keyOf_leaf (m : MachineData) : (keyOf m).leaf.toNat = leafIdx m := by
  have h := leafIdx_lt m
  unfold leafIdx at h ⊢
  show (UInt32.ofNat (leNat (bytesOf m.dmem (kAt m + 16#64) 4))).toNat = _
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

omit [Labels] in
theorem bytesAt_cat {d : DataMem} {a a₂ : BitVec 64} {l₁ l₂ : List UInt8} (h₁ : BytesAt d a l₁)
    (h₂ : BytesAt d a₂ l₂) (e : a + BitVec.ofNat 64 l₁.length = a₂) : BytesAt d a (l₁ ++ l₂) :=
  bytesAt_append h₁ (e ▸ h₂)

omit [Labels] in
theorem length_be32 (x : UInt32) : (be32 x).length = 4 := rfl
omit [Labels] in
theorem length_be64 (x : UInt64) : (be64 x).length = 8 := rfl

/-- The address `b1` writes at offset 42. -/
theorem adr_bytes (hinv : Inv m0 z z cur m) (hz : z < 32)
    (hmem : env.mem0 = m.dmem) (hb0 : env.base 0 = fr m0) (hreg : ∀ r, env.regs r = reg m r)
    (hwrite : ∀ {o n : Nat} {v : Sym}, o + n ≤ 600 →
      (∀ i < n, findWrite 0 (o + i) (after b1 headS).mem = some (v, i)) →
      BytesAt st.dmem (fr m0 + BitVec.ofNat 64 o) ((List.range n).map (byteOf (v.eval env)))) :
    BytesAt st.dmem (fr m0 + 42#64) (levelAdrs (keyOf m0) z) := by
  have hL := leafIdx_lt m0
  have p1 := hwrite (o := 42) (n := 1) (v := .un .trunc .W8 (.un (.zext .W8) .W32 (.load 0 23 1)))
    (by decide) b1_layer
  have p2 := hwrite (o := 43) (n := 8) (v := .reg .r12) (by decide) b1_tree
  have p3 := hwrite (o := 51) (n := 1) (v := .lit 2) (by decide) b1_type
  have p4 := hwrite (o := 52) (n := 4) (v := .lit 0) (by decide) b1_kp
  have p5 := hwrite (o := 56) (n := 4)
    (v := .un .trunc .W32 (.un .bswap .W32 (.un .trunc .W32 (.bin .add .W64 (.reg .r13) (.lit 1)))))
    (by decide) b1_w2
  have p6 := hwrite (o := 60) (n := 4)
    (v := .un .trunc .W32 (.un .bswap .W32 (.bin .shr .W32
      (.bin .shr .W64 (.reg .rbx) (.un .trunc .W32 (.reg .r13))) (.lit 1)))) (by decide) b1_w3
  have e1 : (List.range 1).map (byteOf (Sym.eval env
      (.un .trunc .W8 (.un (.zext .W8) .W32 (.load 0 23 1))))) = [layerB m0] := by
    show [byteOf (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (env.load 0 23 1))) 0] = _
    rw [byteOf_trunc _ _ _ (by decide), byteOf_zext _ _ _ _ (by decide) (by decide),
      byteOf_load (by decide) (by decide), hmem, hb0]
    have := hinv.layer 0 (by simp)
    simp only [List.getElem_singleton] at this
    rw [show fr m0 + 23#64 + BitVec.ofNat 64 0 = fr m0 + BitVec.ofNat 64 (23 + 0) by
      rw [add_ofNat_add]] at this
    rw [this]
    rfl
  have e2 : (List.range 8).map (byteOf (Sym.eval env (.reg .r12))) = be64 (keyOf m0).tree := by
    show (List.range 8).map (byteOf (env.regs .r12)) = _
    rw [hreg, hinv.r12, bytes_bswap64]
    rfl
  have e3 : (List.range 1).map (byteOf (Sym.eval env (.lit 2))) = [2] := by
    show (List.range 1).map (byteOf (BitVec.ofNat 64 2)) = [2]
    decide
  have e4 : (List.range 4).map (byteOf (Sym.eval env (.lit 0))) = be32 0 := by
    show (List.range 4).map (byteOf (BitVec.ofNat 64 0)) = be32 0
    decide
  have e5 : (List.range 4).map (byteOf (Sym.eval env
      (.un .trunc .W32 (.un .bswap .W32 (.un .trunc .W32 (.bin .add .W64 (.reg .r13) (.lit 1))))))) =
      be32 (z + 1).toUInt32 := by
    show (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32
      (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (env.regs .r13) (BitVec.ofNat 64 1)))))) = _
    rw [List.map_congr_left fun t ht => byteOf_trunc _ _ _ (by
      have := List.mem_range.mp ht; simp only [Width.bits]; omega), bytes_bswap32, hreg, hinv.r13,
      w2_val z (by omega)]
  have e6 : (List.range 4).map (byteOf (Sym.eval env
      (.un .trunc .W32 (.un .bswap .W32 (.bin .shr .W32
        (.bin .shr .W64 (.reg .rbx) (.un .trunc .W32 (.reg .r13))) (.lit 1)))))) =
      be32 ((keyOf m0).leaf.toNat >>> (z + 1)).toUInt32 := by
    show (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32
      (BinOp.apply .shr .W32 (BinOp.apply .shr .W64 (env.regs .rbx)
        (UnOp.apply .trunc .W32 (env.regs .r13))) (BitVec.ofNat 64 1))))) = _
    rw [List.map_congr_left fun t ht => byteOf_trunc _ _ _ (by
      have := List.mem_range.mp ht; simp only [Width.bits]; omega), bytes_bswap32, hreg, hreg,
      hinv.rbx, hinv.r13, w3_val _ _ hL (by omega)]
    rw [keyOf_leaf]
  rw [e1] at p1
  rw [e2] at p2
  rw [e3] at p3
  rw [e4] at p4
  rw [e5] at p5
  rw [e6] at p6
  have h12 := bytesAt_cat p1 p2 (by rw [List.length_singleton]; exact addr_eq (by decide))
  have h123 := bytesAt_cat h12 p3 (by
    rw [List.length_append, List.length_singleton, length_be64]; exact addr_eq (by decide))
  have h1234 := bytesAt_cat h123 p4 (by
    rw [List.length_append, List.length_append, List.length_singleton, length_be64,
      List.length_singleton]; exact addr_eq (by decide))
  have h12345 := bytesAt_cat h1234 p5 (by
    rw [List.length_append, List.length_append, List.length_append, List.length_singleton,
      length_be64, List.length_singleton, length_be32]; exact addr_eq (by decide))
  have h6 := bytesAt_cat h12345 p6 (by
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
      List.length_singleton, length_be64, List.length_singleton, length_be32, length_be32]
    exact addr_eq (by decide))
  convert h6 using 1
  simp only [levelAdrs, adrs, List.append_assoc, List.cons_append]
  rfl

omit [Labels] in
theorem length_levelAdrs (key : OtsKey) (z : Nat) : (levelAdrs key z).length = 22 := by
  simp [levelAdrs, adrs, length_be32, length_be64]

omit [Labels] in
theorem length_childrenOf (key : OtsKey) {cur sib : List UInt8} (hc : cur.length = 18)
    (hs : sib.length = 18) (z : Nat) : (childrenOf key cur sib z).length = 36 := by
  unfold childrenOf
  split <;> simp [hc, hs]

omit [Labels] in
theorem decide_true_of {P : Prop} [Decidable P] (h : P) : decide P = true := decide_eq_true h
omit [Labels] in
theorem decide_false_of {P : Prop} [Decidable P] (h : ¬P) : decide P = false := decide_eq_false h

/-- The children `b1` writes at offset 88. -/
theorem children_bytes {pz : BitVec 64} {sib : List UInt8} (hinv : Inv m0 z z cur m) (hz : z < 32)
    (hmem : env.mem0 = m.dmem) (hb0 : env.base 0 = fr m0) (hb1 : env.base 1 = pz)
    (hreg : ∀ r, env.regs r = reg m r) (hsib : bytesOf m.dmem pz 18 = sib) (hsl : sib.length = 18)
    (hwrite : ∀ {o n : Nat} {v : Sym}, o + n ≤ 600 →
      (∀ i < n, findWrite 0 (o + i) (after b1 headS).mem = some (v, i)) →
      BytesAt st.dmem (fr m0 + BitVec.ofNat 64 o) ((List.range n).map (byteOf (v.eval env)))) :
    BytesAt st.dmem (fr m0 + 88#64) (childrenOf (keyOf m0) cur sib z) := by
  have hC : condS.eval env = decide (leafIdx m0 >>> z &&& 1 = 0) := by
    show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1)
      (UnOp.apply .trunc .W32 (env.regs .r13))) (env.regs .rbx)) (BitVec.ofNat 64 0) = _
    rw [hreg, hreg, hinv.r13, hinv.rbx]
    exact cond_val _ _ (leafIdx_lt m0) (by omega)
  have Cb : bytesOf m.dmem (fr m0 + 24#64) 18 = cur := by
    have := bytesOf_of_bytesAt hinv.curB
    rwa [hinv.curlen] at this
  -- the loads' bytes
  have lc : ∀ {off n : Nat}, n ≤ 8 → off + n ≤ 18 → (hoff : fr m0 + 24#64 + BitVec.ofNat 64 off =
      fr m0 + BitVec.ofNat 64 (24 + off)) →
      (List.range n).map (byteOf (env.load 0 (24 + off) n)) = (cur.drop off).take n := by
    intro off n hn hle hoff
    rw [map_byteOf_load' env hn, hmem, hb0]
    exact slice_eq Cb hoff hle
  have ls : ∀ {off n : Nat}, n ≤ 8 → off + n ≤ 18 →
      (List.range n).map (byteOf (env.load 1 off n)) = (sib.drop off).take n := by
    intro off n hn hle
    rw [map_byteOf_load' env hn, hmem, hb1]
    exact slice_eq hsib rfl hle
  have c0 : fr m0 + 24#64 + BitVec.ofNat 64 0 = fr m0 + BitVec.ofNat 64 (24 + 0) := by
    rw [add_ofNat_add]
  have c8 : fr m0 + 24#64 + BitVec.ofNat 64 8 = fr m0 + BitVec.ofNat 64 (24 + 8) := by
    rw [add_ofNat_add]
  have c16 : fr m0 + 24#64 + BitVec.ofNat 64 16 = fr m0 + BitVec.ofNat 64 (24 + 16) := by
    rw [add_ofNat_add]
  have q88 := hwrite (o := 88) (n := 8) (v := .ite condS (.load 0 24 8) (.load 1 0 8))
    (by decide) b1_c88
  have q96 := hwrite (o := 96) (n := 8) (v := .ite condS (.load 0 32 8) (.load 1 8 8))
    (by decide) b1_c96
  have q104 := hwrite (o := 104) (n := 2)
    (v := tz16 (.ite condS (.un (.bytes 0 2) .W64 (tz16 (.load 0 40 2))) (.load 1 16 2)))
    (by decide) b1_c104
  have q106 := hwrite (o := 106) (n := 8) (v := .ite condS (.load 1 0 8) (.load 0 24 8))
    (by decide) b1_c106
  have q114 := hwrite (o := 114) (n := 8) (v := .ite condS (.load 1 8 8) (.load 0 32 8))
    (by decide) b1_c114
  have q122 := hwrite (o := 122) (n := 2)
    (v := tz16 (.ite condS (.load 1 16 2) (.un (.bytes 0 2) .W64 (tz16 (.load 0 40 2)))))
    (by decide) b1_c122
  have hcl : cur.length = 18 := hinv.curlen
  by_cases hbit : (keyOf m0).leaf.toNat >>> z &&& 1 = 0
  · have hc : condS.eval env = true := by
      rw [hC]; exact decide_true_of (by rw [keyOf_leaf] at hbit; exact hbit)
    have ev : ∀ {a b : Sym}, (Sym.ite condS a b).eval env = a.eval env := fun {a b} => by
      simp only [Sym.eval, hc]; rfl
    have l24 : (List.range 8).map (byteOf (env.load 0 24 8)) = (cur.drop 0).take 8 :=
      lc (off := 0) (n := 8) (by decide) (by decide) c0
    have l32 : (List.range 8).map (byteOf (env.load 0 32 8)) = (cur.drop 8).take 8 :=
      lc (off := 8) (n := 8) (by decide) (by decide) c8
    have l40 : (List.range 2).map (byteOf (env.load 0 40 2)) = (cur.drop 16).take 2 :=
      lc (off := 16) (n := 2) (by decide) (by decide) c16
    have s0 : (List.range 8).map (byteOf (env.load 1 0 8)) = (sib.drop 0).take 8 :=
      ls (off := 0) (n := 8) (by decide) (by decide)
    have s8 : (List.range 8).map (byteOf (env.load 1 8 8)) = (sib.drop 8).take 8 :=
      ls (off := 8) (n := 8) (by decide) (by decide)
    have s16 : (List.range 2).map (byteOf (env.load 1 16 2)) = (sib.drop 16).take 2 :=
      ls (off := 16) (n := 2) (by decide) (by decide)
    rw [show (List.range 8).map (byteOf (Sym.eval env (.ite condS (.load 0 24 8) (.load 1 0 8)))) =
      (cur.drop 0).take 8 from by rw [ev]; exact l24] at q88
    rw [show (List.range 8).map (byteOf (Sym.eval env (.ite condS (.load 0 32 8) (.load 1 8 8)))) =
      (cur.drop 8).take 8 from by rw [ev]; exact l32] at q96
    rw [show (List.range 8).map (byteOf (Sym.eval env (.ite condS (.load 1 0 8) (.load 0 24 8)))) =
      (sib.drop 0).take 8 from by rw [ev]; exact s0] at q106
    rw [show (List.range 8).map (byteOf (Sym.eval env (.ite condS (.load 1 8 8) (.load 0 32 8)))) =
      (sib.drop 8).take 8 from by rw [ev]; exact s8] at q114
    have t104 : (List.range 2).map (byteOf (Sym.eval env (tz16 (.ite condS
        (.un (.bytes 0 2) .W64 (tz16 (.load 0 40 2))) (.load 1 16 2))))) = (cur.drop 16).take 2 := by
      rw [← l40]
      apply List.map_congr_left
      intro t ht
      have ht' := List.mem_range.mp ht
      show byteOf (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32
        ((Sym.ite condS _ _).eval env))) t = _
      rw [ev, byteOf_tz16 _ ht']
      show byteOf (UnOp.apply (.bytes 0 2) .W64 (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16)
        .W32 (env.load 0 40 2)))) t = _
      rw [byteOf_bytes02 _ _ ht', byteOf_tz16 _ ht']
    have t122 : (List.range 2).map (byteOf (Sym.eval env (tz16 (.ite condS (.load 1 16 2)
        (.un (.bytes 0 2) .W64 (tz16 (.load 0 40 2))))))) = (sib.drop 16).take 2 := by
      rw [← s16]
      apply List.map_congr_left
      intro t ht
      have ht' := List.mem_range.mp ht
      show byteOf (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32
        ((Sym.ite condS _ _).eval env))) t = _
      rw [ev, byteOf_tz16 _ ht']
      rfl
    rw [t104] at q104
    rw [t122] at q122
    have h1 := bytesAt_three hcl q88 q96 (addr_eq (by decide)) q104 (addr_eq (by decide))
    have h2 := bytesAt_three hsl q106 q114 (addr_eq (by decide)) q122 (addr_eq (by decide))
    have := bytesAt_cat h1 h2 (by rw [hcl]; exact addr_eq (by decide))
    unfold childrenOf
    rw [ite_pos' hbit]
    exact this
  · have hc : condS.eval env = false := by
      rw [hC]; exact decide_false_of (by rw [keyOf_leaf] at hbit; exact hbit)
    have ev : ∀ {a b : Sym}, (Sym.ite condS a b).eval env = b.eval env := fun {a b} => by
      simp only [Sym.eval, hc]; rfl

    have l24 : (List.range 8).map (byteOf (env.load 0 24 8)) = (cur.drop 0).take 8 :=
      lc (off := 0) (n := 8) (by decide) (by decide) c0
    have l32 : (List.range 8).map (byteOf (env.load 0 32 8)) = (cur.drop 8).take 8 :=
      lc (off := 8) (n := 8) (by decide) (by decide) c8
    have l40 : (List.range 2).map (byteOf (env.load 0 40 2)) = (cur.drop 16).take 2 :=
      lc (off := 16) (n := 2) (by decide) (by decide) c16
    have s0 : (List.range 8).map (byteOf (env.load 1 0 8)) = (sib.drop 0).take 8 :=
      ls (off := 0) (n := 8) (by decide) (by decide)
    have s8 : (List.range 8).map (byteOf (env.load 1 8 8)) = (sib.drop 8).take 8 :=
      ls (off := 8) (n := 8) (by decide) (by decide)
    have s16 : (List.range 2).map (byteOf (env.load 1 16 2)) = (sib.drop 16).take 2 :=
      ls (off := 16) (n := 2) (by decide) (by decide)
    rw [show (List.range 8).map (byteOf (Sym.eval env (.ite condS (.load 0 24 8) (.load 1 0 8)))) =
      (sib.drop 0).take 8 from by rw [ev]; exact s0] at q88
    rw [show (List.range 8).map (byteOf (Sym.eval env (.ite condS (.load 0 32 8) (.load 1 8 8)))) =
      (sib.drop 8).take 8 from by rw [ev]; exact s8] at q96
    rw [show (List.range 8).map (byteOf (Sym.eval env (.ite condS (.load 1 0 8) (.load 0 24 8)))) =
      (cur.drop 0).take 8 from by rw [ev]; exact l24] at q106
    rw [show (List.range 8).map (byteOf (Sym.eval env (.ite condS (.load 1 8 8) (.load 0 32 8)))) =
      (cur.drop 8).take 8 from by rw [ev]; exact l32] at q114
    have t104 : (List.range 2).map (byteOf (Sym.eval env (tz16 (.ite condS
        (.un (.bytes 0 2) .W64 (tz16 (.load 0 40 2))) (.load 1 16 2))))) = (sib.drop 16).take 2 := by
      rw [← s16]
      apply List.map_congr_left
      intro t ht
      have ht' := List.mem_range.mp ht
      show byteOf (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32
        ((Sym.ite condS _ _).eval env))) t = _
      rw [ev, byteOf_tz16 _ ht']
      rfl
    have t122 : (List.range 2).map (byteOf (Sym.eval env (tz16 (.ite condS (.load 1 16 2)
        (.un (.bytes 0 2) .W64 (tz16 (.load 0 40 2))))))) = (cur.drop 16).take 2 := by
      rw [← l40]
      apply List.map_congr_left
      intro t ht
      have ht' := List.mem_range.mp ht
      show byteOf (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32
        ((Sym.ite condS _ _).eval env))) t = _
      rw [ev, byteOf_tz16 _ ht']
      show byteOf (UnOp.apply (.bytes 0 2) .W64 (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16)
        .W32 (env.load 0 40 2)))) t = _
      rw [byteOf_bytes02 _ _ ht', byteOf_tz16 _ ht']
    rw [t104] at q104
    rw [t122] at q122
    have h1 := bytesAt_three hsl q88 q96 (addr_eq (by decide)) q104 (addr_eq (by decide))
    have h2 := bytesAt_three hcl q106 q114 (addr_eq (by decide)) q122 (addr_eq (by decide))
    have := bytesAt_cat h1 h2 (by rw [hsl]; exact addr_eq (by decide))
    unfold childrenOf
    rw [ite_neg' hbit]
    exact this

end

end NativeRustcX64.TreeFold
