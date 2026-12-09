module

public import NativeRustcX64.SphincsVerify.Fors.TreeWords

/-!
# Copies of 18 bytes by loads and stores (x86-64)

An 18-byte value is copied by two 8-byte and one 2-byte load and store (`copy18`), possibly
selected between two such sources by a condition (`sel18`, the children's pair). The bytes of the
loads: a load's bytes (`bytes_load`), the 2 bytes loaded zero-extended and truncated
(`bytes_load2`), through `bytes 0 2` (`bytes_load2b`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Fors.Tree

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash

public section

/-- The value of the third store: the 2 bytes `u` truncated to 16 bits. -/
@[expose] def st2 (u : Sym) : Sym := .un .trunc .W16 (.un (.zext .W16) .W32 u)

/-- **A copy of 18 bytes**: three stores whose values' bytes are the 18 bytes `X`. -/
theorem copy18 [Labels] {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    {b : BitVec 64} {sz o : Nat} (hb : env.regions[0]? = some (b, sz)) (ho : o + 18 ≤ sz)
    {v1 v2 u3 : Sym} (w1 : covers S.mem 0 o 8 v1 = true) (w2 : covers S.mem 0 (o + 8) 8 v2 = true)
    (w3 : covers S.mem 0 (o + 16) 2 (st2 u3) = true) {X : List UInt8} (hX : X.length = 18)
    (e1 : (List.range 8).map (byteOf (v1.eval env)) = X.take 8)
    (e2 : (List.range 8).map (byteOf (v2.eval env)) = (X.drop 8).take 8)
    (e3 : (List.range 2).map (byteOf (u3.eval env)) = X.drop 16) :
    BytesAt m'.dmem (b + BitVec.ofNat 64 o) X := by
  have a1 := bytesAt_write_val hm hb (by omega) w1
  have a2 := bytesAt_write_val hm hb (by omega) w2
  have a3 := bytesAt_write_val hm hb (by omega) w3
  rw [e1] at a1
  rw [e2] at a2
  have e3' : (List.range 2).map (byteOf ((st2 u3).eval env)) = X.drop 16 := by
    rw [← e3]
    apply List.map_congr_left
    intro t ht
    exact bytes_tz .W16 (by decide) (u3.eval env) (by simpa using List.mem_range.mp ht)
  rw [e3'] at a3
  rw [← List.take_append_drop 8 X, ← List.take_append_drop 8 (X.drop 8),
    List.drop_drop]
  have hX8 : (X.drop 8).drop 8 = X.drop 16 := List.drop_drop ..
  have hl2 : (X.drop 8).length = 10 := by simp [hX]
  rw [show (X.take 8 ++ ((X.drop 8).take 8 ++ (X.drop (8 + 8)))) = X.take 8 ++ ((X.drop 8).take 8 ++ X.drop 16) from rfl]
  refine BytesAt.append a1 (BytesAt.append ?_ ?_)
  · rw [List.length_take, Nat.min_eq_left (by omega), addr_add_add]
    simpa using a2
  · rw [List.length_take, Nat.min_eq_left (by omega), List.length_take, Nat.min_eq_left (by omega),
      addr_add_add, addr_add_add]
    simpa [show 8 + (8 + 8) = 8 + 8 + 8 from rfl] using a3

/-- **A copy of 18 bytes**, the third store's value `v3` of the 2 bytes. -/
theorem copy18' [Labels] {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    {b : BitVec 64} {sz o : Nat} (hb : env.regions[0]? = some (b, sz)) (ho : o + 18 ≤ sz)
    {v1 v2 v3 : Sym} (w1 : covers S.mem 0 o 8 v1 = true) (w2 : covers S.mem 0 (o + 8) 8 v2 = true)
    (w3 : covers S.mem 0 (o + 16) 2 v3 = true) {X : List UInt8} (hX : X.length = 18)
    (e1 : (List.range 8).map (byteOf (v1.eval env)) = X.take 8)
    (e2 : (List.range 8).map (byteOf (v2.eval env)) = (X.drop 8).take 8)
    (e3 : (List.range 2).map (byteOf (v3.eval env)) = X.drop 16) :
    BytesAt m'.dmem (b + BitVec.ofNat 64 o) X := by
  have a1 := bytesAt_write_val hm hb (by omega) w1
  have a2 := bytesAt_write_val hm hb (by omega) w2
  have a3 := bytesAt_write_val hm hb (by omega) w3
  rw [e1] at a1
  rw [e2] at a2
  rw [e3] at a3
  have hl2 : (X.drop 8).length = 10 := by simp [hX]
  rw [← List.take_append_drop 8 X, ← List.take_append_drop 8 (X.drop 8), List.drop_drop]
  refine BytesAt.append a1 (BytesAt.append ?_ ?_)
  · rw [List.length_take, Nat.min_eq_left (by omega), addr_add_add]
    simpa using a2
  · rw [List.length_take, Nat.min_eq_left (by omega), List.length_take, Nat.min_eq_left (by omega),
      addr_add_add, addr_add_add]
    simpa [show 8 + (8 + 8) = 8 + 8 + 8 from rfl] using a3

/-- **A copy of 18 bytes into region `j`**, the third store's value `v3` of the 2 bytes. -/
theorem copy18w [Labels] {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    {j : Nat} {b : BitVec 64} {sz o : Nat} (hb : env.regions[j]? = some (b, sz)) (ho : o + 18 ≤ sz)
    {v1 v2 v3 : Sym} (w1 : covers S.mem j o 8 v1 = true) (w2 : covers S.mem j (o + 8) 8 v2 = true)
    (w3 : covers S.mem j (o + 16) 2 v3 = true) {X : List UInt8} (hX : X.length = 18)
    (e1 : (List.range 8).map (byteOf (v1.eval env)) = X.take 8)
    (e2 : (List.range 8).map (byteOf (v2.eval env)) = (X.drop 8).take 8)
    (e3 : (List.range 2).map (byteOf (v3.eval env)) = X.drop 16) :
    BytesAt m'.dmem (b + BitVec.ofNat 64 o) X := by
  have a1 := bytesAt_write_val hm hb (by omega) w1
  have a2 := bytesAt_write_val hm hb (by omega) w2
  have a3 := bytesAt_write_val hm hb (by omega) w3
  rw [e1] at a1
  rw [e2] at a2
  rw [e3] at a3
  have hl2 : (X.drop 8).length = 10 := by simp [hX]
  rw [← List.take_append_drop 8 X, ← List.take_append_drop 8 (X.drop 8), List.drop_drop]
  refine BytesAt.append a1 (BytesAt.append ?_ ?_)
  · rw [List.length_take, Nat.min_eq_left (by omega), addr_add_add]
    simpa using a2
  · rw [List.length_take, Nat.min_eq_left (by omega), List.length_take, Nat.min_eq_left (by omega),
      addr_add_add, addr_add_add]
    simpa [show 8 + (8 + 8) = 8 + 8 + 8 from rfl] using a3

/-- A 4-byte load, zero-extended: the bytes and four zeros. -/
theorem bytes_load4 {env : Env} {k o : Nat} {bs : List UInt8}
    (h : BytesAt env.mem0 (env.base k + BitVec.ofNat 64 o) bs) (hl : bs.length = 4) :
    (List.range 8).map (byteOf (env.load k o 4)) = bs ++ [0, 0, 0, 0] := by
  have hlt : (env.load k o 4).toNat < 2 ^ 32 := by
    unfold Env.load
    have := natOfBytes_lt ((List.range 4).map fun i =>
      (env.mem0.get? (env.base k + BitVec.ofNat 64 (o + i))).getD 0)
    simp only [List.length_map, List.length_range] at this
    rw [ofBytes_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact this
  apply List.ext_getElem (by simp [hl])
  intro t h1 h2
  simp only [List.getElem_map, List.getElem_range]
  by_cases ht : t < 4
  · rw [List.getElem_append_left (by omega), byteOf_load ht (by decide), ← addr_add_add,
      h t (by omega)]
    rfl
  · rw [List.getElem_append_right (by omega)]
    have h8 : 2 ^ 32 ≤ 2 ^ (8 * t) := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [byteOf, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt h8)]
    show UInt8.ofNat 0 = (List.replicate 4 (0 : UInt8))[t - bs.length]'(by simp at h1; simp; omega)
    rw [List.getElem_replicate]
    rfl

/-- The 2 bytes of a truncated 8-byte load. -/
theorem bytes_trunc16load {env : Env} {k o : Nat} {bs : List UInt8}
    (h : BytesAt env.mem0 (env.base k + BitVec.ofNat 64 o) bs) (hl : bs.length = 8) :
    (List.range 2).map (byteOf (UnOp.apply .trunc .W16 (env.load k o 8))) = bs.take 2 := by
  rw [show bs.take 2 = ((List.range 8).map (byteOf (env.load k o 8))).take 2 by
    rw [bytes_load h hl (by decide)]]
  rw [← List.map_take, List.take_range]
  apply List.map_congr_left
  intro t ht
  exact InlineTh.byteOf_ext_low .W16 _ (by simpa using List.mem_range.mp ht)

/-- **A copy of 18 bytes selected** by a condition `c` between two sources: the stores' values
are `ite c` of the sources' values. -/
theorem sel18 [Labels] {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    {b : BitVec 64} {sz o : Nat} (hb : env.regions[0]? = some (b, sz)) (ho : o + 18 ≤ sz)
    {c : SBool} {t : Bool} (hc : c.eval env = t) {u1 u2 u3 v1 v2 v3 : Sym}
    (w1 : covers S.mem 0 o 8 (.ite c u1 v1) = true)
    (w2 : covers S.mem 0 (o + 8) 8 (.ite c u2 v2) = true)
    (w3 : covers S.mem 0 (o + 16) 2 (st2 (.ite c u3 v3)) = true) {X Y : List UInt8}
    (hX : X.length = 18) (hY : Y.length = 18)
    (eu1 : (List.range 8).map (byteOf (u1.eval env)) = X.take 8)
    (eu2 : (List.range 8).map (byteOf (u2.eval env)) = (X.drop 8).take 8)
    (eu3 : (List.range 2).map (byteOf (u3.eval env)) = X.drop 16)
    (ev1 : (List.range 8).map (byteOf (v1.eval env)) = Y.take 8)
    (ev2 : (List.range 8).map (byteOf (v2.eval env)) = (Y.drop 8).take 8)
    (ev3 : (List.range 2).map (byteOf (v3.eval env)) = Y.drop 16) :
    BytesAt m'.dmem (b + BitVec.ofNat 64 o) (if t then X else Y) := by
  cases t
  · refine copy18 hm hb ho w1 w2 w3 hY ?_ ?_ ?_
    · simpa [Sym.eval, hc] using ev1
    · simpa [Sym.eval, hc] using ev2
    · simpa [Sym.eval, hc] using ev3
  · refine copy18 hm hb ho w1 w2 w3 hX ?_ ?_ ?_
    · simpa [Sym.eval, hc] using eu1
    · simpa [Sym.eval, hc] using eu2
    · simpa [Sym.eval, hc] using eu3

/-- The bytes of 2 bytes loaded and truncated, through `bytes 0 2`. -/
theorem bytes_load2b {env : Env} {k o : Nat} {bs : List UInt8} (hl : bs.length = 2)
    (h : BytesAt env.mem0 (env.base k + BitVec.ofNat 64 o) bs) :
    (List.range 2).map (byteOf (UnOp.apply (.bytes 0 2) .W64
      (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32 (env.load k o 2))))) = bs := by
  rw [← bytes_load h hl (by decide)]
  apply List.map_congr_left
  intro t ht
  have ht' : t < 2 := List.mem_range.mp ht
  show byteOf (Sym.bytesOf _ 0 2) t = _
  rw [InlineTh.byteOf_bytesOf _ ht' (by omega), Nat.zero_add]
  exact bytes_tz .W16 (by decide) _ (by simpa using ht')

/-- Bytes `d .. d + n` of the 18 bytes at `8816` loaded. -/
theorem bytes_curLoad [Labels] {env : Env} {X : List UInt8}
    (hX : BytesAt env.mem0 (env.base 0 + BitVec.ofNat 64 8816) X) {d n : Nat} (hd : d + n ≤ X.length)
    (hn : n ≤ 8) :
    (List.range n).map (byteOf ((Sym.load 0 (8816 + d) n).eval env)) = (X.drop d).take n := by
  have := BytesAt.slice hX d n
  rw [addr_add_add] at this
  exact bytes_load this (by simp; omega) hn

/-- Bytes `d .. d + n` of bytes at the frame's offset `o0` loaded. -/
theorem bytes_frameLoad [Labels] {env : Env} {o0 : Nat} {X : List UInt8}
    (hX : BytesAt env.mem0 (env.base 0 + BitVec.ofNat 64 o0) X) {d n : Nat} (hd : d + n ≤ X.length)
    (hn : n ≤ 8) :
    (List.range n).map (byteOf ((Sym.load 0 (o0 + d) n).eval env)) = (X.drop d).take n := by
  have := BytesAt.slice hX d n
  rw [addr_add_add] at this
  exact bytes_load this (by simp; omega) hn

/-- Zeros at a part of zeros. -/
theorem zeros_at {d : DataMem} {a : BitVec 64} {n : Nat} (h : BytesAt d a (List.replicate n 0))
    (k m : Nat) (hk : k + m ≤ n) : BytesAt d (a + BitVec.ofNat 64 k) (List.replicate m 0) := by
  have := BytesAt.slice h k m
  rwa [List.drop_replicate, List.take_replicate, show min m (n - k) = m by omega] at this

/-- Bytes `d .. d + n` of the 18 bytes at the signature's offset `k` loaded by an indexed load. -/
theorem bytes_pathLoad [Labels] {env : Env} {k : Nat} {Y : List UInt8} (hv : env.vars 0 = BitVec.ofNat 64 k)
    (hk : k < 2 ^ 64)
    (hY : BytesAt env.mem0 (env.base 0 + BitVec.ofNat 64 (14508 + k)) Y) {d n : Nat}
    (hd : d + n ≤ Y.length) (hn : n ≤ 8) :
    (List.range n).map (byteOf ((Sym.loadx 0 (14508 + d) (.var 0) n).eval env)) = (Y.drop d).take n := by
  have := BytesAt.slice hY d n
  rw [addr_add_add] at this
  have e : (Sym.loadx 0 (14508 + d) (.var 0) n).eval env = env.load 0 (14508 + d + k) n := by
    show env.load 0 (14508 + d + (env.vars 0).toNat) n = _
    rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  rw [e]
  exact bytes_load (by rw [show 14508 + d + k = 14508 + k + d by omega]; exact this) (by simp; omega) hn

end

end NativeRustcX64.SphincsVerifyProof.Fors.Tree
