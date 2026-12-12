module

public import NativeRustcArm.XmssVerify.Epilogue
public import NativeRustcArm.XmssVerify.Parse.Exec

/-!
# What the parse's proof shares

- blocks run in pieces (`infix_take`, `infix_drop`), a counted loop (`count_loop`);
- a region pointer's value (`eval_ptrN`), a register a block keeps (`regIs_keep`);
- a block's writes inside an interval of a region (`sameOutside_hull`), bytes no write of a block
  reaches (`unwritten`, `kept_unwritten`), bytes a block stored from loads (`copies`, `copy`), a
  register stored whole (`bytesAt_regW`), words' bytes
  (`bytesAt_words`), frame bytes kept by a change elsewhere
  in the frame (`keep`), the invariant in a state with the same memory (`frame_of_same`);
- the frame before the invariant holds (`frame_mapped0`, `area_of_inRange`), the frame and an
  input buffer as an environment's regions (`wf_frame_ext`), slices of the raw signature
  (`sig_sub`, `apart_sig`);
- the bytes: the key's loads (`load_pk`), the leaf index's (`load_e`, `bytes_u32`), the parsed
  signature in rustc's layout as slices of the raw bytes (`sigMem_eq`).
-/

namespace NativeRustcArm.XmssVerifyProof.Parse

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym LeanVM.Protocol.KeccakHash Native.Keccak

public section

/-! ## Blocks in pieces, loops -/

theorem infix_take {α : Type} {l m : List α} {k n : Nat} (h : l.IsInfixAt m k) :
    (l.take n).IsInfixAt m k := by
  obtain ⟨t, ht⟩ := h
  refine ⟨l.drop n ++ t, ?_⟩
  rw [← List.append_assoc, List.take_append_drop, ht]

theorem infix_drop {α : Type} {l m : List α} {k n : Nat} (h : l.IsInfixAt m k)
    (hn : n ≤ l.length) : (l.drop n).IsInfixAt m (k + n) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  rw [← List.drop_drop, ← ht, List.drop_append_of_le_length hn]

/-- **A counted loop**: from turn `j < N` in `P j`, each turn reaches the exit `Q` or turn
`j + 1 < N`. -/
theorem count_loop {σ : Type} {tr : σ → (σ → Prop) → Prop} {Q : σ → Prop} {P : Nat → σ → Prop}
    (N : Nat)
    (step : ∀ j s, j < N → P j s → Eventually tr (fun s' ↦ Q s' ∨ (j + 1 < N ∧ P (j + 1) s')) s) :
    ∀ {j s}, j < N → P j s → Eventually tr Q s := by
  intro j s hj h
  refine Sym.loop (fun n s ↦ ∃ j, j < N ∧ n = N - j ∧ P j s) (fun n s ⟨j, hj, hn, h⟩ ↦ ?_)
    ⟨j, hj, rfl, h⟩
  refine eventually_weaken _ _ _ _ (fun s' h' ↦ ?_) (step j s hj h)
  rcases h' with hq | ⟨hj', hp⟩
  · exact Or.inl hq
  · exact Or.inr ⟨N - (j + 1), by omega, j + 1, hj', rfl, hp⟩

/-! ## Values and registers -/

theorem add_ofInt_zero (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := by simp

theorem add_ofNat_zero (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := by simp

section
variable [Labels]

/-- A region pointer's value. -/
theorem eval_ptrN {m : MachineData} {regions : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {i : Nat} {b : BitVec 64} {n : Nat} (h : regions[i]? = some (b, n)) (o : Nat) :
    Sym.eval (Env.ofMachine m regions vars) (.ptr i (o : Int)) = b + BitVec.ofNat 64 o := by
  show Env.base _ i + _ = _
  rw [Env.base_ofMachine m regions vars h, BitVec.ofInt_natCast]

/-- **A register a block keeps.** -/
theorem regIs_keep {m m' : MachineData} {regions : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {S : SState} (hm : Match (Env.ofMachine m regions vars) S m')
    {x : XReg} (h : S.reg x = some (.reg x)) {v : BitVec 64} (hv : Run.RegIs m x v) :
    Run.RegIs m' x v :=
  (hm.regs x _ h).trans hv

/-! ## Memory after a block -/

variable {env : Env} {S : SState} {m : MachineData}

/-- **A block's writes in an interval of region `ri`**: memory changed only there. -/
theorem sameOutside_hull (hm : Match env S m) (hwf : env.WF) {ri : Nat} {B : BitVec 64}
    {sz lo hi : Nat} (hb : env.regions[ri]? = some (B, sz)) (hhi : hi ≤ sz)
    (hall : S.mem.all (fun w ↦ w.r == ri && decide (lo ≤ w.off) && decide (w.off + w.n ≤ hi)) =
      true) :
    SameOutside env.mem0 m.dmem (InRange (B + BitVec.ofNat 64 lo) (hi - lo)) := by
  have hnw := hwf.noWrap ri B sz hb
  intro p hp
  apply hm.get?_mem0 hwf
  rintro ⟨w, hw, b, sz', hb', h1, h2⟩
  have := List.all_eq_true.mp hall w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨⟨hr, hlo⟩, hhi'⟩ := this
  rw [hr, hb] at hb'
  simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  apply hp
  rw [Sym.inRange_iff (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega),
    Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- Byte `i` of region `r` holds the byte at `o' + i` of region `r'` that a load read. -/
@[expose] def copies (ws : List Write) (r o r' o' n : Nat) : Bool :=
  (List.range n).all fun i ↦
    match findWrite r (o + i) ws with
    | some (.load r'' off k, u) => r'' == r' && off + u == o' + i && decide (u < k) && decide (k ≤ 8)
    | _ => false

/-- **Bytes stored from loads**: where the newest write of each byte of `o .. o + n` in region
`r` is a load of the bytes `o' .. o' + n` of region `r'` (`copies`), they hold what those held. -/
theorem copy (hm : Match env S m) {r o r' o' n : Nat} {B : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (B, sz)) (hle : o + n ≤ sz) (hc : copies S.mem r o r' o' n = true)
    {bs : List UInt8} (hl : bs.length = n)
    (h : BytesAt env.mem0 (env.base r' + BitVec.ofNat 64 o') bs) :
    BytesAt m.dmem (B + BitVec.ofNat 64 o) bs := by
  intro i hi
  have hc := List.all_eq_true.mp hc i (List.mem_range.mpr (hl ▸ hi))
  rw [addr_add, hm.mem r B sz hb (o + i) (by omega)]
  unfold memByte
  split at hc
  · rename_i r'' off k u hf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨rfl, hoff⟩, hu⟩, hk⟩ := hc
    rw [hf]
    simp only [Sym.eval, Option.some.injEq]
    rw [byteOf_load hu hk, hoff, ← addr_add, h i hi]
    rfl
  · cases hc

/-- No write of `ws` covers bytes `o .. o + n` of region `r`. -/
@[expose] def unwritten (ws : List Write) (r o n : Nat) : Bool :=
  (List.range n).all fun i ↦ (findWrite r (o + i) ws).isNone

/-- **Bytes no write reaches** (`unwritten`, decided on the literal state) are kept. -/
theorem kept_unwritten (hm : Match env S m) {r o : Nat} {B : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (B, sz)) {bs : List UInt8} (hle : o + bs.length ≤ sz)
    (hc : unwritten S.mem r o bs.length = true) (h : BytesAt env.mem0 (B + BitVec.ofNat 64 o) bs) :
    BytesAt m.dmem (B + BitVec.ofNat 64 o) bs := by
  intro i hi
  have hc := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [Option.isNone_iff_eq_none] at hc
  rw [addr_add, hm.mem r B sz hb (o + i) (by omega)]
  unfold memByte
  rw [hc, ← addr_add]
  exact h i hi

/-- **A register stored whole**: its word's bytes. -/
theorem bytesAt_regW {m m' : MachineData} {regions : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {S : SState} (hm : Match (Env.ofMachine m regions vars) S m')
    {ri : Nat} {B : BitVec 64} {sz : Nat} (hb : regions[ri]? = some (B, sz)) {o : Nat}
    (hle : o + 8 ≤ sz) {x : XReg} (hc : covers S.mem ri o 8 (.reg x) = true) :
    BytesAt m'.dmem (B + BitVec.ofNat 64 o) (wordBytes (m.regs.getXReg x)) := by
  have := bytesAt_write_val hm hb hle hc
  rwa [← Hasher.wordBytes_ofBitVec] at this

end

/-- Words' bytes from each word's. -/
theorem bytesAt_words {d : DataMem} :
    ∀ (ws : List UInt64) {a : BitVec 64},
      (∀ i (h : i < ws.length), BytesAt d (a + BitVec.ofNat 64 (8 * i)) (wordBytes ws[i])) →
      BytesAt d a (wordsBytes ws)
  | [], _, _ => fun i hi ↦ by simp [wordsBytes] at hi
  | w :: ws, a, h => by
    have h0 := h 0 (by simp)
    simp only [Nat.mul_zero, List.getElem_cons_zero] at h0
    rw [add_ofNat_zero] at h0
    have : wordsBytes (w :: ws) = wordBytes w ++ wordsBytes ws := rfl
    rw [this]
    refine BytesAt.append h0 (bytesAt_words ws fun i hi ↦ ?_)
    have := h (i + 1) (by simp; omega)
    rw [List.getElem_cons_succ] at this
    rw [length_wordBytes, addr_add, show 8 + 8 * i = 8 * (i + 1) by omega]
    exact this

/-! ## The frame -/

section
variable (r : Run) [Labels]

/-- **The frame's bytes** `a .. a + n` are mapped in a state keeping the entry's, and do not wrap. -/
theorem frame_mapped0 (hpre : r.Pre) {d : DataMem} (hk : Kept r.m0.dmem d) {a n : Nat}
    (h : a + n ≤ 5184) : Mapped d (r.off a) n ∧ NoWrap (r.off a) n := by
  have hb := r.base_toNat hpre
  have hw := r.below_toNat hpre
  have := r.m0.regs.SP.toNat_lt
  have ho := r.off_toNat hpre (a := a) (by omega)
  refine ⟨fun i hi ↦ hk _ ?_, by unfold NoWrap; omega⟩
  have hm := hpre.1.2.2 (592 + a + i) (by simp only [Run.xmssStack_eq]; omega)
  have he : r.m0.regs.SP.toBitVec - BitVec.ofNat 64 xmssStack + BitVec.ofNat 64 (592 + a + i) =
      r.off a + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [Sym.toNat_add_ofNat (r.off a) i (by omega), ho, Sym.toNat_add_ofNat _ _ (by
      unfold stackBelow at hw; omega)]
    unfold stackBelow at hw
    omega
  rwa [he] at hm

/-- A frame byte is in the stack area. -/
theorem area_of_inRange (hpre : r.Pre) {a n : Nat} (ha : a + n ≤ 5184) {p : BitVec 64}
    (h : InRange (r.off a) n p) : r.StackArea p := by
  have hb := r.base_toNat hpre
  have := r.m0.regs.SP.toNat_lt
  have ho := r.off_toNat hpre (a := a) (by omega)
  rw [Sym.inRange_iff (by rw [ho]; omega), ho] at h
  rw [r.stackArea_iff hpre]
  omega

/-- **The frame and an input buffer apart from the stack area** make a well-formed environment. -/
theorem wf_frame_ext (hpre : r.Pre) {d : MachineData} (hk : Kept r.m0.dmem d.dmem)
    {a : BitVec 64} {n : Nat} (hmap : Mapped d.dmem a n) (hw : NoWrap a n)
    (hA : Apart a n (stackBelow r.m0 xmssStack) xmssStack) (vars : Nat → BitVec 64) :
    (Env.ofMachine d [(r.base, 5184), (a, n)] vars).WF := by
  have h0 := frame_mapped0 r hpre hk (a := 0) (n := 5184) le_rfl
  have hA0 := r.apart_off_ext hpre (a := 0) (n := 5184) le_rfl hA
  rw [Run.off_zero] at h0 hA0
  exact Env.wf_of ⟨h0, ⟨hmap, hw⟩, trivial⟩ (List.pairwise_pair.mpr hA0)

/-- A slice of the raw signature is mapped and does not wrap. -/
theorem sig_sub (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {s k : Nat} (h : s + k ≤ 1894)
    (hk : 0 < k) :
    Mapped m.dmem (r.sigPtr + BitVec.ofNat 64 s) k ∧ NoWrap (r.sigPtr + BitVec.ofNat 64 s) k := by
  obtain ⟨hm, hw⟩ := r.sig_mapped hpre hF
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [addr_add]
    exact hm (s + i) (by omega)
  · unfold NoWrap at *
    rw [Sym.toNat_add_ofNat _ _ (by omega)]
    omega

/-- A slice of the raw signature is apart from the stack area. -/
theorem apart_sig (hpre : r.Pre) {s k : Nat} (h : s + k ≤ 1894) (hk : 0 < k) :
    Apart (r.sigPtr + BitVec.ofNat 64 s) k (stackBelow r.m0 xmssStack) xmssStack := by
  obtain ⟨-, hw, hA⟩ := r.pre_sig hpre
  unfold Apart NoWrap at *
  rw [Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- **Frame bytes kept** by a change in another range of the frame. -/
theorem keep (hpre : r.Pre) {d d' : DataMem} {o a n : Nat} {bs : List UInt8}
    (h : BytesAt d (r.off o) bs) (hs : SameOutside d d' (InRange (r.off a) n))
    (hd : o + bs.length ≤ a ∨ a + n ≤ o) (ho : o + bs.length ≤ 5184) (ha : a + n ≤ 5184) :
    BytesAt d' (r.off o) bs :=
  bytesAt_of_sameOutside h hs fun i hi hin ↦ by
    have hb := r.base_toNat hpre
    have := r.m0.regs.SP.toNat_lt
    rw [Run.off_add, Sym.inRange_iff (by rw [r.off_toNat hpre (by omega)]; omega),
      r.off_toNat hpre (by omega), r.off_toNat hpre (by omega)] at hin
    omega

omit [Labels] in
/-- **The frame's invariant** in a state with the same memory, SP and X29. -/
theorem frame_of_same {m m' : MachineData} (hF : r.Frame m) (hd : m'.dmem = m.dmem)
    (hsp : m'.regs.SP = m.regs.SP) (h29 : m'.regs.getXReg .X29 = m.regs.getXReg .X29) :
    r.Frame m' :=
  hF.of_block (by rw [hsp]; exact hF.1) (by rw [h29]; exact hF.2.1)
    (R := fun _ ↦ False) (fun p _ ↦ by rw [hd]) (fun _ h ↦ h.elim) (fun p h ↦ by rw [hd]; exact h)

end

/-! ## The bytes -/

/-- The 4 bytes' number is `u32Of`'s. -/
theorem ofBytes_take4 {bs : List UInt8} (h : bs.length = 4) :
    BitVec.ofInt 64 (Int.ofBytes bs) = BitVec.ofNat 64 (u32Of bs).toNat := by
  have hlt := natOfBytes_lt bs
  rw [h, natOfBytes_eq_leNat] at hlt
  rw [ofBytes_natCast, BitVec.ofInt_natCast, natOfBytes_eq_leNat, u32Of,
    List.take_of_length_le (by omega), UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by simpa using hlt)]

/-- The low 4 bytes of a `u32`'s number are its little-endian bytes. -/
theorem bytes_u32 (x : UInt32) :
    (List.range 4).map (byteOf (BitVec.ofNat 64 x.toNat)) = u32Bytes x := by
  apply List.ext_getElem (by simp [u32Bytes, leBytes])
  intro t h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, u32Bytes, leBytes]
  have hx := x.toNat_lt
  simp only [byteOf, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.pow_mul]

theorem toBitVec_toUInt64 (x : UInt32) : x.toUInt64.toBitVec = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := x.toNat_lt
  simp only [UInt64.toNat_toBitVec, UInt32.toNat_toUInt64, BitVec.toNat_ofNat]
  omega

theorem slice_add (b : List UInt8) (o x y : Nat) :
    slice b o (x + y) = slice b o x ++ slice b (o + x) y := by
  simp only [slice, List.take_add, List.drop_drop]

/-- `count` `n`-byte slices from `off`, side by side, are the `n count` bytes from `off`. -/
theorem flatten_slices (b : List UInt8) (off n : Nat) :
    ∀ count, ((List.range count).map fun i ↦ slice b (off + n * i) n).flatten =
      slice b off (n * count)
  | 0 => by simp [slice]
  | c + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, flatten_slices b off n c,
      Nat.mul_succ, slice_add]
    simp

/-- **The parsed signature in rustc's layout** is the raw bytes from `1318` (the path), those from
`22` (the chain values), the leaf index and the randomizer (bytes `4` to `22`). -/
theorem sigMem_eq (sb : List UInt8) :
    sigMem (Signature.fromBytes sb) = slice sb 1318 576 ++ (slice sb 22 1296 ++
      (u32Bytes (u32Of (sb.take 4)) ++ slice sb 4 18)) := by
  rw [sigMem]
  have h1 := flatten_slices sb 1318 18 32
  have h2 := flatten_slices sb 22 18 72
  exact congrArg₂ (· ++ ·) h1 (congrArg₂ (· ++ ·) h2 rfl)

namespace Run

variable (r : Run)

theorem length_sl {a n : Nat} (h : a + n ≤ 1894) : (slice r.sigB a n).length = n :=
  length_slice (by rw [r.hsig]; exact h)

theorem e_eq : r.e = u32Of (r.sigB.take 4) := rfl

/-- **The leaf index** as a 4-byte load of the raw signature's first bytes. -/
theorem load_e {env : Env} {ri : Nat} (h : BytesAt env.mem0 (env.base ri) r.sigB) :
    env.load ri 0 4 = r.e.toUInt64.toBitVec := by
  have h4 := bytesAt_slice h 0 4 (by rw [r.hsig]; omega)
  rw [List.drop_zero] at h4
  have hl : (r.sigB.take 4).length = 4 := by simp [r.hsig]
  rw [Env.load_of_bytesAt hl h4, ofBytes_take4 hl, toBitVec_toUInt64, e_eq]

/-- The key's `n` bytes at `o` as a load. -/
theorem load_pk {env : Env} {ri : Nat} (h : BytesAt env.mem0 (env.base ri) r.pkB) {o n : Nat}
    (ho : o + n ≤ 36) :
    env.load ri o n = BitVec.ofInt 64 (Int.ofBytes ((r.pkB.drop o).take n)) :=
  Env.load_of_bytesAt (by simp [r.hpk]; omega) (bytesAt_slice h o n (by rw [r.hpk]; exact ho))

end Run

end

end NativeRustcArm.XmssVerifyProof.Parse
