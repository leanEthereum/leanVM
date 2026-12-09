module

public import NativeRustcX64.XmssVerify.Blocks

/-!
# What the parse's proof shares (x86-64)

- The bytes a block stored: loaded whole or by `movzwl`/`movw` (`loadOf`, `copies`, `copy`), a
  register stored whole (`holdsReg`, `bytesAt_reg`, `bytesAt_words`).
- A block's writes inside an interval of one region (`writesIn`, `sameOutside_hull`); the frame's
  invariant after it (`frame_of_hull`); frame bytes kept by a change elsewhere (`fact_keep`).
- In an environment whose regions 0 and 1 are the frame's (the input buffers added): the frame's
  invariant after a block (`frame_of_block`), at a call (`atCall_of_block`), the bytes it does not
  write (`bytesAt_of_block`).
- Registers kept (`keepsRegs`), counted loops (`count_loop`), a loop's exit test (`loop_exit`),
  addresses (`alias_neg`, `bv_lin`, `eval_ptr`, `pc_next`).
- The leaf index as `movl` loads it (`ofBytes_take4`) and stores it (`bytes_trunc`); the parsed
  signature's chain values and path as slices (`flatten_slices`).
-/

namespace NativeRustcX64.XmssVerifyProof.Parse

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The writes of a state in region `ri`, between `lo` and `hi`. -/
def writesIn (S : SState) (ri lo hi : Nat) : Bool :=
  S.mem.all fun w => w.r == ri && decide (lo ≤ w.off) && decide (w.off + w.n ≤ hi)

/-- `S` keeps `S₀`'s registers `rs`, which `S₀` knows. -/
def keepsRegs (rs : List Reg64) (S₀ S : SState) : Bool :=
  rs.all fun x => (S₀.reg x).isSome && S.reg x == S₀.reg x

/-- The load a stored value is: a load, or a 2-byte load through `movzwl` and `movw`. -/
def loadOf : Sym → Option (Nat × Nat × Nat)
  | .load r o k => some (r, o, k)
  | .un .trunc .W16 (.un (.zext .W16) .W32 (.load r o 2)) => some (r, o, 2)
  | _ => none

/-- Byte `i` of region `r` holds the byte at `o' + i` of region `r'` that a load read. -/
def copies (ws : List Write) (r o r' o' n : Nat) : Bool :=
  (List.range n).all fun i =>
    match findWrite r (o + i) ws with
    | some (v, u) =>
      match loadOf v with
      | some (r'', off, k) => r'' == r' && off + u == o' + i && decide (u < k) && decide (k ≤ 8)
      | none => false
    | none => false

/-- The 8 bytes at `o` of region `r` are register `x`'s, stored whole. -/
def holdsReg (ws : List Write) (r o : Nat) (x : Reg64) : Bool :=
  (List.range 8).all fun i =>
    match findWrite r (o + i) ws with
    | some (.reg y, u) => y == x && u == i
    | _ => false

end

public section

/-! ## Memory after a block -/

section
variable [Labels] {env : Env} {S : SState} {m : MachineData}

/-- **A block's writes in an interval of region `ri`**: memory changed only there. -/
theorem sameOutside_hull (hm : Match env S m) (hwf : env.WF) {ri : Nat} {B : BitVec 64}
    {sz lo hi : Nat} (hb : env.regions[ri]? = some (B, sz)) (hhi : hi ≤ sz)
    (hall : writesIn S ri lo hi = true) :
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

omit [Labels] in
/-- `movzwl` then `movw` store a 2-byte load's bytes. -/
theorem byteOf_trunc_zext16 (x : BitVec 64) {u : Nat} (hu : u < 2) :
    byteOf (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32 x)) u = byteOf x u := by
  have hv : (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32 x)).toNat = x.toNat % 2 ^ 16 := by
    simp only [UnOp.apply, ext, Sym.low, BitVec.toNat_setWidth]
    show x.toNat % 2 ^ 16 % 2 ^ 32 % 2 ^ 64 % 2 ^ 16 % 2 ^ 64 = _
    omega
  rw [byteOf_mod, byteOf_mod, hv]
  congr 1
  interval_cases u <;> simp only [Nat.reduceMul, Nat.reducePow, Nat.div_one] <;> omega

/-- **A stored load's bytes** (`loadOf`). -/
theorem byteOf_loadOf {v : Sym} {r o k : Nat} (h : loadOf v = some (r, o, k)) {u : Nat}
    (hu : u < k) : byteOf (v.eval env) u = byteOf (env.load r o k) u := by
  unfold loadOf at h
  split at h
  · cases h
    rfl
  · cases h
    exact byteOf_trunc_zext16 _ hu
  · cases h

/-- **Bytes stored from loads**. -/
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
  · rename_i v u hf
    rw [hf]
    simp only [Option.some.injEq]
    split at hc
    · rename_i r'' off k hv
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨rfl, hoff⟩, hu⟩, hk⟩ := hc
      rw [byteOf_loadOf hv hu, byteOf_load hu hk, hoff, ← addr_add, h i hi]
      rfl
    · cases hc
  · cases hc

omit [Labels] in
theorem getElem_wordBytes (v : BitVec 64) {i : Nat}
    (hi : i < (wordBytes (UInt64.ofBitVec v)).length) :
    (wordBytes (UInt64.ofBitVec v))[i] = byteOf v i := by
  simp only [Hasher.wordBytes_ofBitVec, List.getElem_map, List.getElem_range]

/-- **A register stored whole**: its bytes. -/
theorem bytesAt_reg (hm : Match env S m) {r o : Nat} {B : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (B, sz)) (hle : o + 8 ≤ sz) {x : Reg64}
    (hc : holdsReg S.mem r o x = true) {v : UInt64} (hv : env.regs x = v.toBitVec) :
    BytesAt m.dmem (B + BitVec.ofNat 64 o) (wordBytes v) := by
  intro i hi
  have hi8 : i < 8 := by rwa [length_wordBytes] at hi
  have hc := List.all_eq_true.mp hc i (List.mem_range.mpr hi8)
  rw [addr_add, hm.mem r B sz hb (o + i) (by omega)]
  unfold memByte
  split at hc
  · rename_i y u hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hy, rfl⟩ := hc
    cases Reg64.eq_of_beq hy
    rw [hf]
    simp only [Sym.eval, Option.some.injEq]
    rw [hv]
    exact (getElem_wordBytes v.toBitVec _).symm
  · cases hc

end

/-- Words' bytes from each word's. -/
theorem bytesAt_words {d : DataMem} :
    ∀ (ws : List UInt64) {a : BitVec 64},
      (∀ i (h : i < ws.length), BytesAt d (a + BitVec.ofNat 64 (8 * i)) (wordBytes ws[i])) →
      BytesAt d a (Native.Keccak.wordsBytes ws)
  | [], _, _ => fun i hi => by simp [Native.Keccak.wordsBytes] at hi
  | w :: ws, a, h => by
    have h0 := h 0 (by simp)
    simp only [Nat.mul_zero, List.getElem_cons_zero] at h0
    rw [show a + BitVec.ofNat 64 0 = a by simp] at h0
    have : Native.Keccak.wordsBytes (w :: ws) = wordBytes w ++ Native.Keccak.wordsBytes ws := rfl
    rw [this]
    refine BytesAt.append h0 (bytesAt_words ws fun i hi => ?_)
    have := h (i + 1) (by simp; omega)
    rw [List.getElem_cons_succ] at this
    rw [length_wordBytes, addr_add, show 8 + 8 * i = 8 * (i + 1) by omega]
    exact this

/-- A region pointer's value. -/
theorem eval_ptr [Labels] {env : Env} {i : Nat} {b : BitVec 64} {n : Nat}
    (h : env.regions[i]? = some (b, n)) (o : Int) :
    Sym.eval env (.ptr i o) = b + BitVec.ofInt 64 o := by
  show Env.base env i + _ = _
  rw [Env.base_eq h]

/-- A pointer into the frame, region 0 its base. -/
theorem eval_base [Labels] (r : Run) {env : Env} {i n : Nat}
    (h : env.regions[i]? = some (r.base, n)) (o : Nat) :
    Sym.eval env (.ptr i (o : Int)) = r.off o := by
  rw [eval_ptr h, BitVec.ofInt_natCast]
  rfl

/-! ## Registers kept -/

theorem keepsRegs_regs [Labels] {env : Env} {rs : List Reg64} {S₀ S : SState}
    {m m' : MachineData} (hm : Match env S₀ m) (hm' : Match env S m')
    (h : keepsRegs rs S₀ S = true) : ∀ x ∈ rs, m'.regs.get64 x = m.regs.get64 x := by
  simp only [keepsRegs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  intro x hx
  obtain ⟨hs, he⟩ := h x hx
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
  exact Match.reg_eq hm hm' hv (he.trans hv)

/-! ## Loops and addresses -/

/-- **A counted loop**: from turn `j < N` in `P j`, each turn reaches the exit `Q` or turn
`j + 1 < N`. -/
theorem count_loop {σ : Type} {tr : σ → (σ → Prop) → Prop} {Q : σ → Prop} {P : Nat → σ → Prop}
    (N : Nat)
    (step : ∀ j s, j < N → P j s → Eventually tr (fun s' => Q s' ∨ (j + 1 < N ∧ P (j + 1) s')) s) :
    ∀ {j s}, j < N → P j s → Eventually tr Q s := by
  intro j s hj h
  refine loop (fun n s => ∃ j, j < N ∧ n = N - j ∧ P j s) (fun n s ⟨j, hj, hn, h⟩ => ?_)
    ⟨j, hj, rfl, h⟩
  refine eventually_weaken _ _ _ _ (fun s' h' => ?_) (step j s hj h)
  rcases h' with hq | ⟨hj', hp⟩
  · exact Or.inl hq
  · exact Or.inr ⟨N - (j + 1), by omega, j + 1, hj', rfl, hp⟩

/-- An address a negative constant below another. -/
theorem alias_neg {A B : BitVec 64} (k : Nat) (h : A + BitVec.ofNat 64 k = B) :
    A = B + BitVec.ofInt 64 (-(k : Int)) := by
  subst h
  rw [BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.add_assoc]
  simp

/-- Linear arithmetic of addresses: the frame's and the input buffers', with constants. -/
macro "bv_lin" : tactic => `(tactic| (
  try simp only [Run.off, Run.pkPtr, Run.msgPtr, Run.sigPtr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  try simp only [show Width.W64.bits = 64 from rfl]
  omega))

theorem pc_next (r : Run) [Host] {st : MachineState} {a b : Nat} {ds : List Directive}
    (h : st.pc = Host.addrOf (r.k + a + ds.length)) (hb : a + ds.length = b) : st.pc = r.pc b := by
  rw [h, Nat.add_assoc, hb]
  rfl

/-- **A loop's exit test**: `X ≠ L` jumps back, `X = L` falls through. -/
theorem loop_exit [Labels] {env : Env} {X : Sym} {L : Nat} {lab : Label} {next : Int64}
    {st : MachineState} (hpc : PcOk env (.cond (.not (.cmp .eq .W64 X (.lit L))) lab) next st)
    {v : Nat} (hv : X.eval env = BitVec.ofNat 64 v) (hv' : v < 2 ^ 64) (hL : L < 2 ^ 64) :
    (v ≠ L → st.pc = Labels.label lab) ∧ (v = L → st.pc = next) := by
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, hv] at hpc
  constructor
  · intro h
    rw [Sym.ite_pos] at hpc
    · exact hpc
    · simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv', Nat.mod_eq_of_lt hL] at this
      exact h this
  · rintro rfl
    rw [Sym.ite_neg (by simp)] at hpc
    exact hpc

/-! ## The frame after a block -/

section
variable (r : Run) [Labels]

/-- **Frame bytes kept** by a change in another range of the frame. -/
theorem fact_keep (hpre : r.Pre) {d d' : DataMem} {o a n : Nat} {bs : List UInt8}
    (h : BytesAt d (r.off o) bs) (hs : SameOutside d d' (InRange (r.off a) n))
    (hd : o + bs.length ≤ a ∨ a + n ≤ o) (ho : o + bs.length ≤ 5688) (ha : a + n ≤ 5688) :
    BytesAt d' (r.off o) bs :=
  bytesAt_of_sameOutside h hs fun i hi ↦ by
    rw [Run.off_add]
    exact r.not_inRange_off hpre ha (by omega) (by omega)

/-- **The frame's invariant after a block** that writes only the frame's bytes `d + lo .. d + hi`
(region `ri` the frame from `d`) below the saved registers, RSP the base. -/
theorem frame_of_hull (hpre : r.Pre) {m m' : MachineData} (hF : r.Frame m)
    {regions : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {ri d n lo hi : Nat} (hb : regions[ri]? = some (r.off d, n)) (hn : hi ≤ n) (hlo : lo ≤ hi)
    (hhi : d + hi ≤ 5640) {S' : SState} (hm' : Match (Env.ofMachine m regions vars ret) S' m')
    (hwf : (Env.ofMachine m regions vars ret).WF) (hw : writesIn S' ri lo hi = true)
    (hsp : rspOf m' = r.base) :
    r.Frame m' ∧ SameOutside m.dmem m'.dmem (InRange (r.off (d + lo)) (hi - lo)) := by
  have hout := sameOutside_hull hm' hwf hb (lo := lo) (hi := hi) hn hw
  rw [Run.off_add] at hout
  exact ⟨Run.Frame.of_change hF.2.1 hF.2.2.1 hF.2.2.2 hsp hout
    (fun _ h ↦ r.inRange_off hpre (by omega) h) (hm'.kept hwf), hout⟩

/-- The places a block's writes cover, regions 0 and 1 the frame's: in the stack area, off the
saved registers (`Run.frameWrites`). -/
theorem written_frame (hpre : r.Pre) {env : Env}
    (h0 : env.regions[0]? = some (r.base, frameRegion))
    (h1 : env.regions[1]? = some (r.base - 16#64, 16)) {S : SState}
    (hw : Run.frameWrites S = true) :
    ∀ p, Sym.Written env S p → r.StackArea p ∧ ¬InRange (r.off 5640) 48 p := by
  have hb := r.base_toNat hpre
  rintro p ⟨w, hwm, b, sz, hr, h1', h2⟩
  simp only [Run.frameWrites, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hw
  have hs := r.off_toNat hpre (a := 5640) (by decide)
  rw [r.stackArea_iff hpre, Sym.inRange_iff (by rw [hs]; omega), hs]
  rcases hw w hwm with ⟨hw0, hwn⟩ | ⟨hw1, hwn⟩
  · rw [hw0, h0] at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    omega
  · rw [hw1, h1] at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hlo : (r.base - 16#64).toNat = r.base.toNat - 16 := toNat_sub_ofNat (by omega)
    omega

/-- **The frame's invariant after a block** of an environment whose regions 0 and 1 are the
frame's. -/
theorem frame_of_block (hpre : r.Pre) {m m' : MachineData} (hF : r.Frame m) {env : Env}
    (h0 : env.regions[0]? = some (r.base, frameRegion))
    (h1 : env.regions[1]? = some (r.base - 16#64, 16)) {S : SState} (hm : Match env S m')
    (hwf : env.WFRo) (hsp : S.reg .rsp = some (.ptr 0 0)) (hw : Run.frameWrites S = true)
    (hmem : env.mem0 = m.dmem := by rfl) : r.Frame m' :=
  Run.Frame.of_change hF.2.1 hF.2.2.1 hF.2.2.2
    (by rw [rspOf, hm.regs .rsp _ hsp, eval_ptr h0]; simp)
    (hmem ▸ hm.sameOutside_ro hwf) (written_frame r hpre h0 h1 hw) (hmem ▸ hm.kept_ro hwf)

/-- **At a call after a block** of an environment whose regions 0 and 1 are the frame's. -/
theorem atCall_of_block (hpre : r.Pre) {m m' : MachineData} (hF : r.Frame m) {env : Env}
    (h0 : env.regions[0]? = some (r.base, frameRegion))
    (h1 : env.regions[1]? = some (r.base - 16#64, 16)) {S : SState} (hm : Match env S m')
    (hwf : env.WFRo) (hsp : S.reg .rsp = some (.ptr 0 (-8))) (hw : Run.frameWrites S = true)
    (hmem : env.mem0 = m.dmem := by rfl) : r.AtCall m' := by
  have hF' := Run.Frame.of_change hF.2.1 hF.2.2.1 hF.2.2.2 (m' := { m' with regs := m.regs })
    hF.1 (hmem ▸ hm.sameOutside_ro hwf) (written_frame r hpre h0 h1 hw) (hmem ▸ hm.kept_ro hwf)
  refine ⟨?_, hF'.2.1, hF'.2.2.1, hF'.2.2.2⟩
  rw [rspOf, hm.regs .rsp _ hsp, eval_ptr h0]
  rw [show BitVec.ofInt 64 (-8) = -8#64 by decide]
  bv_omega

/-- **Frame bytes a block does not write** (`Run.noWriteIn`) are kept, in an environment whose
regions 0 and 1 are the frame's. -/
theorem bytesAt_of_block (hpre : r.Pre) {m m' : MachineData} {env : Env}
    (h0 : env.regions[0]? = some (r.base, frameRegion))
    (h1 : env.regions[1]? = some (r.base - 16#64, 16)) {S : SState} (hm : Match env S m')
    (hwf : env.WFRo) {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 5688)
    (h : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn S o bs.length = true)
    (hmem : env.mem0 = m.dmem := by rfl) : BytesAt m'.dmem (r.off o) bs := by
  have hb := r.base_toNat hpre
  have hoff := r.off_toNat hpre (a := o) (by omega)
  refine bytesAt_of_sameOutside h (hmem ▸ hm.sameOutside_ro hwf)
    fun i hi ⟨w, hwm, b, sz, hr, hl1, hl2⟩ ↦ ?_
  simp only [Run.noWriteIn, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hn
  rw [Sym.toNat_add_ofNat _ _ (by omega), hoff] at hl1 hl2
  rcases hn w hwm with ⟨hr', hw⟩ | ⟨hr', hw⟩
  · rw [hr', h0] at hr
    cases hr
    omega
  · rw [hr', h1] at hr
    cases hr
    have hlo : (r.base - 16#64).toNat = r.base.toNat - 16 := toNat_sub_ofNat (by omega)
    rw [hlo] at hl1 hl2
    omega

end

/-! ## The leaf index -/

/-- **The leaf index as `movl` loads it**: the 4 bytes' number is `u32Of`'s. -/
theorem ofBytes_take4 {bs : List UInt8} (h : bs.length = 4) :
    BitVec.ofInt 64 (Int.ofBytes bs) = BitVec.ofNat 64 (u32Of bs).toNat := by
  have hlt := natOfBytes_lt bs
  rw [h, natOfBytes_eq_leNat] at hlt
  rw [ofBytes_natCast, BitVec.ofInt_natCast, natOfBytes_eq_leNat, u32Of,
    List.take_of_length_le (by omega), UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by simpa using hlt)]

/-- **The leaf index as `movl` stores it**: the low 4 bytes of a register holding it are its
little-endian bytes. -/
theorem bytes_trunc (x : UInt32) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (BitVec.ofNat 64 x.toNat))) =
      u32Bytes x := by
  apply List.ext_getElem (by simp [u32Bytes, leBytes])
  intro t h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, u32Bytes, leBytes]
  have hv : (UnOp.apply .trunc .W32 (BitVec.ofNat 64 x.toNat)).toNat = x.toNat := by
    have hx := x.toNat_lt
    simp only [UnOp.apply, ext, Sym.low, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    show x.toNat % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = _
    omega
  rw [byteOf, hv, Nat.pow_mul]

/-! ## The parsed signature's parts -/

/-- `count` 18-byte slices from `off`, side by side, are the `18 count` bytes from `off`. -/
theorem flatten_slices (b : List UInt8) (off : Nat) :
    ∀ count, ((List.range count).map fun i ↦ slice b (off + 18 * i) 18).flatten =
      slice b off (18 * count)
  | 0 => by simp [slice]
  | c + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, flatten_slices b off c]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      slice]
    rw [show 18 * (c + 1) = 18 * c + 18 by omega, List.take_add, List.drop_drop]

end

end NativeRustcX64.XmssVerifyProof.Parse
