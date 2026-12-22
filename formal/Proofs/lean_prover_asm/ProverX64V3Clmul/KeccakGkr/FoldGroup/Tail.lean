module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.TailFacts
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Model
public import ProverAsm.Runtime.LibcWitness.Bcmp
public import Elf.X64.Sym.Cfg.Frame

/-!
# `fold_group::<N>`'s tail: from the columns to the return (x86-64)

`tailSpec_of`: from the cut `ColsAt` at the limb loop's head, the machine returns as
`FoldGroupPost` asks. The run:

1. the limb loop, three passes (`limb_step`): the head (`hd_block`), the column loop and the
   transpose of each half (`col_loop`, `tr_block`); after limb `kk`, the words' buffer holds the
   transposed accumulators of the limbs below `kk + 1` (`LimbAt`, `wb`);
2. `movq $-512, %rax` (`mv_block`) and the `F192` loop (`f192_loop`): `out` holds the rows' words
   as `F192`s;
3. the epilogue (`ep_block`): the pushed registers restored, the return.

The words' buffer's byte `o` is byte `o % 256 / 8` of accumulator `o % 8` of limb `o / 512`, half
`o % 512 / 256` (`wb`), the model's `storeWords` (`words_byte'`), so that `out` holds
`ProverAsm.Mle.foldColumns` of the columns, which is `foldGroup` (`foldGroup_getD_eq`).
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Mle ProverAsm.Runtime LeanVM.Parameters

@[expose] public section

/-- Byte `o` of the words' buffer: of the transposed accumulators of limb `o / 512`, half
`o % 512 / 256`. -/
def wb (nibs : Nat → Nat → Nat → UInt8) (cols : Nat → Nat → UInt8) (N o : Nat) : UInt8 :=
  trByte (columnAcc nibs cols N (o / 512) (o % 512 / 256)) (o % 256)

/-- **The instance's layout**: the columns and the words' buffer apart inside the locals, the
registers distinct, the registers the tail changes pushed. -/
def NumOk (N : Nat) : Prop :=
  0 < N ∧ N ≤ 64 ∧ frame N = frameBytes N + 8 ∧
  (colsOff N + 64 * N ≤ wordsOff N ∨ wordsOff N + 1536 ≤ colsOff N) ∧
  colsOff N + 64 * N ≤ locals N ∧ wordsOff N + 1536 ≤ locals N ∧ 4 ≤ (pushed N).length ∧
  nibR N ≠ .rax ∧ nibR N ≠ .rcx ∧ nibR N ≠ .rsp ∧
  limbR N ≠ .rax ∧ limbR N ≠ .rcx ∧ limbR N ≠ .rsp ∧ limbR N ≠ nibR N ∧
  halfR N ≠ .rax ∧ halfR N ≠ .rcx ∧ halfR N ≠ .rsp ∧ halfR N ≠ limbR N ∧ halfR N ≠ nibR N ∧
  outR N ≠ .rax ∧ outR N ≠ .rcx ∧ outR N ≠ .rsp ∧ outR N ≠ limbR N ∧ outR N ≠ nibR N ∧
  limbR N ∈ pushed N ∧ nibR N ∈ pushed N ∧ outR N ∈ pushed N ∧ Reg64.rsp ∉ pushed N

/-- What the limb loop reads at the cut `m`: the columns, the nibble tables (apart from the words'
buffer), the frame not wrapping around, the words' buffer mapped, the mask, the columns' upper
half's address. -/
structure LoopIn (N : Nat) (m : MachineData) (nib : BitVec 64) (cols : Nat → Nat → UInt8)
    (nibs : Nat → Nat → Nat → UInt8) : Prop where
  num : NumOk N
  fnw : (reg m .rsp).toNat + frameBytes N + 8 ≤ 2 ^ 64
  colsAt : ∀ j < N, ∀ q < 64,
    m.dmem.get? (reg m .rsp + BitVec.ofNat 64 (colsOff N + 64 * j + q)) = some (cols j q)
  nibAt : ∀ e < 24 * N, ∀ h < 2, ∀ i < 32,
    m.dmem.get? (nib + BitVec.ofNat 64 (64 * e + 32 * h + i)) = some (nibs e h i)
  nibNw : nib.toNat + 1536 * N ≤ 2 ^ 64
  nibOut : ∀ o < 1536 * N,
    1536 ≤ (nib + BitVec.ofNat 64 o - (reg m .rsp + BitVec.ofNat 64 (wordsOff N))).toNat
  wMap : Mapped m.dmem (reg m .rsp + BitVec.ofNat 64 (wordsOff N)) 1536
  mask : (m.zmms.get512 .mm0).setWidth 256 = nibbleMask
  halfV : reg m (halfR N) = reg m .rsp + BitVec.ofNat 64 (colsOff N + 32)

/-- **The machine at the limb loop's head** (at `pc`) before limb `kk`: the limb and nibble
registers advanced `kk` times, the others but RAX and RCX as at the cut `m`, the words' buffer
written for the limbs below `kk`. -/
def LimbAt (N : Nat) (m : MachineData) (nib : BitVec 64) (cols : Nat → Nat → UInt8)
    (nibs : Nat → Nat → Nat → UInt8) (kk : Nat) (pc : Int64) (s : MachineState) : Prop :=
  s.pc = pc ∧ reg s.data (limbR N) = BitVec.ofNat 64 (512 * kk) ∧
  reg s.data (nibR N) = nib + BitVec.ofNat 64 (480 + 512 * kk) ∧
  (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ limbR N → r ≠ nibR N → reg s.data r = reg m r) ∧
  s.data.zmms.get512 .mm0 = m.zmms.get512 .mm0 ∧
  (∀ a, s.data.dmem.get? a =
    if (a - (reg m .rsp + BitVec.ofNat 64 (wordsOff N))).toNat < 512 * kk
    then some (wb nibs cols N (a - (reg m .rsp + BitVec.ofNat 64 (wordsOff N))).toNat)
    else m.dmem.get? a) ∧
  s.data.df = m.df

/-- The offset of the `movq` after the limb loop. -/
def TailFacts.oMv [Host] {N k : Nat} (T : TailFacts N k) : Nat :=
  k + head N + T.hd.length + T.c0.length + T.t0.length + T.c1.length + T.t1.length

end

/-! ## Layout and addresses -/

public section

theorem numOk_of {N : Nat} (h : N ∈ chunkCounts) : NumOk N := by
  simp only [chunkCounts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [NumOk, frame, frameBytes, pushed, locals, colsOff, wordsOff, nibR, limbR, halfR, outR]

theorem sub_add_ofNat (a W : BitVec 64) {c : Nat} (hc : c < 2 ^ 64) :
    (a - (W + BitVec.ofNat 64 c)).toNat = ((a - W).toNat + (2 ^ 64 - c)) % 2 ^ 64 := by
  have e : a - (W + BitVec.ofNat 64 c) = (a - W) - BitVec.ofNat 64 c := by bv_omega
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  omega

theorem add_sub_self (W : BitVec 64) {o : Nat} (ho : o < 2 ^ 64) :
    (W + BitVec.ofNat 64 o - W).toNat = o := by
  have e : W + BitVec.ofNat 64 o - W = BitVec.ofNat 64 o := by bv_omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]

theorem frame_sub (F : BitVec 64) {x y : Nat} (hx : F.toNat + x < 2 ^ 64) (hy : F.toNat + y < 2 ^ 64) :
    (F + BitVec.ofNat 64 x - (F + BitVec.ofNat 64 y)).toNat = (x + (2 ^ 64 - y)) % 2 ^ 64 := by
  rw [BitVec.toNat_sub, toNat_add_ofNat _ _ hx, toNat_add_ofNat _ _ hy]
  omega

theorem nw_add (W : BitVec 64) {a n : Nat} (h : W.toNat + a + n ≤ 2 ^ 64) (hn : 0 < n) :
    NoWrap (W + BitVec.ofNat 64 a) n := by
  unfold NoWrap
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- An address that `W + c` misses by its 256 bytes when `W` misses it by 1536. -/
theorem far_off {a W : BitVec 64} {c : Nat} (hc : c + 256 ≤ 1536) (h : 1536 ≤ (a - W).toNat) :
    ¬ (a - (W + BitVec.ofNat 64 c)).toNat < 256 := by
  rw [sub_add_ofNat a W (by omega)]
  have := (a - W).isLt
  omega

/-- An address of the frame below `R0`, `fb` bytes deep, at `y`, from the bottom of the `S` bytes
below `R0`. -/
theorem frame_in {R0 : BitVec 64} {S fb y : Nat} (hS : S ≤ R0.toNat) (hfb : fb ≤ S)
    (hy : y < fb + 8) (hR : R0.toNat + 8 ≤ 2 ^ 64) :
    (R0 - BitVec.ofNat 64 fb + BitVec.ofNat 64 y - (R0 - BitVec.ofNat 64 S)).toNat = S - fb + y := by
  have hR0 := R0.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem mapped_of_inRange {d : DataMem} {a p : BitVec 64} {n : Nat} (h : Mapped d a n)
    (hp : (p - a).toNat < n) : (d.get? p).isSome := by
  have e : a + BitVec.ofNat 64 (p - a).toNat = p := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  have := h _ hp
  rwa [e] at this

/-- A mapped word is the word `wordOf` reads. -/
theorem word_eq' {d : DataMem} {a : BitVec 64} (hmap : Mapped d a 8) :
    word d a = BitVec.ofNat 64 (wordOf d a 8) := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) =
      some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := fun i hi ↦ by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap i hi)
    rw [hy]
    rfl
  unfold word
  rw [loadInt_of_get? d a 8 _ hget, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast,
    LibcWitness.wordOf_eq_ofBytes]

/-- A word's bytes: `byteOf` of the word `wordOf` reads. -/
theorem byteOf_wordOf' {d : DataMem} {a : BitVec 64} (hmap : Mapped d a 8) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 (wordOf d a 8)) i) := by
  rw [← word_eq' hmap]
  exact get?_of_word hmap hi

end

/-! ## The model's words -/

public section

/-- The words of limb `k` after both halves (`ProverAsm.Mle.foldColumns`' `words k`). -/
theorem words_byte' (nibs : Nat → Nat → Nat → UInt8) (cols : Nat → Nat → UInt8) (N k : Nat)
    {p i : Nat} (hp : p < 64) (hi : i < 8) :
    (forRange 2 (fun h words ↦ storeWords (columnAcc nibs cols N k h) h words) (fun _ ↦ 0) p).lane 8 i =
      (columnAcc nibs cols N k (p / 32) i).lane 8 (p % 32) := by
  rw [forRange_succ, forRange_succ, forRange_zero]
  by_cases h0 : p < 32
  · rw [storeWords_frame _ _ _ (Or.inl (by omega)),
      show p = 32 * 0 + p by omega, storeWords_byte _ _ _ (by omega) hi]
    congr 2 <;> omega
  · rw [show p = 32 * 1 + (p - 32) by omega, storeWords_byte _ _ _ (by omega) hi]
    congr 2 <;> omega

/-- `wb` in limb `k'`, half `h`. -/
theorem wb_eq {nibs : Nat → Nat → Nat → UInt8} {cols : Nat → Nat → UInt8} {N x : Nat} (k' h : Nat)
    (hx : 512 * k' + 256 * h ≤ x ∧ x < 512 * k' + 256 * h + 256) (hh : h < 2) :
    wb nibs cols N x = trByte (columnAcc nibs cols N k' h) (x - 512 * k' - 256 * h) := by
  unfold wb
  rw [show x / 512 = k' by omega, show x % 512 / 256 = h by omega,
    show x % 256 = x - 512 * k' - 256 * h by omega]

/-- **The words' buffer after limb `kk`**: the two halves' stores over the limbs below. -/
theorem merge_limb {nibs : Nat → Nat → Nat → UInt8} {cols : Nat → Nat → UInt8} {N x kk : Nat}
    (hkk : kk < 3) (hx : x < 2 ^ 64) (old : Option UInt8) :
    (if (x + (2 ^ 64 - (512 * kk + 256))) % 2 ^ 64 < 256 then
        some (trByte (columnAcc nibs cols N kk 1) ((x + (2 ^ 64 - (512 * kk + 256))) % 2 ^ 64))
      else if (x + (2 ^ 64 - 512 * kk)) % 2 ^ 64 < 256 then
        some (trByte (columnAcc nibs cols N kk 0) ((x + (2 ^ 64 - 512 * kk)) % 2 ^ 64))
      else if x < 512 * kk then some (wb nibs cols N x) else old) =
      if x < 512 * (kk + 1) then some (wb nibs cols N x) else old := by
  by_cases h1 : 512 * kk + 256 ≤ x ∧ x < 512 * kk + 512
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), wb_eq kk 1 (by omega) (by decide),
      show (x + (2 ^ 64 - (512 * kk + 256))) % 2 ^ 64 = x - 512 * kk - 256 * 1 by omega]
  rw [ite_eq_right (by omega)]
  by_cases h0 : 512 * kk ≤ x ∧ x < 512 * kk + 256
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), wb_eq kk 0 (by omega) (by decide),
      show (x + (2 ^ 64 - 512 * kk)) % 2 ^ 64 = x - 512 * kk - 256 * 0 by omega]
  rw [ite_eq_right (by omega)]
  by_cases h2 : x < 512 * kk
  · rw [ite_eq_left h2, ite_eq_left (by omega)]
  · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem toBytes_getElem (x : E) : ∀ i (h : i < (E.toBytes x).length),
    (E.toBytes x)[i] = ProverAsm.Mle.byteOf x i
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | 16, _ => rfl
  | 17, _ => rfl
  | 18, _ => rfl
  | 19, _ => rfl
  | 20, _ => rfl
  | 21, _ => rfl
  | 22, _ => rfl
  | 23, _ => rfl
  | _ + 24, h => absurd h (by simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes])

theorem length_toBytes (x : E) : (E.toBytes x).length = 24 := rfl

/-- Byte `i < 24` of the `F192` of row `q` of `foldColumns`: byte `q % 32` of accumulator `i % 8`
of limb `i / 8`, half `q / 32`. -/
theorem foldColumns_byte (bf : BitFoldM) (cols : Nat → Nat → UInt8) (N : Nat) {q i : Nat}
    (hq : q < 64) (hi : i < 24) :
    (ProverAsm.Mle.byteOf (foldColumns bf cols N q) i).toBitVec =
      (columnAcc bf.nibbles cols N (i / 8) (q / 32) (i % 8)).lane 8 (q % 32) := by
  rw [byteOf_toBitVec, ← words_byte' bf.nibbles cols N (i / 8) hq (Nat.mod_lt _ (by decide))]
  have hk : i / 8 < 3 := by omega
  simp only [foldColumns, eOfWords]
  generalize i / 8 = k' at hk ⊢
  rcases (show k' = 0 ∨ k' = 1 ∨ k' = 2 by omega) with rfl | rfl | rfl <;> rfl

end

/-! ## One limb -/

public section
variable [Host] {N k : Nat} {m : MachineData} {nib : BitVec 64} {cols : Nat → Nat → UInt8}
  {nibs : Nat → Nat → Nat → UInt8}

/-- **One pass of the limb loop**: limb `kk`'s two halves, from the head to the head or, after
the last limb, to the `movq`. -/
theorem limb_step (T : TailFacts N k) (hin : LoopIn N m nib cols nibs) {kk : Nat} (hkk : kk < 3)
    {s : MachineState} (hs : LimbAt N m nib cols nibs kk (Host.addrOf (k + head N)) s) :
    Eventually (step1 Host.exe) (fun s' ↦ LimbAt N m nib cols nibs (kk + 1)
      (if kk + 1 = 3 then Host.addrOf T.oMv else Host.addrOf (k + head N)) s') s := by
  obtain ⟨hpc, hlimb, hnibR, hregs, hmm0, hmem, hdf⟩ := hs
  obtain ⟨hN0, hN64, -, hcw, hcl, hwl, hp4, hna, hnc, hns, hla, hlc, hls, hln, hha, hhc, hhs, hhl,
    hhn, -, -, -, -, -, -, -, -, -⟩ := hin.num
  have hfb : frameBytes N = 8 * (pushed N).length + locals N := rfl
  have hfnw := hin.fnw
  set F := reg m .rsp with hF
  set W := F + BitVec.ofNat 64 (wordsOff N) with hW
  have hFW : W.toNat = F.toNat + wordsOff N := by rw [hW, toNat_add_ofNat _ _ (by omega)]
  have hnwW : ∀ c, c + 256 ≤ 1536 → NoWrap (W + BitVec.ofNat 64 c) 256 := fun c hc ↦
    nw_add W (by omega) (by decide)
  have hk0 : 512 * kk + 256 ≤ 1536 := by omega
  have hk1 : 512 * kk + 256 + 256 ≤ 1536 := by omega
  -- Addresses far from the words' buffer keep the cut's bytes.
  have hfarC : ∀ q < 64 * N, 1536 ≤ (F + BitVec.ofNat 64 (colsOff N + q) - W).toNat := by
    intro q hq
    rw [hW, frame_sub F (by omega) (by omega)]
    omega
  have hfar0 : ∀ a, 1536 ≤ (a - W).toNat → s.data.dmem.get? a = m.dmem.get? a := fun a ha ↦ by
    rw [hmem a, ite_eq_right (by omega)]
  have hnibA : ∀ j < N, ∀ t < 16, ∀ p < 32,
      nib + BitVec.ofNat 64 (512 * kk + (1536 * j + 32 * t + p)) =
        nib + BitVec.ofNat 64 (64 * (24 * j + 8 * kk + t / 2) + 32 * (t % 2) + p) := by
    intro j hj t ht p hp
    rw [show 64 * (24 * j + 8 * kk + t / 2) + 32 * (t % 2) + p = 512 * kk + (1536 * j + 32 * t + p) by
      omega]
  have hnibF : ∀ j < N, ∀ t < 16, ∀ p < 32,
      1536 ≤ (nib + BitVec.ofNat 64 (512 * kk + (1536 * j + 32 * t + p)) - W).toNat :=
    fun j hj t ht p hp ↦ hin.nibOut _ (by omega)
  have hnibV : ∀ j < N, ∀ t < 16, ∀ p < 32,
      m.dmem.get? (nib + BitVec.ofNat 64 (512 * kk + (1536 * j + 32 * t + p))) =
        some (nibs (24 * j + 8 * kk + t / 2) (t % 2) p) := fun j hj t ht p hp ↦ by
    rw [hnibA j hj t ht p hp]
    exact hin.nibAt _ (by omega) _ (by omega) _ hp
  have hnwN : NoWrap (nib + BitVec.ofNat 64 (512 * kk)) (1536 * N - 1024) := by
    have := hin.nibNw
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hrsp : ∀ s' : MachineState, reg s'.data .rsp = reg s.data .rsp → reg s'.data .rsp = F :=
    fun s' h ↦ h.trans (hregs .rsp (by decide) (by decide) (Ne.symm hls) (Ne.symm hns))
  -- The head.
  refine (hd_block T.in_hd T.ok_hd s hpc).bind
    fun s1 ⟨hpc1, hax1, hcx1, hr1, h01, hacc1, hmem1, hdf1⟩ ↦ ?_
  have hrsp1 : reg s1.data .rsp = F := hrsp s1 (hr1 .rsp (by decide) (by decide))
  have hnw1 : nibWin 0 (nibR N) s1.data = nib + BitVec.ofNat 64 (512 * kk) := by
    simp only [nibWin, ↓reduceIte, hax1, hnibR]
    rw [show 480 + 512 * kk = 512 * kk + 480 by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hcw1 : colWin 0 (colsOff N) s1.data = F + BitVec.ofNat 64 (colsOff N) := by
    simp only [colWin, ↓reduceIte, hcx1, hrsp1, BitVec.add_zero]
  -- The column loop of half 0.
  refine (col_loop (N := N) (k := kk) T.in_c0 T.ok_c0 T.lab_c0 ⟨hnc, hna⟩ hN0 hN64 (by simp) cols nibs
    s1 hpc1 (by simpa using hcx1) ?_ (by rw [hnw1]; exact hnwN) ?_ ?_
    (by rw [h01, hmm0]; exact hin.mask) hacc1).bind
    fun s2 ⟨hpc2, _, _, hr2, h02, hacc2, hmem2, hdf2⟩ ↦ ?_
  · rw [hcw1]
    exact nw_add F (by omega) (by omega)
  · intro j hj p hp
    rw [hcw1, hmem1, BitVec.add_assoc, ← BitVec.ofNat_add, hfar0 _ (hfarC _ (by omega)),
      Nat.mul_zero, Nat.zero_add, ← Nat.add_assoc]
    exact hin.colsAt j hj p (by omega)
  · intro j hj t ht p hp
    rw [hnw1, hmem1, BitVec.add_assoc, ← BitVec.ofNat_add, hfar0 _ (hnibF j hj t ht p hp)]
    exact hnibV j hj t ht p hp
  have hrsp2 : reg s2.data .rsp = F :=
    (hr2 .rsp (by decide) (by decide)).trans hrsp1
  have hlimb2 : reg s2.data (limbR N) = BitVec.ofNat 64 (512 * kk) :=
    ((hr2 _ hlc hla).trans (hr1 _ hla hlc)).trans hlimb
  have htw0 : trWin 0 (wordsOff N) (limbR N) s2.data = W + BitVec.ofNat 64 (512 * kk) := by
    simp only [trWin, Nat.mul_zero, Nat.add_zero, hrsp2, hlimb2, hW]
    ac_rfl
  -- The transpose of half 0.
  refine (tr_block (A := columnAcc nibs cols N kk 0) T.in_t0 T.ok_t0 s2 hpc2 ?_ ?_ hacc2).bind
    fun s3 ⟨h3a, _, h03, hmem3, hdf3⟩ ↦ ?_
  · rw [htw0]
    exact hnwW _ hk0
  · intro i hi
    rw [htw0, hmem2, hmem1, hmem, BitVec.add_assoc, ← BitVec.ofNat_add]
    split
    · rfl
    · exact hin.wMap _ (by omega)
  obtain ⟨hpc3, hcx3, hax3, hr3, hacc3⟩ := h3a rfl
  have hfar3 : ∀ a, 1536 ≤ (a - W).toNat → s3.data.dmem.get? a = m.dmem.get? a := fun a ha ↦ by
    rw [hmem3, htw0, ite_eq_right (far_off (by omega) ha), hmem2, hmem1, hfar0 a ha]
  have hrsp3 : reg s3.data .rsp = F := (hr3 .rsp (by decide) (by decide)).trans hrsp2
  have hhalf3 : reg s3.data .rcx = F + BitVec.ofNat 64 (colsOff N + 32) := by
    rw [hcx3, hr2 _ hhc hha, hr1 _ hha hhc, hregs _ hha hhc hhl hhn, hin.halfV]
  have hnib3 : reg s3.data (nibR N) = nib + BitVec.ofNat 64 (480 + 512 * kk) :=
    (((hr3 _ hnc hna).trans (hr2 _ hnc hna)).trans (hr1 _ hna hnc)).trans hnibR
  have hnw3 : nibWin 1 (nibR N) s3.data = nib + BitVec.ofNat 64 (512 * kk) := by
    simp only [nibWin, Nat.one_ne_zero, ↓reduceIte, hax3, hnib3, BitVec.add_zero]
    rw [show 480 + 512 * kk = 512 * kk + 480 by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hcw3 : colWin 1 (colsOff N) s3.data = F + BitVec.ofNat 64 (colsOff N + 32) := by
    simp only [colWin, Nat.one_ne_zero, ↓reduceIte, hhalf3]
  -- The column loop of half 1.
  refine (col_loop (N := N) (k := kk) T.in_c1 T.ok_c1 T.lab_c1 ⟨hnc, hna⟩ hN0 hN64 (by simp) cols nibs
    s3 hpc3 (by simpa using hax3) ?_ (by rw [hnw3]; exact hnwN) ?_ ?_
    (by rw [h03, h02, h01, hmm0]; exact hin.mask) hacc3).bind
    fun s4 ⟨hpc4, _, _, hr4, h04, hacc4, hmem4, hdf4⟩ ↦ ?_
  · rw [hcw3]
    exact nw_add F (by omega) (by omega)
  · intro j hj p hp
    rw [hcw3, BitVec.add_assoc, ← BitVec.ofNat_add,
      show colsOff N + 32 + (64 * j + p) = colsOff N + (64 * j + (32 + p)) by omega,
      hfar3 _ (hfarC _ (by omega)), show 32 * 1 + p = 32 + p by omega, ← Nat.add_assoc]
    exact hin.colsAt j hj (32 + p) (by omega)
  · intro j hj t ht p hp
    rw [hnw3, BitVec.add_assoc, ← BitVec.ofNat_add, hfar3 _ (hnibF j hj t ht p hp)]
    exact hnibV j hj t ht p hp
  have hrsp4 : reg s4.data .rsp = F := (hr4 .rsp (by decide) (by decide)).trans hrsp3
  have hlimb4 : reg s4.data (limbR N) = BitVec.ofNat 64 (512 * kk) :=
    ((hr4 _ hlc hla).trans (hr3 _ hlc hla)).trans hlimb2
  have htw1 : trWin 1 (wordsOff N) (limbR N) s4.data = W + BitVec.ofNat 64 (512 * kk + 256) := by
    simp only [trWin, Nat.mul_one, hrsp4, hlimb4, hW, BitVec.ofNat_add]
    ac_rfl
  -- The transpose of half 1.
  refine (tr_block (A := columnAcc nibs cols N kk 1) T.in_t1 T.ok_t1 s4 hpc4 ?_ ?_ hacc4).mono
    fun s5 ⟨_, h5b, h05, hmem5, hdf5⟩ ↦ ?_
  · rw [htw1]
    exact hnwW _ hk1
  · intro i hi
    rw [htw1, hmem4, hmem3, htw0, hmem2, hmem1, hmem, BitVec.add_assoc, ← BitVec.ofNat_add]
    split
    · rfl
    · split
      · rfl
      · exact hin.wMap _ (by omega)
  obtain ⟨hpc5, hlimb5, hnib5, hr5⟩ := h5b (by decide)
  have hcond : (512#64 + BitVec.ofNat 64 (512 * kk) = 1536#64) ↔ kk + 1 = 3 := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    · intro h
      obtain rfl : kk = 2 := by omega
      decide
  refine ⟨?_, ?_, ?_, fun r h1 h2 h3 h4 ↦ ?_, ?_, fun a ↦ ?_, ?_⟩
  · rw [hpc5, hlimb4]
    by_cases h3 : kk + 1 = 3
    · rw [ite_eq_left (hcond.mpr h3), ite_eq_left h3, TailFacts.oMv]
    · rw [ite_eq_right (fun e ↦ h3 (hcond.mp e)), ite_eq_right h3, T.lab_hd]
  · rw [hlimb5, hlimb4, ← BitVec.ofNat_add]
    congr 1
    omega
  · rw [hnib5, (hr4 _ hnc hna).trans hnib3, ← BitVec.add_assoc, BitVec.add_comm 512#64 nib,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  · rw [hr5 r h3 h4, hr4 r h2 h1, hr3 r h2 h1, hr2 r h2 h1, hr1 r h1 h2, hregs r h1 h2 h3 h4]
  · rw [h05, h04, h03, h02, h01, hmm0]
  · rw [hmem5, htw1, hmem4, hmem3, htw0, hmem2, hmem1, hmem,
      sub_add_ofNat a W (c := 512 * kk + 256) (by omega), sub_add_ofNat a W (c := 512 * kk) (by omega)]
    exact merge_limb hkk (a - W).isLt _
  · rw [hdf5, hdf4, hdf3, hdf2, hdf1, hdf]

/-- **The limb loop**: from the cut's head to the `movq`, the words' buffer written. -/
theorem limb_loop (T : TailFacts N k) (hin : LoopIn N m nib cols nibs) {s : MachineState}
    (hs : LimbAt N m nib cols nibs 0 (Host.addrOf (k + head N)) s) :
    Eventually (step1 Host.exe) (LimbAt N m nib cols nibs 3 (Host.addrOf T.oMv)) s := by
  let I : Nat → MachineState → Prop := fun t s ↦
    ∃ kk, t = 3 - kk ∧ kk < 3 ∧ LimbAt N m nib cols nibs kk (Host.addrOf (k + head N)) s
  refine loop I (fun t s ⟨kk, ht, hkk, hs⟩ ↦ (limb_step T hin hkk hs).mono fun s' h' ↦ ?_)
    ⟨0, rfl, by omega, hs⟩
  by_cases h3 : kk + 1 = 3
  · rw [ite_eq_left h3] at h'
    obtain rfl : kk = 2 := by omega
    exact .inl h'
  · rw [ite_eq_right h3] at h'
    exact .inr ⟨t - 1, by omega, kk + 1, by omega, by omega, h'⟩

end

/-! ## The tail -/

public section
variable [Host] {N k S : Nat}

/-- **The tail**: from the cut, the return as `FoldGroupPost` asks. -/
theorem tailSpec_of (T : TailFacts N k) (hnum : NumOk N) : TailSpec N k S := by
  intro ws cs n slots start out nib m0 st hc
  obtain ⟨nib', hstack, -, hlen, -, -, -, -, -, -, -, -, -, hmapo, hnwo, hapo, -, -, hout⟩ := hc.pre
  have hread := hc.readNib
  obtain ⟨hN0, hN64, hfr, hcw, hcl, hwl, hp4, hna, hnc, hns, hla, hlc, hls, hln, hha, hhc, hhs, hhl,
    hhn, hoa, hoc, hos, hol, hon, hlp, hnp, hop, hsp⟩ := hnum
  obtain ⟨hS, hR8, hsmap⟩ := hstack
  have hfrle := hc.frameLe
  have hfb : frameBytes N = 8 * (pushed N).length + locals N := rfl
  set m := st.data with hmdef
  set R0 := rspOf m0 with hR0
  set F := reg m .rsp with hF
  have hFv : F = R0 - BitVec.ofNat 64 (frameBytes N) := hc.rsp
  have hFn : F.toNat = R0.toNat - frameBytes N := by
    rw [hFv, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := R0.isLt
    omega
  set W := F + BitVec.ofNat 64 (wordsOff N) with hW
  have hFn' : (reg m .rsp).toNat = R0.toNat - frameBytes N := hFn
  -- Bytes of the frame are scratch; scratch is mapped.
  have hscr : ∀ y < frameBytes N, scratch m0 S (F + BitVec.ofNat 64 y) := fun y hy ↦ by
    unfold scratch InRange
    rw [hFv, frame_in hS (by omega) (by omega) hR8]
    omega
  have hmap0 : ∀ p, (p - (R0 - BitVec.ofNat 64 S)).toNat < S + 8 → (m0.dmem.get? p).isSome :=
    fun p hp ↦ mapped_of_inRange hsmap hp
  have hmapF : ∀ y < frameBytes N + 8, (m.dmem.get? (F + BitVec.ofNat 64 y)).isSome := fun y hy ↦
    hc.mapped _ (hmap0 _ (by rw [hFv, frame_in hS (by omega) hy hR8]; omega))
  -- The nibble tables are outside the stack and the words' buffer.
  have hnibBF := hc.nibAt
  obtain ⟨-, -, -, -, hnibNw, hnibB⟩ := hnibBF
  have hnibNs : ∀ o < 1536 * N, ¬ scratch m0 S (nib + BitVec.ofNat 64 o) := fun o ho hs ↦ by
    refine (hread (nib + BitVec.ofNat 64 o) (.inl (.inr (.inl ?_)))).1 ?_
    · unfold InRange
      rw [add_sub_self _ (by unfold NoWrap at hnibNw; omega)]
      omega
    · unfold scratchRet InRange
      unfold scratch InRange at hs
      omega
  have hin : LoopIn N m nib (colsOf N cs.toArray n slots start)
      (bitFoldNew ws.toArray).nibbles := by
    refine
      { num := ⟨hN0, hN64, hfr, hcw, hcl, hwl, hp4, hna, hnc, hns, hla, hlc, hls, hln, hha, hhc, hhs,
          hhl, hhn, hoa, hoc, hos, hol, hon, hlp, hnp, hop, hsp⟩
        fnw := by
          show F.toNat + frameBytes N + 8 ≤ 2 ^ 64
          omega
        colsAt := hc.cols
        nibAt := fun e he h hh i hi ↦ ?_
        nibNw := by unfold NoWrap at hnibNw; omega
        nibOut := fun o ho ↦ ?_
        wMap := fun i hi ↦ by
          show (m.dmem.get? (F + BitVec.ofNat 64 (wordsOff N) + BitVec.ofNat 64 i)).isSome
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hmapF _ (by omega)
        mask := hc.mask
        halfV := hc.halfReg }
    · rw [hc.same _ (hnibNs _ (by omega))]
      exact hnibB e he h hh i hi
    · show 1536 ≤ (nib + BitVec.ofNat 64 o - W).toNat
      by_contra hlt
      have hlt' : (nib + BitVec.ofNat 64 o - W).toNat < 1536 := by omega
      refine hnibNs o ho ?_
      have e : nib + BitVec.ofNat 64 o = F + BitVec.ofNat 64 (wordsOff N +
          (nib + BitVec.ofNat 64 o - W).toNat) := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← hW, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        bv_omega
      rw [e]
      exact hscr _ (by omega)
  -- The cut is the limb loop's first head.
  have hL0 : LimbAt N m nib (colsOf N cs.toArray n slots start) (bitFoldNew ws.toArray).nibbles 0
      (Host.addrOf (k + head N)) st :=
    ⟨hc.pc, by rw [hc.limbReg], by rw [hc.nibReg], fun _ _ _ _ _ ↦ rfl, rfl,
      fun a ↦ by simp; rfl, rfl⟩
  refine (limb_loop T hin hL0).bind fun s ⟨hpcs, _, _, hrs, _, hmems, hdfs⟩ ↦ ?_
  have hrspS : reg s.data .rsp = F := hrs _ (by decide) (by decide) (Ne.symm hls) (Ne.symm hns)
  have houtS : reg s.data (outR N) = out := (hrs _ hoa hoc hol hon).trans hc.outReg
  have hwS : ∀ y < 1536, s.data.dmem.get? (W + BitVec.ofNat 64 y) =
      some (wb (bitFoldNew ws.toArray).nibbles (colsOf N cs.toArray n slots start) N y) :=
    fun y hy ↦ by rw [hmems, add_sub_self _ (by omega), ite_eq_left (by omega)]
  -- The `movq`.
  refine (mv_block T.in_mv T.ok_mv s hpcs).bind fun s6 ⟨hpc6, hrax6, hr6, hmem6, hdf6⟩ ↦ ?_
  have hW1536 : W.toNat + 1536 ≤ 2 ^ 64 := by
    rw [hW, toNat_add_ofNat _ _ (by omega)]
    omega
  -- `out` and the words' buffer are apart.
  have hob : outBytes = 1536 := rfl
  have hFW : W.toNat = F.toNat + wordsOff N := by
    rw [hW, toNat_add_ofNat _ _ (by omega)]
  have hapW : Apart (reg s6.data (outR N)) 1536 W 1536 := by
    rw [hr6 _ hoa, houtS]
    unfold Apart
    unfold NoWrap at hnwo
    rw [hob] at hnwo
    by_contra hc'
    by_cases hle : out.toNat ≤ W.toNat
    · refine hout W ?_ ?_
      · show (W - out).toNat < outBytes
        rw [hob, BitVec.toNat_sub]
        omega
      · rw [hW]
        exact hscr _ (by omega)
    · refine hout out ?_ ?_
      · show (out - out).toNat < outBytes
        rw [BitVec.sub_self, BitVec.toNat_zero, hob]
        decide
      · have e : out = F + BitVec.ofNat 64 (wordsOff N + (out.toNat - W.toNat)) := by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_ofNat _ _ (by omega)]
          omega
        rw [e]
        exact hscr _ (by omega)
  -- The `F192` loop.
  refine (f192_loop (B := W) T.in_fl T.ok_fl T.lab_fl hos s6 hpc6 hrax6 ?_ ?_ ?_ ?_ ?_ hapW).bind
    fun s7 ⟨hpc7, _, _, hr7, hmem7, hdf7⟩ ↦ ?_
  · rw [hr6 _ (by decide), hrspS, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  · intro i hi
    rw [hmem6, hwS i hi]
    rfl
  · unfold NoWrap
    omega
  · intro i hi
    rw [hmem6, hr6 _ hoa, houtS, hmems]
    split
    · rfl
    · exact hc.mapped _ (hmapo i hi)
  · rw [hr6 _ hoa, houtS]
    exact hnwo
  have hout6 : reg s6.data (outR N) = out := (hr6 _ hoa).trans houtS
  have hrsp7 : reg s7.data .rsp = F := ((hr7 _ (by decide) (Ne.symm hos)).trans (hr6 _ (by decide))).trans hrspS
  -- Bytes of the frame and the return address: outside `out`, and as at the cut above the words.
  have hnotout : ∀ y, y < frameBytes N + 8 → ¬ (F + BitVec.ofNat 64 y - out).toNat < 1536 := by
    intro y hy hlt
    by_cases hyf : y < frameBytes N
    · exact hout _ hlt (hscr y hyf)
    · have hp : (F + BitVec.ofNat 64 y).toNat = R0.toNat + (y - frameBytes N) := by
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
      unfold Apart at hapo
      unfold NoWrap at hnwo
      rw [hob] at hapo hnwo
      rw [BitVec.toNat_sub, hp] at hlt
      have := out.isLt
      omega
  have hfr7 : ∀ y, wordsOff N + 1536 ≤ y → y < frameBytes N + 8 →
      s7.data.dmem.get? (F + BitVec.ofNat 64 y) = m.dmem.get? (F + BitVec.ofNat 64 y) := by
    intro y hy1 hy2
    rw [hmem7, hout6, ite_eq_right (hnotout y hy2), hmem6, hmems,
      frame_sub (reg m .rsp) (by omega) (by omega), ite_eq_right (by omega)]
  -- The epilogue.
  refine (ep_block T.in_ep T.ok_ep s7 hpc7 ?_ ?_).mono
    fun s8 ⟨hpc8, hrsp8, hpush8, hr8, hmem8, hdf8⟩ ↦ .inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold NoWrap
    rw [hrsp7]
    omega
  · intro i hi
    by_cases hi' : wordsOff N + 1536 ≤ i
    · rw [hrsp7, hfr7 _ hi' (by omega)]
      exact hmapF _ (by omega)
    · rw [hrsp7, hmem7, hout6, hmem6, hmems]
      split
      · rfl
      · split
        · rfl
        · exact hmapF _ (by omega)
  -- The return address.
  · have hR : F + BitVec.ofNat 64 (frameBytes N) = R0 := by
      rw [hFv, BitVec.sub_add_cancel]
    have hm0R : Mapped m0.dmem R0 8 := fun i hi ↦
      hmap0 _ (by
        rw [show R0 + BitVec.ofNat 64 i - (R0 - BitVec.ofNat 64 S) = BitVec.ofNat 64 (S + i) by
          bv_omega, BitVec.toNat_ofNat]
        omega)
    rw [hpc8, hrsp7, hR, retOf_eq_word, word_eq' hm0R]
    congr 2
    refine ProverAsm.Runtime.wordOf_congr fun i hi ↦ ?_
    have e : R0 + BitVec.ofNat 64 i = F + BitVec.ofNat 64 (frameBytes N + i) := by
      rw [← hR, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e, hfr7 _ (by omega) (by omega), ← e]
    refine hc.same _ fun hs ↦ ?_
    unfold scratch InRange at hs
    rw [show R0 + BitVec.ofNat 64 i - (R0 - BitVec.ofNat 64 S) = BitVec.ofNat 64 (S + i) by bv_omega,
      BitVec.toNat_ofNat] at hs
    omega
  · show reg s8.data .rsp = R0 + 8#64
    rw [hrsp8, hrsp7, hFv, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  -- `out`.
  · intro q hq i hi
    have hi' : i < 24 := by rwa [length_toBytes] at hi
    rw [hmem8, hmem7, hout6, show (ProverAsm.Statement.Commit.off out (24 * q) + BitVec.ofNat 64 i) =
        out + BitVec.ofNat 64 (24 * q + i) by
        simp only [ProverAsm.Statement.Commit.off]; rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      add_sub_self _ (by omega), ite_eq_left (by omega), toBytes_getElem _ _ (by rw [length_toBytes]; omega)]
    dsimp only
    rw [foldGroup_getD_eq N ws.toArray (by simp [hlen]) _ _ _ _ (by omega)]
    rw [f192Byte, show (24 * q + i) % 24 / 8 = i / 8 by omega, show (24 * q + i) / 24 = q by omega,
      show (24 * q + i) % 8 = i % 8 by omega]
    have hmapw : Mapped s6.data.dmem (W + BitVec.ofNat 64 (512 * (i / 8) + 8 * q)) 8 := fun b hb ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hmem6, hwS _ (by omega)]
      rfl
    have hb := byteOf_wordOf' hmapw (i := i % 8) (Nat.mod_lt _ (by decide))
    have hb2 : some (wb (bitFoldNew ws.toArray).nibbles (colsOf N cs.toArray n slots start) N
        (512 * (i / 8) + 8 * q + i % 8)) = some (Sym.byteOf (BitVec.ofNat 64
          (wordOf s6.data.dmem (W + BitVec.ofNat 64 (512 * (i / 8) + 8 * q)) 8)) (i % 8)) := by
      rw [← hb, BitVec.add_assoc, ← BitVec.ofNat_add, hmem6, hwS _ (by omega)]
    rw [← hb2]
    congr 1
    apply UInt8.toBitVec_inj.mp
    rw [foldColumns_byte _ _ _ (by omega) (by omega), wb_eq (i / 8) (q / 32) (by omega) (by omega)]
    unfold trByte
    rw [show 512 * (i / 8) + 8 * q + i % 8 - 512 * (i / 8) - 256 * (q / 32) = 8 * (q % 32) + i % 8 by omega,
      show (8 * (q % 32) + i % 8) % 8 = i % 8 by omega, show (8 * (q % 32) + i % 8) / 8 = q % 32 by omega]
  -- Memory elsewhere.
  · intro p hp
    simp only [not_or] at hp
    rw [hmem8, hmem7, hout6, ite_eq_right (show ¬ (p - out).toNat < 1536 from hp.1), hmem6, hmems,
      ite_eq_right ?_, hc.same p hp.2]
    intro hlt
    have hlt' : (p - W).toNat < 1536 := hlt
    refine hp.2 ?_
    have e : p = F + BitVec.ofNat 64 (wordsOff N + (p - W).toNat) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← hW, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
    rw [e]
    exact hscr _ (by omega)
  -- The callee-saved registers and the mapped bytes.
  · refine ⟨fun r hr ↦ ?_, Kept.trans hc.mapped fun a ha ↦ ?_⟩
    · have hra : r ≠ .rax := fun h ↦ by rw [h] at hr; exact absurd hr (by decide)
      have hrc : r ≠ .rcx := fun h ↦ by rw [h] at hr; exact absurd hr (by decide)
      have hrsp' : r ≠ .rsp := fun h ↦ by rw [h] at hr; exact absurd hr (by decide)
      by_cases hp : r ∈ pushed N
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
        have := hpush8 i hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
        show reg s8.data _ = reg m0 _
        rw [this, hrsp7]
        have hw := (hc.pushes i hi).2
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hw
        have e : F + BitVec.ofNat 64 (locals N + 8 * ((pushed N).length - 1 - i)) =
            rspOf m0 - BitVec.ofNat 64 (8 * (i + 1)) := by
          rw [hFv]
          bv_omega
        rw [ProverAsm.Runtime.wordOf_congr (d' := m.dmem) fun b hb ↦ by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, hfr7 _ (by omega) (by omega)], e, hw,
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · show reg s8.data r = reg m0 r
        rw [hr8 r hrsp' hp, hr7 r hra (fun h ↦ hp (h ▸ hop)), hr6 r hra,
          hrs r hra hrc (fun h ↦ hp (h ▸ hlp)) (fun h ↦ hp (h ▸ hnp)), hc.kept r hr hp]
    · rw [hmem8, hmem7]
      split
      · rfl
      · rw [hmem6, hmems]
        split
        · rfl
        · exact ha
  · rw [hdf8, hdf7, hdf6, hdfs, hc.df]

/-- **`fold_group::<N>`'s tail**, `N` one of `chunkCounts`, placed at `k`. -/
theorem tailSpec (hN : N ∈ chunkCounts) (hp : PlacedN N k) : TailSpec N k S := by
  simp only [chunkCounts, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl
  · exact tailSpec_of (tailFacts8 hp) (numOk_of (by decide))
  · exact tailSpec_of (tailFacts16 hp) (numOk_of (by decide))
  · exact tailSpec_of (tailFacts32 hp) (numOk_of (by decide))
  · exact tailSpec_of (tailFacts64 hp) (numOk_of (by decide))

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.FoldGroup.tailSpec

end ProverX64V3Clmul.KeccakGkr.FoldGroup
