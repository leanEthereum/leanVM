module

public import ProverAsm.Contract.Layout.GPowInit
public import ProverAsm.Commit.X64.Absorb.OnceInit
public import ProverAsm.Layout.X64.GPowInit.FromIter.Facts
public import ProverAsm.Mle.GPowers
public import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure05
public meta import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure05

/-!
# The closure that builds `g_pow`'s `TABLES` (x86-64)

`call_once_force`'s closure in `OnceLock<[Vec<K>; 2]>::initialize`, the `call_mut` of the vtable
`gPowInitVtableLabel` that `Once::call` calls, ingested as `ProverX64V3Clmul.Isa.FieldKClosure05`. Its data at
RDI points to `c`, whose first word is `TABLES`' address `T`. It takes the `Option` (`c`'s first word `0`), builds
the two tables with `spec_from_iter` (`FromIterSpec`) in its frame and moves them to `T`'s first 48 bytes.

- `b0`: the push of RBX, 112 bytes of locals (region 0, `F0` the frame's base 128 below the entry's RSP), the loads
  through RDI, the store of `0`, the test of `T` (`b5`, `unwrap_failed`, on `0`);
- `b1`: the iterator `(1, 1, &s, 2^16)` at `F0 + 8`, `s = g` at `F0 + 96`, `spec_from_iter` into `F0 + 64`;
- `b2`: the bounds check of the first table's length, which has `2^16` terms (`b6`, `panic_bounds_check`, is not
  reached);
- `b3`: the first table's last power times `g` (`mul_by_g` inlined, `mulByG_asm`) at `F0 + 88`, the iterator
  `(1, 1, &s, 2^16)`, `spec_from_iter` into `F0 + 96`;
- `b4`: the two `Vec`s moved to `T`, the pop, `ret`.

`closure_spec` proves its contract (`GClosureSpec`) from `spec_from_iter`'s (`FromIterSpec`).
-/

namespace ProverAsm.Layout.X64.GPowInit.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Layout.GPowInit
open ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Runtime
open ProverAsm.Bus.X64.Coarsen (usize_leaf load_usize)
open ProverAsm.Bus.X64 (bytes_of_usizeAt UsizeAt.of_eq)
open ProverAsm.Commit.X64.Once (test_eval known_usize)
open ProverAsm.Commit.X64.OnceInit (eventually_at off_of_inRange inRange_add)
open ProverAsm.Layout.X64.GPowInit.FromIter (W toUInt64_W powersFrom_length)
open ProverX64V3Clmul.Isa.FieldKClosure05

@[expose] public section

/-- The closure's stack above `spec_from_iter`'s: the push, 112 bytes of locals and the call's return slot. -/
def gFrame : Nat := 128

/-- The closure's entry state, with the runtime at `σ` and `Sc` bytes of stack for `spec_from_iter`: the direction
flag clear, RSP `8` modulo `16`; at RDI the pointer to `c`, whose first word is `T`, `TABLES`' address, 48 bytes of
data memory. The data word, `c`'s word and `T`'s 48 bytes are apart, off the stack, none of the runtime's and apart
from its GOT slots; `clmul`'s constants at their labels, none of the runtime's, apart from `c`. -/
def GClosurePre [Kraken.Labels] (rt : Runtime) (Sc : Nat) (σ : RtState) (c T : BitVec 64) (m : MachineData) :
    Prop :=
  RtPre rt (Sc + gFrame) σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    UsizeAt m.dmem (reg m .rdi) c.toNat ∧ UsizeAt m.dmem c T.toNat ∧ Mapped m.dmem T 48 ∧
    Regions σ m (Sc + gFrame) [(reg m .rdi, 8), (c, 8), (T, 48)] ∧
    ProverAsm.Statement.TablesAt m (Sc + gFrame) ProverAsm.Statement.Bus.clmulRodata ∧ ClmulRodataSafe σ ∧
    ∀ t ∈ ProverAsm.Statement.Bus.clmulRodata, ∀ i < t.2.length,
      ¬ InRange c 8 ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i)

/-- A `Vec<K>` at `a`: capacity `cap`, the buffer `buf` holding `xs`, `xs.length ≤ cap`. -/
def VecAt (d : DataMem) (a buf : BitVec 64) (cap : Nat) (xs : List K) : Prop :=
  UsizeAt d a cap ∧ UsizeAt d (off a 8) buf.toNat ∧ UsizeAt d (off a 16) xs.length ∧ xs.length ≤ cap ∧
    KsAt d buf xs

/-- The closure's return: the direction flag clear; the runtime from `σ` to `σ'`, given nothing, memory changed
only in its memory, the scratch stack, `c`'s word and `T`'s 48 bytes; two blocks handed out during the call, newly
live, their `Vec`s at `T` and `T + 24`: the powers `g^i` and `(g^(2^16))^i`, `i < 2^16`; the hole left alone
(`HoleKept`, which `Once::call`'s `OnceReturn` needs). -/
def GClosurePost [Kraken.Labels] (rt : Runtime) (Sc : Nat) (σ : RtState) (c T : BitVec 64) (m m' : MachineData) :
    Prop :=
  m'.df = false ∧ ∃ σ' p1 cap1 p2 cap2,
    RtPost rt (Sc + gFrame) σ σ' (fun q ↦ InRange c 8 q ∨ InRange T 48 q) m m' ∧ NoGift σ σ' m ∧
    σ'.live = (p2, 8 * cap2) :: (p1, 8 * cap1) :: σ.live ∧ (p1, 8 * cap1) ∉ σ.live ∧ (p2, 8 * cap2) ∉ σ.live ∧
    Handed (Sc + gFrame) σ σ' (fun _ ↦ False) m m' p1 (8 * cap1) ∧
    Handed (Sc + gFrame) σ σ' (fun _ ↦ False) m m' p2 (8 * cap2) ∧
    VecAt m'.dmem T p1 cap1 (powersFrom 1 g (2 ^ 16)) ∧
    VecAt m'.dmem (off T 24) p2 cap2 (powersFrom 1 (g ^ 2 ^ 16) (2 ^ 16)) ∧ HoleKept m m'

/-- **The closure's contract.** -/
def GClosureSpec [Host] (rt : Runtime) (Sc : Nat) : Prop :=
  ∀ σ c T, SpecOrStop (Kraken.label! gPowInitLabel) (GClosurePre rt Sc σ c T) (GClosurePost rt Sc σ c T)

/-- The state at entry: region 0 the frame (the push, the locals, the return slot of `spec_from_iter`'s calls, the
return address), 1 the data word at RDI, 2 `c`'s first word, 3 `T`'s 48 bytes; the words the closure loads known. -/
def entryS : SState :=
  ((init [136, 8, 8, 48] [(.rsp, .ptr 0 128), (.rdi, .ptr 1 0)]).withKnownBytes 1 0 8 (.ptr 2 0)).withKnownBytes
    2 0 8 (.ptr 3 0)

/-- After the first `spec_from_iter`: region 0 the frame, RSP 8 into it, 1 `T` in RBX, 2 the first table's
`2^16` words, its pointer at `F0 + 72`. -/
def back1 : SState :=
  (init [136, 48, 524288] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]).withKnownBytes 0 72 8 (.ptr 2 0)

/-- After the second: RSP 16-byte aligned (`vmovaps`). -/
def back2 : SState := init [136, 48] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] [alignFactAt 0 8 16]

/-- The second table's step, `mul_by_g` of the first table's last word as `b3` computes it. -/
def sE : Sym :=
  .bin .or .W64
    (.bin .xor .W64 (.bin .shl .W32 (.bin .shr .W32 (.un .trunc .W32 (.bin .shr .W64 (.load 2 524280 8) (.lit 62)))
        (.lit 1)) (.lit 4))
      (.bin .xor .W64
        (.un .trunc .W32 (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32
          (.bin .shr .W64 (.load 2 524280 8) (.lit 62))) (.lit 1)) (.lit 8)))
        (.bin .xor .W64 (.bin .and .W32 (.bin .shr .W64 (.load 2 524280 8) (.lit 62)) (.lit 18446744073709551614))
          (.bin .add .W64 (.load 2 524280 8) (.load 2 524280 8)))))
    (.bin .shr .W32 (.un .trunc .W32 (.bin .shr .W64 (.load 2 524280 8) (.lit 62))) (.lit 1))

/-- The closure's callee-saved registers but RBX. -/
def kept : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

end

set_option Elab.async false

sym_part q0 := exec b0 entryS
sym_part q1 := exec b1 q0.out
sym_part q2 := exec b2 back1
sym_part q3 := exec b3 q2.out
sym_part q4 := exec b4 back2

sym_walk w5 := run code (jumpTable code) [] b5Offset stopS

public section

theorem q0_exit : q0.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.ptr 3 0) (.ptr 3 0)) (.lit 0)) label_9 := by
  decide +kernel
theorem q0_rsp : q0.out.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem q1_exit : q1.exit = .call gPowFromIterLabel := by decide +kernel
theorem q1_mem : q1.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 32, 8, .lit 65536⟩, ⟨0, 24, 8, .ptr 0 96⟩,
    ⟨0, 16, 8, .lit 1⟩, ⟨0, 8, 8, .lit 1⟩, ⟨0, 96, 8, .lit 2⟩, ⟨2, 0, 8, .lit 0⟩, ⟨0, 120, 8, .reg .rbx⟩] := by
  decide +kernel
theorem q1_regs : q1.out.reg .rsp = some (.ptr 0 0) ∧ q1.out.reg .rdi = some (.ptr 0 64) ∧
    q1.out.reg .rsi = some (.ptr 0 8) ∧ q1.out.reg .rbx = some (.ptr 3 0) ∧
    ∀ r ∈ kept, q1.out.reg r = some (.reg r) := by decide +kernel
theorem q2_exit : q2.exit = .cond ((SBool.cmp .ult .W64 (.load 0 80 8) (.lit 65535)).or
    (SBool.cmp .eq .W64 (.load 0 80 8) (.lit 65535))) label_2 := by decide +kernel
theorem q2_mem : q2.out.mem = [] := by decide +kernel
theorem q3_exit : q3.exit = .call gPowFromIterLabel := by decide +kernel
theorem q3_mem : q3.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 32, 8, .lit 65536⟩, ⟨0, 24, 8, .ptr 0 88⟩,
    ⟨0, 16, 8, .lit 1⟩, ⟨0, 8, 8, .lit 1⟩, ⟨0, 88, 8, sE⟩] := by decide +kernel
theorem q3_regs : q3.out.reg .rsp = some (.ptr 0 0) ∧ q3.out.reg .rdi = some (.ptr 0 96) ∧
    q3.out.reg .rsi = some (.ptr 0 8) ∧ q3.out.reg .rbx = some (.ptr 1 0) ∧
    ∀ r ∈ kept, q3.out.reg r = some (.reg r) := by decide +kernel
theorem q4_exit : q4.exit = .ret (.load 0 128 8) := by decide +kernel
theorem q4_mem : q4.out.mem = [⟨1, 24, 8, .load 0 96 8⟩, ⟨1, 16, 8, .load 0 80 8⟩, ⟨1, 8, 8, .load 0 72 8⟩,
    ⟨1, 0, 8, .load 0 64 8⟩, ⟨1, 40, 8, .load 0 112 8⟩, ⟨1, 32, 8, .load 0 104 8⟩, ⟨0, 48, 8, .load 0 112 8⟩,
    ⟨0, 40, 8, .load 0 104 8⟩, ⟨0, 32, 8, .load 0 96 8⟩, ⟨0, 24, 8, .load 0 80 8⟩, ⟨0, 16, 8, .load 0 72 8⟩,
    ⟨0, 8, 8, .load 0 64 8⟩] := by decide +kernel
theorem q4_regs : q4.out.reg .rsp = some (.ptr 0 136) ∧ q4.out.reg .rbx = some (.load 0 120 8) ∧
    ∀ r ∈ kept, q4.out.reg r = some (.reg r) := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_9_eq : label_9Offset = b5Offset := by decide +kernel

end

/-! ## `mul_by_g` inlined -/

public section

theorem add_self64 (a : BitVec 64) : a + a = a <<< 1 := by
  rw [← BitVec.mul_two, BitVec.shiftLeft_eq_mul_twoPow]; rfl

/-- Setting bit `0` of a word whose bit `0` is clear. -/
theorem xor_shl1_or_one (c a : BitVec 64) (hc : c &&& 1#64 = 0#64) :
    (c ^^^ a <<< 1) ||| 1#64 = (c ||| 1#64) ^^^ a <<< 1 := by
  ext i hi
  have := congrArg (·[i]) hc
  simp only [BitVec.getElem_and, BitVec.getElem_one, BitVec.getElem_zero] at this
  simp only [BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_shiftLeft, BitVec.getElem_one]
  by_cases h0 : i = 0
  · subst h0; simp_all
  · simp [h0]

/-- **`b3`'s `mul_by_g`**: from `h = a >> 62`, `2a ^ 2(h & 2) ^ 8(h >> 1) ^ 16(h >> 1) | (h >> 1)`, in 32-bit
pieces, is `(a << 1) ^ 0x1B · (a >> 63)`, case by case on `h < 4`. -/
theorem mulByG_asm (a : BitVec 64) :
    BinOp.apply .or .W64 (BinOp.apply .xor .W64 (BinOp.apply .shl .W32 (BinOp.apply .shr .W32
      (UnOp.apply .trunc .W32 (BinOp.apply .shr .W64 a 62)) 1) 4) (BinOp.apply .xor .W64 (UnOp.apply .trunc .W32
      (BinOp.apply .mul .W64 (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (BinOp.apply .shr .W64 a 62)) 1) 8))
      (BinOp.apply .xor .W64 (BinOp.apply .and .W32 (BinOp.apply .shr .W64 a 62) 18446744073709551614)
      (BinOp.apply .add .W64 a a)))) (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (BinOp.apply .shr .W64 a 62)) 1) =
      (a <<< 1) ^^^ (0x1B#64 * (a >>> 63)) := by
  have hb : BinOp.apply .shr .W64 a 62 = a >>> 62 := by
    simp [BinOp.apply, low, ext, shiftCount, shiftMask]
  have hadd : BinOp.apply .add .W64 a a = a + a := by simp [BinOp.apply, low, ext]
  have h63 : a >>> 63 = (a >>> 62) >>> 1 := by rw [← BitVec.shiftRight_add]
  have hlt : (a >>> 62).toNat < 4 := by
    rw [BitVec.toNat_ushiftRight]; have := a.isLt; rw [Nat.shiftRight_eq_div_pow]; omega
  rw [hb, hadd, h63]
  generalize a >>> 62 = h at hlt ⊢
  obtain ⟨n, hn, rfl⟩ : ∃ n < 4, h = BitVec.ofNat 64 n := ⟨h.toNat, hlt, by simp⟩
  interval_cases n
  all_goals simp [BinOp.apply, UnOp.apply, low, ext, shiftCount, shiftMask]
  · rw [add_self64]
  · rw [add_self64]
  all_goals
    rw [add_self64, ← BitVec.xor_assoc, ← BitVec.xor_assoc, xor_shl1_or_one _ _ (by decide),
      BitVec.xor_comm (a <<< 1), show (16#64 ^^^ 8#64 ^^^ 2#64 ||| 1#64) = 27#64 by decide]

/-- `sE` is `mul_by_g` of the word it loads: the product by `g`. -/
theorem sE_eval [Kraken.Labels] {env : Env} {y : K} (h : env.load 2 524280 8 = W y) : sE.eval env = W (y * g) := by
  rw [← ProverAsm.Mle.mulByG_eq]
  show sE.eval env = (y.lane.toBitVec <<< 1) ^^^ (0x1B#64 * (y.lane.toBitVec >>> 63))
  simp only [sE, Sym.eval, h]
  exact mulByG_asm (W y)

/-- The first table's last power times `g`. -/
theorem g_step : 1 * g ^ 65535 * g = g ^ 2 ^ 16 := by
  rw [one_mul, ← pow_succ]; norm_num

end

/-! ## Frames -/

public section

variable [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {W G : BitVec 64 → Prop} {m m' : MachineData}

/-- **Writes off the runtime**: memory changed only in `W`, none of the runtime's and apart from its GOT slots. -/
theorem frame_writes (hinv : rt.Inv σ m.dmem) (hla : LiveApart σ m.dmem) (hgs : GotSlots σ m.dmem)
    (hk : Kept m.dmem m'.dmem) (hw : SameOutside m.dmem m'.dmem W) (hown : ∀ p, W p → ¬ σ.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) :
    Frame rt σ σ W (fun _ ↦ False) m m' :=
  ⟨hk, rt.inv_frame σ _ _ hinv fun p hp ↦ hw p fun h ↦ hown p h hp, LiveApart.of_kept hla hk,
    fun p hp ↦ hw p fun h ↦ hp (.inr (.inl h)), fun _ hp ↦ .inl hp, GotSlots.of_sameOutside hgs hw hgot⟩

/-- **A call that gives the runtime nothing**: its writes `G` are the caller's. -/
theorem frame_call {S : Nat} (h : RtPost rt S σ σ' G m m') (hng : NoGift σ σ' m) :
    Frame rt σ σ' (fun p ↦ scratch m S p ∨ G p) (fun _ ↦ False) m m' :=
  ⟨h.1.2, h.2.1, h.2.2.1, fun p hp ↦ h.2.2.2.1 p fun h' ↦ hp (by
      rcases h' with h' | h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl (.inl h'))
      · exact .inr (.inl (.inr h'))
      · exact .inr (.inr (.inr h'))),
    fun p hp ↦ (hng p hp).elim .inl fun h' ↦ .inr (.inl h'), h.2.2.2.2.2⟩

/-- A byte of data memory at `m`, none of the runtime's then, is none of its after a run that gave it nothing. -/
theorem not_own (hf : Frame rt σ σ' W (fun _ ↦ False) m m') {p : BitVec 64} (hm : (m.dmem.get? p).isSome)
    (ho : ¬ σ.own p) : ¬ σ'.own p := fun h ↦ by
  rcases hf.2.2.2.2.1 p h with h | h | h
  · exact ho h
  · exact not_isNone_of_isSome hm h
  · exact h

/-- **A callee's runtime precondition**, entered `j` bytes below the entry's RSP after a run that gave the runtime
nothing. -/
theorem rtPre_below {T S j : Nat} (h : RtPre rt T σ m) (hf : Frame rt σ σ' W (fun _ ↦ False) m m')
    (hr : rspOf m' = rspOf m - BitVec.ofNat 64 j) (hS : S + j ≤ T) : RtPre rt S σ' m' := by
  obtain ⟨⟨hT, htop, hmap⟩, -, -, hsc, -, hgo⟩ := h
  have hj : (rspOf m - BitVec.ofNat 64 j).toNat = (rspOf m).toNat - j := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
  have hin : ∀ p, scratchRet m' S p → scratchRet m T p := fun p hp ↦ by
    rw [scratchRet_iff (by rw [hr, hj]; omega) (by rw [hr, hj]; omega), hr, hj] at hp
    rw [scratchRet_iff hT htop]
    omega
  have hmap0 : ∀ p, scratchRet m T p → (m.dmem.get? p).isSome = true := fun p hp ↦ by
    unfold scratchRet InRange at hp
    have := hmap _ hp
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  refine ⟨⟨by rw [hr, hj]; omega, by rw [hr, hj]; omega, fun i hi ↦ hf.1 _ (hmap0 _ ?_)⟩, hf.2.1, hf.2.2.1,
    fun p hp ↦ not_own hf (hmap0 p (hin p hp)) (hsc p (hin p hp)), hf.2.2.2.2.2,
    fun l hl i hi hp ↦ hgo l hl i hi (hin _ hp)⟩
  rw [scratchRet_iff hT htop, hr, toNat_add_of_lt (by rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hj]; omega), hj]; omega),
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hj]; omega), hj]
  omega

/-- **At the function's return**: its `RtPost` with the gifts `G`, from a run that gave the runtime nothing, whose
writes are the scratch stack and `G`. -/
theorem rtPost_of {S : Nat} (hs : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r)
    (hf : Frame rt σ σ' W (fun _ ↦ False) m m') (hW : ∀ p, W p → scratch m S p ∨ G p) : RtPost rt S σ σ' G m m' :=
  ⟨⟨hs, hf.1⟩, hf.2.1, hf.2.2.1, fun p hp ↦ hf.2.2.2.1 p fun h ↦ hp (by
      rcases h with h | h | h | h
      · exact .inl h
      · exact (hW p h).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
      · exact h.elim
      · exact .inr (.inr (.inr h))),
    fun p hp ↦ (hf.2.2.2.2.1 p hp).imp_right fun h ↦ h.imp_right False.elim, hf.2.2.2.2.2⟩

/-- **A walk's writes** `W'` inside `V`, bytes of data memory at `m` none of the runtime's then. -/
theorem frame_step {V W' : BitVec 64 → Prop} {d d' : MachineData} (hf : Frame rt σ σ' V (fun _ ↦ False) m d)
    (hk : Kept d.dmem d'.dmem) (hw : SameOutside d.dmem d'.dmem W') (hW : ∀ q, W' q → V q)
    (hV : ∀ q, V q → (m.dmem.get? q).isSome ∧ ¬ σ.own q)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ V (gotAddr l + BitVec.ofNat 64 i)) :
    Frame rt σ σ' V (fun _ ↦ False) m d' :=
  (hf.trans (frame_writes hf.2.1 hf.2.2.1 hf.2.2.2.2.2 hk hw
    (fun q h ↦ not_own hf (hV q (hW q h)).1 (hV q (hW q h)).2) fun l hl i hi h ↦ hg l hl i hi (hW _ h))).mono
    (fun q h ↦ h.elim id (hW q)) fun _ h ↦ h.elim id id

/-- **A call's effect** inside `V`, the call giving the runtime nothing. -/
theorem frame_callStep {V G : BitVec 64 → Prop} {S : Nat} {σ'' : RtState} {d d' : MachineData}
    (hf : Frame rt σ σ' V (fun _ ↦ False) m d) (h : RtPost rt S σ' σ'' G d d') (hng : NoGift σ' σ'' d)
    (hW : ∀ q, scratch d S q ∨ G q → V q) : Frame rt σ σ'' V (fun _ ↦ False) m d' :=
  (hf.trans (frame_call h hng)).mono (fun q h ↦ h.elim id (hW q)) fun _ h ↦ h.elim id id

end

@[expose] public section

/-- Two nonempty ranges, one of bytes meeting `P`, the other of bytes not, are apart. -/
theorem apart_of_sep {P : BitVec 64 → Prop} {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : 0 < n2)
    (h1 : ∀ i < n, P (b + BitVec.ofNat 64 i)) (h2 : ∀ i < n2, ¬ P (b2 + BitVec.ofNat 64 i)) : Apart b n b2 n2 := by
  by_contra h
  obtain ⟨a, ⟨ha1, ha2⟩, hb1, hb2⟩ := common_of_not_apart hn hn2 h
  obtain ⟨i, hi, rfl⟩ := addr_of_range ha1 ha2
  obtain ⟨j, hj, hj'⟩ := addr_of_range hb1 hb2
  exact h2 j hj (hj' ▸ h1 i hi)

/-- One `K` from its word. -/
theorem kWordAt_of {d : DataMem} {a : BitVec 64} {x : K} (hnw : NoWrap a 8) (h : UsizeAt d a (W x).toNat) :
    KWordAt d a x :=
  ⟨by simpa using hnw, fun i hi ↦ by
    have := h.2 i (by simpa [ProverAsm.Layout.X64.GPowInit.FromIter.toBytes_eq] using hi)
    simpa [ProverAsm.Layout.X64.GPowInit.FromIter.toBytes_eq, toUInt64_W] using this⟩

/-- The last of `K`s at `a`: its word. -/
theorem KsAt.last {d : DataMem} {a : BitVec 64} {xs : List K} {y : K} (h : KsAt d a (xs ++ [y])) :
    UsizeAt d (a + BitVec.ofNat 64 (8 * xs.length)) (W y).toNat := by
  refine ⟨(W y).isLt, fun i hi ↦ ?_⟩
  have hi8 : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes, toUInt64_W] using hi
  have hl := ProverAsm.Layout.X64.GPowInit.FromIter.length_flatMap_toBytes xs
  have := h.2 (8 * xs.length + i) (by
    rw [List.flatMap_append, List.flatMap_singleton, List.length_append, hl,
      ProverAsm.Layout.X64.GPowInit.FromIter.toBytes_eq]
    simpa [toUInt64_W] using Nat.add_lt_add_left hi (8 * xs.length))
  rw [addr_add, this]
  simp only [List.flatMap_append, List.flatMap_singleton]
  rw [List.getElem_append_right (by rw [hl]; omega)]
  simp only [hl, Nat.add_sub_cancel_left, ProverAsm.Layout.X64.GPowInit.FromIter.toBytes_eq, toUInt64_W]

/-- A byte of data memory at the entry, none of the runtime's then: what the closure may write. -/
def Ours (σ : RtState) (m : MachineData) (q : BitVec 64) : Prop := (m.dmem.get? q).isSome ∧ ¬ σ.own q

/-- A byte handed out by a call from `d`, after `m`: not one of `Ours`. -/
theorem not_ours {σ σ1 σ' : RtState} {m d d' : MachineData} {S : Nat} {p : BitVec 64} {n : Nat}
    (hk : Kept m.dmem d.dmem) (hown : ∀ q, σ1.own q → σ.own q ∨ (m.dmem.get? q).isNone)
    (h : Handed S σ1 σ' (fun _ ↦ False) d d' p n) {i : Nat} (hi : i < n) : ¬ Ours σ m (p + BitVec.ofNat 64 i) :=
  fun ⟨hm, ho⟩ ↦ by
    rcases (h.2.2 i hi).1 with h' | h' | h'
    · rcases hown _ h' with h' | h'
      · exact ho h'
      · exact not_isNone_of_isSome hm h'
    · exact not_isNone_of_isSome (hk _ hm) h'
    · exact h'

/-- `p` as the `i`th byte of a range it is in. -/
theorem inRange_of_num {a p : BitVec 64} {n : Nat} (hnw : a.toNat + n ≤ 2 ^ 64) (h1 : a.toNat ≤ p.toNat)
    (h2 : p.toNat < a.toNat + n) : InRange a n p := (Sym.inRange_iff hnw).2 ⟨h1, h2⟩

/-- A table apart from the stack is not on it. -/
theorem not_scratchRet_of_apart [Kraken.Labels] {m : MachineData} {S : Nat} {a : BitVec 64} {len : Nat}
    (hS : S ≤ (rspOf m).toNat) (htop : (rspOf m).toNat + 8 ≤ 2 ^ 64) (hnw : NoWrap a len)
    (h : Apart a len (ProverAsm.Statement.stackOf m S) (S + 8)) {i : Nat} (hi : i < len) :
    ¬ scratchRet m S (a + BitVec.ofNat 64 i) := fun hs ↦ by
  unfold Apart ProverAsm.Statement.stackOf at h
  unfold scratchRet at hs
  unfold NoWrap at hnw
  rw [Sym.inRange_iff (by rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hS]; omega),
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hS, toNat_add_of_lt (by omega)] at hs
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hS] at h
  omega

/-! ## The proof -/

section Proof

variable [Host] {k : Nat}

/-- **The closure meets its contract**, using `spec_from_iter`'s. -/
theorem closure_spec (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {Sc : Nat}
    (hfi : FromIterSpec rt Sc) : GClosureSpec rt Sc := by
  intro σ c T m ⟨hrt, hdf, h16, hwd, hwc, hTm, hreg, htab, hsafe, htc⟩
  rw [show gPowInitLabel = entryLabel from rfl, hp.label entry_at, entry_eq]
  set S := Sc + gFrame with hSdef
  have hst := hrt.1
  have hS : S ≤ (rspOf m).toNat := hst.1
  have htop : (rspOf m).toNat + 8 ≤ 2 ^ 64 := hst.2.1
  have hgf : gFrame = 128 := rfl
  have hS128 : 128 ≤ S := by omega
  set F0 := stackBelow m 128 with hF0def
  have hF0 : F0.toNat = (rspOf m).toNat - 128 := stackBelow_toNat (by omega)
  have hRS : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hS
  have hFo : ∀ o, o < 136 → (F0 + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 128 + o := fun o ho ↦ by
    rw [toNat_add_of_lt (by omega), hF0]
  have hscr : ∀ q, scratchRet m S q ↔ (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 :=
    fun q ↦ scratchRet_iff hS htop
  have hsmap : ∀ q, scratchRet m S q → (m.dmem.get? q).isSome = true := fun q hq ↦ by
    have := hst.2.2 (q.toNat - ((rspOf m).toNat - S)) (by rw [hscr] at hq; omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (q.toNat - ((rspOf m).toNat - S)) = q from
      BitVec.eq_of_toNat_eq (by rw [hscr] at hq; rw [toNat_add_of_lt (by rw [hRS]; omega), hRS]; omega)] at this
  have hsours : ∀ q, scratchRet m S q → Ours σ m q := fun q hq ↦ ⟨hsmap q hq, hrt.2.2.2.1 q hq⟩
  -- the frame's bytes
  have hfr : ∀ q, (rspOf m).toNat - 128 ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 → scratchRet m S q :=
    fun q h1 h2 ↦ (hscr q).2 ⟨by omega, h2⟩
  have hfrS : ∀ q, (rspOf m).toNat - 128 ≤ q.toNat → q.toNat < (rspOf m).toNat → scratch m S q := fun q h1 h2 ↦
    (scratch_iff hS).2 ⟨by omega, h2⟩
  have hfm : Mapped m.dmem F0 136 := fun i hi ↦ hsmap _ (hfr _ (by rw [hFo i hi]; omega)
    (by rw [hFo i hi]; omega))
  -- the regions
  obtain ⟨hrs, hpw⟩ := hreg
  have hoff : ∀ r ∈ ([(reg m .rdi, 8), (c, 8), (T, 48)] : List (BitVec 64 × Nat)),
      r.1.toNat + r.2 ≤ 2 ^ 64 ∧ (r.1.toNat + r.2 ≤ (rspOf m).toNat - S ∨ (rspOf m).toNat + 8 ≤ r.1.toNat) := by
    intro r hr
    obtain ⟨⟨hnw, hap⟩, -⟩ := hrs r hr
    unfold NoWrap at hnw; unfold Apart at hap; rw [hRS] at hap
    exact ⟨hnw, by omega⟩
  have hcN := hoff (c, 8) (by simp)
  have hTN := hoff (T, 48) (by simp)
  simp only at hcN hTN
  have hcR : ∀ q, InRange c 8 q ↔ c.toNat ≤ q.toNat ∧ q.toNat < c.toNat + 8 := fun q ↦ Sym.inRange_iff (by omega)
  have hTR : ∀ q, InRange T 48 q ↔ T.toNat ≤ q.toNat ∧ q.toNat < T.toNat + 48 := fun q ↦ Sym.inRange_iff (by omega)
  have musz : ∀ {a : BitVec 64} {v : Nat}, UsizeAt m.dmem a v → Mapped m.dmem a 8 := fun h i hi ↦ by
    rw [bytes_of_usizeAt h i hi]; rfl
  have hcours : ∀ q, InRange c 8 q → Ours σ m q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := off_of_inRange hq
    exact ⟨musz hwc i hi, (hrs (c, 8) (by simp)).2.1 i hi⟩
  have hTours : ∀ q, InRange T 48 q → Ours σ m q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := off_of_inRange hq
    exact ⟨hTm i hi, (hrs (T, 48) (by simp)).2.1 i hi⟩
  have hcgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange c 8 (gotAddr l + BitVec.ofNat 64 i) :=
    (hrs (c, 8) (by simp)).2.2
  have hTgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange T 48 (gotAddr l + BitVec.ofNat 64 i) :=
    (hrs (T, 48) (by simp)).2.2
  have hsgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ scratchRet m S (gotAddr l + BitVec.ofNat 64 i) := hrt.2.2.2.2.2
  -- the entry's environment
  let rest : List (BitVec 64 × Nat) := [(reg m .rdi, 8), (c, 8), (T, 48)]
  let env := Env.ofMachine m ((F0, 136) :: rest) (fun _ ↦ 0) (Host.addrOf (k + b1Offset + b1.length)).toBitVec
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨hfm, ?_⟩, ⟨musz hwd, (hoff _ (by simp)).1⟩, ⟨musz hwc, hcN.1⟩, ⟨hTm, hTN.1⟩, trivial⟩ ?_
    · show F0.toNat + 136 ≤ 2 ^ 64; omega
    refine List.pairwise_cons.mpr ⟨fun e he ↦ ?_, hpw⟩
    show F0.toNat + 136 ≤ e.1.toNat ∨ e.1.toNat + e.2 ≤ F0.toNat
    have := (hoff e he).2
    omega
  have hm : Match env entryS m := by
    have hb := match_ofMachine (m := m) (regions := (F0, 136) :: rest) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + b1Offset + b1.length)).toBitVec) (sregions := [136, 8, 8, 48])
      (known := [(.rsp, .ptr 0 128), (.rdi, .ptr 1 0)]) (labels := []) (bounds := []) (aliases := [])
      ⟨rfl, rfl, rfl, rfl, trivial⟩
      ⟨by
        show rspOf m = stackBelow m 128 + BitVec.ofInt 64 128
        rw [show BitVec.ofInt 64 128 = BitVec.ofNat 64 128 by decide, stackBelow, BitVec.sub_add_cancel],
        (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
    refine (hb.withKnownBytes ?_).withKnownBytes ?_
    · exact known_usize (x := c) (by show c + BitVec.ofInt 64 0 = c; simp) (by simpa [rest] using hwd)
    · exact known_usize (x := T) (by show T + BitVec.ofInt 64 0 = T; simp) (by simpa [rest] using hwc)
  have hb0 : env.regions[0]? = some (F0, 136) := rfl
  -- `b0`: the push, the loads, the store of `0`, the test of `T`
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_then (R := fun st ↦ Match env q0.out st.data ∧
      PcOk env q0.exit (Host.addrOf (k + b0Offset + b0.length)) st) hk0 q0.run hwf
    (fun _ h ↦ by rw [q0_exit] at h; cases h) hm fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  rw [q0_exit] at hpc1
  simp only [PcOk, test_eval] at hpc1
  have e3 : (Sym.ptr 3 0).eval env = T := by show T + BitVec.ofInt 64 0 = T; simp
  by_cases hz : T = 0
  · -- `unwrap_failed`
    have hpc : st1.pc = Host.addrOf (k + b5Offset) := by
      rw [hpc1, e3, hz]; simp only [beq_self_eq_true, ↓reduceIte]; rw [hp.label label_9_at, label_9_eq]
    have hrsp1 : rspOf st1.data = F0 + 8#64 := by
      show st1.data.regs.get64 .rsp = _
      rw [hm1.regs _ _ q0_rsp]; rfl
    refine (stop_call hp w5 (fun lf hlf ↦ by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc
      (by rw [hrsp1, hFo 8 (by omega)]; omega) (fun i hi ↦ ?_)).mono fun _ h ↦ .inr h
    rw [hrsp1, BitVec.add_sub_cancel]
    exact hm1.kept hwf _ (hfm i (by omega))
  have hpc1' : st1.pc = Host.addrOf (k + b1Offset) := by
    rw [hpc1, e3]; simp only [beq_iff_eq, hz, ↓reduceIte]; rw [Nat.add_assoc, b0_next]
  -- `b1`: the first iterator, `spec_from_iter`
  have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_at (R := fun st ↦ Match env q1.out st.data ∧
      PcOk env q1.exit (Host.addrOf (k + b1Offset + b1.length)) st) hk1 q1.run hwf
    (fun _ _ ↦ rfl) hpc1' hm1 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
  rw [q1_exit] at hpc2
  simp only [PcOk] at hpc2
  obtain ⟨hrsp2, hrdi2, hrsi2, hrbx2, hkeep2⟩ := q1_regs
  have hk02 : Kept m.dmem st2.data.dmem := hm2.kept hwf
  have ersp2 : rspOf st2.data = F0 := by
    show st2.data.regs.get64 .rsp = _
    rw [hm2.regs _ _ hrsp2]; exact BitVec.add_zero _
  have erdi2 : reg st2.data .rdi = F0 + BitVec.ofNat 64 64 := by
    show st2.data.regs.get64 .rdi = _
    rw [hm2.regs _ _ hrdi2]; rfl
  have ersi2 : reg st2.data .rsi = F0 + BitVec.ofNat 64 8 := by
    show st2.data.regs.get64 .rsi = _
    rw [hm2.regs _ _ hrsi2]; rfl
  have hso2 : SameOutside m.dmem st2.data.dmem (fun q ↦ InRange F0 128 q ∨ InRange c 8 q) := by
    intro q hq
    refine hm2.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [q1_mem] at hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hbs <;> simp only at h1 h2
    all_goals first
      | exact .inl (inRange_of_num (by omega) (by omega) (by omega))
      | exact .inr (inRange_of_num (by omega) (by omega) (by omega))
  have hW01 : ∀ q, (InRange F0 128 q ∨ InRange c 8 q) → scratch m S q ∨ InRange c 8 q := fun q h ↦
    h.imp_left fun h ↦ by
      rw [Sym.inRange_iff (by omega), hF0] at h
      exact hfrS q (by omega) (by omega)
  have hscrOurs : ∀ q, scratch m S q → Ours σ m q := fun q h ↦ hsours q (by
    rw [scratch_iff hS] at h; exact (hscr q).2 ⟨h.1, by omega⟩)
  have hscrGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ scratch m S (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi h ↦
    hsgot l hl i hi (by rw [scratch_iff hS] at h; exact (hscr _).2 ⟨h.1, by omega⟩)
  have f01 : Frame rt σ σ (fun q ↦ InRange F0 128 q ∨ InRange c 8 q) (fun _ ↦ False) m st2.data :=
    frame_writes hrt.2.1 hrt.2.2.1 hrt.2.2.2.2.1 hk02 hso2
      (fun q h ↦ ((hW01 q h).elim (hscrOurs q) (hcours q)).2)
      fun l hl i hi h ↦ (hW01 _ h).elim (hscrGot l hl i hi) (hcgot l hl i hi)
  -- the frame's bytes from `o`: ours, off a callee's stack at `F0`, apart from its GOT slots
  have hFrOurs : ∀ o i, 8 ≤ o → o + i < 128 → Ours σ m (F0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o i h1 h2 ↦ by
      rw [addr_add]
      exact hscrOurs _ (hfrS _ (by rw [hFo _ (by omega)]; omega) (by rw [hFo _ (by omega)]; omega))
  have hFrGot : ∀ o n, o + n ≤ 128 → GotApart (F0 + BitVec.ofNat 64 o) n := fun o n h l hl i hi hin ↦ by
    rw [Sym.inRange_iff (by rw [hFo o (by omega)]; omega), hFo o (by omega)] at hin
    exact hscrGot l hl i hi (hfrS _ (by omega) (by omega))
  have hFrOff : ∀ (d : MachineData) (o n : Nat), rspOf d = F0 → 8 ≤ o → o + n ≤ 128 →
      OffStack d Sc (F0 + BitVec.ofNat 64 o) n := fun d o n hd h1 h2 ↦ by
    refine ⟨by unfold NoWrap; rw [hFo o (by omega)]; omega, ?_⟩
    unfold Apart
    rw [hd, hFo o (by omega), ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega), hF0]
    omega
  have hFrAp : ∀ o n o' n', 0 < n → 0 < n' → o + n ≤ o' ∨ o' + n' ≤ o → o + n ≤ 136 → o' + n' ≤ 136 →
      Apart (F0 + BitVec.ofNat 64 o) n (F0 + BitVec.ofNat 64 o') n' := fun o n o' n' hn hn' h h1 h2 ↦ by
    unfold Apart
    rw [hFo o (by omega), hFo o' (by omega)]
    omega
  have hss : ∀ q, scratch m S q → scratchRet m S q := fun q h ↦ by
    rw [scratch_iff hS] at h; exact (hscr q).2 ⟨h.1, by omega⟩
  have htabS : ∀ t ∈ ProverAsm.Statement.Bus.clmulRodata, ∀ i < t.2.length,
      ¬ scratchRet m S ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := fun t ht i hi ↦ by
    obtain ⟨-, -, hnw, hap⟩ := htab t ht
    exact not_scratchRet_of_apart hS htop hnw hap hi
  have htabOurs : ∀ t ∈ ProverAsm.Statement.Bus.clmulRodata, ∀ i < t.2.length,
      Ours σ m ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := fun t ht i hi ↦
    ⟨(htab t ht).2.1 i hi, hsafe t ht i hi⟩
  -- `spec_from_iter`'s precondition
  have hrsp2' : rspOf st2.data = rspOf m - BitVec.ofNat 64 128 := ersp2
  have hdf2' : st2.data.df = false := by rw [hdf2, hdf1]; exact hdf
  have u2 : ∀ (o : Nat) (v : Sym), o + 8 ≤ 136 → (∀ t < 8, findWrite 0 (o + t) q1.out.mem = some (v, t)) →
      UsizeAt st2.data.dmem (F0 + BitVec.ofNat 64 o) (v.eval env).toNat :=
    fun o v ho hw ↦ usize_leaf hm2 hb0 ho hw
  have hpre1 : FromIterPre rt Sc σ 1 g (F0 + BitVec.ofNat 64 96) 65536 st2.data := by
    refine ⟨rtPre_below hrt f01 hrsp2' (by omega), hdf2', by rw [ersp2, hF0]; omega, by decide, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, hsafe⟩
    · rw [ersi2]; exact u2 8 (.lit 1) (by omega) (by rw [q1_mem]; decide)
    · rw [ersi2, off, addr_add]
      exact kWordAt_of (by unfold NoWrap; rw [hFo 16 (by omega)]; omega)
        (u2 16 (.lit 1) (by omega) (by rw [q1_mem]; decide))
    · rw [ersi2, off, addr_add]; exact u2 24 (.ptr 0 96) (by omega) (by rw [q1_mem]; decide)
    · rw [ersi2, off, addr_add]; exact u2 32 (.lit 65536) (by omega) (by rw [q1_mem]; decide)
    · exact kWordAt_of (by unfold NoWrap; rw [hFo 96 (by omega)]; omega)
        (u2 96 (.lit 2) (by omega) (by rw [q1_mem]; decide))
    · rw [erdi2, ersi2]
      refine ⟨fun r hr ↦ ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨hFrOff _ 64 24 ersp2 (by omega) (by omega), fun i hi ↦ (hFrOurs 64 i (by omega) (by omega)).2,
            hFrGot 64 24 (by omega)⟩
        · exact ⟨hFrOff _ 8 32 ersp2 (by omega) (by omega), fun i hi ↦ (hFrOurs 8 i (by omega) (by omega)).2,
            hFrGot 8 32 (by omega)⟩
        · exact ⟨hFrOff _ 96 8 ersp2 (by omega) (by omega), fun i hi ↦ (hFrOurs 96 i (by omega) (by omega)).2,
            hFrGot 96 8 (by omega)⟩
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
        exact ⟨⟨hFrAp 64 24 8 32 (by omega) (by omega) (by omega) (by omega) (by omega), hFrAp 64 24 96 8 (by omega) (by omega) (by omega) (by omega) (by omega)⟩,
          hFrAp 8 32 96 8 (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · rw [erdi2]; exact fun i hi ↦ hk02 _ (by rw [addr_add]; exact hfm _ (by omega))
    · exact ProverAsm.Bus.X64.LayoutTables.tablesAt_below htab hS (by omega) hrsp2' fun t ht i hi ↦
        hso2 _ fun h ↦ (hW01 _ h).elim (fun h ↦ htabS t ht i hi (hss _ h)) (htc t ht i hi)
  -- the first `spec_from_iter`
  refine eventually_at hpc2.1 (Eventually.bind (hfi σ 1 g _ 65536 st2.data hpre1) fun st3 h3 ↦ ?_)
  rcases h3 with ⟨hpc3, hrsp3, hpost1⟩ | hstop
  swap
  · exact .done _ (.inr hstop)
  obtain ⟨σ1, p1, cap1, hdf3, hrp1, hng1, hlive1, hle1, hc1, hp1, hl1, hfr1, hks1, hhk1⟩ := hpost1
  simp only [erdi2] at hrp1 hc1 hp1 hl1
  -- the closure's writes up to the second call: its stack and `c`
  let V0 : BitVec 64 → Prop := fun q ↦ scratch m S q ∨ InRange c 8 q
  have hV0 : ∀ q, V0 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun q h ↦ h.elim (hscrOurs q) (hcours q)
  have hV0g : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ V0 (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi h ↦
    h.elim (hscrGot l hl i hi) (hcgot l hl i hi)
  have hcallW : ∀ (d : MachineData) (o : Nat), rspOf d = F0 → o + 24 ≤ 128 →
      ∀ q, scratch d Sc q ∨ InRange (F0 + BitVec.ofNat 64 o) 24 q → V0 q := fun d o hd ho q h ↦ by
    refine .inl ((scratch_iff hS).2 ?_)
    rcases h with h | h
    · rw [scratch_iff (by rw [hd, hF0]; omega), hd, hF0] at h; omega
    · rw [Sym.inRange_iff (by rw [hFo o (by omega)]; omega), hFo o (by omega)] at h; omega
  have f2 : Frame rt σ σ V0 (fun _ ↦ False) m st2.data := f01.mono hW01 fun _ h ↦ h
  have f3 : Frame rt σ σ1 V0 (fun _ ↦ False) m st3.data := frame_callStep f2 hrp1 hng1 (hcallW _ 64 ersp2 (by omega))
  -- `b2`: the bounds check
  let env3 := Env.ofMachine st3.data [(F0, 136), (T, 48), (p1, 524288)] (fun _ ↦ 0)
    (Host.addrOf (k + b3Offset + b3.length)).toBitVec
  have hhd1 := hfr1.1
  have hp1N : p1.toNat + 8 * cap1 ≤ 2 ^ 64 := hhd1.2.1
  have hp1ours : ∀ i < 8 * cap1, ¬ Ours σ m (p1 + BitVec.ofNat 64 i) := fun i hi ↦
    not_ours f01.1 (fun _ h ↦ .inl h) hhd1 hi
  have hk03 : Kept m.dmem st3.data.dmem := f3.1
  have hwf3 : env3.WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ hk03 _ (hfm i hi), show F0.toNat + 136 ≤ 2 ^ 64 by omega⟩,
      ⟨fun i hi ↦ hk03 _ (hTm i hi), hTN.1⟩, ⟨fun i hi ↦ hhd1.1 i (by omega), show p1.toNat + 524288 ≤ 2 ^ 64 by omega⟩,
      trivial⟩ ?_
    have hFT : Apart F0 136 T 48 := by unfold Apart; omega
    have hFp : Apart F0 136 p1 524288 := apart_of_sep (P := Ours σ m) (by decide) (by decide)
      (fun i hi ↦ hsours _ (hfr _ (by rw [hFo i hi]; omega) (by rw [hFo i hi]; omega)))
      fun i hi ↦ hp1ours i (by omega)
    have hTp : Apart T 48 p1 524288 := apart_of_sep (P := Ours σ m) (by decide) (by decide)
      (fun i hi ↦ hTours _ ((hTR _).2 (by rw [toNat_add_of_lt (by omega)]; omega)))
      fun i hi ↦ hp1ours i (by omega)
    exact .cons (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> assumption) (.cons (fun e he ↦ by
        rw [List.mem_singleton] at he; subst he; exact hTp) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  have erbx2 : reg st2.data .rbx = T := by
    show st2.data.regs.get64 .rbx = _
    rw [hm2.regs _ _ hrbx2, e3]
  have hp1' : UsizeAt st3.data.dmem (F0 + BitVec.ofNat 64 72) p1.toNat := by
    rw [off, addr_add] at hp1; exact hp1
  have hm3 : Match env3 back1 st3.data := by
    have hb := match_ofMachine (m := st3.data) (regions := [(F0, 136), (T, 48), (p1, 524288)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b3Offset + b3.length)).toBitVec)
      (sregions := [136, 48, 524288]) (known := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) (labels := [])
      (bounds := []) (aliases := []) ⟨rfl, rfl, rfl, trivial⟩
      ⟨by
        show rspOf st3.data = F0 + BitVec.ofInt 64 8
        rw [hrsp3, ersp2, show BitVec.ofInt 64 8 = 8#64 by decide],
       by
        show st3.data.regs.get64 .rbx = T + BitVec.ofInt 64 0
        rw [hrp1.1.1 .rbx rfl, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
        exact erbx2, trivial⟩ trivial trivial trivial
    exact hb.withKnownBytes (known_usize (x := p1) (by show p1 + BitVec.ofInt 64 0 = p1; simp) hp1')
  have hb30 : env3.regions[0]? = some (F0, 136) := rfl
  have hl1' : UsizeAt st3.data.dmem (F0 + BitVec.ofNat 64 80) 65536 := by
    rw [off, addr_add] at hl1; exact hl1
  have e80 : env3.load 0 80 8 = BitVec.ofNat 64 65536 := load_usize hb30 hl1'
  have hpc3' : st3.pc = Host.addrOf (k + b2Offset) := by rw [hpc3, hpc2.2, Nat.add_assoc, b1_next]
  have hk2 : b2.IsInfixAt Host.prog (k + b2Offset) := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_at (R := fun st ↦ Match env3 q2.out st.data ∧
      PcOk env3 q2.exit (Host.addrOf (k + b2Offset + b2.length)) st) hk2 q2.run hwf3
    (fun _ h ↦ by rw [q2_exit] at h; cases h) hpc3' hm3 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st3b ⟨hm3b, hpc3b⟩ hdf3b ↦ ?_
  rw [q2_exit] at hpc3b
  have hcnd : ((SBool.cmp .ult .W64 (.load 0 80 8) (.lit 65535)).or
      (SBool.cmp .eq .W64 (.load 0 80 8) (.lit 65535))).eval env3 = false := by
    simp only [SBool.eval, Sym.eval, e80]; decide
  simp only [PcOk, hcnd, Bool.false_eq_true, ↓reduceIte] at hpc3b
  rw [Nat.add_assoc, b2_next] at hpc3b
  have hd3b : st3b.data.dmem = st3.data.dmem := hm3b.dmem_eq hwf3 q2_mem
  -- `b3`: the step `g^(2^16)`, the second iterator, `spec_from_iter`
  have hk3 : b3.IsInfixAt Host.prog (k + b3Offset) := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_at (R := fun st ↦ Match env3 q3.out st.data ∧
      PcOk env3 q3.exit (Host.addrOf (k + b3Offset + b3.length)) st) hk3 q3.run hwf3
    (fun _ _ ↦ rfl) hpc3b hm3b fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st4 ⟨hm4, hpc4⟩ hdf4 ↦ ?_
  rw [q3_exit] at hpc4
  simp only [PcOk] at hpc4
  obtain ⟨hrsp4, hrdi4, hrsi4, hrbx4, hkeep4⟩ := q3_regs
  have ersp4 : rspOf st4.data = F0 := by
    show st4.data.regs.get64 .rsp = _
    rw [hm4.regs _ _ hrsp4]; exact BitVec.add_zero _
  have erdi4 : reg st4.data .rdi = F0 + BitVec.ofNat 64 96 := by
    show st4.data.regs.get64 .rdi = _
    rw [hm4.regs _ _ hrdi4]; rfl
  have ersi4 : reg st4.data .rsi = F0 + BitVec.ofNat 64 8 := by
    show st4.data.regs.get64 .rsi = _
    rw [hm4.regs _ _ hrsi4]; rfl
  have hso4 : SameOutside st3.data.dmem st4.data.dmem (fun q ↦ InRange F0 40 q ∨ InRange (F0 + BitVec.ofNat 64 88) 8 q) := by
    intro q hq
    refine hm4.get?_mem0 hwf3 fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [q3_mem] at hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hbs <;> simp only at h1 h2
    all_goals first
      | exact .inl (inRange_of_num (by omega) (by omega) (by omega))
      | exact .inr (inRange_of_num (by rw [hFo 88 (by omega)]; omega) (by rw [hFo 88 (by omega)]; omega)
          (by rw [hFo 88 (by omega)]; omega))
  have hW34 : ∀ q, (InRange F0 40 q ∨ InRange (F0 + BitVec.ofNat 64 88) 8 q) → V0 q := fun q h ↦ .inl (by
    refine (scratch_iff hS).2 ?_
    rcases h with h | h
    · rw [Sym.inRange_iff (by omega), hF0] at h; omega
    · rw [Sym.inRange_iff (by rw [hFo 88 (by omega)]; omega), hFo 88 (by omega)] at h; omega)
  have f4 : Frame rt σ σ1 V0 (fun _ ↦ False) m st4.data :=
    frame_step f3 (hm4.kept hwf3) hso4 hW34 hV0 hV0g
  -- the step: the first table's last power times `g`
  have hlast : UsizeAt env3.mem0 (p1 + BitVec.ofNat 64 524280) (W (1 * g ^ 65535)).toNat := by
    have h : KsAt st3.data.dmem p1 (powersFrom 1 g 65535 ++ [1 * g ^ 65535]) := by
      rw [← ProverAsm.Layout.X64.GPowInit.FromIter.powersFrom_succ]; exact hks1
    have := KsAt.last h
    rwa [powersFrom_length] at this
  have esE : sE.eval env3 = W (g ^ 2 ^ 16) := by
    rw [← g_step]
    generalize 1 * g ^ 65535 = y at hlast ⊢
    refine sE_eval ?_
    rw [load_usize (r := 2) rfl hlast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have u4 : ∀ (o : Nat) (v : Sym), o + 8 ≤ 136 → (∀ t < 8, findWrite 0 (o + t) q3.out.mem = some (v, t)) →
      UsizeAt st4.data.dmem (F0 + BitVec.ofNat 64 o) (v.eval env3).toNat :=
    fun o v ho hw ↦ usize_leaf hm4 hb30 ho hw
  have hdf4' : st4.data.df = false := by rw [hdf4, hdf3b, hdf3]
  have hFrOwn : ∀ o i, 8 ≤ o → o + i < 128 → ¬ σ1.own (F0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o i h1 h2 ↦ not_own f4 (hFrOurs o i h1 h2).1 (hFrOurs o i h1 h2).2
  have hpre2 : FromIterPre rt Sc σ1 1 (g ^ 2 ^ 16) (F0 + BitVec.ofNat 64 88) 65536 st4.data := by
    refine ⟨rtPre_below hrt f4 ersp4 (by omega), hdf4', by rw [ersp4, hF0]; omega, by decide, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, fun t ht i hi ho ↦ not_own f4 ((htab t ht).2.1 i hi) (hsafe t ht i hi) ho⟩
    · rw [ersi4]; exact u4 8 (.lit 1) (by omega) (by rw [q3_mem]; decide)
    · rw [ersi4, off, addr_add]
      exact kWordAt_of (by unfold NoWrap; rw [hFo 16 (by omega)]; omega)
        (u4 16 (.lit 1) (by omega) (by rw [q3_mem]; decide))
    · rw [ersi4, off, addr_add]; exact u4 24 (.ptr 0 88) (by omega) (by rw [q3_mem]; decide)
    · rw [ersi4, off, addr_add]; exact u4 32 (.lit 65536) (by omega) (by rw [q3_mem]; decide)
    · have := u4 88 sE (by omega) (by rw [q3_mem]; decide)
      rw [esE] at this
      exact kWordAt_of (by unfold NoWrap; rw [hFo 88 (by omega)]; omega) this
    · rw [erdi4, ersi4]
      refine ⟨fun r hr ↦ ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨hFrOff _ 96 24 ersp4 (by omega) (by omega), fun i hi ↦ hFrOwn 96 i (by omega) (by omega),
            hFrGot 96 24 (by omega)⟩
        · exact ⟨hFrOff _ 8 32 ersp4 (by omega) (by omega), fun i hi ↦ hFrOwn 8 i (by omega) (by omega),
            hFrGot 8 32 (by omega)⟩
        · exact ⟨hFrOff _ 88 8 ersp4 (by omega) (by omega), fun i hi ↦ hFrOwn 88 i (by omega) (by omega),
            hFrGot 88 8 (by omega)⟩
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
        exact ⟨⟨hFrAp 96 24 8 32 (by omega) (by omega) (by omega) (by omega) (by omega),
          hFrAp 96 24 88 8 (by omega) (by omega) (by omega) (by omega) (by omega)⟩,
          hFrAp 8 32 88 8 (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · rw [erdi4]; exact fun i hi ↦ f4.1 _ (by rw [addr_add]; exact hfm _ (by omega))
    · exact ProverAsm.Bus.X64.LayoutTables.tablesAt_below htab hS (by omega) ersp4 fun t ht i hi ↦
        f4.2.2.2.1 _ fun h ↦ by
          rcases h with h | h | h | h
          · exact hsafe t ht i hi h
          · exact h.elim (fun h ↦ htabS t ht i hi (hss _ h)) (htc t ht i hi)
          · exact h
          · exact not_isNone_of_isSome ((htab t ht).2.1 i hi) h
  -- the second `spec_from_iter`
  refine eventually_at hpc4.1 (Eventually.bind (hfi σ1 1 (g ^ 2 ^ 16) _ 65536 st4.data hpre2) fun st5 h5 ↦ ?_)
  rcases h5 with ⟨hpc5, hrsp5, hpost2⟩ | hstop
  swap
  · exact .done _ (.inr hstop)
  obtain ⟨σ2, p2, cap2, hdf5, hrp2, hng2, hlive2, hle2, hc2, hp2, hl2, hfr2, hks2, hhk2⟩ := hpost2
  simp only [erdi4] at hrp2 hc2 hp2 hl2
  have f5 : Frame rt σ σ2 V0 (fun _ ↦ False) m st5.data := frame_callStep f4 hrp2 hng2 (hcallW _ 96 ersp4 (by omega))
  -- bytes of the frame and of `T`: the closure's
  have hinO : ∀ o n q, o + n ≤ 136 → 0 < n → InRange (F0 + BitVec.ofNat 64 o) n q → Ours σ m q := fun o n q h1 h2 h ↦ by
    rw [Sym.inRange_iff (by rw [hFo o (by omega)]; omega), hFo o (by omega)] at h
    exact hsours q ((hscr q).2 ⟨by omega, by omega⟩)
  have hinF0 : ∀ q, InRange F0 40 q → Ours σ m q := fun q h ↦ by
    rw [Sym.inRange_iff (by omega), hF0] at h
    exact hsours q ((hscr q).2 ⟨by omega, by omega⟩)
  have hscO : ∀ (d : MachineData) q, rspOf d = F0 → scratch d Sc q → Ours σ m q := fun d q hd h ↦ by
    rw [scratch_iff (by rw [hd, hF0]; omega), hd, hF0] at h
    exact hsours q ((hscr q).2 ⟨by omega, by omega⟩)
  -- a frame byte above a callee's stack, off what it writes, across the call
  have hkc : ∀ {σa σb : RtState} {G : BitVec 64 → Prop} {d d' : MachineData}, RtPost rt Sc σa σb G d d' →
      rspOf d = F0 → ∀ q, ¬ σa.own q → F0.toNat ≤ q.toNat → ¬ G q → (d.dmem.get? q).isSome →
      d'.dmem.get? q = d.dmem.get? q := fun h hd q ho h1 hg hm ↦
    (Frame.of_post h).get_eq ho (fun hs ↦ by rw [scratch_iff (by rw [hd, hF0]; omega), hd] at hs; omega) hg hm
  have hfrB : ∀ q, F0.toNat ≤ q.toNat → q.toNat < F0.toNat + 128 → Ours σ m q := fun q h1 h2 ↦
    hsours q ((hscr q).2 ⟨by omega, by omega⟩)
  have pres35 : ∀ q, F0.toNat + 40 ≤ q.toNat → (q.toNat < F0.toNat + 88 ∨ F0.toNat + 120 ≤ q.toNat) →
      q.toNat < F0.toNat + 128 → st5.data.dmem.get? q = st3.data.dmem.get? q := fun q h1 h2 h3 ↦ by
    have hO := hfrB q (by omega) h3
    refine (hkc hrp2 ersp4 q (not_own f4 hO.1 hO.2) (by omega) (fun h ↦ ?_) (f4.1 _ hO.1)).trans
      (hso4 q fun h ↦ ?_)
    · rw [Sym.inRange_iff (by rw [hFo 96 (by omega)]; omega), hFo 96 (by omega), ← hF0] at h; omega
    · rcases h with h | h
      · rw [Sym.inRange_iff (by omega)] at h; omega
      · rw [Sym.inRange_iff (by rw [hFo 88 (by omega)]; omega), hFo 88 (by omega), ← hF0] at h; omega
  have mv35 : ∀ o v, 40 ≤ o → (o + 8 ≤ 88 ∨ 120 ≤ o) → o + 8 ≤ 128 → UsizeAt st3.data.dmem (F0 + BitVec.ofNat 64 o) v →
      UsizeAt st5.data.dmem (F0 + BitVec.ofNat 64 o) v := fun o v h1 h2 h3 h ↦
    UsizeAt.of_eq h fun i hi ↦ by
      rw [addr_add]
      exact pres35 _ (by rw [hFo _ (by omega)]; omega) (by rw [hFo _ (by omega)]; omega) (by rw [hFo _ (by omega)]; omega)
  have hc1' : UsizeAt st3.data.dmem (F0 + BitVec.ofNat 64 64) cap1 := hc1
  have hrbx2 : UsizeAt st2.data.dmem (F0 + BitVec.ofNat 64 120) (m.regs.get64 .rbx).toNat :=
    u2 120 (.reg .rbx) (by omega) (by rw [q1_mem]; decide)
  have hrbx3 : UsizeAt st3.data.dmem (F0 + BitVec.ofNat 64 120) (m.regs.get64 .rbx).toNat :=
    UsizeAt.of_eq hrbx2 fun i hi ↦ by
      rw [addr_add]
      have hq := hFo (120 + i) (by omega)
      have hO := hfrB (F0 + BitVec.ofNat 64 (120 + i)) (by omega) (by omega)
      refine hkc hrp1 ersp2 _ hO.2 (by omega) (fun h ↦ ?_) (f01.1 _ hO.1)
      rw [Sym.inRange_iff (by rw [hFo 64 (by omega)]; omega), hFo 64 (by omega)] at h; omega
  -- `b4`: the tables moved to `T`, the pop, `ret`
  let env5 := frameEnv m st5.data 128 [(T, 48)]
  have hk05 : Kept m.dmem st5.data.dmem := f5.1
  have hwf5 : env5.WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ hk05 _ (hfm i hi), show F0.toNat + (128 + 8) ≤ 2 ^ 64 by omega⟩,
      ⟨fun i hi ↦ hk05 _ (hTm i hi), hTN.1⟩, trivial⟩
      (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    rw [List.mem_singleton] at he; subst he
    show F0.toNat + (128 + 8) ≤ T.toNat ∨ T.toNat + 48 ≤ F0.toNat
    omega
  have erbx4 : st4.data.regs.get64 .rbx = T := by
    rw [hm4.regs _ _ hrbx4]; show T + BitVec.ofInt 64 0 = T; simp
  have hm5 : Match env5 back2 st5.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial ⟨?_, trivial⟩ trivial
    · show rspOf st5.data = F0 + BitVec.ofInt 64 8
      rw [hrsp5, ersp4, show BitVec.ofInt 64 8 = 8#64 by decide]
    · show st5.data.regs.get64 .rbx = T + BitVec.ofInt 64 0
      rw [hrp2.1.1 .rbx rfl, erbx4, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    · show (BinOp.apply .and .W64 (F0 + BitVec.ofInt 64 8) (BitVec.ofNat 64 15)).toNat < 1
      rw [ProverAsm.Bus.X64.LayoutTables.and15_toNat, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 by decide,
        hFo 8 (by omega)]
      omega
  have hpc5' : st5.pc = Host.addrOf (k + b4Offset) := by rw [hpc5, hpc4.2, Nat.add_assoc, b3_next]
  have hk4 : b4.IsInfixAt Host.prog (k + b4Offset) := b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_at (R := fun st ↦ Match env5 q4.out st.data ∧
      PcOk env5 q4.exit (Host.addrOf (k + b4Offset + b4.length)) st) hk4 q4.run hwf5
    (fun _ h ↦ by rw [q4_exit] at h; cases h) hpc5' hm5 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st6 ⟨hm6, hpc6⟩ hdf6 ↦ .done _ (.inl ?_)
  rw [q4_exit] at hpc6
  simp only [PcOk] at hpc6
  obtain ⟨hrsp6, hrbx6, hkeep6⟩ := q4_regs
  have hb50 : env5.regions[0]? = some (F0, 136) := rfl
  have hb51 : env5.regions[1]? = some (T, 48) := rfl
  have hso6 : SameOutside st5.data.dmem st6.data.dmem
      (fun q ↦ InRange (F0 + BitVec.ofNat 64 8) 48 q ∨ InRange T 48 q) := by
    intro q hq
    have hF0' : (stackBelow m 128).toNat = (rspOf m).toNat - 128 := hF0
    refine hm6.get?_mem0 hwf5 fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [q4_mem] at hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hbs <;>
      simp only at h1 h2
    all_goals first
      | exact .inr ((hTR q).2 (by omega))
      | exact .inl (inRange_of_num (by rw [hFo 8 (by omega)]; omega) (by rw [hFo 8 (by omega)]; omega)
          (by rw [hFo 8 (by omega)]; omega))
  let V1 : BitVec 64 → Prop := fun q ↦ V0 q ∨ InRange T 48 q
  have ffin : Frame rt σ σ2 V1 (fun _ ↦ False) m st6.data :=
    frame_step (f5.mono (fun q h ↦ .inl h) fun _ h ↦ h) (hm6.kept hwf5) hso6
      (fun q h ↦ h.elim (fun h ↦ .inl (.inl (by
        have := (hinO 8 48 q (by omega) (by omega) h)
        rw [Sym.inRange_iff (by rw [hFo 8 (by omega)]; omega), hFo 8 (by omega)] at h
        exact (scratch_iff hS).2 ⟨by omega, by omega⟩))) .inr)
      (fun q h ↦ h.elim (hV0 q) (hTours q)) fun l hl i hi h ↦ h.elim (hV0g l hl i hi) (hTgot l hl i hi)
  -- the words the move reads, at `st5`
  have hp1'' : UsizeAt st3.data.dmem (F0 + BitVec.ofNat 64 72) p1.toNat := hp1'
  have e64 : env5.load 0 64 8 = BitVec.ofNat 64 cap1 :=
    load_usize hb50 (mv35 64 _ (by omega) (.inl (by omega)) (by omega) hc1')
  have e72 : env5.load 0 72 8 = BitVec.ofNat 64 p1.toNat :=
    load_usize hb50 (mv35 72 _ (by omega) (.inl (by omega)) (by omega) hp1'')
  have e80 : env5.load 0 80 8 = BitVec.ofNat 64 65536 :=
    load_usize hb50 (mv35 80 _ (by omega) (.inl (by omega)) (by omega) hl1')
  have e96 : env5.load 0 96 8 = BitVec.ofNat 64 cap2 := load_usize hb50 hc2
  have e104 : env5.load 0 104 8 = BitVec.ofNat 64 p2.toNat := by
    rw [off, addr_add] at hp2; exact load_usize hb50 hp2
  have e112 : env5.load 0 112 8 = BitVec.ofNat 64 65536 := by
    rw [off, addr_add] at hl2; exact load_usize hb50 hl2
  have e120 : env5.load 0 120 8 = BitVec.ofNat 64 (m.regs.get64 .rbx).toNat :=
    load_usize hb50 (mv35 120 _ (by omega) (.inr (by omega)) (by omega) hrbx3)
  have tw : ∀ o r v, o + 8 ≤ 48 → v < 2 ^ 64 → env5.load 0 r 8 = BitVec.ofNat 64 v →
      (∀ t < 8, findWrite 1 (o + t) q4.out.mem = some (.load 0 r 8, t)) →
      UsizeAt st6.data.dmem (T + BitVec.ofNat 64 o) v := fun o r v ho hv he hw ↦ by
    have := usize_leaf hm6 hb51 ho hw
    rwa [show (Sym.load 0 r 8).eval env5 = env5.load 0 r 8 from rfl, he, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hv] at this
  -- the blocks' bytes, as `spec_from_iter` left them
  have hhd2 := hfr2.1
  have hown4 : ∀ q, σ1.own q → σ.own q ∨ (m.dmem.get? q).isNone := fun q h ↦
    (f4.2.2.2.2.1 q h).imp_right fun h ↦ h.elim id False.elim
  have hp2ours : ∀ i < 8 * cap2, ¬ Ours σ m (p2 + BitVec.ofNat 64 i) := fun i hi ↦ not_ours f4.1 hown4 hhd2 hi
  have hk34 : Kept st3.data.dmem st4.data.dmem := hm4.kept hwf3
  have hk56 : Kept st5.data.dmem st6.data.dmem := hm6.kept hwf5
  have np1 : ∀ i < 8 * cap1, st6.data.dmem.get? (p1 + BitVec.ofNat 64 i) = st3.data.dmem.get? (p1 + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
      have hn := hp1ours i hi
      rw [hso6 _ (fun h ↦ hn (h.elim (hinO 8 48 _ (by omega) (by omega)) (hTours _))),
        (Frame.of_post hrp2).get_eq ((hhd1.2.2 i hi).2.1) (fun h ↦ hn (hscO _ _ ersp4 h))
          (fun h ↦ hn (hinO 96 24 _ (by omega) (by omega) h)) (hk34 _ (hhd1.1 i hi)),
        hso4 _ (fun h ↦ hn (h.elim (hinF0 _) (hinO 88 8 _ (by omega) (by omega))))]
  have np2 : ∀ i < 8 * cap2, st6.data.dmem.get? (p2 + BitVec.ofNat 64 i) = st5.data.dmem.get? (p2 + BitVec.ofNat 64 i) :=
    fun i hi ↦ hso6 _ fun h ↦ hp2ours i hi (h.elim (hinO 8 48 _ (by omega) (by omega)) (hTours _))
  have hlen1 := powersFrom_length 1 g 65536
  have hlen2 := powersFrom_length 1 (g ^ 2 ^ 16) 65536
  have hc1N : cap1 < 2 ^ 64 := hc1.1
  have hc2N : cap2 < 2 ^ 64 := hc2.1
  refine ⟨?_, ?_, by rw [hdf6, hdf5], σ2, p1, cap1, p2, cap2, rtPost_of ?_ ffin ?_,
    fun q h ↦ (ffin.2.2.2.2.1 q h).imp_right fun h ↦ h.elim id False.elim, by rw [hlive2, hlive1], hfr1.2.2,
    fun h ↦ hfr2.2.2 (by rw [hlive1]; exact List.mem_cons_of_mem _ h), ?_, ?_, ?_, ?_,
    -- the hole: the walks write their regions, `spec_from_iter` keeps it
    ((((FromIter.hole_walk hm2 hwf.toWFRo rfl).trans hhk1).trans (FromIter.hole_walk hm4 hwf3.toWFRo rfl)).trans
      hhk2).trans (FromIter.hole_walk hm6 hwf5.toWFRo rfl)⟩
  · -- the return address
    rw [hpc6]
    refine load_ret (F := 128) (rest := [(T, 48)]) (StackOk.mono hst (by omega)) fun j hj ↦ ?_
    have hq : (rspOf m + BitVec.ofNat 64 j).toNat = (rspOf m).toNat + j := toNat_add_of_lt (by omega)
    have hs : scratchRet m S (rspOf m + BitVec.ofNat 64 j) := (hscr _).2 ⟨by omega, by omega⟩
    refine f5.2.2.2.1 _ fun h ↦ ?_
    rcases h with h | h | h | h
    · exact hrt.2.2.2.1 _ hs h
    · rcases h with h | h
      · rw [scratch_iff hS] at h; omega
      · rw [hcR] at h; omega
    · exact h
    · exact not_isNone_of_isSome (hsmap _ hs) h
  · show st6.data.regs.get64 .rsp = _
    rw [hm6.regs .rsp _ hrsp6]
    exact frame_rsp (m := st5.data) (rest := [(T, 48)]) 128 8
  · -- the callee-saved registers
    have hkr : ∀ r ∈ kept, calleeSaved r = true → st6.data.regs.get64 r = m.regs.get64 r := fun r hr hcs ↦ by
      rw [hm6.regs _ _ (hkeep6 r hr)]
      show st5.data.regs.get64 r = _
      rw [hrp2.1.1 r hcs, hm4.regs _ _ (hkeep4 r hr)]
      show st3.data.regs.get64 r = _
      rw [hrp1.1.1 r hcs, hm2.regs _ _ (hkeep2 r hr)]
      rfl
    intro r hr
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    all_goals first
      | (rw [hm6.regs _ _ hrbx6]
         show env5.load 0 120 8 = _
         rw [e120, BitVec.ofNat_toNat, BitVec.setWidth_eq])
      | exact hkr _ (by simp [kept]) rfl
  · exact fun q h ↦ h.elim (fun h ↦ h.elim .inl fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h)
  · -- the first block, handed out
    refine ⟨fun i hi ↦ hk56 _ (hrp2.1.2 _ (hk34 _ (hhd1.1 i hi))), hhd1.2.1, fun i hi ↦ ⟨?_, fun ho ↦ ?_,
      fun hs ↦ hp1ours i hi (hsours _ hs)⟩⟩
    · rcases (hhd1.2.2 i hi).1 with h | h | h
      · exact .inl h
      · exact .inr (.inl (isNone_of_kept f01.1 h))
      · exact h.elim
    · rcases hng2 _ ho with h | h
      · exact (hhd1.2.2 i hi).2.1 h
      · exact not_isNone_of_isSome (hk34 _ (hhd1.1 i hi)) h
  · -- the second
    refine ⟨fun i hi ↦ hk56 _ (hhd2.1 i hi), hhd2.2.1, fun i hi ↦ ⟨?_, (hhd2.2.2 i hi).2.1,
      fun hs ↦ hp2ours i hi (hsours _ hs)⟩⟩
    rcases (hhd2.2.2 i hi).1 with h | h | h
    · exact (hown4 _ h).elim .inl fun h ↦ .inr (.inl h)
    · exact .inr (.inl (isNone_of_kept f4.1 h))
    · exact h.elim
  · -- `T`'s first `Vec`
    show VecAt _ _ _ _ (powersFrom 1 g 65536)
    refine ⟨?_, tw 8 72 _ (by omega) p1.isLt e72 (by rw [q4_mem]; decide), ?_, by rw [hlen1]; omega,
      ProverAsm.Layout.X64.GPowInit.FromIter.KsAt.move hks1 hks1.1 fun i hi ↦ np1 i (by rw [hlen1] at hi; omega)⟩
    · have := tw 0 64 _ (by omega) hc1N e64 (by rw [q4_mem]; decide)
      rwa [show T + BitVec.ofNat 64 0 = T from BitVec.add_zero T] at this
    · rw [hlen1]; exact tw 16 80 _ (by omega) (by decide) e80 (by rw [q4_mem]; decide)
  · -- the second
    show VecAt _ _ _ _ (powersFrom 1 (g ^ 2 ^ 16) 65536)
    refine ⟨tw 24 96 _ (by omega) hc2N e96 (by rw [q4_mem]; decide), ?_, ?_, by rw [hlen2]; omega,
      ProverAsm.Layout.X64.GPowInit.FromIter.KsAt.move hks2 hks2.1 fun i hi ↦ np2 i (by rw [hlen2] at hi; omega)⟩
    · show UsizeAt _ (T + BitVec.ofNat 64 24 + BitVec.ofNat 64 8) _
      rw [addr_add]; exact tw 32 104 _ (by omega) p2.isLt e104 (by rw [q4_mem]; decide)
    · show UsizeAt _ (T + BitVec.ofNat 64 24 + BitVec.ofNat 64 16) _
      rw [addr_add, hlen2]; exact tw 40 112 _ (by omega) (by decide) e112 (by rw [q4_mem]; decide)

end Proof

end

end ProverAsm.Layout.X64.GPowInit.Closure
