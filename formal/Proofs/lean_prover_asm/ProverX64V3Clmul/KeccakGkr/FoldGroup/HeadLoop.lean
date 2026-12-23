module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Head8Mem

/-!
# Facts the slot loops of `fold_group`'s heads share

The heads of `fold_group::<16>`, `<32>` and `<64>` turn each slot's 64 words into its 8 columns in a
loop: a walk from the loop's head to the slot's first load (its bounds checks), one from the load
through the byte transpose to the loop's head again or past the loop.

- `colsOkAt`, `cols_of_colsOk`: a walk's 512 stores of a slot's columns are the columns' bytes.
- `ks_window`: the bytes of 64 words of `committed`, as `cols_of_colsOk` reads them.
- `colsOf_slot`: column `8 i + c` of `colsOf` is column `c` of slot `i`.
- `fits_of_conds`: a slot's bounds checks passed, its 64 words are inside `committed`.
- `apart_of_outside`, `off_frame`, `frame_mapped`, `read_offF`, `slot_offF`: the frame, mapped
  and apart from the data a walk reads.
- `FoldBitFoldAt.mapped`: the `BitFold`'s words the heads read are mapped.
- `stopAt`: a panic's block stops the machine.
- `memset_leaf`: a walk's call of `memset` on a run of the frame above RSP.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement.Commit (KsAt UsizeAt off)

@[expose] public section

/-- Byte `q` of column `c` at offset `o + 64 c + q` of region `r` is byte `c` of the slot's word at
step `stepOf q` (the 8-byte load at `8 · stepOf q` of region `w`). -/
def colsOkAt (S : SState) (r o w : Nat) : Bool :=
  (List.range 8).all fun c ↦ (List.range 64).all fun q ↦
    match findWrite r (o + 64 * c + q) S.mem with
    | some (v, idx) =>
      idx < 8 && bnorm v idx == some (.ld w (8 * ProverAsm.Model.KeccakGkr.stepOf q) c)
    | none => false

end

public section

/-- **A slot's columns stored**: where `colsOkAt` holds of a walk's state and region `w` holds 64
words `x`, byte `q` of column `c` after the walk is byte `c` of `x (stepOf q)`. -/
theorem cols_of_colsOk [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {r o w : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hsz : o + 512 ≤ sz) (hok : colsOkAt S r o w = true)
    {x : Nat → K}
    (hw : ∀ s < 64, ∀ c < 8, env.mem0.get? (env.base w + BitVec.ofNat 64 (8 * s + c)) =
      some (((x s).lane >>> (8 * c).toUInt64).toUInt8))
    {c q : Nat} (hc : c < 8) (hq : q < 64) :
    m.dmem.get? (b + BitVec.ofNat 64 (o + 64 * c + q)) =
      some (((x (ProverAsm.Model.KeccakGkr.stepOf q)).lane >>> (8 * c).toUInt64).toUInt8) := by
  rw [hm.mem r b sz hb _ (by omega)]
  have hk := List.all_eq_true.mp (List.all_eq_true.mp hok c (List.mem_range.mpr hc)) q
    (List.mem_range.mpr hq)
  unfold memByte
  cases hfw : findWrite r (o + 64 * c + q) S.mem with
  | none => rw [hfw] at hk; simp at hk
  | some vt =>
    obtain ⟨v, t⟩ := vt
    rw [hfw] at hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
    obtain ⟨ht, hbn⟩ := hk
    show some (byteOf (v.eval env) t) = _
    have hs := ProverAsm.Model.KeccakGkr.stepOf_lt hq
    have hval := bnorm_sound (env := env) v t _ ht hbn
    simp only [BRef.val] at hval
    rw [load_byteN env w _ hc, hw _ hs c hc, Option.getD_some] at hval
    exact congrArg some (UInt8.toNat_inj.mp ((toNat_byteOf _ _).trans hval.symm))

/-- **64 words of `committed`** from word `idx`: byte `c` of word `s`. -/
theorem ks_window {d : DataMem} {cp : BitVec 64} {cs : List K} (hks : KsAt d cp cs) {idx : Nat}
    (hfit : idx + 64 ≤ cs.length) {s c : Nat} (hs : s < 64) (hc : c < 8) :
    d.get? (cp + BitVec.ofNat 64 (8 * idx) + BitVec.ofNat 64 (8 * s + c)) =
      some (((cs.toArray.getD (idx + s) 0).lane >>> (8 * c).toUInt64).toUInt8) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * idx + (8 * s + c) = 8 * (idx + s) + c by omega,
    ks_get hks (by omega) hc]
  have hlt : idx + s < cs.length := by omega
  unfold Array.getD
  simp [hlt]

/-- **Column `8 i + c`** of `colsOf` is column `c` of slot `i`. -/
theorem colsOf_slot {N : Nat} {cs : Array K} {n : Nat} {slots : List Nat} {start i c q : Nat}
    (hi : i < slots.length) (hN : 8 * i + c < N) (hc : c < 8) (hq : q < 64) :
    colsOf N cs n slots start (8 * i + c) q =
      ((cs.getD (slots.getD i 0 * n + start + ProverAsm.Model.KeccakGkr.stepOf q) 0).lane >>>
        (8 * c).toUInt64).toUInt8 := by
  rw [colsOf_eq N cs n slots start hN hq, show (8 * i + c) / 8 = i by omega,
    show (8 * i + c) % 8 = c by omega]
  simp only [hi, ↓reduceIte]

/-- **A slot's bounds checks passed**: `len` not below `idx`, and `len - idx` neither below nor equal
to `63`, make the slot's 64 words from `idx` inside the `len` words. -/
theorem fits_of_conds [Kraken.Labels] {env : Env} {a b : Sym} {len idx : Nat}
    (ha : a.eval env = BitVec.ofNat 64 len) (hb : b.eval env = BitVec.ofNat 64 idx)
    (hlen : len < 2 ^ 64) (hidx : idx < 2 ^ 64)
    (h : CondsOk env [((SBool.cmp .ult .W64 (.bin .sub .W64 a b) (.lit 63)).or
        (SBool.cmp .eq .W64 (.bin .sub .W64 a b) (.lit 63)), false),
      (SBool.cmp .ult .W64 a b, false)]) :
    idx + 64 ≤ len := by
  simp only [CondsOk, AllOf, SBool.eval, CmpOp.apply, low_W64, and_true, Bool.or_eq_false_iff,
    Sym.eval, BinOp.apply, ext_W64, ha, hb] at h
  obtain ⟨⟨hlt63, heq63⟩, hge⟩ := h
  have hle : idx ≤ len := by
    rw [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlen, Nat.mod_eq_of_lt hidx] at hge
    omega
  have hsub : (BitVec.ofNat 64 len - BitVec.ofNat 64 idx).toNat = len - idx := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen,
      Nat.mod_eq_of_lt hidx]
    omega
  rw [BitVec.ult, decide_eq_false_iff_not, hsub] at hlt63
  have h63 : len - idx ≠ 63 := fun h ↦ by
    rw [beq_eq_false_iff_ne] at heq63
    exact heq63 (BitVec.eq_of_toNat_eq (by rw [hsub, h]; rfl))
  simp only [BitVec.toNat_ofNat] at hlt63
  rw [show (63 : Nat) % 2 ^ Width.W64.bits = 63 from rfl] at hlt63
  omega

/-- Two runs, the first not wrapping around, are apart when no byte of the second is in the first. -/
theorem apart_of_outside {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n')
    (han : a.toNat + n ≤ 2 ^ 64)
    (h : ∀ i < n', ¬ (a.toNat ≤ (b + BitVec.ofNat 64 i).toNat ∧
      (b + BitVec.ofNat 64 i).toNat < a.toNat + n)) : Apart a n b n' :=
  apart_of_bytes hn hn' fun i hi hin ↦
    h i hi (by rwa [ProverX64V3Clmul.Runtime.inRange_iff han] at hin)

/-- **A byte off the call's frame**: a byte neither of the call's stack (`scratchRet`) nor of its 16
bytes of stack arguments is outside the `S` bytes below RSP to 24 above. -/
theorem off_frame {m : MachineData} {S : Nat} (hst : StackOk m S)
    (h24 : (rspOf m).toNat + 24 ≤ 2 ^ 64) {p : BitVec 64} (h1 : ¬ scratchRet m S p)
    (h2 : ¬ InRange (rspOf m + 8#64) 16 p) :
    ¬ ((rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 24) := by
  rintro ⟨hlo, hhi⟩
  by_cases h : p.toNat < (rspOf m).toNat + 8
  · exact h1 (by rw [KeccakGkr.scratchRet_iff hst.1 hst.2.1]; omega)
  · exact h2 (by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [addN (by omega)]; omega), addN (by omega)]
      omega)

/-- A value's `BitVec` from its number. -/
theorem eq_ofNat {x : BitVec 64} {v : Nat} (h : x.toNat = v) : x = BitVec.ofNat 64 v := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The frame's bytes**: the `F` bytes below RSP, the return address and the 8 bytes of the first
stack argument, `F + 16` bytes from `F` below RSP. -/
theorem frame_mapped {m0 : MachineData} {S F v : Nat} (hst : StackOk m0 S) (hF : F ≤ S)
    (htop24 : (rspOf m0).toNat + 24 ≤ 2 ^ 64) (hout : WordAt m0.dmem (rspOf m0 + 8#64) 8 v) :
    Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 F) (F + 16) := fun i hi ↦ by
  have := hst.1
  have hb : (rspOf m0 - BitVec.ofNat 64 F).toNat = (rspOf m0).toNat - F :=
    KeccakGkr.toNat_sub_of_le (by omega)
  have hR8 : (rspOf m0 + 8#64).toNat = (rspOf m0).toNat + 8 := addN (by omega)
  by_cases h : i < F + 8
  · exact stack_mapped hst (a := F) (n := F + 8) hF (le_refl _) i h
  · have := hout.1 (i - (F + 8)) (by omega)
    rwa [show rspOf m0 + 8#64 + BitVec.ofNat 64 (i - (F + 8)) =
        rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      rw [addN (a := rspOf m0 + 8#64) (by omega), hR8,
        addN (a := rspOf m0 - BitVec.ofNat 64 F) (by omega), hb]
      omega] at this

/-- **A byte the call reads off the frame**: neither of the call's stack nor of the stack arguments,
it is outside the frame `F` below RSP with the callee's `S'` bytes below it, to the first stack
argument. -/
theorem read_offF {m0 : MachineData} {S S' F : Nat} (hst : StackOk m0 S)
    (htop24 : (rspOf m0).toNat + 24 ≤ 2 ^ 64) (hFS : F + S' ≤ S) {p : BitVec 64}
    (h1 : ¬ scratchRet m0 S p) (h2 : ¬ InRange (rspOf m0 + 8#64) 16 p) :
    ¬ ((rspOf m0 - BitVec.ofNat 64 F).toNat - S' ≤ p.toNat ∧
      p.toNat < (rspOf m0 - BitVec.ofNat 64 F).toNat + (F + 16)) := by
  have := off_frame hst htop24 h1 h2
  have := hst.1
  rw [KeccakGkr.toNat_sub_of_le (by omega)]
  omega

/-- A byte not of the call's stack is outside the frame with the callee's stack, to the return
address. -/
theorem slot_offF {m0 : MachineData} {S S' F : Nat} (hst : StackOk m0 S) (hFS : F + S' ≤ S)
    {p : BitVec 64} (h1 : ¬ scratchRet m0 S p) :
    ¬ ((rspOf m0 - BitVec.ofNat 64 F).toNat - S' ≤ p.toNat ∧
      p.toNat < (rspOf m0 - BitVec.ofNat 64 F).toNat + (F + 8)) := by
  rw [KeccakGkr.scratchRet_iff hst.1 hst.2.1] at h1
  have := hst.1
  rw [KeccakGkr.toNat_sub_of_le (by omega)]
  omega

/-- The `BitFold`'s words `32` to `56` are mapped. -/
theorem FoldBitFoldAt.mapped {d : DataMem} {N : Nat} {f nib : BitVec 64} {ws : List E}
    (h : FoldBitFoldAt d N f nib ws) : Mapped d (f + 32#64) 24 := fun i hi ↦ by
  obtain ⟨h32, h40, h48, hfN, -⟩ := h
  rcases (show i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ 16 ≤ i by omega) with h' | h' | h'
  · exact UsizeAt.mapped h32 i h'
  · have := UsizeAt.mapped h40 (i - 8) (by omega)
    rwa [show off f 40 + BitVec.ofNat 64 (i - 8) = f + 32#64 + BitVec.ofNat 64 i by
      simp only [off]; bv_omega] at this
  · have := UsizeAt.mapped h48 (i - 16) (by omega)
    rwa [show off f 48 + BitVec.ofNat 64 (i - 16) = f + 32#64 + BitVec.ofNat 64 i by
      simp only [off]; bv_omega] at this

variable [Host]

/-- **A panic's block** of any code: from RSP `8` above a mapped run of at least `16` bytes, the
machine stops. -/
theorem stopAt {code : List Directive} {k j j' : Nat} {cs : List (SBool × Bool)} {S : SState}
    {l : Label} (hp : Placed code k)
    (hw : run code (jumpTable code) [] j stackS = some [⟨cs, S, .call l j'⟩])
    (hl : l ∈ stopEntries) {B : BitVec 64} {sz : Nat} (hsz : 16 ≤ sz) (hBN : NoWrap B sz)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + j)) (hrsp : rspOf st.data = B + 8#64)
    (hM : Mapped st.data.dmem B sz) :
    Eventually (step1 Host.exe) AtStop st := by
  have e : rspOf st.data - 8#64 = B := by rw [hrsp, BitVec.add_sub_cancel]
  exact stop_block hp hw hl hpc (by rw [e]; exact fun i hi ↦ hM i (by omega))
    (by rw [e]; unfold NoWrap at hBN ⊢; omega)

/-- **A call of `memset`** with RSP at `B`, on the `len` bytes at `B + o` (`8 ≤ o`), the `S'` bytes
below `B` the callee's stack: the machine returns to the directive after the call with RSP `B + 8`,
the bytes zero, memory the same outside them and the callee's stack, the callee-saved registers
and the mapped bytes kept, the direction flag clear. -/
theorem memset_leaf [Kraken.Labels] {env : Env} {k i S' : Nat} {st : MachineState}
    {R : MachineState → Prop} (hset : MemsetSpec S') (hpc : Stop.Ok env k st (.call "memset" i))
    {B : BitVec 64} {o len : Nat} (hrsp : rspOf st.data = B)
    (hdst : reg st.data .rdi = B + BitVec.ofNat 64 o) (hlen : (reg st.data .rdx).toNat = len)
    (hsi : (reg st.data .rsi).toNat = 0) (h8 : 8 ≤ o) (hBN : B.toNat + o + len < 2 ^ 64)
    (hS' : S' ≤ B.toNat) (hM : Mapped st.data.dmem (B - BitVec.ofNat 64 S') (S' + o + len))
    (hdf : st.data.df = false)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B + 8#64 →
      (∀ j < len, st'.data.dmem.get? (B + BitVec.ofNat 64 (o + j)) = some 0) →
      (∀ p, ¬ (B.toNat - S' ≤ p.toNat ∧ p.toNat < B.toNat) →
        ¬ (B.toNat + o ≤ p.toNat ∧ p.toNat < B.toNat + o + len) →
        st'.data.dmem.get? p = st.data.dmem.get? p) →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      Kept st.data.dmem st'.data.dmem → st'.data.df = false →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hBo : (B + BitVec.ofNat 64 o).toNat = B.toNat + o := addN (by omega)
  have hBS : (B - BitVec.ofNat 64 S').toNat = B.toNat - S' := KeccakGkr.toNat_sub_of_le hS'
  have hMB : ∀ x, x < o + len → (st.data.dmem.get? (B + BitVec.ofNat 64 x)).isSome := fun x hx ↦ by
    have := hM (S' + x) (by omega)
    rwa [show B - BitVec.ofNat 64 S' + BitVec.ofNat 64 (S' + x) = B + BitVec.ofNat 64 x by
      apply BitVec.eq_of_toNat_eq
      rw [addN (by omega), hBS, addN (by omega)]
      omega] at this
  have hPc : MemsetPre st.data ∧ StackOk st.data S' ∧ st.data.df = false := by
    refine ⟨⟨⟨Nat.zero_le _, by rw [hrsp]; omega, fun j hj ↦ ?_⟩, ?_, ?_, ?_⟩,
      ⟨by rw [hrsp]; omega, by rw [hrsp]; omega, by rw [hrsp]; exact fun j hj ↦ hM j (by omega)⟩, hdf⟩
    · rw [hrsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      exact hMB j (by omega)
    · rw [hdst, hlen]
      intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hMB _ (by omega)
    · rw [hdst, hlen]
      unfold NoWrap
      rw [hBo]
      omega
    · rw [hdst, hlen, hrsp]
      unfold Apart
      rw [hBo]
      omega
  refine call_leaf (env := env) hpc hset hPc
    fun st3 hpc3 hrsp3 ⟨⟨⟨d, ⟨_, hbytes, hso, hsaved⟩, hsc⟩, hkept3⟩, hdf3⟩ ↦ ?_
  rw [hdst, hlen, hsi] at hbytes
  rw [hdst, hlen] at hso
  have hscr : ∀ p, scratch st.data S' p ↔ B.toNat - S' ≤ p.toNat ∧ p.toNat < B.toNat := fun p ↦ by
    rw [KeccakGkr.scratch_iff (by rw [hrsp]; omega), hrsp]
  refine cont st3 hpc3 (by rw [hrsp3, hrsp]) (fun j hj ↦ ?_) (fun p h1 h2 ↦ ?_)
    (fun r hr ↦ hsaved.1 r hr) hkept3 hdf3
  · rw [hsc _ (by rw [hscr, addN (by omega)]; omega)]
    have := hbytes j (by rw [List.length_replicate]; exact hj)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, List.getElem_replicate] at this
    exact this
  · rw [hsc p (by rw [hscr]; exact h1)]
    exact hso p (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hBo]; omega), hBo]; exact h2)

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
