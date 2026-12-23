module

public import ProverAsm.Commit.X64.TwiddleExec
public import ProverAsm.Commit.X64.TwiddleSpec
public import Bridge.ProverAsm.Statement.Commit.X64
public import NativeRustcProverX64.Transcript.Proof.SampleInv

/-!
# `AdditiveNttF64::twiddle` below `2^24` (x86-64)

**`twiddle_fast`**: rustc's `twiddle(&self, layer, block)`, placed anywhere in the program, meets
`TwiddleSpec`'s contract for a block below `2^24`. Its blocks run by the symbolic executor
(`TwiddleExec.lean`) in one environment of the entry state (`envAt`): the frame of the three pushes
and the return address, the tables' buffer and count at `32(%rdi)` (`NttAt`), and row
`r = dim - layer - 1` of the byte tables (`rowAt`). `b0` and `b1` fall through (the block below
`2^24`, the row below the count); `b2` reads the row's three byte tables at the block's bytes, whose
XOR is `twiddleOf` (`twiddleOf_bytes`); `b3` pops and returns.
-/

namespace ProverAsm.Commit.X64.Twiddle

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Runtime
open LeanVM.Parameters LeanVM.Protocol.KeccakHash

public section

/-! ## The environment -/

/-- Row `dim - layer - 1` of the byte tables at `tb`. -/
@[expose] def rowAt (tb : BitVec 64) (dim layer : Nat) : BitVec 64 :=
  tb + BitVec.ofNat 64 (6144 * (dim - layer - 1))

/-- The frame, the tables' buffer and count, the row. -/
@[expose] def regions (m : MachineData) (tb : BitVec 64) (dim layer : Nat) : List (BitVec 64 × Nat) :=
  [(rspOf m - BitVec.ofNat 64 24, 32), (reg m .rdi + BitVec.ofNat 64 32, 16), (rowAt tb dim layer, 6144)]

/-- The blocks' environment: the entry state, the tables' words and the row read-only. -/
@[expose] def envAt (m : MachineData) (tb : BitVec 64) (dim layer : Nat) : Env :=
  { Env.ofMachine m (regions m tb dim layer) with roRegions := [1, 2] }

/-! ## Words in memory -/

theorem length_flatMap_toBytes : ∀ xs : List K, (xs.flatMap K.toBytes).length = 8 * xs.length
  | [] => rfl
  | x :: xs => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_toBytes xs, K.toBytes, length_wordBytes,
      List.length_cons]
    omega

theorem getElem?_flatMap_toBytes : ∀ (xs : List K) (i t : Nat), i < xs.length → t < 8 →
    (xs.flatMap K.toBytes)[8 * i + t]? = (wordBytes (xs.getD i 0).lane)[t]?
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | x :: xs, 0, t, _, ht => by
    rw [List.flatMap_cons, List.getElem?_append_left (by rw [K.toBytes, length_wordBytes]; omega)]
    simp [K.toBytes]
  | x :: xs, i + 1, t, h, ht => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [K.toBytes, length_wordBytes]; omega),
      K.toBytes, length_wordBytes, show 8 * (i + 1) + t - 8 = 8 * i + t by omega,
      getElem?_flatMap_toBytes xs i t (by simp at h; omega) ht]
    rfl

/-- **Word `i` of the `F64` words at `a`** is its lane's bytes. -/
theorem KsAt.word {d : DataMem} {a : BitVec 64} {xs : List K} (h : KsAt d a xs) {i : Nat}
    (hi : i < xs.length) : BytesAt d (a + BitVec.ofNat 64 (8 * i)) (wordBytes (xs.getD i 0).lane) := by
  intro t ht
  rw [length_wordBytes] at ht
  have hb := h.2 (8 * i + t) (by rw [length_flatMap_toBytes]; omega)
  have he := getElem?_flatMap_toBytes xs i t hi ht
  rw [List.getElem?_eq_getElem (by rw [length_flatMap_toBytes]; omega),
    List.getElem?_eq_getElem (by rw [length_wordBytes]; exact ht)] at he
  rw [addr_add, hb, he]

theorem UsizeAt.mapped {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) {i : Nat}
    (hi : i < 8) : (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  rw [h.2 i (by rw [length_wordBytes]; exact hi)]
  rfl

theorem UsizeAt.load {env : Env} {r off n : Nat}
    (h : UsizeAt env.mem0 (env.base r + BitVec.ofNat 64 off) n) : env.load r off 8 = BitVec.ofNat 64 n :=
  NativeRustcProverX64.Transcript.load_word h.2

/-! ## Symbolic values -/

section
variable [Kraken.Labels] (env : Env)

theorem hiSym_toNat : (hiSym.eval env).toNat = (env.regs .rdx).toNat / 256 % 256 := by
  simp [hiSym, Sym.eval, UnOp.apply, toNat_ext, toNat_low, Sym.bytesOf, Width.bits]
  omega

theorem loSym_toNat : (loSym.eval env).toNat = (env.regs .rdx).toNat % 256 := by
  simp [loSym, Sym.eval, UnOp.apply, toNat_ext, toNat_low, Width.bits]
  omega

theorem topSym_toNat : (topSym.eval env).toNat = (env.regs .rdx).toNat / 65536 := by
  simp [topSym, Sym.eval, BinOp.apply, shiftCount, toNat_low, Width.bits, shiftMask,
    Nat.shiftRight_eq_div_pow]

end

theorem mul8_toNat {x : BitVec 64} (hx : x.toNat < 256) : (x * 8#64).toNat = 8 * x.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The row's offset, `(t + 2t) << 11`, is `6144 t`. -/
theorem rowOff_toNat {x : BitVec 64} (hx : x.toNat < 64) :
    (BinOp.apply .shl .W64 (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 11)).toNat = 6144 * x.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 11) = 11 from rfl,
    BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-! ## The contract below `2^24` -/

theorem saved_ro [Kraken.Labels] {env : Env} {S₀ S : SState} {m₀ m : MachineData}
    (hm₀ : Match env S₀ m₀) (hm : Match env S m) (hwf : env.WFRo) (hd : m₀.dmem = env.mem0)
    (h : keeps S₀ S = true) : Saved m₀ m := by
  simp only [keeps, List.all_eq_true] at h
  refine ⟨fun r hr => ?_, hd ▸ hm.kept_ro hwf⟩
  have := h r (mem_allRegs r)
  simp only [hr, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    Option.isSome_iff_exists] at this
  obtain ⟨⟨v, hv⟩, hS⟩ := this
  exact Match.reg_eq hm₀ hm hv (hS.trans hv)

theorem exec_at_ro [Host] {env : Env} {ds : List Directive} {k : Nat} {S S' : SState} {x : Exit}
    {st : MachineState} {R : MachineState → Prop} (hk : ds.IsInfixAt Host.prog k)
    (hx : exec ds S = some (S', x)) (hwf : env.WFRo)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf k) (hm : Match env S st.data)
    (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  cases hpc
  exact exec_then_ro hk hx hwf hret hm cont

/-- **`twiddle` below `2^24` meets its contract.** -/
theorem twiddle_fast [Host] {k : Nat} (hp : Placed code k) {dim layer block : Nat}
    (h24 : block < 2 ^ 24) :
    Spec (Kraken.label! twiddleLabel) (TwiddlePre dim layer block) (TwiddlePost dim layer block) := by
  intro m hpre
  obtain ⟨hstk, _, ⟨ev, tb, hntt, hoff⟩, hdim, hrsi, hl, hrdx, hb⟩ := hpre
  obtain ⟨-, ⟨cap, -, hptr, hcnt, -⟩, htbK⟩ := hntt
  have hoffP := hoff _ List.mem_cons_self
  have hoffT := hoff (tb, tableBytes * dim) (by simp [nttRegions])
  simp only [OffStack, NoWrap, Apart, twiddleStack, nttBytes, tableBytes] at hoffP hoffT
  obtain ⟨hs24, hs8, hsmap⟩ := hstk
  have hs24 : 24 ≤ (rspOf m).toNat := hs24
  have hsmap : Mapped m.dmem (rspOf m - BitVec.ofNat 64 24) 32 := hsmap
  set p := reg m .rdi with hpdef
  set r := dim - layer - 1 with hrdef
  have hr : r < dim := by omega
  have hptr' : UsizeAt m.dmem (p + BitVec.ofNat 64 32) tb.toNat := by
    have e : p + BitVec.ofNat 64 32 = off (off p 24) 8 := by rw [off, off, addr_add]
    rw [e]; exact hptr
  have hcnt' : UsizeAt m.dmem (p + BitVec.ofNat 64 40) dim := by
    have e : p + BitVec.ofNat 64 40 = off (off p 24) 16 := by rw [off, off, addr_add]
    rw [e]; exact hcnt
  have hfr : (rspOf m - BitVec.ofNat 64 24).toNat = (rspOf m).toNat - 24 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hpw : p.toNat + 48 ≤ 2 ^ 64 := hoffP.1
  have hpa : p.toNat + 48 ≤ (rspOf m).toNat - 24 ∨ (rspOf m).toNat + 8 ≤ p.toNat := by
    have := hoffP.2; rw [hfr] at this; omega
  have htw : tb.toNat + 6144 * dim ≤ 2 ^ 64 := hoffT.1
  have hta : tb.toNat + 6144 * dim ≤ (rspOf m).toNat - 24 ∨ (rspOf m).toNat + 8 ≤ tb.toNat := by
    have := hoffT.2; rw [hfr] at this; omega
  have hp32 : (p + BitVec.ofNat 64 32).toNat = p.toNat + 32 := toNat_add_ofNat _ _ (by omega)
  have hrow : (rowAt tb dim layer).toNat = tb.toNat + 6144 * r :=
    toNat_add_ofNat _ _ (by omega)
  let env := envAt m tb dim layer
  -- The environment is well formed: the frame apart from the two read-only regions.
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hsmap, by show _ + 32 ≤ _; rw [hfr]; omega⟩,
      ⟨fun i hi => ?_, by show _ + 16 ≤ _; rw [hp32]; omega⟩,
      ⟨fun i hi => ?_, by show _ + 6144 ≤ _; rw [hrow]; omega⟩, trivial⟩ ?_
    · show (m.dmem.get? (p + BitVec.ofNat 64 32 + BitVec.ofNat 64 i)).isSome
      rw [addr_add]
      by_cases h8 : i < 8
      · have := UsizeAt.mapped hptr' h8; rwa [addr_add] at this
      · have := UsizeAt.mapped hcnt' (i := i - 8) (by omega)
        rwa [addr_add, show 40 + (i - 8) = 32 + i by omega] at this
    · show (m.dmem.get? (rowAt tb dim layer + BitVec.ofNat 64 i)).isSome
      have hlen : (nttTables dim).length = 768 * dim := by
        simp [nttTables, List.length_flatMap, length_nttTable]; omega
      rw [rowAt, addr_add, htbK.2 _ (by rw [length_flatMap_toBytes, hlen]; omega)]
      exact Option.isSome_some
    · intro a b x y n n' hro hne h1 h2
      rcases a with _ | _ | _ | a <;> simp [env, envAt, regions] at hro h1
      obtain ⟨rfl, rfl⟩ := h1
      rcases b with _ | _ | _ | b <;> simp [env, envAt, regions] at hne h2 <;>
        obtain ⟨rfl, rfl⟩ := h2 <;> unfold Apart
      · rw [hfr, hp32]; omega
      · rw [hfr, hrow]; omega
  -- The words the blocks read.
  have hl8 : env.load 1 8 8 = BitVec.ofNat 64 dim := by
    refine UsizeAt.load ?_
    show UsizeAt m.dmem (p + BitVec.ofNat 64 32 + BitVec.ofNat 64 8) dim
    rwa [addr_add]
  have hl0 : env.load 1 0 8 = tb := by
    have h0 : UsizeAt env.mem0 (env.base 1 + BitVec.ofNat 64 0) tb.toNat := by
      show UsizeAt m.dmem (p + BitVec.ofNat 64 32 + BitVec.ofNat 64 0) _
      rwa [addr_add]
    rw [UsizeAt.load h0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hword : ∀ j < 768, env.load 2 (8 * j) 8 = ((nttTable dim r).getD j 0).lane.toBitVec := by
    intro j hj
    rw [← nttTables_getD dim r j (by omega) hj]
    refine NativeRustcProverX64.Transcript.load_word ?_
    show BytesAt m.dmem (rowAt tb dim layer + BitVec.ofNat 64 (8 * j)) _
    rw [rowAt, addr_add, show 6144 * r + 8 * j = 8 * (768 * r + j) by ring]
    exact KsAt.word htbK (by rw [nttTables, List.length_flatMap]; simp [length_nttTable]; omega)
  have hrdx' : (env.regs .rdx).toNat = block := hrdx
  have ht : (tSym.eval env).toNat = r := by
    simp only [tSym, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hl8, BitVec.toNat_add,
      BitVec.toNat_not, BitVec.toNat_ofNat]
    show (dim % 2 ^ 64 + (2 ^ 64 - 1 - (reg m .rsi).toNat)) % 2 ^ 64 = r
    rw [hrsi]; omega
  have hrowSym : rowSym.eval env = env.base 2 + BitVec.ofInt 64 0 := by
    show _ = rowAt tb dim layer + BitVec.ofInt 64 0
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, rowAt]
    apply BitVec.eq_of_toNat_eq
    have hoff := rowOff_toNat (x := tSym.eval env) (by omega)
    simp only [rowSym, Sym.eval] at hoff ⊢
    rw [BinOp.apply, low_W64, low_W64, ext_W64, hl0, BitVec.toNat_add, BitVec.toNat_add, hoff, ht,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 6144 * r < 2 ^ 64 by omega)]
  -- The entry state.
  have hm0 : Match env entryS m :=
    match_ofMachine_ro (sregions := [32, 16, 6144])
      (known := [(.rsp, .ptr 0 24), (.rdi, .ptr 1 (-32))]) (labels := []) (bounds := [])
      (aliases := []) ⟨rfl, rfl, rfl, trivial⟩
      ⟨by show rspOf m = rspOf m - BitVec.ofNat 64 24 + BitVec.ofInt 64 24; bv_omega,
        by show p = p + BitVec.ofNat 64 32 + BitVec.ofInt 64 (-32); bv_omega, trivial⟩
      trivial trivial trivial
  have hlbl : Kraken.label! twiddleLabel = Host.addrOf (k + b0Offset) := hp.label entry_at
  have hb0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (by simp [b0])
  have hb1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (by simp [b1])
  have hb3 : b3.IsInfixAt Host.prog (k + b3Offset) := b3_in_code.trans hp.1 (by simp [b3])
  have h2 := b2_in_code
  rw [← List.take_append_drop 5 b2] at h2
  have hrowP : rowPart.IsInfixAt Host.prog (k + b2Offset) := h2.append.1.trans hp.1 (by decide)
  have hloadP : loadPart.IsInfixAt Host.prog (k + (b2Offset + 5)) :=
    h2.append.2.trans hp.1 (by decide)
  have hlen5 : rowPart.length = 5 := by decide
  have hlenL : b2Offset + 5 + loadPart.length = b3Offset := by
    rw [← b2_next]; simp [loadPart, List.length_drop]; decide
  rw [hlbl]
  -- `b0`: the block is below `2^24`.
  refine exec_then_ro hb0 p0.run hwf (fun _ h => by rw [p0_exit] at h; cases h) hm0
    fun st0 hm0' hpc0 => ?_
  rw [p0_exit] at hpc0
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hpc0
  have hpc0 : st0.pc = Host.addrOf (k + b1Offset) := by
    have hrdx2 : (m.regs.get64 .rdx).toNat = block := hrdx
    rw [hpc0, Nat.add_assoc, b0_next]
    simp [BitVec.ult, env, envAt]
    omega
  -- `b1`: the row is below the count.
  refine exec_at_ro hb1 p1.run hwf (fun _ h => by rw [p1_exit] at h; cases h) hpc0
    (by rw [after_b0]; exact hm0') fun st1 hm1 hpc1 => ?_
  rw [p1_exit] at hpc1
  have hpc1 : st1.pc = Host.addrOf (k + b2Offset) := by
    simp only [PcOk, SBool.eval, CmpOp.apply, low_W64] at hpc1
    rw [hpc1, Nat.add_assoc, b1_next]
    simp [BitVec.ult, ht, Sym.eval, hl8]
    omega
  -- `b2`'s first part: the row's address and the block's bytes.
  refine exec_at_ro hrowP p2.run hwf (fun _ h => by rw [p2_exit] at h; cases h) hpc1
    (by rw [after_b1]; exact hm1) fun st2 hm2 hpc2 => ?_
  rw [p2_exit, hlen5] at hpc2
  have hm2' : Match env loadS st2.data := by
    rw [loadS, rowS_eq]
    refine ((((hm2.withAlias hrowSym).withBound (B := 256) ?_).withBound (B := 256) ?_).withBound
      (B := 256) ?_)
    · rw [hiSym_toNat]; omega
    · rw [loSym_toNat]; omega
    · rw [topSym_toNat, hrdx']; omega
  -- `b2`'s second part: the three loads.
  refine exec_at_ro hloadP p3.run hwf (fun _ h => by rw [p3_exit] at h; cases h)
    (by rw [hpc2, Nat.add_assoc]) hm2' fun st3 hm3 hpc3 => ?_
  rw [p3_exit] at hpc3
  have hpc3 : st3.pc = Host.addrOf (k + b3Offset) := by
    simp only [PcOk] at hpc3; rw [hpc3, Nat.add_assoc, hlenL]
  -- `b3`: pop and return.
  refine exec_at_ro hb3 p4.run hwf (fun _ h => by rw [p4_exit] at h; cases h) hpc3
    (by rw [after_load]; exact hm3) fun st4 hm4 hpc4 => ?_
  rw [p4_exit] at hpc4
  simp only [PcOk] at hpc4
  have hbase0 : env.base 0 = rspOf m - BitVec.ofNat 64 24 := rfl
  refine Eventually.done _ ⟨?_, ?_, ?_, ?_, ?_, hm4.df.trans hm0.df.symm⟩
  · -- The return address.
    rw [hpc4]
    have hra : ∀ i, rspOf m - BitVec.ofNat 64 24 + BitVec.ofNat 64 (24 + i) =
        rspOf m + BitVec.ofNat 64 i := fun i => by rw [← addr_add]; bv_omega
    refine NativeRustcProverX64.Transcript.Sample.load_retOf (r := 0) (off := 24) (fun i => ?_)
      (fun _ _ => rfl) fun i hi => ?_
    · rw [hbase0, hra]
    · have := hsmap (24 + i) (by omega)
      rwa [hra] at this
  · show st4.data.regs.get64 .rsp = _
    rw [hm4.regs .rsp _ p4_rsp]
    show rspOf m - BitVec.ofNat 64 24 + BitVec.ofInt 64 32 = _
    bv_omega
  · -- RAX: the three byte tables' words.
    rw [show reg st4.data .rax = _ from hm4.regs .rax _ p4_rax]
    have hhi := hiSym_toNat env
    have hlo := loSym_toNat env
    have htop := topSym_toNat env
    rw [hrdx'] at hhi hlo htop
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [mul8_toNat (by omega), mul8_toNat (by omega), mul8_toNat (by omega), hhi, hlo, htop,
      show 2048 + 8 * (block / 256 % 256) = 8 * (256 + (block >>> 8) % 256) by
        rw [Nat.shiftRight_eq_div_pow]; omega,
      show 0 + 8 * (block % 256) = 8 * (block % 256) by omega,
      show 4096 + 8 * (block / 65536) = 8 * (512 + (block >>> 16) % 256) by
        rw [Nat.shiftRight_eq_div_pow]; omega,
      hword _ (by omega), hword _ (by omega), hword _ (by rw [Nat.shiftRight_eq_div_pow]; omega),
      twiddleOf_bytes dim layer block hdim hl hb h24]
    show _ = (_ ^^^ _ ^^^ _ : UInt64).toBitVec
    rw [UInt64.toBitVec_xor, UInt64.toBitVec_xor, BitVec.xor_comm (_ : BitVec 64)
      ((nttTable dim r).getD (block % 256) 0).lane.toBitVec]
  · -- Memory: only the pushes.
    intro a ha
    refine hm4.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb', h1, h2⟩ => ha ?_
    have := List.all_eq_true.mp p4_mem w hw
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    obtain ⟨hr0, hle⟩ := this
    rw [hr0] at hb'
    simp only [env, envAt, regions, Env.ofMachine_regions] at hb'
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb' |> Prod.mk.inj
    show InRange (rspOf m - BitVec.ofNat 64 24) 24 a
    rw [inRange_iff (by show _ + 24 ≤ _; rw [hfr]; omega)]
    rw [hfr] at h1 h2 ⊢
    omega
  · exact saved_ro hm0 hm4 hwf rfl p4_keeps

end

end ProverAsm.Commit.X64.Twiddle
