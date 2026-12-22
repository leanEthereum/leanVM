module

public import NativeRustcVmX64.Sumcheck.Leaf.Base
public import Mathlib.Tactic.LinearCombination

/-!
# `keccak256_words::<query_openings's closure>` on x86-64: a word into a lane

Leaf `k`'s row in the proof's bytes (`start`, `stop`; its words `Geo.rowW`), the word the function
hashes as the code reads it (`wv_zero`, `wv_row`). The whole blocks' loop keeps its counts in the
frame's slots (`Sl`). A turn of the whole blocks' lane loop (`LA`, `stepA`: `b22`, `b20` or `b23`
and `b24`, then `b21`) and of the last block's (`LB`, `stepB`: `b35`, `b33` or `b36` and `b37`,
then `b34`) XORs word `i` into lane `c`.
-/

namespace NativeRustcVmX64.Sumcheck.Leaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model LeanVM.Semantics
open NativeRustcVm.Keccak (wordBlocks)
open NativeRustcVmX64.Sumcheck.RowsLeaf (leafWord_zero leafWord_row rowEnd_le ult_ofNat
  beq_ofNat add_ofNat)
open NativeRustcVmX64.Sumcheck.InsD (add64 mul64 keep_reg)

@[expose] public section

/-- Position `k`. -/
abbrev kk (m0 : MachineData) : Nat := (reg m0 .r8).toNat

/-- The row's first byte. -/
abbrev start (rows : RowsW) (k : Nat) : Nat := rows.bytes.length - (k + 1) * (8 * rows.row)

/-- The row's end. -/
abbrev stop (rows : RowsW) (k : Nat) : Nat := rows.bytes.length - k * (8 * rows.row)

/-- The whole blocks. -/
abbrev nbk (rows : RowsW) : Nat := 8 * wid rows / 136

variable [Labels]

/-- **The slots** of the whole blocks' path. -/
structure Sl (rows : RowsW) (m0 : MachineData) (P : BitVec 64) (d : Mem 64) : Prop where
  nb : NativeRustcVm.WordAt d (off (fb m0) 16) (nbk rows).toUInt64
  p : NativeRustcVm.WordAt d (off (fb m0) 24) (UInt64.ofBitVec P)
  stp : NativeRustcVm.WordAt d (off (fb m0) 32) (stop rows (kk m0)).toUInt64
  sta : NativeRustcVm.WordAt d (off (fb m0) 40) (start rows (kk m0)).toUInt64
  kr : NativeRustcVm.WordAt d (off (fb m0) 48) (kk m0 * (8 * rows.row)).toUInt64
  bl : NativeRustcVm.WordAt d (off (fb m0) 56) rows.bytes.length.toUInt64
  r8 : NativeRustcVm.WordAt d (off (fb m0) 64) (8 * rows.row).toUInt64
  len : NativeRustcVm.WordAt d (off (fb m0) 72) (8 * wid rows).toUInt64
  out : NativeRustcVm.WordAt d (off (fb m0) 80) (UInt64.ofBitVec (reg m0 .rdi))
  ovf : d.get? (off (fb m0) 15) = some 0

/-- **A turn of the whole blocks' lane loop**, block `b`, lane `c`. -/
structure LA (rows : RowsW) (m0 : MachineData) (P : BitVec 64) (b c : Nat) (d : MachineData) :
    Prop where
  cm : Cm m0 8 d
  sl : Sl rows m0 P d.dmem
  ln : LanesAt d.dmem (fb m0)
    (pre (wordBlocks (wv rows (kk m0)) b) (wv rows (kk m0)) (17 * b) c)
  rcx : reg d .rcx = BitVec.ofNat 64 c
  r14 : reg d .r14 = BitVec.ofNat 64 (17 * b)
  r13 : reg d .r13 = BitVec.ofNat 64 (136 * b) - BitVec.ofNat 64 (8 * rows.zeros)
  rax : reg d .rax = BitVec.ofNat 64 (136 * b + 8 * c) - BitVec.ofNat 64 (8 * rows.zeros)
  rbp : reg d .rbp = P + BitVec.ofNat 64 (start rows (kk m0)) -
    BitVec.ofNat 64 (8 * rows.zeros) + BitVec.ofNat 64 (136 * b)
  r15 : reg d .r15 = BitVec.ofNat 64 (wid rows)
  rbx : reg d .rbx = BitVec.ofNat 64 rows.zeros
  r8 : reg d .r8 = BitVec.ofNat 64 (8 * rows.row)
  r12 : reg d .r12 = BitVec.ofNat 64 b
  hb : b < nbk rows
  hc : c ≤ 17

/-- **A turn of the last block's lane loop**, lane `c`. -/
structure LB (rows : RowsW) (m0 : MachineData) (P : BitVec 64) (c : Nat) (d : MachineData) :
    Prop where
  cm : Cm m0 8 d
  ln : LanesAt d.dmem (fb m0)
    (pre (wordBlocks (wv rows (kk m0)) (nbk rows)) (wv rows (kk m0)) (17 * nbk rows) c)
  rax : reg d .rax = BitVec.ofNat 64 (17 * nbk rows)
  rdx : reg d .rdx = BitVec.ofNat 64 c
  rcx : reg d .rcx = BitVec.ofNat 64 (136 * nbk rows + 8 * c) - BitVec.ofNat 64 (8 * rows.zeros)
  r9 : reg d .r9 = P + BitVec.ofNat 64 (start rows (kk m0))
  r8 : reg d .r8 = BitVec.ofNat 64 (8 * rows.row)
  r15 : reg d .r15 = BitVec.ofNat 64 (wid rows)
  rbx : reg d .rbx = BitVec.ofNat 64 rows.zeros
  r12 : reg d .r12 = reg m0 .rdi
  r14 : reg d .r14 = BitVec.ofNat 64 (8 * wid rows)
  hc : c ≤ 17

end

public section

variable [Labels] {a : NativeRustcVm.Region} {rows : RowsW} {m0 : MachineData} {P : BitVec 64}

/-! ## The row -/

theorem Geo.rowEnd (g : Geo a rows m0 P) : (kk m0 + 1) * (8 * rows.row) ≤ rows.bytes.length :=
  rowEnd_le g.hk g.hlen

theorem Geo.len_le (g : Geo a rows m0 P) : rows.bytes.length ≤ 115712 := by
  rw [g.hlen]
  have : rows.row ≤ 64 := by have := g.hW; simp only [wid] at this; omega
  calc 8 * rows.row * rows.positions.size ≤ 8 * 64 * 226 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 this) g.hsz
    _ = 115712 := rfl

omit [Labels] in
/-- **The word the code reads**: zero below the zeros or past the width. -/
theorem wv_zero {k i : Nat} (h : i < rows.zeros ∨ wid rows ≤ i) : wv rows k i = 0 := by
  rcases h with h | h
  · unfold wv; split
    · exact leafWord_zero h
    · rfl
  · simp [wv, show ¬ i < wid rows by omega]

/-- **The word the code reads**: the row's word `i - zeros`. -/
theorem wv_row (g : Geo a rows m0 P) {i : Nat} (h1 : rows.zeros ≤ i) (h2 : i < wid rows) :
    wv rows (kk m0) i = wordAt rows.bytes (start rows (kk m0) + 8 * (i - rows.zeros)) := by
  simp only [wv, h2, ↓reduceIte]
  exact leafWord_row g.hk g.hlen h1 h2

/-- **The row's word `j`**: mapped, not wrapping, apart from the stack, the proof's bytes' word. -/
theorem Geo.rowW (g : Geo a rows m0 P) {d : MachineData} {o : Nat} (hc : Cm m0 o d) {j : Nat}
    (hj : j < rows.row) :
    NativeRustcVm.Mapped d.dmem (off P (start rows (kk m0) + 8 * j)) 8 ∧
      NativeRustcVm.NoWrap (off P (start rows (kk m0) + 8 * j)) 8 ∧
      NativeRustcVm.Apart (off P (start rows (kk m0) + 8 * j)) 8 (stackBelow m0 816) 824 ∧
      NativeRustcVm.WordAt d.dmem (off P (start rows (kk m0) + 8 * j))
        (wordAt rows.bytes (start rows (kk m0) + 8 * j)) := by
  have hkk := g.rowEnd
  rw [Nat.add_mul] at hkk
  have hL : 0 < rows.bytes.length := by omega
  obtain ⟨hA1, hA2⟩ := g.hIn hL
  have hnwA : a.addr.toNat + a.size ≤ 2 ^ 64 := g.nwA
  have hle : start rows (kk m0) + 8 * j + 8 ≤ rows.bytes.length := by
    simp only [start, Nat.add_mul] at *; omega
  have hx : (off P (start rows (kk m0) + 8 * j)).toNat = P.toNat + (start rows (kk m0) + 8 * j) :=
    toNat_off (by omega)
  have hnw : NativeRustcVm.NoWrap (off P (start rows (kk m0) + 8 * j)) 8 := by
    unfold NativeRustcVm.NoWrap; omega
  have hap : NativeRustcVm.Apart (off P (start rows (kk m0) + 8 * j)) 8 (stackBelow m0 816) 824 := by
    have := g.apA
    unfold NativeRustcVm.Apart at this ⊢; omega
  have hw := g.keepB hc hnw hap (by rw [length_wordBytes]) (wordAt_of_bytesAt g.hB hle)
  exact ⟨NativeRustcVmX64.Sumcheck.RowsLeaf.mapped_of_word hw, hnw, hap, hw⟩

/-! ## Arithmetic -/

omit [Labels] in
theorem sub8 {x z : Nat} (h : z ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 z = BitVec.ofNat 64 (x - z) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

omit [Labels] in
theorem add_lit (x : BitVec 64) (n : Nat) :
    BinOp.apply .add .W64 x (BitVec.ofNat 64 n) = x + BitVec.ofNat 64 n := add64 _ _

omit [Labels] in
/-- The row's word address, as `b24` computes it. -/
theorem rowAddrA (P : BitVec 64) (s z b c : Nat) (h : z ≤ 17 * b + c) :
    P + BitVec.ofNat 64 s - BitVec.ofNat 64 (8 * z) + BitVec.ofNat 64 (136 * b) +
      BitVec.ofNat 64 c * BitVec.ofNat 64 8 = off P (s + 8 * (17 * b + c - z)) := by
  obtain ⟨e, he⟩ : ∃ e, 17 * b + c = z + e := ⟨17 * b + c - z, by omega⟩
  rw [he, show z + e - z = e by omega]
  have h' : (17 : BitVec 64) * BitVec.ofNat 64 b + BitVec.ofNat 64 c =
      BitVec.ofNat 64 z + BitVec.ofNat 64 e := by
    have := congrArg (BitVec.ofNat 64) he
    simp only [BitVec.ofNat_add, BitVec.ofNat_mul] at this
    exact this
  simp only [off, BitVec.ofNat_add, BitVec.ofNat_mul, show (8#64 : BitVec 64) = 8 from rfl, show (136#64 : BitVec 64) = 136 from rfl]
  linear_combination (8 : BitVec 64) * h'

omit [Labels] in
/-- The row's word address, as `b37` computes it. -/
theorem rowAddrB (P : BitVec 64) (s z n c : Nat) (h : z ≤ 17 * n + c) :
    P + BitVec.ofNat 64 s + (BitVec.ofNat 64 (136 * n + 8 * c) - BitVec.ofNat 64 (8 * z)) =
      off P (s + 8 * (17 * n + c - z)) := by
  obtain ⟨e, he⟩ : ∃ e, 17 * n + c = z + e := ⟨17 * n + c - z, by omega⟩
  rw [he, show z + e - z = e by omega]
  have h' : (17 : BitVec 64) * BitVec.ofNat 64 n + BitVec.ofNat 64 c =
      BitVec.ofNat 64 z + BitVec.ofNat 64 e := by
    have := congrArg (BitVec.ofNat 64) he
    simp only [BitVec.ofNat_add, BitVec.ofNat_mul] at this
    exact this
  simp only [off, BitVec.ofNat_add, BitVec.ofNat_mul, show (8#64 : BitVec 64) = 8 from rfl, show (136#64 : BitVec 64) = 136 from rfl]
  linear_combination (8 : BitVec 64) * h'

omit [Labels] in
/-- `8 (i - zeros)`, as the loops keep it. -/
theorem off8 {n c z : Nat} (h : z ≤ 17 * n + c) (hn : 136 * n + 8 * c < 2 ^ 64) :
    BitVec.ofNat 64 (136 * n + 8 * c) - BitVec.ofNat 64 (8 * z) =
      BitVec.ofNat 64 (8 * (17 * n + c - z)) := by
  rw [sub8 (by omega) hn]; congr 1; omega

omit [Labels] in
theorem step8 (n c z : Nat) :
    BitVec.ofNat 64 8 + (BitVec.ofNat 64 (136 * n + 8 * c) - BitVec.ofNat 64 (8 * z)) =
      BitVec.ofNat 64 (136 * n + 8 * (c + 1)) - BitVec.ofNat 64 (8 * z) := by
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul, Nat.mul_add, show (8#64 : BitVec 64) = 8 from rfl, show (136#64 : BitVec 64) = 136 from rfl]
  ring

/-! ## Slots -/

omit [Labels] in
/-- **The slots kept** where their bytes are. -/
theorem Sl.keep {d d' : Mem 64} (h : Sl rows m0 P d)
    (hk : ∀ j, 15 ≤ j → j < 88 → d'.get? (off (fb m0) j) = d.get? (off (fb m0) j)) :
    Sl rows m0 P d' := by
  have w : ∀ {o : Nat} {x : UInt64}, 15 ≤ o → o + 8 ≤ 88 →
      NativeRustcVm.WordAt d (off (fb m0) o) x → NativeRustcVm.WordAt d' (off (fb m0) o) x :=
    fun h1 h2 hw ↦ word_keep (fun j hj1 hj2 ↦ hk j (by omega) (by omega)) hw
  exact ⟨w (by omega) (by omega) h.nb, w (by omega) (by omega) h.p, w (by omega) (by omega) h.stp,
    w (by omega) (by omega) h.sta, w (by omega) (by omega) h.kr, w (by omega) (by omega) h.bl,
    w (by omega) (by omega) h.r8, w (by omega) (by omega) h.len, w (by omega) (by omega) h.out,
    by rw [hk 15 (by omega) (by omega)]; exact h.ovf⟩

/-! ## Blocks in the body -/

omit [Labels] in
theorem bodyS_some : ∀ r ∈ allRegs, (bodyS.reg r).isSome := by native_decide

/-- The frame's environment, in the body. -/
theorem Cm.wf0 (g : Geo a rows m0 P) {o : Nat} {d : MachineData} (hc : Cm m0 o d)
    (vars : Nat → BitVec 64 := fun _ ↦ 0) (ret : BitVec 64 := 0) :
    (frameEnv m0 d 336 [] vars ret).WF :=
  frame_wf ⟨Mapped.keeps (frame_mapped g.stk (by native_decide)) hc.fr.kept, g.fnw⟩ (by simp)
    (List.pairwise_singleton _ _)

theorem Cm.match0 {d : MachineData} (hc : Cm m0 8 d) (vars : Nat → BitVec 64 := fun _ ↦ 0)
    (ret : BitVec 64 := 0) :
    Match (frameEnv m0 d 336 [] vars ret) bodyS d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hc.fr.rsp_eval, trivial⟩ trivial trivial trivial

/-- **A block of registers only**, in the body. -/
theorem blkB (g : Geo a rows m0 P) {d d' : MachineData} {S : SState} {rs : List Reg64}
    {vars : Nat → BitVec 64} {ret : BitVec 64} (hc : Cm m0 8 d)
    (hm : Match (frameEnv m0 d 336 [] vars ret) S d') (hok : RegsOk bodyS S rs) :
    Cm m0 8 d' ∧ d'.dmem = d.dmem ∧ ∀ r, rs.contains r = false → reg d' r = reg d r := by
  have hwf := hc.wf0 g vars ret
  have hd : d'.dmem = d.dmem := hm.dmem_eq hwf hok.2.1
  refine ⟨⟨Frame.of_block hc.fr hwf hm hok.1 slots_le, ?_⟩, hd,
    keepR (hc.match0 vars ret) hm hok.2.2 bodyS_some⟩
  rw [show d'.dmem = d.dmem from hd]; exact hc.so

omit [Labels] in
/-- A conditional exit's target, its condition evaluated. -/
theorem pcc [Labels] {env : Env} {cnd : SBool} {l : Label} {next : Int64} {st : MachineState}
    (h : PcOk env (.cond cnd l) next st) {b : Bool} (hb : cnd.eval env = b) :
    st.pc = if b then Labels.label l else next := by
  simp only [PcOk] at h
  rw [h, hb]

omit [Labels] in
theorem laneS_some (x : Sym) : ∀ r ∈ allRegs, ((laneS x).reg r).isSome := by
  intro r hr; cases r <;> rfl

omit [Labels] in
theorem wordS_some (x : Sym) : ∀ r ∈ allRegs, ((wordS x).reg r).isSome := by
  intro r hr; cases r <;> rfl

/-! ## A lane written -/

/-- **A lane block** (`b21`, `b34`): lane `c` XORed with a register; the frame, the other lanes
and the slots kept. -/
theorem lane_blk (g : Geo a rows m0 P) {d d' : MachineData} {c : Nat} (hc : c < 25)
    (hcm : Cm m0 8 d) {S : SState} {v : Reg64}
    (hm : Match (Env.ofMachine d [(off (fb m0) (88 + 8 * c), 8)]) S d')
    (hmem : S.mem = [⟨0, 0, 8, .bin .xor .W64 (.load 0 0 8) (.reg v)⟩])
    (hrsp : reg d' .rsp = reg d .rsp) (hcs : ∀ r, calleeSaved r = true → reg d' r = reg d r)
    {f : Nat → UInt64} (hl : LanesAt d.dmem (fb m0) f) :
    Cm m0 8 d' ∧
      LanesAt d'.dmem (fb m0) (fun i ↦ if i = c then f c ^^^ UInt64.ofBitVec (reg d v) else f i) ∧
      ∀ j, j < 88 → d'.dmem.get? (off (fb m0) j) = d.dmem.get? (off (fb m0) j) := by
  have hnw := g.fnw
  have hx : NativeRustcVm.NoWrap (off (fb m0) (88 + 8 * c)) 8 := by
    have := g.off_toNat (j := 88 + 8 * c) (by omega)
    unfold NativeRustcVm.NoWrap at hnw ⊢; omega
  have hmx : NativeRustcVm.Mapped d.dmem (off (fb m0) (88 + 8 * c)) 8 :=
    mapped_off (Mapped.keeps (frame_mapped g.stk (by native_decide)) hcm.fr.kept) (by omega)
  have hwf : (Env.ofMachine d [(off (fb m0) (88 + 8 * c), 8)]).WF :=
    Env.wf_of ⟨⟨hmx, hx⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hso : NativeRustcVm.SameOutside d.dmem d'.dmem
      (NativeRustcVm.InRange (off (fb m0) (88 + 8 * c)) 8) :=
    sameOutside_region hwf hm (r := 0) rfl (by rw [hmem]; simp)
  have hw := wordAt_write hm (r := 0) (o := 0) rfl (by omega)
    (v := .bin .xor .W64 (.load 0 0 8) (.reg v)) (by
      rw [hmem]; intro i hi; simp [findWrite, hi])
  rw [off_zero] at hw
  have hlc : (Env.ofMachine d [(off (fb m0) (88 + 8 * c), 8)]).load 0 0 8 = (f c).toBitVec :=
    load_ofMachine rfl (by rw [off_zero]; exact hl c hc)
  refine ⟨⟨frame_of_write hcm.fr (hrsp) hcs (hm.kept hwf) hso
      fun j h1 h2 ↦ lane_notTop hc h1 h2, fun q hq ↦ ?_⟩,
    lanes_set hc hso ?_ hl, fun j hj ↦ hso _ ?_⟩
  · rw [hso q fun h ↦ hq (stk_lanes g (lane_in hc hnw h))]
    exact hcm.so q hq
  · convert hw using 2
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hlc]
    rfl
  · rw [inRange_off_iff (by omega) (by omega)]
    omega

end

/-! ## The whole blocks' lane loop -/

public section

variable {a : NativeRustcVm.Region} {rows : RowsW} {m0 : MachineData} {P : BitVec 64}
variable [Host] {c0 : Nat}

theorem next_pc {st : MachineState} {x l y : Nat} (h : x + l = y)
    (hpc : st.pc = Host.addrOf (c0 + x + l)) : st.pc = Host.addrOf (c0 + y) := by
  rw [hpc, Nat.add_assoc, h]

/-- **`b21`**: word `i` (RDX) into lane `c`; the next lane, or the permutation. -/
theorem at21 (hp : Placed code c0) (g : Geo a rows m0 P) {st : MachineState} {b c : Nat}
    (hpc : st.pc = Host.addrOf (c0 + b21Offset)) (h : LA rows m0 P b c st.data) (hc : c < 17)
    (hrdx : reg st.data .rdx = (wv rows (kk m0) (17 * b + c)).toBitVec) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Host.addrOf (c0 + if c + 1 = 17 then b16Offset else b22Offset) ∧
        LA rows m0 P b (c + 1) st'.data) st := by
  have hnw := g.fnw
  have hmx : NativeRustcVm.Mapped st.data.dmem (off (fb m0) (88 + 8 * c)) 8 :=
    mapped_off (Mapped.keeps (frame_mapped g.stk (by native_decide)) h.cm.fr.kept) (by omega)
  have hx : NativeRustcVm.NoWrap (off (fb m0) (88 + 8 * c)) 8 := by
    have := g.off_toNat (j := 88 + 8 * c) (by omega)
    unfold NativeRustcVm.NoWrap at hnw ⊢; omega
  have hwf : (Env.ofMachine st.data [(off (fb m0) (88 + 8 * c), 8)]).WF :=
    Env.wf_of ⟨⟨hmx, hx⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (Env.ofMachine st.data [(off (fb m0) (88 + 8 * c), 8)]) (laneS l21) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (reg st.data .rsp)
        (BinOp.apply .mul .W64 (reg st.data .rcx) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 80) =
        off (fb m0) (88 + 8 * c) + BitVec.ofInt 64 0
      rw [show reg st.data .rsp = off (fb m0) 8 from h.cm.fr.sp, h.rcx, add64, add64, mul64]
      simp only [off, BitVec.ofNat_add, BitVec.ofNat_mul,
        show BitVec.ofInt 64 0 = 0 from rfl, show (8#64 : BitVec 64) = 8 from rfl,
        show (80#64 : BitVec 64) = 80 from rfl, show (88#64 : BitVec 64) = 88 from rfl]
      ring, trivial⟩
  refine exec_at (infix_of b21_in_code (by simp [b21]) hp) exit_b21 hwf nofun hpc hm
    fun st' hm' hpc' => ?_
  obtain ⟨hk, hrax, hrcx, hmem⟩ := ok_b21
  have hr := keepR hm hm' hk (laneS_some _)
  obtain ⟨hcm', hln, hlow⟩ := lane_blk g (by omega) h.cm hm' hmem (hr .rsp rfl)
    (cs_keep hr (cs_of (by native_decide))) h.ln
  have hrcx' : reg st'.data .rcx = BitVec.ofNat 64 (c + 1) := by
    rw [show reg st'.data .rcx = _ from hm'.regs .rcx _ hrcx]
    show BinOp.apply .add .W64 (reg st.data .rcx) (BitVec.ofNat 64 1) = _
    rw [h.rcx, add_ofNat]
  have hcnd := pcc hpc' (b := decide (c + 1 = 17)) (by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (reg st.data .rcx) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 17) = _
    rw [h.rcx, add_ofNat, beq_ofNat (by omega) (by omega)])
  refine .done _ ⟨?_, ⟨hcm', h.sl.keep fun j _ hj ↦ hlow j hj, ?_, hrcx',
    (hr .r14 rfl).trans h.r14, (hr .r13 rfl).trans h.r13, ?_, (hr .rbp rfl).trans h.rbp,
    (hr .r15 rfl).trans h.r15, (hr .rbx rfl).trans h.rbx, (hr .r8 rfl).trans h.r8,
    (hr .r12 rfl).trans h.r12, h.hb, by omega⟩⟩
  · by_cases he : c + 1 = 17
    · simp only [he, decide_true, ↓reduceIte] at hcnd ⊢
      exact hcnd.trans (hp.label label_11_at)
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte] at hcnd ⊢
      exact next_pc b21_next hcnd
  · rw [← pre_succ]
    convert hln using 2
    rw [hrdx, UInt64.ofBitVec_toBitVec]
  · rw [show reg st'.data .rax = _ from hm'.regs .rax _ hrax]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .rax) = _
    rw [h.rax, add64, step8]

/-- **A turn of the whole blocks' lane loop** from `b22`. -/
theorem stepA (hp : Placed code c0) (g : Geo a rows m0 P) {st : MachineState} {b c : Nat}
    (hpc : st.pc = Host.addrOf (c0 + b22Offset)) (h : LA rows m0 P b c st.data) (hc : c < 17) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Host.addrOf (c0 + if c + 1 = 17 then b16Offset else b22Offset) ∧
        LA rows m0 P b (c + 1) st'.data) st := by
  have hW : rows.zeros + rows.row ≤ 64 := g.hW
  have hwd : wid rows = rows.zeros + rows.row := rfl
  have hnbk : nbk rows = 8 * wid rows / 136 := rfl
  have hb := h.hb
  have hnb : nbk rows ≤ 3 := by omega
  refine exec_at (infix_of b22_in_code (by simp [b22]) hp) exit_b22 (h.cm.wf0 g) nofun hpc
    h.cm.match0 fun st1 hm1 hpc1 => ?_
  obtain ⟨hc1, hd1, hr1⟩ := blkB g h.cm hm1 ok_b22
  have hcnd := pcc hpc1 (b := decide (17 * b + c < rows.zeros ∨ wid rows ≤ 17 * b + c))
    (zeroC_eval (by omega) (by omega) (by omega) (by
      show BinOp.apply .add .W64 (reg st.data .r14) (reg st.data .rcx) = _
      rw [h.r14, h.rcx, add_ofNat]) h.rbx h.r15)
  have hLA : ∀ {d : MachineData}, Cm m0 8 d → d.dmem = st.data.dmem →
      (∀ r ∈ [Reg64.rcx, .r14, .r13, .rax, .rbp, .r15, .rbx, .r8, .r12], reg d r = reg st.data r) →
      LA rows m0 P b c d := fun hc hd hr ↦
    ⟨hc, by rw [hd]; exact h.sl, by rw [hd]; exact h.ln, (hr .rcx (by simp)).trans h.rcx,
      (hr .r14 (by simp)).trans h.r14, (hr .r13 (by simp)).trans h.r13,
      (hr .rax (by simp)).trans h.rax, (hr .rbp (by simp)).trans h.rbp,
      (hr .r15 (by simp)).trans h.r15, (hr .rbx (by simp)).trans h.rbx,
      (hr .r8 (by simp)).trans h.r8, (hr .r12 (by simp)).trans h.r12, h.hb, h.hc⟩
  by_cases hz : 17 * b + c < rows.zeros ∨ wid rows ≤ 17 * b + c
  · simp only [hz, decide_true, ↓reduceIte] at hcnd
    refine exec_at (infix_of b20_in_code (by simp [b20]) hp) exit_b20 (hc1.wf0 g) nofun
      (hcnd.trans (hp.label label_13_at)) hc1.match0 fun st2 hm2 hpc2 => ?_
    obtain ⟨hok2, hrdx2⟩ := ok_b20
    obtain ⟨hc2, hd2, hr2⟩ := blkB g hc1 hm2 hok2
    refine at21 hp g (next_pc b20_next hpc2) (hLA hc2 (hd2.trans hd1) fun r hr ↦
      (hr2 r (by revert r hr; native_decide)).trans (hr1 r (by revert r hr; native_decide))) hc ?_
    rw [show reg st2.data .rdx = _ from hm2.regs .rdx _ hrdx2, wv_zero hz]
    rfl
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hcnd
    have hz1 : rows.zeros ≤ 17 * b + c := by omega
    have hz2 : 17 * b + c < wid rows := by omega
    have hr' : ∀ r ∈ [Reg64.rcx, .r14, .r13, .rax, .rbp, .r15, .rbx, .r8, .r12],
        reg st1.data r = reg st.data r := fun r hr ↦ hr1 r (by revert r hr; native_decide)
    have hL1 := hLA hc1 hd1 hr'
    -- `b23`: the word within the row.
    refine exec_at (infix_of b23_in_code (by simp [b23]) hp) exit_b23 (hc1.wf0 g) nofun
      (next_pc b22_next hcnd) hc1.match0 fun st2 hm2 hpc2 => ?_
    obtain ⟨hc2, hd2, hr2⟩ := blkB g hc1 hm2 ok_b23
    have hcnd2 := pcc hpc2 (b := false) (by
      rw [leC_eval (env := frameEnv m0 st1.data 336 []) (x := .reg .r8) (y := .reg .rax)
        (n := 8 * rows.row) (n' := 8 * (17 * b + c - rows.zeros)) (by omega) (by omega)
        hL1.r8 (by
          show reg st1.data .rax = _
          rw [hL1.rax, show 136 * b + 8 * c = 136 * b + 8 * c from rfl,
            off8 (n := b) (c := c) hz1 (by omega)])]
      simp only [decide_eq_false_iff_not, wid] at hz2 ⊢
      omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at hcnd2
    have hL2 := hLA hc2 (hd2.trans hd1) fun r hr ↦ (hr2 r rfl).trans (hr' r hr)
    -- `b24`: the row's word.
    obtain ⟨hmw, hnww, hapw, hww⟩ := g.rowW hc2 (j := 17 * b + c - rows.zeros)
      (by simp only [wid] at hz2; omega)
    have hwf := frame_wf (m0 := m0) (d := st2.data) (F := 336) (vars := fun _ ↦ 0) (ret := 0)
      (rest := [(off P (start rows (kk m0) + 8 * (17 * b + c - rows.zeros)), 8)])
      ⟨Mapped.keeps (frame_mapped g.stk (by native_decide)) hc2.fr.kept, g.fnw⟩
      (fun y hy ↦ by rw [List.mem_singleton] at hy; rw [hy]; exact ⟨hmw, hnww⟩)
      (List.pairwise_pair.mpr (Apart.symm' (apart_frame hapw g.stk.1 (by native_decide))))
    have hm : Match (frameEnv m0 st2.data 336 [(off P (start rows (kk m0) + 8 *
        (17 * b + c - rows.zeros)), 8)]) (wordS a24) st2.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc2.fr.rsp_eval, trivial⟩ trivial trivial ⟨by
        show BinOp.apply .add .W64 (reg st2.data .rbp)
          (BinOp.apply .mul .W64 (reg st2.data .rcx) (BitVec.ofNat 64 8)) =
          off P (start rows (kk m0) + 8 * (17 * b + c - rows.zeros)) + BitVec.ofInt 64 0
        rw [hL2.rbp, hL2.rcx, add64, mul64, rowAddrA P _ _ _ _ hz1]
        exact (BitVec.add_zero _).symm, trivial⟩
    refine exec_at (infix_of b24_in_code (by simp [b24]) hp) exit_b24 hwf nofun
      (next_pc b23_next hcnd2) hm fun st3 hm3 hpc3 => ?_
    obtain ⟨hmid3, hmem3, hk3, hrdx3⟩ := ok_b24
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf hmem3
    have hr3 := keepR hm hm3 hk3 (wordS_some _)
    have hc3 : Cm m0 8 st3.data :=
      ⟨Frame.of_block hc2.fr hwf hm3 hmid3 slots_le, by rw [hd3]; exact hc2.so⟩
    simp only [PcOk] at hpc3
    refine at21 hp g (hpc3.trans (hp.label label_14_at)) (hLA hc3 (hd3.trans (hd2.trans hd1))
      fun r hr ↦ (hr3 r (by revert r hr; native_decide)).trans ((hr2 r rfl).trans (hr' r hr))) hc ?_
    rw [show reg st3.data .rdx = _ from hm3.regs .rdx _ hrdx3, wv_row g hz1 hz2]
    exact load_ofMachine (o := 0) rfl (by rw [off_zero]; exact hww)

/-! ## The last block's lane loop -/

/-- **`b34`**: word `i` (RSI) into lane `c`; the next lane, or the padding. -/
theorem at34 (hp : Placed code c0) (g : Geo a rows m0 P) {st : MachineState} {c : Nat}
    (hpc : st.pc = Host.addrOf (c0 + b34Offset)) (h : LB rows m0 P c st.data) (hc : c < 17)
    (hrsi : reg st.data .rsi = (wv rows (kk m0) (17 * nbk rows + c)).toBitVec) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Host.addrOf (c0 + if c + 1 = 17 then b29Offset else b35Offset) ∧
        LB rows m0 P (c + 1) st'.data) st := by
  have hnw := g.fnw
  have hmx : NativeRustcVm.Mapped st.data.dmem (off (fb m0) (88 + 8 * c)) 8 :=
    mapped_off (Mapped.keeps (frame_mapped g.stk (by native_decide)) h.cm.fr.kept) (by omega)
  have hx : NativeRustcVm.NoWrap (off (fb m0) (88 + 8 * c)) 8 := by
    have := g.off_toNat (j := 88 + 8 * c) (by omega)
    unfold NativeRustcVm.NoWrap at hnw ⊢; omega
  have hwf : (Env.ofMachine st.data [(off (fb m0) (88 + 8 * c), 8)]).WF :=
    Env.wf_of ⟨⟨hmx, hx⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (Env.ofMachine st.data [(off (fb m0) (88 + 8 * c), 8)]) (laneS l34) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (reg st.data .rsp)
        (BinOp.apply .mul .W64 (reg st.data .rdx) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 80) =
        off (fb m0) (88 + 8 * c) + BitVec.ofInt 64 0
      rw [show reg st.data .rsp = off (fb m0) 8 from h.cm.fr.sp, h.rdx, add64, add64, mul64]
      simp only [off, BitVec.ofNat_add, BitVec.ofNat_mul,
        show BitVec.ofInt 64 0 = 0 from rfl, show (8#64 : BitVec 64) = 8 from rfl,
        show (80#64 : BitVec 64) = 80 from rfl, show (88#64 : BitVec 64) = 88 from rfl]
      ring, trivial⟩
  refine exec_at (infix_of b34_in_code (by simp [b34]) hp) exit_b34 hwf nofun hpc hm
    fun st' hm' hpc' => ?_
  obtain ⟨hk, hrcx, hrdx, hmem⟩ := ok_b34
  have hr := keepR hm hm' hk (laneS_some _)
  obtain ⟨hcm', hln, -⟩ := lane_blk g (by omega) h.cm hm' hmem (hr .rsp rfl)
    (cs_keep hr (cs_of (by native_decide))) h.ln
  have hcnd := pcc hpc' (b := decide (c + 1 = 17)) (by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (reg st.data .rdx) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 17) = _
    rw [h.rdx, add_ofNat, beq_ofNat (by omega) (by omega)])
  refine .done _ ⟨?_, ⟨hcm', ?_, (hr .rax rfl).trans h.rax, ?_, ?_, (hr .r9 rfl).trans h.r9,
    (hr .r8 rfl).trans h.r8, (hr .r15 rfl).trans h.r15, (hr .rbx rfl).trans h.rbx,
    (hr .r12 rfl).trans h.r12, (hr .r14 rfl).trans h.r14, by omega⟩⟩
  · by_cases he : c + 1 = 17
    · simp only [he, decide_true, ↓reduceIte] at hcnd ⊢
      exact hcnd.trans (hp.label label_23_at)
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte] at hcnd ⊢
      exact next_pc b34_next hcnd
  · rw [← pre_succ]
    convert hln using 2
    rw [hrsi, UInt64.ofBitVec_toBitVec]
  · rw [show reg st'.data .rdx = _ from hm'.regs .rdx _ hrdx]
    show BinOp.apply .add .W64 (reg st.data .rdx) (BitVec.ofNat 64 1) = _
    rw [h.rdx, add_ofNat]
  · rw [show reg st'.data .rcx = _ from hm'.regs .rcx _ hrcx]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .rcx) = _
    rw [h.rcx, add64, step8]

/-- **A turn of the last block's lane loop** from `b35`. -/
theorem stepB (hp : Placed code c0) (g : Geo a rows m0 P) {st : MachineState} {c : Nat}
    (hpc : st.pc = Host.addrOf (c0 + b35Offset)) (h : LB rows m0 P c st.data) (hc : c < 17) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Host.addrOf (c0 + if c + 1 = 17 then b29Offset else b35Offset) ∧
        LB rows m0 P (c + 1) st'.data) st := by
  have hW : rows.zeros + rows.row ≤ 64 := g.hW
  have hwd : wid rows = rows.zeros + rows.row := rfl
  have hnbk : nbk rows = 8 * wid rows / 136 := rfl
  have hnb : nbk rows ≤ 3 := by omega
  refine exec_at (infix_of b35_in_code (by simp [b35]) hp) exit_b35 (h.cm.wf0 g) nofun hpc
    h.cm.match0 fun st1 hm1 hpc1 => ?_
  obtain ⟨hc1, hd1, hr1⟩ := blkB g h.cm hm1 ok_b35
  have hcnd := pcc hpc1
    (b := decide (17 * nbk rows + c < rows.zeros ∨ wid rows ≤ 17 * nbk rows + c))
    (zeroC_eval (by omega) (by omega) (by omega) (by
      show BinOp.apply .add .W64 (reg st.data .rax) (reg st.data .rdx) = _
      rw [h.rax, h.rdx, add_ofNat]) h.rbx h.r15)
  have hLB : ∀ {d : MachineData}, Cm m0 8 d → d.dmem = st.data.dmem →
      (∀ r ∈ [Reg64.rax, .rdx, .rcx, .r9, .r8, .r15, .rbx, .r12, .r14], reg d r = reg st.data r) →
      LB rows m0 P c d := fun hc hd hr ↦
    ⟨hc, by rw [hd]; exact h.ln, (hr .rax (by simp)).trans h.rax, (hr .rdx (by simp)).trans h.rdx,
      (hr .rcx (by simp)).trans h.rcx, (hr .r9 (by simp)).trans h.r9,
      (hr .r8 (by simp)).trans h.r8, (hr .r15 (by simp)).trans h.r15,
      (hr .rbx (by simp)).trans h.rbx, (hr .r12 (by simp)).trans h.r12,
      (hr .r14 (by simp)).trans h.r14, h.hc⟩
  by_cases hz : 17 * nbk rows + c < rows.zeros ∨ wid rows ≤ 17 * nbk rows + c
  · simp only [hz, decide_true, ↓reduceIte] at hcnd
    refine exec_at (infix_of b33_in_code (by simp [b33]) hp) exit_b33 (hc1.wf0 g) nofun
      (hcnd.trans (hp.label label_25_at)) hc1.match0 fun st2 hm2 hpc2 => ?_
    obtain ⟨hok2, hrsi2⟩ := ok_b33
    obtain ⟨hc2, hd2, hr2⟩ := blkB g hc1 hm2 hok2
    refine at34 hp g (next_pc b33_next hpc2) (hLB hc2 (hd2.trans hd1) fun r hr ↦
      (hr2 r (by revert r hr; native_decide)).trans (hr1 r (by revert r hr; native_decide))) hc ?_
    rw [show reg st2.data .rsi = _ from hm2.regs .rsi _ hrsi2, wv_zero hz]
    rfl
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hcnd
    have hz1 : rows.zeros ≤ 17 * nbk rows + c := by omega
    have hz2 : 17 * nbk rows + c < wid rows := by omega
    have hr' : ∀ r ∈ [Reg64.rax, .rdx, .rcx, .r9, .r8, .r15, .rbx, .r12, .r14],
        reg st1.data r = reg st.data r := fun r hr ↦ hr1 r (by revert r hr; native_decide)
    have hL1 := hLB hc1 hd1 hr'
    -- `b36`: the word within the row.
    refine exec_at (infix_of b36_in_code (by simp [b36]) hp) exit_b36 (hc1.wf0 g) nofun
      (next_pc b35_next hcnd) hc1.match0 fun st2 hm2 hpc2 => ?_
    obtain ⟨hc2, hd2, hr2⟩ := blkB g hc1 hm2 ok_b36
    have hcnd2 := pcc hpc2 (b := false) (by
      rw [leC_eval (env := frameEnv m0 st1.data 336 []) (x := .reg .r8) (y := .reg .rcx)
        (n := 8 * rows.row) (n' := 8 * (17 * nbk rows + c - rows.zeros)) (by omega) (by omega)
        hL1.r8 (by
          show reg st1.data .rcx = _
          rw [hL1.rcx, off8 hz1 (by omega)])]
      simp only [decide_eq_false_iff_not]
      omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at hcnd2
    have hL2 := hLB hc2 (hd2.trans hd1) fun r hr ↦ (hr2 r rfl).trans (hr' r hr)
    -- `b37`: the row's word.
    obtain ⟨hmw, hnww, hapw, hww⟩ := g.rowW hc2 (j := 17 * nbk rows + c - rows.zeros)
      (by omega)
    have hwf := frame_wf (m0 := m0) (d := st2.data) (F := 336) (vars := fun _ ↦ 0) (ret := 0)
      (rest := [(off P (start rows (kk m0) + 8 * (17 * nbk rows + c - rows.zeros)), 8)])
      ⟨Mapped.keeps (frame_mapped g.stk (by native_decide)) hc2.fr.kept, g.fnw⟩
      (fun y hy ↦ by rw [List.mem_singleton] at hy; rw [hy]; exact ⟨hmw, hnww⟩)
      (List.pairwise_pair.mpr (Apart.symm' (apart_frame hapw g.stk.1 (by native_decide))))
    have hm : Match (frameEnv m0 st2.data 336 [(off P (start rows (kk m0) + 8 *
        (17 * nbk rows + c - rows.zeros)), 8)]) (wordS a37) st2.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc2.fr.rsp_eval, trivial⟩ trivial trivial ⟨by
        show BinOp.apply .add .W64 (reg st2.data .r9) (reg st2.data .rcx) =
          off P (start rows (kk m0) + 8 * (17 * nbk rows + c - rows.zeros)) + BitVec.ofInt 64 0
        rw [hL2.r9, hL2.rcx, add64, rowAddrB P _ _ _ _ hz1]
        exact (BitVec.add_zero _).symm, trivial⟩
    refine exec_at (infix_of b37_in_code (by simp [b37]) hp) exit_b37 hwf nofun
      (next_pc b36_next hcnd2) hm fun st3 hm3 hpc3 => ?_
    obtain ⟨hmid3, hmem3, hk3, hrsi3⟩ := ok_b37
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf hmem3
    have hr3 := keepR hm hm3 hk3 (wordS_some _)
    have hc3 : Cm m0 8 st3.data :=
      ⟨Frame.of_block hc2.fr hwf hm3 hmid3 slots_le, by rw [hd3]; exact hc2.so⟩
    simp only [PcOk] at hpc3
    refine at34 hp g (hpc3.trans (hp.label label_26_at)) (hLB hc3 (hd3.trans (hd2.trans hd1))
      fun r hr ↦ (hr3 r (by revert r hr; native_decide)).trans ((hr2 r rfl).trans (hr' r hr))) hc ?_
    rw [show reg st3.data .rsi = _ from hm3.regs .rsi _ hrsi3, wv_row g hz1 hz2]
    exact load_ofMachine (o := 0) rfl (by rw [off_zero]; exact hww)

end

end NativeRustcVmX64.Sumcheck.Leaf
