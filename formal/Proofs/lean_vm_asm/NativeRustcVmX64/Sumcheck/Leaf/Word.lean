module

public import NativeRustcVmX64.Sumcheck.Leaf.Base
public import Mathlib.Tactic.LinearCombination

/-!
# `keccak256_words::<query_openings's closure>` on x86-64: a word into a lane

Leaf `k`'s bytes in the proof (`start`, `stop`), the word the function hashes as the code reads it
(`wv_row`). The whole blocks' path keeps its counts in the frame's slots (`Sl`). A lane's read
block XORs word `i` of the leaf into lane `j` (`readLane`), from the whole blocks' state (`LA`) and
from the last block's (`LB`).
-/

namespace NativeRustcVmX64.Sumcheck.Leaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model LeanVM.Semantics
open NativeRustcVm.Keccak (wordBlocks)
open NativeRustcVm.Transcript.RowsLeaf (leafWord_row rowEnd_le)
open NativeRustcVmX64.Sumcheck.RowsLeaf (ult_ofNat beq_ofNat add_ofNat mapped_of_word)
open NativeRustcVmX64.Sumcheck.InsD (add64 mul64 keep_reg)

@[expose] public section

/-- Position `k`. -/
abbrev kk (m0 : MachineData) : Nat := (reg m0 .r8).toNat

/-- The leaf's first byte. -/
abbrev start (rows : RowsW) (k : Nat) : Nat := rows.bytes.length - (k + 1) * (8 * rows.width)

/-- The leaf's end. -/
abbrev stop (rows : RowsW) (k : Nat) : Nat := rows.bytes.length - k * (8 * rows.width)

/-- The whole blocks. -/
abbrev nbk (rows : RowsW) : Nat := 8 * wid rows / 136

variable [Labels]

/-- **The slots** of the frame the hash reloads. -/
structure Sl (rows : RowsW) (m0 : MachineData) (P : BitVec 64) (d : Mem 64) : Prop where
  ovf : d.get? (off (fb m0) 23) = some 0
  bl : NativeRustcVm.WordAt d (off (fb m0) 24) rows.bytes.length.toUInt64
  nb : NativeRustcVm.WordAt d (off (fb m0) 32) (nbk rows).toUInt64
  out : NativeRustcVm.WordAt d (off (fb m0) 40) (UInt64.ofBitVec (reg m0 .rdi))
  sta : NativeRustcVm.WordAt d (off (fb m0) 48) (start rows (kk m0)).toUInt64
  kr : NativeRustcVm.WordAt d (off (fb m0) 56) (kk m0 * (8 * rows.width)).toUInt64
  len : NativeRustcVm.WordAt d (off (fb m0) 64) (8 * wid rows).toUInt64
  stp : NativeRustcVm.WordAt d (off (fb m0) 72) (stop rows (kk m0)).toUInt64
  p : NativeRustcVm.WordAt d (off (fb m0) 80) (UInt64.ofBitVec P)

/-- **The whole blocks' loop**, block `b`, before lane `j`. -/
structure LA (rows : RowsW) (m0 : MachineData) (P : BitVec 64) (b j : Nat) (d : MachineData) :
    Prop where
  cm : Cm m0 8 d
  sl : Sl rows m0 P d.dmem
  ln : LanesAt d.dmem (fb m0)
    (pre (wordBlocks (wv rows (kk m0)) b) (wv rows (kk m0)) (17 * b) j)
  r12 : reg d .r12 = BitVec.ofNat 64 (16 + 17 * b)
  r14 : reg d .r14 = BitVec.ofNat 64 (136 * b)
  r13 : reg d .r13 = P + BitVec.ofNat 64 (start rows (kk m0) + 128)
  rbp : reg d .rbp = BitVec.ofNat 64 (136 * nbk rows)
  r15 : reg d .r15 = BitVec.ofNat 64 (wid rows)
  rbx : reg d .rbx = BitVec.ofNat 64 (8 * wid rows)
  hb : b < nbk rows

/-- **The last block**, before lane `j`. -/
structure LB (rows : RowsW) (m0 : MachineData) (P : BitVec 64) (j : Nat) (d : MachineData) :
    Prop where
  cm : Cm m0 8 d
  ln : LanesAt d.dmem (fb m0)
    (pre (wordBlocks (wv rows (kk m0)) (nbk rows)) (wv rows (kk m0)) (17 * nbk rows) j)
  rbp : reg d .rbp = P + BitVec.ofNat 64 (start rows (kk m0))
  r12 : reg d .r12 = reg m0 .rdi
  r14 : reg d .r14 = BitVec.ofNat 64 (8 * wid rows)
  r15 : reg d .r15 = BitVec.ofNat 64 (wid rows)
  rbx : reg d .rbx = BitVec.ofNat 64 (8 * wid rows)

end

public section

variable [Labels] {a : NativeRustcVm.Region} {rows : RowsW} {m0 : MachineData} {P : BitVec 64}

/-! ## The leaf -/

theorem Geo.rowEnd (g : Geo a rows m0 P) : (kk m0 + 1) * (8 * rows.width) ≤ rows.bytes.length :=
  rowEnd_le g.hk g.hlen

theorem Geo.len_le (g : Geo a rows m0 P) : rows.bytes.length ≤ 114176 := by
  rw [g.hlen]
  have : rows.width ≤ 64 := g.hW
  calc 8 * rows.width * rows.positions.size ≤ 8 * 64 * 223 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 this) g.hsz
    _ = 114176 := rfl

/-- **The word the code reads**: the leaf's word `i`. -/
theorem wv_row (g : Geo a rows m0 P) {i : Nat} (h : i < wid rows) :
    wv rows (kk m0) i = wordAt rows.bytes (start rows (kk m0) + 8 * i) := by
  simp only [wv, h, ↓reduceIte]
  exact leafWord_row g.hk g.hlen h

omit [Labels] in
theorem wv_zero {k i : Nat} (h : ¬ i < wid rows) : wv rows k i = 0 := by
  simp [wv, h]

/-- **The leaf's word `i`**: mapped, not wrapping, apart from the stack, the proof's bytes' word. -/
theorem Geo.leafW (g : Geo a rows m0 P) {d : MachineData} {o : Nat} (hc : Cm m0 o d) {i : Nat}
    (hi : i < wid rows) :
    NativeRustcVm.Mapped d.dmem (off P (start rows (kk m0) + 8 * i)) 8 ∧
      NativeRustcVm.NoWrap (off P (start rows (kk m0) + 8 * i)) 8 ∧
      NativeRustcVm.Apart (off P (start rows (kk m0) + 8 * i)) 8 (stackBelow m0 816) 824 ∧
      NativeRustcVm.WordAt d.dmem (off P (start rows (kk m0) + 8 * i)) (wv rows (kk m0) i) := by
  have hkk := g.rowEnd
  rw [Nat.add_mul] at hkk
  have hw' : i < rows.width := hi
  have hL : 0 < rows.bytes.length := by omega
  obtain ⟨hA1, hA2⟩ := g.hIn hL
  have hnwA : a.addr.toNat + a.size ≤ 2 ^ 64 := g.nwA
  have hle : start rows (kk m0) + 8 * i + 8 ≤ rows.bytes.length := by
    simp only [start, Nat.add_mul] at *; omega
  have hx : (off P (start rows (kk m0) + 8 * i)).toNat = P.toNat + (start rows (kk m0) + 8 * i) :=
    toNat_off (by omega)
  have hnw : NativeRustcVm.NoWrap (off P (start rows (kk m0) + 8 * i)) 8 := by
    unfold NativeRustcVm.NoWrap; omega
  have hap : NativeRustcVm.Apart (off P (start rows (kk m0) + 8 * i)) 8 (stackBelow m0 816) 824 := by
    have := g.apA
    unfold NativeRustcVm.Apart at this ⊢; omega
  have hw := g.keepB hc hnw hap (by rw [length_wordBytes]) (wordAt_of_bytesAt g.hB hle)
  rw [← wv_row g hi] at hw
  exact ⟨mapped_of_word hw, hnw, hap, hw⟩

/-! ## Arithmetic -/

omit [Labels] in
theorem sub8 {x z : Nat} (h : z ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 z = BitVec.ofNat 64 (x - z) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ## Slots -/

omit [Labels] in
/-- **The slots kept** where their bytes are. -/
theorem Sl.keep {d d' : Mem 64} (h : Sl rows m0 P d)
    (hk : ∀ j, 23 ≤ j → j < 88 → d'.get? (off (fb m0) j) = d.get? (off (fb m0) j)) :
    Sl rows m0 P d' := by
  have w : ∀ {o : Nat} {x : UInt64}, 23 ≤ o → o + 8 ≤ 88 →
      NativeRustcVm.WordAt d (off (fb m0) o) x → NativeRustcVm.WordAt d' (off (fb m0) o) x :=
    fun h1 h2 hw ↦ word_keep (fun j hj1 hj2 ↦ hk j (by omega) (by omega)) hw
  exact ⟨by rw [hk 23 (by omega) (by omega)]; exact h.ovf, w (by omega) (by omega) h.bl,
    w (by omega) (by omega) h.nb, w (by omega) (by omega) h.out, w (by omega) (by omega) h.sta,
    w (by omega) (by omega) h.kr, w (by omega) (by omega) h.len, w (by omega) (by omega) h.stp,
    w (by omega) (by omega) h.p⟩

/-! ## Blocks in the body -/

omit [Labels] in
theorem bodyS_some : ∀ r ∈ allRegs, (bodyS.reg r).isSome := by decide

/-- The frame's environment, in the body. -/
theorem Cm.wf0 (g : Geo a rows m0 P) {o : Nat} {d : MachineData} (hc : Cm m0 o d)
    (vars : Nat → BitVec 64 := fun _ ↦ 0) (ret : BitVec 64 := 0) :
    (frameEnv m0 d 336 [] vars ret).WF :=
  frame_wf ⟨Mapped.keeps (frame_mapped g.stk (by decide)) hc.fr.kept, g.fnw⟩ (by simp)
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

/-- **The padding word's lane block**: lane `c` XORed with a register; the frame, the other lanes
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
    mapped_off (Mapped.keeps (frame_mapped g.stk (by decide)) hcm.fr.kept) (by omega)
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

/-! ## A lane's read -/

public section

variable {a : NativeRustcVm.Region} {rows : RowsW} {m0 : MachineData} {P : BitVec 64}
variable [Host] {c0 : Nat}

theorem next_pc {st : MachineState} {x l y : Nat} (h : x + l = y)
    (hpc : st.pc = Host.addrOf (c0 + x + l)) : st.pc = Host.addrOf (c0 + y) := by
  rw [hpc, Nat.add_assoc, h]

/-- **A lane's read block** that reads word `i` of the leaf at `src`: lane `j` XORed with it
(`wr`), the registers outside `rs` kept. -/
theorem readLane (g : Geo a rows m0 P) {st : MachineState} {p : Nat} {b : List Directive}
    {src : Sym} {S : SState} {x : Exit} {rs : List Reg64} {wr : List Write}
    (hin : b.IsInfixAt Host.prog p) (hpc : st.pc = Host.addrOf p)
    (hrun : exec b (wordS src) = some (S, x)) (hok : LaneOk (wordS src) S wr rs)
    (hcall : ∀ l, x ≠ .call l)
    (hcm : Cm m0 8 st.data) {i : Nat} (hi : i < wid rows)
    (hsrc : src.eval (frameEnv m0 st.data 336 [(off P (start rows (kk m0) + 8 * i), 8)]) =
      off P (start rows (kk m0) + 8 * i))
    {R : MachineState → Prop}
    (cont : ∀ st', PcOk (frameEnv m0 st.data 336 [(off P (start rows (kk m0) + 8 * i), 8)]) x
        (Host.addrOf (p + b.length)) st' →
      (∀ r, rs.contains r = false → reg st'.data r = reg st.data r) →
      (∀ r v, S.reg r = some v → reg st'.data r =
        v.eval (frameEnv m0 st.data 336 [(off P (start rows (kk m0) + 8 * i), 8)])) →
      Match (frameEnv m0 st.data 336 [(off P (start rows (kk m0) + 8 * i), 8)]) S st'.data →
      (frameEnv m0 st.data 336 [(off P (start rows (kk m0) + 8 * i), 8)]).WF →
      S.mem = wr → Frame m0 336 slots 8 st'.data →
      (frameEnv m0 st.data 336 [(off P (start rows (kk m0) + 8 * i), 8)]).load 1 0 8 =
        (wv rows (kk m0) i).toBitVec →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hmid, hmem, hk⟩ := hok
  obtain ⟨hmw, hnww, hapw, hww⟩ := g.leafW hcm hi
  have hwf := frame_wf (m0 := m0) (d := st.data) (F := 336) (vars := fun _ ↦ 0) (ret := 0)
    (rest := [(off P (start rows (kk m0) + 8 * i), 8)])
    ⟨Mapped.keeps (frame_mapped g.stk (by decide)) hcm.fr.kept, g.fnw⟩
    (fun y hy ↦ by rw [List.mem_singleton] at hy; rw [hy]; exact ⟨hmw, hnww⟩)
    (List.pairwise_pair.mpr (Apart.symm' (apart_frame hapw g.stk.1 (by decide))))
  have hm : Match (frameEnv m0 st.data 336 [(off P (start rows (kk m0) + 8 * i), 8)]) (wordS src)
      st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hcm.fr.rsp_eval, trivial⟩ trivial trivial ⟨by
      exact hsrc.trans (BitVec.add_zero _).symm, trivial⟩
  refine exec_at hin hrun hwf (fun l h ↦ absurd h (hcall l)) hpc hm fun st' hm' hpc' ↦ ?_
  exact cont st' hpc' (keepR hm hm' hk (wordS_some _)) (fun r v h ↦ hm'.regs r v h) hm' hwf hmem
    (Frame.of_block hcm.fr hwf hm' hmid slots_le) (load_ofMachine (o := 0) rfl (by
      rw [off_zero]; exact hww))

/-- **The lanes after a lane's read**: lane `j` XORed with the word, the others and the bytes of
the frame outside the lane kept. -/
theorem lane_read (g : Geo a rows m0 P) {d d' : MachineData} {rest : List (BitVec 64 × Nat)}
    {S : SState} {j : Nat} (hj : j < 17) {v : Sym} {x : UInt64}
    (hwf : (frameEnv m0 d 336 rest).WF) (hm : Match (frameEnv m0 d 336 rest) S d')
    (hmem : S.mem = [⟨0, 88 + 8 * j, 8, v⟩])
    (hv : v.eval (frameEnv m0 d 336 rest) = x.toBitVec)
    (hfr : Frame m0 336 slots 8 d') (hcm : Cm m0 8 d) {f : Nat → UInt64}
    (hl : LanesAt d.dmem (fb m0) f) :
    Cm m0 8 d' ∧ LanesAt d'.dmem (fb m0) (fun i ↦ if i = j then x else f i) ∧
      ∀ o, o < 88 → d'.dmem.get? (off (fb m0) o) = d.dmem.get? (off (fb m0) o) := by
  have hso : NativeRustcVm.SameOutside d.dmem d'.dmem
      (NativeRustcVm.InRange (off (fb m0) (88 + 8 * j)) 8) := by
    intro q hq
    refine sameOutside_touch hwf hm (r := 0) rfl (lo := 88 + 8 * j) (hi := 88 + 8 * j + 8)
      (by omega) (by rw [hmem]; intro w hw; rw [List.mem_singleton] at hw; subst hw
                     exact ⟨rfl, le_rfl, le_rfl⟩) q ?_
    rintro ⟨o, ho, ⟨hl', hh⟩, rfl⟩
    apply hq
    have := g.fnw
    rw [show off (fb m0) o = off (off (fb m0) (88 + 8 * j)) (o - (88 + 8 * j)) by
      rw [off_off]; congr 1; omega]
    exact inRange_off_self (by omega) (by omega)
  have hw := wordAt_write hm (r := 0) (o := 88 + 8 * j) rfl (by omega)
    (v := v) (by rw [hmem]; intro i hi; simp [findWrite, hi])
  rw [hv, UInt64.ofBitVec_toBitVec] at hw
  refine ⟨⟨hfr, fun q hq ↦ ?_⟩, lanes_set (by omega) hso hw hl, fun o ho ↦ hso _ ?_⟩
  · rw [hso q fun h ↦ hq (stk_lanes g (lane_in (by omega) g.fnw h))]
    exact hcm.so q hq
  · rw [inRange_off_iff (by omega) (by omega)]
    omega

end

end NativeRustcVmX64.Sumcheck.Leaf
