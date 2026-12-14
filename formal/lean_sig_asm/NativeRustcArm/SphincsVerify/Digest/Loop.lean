module

public import NativeRustcArm.SphincsVerify.Digest.Hash
public import NativeRustcArm.SphincsVerify.Digest.Bits
public import NativeRustcArm.SphincsVerify.Rev
import Mathlib.Tactic.IntervalCases

/-!
# `digest_fields`' leaves: the loop `b30`

Turn `c` (X8 `10 c`, X9 `base + 7520 + 8 c`, X23 the digest at `base + 14464`) reads bits
`10 c .. 10 c + 9` of `H_msg` (`H`, 32 bytes at `14464`) and stores leaf `c` as a word at X9
(`LoopInv`); after 17 turns it falls through to `b31` with the 17 leaves' words at `7520`
(`AfterLoop`, `loop_spec`). `b29` starts the loop (`init_spec`).
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- Leaf `i` of `digest_fields` of `H`. -/
def leafOf (H : List UInt8) (i : Nat) : Nat :=
  (List.range 10).foldl (fun v j ↦ v <<< 1 ||| digestBit H (10 * i + j)) 0

/-- The first `c` leaves' words. -/
def leavesBytes (H : List UInt8) (c : Nat) : List UInt8 :=
  wordsBytes ((List.range c).map fun i ↦ (leafOf H i).toUInt64)

/-- **At the loop's head, turn `c`**: what the digest keeps, the loop's registers, X24, the word at
`48`, `H` at `14464`, the first `c` leaves at `7520`. -/
def LoopInv (r : Run) (H : List UInt8) (c : Nat) (m : MachineData) : Prop :=
  c < 17 ∧ KeepD r m ∧ Run.RegIs m .X8 (BitVec.ofNat 64 (10 * c)) ∧
    Run.RegIs m .X9 (r.off (7520 + 8 * c)) ∧ Run.RegIs m .X10 (BitVec.ofNat 64 6) ∧
    Run.RegIs m .X23 (r.off 14464) ∧ Run.RegIs m .X24 (r.off 16064) ∧
    Run.RegIs m .X22 (r.off 7520) ∧ r.WordAt m 48 (r.addr 740) ∧ BytesAt m.dmem (r.off 14464) H ∧
    BytesAt m.dmem (r.off 7520) (leavesBytes H c)

/-- **After the loop**: what the digest keeps, X24, the word at `48`, `H` at `14464`, the 17
leaves at `7520`. -/
def AfterLoop (r : Run) (H : List UInt8) (m : MachineData) : Prop :=
  KeepD r m ∧ Run.RegIs m .X24 (r.off 16064) ∧ Run.RegIs m .X22 (r.off 7520) ∧
    r.WordAt m 48 (r.addr 740) ∧
    BytesAt m.dmem (r.off 14464) H ∧ BytesAt m.dmem (r.off 7520) (leavesBytes H 17)

end

public section

theorem length_leavesBytes (H : List UInt8) (c : Nat) : (leavesBytes H c).length = 8 * c := by
  simp [leavesBytes, Native.Keccak.Proof.length_wordsBytes]

theorem leavesBytes_succ (H : List UInt8) (c : Nat) :
    leavesBytes H (c + 1) = leavesBytes H c ++ wordBytes (leafOf H c).toUInt64 := by
  rw [leavesBytes, leavesBytes, List.range_succ, List.map_append]
  simp [Native.Keccak.wordsBytes]

section
variable [Labels]

/-- The loop's byte indices are below `22`. -/
theorem bix_lt (env : Env) {c : Nat} (hc : c < 17) (hx : env.regs .X8 = BitVec.ofNat 64 (10 * c))
    {j : Nat} (hj : j < 10) : ((bix j).eval env).toNat < 22 := by
  interval_cases j <;>
  · simp only [bix, ↓reduceIte, Nat.reduceEqDiff]
    sym_simp
    rw [hx]
    clear hx
    revert c
    decide

/-- The loop's branch back: another turn while `c + 1 < 17`. -/
theorem cond_eval (env : Env) {c : Nat} (hc : c < 17) (hx : env.regs .X8 = BitVec.ofNat 64 (10 * c)) :
    (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.reg .X8) (.lit 10)) (.lit 170))).eval env =
      decide (c + 1 < 17) := by
  sym_simp
  rw [hx]
  clear hx
  revert c
  decide

/-- The bit index's next value. -/
theorem add10_eval (env : Env) {c : Nat} (hx : env.regs .X8 = BitVec.ofNat 64 (10 * c)) :
    (Sym.bin .add .W64 (.reg .X8) (.lit 10)).eval env = BitVec.ofNat 64 (10 * (c + 1)) := by
  sym_simp
  rw [hx, Nat.mul_succ, BitVec.ofNat_add]

omit [Labels] in
/-- A byte of region 0 holding `D`. -/
theorem load_byte {env : Env} {D : List UInt8} (h : BytesAt env.mem0 (env.base 0) D) {k : Nat}
    (hk : k < D.length) : env.load 0 k 1 = BitVec.ofNat 64 (D.getD k 0).toNat := by
  rw [Env.load_of_bytesAt (n := 1) (bs := [D.getD k 0]) rfl ?_]
  · simp [Int.ofBytes]
  · intro i hi
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_one_iff] at hi
    subst hi
    have := h k hk
    simpa [List.getD_eq_getElem?_getD, hk] using this


/-- **Frame bytes kept** by a change in another range of the frame. -/
theorem keep_range {r : Run} (hpre : r.Pre) {d d' : DataMem} {o a n : Nat} {bs : List UInt8}
    (h : BytesAt d (r.off o) bs) (hs : SameOutside d d' (InRange (r.off a) n))
    (hd : o + bs.length ≤ a ∨ a + n ≤ o) (ho : o + bs.length ≤ 17344) (ha : a + n ≤ 17344) :
    BytesAt d' (r.off o) bs :=
  bytesAt_of_sameOutside h hs fun i hi hin => by
    have hb := r.base_toNat hpre
    have := r.m0.regs.SP.toNat_lt
    rw [Run.off_add, Sym.inRange_iff (by rw [r.off_toNat hpre (by omega)]; omega),
      r.off_toNat hpre (by omega), r.off_toNat hpre (by omega)] at hin
    omega

/-- **A change in scratch keeps what the digest keeps**, SP, X29 and the mapped bytes as they
were. -/
theorem KeepD.of_range {r : Run} (hpre : r.Pre) {m m' : MachineData} (hK : KeepD r m) {a n : Nat}
    (ha : Scratch a n) (hs : SameOutside m.dmem m'.dmem (InRange (r.off a) n))
    (hsp : m'.regs.SP.toBitVec = r.base) (hx29 : (m'.regs.getXReg .X29).toBitVec = r.off 17248)
    (hk : Kept m.dmem m'.dmem) : KeepD r m' := by
  unfold Scratch at ha
  exact hK.persist (fun hp h ↦ keep_range hpre h hs (by unfold PersistD at hp; omega)
    (by unfold PersistD at hp; omega) (by omega))
    (Run.Frame.of_block hK.1 hsp hx29 hs (fun _ hp ↦ r.inRange_off hpre (by omega) hp) hk)

/-- **A block's writes all in region `k`**: memory changed only there. -/
theorem sameOutside_region {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hwf : env.WF) {k : Nat} {B : BitVec 64} {sz : Nat} (hb : env.regions[k]? = some (B, sz))
    (hall : S.mem.all (fun w ↦ w.r == k && decide (w.off + w.n ≤ sz)) = true) :
    SameOutside env.mem0 m.dmem (InRange B sz) := by
  have hnw := hwf.noWrap k B sz hb
  intro p hp
  apply hm.get?_mem0 hwf
  rintro ⟨w, hw, b, sz', hb', h1, h2⟩
  have := List.all_eq_true.mp hall w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨hr, hn⟩ := this
  rw [hr, hb] at hb'
  simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  apply hp
  rw [Sym.inRange_iff (by omega)]
  omega

/-- **Two apart frame ranges** make a well-formed environment. -/
theorem wf_frame2 {r : Run} (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {a n a' n' : Nat}
    (ha : a + n ≤ 17344) (ha' : a' + n' ≤ 17344) (h : a + n ≤ a' ∨ a' + n' ≤ a)
    (vars : Nat → BitVec 64) :
    (Env.ofMachine m [(r.off a, n), (r.off a', n')] vars).WF :=
  Env.wf_of ⟨r.frame_mapped hpre hF ha, r.frame_mapped hpre hF ha', trivial⟩
    (List.pairwise_pair.mpr (r.apart_off hpre ha ha' h))


end

variable [NativeRustcArm.Host]

/-- **A turn of the loop**: leaf `c` stored, then the next turn or `b31`. -/
theorem loop_step (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {H : List UInt8} (hH : H.length = 32) {c : Nat} {m : MachineData} (hI : LoopInv r H c m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦ (st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b31Offset ∧ AfterLoop r H st.data) ∨
      (st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b30Offset ∧ LoopInv r H (c + 1) st.data)) ⟨m, r.pc NativeRustcArm.Sphincs.SphincsVerify.b30Offset⟩ := by
  obtain ⟨hc, hK, h8, h9, h10, h23, h24, h22, h48, hHb, hL⟩ := hI
  have hF : r.Frame m := hK.1
  have hwf := wf_frame2 hpre hF (a := 14464) (n := 32) (a' := 7520 + 8 * c) (n' := 8)
    (by omega) (by omega) (by omega) (fun _ ↦ 0)
  have hx8 : (Env.ofMachine m [(r.off 14464, 32), (r.off (7520 + 8 * c), 8)]).regs .X8 =
      BitVec.ofNat 64 (10 * c) := h8
  have hm : Match (Env.ofMachine m [(r.off 14464, 32), (r.off (7520 + 8 * c), 8)]) s30 m := by
    refine match_ofMachine ⟨rfl, (by intro h; cases h), rfl, (by intro h; cases h), trivial⟩ rfl
      ⟨?_, ?_, ?_, trivial⟩ trivial ?_ trivial
    · show _ = r.off 14464 + BitVec.ofInt 64 0
      rw [h23]
      simp
    · show _ = r.off (7520 + 8 * c) + BitVec.ofInt 64 0
      rw [h9]
      simp
    · exact h10
    · simp only [List.map_cons, List.map_nil, AllOf]
      exact ⟨bix_lt _ hc hx8 (by decide), bix_lt _ hc hx8 (by decide), bix_lt _ hc hx8 (by decide),
        bix_lt _ hc hx8 (by decide), bix_lt _ hc hx8 (by decide), bix_lt _ hc hx8 (by decide),
        bix_lt _ hc hx8 (by decide), bix_lt _ hc hx8 (by decide), bix_lt _ hc hx8 (by decide),
        trivial⟩
  have hk := Sphincs.SphincsVerify.b30_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk run_b30 hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨m', pc⟩ := st
  simp only [PcOk] at hpc
  rw [cond_eval _ hc hx8] at hpc
  simp only at hm'
  have hso : SameOutside m.dmem m'.dmem (InRange (r.off (7520 + 8 * c)) 8) :=
    sameOutside_region hm' hwf (k := 1) rfl rfl
  have hK' : KeepD r m' := hK.of_range hpre (a := 7520 + 8 * c) (n := 8)
    ⟨by omega, by omega⟩ hso (hm'.sp.trans hF.1) ((hm'.regs .X29 _ rfl).trans hF.2.1)
    (hm'.kept hwf)
  have hb : ∀ k < 22, (Env.ofMachine m [(r.off 14464, 32), (r.off (7520 + 8 * c), 8)]).load 0 k 1 =
      BitVec.ofNat 64 (H.getD k 0).toNat := fun k hk ↦ by
    rw [load_byte hHb (by omega)]
  have hleaf : BytesAt m'.dmem (r.off (7520 + 8 * c)) (wordBytes (leafOf H c).toUInt64) := by
    have := hm'.bytesAt_write (r := 1) (o := 0) (n := 8) (b := r.off (7520 + 8 * c)) (sz := 8)
      rfl (by decide) (v := comb t0 t1 t2 t3 t4 t5 t6 t7 t8 t9)
      (fun i hi ↦ findWrite_head (ws := []) hi)
    rw [comb_leaf _ H hc hx8 hb, bytes_word] at this
    simp only [BitVec.add_zero] at this
    exact this
  have hH' := keep_range hpre hHb hso (by omega) (by omega) (by omega)
  have h48' : r.WordAt m' 48 (r.addr 740) := keep_range hpre h48 hso
    (by rw [NativeRustc.length_wordBytes]; omega) (by rw [NativeRustc.length_wordBytes]; omega) (by omega)
  have hL' := keep_range hpre hL hso (by rw [length_leavesBytes]; omega)
    (by rw [length_leavesBytes]; omega) (by omega)
  have hL'' : BytesAt m'.dmem (r.off 7520) (leavesBytes H (c + 1)) := by
    rw [leavesBytes_succ]
    refine bytesAt_append hL' ?_
    rw [length_leavesBytes, Run.off_add]
    exact hleaf
  by_cases hlast : c + 1 < 17
  · refine .done _ (.inr ⟨?_, hlast, hK', ?_, ?_, regIs_lit hm' rfl, ?_, regIs_keep hm' rfl h24,
      regIs_keep hm' rfl h22, h48', hH', hL''⟩)
    · rw [hpc, decide_eq_true hlast]
      simp only [↓reduceIte]
      exact Run.label_of_block r hp Sphincs.SphincsVerify.b30_in_code rfl
    · unfold Run.RegIs
      rw [hm'.regs .X8 _ rfl, add10_eval _ hx8]
    · unfold Run.RegIs
      rw [hm'.regs .X9 _ rfl]
      show (Env.ofMachine m _ _).base 1 + BitVec.ofInt 64 8 = _
      rw [Env.base_ofMachine m _ _ rfl, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 by decide,
        Run.off_add, show 7520 + 8 * c + 8 = 7520 + 8 * (c + 1) by omega]
    · unfold Run.RegIs
      rw [hm'.regs .X23 _ rfl]
      simp [Sym.eval]
  · have hc16 : c = 16 := by omega
    subst hc16
    refine .done _ (.inl ⟨?_, hK', regIs_keep hm' rfl h24, regIs_keep hm' rfl h22, h48', hH', hL''⟩)
    rw [hpc, decide_eq_false hlast]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rfl

/-- **The loop**: from turn `c`, the machine reaches `b31` with the 17 leaves. -/
theorem loop_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {H : List UInt8} (hH : H.length = 32) {c : Nat} {m : MachineData} (hI : LoopInv r H c m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b31Offset ∧ AfterLoop r H st.data)
      ⟨m, r.pc NativeRustcArm.Sphincs.SphincsVerify.b30Offset⟩ := by
  refine Sym.loop (fun n st ↦ ∃ c, n = 17 - c ∧ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b30Offset ∧ LoopInv r H c st.data)
    (fun n st ⟨c, hn, hpc, hI⟩ ↦ ?_) ⟨c, rfl, rfl, hI⟩
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  refine NativeRustcArm.Eventually.mono (loop_step r hp hpre hH hI) fun st h ↦ ?_
  rcases h with h | ⟨hpc, hI'⟩
  · exact .inl h
  · exact .inr ⟨17 - (c + 1), by have := hI.1; have := hI'.1; omega, c + 1, rfl, hpc, hI'⟩

omit [NativeRustcArm.Host] in
theorem bytesAt_nil (d : DataMem) (a : BitVec 64) : BytesAt d a [] := fun _ hi ↦ absurd hi (by simp)

/-- **`b29`**: the loop's registers, no leaf yet. -/
theorem init_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {m : MachineData} (hH : Hashed r m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc Sphincs.SphincsVerify.b30Offset ∧ LoopInv r r.dg 0 st.data)
      ⟨m, r.pc Sphincs.SphincsVerify.b29Offset⟩ := by
  obtain ⟨hK, h23, h24, h22, h48, hD⟩ := hH
  refine Run.frameFallD r hp hpre Sphincs.SphincsVerify.b29_in_code
    (j' := Sphincs.SphincsVerify.b30Offset) (by decide) (by decide) run_b29 (by decide) hK
    (knownOK_nil m) fun m₁ hm₁ hK₁ hkb ↦ .done _ ⟨rfl, by decide, hK₁,
      regIs_lit hm₁ (y := .X8) (c := 0) rfl, regIs_ptr hm₁ (y := .X9) (o := 7520) rfl,
      regIs_lit hm₁ (y := .X10) (c := 6) rfl, regIs_keep hm₁ rfl h23, regIs_keep hm₁ rfl h24,
      regIs_keep hm₁ rfl h22, hkb 48 _ (by rw [NativeRustc.length_wordBytes]; decide)
        (by rw [NativeRustc.length_wordBytes]; decide) h48,
      hkb 14464 _ (by rw [Run.length_dg]; omega) (by rw [Run.length_dg]; decide) hD,
      bytesAt_nil _ _⟩

end

end NativeRustcArm.SphincsVerifyProof.Digest
