module

public import NativeRustcArm.XmssVerify.Chains.Exec
public import NativeRustcArm.XmssVerify.Epilogue

/-!
# What the chains keep

Through the chains the frame's invariant, the inputs, the leaf index at `0`, the chain values'
address at `8`, the leaf index big-endian at `20`, the digits `x` at `3256`, the ends so far `E`
at `3328` and the registers X19, X23, X24, X26 stay (`Keep`). A call that changes only scratch
bytes (`Scratch`: hasher A's `1960 .. 2304`, and `4992 .. 5568`) keeps them (`Keep.of_call`), as
does a block whose writes miss them (`keepOK`, decided on the literal state, `Keep.of_block`) and
a block run in regions of its own that writes two scratch or past-the-ends ranges
(`Keep.of_writes`). A step's position, chain and the chain's index big-endian at `16` (`Pos`).
18 bytes copied by three loads and stores (`copy18`).
-/

namespace NativeRustcArm.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- **What the chains keep**: the frame, the inputs, the leaf index and the chain values' address
at `0` and `8`, the leaf index big-endian at `20`, the digits `x` at `3256`, the ends so far `E` at
`3328`, X19 the clone's buffer, X23 the step's address, X24 `136`, X26 hasher A's buffer. -/
structure Keep (r : Run) (x E : List UInt8) (m : MachineData) : Prop where
  frame : r.Frame m
  inputs : r.Inputs m
  w0 : r.WordAt m 0 r.e.toUInt64
  w8 : r.WordAt m 8 (r.addr 640)
  be : BytesAt m.dmem (r.off 20) (be32 r.e)
  digits : BytesAt m.dmem (r.off 3256) x
  ends : BytesAt m.dmem (r.off 3328) E
  x19 : Run.RegIs m .X19 (r.off 5280)
  x23 : Run.RegIs m .X23 (r.off 5056)
  x24 : Run.RegIs m .X24 (BitVec.ofNat 64 136)
  x26 : Run.RegIs m .X26 (r.off 2160)

/-- **A step's position**: X25 the position, X27 the chain, the chain's index big-endian at `16`. -/
structure Pos (r : Run) (m : MachineData) (pos i : Nat) : Prop where
  x25 : Run.RegIs m .X25 (BitVec.ofNat 64 pos)
  x27 : Run.RegIs m .X27 (BitVec.ofNat 64 i)
  idx : BytesAt m.dmem (r.off 16) (be32 i.toUInt32)

/-- The frame's scratch bytes `a .. a + n` the chains' calls change. -/
def Scratch (a n : Nat) : Prop := (1960 ≤ a ∧ a + n ≤ 2304) ∨ (4992 ≤ a ∧ a + n ≤ 5568)

theorem take_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (n : Nat) : BytesAt d a (bs.take n) :=
  BytesAt.left (cs := bs.drop n) (by rwa [List.take_append_drop])

/-- The lengths of the kept bytes. -/
theorem length_kept (r : Run) :
    r.pkB.length = 36 ∧ (sigMem r.sig).length = 1894 ∧ (be32 r.e).length = 4 ∧
      (wordBytes r.e.toUInt64).length = 8 ∧ (wordBytes (r.addr 640)).length = 8 :=
  ⟨length_pkB r, length_sigMem' r, length_be32 _, length_wordBytes _, length_wordBytes _⟩

section
variable {r : Run} [Labels]

/-- **A call changing scratch bytes keeps what the chains keep.** -/
theorem Keep.of_call (hpre : r.Pre) {x E : List UInt8} (hx : x.length = 72)
    (hE : E.length ≤ 1296) {m m' : MachineData} (hK : Keep r x E m) (hS : Saved m m')
    {a n N : Nat} (ha : Scratch a n) (hN : N ≤ hashStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) : Keep r x E m' := by
  have ha' : a + n ≤ 5568 := by unfold Scratch at ha; omega
  have hk : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 1960 ∨
      (3256 ≤ o ∧ o + bs.length ≤ 4992) → BytesAt m.dmem (r.off o) bs →
      BytesAt m'.dmem (r.off o) bs := fun ho h ↦
    r.bytesAt_of_call hpre hK.frame (by omega) hN hout (by omega)
      (by unfold Scratch at ha; omega) h
  obtain ⟨l1, l2, l3, l4, l5⟩ := length_kept r
  exact ⟨r.frame_of_call hpre hK.frame hS ha' hN hout,
    ⟨hk (by omega) hK.inputs.1, hk (by omega) hK.inputs.2⟩, hk (by omega) hK.w0,
    hk (by omega) hK.w8, hk (by omega) hK.be, hk (by omega) hK.digits, hk (by omega) hK.ends,
    RegIs.of_saved hS rfl hK.x19, RegIs.of_saved hS rfl hK.x23, RegIs.of_saved hS rfl hK.x24,
    RegIs.of_saved hS rfl hK.x26⟩

/-- A block's literal state keeps what the chains keep: its writes in the frame below the saved
registers and off the kept bytes, SP, X29, X19, X23, X24, X26 as they were. -/
def keepOK (S : SState) : Bool :=
  Run.frameWrites S && Run.noWriteIn S 0 16 && Run.noWriteIn S 20 1940 &&
    Run.noWriteIn S 3256 1736 && S.sp == .ptr 0 0 && S.reg .X29 == some (.ptr 0 5568) &&
    S.reg .X19 == some (.ptr 0 5280) && S.reg .X23 == some (.ptr 0 5056) &&
    S.reg .X24 == some (.lit 136) && S.reg .X26 == some (.ptr 0 2160)

/-- **A block whose writes miss the kept bytes keeps what the chains keep.** -/
theorem Keep.of_block (hpre : r.Pre) {x E : List UInt8} (hx : x.length = 72)
    (hE : E.length ≤ 1296) {m m' : MachineData} (hK : Keep r x E m) {vars : Nat → BitVec 64}
    {S : SState} (hm : Match (r.env m vars) S m') (hwf : (r.env m vars).WF)
    (hok : keepOK S = true) : Keep r x E m' := by
  simp only [keepOK, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hw, n0⟩, n1⟩, n2⟩, hsp⟩, hx29⟩, h19⟩, h23⟩, h24⟩, h26⟩ := hok
  have hk : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 16 ∨
      (20 ≤ o ∧ o + bs.length ≤ 1960) ∨ (3256 ≤ o ∧ o + bs.length ≤ 4992) →
      BytesAt m.dmem (r.off o) bs → BytesAt m'.dmem (r.off o) bs := fun ho h ↦ by
    refine r.bytesAt_kept hpre hm hwf (by omega) h ?_
    rcases ho with ho | ho | ho
    · exact noWriteIn_mono n0 (by omega) (by omega)
    · exact noWriteIn_mono n1 (by omega) (by omega)
    · exact noWriteIn_mono n2 (by omega) (by omega)
  obtain ⟨l1, l2, l3, l4, l5⟩ := length_kept r
  exact ⟨Run.Frame.of_match r hpre hK.frame hm hwf hsp hx29 hw,
    ⟨hk (by omega) hK.inputs.1, hk (by omega) hK.inputs.2⟩, hk (by omega) hK.w0,
    hk (by omega) hK.w8, hk (by omega) hK.be, hk (by omega) hK.digits, hk (by omega) hK.ends,
    regIs_ptr hm h19, regIs_ptr hm h23, regIs_lit hm h24, regIs_ptr hm h26⟩

/-- **A fresh symbolic state for a state of the chains**: the registers `k` and `keptK`. -/
theorem match_frameS (hpre : r.Pre) {x E : List UInt8} {m : MachineData} (hK : Keep r x E m)
    {k : List (XReg × Sym)}
    (hk : AllOf (fun p ↦ (m.regs.getXReg p.1).toBitVec = p.2.eval (r.env m)) k) :
    Match (r.env m) (frameS k) m :=
  r.match_frame hpre hK.frame (known := k ++ keptK) (allOf_append hk
    ⟨known_ptr hK.frame.2.1, known_ptr hK.x19, known_ptr hK.x23, known_lit hK.x24,
      known_ptr hK.x26, trivial⟩) trivial trivial trivial

/-- A block that keeps X25, X27 and the bytes at `16` keeps a step's position. -/
theorem Pos.of_block (hpre : r.Pre) {m m' : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hm : Match (r.env m vars) S m') (hwf : (r.env m vars).WF)
    (h25 : S.reg .X25 = some (.reg .X25)) (h27 : S.reg .X27 = some (.reg .X27))
    (hn : Run.noWriteIn S 16 4 = true) {pos i : Nat} (h : Pos r m pos i) : Pos r m' pos i :=
  ⟨regIs_reg hm h25 h.x25, regIs_reg hm h27 h.x27,
    r.bytesAt_kept hpre hm hwf (by rw [length_be32]; omega) h.idx (by rw [length_be32]; exact hn)⟩

/-- A call that keeps the bytes at `16` keeps a step's position. -/
theorem Pos.of_call (hpre : r.Pre) {m m' : MachineData} (hF : r.Frame m) (hS : Saved m m')
    {a n N : Nat} (ha : a + n ≤ 5664) (hN : N ≤ hashStack) (h20 : 20 ≤ a)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) {pos i : Nat} (h : Pos r m pos i) :
    Pos r m' pos i :=
  ⟨RegIs.of_saved hS rfl h.x25, RegIs.of_saved hS rfl h.x27,
    r.bytesAt_of_call hpre hF ha hN hout (by rw [length_be32]; omega)
      (by rw [length_be32]; omega) h.idx⟩

end

/-! ## 18 bytes copied -/

theorem split18 (bs : List UInt8) :
    bs = bs.take 8 ++ ((bs.drop 8).take 8 ++ bs.drop 16) := by
  rw [show bs.drop 16 = (bs.drop 8).drop 8 by rw [List.drop_drop], List.take_append_drop,
    List.take_append_drop]

section
variable [Labels]

/-- **18 bytes copied** between two regions by two 8-byte and one 2-byte loads and stores. -/
theorem copy18 {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    {k : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[k]? = some (b, sz)) {o : Nat}
    (ho : o + 18 ≤ sz) {k' o' : Nat} (hw1 : covers S.mem k o 8 (.load k' o' 8) = true)
    (hw2 : covers S.mem k (o + 8) 8 (.load k' (o' + 8) 8) = true)
    (hw3 : covers S.mem k (o + 16) 2 (.load k' (o' + 16) 2) = true) {bs : List UInt8}
    (hlen : bs.length = 18) (h : BytesAt env.mem0 (env.base k' + BitVec.ofNat 64 o') bs) :
    BytesAt m'.dmem (b + BitVec.ofNat 64 o) bs := by
  have sl : ∀ c n, BytesAt env.mem0 (env.base k' + BitVec.ofNat 64 (o' + c)) ((bs.drop c).take n) :=
    fun c n ↦ by
      have := BytesAt.slice h c n
      rwa [addr_add_add] at this
  have h1 := bytesAt_write_load hm hb (by omega) hw1 (bs := bs.take 8) (by simp [hlen])
    (by decide) (by simpa using sl 0 8)
  have h2 := bytesAt_write_load hm hb (by omega) hw2 (bs := (bs.drop 8).take 8) (by simp [hlen])
    (by decide) (sl 8 8)
  have h3 := bytesAt_write_load hm hb (by omega) hw3 (bs := bs.drop 16) (by simp [hlen])
    (by decide) (by simpa [List.take_of_length_le, hlen] using sl 16 2)
  rw [split18 bs]
  refine BytesAt.append h1 (BytesAt.append ?_ ?_)
  · rw [List.length_take, Nat.min_eq_left (by omega), addr_add_add]
    exact h2
  · rw [List.length_take, Nat.min_eq_left (by omega), List.length_take, List.length_drop,
      Nat.min_eq_left (by omega), addr_add_add, addr_add_add]
    exact h3

/-! ## Blocks in regions of their own -/

/-- **A block writing only in regions `k` and `k'`** changes only their bytes. -/
theorem sameOutside_regions {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    (hwf : env.WF) {k k' : Nat} {a a' : BitVec 64} {n n' : Nat}
    (hk : env.regions[k]? = some (a, n)) (hk' : env.regions[k']? = some (a', n'))
    (hall : S.mem.all (fun w ↦ (w.r == k && decide (w.off + w.n ≤ n)) ||
      (w.r == k' && decide (w.off + w.n ≤ n'))) = true) :
    SameOutside env.mem0 m'.dmem (fun p ↦ InRange a n p ∨ InRange a' n' p) := by
  refine SameOutside.mono (hm.sameOutside hwf) fun p ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ?_
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hall
  rcases hall w hw with ⟨hr, hn⟩ | ⟨hr, hn⟩
  · rw [hr, hk] at hb
    cases hb
    have := hwf.noWrap k a n hk
    left
    rw [Sym.inRange_iff this]
    omega
  · rw [hr, hk'] at hb
    cases hb
    have := hwf.noWrap k' a' n' hk'
    right
    rw [Sym.inRange_iff this]
    omega

/-- A register a block keeps, in the environment of the state it starts from. -/
theorem reg_same {m m' : MachineData} {regions : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {S : SState} (hm : Match (Env.ofMachine m regions vars) S m')
    {y : XReg} (h : S.reg y = some (.reg y)) : m'.regs.getXReg y = m.regs.getXReg y :=
  UInt64.toBitVec_inj.mp (hm.regs y _ h)

theorem regIs_same {m m' : MachineData} {regions : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {S : SState} (hm : Match (Env.ofMachine m regions vars) S m')
    {y : XReg} (h : S.reg y = some (.reg y)) {v : BitVec 64} (hv : Run.RegIs m y v) :
    Run.RegIs m' y v := by
  unfold Run.RegIs at *
  rw [reg_same hm h]
  exact hv

variable {r : Run}

/-- **A change of the frame's bytes `a .. a + n` and `a' .. a' + n'`** keeps what the chains keep,
where they miss the kept bytes (scratch, or past the ends so far). -/
theorem Keep.of_writes (hpre : r.Pre) {x E : List UInt8} (hx : x.length = 72)
    (hE : E.length ≤ 1296) {m m' : MachineData} (hK : Keep r x E m) {a n a' n' : Nat}
    (hd : Scratch a n ∨ (3328 + E.length ≤ a ∧ a + n ≤ 5568))
    (hd' : Scratch a' n' ∨ (3328 + E.length ≤ a' ∧ a' + n' ≤ 5568))
    (hsp : m'.regs.SP.toBitVec = r.base) (h29 : Run.RegIs m' .X29 (r.off 5568))
    (h19 : m'.regs.getXReg .X19 = m.regs.getXReg .X19)
    (h23 : m'.regs.getXReg .X23 = m.regs.getXReg .X23)
    (h24 : m'.regs.getXReg .X24 = m.regs.getXReg .X24)
    (h26 : m'.regs.getXReg .X26 = m.regs.getXReg .X26)
    (hout : SameOutside m.dmem m'.dmem (fun p ↦ InRange (r.off a) n p ∨ InRange (r.off a') n' p))
    (hk : Kept m.dmem m'.dmem) : Keep r x E m' := by
  unfold Scratch at hd hd'
  have hkb : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 1960 ∨
      (3256 ≤ o ∧ o + bs.length ≤ 3328 + E.length) →
      BytesAt m.dmem (r.off o) bs → BytesAt m'.dmem (r.off o) bs := fun ho h ↦
    bytesAt_of_sameOutside h hout fun i hi hp ↦ by
      rw [r.off_add] at hp
      rcases hp with hp | hp
      · exact r.not_inRange_off hpre (by omega) (by omega) (by omega) hp
      · exact r.not_inRange_off hpre (by omega) (by omega) (by omega) hp
  have hreg : ∀ {y : XReg} {v : BitVec 64}, m'.regs.getXReg y = m.regs.getXReg y →
      Run.RegIs m y v → Run.RegIs m' y v := fun he h ↦ by
    unfold Run.RegIs at *
    rw [he]
    exact h
  obtain ⟨l1, l2, l3, l4, l5⟩ := length_kept r
  exact ⟨hK.frame.of_block hsp h29 hout (fun _ hp ↦ hp.elim (r.inRange_off hpre (by omega))
      (r.inRange_off hpre (by omega))) hk,
    ⟨hkb (by omega) hK.inputs.1, hkb (by omega) hK.inputs.2⟩, hkb (by omega) hK.w0,
    hkb (by omega) hK.w8, hkb (by omega) hK.be, hkb (by omega) hK.digits,
    hkb (by omega) hK.ends, hreg h19 hK.x19, hreg h23 hK.x23, hreg h24 hK.x24, hreg h26 hK.x26⟩

omit [Labels] in
/-- The ends so far, appended to. -/
theorem Keep.extend {x E e : List UInt8} {m : MachineData} (hK : Keep r x E m)
    (h : BytesAt m.dmem (r.off 3328) (E ++ e)) : Keep r x (E ++ e) m :=
  { hK with ends := h }

end

end

end NativeRustcArm.XmssVerifyProof.Chains
