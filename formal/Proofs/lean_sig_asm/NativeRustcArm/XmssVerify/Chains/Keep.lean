module

public import NativeRustcArm.XmssVerify.Chains.Exec
public import NativeRustcArm.XmssVerify.Epilogue

/-!
# What the chains keep

Through the chains the frame's invariant, the inputs, the leaf index word at `8`, the chain values'
address at `448`, the leaf index big-endian at `468`, the digits `x` at `2776`, the ends so far `E`
at `4456` and the registers X19, X23, X24, X26 stay (`Keep`). A call that changes only scratch
bytes (`Scratch`: hasher A's `2856 .. 3200`, and `6080 .. 6512`) keeps them (`Keep.of_call`), as
does a block whose writes miss them (`keepOK`, decided on the literal state, `Keep.of_block`) and a
block run in regions of its own that writes two scratch or past-the-ends ranges
(`Keep.of_writes`). A step's position, chain and the chain's index big-endian at `456` (`Pos`).
20 bytes copied by three loads and stores (`copy20`).
-/

namespace NativeRustcArm.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- **What the chains keep**: the frame, the inputs, the leaf index word at `8` and the chain values'
address at `448`, the leaf index big-endian at `468`, the digits `x` at `2776`, the ends so far `E`
at `4456`, X19 hasher A's buffer, X23 the step's address, X24 `136`, X26 hasher A's base. -/
structure Keep (r : Run) (x E : List UInt8) (m : MachineData) : Prop where
  frame : r.Frame m
  inputs : r.Inputs m
  w8 : r.Word32At m 8 r.e
  w448 : r.WordAt m 448 (r.addr 1152)
  be : BytesAt m.dmem (r.off 468) (be32 r.e)
  digits : BytesAt m.dmem (r.off 2776) x
  ends : BytesAt m.dmem (r.off 4456) E
  x19 : Run.RegIs m .X19 (r.off 3056)
  x23 : Run.RegIs m .X23 (r.off 6144)
  x24 : Run.RegIs m .X24 (BitVec.ofNat 64 136)
  x26 : Run.RegIs m .X26 (r.off 2856)

/-- **A step's position**: X27 the position, X28 the chain, the chain's index big-endian at
`456`. -/
structure Pos (r : Run) (m : MachineData) (pos i : Nat) : Prop where
  x27 : Run.RegIs m .X27 (BitVec.ofNat 64 pos)
  x28 : Run.RegIs m .X28 (BitVec.ofNat 64 i)
  rev : BytesAt m.dmem (r.off 456) (be32 i.toUInt32)

/-- The frame's scratch bytes `a .. a + n` the chains' calls change. -/
def Scratch (a n : Nat) : Prop := (2856 ≤ a ∧ a + n ≤ 3200) ∨ (6080 ≤ a ∧ a + n ≤ 6512)

theorem take_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (n : Nat) : BytesAt d a (bs.take n) :=
  BytesAt.left (cs := bs.drop n) (by rwa [List.take_append_drop])

/-- The lengths of the kept bytes. -/
theorem length_kept (r : Run) :
    r.keyMem.length = 40 ∧ (sigMem r.sig).length = 2264 ∧ (be32 r.e).length = 4 ∧
      (wordBytes r.e.toUInt64).length = 8 ∧ (wordBytes (r.addr 1152)).length = 8 :=
  ⟨length_keyMem r, length_sigMem' r, length_be32 _, length_wordBytes _, length_wordBytes _⟩

section
variable {r : Run} [Labels]

/-- **A call changing scratch bytes keeps what the chains keep.** -/
theorem Keep.of_call (hpre : r.Pre) {x E : List UInt8} (hx : x.length = 80)
    (hE : E.length ≤ 1600) {m m' : MachineData} (hK : Keep r x E m) (hS : Saved m m')
    {a n N : Nat} (ha : Scratch a n) (hN : N ≤ hashStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) : Keep r x E m' := by
  have ha' : a + n ≤ 6512 := by unfold Scratch at ha; omega
  have hk : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 456 ∨ (460 ≤ o ∧ o + bs.length ≤ 2856) ∨
      (4456 ≤ o ∧ o + bs.length ≤ 6080) → BytesAt m.dmem (r.off o) bs →
      BytesAt m'.dmem (r.off o) bs := fun ho h ↦
    r.bytesAt_of_call hpre hK.frame (by omega) hN hout (by omega)
      (by unfold Scratch at ha; omega) h
  obtain ⟨l1, l2, l3, l4, l5⟩ := length_kept r
  exact ⟨r.frame_of_call hpre hK.frame hS ha' hN hout,
    ⟨hk (by omega) hK.inputs.1, hk (by omega) hK.inputs.2⟩, hk (by omega) hK.w8,
    hk (by omega) hK.w448, hk (by omega) hK.be, hk (by omega) hK.digits, hk (by omega) hK.ends,
    RegIs.of_saved hS rfl hK.x19, RegIs.of_saved hS rfl hK.x23, RegIs.of_saved hS rfl hK.x24,
    RegIs.of_saved hS rfl hK.x26⟩

/-- A block's literal state keeps what the chains keep: its writes in the frame below the saved
registers and off the kept bytes, SP, X29, X19, X23, X24, X26 as they were. -/
def keepOK (S : SState) : Bool :=
  Run.frameWrites S && Run.noWriteIn S 0 456 && Run.noWriteIn S 460 2396 &&
    Run.noWriteIn S 4456 1624 && S.sp == .ptr 0 0 && S.reg .X29 == some (.ptr 0 6512) &&
    S.reg .X19 == some (.ptr 0 3056) && S.reg .X23 == some (.ptr 0 6144) &&
    S.reg .X24 == some (.lit 136) && S.reg .X26 == some (.ptr 0 2856)

/-- **A block whose writes miss the kept bytes keeps what the chains keep.** -/
theorem Keep.of_block (hpre : r.Pre) {x E : List UInt8} (hx : x.length = 80)
    (hE : E.length ≤ 1600) {m m' : MachineData} (hK : Keep r x E m) {vars : Nat → BitVec 64}
    {S : SState} (hm : Match (r.env m vars) S m') (hwf : (r.env m vars).WF)
    (hok : keepOK S = true) : Keep r x E m' := by
  simp only [keepOK, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hw, n0⟩, n1⟩, n2⟩, hsp⟩, hx29⟩, h19⟩, h23⟩, h24⟩, h26⟩ := hok
  have hk : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 456 ∨ (460 ≤ o ∧ o + bs.length ≤ 2856) ∨
      (4456 ≤ o ∧ o + bs.length ≤ 6080) →
      BytesAt m.dmem (r.off o) bs → BytesAt m'.dmem (r.off o) bs := fun ho h ↦ by
    refine r.bytesAt_kept hpre hm hwf (by omega) h ?_
    rcases ho with ho | ho | ho
    · exact noWriteIn_mono n0 (by omega) (by omega)
    · exact noWriteIn_mono n1 (by omega) (by omega)
    · exact noWriteIn_mono n2 (by omega) (by omega)
  obtain ⟨l1, l2, l3, l4, l5⟩ := length_kept r
  exact ⟨Run.Frame.of_match r hpre hK.frame hm hwf hsp hx29 hw,
    ⟨hk (by omega) hK.inputs.1, hk (by omega) hK.inputs.2⟩, hk (by omega) hK.w8,
    hk (by omega) hK.w448, hk (by omega) hK.be, hk (by omega) hK.digits, hk (by omega) hK.ends,
    regIs_ptr hm h19, regIs_ptr hm h23, regIs_lit hm h24, regIs_ptr hm h26⟩

/-- **A fresh symbolic state for a state of the chains**: the registers `k` and `keptK`. -/
theorem match_frameS (hpre : r.Pre) {x E : List UInt8} {m : MachineData} (hK : Keep r x E m)
    {k : List (XReg × Sym)}
    (hk : AllOf (fun p ↦ (m.regs.getXReg p.1).toBitVec = p.2.eval (r.env m)) k) :
    Match (r.env m) (frameS k) m :=
  r.match_frame hpre hK.frame (known := k ++ keptK) (allOf_append hk
    ⟨known_ptr hK.frame.2.1, known_ptr hK.x19, known_lit hK.x24, known_ptr hK.x26,
      known_ptr hK.x23, trivial⟩)
    trivial trivial trivial

/-- A block that keeps X27 and X28 and does not write the chain's index at `456` keeps a step's
position. -/
theorem Pos.of_block (hpre : r.Pre) {m m' : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hm : Match (r.env m vars) S m') (hwf : (r.env m vars).WF)
    (h27 : S.reg .X27 = some (.reg .X27)) (h28 : S.reg .X28 = some (.reg .X28))
    (hn : Run.noWriteIn S 456 4 = true) {pos i : Nat} (h : Pos r m pos i) : Pos r m' pos i :=
  ⟨regIs_reg hm h27 h.x27, regIs_reg hm h28 h.x28,
    r.bytesAt_kept hpre hm hwf (by rw [length_be32]; omega) h.rev (by rw [length_be32]; exact hn)⟩

/-- A call that changes only scratch bytes keeps a step's position. -/
theorem Pos.of_call (hpre : r.Pre) {m m' : MachineData} (hF : r.Frame m) (hS : Saved m m')
    {a n N : Nat} (ha : Scratch a n) (hN : N ≤ hashStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) {pos i : Nat} (h : Pos r m pos i) :
    Pos r m' pos i :=
  ⟨RegIs.of_saved hS rfl h.x27, RegIs.of_saved hS rfl h.x28,
    r.bytesAt_of_call hpre hF (by unfold Scratch at ha; omega) hN hout (by rw [length_be32]; omega)
      (by rw [length_be32]; unfold Scratch at ha; omega) h.rev⟩

end

/-! ## 20 bytes copied -/

theorem split20 (bs : List UInt8) :
    bs = bs.take 8 ++ ((bs.drop 8).take 8 ++ bs.drop 16) := by
  rw [show bs.drop 16 = (bs.drop 8).drop 8 by rw [List.drop_drop], List.take_append_drop,
    List.take_append_drop]

section
variable [Labels]

/-- **20 bytes copied** between two regions by two 8-byte and one 4-byte loads and stores. -/
theorem copy20 {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    {k : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[k]? = some (b, sz)) {o : Nat}
    (ho : o + 20 ≤ sz) {k' o' : Nat} (hw1 : covers S.mem k o 8 (.load k' o' 8) = true)
    (hw2 : covers S.mem k (o + 8) 8 (.load k' (o' + 8) 8) = true)
    (hw3 : covers S.mem k (o + 16) 4 (.load k' (o' + 16) 4) = true) {bs : List UInt8}
    (hlen : bs.length = 20) (h : BytesAt env.mem0 (env.base k' + BitVec.ofNat 64 o') bs) :
    BytesAt m'.dmem (b + BitVec.ofNat 64 o) bs := by
  have sl : ∀ c n, BytesAt env.mem0 (env.base k' + BitVec.ofNat 64 (o' + c)) ((bs.drop c).take n) :=
    fun c n ↦ by
      have := BytesAt.slice h c n
      rwa [addr_add_add] at this
  have h1 := bytesAt_write_load hm hb (by omega) hw1 (bs := bs.take 8) (by simp [hlen])
    (by native_decide) (by simpa using sl 0 8)
  have h2 := bytesAt_write_load hm hb (by omega) hw2 (bs := (bs.drop 8).take 8) (by simp [hlen])
    (by native_decide) (sl 8 8)
  have h3 := bytesAt_write_load hm hb (by omega) hw3 (bs := bs.drop 16) (by simp [hlen])
    (by native_decide) (by simpa [List.take_of_length_le, hlen] using sl 16 4)
  rw [split20 bs]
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
theorem Keep.of_writes (hpre : r.Pre) {x E : List UInt8} (hx : x.length = 80)
    (hE : E.length ≤ 1600) {m m' : MachineData} (hK : Keep r x E m) {a n a' n' : Nat}
    (hd : Scratch a n ∨ (4456 + E.length ≤ a ∧ a + n ≤ 6512))
    (hd' : Scratch a' n' ∨ (4456 + E.length ≤ a' ∧ a' + n' ≤ 6512))
    (hsp : m'.regs.SP.toBitVec = r.base) (h29 : Run.RegIs m' .X29 (r.off 6512))
    (h19 : m'.regs.getXReg .X19 = m.regs.getXReg .X19)
    (h23 : m'.regs.getXReg .X23 = m.regs.getXReg .X23)
    (h24 : m'.regs.getXReg .X24 = m.regs.getXReg .X24)
    (h26 : m'.regs.getXReg .X26 = m.regs.getXReg .X26)
    (hout : SameOutside m.dmem m'.dmem (fun p ↦ InRange (r.off a) n p ∨ InRange (r.off a') n' p))
    (hk : Kept m.dmem m'.dmem) : Keep r x E m' := by
  unfold Scratch at hd hd'
  have hkb : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 456 ∨
      (460 ≤ o ∧ o + bs.length ≤ 2856) ∨ (4456 ≤ o ∧ o + bs.length ≤ 4456 + E.length) →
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
    ⟨hkb (by omega) hK.inputs.1, hkb (by omega) hK.inputs.2⟩, hkb (by omega) hK.w8,
    hkb (by omega) hK.w448, hkb (by omega) hK.be, hkb (by omega) hK.digits,
    hkb (by omega) hK.ends, hreg h19 hK.x19, hreg h23 hK.x23, hreg h24 hK.x24,
    hreg h26 hK.x26⟩

omit [Labels] in
/-- The ends so far, appended to. -/
theorem Keep.extend {x E e : List UInt8} {m : MachineData} (hK : Keep r x E m)
    (h : BytesAt m.dmem (r.off 4456) (E ++ e)) : Keep r x (E ++ e) m :=
  { hK with ends := h }

end

end

end NativeRustcArm.XmssVerifyProof.Chains
