module

public import X86.Pilot.NC7Round2
public import X86.Pilot.NC7Leaves

/-!
# `New_call_7`: χ (446 to 484)

`q446` (lane `l`'s head: `along(64 l, 1)` and `along(64 l, 2)` by two calls, the neighbours' rows of `u`), `q469`
(the word turn: the state's word `512 l + j` is `chi` of `u`), `q477` (the lane's end: the next lane, or 484 with
R10 the round, `I484`), joined by `qj` and `ql`.
-/

namespace X86.Pilot.NC7Round7

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps12
  X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps23 X86.Pilot.NC7Leaves X86.Pilot.NC7Round1 X86.Pilot.NC7Round2

@[expose] public section

variable [XHostV] [AllocModel]

/-- `along`'s symbol. -/
def alongL : Label := "_RNvNtCs115nMNGgPDe_17stable_keccak_gkr7kernels5along"

/-- **χ, the lane's end** (477): lanes through `l` written. -/
structure Q477 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r l : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 477)
  rb : RB m g sP uP oP r st.data
  l25 : l < 25
  r15 : reg st.data .r15 = BitVec.ofNat 64 (l + 1)
  rbx : reg st.data .rbx = uP + BitVec.ofNat 64 (4096 * l)
  rbp : reg st.data .rbp = sP + BitVec.ofNat 64 (4096 * l)
  u : UDone m g uP r st.data.dmem
  cv : ChiAt m g sP r (l + 1) 0 st.data.dmem

/-- **χ done** (484): R10 the round, `u` complete, every state word χ of `u`. -/
structure I484 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 484)
  rb : RB m g sP uP oP r st.data
  r10 : reg st.data .r10 = BitVec.ofNat 64 r
  u : UDone m g uP r st.data.dmem
  cv : ∀ k < 12800, word st.data.dmem (sP + BitVec.ofNat 64 (8 * k)) = chi (linear (stateAt (inpOf m) g (r - 1))) k

omit [XHostV] [AllocModel] in
theorem along_eq {l : Nat} (c : Nat) : Along.along (64 * l) c = 64 * ((l % 5 + c) % 5 + 5 * (l / 5)) := by
  unfold Along.along
  rw [show 64 * l / 64 = l by omega, show 64 * l % 64 = 0 by omega, Nat.add_zero]

omit [XHostV] [AllocModel] in
theorem cntL_ne [Labels] {E : Env} {x : Sym} {a c d : Nat}
    (h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit d) x) (.lit c))).eval E = true)
    (hx : x.eval E = BitVec.ofNat 64 a) : d + a ≠ c := by
  have h1 := NC7Conds.toNat_ne (NC7Conds.neq_t h)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

omit [XHostV] [AllocModel] in
theorem cntL_eq [Labels] {E : Env} {x : Sym} {a c d : Nat}
    (h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit d) x) (.lit c))).eval E = false)
    (hx : x.eval E = BitVec.ofNat 64 a) (ha : d + a < 2 ^ 64) (hc : c < 2 ^ 64) : d + a = c := by
  have h1 := congrArg BitVec.toNat (NC7Conds.neq_f h)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

/-- A word of a block allocated since the entry, through a change at one frame range. -/
theorem blk_wordF {m : MachineData} (hP : Pre m) {d d' : DataMem} {p : BitVec 64} {n : Nat} (hb : Blk m d p n)
    {lo len : Nat} (hf : SameOutside d d' (InRange (G m + BitVec.ofNat 64 lo) len)) (hle : lo + len ≤ 41712)
    {j : Nat} (hj : 8 * j + 8 ≤ n) : word d' (p + BitVec.ofNat 64 (8 * j)) = word d (p + BitVec.ofNat 64 (8 * j)) :=
  blk_word hP hb hf (fun _ h => fr_in0 hP h hle) hj

omit [XHostV] [AllocModel] in
theorem toN64 {n : Nat} (h : n < 1537) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  omega

omit [XHostV] [AllocModel] in
theorem notIn_blk7 {p : BitVec 64} {n : Nat} (hnw : NoWrap p n) {o len a : Nat} (h0 : 0 < len) (h1 : o + len ≤ n)
    (h2 : a < n) (h : a < o ∨ o + len ≤ a) : ¬InRange (p + BitVec.ofNat 64 o) len (p + BitVec.ofNat 64 a) := by
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHostV] [AllocModel] in
theorem litadd_val [Labels] {E : Env} {x : Sym} {a d : Nat} (hx : x.eval E = BitVec.ofNat 64 a) :
    (Sym.bin .add .W64 (.lit d) x).eval E = BitVec.ofNat 64 (d + a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end

end X86.Pilot.NC7Round7
