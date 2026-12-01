module

public import X86.Pilot.STETurnB4

/-!
# `Hints::extend`: a turn's append, the copy's setup

`P30`: at the copy's setup (directive 30): room for the entries (`Room`), RSI the stream's length. `p53_of`: back from
`grow_amortized`, `P53` from its postcondition.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Model X86.Pilot.STHPush X86.Pilot.STKAt

@[expose] public section

variable [AllocModel] (K : Nat) (o : BitVec 64) (hs os : List Strm)

/-- **At the copy's setup** in turn `t`, from the point `d` after `Hints::stream`. -/
structure P30 [XHostV] (k : Nat) (m : MachineData) (t i : Nat) (d : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 30)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbx : st.data.regs.get64 .rbx = opOf m
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (48 * t)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (48 * os.length)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (kOf os t)
  r13 : st.data.regs.get64 .r13 = ptrAt d (sA d o t)
  r15 : st.data.regs.get64 .r15 = sA d (selfOf m) i
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (lenAt d (sA d (selfOf m) i))
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  ah : AH K o hs os m t i d
  room : Room (sA d (selfOf m) i) (kOf os t) d st.data.dmem (InRange (W K m) (stack + K))
  pos : 0 < kOf os t

variable {K o hs os}

/-- **Back from `grow_amortized`.** -/
theorem p53_of [XHostV] (hsz : 0 < size) (hK : 344 ≤ K) {k : Nat} {m : MachineData} {t i : Nat} {d : DataMem}
    (hp : Pre K o hs os m) (ha : AH K o hs os m t i d) {st1 st2 : MachineState}
    (hd : SameOutside d st1.data.dmem (InRange (W K m) (stack + K))) (hk : Kept d st1.data.dmem)
    (hsf : GrowAmortized.selfOf st1.data = sA d (selfOf m) i)
    (hl : GrowAmortized.lenOf st1.data = lenAt d (sA d (selfOf m) i))
    (had : GrowAmortized.addOf st1.data = kOf os t) (he : GrowAmortized.elemOf st1.data = 24)
    (hsp1 : rspOf st1.data = B m) (h12 : reg st1.data .r12 = BitVec.ofNat 64 (kOf os t))
    (h13 : reg st1.data .r13 = ptrAt d (sA d o t)) (h15 : reg st1.data .r15 = sA d (selfOf m) i)
    (hbx : reg st1.data .rbx = opOf m) (h14 : reg st1.data .r14 = BitVec.ofNat 64 (48 * t))
    (hbp : reg st1.data .rbp = BitVec.ofNat 64 (48 * os.length)) (hw1 : WordsAt st1.data.dmem (B m) (ws m))
    (hdf1 : st1.data.df = m.df)
    (hc : capAt d (sA d (selfOf m) i) < lenAt d (sA d (selfOf m) i) + kOf os t)
    (hcap : GrowAmortized.capOf st1.data = capAt d (sA d (selfOf m) i))
    (hpc2 : st2.pc = Host.addrOf (k + 53)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hq : GrowAmortized.PostNN st1.data st2.data) : P53 K o hs os k m t i d st2 := by
  have g := ag_of hsz hp ha
  have hsv := hq.1.2.2
  have hfit : GrowAmortized.newCap st1.data * 24 < 2 ^ 63 := by
    have := gr_fit hp ha hc
    unfold GrowAmortized.newCap
    rw [hcap, hl, had, he]
    omega
  have hW : ∀ q, InRange (GrowAmortized.W st1.data) (stack + 200) q → InRange (W K m) (stack + K) q :=
    fun q h => gr_win hK hp hsp1 (by omega) h
  exact ⟨hpc2, by rw [hsp2, hsp1], (hsv.1 .rbx rfl).trans hbx, (hsv.1 .r14 rfl).trans h14,
    (hsv.1 .rbp rfl).trans hbp, (hsv.1 .r12 rfl).trans h12, (hsv.1 .r13 rfl).trans h13, (hsv.1 .r15 rfl).trans h15,
    hq.2, words_grow hK hp ha g hd hk hsf he hsp1 hw1 hq, hsv.2.2.trans hdf1, ha,
    room_grow g hd hk hsf hl had he hW hfit hq, by have := g.yv.le; omega⟩

end

end X86.Pilot.STE
