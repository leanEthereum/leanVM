module

public import X86.Pilot.STETurnA

/-!
# `Hints::extend`: a turn's append, the points between its calls

`P53`: back from `grow_amortized` (room for the entries, `Room`); `P38`: back from `memcpy` (the entries' headers
copied); `Done`: the return or the next turn. `ret_of`: the return from the hints after the last turn; `len_k`: the
stream's length plus the entries far from overflow.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Model X86.Pilot.STHPush X86.Pilot.STKAt X86.Code.F.Extend_1a6ad599

@[expose] public section

def gaL : Label :=
  "_RNvMs8_NtCsaWpKMZoDXGk_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCsfS5akGJsFWA_8verifier"

variable [AllocModel] (K : Nat) (o : BitVec 64) (hs os : List Strm)

/-- The return or the next turn. -/
def Done [XHostV] (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop :=
  Ret K o hs os m st ∨ Inv K o hs os k m (t + 1) st

/-- **Back from `grow_amortized`** in turn `t`, from the point `d` after `Hints::stream`. -/
structure P53 [XHostV] (k : Nat) (m : MachineData) (t i : Nat) (d : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 53)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbx : st.data.regs.get64 .rbx = opOf m
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (48 * t)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (48 * os.length)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (kOf os t)
  r13 : st.data.regs.get64 .r13 = ptrAt d (sA d o t)
  r15 : st.data.regs.get64 .r15 = sA d (selfOf m) i
  rax : st.data.regs.get64 .rax = BitVec.allOnes 64
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  ah : AH K o hs os m t i d
  room : Room (sA d (selfOf m) i) (kOf os t) d st.data.dmem (InRange (W K m) (stack + K))
  pos : 0 < kOf os t

/-- **Back from `memcpy`** in turn `t`, from the point `d` after `Hints::stream`. -/
structure P38 [XHostV] (k : Nat) (m : MachineData) (t i : Nat) (d : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 38)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbx : st.data.regs.get64 .rbx = opOf m
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (48 * t)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (48 * os.length)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (kOf os t)
  r15 : st.data.regs.get64 .r15 = sA d (selfOf m) i
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  ah : AH K o hs os m t i d
  mc : ∃ d1, Room (sA d (selfOf m) i) (kOf os t) d d1 (InRange (W K m) (stack + K)) ∧
    (∀ u < 24 * kOf os t, st.data.dmem.get? (ptrAt d1 (sA d (selfOf m) i) +
      BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i)) + BitVec.ofNat 64 u) =
      d1.get? (ptrAt d1 (sA d o t) + BitVec.ofNat 64 u)) ∧
    SameOutside d1 st.data.dmem (fun a => InRange (ptrAt d1 (sA d (selfOf m) i) +
      BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i))) (24 * kOf os t) a ∨ InRange (W K m) (stack + K) a) ∧
    Kept d1 st.data.dmem

variable {K o hs os}

/-- **The return** from the hints after the last turn. -/
theorem ret_of [XHostV] {m : MachineData} {t : Nat} {st : MachineState} (heq : t + 1 = os.length)
    (hx : HSx K o hs os m (hExt hs (os.take (t + 1))) (oAt os (t + 1)) st.data.dmem) (hpc : st.pc = retOf m)
    (hsp : rspOf st.data = rspOf m + 8#64) (hcs : ∀ r, calleeSaved r = true → reg st.data r = reg m r)
    (hdf : st.data.df = m.df) : Ret K o hs os m st := by
  rw [heq, oAt_len, List.take_length] at hx
  exact ⟨hpc, hsp, post_of hx hcs hdf⟩

/-- The stream's length plus the entries: below `2 ^ 32`. -/
theorem len_k {m : MachineData} {t i : Nat} {d : DataMem} (hp : Pre K o hs os m) (ha : AH K o hs os m t i d) :
    lenAt d (sA d (selfOf m) i) + kOf os t < 2 ^ 32 := by
  obtain ⟨-, -, hent⟩ := hintsAt_iff.mp ha.hx.self
  obtain ⟨-, -, yst⟩ := hent i ha.hi
  have hl : lenAt d (sA d (selfOf m) i) = ((H1 hs os t)[i]'ha.hi).2.length := yst.2.1
  have h1 := le_cs (hs := appI (H1 hs os t) i (os.getD t ([], [])).2) (i := i) (by rw [appI_length]; exact ha.hi)
  rw [appI_cnt _ ha.hi, ← ha.app, getD_eq ha.ht, ← hExt_succ hs os ha.ht, hExt_cs] at h1
  have h2 := cs_take os (t + 1)
  have h3 := hp.fit.2.2.2.2
  unfold kOf
  rw [hl, getD_eq ha.ht]
  simp only [List.length_append] at h1
  unfold cs at h1 h2
  omega

end

end X86.Pilot.STE
