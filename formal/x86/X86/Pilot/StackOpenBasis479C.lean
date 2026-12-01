module

public import X86.Pilot.StackOpenBasis479Defs
public import X86.Pilot.StackOpenBasis353C
public import X86.Pilot.StackOpenBasisKitW
public import X86.Pilot.StackOpenWalksO
public import X86.Pilot.NewCall0XChKit

/-!
# `stack_open::open`'s basis: the walk to claim `c`'s rows' `eq_part` (`walk479`)

Walk `StackOpenWalksO.w479` (`lambda_c` from the powers' element, region 1: frame 8 its low word, R15 its high word)
to cut 486, then `w486c` (a point claim: its slot and its `StackClaim`) or `w486o` (the OOD claim at frame 1056) to the
call. `C479` is the machine at the call: RDI frame 688, RSI:RDX the point, RCX the offset, R8:R9 `lane_vars..log_n`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksO X86.Code.F.Stack_open_open_f2283302 X86.Pilot.StackOpenHead
  X86.Pilot.StackOpenBasis309

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- Claim `c`'s `lambda` in the powers' block: `16 (p + c)` bytes in. -/
def lamP (m : MachineData) (d : DataMem) (c : Nat) : BitVec 64 := at' (ptrAt d (at' (B m) 1128)) (16 * (nPts m + c))

/-- **The machine at claim `c`'s rows' `eq_part` call.** -/
structure C479 (K : Nat) (m : MachineData) (c : Nat) (st : MachineState) (d : MachineData) : Prop where
  rsp : rspOf d = G m + BitVec.ofNat 64 24
  rdi : reg d .rdi = at' (B m) 688
  rsi : reg d .rsi = ptrAt m.dmem (clE m c)
  rdx : reg d .rdx = word m.dmem (at' (clE m c) 16)
  rcx : reg d .rcx = word m.dmem (at' (clE m c) 24)
  r8 : reg d .r8 = BitVec.ofNat 64 (lvOf m)
  r9 : reg d .r9 = BitVec.ofNat 64 (logN m)
  r15 : reg d .r15 = word st.data.dmem (at' (lamP m st.data.dmem c) 8)
  cf : CallFrame (mE m) (B m) (svWs m) d
  kp : Kept st.data.dmem d.dmem
  fb : SameOutside st.data.dmem d.dmem fun q =>
    InRange (G m + BitVec.ofNat 64 24) 8 q ∨ InRange (G m + BitVec.ofNat 64 40) 8 q ∨
      InRange (G m + BitVec.ofNat 64 88) 8 q
  w8 : word d.dmem (at' (B m) 8) = word st.data.dmem (lamP m st.data.dmem c)
  w56 : word d.dmem (at' (B m) 56) = BitVec.ofNat 64 c
  df : d.df = st.data.df

/-- A stack byte is data memory in the erased entry. -/
theorem stk_mE {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {q : BitVec 64}
    (hs : InRange (Stack K m).1 (Stack K m).2 q) : ((mE m).dmem.get? q).isSome := by
  have hx : ¬OutX m q := fun hx => by
    have := hpre.stkX q hs
    exact hx.elim this.1 this.2
  rw [mE_out hx]
  exact stack_some hpre hs

/-- **Claim `c`'s `lambda`'s bytes**: mapped, not wrapping, none in the erased entry, apart from the registry. -/
theorem lam_blk {C : Callees} {K : Nat} {m : MachineData} {lam : V} {phi : List V} {st : MachineState}
    (fx : FixB C K m lam phi st) {c : Nat} (hc : c < clN m + 1) :
    Mapped st.data.dmem (lamP m st.data.dmem c) 16 ∧ NoWrap (lamP m st.data.dmem c) 16 ∧
      (∀ q, InRange (lamP m st.data.dmem c) 16 q → (mE m).dmem.get? q = none) ∧
      Apart (lamP m st.data.dmem c) 16 base size := by
  have hl : lenAt st.data.dmem (at' (B m) 1128) = nPts m + (clN m + 1) := by
    have := congrArg List.length fx.lams
    simp only [vecE, esAt, lamsOf, powersE, List.length_map, List.length_range, claimsOf_len, ringOf_len] at this
    exact this
  have hle := fx.lamO.vec.le
  have h0 : capAt st.data.dmem (at' (B m) 1128) ≠ 0 := by omega
  obtain ⟨-, -, oM, oN, oA, -⟩ := fx.lamO.vec.own h0
  have ho : 16 * (nPts m + c) + 16 ≤ capAt st.data.dmem (at' (B m) 1128) * 16 := by omega
  refine ⟨oM.shift ho, nw_sub oN ho, fun q hq => fx.lamO.fr h0 q (inR_shift hq ho), apart_sub oA oN ho⟩

/-- A walk's write `[o, e)` of the frame region is a range from `G`. -/
theorem inR_G {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {o e : Nat} (he : e ≤ 5456)
    {q : BitVec 64} (h1 : (G m).toNat + o ≤ q.toNat) (h2 : q.toNat < (G m).toNat + e) :
    InRange (G m + BitVec.ofNat 64 o) (e - o) q := by
  obtain ⟨-, hG, -, -, h0, h8⟩ := geo hpre
  rw [inRange_add_iff (by omega)]
  omega

/-- **Cut 486**: `lambda_c` loaded (R15 its high word, frame 8 its low word), RDX `c`. -/
structure D486 (K k : Nat) (m : MachineData) (c : Nat) (st st1 : MachineState) : Prop where
  pc : st1.pc = Host.addrOf (k + 486)
  rsp : st1.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32
  rdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 c
  r15 : st1.data.regs.get64 .r15 = word st.data.dmem (at' (lamP m st.data.dmem c) 8)
  w8 : word st1.data.dmem (G m + BitVec.ofNat 64 40) = word st.data.dmem (lamP m st.data.dmem c)
  kp : Kept st.data.dmem st1.data.dmem
  fS : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 40) 8)
  cf : CallFrame (mE m) (B m) (svWs m) st1.data
  df : st1.data.df = st.data.df

/-- Frame 8's bytes are the stack's. -/
theorem stk40 {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {q : BitVec 64}
    (h : InRange (G m + BitVec.ofNat 64 40) 8 q) : InStk K m q :=
  stkR hpre (o := 8) (n := 8) (by decide) (by rw [aG hpre]; exact h)

/-- The frame words outside 8 to 16 at cut 486 are as at cut 479. -/
theorem D486.word {K k : Nat} {C : Callees} {m : MachineData} (hpre : Pre C K m) {c : Nat} {st st1 : MachineState}
    (d : D486 K k m c st st1) {o : Nat} (h1 : o + 8 ≤ 5424) (h2 : o + 8 ≤ 8 ∨ 16 ≤ o) :
    word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := by
  obtain ⟨-, hG, -, -, h0, h8⟩ := geo hpre
  obtain ⟨-, fN, -⟩ := frameP hpre (o := o) (n := 8) h1 (by decide)
  have e := frame_nat' hpre (o := o) (by omega)
  refine word_congr fun j hj => d.fS _ fun h => ?_
  have hj' := inRange_add fN hj
  rw [inRange_iff fN, e] at hj'
  rw [inRange_add_iff (by omega)] at h
  omega

/-- What the second walk keeps and writes, to `C479`. -/
theorem c479_of {C : Callees} {K k : Nat} {m : MachineData} (hpre : Pre C K m) {c : Nat}
    {st st1 st2 : MachineState} (d : D486 K k m c st st1)
    (hf2 : SameOutside st1.data.dmem st2.data.dmem fun q => ∃ p ∈ [((0 : Nat), (24 : Nat), (32 : Nat)), (0, 88, 96)],
      (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2)
    (hk2 : Kept st1.data.dmem st2.data.dmem) (hdf : st2.data.df = st1.data.df)
    (hsp : rspOf st2.data = G m + BitVec.ofNat 64 24)
    (h56 : word st2.data.dmem (G m + BitVec.ofNat 64 88) = BitVec.ofNat 64 c)
    (hr15 : st2.data.regs.get64 .r15 = st1.data.regs.get64 .r15)
    (rdi : reg st2.data .rdi = at' (B m) 688) (rsi : reg st2.data .rsi = ptrAt m.dmem (clE m c))
    (rdx : reg st2.data .rdx = word m.dmem (at' (clE m c) 16))
    (rcx : reg st2.data .rcx = word m.dmem (at' (clE m c) 24))
    (r8 : reg st2.data .r8 = BitVec.ofNat 64 (lvOf m)) (r9 : reg st2.data .r9 = BitVec.ofNat 64 (logN m)) :
    C479 K m c st st2.data := by
  have hf2' : SameOutside st1.data.dmem st2.data.dmem fun q =>
      InRange (G m + BitVec.ofNat 64 24) 8 q ∨ InRange (G m + BitVec.ofNat 64 88) 8 q := fun q h =>
    hf2 q fun ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact h (.inl (inR_G hpre (o := 24) (e := 32) (by decide) h1 h2))
      · exact h (.inr (inR_G hpre (o := 88) (e := 96) (by decide) h1 h2))
  have hcf := cf_keepG hpre d.cf hf2 (by decide) hdf hk2
  have w40 : word st2.data.dmem (G m + BitVec.ofNat 64 40) = word st1.data.dmem (G m + BitVec.ofNat 64 40) := by
    obtain ⟨-, hG, -, -, h0, h8⟩ := geo hpre
    refine word_congr fun j hj => hf2' _ fun h => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases h with h | h <;> rw [inRange_add_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h <;> omega
  refine ⟨hsp, rdi, rsi, rdx, rcx, r8, r9, hr15.trans d.r15, hcf, d.kp.trans hk2, fun q h =>
    (hf2' q fun h' => h (h'.elim .inl fun h'' => .inr (.inr h''))).trans (d.fS q fun h' => h (.inr (.inl h'))),
    ?_, ?_, hdf.trans d.df⟩
  · rw [aG hpre]; exact w40.trans d.w8
  · rw [aG hpre]; exact h56

end

end

end X86.Pilot.StackOpenBasis
