module

public import X86.Pilot.STEInv7
public import X86.Pilot.STEWalks
public import X86.Cfg.Tac2
public meta import X86.Code.F.Extend_1a6ad599
public meta import X86.Sym

/-!
# `Hints::extend`: the loop's invariant, the entry

The frame is `B m = R 64 m`, 72 bytes up to the return address's end: the call slot, `self` at 8, the pushes, the
return address (`ws`). `Inv k m t st`: at the loop head (directive 15) before turn `t`: the registers, the frame's
words, the hints after `t` turns (`HSx`). `entry`: `w0` to the return (no streams) or turn 0.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Model X86.Pilot.STHPush X86.Pilot.STKAt X86.Code.F.Extend_1a6ad599

@[expose] public section

/-- The frame. -/
def B (m : MachineData) : BitVec 64 := R 64 m

/-- The caller's words: `self`, the pushes, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(8, selfOf m), (16, reg m .rbx), (24, reg m .r12), (32, reg m .r13), (40, reg m .r14), (48, reg m .r15),
    (56, reg m .rbp), (64, word m.dmem (rspOf m))]

variable [AllocModel] (K : Nat) (o : BitVec 64) (hs os : List Strm)

/-- **At the loop head before turn `t`.** -/
structure Inv [XHostV] (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 15)
  lt : t < os.length
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbx : st.data.regs.get64 .rbx = opOf m
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (48 * t)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (48 * os.length)
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  hx : HSx K o hs os m (hExt hs (os.take t)) (oAt os t) st.data.dmem

/-- The return with the postcondition. -/
def Ret [XHostV] (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post K o hs os m st.data

variable {K o hs os}

omit [AllocModel] in
theorem b64 (m : MachineData) : B m + BitVec.ofNat 64 64 = rspOf m := r_add 64 m

omit [AllocModel] in
theorem b72 (m : MachineData) : B m + BitVec.ofNat 64 72 = rspOf m + 8#64 := by
  rw [show BitVec.ofNat 64 72 = BitVec.ofNat 64 64 + 8#64 from rfl, ← BitVec.add_assoc, b64]

section
variable {m : MachineData}

/-- The frame: in the window, data memory at every step, not wrapping. -/
theorem frame_ok (hK : 344 ≤ K) (hp : Pre K o hs os m) {H O : List Strm} {d : DataMem}
    (hx : HSx K o hs os m H O d) : Mapped d (B m) 72 ∧ NoWrap (B m) 72 := by
  obtain ⟨g1, g2, g3, g4⟩ := geoW hK hp
  exact sub_ok (winM hp hx) hp.stk.wNw (by unfold B; omega) (by unfold B; omega)

/-- A byte of the frame below the return address lies in the window. -/
theorem frame_win (hK : 344 ≤ K) (hp : Pre K o hs os m) {q : BitVec 64} {lo hi : Nat} (hh : hi ≤ 64)
    (h1 : (B m).toNat + lo ≤ q.toNat) (h2 : q.toNat < (B m).toNat + hi) : InRange (W K m) (stack + K) q := by
  obtain ⟨g1, g2, g3, g4⟩ := geoW hK hp
  rw [inRange_iff (by omega)]
  unfold B at h1 h2
  omega

theorem rdx_eq (hp : Pre K o hs os m) : m.regs.get64 .rdx = BitVec.ofNat 64 os.length := by
  have h := hp.on
  rw [(hintsAt_iff.mp hp.other).2.1] at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, h]
  exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm

omit [AllocModel] in
theorem rbp_eval (n : Nat) :
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (48 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Width.bits,
    Nat.reducePow, shiftCount]
  have hc : (BitVec.toNat (low Width.W8 (4#64)) &&& shiftMask Width.W64) = 4 := by decide
  rw [hc, Nat.shiftLeft_eq]
  omega

variable [XHostV]

/-- **The entry**: no streams, the return; else turn 0. -/
theorem entry (hsz : 0 < size) (hK : 344 ≤ K) {k : Nat} (hp' : Placed code k) (hp : Pre K o hs os m) :
    Eventually stepX (fun st => Ret K o hs os m st ∨ Inv K o hs os k m 0 st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g1, g2, g3, g4⟩ := geoW hK hp
  have hx0 := hsx_init hp
  have mF := frame_ok hK hp hx0
  have hB : (B m).toNat = (rspOf m).toNat - 64 := g4
  have hrsp : rspOf m = B m + BitVec.ofNat 64 64 := (b64 m).symm
  have hdx := rdx_eq hp
  have hl32 : os.length < 2 ^ 32 := by have := hp.fit.1; omega
  let E := Env.ofMachine m [(B m, 72)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [mF] []
  have hm : Match E S0 m := by match_with using [S0] [hrsp] []
  ok_split w0_ok with c0 k0 sp0 a8 a16 a24 a32 a40 a48 a56 ww0 rg0 k1 bx1 dx1 bp1 sp1 r141 b8 b16 b24 b32 b40 b48
    b56 ww1 rg1
  walk_open hp' w0 hwf rfl hm [] [] as st1 hm1 hc1 hpc1
  · -- no streams: the return
    have hn : os.length = 0 := by leaf_only hc1 [hdx, BitVec.and_self] [hl32]
    have hf : SameOutside m.dmem st1.data.dmem (InRange (W K m) (stack + K)) :=
      (frR hm1 hwf ww0 (r := 0) rfl rfl).mono fun q ⟨p, hp1, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1
        subst hp1
        exact frame_win hK hp (lo := 8) (hi := 64) (by decide) h1 h2
    have hx1 := hsx_win hsz hp hx0 hf (hm1.kept hwf)
    obtain rfl : os = [] := List.eq_nil_of_length_eq_zero hn
    refine .done _ (.inl ⟨exit_ret (r := 0) (o := 64) rfl mF.1 (by decide) (by rw [b64]) hpc1,
      exit_rsp hm1 (r := 0) rfl sp0 (b72 m), post_of hx1 (fun q hq => reg_all hm1 w0_ks (calleeSaved_mem hq))
      hm1.df⟩)
  · -- turn 0
    have hn : os.length ≠ 0 := by leaf_only hc1 [hdx, BitVec.and_self] [hl32]
    have hf : SameOutside m.dmem st1.data.dmem (InRange (W K m) (stack + K)) :=
      (frR hm1 hwf ww1 (r := 0) rfl rfl).mono fun q ⟨p, hp1, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1
        subst hp1
        exact frame_win hK hp (lo := 8) (hi := 64) (by decide) h1 h2
    have hx1 := hsx_win hsz hp hx0 hf (hm1.kept hwf)
    have hw : ∀ o', o' + 8 ≤ 72 → word st1.data.dmem (B m + BitVec.ofNat 64 o') = (loadSym w0.S1.mem 0 o' 8).eval E :=
      fun o' ho => hm1.word hwf (r := 0) (sz := 72) (by rw [rg1]; rfl) rfl ho
    refine .done _ (.inr ⟨hpc1, by omega, by reg_fast [] [], (reg_of hm1 bx1).trans rfl, ?_, ?_, fun p hp1 => ?_,
      hm1.df, by rw [show hExt hs (os.take 0) = hs from rfl, oAt_zero]; exact hx1⟩)
    · rw [reg_of hm1 r141]
      rfl
    · rw [reg_of hm1 bp1]
      show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (m.regs.get64 .rdx) (BitVec.ofNat 64 4))
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (m.regs.get64 .rdx) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 2)) = _
      rw [hdx]
      exact rbp_eval _
    · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp1
      rcases hp1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hw 8 (by decide)).trans (by rw [b8]; rfl)
      · exact (hw 16 (by decide)).trans (by rw [b16]; rfl)
      · exact (hw 24 (by decide)).trans (by rw [b24]; rfl)
      · exact (hw 32 (by decide)).trans (by rw [b32]; rfl)
      · exact (hw 40 (by decide)).trans (by rw [b40]; rfl)
      · exact (hw 48 (by decide)).trans (by rw [b48]; rfl)
      · exact (hw 56 (by decide)).trans (by rw [b56]; rfl)
      · show word st1.data.dmem (B m + BitVec.ofNat 64 64) = word m.dmem (rspOf m)
        rw [b64]
        refine word_congr fun j hj => hf _ fun h => ?_
        rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by have := mF.2; unfold NoWrap at this; omega)] at h
        omega

end

end

end X86.Pilot.STE
