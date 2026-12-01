module

public import X86.Pilot.AHxBdCall

/-!
# `apply_hint`, arms 9 and 10: the shared tail's cut and kit

`H564`: the machine at `.L_50` (directive 564) with `bits_base`'s arguments set: RSP 24 into `R 240` (two pushes of
`what` below the arm's RSP), the result slot at 104, `fp` in R8, `bits`' tag in R9, its offset, the word (low at 72,
high at 64) and `nbits` in the frame, the caller's words (`ws32`, the frame's words 32 further into `R 240`), and a
machine `a` with the arm's RSP whose `Mem` facts hold (`MemAt N`), memory changed since only in the arm's window.
-/

namespace X86.Pilot.AHxBd

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv
open X86.Pilot.PBits (MemAt WinN putsF)
open X86.Pilot.AHxLimb (N)

@[expose] public section

/-- The caller's words in `R 240`. -/
def ws32 (m : MachineData) : List (Nat × BitVec 64) :=
  [(192, reg m .rbx), (200, reg m .r12), (208, reg m .r13), (216, reg m .r14), (224, reg m .r15), (232, reg m .rbp),
    (240, word m.dmem (rspOf m))]

theorem r32 (m : MachineData) (o : Nat) : R 240 m + BitVec.ofNat 64 (o + 32) = R 208 m + BitVec.ofNat 64 o := by
  unfold R
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf m).isLt
  omega

theorem cf32 {m d : MachineData} (h : CallFrame m (R 208 m) (ApplyHint.ws m) d) :
    CallFrame m (R 240 m) (ws32 m) d := by
  refine ⟨fun p hp => ?_, h.df, h.kept⟩
  have hw : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ ApplyHint.ws m →
      word d.dmem (R 240 m + BitVec.ofNat 64 (o + 32)) = v :=
    fun hm => by rw [r32]; exact h.words (_, _) hm
  simp only [ws32, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hw (by simp [ApplyHint.ws])

/-- A `u32` stored as a word, read as 4 bytes. -/
theorem wordN4_of_word {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {v : Nat} (hv : v < 2 ^ 32)
    (h : word d a = BitVec.ofNat 64 v) : wordN d a 4 = BitVec.ofNat 64 v := by
  have h1 := X86.Sym.loadInt_of_get? d a 4 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i (by omega))
    rw [hb]
    rfl
  have b0 := byteOf_word hm h (i := 0) (by decide)
  have b1 := byteOf_word hm h (i := 1) (by decide)
  have b2 := byteOf_word hm h (i := 2) (by decide)
  have b3 := byteOf_word hm h (i := 3) (by decide)
  have u : ∀ x : Nat, (UInt8.ofNat x).toNat = x % 256 := fun x => by simp
  unfold wordN
  rw [h1, show List.range 4 = [0, 1, 2, 3] from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [List.map_cons, List.map_nil, X86.Sym.ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast,
    Nat.ofBytes, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat, b0, b1, b2, b3, u]
  omega

section
variable [AllocModel] [XHostV]

/-- **At `.L_50`**: see the module doc. -/
structure H564 (k : Nat) (m a : MachineData) (lo hi nb off tg : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 564)
  rsp : rspOf st.data = R 240 m + BitVec.ofNat 64 24
  rdi : reg st.data .rdi = R 240 m + BitVec.ofNat 64 104
  r15 : reg st.data .r15 = R 240 m + BitVec.ofNat 64 104
  r8 : reg st.data .r8 = BitVec.ofNat 64 (fpOf m)
  r9 : reg st.data .r9 = tg
  rbp : reg st.data .rbp = MOf m
  w56 : word st.data.dmem (R 240 m + BitVec.ofNat 64 56) = off
  w64 : word st.data.dmem (R 240 m + BitVec.ofNat 64 64) = hi
  w72 : word st.data.dmem (R 240 m + BitVec.ofNat 64 72) = lo
  w88 : word st.data.dmem (R 240 m + BitVec.ofNat 64 88) = nb
  cf : CallFrame m (R 240 m) (ws32 m) st.data
  ma : MemAt N a (MOf m)
  ra : rspOf a = rspOf m
  fa : SameOutside a.dmem st.data.dmem (WinN N m)
  ka : Kept a.dmem st.data.dmem
  df0 : m.df = false

end

section
variable [AllocModel] {m a : MachineData} {M : BitVec 64}

/-- The stack below the arm as numbers. -/
theorem g240 (h : MemAt N a M) (ra : rspOf a = rspOf m) :
    (R 240 m).toNat = (rspOf m).toNat - 240 ∧ (W N m).toNat = (rspOf m).toNat - (stack + N) ∧
      stack + N ≤ (rspOf m).toNat ∧ (W N m).toNat + (stack + N + 8) ≤ 2 ^ 64 ∧ N = 4296 := by
  have hs := h.stk
  have hsp := hs.sp
  have w := hs.wNw
  unfold NoWrap at w
  obtain ⟨h1, -⟩ := hs.nat
  have eW : W N a = W N m := by unfold W; rw [ra]
  rw [eW] at h1 w
  rw [ra] at hsp h1
  have hc : N = 4296 := rfl
  exact ⟨toNat_below (by omega_only [hsp, hc]), h1, hsp, w, hc⟩

theorem winEq (ra : rspOf a = rspOf m) : WinN N a = WinN N m := by
  funext q; unfold WinN W; rw [ra]

/-- A byte of `R 240` is a byte of the arm's window. -/
theorem win240 (h : MemAt N a M) (ra : rspOf a = rspOf m) {t : Nat} (ht : t < 248) :
    WinN N m (R 240 m + BitVec.ofNat 64 t) := by
  obtain ⟨g1, g2, g3, g4, hc⟩ := g240 h ra
  have e : (R 240 m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 240 + t :=
    by rw [toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ht, hc]), g1]
  unfold WinN
  rw [X86.Sym.inRange_iff g4, e]
  omega_only [g2, g3, ht, hc]

/-- `R 240`, data memory after the arm's window was kept. -/
theorem fr240 (h : MemAt N a M) (ra : rspOf a = rspOf m) {d : DataMem} (hk : Kept a.dmem d) :
    Mapped d (R 240 m) 248 ∧ NoWrap (R 240 m) 248 := by
  obtain ⟨g1, g2, g3, g4, hc⟩ := g240 h ra
  have hm := h.stk.wMap.of_kept hk
  have eW : W N a = W N m := by unfold W; rw [ra]
  rw [eW] at hm
  exact ⟨mapped_sub hm (by unfold NoWrap; omega_only [g4]) (by rw [g1, g2]; omega_only [g3, hc])
    (by rw [g1, g2]; omega_only [g3, hc]), by unfold NoWrap; rw [g1]; omega_only [g3, g4, g2, hc]⟩

/-- The registry misses the arm's window. -/
theorem base_notWinN (h : MemAt N a M) (ra : rspOf a = rspOf m) : ∀ i < size,
    ¬WinN N m (base + BitVec.ofNat 64 i) := fun i hi hq => by
  have wg := h.stk.wG
  have wn := h.stk.wNw
  rw [← winEq ra] at hq
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0 wn
  unfold Apart at wg
  unfold WinN at hq
  rw [X86.Sym.inRange_iff wn, toNat_add_ofNat _ _ (by omega)] at hq
  omega

end

end

end X86.Pilot.AHxBd
