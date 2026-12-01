module

public import X86.Pilot.PWitPut1
public import X86.Pilot.PWAWalks

/-!
# `put_witness` (the verification-stabilized code): the frame and the cuts

The contract is `PWit.Pre`/`PWit.Post` (`PWitDefs`), unchanged: the new code's frame (six pushes, an alignment
push, `put`'s return slot: 72 bytes with the return address) is smaller than the old one's 136, so `PWit.N` still
covers it and `put`'s window. `Fb`: the frame's base (region 0 of `PWAWalks`), `wsf` the words a return restores.
Cuts: the outer search's head `H20` at stream `i'`, the name comparison's `H25` with `j` bytes equal, the match
`H38`, the `put` loop's head `H60` with `j` values written, `A69` back from `put`. `geoF` .. `exitF`: the frame
facts of `PWitKit` for this frame.
-/

namespace X86.Pilot.PWit.PWA

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBits X86.Pilot.PWit
  X86.Pilot.PWAWalks

@[expose] public section

/-- The frame (the walks' region 0, 72 bytes): `put`'s return slot, the pushes, the return address. -/
def Fb (m : MachineData) : BitVec 64 := R 64 m

/-- The pushes a return restores and the return address. -/
def wsf (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, reg m .rbx), (24, reg m .r12), (32, reg m .r13), (40, reg m .r14), (48, reg m .r15), (56, reg m .rbp),
    (64, word m.dmem (rspOf m))]

section
variable [AllocModel] [XHostV]

/-- What every cut keeps: RSP, the frame's words, DF. -/
structure Frm (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 8
  words : WordsAt st.data.dmem (Fb m) (wsf m)
  df : st.data.df = m.df

/-- The search's registers: `base`, the name, `advice`, `witness` and its end, `len`, the `Mem`. -/
structure SRn (m : MachineData) (st : MachineState) : Prop where
  rbx : reg st.data .rbx = BitVec.ofNat 64 (bOf m)
  rcx : reg st.data .rcx = nL m
  rdx : reg st.data .rdx = nP m
  rsi : reg st.data .rsi = AOf m
  rdi : reg st.data .rdi = wP m
  r9 : reg st.data .r9 = reg m .r9
  r10 : reg st.data .r10 = wP m + BitVec.ofNat 64 (48 * (wL m).toNat)
  r14 : reg st.data .r14 = MOf m

/-- The outer search loop's head at stream `i'`, at most the stream `i` found. -/
structure H20 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) (i' : Nat) : Prop where
  pc : st.pc = Host.addrOf (k + 20)
  fr : Frm m st
  sr : SRn m st
  sm : SM m st
  r11 : reg st.data .r11 = ent m i'
  r8 : reg st.data .r8 = BitVec.ofNat 64 i'
  le : i' ≤ i

/-- The name comparison's head at stream `i'`, `j` bytes equal. -/
structure H25 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) (i' j : Nat) : Prop where
  pc : st.pc = Host.addrOf (k + 25)
  fr : Frm m st
  sr : SRn m st
  sm : SM m st
  r11 : reg st.data .r11 = ent m i'
  r8 : reg st.data .r8 = BitVec.ofNat 64 i'
  le : i' ≤ i
  r15 : reg st.data .r15 = nameP m i'
  r12 : reg st.data .r12 = BitVec.ofNat 64 j
  jle : j ≤ (nL m).toNat
  len : nameL m i' = nL m
  eq : ∀ j' < j, wordN m.dmem (nameP m i' + BitVec.ofNat 64 j') 1 = wordN m.dmem (nP m + BitVec.ofNat 64 j') 1

/-- The match, at the stream found. -/
structure H38 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 38)
  fr : Frm m st
  sr : SRn m st
  sm : SM m st
  r8 : reg st.data .r8 = BitVec.ofNat 64 i

/-- The `put` loop's head with `j` values written. -/
structure H60 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) (j : Nat) : Prop where
  pc : st.pc = Host.addrOf (k + 60)
  fr : Frm m st
  rbx : reg st.data .rbx = BitVec.ofNat 64 ((bOf m + j) % 2 ^ 32)
  rcx : reg st.data .rcx = vA m i j
  r12 : reg st.data .r12 = BitVec.ofNat 64 (16 * (lOf m - j))
  r14 : reg st.data .r14 = MOf m
  r15 : reg st.data .r15 = 0#64
  le : j ≤ lOf m
  cnt : word st.data.dmem (slot m i) = cnt m i + 1#64
  eff : ∃ mw, putsF (fOf m i) (memOf m.dmem (MOf m)) j = some mw ∧ MemEff m.dmem st.data.dmem (MOf m) (X m i) mw

/-- Back from `put` with value `j` written. -/
structure A69 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) (j : Nat) : Prop where
  pc : st.pc = Host.addrOf (k + 69)
  fr : Frm m st
  rax : reg st.data .rax = 0
  rbx : reg st.data .rbx = BitVec.ofNat 64 ((bOf m + j) % 2 ^ 32)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (16 * (lOf m - j))
  r13 : reg st.data .r13 = vA m i (j + 1)
  r14 : reg st.data .r14 = MOf m
  r15 : reg st.data .r15 = 0#64
  lt : j < lOf m
  cnt : word st.data.dmem (slot m i) = cnt m i + 1#64
  eff : ∃ mw, putsF (fOf m i) (memOf m.dmem (MOf m)) (j + 1) = some mw ∧
    MemEff m.dmem st.data.dmem (MOf m) (X m i) mw

omit [AllocModel] [XHostV] in
theorem Frm.keep {m : MachineData} {st st' : MachineState} (h : Frm m st)
    (h1 : rspOf st'.data = Fb m + BitVec.ofNat 64 8) (h2 : st'.data.dmem = st.data.dmem)
    (h3 : st'.data.df = st.data.df) : Frm m st' :=
  ⟨h1, by rw [h2]; exact h.words, h3.trans h.df⟩

omit [AllocModel] [XHostV] in
theorem SRn.keep {m : MachineData} {st st' : MachineState} (h : SRn m st)
    (h1 : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx) (h2 : st'.data.regs.get64 .rcx = st.data.regs.get64 .rcx)
    (h3 : st'.data.regs.get64 .rdx = st.data.regs.get64 .rdx) (h4 : st'.data.regs.get64 .rsi = st.data.regs.get64 .rsi)
    (h5 : st'.data.regs.get64 .rdi = st.data.regs.get64 .rdi) (h6 : st'.data.regs.get64 .r9 = st.data.regs.get64 .r9)
    (h7 : st'.data.regs.get64 .r10 = st.data.regs.get64 .r10)
    (h8 : st'.data.regs.get64 .r14 = st.data.regs.get64 .r14) : SRn m st' :=
  ⟨h1.trans h.rbx, h2.trans h.rcx, h3.trans h.rdx, h4.trans h.rsi, h5.trans h.rdi, h6.trans h.r9, h7.trans h.r10,
    h8.trans h.r14⟩

end

/-! ## The frame's facts -/

section
variable [AllocModel] {m : MachineData}

/-- The stack as numbers. -/
theorem geoF (h : MemAt N m (MOf m)) :
    (W N m).toNat = (rspOf m).toNat - (stack + N) ∧ (Fb m).toNat = (rspOf m).toNat - 64 ∧
      stack + N ≤ (rspOf m).toNat ∧ (W N m).toNat + (stack + N + 8) ≤ 2 ^ 64 := by
  have hs := h.stk
  have hsp := hs.sp
  have w := hs.wNw
  unfold NoWrap at w
  obtain ⟨h1, -⟩ := hs.nat
  exact ⟨h1, toNat_below (by omega_only [hsp, nN]), hsp, w⟩

/-- A frame byte is a window byte. -/
theorem frWin (h : MemAt N m (MOf m)) {t : Nat} (ht : t < 72) : WinN N m (Fb m + BitVec.ofNat 64 t) := by
  obtain ⟨g1, g2, g3, g4⟩ := geoF h
  have e : (Fb m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 64 + t :=
    by rw [toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ht, nN]), g2]
  unfold WinN
  rw [X86.Sym.inRange_iff g4, e]
  omega_only [g1, g3, ht, nN]

/-- The frame, data memory at an effect from the entry. -/
theorem frMap (h : MemAt N m (MOf m)) {d : DataMem} (hk : KeptOut m.dmem d (InMem m.dmem (MOf m))) :
    Mapped d (Fb m) 72 ∧ NoWrap (Fb m) 72 := by
  obtain ⟨g1, g2, g3, g4⟩ := geoF h
  exact ⟨mapped_sub (h.winMap hk) h.stk.wNw (by rw [g1, g2]; omega_only [g3, nN])
    (by rw [g1, g2]; omega_only [g3, nN]), by unfold NoWrap; rw [g2]; omega_only [g3, g4, g1, nN]⟩

omit [AllocModel] in
/-- The frame's end. -/
theorem b72 (m : MachineData) : Fb m + BitVec.ofNat 64 72 = rspOf m + 8#64 := by
  rw [show BitVec.ofNat 64 72 = BitVec.ofNat 64 64 + 8#64 from rfl, ← BitVec.add_assoc]
  unfold Fb
  rw [r_add 64 m]

/-- **A place read misses the frame.** -/
theorem rdFr (hM : MemAt N m (MOf m)) {x : BitVec 64} {n : Nat} (h : Rd m x n) : Apart (Fb m) 72 x n := by
  obtain ⟨g1, g2, g3, g4⟩ := geoF hM
  exact apart_symm (LogBelow.apart_in h.2.2 (by omega_only [g1, g2, g3, nN]) (by omega_only [g1, g2, g3, nN]))

/-- `put`'s window misses the frame above its return slot. -/
theorem putNotWin (hM : MemAt N m (MOf m)) {d1 : MachineData} (hr : rspOf d1 = Fb m) {t : Nat} (h1 : 8 ≤ t)
    (h2 : t < 72) : ¬Win d1 (Fb m + BitVec.ofNat 64 t) := by
  obtain ⟨g1, g2, g3, g4⟩ := geoF hM
  have hc : cStk = 4096 := rfl
  have e1 : (W (cStk - 8) d1).toNat = (rspOf m).toNat - 64 - (stack + 4088) := by
    unfold W
    rw [hr, toNat_below (by rw [g2]; omega_only [g3, hc, nN]), g2, hc]
  have e2 : (Fb m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 64 + t :=
    by rw [toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, h2, nN]), g2]
  unfold Win
  rw [X86.Sym.inRange_iff (by rw [e1]; omega_only [g1, g3, g4, hc, nN]), e1, e2]
  omega_only [g3, h1, hc, nN]

end

variable [XHostV] in
/-- **A return restores the caller's registers.** -/
theorem exitF {m : MachineData} {st st' : MachineState} {S : SState} {R' : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} (hR : R'[0]? = some (Fb m, 72))
    (hw : WordsAt st.data.dmem (Fb m) (wsf m))
    (hdf : st.data.df = m.df) (hFm : Mapped st.data.dmem (Fb m) 72)
    (hm : Match (Env.ofMachine st.data R' vars ret) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 72))
    (hpops : popsOk S 0 pops = true)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.load 0 64 8).eval (Env.ofMachine st.data R' vars ret))) :
    st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Regs m st'.data := by
  refine ⟨exit_ret (r := 0) (sz := 72) (o := 64) hR hFm (by decide)
      (hw (64, word m.dmem (rspOf m)) (by simp [wsf])) hpc,
    exit_rsp hm (r := 0) hR hrsp (b72 m),
    exit_saved hm (r := 0) hR hFm hpops (fun p hp => ?_) (fun q hq hn => ?_), hm.df.trans hdf⟩
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hw (16, reg m .rbx) (by simp [wsf])⟩
    · exact ⟨by decide, hw (24, reg m .r12) (by simp [wsf])⟩
    · exact ⟨by decide, hw (32, reg m .r13) (by simp [wsf])⟩
    · exact ⟨by decide, hw (40, reg m .r14) (by simp [wsf])⟩
    · exact ⟨by decide, hw (48, reg m .r15) (by simp [wsf])⟩
    · exact ⟨by decide, hw (56, reg m .rbp) (by simp [wsf])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pops]) hn

/-! ## Arithmetic of the steps -/

theorem ent_succ' (m : MachineData) (i' : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 48) (ent m i') = ent m (i' + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64, ent]
  rw [Nat.mul_succ, BitVec.ofNat_add (48 * i') 48, BitVec.add_comm (BitVec.ofNat 64 48), BitVec.add_assoc]

theorem add_one' (i' : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 i') (BitVec.ofNat 64 1) =
    BitVec.ofNat 64 (i' + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact (BitVec.ofNat_add i' 1).symm

theorem add32' {a : Nat} (ha : a < 2 ^ 32) :
    BinOp.apply .add .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 1) = BitVec.ofNat 64 ((a + 1) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits,
    Nat.reducePow]
  omega

theorem sub16' {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 32) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) (BitVec.ofNat 64 (16 * n)) =
      BitVec.ofNat 64 (16 * (n - 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
  omega

theorem shl4' (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

theorem mul8' (i : Nat) : BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 8) =
    BitVec.ofNat 64 (8 * i) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [Nat.mul_comm, BitVec.ofNat_mul]

theorem wordN1_lt' {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) : (wordN d a 1).toNat < 256 := by
  have h := loadInt_of_get? d a 1 (fun _ => (d.get? (a + BitVec.ofNat 64 0)).getD 0) fun i hi => by
    obtain rfl : i = 0 := by omega
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm 0 (by decide))
    rw [hb]
    rfl
  unfold wordN
  rw [h, show List.range 1 = [0] from rfl]
  have l0 := ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat_lt
  simp only [List.map_cons, List.map_nil, ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast, Nat.ofBytes,
    List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
  omega

/-- The byte comparison. -/
theorem byte_cmp' (x y z : BitVec 64) (hy : y.toNat < 256) (hz : z.toNat < 256) :
    CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 x (UnOp.apply .trunc .W8 y)) z = decide (y = z) := by
  simp only [CmpOp.apply, BinOp.apply, UnOp.apply, X86.Sym.Gf2.low8_replaceLow]
  have e1 : (low .W8 (ext .W8 (low .W8 y))).toNat = y.toNat := by
    simp only [low, ext, BitVec.toNat_setWidth, Width.bits, Nat.reducePow]
    omega
  have e2 : (low .W8 z).toNat = z.toNat := by
    simp only [low, BitVec.toNat_setWidth, Width.bits, Nat.reducePow]
    omega
  by_cases h : y = z
  · subst h
    have : low .W8 (ext .W8 (low .W8 y)) = low .W8 y := BitVec.eq_of_toNat_eq (by rw [e1, e2])
    simp [this]
  · have e3 : (low .W8 y).toNat = y.toNat := by
      simp only [low, BitVec.toNat_setWidth, Width.bits, Nat.reducePow]
      omega
    have : low .W8 y ≠ low .W8 z := fun h' => h (BitVec.eq_of_toNat_eq (by
      have := congrArg BitVec.toNat h'
      rw [e3, e2] at this
      exact this))
    simp [this, h]

end

end X86.Pilot.PWit.PWA
