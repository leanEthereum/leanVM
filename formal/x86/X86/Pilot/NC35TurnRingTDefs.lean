module

public import X86.Pilot.NC35TurnRingTM
public import X86.Pilot.VecBytes

/-!
# `Terms::project`'s pool task (`New_call_35`): the rings' turn's cuts

`FdR` is `Fd` without R12, which 565 to 585 use for a pointer (`fx_gen` carries it through a change `GX`). The cuts of
ring `b`'s turn: past the `e_hi` test (`R484`), past the tag test (`R490`), after the transpose and `memset`
(`R537`), after the fold and the first `memcpy` (`R568`), after the second (`R572`), after the run's fold is
written (`R578`), and at the merge (`R588`). `Rg` is what they share.
-/

namespace X86.Pilot.NC35TurnRingTDefs

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35BodyKit
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnKit2 X86.Pilot.NC35TurnRingTM

@[expose] public section

variable [XHostV] [AllocModel]

/-- `Fd` without R12. -/
structure FdR (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (st : MachineState) : Prop where
  bd : Body m t d0 A st
  lo : bS m t ≤ h
  hi : h < bE m t
  w592 : fwd m st.data.dmem 592 = 0
  b44 : st.data.dmem.get? (G m + BitVec.ofNat 64 44) = some (if sm m t h then 1 else 0)
  w168 : fwd m st.data.dmem 168 = 1
  wd : ∀ x < 64, fwd m st.data.dmem (1184 + 8 * x) = blk m t h x
  wl : ∀ x < 64, fwd m st.data.dmem (600 + 8 * x) = blk m t h x

theorem Fd.fdR {m : MachineData} {t h : Nat} {d0 : DataMem} {A : Alc} {st : MachineState}
    (hD : Fd m t h d0 A st) : FdR m t h d0 A st :=
  ⟨hD.tk.bd, hD.tk.lo, hD.tk.hi, hD.tk.w592, hD.b44, hD.w168, hD.wd, hD.wl⟩

theorem FdR.fd {m : MachineData} {t h : Nat} {d0 : DataMem} {A : Alc} {st : MachineState}
    (hF : FdR m t h d0 A st) (h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 h) : Fd m t h d0 A st :=
  ⟨⟨hF.bd, hF.lo, hF.hi, h12, hF.w592⟩, hF.b44, hF.w168, hF.wd, hF.wl⟩

/-- **`FdR` through a change** `GX` whose windows miss the constants', the table's and `Fd`'s words, the new
`CallFrame` given. -/
theorem fx_gen {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem} {A : Alc} {st st' : MachineState}
    (hF : FdR m t h d0 A st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    {lim : List (Nat × Nat)} (hX : GX m d0 lim X) (hd : winOk lim = true) (hd' : fdOk lim = true)
    (hk : Kept st.data.dmem st'.data.dmem) (hcf : CallFrame m (SA m) (svWs m) st'.data) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544) : FdR m t h d0 A st' := by
  obtain ⟨w44, w168, w592, w1184⟩ := fdOk_win hd'
  have hw := gx_w hpre hF.bd.k0 hX
  refine ⟨bd_gen hpre hF.bd hf hX hd hk hcf hsp hbp h15, hF.lo, hF.hi,
    (fwd_win hpre hf hw w592 (by decide) (by omega_only []) (by omega_only [])).trans hF.w592, ?_,
    (fwd_win hpre hf hw w168 (by decide) (Nat.le_refl _) (Nat.le_refl _)).trans hF.w168,
    fun x hx => (fwd_win hpre hf hw w1184 (by decide) (by omega_only []) (by omega_only [hx])).trans (hF.wd x hx),
    fun x hx => (fwd_win hpre hf hw w592 (by decide) (by omega_only []) (by omega_only [hx])).trans (hF.wl x hx)⟩
  rw [fbyte_keep hpre hf (o := 44) (by decide) fun q hq => ?_]
  · exact hF.b44
  rcases hw q hq with ⟨w, hwl, a, b⟩ | a | a
  · rcases w44 w hwl with c | c
    · exact .inl (by omega_only [b, c])
    · exact .inr (by omega_only [a, c])
  · exact .inl (by omega_only [a])
  · exact .inr (by omega_only [a])

/-- What ring `b`'s cuts share: `FdR`, RBX `b`, the rings' count (96), the rings (128) and `h` (176) in the frame. -/
structure Rg (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (b : Nat) (st : MachineState) : Prop where
  fx : FdR m t h d0 A st
  lt : b < rgN m
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 b
  w96 : fwd m st.data.dmem 96 = ew m (tmP m) 64
  w128 : fwd m st.data.dmem 128 = rgP m
  w176 : fwd m st.data.dmem 176 = BitVec.ofNat 64 h

/-- **Past the `e_hi` test** (484): `e_hi[h]` nonzero in RAX and RCX, R14 the ring. -/
structure R484 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (b : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 484)
  rg : Rg m t h d0 A b st
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 h
  vk : VK m st
  r8 : st.data.regs.get64 .r8 = ew m (tmP m) 64
  r9 : st.data.regs.get64 .r9 = rgP m
  rdi : st.data.regs.get64 .rdi = A.rp
  rsi : st.data.regs.get64 .rsi = ew m (tmP m) 64
  rax : st.data.regs.get64 .rax = ehW m b h 0
  rcx : st.data.regs.get64 .rcx = ehW m b h 1
  r14 : st.data.regs.get64 .r14 = rng m b
  nz : ¬(ehW m b h 0 = 0 ∧ ehW m b h 1 = 0)
  ps : PsMem m t st.data.dmem A (pr m t h b)

/-- **Past the tag test** (490): the run untagged, its mass updated; R13 the run. -/
structure R490 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (b : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 490)
  rg : Rg m t h d0 A b st
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 h
  vk : VK m st
  r13 : st.data.regs.get64 .r13 = runA A b
  r14 : st.data.regs.get64 .r14 = rng m b
  nz : ¬(ehW m b h 0 = 0 ∧ ehW m b h 1 = 0)
  untag : ((pr m t h b).run b).tag = false
  ps : PsMem m t st.data.dmem A (prm m t h b)

/-- **After the transpose and `memset`** (537): column `j`'s byte `n` at frame `4768 + 64 j + n`. -/
structure R537 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (b : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 537)
  rg : Rg m t h d0 A b st
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 h
  r13 : st.data.regs.get64 .r13 = runA A b
  r14 : st.data.regs.get64 .r14 = rng m b
  nz : ¬(ehW m b h 0 = 0 ∧ ehW m b h 1 = 0)
  untag : ((pr m t h b).run b).tag = false
  ps : PsMem m t st.data.dmem A (prm m t h b)
  col : ∀ j < 8, ∀ n < 64, (VecBytes.memByte st.data.dmem (G m + BitVec.ofNat 64 (4768 + 64 * j + n))).toNat =
    colByte (blk m t h) n j

/-- **After the fold and the first `memcpy`** (568): the fold's words at frame 3744. -/
structure R568 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (b : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 568)
  rg : Rg m t h d0 A b st
  r13 : st.data.regs.get64 .r13 = runA A b
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 3744
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 1696
  nz : ¬(ehW m b h 0 = 0 ∧ ehW m b h 1 = 0)
  untag : ((pr m t h b).run b).tag = false
  ps : PsMem m t st.data.dmem A (prm m t h b)
  fold : ∀ i < 128, fwd m st.data.dmem (3744 + 8 * i) = foldW m.dmem (tbP m b) (blk m t h) i

/-- **After the second `memcpy`** (572): the fold's words at frame 1727. -/
structure R572 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (b : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 572)
  rg : Rg m t h d0 A b st
  r13 : st.data.regs.get64 .r13 = runA A b
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 1696
  nz : ¬(ehW m b h 0 = 0 ∧ ehW m b h 1 = 0)
  untag : ((pr m t h b).run b).tag = false
  ps : PsMem m t st.data.dmem A (prm m t h b)
  fold : ∀ i < 128, fwd m st.data.dmem (1727 + 8 * i) = foldW m.dmem (tbP m b) (blk m t h) i

/-- **The run's fold written** (578): the state after ring `b`. -/
structure R578 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (b : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 578)
  rg : Rg m t h d0 A b st
  ps : PsMem m t st.data.dmem A (pr m t h (b + 1))

/-- **The merge** (588): `L471`'s registers, the state after ring `b`. -/
structure R588 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (b : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 588)
  rg : Rg m t h d0 A b st
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 h
  vk : VK m st
  r8 : st.data.regs.get64 .r8 = ew m (tmP m) 64
  r9 : st.data.regs.get64 .r9 = rgP m
  rdi : st.data.regs.get64 .rdi = A.rp
  rsi : st.data.regs.get64 .rsi = ew m (tmP m) 64
  ps : PsMem m t st.data.dmem A (pr m t h (b + 1))

end

end X86.Pilot.NC35TurnRingTDefs
