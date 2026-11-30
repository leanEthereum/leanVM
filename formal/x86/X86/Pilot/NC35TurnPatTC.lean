module

public import X86.Pilot.NC35TurnPatTM
public import X86.Pilot.NC35TurnKit2
public import X86.Pilot.NC35TurnPatTW

/-!
# `Terms::project`'s pool task (`New_call_35`): a pattern's turn, the cuts

`FdB`: `Fd` without R12 (`dot_block` moves it). `PK`: what a pattern's turn keeps (`Fd`'s words, the loop's frame
words, `p + 1` at 408, the state after `p` patterns); `pk_stk` carries it through a change of the stack. The cuts: the
first claim scan at claim `j` (`Sc`, 297 and 300), the second (`Sc2`, 315 and 318), `dot_block`'s turn `j` (`L349`).
-/

namespace X86.Pilot.NC35TurnPatTC

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35Steps1
open X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre3
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnKit2 X86.Pilot.NC35TurnPatTM
open X86.Pilot.NC35TurnPatTW

@[expose] public section

section
variable [XHost] [AllocModel]

/-- `Fd` without R12. -/
structure FdB (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (st : MachineState) : Prop where
  bd : Body m t d0 A st
  lo : bS m t ≤ h
  hi : h < bE m t
  w592 : fwd m st.data.dmem 592 = 0
  b44 : st.data.dmem.get? (G m + BitVec.ofNat 64 44) = some (if sm m t h then 1 else 0)
  w168 : fwd m st.data.dmem 168 = 1
  wd : ∀ x < 64, fwd m st.data.dmem (1184 + 8 * x) = blk m t h x
  wl : ∀ x < 64, fwd m st.data.dmem (600 + 8 * x) = blk m t h x

theorem FdB.of {m : MachineData} {t h : Nat} {d0 : DataMem} {A : Alc} {st : MachineState} (hD : Fd m t h d0 A st) :
    FdB m t h d0 A st :=
  ⟨hD.tk.bd, hD.tk.lo, hD.tk.hi, hD.tk.w592, hD.b44, hD.w168, hD.wd, hD.wl⟩

theorem FdB.fd {m : MachineData} {t h : Nat} {d0 : DataMem} {A : Alc} {st : MachineState} (hD : FdB m t h d0 A st)
    (h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 h) : Fd m t h d0 A st :=
  ⟨⟨hD.bd, hD.lo, hD.hi, h12, hD.w592⟩, hD.b44, hD.w168, hD.wd, hD.wl⟩

/-- **`FdB` through a change** `GX`, the new `CallFrame` given. -/
theorem fdb_gen {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem} {A : Alc} {st st' : MachineState}
    (hD : FdB m t h d0 A st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    {lim : List (Nat × Nat)} (hX : GX m d0 lim X) (hd : winOk lim = true) (hd' : fdOk lim = true)
    (hk : Kept st.data.dmem st'.data.dmem) (hcf : CallFrame m (SA m) (svWs m) st'.data) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544) : FdB m t h d0 A st' := by
  obtain ⟨w44, w168, w592, w1184⟩ := fdOk_win hd'
  have hw := gx_w hpre hD.bd.k0 hX
  refine ⟨bd_gen hpre hD.bd hf hX hd hk hcf hsp hbp h15, hD.lo, hD.hi,
    (fwd_win hpre hf hw w592 (by decide) (Nat.le_refl _) (by omega_only [])).trans hD.w592, ?_,
    (fwd_win hpre hf hw w168 (by decide) (Nat.le_refl _) (Nat.le_refl _)).trans hD.w168,
    fun x hx => (fwd_win hpre hf hw w1184 (by decide) (by omega_only []) (by omega_only [hx])).trans (hD.wd x hx),
    fun x hx => (fwd_win hpre hf hw w592 (by decide) (by omega_only []) (by omega_only [hx])).trans (hD.wl x hx)⟩
  rw [fbyte_keep hpre hf (o := 44) (by decide) fun q hq => ?_]
  · exact hD.b44
  rcases hw q hq with ⟨w, hwl, a, b⟩ | a | a
  · rcases w44 w hwl with c | c
    · exact .inl (by omega_only [b, c])
    · exact .inr (by omega_only [a, c])
  · exact .inl (by omega_only [a])
  · exact .inr (by omega_only [a])

/-- What a pattern's turn keeps. -/
structure PK (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (p : Nat) (st : MachineState) : Prop where
  fb : FdB m t h d0 A st
  lt : p < paN m
  w384 : fwd m st.data.dmem 384 = pat m (paN m)
  w392 : fwd m st.data.dmem 392 = BitVec.ofNat 64 (h - bS m t)
  w376 : fwd m st.data.dmem 376 = BitVec.ofNat 64 h - 1
  w176 : fwd m st.data.dmem 176 = BitVec.ofNat 64 h
  w408 : fwd m st.data.dmem 408 = BitVec.ofNat 64 (p + 1)
  ps : PsMem m t st.data.dmem A (pq m t h p)

end

/-- A change's windows miss `PK`'s frame words 176, 376 to 400, 408 (decided). -/
def pkOk (lim : List (Nat × Nat)) : Bool :=
  lim.all fun w => (decide (w.2 ≤ 176) || decide (184 ≤ w.1)) && (decide (w.2 ≤ 376) || decide (400 ≤ w.1)) &&
    (decide (w.2 ≤ 408) || decide (416 ≤ w.1))

theorem pkOk_win {lim : List (Nat × Nat)} (h : pkOk lim = true) :
    (∀ w ∈ lim, w.2 ≤ 176 ∨ 184 ≤ w.1) ∧ (∀ w ∈ lim, w.2 ≤ 376 ∨ 400 ≤ w.1) ∧ (∀ w ∈ lim, w.2 ≤ 408 ∨ 416 ≤ w.1) := by
  unfold pkOk at h
  rw [List.all_eq_true] at h
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩ <;> have := h w hw <;>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this <;> omega_only [this]

section
variable [XHost] [AllocModel]

omit [XHost] in
/-- The stack-only change as a `GX`. -/
theorem gx_stk {m : MachineData} {d0 : DataMem} {X : BitVec 64 → Prop} {lim : List (Nat × Nat)}
    (hX : ∀ q, X q → (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat)
    (hw : ∀ q, X q → (∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
      q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat) : GX m d0 lim X :=
  fun q h => .inl ⟨hX q h, hw q h⟩

/-- **`PK` through a change of the stack** below the saves, in windows missing its words. -/
theorem pk_stk {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem} {A : Alc} {p : Nat} {st st' : MachineState}
    (hK : PK m t h d0 A p st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ q, X q → (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) (lim : List (Nat × Nat))
    (hw : ∀ q, X q → (∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
      q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat) (hd : winOk lim = true) (hd' : fdOk lim = true)
    (hd'' : pkOk lim = true) (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df)
    (hsp : rspOf st'.data = G m) (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544) : PK m t h d0 A p st' := by
  obtain ⟨w176, w376, w408⟩ := pkOk_win hd''
  have hB := hK.fb.bd
  have hcf := hB.cf.keep hf (sv_safe hpre hB.cf.kept fun q h => .inl (hX q h).2) hdf hk
  exact ⟨fdb_gen hpre hK.fb hf (gx_stk hX hw) hd hd' hk hcf hsp hbp h15, hK.lt,
    (fwd_win hpre hf hw w376 (by decide) (by omega_only []) (by omega_only [])).trans hK.w384,
    (fwd_win hpre hf hw w376 (by decide) (by omega_only []) (by omega_only [])).trans hK.w392,
    (fwd_win hpre hf hw w376 (by decide) (by omega_only []) (by omega_only [])).trans hK.w376,
    (fwd_win hpre hf hw w176 (by decide) (by omega_only []) (by omega_only [])).trans hK.w176,
    (fwd_win hpre hf hw w408 (by decide) (by omega_only []) (by omega_only [])).trans hK.w408,
    ps_stk hpre hB.k0 hB.heap hf hX hK.ps⟩

/-! ## The cuts -/

/-- **The first claim scan** at claim `j` (297 and 300): the claims before `j` miss `h`. -/
structure Sc (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (p j : Nat) (st : MachineState) : Prop where
  pk : PK m t h d0 A p st
  vk : VK m st
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 h
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 h - 1
  r10 : st.data.regs.get64 .r10 = pat m (paN m)
  rbx : st.data.regs.get64 .rbx = pat m (p + 1)
  r13 : st.data.regs.get64 .r13 = pat m p
  rax : st.data.regs.get64 .rax = pcP m p
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (8 * pcN m p)
  rdx : st.data.regs.get64 .rdx = clP m
  rsi : st.data.regs.get64 .rsi = ew m (tmP m) 16
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (8 * j)
  r9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 p
  le : j ≤ pcN m p
  miss : ∀ i < j, ¬(cS m (pcl m p i) ≤ h ∧ h < cE m (pcl m p i))

/-- `q`'s element of pattern `p` at block `h`. -/
def qi (m : MachineData) (t h p : Nat) : Nat := p * bL m t + (h - bS m t)

/-- **The second claim scan** at claim `j` (315 and 318): `h` active, the block equal to `last`, `q`'s index at 184;
the claims before `j` miss `h - 1`. -/
structure Sc2 (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (p j : Nat) (st : MachineState) : Prop where
  pk : PK m t h d0 A p st
  vk : VK m st
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 h
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 h - 1
  r10 : st.data.regs.get64 .r10 = pat m (paN m)
  rbx : st.data.regs.get64 .rbx = pat m (p + 1)
  r13 : st.data.regs.get64 .r13 = pat m p
  rax : st.data.regs.get64 .rax = pcP m p
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (8 * pcN m p)
  rdx : st.data.regs.get64 .rdx = clP m
  rsi : st.data.regs.get64 .rsi = ew m (tmP m) 16
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (8 * j)
  w184 : fwd m st.data.dmem 184 = BitVec.ofNat 64 (qi m t h p)
  act : active m p h = true
  smt : sm m t h = true
  le : j ≤ pcN m p
  miss : ∀ i < j, ¬(cS m (pcl m p i) ≤ h - 1 ∧ h - 1 < cE m (pcl m p i))

/-- **`dot_block`'s turn** `j` (349): the eight accumulators the products' sums over the turns before `j`. -/
structure L349 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (p j : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 349)
  pk : PK m t h d0 A p st
  w184 : fwd m st.data.dmem 184 = BitVec.ofNat 64 (qi m t h p)
  w400 : fwd m st.data.dmem 400 = pat m (p + 1)
  act : active m p h = true
  dot : (sm m t h && active m p (h - 1)) = false
  r13 : st.data.regs.get64 .r13 = pat m p
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 1696
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 3744
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (64 * j)
  lt : j < 8
  acc : ∀ u < 8, st.data.zmms.get512 (accR u) =
    v4 (dA m t h p j (4 * u)) (dA m t h p j (4 * u + 1)) (dA m t h p j (4 * u + 2)) (dA m t h p j (4 * u + 3))

/-- The turn's goal: the next pattern's head (with R14 `h - 1`), or 457. -/
def Gl (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (p : Nat) (st : MachineState) : Prop :=
  (L284 k m t h d0 A (p + 1) st ∧ st.data.regs.get64 .r14 = BitVec.ofNat 64 h - 1) ∨ A457 k m t h d0 A st

end

end

end X86.Pilot.NC35TurnPatTC
