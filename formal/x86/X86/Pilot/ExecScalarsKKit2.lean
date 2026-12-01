module

public import X86.Pilot.ExecScalarsKKit
public import X86.Pilot.ExecScalarsXorStep1
public import X86.Pilot.ExecScalarsFetchMatch
public import X86.Code.F.Execute_execute_scalars_3f9f3033
public import X86.Sym
public import X86.Pilot.ExecScalarsRowDefs

/-!
# `cpu::execute::execute_scalars`: the `KECCAK` arm's calls

The stack window as numbers (`frN`, `wpart`, `scr_fr`, `scr_below`, `out_below`); `kret`: `Body` and the frame bytes
after a walk and a callee writing scratch; `mc_call`: `memcpy(1072, 64, 208)` from the arm, the words it copies.
-/

namespace X86.Pilot.ExecScalarsK

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsRowDefs

@[expose] public section

variable [AllocModel]

section
variable {m : MachineData} (hs : Stk (1736 + cStk) m)
include hs

theorem frN {o : Nat} (ho : o < 1744) : (at' (Fr m) o).toNat = (Fr m).toNat + o :=
  X86.Sym.toNat_add_ofNat _ _ (by have := fr_nw hs; omega)

theorem frN' {o i : Nat} (ho : o + i < 1744) : (at' (Fr m) o + BitVec.ofNat 64 i).toNat = (Fr m).toNat + o + i := by
  have hF := fr_nw hs
  rw [X86.Sym.toNat_add_ofNat _ _ (by rw [frN hs (by omega)]; omega), frN hs (by omega)]

/-- A range of the stack window, as numbers, is data memory and does not wrap. -/
theorem wpart {d : DataMem} (hk : Kept m.dmem d) {b : BitVec 64} {n : Nat} (h1 : (Wn m).toNat ≤ b.toNat)
    (h2 : b.toNat + n ≤ (Fr m).toNat + 1744) : Mapped d b n ∧ NoWrap b n :=
  part_ok hs.wMap hs.wNw hk h1 (by
    have e1 := fr_nat hs
    have e2 := wn_nat hs
    have hsp := hs.sp
    have hc : cStk = 4096 := rfl
    show _ ≤ (Wn m).toNat + (stack + (1736 + cStk) + 8)
    omega)

/-- A frame range inside a scratch range is scratch. -/
theorem scr_fr {o n : Nat} (h : (scrR.any fun r => decide (r.1 ≤ o) && decide (o + n ≤ r.1 + r.2)) = true)
    {q : BitVec 64} (hq : InRange (at' (Fr m) o) n q) : Scr m q := by
  obtain ⟨⟨lo, len⟩, hr, hb⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have hle : lo + len ≤ 1744 := scrR_le _ hr
  have hF := fr_nw hs
  refine .inl ⟨(lo, len), hr, ?_⟩
  unfold at' at hq ⊢
  rw [inRange_add_iff (by omega)] at hq ⊢
  dsimp only at hb ⊢
  omega

/-- The callees' stack below the frame is scratch. -/
theorem scr_below {q : BitVec 64} (h1 : (Wn m).toNat ≤ q.toNat) (h2 : q.toNat < (Fr m).toNat) : Scr m q := by
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have hW := (win_facts hs).1
  unfold NoWrap nWn at hW
  refine .inr ?_
  rw [X86.Sym.inRange_iff (by omega)]
  omega

/-- A frame byte is outside a range below the frame. -/
theorem out_below {o n i : Nat} (h : o + n ≤ 1744) (hi : i < n) {b : BitVec 64} {k : Nat}
    (hb : b.toNat + k ≤ (Fr m).toNat) : ¬InRange b k (at' (Fr m) o + BitVec.ofNat 64 i) := by
  rw [X86.Sym.inRange_iff (by have := fr_nw hs; omega), frN' hs (by omega)]
  omega

end

variable [XHostV] {S : Sem} {GR : GRep S}

omit [XHostV] in
/-- **After a walk and a callee** writing scratch only (`X`): `Body`, the decoded structures, and the frame bytes
neither writes. -/
theorem kret {m : MachineData} {st st1 st2 : MachineState} {x : MemW × S.G × AdvW} {tr : TrW} (bd : Body GR m st)
    (hd : DecAt GR m st.data.dmem x tr) {lim : List (Nat × Nat × Nat)} (hl : inScr8 lim = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q => ∃ p ∈ lim, (F8 m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F8 m).toNat + p.2.2) (hk1 : Kept st.data.dmem st1.data.dmem) {X : BitVec 64 → Prop}
    (hf2 : SameOutside st1.data.dmem st2.data.dmem X) (hk2 : Kept st1.data.dmem st2.data.dmem)
    (hX : ∀ q, X q → Scr m q) (hdf : st2.data.df = st.data.df) (hrsp : rspOf st2.data = Fr m) :
    Body GR m st2 ∧ DecAt GR m st2.data.dmem x tr ∧ ∀ o n, o + n ≤ 1744 → offL lim o n = true →
      (∀ i < n, ¬X (at' (Fr m) o + BitVec.ofNat 64 i)) → Agree st.data.dmem st2.data.dmem (at' (Fr m) o) n := by
  have hs := bd.stk
  have hscr : SameOutside st.data.dmem st2.data.dmem (Scr m) := fun q hq =>
    (hf2 q fun h => hq (hX q h)).trans (hf1 q fun h => hq (scr_of8 hs hl h))
  obtain ⟨b2, d2⟩ := keep_scr bd hd hscr (hk1.trans hk2) hdf (hrsp.trans bd.rsp.symm)
  exact ⟨b2, d2, fun o n h0 h1 h2 i hi => (hf2 _ (h2 i hi)).trans (walk_agree hs hf1 h0 h1 i hi)⟩

/-- **`memcpy(1072, 64, 208)`** at a call leaf of the arm `st1` (a walk's `lim` from `st`): back with `Body`, the
words copied, the frame bytes away from the copy and the walk, the callee-saved registers. -/
theorem mc_call (hmc : MemcpySpec) {E : Env} {kk i : Nat} {m : MachineData} {st st1 : MachineState}
    {x : MemW × S.G × AdvW} {tr : TrW} (bd : Body GR m st) (hd : DecAt GR m st.data.dmem x tr)
    {lim : List (Nat × Nat × Nat)} (hl : inScr8 lim = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q => ∃ p ∈ lim, (F8 m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F8 m).toNat + p.2.2) (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hrsp1 : rspOf st1.data = F8 m) (hdi : st1.data.regs.get64 .rdi = at' (Fr m) 1072)
    (hsi : st1.data.regs.get64 .rsi = at' (Fr m) 64) (hdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 208)
    {Q : MachineState → Prop} (hpc1 : Stop.Ok E kk st1 (.call "memcpy" i))
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (kk + i) → Body GR m st2 → DecAt GR m st2.data.dmem x tr →
      (∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q) →
      (∀ j < 26, word st2.data.dmem (at' (Fr m) (1072 + 8 * j)) = word st1.data.dmem (at' (Fr m) (64 + 8 * j))) →
      (∀ o n, o + n ≤ 1744 → offL lim o n = true → (o + n ≤ 1072 ∨ 1280 ≤ o) →
        Agree st.data.dmem st2.data.dmem (at' (Fr m) o) n) → Eventually stepX Q st2) :
    Eventually stepX Q st1 := by
  have hs := bd.stk
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have e3 := f8_nat hs
  have hF := fr_nw hs
  have hsp := hs.sp
  have hcs : cStk = 4096 := rfl
  have hkm : Kept m.dmem st1.data.dmem := fun q h => hk1 q (bd.cf.kept q h)
  have hdf : st1.data.df = false := hdf1.trans (bd.cf.df.trans hs.df)
  have eZ : (rspOf st1.data - BitVec.ofNat 64 40).toNat = (Fr m).toNat - 48 := by
    rw [hrsp1, toNat_below (by omega)]
    omega
  have hd' : Memcpy.dst st1.data = at' (Fr m) 1072 := hdi
  have hs' : Memcpy.src st1.data = at' (Fr m) 64 := hsi
  have hl' : Memcpy.len st1.data = 208 := by show (st1.data.regs.get64 .rdx).toNat = 208; rw [hdx]; rfl
  have hz' : Memcpy.zone st1.data = rspOf st1.data - BitVec.ofNat 64 40 := rfl
  have fD := frN hs (o := 1072) (by decide)
  have fS := frN hs (o := 64) (by decide)
  have hPre : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdf⟩ <;> simp -failIfUnchanged only [hd', hs', hl', hz']
    · exact (wpart hs hkm (by omega) (by omega)).1
    · exact (wpart hs hkm (by omega) (by omega)).2
    · exact (wpart hs hkm (by omega) (by omega)).1
    · exact (wpart hs hkm (by omega) (by omega)).2
    · unfold Apart; omega
    · exact (wpart hs hkm (by rw [eZ]; omega) (by rw [eZ]; omega)).1
    · exact (wpart hs hkm (by rw [eZ]; omega) (by rw [eZ]; omega)).2
    · unfold Apart; rw [eZ]; omega
    · unfold Apart; rw [eZ]; omega
    · rw [hrsp1, e3]
      have := bd.al
      omega_only [this, hsp, hcs]
  refine call_leaf hpc1 hmc hPre fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hby, -, hso, hsv⟩ := hq
  rw [hd', hs', hl'] at hby
  rw [hd', hl', hz'] at hso
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  have hX : ∀ q, (InRange (at' (Fr m) 1072) 208 q ∨ InRange (rspOf st1.data - BitVec.ofNat 64 40) 40 q) →
      Scr m q := fun q h => h.elim (scr_fr hs (by decide)) fun h => by
    rw [X86.Sym.inRange_iff (by rw [eZ]; omega), eZ] at h
    exact scr_below hs (by omega) (by omega)
  obtain ⟨b2, d2, ag⟩ := kret bd hd hl hf1 hk1 hso hsv.2.1 hX (hsv.2.2.trans hdf1) hrsp2
  have hm1 : Mapped st1.data.dmem (at' (Fr m) 64) 208 := (wpart hs hkm (by omega) (by omega)).1
  have hm2 : Mapped st2.data.dmem (at' (Fr m) 1072) 208 :=
    (wpart hs (fun q h => hsv.2.1 q (hkm q h)) (by omega) (by omega)).1
  refine cont st2 hpc2 b2 d2 hsv.1 (fun j hj => ?_) fun o n h0 h1 h2 => ag o n h0 h1 fun i hi h => ?_
  · have := word_of_bytesOf hby hm1 hm2 (o := 8 * j) (by omega)
    rw [← at_at (Fr m) 1072 (8 * j), ← at_at (Fr m) 64 (8 * j)]
    exact this
  · rcases h with h | h
    · exact fr_apart hs h0 (by decide) h2 hi h
    · exact out_below hs h0 hi (by rw [eZ]; omega) h

end

end X86.Pilot.ExecScalarsK
