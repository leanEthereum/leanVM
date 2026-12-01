module

public import X86.Pilot.AHxBhTail1

/-!
# `apply_hint`: a `bits_base` call 32 bytes below the arm's RSP

`bbCall`: at a call leaf of `bits_base(out = R 240 + 104, pages, len, g, fp, bits, nbits, what)` with RSP at `R 240`
(the arm's frame words `ws32`), from a machine `a` with the arm's RSP whose `Mem` facts hold and memory changed since
only in the arm's window: back from the call (`BbRet`), the frame's bytes outside the result kept, and the outcome: for
a stack destination `BOut` from `a` with base `fp + off`; for a heap destination `log_at`'s call and return `e`, the
`Mem`'s facts at `e`, then `HF`. Shared by arms 8, 11 and 12, whose arguments differ from arms 9 and 10's (`H564`).
-/

namespace X86.Pilot.AHxBb

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv X86.Pilot.AHxBd
  X86.Pilot.AHxBh
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.ExecDlogAt (BoxD)

@[expose] public section

section
variable [AllocModel]

/-- `bits_base`'s result from memory `e` at base `K`: `Ok(K)` (tag 0, `K` at 108) below `MAX_CELLS`, changes in the
arm's window; past it, a box holding `Fault::OutOfMemory` (tag 1, the box at 112). -/
def BOut (m : MachineData) (nb K : Nat) (e d2 : DataMem) : Prop :=
  (K + nb ≤ 2 ^ 28 → wordN d2 (R 240 m + BitVec.ofNat 64 104) 4 = 0 ∧
    wordN d2 (R 240 m + BitVec.ofNat 64 108) 4 = BitVec.ofNat 64 K ∧ SameOutside e d2 (WinN N m) ∧ Kept e d2) ∧
  (2 ^ 28 < K + nb → wordN d2 (R 240 m + BitVec.ofNat 64 104) 4 = 1 ∧
    BoxD e d2 (word d2 (R 240 m + BitVec.ofNat 64 112)) 6 ∧
    SameOutside e d2 (fun q => WinN N m q ∨ InRange base size q ∨ e.get? q = none) ∧ Kept e d2 ∧
    ∀ q, (e.get? q).isSome → live d2 q = live e q)

theorem HF.bout {m : MachineData} {nb : Nat} {e d2 : DataMem} (h : HF m nb e d2) (t0 : wordN e (R 320 m) 4 = 0) :
    BOut m nb (wordN e (R 320 m + BitVec.ofNat 64 4) 4).toNat e d2 :=
  ⟨h.2.1 t0, h.2.2.1 t0⟩

/-- `bits_base`'s heap call `b` from `a` with offset `off`: as `AHxBd.BB`, the offset a parameter. -/
structure BBo (m a b : MachineData) (off : Nat) : Prop where
  rsp : rspOf b = R 240 m
  rdi : reg b .rdi = R 240 m + BitVec.ofNat 64 104
  rsi : reg b .rsi = word m.dmem (MOf m + BitVec.ofNat 64 8)
  rdx : reg b .rdx = word m.dmem (MOf m + BitVec.ofNat 64 16)
  rcx : reg b .rcx = reg m .rcx
  r8 : reg b .r8 = BitVec.ofNat 64 (fpOf m)
  heap : BitsBase.heap b
  off : BitsBase.offOf b = off
  so : SameOutside a.dmem b.dmem (WinN N m)
  kp : Kept a.dmem b.dmem
  df : b.df = false

/-- At the call: `bits_base`'s arguments (the tag `tg`, the offset `off`, the count `nb`), the arm's frame words, and
a machine `a` with the arm's RSP whose `Mem` facts hold, memory since changed only in the arm's window. -/
structure BbAt (m a : MachineData) (tg nb off : Nat) (d : MachineData) : Prop where
  rsp : rspOf d = R 240 m
  rdi : reg d .rdi = R 240 m + BitVec.ofNat 64 104
  rsi : reg d .rsi = word m.dmem (MOf m + BitVec.ofNat 64 8)
  rdx : reg d .rdx = word m.dmem (MOf m + BitVec.ofNat 64 16)
  rcx : reg d .rcx = reg m .rcx
  r8 : reg d .r8 = BitVec.ofNat 64 (fpOf m)
  r9 : (reg d .r9).toNat % 2 ^ 32 = tg
  off : BitsBase.offOf d = off
  len : BitsBase.lenOf d = nb
  cf : CallFrame m (R 240 m) (ws32 m) d
  ma : MemAt N a (MOf m)
  ra : rspOf a = rspOf m
  fa : SameOutside a.dmem d.dmem (WinN N m)
  ka : Kept a.dmem d.dmem
  df0 : m.df = false

section
variable [XHostV]

/-- Back from `bits_base`: see the module doc. -/
structure BbRet (m a : MachineData) (tg nb off : Nat) (d d2 : MachineData) : Prop where
  rsp : rspOf d2 = R 240 m + BitVec.ofNat 64 8
  cs : ∀ r, calleeSaved r = true → reg d2 r = reg d r
  ws : WordsAt d2.dmem (R 240 m) (ws32 m)
  df : d2.df = m.df
  mp : Mapped d2.dmem (R 240 m) 248
  kb : ∀ t, t < 248 → ¬(104 ≤ t ∧ t < 120) →
    d2.dmem.get? (R 240 m + BitVec.ofNat 64 t) = d.dmem.get? (R 240 m + BitVec.ofNat 64 t)
  stack : tg ≠ 1 → BOut m nb (fpOf m + off) a.dmem d2.dmem
  heap : tg = 1 → ∃ b dl e : MachineData, BBo m a b off ∧ BitsBase.AtLog b dl ∧ ExecLogAt.Post dl e ∧
    MemAt N (withMem a e.dmem) (MOf m) ∧ memOf e.dmem (MOf m) = memOf a.dmem (MOf m) ∧ HF m nb e.dmem d2.dmem ∧
    SameOutside a.dmem e.dmem (AY m a (reg m .rcx)) ∧ memBlocks e.dmem (MOf m) = memBlocks a.dmem (MOf m)

/-- After `log_at` returned with memory `e` (its result at `R 320`), `bits_base` with count `nb` and the arm's rest,
whose success from base `K` is `run K`: `log_at`'s `Err` box passed on; `Ok(K)` past `MAX_CELLS` a box; else, on
`run K`'s success, `Ok` and its `Mem`. -/
def HQg (m : MachineData) (nb : Nat) (run : Nat → Option MemW) (e : DataMem) (m' : MachineData) : Prop :=
  (wordN e (R 320 m) 4 = 1 → reg m' .rax = word e (R 320 m + BitVec.ofNat 64 8) ∧
    SameOutside e m'.dmem (WinN N m) ∧ Kept e m'.dmem) ∧
  (wordN e (R 320 m) 4 = 0 →
    (2 ^ 28 < (wordN e (R 320 m + BitVec.ofNat 64 4) 4).toNat + nb → BoxM m (withMem m e) m' (reg m' .rax) 6) ∧
    ((wordN e (R 320 m + BitVec.ofNat 64 4) 4).toNat + nb ≤ 2 ^ 28 → ∀ mw,
      run (wordN e (R 320 m + BitVec.ofNat 64 4) 4).toNat = some mw →
      reg m' .rax = 0 ∧ MemEff e m'.dmem (MOf m) (WinN N m) mw))

/-- A heap destination's postcondition, from `a`: `bits_base`'s call `b`, `log_at`'s call `d` and return `e` with its
contract, the `Mem`'s model at `e` that of `a`, then `HQg`. -/
def LogG (m a : MachineData) (off nb : Nat) (run : Nat → Option MemW) (m' : MachineData) : Prop :=
  ∃ b d e : MachineData, BBo m a b off ∧ BitsBase.AtLog b d ∧ ExecLogAt.Post d e ∧
    memOf e.dmem (MOf m) = memOf a.dmem (MOf m) ∧ HQg m nb run e.dmem m'

end

end

variable [AllocModel] [XHostV]

/-- **A `bits_base` call**: see the module doc. -/
theorem bbCall {k i : Nat} (hbb : Spec (Labels.label bbL) BitsBase.Pre BitsBase.Post) {env : Env}
    {m a : MachineData} {tg nb off : Nat} {st : MachineState} (hpc : Stop.Ok env k st (.call bbL i))
    (hB : BbAt m a tg nb off st.data)
    (hlp : tg = 1 → ∀ b, BBo m a b off → ∀ d, BitsBase.AtLog b d → BitsBase.LogPre b d)
    (hsep : tg = 1 → ∀ q, InRange (reg m .rcx) 96 q ∨ GPowN.FrN a.dmem (reg m .rcx) q →
      ¬InRange (MOf m) 144 q ∧ ¬InMem a.dmem (MOf m) q ∧ ¬WinN N m q)
    {Rt : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i) → BbRet m a tg nb off st.data st2.data →
      Eventually (stepX) Rt st2) :
    Eventually (stepX) Rt st := by
  obtain ⟨g1, g2, g3, g4, hc⟩ := g240 hB.ma hB.ra
  have hF := fr240 hB.ma hB.ra hB.ka
  have hFn := hF.2
  unfold NoWrap at hFn
  have eWa : W N a = W N m := by unfold W; rw [hB.ra]
  have wGa := hB.ma.stk.wG
  rw [eWa] at wGa
  have hka1 := hB.ka
  have hfa1 := hB.fa
  have hF1 : Mapped st.data.dmem (R 240 m) 248 := hF.1
  have hsp1 := hB.rsp
  have hdi1 := hB.rdi
  have hdf1 : st.data.df = false := hB.cf.df.trans hB.df0
  have hfpB : BitsBase.fpOf st.data = fpOf m := by
    unfold BitsBase.fpOf; rw [hB.r8, BitVec.toNat_ofNat]; unfold fpOf; omega
  have l648 : (W 648 st.data).toNat = (rspOf m).toNat - 240 - (stack + 648) := by
    unfold W; rw [hsp1, toNat_below (by rw [g1]; omega_only [g3, hc]), g1]
  have hW1 : ∀ q, BitsBase.Wb st.data q → WinN N m q := fun q h => by
    unfold BitsBase.Wb at h
    unfold WinN
    rw [X86.Sym.inRange_iff (by rw [l648]; omega_only [g3, g4, g2, hc]), l648] at h
    rw [X86.Sym.inRange_iff g4, g2]
    omega_only [h, g3, hc]
  have hO1 : ∀ q, InRange (R 240 m + BitVec.ofNat 64 104) 16 q → WinN N m q := fun q h => by
    rw [← inR_eq (p := R 240 m + BitVec.ofNat 64 104) (q := q), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact win240 hB.ma hB.ra (by have := h; unfold InRange at this; omega)
  have hP0 : ∀ (lp : BitsBase.heap st.data → ∀ d, BitsBase.AtLog st.data d → BitsBase.LogPre st.data d),
      BitsBase.Pre st.data := fun lp => by
    refine ⟨by rw [hsp1, g1]; omega_only [g3, hc], ?_, ?_, ?_, ?_, hdf1, ?_, ?_, ?_, ?_, lp⟩
    · have h16 := hB.ma.al
      rw [hB.ra] at h16
      rw [hsp1, g1]
      omega_only [h16, g3, hc]
    · have hm := hB.ma.stk.wMap.of_kept hka1
      rw [eWa] at hm
      exact mapped_sub hm (by unfold NoWrap; omega_only [g4]) (by rw [l648, g2]; omega_only [g3, hc])
        (by rw [l648, g2]; omega_only [g3, hc])
    · unfold NoWrap; rw [l648]; omega_only [g3, g4, g2, hc]
    · exact apart_symm (LogBelow.apart_in (apart_symm wGa) (by rw [l648, g2]; omega_only [g3, hc])
        (by rw [l648, g2]; omega_only [g3, hc]))
    · unfold BitsBase.outOf; rw [hdi1]
      exact (frame_part hF1 hF.2 (Kept.refl _) (o := 104) (n := 16) (by decide) (by decide)).1
    · unfold BitsBase.outOf; rw [hdi1]
      exact (frame_part hF1 hF.2 (Kept.refl _) (o := 104) (n := 16) (by decide) (by decide)).2
    · unfold BitsBase.outOf; rw [hdi1]
      exact apart_symm (LogBelow.apart_in (apart_symm wGa)
        (by rw [frame_nat hF.2 (by decide), g1, g2]; omega_only [g3, hc])
        (by rw [frame_nat hF.2 (by decide), g1, g2]; omega_only [g3, hc]))
    · unfold BitsBase.outOf Apart; rw [hdi1, frame_nat hF.2 (by decide), l648, g1]; omega_only [g3, hc]
  have hreg : ∀ t, t < 248 → ¬InRange base size (R 240 m + BitVec.ofNat 64 t) := fun t ht h => by
    obtain ⟨e1, e2⟩ := Dlog.inRange_at h
    have hwq := win240 hB.ma hB.ra ht
    rw [e1] at hwq
    exact base_notWinN hB.ma hB.ra _ e2 hwq
  have et : ∀ t, t < 248 → (R 240 m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 240 + t := fun t ht => by
    rw [toNat_add_ofNat _ _ (by omega_only [g1, g3, g4, g2, ht, hc]), g1]
  -- the bytes of `R 240` outside the result miss what `bits_base` changes itself
  have notY : ∀ t, t < 248 → ¬(104 ≤ t ∧ t < 120) → ∀ d : DataMem, (d.get? (R 240 m + BitVec.ofNat 64 t)).isSome →
      ¬BitsBase.Y st.data d (R 240 m + BitVec.ofNat 64 t) := by
    intro t ht hno d hn hx
    rcases hx with hx | hx | hx | hx
    · unfold BitsBase.Wb at hx
      rw [X86.Sym.inRange_iff (by rw [l648]; omega_only [g3, g4, g2, hc]), l648, et t ht] at hx
      omega_only [hx, g3, hc]
    · unfold BitsBase.outOf at hx
      rw [hdi1, X86.Sym.inRange_iff (by rw [frame_nat hF.2 (by decide)]; omega), frame_nat hF.2 (by decide),
        et t ht, g1] at hx
      omega_only [hx, hno, ht, g3, hc]
    · exact hreg t ht hx
    · rw [hx] at hn; exact absurd hn (by decide)
  by_cases htg : tg = 1
  · -- heap: `bits_base` calls `log_at`
    have hh : BitsBase.heap st.data := by unfold BitsBase.heap; rw [hB.r9]; exact htg
    have hBB : BBo m a st.data off := ⟨hsp1, hdi1, hB.rsi, hB.rdx, hB.rcx, hB.r8, hh, hB.off, hfa1, hka1, hdf1⟩
    have hlenB := hB.len
    have hP := hP0 fun _ d hat => hlp htg _ hBB d hat
    refine call_leaf hpc hbb hP fun st2 hpc2 hsp2 hq2 => ?_
    obtain ⟨d, e, hat, ⟨hpost, hOd⟩, hfin⟩ := hq2.2.2.1 hh
    have hLP := (hlp htg _ hBB d hat).1
    have hcs2 : ∀ r, calleeSaved r = true → reg st2.data r = reg st.data r := hq2.2.2.2.1
    have hsd : rspOf d = R 240 m - BitVec.ofNat 64 112 := by rw [hat.rsp]; show rspOf st.data - _ = _; rw [hsp1]
    have l112 : (rspOf d).toNat = (rspOf m).toNat - 352 := by
      rw [hsd, toNat_below (by rw [g1]; omega_only [g3, hc]), g1]; omega_only [g3, hc]
    have l536 : (W 536 d).toNat = (rspOf m).toNat - 352 - (stack + 536) := by
      unfold W; rw [toNat_below (by rw [l112]; omega_only [g3, hc]), l112]
    have e320 : ExecLogAt.outOf d = R 320 m := by
      unfold ExecLogAt.outOf; rw [hat.rdi]
      show rspOf st.data - BitVec.ofNat 64 80 = _
      rw [hsp1]; unfold R; rw [rsub _ _ _ (by decide)]
    have l320 : (R 320 m).toNat = (rspOf m).toNat - 320 := toNat_below (by omega_only [g3, hc])
    have hWd : ∀ q, InRange (W 536 d) (stack + 536) q ∨ InRange (ExecLogAt.outOf d) 16 q → WinN N m q :=
      fun q h => by
        unfold WinN
        rw [X86.Sym.inRange_iff g4, g2]
        rcases h with h | h
        · rw [X86.Sym.inRange_iff (by rw [l536]; omega_only [g3, g4, g2, hc]), l536] at h
          omega_only [h, g3, hc]
        · rw [e320, X86.Sym.inRange_iff (by rw [l320]; omega_only [g3, g4, g2, hc]), l320] at h
          omega_only [h, g3, hc]
    have l112' : (R 112 st.data).toNat = (rspOf m).toNat - 352 := by
      rw [← hat.rsp]; exact l112
    have hR112 : ∀ q, InRange (R 112 st.data) 112 q → WinN N m q := fun q h => by
      unfold WinN
      rw [X86.Sym.inRange_iff g4, g2]
      rw [X86.Sym.inRange_iff (by rw [l112']; omega_only [g3, g4, g2, hc]), l112'] at h
      omega_only [h, g3, hc]
    have hfad : SameOutside a.dmem d.dmem (WinN N m) :=
      (hfa1.trans hat.so).mono fun q h => h.elim id (hR112 q)
    have hgs : ExecLogAt.gOf d = reg m .rcx := hat.rcx.trans hB.rcx
    obtain ⟨hA, hO, hso, hmp⟩ := memLog hB.ma hB.ra hfad (hka1.trans hat.kp) hLP hpost hOd hWd hgs (hsep htg)
    have hMI := hB.ma.inv
    have hYm : ∀ q, AY m a (reg m .rcx) q → ¬InRange (MOf m) 144 q ∧ ¬InMem a.dmem (MOf m) q := fun q h => by
      have hdr : ∀ {B : BitVec 64} {n : Nat}, Apart (MOf m) 144 B n → NoWrap B n → InRange B n q →
          ¬InRange (MOf m) 144 q := fun hap hnw hq hM => by
        obtain ⟨i1, i2⟩ := inRange_eq hM
        rw [← i2] at hq
        exact not_inRange_of_apart hap hB.ma.hNw hnw i1 hq
      rcases h with h | h | h | h | h
      · have hW := hB.ma.hW
        rw [eWa] at hW
        exact ⟨hdr hW (by unfold NoWrap; omega) h, hB.ma.notMemQ (by rw [winEq hB.ra]; exact h)⟩
      · exact ⟨(hsep htg q (.inl h)).1, (hsep htg q (.inl h)).2.1⟩
      · exact ⟨(hsep htg q (.inr h)).1, (hsep htg q (.inr h)).2.1⟩
      · exact ⟨hdr hB.ma.hG base_nw h, notMem_reg hMI (.inl h)⟩
      · refine ⟨fun hM => ?_, notMem_reg hMI (.inr h)⟩
        obtain ⟨i1, i2⟩ := inRange_eq hM
        have := hB.ma.hMap _ i1
        rw [i2, h] at this
        exact absurd this (by decide)
    have hFt := Put.foot_keep hMI hso hYm hB.ma.hNw
    have eB : memBlocks e.dmem (MOf m) = memBlocks a.dmem (MOf m) := Put.blocks_eq hFt.hdr hFt.arr
    have htg2 := log_tag hpost
    rw [e320] at htg2
    have r80 : R 80 st.data = R 320 m := hat.rdi.symm.trans e320
    unfold BitsBase.HFin at hfin
    rw [r80, hlenB] at hfin
    have hYo : ∀ q, BitsBase.Wb st.data q ∨ InRange (BitsBase.outOf st.data) 16 q → WinN N m q := fun q h => by
      rcases h with h | h
      · exact hW1 q h
      · unfold BitsBase.outOf at h; rw [hdi1] at h; exact hO1 q h
    have hHF : HF m nb e.dmem st2.data.dmem := by
      refine ⟨htg2, fun t0 hle => ?_, fun t0 hgt => ?_, fun t1 => ?_⟩
      · obtain ⟨o1, o2, o3, o4⟩ := (hfin.1 t0).1 hle
        unfold BitsBase.outOf at o1 o2
        rw [hdi1] at o1 o2
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at o2
        exact ⟨o1, o2, o3.mono fun q h => hYo q (h.elim .inl fun h => .inr (h.mono (by decide))), o4⟩
      · obtain ⟨o1, o2, o3, o4, o5⟩ := (hfin.1 t0).2 hgt
        unfold BitsBase.outOf at o1 o2
        rw [hdi1] at o1 o2
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at o2
        refine ⟨o1, o2, o3.mono fun q h => ?_, o4, o5⟩
        rcases h with h | h | h | h
        · exact .inl (hW1 q h)
        · exact .inl (hYo q (.inr h))
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · obtain ⟨o1, o2, o3, o4⟩ := hfin.2 t1
        unfold BitsBase.outOf at o1 o2
        rw [hdi1] at o1 o2
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at o2
        rw [r80] at o2
        exact ⟨o1, o2, o3.mono hYo, o4⟩
    have hY2 : SameOutside e.dmem st2.data.dmem (BitsBase.Y st.data e.dmem) ∧ Kept e.dmem st2.data.dmem := by
      rcases htg2 with t0 | t1
      · by_cases hle : (wordN e.dmem (R 320 m + BitVec.ofNat 64 4) 4).toNat + nb ≤ 2 ^ 28
        · obtain ⟨-, -, o3, o4⟩ := (hfin.1 t0).1 hle
          exact ⟨o3.mono fun q h => h.elim .inl fun h => .inr (.inl (h.mono (by decide))), o4⟩
        · obtain ⟨-, -, o3, o4, -⟩ := (hfin.1 t0).2 (Nat.lt_of_not_le hle)
          exact ⟨o3, o4⟩
      · obtain ⟨-, -, o3, o4⟩ := hfin.2 t1
        exact ⟨o3.mono fun q h => h.elim .inl fun h => .inr (.inl h), o4⟩
    have hwm : Mapped e.dmem (W N m) (stack + N + 8) := by
      have h := hA.stk.wMap
      rwa [show W N (withMem a e.dmem) = W N m from eWa] at h
    have hX1 := (hat.so.trans (log_eff hLP hpost hOd).1).trans hY2.1
    have frs : ∀ q, GPowN.FrN d.dmem (ExecLogAt.gOf d) q ↔ GPowN.FrN a.dmem (reg m .rcx) q := fun q => by
      rw [hgs]; exact frN_same hfad fun i hi => (hsep htg _ (.inl (inR96 _ hi))).2.2
    have notX : ∀ t, t < 248 → ¬(104 ≤ t ∧ t < 120) → ¬((InRange (R 112 st.data) 112 (R 240 m + BitVec.ofNat 64 t) ∨
        LY d (R 240 m + BitVec.ofNat 64 t)) ∨ BitsBase.Y st.data e.dmem (R 240 m + BitVec.ofNat 64 t)) := by
      intro t ht hno hx
      have hwq := win240 hB.ma hB.ra ht
      have hmq : (e.dmem.get? (R 240 m + BitVec.ofNat 64 t)).isSome := by
        have hq := hwq
        unfold WinN at hq
        obtain ⟨i1, i2⟩ := inRange_eq hq
        rw [← i2]
        exact hwm _ i1
      rcases hx with (hx | hx) | hx
      · rw [X86.Sym.inRange_iff (by rw [l112']; omega_only [g3, g4, g2, hc]), l112', et t ht] at hx
        omega_only [hx, g3, hc]
      · rcases hx with hx | hx | hx | hx | hx | hx
        · rw [X86.Sym.inRange_iff (by rw [l536]; omega_only [g3, g4, g2, hc]), l536, et t ht] at hx
          omega_only [hx, g3, hc]
        · rw [e320, X86.Sym.inRange_iff (by rw [l320]; omega_only [g3, g4, g2, hc]), l320, et t ht] at hx
          omega_only [hx, g3, hc]
        · rw [hgs] at hx
          exact (hsep htg _ (.inl hx)).2.2 hwq
        · exact (hsep htg _ (.inr ((frs _).1 hx))).2.2 hwq
        · exact hreg t ht hx
        · have := hat.kp _ (hF1 t ht)
          rw [hx] at this
          exact absurd this (by decide)
      · exact notY t ht hno e.dmem hmq hx
    refine cont st2 hpc2 ⟨hsp2.trans (by rw [hsp1]), hcs2,
      hB.cf.words.keep hX1 fun p hp i hi => by
        have hp1 : 192 ≤ p.1 ∧ p.1 ≤ 240 := by
          simp only [ws32, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact notX (p.1 + i) (by omega) (by omega),
      hq2.2.2.2.2.trans hB.cf.df, fun t ht => hY2.2 _ (by
        have hq := win240 hB.ma hB.ra ht
        unfold WinN at hq
        obtain ⟨i1, i2⟩ := inRange_eq hq
        have h' := hwm _ i1
        rwa [i2] at h'),
      fun t ht hno => hX1 _ (notX t ht hno), fun h => absurd htg h,
      fun _ => ⟨st.data, d, e, hBB, hat, hpost, hA, hO, hHF, hso, eB⟩⟩
  · -- stack
    have hnh : ¬BitsBase.heap st.data := fun hh => htg (hB.r9.symm.trans hh)
    have hP := hP0 fun hh => absurd hh hnh
    have efit : BitsBase.fpOf st.data + BitsBase.offOf st.data + BitsBase.lenOf st.data = fpOf m + off + nb := by
      rw [hfpB, hB.off, hB.len]
    have hQ' : ∀ d' : MachineData, BitsBase.Post st.data d' →
        SameOutside st.data.dmem d'.dmem (BitsBase.Y st.data st.data.dmem) ∧ Kept st.data.dmem d'.dmem :=
      fun d' hq => by
        by_cases hf : BitsBase.fpOf st.data + BitsBase.offOf st.data + BitsBase.lenOf st.data ≤ 2 ^ 28
        · obtain ⟨-, -, so, kp⟩ := hq.1 hnh hf
          exact ⟨so.mono fun q h => h.elim .inl fun h => .inr (.inl (h.mono (by decide))), kp⟩
        · obtain ⟨-, -, so, kp, -⟩ := hq.2.1 hnh (Nat.lt_of_not_le hf)
          exact ⟨so, kp⟩
    refine CallFrame.step hB.cf hpc hbb hP (X := BitsBase.Y st.data st.data.dmem)
      (fun d' hq => ⟨(hQ' d' hq).1, hq.2.2.2.1, (hQ' d' hq).2, hq.2.2.2.2⟩) (fun p hp j hj hx => ?_)
      fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => ?_
    · have hp1 : 192 ≤ p.1 ∧ p.1 ≤ 240 := by
        simp only [ws32, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      exact notY (p.1 + j) (by omega) (by omega) _ (hF1 _ (by omega)) hx
    obtain ⟨hso2, hk12⟩ := hQ' _ hq2
    have hl1 : ∀ q, live st.data.dmem q = live a.dmem q := live_eq hfa1 (base_notWinN hB.ma hB.ra)
    have hBO : BOut m nb (fpOf m + off) a.dmem st2.data.dmem := by
      refine ⟨fun hle => ?_, fun hgt => ?_⟩
      · obtain ⟨t0, v4, so, kp⟩ := hq2.1 hnh (by rw [efit]; exact hle)
        unfold BitsBase.outOf at t0 v4 so
        rw [hdi1] at t0 so
        rw [hdi1, BitVec.add_assoc, ← BitVec.ofNat_add, hfpB, hB.off] at v4
        exact ⟨t0, v4, (hfa1.trans so).mono fun q h => by
          rcases h with h | h | h
          · exact h
          · exact hW1 q h
          · exact hO1 q (h.mono (by decide)), hka1.trans kp⟩
      · obtain ⟨t1, bx, so, kp, lv⟩ := hq2.2.1 hnh (by rw [efit]; exact hgt)
        unfold BitsBase.outOf at t1 bx
        rw [hdi1] at t1
        rw [hdi1, BitVec.add_assoc, ← BitVec.ofNat_add] at bx
        obtain ⟨b0, b16, bF, bL, b4⟩ := bx
        refine ⟨t1, ⟨b0, b16, KWordAt.fresh_of hka1 bF, bL, b4⟩, (hfa1.trans so).mono fun q h => ?_,
          hka1.trans kp, fun q hq => by rw [lv q (hka1 q hq), hl1]⟩
        rcases h with h | h | h | h | h
        · exact .inl h
        · exact .inl (hW1 q h)
        · unfold BitsBase.outOf at h; rw [hdi1] at h; exact .inl (hO1 q h)
        · exact .inr (.inl h)
        · refine .inr (.inr ?_)
          rcases ha : a.dmem.get? q with _ | x
          · rfl
          · have := hka1 q (by rw [ha]; rfl)
            rw [h] at this
            exact absurd this (by decide)
    refine cont st2 hpc2 ⟨hsp2.trans (by rw [hsp1]), hcs2, hcf2.words, hcf2.df, hF1.of_kept hk12,
      fun t ht hno => hso2 _ (notY t ht hno _ (hF1 t ht)), fun _ => hBO, fun h => absurd h htg⟩

end

end X86.Pilot.AHxBb
