module

public import X86.Auto.GrindFromVals
public import X86.Auto.GrindFromSetup

/-!
# `grind_from`: the search's invariants, the choice of loop (`step3`)

`Srch`: what the search keeps (`Wr`, `self`, the copy and the template, the lane in ghost 21). Below ten bits the
batch loop: `I4` at its head (batch `b` = ghost 22 over 64, at most the least nonce's), `I5` back from `first_nonce`
(its result over batch `b`, `fnRes`). Else the windows: `I6` back from `find_first` on window 0 (its result, `ffRes`),
`I7` back from the hit's `first_nonce`, `I8` at the window loop's head (start `w`, ghost 29), `I9` and `I10` back
from its `find_first` and `first_nonce`; `I11` at the join (the nonce, ghost 34). `n0` is the least passing nonce.
-/

namespace X86.Auto.GrindFrom

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Grind_from_9406dc17
  X86.Pilot.ProverTr X86.Pilot.GrindN X86.Pilot.GFr
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.AddScalar (selfOf)
open X86.Pilot.FoldReduce (Enc)

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

def Srch (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Wr m d.dmem ∧ SK m d.dmem ∧ TAt d.dmem (S m + BitVec.ofNat 64 3008) (tA (tIn m)) ∧ Tpl m d.dmem ∧
    g 21 = BitVec.ofNat 64 (laneN (tIn m))
abbrev bN (g : Nat → BitVec 64) : Nat := (g 22).toNat / 64
def I4 (m : MachineData) (n0 : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Srch m g d ∧ g 22 = BitVec.ofNat 64 (64 * bN g) ∧ bN g ≤ n0 / 64
def I5 (m : MachineData) (n0 : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  I4 m n0 g d ∧ ((g 23 = 1 ∧ g 24 = BitVec.ofNat 64 n0 ∧ bN g = n0 / 64) ∨ (g 23 = 0 ∧ bN g < n0 / 64))
abbrev Wb (m : MachineData) : Nat := Wn (bitsOf m)
def Hi (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Srch m g d ∧ g 20 = BitVec.ofNat 64 (Wb m) ∧ 10 ≤ bitsOf m
def I6 (m : MachineData) (n0 : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Hi m g d ∧ Enc (if n0 / 64 < 0 + Wb m then some (n0 / 64 - 0) else none) (g 25) (g 26)
def I7 (m : MachineData) (n0 : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Hi m g d ∧ g 27 = 1 ∧ g 28 = BitVec.ofNat 64 n0
abbrev wN (g : Nat → BitVec 64) : Nat := (g 29).toNat
def I8 (m : MachineData) (n0 : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Hi m g d ∧ wN g ≤ n0 / 64
def I9 (m : MachineData) (n0 : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  I8 m n0 g d ∧ Enc (if n0 / 64 < wN g + Wb m then some (n0 / 64 - wN g) else none) (g 30) (g 31)
def I10 (m : MachineData) (n0 : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  I8 m n0 g d ∧ g 32 = 1 ∧ g 33 = BitVec.ofNat 64 n0
def I11 (m : MachineData) (n0 : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Wr m d.dmem ∧ SK m d.dmem ∧ g 34 = BitVec.ofNat 64 n0

/-- The least passing nonce. -/
structure N0 (m : MachineData) (n0 : Nat) : Prop where
  is : IsNonce (tIn m) (bitsOf m) 0 n0
  lt : n0 + 1 < 2 ^ 64

/-- **`find_first`'s precondition** at a call from the frame: its window the frame's first 2936 bytes, the captures
at 2968 pointing to the template (3240), the lane (3000), `from` (2960) and `bits` (2948). -/
theorem ffPreV (hpre : PreV m) {d : MachineData} (hk : Kept m.dmem d.dmem) (hw : Wr m d.dmem)
    (hsp : rspOf d = S m + BitVec.ofNat 64 2928) (hbc : FindFirst.bc d = S m + BitVec.ofNat 64 2968)
    (hfp : FindFirst.fromP d = S m + BitVec.ofNat 64 2960) (hlp : FindFirst.laneP d = S m + BitVec.ofNat 64 3000)
    (hbp : FindFirst.bitsP d = S m + BitVec.ofNat 64 2948) (htp : FindFirst.tplP d = S m + BitVec.ofNat 64 3240)
    (hl : FindFirst.lane d = laneN (tIn m)) (hb : FindFirst.bits d = bitsOf m) (hdf : d.df = false) :
    FindFirst.PreV d := by
  have hn := nwS hpre
  unfold NoWrap at hn
  have hW0 : FindFirst.W d = S m + BitVec.ofNat 64 0 := by
    unfold FindFirst.W; rw [hsp, sub_off _ (by decide)]
  refine ⟨((sepAt hpre hk).pieces (ns := [3496, 232, 192, 32, 32]) (no := 2) rfl rfl
    (P := [(0, 0, 2936), (0, 2968, 32), (0, 2960, 8), (0, 3000, 8), (0, 2948, 1)])
    (Q := [(0, 3240, 200), (2, 0, 192), (3, 0, 32), (4, 0, 32)]) (by decide +kernel)).congr ?_ ?_,
    tabs hpre hw, ?_, hdf, by rw [hl]; have := laneN_lt hpre.n4; omega, by rw [hb]; exact hpre.bits⟩
  · simp [pc, own, FindFirst.own, hW0, hbc, hfp, hlp, hbp, S]
  · simp [pc, own, ro, FindFirst.ro, htp, S]
  · rw [hsp, toNat_add_ofNat _ _ (by omega)]
    omega

/-- **The choice of loop**: below ten bits the batch loop's head, else `find_first` on window 0. -/
theorem step3 (hp : Placed code k) (hpre : PreV m) {n0 : Nat} (hN : N0 m n0)
    (hff : Spec (Labels.label X86.Code.F.Find_first_c2cd4347.sym) FindFirst.PreV FindFirst.PostV)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 3488 [] c3 (I3 m) g st) :
    Eventually stepX (fun st' => (∃ g', At2H k m 3488 [] c4 (I4 m n0) g' st') ∨
      ∃ g', At2H k m 3488 [] c6 (I6 m n0) g' st') st := by
  obtain ⟨hW, hSK, hT, hTp⟩ := hA.p
  have hb : (m.regs.get64 .rsi).toNat % 4294967296 < 64 := hpre.bits
  have hcnt : (c3.envAt k g st.data).load 0 3232 8 = BitVec.ofNat 64 (tA (tIn m)).n := by
    rw [← ev_ldS, ldFr hpre hA rfl (by decide), show (3232 : Nat) = 3008 + 224 from rfl, add_ofNat_add]
    exact hT.2
  have hlane := laneT_eval _ hpre.n4 hcnt
  have hn := nwS hpre
  unfold NoWrap at hn
  have hv4 : ((c3.envAt k g st.data).vars 4).toNat % 2 ^ 32 = bitsOf m := by
    rw [vars_envAt, Fixed.rsi hA.fixed]; rfl
  refine hA.walk hp w3 (by walk_ret) ?_
  auto_leaves cut (
    refine leafToH hA (σ0 := [(22, .lit 0), (21, laneT)]) (B := c4) (P' := I4 m n0) (by decide +kernel)
      fun st' hm hc => ⟨fun _ h => (nomatch h), ?_, fun hB => .inl ⟨_, hB⟩⟩
    have e21 : edgeG [(22, .lit 0), (21, laneT)] c3 c4 w3.S2 (c3.envAt k g st.data) 21 =
        laneT.eval (c3.envAt k g st.data) := by apply At2H.g'_eq; decide +kernel
    have e22 : edgeG [(22, .lit 0), (21, laneT)] c3 c4 w3.S2 (c3.envAt k g st.data) 22 = (Sym.lit 0).eval
        (c3.envAt k g st.data) := by apply At2H.g'_eq; decide +kernel
    have hfr := frLeaf hpre hW hSK (At2H.leafFr hA rfl hm (by decide +kernel))
    have hct := leafCT hpre hA rfl hm (by decide +kernel) hT hTp
    exact ⟨⟨hfr.1, hfr.2, hct.1, hct.2, by rw [e21, hlane]⟩, by simp only [bN, e22, ev_lit]; rfl,
      by simp [bN, e22, ev_lit]⟩)
    call (
    refine fun st1 hl => (At2H.callStackW hA hff ok36 rfl (P' := I6 m n0)
      (fun st1 hm hk hdf _ _ _ => ?_) (fun st1 st2 hm hq => ?_) (fun st1 st2 hm hq _ => ?_) st1 hl).mono
      fun _ h => .inr ⟨_, h⟩
    all_goals
      have hsi := At2H.argFr hA hm (sz := 3496) rfl .rsi 2968 (by decide +kernel)
      have hsp := At2H.argFr hA hm (sz := 3496) rfl .rsp 2928 (by decide +kernel)
      rw [show fb m 3488 = S m from rfl] at hsi hsp
      dsimp only [reg] at hsi hsp
      have hW0 : FindFirst.W st1.data = S m + BitVec.ofNat 64 0 := by
        unfold FindFirst.W; rw [show rspOf st1.data = _ from hsp, sub_off _ (by decide)]
      have hbc : FindFirst.bc st1.data = S m + BitVec.ofNat 64 2968 := hsi
      have hfp : FindFirst.fromP st1.data = S m + BitVec.ofNat 64 2960 := by
        rw [FindFirst.fromP, hbc, ← add_ofNat_add]; exact frPtr hA rfl hm (by decide) (by decide +kernel)
      have hlp : FindFirst.laneP st1.data = S m + BitVec.ofNat 64 3000 := by
        rw [FindFirst.laneP, hbc, ← add_ofNat_add]; exact frPtr hA rfl hm (by decide) (by decide +kernel)
      have hbp : FindFirst.bitsP st1.data = S m + BitVec.ofNat 64 2948 := by
        rw [FindFirst.bitsP, hbc, ← add_ofNat_add]; exact frPtr hA rfl hm (by decide) (by decide +kernel)
      have htp : FindFirst.tplP st1.data = S m + BitVec.ofNat 64 3240 := by
        rw [FindFirst.tplP, hbc]; exact frPtr hA rfl hm (by decide) (by decide +kernel)
      have hfr := frLeaf hpre hW hSK (At2H.leafFr hA rfl hm (by decide +kernel))
      have h10 := b_ge10 _ hv4 hl.2.1.2.1
      have hl25 : FindFirst.lane st1.data = laneN (tIn m) := by
        rw [FindFirst.lane, hlp, gS hA, At2H.leafWord hA hm (r := 0) rfl (o := 3000) (t := laneT) (by decide)
          (by decide +kernel), hlane, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := laneN_lt hpre.n4; omega)]
      have hbits : FindFirst.bits st1.data = bitsOf m := by
        rw [FindFirst.bits, hbp]
        exact knownBits hpre hA rfl hm (by decide +kernel) (by decide +kernel)
      have hT1 := leafCT hpre hA rfl hm (by decide +kernel) hT hTp
    · exact ffPreV hpre hk hfr.1 hsp hbc hfp hlp hbp htp hl25 hbits (hdf.trans hpre.df)
    · exact ⟨hq.1.same.mono fun a ⟨c, hc, h⟩ => .inl (by rw [List.mem_singleton.mp hc] at h; exact h), hq.1.saved⟩
    · have hF : SameOutside st1.data.dmem st2.data.dmem fun a =>
          ∃ p ∈ [(0, 2928)], In (S m + BitVec.ofNat 64 p.1, p.2) a := hq.1.same.mono fun a ⟨c, hc, h⟩ =>
        ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hc, hW0] at h; exact h⟩
      have hW2 := frStepO hpre (by decide) hfr.1 hfr.2 hF
      have hct := keepCT hpre hT1.1 hT1.2 (keepFr hpre hF (o := 3008) (l := 432) (by decide) (by decide))
      have e20 : gCH [(20, winT), (21, laneT)] [(.rax, 25), (.rdx, 26)] [] c3 c6
          (relinE [(20, winT), (21, laneT)] c3.toCut c6.toCut w3.S1) (c3.envAt k g st.data) st2.data 20 =
          winT.eval (c3.envAt k g st.data) := by apply gC_eq_sv <;> first | rfl | decide +kernel
      have e21 : gCH [(20, winT), (21, laneT)] [(.rax, 25), (.rdx, 26)] [] c3 c6
          (relinE [(20, winT), (21, laneT)] c3.toCut c6.toCut w3.S1) (c3.envAt k g st.data) st2.data 21 =
          laneT.eval (c3.envAt k g st.data) := by apply gC_eq_sv <;> first | rfl | decide +kernel
      reg_is hm .rdi winT as hdi
      reg_of hm .rdx as hdx
      have hres := ffRes hN.is hN.lt hpre.n4 hpre.bits (w := 0) (W := Wb m) (Nat.zero_le _) (d := st1.data)
        (by rw [htp]; exact hT1.2) hl25 (by simp only [FindFirst.wOf, reg, hdx])
        (by rw [FindFirst.frm, hfp, knownFr hA rfl hm (o := 2960) (t := .lit 0) (by decide +kernel)
          (by decide +kernel) (by decide), ev_lit]; rfl) hbits
        (by rw [FindFirst.nOf, reg, hdi, winT_eval _ hv4 h10 hpre.bits, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by have := (win_tab ⟨_, hpre.bits⟩ h10).2.2.2.2; dsimp only at this; omega)])
      refine ⟨⟨⟨hW2.1, hW2.2, hct.1, hct.2, by rw [e21, hlane]⟩, by rw [e20, winT_eval _ hv4 h10 hpre.bits], h10⟩,
        ?_⟩
      have := hq.2
      rw [hres] at this
      exact this)
    trap (
      refine leafNo fun hc => ?_
      have h10 := b_ge10 _ hv4 hc.2.1
      have := hc.1.symm.trans (win_ne _ hv4 h10 hpre.bits)
      exact absurd this (by decide))

end

end

end X86.Auto.GrindFrom
