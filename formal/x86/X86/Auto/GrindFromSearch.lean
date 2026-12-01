module

public import X86.Auto.GrindFromVals
public import X86.Auto.GrindFromSetup
public import X86.Auto.CallKit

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
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

def Srch (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Kp m d.dmem ∧ g 21 = BitVec.ofNat 64 (laneN (tIn m))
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

/-- **`first_nonce`'s precondition** at a call from the frame, lane in RSI. -/
theorem fnPreS (hpre : PreV m) {d : MachineData} (hk : Kept m.dmem d.dmem) (hK : Kp m d.dmem)
    (hdi : d.regs.get64 .rdi = S m + BitVec.ofNat 64 3032) (hsp : rspOf d = S m + BitVec.ofNat 64 2928)
    (hsi : d.regs.get64 .rsi = BitVec.ofNat 64 (laneN (tIn m))) (hdf : d.df = false) : FirstNonce.Pre d := by
  have := laneN_lt hpre.n4
  exact fnPre hpre hk hK.1 hdi hsp (by simp only [FirstNonce.atOf, hsi, BitVec.toNat_ofNat, Width.bits]; omega) hdf

/-- **Back from `first_nonce` on batch `b`** (its window at 96, the template the copy's lanes, lane in RSI): `Kp`
kept, the least nonce if `b` is its batch. -/
theorem fnPost (hpre : PreV m) {n0 b : Nat} (hN : N0 m n0) (hb : b ≤ n0 / 64) {d1 d2 : MachineData}
    (hK : Kp m d1.dmem) (hdi : d1.regs.get64 .rdi = S m + BitVec.ofNat 64 3032)
    (hsp : rspOf d1 = S m + BitVec.ofNat 64 2928) (hsi : d1.regs.get64 .rsi = BitVec.ofNat 64 (laneN (tIn m)))
    {env : Env} (h8 : d1.regs.get64 .r8 = maskT.eval env) (hv4 : (env.vars 4).toNat % 2 ^ 32 = bitsOf m)
    (hdx : d1.regs.get64 .rdx = BitVec.ofNat 64 (64 * b)) (hcx : d1.regs.get64 .rcx = enB (BitVec.ofNat 64 (64 * b)))
    (hq : FirstNonce.Post d1 d2) :
    Kp m d2.dmem ∧ ((d2.regs.get64 .rax = 1 ∧ d2.regs.get64 .rdx = BitVec.ofNat 64 n0 ∧ b = n0 / 64) ∨
      (d2.regs.get64 .rax = 0 ∧ b < n0 / 64)) := by
  refine ⟨kpEff hpre (by decide) (by decide) (firstNoncePostFr hsp (by decide) hq).1 hK, ?_⟩
  have h6 : 64 * b < 2 ^ 64 := by have := hN.lt; omega
  have := laneN_lt hpre.n4
  exact fnRes hN.is hN.lt hpre.n4 hpre.bits hb (by
    unfold FirstNonce.tplState; rw [FirstNonce.tplOf, hdi, show (3032 : Nat) = 3008 + 24 from rfl, add_ofNat_add]
    exact tAt_lanes hK.2.2.1) (by simp only [FirstNonce.atOf, hsi, BitVec.toNat_ofNat, Width.bits]; omega)
    (by rw [FirstNonce.maskOf, h8, maskT_eval _ hv4 hpre.bits])
    (by rw [FirstNonce.sOf, hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h6]) (by rw [FirstNonce.eOf, hcx]) hq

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

omit [XHostV] [AllocModel] in
/-- `find_first`'s captures (at `b + o`) from the four words they are read from. -/
theorem ffCaps {d : MachineData} {b : BitVec 64} {o : Nat} (hbc : FindFirst.bc d = b + BitVec.ofNat 64 o)
    {t l f p : BitVec 64} (h0 : word d.dmem (b + BitVec.ofNat 64 o) = t)
    (h1 : word d.dmem (b + BitVec.ofNat 64 (o + 8)) = l) (h2 : word d.dmem (b + BitVec.ofNat 64 (o + 16)) = f)
    (h3 : word d.dmem (b + BitVec.ofNat 64 (o + 24)) = p) :
    FindFirst.tplP d = t ∧ FindFirst.laneP d = l ∧ FindFirst.fromP d = f ∧ FindFirst.bitsP d = p := by
  refine ⟨by rw [FindFirst.tplP, hbc, h0], ?_, ?_, ?_⟩
  · rw [FindFirst.laneP, hbc, ← add_ofNat_add, h1]
  · rw [FindFirst.fromP, hbc, ← add_ofNat_add, h2]
  · rw [FindFirst.bitsP, hbc, ← add_ofNat_add, h3]

/-- `ff_caps hA hm hsi hl (: t)?`: `find_first`'s captures at a call leaf from the frame words at 2968 to 3000 (the
lane word's term `t` kept named if given, `hl` evaluating it): `htp`, `hlp`, `hfp`, `hbp`, the lane `hl25`, the bits
`hbits`. -/
syntax "ff_caps " term:max term:max term:max term:max (" : " term:max)? : tactic

macro_rules
  | `(tactic| ff_caps $hA $hm $hsi $hl $[: $t]?) => do
    let i := Lean.mkIdent
    let (htp, hlp, hfp, hbp, hl25, hbits) := (i `htp, i `hlp, i `hfp, i `hbp, i `hl25, i `hbits)
    let (d, n4, hpre, m) := (i `st1.data, i `hpre.n4, i `hpre, i `m)
    let wl ← match t with
      | some t => `(tactic| fr_word $hA $hm 3000 : $t as wl with (S $m))
      | none => `(tactic| fr_word $hA $hm 3000 as wl with (S $m))
    `(tactic| (
      fr_word $hA $hm 2968 as w0 with (S $m)
      fr_word $hA $hm 2976 as w1 with (S $m)
      fr_word $hA $hm 2984 as w2 with (S $m)
      fr_word $hA $hm 2992 as w3 with (S $m)
      $wl:tactic
      obtain ⟨$htp:ident, $hlp:ident, $hfp:ident, $hbp:ident⟩ := ffCaps $hsi w0 w1 w2 w3
      have $hl25 : FindFirst.lane $d = laneN (tIn $m) := by
        rw [FindFirst.lane, $hlp:ident, wl, $hl:term, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := laneN_lt $n4; omega)]
      have $hbits : FindFirst.bits $d = bitsOf $m := by
        rw [FindFirst.bits, $hbp:ident]
        exact knownBits $hpre $hA rfl $hm (by decide +kernel) (by decide +kernel)))

/-- **The choice of loop**: below ten bits the batch loop's head, else `find_first` on window 0. -/
theorem step3 (hp : Placed code k) (hpre : PreV m) {n0 : Nat} (hN : N0 m n0)
    (hff : Spec (Labels.label X86.Code.F.Find_first_c2cd4347.sym) FindFirst.PreV FindFirst.PostV)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 3488 [] c3 (I3 m) g st) :
    Eventually stepX (fun st' => (∃ g', At2H k m 3488 [] c4 (I4 m n0) g' st') ∨
      ∃ g', At2H k m 3488 [] c6 (I6 m n0) g' st') st := by
  have hK : Kp m st.data.dmem := hA.p
  have hb : (m.regs.get64 .rsi).toNat % 4294967296 < 64 := hpre.bits
  have hcnt : (c3.envAt k g st.data).load 0 3232 8 = BitVec.ofNat 64 (tA (tIn m)).n := by
    rw [← ev_ldS, ldFr hpre hA rfl (by decide), show (3232 : Nat) = 3008 + 224 from rfl, add_ofNat_add]
    exact hK.2.2.1.2
  have hlane := laneT_eval _ hpre.n4 hcnt
  have hn := nwS hpre
  unfold NoWrap at hn
  have hv4 : ((c3.envAt k g st.data).vars 4).toNat % 2 ^ 32 = bitsOf m := by
    rw [vars_envAt, Fixed.rsi hA.fixed]; rfl
  refine hA.walk hp w3 (by walk_ret) ?_
  auto_leaves cut (
    auto_toL hA c4 (I4 m n0) [I4, Srch, bN, laneT] with [(22, .lit 0), (21, laneT)] keep (kpLeafK hpre hK))
    call (
    auto_callW hA hff ok36 (I6 m n0)
    all_goals
      auto_args hA hm [.rsi, .rsp] with (S m)
      ff_caps hA hm hsi hlane : laneT
      have h10 := b_ge10 _ hv4 hl.2.1.2.1
      have hK1 := kpLeafK hpre hK hA hm
    case pre => exact ffPreV hpre hk hK1.1 hsp hsi hfp hlp hbp htp hl25 hbits (hdf.trans hpre.df)
    case foot =>
      exact ⟨hq.1.same.mono fun a ⟨c, hc, h⟩ => .inl (by rw [List.mem_singleton.mp hc] at h; exact h), hq.1.saved⟩
    case post =>
      have hq' := findFirstPostFr hsp (by decide) hq
      have hK2 := kpEff hpre (by decide) (by decide) hq'.1 hK1
      reg_is hm .rdi winT as hdi
      auto_args hA hm [.rdx] with (S m)
      fr_word hA hm 2960 as wf with (S m)
      have hwin := winT_eval _ hv4 h10 hpre.bits
      have hres := ffRes hN.is hN.lt hpre.n4 hpre.bits (w := 0) (W := Wb m) (Nat.zero_le _) (d := st1.data)
        (by rw [htp]; exact hK1.2.2.2) hl25 (by simp only [FindFirst.wOf, reg, hdx])
        (by rw [FindFirst.frm, hfp, wf]; rfl) hbits (by rw [FindFirst.nOf, reg, hdi, hwin, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := (win_tab ⟨_, hpre.bits⟩ h10).2.2.2.2; dsimp only at this; omega)])
      have hE := hq'.2.2
      rw [hres] at hE
      auto_vcl [I6, Hi, Srch, laneT, winT, eT, b32])
    trap (
      refine leafNo fun hc => ?_
      have h10 := b_ge10 _ hv4 hc.2.1
      have := hc.1.symm.trans (win_ne _ hv4 h10 hpre.bits)
      exact absurd this (by decide))

end

end

end X86.Auto.GrindFrom
