module

public import X86.Pilot.FoldDispDefs

/-!
# `Lanes::fold` at its `dispatch` call

At the call (`AtCall`: the closure written at 320 in region 0, the buffer `p`), the values the task family reads
(`vals`), what `FoldDispFam` asks of the dispatch entry (`atD`) and `dispatch`'s precondition (`preD`).
-/

namespace X86.Pilot.FoldDisp

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldDispWalks X86.Pilot.FoldDispVal X86.Pilot.FoldDispFam
open X86.Pilot.TransposeProg (ofNatT mapped_in fresh_none inN)
open X86.End (stackWin)

@[expose] public section

theorem vPv_congr {lw lw' : Nat → BitVec 64} (h0 : lw 0 = lw' 0) (h8 : lw 8 = lw' 8) (h16 : lw 16 = lw' 16)
    (h24 : lw 24 = lw' 24) : vPv lw = vPv lw' ∧ vNv lw = vNv lw' := by
  unfold vPv vNv stkv
  rw [h0, h8, h16, h24]
  exact ⟨rfl, rfl⟩

section
variable [AllocModel]

/-- The buffer misses the entry's data memory. -/
theorem outNot {m : MachineData} {d : DataMem} {p q : BitVec 64}
    (hown : tot m ≠ 0 → p ≠ 0 ∧ Fresh m.dmem d p (16 * tot m)) (hq : (m.dmem.get? q).isSome) :
    ¬ InRange p (16 * tot m) q := fun hx ↦ by
  by_cases h0 : tot m = 0
  · unfold InRange at hx
    omega
  · rw [fresh_none (hown h0).2 hx] at hq
    exact absurd hq (by decide)

/-- The buffer is apart from a range of the entry's data memory above 8. -/
theorem apartP {m : MachineData} {d : DataMem} {p a : BitVec 64} {n : Nat}
    (hown : tot m ≠ 0 → p ≠ 0 ∧ Fresh m.dmem d p (16 * tot m)) (hp8 : tot m = 0 → p = 8#64)
    (hm : Mapped m.dmem a n) (hpos : tot m ≠ 0 → 0 < n) (h8 : 8 ≤ a.toNat) : Apart p (16 * tot m) a n := by
  by_cases h0 : tot m = 0
  · rw [hp8 h0, h0]
    unfold Apart
    left
    show 8 % 2 ^ 64 + 16 * 0 ≤ a.toNat
    omega
  · exact apart_of_notIn (by omega) (hpos h0) fun q hq hk ↦ outNot hown (mapped_in hm hk) hq

variable [XHostV]

/-- **At `dispatch`'s call** (`d`): RSP at `B + 24`, the closure at 320, the buffer `p`, the inputs outside the stack
as at the entry. -/
structure AtCall (D : Nat) (m : MachineData) (p : BitVec 64) (d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 24
  rdi : reg d .rdi = BitVec.ofNat 64 (chunks m)
  rdx : reg d .rdx = B m + BitVec.ofNat 64 320
  c0 : word d.dmem (B m + BitVec.ofNat 64 320) = B m + BitVec.ofNat 64 48
  c8 : word d.dmem (B m + BitVec.ofNat 64 328) = selfE m
  c16 : word d.dmem (B m + BitVec.ofNat 64 336) = B m + BitVec.ofNat 64 64
  c24 : word d.dmem (B m + BitVec.ofNat 64 344) = B m + BitVec.ofNat 64 192
  c32 : word d.dmem (B m + BitVec.ofNat 64 352) = p
  cfF : CallFrame m (B m) (wsB m) d
  own : tot m ≠ 0 → p ≠ 0 ∧ Fresh m.dmem d.dmem p (16 * tot m)
  p8 : tot m = 0 → p = 8#64
  ro : ∀ q, (m.dmem.get? q).isSome → ¬ InRange base size q → ¬ InRange (K D m) (Z D) q →
    d.dmem.get? q = m.dmem.get? q
  df : d.df = false

omit [XHostV] in
theorem cw_eq {D : Nat} {m d : MachineData} {p : BitVec 64} (hA : AtCall D m p d) (o : Nat) :
    FoldDispFam.cw d o = word d.dmem (B m + BitVec.ofNat 64 (320 + o)) := by
  unfold FoldDispFam.cw dataOf
  rw [hA.rdx, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A word of a range apart from the stack and the registry, as at the entry. -/
theorem roW {D : Nat} {m d : MachineData} {p : BitVec 64} (h : Pre D m) (hA : AtCall D m p d) {a : BitVec 64}
    {n o : Nat} (hm : Mapped m.dmem a n) (hn : NoWrap a n) (hK : Apart a n (K D m) (Z D + 8))
    (hg : Apart a n base size) (ho : o + 8 ≤ n) :
    word d.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  word_of_agree hn ho fun q hq ↦ hA.ro q (mapped_in hm hq) (fun hx ↦ by
    have hn' := hn
    have bg := base_nw (self := ‹AllocModel›)
    unfold NoWrap at hn' bg
    unfold Apart at hg
    have := (inRange_iff hn').mp hq
    have := (inRange_iff bg).mp hx
    omega) fun hx ↦ by
    have hn' := hn
    have hw := h.wNw
    unfold NoWrap at hn' hw
    unfold Apart at hK
    have := (inRange_iff hn').mp hq
    have := (inRange_iff (x := K D m) (n := Z D) (by omega)).mp hx
    omega

/-- The values the task reads, at the call. -/
structure Vals (D : Nat) (m : MachineData) (p : BitVec 64) (d : MachineData) : Prop where
  data : dataOf d = B m + BitVec.ofNat 64 320
  sp : spQ d = B m + BitVec.ofNat 64 48
  ln : lnQ d = selfE m
  al : alQ d = B m + BitVec.ofNat 64 64
  be : beQ d = B m + BitVec.ofNat 64 192
  out : outQ d = p
  lw : ∀ o, o + 8 ≤ 40 → lwQ d o = lwE m o
  S : SQ d = strd m
  n : nOf d = chunks m
  v : vPv (lwQ d) = vPv (lwE m) ∧ vNv (lwQ d) = vNv (lwE m)
  stk : stkv (lwQ d) = stkv (lwE m)

theorem vals {D : Nat} {m d : MachineData} {p : BitVec 64} (h : Pre D m) (hA : AtCall D m p d) : Vals D m p d := by
  have hN := nums h
  have tb := hN.tb
  have ct := hN.ct
  have lnb := hN.lnb
  have hl : lnQ d = selfE m := (cw_eq hA 8).trans hA.c8
  have hsp : spQ d = B m + BitVec.ofNat 64 48 := (cw_eq hA 0).trans hA.c0
  have hlw : ∀ o, o + 8 ≤ 40 → lwQ d o = lwE m o := fun o ho ↦ by
    unfold lwQ lwE
    rw [hl]
    exact roW h hA h.lMap h.lNw h.lW h.lG ho
  have w48 := hA.cfF.words (48, BitVec.ofNat 64 (strd m)) (by simp [wsB])
  refine ⟨hA.rdx, hsp, hl, (cw_eq hA 16).trans hA.c16, (cw_eq hA 24).trans hA.c24, (cw_eq hA 32).trans hA.c32, hlw,
    ?_, ?_, vPv_congr (hlw 0 (by omega)) (hlw 8 (by omega)) (hlw 16 (by omega)) (hlw 24 (by omega)), ?_⟩
  · unfold SQ
    rw [hsp, w48, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold strd; omega)]
  · unfold nOf
    rw [hA.rdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · unfold stkv
    rw [hlw 0 (by omega)]

end

end

end X86.Pilot.FoldDisp
