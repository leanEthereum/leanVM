module

public import X86.Pilot.WhirCommitPDTKit4

/-!
# `commit_words`: the block loop's facts through walks and callees

`notB_lim`, `notB_lo`: a walk's region-0 byte, a callee's `LoW` byte, off the frame words `l`, the codeword's and the
runs' blocks. `LB.walk`, `LN.walk`: through a walk writing region 0 only; `LB.lo`, `LN.lo`: through a callee writing
`LoW` bytes.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- A walk's region-0 byte is off every block of this run. -/
theorem lim_notBlk {SX : Nat} {m : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX) {d : DataMem} {a : BitVec 64}
    {n : Nat} (hb : Blk m.dmem d a n) (hn : 0 < n) {l : List Nat} {lim : List (Nat × Nat × Nat)}
    (hl : limW l lim = true) {x : BitVec 64}
    (hx : ∃ r ∈ lim, (B0 m).toNat + r.2.1 ≤ x.toNat ∧ x.toNat < (B0 m).toNat + r.2.2) : ¬InRange a n x := by
  have g := geo hpre hSX
  obtain ⟨r, hr, h1, h2⟩ := hx
  have hall := List.all_eq_true.mp hl r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  intro hi
  have ho := blk_out hpre hb hn
  have hnw := hb.nw
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hi
  omega_only [hi, ho, h1, h2, hall.1, g.hB, g.hW, g.sp, hSX]

/-- A callee's `LoW` byte is off every block of this run. -/
theorem lo_notBlk {SX : Nat} {m : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX) {d : DataMem} {a : BitVec 64}
    {n : Nat} (hb : Blk m.dmem d a n) (hn : 0 < n) {x : BitVec 64} (hx : LoW SX m d x) : ¬InRange a n x := by
  intro hi
  have hnw := hb.nw
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hi
  have := lo_blk hpre hSX hb hn (x.toNat - a.toNat) (by omega)
  rw [show a + BitVec.ofNat 64 (x.toNat - a.toNat) = x by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
  exact this hx

theorem notB_lim {SX : Nat} {m : MachineData} {p q : BitVec 64} {d : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX)
    (h : TB SX m p q d) {l : List Nat} {lim : List (Nat × Nat × Nat)} (hl : limW l lim = true) {x : BitVec 64}
    (hx : ∃ r ∈ lim, (B0 m).toNat + r.2.1 ≤ x.toNat ∧ x.toNat < (B0 m).toNat + r.2.2) :
    Xf SX m x ∧ NotW l m d.dmem x ∧ ¬InRange q (16 * (argsOf m).rc) x ∧
      ¬InRange p (32768 * (argsOf m).items) x :=
  ⟨(notTQ_lim hpre hSX h.mf hl hx).1, (notTQ_lim hpre hSX h.mf hl hx).2,
    lim_notBlk hpre hSX h.qb (by have := h.rc0; omega) hl hx,
    lim_notBlk hpre hSX h.cb.db (by have := (cwN hpre).c0; have := (cwN hpre).it; omega) hl hx⟩

theorem notB_lo {SX : Nat} {m : MachineData} {p q : BitVec 64} {d : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX)
    (h : TB SX m p q d) {l : List Nat} (hl8 : l.all (fun o => decide (o + 8 ≤ 864)) = true) {x : BitVec 64}
    (hx : LoW SX m d.dmem x) :
    Xf SX m x ∧ NotW l m d.dmem x ∧ ¬InRange q (16 * (argsOf m).rc) x ∧
      ¬InRange p (32768 * (argsOf m).items) x :=
  ⟨(notTQ_lo hpre hSX h.fx.cf.kept h.mf hl8 hx).1, (notTQ_lo hpre hSX h.fx.cf.kept h.mf hl8 hx).2,
    lo_notBlk hpre hSX h.qb (by have := h.rc0; omega) hx,
    lo_notBlk hpre hSX h.cb.db (by have := (cwN hpre).c0; have := (cwN hpre).it; omega) hx⟩

/-- **`LB` through a walk** writing region 0 off the caller's words, `TQ`'s and the block loop's frame words. -/
theorem LB.walk [Labels] {SX : Nat} {m : MachineData} {p q : BitVec 64} {b len : Nat} {d : MachineData}
    (hpre : Pre SX m) (hSX : 16 ≤ SX) (h : LB SX m p q b len d) {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st : MachineState} {lim : List (Nat × Nat × Nat)}
    (hm : Match (Env.ofMachine d R vars ret) S st.data) (hwf : (Env.ofMachine d R vars ret).WF)
    (hww : writesWithin S lim = true) (hr : R[0]? = some (B0 m, 1168)) (hl : lim.all (fun p => p.1 == 0) = true)
    (hav : wordsAvoid ((ws m).map fun p => (p.1 + 16, p.2)) 0 1168 lim = true) (hw : limW (tqW ++ lbW) lim = true)
    (hrsp : rspOf st.data = G m) (hlen : len ≤ (argsOf m).rc) :
    LB SX m p q b len st.data ∧ SameOutside d.dmem st.data.dmem
      (fun q => ∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2) := by
  have hf := frR hm hwf hww hr hl
  have hcf := cf_walk0 h.tb.fx.cf hm hwf hww hr hl hav
  exact ⟨h.keep hpre hSX hcf hf (hm.kept hwf) (fun x _ => live_lim hpre hSX hw hf x) hrsp hlen
    (fun x hx => notB_lim hpre hSX h.tb hw hx) (rgOf (live_lim hpre hSX hw hf) (hm.kept hwf)), hf⟩

/-- **`LN` through a walk** writing region 0 off the caller's words, `TQ`'s and the loops' frame words. -/
theorem LN.walk [Labels] {SX : Nat} {m : MachineData} {p q sb : BitVec 64} {b len : Nat} {d : MachineData}
    (hpre : Pre SX m) (hSX : 16 ≤ SX) (h : LN SX m p q b sb len d) {R : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} {st : MachineState} {lim : List (Nat × Nat × Nat)}
    (hm : Match (Env.ofMachine d R vars ret) S st.data) (hwf : (Env.ofMachine d R vars ret).WF)
    (hww : writesWithin S lim = true) (hr : R[0]? = some (B0 m, 1168)) (hl : lim.all (fun p => p.1 == 0) = true)
    (hav : wordsAvoid ((ws m).map fun p => (p.1 + 16, p.2)) 0 1168 lim = true)
    (hw : limW (tqW ++ lbW ++ lnW) lim = true) (hrsp : rspOf st.data = G m) (hlen : len ≤ (argsOf m).rc) :
    LN SX m p q b sb len st.data ∧ SameOutside d.dmem st.data.dmem
      (fun q => ∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2) := by
  have hf := frR hm hwf hww hr hl
  have hcf := cf_walk0 h.lb.tb.fx.cf hm hwf hww hr hl hav
  exact ⟨h.keep hpre hSX hcf hf (hm.kept hwf) (fun x _ => live_lim hpre hSX hw hf x) hrsp hlen
    (fun x hx => notB_lim hpre hSX h.lb.tb hw hx) (rgOf (live_lim hpre hSX hw hf) (hm.kept hwf)), hf⟩

/-- **`LB` through a callee** writing `LoW` bytes. -/
theorem LB.lo {SX : Nat} {m : MachineData} {p q : BitVec 64} {b len : Nat} {d d' : MachineData} (hpre : Pre SX m)
    (hSX : 16 ≤ SX) (h : LB SX m p q b len d) (hcf : CallFrame m (G m) (ws m) d')
    (hf : SameOutside d.dmem d'.dmem (LoW SX m d.dmem)) (hk : Kept d.dmem d'.dmem)
    (hlv : ∀ x, (d.dmem.get? x).isSome → live d'.dmem x = live d.dmem x) (hrsp : rspOf d' = G m)
    (hlen : len ≤ (argsOf m).rc) (hrg : RegInv d.dmem → RegInv d'.dmem) : LB SX m p q b len d' :=
  h.keep hpre hSX hcf hf hk hlv hrsp hlen (fun _ hx => notB_lo hpre hSX h.tb (by decide) hx) hrg

/-- **`LN` through a callee** writing `LoW` bytes. -/
theorem LN.lo {SX : Nat} {m : MachineData} {p q sb : BitVec 64} {b len : Nat} {d d' : MachineData}
    (hpre : Pre SX m) (hSX : 16 ≤ SX) (h : LN SX m p q b sb len d) (hcf : CallFrame m (G m) (ws m) d')
    (hf : SameOutside d.dmem d'.dmem (LoW SX m d.dmem)) (hk : Kept d.dmem d'.dmem)
    (hlv : ∀ x, (d.dmem.get? x).isSome → live d'.dmem x = live d.dmem x) (hrsp : rspOf d' = G m)
    (hlen : len ≤ (argsOf m).rc) (hrg : RegInv d.dmem → RegInv d'.dmem) : LN SX m p q b sb len d' :=
  h.keep hpre hSX hcf hf hk hlv hrsp hlen (fun _ hx => notB_lo hpre hSX h.lb.tb (by decide) hx) hrg

end

end

end X86.Pilot.WhirCommit
