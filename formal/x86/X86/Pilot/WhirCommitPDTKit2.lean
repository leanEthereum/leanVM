module

public import X86.Pilot.WhirCommitPDTKit

/-!
# `commit_words`: `TQ0`, `TQ` and `TB` through a walk

`live_lim`: the registry through a walk's region-0 writes. `TQ0.walk`, `TQ.walk`, `TB.walk`: through a walk writing
region 0 (at `B0 m`) off the caller's words (`wordsAvoid`) and off the frame words the structure reads (`limW`).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The registry through a walk's region-0 writes.** -/
theorem live_lim {SX : Nat} {m : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX) {d d' : DataMem} {l : List Nat}
    {lim : List (Nat × Nat × Nat)} (hl : limW l lim = true)
    (hf : SameOutside d d' fun q => ∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2) :
    ∀ q, live d' q = live d q := by
  have g := geo hpre hSX
  refine MallocKit.live_eq hf fun i hi ⟨p, hp, h1, h2⟩ => ?_
  have := List.all_eq_true.mp hl p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [g.b0, hi])
  rw [e] at h1 h2
  omega_only [h1, h2, this.1, hi, g.hB, g.hW, g.sp, g.w0, g.wG, hSX]

/-- **`TQ0` through a walk** writing region 0 off the caller's words and `TQ0`'s frame words. -/
theorem TQ0.walk [Labels] {SX : Nat} {m : MachineData} {p : BitVec 64} {d : MachineData} (hpre : Pre SX m)
    (hSX : 16 ≤ SX) (h : TQ0 SX m p d) {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st : MachineState} {lim : List (Nat × Nat × Nat)}
    (hm : Match (Env.ofMachine d R vars ret) S st.data) (hwf : (Env.ofMachine d R vars ret).WF)
    (hww : writesWithin S lim = true) (hr : R[0]? = some (B0 m, 1168)) (hl : lim.all (fun p => p.1 == 0) = true)
    (hav : wordsAvoid ((ws m).map fun p => (p.1 + 16, p.2)) 0 1168 lim = true) (hw : limW tq0W lim = true) :
    TQ0 SX m p st.data ∧ SameOutside d.dmem st.data.dmem
      (fun q => ∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2) := by
  have hf := frR hm hwf hww hr hl
  have hcf := cf_walk0 h.fx.cf hm hwf hww hr hl hav
  exact ⟨h.keep hpre hSX hcf hf (hm.kept hwf) (fun x _ => live_lim hpre hSX hw hf x)
    (fun x hx => notTQ_lim hpre hSX h.mf hw hx) (rgOf (live_lim hpre hSX hw hf) (hm.kept hwf)), hf⟩

/-- **`TQ` through a walk** writing region 0 off the caller's words and `TQ`'s frame words. -/
theorem TQ.walk [Labels] {SX : Nat} {m : MachineData} {p : BitVec 64} {d : MachineData} (hpre : Pre SX m)
    (hSX : 16 ≤ SX) (h : TQ SX m p d) {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st : MachineState} {lim : List (Nat × Nat × Nat)}
    (hm : Match (Env.ofMachine d R vars ret) S st.data) (hwf : (Env.ofMachine d R vars ret).WF)
    (hww : writesWithin S lim = true) (hr : R[0]? = some (B0 m, 1168)) (hl : lim.all (fun p => p.1 == 0) = true)
    (hav : wordsAvoid ((ws m).map fun p => (p.1 + 16, p.2)) 0 1168 lim = true) (hw : limW tqW lim = true) :
    TQ SX m p st.data ∧ SameOutside d.dmem st.data.dmem
      (fun q => ∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2) := by
  have hf := frR hm hwf hww hr hl
  have hcf := cf_walk0 h.fx.cf hm hwf hww hr hl hav
  exact ⟨h.keep hpre hSX hcf hf (hm.kept hwf) (fun x _ => live_lim hpre hSX hw hf x)
    (fun x hx => notTQ_lim hpre hSX h.mf hw hx) (rgOf (live_lim hpre hSX hw hf) (hm.kept hwf)), hf⟩

/-- **`TB` through a walk** writing region 0 off the caller's words and `TQ`'s frame words. -/
theorem TB.walk [Labels] {SX : Nat} {m : MachineData} {p q : BitVec 64} {d : MachineData} (hpre : Pre SX m)
    (hSX : 16 ≤ SX) (h : TB SX m p q d) {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st : MachineState} {lim : List (Nat × Nat × Nat)}
    (hm : Match (Env.ofMachine d R vars ret) S st.data) (hwf : (Env.ofMachine d R vars ret).WF)
    (hww : writesWithin S lim = true) (hr : R[0]? = some (B0 m, 1168)) (hl : lim.all (fun p => p.1 == 0) = true)
    (hav : wordsAvoid ((ws m).map fun p => (p.1 + 16, p.2)) 0 1168 lim = true) (hw : limW tqW lim = true) :
    TB SX m p q st.data ∧ SameOutside d.dmem st.data.dmem
      (fun q => ∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2) := by
  have hf := frR hm hwf hww hr hl
  have hcf := cf_walk0 h.fx.cf hm hwf hww hr hl hav
  exact ⟨h.keep hpre hSX hcf hf (hm.kept hwf) (fun x _ => live_lim hpre hSX hw hf x)
    (fun x hx => notTQ_lim hpre hSX h.mf hw hx) (rgOf (live_lim hpre hSX hw hf) (hm.kept hwf)), hf⟩

end

end

end X86.Pilot.WhirCommit
