module

public import ProverAsm.Commit.X64.Merkle.Lvl

/-!
# The levels' counters across `MerkleBuilder::new`'s later edges

The counters written so far (`Slots`) are bytes of blocks the run allocated. A runtime call keeps such
bytes (`blk_call`), and a walk keeps them outside its ranges (`blk_notFrame`: the frame is none of them).
`Slots.frame`: memory that changed only outside the slots' bytes keeps them.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle

public section

variable [Host] {k : Nat} {rt : Runtime} {S Srt : Nat} {σ0 : RtState} {m0 : MachineData}
  {nl rw dw lw : Nat}

omit [Host] in
/-- **The slots, where memory did not change.** -/
theorem Slots.frame {σ σ' : RtState} {d d' : MachineData} {box : BitVec 64} {j : Nat}
    (h : Slots σ0 m0 nl σ d box j) (hk : KeepsLive σ σ') {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ i < j, ∀ u, SlotOk σ0 m0 nl σ d box i u →
      (∀ t < 16, ¬W (box + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 t)) ∧
      ∀ t < 8 * unitsOf nl i, ¬W (u + BitVec.ofNat 64 t)) :
    Slots σ0 m0 nl σ' d' box j := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u, fun i hi => ?_⟩
  obtain ⟨hw1, hw2⟩ := hW i hi (u i) (hu i hi)
  obtain ⟨hp, hun, hb, hz, hap⟩ := hu i hi
  refine ⟨usizeAt_congr hp fun t ht => hs _ (hw1 t (by omega)), usizeAt_congr hun fun t ht => ?_, hb.keep hk,
    bytesAt_congr hz fun t ht => hs _ (hw2 t (by simpa using ht)), hap⟩
  have := hs _ (hw1 (8 + t) (by omega))
  rwa [addr_add, ← Nat.add_assoc, ← addr_add] at this

/-- **A runtime call keeps a byte of a block the run allocated.** -/
theorem blk_notW (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {σ : RtState}
    {d1 : MachineData} (hf : RtF rt σ0 m0 σ d1.dmem) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 608)
    {b : BitVec 64} {n : Nat} (hb : Blk σ0 m0 σ b n) {i : Nat} (hi : i < n) :
    ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 Srt (b + BitVec.ofNat 64 i) ∨
      (fun _ ↦ False) (b + BitVec.ofNat 64 i) ∨ (d1.dmem.get? (b + BitVec.ofNat 64 i)).isNone) := by
  rintro (h | h | h | h)
  · exact hf.apart _ hb.live i hi h
  · have hs := stack_m0 hpre hS (scratch_sub hpre hS hrsp (Nat.le_max_left _ _) h)
    exact hb.not_mem hs.2 hs.1 hi rfl
  · exact h
  · have := hf.mapped _ hb.live i hi
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **No byte of a block the run allocated is in the frame.** -/
theorem blk_notFrame (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {env : Env}
    (hwf : env.WFRo) {g17 : BitVec 64} (h0 : env.regions[0]? = some (g17, 616))
    (hb17 : g17 = rspOf m0 - BitVec.ofNat 64 608) {σ : RtState} {b : BitVec 64} {n : Nat}
    (hb : Blk σ0 m0 σ b n) {i : Nat} (hi : i < n) {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 616) : ¬InLim env lim (b + BitVec.ofNat 64 i) := by
  rintro ⟨q, hq, b', sz, hbq, h1, h2⟩
  obtain ⟨hq0, hq6⟩ := hl q hq
  rw [hq0, h0] at hbq
  simp only [Option.some.injEq, Prod.mk.injEq] at hbq
  obtain ⟨hbe, hsz⟩ := hbq
  subst hbe hsz
  have hx := Env.addr_in_ro hwf h0 (a := b + BitVec.ofNat 64 i) (by omega)
  have he := frame_ent (Srt := Srt) hpre hS (i := (b + BitVec.ofNat 64 i).toNat - g17.toNat) (by omega)
  rw [← hb17, ← hx] at he
  exact ent_not_blk hb hi he

/-- **The slots across a runtime call.** -/
theorem Slots.call (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {σ σ' : RtState}
    {d1 d2 : MachineData} (hf : RtF rt σ0 m0 σ d1.dmem) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 608)
    (hpost : RtPost rt Srt σ σ' (fun _ ↦ False) d1 d2) (hk : KeepsLive σ σ') {box : BitVec 64} {j : Nat}
    (hbox : Blk σ0 m0 σ box (16 * (kOf nl + 1))) (hj : j ≤ kOf nl + 1)
    (h : Slots σ0 m0 nl σ d1 box j) : Slots σ0 m0 nl σ' d2 box j :=
  h.frame hk hpost.2.2.2.1 fun i hi u hu => ⟨fun t ht => by
      rw [addr_add]
      exact blk_notW hpre hS hf hrsp hbox (by omega),
    fun t ht => blk_notW hpre hS hf hrsp hu.blk ht⟩

/-- **The slots across a walk that writes only the frame.** -/
theorem Slots.walk (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {env : Env}
    {S1 : SState} {d1 : MachineData} (hm : Match env S1 d1) (hwf : env.WFRo) {g17 : BitVec 64}
    (h0 : env.regions[0]? = some (g17, 616)) (hb17 : g17 = rspOf m0 - BitVec.ofNat 64 608)
    (hlim : writesWithin S1 [(0, 0, 608)] = true) {σ : RtState} {box : BitVec 64} {j : Nat}
    (hbox : Blk σ0 m0 σ box (16 * (kOf nl + 1))) (hj : j ≤ kOf nl + 1) {d : MachineData}
    (hd : d.dmem = env.mem0) (h : Slots σ0 m0 nl σ d box j) : Slots σ0 m0 nl σ d1 box j := by
  have hl : ∀ q ∈ [((0 : Nat), (0 : Nat), (608 : Nat))], q.1 = 0 ∧ q.2.2 ≤ 616 := by simp
  refine h.frame (fun _ h => h) (hd ▸ hm.sameOutside_within hwf hlim) fun i hi u hu => ⟨fun t ht => ?_,
    fun t ht => blk_notFrame hpre hS hwf h0 hb17 hu.blk ht hl⟩
  rw [addr_add]
  exact blk_notFrame hpre hS hwf h0 hb17 hbox (by omega) hl

end

end ProverAsm.Commit.X64.Merkle
