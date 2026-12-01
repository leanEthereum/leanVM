module

public import X86.Pilot.SweepFCStart

/-!
# `cpu::finish_claims`: carrying the cuts' facts

Through a walk to a call that writes only the return address (`callWalk`), through `push_claim` (`words_push`), and
the entry's read-only inputs at any point (`in_keep`, `in_word`).
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ColKappa

@[expose] public section

variable [AllocModel] [XHostV]

/-- **A walk to a call**, writing only the return address at the frame's base (region 0): the frame's words, a table
of words from offset 8, `Mem`. -/
theorem callWalk {m0 : MachineData} (hpre : Pre m0) {ps : List (CE × BitVec 64)} {R : List (BitVec 64 × Nat)}
    {ret : BitVec 64} {S : SState} {st st1 : MachineState} (hr : R[0]? = some (B m0, 192))
    (hm : Match (Env.ofMachine st.data R (fun _ => 0) ret) S st1.data)
    (hwf : (Env.ofMachine st.data R (fun _ => 0) ret).WF) (hw : writesWithin S [(0, 0, 8)] = true)
    (hcf : CallFrame m0 (B m0) (wsC m0) st.data) (hM : Mem m0 ps st.data.dmem) {tbl : List (Nat × BitVec 64)}
    (ht : WordsAt st.data.dmem (B m0) tbl) (htb : wordsAvoid tbl 0 192 [(0, 0, 8)] = true) :
    CallFrame m0 (B m0) (wsC m0) st1.data ∧ Mem m0 ps st1.data.dmem ∧ WordsAt st1.data.dmem (B m0) tbl := by
  refine ⟨CallFrame.walk1 hcf hm hwf hw hr (by simp [wordsAvoid, wsC]) (by decide), mem_walk hpre hM (hm.kept hwf)
    ((frR hm hwf hw (r := 0) hr (by decide))) fun a h => ?_, WordsAt.walk1 ht hm hwf hw hr htb (by decide)⟩
  obtain ⟨p, hp, h1, h2⟩ := h
  simp only [List.mem_singleton] at hp
  subst hp
  dsimp only at h1 h2
  omega

/-- **A table of the frame's words through a push**: from offset 8, outside the header. -/
theorem words_push {m0 : MachineData} (hpre : Pre m0) {ps : List (CE × BitVec 64)} {d d' : DataMem}
    (hk : Kept m0.dmem d) (hM : Mem m0 ps d) (hf : SameOutside d d' (Zp m0 d)) {tbl : List (Nat × BitVec 64)}
    (ht : WordsAt d (B m0) tbl) (hok : tbl.all (fun p => decide (8 ≤ p.1) && decide (p.1 + 8 ≤ 192) &&
      (decide (p.1 + 8 ≤ 24) || decide (48 ≤ p.1))) = true) : WordsAt d' (B m0) tbl :=
  ht.keep hf fun p hp i hi => by
    have h := List.all_eq_true.mp hok p hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    have := frameZ hpre hk hM (o := p.1 + i) (by omega) (by omega) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- **The entry's read-only inputs at a point**: a range of the entry's data memory apart from the stack and the
registry holds the entry's bytes. -/
theorem in_keep {m0 : MachineData} (hpre : Pre m0) {ps : List (CE × BitVec 64)} {d : DataMem} (hM : Mem m0 ps d)
    {a : BitVec 64} {n : Nat} (hm : Mapped m0.dmem a n) (hn : NoWrap a n) (hw : Apart a n (W0 m0) (stack + 488))
    (hg : Apart a n base size) : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) :=
  fun i hi => hM.fr _ (notY hpre hm hn hw hg i hi)

theorem in_word {m0 : MachineData} (hpre : Pre m0) {ps : List (CE × BitVec 64)} {d : DataMem} (hM : Mem m0 ps d)
    {a : BitVec 64} {n : Nat} (hm : Mapped m0.dmem a n) (hn : NoWrap a n) (hw : Apart a n (W0 m0) (stack + 488))
    (hg : Apart a n base size) {o : Nat} (ho : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m0.dmem (a + BitVec.ofNat 64 o) := by
  have h := in_keep hpre hM hm hn hw hg
  exact word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h _ (by omega)

theorem in_bytes {m0 : MachineData} (hpre : Pre m0) {ps : List (CE × BitVec 64)} {d : DataMem} (hM : Mem m0 ps d)
    {a : BitVec 64} {n : Nat} (hm : Mapped m0.dmem a n) (hn : NoWrap a n) (hw : Apart a n (W0 m0) (stack + 488))
    (hg : Apart a n base size) {k : Nat} (hk : k ≤ n) : bytesOf d a k = bytesOf m0.dmem a k := by
  have h := in_keep hpre hM hm hn hw hg
  unfold bytesOf
  exact List.map_congr_left fun i hi => by rw [h i (by have := List.mem_range.mp hi; omega)]

end

end X86.Pilot.SweepFC
