module

public import X86.Pilot.ReplayScCalls

/-!
# `transcript::replay_sumcheck`: the loop's points

`Pt m s o chs st`: a point in a round, RSP at the frame's base plus 8: the count less one, the transcript and the
option in R12..R14, the caller's words in the frame, the replay's memory. `H`: the loop's head after `t` rounds. The
frame is data memory at every point (`B_ok`), its walks' environment (`E1`) is well formed and matches (`E1_ok`), a
walk writing only the call slot keeps the memory (`Mem.slot`), callees miss the caller's words (`words_XC`), and a
return through the pops ends in the postcondition (`exitRet`).
-/

namespace X86.Pilot.ReplaySc

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.ReplayScWalks
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf spongeOf_congr len_pending)

@[expose] public section

variable [AllocModel]

/-- **A point in a round**. -/
structure Pt (m : MachineData) (s : Sponge) (o : Nat) (chs : List (List (BitVec 64))) (st : MachineState) : Prop where
  r12 : reg st.data .r12 = BitVec.ofNat 64 (c1Of m)
  r13 : reg st.data .r13 = selfOf m
  r14 : reg st.data .r14 = vOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  mem : Mem m s o chs st.data.dmem

/-- **The loop's head** after `t` rounds. -/
structure H [XHostV] (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 17)
  lt : t < rndOf m
  ok : (runRS m t).err = false
  r15 : reg st.data .r15 = BitVec.ofNat 64 (rndOf m - t)
  pt : Pt m (runRS m t).s (runRS m t).off (runRS m t).chs st

omit [AllocModel] in
theorem B_ret (m : MachineData) : B m + BitVec.ofNat 64 64 = rspOf m := r_add 64 m

omit [AllocModel] in
theorem B_ret8 (m : MachineData) : B m + BitVec.ofNat 64 72 = rspOf m + 8#64 := by
  rw [show BitVec.ofNat 64 72 = BitVec.ofNat 64 64 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc, B_ret]

variable [XHostV]

/-- The frame: data memory at every point, not wrapping. -/
theorem B_ok {m : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} {chs : List (List (BitVec 64))} {d : DataMem}
    (hM : Mem m s o chs d) : Mapped d (B m) 72 ∧ NoWrap (B m) 72 := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have hwm : Mapped d (W m) (stack + 1136) := fun i hi => hM.ko _ (w_ob hpre i hi) (wMap hpre.stk i hi)
  exact part_ok hwm (wNw hpre.stk) (Kept.refl _) (by omega) (by omega)

/-- A walk's environment over the frame. -/
abbrev E1 (m d : MachineData) (ret : BitVec 64) : Env := Env.ofMachine d [(B m, 72)] (fun _ => 0) ret

theorem E1_ok {m : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} {chs : List (List (BitVec 64))}
    {st : MachineState} (h : Pt m s o chs st) (ret : BitVec 64) :
    (E1 m st.data ret).WF ∧ Match (E1 m st.data ret) SL st.data := by
  obtain ⟨hBm, hBn⟩ := B_ok hpre h.mem
  exact ⟨Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _),
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial⟩

/-- The call slot lies in the stack. -/
theorem slot_XY {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m) 8 q) :
    InRange (W m) (stack + 1128) q := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  unfold InRange at h ⊢
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  omega_only [h, hB, hW, h0, w0, this]

/-- **A walk writing only the call slot** keeps the memory. -/
theorem Mem.slot {m : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} {chs : List (List (BitVec 64))}
    {d d' : DataMem} (hM : Mem m s o chs d) (hf : SameOutside d d' (InRange (B m) 8)) (hk : Kept d d') :
    Mem m s o chs d' := by
  have hs : ∀ i < 344, d'.get? (selfOf m + BitVec.ofNat 64 i) = d.get? (selfOf m + BitVec.ofNat 64 i) :=
    fun i hi => hf _ fun h => nin0 hpre.sN (wNw hpre.stk) hpre.sW (by omega) hi (slot_XY hpre h)
  have hw : ∀ o, o + 8 ≤ 344 → word d' (selfOf m + BitVec.ofNat 64 o) = word d (selfOf m + BitVec.ofNat 64 o) :=
    fun o ho => word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs _ (by omega)
  have hn : (word d (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4 := by rw [← len_pending, hM.sp]; exact hM.pend
  refine hM.through hpre hf (fun q h => .inr (slot_XY hpre h)) (fun q h => .inr (.inr (.inr (.inl (slot_XY hpre h)))))
    hk ?_ ?_ hM.pend (by rw [hw 336 (by decide)]; exact hM.off) hM.olt
  · rw [word_congr fun i hi => hs i (by omega)]; exact hM.ground
  · rw [spongeOf_congr hn fun i hi => hs i (by omega)]; exact hM.sp

/-- Callees miss the caller's words. -/
theorem words_XC {m : MachineData} (hpre : Pre m) : ∀ p ∈ ws m, ∀ i < 8, ¬XC m (B m + BitVec.ofNat 64 p.1 +
    BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have s0 := hpre.sN
  have sW := hpre.sW
  unfold NoWrap at s0
  unfold Apart at sW
  intro p hp i hi
  have ho : 8 ≤ p.1 ∧ p.1 ≤ 64 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 64 + p.1 + i := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0, ho, hi]), hB]
    omega_only [h0]
  rintro (h | h)
  · rw [inRange_iff s0, e] at h
    omega_only [h, sW, hW, h0, w0, ho, hi]
  · rw [inRange_iff (by omega_only [w0]), e] at h
    omega_only [h, hW, h0, ho, hi]

/-- The caller's words through a callee writing in `XC`. -/
theorem words_call {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hw : WordsAt d (B m) (ws m))
    (hf : SameOutside d d' (XC m)) : WordsAt d' (B m) (ws m) :=
  hw.keep hf (words_XC hpre)

/-- The caller's words through a walk writing only the call slot. -/
theorem words_slot {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hw : WordsAt d (B m) (ws m))
    (hf : SameOutside d d' (InRange (B m) 8)) : WordsAt d' (B m) (ws m) := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have hr := (rspOf m).isLt
  refine hw.keep hf fun p hp i hi h => ?_
  have hle : 8 ≤ p.1 ∧ p.1 ≤ 64 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [inRange_iff (by omega_only [hB, h0, hr]), BitVec.add_assoc, ← BitVec.ofNat_add,
    toNat_add_ofNat _ _ (by omega_only [hB, hW, w0, h0, hr, hle, hi])] at h
  omega_only [h, hle]

end

end X86.Pilot.ReplaySc
