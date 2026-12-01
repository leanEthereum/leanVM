module

public import X86.Pilot.RVKcCallsB
public import X86.Cfg.TacKit

/-!
# `keccak::replay_keccak`: the points between calls

`PtB m st`: what every point holds (RBX the transcript, RSP the frame's base plus 8, the caller's words, every byte
outside `Fr` the entry's). `At k m i x K R st`: at `k + i` with the state `x` in memory, no challenge held, the run the
continuation `K` from `x`. `Back k m i r K R g st`: back from a callee with result `r` in RAX, the run `r.bind K`; on
`Ok x` the state `x` in memory. `BackN`: back from `next_scalar`, its result's tag in the frame's slot at 8.
`exitRet`: a return through the pops is `Ret`. `ptb_call`: a point through a walk to a call and the callee.
-/

namespace X86.Pilot.RVKc

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.RVKcWalks

@[expose] public section

theorem bind_assoc {a : Res} {f g : TS → Res} : (a.bind f).bind g = a.bind fun x => (f x).bind g := by
  cases a <;> rfl

/-! ## The model's errors are not `-1` -/

theorem grind_ne {z : Strm} {b : Nat} {x : TS} {e : BitVec 64} (h : grindCheck z b x = .error e) :
    e ≠ 18446744073709551615#64 := by
  unfold grindCheck at h
  by_cases h1 : b = 0
  · simp only [h1, ↓reduceIte] at h
    cases h
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : z.L ≤ x.2
    · simp only [h2, ↓reduceIte, Except.error.injEq] at h
      subst h
      decide
    · simp only [h2, ↓reduceIte] at h
      revert h
      generalize (z.chk && _) = c
      cases c
      · intro h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases h
      · intro h
        simp only [↓reduceIte, Except.error.injEq] at h
        subst h
        decide

theorem skip_ne {z : Strm} {c : Nat} {x : TS} {e : BitVec 64} (h : skipScalars z c x = .error e) :
    e ≠ 18446744073709551615#64 := by
  unfold skipScalars at h
  split at h
  · cases h
  · cases h
    decide

theorem ns_ne {z : Strm} {x : TS} {e : BitVec 64} (h : nextScalar z x = .error e) :
    e ≠ 18446744073709551615#64 := by
  unfold nextScalar at h
  split at h
  · cases h
  · cases h
    decide

theorem rs_ne {z : Strm} {c R : Nat} {x : TS} {e : BitVec 64} (h : replaySumcheck z c R x = .error e) :
    e ≠ 18446744073709551615#64 := by
  unfold replaySumcheck at h
  split at h
  · cases h
    decide
  · cases h

variable [AllocModel]

/-- **What every point holds.** -/
structure PtB (m : MachineData) (st : MachineState) : Prop where
  rbx : reg st.data .rbx = selfOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  fr : SameOutside m.dmem st.data.dmem (Fr m)
  ko : Kept m.dmem st.data.dmem

variable [XHostV]

/-- **A point with the state in memory.** -/
structure At (k : Nat) (m : MachineData) (i : Nat) (x : TS) (K : TS → Res) (R : MachineData → Prop)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  b : PtB m st
  run : runOf m = K x
  regs : R st.data
  mem : Mem m x.1 x.2 st.data.dmem
  gnd : X86.word st.data.dmem (selfOf m) = 0

/-- **Back from a callee** with result `r`. -/
structure Back (k : Nat) (m : MachineData) (i : Nat) (r : Res) (K : TS → Res) (R : MachineData → Prop) (g : Bool)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  b : PtB m st
  run : runOf m = r.bind K
  rax : reg st.data .rax = resWord r
  ne : ∀ e, r = .error e → e ≠ 18446744073709551615#64
  regs : R st.data
  ok : ∀ x, r = .ok x → Mem m x.1 x.2 st.data.dmem ∧ (g = true → X86.word st.data.dmem (selfOf m) = 0)

/-- **Back from `next_scalar`** with result `r`. -/
structure BackN (k : Nat) (m : MachineData) (i : Nat) (r : Res) (K : TS → Res) (R : MachineData → Prop)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  b : PtB m st
  run : runOf m = r.bind K
  regs : R st.data
  ok : ∀ x, r = .ok x → X86.word st.data.dmem (B m + BitVec.ofNat 64 8) = 0 ∧ Mem m x.1 x.2 st.data.dmem ∧
    X86.word st.data.dmem (selfOf m) = 0
  err : ∀ e, r = .error e → X86.word st.data.dmem (B m + BitVec.ofNat 64 8) = 1 ∧
    X86.word st.data.dmem (B m + BitVec.ofNat 64 16) = e

/-- A walk's environment over the frame. -/
abbrev E1 (m d : MachineData) (ret : BitVec 64) : Env := Env.ofMachine d [(B m, 88)] (fun _ => 0) ret

theorem E1_wf {m : MachineData} (hpre : Pre m) {st : MachineState} (h : PtB m st) (ret : BitVec 64) :
    (E1 m st.data ret).WF := by
  obtain ⟨hBm, hBn⟩ := B_ok hpre h.ko
  exact Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)

theorem E1_match {m : MachineData} {st : MachineState} (h : PtB m st) (ret : BitVec 64) :
    Match (E1 m st.data ret) SL st.data :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨h.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial

/-- The frame's word at `o`. -/
theorem E1_load {m : MachineData} (hpre : Pre m) {st : MachineState} (h : PtB m st) (ret : BitVec 64) {o : Nat}
    (ho : o + 8 ≤ 88) : (Sym.load 0 o 8).eval (E1 m st.data ret) = X86.word st.data.dmem (B m + BitVec.ofNat 64 o) :=
  load_eq (r := 0) rfl (B_ok hpre h.ko).1 ho

/-- **The return** through the pops: `Ret`. -/
theorem exitRet {m : MachineData} (hpre : Pre m) {st st' : MachineState} {ret : BitVec 64} {S : SState}
    (hb : PtB m st) (hm' : Match (E1 m st.data ret) S st'.data) (hok : retOk S = true)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.load 0 80 8).eval (E1 m st.data ret)))
    (hrax : reg st'.data .rax = resWord (runOf m))
    (hfin : ∀ x, runOf m = .ok x → spongeOf st.data.dmem (selfOf m) = x.1 ∧
      X86.word st.data.dmem (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 x.2 ∧
      X86.word st.data.dmem (selfOf m) = 0) : Ret m st' := by
  have hwf := E1_wf hpre hb ret
  obtain ⟨hBm, -⟩ := B_ok hpre hb.ko
  simp only [retOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hpops, hsp⟩, hmem⟩ := hok
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hw := hb.words
  refine ⟨exit_ret (R := [(B m, 88)]) rfl hBm (o := 80) (by decide) (hw (80,
      X86.word m.dmem (rspOf m)) (by simp [ws])) hpc,
    exit_rsp hm' rfl hsp (k := 88) (B_ret8 m), hrax, fun x hx => by rw [hd]; exact hfin x hx, by rw [hd]; exact hb.fr,
    exit_saved hm' rfl hBm hpops (fun p hp => ?_) (fun q hq hn => ?_), by rw [hd]; exact hb.ko,
    hm'.df.trans hb.df⟩
  · simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hw (32, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hw (40, reg m .r12) (by simp [ws])⟩
    · exact ⟨by decide, hw (48, reg m .r13) (by simp [ws])⟩
    · exact ⟨by decide, hw (56, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hw (64, reg m .r15) (by simp [ws])⟩
    · exact ⟨by decide, hw (72, reg m .rbp) (by simp [ws])⟩
  · have hm6 := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm6
    exact absurd (by rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pushes]) hn

omit [AllocModel] in
/-- The test of a callee's result word. -/
theorem err_test (E : Env) (x : BitVec 64) (hx : E.regs .rax = x) :
    (SBool.not (SBool.cmp .eq .W64 (.reg .rax) (.lit 18446744073709551615))).eval E =
      !(CmpOp.apply .eq .W64 x 18446744073709551615#64) := by
  show (!(CmpOp.apply .eq .W64 (E.regs .rax) _)) = _
  rw [hx]
  rfl

omit [AllocModel] [XHostV] in
theorem ok_word : CmpOp.apply .eq .W64 (18446744073709551615#64) 18446744073709551615#64 = true := by decide

omit [AllocModel] [XHostV] in
/-- An error word is not `-1`. -/
theorem err_ne {r : Res} {e : BitVec 64} (h : r = .error e) (he : e ≠ 18446744073709551615#64) :
    CmpOp.apply .eq .W64 (resWord r) 18446744073709551615#64 = false := by
  subst h
  simp only [resWord, CmpOp.apply, low_W64, beq_eq_false_iff_ne]
  exact he

/-- **A point through a walk writing the call slot, and a callee writing in `XC`.** -/
theorem ptb_call {m : MachineData} (hpre : Pre m) {st st1 st2 : MachineState} (h : PtB m st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8)) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hsp1 : rspOf st1.data = B m) (hdf1 : st1.data.df = st.data.df) (hbx1 : reg st1.data .rbx = reg st.data .rbx)
    (hf2 : SameOutside st1.data.dmem st2.data.dmem (XC m)) (hsv : Saved st1.data st2.data)
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) : PtB m st2 where
  rbx := (hsv.1 .rbx rfl).trans (hbx1.trans h.rbx)
  rsp := by rw [hsp2, hsp1]
  words := words_call hpre (words_slot hpre h.words hf1) hf2 fun q h => h
  df := hsv.2.2.trans (hdf1.trans h.df)
  fr := ((h.fr.trans hf1).trans hf2).mono fun q hq => by
    rcases hq with (hq | hq) | hq
    · exact hq
    · exact xc_fr (.inr (.inr (.inl (slot_W hpre hq))))
    · exact xc_fr hq
  ko := h.ko.trans (hk1.trans hsv.2.1)

/-- The call slot written by a walk from a point. -/
theorem slot_of {m : MachineData} (hpre : Pre m) {st st1 : MachineState} {ret : BitVec 64} {S : SState}
    (h : PtB m st) (hm1 : Match (E1 m st.data ret) S st1.data) (hww : writesWithin S [(0, 0, 8)] = true) :
    SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) := by
  have hh := hm1.sameOutside_range (E1_wf hpre h ret) hww (r := 0) (sz := 88) (lo := 0) (hi := 8) rfl
    ((B_ok hpre h.ko).2.mono (by decide)) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hh
  exact hh

end

end X86.Pilot.RVKc
