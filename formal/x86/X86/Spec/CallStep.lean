module

public import X86.Spec.EnvKit

/-!
# A call step

A function with calls applies each callee's contract at a call leaf (`call_leaf`), then carries what it keeps of its
caller (its `CallFrame`) and its callee-saved registers through the callee's frame and `Saved`. `CallFrame.step` does
both at once: the continuation receives the callee's Post, the frame carried and the callee-saved registers kept. The
callee's Pre over parts of the caller's frame comes from `frame_part`, `frame_apart` and `frame_nat`; the words' avoidance
of a callee writing a frame window from `words_off`; RSP after the return as the frame base plus an offset from
`rsp_back`.
-/

namespace X86

open X86.Sym

@[expose] public section

/-- A frame part's place as a number. -/
theorem frame_nat {B : BitVec 64} {N o : Nat} (hn : NoWrap B N) (ho : o < N) :
    (B + BitVec.ofNat 64 o).toNat = B.toNat + o := by
  unfold NoWrap at hn
  exact toNat_add_ofNat _ _ (by omega)

/-- A part of a frame mapped in `d0`, kept into `d`: mapped and not wrapping. -/
theorem frame_part {d0 d : DataMem} {B : BitVec 64} {N o n : Nat} (hm : Mapped d0 B N) (hn : NoWrap B N)
    (hk : Kept d0 d) (h : o + n ≤ N) (hp : 0 < n) :
    Mapped d (B + BitVec.ofNat 64 o) n ∧ NoWrap (B + BitVec.ofNat 64 o) n := by
  have e := frame_nat hn (o := o) (by omega)
  unfold NoWrap at hn
  exact part_ok hm hn hk (by omega) (by omega)

/-- Two parts of one frame at disjoint offsets are apart. -/
theorem frame_apart {B : BitVec 64} {N o1 n1 o2 n2 : Nat} (hn : NoWrap B N) (h1 : o1 + n1 ≤ N) (h2 : o2 + n2 ≤ N)
    (hp1 : 0 < n1) (hp2 : 0 < n2) (h : o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1) : Apart (B + BitVec.ofNat 64 o1) n1 (B + BitVec.ofNat 64 o2) n2 := by
  unfold Apart
  rw [frame_nat hn (by omega), frame_nat hn (by omega)]
  omega

/-- A part of a frame apart from a range the frame is apart from. -/
theorem frame_apart_out {B a : BitVec 64} {N n o k : Nat} (h : Apart B N a n) (hn : NoWrap B N) (hk : o + k ≤ N)
    (hp : 0 < k) :
    Apart (B + BitVec.ofNat 64 o) k a n := by
  unfold Apart at h ⊢
  rw [frame_nat hn (by omega)]
  omega

/-- RSP back from a call made with RSP at `B + o`. -/
theorem rsp_back {d d' : MachineData} {B : BitVec 64} {o : Nat} (h : rspOf d = B + BitVec.ofNat 64 o)
    (h' : rspOf d' = rspOf d + 8#64) : rspOf d' = B + BitVec.ofNat 64 (o + 8) := by
  rw [h', h, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The words `ws` lie in the frame's first `N` bytes and miss the window `[lo, lo + n)`. -/
def wordsOff (ws : List (Nat × BitVec 64)) (N lo n : Nat) : Bool :=
  ws.all fun p => decide (p.1 + 8 ≤ N) && (decide (p.1 + 8 ≤ lo) || decide (lo + n ≤ p.1))

/-- **A callee writing a window of the frame misses the words** (decided by `wordsOff`). -/
theorem words_off {B : BitVec 64} {N lo n : Nat} {ws : List (Nat × BitVec 64)} (hn : NoWrap B N)
    (hw : wordsOff ws N lo n = true) (hlo : lo + n ≤ N) :
    ∀ p ∈ ws, ∀ j < 8, ¬InRange (B + BitVec.ofNat 64 lo) n (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  intro p hp j hj
  have hq := List.all_eq_true.mp hw p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hq
  unfold NoWrap at hn
  range_omega

section
variable [Host]

/-- **A call step**: the callee's contract at a call leaf, what the caller keeps (`CallFrame`) carried through the
callee's frame `X` and `Saved`, the callee-saved registers kept. -/
theorem CallFrame.step {k i : Nat} {l : Label} {env : Env} {st : MachineState} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} {R : MachineState → Prop} {m0 : MachineData} {B : BitVec 64}
    {ws : List (Nat × BitVec 64)} (hcf : CallFrame m0 B ws st.data) (hpc : Stop.Ok env k st (.call l i))
    (hspec : Spec (Labels.label l) P Q) (hP : P st.data) {X : BitVec 64 → Prop}
    (hQ : ∀ d', Q st.data d' → SameOutside st.data.dmem d'.dmem X ∧ Saved st.data d')
    (hX : ∀ p ∈ ws, ∀ j < 8, ¬X (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j))
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data →
      CallFrame m0 B ws st'.data → (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  call_leaf hpc hspec hP fun st' hpc' hsp hq => by
    obtain ⟨hf, hsv⟩ := hQ _ hq
    exact cont st' hpc' hsp hq (hcf.call hsv hf hX) hsv.1

end

/-- A word `(o, v)` the frame keeps. -/
theorem CallFrame.word_at {m0 d : MachineData} {B : BitVec 64} {ws : List (Nat × BitVec 64)}
    (h : CallFrame m0 B ws d) {o : Nat} {v : BitVec 64} (hp : (o, v) ∈ ws) : word d.dmem (B + BitVec.ofNat 64 o) = v :=
  h.words _ hp

end

end X86
