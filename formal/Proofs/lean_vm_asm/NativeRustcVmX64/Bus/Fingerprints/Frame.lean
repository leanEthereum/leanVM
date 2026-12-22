module

public import NativeRustcVmX64.Bus.Fingerprints.Exec
public import NativeRustcVmX64.Bus.Common

namespace NativeRustcVmX64.Bus.Fingerprints

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Bus
open NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVm (EWAt EWsAt ewOf ewsOf)

set_option linter.concreteInstances false

@[expose] public section

abbrev N := fingerprintsStack
abbrev base (m : MachineData) := stackBelow m F
abbrev out (m : MachineData) := reg m .rdi
abbrev env [Kraken.Labels] (m d : MachineData) (rs : List (BitVec 64 × Nat)) (ret : BitVec 64 := 0) :=
  frameEnv m d F rs (fun _ ↦ 0) ret
abbrev inputEnv [Kraken.Labels] (m d : MachineData) (a : BitVec 64) (n : Nat) (ret : BitVec 64 := 0) :=
  env m d [(a, n)] ret
abbrev argsEnv [Kraken.Labels] (m d : MachineData) := inputEnv m d (rspOf m + 8#64) 24

structure BF (m : MachineData) (o : Nat) (d : MachineData) : Prop where
  frame : Frame m F slots o d
  change : Changes m d N (out m) 72
  bx : reg d .rbx = reg m .r9
  bp : reg d .rbp = reg m .rcx
  r12 : reg d .r12 = reg m .r8
  r13 : reg d .r13 = reg m .rdx
  r14 : reg d .r14 = out m
  r15 : reg d .r15 = reg m .rsi

end

public section

open NativeRustcVm (WordAt NoWrap)

variable {m d d' : MachineData} {o : Nat}

theorem frame_le : F ≤ N := by decide
theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ F := by decide
theorem dot_le : F + dotStack ≤ N := le_rfl

theorem args_alias [Kraken.Labels] : AllOf (fun p ↦ p.1.eval (argsEnv m d) =
    (argsEnv m d).base p.2.1 + BitVec.ofInt 64 p.2.2) aliases :=
  ⟨alias_arg 0, alias_arg 1, alias_arg 2, trivial⟩

theorem BF.sp0 (h : BF m 0 d) : rspOf d = base m := by rw [h.frame.sp, off_zero]

theorem input_match [Kraken.Labels] (h : BF m 8 d) {r : Reg64} {a : BitVec 64} {n : Nat} {ret : BitVec 64}
    (hr : reg d r = a) : Match (inputEnv m d a n ret) (inputS r n) d :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.frame.rsp_eval, known_ptr rfl hr, trivial⟩ trivial trivial trivial

theorem args_match [Kraken.Labels] (h : BF m 8 d) : Match (argsEnv m d) argsS d :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.frame.rsp_eval, trivial⟩ trivial trivial args_alias

theorem BF.advance [Kraken.Labels] (hst : StackOk m N) (h : BF m o d)
    {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {s : SState} {p : Option Reg64} {o' lo hi : Nat}
    (hwf : (env m d rs ret).WF) (hm : Match (env m d rs ret) s d') (hs : Shape p o' lo hi s)
    (hp : ∀ r, p = some r → (env m d rs ret).base 1 = reg d r) : BF m o' d' := by
  have keep : ∀ r ∈ kept, reg d' r = reg d r := by
    intro r hr
    change d'.regs.get64 r = reg d r
    rw [hm.regs r _ (hs.2.1 r hr)]
    split
    · rename_i e
      change (env m d rs ret).base 1 + 0#64 = reg d r
      rw [BitVec.add_zero, hp r e]
    · rfl
  refine ⟨Frame.of_block h.frame hwf hm hs.1 slots_le, ?_,
    (keep .rbx (by simp [kept])).trans h.bx, (keep .rbp (by simp [kept])).trans h.bp,
    (keep .r12 (by simp [kept])).trans h.r12, (keep .r13 (by simp [kept])).trans h.r13,
    (keep .r14 (by simp [kept])).trans h.r14, (keep .r15 (by simp [kept])).trans h.r15⟩
  intro q hq
  refine (hm.get?_mem0 hwf fun hw ↦ hq (.inr ?_)).trans (h.change q hq)
  exact inRange_frame_stack hst.2.1 hst.1 frame_le
    (written_low hwf (fun w hw ↦ (hs.2.2 w hw).1) (belowRet_of_mid hs.1) hw)

theorem BF.advance_input [Kraken.Labels] (hst : StackOk m N) (h : BF m o d)
    {a : BitVec 64} {n : Nat} {ret : BitVec 64} {s : SState} {p : Option Reg64} {o' lo hi : Nat}
    (hwf : (inputEnv m d a n ret).WF) (hm : Match (inputEnv m d a n ret) s d') (hs : Shape p o' lo hi s)
    (hp : ∀ r, p = some r → a = reg d r) : BF m o' d' :=
  h.advance hst hwf hm hs hp

theorem BF.keep_arg [Kraken.Labels] (h : BF m 8 d) (hst : StackOk m N) (ha : ArgsOk m 3)
    (ho : EWsOk m (out m) 3 N) (hap : NativeRustcVm.Apart (out m) 72 (rspOf m + 8#64) 24)
    {i : Nat} (hi : i < 3) : (argsEnv m d).load 1 (8 * i) 8 = stackArg m i := by
  rw [Arrays.load8_eq]
  show (NativeRustcVm.wordOf d.dmem (rspOf m + 8#64 + BitVec.ofNat 64 (8 * i))).toBitVec = _
  rw [NativeRustcVm.wordOf_congr (d := m.dmem) fun j hj ↦ ?_]
  · unfold stackArg
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 8 (8 * i)]
  · rw [NativeRustcVm.addr_add_add]
    exact Arrays.same_of_apart h.change hst (args_noWrap ha) (args_apart hst ha (by decide))
      (Arrays.apart_symm hap) ho.1.2 _ (by omega)

theorem BF.keep_ew (h : BF m o d) (hst : StackOk m N) (ho : EWsOk m (out m) 3 N)
    {a : BitVec 64} {n i : Nat} (ha : EWsOk m a n N) (hap : NativeRustcVm.Apart (out m) 72 a (24 * n)) (hi : i < n) :
    ewOf d.dmem (off a (24 * i)) = ewOf m.dmem (off a (24 * i)) := by
  have eq := Arrays.elem_of_apart h.change hst ha.1.2 ha.2 (Arrays.apart_symm hap) ho.1.2 hi
  simpa only [NativeRustcVm.getElem_ewsOf] using eq

theorem BF.keep_slice (h : BF m o d) (hst : StackOk m N) (ho : EWsOk m (out m) 3 N)
    {a : BitVec 64} {n : BitVec 64} (ha : SliceOk m a n N)
    (hap : NativeRustcVm.Apart (out m) 72 a (24 * n.toNat)) :
    slice d a n = slice m a n :=
  congrArg List.toArray (NativeRustcVm.ewsOf_congr
    (Arrays.same_of_apart h.change hst ha.1.2 ha.2 (Arrays.apart_symm hap) ho.1.2))

theorem BF.keep_local [Kraken.Labels] {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {s : SState}
    {p : Option Reg64} {o' lo hi j : Nat} {x : EW}
    (hwf : (env m d rs ret).WF) (hm : Match (env m d rs ret) s d') (hs : Shape p o' lo hi s)
    (hj : 8 ≤ j) (hend : j + 24 ≤ F) (hsep : j + 24 ≤ lo ∨ hi ≤ j)
    (h : EWAt d.dmem (off (base m) j) x) : EWAt d'.dmem (off (base m) j) x := by
  apply bytesAt_congr h
  intro i hi
  have hi' : i < 24 := by simpa [NativeRustcVm.length_ewBytes] using hi
  rw [off_add]
  exact hm.get?_mem0 hwf (not_written0 hwf hm (writesIn_of_mid hs.1) (by omega) fun w hw _ ↦ by
    rcases (hs.2.2 w hw).2 with hlow | ⟨h1, h2⟩ <;> omega)

theorem write_ew [Kraken.Labels] {ev : Env} {s : SState} (hm : Match ev s d) {r j n : Nat} {a : BitVec 64}
    (ha : ev.regions[r]? = some (a, n)) (hj : j + 24 ≤ n) {ws : List (Nat × Sym)} (hw : Wrote r ws s)
    {x y z : Sym} (hw' : ∀ p ∈ words j x y z, p ∈ ws) :
    EWAt d.dmem (off a j) (ewArg (x.eval ev) (y.eval ev) (z.eval ev)) := by
  rw [NativeRustcVm.Transcript.ewAt_iff, off_off, off_off]
  exact ⟨wordAt_write_eq hm ha (by omega) x (hw.find (hw' _ (by simp [words]))) rfl,
    wordAt_write_eq hm ha (by omega) y (hw.find (hw' _ (by simp [words]))) rfl,
    wordAt_write_eq hm ha (by omega) z (hw.find (hw' _ (by simp [words]))) rfl⟩

theorem copied [Kraken.Labels] {a : BitVec 64} {n j i : Nat} {ret : BitVec 64} {s : SState}
    (hm : Match (inputEnv m d a n ret) s d') {ws : List (Nat × Sym)} (hw : Wrote 0 ws s)
    (hw' : ∀ p ∈ copyWords j i, p ∈ ws) (hj : j + 24 ≤ F + 8) :
    EWAt d'.dmem (off (base m) j) (ewOf d.dmem (off a i)) := by
  have eq := Arrays.ewOf_loads (inputEnv m d a n ret) 1 i
  change ewOf d.dmem (off a i) = _ at eq
  rw [eq]
  exact write_ew (r := 0) (a := base m) (n := F + 8) (j := j)
    (x := .load 1 i 8) (y := .load 1 (i + 8) 8) (z := .load 1 (i + 16) 8) hm rfl hj hw hw'

theorem base_written [Kraken.Labels] {a : BitVec 64} {n j k : Nat} {ret : BitVec 64} {s : SState}
    (hm : Match (inputEnv m d a n ret) s d') {ws : List (Nat × Sym)} (hw : Wrote 0 ws s)
    (hw' : ∀ p ∈ baseWords j k, p ∈ ws) (hj : j + 24 ≤ F + 8) :
    EWAt d'.dmem (off (base m) j) ⟨UInt64.ofNat k, 0, 0⟩ :=
  write_ew (r := 0) (a := base m) (n := F + 8) (j := j)
    (x := .lit k) (y := .lit 0) (z := .lit 0) hm rfl hj hw hw'

theorem append_ew {d : DataMem} {b : BitVec 64} {j : Nat} {x : EW} {xs : List EW}
    (hx : EWAt d (off b j) x) (hxs : EWsAt d (off b (j + 24)) xs) :
    EWsAt d (off b j) (x :: xs) := by
  apply NativeRustcVm.Transcript.ewsAt_iff.mpr
  intro i hi
  cases i with
  | zero => simpa [off_zero] using hx
  | succ i =>
    have he := NativeRustcVm.Transcript.ewsAt_iff.mp hxs i (by simpa using hi)
    rw [off_off] at he ⊢
    simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm 24] using he

theorem empty_ews (d : DataMem) (a : BitVec 64) : EWsAt d a [] := by
  apply NativeRustcVm.Transcript.ewsAt_iff.mpr
  simp

end

end NativeRustcVmX64.Bus.Fingerprints
