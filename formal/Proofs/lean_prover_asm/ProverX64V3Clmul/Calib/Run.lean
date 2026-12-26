module

public import Elf.X64.Sym
public import NativeRustcX64.Spec.Keccak

/-!
# Runs of paths of blocks, and a leaf function's frame (x86-64)

What the calibration proof needs around `Sym.exec` that `Elf.X64.Sym.Run` does not have:

- `execPath ps S`: a path of blocks run one after the other, each step a block and the branch the
  path takes at its end (`none`: it falls through, also past a conditional branch not taken;
  `some l`: a jump or a conditional branch taken to `l`), with the conditions of its conditional
  branches and the values the path takes. `pathPart` is it as a block's run, for `sym_part`, which
  stores the last state as a literal and the conditions as one test (`condsB`). `path_then`: the
  machine follows the path where its tests hold, the blocks placed as it says (`Linked`). A chain of
  bounds checks (rustc's: each branch goes to a panic) is a path that falls through everywhere
  (`chain`, `linked_chain`).
- `withBounds x B ps S`: `S` with the bounds `x p < B` for `p ∈ ps` (`Match.withBounds`).
- A leaf function's frame, region 0 of the environment: the `F` bytes below the entry's RSP and
  the return address above them (`frameEnv`), the further regions `rest` after it; at its `ret`
  (`leaf_done`), the function meets the frame part of its contract.
-/

namespace ProverX64V3Clmul.Calib

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- A step's exit as the path takes it (`o`: the label it branches to, or `none` where it falls
through): the condition of a conditional branch with the value taken, if any. -/
def stepOk (o : Option Label) : Exit → Option (Option (SBool × Bool))
  | .fall => if o = none then some none else none
  | .jump l => if o = some l then some none else none
  | .cond c l => match o with
    | none => some (some (c, false))
    | some l' => if l' = l then some (some (c, true)) else none
  | _ => none

/-- The path `ps` run from `S`: the last state, the conditions and the values the path takes. -/
def execPath : List (List Directive × Option Label) → SState → Option (SState × List (SBool × Bool))
  | [], S => some (S, [])
  | (b, o) :: ps, S =>
    match exec b S with
    | some (S1, x) =>
      match stepOk o x, execPath ps S1 with
      | some oc, some (S', cs) => some (S', oc.toList ++ cs)
      | _, _ => none
    | none => none

/-- The conditions `cs` hold with the values taken, as one test. -/
def condsB : List (SBool × Bool) → SBool
  | [] => .lit true
  | (c, t) :: cs => .and (if t then c else .not c) (condsB cs)

/-- `execPath` as one block's run: its last state, and its conditions as the test of a branch
(to no label: only the test is read). -/
def pathPart (ps : List (List Directive × Option Label)) (S : SState) : Option (SState × Exit) :=
  (execPath ps S).map fun r ↦ (r.1, .cond (condsB r.2) "")

/-- The blocks `bs` as a path that falls through each. -/
def chain (bs : List (List Directive)) : List (List Directive × Option Label) := bs.map (·, none)

/-- The places of a chain's blocks from `k`. -/
def chainAt : List (List Directive) → Nat → List Nat
  | [], _ => []
  | b :: bs, k => k :: chainAt bs (k + b.length)

/-- Where a path goes in `code` after the block `b` at `j`: right after it where it falls through,
`l`'s directive where it branches to `l`. -/
def nextAt (code : List Directive) (j : Nat) (b : List Directive) : Option Label → Option Nat
  | none => some (j + b.length)
  | some l =>
    let j' := code.findIdx (· = .label l)
    if code[j']? = some (.label l) then some j' else none

/-- **The places of a path's blocks in `code`**, the first at `j`: each block there (nonempty), the
next where the path goes after it (`nextAt`); with where the path goes after its last. -/
def pathAt (code : List Directive) : List (List Directive × Option Label) → Nat → Option (List Nat × Nat)
  | [], j => some ([], j)
  | (b, o) :: ps, j =>
    if decide (b <+: code.drop j) && !b.isEmpty then
      match nextAt code j b o with
      | some j' => (pathAt code ps j').map fun r ↦ (j :: r.1, r.2)
      | none => none
    else none

/-- `S` with the bound `x p < B` for each `p ∈ ps`. -/
def withBounds (x : Nat → Sym) (B : Nat) : List Nat → SState → SState
  | [], S => S
  | p :: ps, S => withBounds x B ps (S.withBound (x p) B)

/-- The environment of `m` with region 0 the `F` bytes below `m0`'s RSP and its return address,
then the regions `rest`. -/
abbrev frameEnv (m0 m : MachineData) (F : Nat) (rest : List (BitVec 64 × Nat)) : Env :=
  Env.ofMachine m ((stackBelow m0 F, F + 8) :: rest)

end

public section

/-- A 64-bit unsigned comparison of two values below `2^64`. -/
theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- A 64-bit equality of two values below `2^64`. -/
theorem eq_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  by_cases hab : a = b
  · simp [hab]
  · simp only [hab, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact hab this

theorem execPath_of_part {ps : List (List Directive × Option Label)} {S S' : SState} {x : Exit}
    (h : pathPart ps S = some (S', x)) : ∃ cs, execPath ps S = some (S', cs) ∧ x = .cond (condsB cs) "" := by
  unfold pathPart at h
  cases he : execPath ps S with
  | none => rw [he] at h; cases h
  | some r =>
    rw [he] at h
    cases h
    exact ⟨r.2, rfl, rfl⟩

theorem condsB_eval [Kraken.Labels] {env : Env} : ∀ {cs : List (SBool × Bool)}, (condsB cs).eval env = true →
    ∀ p ∈ cs, p.1.eval env = p.2
  | [], _, p, hp => nomatch hp
  | (c, t) :: cs, h, p, hp => by
    simp only [condsB, SBool.eval, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · cases t <;> simpa [SBool.eval] using h.1
    · exact condsB_eval h.2 p hp

theorem condsB_eval_of [Kraken.Labels] {env : Env} : ∀ {cs : List (SBool × Bool)}, (∀ p ∈ cs, p.1.eval env = p.2) →
    (condsB cs).eval env = true
  | [], _ => rfl
  | (c, t) :: cs, h => by
    have h1 := h (c, t) List.mem_cons_self
    simp only [condsB, SBool.eval, Bool.and_eq_true]
    refine ⟨?_, condsB_eval_of fun p hp ↦ h p (List.mem_cons_of_mem _ hp)⟩
    cases t <;> simp_all [SBool.eval]

theorem infixAt_append {α : Type} {a b c : List α} {k : Nat} (h : (a ++ b).IsInfixAt c k) :
    a.IsInfixAt c k ∧ b.IsInfixAt c (k + a.length) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨⟨b ++ t, by rw [← ht, List.append_assoc]⟩, ⟨t, ?_⟩⟩
  rw [← List.drop_drop, ← ht, List.append_assoc, List.drop_left]

section
variable [Host] {env : Env}

/-- **The path's blocks placed**: block `i` at `ks[i]`, and where the path goes after it: the next
block's place (the last's: `kf`), right after it where the path falls through, `l`'s address where it
branches to `l`. -/
@[expose] def Linked : List (List Directive × Option Label) → List Nat → Nat → Prop
  | [], [], _ => True
  | (b, o) :: ps, k :: ks, kf => b.IsInfixAt Host.prog k ∧
      (match o with
        | none => k + b.length = ks.headD kf
        | some l => Kraken.Labels.label! l = Host.addrOf (ks.headD kf)) ∧ Linked ps ks kf
  | _, _, _ => False

omit [Host] in
/-- A path's places start at its first. -/
theorem pathAt_headD {code : List Directive} :
    ∀ {ps : List (List Directive × Option Label)} {j : Nat} {js : List Nat} {jf : Nat},
      pathAt code ps j = some (js, jf) → js.headD jf = j
  | [], _, _, _, h => by cases h; rfl
  | (b, o) :: ps, j, js, jf, h => by
    unfold pathAt at h
    split at h
    · split at h
      · cases hr : pathAt code ps _ <;> rw [hr] at h <;> cases h
        rfl
      · cases h
    · cases h

/-- **A path placed in a placed function** is linked: `pathAt`'s places, offset by the function's. -/
theorem linked_pathAt {code : List Directive} {k : Nat} (hp : Placed code k) :
    ∀ (ps : List (List Directive × Option Label)) {j : Nat} {js : List Nat} {jf : Nat},
      pathAt code ps j = some (js, jf) → Linked ps (js.map (k + ·)) (k + jf)
  | [], _, _, _, h => by
    cases h
    trivial
  | (b, o) :: ps, j, js, jf, h => by
    unfold pathAt at h
    split at h
    next hb =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq] at hb
      split at h
      next j' hn =>
        cases hr : pathAt code ps j' with
        | none => rw [hr] at h; cases h
        | some r =>
          rw [hr] at h
          cases h
          have hhead : (r.1.map (k + ·)).headD (k + r.2) = k + j' := by
            rw [← pathAt_headD hr]
            cases r.1 <;> rfl
          refine ⟨List.IsInfixAt.trans (hb.1 : b.IsInfixAt code j) hp.1 hb.2, ?_,
            linked_pathAt hp ps hr⟩
          rw [hhead]
          cases o with
          | none =>
            simp only [nextAt, Option.some.injEq] at hn
            show k + j + b.length = k + j'
            omega
          | some l =>
            simp only [nextAt] at hn
            split at hn
            next hl =>
              cases hn
              exact hp.label hl
            next => cases hn
      next => cases h
    next => cases h

theorem linked_chain : ∀ (bs : List (List Directive)) {k : Nat}, bs.flatten.IsInfixAt Host.prog k →
    Linked (chain bs) (chainAt bs k) (k + bs.flatten.length)
  | [], _, _ => trivial
  | b :: bs, k, hk => by
    rw [List.flatten_cons] at hk
    obtain ⟨hb, hbs⟩ := infixAt_append hk
    refine ⟨hb, ?_, ?_⟩
    · show k + b.length = (chainAt bs (k + b.length)).headD (k + (b :: bs).flatten.length)
      cases bs with
      | nil => simp [chainAt]
      | cons b' bs' => rfl
    · have := linked_chain bs hbs
      rwa [List.flatten_cons, List.length_append, ← Nat.add_assoc]

/-- **A path of blocks** run where its tests hold: from `S` at its first block, the machine reaches
`S'` where the path goes after its last one. -/
theorem path_then (hwf : env.WFRo) {R : MachineState → Prop} :
    ∀ (ps : List (List Directive × Option Label)) (ks : List Nat) {kf : Nat} {S S' : SState}
      {cs : List (SBool × Bool)} {st : MachineState},
      Linked ps ks kf → execPath ps S = some (S', cs) → (∀ p ∈ cs, p.1.eval env = p.2) →
      Match env S st.data → st.pc = Host.addrOf (ks.headD kf) →
      (∀ st', Match env S' st'.data → st'.pc = Host.addrOf kf → Eventually (step1 Host.exe) R st') →
      Eventually (step1 Host.exe) R st
  | [], [], _, _, _, _, _, _, hx, _, hm, hpc, cont => by
    cases hx
    exact cont _ hm hpc
  | (b, o) :: ps, k :: ks, kf, S, S', cs, st, ⟨hb, hn, hl⟩, hx, hc, hm, hpc, cont => by
    unfold execPath at hx
    split at hx
    next S1 x he =>
      split at hx
      next oc S2 cs' ho hr =>
        cases hx
        obtain ⟨m, pc⟩ := st
        simp only at hpc
        subst hpc
        refine exec_then_ro hb he hwf (fun l hx ↦ by subst hx; cases o <;> simp [stepOk] at ho) hm
          fun st1 hm1 hp1 ↦ path_then hwf ps ks hl hr
            (fun p hp ↦ hc p (List.mem_append_right _ hp)) hm1 ?_ cont
        cases x with
        | fall =>
          cases o with
          | none => change k + b.length = _ at hn; rw [← hn]; exact hp1
          | some l => simp [stepOk] at ho
        | jump l =>
          cases o with
          | none => simp [stepOk] at ho
          | some l' =>
            simp only [stepOk, Option.some.injEq] at ho
            split at ho
            next e => cases e; change Kraken.Labels.label! l = _ at hn; rw [← hn]; exact hp1
            next => cases ho
        | cond c l =>
          cases o with
          | none =>
            simp only [stepOk, Option.some.injEq] at ho
            subst ho
            have := hc _ (List.mem_append_left _ (List.mem_singleton_self _))
            simp only [PcOk, this, Bool.false_eq_true, ↓reduceIte] at hp1
            change k + b.length = _ at hn; rw [← hn]; exact hp1
          | some l' =>
            simp only [stepOk] at ho
            split at ho
            next e =>
              cases e
              simp only [Option.some.injEq] at ho
              subst ho
              have := hc _ (List.mem_append_left _ (List.mem_singleton_self _))
              simp only [PcOk, this, ↓reduceIte] at hp1
              change Kraken.Labels.label! l = _ at hn; rw [← hn]; exact hp1
            next => cases ho
        | call l => cases o <;> simp [stepOk] at ho
        | ret a => cases o <;> simp [stepOk] at ho
      next => cases hx
    next => cases hx
  | [], _ :: _, _, _, _, _, _, h, _, _, _, _, _ => h.elim
  | _ :: _, [], _, _, _, _, _, h, _, _, _, _, _ => h.elim

/-- **A path run as one block, placed in a placed function**: from its first block at `k + j`, where
its tests `L` hold, the machine reaches where the path goes after its last block, at `k + kf`. -/
theorem part_then {code : List Directive} {k : Nat} (hp : Placed code k) (hwf : env.WFRo)
    {ps : List (List Directive × Option Label)} {S S' : SState} {x : Exit} {L : List (SBool × Bool)}
    {j kf : Nat} (hrun : pathPart ps S = some (S', x)) (hx : x = .cond (condsB L) "") (hL : ∀ q ∈ L, q.1.eval env = q.2)
    (hpa : (pathAt code ps j).map Prod.snd = some kf) {R : MachineState → Prop} {st : MachineState}
    (hm : Match env S st.data) (hpc : st.pc = Host.addrOf (k + j))
    (cont : ∀ st', Match env S' st'.data → st'.pc = Host.addrOf (k + kf) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨cs, he, hcx⟩ := execPath_of_part hrun
  have hc : condsB cs = condsB L := (Exit.cond.inj (hcx.symm.trans hx)).1
  obtain ⟨⟨js, jf⟩, hpa', hjf⟩ := Option.map_eq_some_iff.mp hpa
  simp only at hjf
  subst hjf
  have hhead := pathAt_headD hpa'
  refine path_then hwf ps _ (linked_pathAt hp ps hpa') he (condsB_eval (by rw [hc]; exact condsB_eval_of hL))
    hm ?_ cont
  rw [hpc]
  cases js with
  | nil => cases hhead; rfl
  | cons j js => cases hhead; rfl

end

variable {env : Env} {m : MachineData} {S : SState}

/-- **Bounds the machine state satisfies** may be added. -/
theorem Match.withBounds [Kraken.Labels] {x : Nat → Sym} {B : Nat} {ps : List Nat}
    (hm : Match env S m) (h : ∀ p ∈ ps, ((x p).eval env).toNat < B) :
    Match env (ProverX64V3Clmul.Calib.withBounds x B ps S) m := by
  induction ps generalizing S with
  | nil => exact hm
  | cons p ps ih =>
    exact ih (hm.withBound (h p List.mem_cons_self)) fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

/-! ## A leaf function's frame -/

variable {m0 : MachineData} {F : Nat}

theorem stackBelow_toNat (h : F ≤ (rspOf m0).toNat) :
    (stackBelow m0 F).toNat = (rspOf m0).toNat - F := by
  rw [stackBelow, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf m0).isLt
  omega

theorem frame_noWrap (h : StackOk m0 F) : NoWrap (stackBelow m0 F) (F + 8) := by
  unfold NoWrap
  rw [stackBelow_toNat h.1]
  have := h.1
  have := h.2.1
  omega

/-- `F` above the frame's base is RSP. -/
theorem frame_add (F j : Nat) :
    stackBelow m0 F + BitVec.ofNat 64 (F + j) = rspOf m0 + BitVec.ofNat 64 j := by
  rw [stackBelow, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- RSP at entry is the frame's offset `F`. -/
theorem frame_rsp [Kraken.Labels] {rest : List (BitVec 64 × Nat)} (F o : Nat) :
    (Sym.ptr 0 ((F + o : Nat) : Int)).eval (frameEnv m0 m F rest) = rspOf m0 + BitVec.ofNat 64 o := by
  show stackBelow m0 F + BitVec.ofInt 64 ((F + o : Nat) : Int) = _
  rw [BitVec.ofInt_natCast, frame_add]

/-- **The return address**: the frame's offset `F`, while `m` keeps the entry's 8 bytes at RSP. -/
theorem load_ret {rest : List (BitVec 64 × Nat)} (h : StackOk m0 F)
    (hsame : ∀ j < 8, m.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)) :
    Int64.ofBitVec ((frameEnv m0 m F rest).load 0 F 8) = retOf m0 := by
  have hget : ∀ j < 8, m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      some ((m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)).getD 0) := fun j hj ↦ by
    have := h.2.2 (F + j) (by omega)
    rw [show rspOf m0 - BitVec.ofNat 64 F = stackBelow m0 F from rfl, frame_add] at this
    revert this
    cases m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) <;> simp
  rw [retOf, loadInt_of_get? _ _ 8 _ hget, Option.getD_some]
  unfold Env.load
  congr 3
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [show (frameEnv m0 m F rest).base 0 = stackBelow m0 F from rfl, Env.ofMachine_mem0,
    frame_add, hsame j hj]

/-- **A function without calls, at its `ret`**: back at the return address, RSP 8 above, memory
the same outside the `F` bytes below RSP, `Saved`; for a block that ends in `ret` with RSP at the
frame's offset `F + 8`, writes only in region 0 below `F`, and the callee-saved registers kept. -/
theorem leaf_done [Host] {rest : List (BitVec 64 × Nat)} {next : Int64} {S0 S : SState}
    {st : MachineState} (h : StackOk m0 F) (hwf : (frameEnv m0 m0 F rest).WF)
    (hm0 : Match (frameEnv m0 m0 F rest) S0 m0) (hm : Match (frameEnv m0 m0 F rest) S st.data)
    (hpc : PcOk (frameEnv m0 m0 F rest) (.ret (.load 0 F 8)) next st)
    (hsp : S.reg .rsp = some (.ptr 0 ((F + 8 : Nat) : Int))) (hkeep : keeps S0 S = true)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ F) :
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 F) F) ∧ Saved m0 st.data := by
  have hnw := frame_noWrap h
  refine ⟨?_, ?_, fun p hp ↦ ?_, hm0.saved hm hwf rfl hkeep⟩
  · simp only [PcOk] at hpc
    rw [hpc]
    exact load_ret h fun _ _ ↦ rfl
  · show st.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hsp]
    exact frame_rsp F 8
  · refine hm.get?_mem0 hwf fun ⟨w, hwm, b, sz, hbs, h1, h2⟩ ↦ hp ?_
    obtain ⟨hr, hn⟩ := hw w hwm
    rw [hr] at hbs
    cases hbs
    unfold NoWrap at hnw
    rw [inRange_iff (by omega)]
    omega

end

end ProverX64V3Clmul.Calib
