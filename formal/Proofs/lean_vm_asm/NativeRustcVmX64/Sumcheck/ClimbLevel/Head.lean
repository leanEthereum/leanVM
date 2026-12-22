module

public import NativeRustcVmX64.Sumcheck.ClimbLevel.Calls
public import NativeRustcVmX64.Sumcheck.ClimbLevel.Arith

/-!
# A node of `climb_level`, up to `hash_pair` (x86-64)

`Inv`: the loop head `b2` at node `i`, the parents `ps` of the nodes before written and the
rest of the run `climbLevel` of the nodes from `i` (`prefixed ps`). `Back`: at `b9`, node `i`'s
sibling not the next node. `Ready`: at `b5` (odd key) or `b12` (even), the sibling at `16` of the
frame, RBX node `i`'s digest, R15 the next node's index `j`, the run now `prefixed` by node `i`'s
parent.

`back_spec`: `b9` calls `back_digest`; `b10` rejects on `None` (`b16`, `b18`: `0`, `fail_end`),
else `b11` copies the digest. `head_spec`: `b2` tests for a next node, `b3` whether it is the
sibling, `b4` copies it; otherwise `back_spec`.
-/

namespace NativeRustcVmX64.Sumcheck.ClimbLevel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateClimbLevel
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Transcript.ClimbLevel

@[expose] public section

/-- **The loop head** at node `i`. -/
structure Inv (m0 : MachineData) (a : NativeRustcVm.Region) (s : TState) (ns : List NodeW)
    (i : Nat) (ps : List NodeW) (s' : TState) (d : MachineData) : Prop where
  mem : Mem0 m0 a ps s' 8 d
  rsi : reg d .rsi = reg m0 .rsi
  rdx : reg d .rdx = reg m0 .rdx
  r15 : reg d .r15 = BitVec.ofNat 64 i
  lt : i < ns.length
  le : ps.length ≤ i
  run : (climbLevel ns).run s = prefixed ps ((climbLevel (ns.drop i)).run s')

/-- At `b9`: node `i`'s sibling not the next node. -/
structure Back (m0 : MachineData) (a : NativeRustcVm.Region) (s : TState) (ns : List NodeW)
    (i : Nat) (ps : List NodeW) (s' : TState) (d : MachineData) : Prop where
  mem : Mem0 m0 a ps s' 8 d
  hi : i < ns.length
  rbx : reg d .rbx = off (reg m0 .rsi) (40 * i)
  rbp : reg d .rbp = BitVec.ofNat 64 (i + 1)
  le : ps.length ≤ i
  run : (climbLevel ns).run s = prefixed ps ((climbLevel (ns.drop i)).run s')
  nosib : ∀ other rest, ns.drop (i + 1) = other :: rest → other.key ≠ (ns[i]'hi).key ^^^ 1

/-- At `b5` or `b12`: node `i`'s sibling `sib` at `16`, the next node `j`. -/
structure Ready (m0 : MachineData) (a : NativeRustcVm.Region) (s : TState) (ns : List NodeW)
    (i j : Nat) (ps : List NodeW) (sib : LeanVM.Protocol.Digest256) (s' : TState)
    (d : MachineData) : Prop where
  mem : Mem0 m0 a ps s' 8 d
  hi : i < ns.length
  rdi : reg d .rdi = off (fb m0) 72
  rbx : reg d .rbx = off (reg m0 .rsi) (40 * i + 8)
  r12 : reg d .r12 = (ns[i]'hi).key.toBitVec
  r15 : reg d .r15 = BitVec.ofNat 64 j
  wsib : NativeRustcVm.WordsAt d.dmem (off (fb m0) 16) sib.toList
  ij : i < j
  jn : j ≤ ns.length
  le : ps.length ≤ i
  run : (climbLevel ns).run s =
    prefixed (ps ++ [(ns[i]'hi).parent sib]) ((climbLevel (ns.drop j)).run s')

/-- `Ready` at its block: `b12` for an even key, `b5` for an odd one. -/
def ReadyAt [Host] (k : Nat) (m0 : MachineData) (a : NativeRustcVm.Region) (s : TState)
    (ns : List NodeW) (i : Nat) (st : MachineState) : Prop :=
  ∃ j ps sib s', ∃ R : Ready m0 a s ns i j ps sib s' st.data,
    st.pc = Host.addrOf (k + if (ns[i]'R.hi).key % 2 = 0 then b12Offset else b5Offset)

end

public section

variable {m0 : MachineData} {a : NativeRustcVm.Region} {s : TState} {ns : List NodeW}

theorem prefixed_none (ps : List NodeW) : prefixed ps none = none := rfl

/-- Node `i`, in place. -/
theorem nodeAt_d [Kraken.Labels] (hpre : ClimbLevelPre a s ns m0) {d : MachineData}
    (hs : NativeRustcVm.SameOutside m0.dmem d.dmem (Out m0)) {i : Nat} (hi : i < ns.length) :
    NodeAt d.dmem (off (reg m0 .rsi) (40 * i)) ns[i] := by
  have g := geo hpre.1
  have A := areas hpre
  refine nodeAt_keep (hpre.2.2.2.2.2.2.1 i hi) hs fun j hj ↦ ?_
  rw [show off (reg m0 .rsi) (40 * i) + BitVec.ofNat 64 j =
    reg m0 .rsi + BitVec.ofNat 64 (40 * i + j) from off_add _ _ _]
  exact A.not_out g (by omega)

/-- Node `i`'s 40 bytes: mapped, not wrapping, apart from the frame. -/
theorem node_region [Kraken.Labels] (hpre : ClimbLevelPre a s ns m0) {d : MachineData}
    (hs : NativeRustcVm.SameOutside m0.dmem d.dmem (Out m0)) {i : Nat} (hi : i < ns.length) :
    (NativeRustcVm.Mapped d.dmem (off (reg m0 .rsi) (40 * i)) 40 ∧
      NativeRustcVm.NoWrap (off (reg m0 .rsi) (40 * i)) 40) ∧
      NativeRustcVm.Apart (fb m0) (192 + 8) (off (reg m0 .rsi) (40 * i)) 40 := by
  have g := geo hpre.1
  have A := areas hpre
  have hn := nodeAt_d hpre hs hi
  rw [nodeAt_iff] at hn
  have hnw := A.nnw
  have ho : (off (reg m0 .rsi) (40 * i)).toNat = (reg m0 .rsi).toNat + 40 * i :=
    toNat_off (by omega)
  refine ⟨⟨by have := hn.mapped; simpa using this, by
    unfold NativeRustcVm.NoWrap; omega⟩, ?_⟩
  have := A.nS
  unfold NativeRustcVm.Apart at this ⊢
  rw [g.fbN, ho]
  rw [g.stk, N_eq] at this
  omega

/-- The frame's environment without other regions is well formed. -/
theorem wf0 (hst : StackOk m0 climbLevelStack) {o : Nat} {d : MachineData}
    (hf : Frame m0 192 slots o d) (ret : BitVec 64) :
    (frameEnv m0 d 192 [] (fun _ ↦ 0) ret).WF :=
  frame_wf ⟨Mapped.keeps (frame_mapped hst (by decide)) hf.kept, frame_noWrap hst (by decide)⟩
    (by simp) (List.pairwise_singleton _ _)

/-- `frS` describes the frame. -/
theorem match_frS [Kraken.Labels] {d : MachineData} (hf : Frame m0 192 slots 8 d) (ret : BitVec 64) :
    Match (frameEnv m0 d 192 [] (fun _ ↦ 0) ret) frS d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hf.rsp_eval, trivial⟩ trivial trivial trivial

/-- The frame's environment with node `i` is well formed. -/
theorem wf1 [Kraken.Labels] (hpre : ClimbLevelPre a s ns m0) {o : Nat} {d : MachineData}
    (hf : Frame m0 192 slots o d) (hs : NativeRustcVm.SameOutside m0.dmem d.dmem (Out m0))
    {i : Nat} (hi : i < ns.length) :
    (frameEnv m0 d 192 [(off (reg m0 .rsi) (40 * i), 40)] (fun _ ↦ 0) 0).WF := by
  obtain ⟨hok, hap⟩ := node_region hpre hs hi
  exact frame_wf ⟨Mapped.keeps (frame_mapped hpre.1 (by decide)) hf.kept,
      frame_noWrap hpre.1 (by decide)⟩
    (fun x hx ↦ by rw [List.mem_singleton] at hx; subst hx; exact hok)
    (List.pairwise_pair.mpr hap)

theorem key_bv [Kraken.Labels] {env : Env} {d : Mem 64} {b : BitVec 64} {n : NodeW} (hn : NodeAt d b n)
    {r : Nat} (hb : env.base r = b) (hm : env.mem0 = d) : env.load r 0 8 = n.key.toBitVec :=
  load_of_wordAt (by rw [hb, hm, show b + BitVec.ofNat 64 0 = b from BitVec.add_zero b]; exact hn.1)

theorem digest_bv [Kraken.Labels] {env : Env} {d : Mem 64} {b : BitVec 64} {n : NodeW} (hn : NodeAt d b n)
    {r : Nat} (hb : env.base r = b) (hm : env.mem0 = d) (k : Nat) (hk : k < 4) :
    (Sym.load r (8 + 8 * k) 8).eval env = (n.digest.toList[k]'(by simpa using hk)).toBitVec := by
  have := wordsAt_iff.mp hn.2 k (by simpa using hk)
  rw [off_off] at this
  exact load_of_wordAt (by rw [hb, hm]; exact this)

theorem ptr8 [Kraken.Labels] {env : Env} {r : Nat} {b : BitVec 64} (hb : env.base r = b) :
    (Sym.ptr r 8).eval env = off b 8 := by
  rw [Sym.eval, hb]; rfl

variable [Host] {k : Nat}

/-- **A rejection** from `b16`: `0`. -/
theorem fail_end (hp : Placed code k) (hpre : ClimbLevelPre a s ns m0) {st : MachineState}
    (hf : Frame m0 192 slots 8 st.data)
    (hs : NativeRustcVm.SameOutside m0.dmem st.data.dmem (Out m0))
    (hnone : (climbLevel ns).run s = none) (hpc : st.pc = Host.addrOf (k + b16Offset)) :
    Eventually (step1 Host.exe) (Fin a s ns m0) st := by
  refine exec_at (infix_of b16_in_code (by simp [b16]) hp) exit_b16 (wf0 hpre.1 hf 0) nofun hpc
    (match_frS hf 0) fun st1 hm1 hpc1 => ?_
  simp only [PcOk] at hpc1
  refine Eventually.mono (finish hp hpre.1 hf exit_b18f end_f (hpc1.trans (hp.label label_8_at))
    hm1) fun st' ⟨hpc', hrsp', hrax', _, hd', hsv'⟩ ↦ ⟨hpc', hrsp', ?_, ?_, ?_, ?_, hsv'⟩
  · rw [hnone, hrax']; rfl
  · intro ps s' h; rw [hnone] at h; cases h
  · intro x s' h; rw [hnone] at h; cases h
  · intro q hq; rw [hd']; exact hs q hq

/-- **`back_digest`'s sibling**: from `b9`, a rejection or `Ready` at the next node. -/
theorem back_spec (hp : Placed code k)
    (hbd : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateBackDigest.entryLabel)
      (BackDigestPre a s) (BackDigestPost a s))
    (hpre : ClimbLevelPre a s ns m0) {i : Nat} {ps : List NodeW} {s' : TState}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b9Offset))
    (B : Back m0 a s ns i ps s' st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ Fin a s ns m0 st' ∨ ReadyAt k m0 a s ns i st') st := by
  have hst := hpre.1
  have hf := B.mem.frame
  have hi := B.hi
  have hwf := wf0 hst hf (Host.addrOf (k + b9Offset + b9.length)).toBitVec
  refine exec_at (infix_of b9_in_code (by simp [b9]) hp) exit_b9 hwf (fun _ _ ↦ rfl) hpc
    (match_frS hf _) fun st1 hm1 hpc1 => ?_
  obtain ⟨hmid, hws, hrdi, hrsi, hkeep⟩ := ok_b9
  have hm0 : Mem0 m0 a ps s' 0 st1.data :=
    Mem0.block hpre B.mem hwf hm1 hmid (fun w hw ↦ ⟨(hws w hw).1, Or.inl (by
      have := (hws w hw).2; omega)⟩)
      (hm1.regs .r13 _ (hkeep .r13 (by simp))) (hm1.regs .r14 _ (hkeep .r14 (by simp)))
  have hrbx1 : reg st1.data .rbx = off (reg m0 .rsi) (40 * i) :=
    (hm1.regs .rbx _ (hkeep .rbx (by simp))).trans B.rbx
  have hrbp1 : reg st1.data .rbp = BitVec.ofNat 64 (i + 1) :=
    (hm1.regs .rbp _ (hkeep .rbp (by simp))).trans B.rbp
  have hr15 : reg st1.data .r15 = reg st.data .r15 := hm1.regs .r15 _ (hkeep .r15 (by simp))
  refine call_back hbd hpre hpc1 hm0 ((hm1.regs .rdi _ hrdi).trans (eval_ptr0 104))
    ((hm1.regs .rsi _ hrsi).trans (load_ofMachine (o := 48) rfl B.mem.wt))
    fun st2 hpc2 hf2 hopt hmemS hsame hsv => ?_
  have hrbx2 : reg st2.data .rbx = off (reg m0 .rsi) (40 * i) := (hsv.1 .rbx rfl).trans hrbx1
  have hrbp2 : reg st2.data .rbp = BitVec.ofNat 64 (i + 1) := (hsv.1 .rbp rfl).trans hrbp1
  have hwf2 := wf1 hpre hf2 hsame hi
  have hn := nodeAt_d hpre hsame hi
  have hm2 : Match (frameEnv m0 st2.data 192 [(off (reg m0 .rsi) (40 * i), 40)] (fun _ ↦ 0) 0)
      sibS st2.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf2.rsp_eval, known_ptr rfl hrbx2, trivial⟩ trivial
      trivial trivial
  refine exec_at (infix_of b10_in_code (by simp [b10]) hp) exit_b10 hwf2 nofun
    (hpc2.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b9_next)) hm2
    fun st3 hm3 hpc3 => ?_
  simp only [PcOk] at hpc3
  have hdrop : ns.drop i = ns[i] :: ns.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hrun := B.run
  rw [hdrop, run_back _ _ B.nosib] at hrun
  cases hr : backDigest.run s' with
  | none =>
    rw [hr] at hopt
    have ht : (frameEnv m0 st2.data 192 [(off (reg m0 .rsi) (40 * i), 40)] (fun _ ↦ 0) 0).load
        0 104 1 = BitVec.ofNat 64 0 := load1_of_tag (Or.inl rfl) hopt
    have hc : c10.eval (frameEnv m0 st2.data 192 [(off (reg m0 .rsi) (40 * i), 40)]
        (fun _ ↦ 0) 0) = true := by
      simp only [c10, SBool.eval, CmpOp.apply, Sym.eval, ht]; decide
    rw [hc] at hpc3
    simp only [↓reduceIte] at hpc3
    obtain ⟨hmid3, hmem3⟩ := ok_b10
    have hf3 : Frame m0 192 slots 8 st3.data := Frame.of_block hf2 hwf2 hm3 hmid3 slots_le
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 hmem3
    refine Eventually.mono (fail_end hp hpre hf3 (by rw [hd3]; exact hsame) ?_
      (hpc3.trans (hp.label label_7_at))) fun _ h ↦ Or.inl h
    rw [hrun, hr]; rfl
  | some p =>
    obtain ⟨x, s''⟩ := p
    rw [hr] at hopt
    obtain ⟨htag, hdig⟩ := hopt
    have ht : (frameEnv m0 st2.data 192 [(off (reg m0 .rsi) (40 * i), 40)] (fun _ ↦ 0) 0).load
        0 104 1 = BitVec.ofNat 64 1 := load1_of_tag (Or.inr rfl) htag
    have hc : c10.eval (frameEnv m0 st2.data 192 [(off (reg m0 .rsi) (40 * i), 40)]
        (fun _ ↦ 0) 0) = false := by
      simp only [c10, SBool.eval, CmpOp.apply, Sym.eval, ht]; decide
    rw [hc] at hpc3
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc3
    refine exec_at (infix_of b11_in_code (by simp [b11]) hp) exit_b11 hwf2 nofun
      (hpc3.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b10_next))
      hm3 fun st4 hm4 hpc4 => ?_
    obtain ⟨hmid4, hW4, hws4, hrbx4, hrdi4, hr12_4, hr15_4, hkeep4⟩ := ok_b11
    have hm4' : Mem0 m0 a ps s'' 8 st4.data :=
      Mem0.block hpre (hmemS x s'' hr) hwf2 hm4 hmid4
        (fun w hw ↦ ⟨(hws4 w hw).1, Or.inl (hws4 w hw).2.2⟩)
        (hm4.regs .r13 _ (hkeep4 .r13 (by simp))) (hm4.regs .r14 _ (hkeep4 .r14 (by simp)))
    have hsib : NativeRustcVm.WordsAt st4.data.dmem (off (fb m0) 16) x.toList :=
      wordsAt_written hm4 (r := 0) rfl (by omega) hW4 fun j hj ↦ by
        have := wordsAt_iff.mp hdig j (by simpa using hj)
        rw [off_off, off_off, show 104 + (8 + 8 * j) = 112 + 8 * j by omega] at this
        exact load_ofMachine (o := 112 + 8 * j) rfl this
    have hkey : (Sym.load 1 0 8).eval (frameEnv m0 st2.data 192
        [(off (reg m0 .rsi) (40 * i), 40)] (fun _ ↦ 0) 0) = ns[i].key.toBitVec :=
      key_bv hn rfl rfl
    have hc4 : c4.eval (frameEnv m0 st2.data 192 [(off (reg m0 .rsi) (40 * i), 40)]
        (fun _ ↦ 0) 0) = decide (ns[i].key % 2 = 0) := by
      simp only [c4, SBool.eval, CmpOp.apply, Sym.eval]
      rw [show (frameEnv m0 st2.data 192 [(off (reg m0 .rsi) (40 * i), 40)] (fun _ ↦ 0) 0).load
        1 0 8 = _ from hkey]
      exact and1_beq_zero _
    have R : Ready m0 a s ns i (i + 1) ps x s'' st4.data := by
      refine ⟨hm4', hi, (hm4.regs .rdi _ hrdi4).trans (eval_ptr0 72), ?_,
        (hm4.regs .r12 _ hr12_4).trans hkey, (hm4.regs .r15 _ hr15_4).trans hrbp2, hsib,
        by omega, by omega, B.le, ?_⟩
      · exact (hm4.regs .rbx _ hrbx4).trans ((ptr8 (Env.base_ofMachine _ _ _ _ rfl)).trans
          (off_off _ _ _))
      · rw [hrun, hr]
        show prefixed ps (Option.map _ ((climbLevel (ns.drop (i + 1))).run s'')) = _
        rw [prefixed_cons]
    refine .done _ (Or.inr ⟨i + 1, ps, x, s'', R, ?_⟩)
    simp only [PcOk, SBool.eval, hc4] at hpc4
    by_cases he : ns[i].key % 2 = 0
    · simp only [he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc4 ⊢
      exact hpc4.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b11_next)
    · simp only [he, decide_false, Bool.not_false, ↓reduceIte] at hpc4 ⊢
      exact hpc4.trans (hp.label label_12_at)


/-- **A node, up to `hash_pair`**: from the loop head, a rejection or `Ready`. -/
theorem head_spec (hp : Placed code k)
    (hbd : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateBackDigest.entryLabel)
      (BackDigestPre a s) (BackDigestPost a s))
    (hpre : ClimbLevelPre a s ns m0) {i : Nat} {ps : List NodeW} {s' : TState}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b2Offset))
    (h : Inv m0 a s ns i ps s' st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ Fin a s ns m0 st' ∨ ReadyAt k m0 a s ns i st') st := by
  have hst := hpre.1
  have hlen : ns.length = (reg m0 .rdx).toNat := hpre.2.2.2.2.1
  have hcap : ns.length ≤ queryCap := hpre.2.2.2.2.2.1
  have hi := h.lt
  have hf := h.mem.frame
  have hwf := wf0 hst hf 0
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) exit_b2 hwf nofun hpc (match_frS hf 0)
    fun st1 hm1 hpc1 => ?_
  obtain ⟨hmid, hmem, hrbx, hrbp, hkeep⟩ := ok_b2
  have e15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 i := h.r15
  have esi : st.data.regs.get64 .rsi = reg m0 .rsi := h.rsi
  have edx : st.data.regs.get64 .rdx = reg m0 .rdx := h.rdx
  have hm1' : Mem0 m0 a ps s' 8 st1.data :=
    Mem0.block hpre h.mem hwf hm1 hmid (fun w hw ↦ by rw [hmem] at hw; cases hw)
      (hm1.regs .r13 _ (hkeep .r13 (by simp))) (hm1.regs .r14 _ (hkeep .r14 (by simp)))
  have hrbx1 : reg st1.data .rbx = off (reg m0 .rsi) (40 * i) := by
    rw [show reg st1.data .rbx = _ from hm1.regs .rbx _ hrbx]
    simp only [nodeAddr, five, Sym.eval, Env.ofMachine_regs, esi, e15]
    exact addr40 _ _
  have hrbp1 : reg st1.data .rbp = BitVec.ofNat 64 (i + 1) := by
    rw [show reg st1.data .rbp = _ from hm1.regs .rbp _ hrbp]
    simp only [Sym.eval, Env.ofMachine_regs, e15, add64]
    exact ofNat_add _ _
  have hrsi1 : reg st1.data .rsi = reg m0 .rsi := (hm1.regs .rsi _ (hkeep .rsi (by simp))).trans esi
  have hc : c2.eval (frameEnv m0 st.data 192 [] (fun _ ↦ 0) 0) =
      !decide (i + 1 < ns.length) := by
    simp only [c2, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs, e15, edx,
      add64, ofNat_add]
    rw [ult_ofNat (by unfold queryCap at hcap; omega), hlen]
  simp only [PcOk, hc] at hpc1
  have hdrop : ns.drop i = ns[i] :: ns.drop (i + 1) := List.drop_eq_getElem_cons hi
  by_cases hn1 : i + 1 < ns.length
  · simp only [hn1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1
    -- `b3`: the sibling test, nodes `i` and `i + 1` regions 1 and 2.
    have hs1 := hm1'.same
    obtain ⟨hok1, hap1⟩ := node_region hpre hs1 hi
    obtain ⟨hok2, hap2⟩ := node_region hpre hs1 hn1
    have hnw := (areas hpre).nnw
    have hwf1 : (frameEnv m0 st1.data 192 [(off (reg m0 .rsi) (40 * i), 40),
        (off (reg m0 .rsi) (40 * (i + 1)), 40)] (fun _ ↦ 0) 0).WF :=
      frame_wf ⟨Mapped.keeps (frame_mapped hst (by decide)) hm1'.frame.kept,
          frame_noWrap hst (by decide)⟩
        (fun x hx ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hok1
          · exact hok2)
        (pairwise3 hap1 hap2 (by
          unfold NativeRustcVm.Apart
          rw [toNat_off (by omega), toNat_off (by omega)]
          omega))
    have hn := nodeAt_d hpre hs1 hi
    have hn' := nodeAt_d hpre hs1 hn1
    have hm3 : Match (frameEnv m0 st1.data 192 [(off (reg m0 .rsi) (40 * i), 40),
        (off (reg m0 .rsi) (40 * (i + 1)), 40)] (fun _ ↦ 0) 0) cmpS st1.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
        ⟨hm1'.frame.rsp_eval, known_ptr rfl hrbx1, trivial⟩ trivial trivial
        ⟨by
          simp only [sibAddr, five, Sym.eval, Env.ofMachine_regs]
          rw [show st1.data.regs.get64 .rsi = _ from hrsi1,
            show st1.data.regs.get64 .rbp = _ from hrbp1, addr40,
            Env.base_ofMachine _ _ _ _ rfl]
          exact (BitVec.add_zero _).symm, trivial⟩
    refine exec_at (infix_of b3_in_code (by simp [b3]) hp) exit_b3 hwf1 nofun
      (hpc1.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b2_next))
      hm3 fun st3 hm3' hpc3 => ?_
    obtain ⟨hmid3, hmem3, hrbx3, hkeep3⟩ := ok_b3
    have hk1 : (frameEnv m0 st1.data 192 [(off (reg m0 .rsi) (40 * i), 40),
        (off (reg m0 .rsi) (40 * (i + 1)), 40)] (fun _ ↦ 0) 0).load 1 0 8 = ns[i].key.toBitVec :=
      key_bv hn rfl rfl
    have hk2 : (frameEnv m0 st1.data 192 [(off (reg m0 .rsi) (40 * i), 40),
        (off (reg m0 .rsi) (40 * (i + 1)), 40)] (fun _ ↦ 0) 0).load 2 0 8 =
        ns[i + 1].key.toBitVec :=
      key_bv hn' rfl rfl
    have hc3 : c3.eval (frameEnv m0 st1.data 192 [(off (reg m0 .rsi) (40 * i), 40),
        (off (reg m0 .rsi) (40 * (i + 1)), 40)] (fun _ ↦ 0) 0) =
        !decide (ns[i + 1].key ^^^ ns[i].key = 1) := by
      simp only [c3, SBool.eval, CmpOp.apply, Sym.eval, low_W64, hk1, hk2]
      rw [xor_beq_one]
    simp only [PcOk, hc3] at hpc3
    have hdrop' : ns.drop (i + 1) = ns[i + 1] :: ns.drop (i + 2) := List.drop_eq_getElem_cons hn1
    by_cases hx : ns[i + 1].key ^^^ ns[i].key = 1
    · simp only [hx, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc3
      -- `b4`: the sibling copied.
      refine exec_at (infix_of b4_in_code (by simp [b4]) hp) exit_b4 hwf1 nofun
        (hpc3.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b3_next))
        hm3' fun st4 hm4 hpc4 => ?_
      obtain ⟨hmid4, hW4, hws4, hrbx4, hrdi4, hr12_4, hr15_4, hkeep4⟩ := ok_b4
      have hm4' : Mem0 m0 a ps s' 8 st4.data :=
        Mem0.block hpre hm1' hwf1 hm4 hmid4
          (fun w hw ↦ ⟨(hws4 w hw).1, Or.inl (hws4 w hw).2.2⟩)
          (hm4.regs .r13 _ (hkeep4 .r13 (by simp))) (hm4.regs .r14 _ (hkeep4 .r14 (by simp)))
      have hsib : NativeRustcVm.WordsAt st4.data.dmem (off (fb m0) 16) ns[i + 1].digest.toList :=
        wordsAt_written hm4 (r := 0) rfl (by omega) hW4 fun j hj ↦ digest_bv hn' rfl rfl j hj
      have hc4 : c4.eval (frameEnv m0 st1.data 192 [(off (reg m0 .rsi) (40 * i), 40),
          (off (reg m0 .rsi) (40 * (i + 1)), 40)] (fun _ ↦ 0) 0) = decide (ns[i].key % 2 = 0) := by
        simp only [c4, SBool.eval, CmpOp.apply, Sym.eval, hk1]
        exact and1_beq_zero _
      have R : Ready m0 a s ns i (i + 2) ps ns[i + 1].digest s' st4.data := by
        refine ⟨hm4', hi, (hm4.regs .rdi _ hrdi4).trans (eval_ptr0 72),
          (hm4.regs .rbx _ hrbx4).trans ((ptr8 (Env.base_ofMachine _ _ _ _ rfl)).trans
            (off_off _ _ _)),
          (hm4.regs .r12 _ hr12_4).trans hk1, ?_, hsib, by omega, by omega, h.le, ?_⟩
        · rw [show reg st4.data .r15 = _ from hm4.regs .r15 _ hr15_4]
          simp only [Sym.eval, Env.ofMachine_regs, add64]
          rw [show st1.data.regs.get64 .r15 = BitVec.ofNat 64 i from
            (hm1.regs .r15 _ (hkeep .r15 (by simp))).trans e15, ofNat_add, Nat.add_comm]
        · rw [h.run, hdrop, hdrop', run_pair _ _ _ ((xor_eq_one_iff _ _).mp hx), prefixed_cons]
      refine .done _ (Or.inr ⟨i + 2, ps, _, s', R, ?_⟩)
      simp only [PcOk, hc4] at hpc4
      by_cases he : ns[i].key % 2 = 0
      · simp only [he, decide_true, ↓reduceIte] at hpc4 ⊢
        exact hpc4.trans (hp.label label_11_at)
      · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc4 ⊢
        exact hpc4.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b4_next)
    · simp only [hx, decide_false, Bool.not_false, ↓reduceIte] at hpc3
      have hm3m : Mem0 m0 a ps s' 8 st3.data :=
        Mem0.block hpre hm1' hwf1 hm3' hmid3 (fun w hw ↦ by rw [hmem3] at hw; cases hw)
          (hm3'.regs .r13 _ (hkeep3 .r13 (by simp))) (hm3'.regs .r14 _ (hkeep3 .r14 (by simp)))
      refine back_spec hp hbd hpre (hpc3.trans (hp.label label_5_at))
        ⟨hm3m, hi, (hm3'.regs .rbx _ hrbx3).trans (eval_ptr rfl),
          (hm3'.regs .rbp _ (hkeep3 .rbp (by simp))).trans hrbp1, h.le, h.run, ?_⟩
      intro other rest hd
      rw [hdrop'] at hd
      obtain ⟨rfl, -⟩ := List.cons.inj hd
      exact fun he ↦ hx ((xor_eq_one_iff _ _).mpr he)
  · simp only [hn1, decide_false, Bool.not_false, ↓reduceIte] at hpc1
    refine back_spec hp hbd hpre (hpc1.trans (hp.label label_5_at))
      ⟨hm1', hi, hrbx1, hrbp1, h.le, h.run, ?_⟩
    intro other rest hd
    rw [List.drop_eq_nil_of_le (by omega)] at hd
    cases hd

end

end NativeRustcVmX64.Sumcheck.ClimbLevel
