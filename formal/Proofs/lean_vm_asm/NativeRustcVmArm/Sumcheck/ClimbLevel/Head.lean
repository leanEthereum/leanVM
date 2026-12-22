module

public import NativeRustcVmArm.Sumcheck.ClimbLevel.Calls
public import NativeRustcVmArm.Sumcheck.ClimbLevel.Arith

/-!
# A node of `climb_level`, up to `hash_pair` (AArch64)

`Inv`: the loop head `b5` at node `i`, the parents `ps` of the nodes before written and the rest
of the run `climbLevel` of the nodes from `i` (`prefixed ps`). `Back`: at `b9`, node `i`'s sibling
not the next node. `Ready`: at `b2` (even key) or `b12` (odd), the sibling at `8` of the frame,
X28 node `i`, X20 the next node's index `j`, the run now `prefixed` by node `i`'s parent.

`back_spec`: `b9` calls `back_digest`; `b10` rejects on `None` (`b14`, `b17`: `0`, `fail_end`),
else `b11` copies the digest. `head_spec`: `b5` tests for a next node, `b6` whether it is the
sibling, `b7` copies it (`b8` on to `b12` for an odd key); otherwise `back_spec`.
-/

namespace NativeRustcVmArm.Sumcheck.ClimbLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateClimbLevel
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Transcript.ClimbLevel

@[expose] public section

/-- **The loop head** at node `i`. -/
structure Inv (m0 : MachineData) (a : NativeRustcVm.Region) (s : TState) (ns : List NodeW)
    (i : Nat) (ps : List NodeW) (s' : TState) (d : MachineData) : Prop where
  mem : Mem0 m0 a ps s' d
  x20 : d.regs.X20.toBitVec = BitVec.ofNat 64 i
  lt : i < ns.length
  le : ps.length ≤ i
  run : (climbLevel ns).run s = prefixed ps ((climbLevel (ns.drop i)).run s')

/-- At `b9`: node `i`'s sibling not the next node. -/
structure Back (m0 : MachineData) (a : NativeRustcVm.Region) (s : TState) (ns : List NodeW)
    (i : Nat) (ps : List NodeW) (s' : TState) (d : MachineData) : Prop where
  mem : Mem0 m0 a ps s' d
  hi : i < ns.length
  x28 : d.regs.X28.toBitVec = off m0.regs.X1.toBitVec (40 * i)
  x27 : d.regs.X27.toBitVec = BitVec.ofNat 64 (i + 1)
  le : ps.length ≤ i
  run : (climbLevel ns).run s = prefixed ps ((climbLevel (ns.drop i)).run s')
  nosib : ∀ other rest, ns.drop (i + 1) = other :: rest → other.key ≠ (ns[i]'hi).key ^^^ 1

/-- At `b2` or `b12`: node `i`'s sibling `sib` at `8`, the next node `j`. -/
structure Ready (m0 : MachineData) (a : NativeRustcVm.Region) (s : TState) (ns : List NodeW)
    (i j : Nat) (ps : List NodeW) (sib : LeanVM.Protocol.Digest256) (s' : TState)
    (d : MachineData) : Prop where
  mem : Mem0 m0 a ps s' d
  hi : i < ns.length
  x0 : d.regs.X0.toBitVec = off (fb m0) 80
  x28 : d.regs.X28.toBitVec = off m0.regs.X1.toBitVec (40 * i)
  x29 : d.regs.X29 = (ns[i]'hi).key
  x20 : d.regs.X20.toBitVec = BitVec.ofNat 64 j
  wsib : NativeRustcVm.WordsAt d.dmem (off (fb m0) 8) sib.toList
  ij : i < j
  jn : j ≤ ns.length
  le : ps.length ≤ i
  run : (climbLevel ns).run s =
    prefixed (ps ++ [(ns[i]'hi).parent sib]) ((climbLevel (ns.drop j)).run s')

/-- `Ready` at its block: `b2` for an even key, `b12` for an odd one. -/
def ReadyAt [Host] (k : Nat) (m0 : MachineData) (a : NativeRustcVm.Region) (s : TState)
    (ns : List NodeW) (i : Nat) (st : MachineState) : Prop :=
  ∃ j ps sib s', ∃ R : Ready m0 a s ns i j ps sib s' st.data,
    st.pc = Host.addrOf (k + if (ns[i]'R.hi).key % 2 = 0 then b2Offset else b12Offset)

end

public section

variable {m0 : MachineData} {a : NativeRustcVm.Region} {s : TState} {ns : List NodeW}

/-- Node `i`, in place. -/
theorem nodeAt_d [Labels] (hpre : ClimbLevelPre a s ns m0) {d : MachineData}
    (hs : NativeRustcVm.SameOutside m0.dmem d.dmem (Out m0)) {i : Nat} (hi : i < ns.length) :
    NodeAt d.dmem (off m0.regs.X1.toBitVec (40 * i)) ns[i] := by
  have g := geo hpre.1
  have A := areas hpre
  refine nodeAt_keep (hpre.2.2.2.2.2.2.1 i hi) hs fun j hj ↦ ?_
  rw [show off m0.regs.X1.toBitVec (40 * i) + BitVec.ofNat 64 j =
    m0.regs.X1.toBitVec + BitVec.ofNat 64 (40 * i + j) from off_add _ _ _]
  exact A.not_out g (by omega)

/-- Node `i`'s 40 bytes: mapped, not wrapping, apart from the frame. -/
theorem node_region [Labels] (hpre : ClimbLevelPre a s ns m0) {d : MachineData}
    (hs : NativeRustcVm.SameOutside m0.dmem d.dmem (Out m0)) {i : Nat} (hi : i < ns.length) :
    (Mapped d.dmem (off m0.regs.X1.toBitVec (40 * i)) 40 ∧
      NoWrap (off m0.regs.X1.toBitVec (40 * i)) 40) ∧
      Apart (fb m0) 208 (off m0.regs.X1.toBitVec (40 * i)) 40 := by
  have g := geo hpre.1
  have A := areas hpre
  have hn := nodeAt_d hpre hs hi
  rw [nodeAt_iff] at hn
  have hnw := A.nnw
  have ho : (off m0.regs.X1.toBitVec (40 * i)).toNat = m0.regs.X1.toBitVec.toNat + 40 * i :=
    toNat_off (by omega)
  have hmap : Mapped d.dmem (off m0.regs.X1.toBitVec (40 * i)) 40 := by
    have := hn.mapped
    simp only [List.length_cons, Vector.length_toList] at this
    exact this
  refine ⟨⟨hmap, by unfold NoWrap; omega⟩, ?_⟩
  have := A.nS
  unfold NativeRustcVm.Apart at this
  unfold Apart
  rw [g.fbN, ho]
  rw [g.stk, N_eq] at this
  omega

theorem key_bv [Labels] {env : Env} {d : Mem 64} {b : BitVec 64} {n : NodeW} (hn : NodeAt d b n)
    {r : Nat} (hb : env.base r = b) (hm : env.mem0 = d) : env.load r 0 8 = n.key.toBitVec :=
  load_of_wordAt (by rw [hb, hm, show b + BitVec.ofNat 64 0 = b from BitVec.add_zero b]; exact hn.1)

theorem digest_bv [Labels] {env : Env} {d : Mem 64} {b : BitVec 64} {n : NodeW} (hn : NodeAt d b n)
    {r : Nat} (hb : env.base r = b) (hm : env.mem0 = d) (k : Nat) (hk : k < 4) :
    (Sym.load r (8 + 8 * k) 8).eval env = (n.digest.toList[k]'(by simpa using hk)).toBitVec := by
  have := wordsAt_iff.mp hn.2 k (by simpa using hk)
  rw [off_off] at this
  exact load_of_wordAt (by rw [hb, hm]; exact this)

/-- Four words written by a block. -/
theorem wordsAt_written [Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {r o : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hle : o + 32 ≤ sz) {v : Nat → Sym} (hw : WordsW r o v S) {D : LeanVM.Protocol.Digest256}
    (hv : ∀ i (hi : i < 4), (v i).eval env = (D.toList[i]'(by simpa using hi)).toBitVec) :
    NativeRustcVm.WordsAt d.dmem (off b o) D.toList := by
  rw [wordsAt_iff]
  intro i hi
  have hi4 : i < 4 := by simpa using hi
  have := wordAt_write hm (o := o + 8 * i) hb (by omega) (hw i hi4)
  rw [hv i hi4] at this
  rwa [off_off]

/-- The loop's registers kept by a block from its atoms. -/
theorem keepRegs [Labels] {env : Env} {S S' : SState} {d d' : MachineData} (hm0 : Match env S d)
    (hm : Match env S' d') {rs : List XReg} (hS : Keeps S rs) (hS' : Keeps S' rs) :
    ∀ r ∈ rs, d'.regs.getXReg r = d.regs.getXReg r :=
  fun r hr ↦ Match.reg_eq hm0 hm (hS r hr) (hS' r hr)

variable [Host] {k : Nat}

/-- **A rejection** from `b14`: `0`. -/
theorem fail_end (hp : Placed code k) (hpre : ClimbLevelPre a s ns m0) {st : MachineState}
    (hf : Frame m0 208 slots st.data)
    (hs : NativeRustcVm.SameOutside m0.dmem st.data.dmem (Out m0))
    (hnone : (climbLevel ns).run s = none) (hpc : st.pc = Host.addrOf (k + b14Offset)) :
    Eventually (step1 Host.exe) (Fin a s ns m0) st := by
  refine exec_at (infix_of b14_in_code (by simp [b14]) hp) run_b14 (wf0 hpre.1 hf) hpc
    (match_frS hpre.1 hf) fun st1 hm1 hpc1 => ?_
  simp only [PcOk] at hpc1
  refine Eventually.mono (finish hp hpre.1 hf run_b17f end_f
    (hpc1.trans (hp.label (j := b17Offset) label_13_at)) hm1)
    fun st' ⟨hpc', hx0', _, hd', hsv'⟩ ↦ ⟨hpc', ?_, ?_, ?_, ?_, hsv'⟩
  · rw [hnone]; exact UInt64.toBitVec_inj.mp hx0'
  · intro ps s' h; rw [hnone] at h; cases h
  · intro x s' h; rw [hnone] at h; cases h
  · intro q hq; rw [hd']; exact hs q hq


omit [Host] in
/-- The loop's registers are callee-saved. -/
theorem sub_cs : ∀ r ∈ [XReg.X19, .X21, .X22, .X23, .X24, .X25, .X26], r ∈ cs := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cs]

omit [Host] in
/-- The callee-saved registers of `frS` are their atoms. -/
theorem keeps_frS : Keeps frS cs := by native_decide

omit [Host] in
/-- `ptr 0 o` in a frame environment. -/
theorem ptr0 [Labels] {d : MachineData} {rest : List (BitVec 64 × Nat)} {o : Int} {n : Nat}
    (h : o = n) : (Sym.ptr 0 o).eval (frameEnv m0 d 208 rest) = off (fb m0) n := by
  rw [Sym.eval, show (frameEnv m0 d 208 rest).base 0 = frameBase m0 208 from rfl, h,
    BitVec.ofInt_natCast]

omit [Host] in
/-- `ptr 1 o` in a frame environment with one more region. -/
theorem ptr1 [Labels] {d : MachineData} {rest : List (BitVec 64 × Nat)} {x : BitVec 64}
    {sz : Nat} {o : Int} {n : Nat} (h : o = n) :
    (Sym.ptr 1 o).eval (frameEnv m0 d 208 ((x, sz) :: rest)) = off x n := by
  rw [Sym.eval, show (frameEnv m0 d 208 ((x, sz) :: rest)).base 1 = x from rfl, h,
    BitVec.ofInt_natCast]

omit [Host] in
/-- Bit `0` of a tag word's low half. -/
theorem tag_bit (w : UInt64) (hw : w = 0 ∨ w = 1) :
    (Sym.low .W32 (BitVec.ofNat 64 w.toNat)).getLsbD 0 = decide (w = 1) := by
  rcases hw with rfl | rfl <;> native_decide

/-- **`back_digest`'s sibling**: from `b9`, a rejection or `Ready` at the next node. -/
theorem back_spec (hp : Placed code k)
    (hbd : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateBackDigest.entryLabel)
      (BackDigestPre a s) (BackDigestPost a s))
    (hpre : ClimbLevelPre a s ns m0) {i : Nat} {ps : List NodeW} {s' : TState}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b9Offset))
    (B : Back m0 a s ns i ps s' st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ Fin a s ns m0 st' ∨ ReadyAt k m0 a s ns i st') st := by
  have hst := hpre.1
  have hf := B.mem.frame
  have hi := B.hi
  have hwf := wf0 hst hf
  have hm0 := match_frS hst hf
  refine exec_at (infix_of b9_in_code (by simp [b9]) hp) run_b9 hwf hpc hm0 fun st1 hm1 hpc1 => ?_
  obtain ⟨hmid, hmem, hx0, hx1, hkeep⟩ := after_eq run_b9 ▸ ok_b9
  have hk1 := keepRegs hm0 hm1 keeps_frS hkeep
  have hM1 : Mem0 m0 a ps s' st1.data :=
    Mem0.block hpre B.mem hwf hm1 hmid (fun w hw ↦ by rw [hmem] at hw; cases hw)
      (fun r hr ↦ hk1 r (sub_cs r hr))
  refine call_back hbd hpre hpc1 hM1 ((hm1.regs .X0 _ hx0).trans (ptr0 (o := 40) (n := 40) rfl))
    ((hm1.regs .X1 _ hx1).trans (by
      show st.data.regs.X23.toBitVec = _; rw [B.mem.x23]))
    fun st2 hpc2 hf2 hopt hmemS hsame hsv => ?_
  have hx28 : st2.data.regs.X28.toBitVec = off m0.regs.X1.toBitVec (40 * i) := by
    rw [show st2.data.regs.X28 = st.data.regs.X28 from
      (hsv.1 .X28 rfl).trans (hk1 .X28 (by simp [cs]))]; exact B.x28
  have hx27 : st2.data.regs.X27.toBitVec = BitVec.ofNat 64 (i + 1) := by
    rw [show st2.data.regs.X27 = st.data.regs.X27 from
      (hsv.1 .X27 rfl).trans (hk1 .X27 (by simp [cs]))]; exact B.x27
  have hwf2 := wf0 hst hf2
  have hm2 := match_frS hst hf2
  refine exec_at (infix_of b10_in_code (by simp [b10]) hp) run_b10 hwf2
    (hpc2.trans (by rw [Nat.add_assoc, b9_next])) hm2 fun st3 hm3 hpc3 => ?_
  obtain ⟨hmid3, hmem3, hkeep3⟩ := after_eq run_b10 ▸ ok_b10
  have hk3 := keepRegs hm2 hm3 keeps_frS hkeep3
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 hmem3
  have hf3 : Frame m0 208 slots st3.data := Frame.of_block hf2 hwf2 hm3 hmid3 slots_le
  simp only [PcOk] at hpc3
  have hdrop : ns.drop i = ns[i] :: ns.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hrun := B.run
  rw [hdrop, run_back _ _ B.nosib] at hrun
  cases hr : backDigest.run s' with
  | none =>
    rw [hr] at hopt
    have ht : (frameEnv m0 st2.data 208 []).load 0 40 4 = BitVec.ofNat 64 (0 : UInt64).toNat :=
      load4_of_tag (Or.inl rfl) hopt
    simp only [SBool.eval, Sym.eval, ht, tag_bit 0 (Or.inl rfl)] at hpc3
    simp (config := { decide := true }) only [↓reduceIte] at hpc3
    refine Eventually.mono (fail_end hp hpre hf3 (by rw [hd3]; exact hsame) ?_
      (hpc3.trans (hp.label (j := b14Offset) label_10_at))) fun _ h ↦ Or.inl h
    rw [hrun, hr]; rfl
  | some p =>
    obtain ⟨x, s''⟩ := p
    rw [hr] at hopt
    obtain ⟨htag, hdig⟩ := hopt
    have ht : (frameEnv m0 st2.data 208 []).load 0 40 4 = BitVec.ofNat 64 (1 : UInt64).toNat :=
      load4_of_tag (Or.inr rfl) htag
    simp only [SBool.eval, Sym.eval, ht, tag_bit 1 (Or.inr rfl)] at hpc3
    simp (config := { decide := true }) only [↓reduceIte] at hpc3
    have hM3 : Mem0 m0 a ps s'' st3.data :=
      Mem0.block hpre (hmemS x s'' hr) hwf2 hm3 hmid3 (fun w hw ↦ by rw [hmem3] at hw; cases hw)
        (fun r hr ↦ hk3 r (sub_cs r hr))
    have hn := nodeAt_d hpre hM3.same hi
    obtain ⟨hok, hap⟩ := node_region hpre hM3.same hi
    have hwf4 : (frameEnv m0 st3.data 208 [(off m0.regs.X1.toBitVec (40 * i), 40)]).WF :=
      Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 208) hst (by native_decide)) hf3.kept, (geo hst).fnw⟩,
        hok, trivial⟩ (List.pairwise_pair.mpr hap)
    have hm4 : Match (frameEnv m0 st3.data 208 [(off m0.regs.X1.toBitVec (40 * i), 40)]) sibS
        st3.data :=
      match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), rfl, nofun, trivial⟩
        (by rw [hf3.sp]; exact (eval_ptr rfl).symm)
        ⟨(by
          show (st3.data.regs.getXReg .X28).toBitVec =
            (Sym.ptr 1 0).eval (frameEnv m0 st3.data 208 [(off m0.regs.X1.toBitVec (40 * i), 40)])
          rw [ptr1 (o := 0) (n := 0) rfl, off_zero, show st3.data.regs.getXReg .X28 = st2.data.regs.X28 from
            hk3 .X28 (by simp [cs])]; exact hx28),
          (by
            show (st3.data.regs.getXReg .X24).toBitVec =
              (Sym.ptr 0 40).eval (frameEnv m0 st3.data 208 [(off m0.regs.X1.toBitVec (40 * i), 40)])
            rw [ptr0 (o := 40) (n := 40) rfl]; exact hM3.x24), trivial⟩ trivial trivial trivial
    refine exec_at (infix_of b11_in_code (by simp [b11]) hp) run_b11 hwf4
      (hpc3.trans (by rw [Nat.add_assoc, b10_next])) hm4 fun st4 hm4' hpc4 => ?_
    obtain ⟨hmid4, hW4, hws4, hx20_4, hx0_4, hx29_4, hx28_4, hx24_4, hkeep4⟩ :=
      after_eq run_b11 ▸ ok_b11
    have hk4 := keepRegs hm4 hm4' (S := sibS) (by native_decide) hkeep4
    have hM4 : Mem0 m0 a ps s'' st4.data :=
      Mem0.block hpre hM3 hwf4 hm4' hmid4
        (fun w hw ↦ ⟨(hws4 w hw).1, by have := (hws4 w hw).2.2; omega⟩)
        (fun r hr ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hk4 .X19 (by simp)
          · exact hk4 .X21 (by simp)
          · exact hk4 .X22 (by simp)
          · exact hk4 .X23 (by simp)
          · exact Match.reg_eq hm4 hm4' (by native_decide) hx24_4
          · exact hk4 .X25 (by simp)
          · exact hk4 .X26 (by simp))
    have hsib : NativeRustcVm.WordsAt st4.data.dmem (off (fb m0) 8) x.toList :=
      wordsAt_written hm4' (r := 0) rfl (by omega) hW4 fun j hj ↦ by
        have := wordsAt_iff.mp hdig j (by simpa using hj)
        rw [off_off, off_off, show 40 + (8 + 8 * j) = 48 + 8 * j by omega] at this
        exact load_ofMachine (o := 48 + 8 * j) rfl (by rw [hd3]; exact this)
    have hkey : (Sym.load 1 0 8).eval (frameEnv m0 st3.data 208
        [(off m0.regs.X1.toBitVec (40 * i), 40)]) = ns[i].key.toBitVec :=
      key_bv hn rfl rfl
    have R : Ready m0 a s ns i (i + 1) ps x s'' st4.data := by
      refine ⟨hM4, hi, (hm4'.regs .X0 _ hx0_4).trans (ptr0 (o := 80) (n := 80) rfl),
        (hm4'.regs .X28 _ hx28_4).trans ((ptr1 (o := 0) (n := 0) rfl).trans (off_zero _)),
        UInt64.toBitVec_inj.mp ((hm4'.regs .X29 _ hx29_4).trans hkey),
        (hm4'.regs .X20 _ hx20_4).trans (by
          show st3.data.regs.X27.toBitVec = _
          rw [show st3.data.regs.X27 = st2.data.regs.X27 from hk3 .X27 (by simp [cs])]
          exact hx27), hsib, by omega, by omega, B.le, ?_⟩
      rw [hrun, hr]
      show prefixed ps (Option.map _ ((climbLevel (ns.drop (i + 1))).run s'')) = _
      rw [prefixed_cons]
    refine .done _ (Or.inr ⟨i + 1, ps, x, s'', R, ?_⟩)
    simp only [PcOk, SBool.eval, Sym.eval] at hpc4
    simp only [show (frameEnv m0 st3.data 208 [(off m0.regs.X1.toBitVec (40 * i), 40)]).load 1 0 8 =
      ns[i].key.toBitVec from hkey, getLsbD_low_zero] at hpc4
    by_cases he : ns[i].key % 2 = 0
    · simp only [he, ne_eq, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte]
        at hpc4 ⊢
      exact hpc4.trans (hp.label (j := b2Offset) label_2_at)
    · simp only [he, ne_eq, not_false_eq_true, decide_true, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at hpc4 ⊢
      exact hpc4.trans (by rw [Nat.add_assoc, b11_next])


/-- **A node, up to `hash_pair`**: from the loop head, a rejection or `Ready`. -/
theorem head_spec (hp : Placed code k)
    (hbd : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateBackDigest.entryLabel)
      (BackDigestPre a s) (BackDigestPost a s))
    (hpre : ClimbLevelPre a s ns m0) {i : Nat} {ps : List NodeW} {s' : TState}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b5Offset))
    (h : Inv m0 a s ns i ps s' st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ Fin a s ns m0 st' ∨ ReadyAt k m0 a s ns i st') st := by
  have hst := hpre.1
  have hlen : ns.length = m0.regs.X2.toNat := hpre.2.2.2.2.1
  have hcap : ns.length ≤ queryCap := hpre.2.2.2.2.2.1
  unfold queryCap at hcap
  have hi := h.lt
  have hf := h.mem.frame
  have hwf := wf0 hst hf
  have hm0 := match_frS hst hf
  refine exec_at (infix_of b5_in_code (by simp [b5]) hp) run_b5 hwf hpc hm0 fun st1 hm1 hpc1 => ?_
  obtain ⟨hmid, hmem, hx28, hx27, hkeep⟩ := after_eq run_b5 ▸ ok_b5
  have hk1 : ∀ r ∈ [XReg.X19, .X20, .X25, .X21, .X22, .X23, .X24, .X26],
      st1.data.regs.getXReg r = st.data.regs.getXReg r :=
    fun r hr ↦ Match.reg_eq hm0 hm1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide) (hkeep r hr)
  have hM1 : Mem0 m0 a ps s' st1.data :=
    Mem0.block hpre h.mem hwf hm1 hmid (fun w hw ↦ by rw [hmem] at hw; cases hw)
      (fun r hr ↦ hk1 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
  have e20 : (st.data.regs.getXReg .X20).toBitVec = BitVec.ofNat 64 i := h.x20
  have e26 : (st.data.regs.getXReg .X26).toBitVec = BitVec.ofNat 64 40 := by
    show st.data.regs.X26.toBitVec = _; rw [h.mem.x26]; rfl
  have e22 : (st.data.regs.getXReg .X22).toBitVec = m0.regs.X1.toBitVec := by
    show st.data.regs.X22.toBitVec = _; rw [h.mem.x22]
  have e21 : (st.data.regs.getXReg .X21).toBitVec = m0.regs.X2.toBitVec := by
    show st.data.regs.X21.toBitVec = _; rw [h.mem.x21]
  have hX28 : st1.data.regs.X28.toBitVec = off m0.regs.X1.toBitVec (40 * i) := by
    show (st1.data.regs.getXReg .X28).toBitVec = _
    rw [hm1.regs .X28 _ hx28]
    simp only [nodeAddr, Sym.eval, Env.ofMachine_regs, e20, e26, e22]
    exact addr40 _ _
  have hX27 : st1.data.regs.X27.toBitVec = BitVec.ofNat 64 (i + 1) := by
    show (st1.data.regs.getXReg .X27).toBitVec = _
    rw [hm1.regs .X27 _ hx27]
    simp only [Sym.eval, Env.ofMachine_regs, e20, add64]
    exact ofNat_add _ _
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, Env.ofMachine_regs, e20, e21, low_W64,
    add64, ofNat_add] at hpc1
  rw [ult_ofNat (by omega), UInt64.toNat_toBitVec, ← hlen] at hpc1
  have hdrop : ns.drop i = ns[i] :: ns.drop (i + 1) := List.drop_eq_getElem_cons hi
  by_cases hn1 : i + 1 < ns.length
  · simp only [hn1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1
    have hs1 := hM1.same
    obtain ⟨hok1, hap1⟩ := node_region hpre hs1 hi
    obtain ⟨hok2, hap2⟩ := node_region hpre hs1 hn1
    have hnw := (areas hpre).nnw
    have hwf1 : (frameEnv m0 st1.data 208 [(off m0.regs.X1.toBitVec (40 * i), 40),
        (off m0.regs.X1.toBitVec (40 * (i + 1)), 40)]).WF :=
      Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 208) hst (by native_decide)) hM1.frame.kept,
          (geo hst).fnw⟩, hok1, hok2, trivial⟩
        (pairwise3 hap1 hap2 (by
          unfold Apart
          rw [toNat_off (by omega), toNat_off (by omega)]
          omega))
    have hn := nodeAt_d hpre hs1 hi
    have hn' := nodeAt_d hpre hs1 hn1
    set env1 := frameEnv m0 st1.data 208 [(off m0.regs.X1.toBitVec (40 * i), 40),
        (off m0.regs.X1.toBitVec (40 * (i + 1)), 40)] with henv1
    have hm3 : Match env1 cmpS st1.data := by
      refine match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), rfl, nofun,
        rfl, nofun, trivial⟩ (by rw [hM1.frame.sp]; exact (eval_ptr rfl).symm)
        ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
      · show (st1.data.regs.getXReg .X28).toBitVec = (Sym.ptr 1 0).eval env1
        rw [ptr1 (o := 0) (n := 0) rfl, off_zero]; exact hX28
      · show sibAddr.eval env1 = env1.base 2 + BitVec.ofInt 64 0
        simp only [sibAddr, Sym.eval]
        rw [show env1.regs .X27 = BitVec.ofNat 64 (i + 1) from hX27,
          show env1.regs .X26 = BitVec.ofNat 64 40 by
            show (st1.data.regs.getXReg .X26).toBitVec = _
            rw [hk1 .X26 (by simp)]; exact e26,
          show env1.regs .X22 = m0.regs.X1.toBitVec by
            show (st1.data.regs.getXReg .X22).toBitVec = _
            rw [hk1 .X22 (by simp)]; exact e22, addr40]
        exact (BitVec.add_zero _).symm
    refine exec_at (infix_of b6_in_code (by simp [b6]) hp) run_b6 hwf1
      (hpc1.trans (by rw [Nat.add_assoc, b5_next])) hm3 fun st3 hm3' hpc3 => ?_
    obtain ⟨hmid3, hmem3, hx29_3, hx28_3, hkeep3⟩ := after_eq run_b6 ▸ ok_b6
    have hk1v : env1.load 1 0 8 = ns[i].key.toBitVec := key_bv hn rfl rfl
    have hk2v : env1.load 2 0 8 = ns[i + 1].key.toBitVec := key_bv hn' rfl rfl
    simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64] at hpc3
    rw [hk1v, hk2v, eor_beq_one] at hpc3
    have hdrop' : ns.drop (i + 1) = ns[i + 1] :: ns.drop (i + 2) := List.drop_eq_getElem_cons hn1
    have hk3 : ∀ r ∈ [XReg.X19, .X21, .X22, .X23, .X24, .X25, .X26],
        st3.data.regs.getXReg r = st1.data.regs.getXReg r := fun r hr ↦
      Match.reg_eq hm3 hm3' (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide)
        (hkeep3 r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [inv]))
    have hM3 : Mem0 m0 a ps s' st3.data :=
      Mem0.block hpre hM1 hwf1 hm3' hmid3 (fun w hw ↦ by rw [hmem3] at hw; cases hw) hk3
    by_cases hx : ns[i + 1].key ^^^ ns[i].key = 1
    · simp only [hx, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc3
      refine exec_at (infix_of b7_in_code (by simp [b7]) hp) run_b7 hwf1
        (hpc3.trans (by rw [Nat.add_assoc, b6_next])) hm3' fun st4 hm4 hpc4 => ?_
      obtain ⟨hmid4, hW4, hws4, hx20_4, hx0_4, hx29_4, hx28_4, hkeep4⟩ := after_eq run_b7 ▸ ok_b7
      have hM4 : Mem0 m0 a ps s' st4.data :=
        Mem0.block hpre hM1 hwf1 hm4 hmid4
          (fun w hw ↦ ⟨(hws4 w hw).1, by have := (hws4 w hw).2.2; omega⟩)
          (fun r hr ↦ Match.reg_eq hm3 hm4 (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide)
            (hkeep4 r (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [inv])))
      have hsib : NativeRustcVm.WordsAt st4.data.dmem (off (fb m0) 8) ns[i + 1].digest.toList :=
        wordsAt_written hm4 (r := 0) rfl (by omega) hW4 fun j hj ↦ digest_bv hn' rfl rfl j hj
      have hX20 : st4.data.regs.X20.toBitVec = BitVec.ofNat 64 (i + 2) := by
        show (st4.data.regs.getXReg .X20).toBitVec = _
        rw [hm4.regs .X20 _ hx20_4]
        simp only [Sym.eval, add64]
        rw [show env1.regs .X20 = BitVec.ofNat 64 i by
          show (st1.data.regs.getXReg .X20).toBitVec = _
          rw [hk1 .X20 (by simp)]; exact e20]
        exact ofNat_add _ _
      have hX0 : st4.data.regs.X0.toBitVec = off (fb m0) 80 :=
        (hm4.regs .X0 _ hx0_4).trans (ptr0 (o := 80) (n := 80) rfl)
      have hX28' : st4.data.regs.X28.toBitVec = off m0.regs.X1.toBitVec (40 * i) :=
        (hm4.regs .X28 _ hx28_4).trans ((ptr1 (o := 0) (n := 0) rfl).trans (off_zero _))
      have hX29 : st4.data.regs.X29 = ns[i].key :=
        UInt64.toBitVec_inj.mp ((hm4.regs .X29 _ hx29_4).trans hk1v)
      have hrunR : (climbLevel ns).run s =
          prefixed (ps ++ [ns[i].parent ns[i + 1].digest]) ((climbLevel (ns.drop (i + 2))).run s') := by
        rw [h.run, hdrop, hdrop', run_pair _ _ _ ((xor_eq_one_iff _ _).mp hx), prefixed_cons]
      simp only [PcOk, SBool.eval, Sym.eval] at hpc4
      simp only [show env1.load 1 0 8 = ns[i].key.toBitVec from hk1v, getLsbD_low_zero] at hpc4
      by_cases he : ns[i].key % 2 = 0
      · simp only [he, ne_eq, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte] at hpc4
        exact .done _ (Or.inr ⟨i + 2, ps, _, s', ⟨hM4, hi, hX0, hX28', hX29, hX20, hsib, by omega,
          by omega, h.le, hrunR⟩, by
            simp only [he, ↓reduceIte]; exact hpc4.trans (hp.label (j := b2Offset) label_2_at)⟩)
      · simp only [he, ne_eq, not_false_eq_true, decide_true, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] at hpc4
        -- `b8`: on to `b12`.
        have hwf5 := wf0 hst hM4.frame
        have hm5 := match_frS hst hM4.frame
        refine exec_at (infix_of b8_in_code (by simp [b8]) hp) run_b8 hwf5
          (hpc4.trans (by rw [Nat.add_assoc, b7_next])) hm5 fun st5 hm5' hpc5 => ?_
        obtain ⟨hmid5, hmem5, hkeep5⟩ := after_eq run_b8 ▸ ok_b8
        have hk5 : ∀ r ∈ [XReg.X0, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X28, .X29],
            st5.data.regs.getXReg r = st4.data.regs.getXReg r := fun r hr ↦
          Match.reg_eq hm5 hm5' (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide)
            (hkeep5 r hr)
        have hM5 : Mem0 m0 a ps s' st5.data :=
          Mem0.block hpre hM4 hwf5 hm5' hmid5 (fun w hw ↦ by rw [hmem5] at hw; cases hw)
            (fun r hr ↦ hk5 r (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
        have hd5 : st5.data.dmem = st4.data.dmem := hm5'.dmem_eq hwf5 hmem5
        simp only [PcOk] at hpc5
        exact .done _ (Or.inr ⟨i + 2, ps, _, s', ⟨hM5, hi,
          by rw [show st5.data.regs.X0 = st4.data.regs.X0 from hk5 .X0 (by simp)]; exact hX0,
          by rw [show st5.data.regs.X28 = st4.data.regs.X28 from hk5 .X28 (by simp)]; exact hX28',
          (hk5 .X29 (by simp)).trans hX29,
          by rw [show st5.data.regs.X20 = st4.data.regs.X20 from hk5 .X20 (by simp)]; exact hX20,
          by rw [hd5]; exact hsib, by omega, by omega, h.le, hrunR⟩, by
            simp only [he, ↓reduceIte]; exact hpc5.trans (hp.label (j := b12Offset) label_9_at)⟩)
    · simp only [hx, decide_false, Bool.not_false, ↓reduceIte] at hpc3
      refine back_spec hp hbd hpre (hpc3.trans (hp.label (j := b9Offset) label_7_at))
        ⟨hM3, hi, ?_, ?_, h.le, h.run, ?_⟩
      · rw [show st3.data.regs.X28.toBitVec = _ from hm3'.regs .X28 _ hx28_3]
        exact (ptr1 (o := 0) (n := 0) rfl).trans (off_zero _)
      · rw [show st3.data.regs.X27 = st1.data.regs.X27 from Match.reg_eq hm3 hm3' (by native_decide)
          (hkeep3 .X27 (by simp))]
        exact hX27
      · intro other rest hd
        rw [hdrop'] at hd
        obtain ⟨rfl, -⟩ := List.cons.inj hd
        exact fun he ↦ hx ((xor_eq_one_iff _ _).mpr he)
  · simp only [hn1, decide_false, Bool.not_false, ↓reduceIte] at hpc1
    refine back_spec hp hbd hpre (hpc1.trans (hp.label (j := b9Offset) label_7_at))
      ⟨hM1, hi, hX28, hX27, h.le, h.run, ?_⟩
    intro other rest hd
    rw [List.drop_eq_nil_of_le (by omega)] at hd
    cases hd

end

end NativeRustcVmArm.Sumcheck.ClimbLevel
