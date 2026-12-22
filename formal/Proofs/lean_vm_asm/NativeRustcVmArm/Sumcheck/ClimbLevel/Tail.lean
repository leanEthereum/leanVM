module

public import NativeRustcVmArm.Sumcheck.ClimbLevel.Head

/-!
# A node of `climb_level`, from `hash_pair` (AArch64)

`tail_spec`: from `Ready`, `b2` or `b12` calls `hash_pair` (the sibling right or left of node `i`'s
digest: `NodeW.parent`); `b3` or `b13` compare the parents' count with `226` (below, as
`|ps| ≤ i < n ≤ 226`); `b4` (`write_spec`) writes the parent at X25 minus `8` and tests for a node
left: back to the head (`Inv` at the next node), or `b16`, `b17` return `1` and the count.
-/

namespace NativeRustcVmArm.Sumcheck.ClimbLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateClimbLevel
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Transcript.ClimbLevel

public section

variable {m0 : MachineData} {a : NativeRustcVm.Region} {s : TState} {ns : List NodeW}

theorem ubfm_half (x : UInt64) :
    UnOp.apply (.ubfm 1 63) .W64 x.toBitVec = (x >>> 1).toBitVec := by
  have := evalUBFM_half x
  simp only [UnOp.apply, low_W64, ext_W64]
  rw [← toBitVec_ofBitVec (evalUBFM _ 1 63), this]
  congr 1

variable [Host] {k : Nat}

/-- **After `hash_pair`**: from `b4` (the parent's digest at `80`), the parent written; the head
at the next node, or the end. -/
theorem write_spec (hp : Placed code k) (hpre : ClimbLevelPre a s ns m0) {i j : Nat}
    {ps : List NodeW} {sib : LeanVM.Protocol.Digest256} {s' : TState} {d : MachineData}
    (R : Ready m0 a s ns i j ps sib s' d) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b4Offset)) (hm : Mem0 m0 a ps s' st.data)
    (hdig : NativeRustcVm.WordsAt st.data.dmem (off (fb m0) 80)
      ((ns[i]'R.hi).parent sib).digest.toList)
    (h29 : st.data.regs.X29 = (ns[i]'R.hi).key)
    (h20 : st.data.regs.X20.toBitVec = BitVec.ofNat 64 j) :
    Eventually (step1 Host.exe) (fun st' ↦ Fin a s ns m0 st' ∨
      ∃ ps' s'', st'.pc = Host.addrOf (k + b5Offset) ∧ Inv m0 a s ns j ps' s'' st'.data) st := by
  have hst := hpre.1
  have g := geo hst
  have A := areas hpre
  have hlen : ns.length = m0.regs.X2.toNat := hpre.2.2.2.2.1
  have hcap : ns.length ≤ queryCap := hpre.2.2.2.2.2.1
  unfold queryCap at hcap
  have hpl : ps.length < 226 := by have := R.le; have := R.hi; omega
  have hf := hm.frame
  set x := off m0.regs.X3.toBitVec (40 * ps.length) with hx
  have hxn : x.toNat = m0.regs.X3.toBitVec.toNat + 40 * ps.length :=
    toNat_off (by have := A.xnw; omega)
  have hxok : Mapped st.data.dmem x 40 ∧ NoWrap x 40 := by
    refine ⟨Mapped.keeps (mapped_off hpre.2.2.2.2.2.2.2.2.2.2.1.1
      (by unfold nodeBytes queryCap; omega)) hf.kept, ?_⟩
    unfold NoWrap; have := A.xnw; omega
  have hxa : Apart (fb m0) 208 x 40 := by
    have := A.xS
    unfold NativeRustcVm.Apart at this
    unfold Apart
    rw [g.fbN, hxn]; rw [g.stk, N_eq] at this; omega
  have hwf : (frameEnv m0 st.data 208 [(x, 40)]).WF :=
    Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 208) hst (by native_decide)) hf.kept, g.fnw⟩, hxok,
      trivial⟩ (List.pairwise_pair.mpr hxa)
  set env := frameEnv m0 st.data 208 [(x, 40)] with henv
  have hm0 : Match env writeS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), rfl, nofun, trivial⟩
      (by rw [hf.sp]; exact (eval_ptr rfl).symm)
      ⟨by
        show st.data.regs.X25.toBitVec = (Sym.ptr 1 8).eval env
        rw [ptr1 (o := 8) (n := 8) rfl, hx, off_off]; exact hm.x25, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 hwf hpc hm0 fun st1 hm1 hpc1 => ?_
  obtain ⟨hmid, hWk, hWd, hws, hr19, hr25, hkeep⟩ := after_eq run_b4 ▸ ok_b4
  set p := (ns[i]'R.hi).parent sib with hpdef
  have hpkey : (Sym.un (.ubfm 1 63) .W64 (.reg .X29)).eval env = p.key.toBitVec := by
    simp only [Sym.eval]
    rw [show env.regs .X29 = (ns[i]'R.hi).key.toBitVec by
      show st.data.regs.X29.toBitVec = _; rw [h29], ubfm_half, hpdef]
    rfl
  have hk1 : NativeRustcVm.WordAt st1.data.dmem x p.key := by
    have := wordAt_write hm1 (r := 1) (o := 0) rfl (by omega) hWk
    rwa [off_zero, hpkey] at this
  have hd1 : NativeRustcVm.WordsAt st1.data.dmem (off x 8) p.digest.toList :=
    wordsAt_written hm1 (r := 1) rfl (by omega) hWd fun j hj ↦ by
      have := wordsAt_iff.mp hdig j (by simpa using hj)
      rw [off_off] at this
      exact load_ofMachine (o := 80 + 8 * j) rfl this
  have hs1 : NativeRustcVm.SameOutside st.data.dmem st1.data.dmem (NativeRustcVm.InRange x 40) :=
    sameOutside_region hwf hm1 (r := 1) rfl hws
  have hxIn : ∀ q, NativeRustcVm.InRange x 40 q →
      NativeRustcVm.InRange m0.regs.X3.toBitVec 9040 q := fun q hq ↦ by
    rw [inRange_iff' hxok.2, hxn] at hq
    rw [inRange_iff' A.xnw]
    omega
  have hxout : ∀ q, NativeRustcVm.InRange x 40 q → Out m0 q := fun q hq ↦ Or.inl (hxIn q hq)
  have hpsx : NativeRustcVm.Apart m0.regs.X3.toBitVec (40 * ps.length) x 40 := by
    unfold NativeRustcVm.Apart; rw [hxn]; omega
  have hk : ∀ r ∈ [XReg.X21, .X22, .X23, .X24, .X26, .X20],
      st1.data.regs.getXReg r = st.data.regs.getXReg r := fun r hr ↦
    Match.reg_eq hm0 hm1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide)
      (hkeep r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [inv]))
  have hm1' : Mem0 m0 a (ps ++ [p]) s' st1.data := by
    refine ⟨Frame.of_block hf hwf hm1 hmid slots_le, (hk .X21 (by simp)).trans hm.x21,
      (hk .X22 (by simp)).trans hm.x22, (hk .X23 (by simp)).trans hm.x23,
      by rw [show st1.data.regs.X24 = st.data.regs.X24 from hk .X24 (by simp)]; exact hm.x24,
      (hk .X26 (by simp)).trans hm.x26, by simp; unfold queryCap; omega, ?_,
      hm.ts.frame (hm1.kept hwf) (fun q hq ↦
        ⟨not_inRange_of_apart A.xT A.xnw A.tnw (hxIn q hq),
          not_inRange_of_apart A.xA A.xnw A.anw (hxIn q hq)⟩) hs1,
      fun q hq ↦ (hs1 q fun h' ↦ hq (hxout q h')).trans (hm.same q hq), ?_, ?_⟩
    · refine nodesAt_snoc (nodesAt_keep hm.out hs1 fun j hj hq ↦ ?_) ⟨?_, hd1⟩
      · exact not_inRange_of_apart hpsx (by unfold NativeRustcVm.NoWrap; have := A.xnw; omega)
          hxok.2 (NativeRustcVm.inRange_add hj (by omega)) hq
      · simpa [hx] using hk1
    · show (st1.data.regs.getXReg .X19).toBitVec = _
      rw [hm1.regs .X19 _ hr19]
      simp only [Sym.eval, add64]
      rw [show env.regs .X19 = BitVec.ofNat 64 ps.length from hm.x19, ofNat_add]; simp
    · show (st1.data.regs.getXReg .X25).toBitVec = _
      rw [hm1.regs .X25 _ hr25, ptr1 (o := 48) (n := 48) rfl, hx, off_off]
      simp; ring_nf
  have h20' : st1.data.regs.X20.toBitVec = BitVec.ofNat 64 j := by
    rw [show st1.data.regs.X20 = st.data.regs.X20 from hk .X20 (by simp)]; exact h20
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64] at hpc1
  rw [show env.regs .X20 = BitVec.ofNat 64 j from h20,
    show env.regs .X21 = m0.regs.X2.toBitVec by
      show st.data.regs.X21.toBitVec = _; rw [hm.x21],
    ult_ofNat (by have := R.jn; omega), UInt64.toNat_toBitVec, ← hlen] at hpc1
  have hrun : (climbLevel ns).run s = prefixed (ps ++ [p]) ((climbLevel (ns.drop j)).run s') :=
    R.run
  by_cases hj : j < ns.length
  · simp only [hj, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1
    exact .done _ (Or.inr ⟨ps ++ [p], s', hpc1.trans (by rw [Nat.add_assoc, b4_next]),
      ⟨hm1', h20', hj, by simp; have := R.le; have := R.ij; omega, hrun⟩⟩)
  · simp only [hj, decide_false, Bool.not_false, ↓reduceIte] at hpc1
    have hjn : j = ns.length := by have := R.jn; omega
    have hdone : (climbLevel ns).run s = some (ps ++ [p], s') := by
      rw [hrun, hjn, List.drop_length, run_nil]; simp [prefixed]
    have hf1 := hm1'.frame
    refine exec_at (infix_of b16_in_code (by simp [b16]) hp) run_b16 (wf0 hst hf1)
      (hpc1.trans (hp.label (j := b16Offset) label_12_at)) (match_frS hst hf1)
      fun st2 hm2 hpc2 => ?_
    simp only [PcOk] at hpc2
    refine Eventually.mono (finish hp hst hf1 run_b17s end_s
      (hpc2.trans (by rw [Nat.add_assoc, b16_next])) hm2)
      fun st' ⟨hpc', hx0', hx1', hd', hsv'⟩ ↦ Or.inl ⟨hpc', ?_, ?_, ?_, ?_, hsv'⟩
    · rw [hdone]; exact UInt64.toBitVec_inj.mp hx0'
    · intro ps' s'' h
      rw [hdone] at h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨?_, by rw [hd']; exact hm1'.out⟩
      rw [← UInt64.toNat_toBitVec, hx1']
      show (st1.data.regs.getXReg .X19).toBitVec.toNat = _
      rw [show (st1.data.regs.getXReg .X19).toBitVec = _ from hm1'.x19, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by simp; omega)]
    · intro u s'' h
      rw [hdone] at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [hd']; exact hm1'.ts
    · intro q hq; rw [hd']; exact hm1'.same q hq


/-- **A node, from `Ready` to the next head or the end.** -/
theorem tail_spec (hp : Placed code k)
    (hhp : Spec (Labels.label NativeRustcVmArm.Vm.HashPair.entryLabel) HashPairPre HashPairPost)
    (hpre : ClimbLevelPre a s ns m0) {i : Nat} {st : MachineState} (h : ReadyAt k m0 a s ns i st) :
    Eventually (step1 Host.exe) (fun st' ↦ Fin a s ns m0 st' ∨
      ∃ j ps' s'', i < j ∧ st'.pc = Host.addrOf (k + b5Offset) ∧
        Inv m0 a s ns j ps' s'' st'.data) st := by
  obtain ⟨j, ps, sib, s', R, hpc⟩ := h
  have hst := hpre.1
  have g := geo hst
  have A := areas hpre
  have hf := R.mem.frame
  have hn := nodeAt_d hpre R.mem.same R.hi
  have hlen : ns.length = m0.regs.X2.toNat := hpre.2.2.2.2.1
  have hcap : ns.length ≤ queryCap := hpre.2.2.2.2.2.1
  unfold queryCap at hcap
  have hpl : ps.length < 226 := by have := R.le; have := R.hi; omega
  obtain ⟨hok, hap⟩ := node_region hpre R.mem.same R.hi
  have hwf : (frameEnv m0 st.data 208 [(off m0.regs.X1.toBitVec (40 * i), 40)]).WF :=
    Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 208) hst (by native_decide)) hf.kept, g.fnw⟩, hok,
      trivial⟩ (List.pairwise_pair.mpr hap)
  set env := frameEnv m0 st.data 208 [(off m0.regs.X1.toBitVec (40 * i), 40)] with henv
  have hm0 : Match env nodeS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), rfl, nofun, trivial⟩
      (by rw [hf.sp]; exact (eval_ptr rfl).symm)
      ⟨by
        show st.data.regs.X28.toBitVec = (Sym.ptr 1 0).eval env
        rw [ptr1 (o := 0) (n := 0) rfl, off_zero]; exact R.x28, trivial⟩ trivial trivial trivial
  have hnodeArg : ArgOk m0 st.data ((Sym.ptr 1 8).eval env) (ns[i]'R.hi).digest := by
    rw [ptr1 (o := 8) (n := 8) rfl, off_off]; exact argOk_node A R.hi hn
  have hsibArg : ArgOk m0 st.data ((Sym.ptr 0 8).eval env) sib := by
    rw [ptr0 (o := 8) (n := 8) rfl]; exact argOk_frame g (by omega) R.wsib
  have hpar : ∀ {L Rd : LeanVM.Protocol.Digest256}, (if (ns[i]'R.hi).key % 2 = 0 then
      (L, Rd) = ((ns[i]'R.hi).digest, sib) else (L, Rd) = (sib, (ns[i]'R.hi).digest)) →
      hashPair L Rd = ((ns[i]'R.hi).parent sib).digest := fun {L Rd} h ↦ by
    unfold NodeW.parent
    split at h <;> rename_i hc <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp [hc]
  have hc19 : ∀ {d : MachineData}, Mem0 m0 a ps s' d →
      (frameEnv m0 d 208 []).regs .X19 = BitVec.ofNat 64 ps.length := fun hm ↦ hm.x19
  -- The call block, `hash_pair`, then the count's block, then `write_spec`.
  have branch : ∀ {cb nb : List Directive} {co no : Nat} {vl vr : Sym}
      {L Rd : LeanVM.Protocol.Digest256} {c : SBool} {lb : Label},
      cb.IsInfixAt code co → cb ≠ [] → nb.IsInfixAt code no → nb ≠ [] →
      exec cb nodeS = some (after cb nodeS, .call NativeRustcVmArm.Vm.HashPair.entryLabel) →
      (MidOk slots (after cb nodeS) = true ∧ (after cb nodeS).mem = [] ∧
        (after cb nodeS).reg .X1 = some vl ∧ (after cb nodeS).reg .X2 = some vr ∧
        Keeps (after cb nodeS) [.X0, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X29]) →
      co + cb.length = no →
      exec nb frS = some (after nb frS, .cond c lb) →
      (MidOk slots (after nb frS) = true ∧ (after nb frS).mem = [] ∧ Keeps (after nb frS) cs) →
      (∀ (d : MachineData), Mem0 m0 a ps s' d → ∀ st2 : MachineState,
        PcOk (frameEnv m0 d 208 []) (.cond c lb) (Host.addrOf (k + no + nb.length)) st2 →
        st2.pc = Host.addrOf (k + b4Offset)) →
      st.pc = Host.addrOf (k + co) →
      ArgOk m0 st.data (vl.eval env) L → ArgOk m0 st.data (vr.eval env) Rd →
      (if (ns[i]'R.hi).key % 2 = 0 then (L, Rd) = ((ns[i]'R.hi).digest, sib)
        else (L, Rd) = (sib, (ns[i]'R.hi).digest)) →
      Eventually (step1 Host.exe) (fun st' ↦ Fin a s ns m0 st' ∨
        ∃ j' ps' s'', i < j' ∧ st'.pc = Host.addrOf (k + b5Offset) ∧
          Inv m0 a s ns j' ps' s'' st'.data) st := by
    intro cb nb co no vl vr L Rd c lb hcin hcne hnin hnne hcx hcok hnext hnx hnok hgo hpc0
      hLa hRa hLR
    refine exec_at (infix_of hcin hcne hp) hcx hwf hpc0 hm0 fun st1 hm1 hpc1 => ?_
    obtain ⟨hmid, hmem, hx1, hx2, hkeep⟩ := hcok
    have hk1 : ∀ r ∈ [XReg.X0, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X29],
        st1.data.regs.getXReg r = st.data.regs.getXReg r := fun r hr ↦
      Match.reg_eq hm0 hm1 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide)
        (hkeep r hr)
    have hM1 : Mem0 m0 a ps s' st1.data :=
      Mem0.block hpre R.mem hwf hm1 hmid (fun w hw ↦ by rw [hmem] at hw; cases hw)
        (fun r hr ↦ hk1 r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem
    have keepArg : ∀ {y : BitVec 64} {D : LeanVM.Protocol.Digest256}, ArgOk m0 st.data y D →
        ArgOk m0 st1.data y D := fun ⟨hw, hnw, hap⟩ ↦ ⟨by rw [hd1]; exact hw, hnw, hap⟩
    refine call_hash hhp hpre hpc1 hM1
      (by rw [show st1.data.regs.X0 = st.data.regs.X0 from hk1 .X0 (by simp)]; exact R.x0)
      (by rw [show st1.data.regs.X1.toBitVec = vl.eval env from hm1.regs .X1 _ hx1]; exact keepArg hLa)
      (by rw [show st1.data.regs.X2.toBitVec = vr.eval env from hm1.regs .X2 _ hx2]; exact keepArg hRa)
      fun st2 hpc2 hm2 hd2 hsv2 => ?_
    have h29 : st2.data.regs.X29 = (ns[i]'R.hi).key :=
      (hsv2.1 .X29 rfl).trans ((hk1 .X29 (by simp)).trans R.x29)
    have h20 : st2.data.regs.X20.toBitVec = BitVec.ofNat 64 j := by
      rw [show st2.data.regs.X20 = st.data.regs.X20 from
        (hsv2.1 .X20 rfl).trans (hk1 .X20 (by simp))]; exact R.x20
    rw [hpar hLR] at hd2
    have hwf2 := wf0 hst hm2.frame
    have hm2f := match_frS hst hm2.frame
    refine exec_at (infix_of hnin hnne hp) hnx hwf2 (hpc2.trans (by rw [Nat.add_assoc, hnext]))
      hm2f fun st3 hm3 hpc3 => ?_
    obtain ⟨hmid3, hmem3, hkeep3⟩ := hnok
    have hk3 := keepRegs hm2f hm3 keeps_frS hkeep3
    have hm3' := Mem0.block hpre hm2 hwf2 hm3 hmid3 (fun w hw ↦ by rw [hmem3] at hw; cases hw)
      (fun r hr ↦ hk3 r (sub_cs r hr))
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 hmem3
    refine Eventually.mono (write_spec hp hpre R (hgo st2.data hm2 st3 hpc3) hm3'
      (by rw [hd3]; exact hd2) ((hk3 .X29 (by simp [cs])).trans h29)
      (by rw [show st3.data.regs.X20 = st2.data.regs.X20 from hk3 .X20 (by simp [cs])]; exact h20))
      fun st4 h4 ↦ h4.imp_right fun ⟨ps', s'', h1, h2⟩ ↦ ⟨j, ps', s'', R.ij, h1, h2⟩
  by_cases he : (ns[i]'R.hi).key % 2 = 0
  · simp only [he, ↓reduceIte] at hpc
    obtain ⟨hmid, hmem, hx1, hx2, hkeep⟩ := after_eq run_b2 ▸ ok_b2
    refine branch (L := (ns[i]'R.hi).digest) (Rd := sib) b2_in_code (by simp [b2])
      b3_in_code (by simp [b3]) run_b2 ⟨hmid, hmem, hx1, hx2, hkeep⟩ b2_next run_b3
      (after_eq run_b3 ▸ ok_b3) ?_ hpc hnodeArg hsibArg (by simp [he])
    intro d hm st2 hpc2
    simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, hc19 hm, beq_226 hpl,
      Bool.false_eq_true, ↓reduceIte] at hpc2
    exact hpc2.trans (by rw [Nat.add_assoc, b3_next])
  · simp only [he, ↓reduceIte] at hpc
    obtain ⟨hmid, hmem, hx1, hx2, hkeep⟩ := after_eq run_b12 ▸ ok_b12
    refine branch (L := sib) (Rd := (ns[i]'R.hi).digest) b12_in_code (by simp [b12])
      b13_in_code (by simp [b13]) run_b12 ⟨hmid, hmem, hx1, hx2, hkeep⟩ b12_next run_b13
      (after_eq run_b13 ▸ ok_b13) ?_ hpc hsibArg hnodeArg (by simp [he])
    intro d hm st2 hpc2
    simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, hc19 hm, beq_226 hpl,
      Bool.not_false, ↓reduceIte] at hpc2
    exact hpc2.trans (hp.label (j := b4Offset) label_3_at)

end

end NativeRustcVmArm.Sumcheck.ClimbLevel
