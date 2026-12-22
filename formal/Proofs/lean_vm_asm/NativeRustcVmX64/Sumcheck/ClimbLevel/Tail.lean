module

public import NativeRustcVmX64.Sumcheck.ClimbLevel.Head

/-!
# A node of `climb_level`, from `hash_pair` (x86-64)

`tail_spec`: from `Ready`, `b5` or `b12` calls `hash_pair` (the sibling right or left of node
`i`'s digest: `NodeW.parent`); `b6` or `b13` compare the parents' count with `226` (below, as
`|ps| ≤ i < n ≤ 226`), `b14` writes the parent at R14 minus `8` and tests for a node left: back
to the head (`Inv` at the next node), or `b15`, `b18` return `1` and the count.
-/

namespace NativeRustcVmX64.Sumcheck.ClimbLevel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateClimbLevel
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Transcript.ClimbLevel

public section

variable {m0 : MachineData} {a : NativeRustcVm.Region} {s : TState} {ns : List NodeW}
variable [Host] {k : Nat}

/-- **After `hash_pair`**: from `b6` or `b13`'s state (the parent's digest at `72`), the parent
written; the head at the next node, or the end. -/
theorem write_spec (hp : Placed code k) (hpre : ClimbLevelPre a s ns m0) {i j : Nat}
    {ps : List NodeW} {sib : LeanVM.Protocol.Digest256} {s' : TState} {d : MachineData}
    (R : Ready m0 a s ns i j ps sib s' d) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b14Offset)) (hm : Mem0 m0 a ps s' 8 st.data)
    (hdig : NativeRustcVm.WordsAt st.data.dmem (off (fb m0) 72) ((ns[i]'R.hi).parent sib).digest.toList)
    (h12 : reg st.data .r12 = (ns[i]'R.hi).key.toBitVec) (h15 : reg st.data .r15 = BitVec.ofNat 64 j)
    (hsi : reg st.data .rsi = reg m0 .rsi) :
    Eventually (step1 Host.exe) (fun st' ↦ Fin a s ns m0 st' ∨
      ∃ ps' s'', st'.pc = Host.addrOf (k + b2Offset) ∧ Inv m0 a s ns j ps' s'' st'.data) st := by
  have hst := hpre.1
  have g := geo hst
  have A := areas hpre
  have hlen : ns.length = (reg m0 .rdx).toNat := hpre.2.2.2.2.1
  have hcap : ns.length ≤ queryCap := hpre.2.2.2.2.2.1
  unfold queryCap at hcap
  have hpl : ps.length < 226 := by have := R.le; have := R.hi; omega
  have hf := hm.frame
  set x := off (reg m0 .rcx) (40 * ps.length) with hx
  have hxn : x.toNat = (reg m0 .rcx).toNat + 40 * ps.length := toNat_off (by have := A.xnw; omega)
  have hxok : NativeRustcVm.Mapped st.data.dmem x 40 ∧ NativeRustcVm.NoWrap x 40 := by
    refine ⟨Mapped.keeps (mapped_off hpre.2.2.2.2.2.2.2.2.2.2.1.1
      (by unfold nodeBytes queryCap; omega)) hf.kept, ?_⟩
    unfold NativeRustcVm.NoWrap; have := A.xnw; omega
  have hxa : NativeRustcVm.Apart (fb m0) (192 + 8) x 40 := by
    have := A.xS
    unfold NativeRustcVm.Apart at this ⊢
    rw [g.fbN, hxn]; rw [g.stk, N_eq] at this; omega
  have hwf := frame_wf (m0 := m0) (d := st.data) (F := 192) (rest := [(x, 40)])
    (vars := fun _ ↦ 0) (ret := 0)
    ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hf.kept, frame_noWrap hst (by native_decide)⟩
    (fun y hy ↦ by rw [List.mem_singleton] at hy; subst hy; exact hxok)
    (List.pairwise_pair.mpr hxa)
  have hr14 : st.data.regs.get64 .r14 = (Sym.ptr 1 8).eval
      (frameEnv m0 st.data 192 [(x, 40)] (fun _ ↦ 0) 0) := by
    rw [ptr8 (Env.base_ofMachine _ _ _ _ rfl)]
    exact hm.r14.trans (by rw [hx, off_off])
  refine exec_at (infix_of b14_in_code (by simp [b14]) hp) exit_b14 hwf nofun hpc
    (match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.rsp_eval, hr14, trivial⟩ trivial trivial trivial)
    fun st1 hm1 hpc1 => ?_
  obtain ⟨hmid, hWk, hWd, hws, hr13, hr14', hrdx, hkeep⟩ := ok_b14
  set p := (ns[i]'R.hi).parent sib with hpdef
  have hpkey : (Sym.bin .shr .W64 (.reg .r12) (.lit 1)).eval
      (frameEnv m0 st.data 192 [(x, 40)] (fun _ ↦ 0) 0) = p.key.toBitVec := by
    simp only [Sym.eval, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .r12 = _ from h12]
    simp only [hpdef, NodeW.parent, BinOp.apply, low_W64, ext_W64]
    rw [UInt64.toBitVec_shiftRight]
    rfl
  have hk1 : NativeRustcVm.WordAt st1.data.dmem x p.key :=
    by have := wordAt_written hm1 (r := 1) (o := 0) rfl (by omega) hWk hpkey; rwa [off_zero] at this
  have hd1 : NativeRustcVm.WordsAt st1.data.dmem (off x 8) p.digest.toList :=
    wordsAt_written hm1 (r := 1) rfl (by omega) hWd fun j hj ↦ by
      have := wordsAt_iff.mp hdig j (by simpa using hj)
      rw [off_off] at this
      exact load_ofMachine (o := 72 + 8 * j) rfl this
  have hs1 : NativeRustcVm.SameOutside st.data.dmem st1.data.dmem (NativeRustcVm.InRange x 40) :=
    sameOutside_region hwf hm1 (r := 1) rfl hws
  have hxIn : ∀ q, NativeRustcVm.InRange x 40 q → NativeRustcVm.InRange (reg m0 .rcx) 9040 q :=
    fun q hq ↦ by
      rw [inRange_iff' hxok.2, hxn] at hq
      rw [inRange_iff' A.xnw]
      omega
  have hxout : ∀ q, NativeRustcVm.InRange x 40 q → Out m0 q := fun q hq ↦ Or.inl (hxIn q hq)
  have hfx : ∀ q, NativeRustcVm.InRange x 40 q → ¬ NativeRustcVm.InRange (fb m0) 200 q :=
    fun q hq hf' ↦ not_inRange_of_apart hxa g.fnw hxok.2 hf' hq
  have hkw : ∀ {o : Nat} {w : UInt64}, o + 8 ≤ 200 →
      NativeRustcVm.WordAt st.data.dmem (off (fb m0) o) w →
      NativeRustcVm.WordAt st1.data.dmem (off (fb m0) o) w := fun ho hw ↦
    NativeRustcVm.BytesAt.of_sameOutside hw hs1 fun i hi hq ↦ hfx _ hq (by
      rw [off_add]; exact inRange_off_self (by have : i < 8 := hi; omega) (by omega))
  have hpsx : NativeRustcVm.Apart (reg m0 .rcx) (40 * ps.length) x 40 := by
    unfold NativeRustcVm.Apart; rw [hxn]; omega
  have hm1' : Mem0 m0 a (ps ++ [p]) s' 8 st1.data := by
    refine ⟨Frame.of_block hf hwf hm1 hmid slots_le, hkw (by omega) hm.wt, hkw (by omega) hm.wn,
      hkw (by omega) hm.wv, by simp; unfold queryCap; omega, ?_, ?_, fun q hq ↦ ?_, ?_, ?_⟩
    · refine nodesAt_snoc (nodesAt_keep hm.out hs1 fun j hj hq ↦ ?_) ⟨?_, hd1⟩
      · exact not_inRange_of_apart hpsx (by unfold NativeRustcVm.NoWrap; have := A.xnw; omega)
          hxok.2 (NativeRustcVm.inRange_add hj (by omega)) hq
      · simpa [hx] using hk1
    · exact hm.ts.frame (hm1.kept hwf) (fun q hq ↦
        ⟨not_inRange_of_apart A.xT A.xnw A.tnw (hxIn q hq),
          not_inRange_of_apart A.xA A.xnw A.anw (hxIn q hq)⟩) hs1
    · exact (hs1 q fun h' ↦ hq (hxout q h')).trans (hm.same q hq)
    · rw [show reg st1.data .r13 = _ from hm1.regs .r13 _ hr13]
      simp only [Sym.eval, Env.ofMachine_regs, add64]
      rw [show st.data.regs.get64 .r13 = _ from hm.r13, ofNat_add]; simp
    · rw [show reg st1.data .r14 = _ from hm1.regs .r14 _ hr14',
        show (Sym.ptr 1 48).eval (frameEnv m0 st.data 192 [(x, 40)] (fun _ ↦ 0) 0) = off x 48 from
          by rw [Sym.eval, Env.base_ofMachine _ _ _ _ rfl]; rfl, hx, off_off]
      simp; ring_nf
  have hrdx1 : reg st1.data .rdx = reg m0 .rdx :=
    (hm1.regs .rdx _ hrdx).trans (load_ofMachine (o := 56) rfl hm.wn)
  have hrsi1 : reg st1.data .rsi = reg m0 .rsi := (hm1.regs .rsi _ (hkeep .rsi (by simp))).trans hsi
  have h15' : reg st1.data .r15 = BitVec.ofNat 64 j := (hm1.regs .r15 _ (hkeep .r15 (by simp))).trans h15
  have hc : c14.eval (frameEnv m0 st.data 192 [(x, 40)] (fun _ ↦ 0) 0) = decide (j < ns.length) := by
    simp only [c14, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .r15 = _ from h15, load_ofMachine (o := 56) rfl hm.wn,
      toBitVec_ofBitVec, ult_ofNat (by have := R.jn; omega), ← hlen]
  simp only [PcOk, hc] at hpc1
  have hrun : (climbLevel ns).run s = prefixed (ps ++ [p]) ((climbLevel (ns.drop j)).run s') := R.run
  by_cases hj : j < ns.length
  · simp only [hj, decide_true, ↓reduceIte] at hpc1
    exact .done _ (Or.inr ⟨ps ++ [p], s', hpc1.trans (hp.label label_3_at),
      ⟨hm1', hrsi1, hrdx1, h15', hj, by simp; have := R.le; have := R.ij; omega, hrun⟩⟩)
  · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    have hjn : j = ns.length := by have := R.jn; omega
    have hdone : (climbLevel ns).run s = some (ps ++ [p], s') := by
      rw [hrun, hjn, List.drop_length, run_nil]; simp [prefixed]
    have hf1 := hm1'.frame
    refine exec_at (infix_of b15_in_code (by simp [b15]) hp) exit_b15 (wf0 hst hf1 0)
      nofun (hpc1.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b14_next))
      (match_frS hf1 0) fun st2 hm2 hpc2 => ?_
    simp only [PcOk] at hpc2
    refine Eventually.mono (finish hp hst hf1 exit_b18s end_s (hpc2.trans (hp.label label_8_at))
      hm2) fun st' ⟨hpc', hrsp', hrax', hrdx', hd', hsv'⟩ ↦ Or.inl
        ⟨hpc', hrsp', ?_, ?_, ?_, ?_, hsv'⟩
    · rw [hrax', hdone]; rfl
    · intro ps' s'' h
      rw [hdone] at h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨?_, by rw [hd']; exact hm1'.out⟩
      rw [hrdx']
      rw [Sym.eval, Env.ofMachine_regs, show st1.data.regs.get64 .r13 = _ from hm1'.r13,
        BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by simp; omega)]
    · intro u s'' h
      rw [hdone] at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [hd']; exact hm1'.ts
    · intro q hq; rw [hd']; exact hm1'.same q hq

/-- **A node, from `Ready` to the next head or the end.** -/
theorem tail_spec (hp : Placed code k)
    (hhp : Spec (Labels.label NativeRustcVmX64.Vm.HashPair.entryLabel) HashPairPre HashPairPost)
    (hpre : ClimbLevelPre a s ns m0) {i : Nat} {st : MachineState} (h : ReadyAt k m0 a s ns i st) :
    Eventually (step1 Host.exe) (fun st' ↦ Fin a s ns m0 st' ∨
      ∃ j ps' s'', i < j ∧ st'.pc = Host.addrOf (k + b2Offset) ∧
        Inv m0 a s ns j ps' s'' st'.data) st := by
  obtain ⟨j, ps, sib, s', R, hpc⟩ := h
  have hst := hpre.1
  have g := geo hst
  have A := areas hpre
  have hf := R.mem.frame
  have hn := nodeAt_d hpre R.mem.same R.hi
  have hnode : ArgOk m0 st.data (off (reg m0 .rsi) (40 * i + 8)) (ns[i]'R.hi).digest :=
    argOk_node A R.hi hn
  have hsib : ArgOk m0 st.data (off (fb m0) 16) sib := argOk_frame g (by omega) (by omega) R.wsib
  have hlen : ns.length = (reg m0 .rdx).toNat := hpre.2.2.2.2.1
  have hcap : ns.length ≤ queryCap := hpre.2.2.2.2.2.1
  unfold queryCap at hcap
  have hpl : ps.length < 226 := by have := R.le; have := R.hi; omega
  have hc13 : ∀ {d : MachineData}, Mem0 m0 a ps s' 8 d →
      (SBool.cmp .eq .W64 (.reg .r13) (.lit 226)).eval (frameEnv m0 d 192 [] (fun _ ↦ 0) 0) =
        false := fun {d} hm ↦ by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, Env.ofMachine_regs]
    rw [show d.regs.get64 .r13 = _ from hm.r13]
    exact beq_226 hpl
  have hpar : ∀ {L Rd : LeanVM.Protocol.Digest256}, (if (ns[i]'R.hi).key % 2 = 0 then
      (L, Rd) = ((ns[i]'R.hi).digest, sib) else (L, Rd) = (sib, (ns[i]'R.hi).digest)) →
      hashPair L Rd = ((ns[i]'R.hi).parent sib).digest := fun {L Rd} h ↦ by
    unfold NodeW.parent
    split at h <;> rename_i hc <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp [hc]
  -- The call block, `hash_pair`, then the count's block, then `write_spec`.
  have branch : ∀ {cb nb : List Directive} {co no : Nat} {vl vr : Sym} {L Rd : LeanVM.Protocol.Digest256}
      {x : Exit}, cb.IsInfixAt code co → cb ≠ [] → nb.IsInfixAt code no → nb ≠ [] →
      exec cb frS = some (after cb frS, .call NativeRustcVmX64.Vm.HashPair.entryLabel) →
      (MidOk 192 0 slots (after cb frS) = true ∧
        (∀ w ∈ (after cb frS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
        (after cb frS).reg .rsi = some vl ∧ (after cb frS).reg .rdx = some vr ∧
        Keeps (after cb frS) [.rdi, .r12, .r13, .r14, .r15]) →
      co + cb.length = no →
      exec nb frS = some (after nb frS, x) → (∀ l, x = .call l → False) →
      (MidOk 192 8 slots (after nb frS) = true ∧ (after nb frS).mem = [] ∧
        (after nb frS).reg .rsi = some (.load 0 64 8) ∧
        Keeps (after nb frS) [.r12, .r13, .r14, .r15]) →
      (∀ st2 (d : MachineData), Mem0 m0 a ps s' 8 d →
        Match (frameEnv m0 d 192 [] (fun _ ↦ 0) 0) (after nb frS) st2.data →
        PcOk (frameEnv m0 d 192 [] (fun _ ↦ 0) 0) x (Host.addrOf (k + no + nb.length)) st2 →
        st2.pc = Host.addrOf (k + b14Offset)) →
      st.pc = Host.addrOf (k + co) →
      (∀ env : Env, env.regs .rbx = reg st.data .rbx → env.base 0 = fb m0 →
        vl.eval env = (if (ns[i]'R.hi).key % 2 = 0 then reg st.data .rbx else off (fb m0) 16) ∧
        vr.eval env = (if (ns[i]'R.hi).key % 2 = 0 then off (fb m0) 16 else reg st.data .rbx)) →
      (if (ns[i]'R.hi).key % 2 = 0 then (L, Rd) = ((ns[i]'R.hi).digest, sib)
        else (L, Rd) = (sib, (ns[i]'R.hi).digest)) →
      Eventually (step1 Host.exe) (fun st' ↦ Fin a s ns m0 st' ∨
        ∃ j' ps' s'', i < j' ∧ st'.pc = Host.addrOf (k + b2Offset) ∧
          Inv m0 a s ns j' ps' s'' st'.data) st := by
    intro cb nb co no vl vr L Rd x hcin hcne hnin hnne hcx hcok hnext hnx hnxc hnok hgo hpc0 hv hLR
    have hwf := wf0 hst hf (Host.addrOf (k + co + cb.length)).toBitVec
    refine exec_at (infix_of hcin hcne hp) hcx hwf (fun _ _ ↦ rfl) hpc0 (match_frS hf _)
      fun st1 hm1 hpc1 => ?_
    obtain ⟨hmid, hws, hrsi, hrdx, hkeep⟩ := hcok
    have hm0 := Mem0.block hpre R.mem hwf hm1 hmid (fun w hw ↦ ⟨(hws w hw).1, Or.inl (by
      have := (hws w hw).2; omega)⟩)
      (hm1.regs .r13 _ (hkeep .r13 (by simp))) (hm1.regs .r14 _ (hkeep .r14 (by simp)))
    have hs1 : NativeRustcVm.SameOutside st.data.dmem st1.data.dmem
        (NativeRustcVm.InRange (fb m0) 8) :=
      sameOutside_low hwf hm1 (r := 0) rfl (by native_decide) hws
    have keepArg : ∀ {y : BitVec 64} {D : LeanVM.Protocol.Digest256}, ArgOk m0 st.data y D →
        ArgOk m0 st1.data y D := fun {y D} ⟨hw, hnw, hap⟩ ↦ by
      refine ⟨NativeRustcVm.BytesAt.of_sameOutside hw hs1 fun j hj hq ↦ ?_, hnw, hap⟩
      rw [length_digest] at hj
      have hyn := hnw
      unfold NativeRustcVm.NoWrap at hyn
      unfold NativeRustcVm.Apart at hap
      rw [g.stk] at hap
      rw [inRange_iff' (g.fnw.mono (by omega)), g.fbN,
        NativeRustcVm.toNat_add_ofNat (by omega)] at hq
      have := g.le
      omega
    have hv1 := hv (frameEnv m0 st.data 192 [] (fun _ ↦ 0) (Host.addrOf (k + co + cb.length)).toBitVec)
      rfl rfl
    have hL : ArgOk m0 st1.data (reg st1.data .rsi) L := by
      rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hrsi, hv1.1]
      split at hLR <;> simp only [Prod.mk.injEq] at hLR <;> obtain ⟨rfl, rfl⟩ := hLR <;>
        rename_i hc <;> simp only [hc, ↓reduceIte]
      · exact keepArg (R.rbx ▸ argOk_node A R.hi hn)
      · exact keepArg hsib
    have hR : ArgOk m0 st1.data (reg st1.data .rdx) Rd := by
      rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hrdx, hv1.2]
      split at hLR <;> simp only [Prod.mk.injEq] at hLR <;> obtain ⟨rfl, rfl⟩ := hLR <;>
        rename_i hc <;> simp only [hc, ↓reduceIte]
      · exact keepArg hsib
      · exact keepArg (R.rbx ▸ argOk_node A R.hi hn)
    refine call_hash hhp hpre hpc1 hm0
      ((hm1.regs .rdi _ (hkeep .rdi (by simp))).trans R.rdi) hL hR
      fun st2 hpc2 hm2 hd2 hsv2 => ?_
    have h12 : reg st2.data .r12 = (ns[i]'R.hi).key.toBitVec :=
      (hsv2.1 .r12 rfl).trans ((hm1.regs .r12 _ (hkeep .r12 (by simp))).trans R.r12)
    have h15 : reg st2.data .r15 = BitVec.ofNat 64 j :=
      (hsv2.1 .r15 rfl).trans ((hm1.regs .r15 _ (hkeep .r15 (by simp))).trans R.r15)
    rw [hpar hLR] at hd2
    have hwf2 := wf0 hst hm2.frame 0
    refine exec_at (infix_of hnin hnne hp) hnx hwf2 (fun l h ↦ (hnxc l h).elim)
      (hpc2.trans (by rw [Nat.add_assoc, hnext])) (match_frS hm2.frame 0) fun st3 hm3 hpc3 => ?_
    obtain ⟨hmid3, hmem3, hrsi3, hkeep3⟩ := hnok
    have hm3' := Mem0.block hpre hm2 hwf2 hm3 hmid3 (fun w hw ↦ by rw [hmem3] at hw; cases hw)
      (hm3.regs .r13 _ (hkeep3 .r13 (by simp))) (hm3.regs .r14 _ (hkeep3 .r14 (by simp)))
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 hmem3
    refine Eventually.mono (write_spec hp hpre R (hgo st3 st2.data hm2 hm3 hpc3) hm3'
      (by rw [hd3]; exact hd2) ((hm3.regs .r12 _ (hkeep3 .r12 (by simp))).trans h12)
      ((hm3.regs .r15 _ (hkeep3 .r15 (by simp))).trans h15)
      ((hm3.regs .rsi _ hrsi3).trans (load_ofMachine (o := 64) rfl hm2.wv)))
      fun st4 h4 ↦ h4.imp_right fun ⟨ps', s'', h1, h2⟩ ↦ ⟨j, ps', s'', R.ij, h1, h2⟩
  by_cases he : (ns[i]'R.hi).key % 2 = 0
  · simp only [he, ↓reduceIte] at hpc
    obtain ⟨hmid, hws, hrsi, hrdx, hkeep⟩ := ok_b12
    refine branch (L := (ns[i]'R.hi).digest) (Rd := sib) b12_in_code (by simp [b12])
      b13_in_code (by simp [b13]) exit_b12 ⟨hmid, hws, hrsi, hrdx, hkeep⟩ b12_next exit_b13 nofun
      ok_b13 ?_ hpc ?_ (by simp [he])
    · intro st2 d hm hm2 hpc2
      simp only [PcOk, c13, hc13 hm, Bool.false_eq_true, ↓reduceIte] at hpc2
      exact hpc2.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b13_next)
    · intro env hrbx hb
      simp only [he, ↓reduceIte, Sym.eval, hrbx, hb]
      exact ⟨trivial, rfl⟩
  · simp only [he, ↓reduceIte] at hpc
    obtain ⟨hmid, hws, hrsi, hrdx, hkeep⟩ := ok_b5
    refine branch (L := sib) (Rd := (ns[i]'R.hi).digest) b5_in_code (by simp [b5])
      b6_in_code (by simp [b6]) exit_b5 ⟨hmid, hws, hrsi, hrdx, hkeep⟩ b5_next exit_b6 nofun
      ok_b6 ?_ hpc ?_ (by simp [he])
    · intro st2 d hm hm2 hpc2
      have := hc13 hm
      simp only [SBool.eval] at this
      simp only [PcOk, c6, SBool.eval, this, Bool.not_false, ↓reduceIte] at hpc2
      exact hpc2.trans (hp.label label_14_at)
    · intro env hrbx hb
      simp only [he, ↓reduceIte, Sym.eval, hrbx, hb]
      exact ⟨rfl, trivial⟩

end

end NativeRustcVmX64.Sumcheck.ClimbLevel
