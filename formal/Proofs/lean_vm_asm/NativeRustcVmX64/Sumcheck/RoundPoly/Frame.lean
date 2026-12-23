module

public import NativeRustcVmX64.Sumcheck.RoundPoly.Exec
public import NativeRustcVmX64.Transcript.Glue
public import NativeRustcVm.Sumcheck.RoundPoly
public meta import NativeRustcVmX64.Sumcheck.RoundPoly.Exec

/-! # The round polynomial's frame and read-only input regions -/

namespace NativeRustcVmX64.Sumcheck.RoundPoly

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVmX64.Bus.Gkr (Fr written_fb written_fb1 written_fb1_iv)
open NativeRustcVmX64.Tables.ColumnClaims (RegsAre KeptBut)

@[expose] public section

abbrev fb (m0 : MachineData) := stackBelow m0 F
abbrev tAt (m0 : MachineData) := reg m0 .rdi
abbrev msgAt (m0 : MachineData) := reg m0 .r8
abbrev cAt (m0 : MachineData) := reg m0 .rdx
abbrev eAt (m0 : MachineData) := reg m0 .rcx
abbrev cnt (m0 : MachineData) := (reg m0 .rsi).toNat

def outs (m0 : MachineData) (q : BitVec 64) : Prop :=
  NativeRustcVm.InRange (msgAt m0) M q ∨ NativeRustcVm.InRange (tAt m0) tstateBytes q

abbrev RF (m0 : MachineData) (o : Nat) (d : MachineData) := Fr m0 F N slots (outs m0) o d
abbrev env (m0 d : MachineData) (areas : List (BitVec 64 × Nat)) (ret : BitVec 64 := 0) :=
  frameEnv m0 d F areas (fun _ ↦ 0) ret

abbrev result (m0 : MachineData) (s : TState) (x : EW) (e : Option EW) :=
  (sumcheckRoundPoly (cnt m0) x e).run s

abbrev Goal [Labels] (m0 : MachineData) (a : NativeRustcVm.Region) (s : TState) (x : EW)
    (e : Option EW) (st : MachineState) :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ RoundPolyPost a s x e m0 st.data

end

public section

theorem F_le : F ≤ N := by native_decide
theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ F := by native_decide
theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by native_decide
theorem call_slots : ∀ p ∈ slots, 0 ≤ p.1 ∧ 96 ≤ p.1 ∧ p.1 + 8 ≤ F := by native_decide

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {x : EW} {e : Option EW} {m0 : MachineData}

theorem ctx_of (h : RoundPolyPre a s x e m0) : Ctx m0 (tAt m0) a N F :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1.footprint, F_le⟩

theorem count_lo (h : RoundPolyPre a s x e m0) : 2 ≤ cnt m0 := h.2.2.2.2.1
theorem count_hi (h : RoundPolyPre a s x e m0) : cnt m0 ≤ 5 := h.2.2.2.2.2.1

theorem claimOk (h : RoundPolyPre a s x e m0) : ClaimOk m0 x (tAt m0) (msgAt m0) M N :=
  h.2.2.2.2.2.2.1

theorem optionOk (h : RoundPolyPre a s x e m0) :
    OptEWAt m0.dmem (eAt m0) e ∧ NativeRustcVm.NoWrap (eAt m0) 32 ∧ OffStack m0 (eAt m0) 32 N ∧
      Apart (eAt m0) 32 (tAt m0) tstateBytes ∧ Apart (eAt m0) 32 (msgAt m0) M := by
  obtain ⟨_, _, _, _, _, _, _, h0, h1, h2, h3, h4, _, _⟩ := h
  exact ⟨h0, h1, h2, h3, h4⟩

theorem msgOk (h : RoundPolyPre a s x e m0) : OutOk m0 (tAt m0) a (msgAt m0) M N := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ho, _⟩ := h
  exact ho

theorem got (h : RoundPolyPre a s x e m0) :
    GotAt m0 N [(tAt m0, tstateBytes), (a.addr, a.size), (eAt m0, 32), (msgAt m0, M), (rcAddr, 192)]
      ["memcpy"] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hg⟩ := h
  exact hg

theorem outs_not_frame (h : RoundPolyPre a s x e m0) {q : BitVec 64} (hq : outs m0 q) :
    ¬NativeRustcVm.InRange (fb m0) (F + 8) q := by
  have c := ctx_of h
  rcases hq with hq | hq
  · exact NativeRustcVm.Apart.not_inRange (apart_frame (msgOk h).2.2.2.2.1 c.spN F_le)
      (msgOk h).2.1 c.noWrap_frame hq
  · exact NativeRustcVm.Apart.not_inRange (apart_frame c.tok.1 c.spN F_le) c.fp.1.2 c.noWrap_frame hq

theorem at_call (h : RoundPolyPre a s x e m0) {d : MachineData} (hf : RF m0 0 d) : At m0 F d :=
  hf.at_ (ctx_of h) (by native_decide) fun _ hq ↦ hq.elim ((ctx_of h).out_not_rc (msgOk h)) (ctx_of h).not_rc_tstate

theorem got_call (h : RoundPolyPre a s x e m0) {d : MachineData} (hf : RF m0 0 d) {Nc : Nat}
    (hle : F + Nc ≤ N) {p : BitVec 64} {n : Nat} (hp : Apart (gotAddr "memcpy") 8 p n) :
    GotAt d Nc [(tAt m0, tstateBytes), (a.addr, a.size), (p, n), (rcAddr, 192)] ["memcpy"] := by
  have hg := got h
  have c := ctx_of h
  refine got_callee hg (got_keep hg h.1 (writes := [(tAt m0, tstateBytes), (msgAt m0, M)]) ?_ ?_ ?_)
    (at_call h hf).sp c.spN hle ?_
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simp
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact c.fp.1.2
    · exact (msgOk h).2.1
  · intro q hq
    apply hf.same
    rintro (hs | hm | ht)
    · exact hq (.inr hs)
    · exact hq (.inl ⟨(msgAt m0, M), by simp, hm⟩)
    · exact hq (.inl ⟨(tAt m0, tstateBytes), by simp, ht⟩)
  · intro l hl b hb
    have hl' : l = "memcpy" := List.mem_singleton.mp hl
    subst l
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact (hg.1 _ hl).2.2.2 _ (by simp)
    · exact (hg.1 _ hl).2.2.2 _ (by simp)
    · exact hp
    · exact (hg.1 _ hl).2.2.2 _ (by simp)

theorem wf_frame (h : RoundPolyPre a s x e m0) {d : MachineData} {o : Nat} (hf : RF m0 o d) {ret} :
    (env m0 d [] ret).WF :=
  frame_wf ⟨Mapped.keeps (frame_mapped h.1 F_le) hf.frame.kept, (ctx_of h).noWrap_frame⟩
    (by simp) (List.pairwise_singleton _ _)

theorem wf_area (h : RoundPolyPre a s x e m0) {d : MachineData} (hk : Kept m0.dmem d.dmem)
    {p : BitVec 64} {n : Nat} (hm : NativeRustcVm.Mapped m0.dmem p n) (hn : NativeRustcVm.NoWrap p n)
    (ha : OffStack m0 p n N) {ret} : (env m0 d [(p, n)] ret).WF := by
  refine frame_wf ⟨Mapped.keeps (frame_mapped h.1 F_le) hk, (ctx_of h).noWrap_frame⟩ ?_ ?_
  · intro b hb
    rcases List.mem_singleton.mp hb with rfl
    exact ⟨Mapped.keeps hm hk, hn⟩
  · exact List.pairwise_cons.mpr ⟨fun b hb ↦ by
      rcases List.mem_singleton.mp hb with rfl
      exact Apart.symm' (apart_frame ha h.1.1 F_le), List.pairwise_singleton _ _⟩

theorem wf_msg (h : RoundPolyPre a s x e m0) {d : MachineData} {o : Nat} (hf : RF m0 o d) {ret} :
    (env m0 d [(msgAt m0, M)] ret).WF :=
  wf_area h hf.frame.kept (msgOk h).1 (msgOk h).2.1 (msgOk h).2.2.2.2.1

theorem claim_kept (h : RoundPolyPre a s x e m0) {d : MachineData} {o : Nat} (hf : RF m0 o d) :
    NativeRustcVm.EWAt d.dmem (cAt m0) x := by
  have hc := claimOk h
  have c := ctx_of h
  intro j hj
  have hj' : j < 24 := by rwa [NativeRustcVm.length_ewBytes] at hj
  rw [hf.same _ fun hq ↦ ?_]
  · exact hc.1 j hj
  rcases hq with hs | hm | ht
  · exact NativeRustcVm.Apart.not_inRange_add hc.2.2.1 hc.2.1 c.noWrap_stack hj' (inRange_mono hs (by omega))
  · exact NativeRustcVm.Apart.not_inRange_add hc.2.2.2.2 hc.2.1 (msgOk h).2.1 hj' hm
  · exact NativeRustcVm.Apart.not_inRange_add hc.2.2.2.1 hc.2.1 c.fp.1.2 hj' ht

theorem e_kept {v : EW} (h : RoundPolyPre a s x (some v) m0) {d : MachineData} {o : Nat}
    (hf : RF m0 o d) : NativeRustcVm.EWAt d.dmem (off (eAt m0) 8) v := by
  have he := optionOk h
  have c := ctx_of h
  intro j hj
  have hj' : 8 + j < 32 := by rw [NativeRustcVm.length_ewBytes] at hj; omega
  rw [off_add, hf.same _ fun hq ↦ ?_, ← off_add]
  · exact he.1.2 j hj
  rcases hq with hs | hm | ht
  · exact NativeRustcVm.Apart.not_inRange_add he.2.2.1 he.2.1 c.noWrap_stack hj' (inRange_mono hs (by omega))
  · exact NativeRustcVm.Apart.not_inRange_add he.2.2.2.2 he.2.1 (msgOk h).2.1 hj' hm
  · exact NativeRustcVm.Apart.not_inRange_add he.2.2.2.1 he.2.1 c.fp.1.2 hj' ht

end

variable [Host] {a : NativeRustcVm.Region} {s : TState} {x : EW} {e : Option EW} {m0 : MachineData}

theorem match_frame {d : MachineData} {o : Nat} {ret} (hf : RF m0 o d) :
    Match (env m0 d [] ret) (frameS o) d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hf.frame.sp.trans (eval_ptr0 o).symm, trivial⟩ trivial trivial trivial

theorem match_area {d : MachineData} {o n : Nat} {r : Reg64} {p ret} (_hr : r ≠ .rsp)
    (hf : RF m0 o d) (hp : reg d r = p) : Match (env m0 d [(p,n)] ret) (areaS o n r) d :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.frame.sp.trans (eval_ptr0 o).symm, trivial⟩ trivial trivial
    ⟨by
      change reg d r = (env m0 d [(p,n)] ret).base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := p) (n := n) rfl]
      simpa using hp, trivial⟩

/-- A placed block with at most one external region. All its writes are checked against the frame
or the exact output range the block writes. -/
theorem block (h : RoundPolyPre a s x e m0) {o o' : Nat} {st : MachineState} (hf : RF m0 o st.data)
    {ds : List Directive} {kk : Nat} {S S' : SState} {y : Exit} {areas : List (BitVec 64 × Nat)}
    (hk : ds.IsInfixAt Host.prog kk) (hx : exec ds S = some (S', y))
    (hwf : (env m0 st.data areas (Host.addrOf (kk + ds.length)).toBitVec).WF)
    (hm : Match (env m0 st.data areas (Host.addrOf (kk + ds.length)).toBitVec) S st.data)
    (hmid : MidOk F o' slots S' = true) (hpc : st.pc = Host.addrOf kk)
    {R : BitVec 64 → Prop}
    (hw : ∀ q, Written (env m0 st.data areas (Host.addrOf (kk + ds.length)).toBitVec) S' q → R q)
    (hR : ∀ q, R q → NativeRustcVm.InRange (fb m0) F q ∨ outs m0 q)
    {Q : MachineState → Prop}
    (cont : ∀ st', RF m0 o' st'.data →
      Match (env m0 st.data areas (Host.addrOf (kk + ds.length)).toBitVec) S' st'.data →
      NativeRustcVm.SameOutside st.data.dmem st'.data.dmem R →
      PcOk (env m0 st.data areas (Host.addrOf (kk + ds.length)).toBitVec) y
        (Host.addrOf (kk + ds.length)) st' → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  refine exec_at hk hx hwf (fun _ _ ↦ rfl) hpc hm fun st' hm' hc ↦ ?_
  obtain ⟨hf', _⟩ := hf.block h.1 F_le hwf hm' hmid slots_le (fun q hq ↦ hR q (hw q hq))
  exact cont st' hf' hm' (fun q hq ↦ hm'.get?_mem0 hwf fun hw' ↦ hq (hw q hw')) hc

/-- A read-only local block whose only writes are to the frame. -/
theorem local_block (h : RoundPolyPre a s x e m0) {o' : Nat} {st : MachineState} (hf : RF m0 8 st.data)
    {ds : List Directive} {kk : Nat} {S' : SState} {y : Exit}
    (hk : ds.IsInfixAt Host.prog kk) (hx : exec ds bodyS = some (S', y))
    (hmid : MidOk F o' slots S' = true) (hw : localWrites S' F) (hpc : st.pc = Host.addrOf kk)
    {Q : MachineState → Prop}
    (cont : ∀ st', RF m0 o' st'.data →
      Match (env m0 st.data [] (Host.addrOf (kk + ds.length)).toBitVec) S' st'.data →
      NativeRustcVm.SameOutside st.data.dmem st'.data.dmem (NativeRustcVm.InRange (fb m0) F) →
      PcOk (env m0 st.data [] (Host.addrOf (kk + ds.length)).toBitVec) y
        (Host.addrOf (kk + ds.length)) st' → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st :=
  block h hf hk hx (wf_frame h hf) (match_frame hf) hmid hpc
    (fun _ hq ↦ written_fb h.1 F_le hw hq) (fun _ hq ↦ .inl hq) cont

end
end NativeRustcVmX64.Sumcheck.RoundPoly
