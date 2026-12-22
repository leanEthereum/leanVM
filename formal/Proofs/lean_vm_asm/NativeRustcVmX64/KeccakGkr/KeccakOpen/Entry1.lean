module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.EntrySqueeze
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names

/-! Batch the committed, input, and running-claim values at the transcript challenge. -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm (Region EWAt)

@[expose] public section

abbrev gammaA (m0 : MachineData) := off (fbA m0) 256
abbrev mulA (m0 : MachineData) := off (fbA m0) 24
abbrev foldedA (m0 : MachineData) := off (fbA m0) 152
abbrev gamma (s : TState) := s.sponge.squeeze.1
abbrev tAfter (s : TState) : TState := {s with sponge := s.sponge.squeeze.2}

structure EntryLocals (m0 d : MachineData) (inst : Array EW) (s : TState) : Prop where
  transcript : frameWord m0 d 0 (tA m0)
  firstPtr : frameWord m0 d 8 (reg m0 .rcx)
  claimPtr : frameWord m0 d 128 (reg m0 .r8)
  instSize : frameWord m0 d 136 (BitVec.ofNat 64 inst.size)
  instPtr : frameWord m0 d 240 (reg m0 .rsi)
  gamma : EWAt d.dmem (gammaA m0) (gamma s)

structure ClaimLimbs (claim : KeccakClaimW) (d : MachineData) : Prop where
  lo : reg d .r15 = claim.value.c0.toBitVec
  mid : reg d .r13 = claim.value.c1.toBitVec
  hi : reg d .r14 = claim.value.c2.toBitVec

structure BeforeBatch (a : Region) (s : TState) (inst : Array EW) (claim : KeccakClaimW)
    (m0 d : MachineData) : Prop where
  body : Body m0 d
  ts : TStateAt d.dmem (tA m0) a (tAfter s)
  locals : EntryLocals m0 d inst s
  value : ClaimLimbs claim d
  product : EWAt d.dmem (mulA m0) (gamma s * openInputValue m0)
  r12 : reg d .r12 = (openCommitted m0).c0.toBitVec
  rbx : reg d .rbx = (openCommitted m0).c1.toBitVec
  rbp : reg d .rbp = (openCommitted m0).c2.toBitVec

structure Batched (a : Region) (s : TState) (inst : Array EW) (claim : KeccakClaimW)
    (m0 d : MachineData) : Prop where
  body : Body m0 d
  ts : TStateAt d.dmem (tA m0) a (tAfter s)
  locals : EntryLocals m0 d inst s
  value : ClaimLimbs claim d
  product : EWAt d.dmem (mulA m0) (gamma s * (openCommitted m0 + gamma s * openInputValue m0))

end

public section

variable {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW} {m0 d d' : MachineData}

/-- Transport the fixed spills and the sampled challenge across a block or a call. -/
theorem EntryLocals.keep (h : EntryLocals m0 d inst s)
    (hw : ∀ o ∈ [0, 8, 128, 136, 240], ∀ j < 8,
      d'.dmem.get? (off (fbA m0) (o + 8 + j)) = d.dmem.get? (off (fbA m0) (o + 8 + j)))
    (hg : ∀ j < 24, d'.dmem.get? (off (fbA m0) (256 + j)) = d.dmem.get? (off (fbA m0) (256 + j))) :
    EntryLocals m0 d' inst s := by
  have keep {o : Nat} {x : BitVec 64} (ho : o ∈ [0, 8, 128, 136, 240]) (hx : frameWord m0 d o x) :
      frameWord m0 d' o x := by
    apply bytesAt_congr hx
    intro j hj
    rw [NativeRustcVm.length_wordBytes] at hj
    rw [off_add]
    exact hw o ho j hj
  refine ⟨keep (by simp) h.transcript, keep (by simp) h.firstPtr, keep (by simp) h.claimPtr,
    keep (by simp) h.instSize, keep (by simp) h.instPtr, ?_⟩
  apply bytesAt_congr h.gamma
  intro j hj
  rw [NativeRustcVm.length_ewBytes] at hj
  rw [off_add]
  exact hg j hj

section
variable [Labels]

/-- The non-frame regions may alias one another; they are read-only. -/
abbrev roEnv (m0 d : MachineData) (rest : List (BitVec 64 × Nat)) (ret : BitVec 64) : Env :=
  { frameEnv m0 d F (argPairs m0 ++ rest) (fun _ ↦ 0) ret with roRegions := List.range' 1 (rest.length + 1) }

theorem ro_wf (h : PreOk a s inst first claim iw m0) (hb : Body m0 d) {rest : List (BitVec 64 × Nat)}
    {ret : BitVec 64} (hr : ∀ p ∈ rest, NativeRustcVm.Mapped m0.dmem p.1 p.2 ∧
      NativeRustcVm.NoWrap p.1 p.2 ∧ NativeRustcVm.Apart (fbA m0) (F + 8) p.1 p.2) :
    (roEnv m0 d rest ret).WFRo := by
  have hwf := args_wf h hb (ret := ret)
  have he : ∀ p ∈ argPairs m0 ++ rest, NativeRustcVm.Mapped d.dmem p.1 p.2 ∧
      NativeRustcVm.NoWrap p.1 p.2 ∧ NativeRustcVm.Apart (fbA m0) (F + 8) p.1 p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hwf.mapped 1 _ _ rfl, hwf.noWrap 1 _ _ rfl, hwf.disjoint 0 1 _ _ _ _ (by native_decide) rfl rfl⟩
    · exact ⟨Mapped.keeps (hr _ hp).1 hb.fr.kept, (hr _ hp).2⟩
  constructor
  · intro r b n hp
    cases r with
    | zero => cases hp; exact hwf.noWrap 0 _ _ rfl
    | succ r => exact (he _ (List.mem_of_getElem? hp)).2.1
  · intro r b n hp
    cases r with
    | zero => cases hp; exact hwf.mapped 0 _ _ rfl
    | succ r => exact (he _ (List.mem_of_getElem? hp)).1
  · intro r r' b b' n n' hro hne hp hp'
    cases r with
    | zero =>
      cases hp
      cases r' with
      | zero => exact (hne rfl).elim
      | succ r' => exact (he _ (List.mem_of_getElem? hp')).2.2
    | succ r =>
      have hrb := (List.getElem?_eq_some_iff.mp hp).1
      change r + 1 < rest.length + 2 at hrb
      exact (hro (List.mem_range'_1.mpr (by omega))).elim

/-- Take the first `n` bytes of a read region for a symbolic alias. -/
theorem read_head (h : PreOk a s inst first claim iw m0) {r : Region} (hr : r ∈ reads a inst m0)
    {n : Nat} (hn : n ≤ r.size) : NativeRustcVm.Mapped m0.dmem r.addr n ∧ NativeRustcVm.NoWrap r.addr n ∧
      NativeRustcVm.Apart (fbA m0) (F + 8) r.addr n := by
  have ha := Areas.ok h.areas (List.mem_append_right _ hr)
  have hs := Areas.stack_read h.areas hr
  refine ⟨fun i hi ↦ ha.1 i (Nat.lt_of_lt_of_le hi hn), ha.2.mono hn, ?_⟩
  change (fbA m0).toNat + (F + 8) ≤ r.addr.toNat ∨ r.addr.toNat + n ≤ (fbA m0).toNat
  have hS := h.stack.1
  have hF : F ≤ N := by native_decide
  unfold NativeRustcVm.Apart at hs
  rw [(context h).fr, (context h).stk] at *
  rcases hs with hs | hs <;> omega

/-- Writes in a read-only environment are confined to the indicated offsets of the frame. -/
theorem ro_writes {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState} {W : Nat → Prop}
    (hwf : (roEnv m0 d rest ret).WFRo) (hm : Match (roEnv m0 d rest ret) S d')
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ F ∧ ∀ j, w.off ≤ j → j < w.off + w.n → W j) :
    NativeRustcVm.SameOutside d.dmem d'.dmem (Touch (fbA m0) (F + 8) W) := by
  intro p hp
  apply hm.get?_mem0_ro hwf
  rintro ⟨w, hw', b, n, hb, hlo, hhi⟩
  obtain ⟨hr, hlim, hW⟩ := hw w hw'
  rw [hr] at hb
  change some (fbA m0, F + 8) = some (b, n) at hb
  obtain ⟨rfl, rfl⟩ := Option.some.inj hb
  have eq : p = off (fbA m0) (p.toNat - (fbA m0).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_off (by have := p.isLt; omega)]
    omega
  exact hp ⟨_, by omega, hW _ (by omega) (by omega), eq⟩

/-- Re-establish the callee-saved spills after a block with read-only aliases. -/
theorem ro_block (h : PreOk a s inst first claim iw m0) (hb : Body m0 d)
    {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState} {o : Nat} {W : Nat → Prop}
    (hwf : (roEnv m0 d rest ret).WFRo) (hm : Match (roEnv m0 d rest ret) S d')
    (hmid : MidOk F o slots S = true) (hW : ∀ i, W i → i < 400)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (Touch (fbA m0) (F + 8) W)) : BodyAt m0 o d' := by
  simp only [MidOk, Bool.and_eq_true, beq_iff_eq] at hmid
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, hk⟩, hsp⟩ := hmid
  have hn := (context h).noWrap_frame
  have hmiss {j : Nat} (hlo : 400 ≤ j) (hhi : j < F + 8) :
      ¬ Touch (fbA m0) (F + 8) W (off (fbA m0) j) := by
    rintro ⟨i, hi, hwi, he⟩
    have := off_inj hn hhi hi he.symm
    have := hW i hwi
    omega
  refine ⟨⟨(hm.regs .rsp _ hsp).trans (eval_ptr0 (d := d) (vars := fun _ ↦ 0) (ret := ret) _), fun p hp ↦ ?_, fun i hi ↦ ?_,
    kept_trans hb.fr.kept (hm.kept_ro hwf), fun r hr hr' ↦ ?_⟩, fun p hp ↦ ?_⟩
  · have := slots_le p hp
    refine bytesAt_congr (hb.fr.slot p hp) fun i hi ↦ ?_
    rw [NativeRustcVm.length_wordBytes] at hi
    rw [off_add]
    exact hs _ (hmiss (by omega) (by omega))
  · exact (hs _ (hmiss (by change 400 ≤ 448 + i; omega) (by omega))).trans (hb.fr.ret i hi)
  · exact (hm.regs r _ (keepsOthers_spec hk hr hr')).trans (hb.fr.regs r hr hr')
  · refine (hs p (fun ⟨j, hj, hj', e⟩ ↦ hp (e ▸ frame_inside h.stack ?_))).trans (hb.same p hp)
    exact inRange_off_self (by have := hW j hj'; change j < 448; omega) (by native_decide)

/-- Interpret the source and destination of an in-frame cubic product. -/
theorem mul_local_arg (h : PreOk a s inst first claim iw m0) (hb : BodyAt m0 0 d)
    {o : Nat} (ho : 8 ≤ o) (hi : o + 24 ≤ F) : EWArgOk d (off (fbA m0) o) ewMulStack :=
  NativeRustcVmX64.Arrays.ewArgOk_local h.stack (by native_decide) ho hi (by simpa only [off_zero] using hb.fr.sp) hb.fr.kept

theorem mul_external_arg (h : PreOk a s inst first claim iw m0) (hb : BodyAt m0 0 d)
    {p : BitVec 64} (hp : ewsRegion p 1 ∈ reads a inst m0) : EWArgOk d p ewMulStack :=
  NativeRustcVmX64.Arrays.ewArgOk_offStack (F := F) h.stack (by native_decide) (by native_decide)
    (by simpa only [off_zero] using hb.fr.sp) hb.fr.kept
    (Areas.ok h.areas (List.mem_append_right _ hp)) (Apart.symm' (Areas.stack_read h.areas hp))

/-- An arithmetic callee writes only its local 24-byte result and its private stack. -/
theorem local_product (h : PreOk a s inst first claim iw m0) (hb : BodyAt m0 0 d)
    {o : Nat} (ho : o + 24 ≤ 400) (hsv : Saved d d') (hsp : rspOf d' = rspOf d + 8#64)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (fun p ↦
      NativeRustcVm.InRange (off (fbA m0) o) 24 p ∨ NativeRustcVm.InRange (stackBelow d ewMulStack) ewMulStack p)) :
    Body m0 d' ∧ NativeRustcVm.SameOutside d.dmem d'.dmem (Stk m0) ∧
    (∀ j < F + 8, (j < o ∨ o + 24 ≤ j) →
      d'.dmem.get? (off (fbA m0) j) = d.dmem.get? (off (fbA m0) j)) := by
  have cx := context h
  have hn : (fbA m0).toNat + 456 ≤ 2 ^ 64 := cx.noWrap_frame
  have hlim : o + 24 ≤ F := by change o + 24 ≤ 448; omega
  have localRange {p : BitVec 64} (hp : NativeRustcVm.InRange (off (fbA m0) o) 24 p) :
      NativeRustcVm.InRange (fbA m0) F p := off_in (cx.noWrap_frame.mono (by omega)) hlim hp
  have miss {j : Nat} (hj : j < F + 8) (hmiss : j < o ∨ o + 24 ≤ j) :
      ¬ NativeRustcVm.InRange (off (fbA m0) o) 24 (off (fbA m0) j) := by
    have hj' : j < 456 := hj
    have hon : (off (fbA m0) o).toNat = (fbA m0).toNat + o := toNat_off (by omega)
    have hjn : (off (fbA m0) j).toNat = (fbA m0).toNat + j := toNat_off (by omega)
    rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; rw [hon]; omega), hon, hjn]
    omega
  have he := NativeRustcVm.SameOutside.mono hs (fun _ hp ↦ Or.symm hp)
  refine ⟨hb.call h.stack (S := ewMulStack) (by native_decide) hsv hsp he (fun p hp ↦ ?_),
    fun p hp ↦ hs p (fun hh ↦ hp (hh.elim (fun hq ↦ cx.inRange_frame (localRange hq))
      (stack_call h.stack hb (by native_decide)))), fun j hj hj' ↦ hs _ (fun hp ↦ ?_)⟩
  · refine ⟨frame_inside h.stack (localRange hp), ?_⟩
    intro ht
    have hna : NativeRustcVm.NoWrap (off (fbA m0) o) 24 := cx.noWrap_frame.sub (by change o+24 ≤ 456; omega)
    have hnb : NativeRustcVm.NoWrap (off (fbA m0) 400) 56 := cx.noWrap_frame.sub (by native_decide)
    rw [inRange_iff' hna, toNat_off (by omega)] at hp
    rw [inRange_iff' hnb, toNat_off (by omega)] at ht
    omega
  · rcases hp with hp | hp
    · exact miss hj hj' hp
    · exact (cx.inRange_callee (hb.at h) (by native_decide) hp).2 (inRange_off_self hj (by native_decide))

end

variable [Host] {k : Nat}

private abbrev claimRegion (m0 : MachineData) : Region := ⟨reg m0 .r8, NativeRustcVm.KeccakGkr.claimBytes⟩
private abbrev claimEnv (m0 d : MachineData) (ret : BitVec 64) :=
  roEnv m0 d [(reg m0 .r8, 24), (reg m0 .r9, 24)] ret

private theorem keep_scalar (h : PreOk a s inst first claim iw m0) {o : Nat} (hb : BodyAt m0 o d)
    {p : BitVec 64} (hp : ewsRegion p 1 ∈ reads a inst m0) :
    NativeRustcVm.ewOf d.dmem p = NativeRustcVm.ewOf m0.dmem p :=
  NativeRustcVm.ewOf_congr fun j hj ↦ read_kept h hb.same hp (inRange_off_self hj (by change 24 ≤ 2 ^ 64; native_decide))

private theorem claim_match (hI : Challenge a s inst m0 d) {ret : BitVec 64} :
    Match (claimEnv m0 d ret) inputMulS d := by
  let e := claimEnv m0 d ret
  have hb : (Sym.reg .rbx).eval e = e.base 2 + BitVec.ofInt 64 0 := by
    change reg d .rbx = reg m0 .r8 + 0#64
    rw [BitVec.add_zero, hI.rbx]
  have hp : (Sym.reg .rbp).eval e = e.base 3 + BitVec.ofInt 64 0 := by
    change reg d .rbp = reg m0 .r9 + 0#64
    rw [BitVec.add_zero, hI.rbp]
  exact match_ofMachine_ro (vars := fun _ ↦ 0) (ret := ret) ⟨rfl, rfl, rfl, rfl, trivial⟩
    ⟨hI.body.fr.rsp_eval (vars := fun _ ↦ 0) (ret := ret), trivial⟩ trivial trivial
    ⟨arg_alias rfl rfl 0, arg_alias rfl rfl 1, arg_alias rfl rfl 2, hb, hp, trivial⟩

/-- Multiply the input-word evaluation by the shared opening challenge. -/
theorem mul_input (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b1Offset)) (hI : Challenge a s inst m0 st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b2Offset) ∧ BeforeBatch a s inst claim m0 u.data) st := by
  let e := claimEnv m0 st.data (Host.addrOf (k + b1Offset + b1.length)).toBitVec
  have hc : claimRegion m0 ∈ reads a inst m0 := by simp [claimRegion, reads]
  have hcom : ewsRegion (reg m0 .r9) 1 ∈ reads a inst m0 := by simp [reads]
  have hin : ewsRegion (stackArg m0 0) 1 ∈ reads a inst m0 := by simp [reads]
  have hwf : e.WFRo := by
    apply ro_wf h hI.body
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact read_head h hc (by change 24 ≤ 1144; native_decide)
    · exact read_head h hcom (by change 24 ≤ 24; native_decide)
  obtain ⟨d, pc⟩ := st
  cases hpc
  refine exec_then_ro (infix_of b1_in_code (by simp [b1]) hp) run_b1 hwf (fun _ _ ↦ rfl)
    (claim_match hI) fun t hm hpt ↦ ?_
  let W (j : Nat) := j < 8 ∨ 136 ≤ j ∧ j < 144
  have hw : ∀ w ∈ (after b1 inputMulS).mem, w.r = 0 ∧ w.off + w.n ≤ F ∧
      ∀ j, w.off ≤ j → j < w.off + w.n → W j := by
    intro w hw
    have ht : ∀ w ∈ (after b1 inputMulS).mem,
        w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 136 ≤ w.off ∧ w.off + w.n ≤ 144) := by native_decide
    obtain ⟨hr, hlim⟩ := ht w hw
    exact ⟨hr, by change w.off + w.n ≤ 448; omega, fun j hlo hhi ↦ by unfold W; omega⟩
  have hs := ro_writes hwf hm (W := W) (after_eq run_b1 ▸ hw)
  have hb : BodyAt m0 0 t.data := ro_block h hI.body hwf hm (by native_decide)
    (by intro j hj; unfold W at hj; omega) hs
  have keep {j : Nat} (hj : j < F + 8) (hm : ¬W j) :
      t.data.dmem.get? (off (fbA m0) j) = d.dmem.get? (off (fbA m0) j) := by
    apply hs
    rintro ⟨i, hi, hw, he⟩
    rw [off_inj (context h).noWrap_frame hj hi he.symm] at hw
    exact hm hw
  have hclaim : EWAt d.dmem (reg m0 .r8) claim.value := by
    refine bytesAt_congr h.claimAt.1 fun j hj ↦ read_kept h hI.body.same hc ?_
    rw [NativeRustcVm.length_ewBytes] at hj
    exact inRange_off_self (by change j < 1144; omega) (by change 1144 ≤ 2 ^ 64; native_decide)
  have hcomm : EWAt d.dmem (reg m0 .r9) (openCommitted m0) := by
    unfold openCommitted
    rw [← keep_scalar h hI.body hcom]
    exact NativeRustcVm.ewAt_of_mapped (Mapped.keeps
      (Areas.ok h.areas (List.mem_append_right _ hcom)).1 hI.body.fr.kept)
  rw [NativeRustcVm.ewAt_iff] at hclaim hcomm
  have l0 : e.load 2 0 8 = claim.value.c0.toBitVec := by
    apply load_of_wordAt
    change NativeRustcVm.WordAt _ (reg m0 .r8 + 0#64) _
    rw [BitVec.add_zero]
    exact hclaim.1
  have l1 : e.load 2 8 8 = claim.value.c1.toBitVec := load_of_wordAt hclaim.2.1
  have l2 : e.load 2 16 8 = claim.value.c2.toBitVec := load_of_wordAt hclaim.2.2
  have c0 : e.load 3 0 8 = (openCommitted m0).c0.toBitVec := by
    apply load_of_wordAt
    change NativeRustcVm.WordAt _ (reg m0 .r9 + 0#64) _
    rw [BitVec.add_zero]
    exact hcomm.1
  have c1 : e.load 3 8 8 = (openCommitted m0).c1.toBitVec := load_of_wordAt hcomm.2.1
  have c2 : e.load 3 16 8 = (openCommitted m0).c2.toBitVec := load_of_wordAt hcomm.2.2
  have ht0 : reg t.data .rdi = mulA m0 := hm.regs _ (.ptr 0 24) (by native_decide)
  have ht1 : reg t.data .rsi = gammaA m0 := hm.regs _ (.ptr 0 256) (by native_decide)
  have ht2 : reg t.data .rdx = stackArg m0 0 := (hm.regs _ (.load 1 0 8) (by native_decide)).trans
    (args_load h hI.body (env := e) rfl rfl (i := 0) (by native_decide))
  have hpre : EWMulPre t.data := by
    unfold EWMulPre
    rw [ht0, ht1, ht2]
    exact ⟨hb.callStack h.stack (by native_decide), mul_local_arg h hb (by native_decide) (by native_decide),
      mul_local_arg h hb (by native_decide) (by native_decide), mul_external_arg h hb hin⟩
  have hg : EWAt t.data.dmem (gammaA m0) (gamma s) := by
    refine bytesAt_congr hI.gamma fun j hj ↦ ?_
    rw [NativeRustcVm.length_ewBytes] at hj
    rw [off_add]
    exact keep (by change 256 + j < 456; omega) (by unfold W; omega)
  refine call_then hpt hmul hpre fun u hpu hsp ⟨he, hmem, hsv⟩ ↦ .done _ ?_
  rw [ht0, ht1, ht2, NativeRustcVm.ewOf_of_ewAt hg, keep_scalar h hb hin] at he
  rw [ht0] at hmem
  obtain ⟨hbody, hms, hframe⟩ := local_product h hb (o := 24) (by native_decide) hsv hsp hmem
  have hu {j : Nat} (hj : j < F + 8) (hW : ¬W j) (ha : j < 24 ∨ 48 ≤ j) :
      u.data.dmem.get? (off (fbA m0) j) = d.dmem.get? (off (fbA m0) j) :=
    (hframe j hj ha).trans (keep hj hW)
  have keepW {o v} (hW : ∀ j < 8, ¬ W (o+8+j)) (hlt : o+16 ≤ F+8) (ha : o+16 ≤ 24 ∨ 48 ≤ o+8)
      (hw : frameWord m0 d o v) : frameWord m0 u.data o v := by
    refine bytesAt_congr hw fun j hj ↦ ?_
    rw [NativeRustcVm.length_wordBytes] at hj
    rw [off_add]
    exact hu (by omega) (hW j hj) (by omega)
  have hl : EntryLocals m0 u.data inst s := by
    refine ⟨keepW (by unfold W; native_decide) (by native_decide) (by native_decide) hI.transcript,
      keepW (by unfold W; native_decide) (by native_decide) (by native_decide) hI.firstPtr, ?_,
      keepW (by unfold W; native_decide) (by native_decide) (by native_decide) hI.instSize,
      keepW (by unfold W; native_decide) (by native_decide) (by native_decide) hI.instPtr, ?_⟩
    · have hq := wordAt_write hm (r := 0) (o := 136) (v := .reg .rbx) (b := fbA m0) (sz := F+8)
          rfl (by native_decide) (by native_decide)
      rw [show (Sym.reg .rbx).eval e = reg m0 .r8 from hI.rbx] at hq
      exact frame_keep hq (fun j hj hj' ↦ hframe j (by change j < 456; omega) (by omega))
    · refine bytesAt_congr hg fun j hj ↦ ?_
      rw [NativeRustcVm.length_ewBytes] at hj
      rw [off_add]
      exact hframe _ (by change 256+j < 456; omega) (by omega)
  have ht : TStateAt u.data.dmem (tA m0) a (tAfter s) := by
    refine hI.ts.frame (kept_trans (hm.kept_ro hwf) hsv.2) (fun _ hq ↦ (context h).stack_not_t hq)
      (R := Stk m0) (fun p hp ↦ (hms p hp).trans (hs p ?_))
    rintro ⟨j, hj, hW, eq⟩
    exact hp (eq ▸ (context h).inRange_frame (inRange_off_self (by unfold W at hW; change j < 448; omega) (by native_decide)))
  exact ⟨by rwa [Nat.add_assoc, b1_next] at hpu, hbody, ht, hl,
    ⟨(hsv.1 .r15 rfl).trans ((hm.regs _ (.load 2 0 8) (by native_decide)).trans l0),
     (hsv.1 .r13 rfl).trans ((hm.regs _ (.load 2 8 8) (by native_decide)).trans l1),
     (hsv.1 .r14 rfl).trans ((hm.regs _ (.load 2 16 8) (by native_decide)).trans l2)⟩, he,
    (hsv.1 .r12 rfl).trans ((hm.regs _ (.load 3 0 8) (by native_decide)).trans c0),
    (hsv.1 .rbx rfl).trans ((hm.regs _ (.load 3 8 8) (by native_decide)).trans c1),
    (hsv.1 .rbp rfl).trans ((hm.regs _ (.load 3 16 8) (by native_decide)).trans c2)⟩

/-- Add the committed value, then multiply by the challenge once more. -/
theorem mul_batch (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b2Offset)) (hI : BeforeBatch a s inst claim m0 st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b3Offset) ∧ Batched a s inst claim m0 u.data) st := by
  let e := frameEnv m0 st.data F [] (fun _ ↦ 0) (Host.addrOf (k + b2Offset + b2.length)).toBitVec
  have hwf : e.WF := frame_only_wf h.stack hI.body.fr.kept
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwf (fun _ _ ↦ rfl) hpc
    (mid_match hI.body) fun t hm hpt ↦ ?_
  have hw : FrameOnly (after b2 midS) := by unfold FrameOnly; native_decide
  have hb : BodyAt m0 0 t.data := hI.body.frameBlock h.stack hwf hm (by native_decide) (after_eq run_b2 ▸ hw)
  have ht0 : reg t.data .rdi = mulA m0 := hm.regs _ (.ptr 0 24) (by native_decide)
  have ht1 : reg t.data .rsi = gammaA m0 := hm.regs _ (.ptr 0 256) (by native_decide)
  have ht2 : reg t.data .rdx = foldedA m0 := hm.regs _ (.ptr 0 152) (by native_decide)
  have hpre : EWMulPre t.data := by
    unfold EWMulPre
    rw [ht0, ht1, ht2]
    exact ⟨hb.callStack h.stack (by native_decide), mul_local_arg h hb (by native_decide) (by native_decide),
      mul_local_arg h hb (by native_decide) (by native_decide), mul_local_arg h hb (by native_decide) (by native_decide)⟩
  have keepB {j : Nat} (hj : j < F + 8) (hlo : 8 ≤ j) (hhi : j < 152 ∨ 176 ≤ j) :
      t.data.dmem.get? (off (fbA m0) j) = st.data.dmem.get? (off (fbA m0) j) :=
    hm.get?_mem0 hwf (not_written0 hwf hm (by native_decide) hj fun w hw hr ↦ by
      have hh : ∀ w ∈ (after b2 midS).mem, w.off + w.n ≤ 8 ∨ (152 ≤ w.off ∧ w.off + w.n ≤ 176) := by native_decide
      have := hh w (by rwa [after_eq run_b2])
      omega)
  have hg : EWAt t.data.dmem (gammaA m0) (gamma s) := by
    refine bytesAt_congr hI.locals.gamma fun j hj ↦ ?_
    rw [NativeRustcVm.length_ewBytes] at hj
    rw [off_add]
    exact keepB (by change 256+j < 456; omega) (by omega) (by omega)
  let x := gamma s * openInputValue m0
  obtain ⟨l0,l1,l2⟩ := NativeRustcVm.ewAt_iff.mp hI.product
  have w0 : e.load 0 24 8 = x.c0.toBitVec := load_of_wordAt l0
  have w1 : e.load 0 32 8 = x.c1.toBitVec := by
    apply load_of_wordAt
    change NativeRustcVm.WordAt st.data.dmem (off (fbA m0) 32) x.c1
    exact (off_add (fbA m0) 24 8) ▸ l1
  have w2 : e.load 0 40 8 = x.c2.toBitVec := by
    apply load_of_wordAt
    change NativeRustcVm.WordAt st.data.dmem (off (fbA m0) 40) x.c2
    exact (off_add (fbA m0) 24 16) ▸ l2
  have hfold : EWAt t.data.dmem (foldedA m0) (openCommitted m0 + x) := by
    let v0 : Sym := .bin .xor .W64 (.reg .r12) (.load 0 24 8)
    let v1 : Sym := .bin .xor .W64 (.reg .rbx) (.load 0 32 8)
    let v2 : Sym := .bin .xor .W64 (.reg .rbp) (.load 0 40 8)
    have he := Match.ewAt_write hm (r := 0) (o := 152) (v0 := v0) (v1 := v1) (v2 := v2) rfl
      (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    change EWAt _ _ ⟨UInt64.ofBitVec (reg st.data .r12 ^^^ e.load 0 24 8),
      UInt64.ofBitVec (reg st.data .rbx ^^^ e.load 0 32 8), UInt64.ofBitVec (reg st.data .rbp ^^^ e.load 0 40 8)⟩ at he
    rw [hI.r12, hI.rbx, hI.rbp, w0, w1, w2, ← UInt64.toBitVec_xor, ← UInt64.toBitVec_xor,
      ← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec] at he
    exact he
  refine call_then hpt hmul hpre fun u hpu hsp ⟨he, hmem, hsv⟩ ↦ .done _ ?_
  rw [ht0, ht1, ht2, NativeRustcVm.ewOf_of_ewAt hg, NativeRustcVm.ewOf_of_ewAt hfold] at he
  rw [ht0] at hmem
  obtain ⟨hbody, hms, hframe⟩ := local_product h hb (o := 24) (by native_decide) hsv hsp hmem
  have heq {j : Nat} (hj : j < F + 8) (hlo : 8 ≤ j) (hm : j < 24 ∨ 48 ≤ j) (hn : j < 152 ∨ 176 ≤ j) :
      u.data.dmem.get? (off (fbA m0) j) = st.data.dmem.get? (off (fbA m0) j) :=
    (hframe j hj hm).trans (keepB hj hlo hn)
  have hl := hI.locals.keep (fun o ho j hj ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> exact heq (by change _ < 456; omega) (by omega) (by omega) (by omega))
    (fun j hj ↦ heq (by change _ < 456; omega) (by omega) (by omega) (by omega))
  have ht := hI.ts.frame (kept_trans (hm.kept hwf) hsv.2) (fun _ hq ↦ (context h).stack_not_t hq)
    (R := Stk m0) (fun p hp ↦ (hms p hp).trans (stack_block h.stack hwf (after_eq run_b2 ▸ hw) hm p hp))
  exact ⟨by rwa [Nat.add_assoc, b2_next] at hpu, hbody, ht, hl,
    ⟨(hsv.1 .r15 rfl).trans ((hm.regs _ (.reg .r15) (by native_decide)).trans hI.value.lo),
     (hsv.1 .r13 rfl).trans ((hm.regs _ (.reg .r13) (by native_decide)).trans hI.value.mid),
     (hsv.1 .r14 rfl).trans ((hm.regs _ (.reg .r14) (by native_decide)).trans hI.value.hi)⟩, he⟩

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
