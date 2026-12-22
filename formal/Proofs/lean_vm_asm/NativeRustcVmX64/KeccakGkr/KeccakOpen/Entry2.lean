module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Entry1

public import Bridge.NativeRustcVmX64.Code.Vm.SumcheckOfSumcheckPlain.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalars.Names

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVmX64.Vm.KeccakOpen LeanVM.Protocol.Verifier
open NativeRustcVm (Region)

public section

abbrev scClaim (s : TState) (claim : KeccakClaimW) (m0 : MachineData) :=
  claim.value + s.sponge.squeeze.1 * (openCommitted m0 + s.sponge.squeeze.1 * openInputValue m0)

abbrev scRun (s : TState) (inst : Array EW) (claim : KeccakClaimW) (m0 : MachineData) :=
  (sumcheckPlain (scClaim s claim m0) 3 (inst.size + qkeccakSlotBits)).run {s with sponge := s.sponge.squeeze.2}

abbrev pointA (m0 : MachineData) := off (oA m0) 8
abbrev slicesA (m0 : MachineData) := off (oA m0) 872
abbrev valueA (m0 : MachineData) := mulA m0
abbrev scInputA (m0 : MachineData) := off (fbA m0) 280

structure AfterSc (a : Region) (s : TState) (inst : Array EW) (claim : KeccakClaimW)
    (m0 d : MachineData) : Prop where
  body : Body m0 d
  out : SumcheckOut d.dmem (tA m0) a (valueA m0) (pointA m0) (scRun s inst claim m0)
  pointLen : NativeRustcVm.WordAt d.dmem (oA m0) (inst.size + qkeccakSlotBits).toUInt64
  r14 : reg d .r14 = BitVec.ofNat 64 inst.size
  r13 : reg d .r13 = tA m0
  r15 : reg d .r15 = oA m0
  rbx : reg d .rbx = pointA m0
  locals : EntryLocals m0 d inst s






variable [Host] {k : Nat} {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 : MachineData}

theorem sc_wf (h : PreOk a s inst first claim iw m0) {d : MachineData} (hb : Body m0 d)
    {ret : BitVec 64} : (frameEnv m0 d F (argPairs m0 ++ [(oA m0, 2408)]) (fun _ ↦ 0) ret).WF := by
  have hwa := args_wf h hb (ret := ret)
  have har := Areas.apart_read h.areas o_mem (r := argsRegion m0 3) (by simp [reads])
  have hw := Areas.ok h.areas (List.mem_append_left _ o_mem)
  have hap := Areas.apart_stack h.areas o_mem
  refine frame_wf ⟨Mapped.keeps (frame_mapped h.stack (by native_decide)) hb.fr.kept, frame_noWrap h.stack (by native_decide)⟩
    (fun p hp ↦ ?_) ?_
  · simp only [argPairs, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨hwa.mapped 1 _ _ rfl, hwa.noWrap 1 _ _ rfl⟩
    · exact ⟨Mapped.keeps hw.1 hb.fr.kept, hw.2⟩
  · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_pair.mpr (Apart.symm' har)⟩
    intro p hp
    simp only [argPairs, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hwa.disjoint 0 1 _ _ _ _ (by native_decide) rfl rfl
    change NativeRustcVm.Apart (fbA m0) (F + 8) (oA m0) 2408
    change NativeRustcVm.Apart (oA m0) 2408 (stackBelow m0 N) (N + 8) at hap
    unfold NativeRustcVm.Apart at hap ⊢
    rw [(context h).fr, (context h).stk] at *
    have := h.stack.1
    have : F ≤ N := by native_decide
    omega

private theorem out_match (h : PreOk a s inst first claim iw m0) {d : MachineData} (hb : Body m0 d) {ret : BitVec 64} :
    Match (frameEnv m0 d F (argPairs m0 ++ [(oA m0, 2408)]) (fun _ ↦ 0) ret) outS d :=
  match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial
    ⟨arg_alias rfl rfl 0, arg_alias rfl rfl 1, arg_alias rfl rfl 2,
      by change (frameEnv m0 d F (argPairs m0 ++ [(oA m0, 2408)]) (fun _ ↦ 0) ret).load 1 16 8 = oA m0 + 0#64
         rw [BitVec.add_zero]
         exact args_load h hb rfl rfl (i := 2) (by native_decide), trivial⟩

theorem got_sub {l : Label} {b : BitVec 64} {o n N₀ : Nat}
    (hn : 0 < n) (hl : o + n ≤ N₀) (hno : NativeRustcVm.NoWrap b N₀)
    (ha : NativeRustcX64.Apart (gotAddr l) 8 b N₀) : NativeRustcX64.Apart (gotAddr l) 8 (off b o) n := by
  have hn' : b.toNat + N₀ ≤ 2 ^ 64 := hno
  unfold NativeRustcX64.Apart at ha ⊢
  rw [toNat_off (by omega)]
  omega

private theorem got_stack_sub (h : PreOk a s inst first claim iw m0)
    {l : Label} (hl : l ∈ ["memcpy"]) {o n : Nat} (hn : 0 < n) (ho : o + n ≤ F + 8) :
    NativeRustcX64.Apart (gotAddr l) 8 (off (fbA m0) o) n := by
  apply got_sub hn ho (frame_noWrap h.stack (by native_decide))
  have hap : NativeRustcVm.Apart (gotAddr l) 8 (stackBelow m0 N) (N + 8) := (h.got.1 l hl).2.2.1
  unfold NativeRustcVm.Apart at hap
  unfold NativeRustcX64.Apart
  rw [(context h).fr]
  rw [(context h).stk] at hap
  have := h.stack.1
  have : F ≤ N := by native_decide
  omega

private theorem outTag_kept (h : PreOk a s inst first claim iw m0) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (oA m0) 8 q) {o n : Nat}
    (ho : 8 ≤ o) (hn : 0 < n) (hle : o + n ≤ 2408) :
    ¬NativeRustcVm.InRange (off (oA m0) o) n q := by
  have hno : NativeRustcVm.NoWrap (oA m0) 2408 := (Areas.ok h.areas (List.mem_append_left _ o_mem)).2
  rw [← off_zero (oA m0)] at hq
  exact off_disj hno (by native_decide) hn (by native_decide) hle (Or.inl ho) hq

theorem out_not_t (h : PreOk a s inst first claim iw m0) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (oA m0) 2408 q) :
    ¬NativeRustcVm.InRange (tA m0) tstateBytes q ∧ ¬NativeRustcVm.InRange a.addr a.size q := by
  have ho := (Areas.ok h.areas (List.mem_append_left _ o_mem)).2
  have hap := List.rel_of_pairwise_cons (List.Pairwise.of_cons h.areas.2.1) (List.mem_cons_self (a := oRegion m0))
  exact ⟨not_inRange_of_apart (Apart.symm' hap) ho h.ts.footprint.1.2 hq,
    not_inRange_of_apart (Areas.apart_read h.areas o_mem (.head _)) ho h.ts.footprint.2.1.2 hq⟩

private theorem written_out (h : PreOk a s inst first claim iw m0)
    {d : MachineData} {ret : BitVec 64} {S : SState} {q : BitVec 64}
    (hwf : (frameEnv m0 d F (argPairs m0 ++ [(oA m0, 2408)]) (fun _ ↦ 0) ret).WF)
    (hw : ∀ w ∈ S.mem, (w.r = 0 ∧ w.off + w.n ≤ F) ∨ (w.r = 2 ∧ w.off + w.n ≤ 8))
    (hq : Written (frameEnv m0 d F (argPairs m0 ++ [(oA m0, 2408)]) (fun _ ↦ 0) ret) S q) :
    Stk m0 q ∨ NativeRustcVm.InRange (oA m0) 8 q := by
  obtain ⟨w, hw₁, b, sz, hh, h1, h2⟩ := hq
  rcases hw w hw₁ with ⟨hr, hle⟩ | ⟨hr, hle⟩
  · rw [hr] at hh
    change some (fbA m0, F + 8) = some (b, sz) at hh
    have hb : fbA m0 = b := (Prod.mk.inj (Option.some.inj hh)).1
    rw [← hb] at h1 h2
    have hn := frame_noWrap h.stack (F := F) (by native_decide)
    have hqf : NativeRustcVm.InRange (fbA m0) F q := by
      rw [inRange_iff' (hn.mono (Nat.le_add_right F 8))]
      change (fbA m0).toNat ≤ q.toNat ∧ q.toNat < (fbA m0).toNat + F
      change (fbA m0).toNat + w.off ≤ q.toNat at h1
      change q.toNat < (fbA m0).toNat + w.off + w.n at h2

      omega
    exact Or.inl (inRange_frame_stack h.stack.2.1 h.stack.1 (by native_decide) hqf)
  · rw [hr] at hh
    change some (oA m0, 2408) = some (b, sz) at hh
    have hb : oA m0 = b := (Prod.mk.inj (Option.some.inj hh)).1
    rw [← hb] at h1 h2
    apply Or.inr
    have hn : NativeRustcVm.NoWrap (oA m0) 2408 := hwf.noWrap 2 (oA m0) 2408 rfl
    rw [inRange_iff' (hn.mono (by decide : 8 ≤ 2408))]
    omega

private def scWrites (w : Write) : Prop :=
  (w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 280 ≤ w.off ∧ w.off + w.n ≤ 304)) ∨
    (w.r = 2 ∧ w.off + w.n ≤ 8)

omit [Host] in
theorem frame_miss {m0 : MachineData} (hn : NativeRustcVm.NoWrap (fbA m0) (F + 8))
    {o n j : Nat} (hn0 : 0 < n) (ho : o + n ≤ F + 8) (hj : j < F + 8)
    (hm : j < o ∨ o + n ≤ j) :
    ¬NativeRustcVm.InRange (off (fbA m0) o) n (off (fbA m0) j) := by
  intro hq
  have hOne : NativeRustcVm.InRange (off (fbA m0) j) 1 (off (fbA m0) j) := by
    simpa only [off_zero] using
      (inRange_off_self (b := off (fbA m0) j) (N := 1) (j := 0) (by native_decide) (by native_decide))
  exact off_disj hn hn0 (by native_decide) ho (by omega)
    (hm.elim (fun h ↦ .inr (by omega)) .inl) hq hOne

/-- Sumcheck consumes its cubic claim by pointer, returning its verdict and value in an `Option<EW>`. -/
theorem sumcheck_open (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (hsc : ∀ a s x, Spec (Labels.label NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s x) (SumcheckPlainPost a s x))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b3Offset))
    (hI : Batched a s inst claim m0 st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b4Offset) ∧ AfterSc a s inst claim m0 u.data) st := by
  let e := frameEnv m0 st.data F (argPairs m0 ++ [(oA m0,2408)]) (fun _ ↦ 0)
    (Host.addrOf (k + b3Offset + b3.length)).toBitVec
  have hwf : e.WF := sc_wf h hI.body
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 hwf (fun _ _ ↦ rfl) hpc
    (out_match h hI.body) fun m hm hpc' ↦ ?_
  have hw : ∀ w ∈ (after b3 outS).mem, scWrites w := by unfold scWrites; native_decide
  have hw' := after_eq run_b3 ▸ hw
  have hwn {q : BitVec 64} (hq : Written e _ q) :=
    written_out h hwf (fun w hwm ↦ (hw' w hwm).elim (fun ⟨hr, hlim⟩ ↦
      .inl ⟨hr, by change w.off + w.n ≤ 448; omega⟩) .inr) hq
  have hb : BodyAt m0 0 m.data := hI.body.block h.stack hwf hm (by native_decide) fun _ hh ↦
    (hwn hh).elim (fun hq ↦ ⟨_, .head _, hq⟩) (fun hq ↦
      (external_out h o_mem (inRange_mono hq (by change 8 ≤ 2408; native_decide))).1)
  let ns := inst.size + qkeccakSlotBits
  have hns : ns ≤ 36 := by have hi := h.instMax; change inst.size + 6 ≤ 36; omega
  have hns' : 0 < 24 * ns := by change 0 < 24 * (inst.size + 6); omega
  have hnr : 8 + 24 * ns ≤ 2408 := by omega
  let nS : Sym := .bin .add .W64 (.load 0 144 8) (.lit 6)
  have hnS : nS.eval e = BitVec.ofNat 64 ns := by
    change e.load 0 144 8 + BitVec.ofNat 64 6 = _
    rw [frame_load (o := 136) hI.locals.instSize, ← BitVec.ofNat_add]
    rfl
  have hlen : NativeRustcVm.WordAt m.data.dmem (oA m0) ns.toUInt64 := by
    have hlen := wordAt_write hm (r := 2) (b := oA m0) (sz := 2408) (o := 0)
      (v := nS) rfl (by native_decide) (by native_decide)
    rw [off_zero, hnS] at hlen
    exact hlen
  have ht : reg m.data .rsi = tA m0 :=
    (hm.regs _ (.load 0 8 8) (by native_decide)).trans (frame_load (o := 0) hI.locals.transcript)
  have ho : reg m.data .rdi = valueA m0 := hm.regs _ (.ptr 0 24) (by native_decide)
  have hc : reg m.data .rdx = scInputA m0 := hm.regs _ (.ptr 0 280) (by native_decide)
  let ptS : Sym := .bin .add .W64 (.load 1 16 8) (.lit 8)
  have hptS : ptS.eval e = pointA m0 := by
    change e.load 1 16 8 + 8#64 = _
    rw [args_load h hI.body (env := e) rfl rfl (i := 2) (by native_decide)]
    rfl
  have h8 : reg m.data .r8 = pointA m0 := (hm.regs _ ptS (by native_decide)).trans hptS
  have h4 : reg m.data .rcx = 3#64 := hm.regs _ (.lit 3) (by native_decide)
  have h9 : (reg m.data .r9).toNat = ns := by
    rw [show reg m.data .r9 = nS.eval e from hm.regs _ nS (by native_decide),
      hnS, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hC : NativeRustcVm.EWAt m.data.dmem (scInputA m0) (scClaim s claim m0) := by
    let v0 : Sym := .bin .xor .W64 (.reg .r15) (.load 0 24 8)
    let v1 : Sym := .bin .xor .W64 (.reg .r13) (.load 0 32 8)
    let v2 : Sym := .bin .xor .W64 (.reg .r14) (.load 0 40 8)
    have hz := Match.ewAt_write hm (r := 0) (o := 280) (v0 := v0) (v1 := v1) (v2 := v2) rfl
      (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    let x := gamma s * (openCommitted m0 + gamma s * openInputValue m0)
    obtain ⟨l0,l1,l2⟩ := NativeRustcVm.ewAt_iff.mp hI.product
    have w0 : e.load 0 24 8 = x.c0.toBitVec := load_of_wordAt l0
    have w1 : e.load 0 32 8 = x.c1.toBitVec := by
      apply load_of_wordAt
      change NativeRustcVm.WordAt st.data.dmem (off (fbA m0) 32) x.c1
      exact off_add (fbA m0) 24 8 ▸ l1
    have w2 : e.load 0 40 8 = x.c2.toBitVec := by
      apply load_of_wordAt
      change NativeRustcVm.WordAt st.data.dmem (off (fbA m0) 40) x.c2
      exact off_add (fbA m0) 24 16 ▸ l2
    change NativeRustcVm.EWAt _ _ ⟨UInt64.ofBitVec (reg st.data .r15 ^^^ e.load 0 24 8),
      UInt64.ofBitVec (reg st.data .r13 ^^^ e.load 0 32 8), UInt64.ofBitVec (reg st.data .r14 ^^^ e.load 0 40 8)⟩ at hz
    rw [hI.value.lo, hI.value.mid, hI.value.hi, w0, w1, w2, ← UInt64.toBitVec_xor, ← UInt64.toBitVec_xor,
      ← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec] at hz
    exact hz
  have cx := context h
  have hat := hb.at h
  have hSc : F + sumcheckPlainStack ≤ N := by native_decide
  have hts : TStateAt m.data.dmem (tA m0) a (tAfter s) :=
    hI.ts.frame (hm.kept hwf) (R := fun q ↦ Stk m0 q ∨ NativeRustcVm.InRange (oA m0) 8 q)
      (fun _ hq ↦ hq.elim cx.stack_not_t (fun hq ↦ out_not_t h (inRange_mono hq (by native_decide))))
      (fun _ hq ↦ hm.get?_mem0 hwf fun hh ↦ hq (hwn hh))
  have hn : NativeRustcVm.NoWrap (oA m0) 2408 := (Areas.ok h.areas (List.mem_append_left _ o_mem)).2
  have pointApart {o n : Nat} (hon : o + n ≤ F) :
      NativeRustcVm.Apart (off (fbA m0) o) n (pointA m0) (24 * ns) := by
    have hap := cx.apart_of_stack (Areas.apart_stack h.areas o_mem) hon
    exact (Apart.symm' hap).mono_right (by change (oA m0).toNat ≤ (off (oA m0) 8).toNat; rw [toNat_off (by
      have : (oA m0).toNat + 2408 ≤ 2 ^ 64 := hn; omega)]; omega)
      (by change (pointA m0).toNat + 24 * ns ≤ (oA m0).toNat + 2408
          rw [toNat_off (by have : (oA m0).toNat + 2408 ≤ 2 ^ 64 := hn; omega)]; omega)
  have localApart : NativeRustcVm.Apart (scInputA m0) 24 (valueA m0) 32 := by
    have hn' : (fbA m0).toNat + 456 ≤ 2 ^ 64 := cx.noWrap_frame
    change (off (fbA m0) 280).toNat + 24 ≤ (off (fbA m0) 24).toNat ∨ _
    rw [toNat_off (by omega), toNat_off (by omega)]
    omega
  have hpre : SumcheckPlainPre a (tAfter s) (scClaim s claim m0) m.data := by
    unfold SumcheckPlainPre SumcheckOk SumcheckClaimOk
    rw [ht, ho, hc, h8, h4, h9]
    refine ⟨⟨cx.stackOk hat hSc, cx.rcAt hat hSc, hts, cx.tstateOk hat hSc,
      by native_decide, by native_decide, cx.outOk_frame hat hSc (by native_decide) (by native_decide), out_ok h hb hSc hns' hnr,
      pointApart (by native_decide), ?_⟩,
      hC, cx.outOk_frame hat hSc (by native_decide) (by native_decide), localApart, pointApart (by native_decide)⟩
    apply protectedGot h hb hSc
    intro l hl x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h.got.1 l hl).2.2.2 _ (by simp [openWrites, tA])
    · exact (h.got.1 l hl).2.2.2 _ (by simp [reads])
    · exact got_stack_sub h hl (o := 24) (n := 32) (by native_decide) (by native_decide)
    · exact got_sub hns' hnr hn
        ((h.got.1 l hl).2.2.2 (oA m0, 2408) (List.mem_map.mpr ⟨oRegion m0, List.mem_append_left _ o_mem, rfl⟩))
    · exact got_stack_sub h hl (o := 280) (n := 24) (by native_decide) (by native_decide)
    · exact (h.got.1 l hl).2.2.2 _ (by simp [reads, rcRegion])
  refine call_then hpc' (hsc a _ _) hpre fun u hpu hsp ⟨hout, hmem, hsv⟩ ↦ .done _ ?_
  rw [ht, ho, h8, h4, h9] at hout
  rw [ht, ho, h8, hc, h9] at hmem
  have hs : NativeRustcVm.SameOutside m.data.dmem u.data.dmem
      (fun q ↦ NativeRustcVm.InRange (stackBelow m.data sumcheckPlainStack) sumcheckPlainStack q ∨
        NativeRustcVm.InRange (valueA m0) 32 q ∨ NativeRustcVm.InRange (scInputA m0) 24 q ∨
        NativeRustcVm.InRange (pointA m0) (24 * ns) q ∨ NativeRustcVm.InRange (tA m0) tstateBytes q) :=
    NativeRustcVm.SameOutside.mono hmem fun _ hq ↦ by
      rcases hq with hq | hq | hq | hq | hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inr (.inl hq)))
      · exact .inr (.inr (.inr (.inr hq)))
      · exact .inr (.inr (.inl hq))
      · exact .inl hq
  have qPt {q : BitVec 64} (hq : NativeRustcVm.InRange (pointA m0) (24 * ns) q) :=
    external_sub h (o := 8) hnr hq
  have qT {q : BitVec 64} (hq : NativeRustcVm.InRange (tA m0) tstateBytes q) := external_out h t_mem hq
  have hfN := cx.noWrap_frame
  have hf0 {o n : Nat} (hn : 0 < n) (hon : o+n ≤ 400) {q : BitVec 64}
      (hq : NativeRustcVm.InRange (off (fbA m0) o) n q) :
      Out m0 q ∧ ¬ NativeRustcVm.InRange (off (fbA m0) 400) 56 q :=
    ⟨frame_inside h.stack (off_in (hfN.mono (by omega)) (by change o+n ≤ 448; omega) hq),
      off_disj hfN hn (by native_decide) (by change o+n ≤ 456; omega) (by native_decide) (.inl hon) hq⟩
  have hb' := hb.call h.stack hSc hsv hsp hs (fun q hq ↦ by
    rcases hq with hv | hc | hp | ht
    · exact hf0 (by native_decide) (by native_decide) hv
    · exact hf0 (by native_decide) (by native_decide) hc
    · exact ⟨(qPt hp).1, fun hq ↦ (qPt hp).2 (protected_tail h.stack hq)⟩
    · exact ⟨(qT ht).1, fun hq ↦ (qT ht).2 (protected_tail h.stack hq)⟩)
  have keep {j : Nat} (hj : j < F + 8) (hlo : 8 ≤ j) (h1 : j < 24 ∨ 56 ≤ j) (h2 : j < 280 ∨ 304 ≤ j) :
      u.data.dmem.get? (off (fbA m0) j) = st.data.dmem.get? (off (fbA m0) j) := by
    refine (hs _ ?_).trans (hm.get?_mem0 hwf (not_written0 hwf hm (by native_decide) hj ?_))
    · have hJ : NativeRustcVm.InRange (fbA m0) (F + 8) (off (fbA m0) j) := inRange_off_self hj (by native_decide)
      rintro (hc | hv | hi | hp | ht)
      · exact (cx.inRange_callee hat hSc hc).2 hJ
      · exact frame_miss hfN (by native_decide) (by native_decide) hj h1 hv
      · exact frame_miss hfN (by native_decide) (by native_decide) hj h2 hi
      · exact (qPt hp).2 hJ
      · exact (qT ht).2 hJ
    · intro w hw hr
      rcases hw' w hw with ⟨_, hlim⟩ | ⟨hh, _⟩
      · omega
      · omega
  have hlocals := hI.locals.keep (fun o ho j hj ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> exact keep (by change _ < 456; omega) (by omega) (by omega) (by omega))
    (fun j hj ↦ keep (by change _ < 456; omega) (by omega) (by omega) (by omega))
  have hlen' : NativeRustcVm.WordAt u.data.dmem (oA m0) ns.toUInt64 := by
    refine bytesAt_congr hlen fun i hi ↦ hs _ ?_
    rw [NativeRustcVm.length_wordBytes] at hi
    have hiR : NativeRustcVm.InRange (oA m0) 8 (off (oA m0) i) := inRange_off_self hi (by native_decide)
    have hoR : NativeRustcVm.InRange (oA m0) 2408 (off (oA m0) i) := inRange_mono hiR (by native_decide)
    have hmissFrame := (external_out h o_mem hoR).2
    rintro (hc | hv | hi' | hp | ht')
    · exact not_inRange_of_apart (Areas.apart_stack h.areas o_mem) hn (noWrap_stackBelow h.stack)
        hoR (inRange_mono (stack_call h.stack hb hSc hc) (Nat.le_add_right N 8))
    · exact hmissFrame (off_in hfN (by native_decide) hv)
    · exact hmissFrame (off_in hfN (by native_decide) hi')
    · exact outTag_kept h hiR (by native_decide) hns' hnr hp
    · exact (out_not_t h hoR).1 ht'
  have h15 : reg m.data .r15 = oA m0 := by
    have hv := hm.regs .r15 (.load 1 16 8) (by native_decide)
    exact hv.trans (args_load h hI.body (env := e) rfl rfl (i := 2) (by native_decide))
  exact ⟨by rwa [Nat.add_assoc, b3_next] at hpu, hb', hout, hlen',
    (hsv.1 .r14 rfl).trans ((hm.regs _ (.load 0 144 8) (by native_decide)).trans (frame_load (o := 136) hI.locals.instSize)),
    (hsv.1 .r13 rfl).trans ((hm.regs _ (.load 0 8 8) (by native_decide)).trans (frame_load (o := 0) hI.locals.transcript)),
    (hsv.1 .r15 rfl).trans h15, (hsv.1 .rbx rfl).trans ((hm.regs _ ptS (by native_decide)).trans hptS), hlocals⟩

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
