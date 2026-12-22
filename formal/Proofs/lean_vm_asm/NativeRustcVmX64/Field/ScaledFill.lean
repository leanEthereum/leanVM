module

public import NativeRustcVmX64.Field.ScaledFill.Table
public import Bridge.NativeRustcVmX64.Code.Vm.ScaledFill.Names

/-! x86-64 `Scaled::fill`: the prologue copies the input and writes three table descriptors.
Each group advances the monomial by `y`; within a group, each window advances it by `x^6`. -/

namespace NativeRustcVmX64.Field.ScaledFill

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Vm.ScaledFill
  NativeRustcVmX64.Field NativeRustcVmX64.Arrays NativeRustcVmX64.Field.Lin
open NativeRustcVm (WordAt EWsAt EWAt)

public section

set_option linter.concreteInstances false

private structure Head (m0 : MachineData) (t : Nat) (m : MachineData) : Prop where
  body : B m0 m
  descs : Descs m0 m.dmem
  w8 : WordAt m.dmem (fb m0 + BitVec.ofNat 64 8) (mono m0 t).c2
  w16 : WordAt m.dmem (fb m0 + BitVec.ofNat 64 16) (mono m0 t).c0
  rdx : reg m .rdx = (mono m0 t).c1.toBitVec
  rcx : reg m .rcx = BitVec.ofNat 64 t
  sizes : ∀ j < 11 * t, ((done m0 t 0).getD j #[]).size = 64
  tabs : ∀ j < 11 * t, EWsAt m.dmem (tab m0 j) ((done m0 t 0).getD j #[]).toList

private theorem keep_frame [Labels] {m0 st m : MachineData} {S : SState} {L : Nat}
    (hm : Match (frameEnv m0 st 280) S m) (hwf : (frameEnv m0 st 280).WF)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ L) {p : BitVec 64}
    (hp : ¬((fb m0).toNat ≤ p.toNat ∧ p.toNat < (fb m0).toNat + L)) :
    m.dmem.get? p = st.dmem.get? p :=
  hm.get?_mem0 hwf fun ⟨w, hw', b, sz, hb, hlo, hhi⟩ ↦ by
    obtain ⟨hr, hoff⟩ := hw w hw'
    rw [hr] at hb
    change some (fb m0, 288) = some (b, sz) at hb
    cases hb
    exact hp ⟨by omega, by omega⟩

private theorem keep_word [Labels] {m0 st m : MachineData} {S : SState} {L : Nat}
    (hpre : ScaledFillPre m0) (hm : Match (frameEnv m0 st 280) S m)
    (hwf : (frameEnv m0 st 280).WF) (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ L)
    {o : Nat} (ho : L ≤ o ∧ o + 8 ≤ 288) {w : UInt64}
    (h : WordAt st.dmem (fb m0 + BitVec.ofNat 64 o) w) :
    WordAt m.dmem (fb m0 + BitVec.ofNat 64 o) w :=
  wordAt_congr h fun i hi ↦ keep_frame hm hwf hw
    (by rw [addr_add, fbo_toNat hpre (by omega)]; omega)

private theorem move_body [Labels] {m0 st m : MachineData} {S : SState} {L : Nat}
    (hpre : ScaledFillPre m0) (hb : B m0 st) (hm : Match (frameEnv m0 st 280) S m)
    (hwf : (frameEnv m0 st 280).WF) (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ L)
    (hL : L ≤ 232) (hr : S.reg .rsp = some (.ptr 0 8)) : B m0 m := by
  have hno := (geo hpre).2.1
  refine ⟨hm.regs .rsp _ hr, ?_, fun r h hn ↦ absurd (all_slotted r h) hn, ?_,
    fun p h ↦ hm.kept hwf p (hb.kept p h)⟩
  · intro p hp i hi
    simp only [List.length_map, List.length_range] at hi
    have hs := slots_ok p hp
    rw [addr_add, keep_frame hm hwf hw (by rw [fbo_toNat hpre (by omega)]; omega), ← addr_add]
    exact hb.frame p hp i (by simpa using hi)
  · intro p hp
    refine (keep_frame hm hwf hw (fun hx ↦ hp (Or.inr ?_))).trans (hb.same p hp)
    have hh : InRange (fb m0) 280 p := by
      rw [Sym.inRange_iff (by omega)]
      omega
    exact hh

private theorem keep_table [Labels] {m0 st m : MachineData} {S : SState} {L : Nat}
    (hpre : ScaledFillPre m0) (hm : Match (frameEnv m0 st 280) S m)
    (hwf : (frameEnv m0 st 280).WF) (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ L)
    (hl : L ≤ 288) {j : Nat} (hj : j < 33) {xs : List EW} (hx : xs.length = 64)
    (h : EWsAt st.dmem (tab m0 j) xs) : EWsAt m.dmem (tab m0 j) xs := by
  obtain ⟨hD, hfb, hap⟩ := geo hpre
  have ht := tab_toNat hpre hj
  refine ewsAt_congr h fun i hi ↦ keep_frame hm hwf hw ?_
  rw [hx] at hi
  rw [toNat_add_ofNat _ _ (by omega), ht]
  omega

private theorem keep_descs [Labels] {m0 st m : MachineData} {S : SState} {L : Nat}
    (hpre : ScaledFillPre m0) (hm : Match (frameEnv m0 st 280) S m)
    (hwf : (frameEnv m0 st 280).WF) (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ L)
    (hL : L ≤ 184) (hd : Descs m0 st.dmem) : Descs m0 m.dmem :=
  hd.congr fun j hj hj' ↦ keep_frame hm hwf hw (by rw [fbo_toNat hpre (by omega)]; omega)

private theorem all_tables {d : DataMem} {b : BitVec 64} {xs : Array (Array EW)}
    (hs : xs.size = 33) (hz : ∀ j < 33, (xs.getD j #[]).size = 64)
    (ht : ∀ j < 33, EWsAt d (b + BitVec.ofNat 64 (1536 * j)) (xs.getD j #[]).toList) :
    NativeRustcVm.Field.ScaledAt d b ⟨xs⟩ := by
  refine ⟨hs, fun j hj ↦ ?_⟩
  have hj' : j < 33 := hs ▸ hj
  have hget : xs.getD j #[] = xs[j]'hj := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
  obtain ⟨ha, hb⟩ := And.intro (hz j hj') (ht j hj')
  rw [hget] at ha hb
  exact ⟨ha, hb⟩

private theorem model_tables (m0 : MachineData) : Scaled.fill (r0 m0) = ⟨done m0 3 0⟩ := by
  rw [done, show (limbAcc (mono m0 3) 0).1 = #[] from rfl, Array.append_empty]
  simp only [Scaled.fill, groups, mono, Array.empty_append]

variable [Host] {k : Nat}

set_option maxRecDepth 2000 in
private theorem entry (hp : Placed code k) {m0 : MachineData} (hpre : ScaledFillPre m0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b3Offset) ∧ Head m0 0 st.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  let E := Env.ofMachine m0 [(fb m0, 288), (reg m0 .rsi, 24)]
  have he : E.WF := wf_two hpre.1 (fun _ h ↦ h) hpre.2.2.2.1 (apart_symm hpre.2.2.2.2)
  have hm : Match E entryS m0 := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨show rspOf m0 = fb m0 + BitVec.ofInt 64 280 from by
        have h : fb m0 + BitVec.ofInt 64 280 = rspOf m0 + BitVec.ofNat 64 0 := frame_rsp 280 0
        simpa only [add_ofNat_zero] using h.symm,
      show reg m0 .rsi = reg m0 .rsi + BitVec.ofInt 64 0 by simp, trivial⟩ trivial trivial trivial
  obtain ⟨hx, hsp, hcx, hdx, hslots, hwr, w8, w16, hdesc⟩ := entry_cert
  have hb := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hb e0.run he (by rw [hx]; nofun) hm fun st hm' hpc ↦ ?_
  rw [hx] at hpc
  simp only [PcOk] at hpc
  have hl : label_1Offset = b3Offset := by native_decide
  have hsame := same01 hm' he (k0 := 280) (k1 := 0) (by native_decide) (by native_decide) (fun w h ↦ Or.inl (hwr _ h))
  have hbody : B m0 st.data :=
    ⟨hm'.regs .rsp _ hsp, fun p hp' ↦ hm'.bytesAt_write (r := 0) rfl
      (by have := slots_ok p hp'; omega) (hslots p hp'),
      fun r hr hn ↦ absurd (all_slotted r hr) hn, fun p hp' ↦ hsame p
        (fun h ↦ hp' (Or.inr h)) (by simp [InRange]), hm'.kept he⟩
  have hew : ewArg (E.load 1 0 8) (E.load 1 8 8) (E.load 1 16 8) = mono m0 0 := by
    unfold mono
    simpa [E, add_ofNat_zero] using (ewOf_loads E 1 0).symm
  refine .done _ ⟨by simpa only [hl] using hpc.trans (hp.label label_1_at), hbody, ?_,
    ?_, ?_, ?_, hm'.regs .rcx _ hcx, fun j hj ↦ absurd hj (by omega), fun j hj ↦ absurd hj (by omega)⟩
  · intro t ht
    obtain ⟨ha, hn⟩ := hdesc t ht
    have ev : (descS t).eval E = tab m0 (11 * t) := by
      interval_cases t
      · change reg m0 .rdi = _; simp [tab, dst]
      · rfl
      · change BitVec.ofNat 64 33792 + reg m0 .rdi = _
        exact BitVec.add_comm _ _
    have a := wordAt_of_write hm' (r := 0) (b := fb m0) rfl (by omega) ha
    rw [ev] at a
    have n := wordAt_of_write hm' (r := 0) (b := fb m0) (sz := 288) rfl (by omega) hn
    rw [show (Sym.lit 11).eval E = (11 : UInt64).toBitVec from rfl, UInt64.ofBitVec_toBitVec] at n
    exact ⟨a, n⟩
  · have a := wordAt_of_write hm' (r := 0) (b := fb m0) rfl (by decide : 8 + 8 ≤ 288) w8
    rw [show UInt64.ofBitVec ((Sym.load 1 16 8).eval E) = (mono m0 0).c2 from congrArg EW.c2 hew] at a
    exact a
  · have a := wordAt_of_write hm' (r := 0) (b := fb m0) rfl (by decide : 16 + 8 ≤ 288) w16
    rw [show UInt64.ofBitVec ((Sym.load 1 0 8).eval E) = (mono m0 0).c0 from congrArg EW.c0 hew] at a
    exact a
  · exact (hm'.regs .rdx _ hdx).trans
      ((UInt64.toBitVec_ofBitVec _).symm.trans (congrArg (fun x : EW ↦ x.c1.toBitVec) hew))

private theorem start_group (hp : Placed code k) {m0 : MachineData} (hpre : ScaledFillPre m0)
    {t : Nat} (ht : t < 3) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b3Offset))
    (hi : Head m0 t st.data) : Eventually (step1 Host.exe)
      (fun st' ↦ st'.pc = Host.addrOf (k + b5Offset) ∧ TInv m0 t 0 st'.data) st := by
  let E := frameEnv m0 st.data 280
  have he : E.WF := hi.body.wf hpre.1 le_rfl
  have hm : Match E (headS t) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hi.body.rsp, hi.rcx, trivial⟩ trivial trivial trivial
  obtain ⟨h3, h4, x3, x4, sp, r8, bp, r9, r13, r10, wr, w24, w56, w64⟩ := head_cert t ht
  have hb := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hl : ∀ {o : Nat} {w : UInt64}, WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 o) w →
      (Sym.load 0 o 8).eval E = w.toBitVec := fun h ↦ load_word (r := 0) h
  obtain ⟨ha, hn⟩ := hi.descs t ht
  refine exec_at (S' := (head3 t).1) (x := (head3 t).2) hb h3 he
    (by rw [x3]; nofun) hpc hm fun s hm1 hp1 ↦ ?_
  rw [x3] at hp1
  simp only [PcOk, eval_test, hl hn, show ((11 : UInt64).toBitVec == 0#64) = false by native_decide,
    Bool.false_eq_true, ↓reduceIte] at hp1
  refine exec_at (S' := (head4 t).1) (x := (head4 t).2) (hb4 hp) h4 he
    (by rw [x4]; nofun) (by rw [hp1, Nat.add_assoc, b3_next]) hm1 fun s' hm2 hp2 ↦ ?_
  rw [x4] at hp2
  simp only [PcOk] at hp2
  have hw : ∀ w ∈ (head4 t).1.mem, w.r = 0 ∧ w.off + w.n ≤ 72 :=
    fun w hw ↦ ⟨(wr w hw).1, (wr w hw).2.2⟩
  have p8 := (hm2.regs .r8 _ r8).trans ((hl ha).trans (UInt64.toBitVec_ofBitVec _))
  have limit : (limitS t).eval E = tab m0 (11 * t + 11) := by
    unfold limitS
    have hc : ((Sym.bin .mul .W64 (.load 0 (192 + 16 * t) 8) (.lit 2)).eval E) = 22#64 := by
      change BinOp.apply .mul .W64 ((Sym.load 0 (192 + 16 * t) 8).eval E) 2#64 = _
      rw [hl hn]
      native_decide
    rw [eval_add, hl ha, UInt64.toBitVec_ofBitVec, eval_shl_lit _ (by native_decide), eval_add, hc, hl hn,
      show (((11 : UInt64).toBitVec + 22#64) <<< 9) = 16896#64 by native_decide]
    rw [addr_add]
    exact addr_eq (by omega)
  have keptLo {o : Nat} {w : UInt64} (h : o + 8 ≤ 24)
      (hw0 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 o) w) :=
    wordAt_congr hw0 fun i hi' ↦ hm2.get?_mem0 he fun ⟨w', hw', b, sz, hb', hlo, hhi⟩ ↦ by
      have hw' := wr w' hw'
      rw [hw'.1] at hb'
      change some (fb m0, 288) = some (b, sz) at hb'
      cases hb'
      rw [addr_add, fbo_toNat hpre (by omega)] at hlo
      omega
  have h24 := wordAt_of_write hm2 (r := 0) (b := fb m0) rfl (by decide : 24 + 8 ≤ 288) w24
  have h56 := wordAt_of_write hm2 (r := 0) (b := fb m0) rfl (by decide : 56 + 8 ≤ 288) w56
  have h64 := wordAt_of_write hm2 (r := 0) (b := fb m0) rfl (by decide : 64 + 8 ≤ 288) w64
  rw [limit] at h64
  have e24 : (Sym.reg .rdx).eval E = (mono m0 t).c1.toBitVec := hi.rdx
  rw [e24, UInt64.ofBitVec_toBitVec] at h24
  refine .done _ ⟨by rw [hp2, Nat.add_assoc, b4_next], move_body hpre hi.body hm2 he hw (by native_decide) sp,
    ⟨keptLo (by native_decide) hi.w8, keptLo (by native_decide) hi.w16, h24, h56, h64,
      keep_descs hpre hm2 he hw (by native_decide) hi.descs⟩, ht, by native_decide, p8, ?_,
    (hm2.regs .r9 _ r9).trans (hl hi.w16), (hm2.regs .r13 _ r13).trans hi.rdx,
    (hm2.regs .r10 _ r10).trans (hl hi.w8), hi.sizes, ?_⟩
  · show s'.data.regs.get64 .rbp = _
    rw [hm2.regs .rbp _ bp, eval_add, hl ha, UInt64.toBitVec_ofBitVec, eval_lit]
    rfl
  · intro j hj
    exact keep_table hpre hm2 he hw (by native_decide) (by omega)
      (by rw [Array.length_toList]; exact hi.sizes j (by omega)) (hi.tabs j (by omega))

private theorem next_group (hp : Placed code k) {m0 : MachineData} (hpre : ScaledFillPre m0)
    {t : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b8Offset)) (hi : TInv m0 t 11 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Host.addrOf (k + if t + 1 = 3 then b9Offset else b3Offset) ∧ Head m0 (t + 1) st'.data) st := by
  let E := frameEnv m0 st.data 280
  have he : E.WF := hi.body.wf hpre.1 le_rfl
  have hm : Match E (midS 280) st.data := hi.body.mid_match
  have h8 : exec b8 (midS 280) = some (midS 280, .jump label_6) := by native_decide
  have hb8 := b8_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hb2 := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨hx, hcx, hdx, hr, hw, w8, w16⟩ := switch_cert
  refine exec_at hb8 h8 he (by intro l h; cases h) hpc hm fun s hm1 hp1 ↦ ?_
  have hl6 : label_6Offset = b2Offset := by native_decide
  refine exec_at hb2 sw.run he (by rw [hx]; nofun) (by simpa only [hl6] using hp1.trans (hp.label label_6_at))
    hm1 fun s' hm2 hp2 ↦ ?_
  have ld : ∀ {o : Nat} {w : UInt64}, WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 o) w →
      (Sym.load 0 o 8).eval E = w.toBitVec := fun h ↦ load_word (r := 0) h
  have hn : nextLimb.eval E = BitVec.ofNat 64 (t + 1) := by
    rw [nextLimb, eval_add, ld hi.loc.w56, eval_lit]
    exact (BitVec.ofNat_add (n := 64) t 1).symm
  have l8 := wordAt_of_write hm2 (r := 0) (b := fb m0) rfl (by decide : 8 + 8 ≤ 288) w8
  have l16 := wordAt_of_write hm2 (r := 0) (b := fb m0) rfl (by decide : 16 + 8 ≤ 288) w16
  rw [ld hi.loc.w24, UInt64.ofBitVec_toBitVec] at l8
  rw [ld hi.loc.w8, UInt64.ofBitVec_toBitVec] at l16
  have ht := hi.t3
  refine .done _ ⟨?_, move_body hpre hi.body hm2 he hw (by native_decide) hr,
    keep_descs hpre hm2 he hw (by native_decide) hi.loc.descs, l8, l16, ?_,
    (hm2.regs .rcx _ hcx).trans hn, ?_, ?_⟩
  · rw [hx] at hp2
    simp only [PcOk, eval_cmp_eq, hn, eval_lit] at hp2
    by_cases h : t + 1 = 3
    · have hl : label_7Offset = b9Offset := by native_decide
      rw [h, show (BitVec.ofNat 64 3 == BitVec.ofNat 64 3) = true by native_decide, ite_eq_left rfl] at hp2
      simpa only [h, ↓reduceIte, hl] using hp2.trans (hp.label label_7_at)
    · have e : (BitVec.ofNat 64 (t + 1) == BitVec.ofNat 64 3) = false := by
        rw [beq_ofNat _ (by native_decide), toNat_ofNat_lt (by omega)]
        exact decide_eq_false h
      rw [e] at hp2
      simpa only [Bool.false_eq_true, ↓reduceIte, h, Nat.add_assoc, b2_next] using hp2
  · show s'.data.regs.get64 .rdx = _
    rw [hm2.regs .rdx _ hdx]
    change BinOp.apply .xor .W64 ((Sym.load 0 16 8).eval E) ((Sym.load 0 8 8).eval E) = _
    rw [xor_apply, ld hi.loc.w16, ld hi.loc.w8]
    exact (UInt64.toBitVec_xor _ _).symm
  · intro j hj
    rw [done_next]
    exact hi.sizes j (by omega)
  · intro j hj
    rw [done_next]
    exact keep_table hpre hm2 he hw (by native_decide) (by omega)
      (by rw [Array.length_toList]; exact hi.sizes j (by omega)) (hi.tabs j (by omega))

private theorem run_tables (hp : Placed code k) {m0 : MachineData} (hpre : ScaledFillPre m0)
    {t : Nat} (n j : Nat) (hlen : j + n = 11) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + if j = 11 then b8Offset else b5Offset)) (hi : TInv m0 t j st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b8Offset) ∧ TInv m0 t 11 s.data) st := by
  induction n generalizing j st with
  | zero =>
    have hj : j = 11 := by omega
    subst hj
    exact .done _ ⟨by simpa using hpc, hi⟩
  | succ n ih =>
    have hj : j < 11 := by omega
    refine Eventually.bind (table_step hp hpre hj (by simpa [show j ≠ 11 by omega] using hpc) hi) ?_
    rintro s (⟨hlt, hs, hsI⟩ | ⟨he, hs, hsI⟩)
    · exact ih (j + 1) (by omega) (by simpa [show j + 1 ≠ 11 by omega] using hs) hsI
    · exact .done _ ⟨hs, hsI⟩

private theorem finish (hp : Placed code k) {m0 : MachineData} (hpre : ScaledFillPre m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b9Offset)) (hi : Head m0 3 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧
      rspOf st'.data = rspOf m0 + 8#64 ∧ ScaledFillPost m0 st'.data) st := by
  have hb := b9_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨hres, hmem, hx⟩ := epi_cert
  refine exec_at hb epi.run (hi.body.wf (vars := fun _ ↦ 0) (ret := 0) hpre.1 le_rfl)
    (by rw [hx]; nofun) hpc hi.body.mid_match fun s hm hp' ↦ ?_
  rw [hx] at hp'
  obtain ⟨hp', hr, hd, hs⟩ := hi.body.done hpre.1 le_rfl hm hp' hres hmem
    (ret_not_in hpre.1 hpre.2.1.2 hpre.2.2.1)
  refine .done _ ⟨hp', hr, ?_, fun p hp' ↦ by rw [hd]; exact hi.body.same p hp', hs⟩
  intro a ha
  have ha' : r0 m0 = a := NativeRustcVm.ewOf_of_ewAt ha
  rw [← ha', hd]
  rw [model_tables]
  exact all_tables (size_done m0 3 0) hi.sizes hi.tabs

private theorem run_groups (hp : Placed code k) {m0 : MachineData} (hpre : ScaledFillPre m0)
    (n t : Nat) (hlen : t + n = 3) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + if t = 3 then b9Offset else b3Offset)) (hi : Head m0 t st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧
      rspOf st'.data = rspOf m0 + 8#64 ∧ ScaledFillPost m0 st'.data) st := by
  induction n generalizing t st with
  | zero =>
    have ht : t = 3 := by omega
    subst ht
    exact finish hp hpre (by simpa using hpc) hi
  | succ n ih =>
    have ht : t < 3 := by omega
    refine Eventually.bind (start_group hp hpre ht (by simpa [show t ≠ 3 by omega] using hpc) hi)
      fun s ⟨hs, hsI⟩ ↦ ?_
    refine Eventually.bind (run_tables hp hpre 11 0 rfl hs hsI) fun s' ⟨hs', hsI'⟩ ↦ ?_
    exact Eventually.bind (next_group hp hpre hs' hsI') fun u ⟨hu, huI⟩ ↦ ih (t + 1) (by omega) hu huI

/-- **`Scaled::fill` writes the model's three groups of tables.** -/
theorem scaledFill_spec (hp : Placed code k) :
    Spec (Labels.label NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre ScaledFillPost := by
  intro m h
  rw [hp.label NativeRustcVmX64.Vm.ScaledFill.entry_at]
  exact Eventually.bind (entry hp h) fun st ⟨hpc, hi⟩ ↦ run_groups hp h 3 0 rfl hpc hi

end

end NativeRustcVmX64.Field.ScaledFill
