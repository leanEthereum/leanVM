module

public import NativeRustcVmX64.Tables.TableTerms.FormsStep
public import NativeRustcVmX64.Code.Vm.BufEW30Extend.Names

/-! # The table point and the preserved weighted summand -/

namespace NativeRustcVmX64.Tables.TableTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVm.Bus
open NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.TableTerms
open NativeRustcVm (wordOf ewsOf Apart)

@[expose] public section

def ptI (heights : Array Nat) (m0 : MachineData) (i : Nat) : Array EW :=
  (ptw m0).extract 0 (heights.getD i 0)

structure PointDone [Labels] (a : NativeRustcVm.Region) (heights : Array Nat) (m0 : MachineData)
    (i : Nat) (acc : Acc) (xs : Array EW) (s' : TState) (w : EW) (d : MachineData) : Prop where
  bd : Bd m0 384 N slots (outs m0) 8 d
  fw : FW m0 d (formsW m0 i acc.2.1)
  it : It a m0 i acc.2.2 xs s' d
  pt : NativeRustcVm.BufEWAt d.dmem (evi m0 i) 30 (ptI heights m0 i).toList
  rbx : reg d .rbx = hA m0 + BitVec.ofNat 64 (8 * i)
  r15 : reg d .r15 = evi m0 i
  r12 : reg d .r12 = BitVec.ofNat 64 (23160 * i)
  r13 : reg d .r13 = w.c0.toBitVec
  rbp : reg d .rbp = w.c1.toBitVec
  r14 : reg d .r14 = w.c2.toBitVec

def ptLenS : Sym := .ite (.not (.cmp .ult .W64 (.load 1 0 8) (.load 0 88 8)))
  (.load 0 88 8) (.load 1 0 8)

end

public section

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat}
  {forms : Array (Array FormW)} {m0 : MachineData}

/-- Table `i`'s height in a body. -/
theorem height_word (h : TableTermsPre a s heights forms m0) {o : Nat} {d : MachineData}
    (hb : Bd m0 384 N slots (outs m0) o d) {i : Nat} (hi : i < 6) :
    NativeRustcVm.WordAt d.dmem (hA m0 + BitVec.ofNat 64 (8 * i)) (heights.getD i 0).toUInt64 ∧
      heights.getD i 0 ≤ 30 := by
  have hH := Pre.hts h
  have hsz : heights.size = 6 := hH.1.trans NativeVm.Math.Tables.tablesW_size
  have hw := WordsAt.of_same hH.2.2 (same_readIn h hb (Pre.hs h)) (by simp [hsz])
  rw [wordsAt_iff] at hw
  have hl : i < (heights.toList.map Nat.toUInt64).length := by simp [hsz]; exact hi
  have := hw i hl
  simp only [List.getElem_map, Array.getElem_toList] at this
  rw [NativeVm.Math.Tables.getD_eq_getElem' _ _ (by omega)]
  exact ⟨this, hH.2.1 _ (Array.getElem_mem _)⟩


end

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat}
  {forms : Array (Array FormW)} {m0 : MachineData}

/-- The current row's point is the prefix selected by its height. -/
theorem point_step (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    (hext : Spec (Labels.label NativeRustcVmX64.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    {i : Nat} (hi : i < 6) {acc : Acc} {xs : Array EW} {s' : TState} {w : EW} {d : MachineData}
    (H : Weighted a m0 i acc xs s' w d)
    (cont : ∀ d', PointDone a heights m0 i acc xs s' w d' →
      Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨d', Host.addrOf (k + b13Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨d, Host.addrOf (k + b11Offset)⟩ := by
  have hS := Pre.stack h
  have eo := evi_out h hi
  obtain ⟨hw8, hh30⟩ := height_word h H.bd hi
  let ra := (Host.addrOf (k + b11Offset + b11.length)).toBitVec
  let env := E m0 d [(hA m0 + BitVec.ofNat 64 (8 * i), 8), (evi m0 i, 8)] ra
  have hwf : env.WF := wf_pt h hi H.bd.fr.kept
  have w48 : (Sym.load 0 48 8).eval env = hA m0 + BitVec.ofNat 64 (8 * i) :=
    ld0 (H.fw (48, .ofBitVec (hA m0 + BitVec.ofNat 64 (8 * i))) (by simp [consW, loopW, baseW, walks]))
  have w136 : (Sym.load 0 136 8).eval env = evi m0 i :=
    ld0 (H.fw (136, .ofBitVec (evi m0 i)) (by simp [saveEval]))
  have hm : Match env ptS d :=
    match_body H.bd (rest := [(hA m0 + BitVec.ofNat 64 (8 * i), 8), (evi m0 i, 8)])
      (ret := ra) (sizes := [392, 8, 8]) (aliases := [(.load 0 48 8, 1, 0), (.load 0 136 8, 2, 0)])
      ⟨rfl, rfl, rfl, trivial⟩
      ⟨by change (Sym.load 0 48 8).eval env = _ + 0#64; rw [BitVec.add_zero]; exact w48,
        by change (Sym.load 0 136 8).eval env = _ + 0#64; rw [BitVec.add_zero]; exact w136, trivial⟩
  refine exec_then (infix_of b11_in_code (by simp [b11]) hp) exit_b11 hwf (fun _ _ ↦ rfl) hm
    fun st1 hm1 hpc1 ↦ ?_
  have mid1 : MidOk 384 0 slots S11 = true := by decide +kernel
  have W1 : WrOk S11 [2] = true := by decide +kernel
  have hR2 : ∀ r ∈ [2], ∀ x, [(hA m0 + BitVec.ofNat 64 (8 * i), 8), (evi m0 i, 8)][r - 1]? =
      some x → ∀ q, NativeRustcVm.InRange x.1 x.2 q → NativeRustcVm.InRange (evi m0 i) 8 q := by
    rintro r hr x hx q hq
    simp only [List.mem_singleton] at hr
    subst r
    simp only [Nat.add_one_sub_one, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx
    subst x
    exact hq
  have hb1 := (blockB h H.bd hwf hm1 mid1 W1 fun r hr x hx q hq ↦
    .inr (.inr (evi_in h hi (inRange_mono (hR2 r hr x hx q hq) (by omega))))).1
  have hs1 := same_block hwf hm1 (writesIn_of_mid mid1) (belowRet_of_mid mid1) W1 hR2
  have it1 := H.it.step h hi (hm1.kept hwf) hs1 fun q hq ↦ hq.elim (fun h' ↦ .inl (fr_stack h h'))
    fun h' ↦ .inr (inRange_mono h' (by omega))
  have fw1 := fw_block hwf hm1 (writesIn_of_mid mid1)
    (by simp [formsW, consW, loopW, baseW, cws, walks, saveTab, saveCounts, saveEval, ewW]) (by change missO S11 [40, 64, 72, 80, 88, 96, 48, 56, 144, 152, 160, 104, 128, 112, 120, 136] = true; decide +kernel) H.fw
  have rg : ∀ {r : Reg64} {v : Sym}, S11.reg r = some v → reg st1.data r = v.eval env :=
    fun hv ↦ hm1.regs _ _ hv
  have erdi : reg st1.data .rdi = evi m0 i := (rg (r := .rdi) (v := .load 0 136 8) rfl).trans w136
  have ersi : reg st1.data .rsi = reg m0 .r8 := (rg (r := .rsi) (v := .load 0 80 8) rfl).trans
    (ld0 (H.fw (80, .ofBitVec (reg m0 .r8)) (by simp [consW, loopW, baseW, cws])))
  have ehgt : (Sym.load 1 0 8).eval env = BitVec.ofNat 64 (heights.getD i 0) := by
    change env.load 1 0 8 = _
    rw [load_eq_wordOf]
    change (wordOf d.dmem (hA m0 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 0)).toBitVec = _
    rw [NativeRustcVm.addr_add_zero, NativeRustcVm.wordOf_of_wordAt hw8]
    rfl
  have elen : (Sym.load 0 88 8).eval env = reg m0 .r9 :=
    ld0 (H.fw (88, .ofBitVec (reg m0 .r9)) (by simp [consW, loopW, baseW, cws]))
  have hmin : (reg st1.data .rdx).toNat = min (heights.getD i 0) (reg m0 .r9).toNat := by
    rw [rg (r := .rdx) (v := ptLenS) rfl, ptLenS, eval_ite, eval_not, eval_ult, ehgt, elen,
      toNat_bv (by omega)]
    by_cases hc : heights.getD i 0 < (reg m0 .r9).toNat
    · rw [decide_eq_true hc]
      change (BitVec.ofNat 64 (heights.getD i 0)).toNat = _
      rw [toNat_bv (by omega), Nat.min_eq_left (by omega)]
    · rw [decide_eq_false hc]
      change (reg m0 .r9).toNat = _
      rw [Nat.min_eq_right (by omega)]
  have hz : NativeRustcVm.WordAt st1.data.dmem (evi m0 i) 0 := by
    have := wordAt_written hm1 (r := 2) (o := 0) rfl (by omega) (v := .lit 0) (w := 0) (by decide +kernel) rfl
    rwa [off_zero] at this
  have hle : 384 + bufEWExtendStack ≤ N := by rw [N_eq]; decide
  have hnp := min_le_right (heights.getD i 0) (reg m0 .r9).toNat
  have hpt := rin_sub (o := 0) (k := 24 * min (heights.getD i 0) (reg m0 .r9).toNat) (Pre.pt h)
    (by omega)
  rw [NativeRustcVm.addr_add_zero] at hpt
  have hap : NativeRustcVm.Apart (evi m0 i) (8 + 24 * 30) (reg m0 .r8)
      (24 * min (heights.getD i 0) (reg m0 .r9).toNat) :=
    apart_sub (ev_noWrap h) (Apart.symm' (hpt.2.2 ⟨ev m0, tableEvalsBytes⟩ (by simp [wsL])))
      (show 3808 * i + (8 + 24 * 30) ≤ tableEvalsBytes by
        rw [tableEvals_size_eq]; omega)
  have hb1' : Bd m0 384 N slots (outs m0) 0 st1.data := hb1
  have hsub : 8 + 24 * 30 ≤ 3808 := by omega
  have hpre : BufEWExtendPre 30 st1.data := by
    unfold BufEWExtendPre
    rw [erdi, ersi, hmin, NativeRustcVm.wordOf_of_wordAt hz]
    have r1 := readSlice h hb1' hle (p := evi m0 i) (l := 8 + 24 * 30) ⟨fun j hj ↦ eo.1 j (by omega), NativeRustcVm.NoWrap.mono eo.2.1 hsub⟩ (NativeRustcVm.Apart.mono (n' := 8 + 24 * 30)
        eo.2.2.2.2.1 le_rfl (by omega) le_rfl le_rfl)
    have r2 := readSlice h hb1' hle hpt.1 hpt.2.1
    exact ⟨hb1'.stackOk_at hS (Nat.zero_le _) (by simpa using hle), by decide, r1.1, r2.1, hap,
      r1.2, r2.2⟩
  simp only [PcOk] at hpc1
  refine call_then (env := env) hpc1 hext hpre fun st2 hpc2 hrsp2 hq2 ↦ ?_
  obtain ⟨q0, q1, q2⟩ := hq2
  rw [erdi, NativeRustcVm.wordOf_of_wordAt hz, hmin] at q0
  have hc0 : (0 : UInt64).toNat + min (heights.getD i 0) (reg m0 .r9).toNat ≤ 30 := by
    change 0 + min (heights.getD i 0) (reg m0 .r9).toNat ≤ 30
    omega
  simp only [hc0, ↓reduceIte] at q0
  obtain ⟨al, hbuf⟩ := q0
  unfold Changes at q1
  rw [erdi] at q1
  have hRo : ∀ q, NativeRustcVm.InRange (evi m0 i) (8 + 24 * 30) q → outs m0 q :=
    fun q hq ↦ .inr (.inr (evi_in h hi (inRange_mono hq (by omega))))
  have q1' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem
      (fun q ↦ NativeRustcVm.InRange (evi m0 i) (8 + 24 * 30) q ∨
        NativeRustcVm.InRange (stackBelow st1.data bufEWExtendStack) bufEWExtendStack q) := q1
  have hb2 := call_bd h hb1' hle q2 hrsp2 q1' hRo
  have fw2 := fw_callO h hb1' hle q1' hRo
    (by simp [formsW, consW, loopW, baseW, cws, walks, saveTab, saveCounts, saveEval, ewW]) fw1
  have it2 := It.step h hi it1 q2.2 q1' fun q hq ↦
    hq.elim (fun hq ↦ .inr hq) (fun hq ↦ .inl (callee_stack h hb1' hle hq))
  have hbuf' : NativeRustcVm.BufEWAt st2.data.dmem (evi m0 i) 30 (ptI heights m0 i).toList := by
    have e : (slice st1.data (reg m0 .r8) (reg st1.data .rdx)).toList = (ptI heights m0 i).toList := by
      unfold slice
      rw [hmin, NativeRustcVm.ewsOf_congr (d := m0.dmem) fun j hj ↦
        same_readIn h hb1 (Pre.pt h) j (by omega)]
      unfold ptI ptw slice
      rw [Array.toList_extract, List.toList_toArray, List.toList_toArray, List.extract_eq_take_drop,
        List.drop_zero, Nat.sub_zero, ← ewsOf_take]
    have := hbuf
    rw [ersi] at this
    unfold NativeRustcVm.bufEWOf at this
    rw [NativeRustcVm.wordOf_of_wordAt hz] at this
    rw [show (0 : UInt64).toNat = 0 from rfl, show ewsOf st1.data.dmem (evi m0 i + 8#64) 0 = []
      from rfl, List.nil_append, e] at this
    exact this
  have wf3 : (E m0 st2.data [] 0).WF := wf_nil h hb2.fr.kept
  have hm3 : Match (E m0 st2.data [] 0) sF st2.data := match_body hb2 ⟨rfl, trivial⟩ trivial
  refine at_pc (hpc2.trans (addr_eq (by rw [Nat.add_assoc, b11_next])))
    (exec_then (infix_of b12_in_code (by simp [b12]) hp) exit_b12 wf3 nofun hm3
      fun st3 hm3' hpc3 ↦ ?_)
  have hd3 : st3.data.dmem = st2.data.dmem := hm3'.dmem_eq wf3 (by decide +kernel : S12.mem = [])
  have hb3 := (blockL h hb2 wf3 hm3' (by decide +kernel : MidOk 384 8 slots S12 = true)
    (by decide +kernel)).1
  have hc : cAl.eval (E m0 st2.data [] 0) = false := cAl_eval (b := true) al
  change st3.pc = if cAl.eval _ then Labels.label label_6 else Host.addrOf (k + b12Offset + b12.length) at hpc3
  rw [hc] at hpc3
  have kr : ∀ r ∈ csR, reg st3.data r = reg st1.data r := fun r hr ↦ by
    rw [keeps_reg hm3' (by decide +kernel) hr]
    exact q2.1 r (calleeSaved_of_mem hr)
  obtain ⟨c0, c1, c2⟩ := NativeRustcVm.Transcript.ewAt_iff.mp H.value
  simp only [off_off] at c1 c2
  refine at_pc (hpc3.trans (addr_eq (by rw [Nat.add_assoc, b12_next])))
    (cont st3.data ⟨hb3, FW.of_dmem hd3 fw2, ?_, by rw [hd3]; exact hbuf', ?_, ?_, ?_, ?_, ?_, ?_⟩)
  · exact ⟨by rw [hd3]; exact it2.ts, by rw [hd3]; exact it2.vals,
      fun j hj ↦ by rw [hd3]; exact it2.evs j hj, it2.osz⟩
  · rw [kr .rbx (by simp), rg (r := .rbx) (v := .load 0 48 8) rfl]; exact w48
  · rw [kr .r15 (by simp), rg (r := .r15) (v := .load 0 136 8) rfl]; exact w136
  · rw [kr .r12 (by simp), rg (r := .r12) (v := .reg .r12) rfl]; exact H.r12
  · rw [kr .r13 (by simp), rg (r := .r13) (v := .load 0 16 8) rfl]; exact ld0 c0
  · rw [kr .rbp (by simp), rg (r := .rbp) (v := .load 0 24 8) rfl]; exact ld0 c1
  · rw [kr .r14 (by simp), rg (r := .r14) (v := .load 0 32 8) rfl]; exact ld0 c2

end

end NativeRustcVmX64.Tables.TableTerms
