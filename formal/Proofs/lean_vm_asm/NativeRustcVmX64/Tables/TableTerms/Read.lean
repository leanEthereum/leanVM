module

public import NativeRustcVmX64.Tables.TableTerms.Calls
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalars.Names

/-!
# Reading the row's evaluations
-/

namespace NativeRustcVmX64.Tables.TableTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVm.Bus
open NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.TableTerms
open NativeRustcVm (wordOf ewsOf)
open NativeRustcVm.Tables.TableTerms

@[expose] public section

def ewW (o : Nat) (x : EW) : List (Nat × UInt64) := [(o, x.c0), (o + 8, x.c1), (o + 16, x.c2)]

def baseW (m0 : MachineData) (i : Nat) : List (Nat × UInt64) := cws m0 ++ walks m0 i

/-- The running sum and the `TABLES` offset, saved before `read_scalars`. -/
def sumW (i : Nat) (f : EW) : List (Nat × UInt64) :=
  [(96, f.c0), (104, .ofBitVec (BitVec.ofNat 64 (32 * i))), (112, f.c1), (120, f.c2)]

def loopW (m0 : MachineData) (i : Nat) (f : EW) : List (Nat × UInt64) := baseW m0 i ++ sumW i f

/-- **Table `i`'s evaluations read**: the body, the frame's words, the evaluations' pointer
(R15), the width (RBP), the entry (R13) and the forms (RBX); the iteration's outputs. -/
structure Rd [Labels] (a : NativeRustcVm.Region) (s : TState) (heights : Array Nat)
    (forms : Array (Array FormW)) (m0 : MachineData) (i : Nat) (acc : Acc) (si : TState)
    (xs : Array EW) (s' : TState) (d : MachineData) : Prop where
  bd : Bd m0 272 N slots (outs m0) 8 d
  fw : FW m0 d (loopW m0 i acc.1)
  r15 : reg d .r15 = evi m0 i + 736#64
  rbp : reg d .rbp = BitVec.ofNat 64 (tb i).width
  r13 : reg d .r13 = evi m0 i
  rbx : reg d .rbx = fR m0 i + (BitVec.ofNat 64 lit% (2 * formBufBytes + 8))
  it : It a m0 i acc.2 xs s' d
  run : preRun heights forms (wts m0) (fpw m0) (ptw m0) i s = some (acc, si)
  rs : (readScalars (tb i).width).run si = some (xs, s')

end

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat}
  {forms : Array (Array FormW)} {m0 : MachineData}

omit [Host] in
theorem baseW_le (m0 : MachineData) (i : Nat) :
    ∀ p ∈ baseW m0 i, 8 ≤ p.1 ∧ p.1 + 8 ≤ 280 := by
  simp [baseW, cws, walks]

omit [Host] in
theorem loopW_le (m0 : MachineData) (i : Nat) (f : EW) :
    ∀ p ∈ loopW m0 i f, 8 ≤ p.1 ∧ p.1 + 8 ≤ 280 := by
  simp [loopW, baseW, cws, walks, sumW]

theorem T_eq : T = (Labels.label tablesL).toBitVec := rfl

theorem alias_tab {d : MachineData} {i : Nat} {ret : BitVec 64}
    (hsi : reg d .rsi = BitVec.ofNat 64 (32 * i)) :
    (Sym.bin .add .W64 (.reg .rsi) (.label tablesL)).eval
        (E m0 d [(T + BitVec.ofNat 64 (32 * i), 32)] ret) =
      (E m0 d [(T + BitVec.ofNat 64 (32 * i), 32)] ret).base 1 + BitVec.ofInt 64 0 := by
  change reg d .rsi + (Labels.label tablesL).toBitVec =
    T + BitVec.ofNat 64 (32 * i) + BitVec.ofInt 64 0
  rw [hsi, T_eq, ofInt_zero64, BitVec.add_zero, BitVec.add_comm]

omit [Host] in
theorem calleeSaved_of_mem {r : Reg64} (h : r ∈ csR) : calleeSaved r = true := by
  simp only [csR, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [Host] in
theorem ult_lit (x : BitVec 64) {v : Nat} (hv : v < 2 ^ 64) :
    CmpOp.apply .ult .W64 x (BitVec.ofNat 64 v) = decide (x.toNat < v) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

omit [Host] in
/-- A failed table: the whole run fails. -/
theorem R_none (hh : heights.size = 6) (hf : forms.size = 6) {i : Nat} (hi : i < 6) {f : EW}
    {o : Array (Array EW × Array EW)} {si : TState}
    (hrun : preRun heights forms (wts m0) (fpw m0) (ptw m0) i s = some ((f, o), si))
    (hr : (readScalars (tb i).width).run si = none) : R heights forms m0 s = none := by
  have h1 : preRun heights forms (wts m0) (fpw m0) (ptw m0) (i + 1) s = none := by
    rw [preRun_succ hh hf (wts_size m0) hi, hrun]
    show (tableTermsStep (fpw m0) (ptw m0) (f, o) _).run si = none
    rw [step_run, hr]
    rfl
  rw [R, run_full hh hf (wts_size m0), preRun_none hh hf (wts_size m0) h1]

/-- The state at the call to `read_scalars`, with the row width stored before the payload. -/
structure Reading (a : NativeRustcVm.Region) (m0 : MachineData) (i : Nat) (acc : Acc)
    (si : TState) (d : MachineData) : Prop where
  bd : Bd m0 272 N slots (outs m0) 0 d
  fw : FW m0 d (loopW m0 i acc.1)
  ts : TStateAt d.dmem (tA m0) a si
  evs : ∀ j (hj : j < acc.2.size), TableEvalAt d.dmem (evi m0 j) acc.2[j]
  len : NativeRustcVm.WordAt d.dmem (evi m0 i + 728#64) (.ofBitVec (BitVec.ofNat 64 (tb i).width))
  arg0 : reg d .rdi = tA m0
  arg1 : reg d .rsi = evi m0 i + 736#64
  arg2 : (reg d .rdx).toNat = (tb i).width
  r15 : reg d .r15 = evi m0 i + 736#64
  rbp : reg d .rbp = BitVec.ofNat 64 (tb i).width
  r13 : reg d .r13 = evi m0 i
  rbx : reg d .rbx = fR m0 i + (BitVec.ofNat 64 lit% (2 * formBufBytes + 8))

private theorem prepare_read (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    {i : Nat} (hi : i < 6) {acc : Acc} {si : TState} {d : MachineData}
    (H : Head a s heights forms m0 i acc si d) {Q : MachineState → Prop}
    (cont : ∀ st2, st2.pc = Labels.label NativeRustcVmX64.Vm.TStateReadScalars.entryLabel →
      retOf st2.data = Host.addrOf (k + b2Offset + b2.length) → Reading a m0 i acc si st2.data →
      Eventually (step1 Host.exe) Q st2) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b1Offset)⟩ := by
  have hwl := width_le hi
  let tab := T + BitVec.ofNat 64 (32 * i)
  have hwf1 : (E m0 d [(tab, 32)] 0).WF := wf_tab h hi H.bd.fr.kept
  have hm1 : Match (E m0 d [(tab, 32)] 0) tabS d :=
    match_body H.bd ⟨rfl, rfl, trivial⟩ ⟨alias_tab H.rsi, trivial⟩
  refine exec_then (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwf1 nofun hm1
    fun st1 hm1' hpc1 ↦ ?_
  have hmem1 : S1.mem = [] := by decide +kernel
  have hd1 : st1.data.dmem = d.dmem := hm1'.dmem_eq hwf1 hmem1
  have hww : wordOf d.dmem (tab + 8#64) = tablesWords.getD (4 * i + 1) 0 :=
    tw_get h H.bd hi (o := 1) (by decide)
  have hwidth : (SBool.cmp .ult .W64 (.load 1 8 8) (.lit lit% (widthCap + 1))).eval (E m0 d [(tab, 32)] 0) = true := by
    change CmpOp.apply .ult .W64 ((E m0 d [(tab, 32)] 0).load 1 8 8) (BitVec.ofNat 64 lit% (widthCap + 1)) = true
    rw [ult_lit _ (by decide), load_eq_wordOf]
    change decide ((wordOf d.dmem (tab + 8#64)).toBitVec.toNat < lit% (widthCap + 1)) = true
    rw [UInt64.toNat_toBitVec, hww, tw_width hi]
    exact decide_eq_true (by omega)
  have ebp : reg st1.data .rbp = BitVec.ofNat 64 (tb i).width := by
    change st1.data.regs.get64 .rbp = _
    rw [hm1'.regs .rbp (.load 1 8 8) rfl]
    change (E m0 d [(tab, 32)] 0).load 1 8 8 = _
    rw [load_eq_wordOf]
    apply BitVec.eq_of_toNat_eq
    change (wordOf d.dmem (tab + 8#64)).toBitVec.toNat = _
    rw [hww, UInt64.toNat_toBitVec, tw_width hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change st1.pc = if !(SBool.cmp .ult .W64 (.load 1 8 8) (.lit lit% (widthCap + 1))).eval _ then
    Labels.label label_6 else Host.addrOf (k + b1Offset + b1.length) at hpc1
  rw [hwidth] at hpc1
  have hb1 := (blockB h H.bd hwf1 hm1' (by decide +kernel : MidOk 272 8 slots S1 = true)
    (os := []) (by decide +kernel) nofun).1
  have kr1 : ∀ r ∈ [Reg64.rdi, .rsi, .rcx, .rdx, .rbx, .r13], reg st1.data r = reg d r :=
    fun r hr ↦ keeps_reg hm1' (by decide +kernel) hr
  have fw1 : FW m0 st1.data (baseW m0 i) := FW.of_dmem hd1 H.fw
  have e13 : reg st1.data .r13 = evi m0 i := (kr1 .r13 (by simp)).trans H.r13
  let ra := (Host.addrOf (k + b2Offset + b2.length)).toBitVec
  let e2 := E m0 st1.data [(evi m0 i, lit% tableEvalBytes)] ra
  have hwf2 : e2.WF := wf_ev h hi hb1.fr.kept
  have hm2 : Match e2 evS st1.data :=
    match_body hb1 (rest := [(evi m0 i, lit% tableEvalBytes)]) (ret := ra)
      (sizes := [280, lit% tableEvalBytes]) (aliases := [(.reg .r13, 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨by change reg st1.data .r13 = evi m0 i + 0#64; rw [BitVec.add_zero]; exact e13, trivial⟩
  refine at_pc (hpc1.trans (addr_eq (by rw [Nat.add_assoc, b1_next])))
    (exec_then (infix_of b2_in_code (by simp [b2]) hp) exit_b2 hwf2 (fun _ _ ↦ rfl) hm2
      fun st2 hm2' hpc2 ↦ ?_)
  have hmid2 : MidOk 272 0 slots S2 = true := by decide +kernel
  have hRev : ∀ r ∈ [1], ∀ x, [(evi m0 i, lit% tableEvalBytes)][r - 1]? = some x →
      ∀ q, NativeRustcVm.InRange x.1 x.2 q → NativeRustcVm.InRange (evi m0 i) lit% tableEvalBytes q := by
    intro r hr x hx q hq
    simp only [List.mem_singleton] at hr
    subst r
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hx
    subst x
    exact hq
  obtain ⟨hb2', hs2⟩ := blockB h hb1 hwf2 hm2' hmid2 (os := [1]) (by decide +kernel) fun r hr x hx q hq ↦
    .inr (.inr (evi_in h hi (hRev r hr x hx q hq)))
  have hs2' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem
      (fun q ↦ NativeRustcVm.InRange (stackBelow m0 N) N q ∨
        NativeRustcVm.InRange (evi m0 i) lit% tableEvalBytes q) :=
    NativeRustcVm.SameOutside.mono hs2 fun q hq ↦ hq.imp_right fun ⟨r, hr, x, hx, hq⟩ ↦
      hRev r hr x hx q hq
  have rg2 : ∀ {r : Reg64} {v : Sym}, S2.reg r = some v → reg st2.data r = v.eval e2 :=
    fun hv ↦ hm2'.regs _ _ hv
  have fw2 : FW m0 st2.data (loopW m0 i acc.1) := by
    apply FW.append (fw_block hwf2 hm2' (writesIn_of_mid hmid2)
      (fun p hp ↦ (baseW_le m0 i p hp).2)
      (by change missO S2 [8, 56, 64, 72, 80, 40, 48] = true; decide +kernel) fw1)
    intro p hp
    simp only [sumW, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact wroteW hm2' (by omega) (v := .reg .rdi)
        (by change WordW 0 96 (.reg .rdi) S2; decide +kernel) ((kr1 .rdi (by simp)).trans H.rdi)
    · exact wroteW hm2' (by omega) (v := .reg .rsi)
        (by change WordW 0 104 (.reg .rsi) S2; decide +kernel) ((kr1 .rsi (by simp)).trans H.rsi)
    · exact wroteW hm2' (by omega) (v := .reg .rdx)
        (by change WordW 0 112 (.reg .rdx) S2; decide +kernel) ((kr1 .rdx (by simp)).trans H.rdx)
    · exact wroteW hm2' (by omega) (v := .reg .rcx)
        (by change WordW 0 120 (.reg .rcx) S2; decide +kernel) ((kr1 .rcx (by simp)).trans H.rcx)
  have hlen2 : NativeRustcVm.WordAt st2.data.dmem (evi m0 i + 728#64)
      (.ofBitVec (BitVec.ofNat 64 (tb i).width)) :=
    wordAt_written hm2' (r := 1) (o := 728) rfl (by omega) (v := .reg .rbp) (by decide +kernel) ebp
  have hts2 : TStateAt st2.data.dmem (tA m0) a si :=
    ts_keep h hi (hm2'.kept hwf2) hs2' (fun q hq ↦ hq)
      (by change TStateAt st1.data.dmem (tA m0) a si; rw [hd1]; exact H.ts)
  have evs2 : ∀ j (hj : j < acc.2.size), TableEvalAt st2.data.dmem (evi m0 j) acc.2[j] :=
    evs_keep h hi hs2' (fun q hq ↦ hq.imp_right .inl) (by rw [H.osz])
      (fun j hj ↦ by rw [hd1]; exact H.evs j hj)
  have ev736 : (Sym.bin .add .W64 (.reg .r13) (.lit 736)).eval e2 = evi m0 i + 736#64 := by
    rw [eval_add, eval_reg, e13]
    rfl
  have ex0 : reg st2.data .rdi = tA m0 :=
    (rg2 (r := .rdi) (v := .load 0 80 8) rfl).trans
      (ld0 (fw1 (80, .ofBitVec (tA m0)) (by simp [baseW, cws])))
  have ex2 : (reg st2.data .rdx).toNat = (tb i).width := by
    rw [rg2 (r := .rdx) (v := .reg .rbp) rfl]
    change (reg st1.data .rbp).toNat = _
    rw [ebp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change st2.pc = Labels.label NativeRustcVmX64.Vm.TStateReadScalars.entryLabel ∧
    retOf st2.data = Host.addrOf (k + b2Offset + b2.length) at hpc2
  refine cont st2 hpc2.1 hpc2.2 ⟨hb2', fw2, hts2, evs2, hlen2, ex0,
    (rg2 (r := .rsi) (v := .bin .add .W64 (.reg .r13) (.lit 736)) rfl).trans ev736, ex2,
    (rg2 (r := .r15) (v := .bin .add .W64 (.reg .r13) (.lit 736)) rfl).trans ev736,
    (rg2 (r := .rbp) (v := .reg .rbp) rfl).trans ebp,
    (rg2 (r := .r13) (v := .reg .r13) rfl).trans e13, ?_⟩
  rw [rg2 (r := .rbx) (v := .reg .rbx) rfl, eval_reg, kr1 .rbx (by simp)]; exact H.rbx

/-- Read exactly the current table width, retaining its prefix and handling transcript rejection. -/
theorem read_step (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    (hh : heights.size = 6) (hf : forms.size = 6)
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    {i : Nat} (hi : i < 6) {acc : Acc} {si : TState} {d : MachineData}
    (H : Head a s heights forms m0 i acc si d)
    (cont : ∀ xs s' d', Rd a s heights forms m0 i acc si xs s' d' →
      Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨d', Host.addrOf (k + b4Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨d, Host.addrOf (k + b1Offset)⟩ := by
  refine prepare_read hp h hi H fun st2 hpc2 hret J ↦ ?_
  have hS := Pre.stack h
  have c0 := ctx h
  have hwl := width_le hi
  have eo := evi_out h hi
  have hb2' := J.bd
  have hts2 := J.ts
  have evs2 : ∀ j (hj : j < acc.2.size), TableEvalAt st2.data.dmem (evi m0 j) acc.2[j] := J.evs
  have hlen2 := J.len
  have fw2 := J.fw
  have ex0 := J.arg0
  have ex1 := J.arg1
  have ex2 := J.arg2
  have hat := Bd.at0 h hb2'
  have hle : 272 + readScalarsStack ≤ N := by rw [N_eq]; decide
  have hsub : 736 + 24 * (tb i).width ≤ lit% tableEvalBytes := by omega
  have hpre : ReadScalarsPre a si st2.data := by
    simp only [ReadScalarsPre]
    rw [ex0, ex1, ex2]
    refine ⟨hb2'.stackOk_at hS (Nat.zero_le _) (by simpa using hle), c0.rcAt hat hle, hts2,
      c0.tstateOk hat hle, c0.outOk hat hle (outOk_sub eo hsub), ?_⟩
    refine got_callee (Pre.got h) (got_keep (Pre.got h) hS
      (writes := [(oA m0, 32), (tA m0, tstateBytes), (ev m0, tableEvalsBytes)])
      (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl <;> simp)
      (by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact (Pre.out h).2.1
        · exact (Pre.ts h).footprint.1.2
        · exact (Pre.evs h).2.1)
      (by simpa [outs, or_assoc] using hb2'.same))
      hat.sp hS.1 hle ?_
    intro l hl b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact ((Pre.got h).1 l hl).2.2.2 (tA m0, tstateBytes) (by simp)
    · exact ((Pre.got h).1 l hl).2.2.2 (a.addr, a.size) (by simp)
    · change Apart (gotAddr l) 8 (evi m0 i + BitVec.ofNat 64 736) (24 * (tb i).width)
      have he : (evi m0 i).toNat = (ev m0).toNat + lit% tableEvalBytes * i := by
        unfold evi
        exact NativeRustcVm.toNat_add_ofNat (by
          have hn : (ev m0).toNat + tableEvalsBytes ≤ 2 ^ 64 := (Pre.evs h).2.1
          rw [tableEvalsBytes_eq] at hn
          omega)
      have ha : (evi m0 i + BitVec.ofNat 64 736).toNat = (evi m0 i).toNat + 736 :=
        NativeRustcVm.toNat_add_ofNat (by
          have hn := evi_noWrap h hi
          unfold NativeRustcVm.NoWrap at hn
          omega)
      have hg : Apart (gotAddr l) 8 (ev m0) tableEvalsBytes :=
        ((Pre.got h).1 l hl).2.2.2 (ev m0, tableEvalsBytes) (by simp)
      refine Apart.sub hg ?_ ?_
      · rw [ha, he]; omega
      · rw [ha, he]
        rw [tableEvalsBytes_eq]
        omega
    · exact ((Pre.got h).1 l hl).2.2.2 (rcAddr, 192) (by simp)
  refine call_then (env := E m0 st2.data [] 0) ⟨hpc2, hret⟩ (hrs a si) hpre
    fun st3 hpc3 hrsp3 hq3 ↦ ?_
  simp only [ReadScalarsPost] at hq3
  rw [ex0, ex1, ex2] at hq3
  obtain ⟨q0, q1, q2, q3, q4⟩ := hq3
  have hRo : ∀ q, (NativeRustcVm.InRange (evi m0 i + BitVec.ofNat 64 736) (24 * (tb i).width) q ∨
      NativeRustcVm.InRange (tA m0) tstateBytes q) → outs m0 q := fun q hq ↦ by
    rcases hq with hq | hq
    · exact .inr (.inr (evi_in h hi (NativeRustcVm.InRange.of_sub hq (evi_noWrap h hi) hsub)))
    · exact .inr (.inl hq)
  have hso3 : NativeRustcVm.SameOutside st2.data.dmem st3.data.dmem
      (fun q ↦ (NativeRustcVm.InRange (evi m0 i + BitVec.ofNat 64 736) (24 * (tb i).width) q ∨
        NativeRustcVm.InRange (tA m0) tstateBytes q) ∨
        NativeRustcVm.InRange (stackBelow st2.data readScalarsStack) readScalarsStack q) :=
    NativeRustcVm.SameOutside.mono q3 fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inl (.inl hq)
      · exact .inl (.inr hq)
      · exact .inr hq
  have hb3 := call_bd h hb2' hle q4 hrsp3 hso3 hRo
  have fw3 := fw_callO h hb2' hle hso3 hRo (loopW_le m0 i acc.1) fw2
  have hW3 : ∀ q, ((NativeRustcVm.InRange (evi m0 i + BitVec.ofNat 64 736) (24 * (tb i).width) q ∨
      NativeRustcVm.InRange (tA m0) tstateBytes q) ∨
      NativeRustcVm.InRange (stackBelow st2.data readScalarsStack) readScalarsStack q) →
      NativeRustcVm.InRange (stackBelow m0 N) N q ∨ NativeRustcVm.InRange (evi m0 i) lit% tableEvalBytes q ∨
        NativeRustcVm.InRange (tA m0) tstateBytes q := fun q hq ↦ by
    rcases hq with (hq | hq) | hq
    · exact .inr (.inl (NativeRustcVm.InRange.of_sub hq (evi_noWrap h hi) hsub))
    · exact .inr (.inr hq)
    · exact .inl (callee_stack h hb2' hle hq)
  have evs3 := evs_keep h hi hso3 hW3 (by rw [H.osz]) evs2
  -- The length word, kept by the call.
  have hlen3 : NativeRustcVm.WordAt st3.data.dmem (evi m0 i + BitVec.ofNat 64 728)
      (.ofBitVec (BitVec.ofNat 64 (tb i).width)) := by
    refine NativeRustcVm.BytesAt.of_sameOutside hlen2 hso3 fun j hj hq ↦ ?_
    have hj8 : j < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hj
    rw [NativeRustcVm.addr_add_add] at hq
    have hj' : 728 + j < lit% tableEvalBytes := by omega
    rcases hq with (hq | hq) | hq
    · exact NativeRustcVm.not_inRange_sub (evi_noWrap h hi) hsub hj' (.inl (by omega)) hq
    · exact NativeRustcVm.Apart.not_inRange_add eo.2.2.1 (evi_noWrap h hi)
        (Pre.ts h).footprint.1.2 hj' hq
    · exact outs_not_stackN h (.inr (.inr (evi_in h hi (NativeRustcVm.inRange_add hj'
        (by norm_num))))) (callee_stack h hb2' hle hq)
  have hwf4 : (E m0 st3.data [] 0).WF := wf_nil h hb3.fr.kept
  have hm4 : Match (E m0 st3.data [] 0) sF st3.data := match_body hb3 ⟨rfl, trivial⟩ trivial
  refine at_pc (hpc3.trans (addr_eq (by rw [Nat.add_assoc, b2_next])))
    (exec_then (infix_of b3_in_code (by simp [b3]) hp) exit_b3 hwf4 nofun hm4
      fun st4 hm4' hpc4 ↦ ?_)
  have hd4 : st4.data.dmem = st3.data.dmem := hm4'.dmem_eq hwf4 (by decide +kernel : S3.mem = [])
  have hb4 := (blockB h hb3 hwf4 hm4' (by decide +kernel : MidOk 272 8 slots S3 = true)
    (os := []) (by decide +kernel) nofun).1
  have hc : cAl.eval (E m0 st3.data [] 0) = !((readScalars (tb i).width).run si).isSome :=
    cAl_eval q0
  change st4.pc = if cAl.eval _ then Labels.label label_6 else Host.addrOf (k + b3Offset + b3.length) at hpc4
  rw [hc] at hpc4
  have kr : ∀ r ∈ csR, reg st4.data r = reg st2.data r := by
    intro r hr
    refine (keeps_reg hm4' (by decide +kernel) hr).trans (q4.1 r ?_)
    exact calleeSaved_of_mem hr
  cases hr : (readScalars (tb i).width).run si with
  | none =>
    simp only [hr, Option.isSome_none, Bool.not_false, ↓reduceIte] at hpc4
    obtain ⟨f, o⟩ := acc
    exact at_pc (hpc4.trans (lbl_6 hp)) (exit_none hp h hb4 (fun p hp ↦
      FW.of_dmem hd4 fw3 p (by simp [loopW, baseW, hp])) (R_none hh hf hi H.run hr))
  | some p =>
    obtain ⟨xs, s'⟩ := p
    simp only [hr, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc4
    have hxs : xs.size = (tb i).width := NativeRustcVm.Sumcheck.readScalars_size hr
    refine at_pc (hpc4.trans (addr_eq (by rw [Nat.add_assoc, b3_next])))
      (cont xs s' st4.data ⟨hb4, FW.of_dmem hd4 fw3, (kr .r15 (by simp)).trans J.r15,
        (kr .rbp (by simp)).trans J.rbp, (kr .r13 (by simp)).trans J.r13,
        (kr .rbx (by simp)).trans J.rbx,
        ⟨by rw [hd4]; exact q2 xs s' hr, ?_, fun j hj ↦ by rw [hd4]; exact evs3 j hj, H.osz⟩,
        H.run, hr⟩)
    rw [hd4]
    refine ⟨by rw [Array.length_toList, hxs]; exact hwl, ?_, ?_⟩
    · rw [Array.length_toList, hxs]
      exact hlen3
    · rw [show evi m0 i + 728#64 + 8#64 = evi m0 i + 736#64 from
        NativeRustcVm.addr_add_add _ 728 8]
      exact q1 xs s' hr

end

end NativeRustcVmX64.Tables.TableTerms
