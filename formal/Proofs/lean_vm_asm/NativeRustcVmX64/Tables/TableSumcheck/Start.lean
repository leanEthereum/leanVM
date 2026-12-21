module

public import NativeRustcVmX64.Tables.TableSumcheck.State
public import Bridge.NativeRustcVmX64.Code.Vm.TableSumcheck.Names

/-!
# `table_sumcheck`: the entry and the exits (x86-64)

The entry zeros the challenge array via the loader's memset slot and takes the heights' maximum.
The exit restores all callee-saved registers and returns the verdict in AL.
-/

namespace NativeRustcVmX64.Tables.TableSumcheck

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVm.Bus
open NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.TableSumcheck
open NativeRustcVm (wordOf ewsOf)

@[expose] public section

/-- The heights' maximum: the sumcheck's rounds. -/
def nR (heights : Array Nat) : Nat := heights.foldl max 0

/-- **After the prologue**: the arguments in callee-saved registers, `n` in R13, the `TState`. -/
structure St0 [Kraken.Labels] (a : NativeRustcVm.Region) (s : TState) (heights : Array Nat) (m0 d : MachineData) :
    Prop where
  r13 : reg d .r13 = BitVec.ofNat 64 (nR heights)
  rbp : reg d .rbp = tA m0
  rbx : reg d .rbx = bA m0
  r15 : reg d .r15 = hA m0
  r14 : reg d .r14 = cA m0
  w48 : NativeRustcVm.WordAt d.dmem (off (fb m0) 48) (.ofBitVec (fpA m0))
  w56 : NativeRustcVm.WordAt d.dmem (off (fb m0) 56) (.ofBitVec (ev m0))
  ts : TStateAt d.dmem (tA m0) a s
  claim : NativeRustcVm.EWAt d.dmem (cA m0) (tgt m0)

end

public section

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n :=
  NativeRustcVm.toNat_ofNat_of_lt h

theorem eval_gt [Kraken.Labels] {env : Env} (x y : Sym) :
    (gt x y).eval env = decide ((y.eval env).toNat < (x.eval env).toNat) := by
  unfold gt
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne,
    ne_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have : (x.eval env).toNat ≠ (y.eval env).toNat := fun he ↦ h2 (BitVec.eq_of_toNat_eq he)
    omega
  · intro h
    exact ⟨by omega, fun he ↦ by rw [he] at h; omega⟩

theorem eval_mx [Kraken.Labels] {env : Env} {a b : Sym} {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (ha : a.eval env = BitVec.ofNat 64 x) (hb : b.eval env = BitVec.ofNat 64 y) :
    (mx a b).eval env = BitVec.ofNat 64 (max x y) := by
  unfold mx
  show (if (gt b a).eval env then b.eval env else a.eval env) = _
  rw [eval_gt, ha, hb, toNat_ofNat_lt hx, toNat_ofNat_lt hy]
  by_cases hxy : x < y
  · simp [hxy, Nat.max_eq_right (Nat.le_of_lt hxy)]
  · simp [hxy, Nat.max_eq_left (by omega : y ≤ x)]

theorem foldl_max_lt (H : Array Nat) (h : H.size = 6) (hle : ∀ x ∈ H, x ≤ 30) :
    H.foldl max 0 < 2 ^ 64 := by
  have := foldl_max_le H h hle; omega

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat} {bus : BusResultW}
  {m0 : MachineData}

theorem lbl_entry (hp : Placed code k) : Kraken.Labels.label! NativeRustcVmX64.Vm.TableSumcheck.entryLabel = Host.addrOf (k + NativeRustcVmX64.Vm.TableSumcheck.b0Offset) :=
  hp.label NativeRustcVmX64.Vm.TableSumcheck.entry_at
theorem lbl_4 (hp : Placed code k) : Kraken.Labels.label! label_4 = Host.addrOf (k + b6Offset) :=
  hp.label label_4_at
theorem lbl_5 (hp : Placed code k) : Kraken.Labels.label! label_5 = Host.addrOf (k + b7Offset) :=
  hp.label label_5_at
theorem lbl_7 (hp : Placed code k) : Kraken.Labels.label! label_7 = Host.addrOf (k + b11Offset) :=
  hp.label label_7_at
theorem lbl_8 (hp : Placed code k) : Kraken.Labels.label! label_8 = Host.addrOf (k + b12Offset) :=
  hp.label label_8_at

theorem addr_eq {i j : Nat} (h : i = j) : Host.addrOf i = Host.addrOf j := congrArg Host.addrOf h

theorem at_pc {st : MachineState} {pc : Int64} (h : st.pc = pc) {R : MachineState → Prop}
    (hr : Eventually (step1 Host.exe) R ⟨st.data, pc⟩) : Eventually (step1 Host.exe) R st := by
  cases st
  cases h
  exact hr

omit [Host] in
/-- The epilogue moves R12D into EAX, preserving only its low byte for the verdict. -/
theorem verdict_move (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat % 256 = x.toNat % 256 := by
  simp only [UnOp.apply, toNat_ext, toNat_low, Width.bits]
  omega

/-- Restore the caller's registers and return the verdict from R12B. -/
theorem exit12 (hp : Placed code k) (h : TableSumcheckPre a s heights bus m0) {d : MachineData}
    (hb : Bd m0 1008 N slots (outs m0) 40 d)
    (hret : (reg d .r12).toNat % 256 = (okWord (res s heights bus m0).isSome).toNat)
    (hpost : (∀ x s', res s heights bus m0 = some (x, s') → TableEvalsAt d.dmem (ev m0) x) ∧
      NextAt d.dmem (tA m0) a (res s heights bus m0)) :
    Eventually (step1 Host.exe) (Goal a s heights bus m0) ⟨d, Host.addrOf (k + b12Offset)⟩ := by
  obtain ⟨hepi, hmem, hrax⟩ := ok_b12
  refine Bd.done' (st := ⟨d, Host.addrOf (k + b12Offset)⟩) hb (Pre.stack h)
    (by unfold N tableSumcheckStack; omega) (infix_of b12_in_code (by simp [b12]) hp) exit_b12 rfl
    (match_body hb ⟨rfl, trivial⟩ trivial) hepi hmem fun st' hm' hpc hrsp hsv hd ↦ ?_
  refine ⟨hpc, hrsp, ?_, ?_, ?_, ?_, hsv⟩
  · change (reg st'.data .rax).toNat % 256 = _
    rw [show reg st'.data .rax = UnOp.apply .trunc .W32 (reg d .r12) from hm'.regs .rax _ hrax]
    exact (verdict_move (reg d .r12)).trans hret
  · rw [hd]; exact hpost.1
  · rw [hd]; exact hpost.2
  · rw [hd]
    exact NativeRustcVm.SameOutside.mono hb.same fun q hq ↦ hq.elim
      (fun hx ↦ hx.elim .inl (fun hrest ↦ .inr (hrest.elim .inl (.inr ∘ .inl))))
      (fun hx ↦ .inr (.inr (.inr hx)))

/-- A failed run clears R12D before returning. -/
theorem exit_fail (hp : Placed code k) (h : TableSumcheckPre a s heights bus m0) {d : MachineData}
    (hb : Bd m0 1008 N slots (outs m0) 40 d) (hr : res s heights bus m0 = none) :
    Eventually (step1 Host.exe) (Goal a s heights bus m0) ⟨d, Host.addrOf (k + b11Offset)⟩ := by
  have hwf : (E m0 d [] 0).WF := wf_nil h hb.fr.kept
  have hm : Match (E m0 d [] 0) sF d := match_body hb ⟨rfl, trivial⟩ trivial
  refine exec_then (infix_of b11_in_code (by simp [b11]) hp) exit_b11 hwf nofun hm
    fun st hm1 hpc ↦ ?_
  obtain ⟨mid, mem, r12⟩ := ok_b11
  have hb1 := (blockB h hb hwf hm1 mid (by rw [WrOk, mem]; rfl)).1
  have hz : reg st.data .r12 = 0 := hm1.regs .r12 _ r12
  simp only [PcOk] at hpc
  refine at_pc (hpc.trans (addr_eq (by rw [Nat.add_assoc, b11_next])))
    (exit12 hp h hb1 (by rw [hz, hr]; rfl) ?_)
  rw [hr]
  exact ⟨(fun _ _ h' ↦ nomatch h'), fun _ _ h' ↦ nomatch h'⟩

/-- The heights' words, loaded from region `1`. -/
theorem ld_h (h : TableSumcheckPre a s heights bus m0) {i : Nat} (hi : i < 6) {ret : BitVec 64} :
    (hS i).eval (E m0 m0 [(hA m0, 48), (gotAddr "memset", 8)] ret) = BitVec.ofNat 64 (heights[i]'(by
      rw [(Pre.hts h).1, nTables, NativeVm.Math.Tables.tablesW_size]; exact hi)) := by
  have hH := Pre.hts h
  have hsz : heights.size = 6 := hH.1.trans NativeVm.Math.Tables.tablesW_size
  have hw := hH.2.2
  rw [wordsAt_iff] at hw
  have hl : i < (heights.toList.map Nat.toUInt64).length := by simp [hsz]; exact hi
  have := hw i hl
  simp only [List.getElem_map, Array.getElem_toList] at this
  rw [hS, Sym.eval, load_of_wordAt (env := E m0 m0 [(hA m0, 48), (gotAddr "memset", 8)] ret)
    (r := 1) (o := 8 * i) this]
  have hle := hH.2.1 _ (Array.getElem_mem (show i < heights.size by omega))
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toNat_toBitVec, toNat_toUInt64 (by omega), toNat_ofNat_lt (by omega)]

/-- The entry initializes its challenge buffer, then checks the common round bound. -/
theorem start (hp : Placed code k) (h : TableSumcheckPre a s heights bus m0)
    (hms : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    {R : MachineState → Prop}
    (cont : ∀ d, Bd m0 1008 N slots (outs m0) 40 d → St0 a s heights m0 d →
      Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hH := Pre.hts h
  have hsz : heights.size = 6 := hH.1.trans NativeVm.Math.Tables.tablesW_size
  have hstk := Pre.stack h
  have hFN : 1008 ≤ N := by have := N_ge; omega
  have hnw : (fb m0).toNat + 1016 ≤ 2 ^ 64 := frame_noWrap hstk hFN
  have hmemb : "memset" ∈ ["memcpy", "memset"] := by simp
  have hg := (Pre.got h).1 "memset" hmemb
  have hG := (Pre.got h).mapped hmemb
  let rest := [(hA m0, 48), (gotAddr "memset", 8)]
  let ra := (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  let env := E m0 m0 rest ra
  have hwf : env.WF := by
    apply frame_wf' hstk hFN (fun _ hx ↦ hx)
    · intro p hp
      simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact (Pre.hs h).1
      · exact ⟨hG, hg.2.1⟩
    · refine .cons ?_ (List.pairwise_pair.mpr (Apart.symm' (hg.2.2.2 (hA m0, 48) (by simp))))
      intro p hp
      simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact frame_ap h (Pre.hs h).2.1
      · exact frame_ap h hg.2.2.1
  have hm : Match env entryS m0 := by
    apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial
        ⟨(BitVec.add_zero _).symm, (BitVec.add_zero _).symm, trivial⟩
    · intro i hi
      simpa only [env, rest, Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
        using (Pre.got h).byte hmemb hi
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf (fun _ _ ↦ rfl) hm
    fun st hm' hpc ↦ ?_
  obtain ⟨hpro, hW, w48, w56, r13, -, rbp, rbx, r15, r14, rdi, -, rdx⟩ := ok_b0
  have hfr : Frame m0 1008 slots 32 st.data :=
    Frame.of_prologue Frame.entry hwf hm' hpro (fun p hp ↦ (slots_le p hp).2) slots_cs
  have hs0 : NativeRustcVm.SameOutside m0.dmem st.data.dmem (NativeRustcVm.InRange (fb m0) 1008) :=
    NativeRustcVm.SameOutside.mono (same_block hwf hm' (writesIn_of_pro hpro)
      (belowRet_of_pro hpro) hW (X := fun _ ↦ False) nofun) fun _ hx ↦ hx.elim id False.elim
  have hb : Bd m0 1008 N slots (outs m0) 32 st.data :=
    ⟨hfr, NativeRustcVm.SameOutside.mono hs0 fun _ hx ↦ .inr (fr_stack h hx)⟩
  have hle := fun x hx ↦ hH.2.1 x hx
  have hn : (R13.eval env) = BitVec.ofNat 64 (nR heights) := by
    have l : ∀ i (hi : i < 6), (hS i).eval env =
        BitVec.ofNat 64 (heights[i]'(by omega)) := fun i hi ↦ ld_h h hi
    have b : ∀ i (hi : i < 6), heights[i]'(by omega) < 2 ^ 64 := fun i hi ↦ by
      have := hle _ (Array.getElem_mem (show i < heights.size by omega)); omega
    have b0 := b 0 (by omega); have b1 := b 1 (by omega); have b2 := b 2 (by omega)
    have b3 := b 3 (by omega); have b4 := b 4 (by omega); have b5 := b 5 (by omega)
    unfold nR R13
    rw [foldl_max6 heights hsz]
    refine eval_mx (by omega) b5 ?_ (l 5 (by omega))
    refine eval_mx (by omega) b4 ?_ (l 4 (by omega))
    refine eval_mx (by omega) b3 ?_ (l 3 (by omega))
    refine eval_mx (by omega) b2 ?_ (l 2 (by omega))
    exact eval_mx b0 b1 (l 0 (by omega)) (l 1 (by omega))
  have rg : ∀ {r : Reg64} {v : Sym}, (after b0 entryS).reg r = some v → reg st.data r = v.eval env :=
    fun hv ↦ hm'.regs _ _ hv
  have hd : reg st.data .rdi = off (fb m0) 240 := (rg rdi).trans (eval_ptr0 240)
  have hl : (reg st.data .rdx).toNat = 720 := by rw [rg rdx]; rfl
  have hpre : MemsetPre st.data := by
    unfold MemsetPre
    rw [hd, hl]
    refine ⟨hb.stackOk_at hstk (by omega) (by omega),
      mapped_off (Mapped.keeps (frame_mapped hstk hFN) hfr.kept) (by omega), ?_, ?_⟩
    · change (off (fb m0) 240).toNat + 720 ≤ 2 ^ 64
      rw [toNat_off (by omega)]; omega
    · rw [hb.fr.sp]
      change NativeRustcVm.Apart (off (fb m0) 240) 720 (off (fb m0) 32) 8
      unfold NativeRustcVm.Apart
      rw [toNat_off (by omega), toNat_off (by omega)]
      omega
  refine call_then (env := env) hpc hms hpre fun st1 hpc1 hrsp ⟨_, _, hso, hsv⟩ ↦ ?_
  rw [hd, hl] at hso
  change NativeRustcVm.SameOutside st.data.dmem st1.data.dmem
    (NativeRustcVm.InRange (off (fb m0) 240) 720) at hso
  have hso' : NativeRustcVm.SameOutside st.data.dmem st1.data.dmem
      (fun q ↦ NativeRustcVm.InRange (off (fb m0) 240) 720 q ∨
        NativeRustcVm.InRange (stackBelow st.data 0) 0 q) := hso.mono fun _ hx ↦ .inl hx
  have hb1 := call_frame h hb (by omega) (by omega) hsv hrsp hso'
    (fun _ hx ↦ .inr ⟨240, 720, by omega, hx⟩)
  have kr : ∀ r, calleeSaved r = true → reg st1.data r = reg st.data r := hsv.1
  have kw : ∀ {o : Nat} {w : UInt64}, 40 ≤ o → o + 8 ≤ 240 →
      NativeRustcVm.WordAt st.data.dmem (off (fb m0) o) w →
      NativeRustcVm.WordAt st1.data.dmem (off (fb m0) o) w := fun ho he hw ↦
    keepW_call hb hstk hFN (by omega) (by omega) hso' ho (by omega) (fun i hi hx ↦ by
      rw [inRange_off_iff (by omega) (by omega)] at hx
      omega) hw
  have ht1 := (Pre.ts h).frame (kept_trans hfr.kept hsv.2) (fun q hq ↦ (ctx h).stack_not_t
    (hq.elim (fr_stack h) (loc_stack h (by omega)))) (hs0.trans hso)
  have hc1 := keep_target h (hs0.trans hso) (fun _ hx ↦ hx.elim (fr_stack h) (loc_stack h (by omega)))
    (NativeRustcVm.ewAt_of_mapped (Pre.target h).1)
  refine at_pc (hpc1.trans (addr_eq (by rw [Nat.add_assoc, b0_next])))
    (exec_then (infix_of b1_in_code (by simp [b1]) hp) exit_b1 (wf_nil h (ret := 0) hb1.fr.kept) nofun
      (match_body hb1 ⟨rfl, trivial⟩ trivial) fun st2 hm2 hpc2 ↦ ?_)
  obtain ⟨mid2, mem2, keep2⟩ := ok_b1
  have hwf2 := wf_nil h (ret := 0) hb1.fr.kept
  have hb2 := (blockB h hb1 hwf2 hm2 mid2 (by rw [WrOk, mem2]; rfl)).1
  have hd2 := hm2.dmem_eq hwf2 mem2
  have kr2 : ∀ r ∈ csR, reg st2.data r = reg st1.data r := fun r hr ↦ keeps_reg hm2 keep2 hr
  have hn1 : reg st1.data .r13 = BitVec.ofNat 64 (nR heights) := (kr .r13 rfl).trans ((rg r13).trans hn)
  have hn30 : nR heights ≤ 30 := foldl_max_le heights hsz hle
  have hc : (gt (.reg .r13) (.lit 30)).eval (E m0 st1.data [] 0) = false := by
    rw [eval_gt]
    change decide (30 < (reg st1.data .r13).toNat) = false
    rw [hn1, toNat_ofNat_lt (by omega)]
    exact decide_eq_false (by omega)
  simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte] at hpc2
  refine at_pc (hpc2.trans (addr_eq (by rw [Nat.add_assoc, b1_next]))) (cont st2.data hb2 ?_)
  refine ⟨(kr2 .r13 (by simp)).trans hn1, (kr2 .rbp (by simp)).trans ((kr .rbp rfl).trans (rg rbp)),
    (kr2 .rbx (by simp)).trans ((kr .rbx rfl).trans (rg rbx)),
    (kr2 .r15 (by simp)).trans ((kr .r15 rfl).trans (rg r15)),
    (kr2 .r14 (by simp)).trans ((kr .r14 rfl).trans (rg r14)), ?_, ?_, ?_, ?_⟩
  · rw [hd2]; exact kw (by omega) (by omega) (wroteW hm' (by omega) w48 rfl)
  · rw [hd2]; exact kw (by omega) (by omega) (wroteW hm' (by omega) w56 rfl)
  · rw [hd2]; exact ht1
  · rw [hd2]; exact hc1

end

end NativeRustcVmX64.Tables.TableSumcheck
