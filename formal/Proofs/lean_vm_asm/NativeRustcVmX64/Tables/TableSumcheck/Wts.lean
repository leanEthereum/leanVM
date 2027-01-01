module

public import NativeRustcVmX64.Tables.TableSumcheck.Rev
public import Bridge.NativeRustcVmX64.Code.Vm.TableWeights.Names

/-!
# `table_sumcheck`: the tables' weights (x86-64)

The weight result overwrites the plain sumcheck's claim slot. Before the call, the block saves
that claim's first limb in the frame and uses R12 and R14 for its remaining two limbs.
-/

namespace NativeRustcVmX64.Tables.TableSumcheck

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVm.Bus
open NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.TableSumcheck

@[expose] public section

/-- The state before calling the table terms, including the saved cubic claim. -/
structure Wt [Labels] (a : NativeRustcVm.Region) (s1 : TState) (heights : Array Nat) (bus : BusResultW)
    (m0 : MachineData) (xs : Array EW) (c : EW) (d : MachineData) : Prop where
  bd : Bd m0 1008 N slots (outs m0) 40 d
  w40 : NativeRustcVm.WordAt d.dmem (off (fb m0) 40) c.c0
  w48 : NativeRustcVm.WordAt d.dmem (off (fb m0) 48) (.ofBitVec (fpA m0))
  w56 : NativeRustcVm.WordAt d.dmem (off (fb m0) 56) (.ofBitVec (ev m0))
  ts : TStateAt d.dmem (tA m0) a s1
  pt : NativeRustcVm.EWsAt d.dmem (off (fb m0) 240) xs.toList.reverse
  w : NativeRustcVm.EWsAt d.dmem (off (fb m0) 96) (tableWeights heights bus.point xs.reverse).toList
  r13 : reg d .r13 = BitVec.ofNat 64 (nR heights)
  rbx : reg d .rbx = bA m0
  rbp : reg d .rbp = tA m0
  r15 : reg d .r15 = hA m0
  r12 : reg d .r12 = c.c1.toBitVec
  r14 : reg d .r14 = c.c2.toBitVec

end

public section

variable [Labels] {a : NativeRustcVm.Region} {s s1 : TState} {heights : Array Nat} {bus : BusResultW}
  {m0 : MachineData}

/-- **Bytes of the frame kept by a call** at offset `o` changing a part of the frame and its
stack. -/
theorem keepB_call (h : TableSumcheckPre a s heights bus m0) {d d' : MachineData} {o : Nat}
    (hb : Bd m0 1008 N slots (outs m0) o d) (ho : o ≤ 40) {Nc : Nat} (hn : 1008 - o + Nc ≤ N)
    {Ro : BitVec 64 → Prop}
    (hso : NativeRustcVm.SameOutside d.dmem d'.dmem
      (fun q ↦ Ro q ∨ NativeRustcVm.InRange (stackBelow d Nc) Nc q))
    {j : Nat} {bs : List UInt8} (hj : o + 8 ≤ j) (hjb : j + bs.length ≤ 1016)
    (hRo : ∀ i < bs.length, ¬ Ro (off (fb m0) (j + i)))
    (hx : NativeRustcVm.BytesAt d.dmem (off (fb m0) j) bs) :
    NativeRustcVm.BytesAt d'.dmem (off (fb m0) j) bs := by
  have hS := Pre.stack h
  have hnw : (fb m0).toNat + (1008 + 8) ≤ 2 ^ 64 :=
    frame_noWrap (F := 1008) hS (by unfold N tableSumcheckStack; omega)
  refine NativeRustcVm.BytesAt.of_sameOutside hx hso fun i hi hq ↦ ?_
  rw [off_add] at hq
  rcases hq with hq | hq
  · exact hRo i hi hq
  · exact (hb.callee_in hS (by omega) hn hq).2
      ((inRange_off_iff (by omega) (by omega)).mpr ⟨by omega, by omega⟩)

omit [Labels] in
theorem slice_eq {d : MachineData} {x : BitVec 64} {L : List EW}
    (hx : NativeRustcVm.EWsAt d.dmem x L) {n : Nat} (hn : L.length = n) (hn' : n < 2 ^ 64) :
    slice d x (BitVec.ofNat 64 n) = L.toArray := by
  unfold slice
  rw [toNat_ofNat_lt hn', ← hn, NativeRustcVm.ewsOf_of_ewsAt hx]

end

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s s1 : TState} {heights : Array Nat} {bus : BusResultW}
  {m0 : MachineData} {xs : Array EW} {c : EW}

/-- **The weights** (`b7`). -/
theorem weights (hp : Placed code k) (h : TableSumcheckPre a s heights bus m0)
    (hw : Spec (Labels.label NativeRustcVmX64.Vm.TableWeights.entryLabel) TableWeightsPre TableWeightsPost)
    (hsz : xs.size = nR heights) {d : MachineData} (K : Kp a s1 heights m0 c d)
    (hpt : NativeRustcVm.EWsAt d.dmem (off (fb m0) 240) xs.toList.reverse)
    (cont : ∀ d', Wt a s1 heights bus m0 xs c d' →
      Eventually (step1 Host.exe) (Goal a s heights bus m0) ⟨d', Host.addrOf (k + NativeRustcVmX64.Vm.TableSumcheck.b8Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s heights bus m0) ⟨d, Host.addrOf (k + NativeRustcVmX64.Vm.TableSumcheck.b7Offset)⟩ := by
  have hS := Pre.stack h
  have hH := Pre.hts h
  have hn30 : nR heights ≤ 30 := foldl_max_le heights (hH.1.trans NativeVm.Math.Tables.tablesW_size) hH.2.1
  have hnw : (fb m0).toNat + (1008 + 8) ≤ 2 ^ 64 :=
    frame_noWrap (F := 1008) hS (by unfold N tableSumcheckStack; omega)
  have hNle := N_ge
  have hbus := bus_bd h K.bd
  have hpb := hbus.point
  have hpl : bus.point.toList.length ≤ 63 := hpb.1
  rw [Array.length_toList] at hpl
  have hbr : ReadIn m0 (bA m0) lit% (busPointOff + 8) N (wsL m0) := by
    have := rin_sub (Pre.bs h) (o := 0) (k := lit% (busPointOff + 8)) (by rw [busBytes_eq]; omega)
    rwa [NativeRustcVm.addr_add_zero] at this
  -- `b7`.
  let ra := (Host.addrOf (k + NativeRustcVmX64.Vm.TableSumcheck.b7Offset + b7.length)).toBitVec
  have hwf : (E m0 d [(bA m0, lit% (busPointOff + 8))] ra).WF :=
    wf_one h K.bd.fr.kept hbr.1.1 hbr.1.2 (frame_ap h hbr.2.1)
  have hm : Match (E m0 d [(bA m0, lit% (busPointOff + 8))] ra) busS d := by
    refine match_body K.bd ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩
    change reg d .rbx = bA m0 + BitVec.ofInt 64 0
    simpa only [ofInt_zero64, BitVec.add_zero] using K.rbx
  refine exec_then (infix_of b7_in_code (by simp [b7]) hp) exit_b7 hwf (fun _ _ ↦ rfl) hm
    fun st hm1 hpc1 ↦ ?_
  obtain ⟨mid1, W1, wr1, w40, r12_1, r14_1, rcx1, rdx1, rdi1, rsi1, r8_1, r9_1, k1⟩ := ok_b7
  obtain ⟨hb1, hso1⟩ := blockB h K.bd hwf hm1 mid1 W1
  have hin1 := writesIn_of_mid mid1
  have rg : ∀ {r : Reg64} {v : Sym}, (after b7 busS).reg r = some v →
      reg st.data r = v.eval (E m0 d [(bA m0, lit% (busPointOff + 8))] ra) := fun hv ↦ hm1.regs _ _ hv
  have kw : ∀ {o : Nat} {w : UInt64}, 48 ≤ o → o + 8 ≤ 1016 →
      NativeRustcVm.WordAt d.dmem (off (fb m0) o) w →
      NativeRustcVm.WordAt st.data.dmem (off (fb m0) o) w := fun h1 h2 hx ↦
    keepW hwf hm1 hin1 (by omega) (fun w hw _ ↦ by have := wr1 w hw; omega) hx
  have hcl := NativeRustcVm.ewAt_iff.mp K.cl
  simp only [off_add] at hcl
  have t1 : TStateAt st.data.dmem (tA m0) a s1 :=
    K.ts.frame (hm1.kept hwf) (fun q hq ↦ (ctx h).stack_not_t (fr_stack h hq)) hso1
  have pt1 : NativeRustcVm.EWsAt st.data.dmem (off (fb m0) 240) xs.toList.reverse :=
    keep_frame hwf hm1 hin1 (o := 240) (bs := xs.toList.reverse.flatMap NativeRustcVm.ewBytes)
      (by rw [NativeRustcVm.length_ewsBytes, List.length_reverse, Array.length_toList]; omega)
      (fun w hw _ ↦ by have := wr1 w hw; omega) hpt
  have w40' : NativeRustcVm.WordAt st.data.dmem (off (fb m0) 40) c.c0 :=
    wroteW hm1 (by omega) w40 (ld0 hcl.1)
  -- The registers.
  have hlw : (E m0 d [(bA m0, lit% (busPointOff + 8))] ra).load 1 lit% busPointOff 8 =
      BitVec.ofNat 64 bus.point.size := by
    have hword : NativeRustcVm.WordAt d.dmem (off (bA m0) lit% busPointOff) bus.point.toList.length.toUInt64 := by
      simpa only [busPointOff_eq] using hpb.2.1
    refine (load_of_wordAt (env := E m0 d [(bA m0, lit% (busPointOff + 8))] ra) (r := 1) (o := lit% busPointOff) hword).trans ?_
    apply BitVec.eq_of_toNat_eq
    rw [UInt64.toNat_toBitVec, Array.length_toList, toNat_toUInt64 (by omega),
      toNat_ofNat_lt (by omega)]
  have hult : (SBool.cmp .ult .W64 (.load 1 lit% busPointOff 8) (.lit 64)).eval
      (E m0 d [(bA m0, lit% (busPointOff + 8))] ra) = true := by
    show CmpOp.apply .ult .W64 ((E m0 d [(bA m0, lit% (busPointOff + 8))] ra).load 1 lit% busPointOff 8)
      (BitVec.ofNat 64 64) = true
    rw [hlw]
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq]
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    omega
  have e_rcx : reg st.data .rcx = BitVec.ofNat 64 bus.point.size := by
    rw [rg rcx1]
    show (if (SBool.cmp .ult .W64 (.load 1 lit% busPointOff 8) (.lit 64)).eval
      (E m0 d [(bA m0, lit% (busPointOff + 8))] ra) then _ else _) = _
    rw [hult]
    exact hlw
  have e_rdx : reg st.data .rdx = bA m0 + BitVec.ofNat 64 lit% (busPointOff + 8) := by
    rw [rg rdx1]
    show (if (SBool.cmp .ult .W64 (.load 1 lit% busPointOff 8) (.lit 64)).eval
      (E m0 d [(bA m0, lit% (busPointOff + 8))] ra) then _ else _) = _
    rw [hult]
    change BinOp.apply .add .W64 (reg d .rbx) (BitVec.ofNat 64 lit% (busPointOff + 8)) = _
    rw [K.rbx, add_apply]
  have e_rsi : reg st.data .rsi = hA m0 := (rg rsi1).trans K.r15
  have e_rdi : reg st.data .rdi = off (fb m0) 96 := (rg rdi1).trans K.r9
  have e_r8 : reg st.data .r8 = off (fb m0) 240 := (rg r8_1).trans (eval_ptr0 240)
  have e_r9 : reg st.data .r9 = BitVec.ofNat 64 (nR heights) := (rg r9_1).trans K.r13
  -- `table_weights`' precondition.
  have hat : At m0 976 st.data := Bd.atO h (by omega) hb1
  have C := ctxF h (F := 976) (by omega)
  have hle : 976 + tableWeightsStack ≤ N := N_ge.2.2
  have o96 := C.outOk_frame hat hle (o := 64) (n := 144) (by omega) (by omega)
  have o240 := C.outOk_frame hat hle (o := 208) (n := 24 * nR heights) (by omega) (by omega)
  rw [← off_fb m0 (j := 32) (by omega)] at o96 o240
  have hbp := rin_sub (Pre.bs h) (o := lit% (busPointOff + 8)) (k := 24 * bus.point.size)
    (by rw [busBytes_eq]; omega)
  have hpre : TableWeightsPre st.data := by
    refine ⟨hb1.stackOk_at hS (by omega) (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e_rdi]; exact ⟨o96.1, o96.2.1⟩
    · rw [e_rdi]; exact o96.2.2.2.2.1
    · rw [e_rsi]
      exact ⟨⟨Mapped.keeps (Pre.hs h).1.1 hb1.fr.kept, (Pre.hs h).1.2⟩,
        hb1.apart_at hS (by omega) (by omega) (Pre.hs h).2.1, nofun⟩
    · unfold SliceOk
      rw [e_rdx, e_rcx, toNat_ofNat_lt (by omega)]
      exact ⟨⟨Mapped.keeps hbp.1.1 hb1.fr.kept, hbp.1.2⟩,
        hb1.apart_at hS (by omega) (by omega) hbp.2.1⟩
    · unfold SliceOk
      rw [e_r8, e_r9, toNat_ofNat_lt (by omega)]
      exact ⟨⟨o240.1, o240.2.1⟩, o240.2.2.2.2.1⟩
    · rw [e_rdi, e_rsi, e_rdx, e_rcx, e_r8, e_r9, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
      refine got_call h hb1 (by omega) hle ?_
      intro l hl b hb
      have hl' : l ∈ ["memcpy", "memset"] := by simpa using List.mem_append_left ["memset"] hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact got_apart_frame (Pre.got h) hS hl' (ob := 96) (len := 144) (by omega) (by decide)
      · exact ((Pre.got h).1 l hl').2.2.2 (hA m0, 48) (by simp)
      · have hbsize : lit% (busPointOff + 8) + 24 * bus.point.size ≤ busBytes := by rw [busBytes_eq]; omega
        have hnowrap : (bA m0).toNat + busBytes ≤ 2 ^ 64 := (Pre.bs h).1.2
        have hoff := NativeRustcVm.toNat_add_ofNat (a := bA m0) (i := lit% (busPointOff + 8)) (by
          have he : busBytes = lit% busBytes := busBytes_eq
          omega)
        have hg : NativeRustcVm.Apart (gotAddr l) 8 (bA m0) busBytes :=
          ((Pre.got h).1 l hl').2.2.2 (bA m0, busBytes) (by simp)
        refine Apart.sub hg ?_ ?_
        · rw [hoff]; omega
        · rw [hoff]; omega
      · exact got_apart_frame (Pre.got h) hS hl' (ob := 240) (len := 24 * nR heights)
          (by omega) (by omega)
  simp only [PcOk] at hpc1
  refine call_then (env := E m0 d [(bA m0, lit% (busPointOff + 8))] ra) hpc1 hw hpre fun st2 hpc2 hrsp2 hq ↦ ?_
  obtain ⟨q1, q2, q3⟩ := hq
  unfold Changes at q2
  rw [e_rdi] at q1 q2
  have hb2 := call_frame h hb1 (by omega) (by omega) q3 hrsp2
    (Ro := NativeRustcVm.InRange (off (fb m0) 96) 144) q2 fun q hq ↦ .inr ⟨96, 144, by omega, hq⟩
  have kb : ∀ {j : Nat} {bs : List UInt8}, 40 ≤ j → j + bs.length ≤ 1016 → (j + bs.length ≤ 96 ∨ 240 ≤ j) →
      NativeRustcVm.BytesAt st.data.dmem (off (fb m0) j) bs →
      NativeRustcVm.BytesAt st2.data.dmem (off (fb m0) j) bs := fun h1 h2 h3 hx ↦
    keepB_call h hb1 (by omega) (by omega) q2 (by omega) (by omega) (fun i hi hq ↦ by
      change NativeRustcVm.InRange (off (fb m0) 96) 144 _ at hq
      rw [inRange_off_iff (by omega) (by omega)] at hq; omega) hx
  have kbw : ∀ {j : Nat} {w : UInt64}, 40 ≤ j → j + 8 ≤ 96 →
      NativeRustcVm.WordAt st.data.dmem (off (fb m0) j) w →
      NativeRustcVm.WordAt st2.data.dmem (off (fb m0) j) w := fun h1 h2 hx ↦
    kb h1 (by rw [NativeRustcVm.length_wordBytes]; omega)
      (.inl (by rw [NativeRustcVm.length_wordBytes]; omega)) hx
  have kr : ∀ r, calleeSaved r = true → reg st2.data r = reg st.data r := fun r hr ↦ q3.1 r hr
  -- The weights.
  have hh : heightsOf st.data.dmem (reg st.data .rsi) = heights := by
    rw [e_rsi]; exact heightsOf_eq (heights_bd h hb1)
  have sp1 : slice st.data (reg st.data .rdx) (reg st.data .rcx) = bus.point := by
    rw [e_rdx, e_rcx]
    have := (bus_bd h hb1).point.2.2
    rw [show off (bA m0) busPointOff + 8#64 = bA m0 + BitVec.ofNat 64 lit% (busPointOff + 8) by
      rw [off, busPointOff_eq, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        NativeRustcVm.addr_add_add]] at this
    rw [slice_eq (d := st.data) this Array.length_toList (by omega)]
  have sp2 : slice st.data (reg st.data .r8) (reg st.data .r9) = xs.reverse := by
    rw [e_r8, e_r9, slice_eq pt1 (by rw [List.length_reverse, Array.length_toList, hsz])
      (by omega)]
    exact Array.toList_inj.mp (by simp)
  rw [hh, sp1, sp2] at q1
  refine at_pc (hpc2.trans (addr_eq (by rw [Nat.add_assoc, b7_next])))
    (cont st2.data ⟨hb2, kbw (by omega) (by omega) w40',
      kbw (by omega) (by omega) (kw (by omega) (by omega) K.w48),
      kbw (by omega) (by omega) (kw (by omega) (by omega) K.w56), ?_, ?_, q1,
      ?_, ?_, ?_, ?_, ?_, ?_⟩)
  · refine t1.frame q3.2 (fun q hq ↦ (ctx h).stack_not_t ?_) q2
    rcases hq with hq | hq
    · exact loc_stack h (by omega) hq
    · exact (hb1.callee_in hS (by omega) hle hq).1
  · exact kb (by omega) (by rw [NativeRustcVm.length_ewsBytes, List.length_reverse,
      Array.length_toList]; omega) (.inr (by omega)) pt1
  · rw [kr .r13 rfl, keeps_reg hm1 k1 (by simp)]; exact K.r13
  · rw [kr .rbx rfl, keeps_reg hm1 k1 (by simp)]; exact K.rbx
  · rw [kr .rbp rfl, keeps_reg hm1 k1 (by simp)]; exact K.rbp
  · rw [kr .r15 rfl, keeps_reg hm1 k1 (by simp)]; exact K.r15
  · rw [kr .r12 rfl, rg r12_1]; exact ld0 hcl.2.1
  · rw [kr .r14 rfl, rg r14_1]; exact ld0 hcl.2.2

end

end NativeRustcVmX64.Tables.TableSumcheck
