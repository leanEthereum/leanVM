module

public import NativeRustcVmX64.Sumcheck.InsD.Arith
public import NativeRustcVm.Transcript.InsD
public import NativeRustcVmX64.Spec.Sumcheck
public meta import NativeRustcVmX64.Sumcheck.InsD.Exec

/-!
# `ins_d` on x86-64

**`insD_spec`**: the `n < QUERY_CAP` words at RDI become `insD` of them and RDX, their count in
RAX. `b0` pushes RBP to RBX (the frame, `slots`). The scan (`b2`, `b3`: `scan`) compares word
`k` with `x` until one is not below it: equal (`b5`), the words are kept and `b13` returns `n`;
otherwise, or past the last word (`b4`), it is at `i`. `b6` takes `min n 225 = n`; above `i`, `b7`
moves one word up when `n - i` is odd (`b8`), then `b9`, `b10` and the loop `b11` two at a time
(`loop11`), from the top down to `i` (`NativeVm.Transcript.shifted`); `b12` stores `x` at `i` and
`b13` returns `n + 1`. Each block runs in the frame's environment, with region 1 the words it
touches where it touches any (`InsD.Exec`); indices are below `226`, so rustc's remainders are the
indices (`InsD.Arith`).
-/

namespace NativeRustcVmX64.Sumcheck.InsD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TranscriptInsD
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Transcript

public section

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 48 := by native_decide
theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by native_decide
theorem regS_some : ∀ r ∈ allRegs, (regS.reg r).isSome := by native_decide

section
variable (ps : List UInt64) (m0 : MachineData)

/-- The position `ins_d` inserts. -/
abbrev xW : UInt64 := UInt64.ofBitVec (reg m0 .rdx)

/-- What a state at a block's start keeps: the frame, RDI, RSI = `n`, RCX = `x`, R14 = `magic`, and
nothing changed but the words and the frame. -/
structure Cm (d : MachineData) : Prop where
  frame : Frame m0 48 slots 0 d
  rdi : reg d .rdi = reg m0 .rdi
  rsi : reg d .rsi = BitVec.ofNat 64 ps.length
  rcx : reg d .rcx = reg m0 .rdx
  r14 : reg d .r14 = BitVec.ofNat 64 magic
  so : NativeRustcVm.SameOutside m0.dmem d.dmem (fun q ↦
    NativeRustcVm.InRange (reg m0 .rdi) 1808 q ∨ NativeRustcVm.InRange (stackBelow m0 48) 48 q)

/-- The postcondition, reached. -/
abbrev Goal (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ InsDPost ps m0 st.data

end

variable {ps : List UInt64} {m0 : MachineData}

theorem pre_stack (h : InsDPre ps m0) : StackOk m0 48 := h.1
theorem pre_len (h : InsDPre ps m0) : ps.length = (reg m0 .rsi).toNat := h.2.1
theorem pre_lt (h : InsDPre ps m0) : ps.length < 226 := h.2.2.1
theorem pre_ws (h : InsDPre ps m0) : NativeRustcVm.WordsAt m0.dmem (reg m0 .rdi) ps := h.2.2.2.1
theorem pre_map (h : InsDPre ps m0) : NativeRustcVm.Mapped m0.dmem (reg m0 .rdi) 1808 :=
  h.2.2.2.2.1
theorem pre_nw (h : InsDPre ps m0) : NativeRustcVm.NoWrap (reg m0 .rdi) 1808 := h.2.2.2.2.2.1
theorem pre_ap (h : InsDPre ps m0) :
    NativeRustcVm.Apart (reg m0 .rdi) 1808 (stackBelow m0 48) (48 + 8) := h.2.2.2.2.2.2

theorem ofNat_len (h : InsDPre ps m0) : reg m0 .rsi = BitVec.ofNat 64 ps.length := by
  rw [pre_len h]; simp

theorem lt_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

theorem eq_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl; rfl

theorem ult_u64 (a b : UInt64) : CmpOp.apply .ult .W64 a.toBitVec b.toBitVec = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult]
  rw [UInt64.toNat_toBitVec, UInt64.toNat_toBitVec]
  exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt.symm

theorem eq_u64 (a b : UInt64) : CmpOp.apply .eq .W64 a.toBitVec b.toBitVec = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact ⟨fun e ↦ UInt64.toBitVec_inj.mp e, fun e ↦ e ▸ rfl⟩

theorem add1_ofNat (a : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (a + 1) := by
  rw [add64]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem addNeg_ofNat {a c : Nat} (hc : c ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 (2 ^ 64 - c)) =
      BitVec.ofNat 64 (a - c) := by
  rw [add64, ofNat_neg (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · simp only [Nat.zero_mod, Nat.sub_zero]; omega
  · rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    omega

theorem negAdd_ofNat {a c : Nat} (hc : c ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 64 - c)) (BitVec.ofNat 64 a) =
      BitVec.ofNat 64 (a - c) := by
  rw [← addNeg_ofNat hc ha, add64, add64, BitVec.add_comm]

/-- A word of the words, at index `idx < 226`, an interval of offsets of them. -/
theorem touch_chunk {p q : BitVec 64} {o sz lo hi : Nat} (hle : o + sz ≤ 1808) (h : Touch (off p o) sz (fun j ↦ lo ≤ j ∧ j < hi) q) :
    Touch p 1808 (fun j ↦ o + lo ≤ j ∧ j < o + hi) q := by
  obtain ⟨j, hj, ⟨h1, h2⟩, rfl⟩ := h
  exact ⟨o + j, by omega, ⟨by omega, by omega⟩, by rw [off_off]⟩

/-- The words after a block writing offsets `[lo, hi)` of them: those outside kept, those inside
written. -/
theorem arr_after {d d' : Mem 64} {p : BitVec 64} {g g' : Nat → Option UInt64} {lo hi : Nat}
    (h : ArrAt d p g) (hnw : NativeRustcVm.NoWrap p 1808)
    (hs : NativeRustcVm.SameOutside d d' (fun q ↦ Touch p 1808 (fun o ↦ lo ≤ o ∧ o < hi) q ∨ False))
    (hout : ∀ idx w, g' idx = some w → 8 * idx + 8 ≤ lo ∨ hi ≤ 8 * idx →
      g idx = some w ∧ 8 * idx + 8 ≤ 1808)
    (hin : ∀ idx w, g' idx = some w → lo < 8 * idx + 8 → 8 * idx < hi →
      NativeRustcVm.WordAt d' (off p (8 * idx)) w) : ArrAt d' p g' := fun idx w hw ↦ by
  by_cases ho : 8 * idx + 8 ≤ lo ∨ hi ≤ 8 * idx
  · obtain ⟨hg, hb⟩ := hout idx w hw ho
    exact wordAt_keep hnw (fun _ h ↦ h.elim) hs hb (fun i _ hW ↦ by omega) (h idx w hg)
  · exact hin idx w hw (by omega) (by omega)

theorem shifted_dom {ps : List UInt64} {j : Nat} :
    ∀ idx w, shifted ps j idx = some w → idx ≤ ps.length := fun idx w hw ↦ by
  unfold shifted at hw
  split at hw
  · have := (List.getElem?_eq_some_iff.mp hw).1; omega
  · have := (List.getElem?_eq_some_iff.mp hw).1; omega

section
variable [Labels]

/-! ## Environments -/

omit [Labels] in
theorem wf0 (h : InsDPre ps m0) {d : MachineData} {o : Nat} {sl : Slots}
    (hf : Frame m0 48 sl o d) : (frameEnv m0 d 48 []).WF :=
  frame_wf ⟨Mapped.keeps (frame_mapped (pre_stack h) le_rfl) hf.kept,
    frame_noWrap (pre_stack h) le_rfl⟩ (by simp) (List.pairwise_singleton _ _)

theorem match_reg {d : MachineData} (hf : Frame m0 48 slots 0 d) :
    Match (frameEnv m0 d 48 []) regS d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hf.rsp_eval, trivial⟩ trivial trivial trivial

omit [Labels] in
/-- The frame's environment with region 1 the `sz` bytes at offset `o` of the words. -/
theorem wf1 (h : InsDPre ps m0) {d : MachineData} (hf : Frame m0 48 slots 0 d) {o sz : Nat}
    (hsz : 0 < sz) (hle : o + sz ≤ 1808) : (frameEnv m0 d 48 [(off (reg m0 .rdi) o, sz)]).WF := by
  have hnw : (reg m0 .rdi).toNat + 1808 ≤ 2 ^ 64 := pre_nw h
  have hap := pre_ap h
  have hfnw' := frame_noWrap (pre_stack h) le_rfl
  have hfnw : (stackBelow m0 48).toNat + (48 + 8) ≤ 2 ^ 64 := hfnw'
  have ho : (off (reg m0 .rdi) o).toNat = (reg m0 .rdi).toNat + o := toNat_off (by omega)
  refine frame_wf ⟨Mapped.keeps (frame_mapped (pre_stack h) le_rfl) hf.kept, hfnw'⟩
    (fun y hy ↦ ?_) (List.pairwise_pair.mpr ?_)
  · rw [List.mem_singleton] at hy
    subst hy
    refine ⟨Mapped.keeps (mapped_off (pre_map h) hle) hf.kept, ?_⟩
    show (off (reg m0 .rdi) o).toNat + sz ≤ 2 ^ 64
    omega
  · have hap' : (reg m0 .rdi).toNat + 1808 ≤ (stackBelow m0 48).toNat ∨
        (stackBelow m0 48).toNat + (48 + 8) ≤ (reg m0 .rdi).toNat := hap
    show (stackBelow m0 48).toNat + (48 + 8) ≤ (off (reg m0 .rdi) o).toNat ∨
      (off (reg m0 .rdi) o).toNat + sz ≤ (stackBelow m0 48).toNat
    omega

omit [Labels] in
/-- The words apart from the frame's bytes. -/
theorem arr_frame (h : InsDPre ps m0) :
    ∀ q, NativeRustcVm.InRange (stackBelow m0 48) 48 q →
      ¬ NativeRustcVm.InRange (reg m0 .rdi) 1808 q := fun q hq hp ↦
  not_inRange_of_apart (pre_ap h) (pre_nw h) (frame_noWrap (pre_stack h) le_rfl) hp
    (inRange_mono hq (by omega))

/-- **A block writing words** `[lo, hi)` of a region at offset `o` of the words: the words outside
kept, `Cm`'s footprint. -/
theorem chunk_write (h : InsDPre ps m0) {d d' : MachineData} {S : SState} {o sz lo hi : Nat}
    (hsz : 0 < sz) (hle : o + sz ≤ 1808) (hhi : hi ≤ sz) (hf : Frame m0 48 slots 0 d)
    (hm : Match (frameEnv m0 d 48 [(off (reg m0 .rdi) o, sz)]) S d')
    (hS : ∀ w ∈ S.mem, w.r = 1 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi) :
    NativeRustcVm.SameOutside d.dmem d'.dmem (fun q ↦
      Touch (reg m0 .rdi) 1808 (fun j ↦ o + lo ≤ j ∧ j < o + hi) q ∨ False) := fun q hq ↦ by
  have hs := sameOutside_touch (wf1 h hf hsz hle) hm (r := 1) rfl hhi hS
  exact hs q fun ht ↦ hq (Or.inl (touch_chunk hle ht))

omit [Labels] in
/-- `Cm`'s footprint after words of the words changed. -/
theorem so_words {d d' : MachineData} {W : Nat → Prop}
    (hso : NativeRustcVm.SameOutside m0.dmem d.dmem (fun q ↦
      NativeRustcVm.InRange (reg m0 .rdi) 1808 q ∨ NativeRustcVm.InRange (stackBelow m0 48) 48 q))
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (fun q ↦
      Touch (reg m0 .rdi) 1808 W q ∨ False)) (hnw : NativeRustcVm.NoWrap (reg m0 .rdi) 1808) :
    NativeRustcVm.SameOutside m0.dmem d'.dmem (fun q ↦
      NativeRustcVm.InRange (reg m0 .rdi) 1808 q ∨ NativeRustcVm.InRange (stackBelow m0 48) 48 q) :=
  fun q hq ↦ by
    rw [hs q fun h ↦ hq (by
      rcases h with h | h
      · exact Or.inl (inRange_of_touch hnw h)
      · exact h.elim)]
    exact hso q hq

/-- **A block of registers only** keeps `Cm` where it keeps RDI, RSI, RCX, R14. -/
theorem regs_step (h : InsDPre ps m0) {d d' : MachineData} {S : SState} {rs : List Reg64}
    (hc : Cm ps m0 d) (hok : RegsOk regS S rs) (hm : Match (frameEnv m0 d 48 []) S d')
    (hrs : ∀ r ∈ [Reg64.rdi, .rsi, .rcx, .r14], rs.contains r = false) :
    Cm ps m0 d' ∧ d'.dmem = d.dmem ∧ ∀ r, rs.contains r = false → reg d' r = reg d r := by
  have hwf := wf0 h hc.frame
  have hd : d'.dmem = d.dmem := hm.dmem_eq hwf hok.2.1
  have hr : ∀ r, rs.contains r = false → reg d' r = reg d r := fun r hr ↦ by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (regS_some r (mem_allRegs r))
    exact Match.reg_eq (match_reg hc.frame) hm hv ((hok.2.2 r (mem_allRegs r) hr).trans hv)
  refine ⟨⟨Frame.of_block hc.frame hwf hm hok.1 slots_le, ?_, ?_, ?_, ?_, ?_⟩, hd, hr⟩
  · exact (hr _ (hrs _ (by simp))).trans hc.rdi
  · exact (hr _ (hrs _ (by simp))).trans hc.rsi
  · exact (hr _ (hrs _ (by simp))).trans hc.rcx
  · exact (hr _ (hrs _ (by simp))).trans hc.r14
  · rw [hd]; exact hc.so

end

variable [Host] {k : Nat}

/-- A block's fall-through: the next block's start. -/
theorem next_pc {st : MachineState} {a l b : Nat} (h : a + l = b)
    (hpc : st.pc = Host.addrOf (k + a + l)) : st.pc = Host.addrOf (k + b) := by
  rw [hpc, Nat.add_assoc, h]

/-! ## The end -/

/-- **`b13`**: the epilogue, RAX = RSI. -/
theorem fin13 (hp : Placed code k) (h : InsDPre ps m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TranscriptInsD.b13Offset))
    (hf : Frame m0 48 slots 0 st.data)
    (hrsi : (reg st.data .rsi).toNat = (insD ps (xW m0)).length)
    (hW : NativeRustcVm.WordsAt st.data.dmem (reg m0 .rdi) (insD ps (xW m0)))
    (hso : NativeRustcVm.SameOutside m0.dmem st.data.dmem (fun q ↦
      NativeRustcVm.InRange (reg m0 .rdi) 1808 q ∨ NativeRustcVm.InRange (stackBelow m0 48) 48 q)) :
    Eventually (step1 Host.exe) (Goal ps m0) st := by
  have hwf := wf0 h hf
  refine exec_at (infix_of b13_in_code (by simp [b13]) hp) exit_b13 hwf nofun hpc (match_reg hf)
    fun st' hm' hpc' => ?_
  obtain ⟨hepi, hmem, hrax⟩ := ok_b13
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue hf hwf hm' hepi
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
  simp only [PcOk] at hpc'
  refine .done _ ⟨by rw [hpc']; exact hf.load_ret (pre_stack h) le_rfl, hrsp, ?_, ?_, ?_, hsv⟩
  · rw [show reg st'.data .rax = _ from hm'.regs .rax _ hrax]; exact hrsi
  · rw [hd]; exact hW
  · intro q hq; rw [hd]; exact hso q hq

/-- **`b12`**: `x` stored at `i`, the words above all moved; RSI = `n + 1`. -/
theorem at12 (hp : Placed code k) (h : InsDPre ps m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TranscriptInsD.b12Offset))
    (hc : Cm ps m0 st.data) {i : Nat} (hi : i ≤ ps.length)
    (h8 : reg st.data .r8 = BitVec.ofNat 64 i)
    (hins : insD ps (xW m0) = ps.take i ++ xW m0 :: ps.drop i)
    (harr : ArrAt st.data.dmem (reg m0 .rdi) (shifted ps i)) :
    Eventually (step1 Host.exe) (Goal ps m0) st := by
  have hlt := pre_lt h
  have hnw := pre_nw h
  have hle : 8 * i + 8 ≤ 1808 := by omega
  have hwf := wf1 h hc.frame (by omega) hle
  have hm : Match (frameEnv m0 st.data 48 [(off (reg m0 .rdi) (8 * i), 8)]) endS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨(endAddr_eval hc.r14 (by omega) hc.rdi h8).trans (by
        rw [show (frameEnv m0 st.data 48 [(off (reg m0 .rdi) (8 * i), 8)]).base 1 =
          off (reg m0 .rdi) (8 * i) from rfl]; exact (add_zero64 _).symm), trivial⟩
  refine exec_at (infix_of b12_in_code (by simp [b12]) hp) exit_b12 hwf nofun hpc hm
    fun st' hm' hpc' => ?_
  obtain ⟨hmid, hwx, hws, hrsi⟩ := ok_b12
  have hf' := Frame.of_block hc.frame hwf hm' hmid slots_le
  have hs := chunk_write h (lo := 0) (by omega) hle le_rfl hc.frame hm' fun w hw ↦
    ⟨(hws w hw).1, Nat.zero_le _, (hws w hw).2⟩
  have hx : NativeRustcVm.WordAt st'.data.dmem (off (reg m0 .rdi) (8 * i)) (xW m0) := by
    have := wordAt_write hm' (r := 1) (o := 0) rfl (by omega) fun t ht ↦ by
      rw [Nat.zero_add]; exact hwx t ht
    rw [off_zero] at this
    convert this using 2
    exact hc.rcx.symm
  have hdom := shifted_dom (ps := ps) (j := i)
  have harr' : ArrAt st'.data.dmem (reg m0 .rdi)
      (Function.update (shifted ps i) i (some (xW m0))) :=
    arr_after (lo := 8 * i + 0) (hi := 8 * i + 8) harr hnw hs (fun idx w hw hout ↦ by
      rw [Function.update_of_ne (by omega)] at hw
      exact ⟨hw, by have := hdom idx w hw; omega⟩)
      (fun idx w hw hin1 hin2 ↦ by
        obtain rfl : idx = i := by omega
        rw [Function.update_self] at hw
        cases hw
        exact hx)
  rw [shifted_final ps hi] at harr'
  have hlen : (insD ps (xW m0)).length = ps.length + 1 := by
    rw [hins, List.length_append, List.length_take, List.length_cons, List.length_drop,
      Nat.min_eq_left hi]
    omega
  refine fin13 hp h (next_pc b12_next hpc') hf' ?_ (by rw [hins]; exact harr'.wordsAt)
    (so_words hc.so hs hnw)
  rw [show reg st'.data .rsi = _ from hm'.regs .rsi _ hrsi, hlen]
  show (BinOp.apply .add .W64 (reg st.data .rsi) (BitVec.ofNat 64 1)).toNat = _
  rw [hc.rsi, add1_ofNat _, BitVec.toNat_ofNat]
  omega


/-! ## The shift -/

omit [Host] in
theorem keep_reg [Labels] {env : Env} {S S' : SState} {d d' : MachineData} (hm : Match env S d)
    (hm' : Match env S' d') {r : Reg64} (h : S'.reg r = S.reg r) (hs : (S.reg r).isSome) :
    reg d' r = reg d r := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
  exact Match.reg_eq hm hm' hv (h.trans hv)

omit [Host] in
theorem shiftS_some : ∀ r ∈ allRegs, (shiftS.reg r).isSome := by native_decide
omit [Host] in
theorem scanS_some : ∀ r ∈ allRegs, (scanS.reg r).isSome := by native_decide
omit [Host] in
theorem oddS_some : ∀ r ∈ allRegs, (oddS.reg r).isSome := by native_decide

omit [Host] in
theorem jnext_eq {T j : Nat} (h2 : 2 ≤ j) (hjT : j ≤ T) (hT : T < 226) :
    BitVec.ofNat 64 18446744073709551614 + (BitVec.ofNat 64 T + BitVec.ofNat 64 (2 ^ 64 - (T - j))) =
      BitVec.ofNat 64 (j - 2) := by
  rw [show (18446744073709551614 : Nat) = 2 ^ 64 - 2 from rfl, ofNat_neg (by omega),
    ofNat_neg (by omega)]
  obtain ⟨d, rfl⟩ : ∃ d, T = j + d := ⟨T - j, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, j = e + 2 := ⟨j - 2, by omega⟩
  rw [show e + 2 + d - (e + 2) = d by omega, show e + 2 - 2 = e by omega]
  simp only [← BitVec.natCast_eq_ofNat]
  push_cast
  rw [show (18446744073709551614#64 : BitVec 64) = -2 by native_decide,
    show (2#64 : BitVec 64) = 2 from rfl]
  ring

omit [Host] in
theorem negNeg {a c : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) (hac : a + c < 2 ^ 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 64 - a)) (BitVec.ofNat 64 (2 ^ 64 - c)) =
      BitVec.ofNat 64 (2 ^ 64 - (a + c)) := by
  rw [add64, ofNat_neg ha, ofNat_neg hc, ofNat_neg hac, BitVec.ofNat_add]
  ring

/-- The head of the descending shift: `j - i ≥ 2` is even and all words above `j` have moved. -/
structure L6 (ps : List UInt64) (m0 : MachineData) (i T j : Nat) (d : MachineData) : Prop where
  cm : Cm ps m0 d
  r8 : reg d .r8 = BitVec.ofNat 64 i
  r9 : reg d .r9 = BitVec.ofNat 64 T -- Initial cursor `T`, after the optional odd move.
  rbp : reg d .rbp = BitVec.ofNat 64 (2 ^ 64 - (T - j)) -- Signed displacement `j - T`, used in the addresses.
  rbx : reg d .rbx = BitVec.ofNat 64 j
  r11 : reg d .r11 = BitVec.ofNat 64 (j - 1)
  r10 : reg d .r10 = BitVec.ofNat 64 (j - 2)
  r13 : reg d .r13 = off (reg m0 .rdi) (8 * (T - 1))
  arr : ArrAt d.dmem (reg m0 .rdi) (shifted ps j)
  hij : i + 2 ≤ j
  hjT : j ≤ T
  hT : T ≤ ps.length
  par : (j - i) % 2 = 0

/-- **The loop** `b11`, from `j` down to `i`, then `b12`. -/
theorem loop11 (hp : Placed code k) (h : InsDPre ps m0) {i T : Nat}
    (hins : insD ps (xW m0) = ps.take i ++ xW m0 :: ps.drop i) :
    ∀ (j : Nat) {st : MachineState},
      st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TranscriptInsD.b11Offset) →
      L6 ps m0 i T j st.data → Eventually (step1 Host.exe) (Goal ps m0) st := by
  intro j st hpc hI
  refine Sym.loop (fun n st ↦ st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TranscriptInsD.b11Offset) ∧
    ∃ j, j = n ∧ L6 ps m0 i T j st.data) (fun n st ⟨hpc, j, hjn, hI⟩ ↦ ?_) ⟨hpc, j, rfl, hI⟩
  subst hjn
  have hlt := pre_lt h
  have hnw := pre_nw h
  have hc := hI.cm
  have hij := hI.hij
  have hjT := hI.hjT
  have hT := hI.hT
  have hle : 8 * (j - 2) + 24 ≤ 1808 := by omega
  have hwf := wf1 h hc.frame (by omega) hle
  have henv : ∀ r, (frameEnv m0 st.data 48 [(off (reg m0 .rdi) (8 * (j - 2)), 24)]).regs r =
      reg st.data r := fun _ ↦ rfl
  have hbase : (frameEnv m0 st.data 48 [(off (reg m0 .rdi) (8 * (j - 2)), 24)]).base 1 =
      off (reg m0 .rdi) (8 * (j - 2)) := rfl
  have hm : Match (frameEnv m0 st.data 48 [(off (reg m0 .rdi) (8 * (j - 2)), 24)]) shiftS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨(shift_k1 hc.r14 (by omega) hjT (by omega) hI.r13 hI.r11 hI.rbp).trans (by rw [hbase]),
        (shift_k2 hc.r14 (by omega) hjT (by omega) hc.rdi hI.r9 hI.rbx hI.rbp).trans (by rw [hbase]),
        (shift_k3 hc.r14 (by omega) hjT (by omega) hc.rdi hI.r9 hI.r10 hI.rbp).trans (by rw [hbase]),
        trivial⟩
  refine exec_at (infix_of b11_in_code (by simp [b11]) hp) exit_b11 hwf nofun hpc hm
    fun st' hm' hpc' => ?_
  obtain ⟨hmid, hw8, hw16, hws, hDeltaStep, hLoStep, hHiStep, hMidStep, hkeep⟩ := ok_b11
  have hf' := Frame.of_block hc.frame hwf hm' hmid slots_le
  have hs := chunk_write h (lo := 8) (by omega) hle (by omega) hc.frame hm' fun w hw ↦ hws w hw
  have hk : ∀ r ∈ [Reg64.rdi, .rsi, .rcx, .r14, .r8, .r9, .r13], reg st'.data r = reg st.data r :=
    fun r hr ↦ keep_reg hm hm' (hkeep r (mem_allRegs r) (by revert hr; revert r; native_decide))
      (shiftS_some r (mem_allRegs r))
  have hrv : ∀ r v, (after b11 shiftS).reg r = some v → reg st'.data r =
      v.eval (frameEnv m0 st.data 48 [(off (reg m0 .rdi) (8 * (j - 2)), 24)]) :=
    fun r v hv ↦ hm'.regs r v hv
  -- The two words read.
  have hj2 : j - 2 < ps.length := by omega
  have hj1 : j - 1 < ps.length := by omega
  have hA0 := hI.arr (j - 2) ps[j - 2] (by unfold shifted; simp [show j - 2 ≤ j by omega])
  have hA1 := hI.arr (j - 1) ps[j - 1] (by unfold shifted; simp [show j - 1 ≤ j by omega])
  have hl0 : (frameEnv m0 st.data 48 [(off (reg m0 .rdi) (8 * (j - 2)), 24)]).load 1 0 8 =
      ps[j - 2].toBitVec := load_ofMachine (o := 0) rfl (by rw [off_zero]; exact hA0)
  have hl8 : (frameEnv m0 st.data 48 [(off (reg m0 .rdi) (8 * (j - 2)), 24)]).load 1 8 8 =
      ps[j - 1].toBitVec := load_ofMachine (o := 8) rfl (by
        rw [off_off, show 8 * (j - 2) + 8 = 8 * (j - 1) by omega]; exact hA1)
  have hW1 : NativeRustcVm.WordAt st'.data.dmem (off (reg m0 .rdi) (8 * (j - 1))) ps[j - 2] := by
    have := wordAt_write hm' (r := 1) (o := 8) rfl (by omega) hw8
    rw [Sym.eval, hl0, off_off, show 8 * (j - 2) + 8 = 8 * (j - 1) by omega] at this
    exact this
  have hW2 : NativeRustcVm.WordAt st'.data.dmem (off (reg m0 .rdi) (8 * j)) ps[j - 1] := by
    have := wordAt_write hm' (r := 1) (o := 16) rfl (by omega) hw16
    rw [Sym.eval, hl8, off_off, show 8 * (j - 2) + 16 = 8 * j by omega] at this
    exact this
  have hdom := shifted_dom (ps := ps) (j := j - 2)
  have harr : ArrAt st'.data.dmem (reg m0 .rdi) (shifted ps (j - 2)) :=
    arr_after (lo := 8 * (j - 2) + 8) (hi := 8 * (j - 2) + 24) hI.arr hnw hs
      (fun idx w hw hout ↦ by
        refine ⟨?_, by have := hdom idx w hw; omega⟩
        rw [← hw]
        unfold shifted
        by_cases h1 : idx ≤ j - 2
        · simp [h1, show idx ≤ j by omega]
        · simp [h1, show ¬ idx ≤ j by omega])
      (fun idx w hw hin1 hin2 ↦ by
        rcases (show idx = j - 1 ∨ idx = j by omega) with hx | hx
        · rw [hx] at hw ⊢
          unfold shifted at hw
          simp only [show ¬ j - 1 ≤ j - 2 by omega, ↓reduceIte,
            show j - 1 - 1 = j - 2 by omega, List.getElem?_eq_getElem hj2, Option.some.injEq] at hw
          subst hw; exact hW1
        · rw [hx] at hw ⊢
          unfold shifted at hw
          simp only [show ¬ j ≤ j - 2 by omega, ↓reduceIte, List.getElem?_eq_getElem hj1,
            Option.some.injEq] at hw
          subst hw; exact hW2)
  -- The loop's test: `j - 2` against `i`.
  have hjn : jNext.eval (frameEnv m0 st.data 48 [(off (reg m0 .rdi) (8 * (j - 2)), 24)]) =
      BitVec.ofNat 64 (j - 2) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614)
      (BinOp.apply .add .W64 (reg st.data .r9) (reg st.data .rbp)) = _
    rw [hI.r9, hI.rbp, add64, add64]
    exact jnext_eq (by omega) hjT (by omega)
  simp only [PcOk, SBool.eval] at hpc'
  simp only [hjn, show (Sym.reg .r8).eval (frameEnv m0 st.data 48
      [(off (reg m0 .rdi) (8 * (j - 2)), 24)]) = BitVec.ofNat 64 i from hI.r8,
    lt_ofNat (show j - 2 < 2 ^ 64 by omega) (show i < 2 ^ 64 by omega),
    eq_ofNat (show j - 2 < 2 ^ 64 by omega) (show i < 2 ^ 64 by omega)] at hpc'
  have hc' : Cm ps m0 st'.data :=
    ⟨hf', (hk _ (by simp)).trans hc.rdi, (hk _ (by simp)).trans hc.rsi,
      (hk _ (by simp)).trans hc.rcx, (hk _ (by simp)).trans hc.r14, so_words hc.so hs hnw⟩
  have hsub : ∀ r a, (after b11 shiftS).reg r =
      some (.bin .add .W64 (.lit 18446744073709551614) (.reg r)) →
      reg st.data r = BitVec.ofNat 64 a → 2 ≤ a → a < 2 ^ 64 →
      reg st'.data r = BitVec.ofNat 64 (a - 2) := fun r a hr ha h2 hlt ↦ by
    rw [hrv _ _ hr]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614) (reg st.data r) = _
    rw [ha, show (18446744073709551614 : Nat) = 2 ^ 64 - 2 from rfl, negAdd_ofNat h2 hlt]
  by_cases hend : j - 2 = i
  · simp only [hend, decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte] at hpc'
    refine Eventually.mono (at12 hp h (next_pc b11_next hpc') hc' (by omega)
      ((hk _ (by simp)).trans hI.r8) hins (hend ▸ harr)) fun _ h ↦ Or.inl h
  · have hgt : i + 2 ≤ j - 2 := by have := hI.par; omega
    simp only [show ¬ j - 2 < i by omega, hend, decide_false, Bool.not_false, Bool.and_self,
      ↓reduceIte] at hpc'
    have hpcL : st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TranscriptInsD.b11Offset) :=
      hpc'.trans (hp.label NativeRustcVmX64.Vm.TranscriptInsD.label_6_at)
    have hDelta : reg st'.data .rbp = BitVec.ofNat 64 (2 ^ 64 - (T - (j - 2))) := by
      rw [hrv _ _ hDeltaStep]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614) (reg st.data .rbp) = _
      rw [hI.rbp, show (18446744073709551614 : Nat) = 2 ^ 64 - 2 from rfl,
        negNeg (by omega) (by omega) (by omega), show 2 + (T - j) = T - (j - 2) by omega]
    have hHi := hsub .rbx j hHiStep hI.rbx (by omega) (by omega)
    have hMid := hsub .r11 (j - 1) hMidStep hI.r11 (by omega) (by omega)
    have hLo := hsub .r10 (j - 2) hLoStep hI.r10 (by omega) (by omega)
    rw [show j - 1 - 2 = j - 2 - 1 by omega] at hMid
    have hL : L6 ps m0 i T (j - 2) st'.data :=
      { cm := hc', r8 := (hk _ (by simp)).trans hI.r8, r9 := (hk _ (by simp)).trans hI.r9,
        rbp := hDelta, rbx := hHi, r11 := hMid, r10 := hLo, r13 := (hk _ (by simp)).trans hI.r13,
        arr := harr, hij := hgt, hjT := by omega, hT := hT, par := by have := hI.par; omega }
    exact .done _ (Or.inr ⟨j - 2, by omega, hpcL, j - 2, rfl, hL⟩)


/-! ## Arithmetic of `b6` to `b10` -/

theorem min225_eval {env : Env} {n : Nat} (hn : n < 226)
    (h : env.regs .rsi = BitVec.ofNat 64 n) : min225.eval env = BitVec.ofNat 64 n := by
  show (if CmpOp.apply .ult .W64 (env.regs .rsi) (BitVec.ofNat 64 225) = true then env.regs .rsi
    else BitVec.ofNat 64 225) = _
  rw [h, lt_ofNat (by omega) (by omega)]
  by_cases h' : n < 225
  · simp only [h', decide_true, ↓reduceIte]
  · simp only [h', decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show n = 225 by omega]

omit [Host] in
theorem par_eval {a b : Nat} (hba : b ≤ a) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .sub .W32
      (UnOp.apply .trunc .W32 (BitVec.ofNat 64 a)) (BitVec.ofNat 64 b)) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = decide ((a - b) % 2 = 0) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [CmpOp.apply, BinOp.apply, UnOp.apply, low, ext, beq_iff_eq, ← BitVec.toNat_inj,
    BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [Width.bits]
  rw [show (1 % 2 ^ 64 % 2 ^ 8 : Nat) = 1 by norm_num, Nat.and_one_is_mod]
  omega

omit [Host] in
theorem shiftBase_eval (p : BitVec 64) {T : Nat} (hT : 1 ≤ T) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608)
      (BinOp.apply .add .W64 p (BinOp.apply .mul .W64 (BitVec.ofNat 64 T) (BitVec.ofNat 64 8))) =
      off p (8 * (T - 1)) := by
  rw [add64, add64, mul64]
  obtain ⟨e, rfl⟩ : ∃ e, T = e + 1 := ⟨T - 1, by omega⟩
  rw [show e + 1 - 1 = e by omega]
  simp only [off, ← BitVec.natCast_eq_ofNat]
  push_cast
  rw [show (18446744073709551608#64 : BitVec 64) = -8 by native_decide,
    show (8#64 : BitVec 64) = 8 from rfl, show (1#64 : BitVec 64) = 1 from rfl]
  ring

omit [Host] in
theorem off_ofInt (p : BitVec 64) (a o : Nat) : off p (a + o) = off p a + BitVec.ofInt 64 o := by
  simp only [off, BitVec.ofInt_natCast, BitVec.ofNat_add, BitVec.add_assoc]

omit [Host] in
theorem shiftDelta_zero {T : Nat} : BitVec.ofNat 64 0 = BitVec.ofNat 64 (2 ^ 64 - (T - T)) := by
  rw [Nat.sub_self, Nat.sub_zero]; native_decide



/-! ## `b9`, `b10`: into the loop -/

/-- **`b10`**: the loop's registers, `j = T`. -/
theorem at10 (hp : Placed code k) (h : InsDPre ps m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TranscriptInsD.b10Offset))
    (hc : Cm ps m0 st.data) {i T : Nat} (hiT : i + 2 ≤ T) (hTn : T ≤ ps.length)
    (hpar : (T - i) % 2 = 0) (h8 : reg st.data .r8 = BitVec.ofNat 64 i)
    (hTop : reg st.data .r9 = BitVec.ofNat 64 T)
    (hins : insD ps (xW m0) = ps.take i ++ xW m0 :: ps.drop i)
    (harr : ArrAt st.data.dmem (reg m0 .rdi) (shifted ps T)) :
    Eventually (step1 Host.exe) (Goal ps m0) st := by
  have hlt := pre_lt h
  refine exec_at (infix_of b10_in_code (by simp [b10]) hp) exit_b10 (wf0 h hc.frame) nofun hpc
    (match_reg hc.frame) fun st' hm' hpc' => ?_
  obtain ⟨hok, hLoInit, hHiInit, hMidInit, hDeltaInit, hBaseInit⟩ := ok_b10
  obtain ⟨hc', hd, hr⟩ := regs_step h hc hok hm' (by native_decide)
  simp only [PcOk] at hpc'
  have hv : ∀ r v, (after b10 regS).reg r = some v → reg st'.data r =
      v.eval (frameEnv m0 st.data 48 []) := fun r v hv ↦ hm'.regs r v hv
  refine loop11 hp h hins T (next_pc b10_next hpc')
    { cm := hc', r8 := (hr .r8 rfl).trans h8, r9 := (hr .r9 rfl).trans hTop, rbp := ?_,
      rbx := ?_, r11 := ?_, r10 := ?_, r13 := ?_, arr := by rw [hd]; exact harr,
      hij := hiT, hjT := le_rfl, hT := hTn, par := hpar }
  · rw [hv _ _ hDeltaInit]; exact shiftDelta_zero
  · rw [hv _ _ hHiInit]; exact hTop
  · rw [hv _ _ hMidInit]
    show BinOp.apply .add .W64 (reg st.data .r9) (BitVec.ofNat 64 18446744073709551615) = _
    rw [hTop, show (18446744073709551615 : Nat) = 2 ^ 64 - 1 from rfl,
      addNeg_ofNat (by omega) (by omega)]
  · rw [hv _ _ hLoInit]
    show BinOp.apply .add .W64 (reg st.data .r9) (BitVec.ofNat 64 18446744073709551614) = _
    rw [hTop, show (18446744073709551614 : Nat) = 2 ^ 64 - 2 from rfl,
      addNeg_ofNat (by omega) (by omega)]
  · rw [hv _ _ hBaseInit]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608)
      (BinOp.apply .add .W64 (reg st.data .rdi)
        (BinOp.apply .mul .W64 (reg st.data .r9) (BitVec.ofNat 64 8))) = _
    rw [hTop, hc.rdi]
    exact shiftBase_eval _ (by omega)

/-- **`b9`** (`label_4`): `i + 1 = n` stores `x` (`b12`); otherwise the loop. -/
theorem at9 (hp : Placed code k) (h : InsDPre ps m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TranscriptInsD.b9Offset))
    (hc : Cm ps m0 st.data) {i T : Nat} (hiT : i ≤ T) (hTn : T ≤ ps.length)
    (hnT : ps.length ≤ T + 1) (hin : i < ps.length) (hpar : (T - i) % 2 = 0)
    (h8 : reg st.data .r8 = BitVec.ofNat 64 i) (hCount : reg st.data .r10 = BitVec.ofNat 64 ps.length)
    (hAfter : reg st.data .r11 = BitVec.ofNat 64 (i + 1)) (hTop : reg st.data .r9 = BitVec.ofNat 64 T)
    (hins : insD ps (xW m0) = ps.take i ++ xW m0 :: ps.drop i)
    (harr : ArrAt st.data.dmem (reg m0 .rdi) (shifted ps T)) :
    Eventually (step1 Host.exe) (Goal ps m0) st := by
  have hlt := pre_lt h
  refine exec_at (infix_of b9_in_code (by simp [b9]) hp) exit_b9 (wf0 h hc.frame) nofun hpc
    (match_reg hc.frame) fun st' hm' hpc' => ?_
  obtain ⟨hc', hd, hr⟩ := regs_step h hc ok_b9 hm' (by native_decide)
  have hcnd : (SBool.cmp .eq .W64 (.reg .r10) (.reg .r11)).eval (frameEnv m0 st.data 48 []) =
      decide (ps.length = i + 1) := by
    show CmpOp.apply .eq .W64 (reg st.data .r10) (reg st.data .r11) = _
    rw [hCount, hAfter, eq_ofNat (by omega) (by omega)]
  simp only [PcOk, hcnd] at hpc'
  by_cases he : ps.length = i + 1
  · simp only [he, decide_true, ↓reduceIte] at hpc'
    obtain rfl : T = i := by omega
    exact at12 hp h (hpc'.trans (hp.label NativeRustcVmX64.Vm.TranscriptInsD.label_10_at)) hc'
      (by omega) ((hr .r8 rfl).trans h8) hins (by rw [hd]; exact harr)
  · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc'
    exact at10 hp h (next_pc b9_next hpc') hc' (by omega) hTn (by omega) ((hr .r8 rfl).trans h8)
      ((hr .r9 rfl).trans hTop) hins (by rw [hd]; exact harr)

/-! ## `b7`, `b8`: one word when `n - i` is odd -/

/-- **`b8`**: word `n - 1` to `n`. -/
theorem at8 (hp : Placed code k) (h : InsDPre ps m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TranscriptInsD.b8Offset))
    (hc : Cm ps m0 st.data) {i : Nat} (hin : i < ps.length) (hpar : (ps.length - i) % 2 = 1)
    (h8 : reg st.data .r8 = BitVec.ofNat 64 i) (hCount : reg st.data .r10 = BitVec.ofNat 64 ps.length)
    (hAfter : reg st.data .r11 = BitVec.ofNat 64 (i + 1))
    (hins : insD ps (xW m0) = ps.take i ++ xW m0 :: ps.drop i)
    (harr : ArrAt st.data.dmem (reg m0 .rdi) (shifted ps ps.length)) :
    Eventually (step1 Host.exe) (Goal ps m0) st := by
  have hlt := pre_lt h
  have hnw := pre_nw h
  set n := ps.length with hn
  have hle : 8 * (n - 1) + 16 ≤ 1808 := by omega
  have hwf := wf1 h hc.frame (by omega) hle
  have hbase : (frameEnv m0 st.data 48 [(off (reg m0 .rdi) (8 * (n - 1)), 16)]).base 1 =
      off (reg m0 .rdi) (8 * (n - 1)) := rfl
  have hm : Match (frameEnv m0 st.data 48 [(off (reg m0 .rdi) (8 * (n - 1)), 16)]) oddS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨(oddLoad_eval hc.r14 (by omega) (by omega) hc.rdi hCount).trans (by
          rw [hbase]; exact (add_zero64 _).symm),
        (oddStore_eval hc.rdi hCount).trans (by
          rw [hbase, show 8 * n = 8 * (n - 1) + 8 by omega]; exact off_ofInt _ _ 8), trivial⟩
  refine exec_at (infix_of b8_in_code (by simp [b8]) hp) exit_b8 hwf nofun hpc hm
    fun st' hm' hpc' => ?_
  obtain ⟨hmid, hw8, hws, hTop, hkeep⟩ := ok_b8
  have hf' := Frame.of_block hc.frame hwf hm' hmid slots_le
  have hs := chunk_write h (lo := 8) (by omega) hle le_rfl hc.frame hm' fun w hw ↦ hws w hw
  have hk : ∀ r ∈ [Reg64.rdi, .rsi, .rcx, .r14, .r8, .r10, .r11], reg st'.data r = reg st.data r :=
    fun r hr ↦ keep_reg hm hm' (hkeep r (mem_allRegs r) (by revert hr; revert r; native_decide)
      (by revert hr; revert r; native_decide) (by revert hr; revert r; native_decide))
      (oddS_some r (mem_allRegs r))
  have hn1 : n - 1 < n := by omega
  have hA := harr (n - 1) ps[n - 1] (by unfold shifted; simp [show n - 1 ≤ n by omega])
  have hl0 : (frameEnv m0 st.data 48 [(off (reg m0 .rdi) (8 * (n - 1)), 16)]).load 1 0 8 =
      ps[n - 1].toBitVec := load_ofMachine (o := 0) rfl (by rw [off_zero]; exact hA)
  have hW : NativeRustcVm.WordAt st'.data.dmem (off (reg m0 .rdi) (8 * n)) ps[n - 1] := by
    have := wordAt_write hm' (r := 1) (o := 8) rfl (by omega) hw8
    rw [Sym.eval, hl0, off_off, show 8 * (n - 1) + 8 = 8 * n by omega] at this
    exact this
  have hdom := shifted_dom (ps := ps) (j := n)
  have harr' : ArrAt st'.data.dmem (reg m0 .rdi) (shifted ps (n - 1)) := by
    rw [← shifted_one ps (j := n) (by omega)]
    refine arr_after (lo := 8 * (n - 1) + 8) (hi := 8 * (n - 1) + 16) harr hnw hs
      (fun idx w hw hout ↦ ?_) (fun idx w hw hin1 hin2 ↦ ?_)
    · rw [Function.update_of_ne (by omega)] at hw
      exact ⟨hw, by have := hdom idx w hw; omega⟩
    · obtain rfl : idx = n := by omega
      rw [Function.update_self, List.getElem?_eq_getElem hn1, Option.some.injEq] at hw
      subst hw; exact hW
  simp only [PcOk] at hpc'
  have hc' : Cm ps m0 st'.data :=
    ⟨hf', (hk _ (by simp)).trans hc.rdi, (hk _ (by simp)).trans hc.rsi,
      (hk _ (by simp)).trans hc.rcx, (hk _ (by simp)).trans hc.r14, so_words hc.so hs hnw⟩
  refine at9 hp h (next_pc b8_next hpc') hc' (T := n - 1) (by omega) (by omega) (by omega) hin
    (by omega) ((hk _ (by simp)).trans h8) ((hk _ (by simp)).trans hCount)
    ((hk _ (by simp)).trans hAfter) ?_ hins harr'
  rw [show reg st'.data .r9 = _ from hm'.regs .r9 _ hTop]
  show BinOp.apply .add .W64 (reg st.data .r10) (BitVec.ofNat 64 18446744073709551615) = _
  rw [hCount, show (18446744073709551615 : Nat) = 2 ^ 64 - 1 from rfl,
    addNeg_ofNat (by omega) (by omega)]

/-- **`b7`**: `n - i` even goes to `b9`, odd to `b8`. -/
theorem at7 (hp : Placed code k) (h : InsDPre ps m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TranscriptInsD.b7Offset))
    (hc : Cm ps m0 st.data) {i : Nat} (hin : i < ps.length)
    (h8 : reg st.data .r8 = BitVec.ofNat 64 i) (hCount : reg st.data .r10 = BitVec.ofNat 64 ps.length)
    (hins : insD ps (xW m0) = ps.take i ++ xW m0 :: ps.drop i)
    (harr : ArrAt st.data.dmem (reg m0 .rdi) (shifted ps ps.length)) :
    Eventually (step1 Host.exe) (Goal ps m0) st := by
  have hlt := pre_lt h
  refine exec_at (infix_of b7_in_code (by simp [b7]) hp) exit_b7 (wf0 h hc.frame) nofun hpc
    (match_reg hc.frame) fun st' hm' hpc' => ?_
  obtain ⟨hok, hAfter, hTop⟩ := ok_b7
  obtain ⟨hc', hd, hr⟩ := regs_step h hc hok hm' (by native_decide)
  have hAfter' : reg st'.data .r11 = BitVec.ofNat 64 (i + 1) := by
    rw [show reg st'.data .r11 = _ from hm'.regs .r11 _ hAfter]
    show BinOp.apply .add .W64 (reg st.data .r8) (BitVec.ofNat 64 1) = _
    rw [h8, add1_ofNat]
  have hTop' : reg st'.data .r9 = BitVec.ofNat 64 ps.length := by
    rw [show reg st'.data .r9 = _ from hm'.regs .r9 _ hTop]; exact hCount
  have hcnd : (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .sub .W32 (.un .trunc .W32 (.reg .r10))
      (.reg .r8)) (.lit 1)) (.lit 0)).eval (frameEnv m0 st.data 48 []) =
      decide ((ps.length - i) % 2 = 0) := by
    show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .sub .W32
      (UnOp.apply .trunc .W32 (reg st.data .r10)) (reg st.data .r8)) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = _
    rw [hCount, h8]; exact par_eval (by omega)
  simp only [PcOk, hcnd] at hpc'
  by_cases he : (ps.length - i) % 2 = 0
  · simp only [he, decide_true, ↓reduceIte] at hpc'
    exact at9 hp h (hpc'.trans (hp.label NativeRustcVmX64.Vm.TranscriptInsD.label_4_at)) hc'
      (T := ps.length) (by omega) le_rfl (by omega) hin he ((hr .r8 rfl).trans h8)
      ((hr .r10 rfl).trans hCount) hAfter' hTop' hins (by rw [hd]; exact harr)
  · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc'
    exact at8 hp h (next_pc b7_next hpc') hc' hin (by omega) ((hr .r8 rfl).trans h8)
      ((hr .r10 rfl).trans hCount) hAfter' hins (by rw [hd]; exact harr)

/-- **`b6`** (`label_1`): `min n 225 = n`; `n ≤ i` stores `x` (`b12`). -/
theorem at6 (hp : Placed code k) (h : InsDPre ps m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TranscriptInsD.b6Offset))
    (hc : Cm ps m0 st.data) {i : Nat} (hin : i ≤ ps.length)
    (h8 : reg st.data .r8 = BitVec.ofNat 64 i)
    (hins : insD ps (xW m0) = ps.take i ++ xW m0 :: ps.drop i)
    (harr : ArrAt st.data.dmem (reg m0 .rdi) (shifted ps ps.length)) :
    Eventually (step1 Host.exe) (Goal ps m0) st := by
  have hlt := pre_lt h
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) exit_b6 (wf0 h hc.frame) nofun hpc
    (match_reg hc.frame) fun st' hm' hpc' => ?_
  obtain ⟨hok, hCount⟩ := ok_b6
  obtain ⟨hc', hd, hr⟩ := regs_step h hc hok hm' (by native_decide)
  have hmin : min225.eval (frameEnv m0 st.data 48 []) = BitVec.ofNat 64 ps.length :=
    min225_eval hlt hc.rsi
  have hcnd : ((SBool.cmp .ult .W64 min225 (.reg .r8)).or
      (SBool.cmp .eq .W64 min225 (.reg .r8))).eval (frameEnv m0 st.data 48 []) =
      (decide (ps.length < i) || decide (ps.length = i)) := by
    show (CmpOp.apply .ult .W64 (min225.eval _) (reg st.data .r8) ||
      CmpOp.apply .eq .W64 (min225.eval _) (reg st.data .r8)) = _
    rw [hmin, h8, lt_ofNat (by omega) (by omega), eq_ofNat (by omega) (by omega)]
  simp only [PcOk, hcnd] at hpc'
  by_cases he : ps.length = i
  · simp only [he, decide_true, Bool.or_true, ↓reduceIte] at hpc'
    exact at12 hp h (hpc'.trans (hp.label NativeRustcVmX64.Vm.TranscriptInsD.label_10_at)) hc'
      hin ((hr .r8 rfl).trans h8) hins (by rw [hd, ← he]; exact harr)
  · simp only [show ¬ ps.length < i by omega, he, decide_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte] at hpc'
    exact at7 hp h (next_pc b6_next hpc') hc' (by omega) ((hr .r8 rfl).trans h8)
      ((hm'.regs .r10 _ hCount).trans hmin) hins (by rw [hd]; exact harr)



/-! ## The scan -/

/-- The scan's head `label_7`: words `< k` below `x`. -/
structure L7 (ps : List UInt64) (m0 : MachineData) (k : Nat) (d : MachineData) : Prop where
  cm : Cm ps m0 d
  r8 : reg d .r8 = BitVec.ofNat 64 k
  hk : k < ps.length
  below : ∀ k' < k, ∀ y, ps[k']? = some y → y < xW m0
  arr : ArrAt d.dmem (reg m0 .rdi) (shifted ps ps.length)

/-- **The scan** `b2`–`b5`: `b13` when `x` is found, `b12` past the last word, else `b6`. -/
theorem scan (hp : Placed code k) (h : InsDPre ps m0) :
    ∀ (j : Nat) {st : MachineState},
      st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TranscriptInsD.b2Offset) →
      L7 ps m0 j st.data → Eventually (step1 Host.exe) (Goal ps m0) st := by
  intro j st hpc hI
  refine Sym.loop (fun m st ↦ st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TranscriptInsD.b2Offset) ∧
    ∃ j, m = ps.length - j ∧ L7 ps m0 j st.data) (fun m st ⟨hpc, j, hjm, hI⟩ ↦ ?_)
    ⟨hpc, j, rfl, hI⟩
  subst hjm
  have hlt := pre_lt h
  have hnw := pre_nw h
  have hc := hI.cm
  have hj := hI.hk
  have hle : 8 * j + 8 ≤ 1808 := by omega
  have hwf := wf1 h hc.frame (by omega) hle
  set env := frameEnv m0 st.data 48 [(off (reg m0 .rdi) (8 * j), 8)] with henv
  have hm : Match env scanS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨(scanAddr_eval hc.r14 (by omega) hc.rdi hI.r8).trans (by
        rw [show env.base 1 = off (reg m0 .rdi) (8 * j) from rfl]; exact (add_zero64 _).symm),
        trivial⟩
  have hA := hI.arr j ps[j] (by unfold shifted; simp [show j ≤ ps.length by omega])
  have hl0 : env.load 1 0 8 = ps[j].toBitVec := load_ofMachine (o := 0) rfl (by
    rw [off_zero]; exact hA)
  have hkeep : ∀ {S' : SState} {d' : MachineData}, Match env S' d' → MidOk 48 0 slots S' = true →
      S'.mem = [] → (∀ r ∈ allRegs, r ≠ .rax → r ≠ .rdx → S'.reg r = scanS.reg r) →
      L7 ps m0 j d' ∧ d'.dmem = st.data.dmem := fun {S' d'} hm' hmid hmem hr ↦ by
    have hd : d'.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
    have hk : ∀ r ∈ [Reg64.rdi, .rsi, .rcx, .r14, .r8], reg d' r = reg st.data r :=
      fun r hr' ↦ keep_reg hm hm' (hr r (mem_allRegs r) (by revert hr'; revert r; native_decide)
        (by revert hr'; revert r; native_decide)) (scanS_some r (mem_allRegs r))
    refine ⟨⟨⟨Frame.of_block hc.frame hwf hm' hmid slots_le, (hk _ (by simp)).trans hc.rdi,
      (hk _ (by simp)).trans hc.rsi, (hk _ (by simp)).trans hc.rcx, (hk _ (by simp)).trans hc.r14,
      by rw [hd]; exact hc.so⟩, (hk _ (by simp)).trans hI.r8, hj, hI.below,
      by rw [hd]; exact hI.arr⟩, hd⟩
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) exit_b2 hwf nofun hpc hm
    fun st' hm' hpc' => ?_
  obtain ⟨hmid2, hmem2, hr2⟩ := ok_b2
  obtain ⟨hI', hd'⟩ := hkeep hm' hmid2 hmem2 hr2
  have hcnd : ((SBool.cmp .ult .W64 (.load 1 0 8) (.reg .rcx)).not).eval env =
      !decide (ps[j] < xW m0) := by
    show (!CmpOp.apply .ult .W64 (Sym.eval env (.load 1 0 8)) (reg st.data .rcx)) = _
    rw [Sym.eval, hl0, hc.rcx]
    exact congrArg (!·) (ult_u64 ps[j] (xW m0))
  simp only [PcOk, hcnd] at hpc'
  have hsome : ps[j]? = some ps[j] := List.getElem?_eq_getElem hj
  by_cases hb : ps[j] < xW m0
  · -- `b3`: the next word, or `b4` past the last.
    simp only [hb, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    have hc' := hI'.cm
    refine exec_at (infix_of b3_in_code (by simp [b3]) hp) exit_b3 (wf0 h hc'.frame) nofun
      (next_pc b2_next hpc') (match_reg hc'.frame) fun st'' hm'' hpc'' => ?_
    obtain ⟨hok3, h83⟩ := ok_b3
    obtain ⟨hc'', hd'', hr''⟩ := regs_step h hc' hok3 hm'' (by native_decide)
    have h8' : reg st''.data .r8 = BitVec.ofNat 64 (j + 1) := by
      rw [show reg st''.data .r8 = _ from hm''.regs .r8 _ h83]
      show BinOp.apply .add .W64 (reg st'.data .r8) (BitVec.ofNat 64 1) = _
      rw [hI'.r8, add1_ofNat]
    have hcnd3 : ((SBool.cmp .eq .W64 (.reg .rsi) (.bin .add .W64 (.reg .r8) (.lit 1))).not).eval
        (frameEnv m0 st'.data 48 []) = !decide (ps.length = j + 1) := by
      show (!CmpOp.apply .eq .W64 (reg st'.data .rsi)
        (BinOp.apply .add .W64 (reg st'.data .r8) (BitVec.ofNat 64 1))) = _
      rw [hc'.rsi, hI'.r8, add1_ofNat, eq_ofNat (by omega) (by omega)]
    simp only [PcOk, hcnd3] at hpc''
    have hbelow : ∀ k' < j + 1, ∀ y, ps[k']? = some y → y < xW m0 := fun k' hk' y hy ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
      · exact hI.below k' hk' y hy
      · rw [hsome, Option.some.injEq] at hy; exact hy ▸ hb
    by_cases he : ps.length = j + 1
    · simp only [he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc''
      refine exec_at (infix_of b4_in_code (by simp [b4]) hp) exit_b4 (wf0 h hc''.frame) nofun
        (next_pc b3_next hpc'') (match_reg hc''.frame) fun s4 hm4 hpc4 => ?_
      obtain ⟨hok4, h84⟩ := ok_b4
      obtain ⟨hc4, hd4, -⟩ := regs_step h hc'' hok4 hm4 (by native_decide)
      simp only [PcOk] at hpc4
      refine Eventually.mono (at12 hp h (hpc4.trans (hp.label label_10_at)) hc4 le_rfl
        ((hm4.regs .r8 _ h84).trans hc''.rsi) ?_ (by rw [hd4, hd'', hd']; exact hI.arr))
        fun _ h ↦ Or.inl h
      rw [insD_of_scan (k := ps.length) le_rfl (he ▸ hbelow) (fun y hy ↦ by
        rw [List.getElem?_eq_none le_rfl] at hy; cases hy)]
      simp only [List.getElem?_eq_none le_rfl, reduceCtorEq, ↓reduceIte]
    · simp only [he, decide_false, Bool.not_false, ↓reduceIte] at hpc''
      exact .done _ (Or.inr ⟨ps.length - (j + 1), by omega,
        hpc''.trans (hp.label label_7_at), j + 1, rfl,
        ⟨hc'', h8', by omega, hbelow, by rw [hd'', hd']; exact hI.arr⟩⟩)
  · -- `b5`: found, or `b6` to insert at `j`.
    simp only [hb, decide_false, Bool.not_false, ↓reduceIte] at hpc'
    have hge : ∀ y, ps[j]? = some y → ¬ y < xW m0 := fun y hy ↦ by
      rw [hsome, Option.some.injEq] at hy; exact hy ▸ hb
    have hins := insD_of_scan (x := xW m0) (le_of_lt hj) hI.below hge
    refine exec_at (infix_of b5_in_code (by simp [b5]) hp) exit_b5 hwf nofun
      (hpc'.trans (hp.label label_11_at)) hm' fun st'' hm'' hpc'' => ?_
    obtain ⟨hmid5, hmem5, hr5⟩ := ok_b5
    obtain ⟨hI'', hd''⟩ := hkeep hm'' hmid5 hmem5 hr5
    have hcnd5 : (SBool.cmp .eq .W64 (.load 1 0 8) (.reg .rcx)).eval env =
        decide (ps[j] = xW m0) := by
      show CmpOp.apply .eq .W64 (Sym.eval env (.load 1 0 8)) (reg st.data .rcx) = _
      rw [Sym.eval, hl0, hc.rcx]
      exact eq_u64 ps[j] (xW m0)
    simp only [PcOk, hcnd5] at hpc''
    by_cases hx : ps[j] = xW m0
    · simp only [hx, decide_true, ↓reduceIte] at hpc''
      rw [hsome, hx] at hins
      simp only [↓reduceIte] at hins
      refine Eventually.mono (fin13 hp h (hpc''.trans (hp.label label_12_at)) hI''.cm.frame
        (by rw [hins, hI''.cm.rsi, BitVec.toNat_ofNat]; omega)
        (by rw [hins]; exact (shifted_top ps ▸ hI''.arr).wordsAt) hI''.cm.so) fun _ h ↦ Or.inl h
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc''
      rw [hsome] at hins
      simp only [Option.some.injEq, hx, ↓reduceIte] at hins
      exact Eventually.mono (at6 hp h (next_pc b5_next hpc'') hI''.cm (le_of_lt hj) hI''.r8 hins
        hI''.arr) fun _ h ↦ Or.inl h

/-! ## The function -/

theorem insD_spec (hp : Placed code k) (ps : List UInt64) :
    Spec (Labels.label entryLabel) (InsDPre ps) (InsDPost ps) := by
  intro m0 h
  have hlt := pre_lt h
  have hwf0 := wf0 h (Frame.entry (F := 48) (m0 := m0))
  unfold entryLabel
  rw [hp.label entry_at]
  refine exec_at (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf0 nofun rfl
    (match_ofMachine ⟨rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial trivial)
    fun st1 hm1 hpc1 => ?_
  obtain ⟨hpro, hws1, hx2, hx8, hMagic, hx7, hx6⟩ := ok_b0
  have hf1 : Frame m0 48 slots 0 st1.data :=
    Frame.of_prologue Frame.entry hwf0 hm1 hpro slots_le (by native_decide)
  have hs1 : NativeRustcVm.SameOutside m0.dmem st1.data.dmem
      (NativeRustcVm.InRange (stackBelow m0 48) 48) :=
    sameOutside_low hwf0 hm1 (r := 0) rfl (by native_decide) hws1
  have hc : Cm ps m0 st1.data :=
    ⟨hf1, hm1.regs .rdi _ hx7, (hm1.regs .rsi _ hx6).trans (ofNat_len h), hm1.regs .rcx _ hx2,
      hm1.regs .r14 _ hMagic, SameOutside.mono hs1 fun _ hq ↦ Or.inr hq⟩
  have h8 : reg st1.data .r8 = BitVec.ofNat 64 0 := hm1.regs .r8 _ hx8
  have harr : ArrAt st1.data.dmem (reg m0 .rdi) (shifted ps ps.length) := by
    rw [shifted_top]
    refine ArrAt.keep (W := fun _ ↦ False) (ArrAt.of_wordsAt (pre_ws h)) (pre_nw h) (arr_frame h)
      (SameOutside.mono hs1 fun _ hq ↦ Or.inr hq) fun idx w hw ↦ ?_
    have := (List.getElem?_eq_some_iff.mp hw).1
    exact ⟨by omega, fun _ _ h ↦ h⟩
  have hcnd : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval
      (frameEnv m0 m0 48 []) = decide (ps.length = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg m0 .rsi) (reg m0 .rsi))
      (BitVec.ofNat 64 0) = _
    rw [show BinOp.apply .and .W64 (reg m0 .rsi) (reg m0 .rsi) = reg m0 .rsi by
      simp only [BinOp.apply, low_W64, BitVec.and_self, ext]; exact BitVec.setWidth_eq _,
      ofNat_len h, eq_ofNat (by omega) (by omega)]
  simp only [PcOk, hcnd] at hpc1
  by_cases h0 : ps.length = 0
  · simp only [h0, decide_true, ↓reduceIte] at hpc1
    have hnil : ps = [] := List.eq_nil_of_length_eq_zero h0
    exact at6 hp h (hpc1.trans (hp.label label_1_at)) hc (by omega) h8
      (by subst hnil; rfl) harr
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 (wf0 h hf1) nofun
      (next_pc b0_next hpc1) (match_reg hf1) fun st2 hm2 hpc2 => ?_
    obtain ⟨hc2, hd2, hr2⟩ := regs_step h hc ok_b1 hm2 (by native_decide)
    simp only [PcOk] at hpc2
    exact scan hp h 0 (next_pc b1_next hpc2)
      ⟨hc2, (hr2 .r8 rfl).trans h8, by omega, fun _ h ↦ absurd h (Nat.not_lt_zero _),
        by rw [hd2]; exact harr⟩


end

end NativeRustcVmX64.Sumcheck.InsD
