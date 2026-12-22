module

public import NativeRustcVmX64.Tables.TableSumcheck.Loc
public import NativeRustcVmX64.Tables.TableSumcheck.Plain

/-!
# In-place reversal of the table sumcheck challenges

The loop exchanges one pair of 24-byte field elements. RCX and RDX point to their third
limbs; RAX holds the number of swaps left. The claim and the saved argument words are below the
challenge array and are unchanged by every iteration.
-/

namespace NativeRustcVmX64.Tables.TableSumcheck

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Bus
open NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.TableSumcheck

@[expose] public section

/-- The challenges after the first `j` swaps. -/
def Ch (m0 : MachineData) (L : List EW) (j : Nat) (d : MachineData) : Prop :=
  ∀ i (_ : i < L.length), NativeRustcVm.EWAt d.dmem (off (fb m0) (240 + 24 * i)) (rv L j i)

/-- The arguments, transcript, and claim preserved by the swapping loop. -/
structure Kp [Labels] (a : NativeRustcVm.Region) (s1 : TState) (heights : Array Nat) (m0 : MachineData)
    (c : EW) (d : MachineData) : Prop where
  bd : Bd m0 1008 N slots (outs m0) 40 d
  w48 : NativeRustcVm.WordAt d.dmem (off (fb m0) 48) (.ofBitVec (fpA m0))
  w56 : NativeRustcVm.WordAt d.dmem (off (fb m0) 56) (.ofBitVec (ev m0))
  cl : NativeRustcVm.EWAt d.dmem (off (fb m0) 104) c
  ts : TStateAt d.dmem (tA m0) a s1
  r13 : reg d .r13 = BitVec.ofNat 64 (nR heights)
  rbx : reg d .rbx = bA m0
  rbp : reg d .rbp = tA m0
  r15 : reg d .r15 = hA m0
  r9 : reg d .r9 = off (fb m0) 96

/-- The two elements exchanged in iteration `j`. -/
def swL (n j : Nat) : List (Nat × Nat) := [(240 + 24 * j, 24), (240 + 24 * (n - 1 - j), 24)]

/-- Addresses of the high limbs and remaining swaps, on entry to the loop body. -/
structure LR (m0 : MachineData) (n j : Nat) (d : MachineData) : Prop where
  rcx : reg d .rcx = off (fb m0) (256 + 24 * j)
  rdx : reg d .rdx = off (fb m0) (256 + 24 * (n - 1 - j))
  rax : reg d .rax = BitVec.ofNat 64 (n / 2 - j)

end

public section

theorem f_shr : ∀ n < 31, BinOp.apply .shr .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) =
    BitVec.ofNat 64 (n / 2) := by native_decide

theorem add_apply (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by simp [BinOp.apply]

theorem eq_apply {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x = y) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    rwa [toNat_ofNat_lt hx, toNat_ofNat_lt hy] at this
  · rintro rfl; rfl

variable {m0 : MachineData}

theorem Ch.nil {L : List EW} {j : Nat} {d d' : MachineData} (hc : Ch m0 L j d)
    (hd : d'.dmem = d.dmem) : Ch m0 L j d' := fun i hi ↦ by rw [hd]; exact hc i hi

variable [Labels] {a : NativeRustcVm.Region} {s s1 : TState} {heights : Array Nat} {bus : BusResultW} {c : EW}

/-- A block with no writes preserves the argument area and the claim. -/
theorem Kp.nil (h : TableSumcheckPre a s heights bus m0) {d d' : MachineData}
    (H : Kp a s1 heights m0 c d) {Sy : SState} (hwf : (E m0 d [] 0).WF)
    (hm : Match (E m0 d [] 0) Sy d') (hmid : MidOk 1008 40 slots Sy = true) (hmem : Sy.mem = [])
    (hk : Keeps Sy (.rax :: .r9 :: csR) = true) : Kp a s1 heights m0 c d' ∧ d'.dmem = d.dmem := by
  have hd : d'.dmem = d.dmem := hm.dmem_eq hwf hmem
  have hb := (blockB h H.bd hwf hm hmid (by rw [WrOk, hmem]; rfl)).1
  refine ⟨⟨hb, ?_, ?_, ?_, ?_, (keeps_reg hm hk (by simp)).trans H.r13,
    (keeps_reg hm hk (by simp)).trans H.rbx, (keeps_reg hm hk (by simp)).trans H.rbp,
    (keeps_reg hm hk (by simp)).trans H.r15, (keeps_reg hm hk (by simp)).trans H.r9⟩, hd⟩ <;>
    rw [hd]
  exacts [H.w48, H.w56, H.cl, H.ts]

private theorem keep_b6 (h : TableSumcheckPre a s heights bus m0) {d d' : MachineData}
    {L : List (Nat × Nat)} (H : Kp a s1 heights m0 c d) (hwf : (LE m0 d L).WF)
    (hm : Match (LE m0 d L) (after b6 swapS) d') (hin : InLocs L (after b6 swapS))
    (hL : ∀ p ∈ L, 240 ≤ p.1 ∧ p.1 + p.2 ≤ 960) : Kp a s1 heights m0 c d' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, keep9, kcs⟩ := ok_b6
  have hsp : (after b6 swapS).reg .rsp = some (.reg .rsp) := by native_decide
  obtain ⟨hb, hso⟩ := Bd.loc h H.bd hwf hm hin (fun p hp ↦ (hL p hp).2) hsp
  have hLm : ∀ p ∈ L, p.1 + p.2 ≤ 1016 := fun p hp ↦ by have := hL p hp; omega
  have kw : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 240 →
      NativeRustcVm.BytesAt d.dmem (off (fb m0) o) bs →
      NativeRustcVm.BytesAt d'.dmem (off (fb m0) o) bs := fun ho hx ↦
    bytes_keep hwf hm hin hLm (by omega) (fun p hp ↦ .inl (by have := hL p hp; omega)) hx
  refine ⟨hb, kw ?_ H.w48, kw ?_ H.w56, kw ?_ H.cl,
    H.ts.frame (hm.kept hwf) (fun q hq ↦ (ctx h).stack_not_t (fr_stack h hq)) hso,
    (keeps_reg hm kcs (by simp)).trans H.r13, (keeps_reg hm kcs (by simp)).trans H.rbx,
    (keeps_reg hm kcs (by simp)).trans H.rbp, (keeps_reg hm kcs (by simp)).trans H.r15,
    (keeps_reg hm keep9 (by simp)).trans H.r9⟩
  · rw [NativeRustcVm.length_wordBytes]; native_decide
  · rw [NativeRustcVm.length_wordBytes]; native_decide
  · rw [NativeRustcVm.length_ewBytes]; native_decide

end

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s s1 : TState} {heights : Array Nat} {bus : BusResultW}
  {m0 : MachineData} {c : EW}

private theorem dec_eval {env : Env} {n : Nat} (hn : 0 < n)
    (hr : env.regs .rax = BitVec.ofNat 64 n) : decRax.eval env = BitVec.ofNat 64 (n - 1) := by
  change BinOp.apply .sub .W64 (env.regs .rax) 1#64 = _
  rw [hr, show n = n - 1 + 1 by omega, BitVec.ofNat_add]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show n - 1 + 1 - 1 = n - 1 by omega]
  exact BitVec.add_sub_cancel _ _

/-- Repeated pair swaps, stopping at the machine counter's zero test. -/
theorem swaps (hp : Placed code k) (h : TableSumcheckPre a s heights bus m0) {L : List EW}
    (hL : L.length ≤ 30) {j : Nat} (hj : j < L.length / 2) {d : MachineData}
    (H : Kp a s1 heights m0 c d) (hc : Ch m0 L j d) (hr : LR m0 L.length j d)
    (cont : ∀ d', Kp a s1 heights m0 c d' → Ch m0 L (L.length / 2) d' →
      Eventually (step1 Host.exe) (Goal a s heights bus m0) ⟨d', Host.addrOf (k + b7Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s heights bus m0) ⟨d, Host.addrOf (k + b6Offset)⟩ := by
  let n := L.length
  let j' := n - 1 - j
  have hj' : j' < n := by omega
  have hne : j < j' := by omega
  let parts := swL n j
  let env := LE m0 d parts
  have ap : ∀ p ∈ parts, 240 ≤ p.1 ∧ p.1 + p.2 ≤ 960 := by
    intro p hp
    simp only [parts, swL, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> omega
  have hwf : env.WF := loc_wf h H.bd.fr.kept (fun p hp ↦ by have := ap p hp; omega)
    (List.pairwise_pair.mpr (Or.inl (by change 240 + 24 * j + 24 ≤ 240 + 24 * j'; omega)))
  have hm : Match env swapS d := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial ⟨?_, ?_, trivial⟩
    · change reg d .rcx = off (fb m0) (240 + 24 * j) + BitVec.ofNat 64 16
      rw [hr.rcx, off_add]
      congr 1; omega
    · change reg d .rdx = off (fb m0) (240 + 24 * j') + BitVec.ofNat 64 16
      rw [hr.rdx, off_add]
      congr 1; omega
  refine exec_then (infix_of b6_in_code (by simp [b6]) hp) exit_b6 hwf nofun hm fun st hm' hpc ↦ ?_
  obtain ⟨writes, w00, w08, w016, w10, w18, w116, rcx, rdx, rax, _, _⟩ := ok_b6
  have hin : InLocs parts (after b6 swapS) := by
    intro w hw
    obtain ⟨hr | hr, hw'⟩ := writes w hw
    · rw [hr]; exact ⟨_, rfl, hw'⟩
    · rw [hr]; exact ⟨_, rfl, hw'⟩
  have H' := keep_b6 h H hwf hm' hin ap
  have loadL := ew_ld (m0 := m0) (L := parts) (r := 0) (o := 0) rfl (by
    rw [Nat.add_zero]; exact hc j (by omega))
  have loadR := ew_ld (m0 := m0) (L := parts) (r := 1) (o := 0) rfl (by
    rw [Nat.add_zero]; exact hc j' hj')
  have hc' : Ch m0 L (j + 1) st.data := by
    intro i hi
    rw [rv_succ L (by omega)]
    split
    · rename_i he; subst i
      simpa only [Nat.add_zero] using ew_written hm' (r := 0) (o := 0) rfl (Nat.le_refl _)
        w00 w08 w016 loadR.1 loadR.2.1 loadR.2.2
    · rename_i hjne
      split
      · rename_i he; subst i
        simpa only [Nat.add_zero] using ew_written hm' (r := 1) (o := 0) rfl (Nat.le_refl _)
          w10 w18 w116 loadL.1 loadL.2.1 loadL.2.2
      · refine bytes_keep hwf hm' hin (fun p hp ↦ by have := ap p hp; omega) ?_ ?_ (hc i hi)
        · rw [NativeRustcVm.length_ewBytes]; omega
        · intro p hp
          rw [NativeRustcVm.length_ewBytes]
          simp only [parts, swL, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> omega
  have hd : decRax.eval env = BitVec.ofNat 64 (n / 2 - (j + 1)) := by
    rw [dec_eval (by omega) hr.rax]
    congr 1
  have htest : (SBool.not (.cmp .eq .W64 decRax (.lit 0))).eval env =
      !decide (n / 2 - (j + 1) = 0) := by
    change (!CmpOp.apply .eq .W64 (decRax.eval env) 0#64) = _
    rw [hd, eq_apply (by omega) (by omega)]
  simp only [PcOk, htest] at hpc
  by_cases hdone : n / 2 - (j + 1) = 0
  · simp only [hdone, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    refine at_pc (hpc.trans (addr_eq (by rw [Nat.add_assoc, b6_next]))) (cont _ H' ?_)
    rwa [show L.length / 2 = j + 1 by omega]
  · simp only [hdone, decide_false, Bool.not_false, ↓reduceIte] at hpc
    have hr' : LR m0 n (j + 1) st.data := by
      refine ⟨(hm'.regs _ _ rcx).trans ?_, (hm'.regs _ _ rdx).trans ?_, (hm'.regs _ _ rax).trans hd⟩
      · change BinOp.apply .add .W64 24#64 (reg d .rcx) = _
        rw [hr.rcx, add_apply, BitVec.add_comm, off_add]
        congr 1
      · change BinOp.apply .add .W64 18446744073709551592#64 (reg d .rdx) = _
        have hprev : 256 + 24 * (n - 1 - j) = (256 + 24 * (n - 1 - (j + 1))) + 24 := by omega
        rw [hr.rdx, hprev, ← off_add, add_apply]
        bv_omega
    exact at_pc (hpc.trans (lbl_4 hp)) (swaps hp h hL (by omega) H' hc' hr' cont)
termination_by L.length / 2 - j

end

end NativeRustcVmX64.Tables.TableSumcheck
