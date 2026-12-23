module

public import NativeRustcVmX64.Layout.PlacementsOf.Base
public import Bridge.Elf.X64.Spec.Mem
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmX64.Code.Vm.PlacementsOf.Names

/-!
# `placements_of` on x86-64: the entry and the first loop (`b0` to `b8`)

The prologue `b0` keeps the result's address in the frame, `b0` and `b1` zero `block_cols` and
`block_sizes` (`memset`), `b2` starts the loop at column `0` (`entry`). At the head `.L2` (`I1 m0 c c`) the stacked columns below `c` and their
log-sizes are in `block_cols`, `block_sizes`; a turn (`turn1`) tests the column's slot byte
(`b5`), its virtual-column byte (`b6`), room (`b7`) and appends it (`b8`); `.L1` (`b4`) moves on to the
next column or out of the loop at `.L4` (`l1`, `loop1`).
-/

namespace NativeRustcVmX64.Layout.PlacementsOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.PlacementsOf NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript NativeRustcVmX64.Layout.BuildFrame
open NativeVm.Model NativeRustcVm.Layout LeanVM LeanVM.Protocol.Verifier NativeVm.Math.Layout
open NativeRustcVm (WordAt WordsAt wordOf)

@[expose] public section

section
variable [Labels]

/-- **The first loop**: the stacked columns below `c` gathered, RCX `a`. -/
structure I1 (m0 : MachineData) (c a : Nat) (d : MachineData) : Prop where
  b : B m0 8 d
  le : c ≤ 210
  ac : a ≤ c
  rcx : (reg d .rcx).toNat = a
  rax : (reg d .rax).toNat = 1680 - 8 * a
  r14 : (reg d .r14).toNat = (below c).length
  rbp : reg d .rbp = rodataAddr .keccakSlot
  r13 : reg d .r13 = rodataAddr .keccakVirtual
  r12 : reg d .r12 = kk m0
  r15 : reg d .r15 = pp m0
  out : WordAt d.dmem (off (fb m0) 16) (UInt64.ofBitVec (oo m0))
  cols : ∀ q (h : q < (below c).length),
    WordAt d.dmem (off (fb m0) (896 + 8 * q)) ((below c)[q]).toUInt64
  sizes : ∀ q (h : q < (below c).length),
    WordAt d.dmem (off (fb m0) (32 + 8 * q)) (κ m0 (below c)[q]).toUInt64

end

end

public section

theorem toUInt64_toNat' {x : UInt64} : x.toNat.toUInt64 = x := by
  apply UInt64.toNat.inj; simp

section
variable [Labels] {m0 : MachineData}

theorem I1.of {c a : Nat} {d d' : MachineData} (h : I1 m0 c a d) (hb : B m0 8 d')
    (hd : d'.dmem = d.dmem) (he : ∀ r ∈ (Reg64.rcx :: .rax :: cs), reg d' r = reg d r) : I1 m0 c a d' where
  b := hb
  le := h.le
  ac := h.ac
  rcx := by rw [he .rcx (by simp)]; exact h.rcx
  rax := by rw [he .rax (by simp)]; exact h.rax
  r14 := by rw [he .r14 (by simp [cs])]; exact h.r14
  rbp := (he .rbp (by simp [cs])).trans h.rbp
  r13 := (he .r13 (by simp [cs])).trans h.r13
  r12 := (he .r12 (by simp [cs])).trans h.r12
  r15 := (he .r15 (by simp [cs])).trans h.r15
  out := by rw [hd]; exact h.out
  cols := by rw [hd]; exact h.cols
  sizes := by rw [hd]; exact h.sizes

/-- A column not stacked leaves the stacked columns. -/
theorem I1.skip {c : Nat} {d : MachineData} (h : I1 m0 c c d) (hc : c < 210)
    (hn : isBlockF c = false) : I1 m0 (c + 1) c d := by
  have e : below (c + 1) = below c := by rw [below_succ, hn]; simp
  exact ⟨h.b, by omega, by omega, h.rcx, h.rax, e ▸ h.r14, h.rbp, h.r13, h.r12, h.r15, h.out,
    e ▸ h.cols, e ▸ h.sizes⟩

/-- **`memset` on a part of the frame**: its precondition. -/
theorem memset_pre (hF : Facts m0) {d : MachineData} (hb : B m0 0 d) {o n : Nat}
    (hrdi : reg d .rdi = off (fb m0) o) (hrdx : (reg d .rdx).toNat = n) (h8 : 8 ≤ o)
    (hon : o + n ≤ 4304) : MemsetPre d := by
  have hsp := hb.rsp0
  have hp := hF.part (o := o) (l := n) hb (by omega)
  unfold MemsetPre
  rw [hrdi, hrdx]
  refine ⟨hb.stackOk hF.stack (by native_decide), hp.1, hp.2, ?_⟩
  show (off (fb m0) o).toNat + n ≤ (rspOf d).toNat ∨ (rspOf d).toNat + 8 ≤ (off (fb m0) o).toNat
  rw [hsp, hF.off_toNat (by omega), hF.fb_toNat]
  omega

/-- **`memset` on a part of the frame**: the body after it. -/
theorem memset_post (hF : Facts m0) {d d' : MachineData} (hb : B m0 0 d) {o n : Nat}
    (hrdi : reg d .rdi = off (fb m0) o) (hrdx : (reg d .rdx).toNat = n)
    (hon : o + n ≤ 4304) (hpost : MemsetPost d d') (hrsp : rspOf d' = rspOf d + 8#64) :
    B m0 8 d' := by
  obtain ⟨-, -, hso, hsv⟩ := hpost
  rw [show reg d .rdi = off (fb m0) o from hrdi, show (reg d .rdx).toNat = n from hrdx] at hso
  have hnot : ∀ j, 4304 ≤ j → j < 4360 → ¬ NativeRustcVm.InRange (off (fb m0) o) n
      (off (fb m0) j) := fun j h1 h2 h ↦ by
    rw [inRange_off_iff (by omega) (by omega)] at h; omega
  exact hb.call hsv hrsp hso
    (fun q h ↦ Or.inr (inRange_frame_stack hF.rsp.2 hF.rsp.1 (by native_decide)
      (inRange_mono (hF.part_low (by omega) h) (by omega))))
    (fun p hp i hi ↦ hnot _ (by have := slots_ge p hp; omega) (by have := slots_le p hp; omega))
    (fun j hj ↦ hnot _ (by omega) (by omega))

end

variable [Host] {k : Nat} {m0 : MachineData}

/-- **The entry**: the prologue, `block_cols` and `block_sizes` zeroed, the loop's head. -/
theorem entry (hp : Placed code k) (hms : Spec (label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hF : Facts m0) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b5Offset) ∧ I1 m0 0 0 s.data)
      ⟨m0, Labels.label NativeRustcVmX64.Vm.PlacementsOf.entryLabel⟩ := by
  rw [show Labels.label NativeRustcVmX64.Vm.PlacementsOf.entryLabel = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b0Offset) from hp.label NativeRustcVmX64.Vm.PlacementsOf.entry_at]
  have hslot := hF.got.1 "memset" (by simp)
  have hwf0 : (frameEnv m0 m0 4352 [(gotAddr "memset", 8)] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b0Offset + b0.length)).toBitVec).WF :=
    frame_wf ⟨frame_mapped hF.stack (by native_decide), frame_noWrap hF.stack (by native_decide)⟩
      (by intro x hx; simp only [List.mem_singleton] at hx; subst x
          exact ⟨hF.got.mapped (by simp), hslot.2.1⟩)
      (List.pairwise_pair.mpr (apart_frame hslot.2.2.1 hF.stack.1 (by native_decide)).symm)
  have hm0 : Match (frameEnv m0 m0 4352 [(gotAddr "memset", 8)] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b0Offset + b0.length)).toBitVec)
      entryS m0 := by
    apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial
        ⟨by simp [Sym.eval, Env.base, gotAddr], trivial⟩
    · intro i hi
      simpa [Sym.eval, Env.base, frameEnv] using hF.got.byte (by simp : "memset" ∈ ["memset"]) hi
  refine exec_then (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b0 hwf0 (fun _ _ ↦ rfl)
    hm0 fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hpro, h7, h6, h2, h12, h15, h14⟩ := ok_b0
  have hb1 : B m0 0 st1.data := Bd.entry_frame hF.stack (by native_decide) hwf0 hm1 hpro slots_le slots_cs
    b0_mem
  have hout1 : WordAt st1.data.dmem (off (fb m0) 16) (UInt64.ofBitVec (oo m0)) := by
    have h := wordAt_write hm1 (r := 0) (o := 16) rfl (by native_decide) b0_out
    exact h
  have hrdi1 : reg st1.data .rdi = off (fb m0) 896 := (hm1.regs .rdi _ h7).trans (eval_ptr0 896)
  have hrdx1 : (reg st1.data .rdx).toNat = 864 := by
    show (st1.data.regs.get64 .rdx).toNat = _; rw [hm1.regs .rdx _ h2]; rfl
  refine call_then hpc1 hms (memset_pre hF hb1 hrdi1 hrdx1 (by omega) (by omega))
    fun st2 hpc2 hrsp2 hpost2 ↦ ?_
  have hb2 := memset_post hF hb1 hrdi1 hrdx1 (by omega) hpost2 hrsp2
  have hsv2 := hpost2.2.2.2
  have hout2 : WordAt st2.data.dmem (off (fb m0) 16) (UInt64.ofBitVec (oo m0)) := by
    have hso := hpost2.2.2.1
    rw [hrdi1, hrdx1] at hso
    exact word_keep hout1 hso fun i hi ↦ notin_off (by omega) (by omega) (by omega)
  -- `b1`: `block_sizes` zeroed
  obtain ⟨hok1, h17, h16, h12', hw1, hK1⟩ := ok_b1
  have hwf1 := fr_wf0 (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b1Offset + b1.length)).toBitVec)
    hb2 hF.stack (by native_decide)
  have hmCached : Match (frameEnv m0 st2.data 4352 [] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b1Offset + b1.length)).toBitVec)
      cachedS st2.data :=
    match_ofMachine ⟨rfl, trivial⟩
      ⟨hb2.fr.rsp_eval, (hsv2.1 .rbx rfl).trans (hm1.regs .rbx _ b0_target), trivial⟩
      trivial trivial trivial
  refine exec_at (b1_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b1 hwf1
    (fun _ _ ↦ rfl) (hpc2.trans rfl) hmCached fun st3 hm3 hpc3 ↦ ?_
  have hb3 := hb2.of_block0 hF.stack (by native_decide) hm3 hok1 slots_le
  have hout3 : WordAt st3.data.dmem (off (fb m0) 16) (UInt64.ofBitVec (oo m0)) :=
    word_keep hout2 (sameOutside_low hwf1 hm3 (r := 0) rfl (by native_decide) hw1) fun i hi ↦
      notin_base (by omega) (by omega)
  have hrdi3 : reg st3.data .rdi = off (fb m0) 32 := (hm3.regs .rdi _ h17).trans (eval_ptr0 32)
  have hrdx3 : (reg st3.data .rdx).toNat = 864 := by
    show (st3.data.regs.get64 .rdx).toNat = _; rw [hm3.regs .rdx _ h12']; rfl
  refine call_then hpc3 hms (memset_pre hF hb3 hrdi3 hrdx3 (by omega) (by omega))
    fun st4 hpc4 hrsp4 hpost4 ↦ ?_
  have hb4 := memset_post hF hb3 hrdi3 hrdx3 (by omega) hpost4 hrsp4
  have hsv4 := hpost4.2.2.2
  have hout4 : WordAt st4.data.dmem (off (fb m0) 16) (UInt64.ofBitVec (oo m0)) := by
    have hso := hpost4.2.2.1
    rw [hrdi3, hrdx3] at hso
    exact word_keep hout3 hso fun i hi ↦ notin_off (by omega) (by omega) (by omega)
  -- `b2`: the loop's registers
  obtain ⟨hok2, hmem2, hcx, hax, hbp, h13', hK2⟩ := ok_b2
  refine step0 hF (b2_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b2 nofun (hpc4.trans rfl)
    hb4 hok2 hmem2 fun st5 hm5 hpc5 hb5 hd5 ↦ .done _ ⟨hpc5.trans (hp.label NativeRustcVmX64.Vm.PlacementsOf.label_1_at), ?_⟩
  -- the callee-saved registers through the calls
  have hr : ∀ r, calleeSaved r = true → (after b1 cachedS).reg r = some (.reg r) →
      reg st4.data r = reg st1.data r := fun r hc h ↦
    (hsv4.1 r hc).trans ((hm3.regs r _ h).trans (hsv2.1 r hc))
  refine ⟨hb5, by omega, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hd5 ▸ hout4,
    fun q hq ↦ absurd hq (by simp [below]), fun q hq ↦ absurd hq (by simp [below])⟩
  · show (st5.data.regs.get64 .rcx).toNat = _; rw [hm5.regs .rcx _ hcx]; rfl
  · show (st5.data.regs.get64 .rax).toNat = _; rw [hm5.regs .rax _ hax]; rfl
  · rw [kreg hm5 hK2 (by simp), hr .r14 rfl (keeps_reg_some hK1 (by simp)),
      show reg st1.data .r14 = _ from hm1.regs .r14 _ h14]
    rfl
  · exact hm5.regs .rbp _ hbp
  · exact hm5.regs .r13 _ h13'
  · rw [kreg hm5 hK2 (by simp), hr .r12 rfl (keeps_reg_some hK1 (by simp))]
    exact hm1.regs .r12 _ h12
  · rw [kreg hm5 hK2 (by simp), hr .r15 rfl (keeps_reg_some hK1 (by simp))]
    exact hm1.regs .r15 _ h15

end

end NativeRustcVmX64.Layout.PlacementsOf
