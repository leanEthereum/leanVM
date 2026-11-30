module

public import X86.Pilot.TWPFree
public meta import X86.Code.F.Table_write_pairs
public meta import X86.Sym

/-!
# `write_pairs`: a turn of the XOR loop

`w78` from the head at slot `j` (region 0 the slot, region 1 the stack): the slot's eight words XORed into the
accumulators' registers, back to the head at `j + 1`, or after the last slot the accumulators stored at 40 and
`free(slots)` (`turn`).
-/

namespace X86.Pilot.TWP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TWPWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)
open X86.Code.F.Table_write_pairs
open X86.Pilot.DispatchKit (apart_of_notIn)

@[expose] public section

theorem nxt64 (q : BitVec 64) (j : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 64) (q + BitVec.ofNat 64 (64 * j)) = q + BitVec.ofNat 64 (64 * (j + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 64 * j + 64 = 64 * (j + 1) by omega]

theorem ne_of_lt' {p : BitVec 64} {a b : Nat} (h : a < b) (h0 : 0 < a) (hp : p.toNat + b ≤ 2 ^ 64) :
    p + BitVec.ofNat 64 a ≠ p + BitVec.ofNat 64 b := fun he => by
  have e := congrArg BitVec.toNat he
  rw [toNat_add_ofNat _ _ (by omega), BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)] at e
  by_cases hb : p.toNat + b < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hb] at e
    omega
  · rw [show p.toNat + b = 2 ^ 64 by omega, Nat.mod_self] at e
    omega

theorem accR_lt {p : Reg64 × Nat} (hp : p ∈ accR) : p.2 < 8 := by
  simp only [accR, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem accR_ex {w : Nat} (hw : w < 8) : ∃ r, (r, w) ∈ accR := by
  rcases (show w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.rax, by simp [accR]⟩
  · exact ⟨.rcx, by simp [accR]⟩
  · exact ⟨.r10, by simp [accR]⟩
  · exact ⟨.rdi, by simp [accR]⟩
  · exact ⟨.r9, by simp [accR]⟩
  · exact ⟨.rsi, by simp [accR]⟩
  · exact ⟨.r8, by simp [accR]⟩
  · exact ⟨.rdx, by simp [accR]⟩

section
variable [AllocModel] [XHost]

/-- The environment of `w78`. -/
abbrev E78 (m : MachineData) (q : BitVec 64) (j : Nat) (st : MachineState) (k : Nat) : Env :=
  Env.ofMachine st.data [(q + BitVec.ofNat 64 (64 * j), 64), (B0 m, 352)] (fun _ => 0) (Host.addrOf (k + 104)).toBitVec

/-- **A turn**: back to the head at `j + 1`, or `free` and the reduction's cut. -/
theorem turn {D k j : Nat} {X : Ix} (hp : Placed code k)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) {m : MachineData} (h : Pre D X m)
    {q : BitVec 64} {st : MachineState} (hH : H78 D k X m q j st) :
    Eventually stepX (fun st' => A104 D k X m st' ∨ H78 D k X m q (j + 1) st') st := by
  have hlt := hH.lt
  obtain ⟨b0m, b0n, -, -, -⟩ := reg0 h
  have hown := hH.own
  have pnw := hown.1
  have pnw' := pnw
  unfold NoWrap at pnw'
  have hk := hH.cf.kept
  have am : Mapped st.data.dmem (q + BitVec.ofNat 64 (64 * j)) 64 := hown.2.2.1.shift (by omega)
  have an : NoWrap (q + BitVec.ofNat 64 (64 * j)) 64 := pnw.shift (by omega) (by decide)
  have hap : Apart (q + BitVec.ofNat 64 (64 * j)) 64 (B0 m) 352 :=
    apart_of_notIn (by decide) (by decide) fun p hp hk' => RustAlloc.not_fresh hown (mapped_in b0m hk')
      (hp.widen (by omega) pnw (by decide))
  have hwf : (E78 m q j st k).WF := Env.wf_of ⟨⟨am, an⟩, ⟨b0m.of_kept hk, b0n⟩, trivial⟩ (List.pairwise_pair.2 hap)
  have hm : Match (E78 m q j st k) T78 st.data := by
    have h0 : Match (E78 m q j st k) (init [64, 352] [(.rsp, .ptr 1 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlias (x := .reg .r11) (r := 0) (o := 0) (by
      show st.data.regs.get64 .r11 = _
      rw [Env.base_eq (b := q + BitVec.ofNat 64 (64 * j)) (n := 64) rfl]
      exact hH.r11.trans (by simp))
  have lw : ∀ w < 8, (E78 m q j st k).load 0 (8 * w) 8 = slotV X m j w := fun w hw => by
    rw [load_eq (r := 0) rfl am (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hH.sl j hlt w hw
  have hacc : ∀ p ∈ accR, (xS p.1 p.2).eval (E78 m q j st k) = accJ X m p.2 (j + 1) := fun p hp => by
    rw [xS_eval, lw p.2 (accR_lt hp), accJ_succ]
    exact congrArg (· ^^^ slotV X m j p.2) (hH.acc p hp)
  have hcap : (E78 m q j st k).load 1 24 8 = BitVec.ofNat 64 (nT m) :=
    (load_eq (r := 1) rfl (b0m.of_kept hk) (by decide)).trans (hH.cf.words (24, BitVec.ofNat 64 (nT m)) mem24)
  have hq32 : (E78 m q j st k).load 1 32 8 = q :=
    (load_eq (r := 1) rfl (b0m.of_kept hk) (by decide)).trans (hH.cf.words (32, q) mem32)
  -- The loop test: another slot unless `j + 1 = blocks`.
  have hend : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 64) ((E78 m q j st k).regs .r11))
      ((E78 m q j st k).regs .r12) = decide (j + 1 = nT m) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 64) (reg st.data .r11)) (reg st.data .r12) = _
    rw [hH.r11, hH.r12, nxt64]
    by_cases hj : j + 1 = nT m
    · rw [hj]
      simp only [CmpOp.apply, low_W64, beq_self_eq_true, decide_true]
    · have hne := ne_of_lt' (p := q) (a := 64 * (j + 1)) (b := 64 * nT m) (by omega) (by omega) (by omega)
      simp only [CmpOp.apply, low_W64, hj, decide_false]
      exact beq_false_of_ne hne
  ok_split w78_ok with a_x a_11 a_sp a_k a_mem b_di b_sp b_k b_sy b_ret b_ww b_rg
  refine walk_then hp w78 hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inr ?_),
    fun st1 ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · -- Another slot.
    have c1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 64) ((E78 m q j st k).regs .r11))
      ((E78 m q j st k).regs .r12))) = true := hc.1
    rw [hend] at c1
    have hj : j + 1 ≠ nT m := fun e => by simp [e] at c1
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf a_mem
    refine ⟨hpc1, (hm1.regs .rsp _ a_sp).trans (eval_ptr rfl 8), by omega, ?_,
      (keepR hm1 a_k (by simp)).trans hH.r12, fun p hp => ?_, fun b hb => hd ▸ hH.sl b hb,
      fun i hi => hd ▸ hH.rows i hi, (keepR hm1 a_k (by simp)).trans hH.rbx, (keepR hm1 a_k (by simp)).trans hH.r15,
      (keepR hm1 a_k (by simp)).trans hH.r14,
      ⟨fun w hw => hd ▸ hH.cf.words w hw, hm1.df.trans hH.cf.df, hd ▸ hk⟩, hH.q0, hd ▸ hown, hd ▸ hH.lvq,
      fun p hp => hd ▸ hH.lv p hp, hd ▸ hH.f⟩
    · rw [show reg st1.data .r11 = _ from hm1.regs .r11 _ a_11]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (reg st.data .r11) = _
      rw [hH.r11, nxt64]
    · have e := List.all_eq_true.mp (show xorsOk w78.S0 = true from a_x) p hp
      exact (hm1.regs p.1 _ (beq_iff_eq.mp e)).trans (hacc p hp)
  · -- A zero capacity: refuted.
    have c1 : CmpOp.apply .eq .W64 ((E78 m q j st k).load 1 24 8) (BitVec.ofNat 64 0) = true := hc.1
    rw [eqz, hcap, decide_eq_true_iff] at c1
    have := congrArg BitVec.toNat c1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (nums h).t128; omega)] at this
    exact absurd this (by show nT m ≠ 0; omega)
  · -- The last slot: the accumulators stored, `free`.
    have c2 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 64) ((E78 m q j st k).regs .r11))
      ((E78 m q j st k).regs .r12))) = false := hc.2.1
    rw [hend] at c2
    have hj : j + 1 = nT m := by simpa using c2
    have hww : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m + BitVec.ofNat 64 0) (104 - 0)) :=
      hm1.sameOutside_range hwf b_ww (r := 1) (sz := 352) (lo := 0) (hi := 104) rfl (b0n.mono (by decide))
        (by decide)
    rw [BitVec.add_zero, Nat.sub_zero] at hww
    have hWt := words_walk hm1 hwf (r := 1) (sz := 352) (by rw [b_rg]; rfl) rfl b_sy
    have hcf1 : CallFrame m (B0 m) (wsC m q) st1.data :=
      hH.cf.walk hm1 hwf b_ww (r := 1) (sz := 352) rfl rfl fun q hq hne => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl <;> exact absurd rfl hne
    have hA : WordsAt st1.data.dmem (B0 m) (accL X m) := fun x hx => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      have hw8 := List.mem_range.mp hw
      obtain ⟨r, hr⟩ := accR_ex hw8
      have e := wAt (o := 40 + 8 * w) (s := xS r w) hWt (List.mem_map.mpr ⟨(r, w), hr, rfl⟩)
      rw [e, hacc (r, w) hr, hj, accJ_top X (by omega)]
    exact Eventually.mono (freeStep hfree h hH hww (hm1.kept hwf) hpc1
      ((hm1.regs .rsp _ b_sp).trans (ptr0 rfl)) ((hm1.regs .rdi _ b_di).trans hq32) hA hcf1
      ((keepR hm1 b_k (by simp)).trans hH.rbx) ((keepR hm1 b_k (by simp)).trans hH.r15)
      ((keepR hm1 b_k (by simp)).trans hH.r14)) fun _ h' => .inl h'

end

end

end X86.Pilot.TWP
