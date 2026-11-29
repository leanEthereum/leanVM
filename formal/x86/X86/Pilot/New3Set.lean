module

public import X86.Pilot.New3Kit
public import X86.Pilot.Memset

/-!
# `BitFold::new`: a chunk's table zeroed

The chunk head: the chunk's weights `weights + 128 t` in RBX, `memset(table, 0, 4096)`, then on to the inner loop's
head with entry 0 zero.
-/

namespace X86.Pilot.New3

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.New3Model X86.Pilot.New3Walks
open X86.Code.F.New_3

@[expose] public section

/-- A 64-bit left shift of a number that does not overflow. -/
theorem shlN {a k : Nat} (hs : shiftCount .W64 (BitVec.ofNat 64 k) = k) (h : a * 2 ^ k < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 k) = BitVec.ofNat 64 (a * 2 ^ k) := by
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have ha : a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a (Nat.two_pow_pos k)) h
  rw [Nat.mod_eq_of_lt ha]

/-- A byte of a zeroed range. -/
theorem get_zero {d : DataMem} {a : BitVec 64} {n : Nat} (h : bytesOf d a n = List.replicate n 0) (hm : Mapped d a n)
    {i : Nat} (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = some 0 := by
  have h1 : (bytesOf d a n)[i]'(by unfold bytesOf; simp [hi]) = 0 := by
    simp only [h, List.getElem_replicate]
  unfold bytesOf at h1
  simp only [List.getElem_map, List.getElem_range] at h1
  have hs := hm i hi
  revert h1 hs
  cases d.get? (a + BitVec.ofNat 64 i) with
  | none => intro _ hs; exact absurd hs (by decide)
  | some x => intro h1 _; simp only [Option.getD_some] at h1; rw [h1]

section
variable [AllocModel] [Host]

/-- **The chunk head**: `memset` of the table; back from it, entry 0 zero. -/
theorem setCall {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} {p : BitVec 64} {st : MachineState} (hH : Hd k m t p st) :
    Eventually (step1 Host.exe) (AtSet k m t p) st := by
  have hc := hH.core
  have hk := hc.cf.kept
  have hlt := hc.lt
  obtain ⟨hW, hB, hs0, hr8⟩ := hpre.nat
  obtain ⟨hFm, hFn, hFg⟩ := hpre.frame
  have hFn' := hFn
  unfold NoWrap at hFn'
  have w0 := hpre.stk.wNw
  unfold NoWrap at w0
  obtain ⟨hn8, hc63⟩ := hpre.c
  have hRm : Mapped st.data.dmem (B m) 40 := (hFm.mono (by decide)).of_kept hk
  let E := Env.ofMachine st.data [(B m, 40)] (fun _ => 0) (Host.addrOf (k + 54)).toBitVec
  have hwf : E.WF :=
    Env.wf_of ⟨⟨hRm, hFn.mono (show (40 : Nat) ≤ 4200 by decide)⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S46 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w46_ok with hsp1 hbx1 hdx1 hsi1 hdi1 hkp1 hww1 hr1
  refine walk_then hp w46 hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) := by
    have h := hm1.sameOutside_range hwf hww1 (r := 0) (b := B m) (sz := 40) (lo := 0) (hi := 8) rfl
      (hFn.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hZ1 : ∀ q, InRange (B m) 8 q → Z m q := fun q hq => .inl (by
    rw [inRange_iff (hFn.mono (by decide))] at hq
    rw [inRange_iff (by omega_only [w0])]
    omega_only [hq, hW, hB, hs0])
  have hc1 : Core m t p st1.data := hc.keep hpre hf1 (fun q hq => .inl (hZ1 q hq)) hm1.df hk1
  have hcs1 : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], reg st1.data q = reg st.data q := fun q hq =>
    hm1.regs q _ (keeps_reg hkp1 hq)
  have hsp1' : rspOf st1.data = B m := (hm1.regs .rsp _ hsp1).trans (ptr0 rfl)
  have hdst : reg st1.data .rdi = B m + BitVec.ofNat 64 40 := (hm1.regs .rdi _ hdi1).trans hH.rg.r12
  have hlen : Memset.len st1.data = 4096 := by
    unfold Memset.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx1]; rfl
  have hbx : reg st1.data .rbx = sOf m + BitVec.ofNat 64 (128 * t) := by
    rw [show reg st1.data .rbx = _ from hm1.regs .rbx _ hbx1]
    show BinOp.apply .add .W64 (E.load 0 32 8) (BinOp.apply .shl .W64 (reg st.data .r14) (BitVec.ofNat 64 7)) = _
    rw [load_eq (r := 0) rfl hRm (by decide), hc.w32, hH.rg.r14, shlN (by decide) (by omega_only [hlt, hc63])]
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 2
    omega
  have hBn : (B m + BitVec.ofNat 64 40).toNat = (B m).toNat + 40 := hpre.at (by decide)
  have hzone : Memset.zone st1.data = W 4232 m + BitVec.ofNat 64 stack := by
    unfold Memset.zone
    rw [hsp1']
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by omega_only [hB, hs0]), toNat_add_ofNat _ _ (by omega_only [w0]), hB, hW]
    omega_only [hs0]
  have hzN : (Memset.zone st1.data).toNat = (B m).toNat - 40 := by
    rw [hzone, toNat_add_ofNat _ _ (by omega_only [w0]), hW, hB]; omega_only [hs0]
  have hPre : Memset.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlen]; unfold Memset.dst; rw [hdst]; exact ((hFm.shift (by decide)).of_kept hk).of_kept hk1
    · rw [hlen]; unfold Memset.dst; rw [hdst]; exact hFn.shift (by decide) (by decide)
    · rw [hzone]; exact (hpre.stk.wMap.shift (by omega)).of_kept (hk.trans hk1)
    · unfold NoWrap; rw [hzN]; omega_only [hFn', hB, hs0]
    · rw [hlen]; unfold Memset.dst; rw [hdst]; unfold Apart; rw [hBn, hzN]; omega_only [hB, hs0]
    · rw [hsp1']; have := hpre.al; omega_only [this, hB, hs0]
    · exact hc1.cf.df.trans hpre.stk.df
  refine CallFrame.step (env := E) hc1.cf hpc1 hms hPre (X := fun q => InRange (Memset.dst st1.data)
    (Memset.len st1.data) q ∨ InRange (Memset.zone st1.data) 40 q) (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (fun q hq j hj hx => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · -- `memset` misses the caller's words.
    have ho : 4144 ≤ q.1 ∧ q.1 ≤ 4192 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    unfold Memset.dst at hx
    rw [hdst, hlen] at hx
    rcases hx with hx | hx
    · rw [inRange_iff (by omega_only [hBn, hFn']), hBn, hpre.at (by omega)] at hx; omega
    · rw [inRange_iff (by rw [hzN]; omega_only [hFn', hB, hs0]), hzN, hpre.at (by omega)] at hx; omega
  obtain ⟨hby, -, hf2, hsv2⟩ := hq
  have hX2 : ∀ q, (InRange (Memset.dst st1.data) (Memset.len st1.data) q ∨ InRange (Memset.zone st1.data) 40 q) →
      Z m q := fun q hq => by
    unfold Memset.dst at hq
    rw [hdst, hlen] at hq
    rcases hq with hq | hq
    · exact .inr hq
    · refine .inl ?_
      rw [inRange_iff (by rw [hzN]; omega_only [hFn', hB, hs0]), hzN] at hq
      rw [inRange_iff (by omega_only [w0])]
      omega_only [hq, hW, hB, hs0]
  have hc2 : Core m t p st2.data := hc1.keep hpre hf2 (fun q hq => .inl (hX2 q hq)) hsv2.2.2 hsv2.2.1
  have hT : Mapped st2.data.dmem (B m + BitVec.ofNat 64 40) 4096 :=
    (((hFm.shift (by decide)).of_kept hk).of_kept hk1).of_kept hsv2.2.1
  have hbyte : Memset.byte st1.data = 0 := by
    unfold Memset.byte; rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi1]
    exact (by decide : byteOf (BitVec.ofNat 64 0) 0 = 0)
  unfold Memset.dst at hby
  rw [hdst, hlen, hbyte] at hby
  have hz : ∀ o, o + 8 ≤ 4096 → word st2.data.dmem (B m + BitVec.ofNat 64 40 + BitVec.ofNat 64 o) = 0 := fun o ho =>
    word_zero (hT.shift ho) fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact get_zero hby hT (by omega)
  have hr : ∀ q, calleeSaved q = true → q ∈ [Reg64.rbp, .r12, .r13, .r14, .r15] →
      reg st2.data q = reg st.data q := fun q h1 h2 => (hcs2 q h1).trans (hcs1 q h2)
  refine ⟨hpc2, hc2, ⟨?_, ?_, ?_, ?_, ?_⟩, (hcs2 .rbx rfl).trans hbx, hsp2.trans (by rw [hsp1']), ?_, ?_⟩
  · exact (hr .r12 rfl (by simp)).trans hH.rg.r12
  · exact (hr .r13 rfl (by simp)).trans hH.rg.r13
  · exact (hr .r14 rfl (by simp)).trans hH.rg.r14
  · exact (hr .r15 rfl (by simp)).trans hH.rg.r15
  · exact (hr .rbp rfl (by simp)).trans hH.rg.rbp
  · have h := hz 0 (by decide)
    rwa [BitVec.add_zero] at h
  · have h := hz 8 (by decide)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h

/-- **Back from `memset`**: the inner loop's head at entry 1. -/
theorem setBack {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} {p : BitVec 64}
    {st : MachineState} (hA : AtSet k m t p st) : Eventually (step1 Host.exe) (In k m t p 1) st := by
  have hc := hA.core
  have hk := hc.cf.kept
  obtain ⟨hFm, hFn, hFg⟩ := hpre.frame
  have hRm : Mapped st.data.dmem (B m) 40 := (hFm.mono (by decide)).of_kept hk
  let E := Env.ofMachine st.data [(B m, 40)] (fun _ => 0) 0
  have hwf : E.WF :=
    Env.wf_of ⟨⟨hRm, hFn.mono (show (40 : Nat) ≤ 4200 by decide)⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S54 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w54_ok with hsp1 hax1 hcx1 hkp1 hmem1 hr1
  refine walk_then hp w54 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hw0 : writesWithin w54.S0 [] = true := by unfold writesWithin; rw [hmem1]; rfl
  have hf1 := hm1.sameOutside_within hwf (lim := []) hw0
  have hf1' : SameOutside st.data.dmem st1.data.dmem (fun _ => False) := hf1.mono fun q ⟨_, hq, _⟩ => by simp at hq
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st1.data q = reg st.data q := fun q hq =>
    hm1.regs q _ (keeps_reg hkp1 hq)
  refine ⟨hpc1, hc.keep hpre hf1' (fun _ h => h.elim) hm1.df hk1,
    ⟨(hr .r12 (by simp)).trans hA.rg.r12, (hr .r13 (by simp)).trans hA.rg.r13, (hr .r14 (by simp)).trans hA.rg.r14,
      (hr .r15 (by simp)).trans hA.rg.r15, (hr .rbp (by simp)).trans hA.rg.rbp⟩, (hr .rbx (by simp)).trans hA.rbx,
    (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 8), by decide, by decide, hm1.regs .rax _ hax1,
    (hm1.regs .rcx _ hcx1).trans (eval_ptr rfl 56), fun u hu l hl => ?_⟩
  obtain rfl : u = 0 := by omega
  rw [show tbl m t l 0 = 0 from sums_zero _]
  rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
  · exact (hf1'.word fun _ _ h => h).trans hA.z0
  · exact (hf1'.word fun _ _ h => h).trans hA.z8

end

end

end X86.Pilot.New3
