module

public import X86.Pilot.FromIterGpLoop
public meta import X86.Sym

/-!
# `Vec<F128>::from_iter` over bytes by `g_pow`: a turn of the loop

`toG`: the head to `g_pow(b_i)` (`AtG`); `gPre`: its precondition; `afterG`: its contract (`AtM`, RAX `G_LOW[b_i]`);
`turnM`: element `i` written, the head with `i + 1` or `out` and the return; `turn`: the three.
-/

namespace X86.Pilot.FromIterGp

open X86.Sym X86.Code.F.From_iter_8f0289cc X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- At `g_pow(b_i)`. -/
structure AtG (k : Nat) (m : MachineData) (p : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Labels.label gpL
  ret : retOf st.data = Host.addrOf (k + 57)
  lt : i < lenOf m
  rsp : rspOf st.data = R 80 m
  rdi : (reg st.data .rdi).toNat % 2 ^ 32 = bAt m i
  rbx : reg st.data .rbx = outOf m
  rbp : reg st.data .rbp = p + BitVec.ofNat 64 (16 * i + 8)
  r12 : reg st.data .r12 = BitVec.ofNat 64 i
  r13 : reg st.data .r13 = 0
  r14 : reg st.data .r14 = srcOf m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (lenOf m)
  mem : Mem m p i st.data

/-- Back from `g_pow` (57): RAX `G_LOW[b_i]`. -/
structure AtM (k : Nat) (m : MachineData) (p : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 57)
  lt : i < lenOf m
  rsp : rspOf st.data = R 80 m + BitVec.ofNat 64 8
  rax : reg st.data .rax = GPow.gLo m (bAt m i)
  rbx : reg st.data .rbx = outOf m
  rbp : reg st.data .rbp = p + BitVec.ofNat 64 (16 * i + 8)
  r12 : reg st.data .r12 = BitVec.ofNat 64 i
  r13 : reg st.data .r13 = 0
  r14 : reg st.data .r14 = srcOf m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (lenOf m)
  mem : Mem m p i st.data

/-- The slice's bytes, the tables and the matrix as at the entry. -/
theorem Mem.keepIn {m : MachineData} (h : Pre m) {p : BitVec 64} {i : Nat} {d : MachineData} (hM : Mem m p i d)
    {a : BitVec 64} {n j : Nat} (hm : Mapped m.dmem a n) (ha : NoWrap a n) (hG : Apart a n base size)
    (hW : Apart a n (W m) (stack + 304)) (hj : j < n) : d.dmem.get? (a + BitVec.ofNat 64 j) =
      m.dmem.get? (a + BitVec.ofNat 64 j) := by
  refine hM.f _ fun hx => ?_
  rcases hx with hx | hx | hx
  · exact RustAlloc.not_fresh hM.fresh (hm _ hj) hx
  · exact not_inRange_of_apart hG ha base_nw hj hx
  · exact not_inRange_of_apart (hW.mono (Nat.le_refl _) (by omega)) ha (h.wNw.mono (by omega)) hj hx

/-- **The head to `g_pow(b_i)`**. -/
theorem toG {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {p : BitVec 64} {i : Nat}
    {st : MachineState} (hH : Head k m p i st) : Eventually (stepX) (AtG k m p i) st := by
  obtain ⟨hW, hR, hs, hE, hS⟩ := fz h
  obtain ⟨fM, fN, fG, fO, fS⟩ := h.frame
  have hM := hH.mem
  have hk := hM.cf.kept
  have hlt := hH.lt
  have sN := sNw h
  unfold NoWrap at sN
  have hsi : (srcOf m + BitVec.ofNat 64 i).toNat = (srcOf m).toNat + i := toNat_add_ofNat _ _ (by omega)
  have hsm : Mapped st.data.dmem (srcOf m + BitVec.ofNat 64 i) 1 := (h.sMap.shift (by omega)).of_kept hk
  have hsn : NoWrap (srcOf m + BitVec.ofNat 64 i) 1 := (sNw h).shift (by omega) (by decide)
  have fM1 := fM.of_kept hk
  let EL := Env.ofMachine st.data [(R 80 m, 88), (srcOf m + BitVec.ofNat 64 i, 1)] (fun _ => 0)
    (Host.addrOf (k + 57)).toBitVec
  have hwf : EL.WF := by
    have a1 := fS
    unfold Apart at a1
    refine Env.wf_of ⟨⟨fM1, fN⟩, ⟨hsm, hsn⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
    show Apart (R 80 m) 88 (srcOf m + BitVec.ofNat 64 i) 1
    unfold Apart
    rw [hsi]
    omega
  have hm : Match EL SL st.data := by
    have h0 : Match EL (init [88, 1] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show BinOp.apply .add .W64 (reg st.data .r14) (reg st.data .r12) = EL.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := srcOf m + BitVec.ofNat 64 i) (n := 1) rfl, hH.r14, hH.r12,
      show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.add_zero _).symm
  ok_split wL_ok with hcs hdi hsp hww hr
  refine walk_then hp wL hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hcs' : ∀ q, calleeSaved q = true → reg st'.data q = reg st.data q := hm'.calleeSaved hcs
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (R 80 m) 8) := by
    have h' := hm'.sameOutside_range hwf hww (r := 0) (sz := 88) (lo := 0) (hi := 8) rfl (fN.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hb : wordN st.data.dmem (srcOf m + BitVec.ofNat 64 i) 1 = wordN m.dmem (srcOf m + BitVec.ofNat 64 i) 1 :=
    wordN_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hM.keepIn h h.sMap (sNw h) h.sG h.sW (by omega)
  refine ⟨hpc'.1, hpc'.2, hlt, (hm'.regs .rsp _ hsp).trans (ptr0 rfl), ?_, (hcs' .rbx rfl).trans hH.rbx,
    (hcs' .rbp rfl).trans hH.rbp, (hcs' .r12 rfl).trans hH.r12, (hcs' .r13 rfl).trans hH.r13,
    (hcs' .r14 rfl).trans hH.r14, (hcs' .r15 rfl).trans hH.r15,
    hM.keepW h hf (fun q hq => .inr hq) hm'.df (hm'.kept hwf)⟩
  rw [show reg st'.data .rdi = _ from hm'.regs .rdi _ hdi]
  show (UnOp.apply (.zext .W8) .W32 (EL.load 1 0 1)).toNat % 2 ^ 32 = _
  rw [zext8, load_eqN (r := 1) rfl hsm (by decide), BitVec.add_zero, hb]
  unfold bAt
  omega

/-- `g_pow`'s precondition at the call. -/
theorem gPre {k : Nat} {m : MachineData} (h : Pre m) {p : BitVec 64} {i : Nat} {st : MachineState}
    (hG : AtG k m p i st) : GPow.Pre st.data := by
  obtain ⟨hW, hR, hs, hE, hS⟩ := fz h
  have hM := hG.mem
  have hk := hM.cf.kept
  have h0 := h.sp
  have hal := h.al
  have eF : (GPow.F st.data).toNat = (rspOf m).toNat - 184 := by
    unfold GPow.F
    rw [hG.rsp, toNat_below (by omega), hR]
    omega
  obtain ⟨kM, kN, -⟩ := sub h (b := GPow.F st.data) (k := 112) (by omega) (by omega)
  have lW := h.lW
  have hW' := h.hW
  have mW := h.mW
  unfold Apart at lW hW' mW
  refine ⟨by rw [hG.rsp]; omega, by rw [hG.rsp, hR]; omega, kM.of_kept hk, kN, h.lMap.of_kept hk, h.lNw,
    h.hMap.of_kept hk, h.hNw, fun j hj => ?_, h.mNw, by unfold Apart; omega, by unfold Apart; omega,
    by unfold Apart; omega, h.lh⟩
  have hj' : j < 8 := hj
  rw [hM.keepIn h (fun q hq => by have := h.mAt q hq; rw [this]; rfl) h.mNw h.mG h.mW hj']
  exact h.mAt j hj

/-- **After `g_pow`**: RAX `G_LOW[b_i]`, the loop's memory kept. -/
theorem afterG {k : Nat} {m : MachineData} (h : Pre m) {p : BitVec 64} {i : Nat} {st : MachineState}
    (hG : AtG k m p i st) {st2 : MachineState} (hpc2 : st2.pc = Host.addrOf (k + 57))
    (hsp2 : rspOf st2.data = rspOf st.data + 8#64) (hq : GPow.Post st.data st2.data) : AtM k m p i st2 := by
  obtain ⟨hW, hR, hs, hE, hS⟩ := fz h
  have hM := hG.mem
  have h0 := h.sp
  obtain ⟨hax, hf, hsv⟩ := hq
  have hreg : ∀ q, calleeSaved q = true → reg st2.data q = reg st.data q := hsv.1
  have eF : (GPow.F st.data).toNat = (rspOf m).toNat - 184 := by
    unfold GPow.F
    rw [hG.rsp, toNat_below (by omega), hR]
    omega
  have hb : bAt m i < 256 := by unfold bAt; omega
  have hlo : GPow.gLo st.data (bAt m i) = GPow.gLo m (bAt m i) := by
    unfold GPow.gLo
    have lN := h.lNw
    unfold NoWrap at lN
    exact word_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hM.keepIn h h.lMap h.lNw h.lG h.lW (by omega)
  refine ⟨hpc2, hG.lt, by rw [hsp2, hG.rsp], ?_, (hreg .rbx rfl).trans hG.rbx, (hreg .rbp rfl).trans hG.rbp,
    (hreg .r12 rfl).trans hG.r12, (hreg .r13 rfl).trans hG.r13, (hreg .r14 rfl).trans hG.r14,
    (hreg .r15 rfl).trans hG.r15, hM.keepW h hf (fun q hq => .inl ?_) hsv.2.2 hsv.2.1⟩
  · rw [show reg st2.data .rax = _ from hax]
    unfold GPow.gpowM GPow.eOf
    rw [show (st.data.regs.get64 .rdi).toNat % 2 ^ 32 = bAt m i from hG.rdi]
    simp only [show bAt m i / 65536 = 0 by omega, ↓reduceIte]
    exact hlo
  · have wN := h.wNw
    rw [inRange_iff (GPow.Pre.kNw (gPre h hG) |>.mono (by omega)), eF] at hq
    exact (inRange_iff (wN.mono (by omega))).mpr (by rw [hW]; omega)

end

end

end X86.Pilot.FromIterGp
