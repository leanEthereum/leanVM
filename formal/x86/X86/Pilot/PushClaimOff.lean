module

public import X86.Pilot.PushClaimAlloc
public meta import X86.Code.F.Cpu_push_claim
public meta import X86.Sym

/-!
# `cpu::push_claim`: the offset, the point's length

From directive 16 (`from16`, the placement at `col` a region) or 32 (`from32`, the placements' first 80 bytes): the
offset, then directive 54 with the dangling pointer (an empty point) or the call of `__rust_alloc` (`toC`), then
`allocStep`.
-/

namespace X86.Pilot.PushClaim

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushClaimWalks
  X86.Code.F.Cpu_push_claim

@[expose] public section

theorem nz_eval [Labels] {E : Env} {n : Nat} (hn : n < 2 ^ 64) (h : E.regs .rbx = BitVec.ofNat 64 n) {b : Bool}
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)).eval E = b) : decide (n = 0) = b := by
  simp only [SBool.eval, Sym.eval, andZ, h] at hc
  rw [PushClaim.eq_c _ 0 (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at hc
  exact hc

variable [AllocModel] [Host]

/-- The placement at `col`. -/
def elB (m : MachineData) : BitVec 64 := plOf m + BitVec.ofNat 64 (16 * (colOf m).toNat)

omit [Host] in
/-- **Directive 54 for an empty point**: the dangling pointer, nothing allocated. -/
theorem z_of {m d d' : MachineData} (hpre : Pre m) (hA : A m d) (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df)
    (hsp : rspOf d' = B m + BitVec.ofNat 64 8) (hbx : reg d' .rbx = reg m .r9) (h12 : reg d' .r12 = 8)
    (h15 : reg d' .r15 = 0) (h14 : reg d' .r14 = vOf m) (hbp : reg d' .rbp = offOf m) (hn : nOf m = 0) : Z m 8 d' := by
  obtain ⟨hB, hW, h0, w0, wG, b0, -, -, -⟩ := geo hpre
  have hl : ∀ a, live d'.dmem a = live m.dmem a := fun a => by
    rw [hd]
    refine MallocKit.live_eq hA.fr (fun i hi h => ?_) a
    rw [inRange_iff (by omega_only [hB, h0, w0]), toNat_add_ofNat _ _ (by omega_only [b0, hi])] at h
    omega_only [h, wG, hB, hW, h0, hi]
  refine ⟨hsp, hbx, h12, by rw [h15]; simp [capW, hn], h14, hbp, by rw [hd]; exact hA.cf.words,
    hdf.trans hA.cf.df, by rw [hd]; exact hA.cf.kept, fun _ => ⟨rfl, hl⟩, fun h => absurd hn h, ?_⟩
  rw [hd]
  exact hA.fr.mono fun a h => .inr (.inr (B_in hpre h))

/-- **The call of `__rust_alloc`** after a walk writing the return address only. -/
theorem toC {m d : MachineData} (hpre : Pre m) (hA : A m d) {R : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} {offS : Sym} {d' : MachineData}
    (hm' : Match (Env.ofMachine d ((B m, 72) :: R) (fun _ => 0) ret) S d')
    (hwf : (Env.ofMachine d ((B m, 72) :: R) (fun _ => 0) ret).WF) (hr : rOk S offS = true)
    (hoff : offS.eval (Env.ofMachine d ((B m, 72) :: R) (fun _ => 0) ret) = offOf m) (hn : nOf m ≠ 0) : C m d' := by
  have n16 := hpre.n16
  simp only [rOk, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨hbp, hdi⟩, hsi⟩, h13⟩, hsp⟩, hks⟩, -⟩, hww⟩ := hr
  have hBn := (frame_ok hpre).2
  have hsh : BinOp.apply .shl .W64 (reg d .rbx) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * nOf m) := by
    rw [hA.rbx, n_eq]
    exact PushSiteKit.shl4 (by omega_only [n16])
  have hf : SameOutside d.dmem d'.dmem (InRange (B m) 8) := by
    have h := hm'.sameOutside_range hwf hww (r := 0) (sz := 72) (lo := 0) (hi := 8) rfl (hBn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  refine ⟨(reg_of hm' hsp).trans (ptr0 rfl), (reg_of hm' hdi).trans hsh, reg_of hm' hsi,
    (reg_all hm' hks (by simp)).trans hA.rbx, (reg_all hm' hks (by simp)).trans hA.r15,
    (reg_all hm' hks (by simp)).trans hA.r14, (reg_of hm' hbp).trans hoff, (reg_of hm' h13).trans hsh,
    hA.cf.walk (st := ⟨d', 0⟩) hm' hwf hww (r := 0) rfl rfl fun q hq hne => ?_, (hA.fr.trans hf).mono fun a h =>
      h.elim id fun h => h.mono (by decide), hn⟩
  simp only [List.mem_singleton] at hq
  subst hq
  exact absurd rfl hne

omit [Host] in
/-- A word of the placements is the entry's. -/
theorem pl_word {m d : MachineData} (hpre : Pre m) (hA : A m d) {o : Nat} (ho : o + 8 ≤ 16 * plenOf m) :
    word d.dmem (plOf m + BitVec.ofNat 64 o) = word m.dmem (plOf m + BitVec.ofNat 64 o) := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -⟩ := geo hpre
  have plN := hpre.plN
  have plW := hpre.plW
  unfold NoWrap at plN
  unfold Apart at plW
  refine hA.fr.word fun i hi h => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega_only [hB, h0, w0]),
    toNat_add_ofNat _ _ (by omega_only [plN, ho, hi])] at h
  omega_only [h, plW, hB, hW, h0, ho, hi]

/-- **From directive 16**: `placements[col].offset`, then directive 54. -/
theorem from16 {k : Nat} (hp : Placed code k) (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData} (hpre : Pre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 16)) (hA : A m st.data) (hs : slotOf (colOf m) = none)
    (hcx : reg st.data .rcx = colOf m) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 54) ∧ ∃ q, Z m q st'.data) st := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -⟩ := geo hpre
  have hlt := hpre.inb hs
  unfold plenOf at hlt
  have plN := hpre.plN
  have plW := hpre.plW
  unfold NoWrap plenOf at plN
  unfold Apart plenOf at plW
  have helB : (elB m).toNat = (plOf m).toNat + 16 * (colOf m).toNat := toNat_add_ofNat _ _ (by omega)
  have hpl : plenOf m = (reg m .rdx).toNat := rfl
  obtain ⟨eM, eN⟩ := part_ok hpre.plM hpre.plN hA.cf.kept (b := elB m) (n := 16) (by omega) (by omega)
  have hBm := (frame_ok hpre).1.of_kept hA.cf.kept
  have hBn := (frame_ok hpre).2
  have hBn' := hBn
  have eN' := eN
  unfold NoWrap at hBn' eN'
  have be : (B m).toNat + 72 ≤ (elB m).toNat ∨ (elB m).toNat + 16 ≤ (B m).toNat := by
    omega_only [helB, plW, hB, hW, h0, hlt]
  have hrsp := hA.rsp
  have hal : (BinOp.apply .add .W64 (reg st.data .rsi) (BinOp.apply .shl .W64 (reg st.data .rcx)
      (BitVec.ofNat 64 4))) = elB m := by
    have h4 := PushSiteKit.shl4 (colOf m).isLt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h4
    rw [hA.rsi, hcx, h4]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  let E := Env.ofMachine st.data [(B m, 72), (elB m, 16)] (fun _ => 0) (Host.addrOf (k + 42)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩, ⟨eM, eN⟩] [be, hBn', eN']
  have hm : Match E SD st.data := by
    match_with using [SD] [hrsp] []
    rw [Env.base_eq (show E.regions[1]? = some (elB m, 16) from rfl), BitVec.ofInt_ofNat, BitVec.add_zero]
    exact hal
  ok_split wD_ok with z0 r1 rg
  have hoff : E.load 1 8 8 = offOf m := by
    rw [load_eq (r := 1) rfl eM (by decide)]
    unfold elB
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, pl_word hpre hA (by unfold plenOf; omega)]
    simp only [offOf, hs]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hnl : nOf m < 2 ^ 64 := (reg m .r9).isLt
  have hn' : E.regs .rbx = BitVec.ofNat 64 (nOf m) := hA.rbx.trans (n_eq m)
  refine walk_then hp wD hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => ?_,
    fun st' ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
  · have hn0 : nOf m = 0 := of_decide_eq_true (nz_eval hnl hn' hc'.1)
    simp only [zOk, Bool.and_eq_true, beq_iff_eq] at z0
    obtain ⟨⟨⟨⟨⟨hbp, h12⟩, h15⟩, hsp⟩, hks⟩, hmem⟩ := z0
    exact .done _ ⟨hpc', 8, z_of hpre hA (hm'.dmem_eq hwf hmem) hm'.df ((reg_of hm' hsp).trans (eval_ptr rfl 8))
      ((reg_all hm' hks (by simp)).trans hA.rbx) (reg_of hm' h12) (reg_of hm' h15)
      ((reg_all hm' hks (by simp)).trans hA.r14) ((reg_of hm' hbp).trans hoff) hn0⟩
  · have hn0 : nOf m ≠ 0 := of_decide_eq_false (nz_eval hnl hn' hc'.1)
    exact allocStep hp hra hmc hpre hpc' (toC hpre hA hm' hwf r1 hoff hn0)

/-- **From directive 32**: `placements[4].offset + (slot << n)`, then directive 54. -/
theorem from32 {k : Nat} (hp : Placed code k) (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData} (hpre : Pre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 32)) (hA : A m st.data) {s : BitVec 64}
    (hs : slotOf (colOf m) = some s) (hax : reg st.data .rax = s) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 54) ∧ ∃ q, Z m q st'.data) st := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -⟩ := geo hpre
  have hlt := hpre.inq (by rw [hs]; exact Option.some_ne_none _)
  have hpl : plenOf m = (reg m .rdx).toNat := rfl
  have plN := hpre.plN
  have plW := hpre.plW
  unfold NoWrap at plN
  unfold Apart at plW
  obtain ⟨pM, pN⟩ := part_ok hpre.plM hpre.plN hA.cf.kept (b := plOf m) (n := 80) (by omega) (by omega)
  have hBm := (frame_ok hpre).1.of_kept hA.cf.kept
  have hBn := (frame_ok hpre).2
  have hBn' := hBn
  have pN' := pN
  unfold NoWrap at hBn' pN'
  have bp : (B m).toNat + 72 ≤ (plOf m).toNat ∨ (plOf m).toNat + 80 ≤ (B m).toNat := by
    omega_only [plW, hB, hW, h0, hlt, hpl]
  have hrsp := hA.rsp
  have hrsi := hA.rsi
  let E := Env.ofMachine st.data [(B m, 72), (plOf m, 80)] (fun _ => 0) (Host.addrOf (k + 42)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩, ⟨pM, pN⟩] [bp, hBn', pN']
  have hm : Match E SK st.data := by match_with using [SK] [hrsp, hrsi] []
  ok_split wK_ok with z0 r1 rg
  have hoff : kOffS.eval E = offOf m := by
    show BinOp.apply .add .W64 (E.load 1 72 8) (BinOp.apply .shl .W64 (reg st.data .rax) (reg st.data .rbx)) = _
    rw [load_eq (r := 1) rfl pM (by decide), pl_word hpre hA (by omega), hax, hA.rbx]
    simp only [offOf, hs]
  have hnl : nOf m < 2 ^ 64 := (reg m .r9).isLt
  have hn' : E.regs .rbx = BitVec.ofNat 64 (nOf m) := hA.rbx.trans (n_eq m)
  refine walk_then hp wK hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => ?_,
    fun st' ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
  · have hn0 : nOf m = 0 := of_decide_eq_true (nz_eval hnl hn' hc'.1)
    simp only [zOk, Bool.and_eq_true, beq_iff_eq] at z0
    obtain ⟨⟨⟨⟨⟨hbp, h12⟩, h15⟩, hsp⟩, hks⟩, hmem⟩ := z0
    exact .done _ ⟨hpc', 8, z_of hpre hA (hm'.dmem_eq hwf hmem) hm'.df ((reg_of hm' hsp).trans (eval_ptr rfl 8))
      ((reg_all hm' hks (by simp)).trans hA.rbx) (reg_of hm' h12) (reg_of hm' h15)
      ((reg_all hm' hks (by simp)).trans hA.r14) ((reg_of hm' hbp).trans hoff) hn0⟩
  · have hn0 : nOf m ≠ 0 := of_decide_eq_false (nz_eval hnl hn' hc'.1)
    exact allocStep hp hra hmc hpre hpc' (toC hpre hA hm' hwf r1 hoff hn0)

/-- **To directive 54**: the pushes, the offset, the point's copy. -/
theorem head {k : Nat} (hp : Placed code k) (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 54) ∧ ∃ q, Z m q st'.data)
      ⟨m, Host.addrOf k⟩ :=
  Eventually.bind (entry hp hpre) fun _ ⟨hA, h⟩ => h.elim
    (fun ⟨hpc, hs, hcx⟩ => from16 hp hra hmc hpre hpc hA hs hcx)
    fun ⟨hpc, _, hs, hax⟩ => from32 hp hra hmc hpre hpc hA hs hax

end

end X86.Pilot.PushClaim
