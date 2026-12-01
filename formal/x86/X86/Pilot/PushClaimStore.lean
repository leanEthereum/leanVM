module

public import X86.Pilot.PushClaimGrown
public import X86.Code.F.Grow_one_f0b66d40
public meta import X86.Code.F.Cpu_push_claim_48e1f77e
public meta import X86.Sym

/-!
# `cpu::push_claim`: the capacity test, the store, the contract

From directive 54 the capacity test, to the store's point directly or through `grow_one` (`from54`); the store of
the claim and of the length, the pops, the return (`store`); the contract (`spec`).
-/

namespace X86.Pilot.PushClaim

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushClaimWalks
  X86.Code.F.Cpu_push_claim_48e1f77e

@[expose] public section

def growL : Label := X86.Code.F.Grow_one_f0b66d40.sym

variable [AllocModel] [XHostV]

/-- **The capacity test**: the store's point, through `grow_one` when full. -/
theorem from54 {k : Nat} (hp : Placed code k)
    (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 32) (GrowOne.Post 8 32)) {m : MachineData} (hpre : Pre m)
    {q : BitVec 64} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 54))
    (hZ : Z m q st.data) :
    Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 60) ∧ St m q st'.data) st := by
  obtain ⟨hB, hW, h0, w0, -, b0, vN, vW, vG⟩ := geo hpre
  have hBm := (frame_ok hpre).1.of_kept hZ.kept
  have hBn := (frame_ok hpre).2
  have hvM := hpre.vM.of_kept hZ.kept
  have hBn' := hBn
  unfold NoWrap at hBn'
  have bv : (B m).toNat + 72 ≤ (vOf m).toNat ∨ (vOf m).toNat + 24 ≤ (B m).toNat := by
    omega_only [vW, hB, hW, h0]
  have hrsp := hZ.rsp
  have hr14 := hZ.r14
  let E := Env.ofMachine st.data [(B m, 72), (vOf m, 24)] (fun _ => 0) (Host.addrOf (k + 60)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩, ⟨hvM, hpre.vN⟩] [bv, hBn', vN]
  have hm : Match E SG st.data := by match_with using [SG] [hrsp, hr14] []
  ok_split wG_ok with g13 gsp gk g14 gmem g113 g1di g1sp g1k g114 g1ra g1ww g1rg
  have hh := hdr_Z hpre hZ
  have hcap : E.load 1 0 8 = BitVec.ofNat 64 (capM m) := by
    rw [load_eq (r := 1) rfl hvM (by decide), BitVec.add_zero, word_congr fun i hi => hh i (by omega)]
    unfold capM capAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hw16 : word st.data.dmem (vOf m + BitVec.ofNat 64 16) = word m.dmem (vOf m + BitVec.ofNat 64 16) :=
    word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hh _ (by omega)
  have hlen : E.load 1 16 8 = BitVec.ofNat 64 (lenM m) := by
    rw [load_eq (r := 1) rfl hvM (by decide), hw16]
    unfold lenM lenAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl8 := hpre.vec.capOk
  have hle := hpre.vec.le
  have ht : (SBool.not (SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8))).eval E = !decide (lenM m = capM m) := by
    show (!(CmpOp.apply .eq .W64 (E.load 1 16 8) (E.load 1 0 8))) = _
    rw [hlen, hcap, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lenM capM at *; omega),
      Nat.mod_eq_of_lt (by unfold capM at *; omega)]
  refine walk_then hp wG hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · have hne : lenM m ≠ capM m := by
      have h := hc.1
      dsimp only at h
      rw [ht] at h
      simpa using h
    exact .done _ ⟨hpc', noGrow hpre hZ (hm'.dmem_eq hwf gmem) hm'.df ((reg_all hm' gk (by simp)).trans hZ.rbx)
      ((reg_all hm' gk (by simp)).trans hZ.r12) ((reg_all hm' gk (by simp)).trans hZ.r15)
      ((reg_of hm' g14).trans (ptr0 rfl)) ((reg_all hm' gk (by simp)).trans hZ.rbp) ((reg_of hm' g13).trans hlen)
      ((reg_of hm' gsp).trans (eval_ptr rfl 8)) hne⟩
  · have hfull : lenM m = capM m := by
      have h := hc.1
      dsimp only at h
      rw [ht] at h
      simpa using h
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (B m) 8) := by
      have h := hm'.sameOutside_range hwf g1ww (r := 0) (sz := 72) (lo := 0) (hi := 8) rfl (hBn.mono (by decide))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk1 : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have hsp1 : rspOf st'.data = B m := (reg_of hm' g1sp).trans (ptr0 rfl)
    have hdi : reg st'.data .rdi = vOf m := (reg_of hm' g1di).trans (ptr0 rfl)
    exact call_leaf hpc' hg (growPre1 hpre hZ hf hk1 hm'.df hsp1 hdi hfull) fun st2 hpc2 hsp2 hq =>
      .done _ ⟨hpc2, afterGrow hpre hZ hf hk1 hm'.df hsp1 hdi ((reg_all hm' g1k (by simp)).trans hZ.rbx)
        ((reg_all hm' g1k (by simp)).trans hZ.r12) ((reg_all hm' g1k (by simp)).trans hZ.r15)
        ((reg_of hm' g114).trans (ptr0 rfl)) ((reg_all hm' g1k (by simp)).trans hZ.rbp)
        ((reg_of hm' g113).trans hlen) hfull hsp2 hq⟩

omit [AllocModel] [XHostV] in
theorem shl5 {n : Nat} (hn : n < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mul_comm]

omit [AllocModel] [XHostV] in
/-- A four-word element. -/
theorem elem4 (d : DataMem) (p : BitVec 64) (j : Nat) :
    elem d p 4 j = [word d (p + BitVec.ofNat 64 (32 * j)), word d (p + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 8),
      word d (p + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 16),
      word d (p + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 24)] := by
  show [word d (p + BitVec.ofNat 64 (8 * (4 * j + 0))), word d (p + BitVec.ofNat 64 (8 * (4 * j + 1))),
    word d (p + BitVec.ofNat 64 (8 * (4 * j + 2))), word d (p + BitVec.ofNat 64 (8 * (4 * j + 3)))] = _
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    ← BitVec.ofNat_add, show 8 * (4 * j + 0) = 32 * j by omega, show 8 * (4 * j + 1) = 32 * j + 8 by omega,
    show 8 * (4 * j + 2) = 32 * j + 16 by omega, show 8 * (4 * j + 3) = 32 * j + 24 by omega]

/-- The slot after the elements. -/
def sl (d : DataMem) (m : MachineData) : BitVec 64 := ptrAt d (vOf m) + BitVec.ofNat 64 (32 * lenM m)

omit [XHostV] in
/-- The store's geometry as numbers. -/
theorem stNums {m : MachineData} {q : BitVec 64} {d : MachineData} (hS : St m q d) :
    capAt d.dmem (vOf m) ≠ 0 ∧ (ptrAt d.dmem (vOf m)).toNat + capAt d.dmem (vOf m) * 32 ≤ 2 ^ 64 ∧
      32 * lenM m + 32 ≤ capAt d.dmem (vOf m) * 32 ∧
      (sl d.dmem m).toNat = (ptrAt d.dmem (vOf m)).toNat + 32 * lenM m ∧
      ((ptrAt d.dmem (vOf m)).toNat + capAt d.dmem (vOf m) * 32 ≤ (W m).toNat ∨
        (W m).toNat + (stack + 288) ≤ (ptrAt d.dmem (vOf m)).toNat) ∧
      ((ptrAt d.dmem (vOf m)).toNat + capAt d.dmem (vOf m) * 32 ≤ (vOf m).toNat ∨
        (vOf m).toNat + 24 ≤ (ptrAt d.dmem (vOf m)).toNat) := by
  have hlt := hS.lt
  have hc : capAt d.dmem (vOf m) ≠ 0 := by omega
  obtain ⟨-, -, -, o4, -, o6⟩ := hS.vec.own hc
  have bW := hS.bW
  unfold NoWrap at o4
  unfold Apart at bW o6
  have hc32 : 32 * lenM m + 32 ≤ capAt d.dmem (vOf m) * 32 := by omega
  refine ⟨hc, o4, hc32, ?_, bW, o6⟩
  unfold sl
  rw [toNat_add_ofNat _ _ (by omega)]

end

end X86.Pilot.PushClaim
