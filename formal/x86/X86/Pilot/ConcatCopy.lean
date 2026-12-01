module

public import X86.Pilot.ConcatLoop

/-!
# `concat`: the copy of a nonempty slice

From the copy loop's head (`AtL`) with slice `j` nonempty: `memcpy(b + 16 pre j, ptr j, 16 len j)` (`copyPre`, its
precondition), back from it (`AtC`, `leafCopy`), then the length update (`AtT`, `fromC`).
-/

namespace X86.Pilot.Concat

open X86.Sym X86.Code.F.Concat_3cd5b863 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ConcatWalks X86.Cfg

@[expose] public section

theorem subN {a c : Nat} (ha : a < 2 ^ 64) (hc : c ≤ a) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 c) = BitVec.ofNat 64 (a - c) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, lt64 ha, lt64 (by omega), lt64 (by omega)]
  simp only [Width.bits]
  omega

theorem zone_eq (m : MachineData) : R 96 m - BitVec.ofNat 64 40 = rspOf m - BitVec.ofNat 64 136 := by
  unfold R
  rw [BitVec.sub_sub, ← BitVec.ofNat_add]

section
variable [AllocModel] [XHostV]

/-- The copy loop's environment: the stack, slice reference `j`. -/
abbrev EL (k : Nat) (m : MachineData) (j : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(R 96 m, 104), (srcOf m + BitVec.ofNat 64 (16 * j), 16)] (fun _ => 0)
    (Host.addrOf (k + 68)).toBitVec

/-- Back from `memcpy` after slice `j`. -/
structure AtC (k : Nat) (m : MachineData) (b : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 68)
  jl : j < nOf m
  rsp : rspOf st.data = R 96 m + BitVec.ofNat 64 8
  rbx : st.data.regs.get64 .rbx = b
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (pre m.dmem (srcOf m) j)
  r13 : st.data.regs.get64 .r13 = lenWord m.dmem (srcOf m) j
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (T m)
  r14 : st.data.regs.get64 .r14 = srcOf m + BitVec.ofNat 64 (16 * nOf m)
  r15 : st.data.regs.get64 .r15 = srcOf m + BitVec.ofNat 64 (16 * j)
  w16 : word st.data.dmem (R 96 m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (T m)
  w24 : word st.data.dmem (R 96 m + BitVec.ofNat 64 24) = b
  w40 : word st.data.dmem (R 96 m + BitVec.ofNat 64 40) = outOf m
  cf : CallFrame m (R 96 m) (ws m) st.data
  blk : Blk m b st.data.dmem
  cp : bytesOf st.data.dmem b (16 * pre m.dmem (srcOf m) (j + 1)) = concat m.dmem (srcOf m) (j + 1)
  fr : SameOutside m.dmem st.data.dmem (Out m b)

/-- **Back from `memcpy`** to the length update. -/
theorem fromC {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b : BitVec 64} {j : Nat}
    {st : MachineState} (hC : AtC k m b j st) : Eventually (stepX) (AtT k m b j) st := by
  have hs := hpre.stk
  have hRn := hs.frame.2
  have hRm : Mapped st.data.dmem (R 96 m) 104 := hs.frame.1.of_kept hC.cf.kept
  let E := Env.ofMachine st.data [(R 96 m, 104)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S8 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hC.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wC_ok with kc ax sp ww
  refine walk_then hp wC hwf (by walk_ret) hC.pc hm ⟨fun st1 ⟨hm1, _, hpc⟩ => .done _ ?_, trivial⟩
  dsimp only at hm1 hpc
  have hf : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
    (hm1.sameOutside_within hwf ww).mono fun q ⟨_, hp, _⟩ => absurd hp List.not_mem_nil
  have hk := hm1.kept hwf
  have hW : ∀ a, word st1.data.dmem a = word st.data.dmem a := fun a => hf.word fun _ _ h => h
  refine ⟨hpc, hC.jl, by reg_auto [], (reg_of hm1 ax).trans hC.rbx,
    (reg_all hm1 kc (q := .rbp) (by simp)).trans hC.rbp, (reg_all hm1 kc (q := .r13) (by simp)).trans hC.r13,
    (reg_all hm1 kc (q := .r12) (by simp)).trans hC.r12, (reg_all hm1 kc (q := .r14) (by simp)).trans hC.r14,
    (reg_all hm1 kc (q := .r15) (by simp)).trans hC.r15, (hW _).trans hC.w16, (hW _).trans hC.w24,
    (hW _).trans hC.w40, CallFrame.walk1 hC.cf hm1 hwf ww (r := 0) rfl rfl rfl,
    hC.blk.keep hf (fun _ _ h => h) hk, (hf.bytesOf fun _ _ h => h).trans hC.cp,
    (hC.fr.trans hf).mono fun q hq => hq.elim id False.elim⟩

end

end

end X86.Pilot.Concat
