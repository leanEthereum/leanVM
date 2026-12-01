module

public import X86.Pilot.AddScalarsTurn
public import X86.Pilot.WdcRgKit

/-!
# `ProverState::add_scalars` keeping the registry's invariant: the kit and the entry

`AddScalar.regInv`: `add_scalar` keeps `Alloc.RegInv` (its stream's block resized, `Reg0Alloc.regInv_resized`).
`rgKeep`: a walk writing only the stack keeps it. `PostRg`: `Post` with `RegInv` kept. `entryRg`: `entry` with it.
-/

namespace X86.Pilot.AddScalar

open X86 X86.Alloc X86.AllocModel X86.Pilot.PushKit

@[expose] public section

variable [AllocModel] [XHostV]

/-- **`add_scalar` keeps `RegInv`**: the stream's block resized, nonempty after the push. -/
theorem regInv {m m' : MachineData} (hpre : Pre m) (hq : Post m m') (hr : RegInv m.dmem) : RegInv m'.dmem := by
  obtain ⟨-, -, hV, hel, hR, -, hS⟩ := hq
  have hlen : 0 < lenAt m'.dmem (vOf m) := by
    have := congrArg List.length hel
    rw [AddScalars.elems_len, List.length_append, List.length_singleton] at this
    omega
  have hc : capAt m'.dmem (vOf m) ≠ 0 := by have := hV.le; omega
  obtain ⟨-, hl, hM, -, -, -⟩ := hV.own hc
  refine Reg0Alloc.regInv_resized hr hR hM hl (Nat.mul_ne_zero hc (by decide)) (fun h0 => ?_) hS.2.1
  have hc0 : capM m ≠ 0 := fun h => h0 (by unfold blkM blkAt; unfold capM at h; simp only [h, ↓reduceIte])
  have h1 := (hpre.vec.own hc0).2.1
  unfold blkM blkAt
  unfold capM at hc0
  simp only [hc0, ↓reduceIte]
  exact h1

end

end X86.Pilot.AddScalar

namespace X86.Pilot.AddScalars

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
  X86.Pilot.AddScalarsWalks X86.Code.F.Add_scalars_7c6020c4

@[expose] public section

section
variable [AllocModel]

/-- `Post`, and `RegInv` kept. -/
def PostRg (m m' : MachineData) : Prop := Post m m' ∧ (RegInv m.dmem → RegInv m'.dmem)

end

section
variable [AllocModel] [XHostV]

/-- `Ret` with `PostRg`. -/
def RetRg (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostRg m st.data

/-- **A walk writing only the stack below the entry keeps `RegInv`.** -/
theorem rgKeep {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hr : RegInv d) {a : BitVec 64}
    {len : Nat} (ha1 : (W 416 m).toNat ≤ a.toNat) (ha2 : a.toNat + len ≤ (rspOf m).toNat)
    (hf : SameOutside d d' (InRange a len)) (hk : Kept d d') : RegInv d' := by
  have g := geo hpre
  obtain ⟨hW, h0, w0, wG, b0, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := g
  have hRn : a.toNat + len ≤ 2 ^ 64 := by omega
  have slotOut : ∀ q : BitVec 64, (a.toNat + len ≤ q.toNat ∨ q.toNat < a.toNat) →
      ¬InRange a len q := fun q hq hin => by rw [inRange_iff hRn] at hin; omega
  refine Reg0Alloc.regInv_same hr (fun q => ?_) hk
  rw [live_congr fun j hj => hf _ (slotOut _ (by rw [add_nat (by omega)]; omega))]

/-- **The entry** (`entry`) with `RegInv`. -/
theorem entryRg {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hr : RegInv m.dmem) :
    Eventually (stepX) (fun st => (Ret m st ∨ Head k m 0 st) ∧ RegInv st.data.dmem) ⟨m, Host.addrOf k⟩ := by
  have g := geo hpre
  obtain ⟨hW, h0, wn, wG, b0, s0, sW, sG, x0, xS, xW, xG, r0, rS, rW, rG, hv, hB⟩ := g
  obtain ⟨hBm, hBn⟩ := bMap hpre (tr_zero hpre)
  have hrsp : rspOf m = B m + BitVec.ofNat 64 24 := (below_add _ _).symm
  let E := Env.ofMachine m [(B m, 32)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ?_ ?_
    · exact ⟨⟨hBm, hBn⟩, trivial⟩
    · exact .cons (fun _ h => by cases h) .nil
  have hm : Match E S0 m := by match_auto using [S0] [hrsp]
  ok_split w0_ok with hk0 hsp0 hmem0 hk1 hbx1 h141 hsp1 hw0 hw8 hw16 hww1 hrg1
  have hwd : ∀ o, o + 8 ≤ 32 → word m.dmem (B m + BitVec.ofNat 64 o) = (Sym.load 0 o 8).eval E :=
    fun o ho => (load_eq (r := 0) rfl hBm ho).symm
  walk_leaves hp w0 hwf rfl hm []
  · -- no scalars
    have hn : nOf m = 0 := by
      have := (zero_of hc.1).mp rfl
      show (reg m .rdx).toNat = 0
      rw [show reg m .rdx = E.regs .rdx from rfl, this]
      rfl
    have hf : SameOutside m.dmem st'.data.dmem (InRange (B m) 0) :=
      (hm'.sameOutside_within hwf (lim := []) w0_ww).mono fun q ⟨_, h, _⟩ => by cases h
    have htr := trKeep hpre (tr_zero hpre) (a := B m) (len := 0) (by omega_only [hB, hW, h0]) (by omega_only [hB, h0])
      hf (hm'.kept hwf)
    have hr' := rgKeep hpre hr (a := B m) (len := 0) (by omega_only [hB, hW, h0]) (by omega_only [hB, h0])
      hf (hm'.kept hwf)
    rw [← hn] at htr
    refine .done _ ⟨.inl ⟨exit_ret (r := 0) rfl hBm (o := 24) (by decide) (by rw [← hrsp]) hpc',
      exit_rsp hm' rfl hsp0 ?_,
      post_of htr (fun r hr => ?_) hm'.df⟩, hr'⟩
    · rw [hrsp, BitVec.add_assoc]; rfl
    · have := calleeSaved_mem hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact reg_all hm' hk0 (by simp)
  · -- to the head
    have hf : SameOutside m.dmem st'.data.dmem (InRange (B m) 24) := by
      have h := hm'.sameOutside_range hwf hww1 (r := 0) (sz := 32) (lo := 0) (hi := 24) rfl (hBn.mono (by decide))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have htr := trKeep hpre (tr_zero hpre) (a := B m) (len := 24) (by omega_only [hB, hW, h0])
      (by omega_only [hB, h0]) hf (hm'.kept hwf)
    have hr' := rgKeep hpre hr (a := B m) (len := 24) (by omega_only [hB, hW, h0])
      (by omega_only [hB, h0]) hf (hm'.kept hwf)
    have hW8 : ∀ o, o + 8 ≤ 32 → word st'.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w0.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 32) (by rw [hrg1]; rfl) rfl ho
    refine .done _ ⟨.inr ⟨hpc', ?_, ?_, ?_, ?_, reg_all hm' hk1 (by simp), reg_all hm' hk1 (by simp),
      reg_all hm' hk1 (by simp), (reg_of hm' hsp1).trans (ptr0 rfl), fun p hp => ?_, hm'.df, htr⟩, hr'⟩
    · have h' : E.regs .rdx ≠ 0 := fun h => absurd ((zero_of hc.1).mpr h) (by simp)
      show 0 < (reg m .rdx).toNat
      rw [show reg m .rdx = E.regs .rdx from rfl]
      exact Nat.pos_of_ne_zero fun h => h' (BitVec.eq_of_toNat_eq h)
    · show st'.data.regs.get64 .rsi = _
      rw [reg_all hm' hk1 (q := .rsi) (by simp)]
      show reg m .rsi = reg m .rsi + BitVec.ofNat 64 (16 * 0)
      simp
    · exact (reg_of hm' h141).trans rfl
    · show st'.data.regs.get64 .rbx = _
      rw [reg_of hm' hbx1]
      show BinOp.apply .add .W64 (reg m .rsi) (BinOp.apply .shl .W64 (reg m .rdx) (BitVec.ofNat 64 4)) = _
      have hs : BinOp.apply .shl .W64 (reg m .rdx) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * nOf m) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
          BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
        unfold nOf
        rw [Nat.mul_comm]
      rw [hs]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact (hW8 0 (by decide)).trans (by rw [hw0]; rfl)
      · exact (hW8 8 (by decide)).trans (by rw [hw8]; rfl)
      · exact (hW8 16 (by decide)).trans (by rw [hw16]; rfl)
      · refine (hf.word fun j hj h => ?_).trans ?_
        · rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (hBn.mono (by decide)),
            add_nat (by omega_only [hB, h0, hW, wn, hj])] at h
          omega_only [h]
        · rw [hrsp]

end

end

end X86.Pilot.AddScalars
