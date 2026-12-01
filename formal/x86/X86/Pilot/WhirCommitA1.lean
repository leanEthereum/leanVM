module

public import X86.Pilot.WhirCommitCuts
public import X86.Pilot.Memcpy

/-!
# `stable_pcs::whir::commit_words`: the hasher's copy

`Fx.call`: `Fx` through a callee whose writes lie in `Xf`, off the stored arguments, keeping the entry's live blocks.
`toH50`: the `memcpy` of the state at `G + 336` into the hasher at `G + 864` (200 bytes), from both its call sites
(the entry walk when `zb = 0`, the keccak loop's last turn), to `H50`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Keccak

@[expose] public section

variable [XHostV] [AllocModel]

omit [XHostV] in
/-- **`Fx` through a callee**: its writes in `Xf`, off the stored arguments; the entry's live blocks kept. -/
theorem Fx.call {SX : Nat} {m d d' : MachineData} (hI : Fx SX m d) (hcf : CallFrame m (G m) (ws m) d')
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ q, X q → Xf SX m q)
    (he : ∀ p ∈ etbl m, ∀ j < 8, ¬X (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j))
    (hlv : ∀ q, (m.dmem.get? q).isSome → live d'.dmem q = live d.dmem q)
    (hrg : RegInv d.dmem → RegInv d'.dmem) : Fx SX m d' :=
  ⟨hcf, hI.ew.keep hf he, (hI.fr.trans hf).mono fun q h => h.elim id (hX q),
    fun q hq => (hlv q hq).trans (hI.lv q hq), fun r => hrg (hI.rg r)⟩

/-- **The hasher's copy**: `memcpy(G + 864, G + 336, 200)` from RSP `G - 8`, to `H50`. -/
theorem toH50 {SX k : Nat} (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData}
    (hpre : Pre SX m) (hSX : 296 ≤ SX) {env : Env} {st : MachineState} (hfx : Fx SX m st.data)
    (hpc : Stop.Ok env k st (.call "memcpy" 50)) (hdi : st.data.regs.get64 .rdi = G m + BitVec.ofNat 64 864)
    (hsi : st.data.regs.get64 .rsi = G m + BitVec.ofNat 64 336) (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 200)
    (hsp : rspOf st.data = B0 m + BitVec.ofNat 64 8)
    (hr13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (argsOf m).zb)
    (hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (8 * (argsOf m).rw))
    (hr15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (8 * (argsOf m).lw)) (hrbp : st.data.regs.get64 .rbp = reg m .r8)
    (hrbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 864)
    (hr12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 336) (hst : StAt m st.data.dmem 336 (argsOf m).hst) :
    Eventually (stepX) (H50 SX k m) st := by
  have g := geo hpre (by omega)
  have hk := hfx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have eG : ∀ o, G m + BitVec.ofNat 64 o = B0 m + BitVec.ofNat 64 (o + 16) := G_off m
  have eZ : Memcpy.zone st.data = B0 m - BitVec.ofNat 64 32 := by
    unfold Memcpy.zone
    rw [hsp]
    bv_omega
  have hzn : (B0 m - BitVec.ofNat 64 32).toNat = (B0 m).toNat - 32 := toNat_below (by omega_only [g.hB, g.sp, hSX])
  obtain ⟨zM, zN⟩ := part_ok hpre.wMap hpre.wNw hk (b := B0 m - BitVec.ofNat 64 32) (n := 48)
    (by omega_only [hzn, g.hB, g.hW, g.sp, hSX]) (by omega_only [hzn, g.hB, g.hW, g.sp, hSX])
  have hdst : Memcpy.dst st.data = B0 m + BitVec.ofNat 64 880 := by
    unfold Memcpy.dst; rw [reg, hdi, eG]
  have hsrc : Memcpy.src st.data = B0 m + BitVec.ofNat 64 352 := by
    unfold Memcpy.src; rw [reg, hsi, eG]
  have hlen : Memcpy.len st.data = 200 := by unfold Memcpy.len; rw [reg, hdx]; rfl
  obtain ⟨dM, dN⟩ := frame_part hBm hBn (Kept.refl _) (o := 880) (n := 200) (by decide) (by decide)
  obtain ⟨sM, sN⟩ := frame_part hBm hBn (Kept.refl _) (o := 352) (n := 200) (by decide) (by decide)
  have e880 := frame_nat hBn (o := 880) (by decide)
  have e352 := frame_nat hBn (o := 352) (by decide)
  have hrs : (rspOf st.data).toNat = (B0 m).toNat + 8 := by rw [hsp]; exact frame_nat hBn (by decide)
  have hz0 : (B0 m).toNat % 16 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hP : Memcpy.Pre st.data := by
    refine ⟨by rw [hdst, hlen]; exact dM, by rw [hdst, hlen]; exact dN, by rw [hsrc, hlen]; exact sM,
      by rw [hsrc, hlen]; exact sN, ?_, by rw [eZ]; exact zM, by rw [eZ]; exact zN, ?_, ?_,
      by omega_only [hrs, hz0], hfx.cf.df.trans hpre.df⟩
    · rw [hdst, hsrc, hlen]; unfold Apart; omega_only [e880, e352]
    · rw [hdst, hlen, eZ]; unfold Apart; omega_only [e880, hzn, g.hB, g.sp, hSX]
    · rw [hsrc, hlen, eZ]; unfold Apart; omega_only [e352, hzn, g.hB, g.sp, hSX]
  let X : BitVec 64 → Prop := fun q => InRange (B0 m + BitVec.ofNat 64 880) 200 q ∨
    InRange (B0 m - BitVec.ofNat 64 32) 40 q
  have hXn : ∀ q, X q → (B0 m).toNat - 32 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + 1080 ∧
      ¬((B0 m).toNat + 8 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + 880) := fun q h => by
    rcases h with h | h
    · rw [inRange_iff (by omega_only [e880, hBn']), e880] at h; omega_only [h]
    · rw [inRange_iff (by omega_only [hzn, g.hB, g.sp, hSX, g.w0, g.hW]), hzn] at h
      omega_only [h, g.hB, g.sp, hSX]
  have hXf : ∀ q, X q → Xf SX m q := fun q h => by
    have := hXn q h
    exact .inl ((inW hpre (by omega)).mpr (by omega_only [this, g.hB, g.hW, g.sp, hSX]))
  refine CallFrame.step hfx.cf hpc hmc hP (X := X) (fun d' hq => ⟨hq.2.2.1.mono fun q h => by
      rw [hdst, hlen, eZ] at h; exact h, hq.2.2.2⟩)
    (fun p hp j hj hx => ?_) fun st' hpc' hsp' hq hcf' hcs => .done _ ?_
  · have := hXn _ hx
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    have e : ∀ o, o < 1136 → (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (B0 m).toNat + 16 + o + j :=
      fun o ho => by
        rw [eG, ← add_ofNat_add, frame_nat hBn (by omega_only [ho, hj])]; omega_only []
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [e _ (by dsimp only; omega)] at this; omega_only [this, hj])
  obtain ⟨hcp, -, hf0, hsv⟩ := hq
  have hf' : SameOutside st.data.dmem st'.data.dmem X := hf0.mono fun q h => by rw [hdst, hlen, eZ] at h; exact h
  have hsame : ∀ q, live st'.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf' fun i hi hx => by
    have := hXn _ hx
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [g.b0, hi])
    rw [e] at this
    omega_only [this, hi, g.hB, g.hW, g.sp, g.w0, g.wG, hSX]
  have hfx' : Fx SX m st'.data := hfx.call hcf' hf' hXf (fun p hp j hj hx => by
    have := hXn _ hx
    simp only [etbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    have e : ∀ o, o < 1136 → (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (B0 m).toNat + 16 + o + j :=
      fun o ho => by
        rw [eG, ← add_ofNat_add, frame_nat hBn (by omega_only [ho, hj])]; omega_only []
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> (rw [e _ (by dsimp only; omega)] at this; omega_only [this, hj]))
    (fun q _ => hsame q) fun r => Reg0Alloc.regInv_same r hsame hsv.2.1
  have hrsp : rspOf st'.data = G m := by
    rw [hsp', hsp, G_B0, BitVec.add_assoc]; rfl
  refine ⟨hpc', hfx', ⟨hrsp, by rw [hcs _ rfl]; exact hr13, by rw [hcs _ rfl]; exact hr14,
    by rw [hcs _ rfl]; exact hr15,
    by rw [hcs _ rfl]; exact hrbp⟩, by rw [hcs _ rfl]; exact hrbx, by rw [hcs _ rfl]; exact hr12, fun l hl => ?_⟩
  have hcp' : bytesOf st'.data.dmem (B0 m + BitVec.ofNat 64 880) 200 =
      bytesOf st.data.dmem (B0 m + BitVec.ofNat 64 352) 200 := by rw [← hdst, ← hsrc, ← hlen]; exact hcp
  have hw := word_of_bytesOf hcp' sM (dM.of_kept hsv.2.1) (o := 8 * l) (by omega)
  have h0 := hst l hl
  unfold fw at h0 ⊢
  rw [eG, show 336 + 8 * l + 16 = 352 + 8 * l by omega, add_ofNat_add] at h0
  rw [eG, show 864 + 8 * l + 16 = 880 + 8 * l by omega, add_ofNat_add, hw, h0]

end

end X86.Pilot.WhirCommit
