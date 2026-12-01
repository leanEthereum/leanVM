module

public import X86.Pilot.BSNzKit
public import X86.Cfg.Tac2Kit

/-!
# `deferred::bytecode_sums`: a call to `free` of a block allocated since the entry

`free_step`: from a walk's call leaf with RSP at the frame's 8, `free(p)` of a block `NBlk m p n`, the continuation
gets the frame (`CallFrame` relative to the entry: the block was not data memory there), the callee-saved registers,
the bytes outside the block, the registry and `free`'s stack as they were, the registry's other entries, and the
bytes outside the block still data memory. `base_at`: the allocator's stack from the frame's 8.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

variable [XHostV] [AllocModel]

/-- The allocator's stack from the frame's 8. -/
theorem base_at {D : Nat} {m d : MachineData} (hpre : Pre D m) (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = B m + BitVec.ofNat 64 8) (hdf : d.df = m.df) : Base d := by
  obtain ⟨hwn, hm, hn, hg⟩ := win_ok hpre hk hsp
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have hk0 : stack + 232 ≤ Kw D + 224 := by unfold Kw; omega
  exact ⟨by rw [hsp, fa0 hpre (by decide)]; omega_only [h0, hk0], hm, hn, hg, hdf.trans hpre.df⟩

/-- **`free(p)`** of a block allocated since the entry. -/
theorem free_step {k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {D : Nat}
    {m : MachineData} (hpre : Pre D m) (hfr : Spec (Labels.label "free") FreePre FreePost)
    (hcf : CallFrame m (B m) (ws m) st.data) (hpc : Stop.Ok env k st (.call "free" i))
    (hsp : rspOf st.data = B m + BitVec.ofNat 64 8) {p : BitVec 64} {n : Nat} (hdi : reg st.data .rdi = p)
    (hb : NBlk m p n st.data.dmem) (hn : 0 < n)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B m + BitVec.ofNat 64 16 →
      CallFrame m (B m) (ws m) st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      SameOutside st.data.dmem st'.data.dmem
        (fun q => InRange p n q ∨ InRange base size q ∨ InRange (win st.data) stack q) →
      (∀ q, q ≠ p → live st'.data.dmem q = live st.data.dmem q) →
      (∀ q, ¬InRange p n q → (st.data.dmem.get? q).isSome → (st'.data.dmem.get? q).isSome) →
      Eventually stepX R st') : Eventually stepX R st := by
  have hk := hcf.kept
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hk0 : stack + 232 ≤ Kw D + 224 := by unfold Kw; omega
  obtain ⟨hwn, hwm, hwnw, hwg⟩ := win_ok hpre hk hsp
  have hlv : live st.data.dmem (reg st.data .rdi) = some n := by rw [hdi]; exact hb.lv
  have hnz : reg st.data .rdi ≠ 0 := by rw [hdi]; exact hb.ne
  have hap := hb.apW hpre hn
  have hpn := hb.fresh.1
  unfold Apart at hap hBg
  unfold NoWrap at hpn
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have hP : FreePre st.data := ⟨base_at hpre hk hsp hcf.df, .inr ⟨n, by
    rw [hdi]
    exact ⟨hb.lv, hb.fresh.2.2.1, hb.fresh.1, hb.fresh.2.2.2, by
      unfold Apart; rw [hwn]; omega_only [hap, hW, h0, hk0]⟩⟩⟩
  refine X86.Cfg.CallFrame.free hcf hpc hfr hP (X := fun q => InRange p n q ∨ InRange base size q ∨
      InRange (win st.data) stack q) (Rf := InRange p n)
    (fun d' hq => by have e := hq.2 n hlv hnz; rw [hdi] at e; exact ⟨e.2.2.2.1, e.2.2.2.2⟩) ?_
    fun st2 hpc2 hsp2 hq hcfo hcs2 => ?_
  · intro w hw j hj hx
    have ho : 184 ≤ w.1 ∧ w.1 ≤ 232 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have ha := fa hpre (o := w.1) (j := j) (by omega_only [ho, hj])
    rcases hx with hx | hx | hx
    · rw [inRange_iff (by omega_only [hpn]), ha] at hx
      omega_only [hx, hap, hW, h0, hk0, ho, hj]
    · rw [inRange_iff b0, ha] at hx
      omega_only [hx, hBg, hB, h0, hk0, ho, hj]
    · rw [inRange_iff (by omega_only [hwn, h0, h1, hk0]), hwn, ha] at hx
      omega_only [hx, h0, hk0, ho, hj]
  have e := hq.2 n hlv hnz
  rw [hdi] at e
  obtain ⟨-, -, hlvo, hfr2, hso⟩ := e
  have hkm2 : Kept m.dmem st2.data.dmem := fun q hq => hcfo.kept q (RustAlloc.not_fresh hb.fresh hq) hq
  exact cont st2 hpc2 (rsp_back hsp hsp2) (CallFrame.rebase hcfo rfl hkm2) hcs2 hfr2 hlvo hso.2.1

/-- A word outside the block `free` released, the registry and `free`'s stack (below the frame's 8) kept. -/
theorem free_keepW {D : Nat} {m d1 : MachineData} (hpre : Pre D m) (hsp : rspOf d1 = B m + BitVec.ofNat 64 8)
    {d d' : DataMem} {p : BitVec 64} {n : Nat} (hpn : NoWrap p n)
    (hf : SameOutside d d' (fun q => InRange p n q ∨ InRange base size q ∨ InRange (win d1) stack q))
    {a : BitVec 64} (ha : a.toNat + 8 ≤ 2 ^ 64) (h1 : a.toNat + 8 ≤ p.toNat ∨ p.toNat + n ≤ a.toNat)
    (h2 : a.toNat + 8 ≤ base.toNat ∨ base.toNat + size ≤ a.toNat)
    (h3 : a.toNat + 8 ≤ (rspOf m).toNat - 224 - stack ∨ (rspOf m).toNat - 224 ≤ a.toNat) : word d' a = word d a := by
  obtain ⟨hB, hW, h0, h1'⟩ := geo hpre
  have hk0 : stack + 232 ≤ Kw D + 224 := by unfold Kw; omega
  have hs : (rspOf d1).toNat = (rspOf m).toNat - 224 := by rw [hsp, fa0 hpre (by decide)]; omega_only [h0, hk0]
  have hwn : (win d1).toNat = (rspOf m).toNat - 224 - stack := by
    unfold win; rw [toNat_below (by omega_only [hs, h0, hk0]), hs]
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0 hpn
  refine keepW hf ha fun q hq => ?_
  rcases hq with hq | hq | hq
  · rw [inRange_iff hpn] at hq; omega_only [hq, h1]
  · rw [inRange_iff b0] at hq; omega_only [hq, h2]
  · rw [inRange_iff (by omega_only [hwn, h0, h1', hk0]), hwn] at hq; omega_only [hq, h3, h0, hk0]

end

end X86.Pilot.BS
