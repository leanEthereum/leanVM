module

public import X86.Pilot.FmAddConst

/-!
# `leaf::Formula::add`: the call to `g_pow`

`ro_off`: bytes the call only reads are apart from any range of its stack below the return address. `callG`: the call
to `g_pow` after an entry walk: back with `g_pow` of the exponent the walk left in RDI, read in the entry's tables, the
callee's 104 bytes below the frame's return slot the only bytes written.
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Code.F.Add_cbd8d89a (code)

@[expose] public section

variable [XHostV] [AllocModel]

/-- **Bytes the call only reads** are apart from a range of its stack. -/
theorem ro_off {m : MachineData} (hpre : Pre m) {a x : BitVec 64} {n k : Nat}
    (h : ∀ i < n, Ro m (a + BitVec.ofNat 64 i)) (hx : (W (nK m) m).toNat ≤ x.toNat)
    (hxk : x.toNat + k ≤ (rspOf m).toNat + 8) (hk : 0 < k) (hn : 0 < n) : Apart x k a n := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  refine apart_of_out (by unfold NoWrap; omega) hk hn fun i hi hin => ?_
  obtain ⟨-, hw, hr⟩ := h i hi
  have hW : ¬InRange (W (nK m) m) (stack + nK m) (a + BitVec.ofNat 64 i) := fun h => hw (.inr (.inr (.inr (.inr h))))
  rw [inRange_iff (by omega)] at hin hW hr
  omega

/-- The tables' words, kept by a change off the bytes the call only reads. -/
theorem tables_keep {m : MachineData} (hpre : Pre m) {d : MachineData} {X : BitVec 64 → Prop}
    (hf : SameOutside m.dmem d.dmem X) (hX : ∀ q, Ro m q → ¬X q) (e : Nat) : gpw d e = gpw m e := by
  have hlN := hpre.lNw
  have hhN := hpre.hNw
  unfold NoWrap at hlN hhN
  have hlo : ∀ i < 65536, GPow.gLo d i = GPow.gLo m i := fun i hi =>
    hf.word fun j hj => by
      rw [← add_ofNat_add]
      exact hX _ (hpre.lR _ (by omega))
  have hhi : ∀ i < 65536, GPow.gHi d i = GPow.gHi m i := fun i hi =>
    hf.word fun j hj => by
      rw [← add_ofNat_add]
      exact hX _ (hpre.hR _ (by omega))
  have he : e % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  unfold gpw gpw0
  split
  · exact hlo _ (by omega)
  · rw [hlo _ (Nat.mod_lt _ (by decide)), hhi _ (by omega)]

/-- **The call to `g_pow`** after an entry walk: back with `g_pow` of RDI's `u32`, the callee's stack the only bytes
written. -/
theorem callG {k i0 : Nat} (hg : Spec (Labels.label gpowL) GPow.Pre GPow.Post) {m : MachineData} (hpre : Pre m)
    {r : BitVec 64} {S : SState} {st : MachineState} (hm : Match (EE m r) S st.data)
    (hpc : Stop.Ok (EE m r) k st (.call gpowL i0)) {e : Sym} (hdi : S.reg .rdi = some e)
    (hsp : S.reg .rsp = some (.ptr 0 8)) (hpu : pushOk S = true) (hr : S.regions = [224, 32, 56])
    (hww : writesWithin S [(0, 8, 216)] = true) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i0) → rspOf st2.data = B m + BitVec.ofNat 64 16 →
      st2.data.regs.get64 .rax = gpw m (e.eval (EE m r)).toNat → CallFrame m (B m) (ws m) st2.data →
      SameOutside st.data.dmem st2.data.dmem (InRange (B m - BitVec.ofNat 64 96) 104) →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r) → Eventually stepX R st2) :
    Eventually stepX R st := by
  have hwf := ee_wf hpre (r := r)
  have hcf := cf_entry hpre hm hpu hr
  have hfr := fr_entry hpre hwf hm hww
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hal := hpre.al
  have hsp1 : rspOf st.data = B m + BitVec.ofNat 64 8 := (hm.regs .rsp _ hsp).trans (eval_ptr rfl 8)
  have hb8 : (B m + BitVec.ofNat 64 8).toNat = (B m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hgF : GPow.F st.data = B m - BitVec.ofNat 64 96 := by
    unfold GPow.F
    rw [hsp1]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by omega), toNat_below (by omega), hb8]
    omega
  have hgn : (B m - BitVec.ofNat 64 96).toNat = (B m).toNat - 96 := toNat_below (by omega)
  have hP : GPow.Pre st.data := by
    refine ⟨by rw [hsp1, hb8]; omega, by rw [hsp1, hb8]; omega, ?_, ?_,
      Mapped.of_kept (fun i hi => (hpre.lR i hi).1) hcf.kept, hpre.lNw,
      Mapped.of_kept (fun i hi => (hpre.hR i hi).1) hcf.kept, hpre.hNw,
      hpre.mAt.of_sameOutside hfr fun i hi h => ?_, hpre.mNw, ?_, ?_, ?_, hpre.lh⟩
    · rw [hgF]
      exact (part_ok hpre.stk.wMap hpre.stk.wNw hcf.kept (by rw [hgn]; omega) (by rw [hgn]; omega)).1
    · rw [hgF]; unfold NoWrap; omega
    · have : GPow.mBytes.length = 8 := rfl
      exact ro_frame hpre (hpre.mR i (by omega)) (by
        rw [inRange_iff (by omega)] at h ⊢; omega)
    · rw [hgF]
      have := ro_off hpre hpre.lR (x := B m - BitVec.ofNat 64 96) (k := 112) (by rw [hgn]; omega)
        (by rw [hgn]; omega) (by decide) (by decide)
      unfold Apart at this ⊢; omega
    · rw [hgF]
      have := ro_off hpre hpre.hR (x := B m - BitVec.ofNat 64 96) (k := 112) (by rw [hgn]; omega)
        (by rw [hgn]; omega) (by decide) (by decide)
      unfold Apart at this ⊢; omega
    · rw [hgF]
      have := ro_off hpre hpre.mR (x := B m - BitVec.ofNat 64 96) (k := 112) (by rw [hgn]; omega)
        (by rw [hgn]; omega) (by decide) (by decide)
      unfold Apart at this ⊢; omega
  have hX : ∀ p ∈ ws m, ∀ j < 8, ¬InRange (B m - BitVec.ofNat 64 96) 104
      (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
    intro p hp j hj h
    rw [inRange_iff (by omega), hgn] at h
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only at h; rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at h; omega)
  refine CallFrame.step (env := EE m r) hcf hpc hg hP (X := InRange (B m - BitVec.ofNat 64 96) 104)
    (fun d' hq => ⟨hgF ▸ hq.2.1, hq.2.2⟩) hX fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  obtain ⟨hax, hf2, -⟩ := hq
  rw [hgF] at hf2
  refine cont st2 hpc2 (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl) ?_ hcf2 hf2 hcs2
  rw [hax, gpowM_eq, tables_keep hpre hfr (fun q hq h => ro_frame hpre hq (by
    rw [inRange_iff (by omega)] at h ⊢; omega))]
  unfold GPow.eOf gpw
  rw [hm.regs .rdi _ hdi, Nat.mod_mod]

end

end X86.Pilot.FmAdd
