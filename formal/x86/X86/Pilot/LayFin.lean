module

public import X86.Pilot.LayS133
public import X86.Pilot.AllocZeroed

/-!
# `AdditiveNttF64::layers`: the exit

From 183: no capacity (`g = 0`), the return; else the pops and the tail jump to `free(pairs)`, which returns to the
caller (`fin`).
-/

namespace X86.Pilot.Lay

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Layers_5895b2a7

@[expose] public section

theorem g_of_cap {m : MachineData} (h : capOf m = 0) : gOf m = 0 := by
  unfold capOf at h
  rcases Nat.mul_eq_zero.mp h with h | h
  · exact h
  · exact absurd h (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))

theorem pops_all (q : Reg64) (hq : calleeSaved q = true) : q ∈ pops.map Prod.fst := by
  have := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pops]

section
variable [AllocModel]

/-- A byte data memory before is no byte of a fresh block. -/
theorem fresh_out' {d0 d : DataMem} {q x : BitVec 64} {n : Nat} (hF : Fresh d0 d q n) (hm : (d0.get? x).isSome) :
    ¬InRange q n x := fun hx => by
  have h1 := hF.2.1 _ hx
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h1
  rw [h1] at hm
  exact absurd hm (by decide)

theorem fresh_none' {d0 d : DataMem} {q x : BitVec 64} {n : Nat} (hF : Fresh d0 d q n) (hx : InRange q n x) :
    d0.get? x = none := by
  have h1 := hF.2.1 _ hx
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h1

variable [XHostV]

/-- An allocator's window from RSP at the entry's: in the stack. -/
theorem win_facts {m d : MachineData} (h : Pre m) (hsp : rspOf d = rspOf m) :
    Mapped m.dmem (win d) (stack + 8) ∧ NoWrap (win d) (stack + 8) ∧ Apart (win d) (stack + 8) base size ∧
      ∀ q, InRange (win d) stack q → InRange (W m) (stack + 192) q := by
  have g := h.geo
  have gw := g.w
  have gl := g.lo
  have gt := g.top
  have ew : (win d).toNat = (rspOf m).toNat - stack := by
    unfold win
    rw [hsp, toNat_below (by omega_only [gl])]
  have h1 : (W m).toNat ≤ (win d).toNat := by omega_only [ew, gw, gl]
  have h2 : (win d).toNat + (stack + 8) ≤ (W m).toNat + (stack + 200) := by omega_only [ew, gw, gl]
  refine ⟨mapped_sub h.stk.wMap h.stk.wNw h1 h2, nwIn h.stk.wNw h2, apartIn h.stk.wG h1 h2, fun q hq => ?_⟩
  have hn1 : NoWrap (win d) stack := by unfold NoWrap; omega_only [ew, gl, gt]
  have hn2 : NoWrap (W m) (stack + 192) := by unfold NoWrap; omega_only [gw, gl, gt]
  rw [inRange_iff hn1] at hq
  rw [inRange_iff hn2]
  omega_only [hq, ew, gw, gl]

/-- **The exit.** -/
theorem fin {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) {m : MachineData}
    (h : Pre m) : FinOk k m := by
  intro pb st hA
  have hcap := cap_lt h.g32
  have hk := hA.mem.cf.kept
  let E := EF m st.data 0
  have hwf : E.WF := wf_F h hk 0
  have hm : Match E S183 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hl : ∀ o, o + 8 ≤ 168 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hwf.mapped 0 _ _ rfl) ho
  have l64 : E.load 0 64 8 = BitVec.ofNat 64 (capOf m) := (hl 64 (by decide)).trans (vec64 hA.mem.vec)
  have hsv : ∀ {S : SState} {d1 : MachineData}, Match E S d1 → popsOk S 0 pops = true →
      ∀ q, calleeSaved q = true → d1.regs.get64 q = m.regs.get64 q := fun hm1 hok =>
    exit_saved (st := ⟨_, 0⟩) hm1 (r := 0) rfl (hwf.mapped 0 _ _ rfl) hok (ws_pops hA.mem.cf.words)
      fun q hq hn => absurd (pops_all q hq) hn
  ok_split w183_ok with s0sp s0pop s0mem s0rg s1sp s1pop s1di s1mem s1rg
  walk_open hp w183 hwf hA.pc hm [l64] [hcap] as st1 hm1 hc1 hpc1
  · have hc0 : capOf m = 0 := by leaf_only hc1 [l64] [hcap]
    have hg := g_of_cap hc0
    have hd := Match.dmem_eq hm1 hwf s0mem
    refine .done _ ⟨exit_ret (r := 0) rfl (hwf.mapped 0 _ _ rfl) (by decide) (ws160 hA.mem.cf.words) hpc1,
      exit_rsp hm1 (r := 0) rfl s0sp ?_, fun k' hk' w hw => by rw [hd]; exact hA.done k' hk' w hw,
      fun q => .inl (by rw [hd]; exact (hA.mem.blk.z hg).2 q), by rw [hd]; exact hA.mem.f,
      hsv hm1 s0pop, by rw [hd]; exact hk, hm1.df.trans hA.mem.cf.df⟩
    rw [← B_add m, BitVec.add_assoc]
    rfl
  · have hc1' : capOf m ≠ 0 := by leaf_only hc1 [l64] [hcap]
    have hg : gOf m ≠ 0 := fun hg => hc1' (by unfold capOf; rw [hg])
    obtain ⟨hpb0, hF, hlv, hlo⟩ := hA.mem.blk.nz hg
    have hd := Match.dmem_eq hm1 hwf s1mem
    have hsp1 : rspOf st1.data = rspOf m := (reg_of hm1 s1sp).trans ((eval_ptr rfl 160).trans (B_add m))
    have hdi : reg st1.data .rdi = pb := (reg_of hm1 s1di).trans ((hl 72 (by decide)).trans (vec72 hA.mem.vec))
    have hk1 : Kept m.dmem st1.data.dmem := by rw [hd]; exact hk
    have hdf1 : st1.data.df = m.df := hm1.df.trans hA.mem.cf.df
    have hcs1 := hsv hm1 s1pop
    obtain ⟨wM, wN, wG, winW⟩ := win_facts h hsp1
    have hn0 : 0 < 24 * capOf m := by omega
    have hsp0 := h.stk.sp
    have hB : Base st1.data := ⟨by rw [hsp1]; omega, wM.of_kept hk1, wN, wG, hdf1.trans h.stk.df⟩
    have hP : FreePre st1.data := ⟨hB, .inr ⟨24 * capOf m, by rw [hdi, hd]; exact hlv,
      by rw [hdi, hd]; exact hF.2.2.1, by rw [hdi]; exact hF.1, by rw [hdi]; exact hF.2.2.2,
      by rw [hdi]; exact AllocZeroed.fresh_apart hF hn0 wM (by omega) wN⟩⟩
    have e1 : st1 = ⟨st1.data, Labels.label "free"⟩ := by rw [← hpc1]
    rw [e1]
    refine Eventually.bind (hfree st1.data hP) fun st2 ⟨hpc2, hsp2, hq⟩ => .done _ ⟨?_, by rw [hsp2, hsp1], ?_⟩
    · rw [hpc2]
      show Int64.ofBitVec (word st1.data.dmem (rspOf st1.data)) = Int64.ofBitVec (word m.dmem (rspOf m))
      rw [hsp1, hd]
      exact congrArg _ ((congrArg (word st.data.dmem) (B_add m)).symm.trans (ws160 hA.mem.cf.words))
    obtain ⟨-, hlvo, hoth, hfr2, hso⟩ := hq.2 (24 * capOf m) (by rw [hdi, hd]; exact hlv) (by rw [hdi]; exact hpb0)
    rw [hdi] at hlvo hoth hfr2 hso
    have f1 : SameOutside m.dmem st1.data.dmem (fun q => InRuns m q ∨ Fr m q) := by rw [hd]; exact hA.mem.f
    refine ⟨fun k' hk' w hw => (hfr2.word fun i hi hx => ?_).trans (by rw [hd]; exact hA.done k' hk' w hw),
      fun q => ?_, (f1.trans hfr2).mono fun q hq => ?_,
      fun r hr => (hso.1 r hr).trans (hcs1 r hr), fun q hq => hso.2.1 q (fresh_out' hF hq) (hk1 q hq),
      hso.2.2.trans hdf1⟩
    · have r := h.runs k' hk'
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hx with hx | hx | hx
      · exact fresh_out' hF (r.map _ (by omega)) hx
      · exact not_inRange_of_apart r.g r.nw base_nw (by omega) hx
      · exact not_inRange_of_apart (r.w.mono (Nat.le_refl _) (by omega)) r.nw (h.stk.wNw.mono (by omega))
          (by omega) (winW _ hx)
    · by_cases hq : q = pb
      · exact .inr (hq ▸ hlvo)
      · exact .inl ((hoth q hq).trans (by rw [hd]; exact hlo q hq))
    · rcases hq with hq | hq | hq | hq
      · exact hq
      · exact .inr (.inr (.inr (fresh_none' hF hq)))
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl (winW _ hq)))

end

end

end X86.Pilot.Lay
