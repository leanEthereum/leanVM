module

public import X86.Pilot.PutF

/-!
# `Mem::put`: the push

`stepPush`: `w78` from `Ap 78` with room (`n < cap`) writes the cell after the `n` cells and the length, to the inner
loop's head (`H56`) or the outer loop's test (`H85`) with `n + 1` cells, the cell the model's new head.
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Code.F.Put_b99e3a94 X86.Pilot.PutWalks

@[expose] public section

variable [AllocModel] [XHostV]

theorem stepPush {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState}
    {P : BitVec 64} {cap n : Nat} {mw : MemW} {f g p nx : Nat} (hA : Ap 78 k m st P cap n mw f g p nx)
    (hlt : n < cap) : Eventually (stepX) (fun s => H56 k m s f g nx ∨ H85 k m s f) st := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hR := hA.rg
  have hM := hA.mm
  have hko : KeptOut m.dmem st.data.dmem (InMem m.dmem (MOf m)) := fun q hq hs => hR.cf.kept q hq hs
  have hFm := fr_kept hpre hko
  have mFn := (fr_map hpre).2
  have hPn := hM.pnw
  unfold NoWrap at hPn
  have eB : (P + BitVec.ofNat 64 (4 * n)).toNat = P.toNat + 4 * n := toNat_add_ofNat _ _ (by omega)
  have hBm : Mapped st.data.dmem (P + BitVec.ofNat 64 (4 * n)) 4 :=
    mapped_sub hM.pmap hM.pnw (by rw [eB]; omega) (by rw [eB]; omega)
  have hBn : NoWrap (P + BitVec.ofNat 64 (4 * n)) 4 := by unfold NoWrap; rw [eB]; omega
  have aFB : Apart (F m) 120 (P + BitVec.ofNat 64 (4 * n)) 4 :=
    LogBelow.apart_in (apart_symm (buf_fr hpre hM)) (by rw [eB]; omega) (by rw [eB]; omega)
  unfold Apart at aFB
  let E := Env.ofMachine st.data [(F m, 120), (P + BitVec.ofNat 64 (4 * n), 4)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hFm, mFn⟩, ⟨hBm, hBn⟩] [aFB]
  have hm : Match E S78 st.data := by
    match_with using [S78] [hR.rsp] []
    have hb1 : E.base 1 = P + BitVec.ofNat 64 (4 * n) := Env.base_eq rfl
    rw [hb1]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    have r1 : E.regs .rbx = P := hR.rbx
    have r2 : E.regs .rbp = BitVec.ofNat 64 n := hR.rbp
    have i0 : BitVec.ofInt 64 0 = BitVec.ofNat 64 0 := by decide
    rw [r1, r2, i0]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
    omega
  ok_split w78_ok with k0 bp0 sp0 l32 l1 ww0 rg0
  have hr12 : E.regs .r12 = BitVec.ofNat 64 nx := hA.r12
  walk_open hp w78 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  all_goals
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
        ((F m).toNat + 32 ≤ q.toNat ∧ q.toNat < (F m).toNat + 40) ∨
          InRange (P + BitVec.ofNat 64 (4 * n)) 4 q :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p', hp', b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl <;> simp only [E, Env.ofMachine_regions] at hb <;> cases hb <;>
          dsimp only at h1 h2
        · exact .inl ⟨h1, h2⟩
        · right; unfold NoWrap at hBn; rw [X86.Sym.inRange_iff hBn]; omega
    have hFq : ∀ t, t < 120 → (F m + BitVec.ofNat 64 t).toNat = (F m).toNat + t := fun t ht =>
      toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ht])
    have hfW : SameOutside st.data.dmem st1.data.dmem fun q =>
        Win m q ∨ ∃ i < cap * 4, q = P + BitVec.ofNat 64 i := hf1.mono fun q h => by
      rcases h with h | h
      · exact .inl (win_of hpre (by omega_only [h, g2, g3]) (by omega_only [h, g2, g3]))
      · obtain ⟨hk', he⟩ := inRange_eq h
        refine .inr ⟨4 * n + (q - (P + BitVec.ofNat 64 (4 * n))).toNat, by omega, ?_⟩
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, he]
    have hM1 : Mm m st1.data.dmem P cap (n + 1) mw :=
      Mm.keepWB hpre hM hfW (fun q h => h) hk1 hlt hA.nlc1
    have hu : u32 st1.data.dmem (at' P (4 * n)) = p := by
      have h := Store.match_wordN hm1 hwf (r := 1) (o := 0) (w := 4) (sz := 4) (by rw [rg0]; rfl) rfl
        (by decide) (by decide)
      rw [l1, BitVec.add_zero] at h
      unfold u32 at'
      rw [h]
      show (UnOp.apply .trunc .W32 (st.data.regs.get64 .r13)).toNat = _
      rw [Store.trunc32, show st.data.regs.get64 .r13 = _ from hA.r13, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have := hA.p32
      omega
    have hT : todoL st1.data.dmem P n = todoL st.data.dmem P n := todoL_congr fun j hj => by
      unfold u32 at'
      exact congrArg BitVec.toNat (wordN_congr fun t ht => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        refine hf1 _ fun h => ?_
        have eq1 : (P + BitVec.ofNat 64 (4 * j + t)).toNat = P.toNat + (4 * j + t) :=
          toNat_add_ofNat _ _ (by omega)
        rcases h with h | h
        · have := buf_fr hpre hM
          unfold Apart at this
          rw [eq1] at h
          have := hM.le
          omega
        · unfold NoWrap at hBn
          rw [X86.Sym.inRange_iff hBn, eq1, eB] at h
          omega)
    have htd : todoL st1.data.dmem P (n + 1) = p :: todoL st.data.dmem P n := by
      rw [todoL_succ, hu, hT]
    have hwk : ∀ t, (t + 8 ≤ 32 ∨ 40 ≤ t) → t + 8 ≤ 120 →
        word st1.data.dmem (F m + BitVec.ofNat 64 t) = word st.data.dmem (F m + BitVec.ofNat 64 t) :=
      fun t ht ht' => hf1.word fun i hi h => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
        rcases h with h | h
        · rw [hFq (t + i) (by omega)] at h; omega
        · unfold NoWrap at hBn
          rw [X86.Sym.inRange_iff hBn, hFq (t + i) (by omega), eB] at h
          rw [eB] at aFB
          omega
    have hbp1 : st1.data.regs.get64 .rbp = BitVec.ofNat 64 (n + 1) := by
      rw [reg_of hm1 bp0]
      have r2 : E.regs .rbp = BitVec.ofNat 64 n := hR.rbp
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, r2]
      apply BitVec.eq_of_toNat_eq
      have := hM.cB
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      omega
    have hrg1 : Rg m st1 P cap (n + 1) :=
      ⟨by rw [show rspOf st1.data = F m + BitVec.ofNat 64 8 by reg_fast [] []],
      (show st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 by reg_fast [] []).trans hR.r15,
      (show st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 by reg_fast [] []).trans hR.r14,
      (show st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx by reg_fast [] []).trans hR.rbx, hbp1,
      by rw [hwk 40 (.inr (by decide)) (by decide)]; exact hR.vhi,
      by rw [hwk 16 (.inl (by decide)) (by decide)]; exact hR.capw,
      by rw [hwk 24 (.inl (by decide)) (by decide)]; exact hR.ptrw,
      ⟨hR.cf.words.keep hf1 fun p' hp' j hj h => by
          have hp1 : 64 ≤ p'.1 ∧ p'.1 ≤ 112 := by
            simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp'
            rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
          rcases h with h | h
          · rw [hFq _ (by omega)] at h; omega
          · unfold NoWrap at hBn
            rw [X86.Sym.inRange_iff hBn, hFq _ (by omega), eB] at h
            rw [eB] at aFB
            omega,
        hm1.df.trans hR.cf.df, fun q hq hs => hk1 q (hR.cf.kept q hq hs)⟩⟩
    have h12 : reg st1.data .r12 = BitVec.ofNat 64 nx :=
      (show st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 by reg_fast [] []).trans hA.r12
    have h1 := hc1.1
    simp only [SBool.eval, Sym.eval, hr12, CmpOp.apply] at h1
  · have hnx : nx ≠ noEdge := fun hn => by
      rw [hn] at h1
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h1
      exact h1 (by decide)
    exact .done _ (.inl ⟨hpc1, P, cap, n + 1, mw, hrg1, hM1, h12, hA.nx32, hnx, by rw [htd]; exact hA.R⟩)
  · have hnx : nx = noEdge := by
      simp only [Bool.not_eq_false', beq_iff_eq] at h1
      have := congrArg BitVec.toNat h1
      simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      have := hA.nx32
      unfold noEdge; omega
    have hW := hA.R
    unfold walkE at hW
    simp only [hnx, ↓reduceIte, contW] at hW
    exact .done _ (.inr ⟨hpc1, P, cap, n + 1, mw, hrg1, hM1, by rw [htd]; exact hW⟩)

end

end X86.Pilot.Put
