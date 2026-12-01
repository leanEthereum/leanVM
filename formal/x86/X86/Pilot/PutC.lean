module

public import X86.Pilot.PutB3

/-!
# `Mem::put`: the outer loop's pop

`stepC`: `w36` from `H36` pops the work list's last cell (the model's head) and calls `links.get(cell)`; `A44` is the
point after it returns, the result the model's `mget`.
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Code.F.Put_b99e3a94 X86.Pilot.PutWalks

@[expose] public section

variable [AllocModel]

/-- The header apart from the work list's block. -/
theorem buf_hdr {m : MachineData} (hpre : Pre m) {d : DataMem} {P : BitVec 64} {cap n : Nat} {mw : MemW}
    (hM : Mm m d P cap n mw) : Apart P (cap * 4) (MOf m) 144 :=
  frold_apart hM.pold hM.pnw (by have := hM.c1; omega) (by decide) hpre.call.hMap hpre.call.hNw
    fun q ⟨b, hb, hin⟩ hin' => by
      have h0 : b.2 ≠ 0 := by intro hz; unfold InRange at hin; omega
      obtain ⟨hk, he⟩ := inRange_eq hin
      exact not_inRange_of_apart (hpre.hdr b hb h0) (hpre.call.inv.own b hb h0).2 hpre.call.hNw hk
        (by rw [he]; exact hin')

/-- The header apart from the frame. -/
theorem fr_hdr {m : MachineData} (hpre : Pre m) : Apart (MOf m) 144 (F m) 120 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hcs : cStk = 4096 := rfl
  exact LogBelow.apart_in hpre.call.hW (by rw [g1, g2]; omega_only [g3]) (by rw [g1, g2]; omega_only [g3, g4, hcs])

/-- The header mapped at a cut. -/
theorem hdr_kept {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : KeptOut m.dmem d (InMem m.dmem (MOf m))) :
    Mapped d (MOf m) 144 := fun i hi => hk _ (fun ⟨b, hb, hin⟩ => by
  have h0 : b.2 ≠ 0 := by intro hz; unfold InRange at hin; omega
  exact not_inRange_of_apart (apart_symm (hpre.hdr b hb h0)) hpre.call.hNw (hpre.call.inv.own b hb h0).2 hi hin)
    (hpre.call.hMap i hi)

/-- The work list's bytes through writes in the window. -/
theorem buf_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {P : BitVec 64} {cap n : Nat} {mw : MemW}
    (hM : Mm m d P cap n mw) {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y) (hY : ∀ q, Y q → Win m q) :
    ∀ j < cap, u32 d' (at' P (4 * j)) = u32 d (at' P (4 * j)) := fun j hj => by
  unfold u32 at'
  rw [wordN_congr fun i hi => hf _ fun h => (win_away hpre hM (hY _ h)).2 (4 * j + i) (by omega)
    (by rw [BitVec.add_assoc, ← BitVec.ofNat_add])]

/-- The frame's first `t0` bytes as a write set. -/
theorem fr_set {m : MachineData} (hpre : Pre m) {d d' : DataMem} {t0 : Nat}
    {lim : List (Nat × Nat × Nat)} (hl : lim.all (fun q => decide (q.2.2 ≤ t0)) = true)
    (hf : SameOutside d d' fun q => ∃ p ∈ lim, (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) :
    SameOutside d d' fun q => ∃ t < t0, q = F m + BitVec.ofNat 64 t := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  refine hf.mono fun q ⟨p, hp, h1, h2⟩ => ⟨(q - F m).toNat, ?_, ?_⟩
  · have := List.all_eq_true.mp hl p hp
    simp only [decide_eq_true_eq] at this
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
    omega
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

variable [XHostV]

/-- Back from `links.get(cell)`, the work list one shorter, `c0` the popped cell. -/
structure A44 (k : Nat) (m : MachineData) (st : MachineState) (P : BitVec 64) (cap n : Nat) (mw : MemW)
    (f : Nat) : Prop where
  pc : st.pc = Host.addrOf (k + 44)
  rg : Rg m st P cap n
  mm : Mm m st.data.dmem P cap n mw
  ax : reg st.data .rax = if (mget mw.links (BitVec.ofNat 64 (u32 st.data.dmem (at' P (4 * n))))).isSome then 1
    else 0
  dx : ∀ i, mget mw.links (BitVec.ofNat 64 (u32 st.data.dmem (at' P (4 * n)))) = some i →
    reg st.data .rdx = BitVec.ofNat 64 i ∧ i < 2 ^ 32
  R : spreadE (vOf m) f (u32 st.data.dmem (at' P (4 * n)) :: todoL st.data.dmem P n) mw = R0 m

theorem stepC {k : Nat} (hp : Placed code k) (hget : Spec (Labels.label getL) WordMapGet.Pre WordMapGet.Post)
    {m : MachineData} (hpre : Pre m) {st : MachineState} {f : Nat} (hH : H36 k m st f) :
    Eventually (stepX) (fun s => ∃ P cap n mw, A44 k m s P cap n mw f) st := by
  obtain ⟨hpc, P, cap, n, mw, hR, hM, hn1, hS⟩ := hH
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hko : KeptOut m.dmem st.data.dmem (InMem m.dmem (MOf m)) := fun q hq hs => hR.cf.kept q hq hs
  have hFm := fr_kept hpre hko
  have mFn := (fr_map hpre).2
  have hle := hM.le
  have hPn := hM.pnw
  unfold NoWrap at hPn
  have eB : (P + BitVec.ofNat 64 (4 * (n - 1))).toNat = P.toNat + 4 * (n - 1) :=
    toNat_add_ofNat _ _ (by omega)
  have hBm : Mapped st.data.dmem (P + BitVec.ofNat 64 (4 * (n - 1))) 4 :=
    mapped_sub hM.pmap hM.pnw (by rw [eB]; omega) (by rw [eB]; omega)
  have hBn : NoWrap (P + BitVec.ofNat 64 (4 * (n - 1))) 4 := by unfold NoWrap; rw [eB]; omega
  have aFB : Apart (F m) 120 (P + BitVec.ofNat 64 (4 * (n - 1))) 4 :=
    LogBelow.apart_in (apart_symm (buf_fr hpre hM)) (by rw [eB]; omega) (by rw [eB]; omega)
  have aFM : Apart (F m) 120 (MOf m) 48 := apart_symm ((fr_hdr hpre).mono (by decide) (Nat.le_refl _))
  have aBM : Apart (P + BitVec.ofNat 64 (4 * (n - 1))) 4 (MOf m) 48 :=
    apart_symm (LogBelow.apart_in (apart_symm (buf_hdr hpre hM)) (by rw [eB]; omega) (by rw [eB]; omega)) |>.mono
      (Nat.le_refl _) (by decide)
  have hMm := hdr_kept hpre hko
  unfold Apart at aFB aFM aBM
  let E := Env.ofMachine st.data [(F m, 120), (P + BitVec.ofNat 64 (4 * (n - 1)), 4), (MOf m, 48)] (fun _ => 0)
    (Host.addrOf (k + 44)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hFm, mFn⟩, ⟨hBm, hBn⟩, ⟨hMm.mono (by decide), hpre.call.hNw.mono (by decide)⟩]
      [aFB, aFM, aBM]
  have hm : Match E S36 st.data := by
    match_with using [S36] [hR.rsp, hR.rbx, hR.rbp, hR.r15] []
    have hb1 : E.base 1 = P + BitVec.ofNat 64 (4 * (n - 1)) := Env.base_eq rfl
    rw [hb1]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    have r1 : E.regs .rbx = P := hR.rbx
    have r2 : E.regs .rbp = BitVec.ofNat 64 n := hR.rbp
    rw [r1, r2]
    have i4 : BitVec.ofInt 64 4 = BitVec.ofNat 64 4 := by decide
    simp only [i4]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
    omega
  ok_split w36_ok with k0 ax0 dx0 si0 di0 bp0 sp0 ra0 l32 ww0 rg0
  walk_open hp w36 hwf hpc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem fun q => ∃ t < 40, q = F m + BitVec.ofNat 64 t :=
    fr_set hpre (by decide) (frR hm1 hwf ww0 (r := 0) rfl rfl)
  have hY1 : ∀ q, (∃ t < 40, q = F m + BitVec.ofNat 64 t) → Win m q := fun q ⟨t, ht, he⟩ => by
    rw [he]; exact fr_win hpre (by omega)
  have hM1 : Mm m st1.data.dmem P cap (n - 1) mw :=
    Mm.keepWB hpre hM hf1 (fun q h => .inl (hY1 q h)) hk1 (by omega) (by have := hM.nlc; omega)
  have hbk1 := buf_keep hpre hM hf1 hY1
  have hsp1 : rspOf st1.data = F m := by reg_fast [] []
  have hcf1 : CallFrame st.data (F m) (ws m) st1.data :=
    CallFrame.walk (CallFrame.rebase hR.cf hR.cf.df (Kept.refl _)) hm1 hwf ww0 (r := 0) rfl
      (by simp [wordsAvoid, ws]) fun q hq hne => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact absurd rfl hne
  have hko1 : KeptOut m.dmem st1.data.dmem (InMem m.dmem (MOf m)) := fun q hq hs => hk1 q (hko q hq hs)
  -- the header words `get` reads
  have hMw : ∀ o, o + 8 ≤ 48 → word st1.data.dmem (MOf m + BitVec.ofNat 64 o) =
      word st.data.dmem (MOf m + BitVec.ofNat 64 o) := fun o ho => hf1.word fun i hi ⟨t, ht, he⟩ => by
    have := fr_hdr hpre
    unfold Apart at this
    have e1 : (MOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (MOf m).toNat + o + i := by
      have := hpre.call.hNw; unfold NoWrap at this
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    have e2 : (F m + BitVec.ofNat 64 t).toNat = (F m).toNat + t :=
      toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ht])
    have := congrArg BitVec.toNat he
    rw [e1, e2] at this
    omega
  have hdi : WordMapSlot.slotsOf st1.data = GPowX.mP st1.data.dmem (at' (MOf m) 24) := by
    unfold WordMapSlot.slotsOf GPowX.mP at'
    rw [reg_of hm1 di0, BitVec.add_assoc, ← BitVec.ofNat_add, hMw 32 (by decide)]
    exact load_eq (r := 2) rfl (hMm.mono (by decide)) (by decide)
  have hsi : WordMapSlot.lenOf st1.data = GPowX.mN st1.data.dmem (at' (MOf m) 24) := by
    unfold WordMapSlot.lenOf GPowX.mN at'
    rw [reg_of hm1 si0, BitVec.add_assoc, ← BitVec.ofNat_add, hMw 40 (by decide)]
    exact congrArg BitVec.toNat (load_eq (r := 2) rfl (hMm.mono (by decide)) (by decide))
  have hcs : cStk = 4096 := rfl
  have hGF : (WordMapGet.F st1.data).toNat = (rspOf m).toNat - 144 := by
    unfold WordMapGet.F; rw [hsp1, toNat_below (by omega_only [g2, g3]), g2]; omega_only [g3]
  have hlk := hM1.inv.links
  have hP : WordMapGet.Pre st1.data := by
    refine LogBelow.getPre (c := GPowX.stOf st1.data.dmem (at' (MOf m) 24)) hlk ⟨rfl, rfl, fun _ _ => rfl⟩ hdi hsi
      (fun hn => ?_) (by rw [hsp1, g2]; omega_only [g3])
      (mapped_sub (win_map hpre hko1) hpre.call.stk.wNw (by rw [hGF, g1]; omega_only [g3])
        (by rw [hGF, g1]; omega_only [g3, hcs])) (by unfold NoWrap; rw [hGF]; omega_only [g1, g3, g4])
      fun hn => by
        have hn' : GPowX.mN st1.data.dmem (at' (MOf m) 24) ≠ 0 := hn
        exact LogBelow.apart_in (blk_win hpre hM1.eff hM1.inv mem_links (by
          show 24 * GPowX.mN st1.data.dmem (at' (MOf m) 24) ≠ 0; omega)) (by rw [hGF, g1]; omega_only [g3])
          (by rw [hGF, g1]; omega_only [g3, hcs])
    obtain ⟨h2, h3⟩ := hM1.inv.half hn
    exact ⟨h2, Nat.lt_of_le_of_lt hlk.cnt h3⟩
  have hfrX : ∀ t, 8 ≤ t → t < 120 → ¬InRange (WordMapGet.F st1.data) 32 (F m + BitVec.ofNat 64 t) := by
    intro t h8 h120 h
    rw [X86.Sym.inRange_iff (by rw [hGF]; omega_only [g1, g3, g4]), hGF,
      toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, h120]), g2] at h
    omega_only [h, g3, h8]
  refine CallFrame.step hcf1 hpc1 hget hP (X := InRange (WordMapGet.F st1.data) 32)
    (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) (fun p hp j hj => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · have hp1 : 64 ≤ p.1 ∧ p.1 ≤ 112 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfrX _ (by omega) (by omega)
  have hYg : ∀ q, InRange (WordMapGet.F st1.data) 32 q → Win m q := fun q h => by
    rw [X86.Sym.inRange_iff (by rw [hGF]; omega_only [g1, g3, g4]), hGF] at h
    exact win_of hpre (by omega_only [h, g3]) (by omega_only [h, g3])
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq.2.2.2.2.1
  have hM2 : Mm m st2.data.dmem P cap (n - 1) mw := hM1.keepW hpre hq.2.2.1 hYg hk2
  have hbk2 := buf_keep hpre hM1 hq.2.2.1 hYg
  -- the key
  have hkey : WordMapSlot.keyOf st1.data = BitVec.ofNat 64 (u32 st.data.dmem (at' P (4 * (n - 1)))) := by
    unfold WordMapSlot.keyOf u32 at'
    rw [reg_of hm1 dx0]
    show E.load 1 0 4 = _
    rw [load_eqN (r := 1) rfl hBm (by decide), BitVec.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨hax, hdx⟩ := LogBelow.getPost (c := GPowX.stOf st1.data.dmem (at' (MOf m) 24)) hlk
    ⟨rfl, rfl, fun _ _ => rfl⟩ hdi hsi hkey hq
  have hdec : mw.links = mapOf st1.data.dmem (at' (MOf m) 24) := by rw [← hM1.dec]; rfl
  have hmg := mget_links hlk (BitVec.ofNat 64 (u32 st.data.dmem (at' P (4 * (n - 1)))))
  have hu2 : u32 st2.data.dmem (at' P (4 * (n - 1))) = u32 st.data.dmem (at' P (4 * (n - 1))) := by
    rw [hbk2 _ (by omega), hbk1 _ (by omega)]
  have htd : todoL st2.data.dmem P (n - 1) = todoL st.data.dmem P (n - 1) :=
    todoL_congr fun i hi => by rw [hbk2 _ (by omega), hbk1 _ (by omega)]
  have hfp := frR hm1 hwf ww0 (r := 0) rfl rfl
  have hwk : ∀ t, (8 ≤ t ∧ t + 8 ≤ 32 ∨ 40 ≤ t) → t + 8 ≤ 120 →
      word st2.data.dmem (F m + BitVec.ofNat 64 t) = word st.data.dmem (F m + BitVec.ofNat 64 t) := fun t h1 h2 => by
    rw [hq.2.2.1.word (a := F m + BitVec.ofNat 64 t) fun i hi h => hfrX (t + i) (by omega) (by omega)
      (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h)]
    exact hfp.word fun i hi ⟨p, hp, h3, h4⟩ => by
      have e1 : (F m + BitVec.ofNat 64 t + BitVec.ofNat 64 i).toNat = (F m).toNat + t + i := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, h2, hi])]
        omega
      rw [e1] at h3 h4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> dsimp only at h3 h4 <;> omega
  have hbp1 : st1.data.regs.get64 .rbp = BitVec.ofNat 64 (n - 1) := by
    rw [reg_of hm1 bp0]
    have r2 : E.regs .rbp = BitVec.ofNat 64 n := hR.rbp
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, r2]
    apply BitVec.eq_of_toNat_eq
    have := hM.cB
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
    omega
  have htn : todoL st.data.dmem P n = u32 st.data.dmem (at' P (4 * (n - 1))) :: todoL st.data.dmem P (n - 1) := by
    have := todoL_succ st.data.dmem P (n - 1); rwa [Nat.sub_add_cancel hn1] at this
  refine ⟨P, cap, n - 1, mw, hpc2, ⟨by rw [hsp2, hsp1], ?_, ?_, ?_, ?_,
    by rw [hwk 40 (.inr (by decide)) (by decide)]; exact hR.vhi,
    by rw [hwk 16 (.inl (by decide)) (by decide)]; exact hR.capw,
    by rw [hwk 24 (.inl (by decide)) (by decide)]; exact hR.ptrw,
    ⟨hcf2.words, hcf2.df.trans hR.cf.df, fun q hq' hs => hcf2.kept q (hR.cf.kept q hq' hs)⟩⟩, hM2, ?_, ?_, ?_⟩
  · show st2.data.regs.get64 _ = _; rw [hcs2 .r15 rfl]
    exact (show st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 by reg_fast [] []).trans hR.r15
  · show st2.data.regs.get64 _ = _; rw [hcs2 .r14 rfl]
    exact (show st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 by reg_fast [] []).trans hR.r14
  · show st2.data.regs.get64 _ = _; rw [hcs2 .rbx rfl]
    exact (show st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx by reg_fast [] []).trans hR.rbx
  · show st2.data.regs.get64 _ = _; rw [hcs2 .rbp rfl]; exact hbp1
  · rw [hax, hu2, hdec, hmg, Option.isSome_map]
  · intro i hi
    rw [hu2, hdec, hmg] at hi
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hi
    obtain ⟨h1, h2⟩ := hdx v hv
    exact ⟨by rw [h1, BitVec.ofNat_toNat, BitVec.setWidth_eq], h2⟩
  · rw [hu2, htd, ← htn]; exact hS

end

end X86.Pilot.Put
