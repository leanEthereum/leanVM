module

public import X86.Pilot.LayoutOfFinPL2
import all X86.Pilot.LayoutOfFinWalks
import all X86.Pilot.LayoutOfFinWalks2

/-!
# `cpu::layout::layout_of`: a committed column, the loop

At 443: the column's kappa and the next committed column's offset stored, the offsets' cursor advanced (`stepP443`).
The placements' loop from column `j` to its end (`ploop`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfFinWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

variable [XHost] [AllocModel]

/-- **A committed column.** -/
theorem stepP443 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {d0 : DataMem} {q cb : BitVec 64}
    {cc : Nat} {ob pb : BitVec 64} {j : Nat} {kk : BitVec 64} (st : MachineState)
    (h : P443 k m d0 q cb cc ob pb j kk st) :
    Eventually (stepX) (fun st' => (j + 1 < nCols ∧ PLk k m d0 q cb cc ob pb (j + 1) st') ∨
      (j + 1 = nCols ∧ D463 k m d0 q cb cc ob pb st')) st := by
  obtain ⟨hpc, hj, hev, hlt, hb⟩ := h
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk := hb.ke.cf.kept
  have hk0 := hb.ke.k0
  have hnc : nCols = 158 := rfl
  generalize hn : (cmt (ksOf m) j).length = n at hlt
  have hqn := hb.eb.kb.nw
  have hpn := hb.pbk.nw
  have hon := hb.eb.obk.nw
  obtain ⟨hFm, hFn⟩ := frameM hpre hk
  have a1 := fresh_ap hb.eb.kb.f0 hqn (by decide) (frameM hpre hk0).1 (by decide)
  have a2 := fresh_ap hb.pbk.f0 hpn (by decide) (frameM hpre hk0).1 (by decide)
  have a3 := hb.pbk.aq
  have a4 := fresh_ap hb.eb.obk.f0 hon (by decide) (frameM hpre hk0).1 (by decide)
  have a5 := hb.eb.obk.aq
  have a6 := hb.pbk.ao
  unfold Apart at a1 a2 a3 a4 a5 a6
  unfold NoWrap at hqn hpn hon hFn
  have heq : (q + BitVec.ofNat 64 (16 * j)).toNat = q.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
  have hep : (pb + BitVec.ofNat 64 (16 * j)).toNat = pb.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
  have heo : (ob + BitVec.ofNat 64 (8 * n)).toNat = ob.toNat + 8 * n := toNat_add_ofNat _ _ (by omega)
  have hmq : Mapped st.data.dmem (q + BitVec.ofNat 64 (16 * j)) 16 := hb.eb.kb.map.shift (by omega)
  have hmp : Mapped st.data.dmem (pb + BitVec.ofNat 64 (16 * j)) 16 := hb.pbk.map.shift (by omega)
  have hmo : Mapped st.data.dmem (ob + BitVec.ofNat 64 (8 * n)) 8 := hb.eb.obk.map.shift (by omega)
  have hnq : NoWrap (q + BitVec.ofNat 64 (16 * j)) 16 := by unfold NoWrap; omega
  have hnp : NoWrap (pb + BitVec.ofNat 64 (16 * j)) 16 := by unfold NoWrap; omega
  have hno : NoWrap (ob + BitVec.ofNat 64 (8 * n)) 8 := by unfold NoWrap; omega
  let E := Env.ofMachine st.data [(Fb m, 960), (q + BitVec.ofNat 64 (16 * j), 16),
    (pb + BitVec.ofNat 64 (16 * j), 16), (ob + BitVec.ofNat 64 (8 * n), 8)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨hFm, hFn⟩, ⟨hmq, hnq⟩, ⟨hmp, hnp⟩, ⟨hmo, hno⟩]
      [heq, hep, heo, a1, a2, a3, a4, a5, a6, hj, hlt, hnc, hqn, hpn, hon, hFn]
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, hb.rsp, fb16]
  have hal1 : BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (st.data.regs.get64 .r14) =
      q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8 := by
    rw [show st.data.regs.get64 .rbp = q from hb.rbp,
      show st.data.regs.get64 .r14 = BitVec.ofNat 64 (8 + 16 * j) from hb.r14]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [off2]; congr 2; omega
  have hal2 : BinOp.apply .add .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .r14) =
      pb + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8 := by
    rw [show st.data.regs.get64 .rax = pb from hb.rax,
      show st.data.regs.get64 .r14 = BitVec.ofNat 64 (8 + 16 * j) from hb.r14]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [off2]; congr 2; omega
  have hrsi : st.data.regs.get64 .rsi = ob + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 0 := by
    rw [BitVec.add_zero, ← hn]; exact hb.rsi
  have hal := fb_al hpre
  have hm : Match E S443 st.data := by
    match_with using [S443] [hrsp, hal1, hal2, hrsi] [hal]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (st.data.regs.get64 .r14) = _
      rw [hal1, Env.base_eq (r := 1) rfl]; rfl
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .r14) = _
      rw [hal2, Env.base_eq (r := 2) rfl]; rfl
  have hjl : j < (ksOf m).length := by rw [ks_len]; exact hj
  have hc15 := rcxC (show st.data.regs.get64 .r15 = BitVec.ofNat 64 nCols from hb.r15)
    (show st.data.regs.get64 .rcx = BitVec.ofNat 64 j from hb.rcx) hj
  have l18 : E.load 1 8 8 = kk := by
    rw [load_eq (r := 1) rfl hmq (by omega), off2]; exact (hb.eb.ks j hjl).2 kk (hev hjl)
  have l30 : E.load 3 0 8 = (offsets (committed (ksOf m))).offs n := by
    rw [load_eq (r := 3) rfl hmo (by omega), BitVec.add_zero]
    exact hb.eb.obk.val n (by rw [cmt_len]; exact hlt)
  have wp : ∀ (S : SState) (st1 : MachineState), Match E S st1.data → S.regions = [960, 16, 16, 8] →
      ∀ o, o + 8 ≤ 16 →
      word st1.data.dmem (pb + BitVec.ofNat 64 (16 * j + o)) = (loadSym S.mem 2 o 8).eval E :=
    fun S st1 hm1 hrg o ho => by
      rw [← off2]; exact hm1.word hwf (r := 2) (sz := 16) (by rw [hrg]; rfl) rfl ho
  ok_split f443_ok with a0kp a0cx a0si a0r14 a0sp a0w0 a0w8 a0ww a0rg
  have hcm := cmt_some hev hjl
  walk_open hp f443 hwf hpc hm [] [] as st1 hm1 hc1 hpc1
  all_goals
    have hwe : PE st1.data.dmem pb (placements (ksOf m)) j := PE_of (place_some hev hjl)
      (by rw [← Nat.add_zero (16 * j), wp _ st1 hm1 a0rg 0 (by omega), a0w0]; exact l18)
      (by rw [wp _ st1 hm1 a0rg 8 (by omega), a0w8, hn]; exact l30)
    have hsi : reg st1.data .rsi = ob + BitVec.ofNat 64 (8 * (cmt (ksOf m) (j + 1)).length) := by
      refine (reg_of hm1 a0si).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .rsi) = _
      rw [hrsi, BitVec.add_zero, hcm, List.length_append, hn]
      simp only [BinOp.apply, low_W64, ext_W64, List.length_cons, List.length_nil]
      rw [BitVec.add_comm, off2]; congr 2
    have hfin := pl_fin (k := k) hpre hb hj (R := [(Fb m, 960), (q + BitVec.ofNat 64 (16 * j), 16),
      (pb + BitVec.ofNat 64 (16 * j), 16), (ob + BitVec.ofNat 64 (8 * n), 8)]) rfl rfl hwf _ st1 hm1 a0ww
      (by decide +kernel) a0cx a0r14 a0sp hsi hwe
  · have hc : (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .r15)
        (BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1)))) = true := hc1.1
    rw [hc15] at hc
    have hlt1 : j + 1 < nCols := by simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc; omega
    exact .done _ (.inl ⟨hlt1, hfin.1 hlt1 hpc1⟩)
  · have hc : (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .r15)
        (BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1)))) = false := hc1.1
    rw [hc15] at hc
    have he : j + 1 = nCols := by simpa using hc
    exact .done _ (.inr ⟨he, hfin.2 he hpc1⟩)

/-- **The placements' loop.** -/
theorem ploop {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {d0 : DataMem} {q cb : BitVec 64}
    {cc : Nat} {ob pb : BitVec 64} :
    ∀ n j st, j + n = nCols → PLk k m d0 q cb cc ob pb j st → Eventually (stepX) (D463 k m d0 q cb cc ob pb) st
  | 0, j, _, hn, h => absurd h.2.1 (by omega)
  | n + 1, j, st, hn, h => (stepPL hp hpre st h).bind fun st' h' => by
    rcases h' with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨kk, h'⟩
    · exact ploop hp hpre n (j + 1) st' (by omega) h'
    · exact .done _ h'
    · exact (stepP443 hp hpre st' h').bind fun st'' h'' => by
        rcases h'' with ⟨_, h''⟩ | ⟨_, h''⟩
        · exact ploop hp hpre n (j + 1) st'' (by omega) h''
        · exact .done _ h''

end

end X86.Pilot.LayoutOf
