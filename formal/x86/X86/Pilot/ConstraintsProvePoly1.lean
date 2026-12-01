module

public import X86.Pilot.ConstraintsProvePolyDefs
public import X86.Pilot.ConstraintsProveAccum3
public import X86.Pilot.ConstraintsProveShrinkKit
import all X86.Pilot.ConstraintsProveWalksP
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# `constraints::prove`: the round polynomial, 520 to the branch on `zeta_m`

Walk `w520p`: the `eq` table's length halved (when nonzero), the bounds check on `n - 1` (refuted by `n ≤ zeta.len()`),
`zeta_m` loaded, its high limb stored at 24, `1 + zeta_m`'s low limb; to 537 (`zeta_m ≠ 0`) or 570 (`zeta_m = 0`).
-/

namespace X86.Pilot.ConstraintsProvePoly1

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveLen X86.Pilot.ConstraintsProvePolyDefs
open X86.Pilot.ConstraintsProveWalksP
open X86.Code.F.Constraints_prove_cc680035
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.ConstraintsProveAccum2 (xorB eqB)
open X86.Pilot.ConstraintsProveAccum3 (xof_sub)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

def limQ : List (Nat × Nat × Nat) := [(0, 56, 64), (0, 520, 528)]

omit [XHostV] [AllocModel] in
theorem len_of' {d : DataMem} {v : BitVec 64} {xs : List V} (h : vecV d v = xs) : lenAt d v = xs.length := by
  rw [← h]; unfold vecV elV; simp

omit [XHostV] [AllocModel] in
/-- `test` then `je`. -/
theorem test_eq' {n : Nat} (hn : n < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 0) =
      decide (n = 0) := by
  rw [show BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n) = BitVec.ofNat 64 n by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self], ConstraintsProveMax.eqN hn (by decide)]

/-- `zeta_m` read at a cut. -/
theorem zm_word (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {j : Nat} (hj : mOf m j < zN m) :
    zmOf m j = word128 st.data.dmem (zP m + BitVec.ofNat 64 (16 * mOf m j)) := by
  have hZ : (zP m, 16 * zN m) ∈ roL m := by simp [roL]
  have k0 := ro_word hpre hB.fr hZ (o := 16 * mOf m j) (by simp only; omega)
  have k8 := ro_word hpre hB.fr hZ (o := 16 * mOf m j + 8) (by simp only; omega)
  simp only at k0 k8
  unfold zmOf zetaOf elV
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  unfold word128
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, k0, k8]

/-- **The branch cut from 520's state**, the walk's writes at 24 and 488 given. -/
theorem qOf {k : Nat} (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat} {s : RS} {st : MachineState}
    (h : C520 k K m tp j s st) {d1 : MachineData} {pc1 : Int64} {i : Nat} (hpc : pc1 = Host.addrOf (k + i))
    (hf : SameOutside st.data.dmem d1.dmem (Xof m limQ)) (hk : Kept st.data.dmem d1.dmem)
    (hdf : d1.df = st.data.df) (hsp : rspOf d1 = G m) (hbp : reg d1 .rbp = reg st.data .rbp)
    (h24 : word d1.dmem (fa m 24) = FieldPowers.hi (zmOf m j))
    (h488 : word d1.dmem (fa m 488) = BitVec.ofNat 64 (s.eqr.length / 2))
    (hregs : [reg d1 .rbx, reg d1 .r12, reg d1 .r14, reg d1 .r11, reg d1 .r15] =
      [FieldPowers.lo (zmOf m j), FieldPowers.hi (zmOf m j), FieldPowers.lo (zmOf m j) ^^^ BitVec.ofNat 64 1,
        FieldPowers.hi s.claim, BitVec.ofNat 64 (mOf m j)]) :
    Q53 k K m tp j s i ⟨d1, pc1⟩ := by
  have hB := h.bd
  have hL : ∀ q, Xof m limQ q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
  have ws0 := h.em.1
  have rd0 := h.em.2
  have hacc := acc_msgs m j s (tabs_len rd0)
  rw [hacc] at ws0
  have w0 : ∀ o v, (o, v) ∈ wsN m tp ++ wsR m (mOf m j) ++ eW 16 736 (pO m j s).1.1 ++ eW 296 304 (pO m j s).1.2 ++
      eW 40 32 (pO m j s).2.2 ++ eW 96 128 s.claim → word st.data.dmem (fa m o) = v := fun o v hv => ws0 _ hv
  have kk : ∀ o, o + 8 ≤ 800 → missW limQ o = true → word d1.dmem (fa m o) = word st.data.dmem (fa m o) :=
    fun o ho hm => kw hpre hf ho hm
  have hlv : ∀ q, live d1.dmem q = live st.data.dmem q :=
    live_eq hf fun i hi hx => lo_reg hpre (hL _ hx) i hi rfl
  have hlen : lenAt st.data.dmem (fa m 472) = s.eqr.length := by
    rw [len_of' rd0.eqV.2, List.length_append, shrink_len, List.length_drop]
    omega
  have hfw : ∀ o ∈ [72, 168, 176, 184, 280, 312, 608, 616, 472, 480, 584, 592, 600],
      word d1.dmem (fa m o) = word st.data.dmem (fa m o) := by
    have hx : ∀ o ∈ [72, 168, 176, 184, 280, 312, 608, 616, 472, 480, 584, 592, 600],
        o + 8 ≤ 800 ∧ missW limQ o = true := by decide
    exact fun o ho => kk o (hx o ho).1 (hx o ho).2
  have hE : blkR st.data.dmem (fa m 472) 16 ∈ blks m st.data.dmem tp := by simp [blks]
  have heq : VecAt d1.dmem (fa m 472) 16 ∧ vecV d1.dmem (fa m 472) = shrink s.eqr := by
    have := vec_trunc rd0.eqV hk hlv (hfw 472 (by simp)) (by rw [fa_add]; exact hfw 480 (by simp))
      (L := s.eqr.length / 2) (by rw [hlen]; omega) (by rw [fa_add]; exact h488)
      (blk_keep hpre rd0.hp hf hL hE) (rd0.hp.map _ hE).2
    rwa [List.take_left' (shrink_len _)] at this
  refine ⟨hpc, body_lo hpre hB hf hL hk hdf hsp (hbp.trans hB.rbp), h.lt, hregs, ?_,
    inRounds_hdr rd0 (fun _ hr => pow_dvd8 hr) hk hfw (blk_keep hpre rd0.hp hf hL (by simp [blks]))
      (fun r hr => blk_keep hpre rd0.hp hf hL (List.mem_append_right _ hr))
      (blk_keep hpre rd0.hp hf hL (by simp [blks])) hlv (heap_lo hpre rd0.hp hf hL hk hB.psSt) heq, ?_⟩
  · intro p hp
    simp only [wsN, eW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((((((rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl
    · exact (kk 160 (by decide) (by decide)).trans (w0 _ _ (by simp [wsN]))
    · exact (kk 624 (by decide) (by decide)).trans (w0 _ _ (by simp [wsN]))
    · exact (kk 192 (by decide) (by decide)).trans (w0 _ _ (by simp [wsR]))
    · exact (kk 680 (by decide) (by decide)).trans (w0 _ _ (by simp [wsR]))
    · exact (kk 16 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (kk 736 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (kk 296 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (kk 304 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (kk 40 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (kk 32 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (kk 96 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (kk 128 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact h24
  · show Cont _ _ _ (psAt m d1.dmem)
    rw [ps_lo hB hf hL]
    exact h.cont

end

end

end X86.Pilot.ConstraintsProvePoly1
