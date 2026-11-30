module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7RoundB3
public import X86.Cfg.SpecWNC7Round1
public import X86.Cfg.SpecWNC7Round2
public import X86.Cfg.SpecWNC7Round5
public import X86.Cfg.SpecWNC7Round7
public import X86.Cfg.SpecWNC7Round8
public import X86.Cfg.SpecWNC7Round9
public import X86.Cfg.SpecWNC7RoundB1
public import X86.Cfg.SpecWNC7RoundB2
public import X86.Cfg.SpecWNC7Spec
public import X86.Cfg.SpecWNC7Steps1
public import X86.Cfg.SpecWNC7Steps10
public import X86.Cfg.SpecWNC7Steps11
public import X86.Cfg.SpecWNC7Steps12
public import X86.Cfg.SpecWNC7Steps13
public import X86.Cfg.SpecWNC7Steps14
public import X86.Cfg.SpecWNC7Steps15
public import X86.Cfg.SpecWNC7Steps16
public import X86.Cfg.SpecWNC7Steps17
public import X86.Cfg.SpecWNC7Steps18
public import X86.Cfg.SpecWNC7Steps2
public import X86.Cfg.SpecWNC7Steps20
public import X86.Cfg.SpecWNC7Steps21
public import X86.Cfg.SpecWNC7Steps22
public import X86.Cfg.SpecWNC7Steps3
public import X86.Cfg.SpecWNC7Steps5
public import X86.Cfg.SpecWNC7Steps6
public import X86.Cfg.SpecWNC7Steps7
public import X86.Cfg.SpecWNC7Steps9
public import X86.Cfg.SpecWNC7Kit3

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7RoundB3`

`u567` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7RoundB3

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4
  X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps18 X86.Pilot.NC7Steps19
  X86.Pilot.NC7Steps23 X86.Pilot.NC7Leaves X86.Pilot.NC7Round1 X86.Pilot.NC7Round2 X86.Pilot.NC7Round5
  X86.Pilot.NC7Round9 X86.Pilot.NC7RoundB2
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **567 to 578**: the bounds, then the rows copied to the output. -/
theorem u567W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m)
    (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) {g : Nat} {sP uP oP : BitVec 64}
    {r l w : Nat} (st : MachineState) (hU : U567 k m g sP uP oP r l w st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (U578 k m g sP uP oP r l w) st := by
  have hP := hpre.toPre
  obtain ⟨e, hG, -⟩ := nums hP
  have hw96 : 96 ≤ WIN := by unfold WIN; omega
  have huf := hU.uf
  have hrf := huf.rf
  have htf := hrf.tf
  have hcf := htf.cf
  have hl := hU.l25
  have hw := hU.w8
  have hd1 := hP.d1
  have hd24 := hP.d24
  have hlast : r + depthOf m ≤ 24 := by
    have h := huf.rl
    simp only [lastOf, huf.nk, Bool.false_eq_true, ↓reduceIte] at h
    omega
  have hQ : r / depthOf m + 1 ≤ 24 / depthOf m := by
    rw [← Nat.add_div_right r (show 0 < depthOf m by omega)]
    exact Nat.div_le_div_right hlast
  have h24 : 24 / depthOf m ≤ 24 := Nat.div_le_self _ _
  have hlen := len_nk huf.nk
  obtain ⟨N, hNe⟩ : ∃ N, N = 12800 * (r / depthOf m) + 512 * l + 64 * w := ⟨_, rfl⟩
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) (Host.addrOf (k + 578)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [htf.rsp]
  have l32 : (Sym.load 0 32 8).eval E = BitVec.ofNat 64 (lenOf m) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR]))
  have l24 : E.load 0 24 8 = oP := (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR]))
  have hL : ((Sym.load 0 32 8).eval E).toNat = 12800 * (24 / depthOf m) := by
    rw [l32, hlen, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have x14 : E.regs .r14 = BitVec.ofNat 64 N := hNe ▸ hU.r14
  have hr14 : ((Sym.reg .r14).eval E).toNat = N := by
    show (E.regs .r14).toNat = N
    rw [x14, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have h63 : ((Sym.lit 63).eval E).toNat = 63 := rfl
  walk_leavesWX hp xU3 hwf
    (allWithin_box xU3 xU3_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hP)) hU.pc hm [] as
        st1 hm1 hc1 hpc1
  · exfalso
    have h := NC7Conds.ult_t hc1.1
    rw [hL, hr14] at h
    omega
  · exfalso
    have h2 := NC7Conds.ult_f hc1.2.1
    have h1 := NC7Conds.or_t hc1.1
    rw [NC7Conds.sub_eval h2, h63] at h1
    rw [hL, hr14] at h1 h2
    omega
  ok_split xU3_2 with di si dxW r15 sp ka ra ww rg
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 0) (8 - 0)) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega)
      (by decide)
  have hk1 := hm1.kept hwf
  have hcf1 : CallFrame m (G m) (wsR m g sP uP oP) st1.data := by cf_walk hcf hm1 hwf ww
  have hsp1 : rspOf st1.data = G m := by reg_auto []
  have hoB := hrf.oB
  have hoN := hoB.nw
  unfold NoWrap at hoN
  rw [hlen] at hoN
  have hdi1 : reg st1.data .rdi = oP + BitVec.ofNat 64 (8 * N) := by
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 di]
    apply BitVec.eq_of_toNat_eq
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      l24, x14, Nat.reducePow]
    omega
  have hsi1 : reg st1.data .rsi = G m + BitVec.ofNat 64 184 := by
    show st1.data.regs.get64 .rsi = _
    reg_auto []
  have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 512 := by
    rw [show reg st1.data .rdx = _ from reg_of hm1 dxW]
    rfl
  have hoff : 8 * N + 512 ≤ 8 * lenOf m := by rw [hlen]; omega
  have hpos : 0 < 8 * lenOf m := by omega
  have hdM : Mapped st1.data.dmem (oP + BitVec.ofNat 64 (8 * N)) 512 := (hoB.map.shift hoff).of_kept hk1
  have hsM : Mapped st1.data.dmem (G m + BitVec.ofNat 64 184) 512 := (mapG hP hcf1.kept).1.shift (by decide)
  have hws : InFrame (wsR m g sP uP oP) := inFrame_of (by simp [wsR, wsB, wsG, wsE, wsX])
  have hsz : Apart (G m + BitVec.ofNat 64 184) 512 (G m - BitVec.ofNat 64 40) 48 := by
    unfold Apart
    rw [toNat_add_ofNat _ _ (by omega), toNat_below (by omega)]
    omega
  refine mcpy_callW (E := E) hpre hmc hws hcf1 hpc1 hsp1 hdi1 hsi1 hdx1 (by decide) hdM
    (hoB.nw.shift hoff (by decide)) hsM (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega)
    (apart_sub (blk_fr hP hoB hpos (by decide)) hoB.nw hoff (by decide))
    (apart_sub (blk_zone hP hoB hpos) hoB.nw hoff (by decide)) hsz
    (fun p hp j hj h => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      exact blk_frame hP hoB hpos (by have := hws p hp; omega) (h.widen hoff hoB.nw (by decide)))
    (fun q h => blkIn7 hoB q (h.widen hoff hoB.nw (by decide)))
    fun st2 hpc2 hsp2 hcf2 hf2 hk2 hcs hby => .done _ ?_
  have hf12 := hf1.trans hf2
  have hX : ∀ q, (InRange (G m + BitVec.ofNat 64 0) (8 - 0) q ∨
      (InRange (oP + BitVec.ofNat 64 (8 * N)) 512 q ∨ InRange (G m - BitVec.ofNat 64 40) 40 q)) →
      InRange (G m + BitVec.ofNat 64 0) 8 q ∨ InRange oP (8 * lenOf m) q ∨
        InRange (G m - BitVec.ofNat 64 40) 40 q := fun q h => by
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl (h.widen hoff hoB.nw (by decide)))
    · exact .inr (.inr h)
  have hXW : ∀ q, (InRange (G m + BitVec.ofNat 64 0) (8 - 0) q ∨
      (InRange (oP + BitVec.ofNat 64 (8 * N)) 512 q ∨ InRange (G m - BitVec.ofNat 64 40) 40 q)) →
      InRange (WB m) (WIN + 41712) q ∨ InRange oP (8 * lenOf m) q := fun q h => by
    rcases hX q h with h | h | h
    · exact .inl (fr_in0 hP h (by decide))
    · exact .inr h
    · exact .inl (below_in' hP (by decide) h)
  have hrf2 : RF m g sP uP oP st2.data := RF.step hP hrf hcf2 hsp2 hf12
    (fun q h => (hXW q h).elim .inl fun h => .inr (.inr (.inr h))) (hk1.trans hk2) fun h => by
      rcases hX _ h with h | h | h
      · exact notIn_fr2 hP (by decide) (by decide) (by decide) h
      · exact blk_frame hP hoB hpos (by decide) h
      · exact below_notIn' hP (by decide) (by decide) h
  have hfw : ∀ o, 8 ≤ o → o + 8 ≤ 41720 →
      word st2.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o h8 ho => fw_cpy hP hoB hpos hf12 hX h8 ho
  have hcq : ∀ q, q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14] → st2.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => by
      have hc : calleeSaved q = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hcs q hc]
      exact reg_all hm1 ka hq
  refine ⟨hpc2, ⟨hrf2, huf.rl, huf.nk, huf.dv, (hfw 80 (by decide) (by decide)).trans huf.w80,
    (hfw 96 (by decide) (by decide)).trans huf.w96, (hcq .rbp (by simp)).trans huf.rbp,
    fun k' hk' => ?_, fun j hj => ?_⟩, hl, hw, (hcq .r13 (by simp)).trans hU.r13, ?_,
    (hcq .r12 (by simp)).trans hU.r12, (hcq .rbx (by simp)).trans hU.rbx, (hcq .r14 (by simp)).trans hU.r14⟩
  · rw [blk_keep hP htf.sB hrf.os.symm hoB.nw hf12 hXW (by omega)]
    exact huf.sat k' hk'
  · by_cases hin : N ≤ j ∧ j < N + 64
    · obtain ⟨t, rfl⟩ : ∃ t, j = N + t := ⟨j - N, by omega⟩
      rw [add_off2 oP (show 8 * (N + t) = 8 * N + 8 * t by omega),
        word_of_bytesOf hby hsM (hdM.of_kept hk2) (o := 8 * t) (by omega),
        ← add_off2 (G m) (show 184 + 8 * t = 184 + 8 * t from rfl),
        fw_keep hP hf1 (by omega) (by decide) (by omega), hU.rows t (by omega)]
      simp only [show N + t < 12800 * (r / depthOf m) + (512 * l + 64 * w + 64) by omega, ↓reduceIte]
      unfold outW outWord
      simp only [huf.nk, Bool.false_eq_true, ↓reduceIte]
      rw [show (N + t) / 12800 = r / depthOf m by omega, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero huf.dv),
        show (N + t) % 12800 = 512 * l + 64 * w + t by omega, show (512 * l + 64 * w + t) / 512 = l by omega,
        show (512 * l + 64 * w + t) / 64 % 8 = w by omega, show (512 * l + 64 * w + t) % 64 = t by omega]
    · rw [hf12.word fun i hi h => ?_, huf.out j hj]
      · by_cases h1 : j < N
        · simp only [show j < 12800 * (r / depthOf m) + (512 * l + 64 * w) by omega,
            show j < 12800 * (r / depthOf m) + (512 * l + 64 * w + 64) by omega, ↓reduceIte]
        · simp only [show ¬j < 12800 * (r / depthOf m) + (512 * l + 64 * w) by omega,
            show ¬j < 12800 * (r / depthOf m) + (512 * l + 64 * w + 64) by omega, ↓reduceIte]
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
        rcases h with h | h | h
        · exact blk_out hP hoB (i := 8 * j + i) (by omega) (.inl (fr_in0 hP h (by decide)))
        · exact notIn_blk hoB.nw (by decide) hoff (by omega) (by omega) h
        · exact blk_out hP hoB (i := 8 * j + i) (by omega) (.inl (below_in' hP (by decide) h))
  · show st2.data.regs.get64 .r15 = _
    rw [hcs .r15 rfl, reg_of hm1 r15]
    exact add1_val hU.r15

end

end X86.Pilot.NC7RoundB3

end
