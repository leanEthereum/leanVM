module

public import X86.Pilot.NewCall0XChSteps6
public import X86.Pilot.NewCall0XChLen
public import X86.Pilot.NewCall0XChTac
import all X86.Pilot.NewCall0XChW

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, the inputs done

`t457`: the next input, or (the last appended) the inputs' header out to 56 and 128 and `__rust_alloc(32 n)` for
the hashes.
-/

namespace X86.Pilot.NewCall0XChSteps7

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts
  X86.Pilot.NewCall0XChComp X86.Pilot.NewCall0XChKit X86.Pilot.NewCall0XChW X86.Pilot.NewCall0XChAl
  X86.Pilot.NewCall0XChKit3 X86.Pilot.NewCall0XChKit4 X86.Pilot.PushKit X86.Pilot.STHPush
  X86.Pilot.NewCall0XChSteps5 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XChLen

@[expose] public section

variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
theorem shr6 {x : BitVec 64} {a : Nat} (hx : x = BitVec.ofNat 64 (64 * a)) (ha : 64 * a < 2 ^ 64) :
    x.ushiftRight (shiftCount .W64 6#64) = BitVec.ofNat 64 a := by
  subst hx
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat 64 (64 * a)) >>> (shiftCount .W64 6#64)).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show shiftCount .W64 6#64 = 6 by decide,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The inputs done** (457 to 425 or 474). -/
theorem t457 {k : Nat} (hp : Placed code k) (hra : RA) : T457 k := by
  intro m hpre _ i d0 ⟨f, k'⟩ st _ hX
  dsimp only at hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.yr.yb.xh.xb
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 474)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hm : Match E F0 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hn58 := nR_le m i f
  have hlt := hX.lt
  have hr12 : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (st.data.regs.get64 .r12) =
      BitVec.ofNat 64 (8 * (nR m i f - (k' + 1))) := by
    rw [hX.r12]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show Width.W64.bits = 64 from rfl]
    omega
  have h8 : 18446744073709551608#64 + st.data.regs.get64 .r12 = BitVec.ofNat 64 (8 * (nR m i f - (k' + 1))) := by
    have := hr12
    simp only [BinOp.apply, low_W64, ext_W64] at this
    exact this
  have hlen : nR m i f = k' + 1 → word st.data.dmem (SP m + BitVec.ofNat 64 112) =
      BitVec.ofNat 64 (64 * (k' + 1)) := fun hn => by
    have h1 := hX.dv.len
    rw [datB_length m i f (k' + 1) (by omega)] at h1
    unfold lenAt at h1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1
    apply BitVec.eq_of_toNat_eq
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  ok_split w457_ok with kp0 r120 sp0 mem0 kp2 ax2 bx2 r122 di2 bp2 si2 sp2 ra2 m722 m1442 z0 z1 z2 z3 ww2 rg2
  walk_open0 hp w457 hwf hX.pc hm as st1 hm1 hc1 hpc1
  · walk_conds at hc1
    change ¬(18446744073709551608#64 + st.data.regs.get64 .r12 = 0#64) at hc1
    have hne : nR m i f - (k' + 1) ≠ 0 := fun h0 => hc1 (by rw [h8, h0])
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have hr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp0 hq
    exact .done _ (.inl ⟨hpc1, NewCall0XChKit2.yr_same hX.yr he hm1.df hsp (hr .r13 (by simp)),
      by rw [hr .r14 (by simp)]; exact hX.r14, by rw [he]; exact hX.ends, by omega,
      (hr .rbx (by simp)).trans hX.rbx, by rw [hr .r15 (by simp), he]; exact hX.r15,
      (reg_of hm1 r120).trans hr12, by rw [he]; exact hX.dv⟩)
  · walk_conds at hc1
    have hn : nR m i f = k' + 1 := by
      have h0 := hc1.2
      change 18446744073709551608#64 + st.data.regs.get64 .r12 = 0#64 at h0
      rw [h8] at h0
      exact Classical.byContradiction fun hc => ofNat_ne (by omega) (by omega) h0
    have h1 := hc1.1
    rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 112, shr6 (hlen hn) (by omega)] at h1
    exact absurd h1 (ofNat_ne (by omega) (by omega))
  · walk_conds at hc1
    have hn : nR m i f = k' + 1 := by
      have h0 := hc1.2
      change 18446744073709551608#64 + st.data.regs.get64 .r12 = 0#64 at h0
      rw [h8] at h0
      exact Classical.byContradiction fun hc => ofNat_ne (by omega) (by omega) h0
    have hsh : BinOp.apply .shr .W64 (E.load 0 128 8) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (nR m i f) := by
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 112, shr6 (hlen hn) (by omega), hn]
    have h32n : BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (E.load 0 128 8) (BitVec.ofNat 64 6))
        (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * nR m i f) := by
      rw [hsh, shlN _ (by decide)]
      congr 1
      show (run m i f).length * 2 ^ 5 = 32 * (run m i f).length
      omega
    have hf1 := frR hm1 hwf ww2 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hsv : ∀ q ∈ [Reg64.r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp2 hq
    refine ra_call hra hpre hB (lim := [(0, 8, 16), (0, 72, 80), (0, 144, 152), (0, 2256, 2288)]) (by decide) hf1
      hk1 hm1.df ((reg_of hm1 sp2).trans (eval_ptr rfl 8)) (n := 32 * nR m i f) (by omega) (by omega)
      ((reg_of hm1 di2).trans h32n) (a := 1) (.inl rfl) (reg_of hm1 si2) hpc1
      fun st2 hpc2 hB2 hcs hFB hnz hfa hlv hk2 hfr hfo' => ?_
    have c1 := chg_walk hpre hB hf1 hk1 (by decide)
    have c := chg_trans c1 (chg_alloc hpre hB (by omega) (s := stack + 32) (Nat.le_refl _) hfa hlv hk2 hfr)
    have hfo := fo_call hpre hB hk1 hfa (s := stack + 32)
    have hkf : ∀ {o n : Nat}, keepB [(0, 8, 16), (0, 72, 80), (0, 144, 152), (0, 2256, 2288)] o n = true →
        KF m _ o n := fun h => kf_or (kf_walk h) (kf_out hfo (keepB_of h).1)
    have hyk := yk_or (yk_walk (m := m) (lim := [(0, 8, 16), (0, 72, 80), (0, 144, 152), (0, 2256, 2288)])
      (by decide)) (yk_out hfo)
    obtain ⟨hH2, hb2⟩ := hat_chg hpre hX.yr.yb c hyk fun x hx => absurd hx (by simp)
    have hr : ∀ q ∈ [Reg64.r13, .r14, .r15], st2.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => (hcs q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with h | h | h <;> subst h <;> rfl)).trans (hsv q hq)
    have ho : ∀ {o n : Nat}, 16 + o + n ≤ 3392 →
        KF m (fun q => q.toNat < (R m).toNat + 8 ∨ (R m).toNat + 3392 ≤ q.toNat) o n := fun h =>
      kf_out (fun q hq => hq.elim (fun h => .inl (by omega)) .inr) h
    have h32 := kf_word hpre c.sf (hkf (o := 32) (by decide))
    have h40 := kf_word hpre c.sf (hkf (o := 40) (by decide))
    have hh : KB st.data.dmem st2.data.dmem (SP m + BitVec.ofNat 64 96) 24 := kf_get hpre c.sf (hkf (by decide))
    have hdv := dv_chg c hX.dv hh h32 h40 hb2 fun x hx => absurd hx (by simp)
    rw [← hn] at hdv
    have h96 : word st2.data.dmem (SP m + BitVec.ofNat 64 96) = word st.data.dmem (SP m + BitVec.ofNat 64 96) :=
      kf_word hpre c.sf (hkf (by decide))
    have hp96 : ptrAt st2.data.dmem (SP m + BitVec.ofNat 64 96) = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 96) :=
      (hdr_at hh (Nat.le_refl _)).2.1
    have hw1 : ∀ o, 16 + o + 8 ≤ 3392 →
        word st2.data.dmem (SP m + BitVec.ofNat 64 o) = word st1.data.dmem (SP m + BitVec.ofNat 64 o) := fun o h =>
      kf_word hpre hfo' (ho h)
    refine .done _ (.inr ⟨hpc2, ⟨⟨yb_chg hpre hX.yr.yb hB2 hH2 c.sf hyk hX.yr.yb.lt,
      (kf_word hpre c.sf (hkf (by decide))).trans hX.yr.f48, ?_, hX.yr.ne,
      rb_chg c hX.yr.rb h32 h40 hb2 fun x hx => absurd hx (by simp)⟩, by rw [hr .r14 (by simp)]; exact hX.r14,
      kf_ds hpre c.sf (hkf (o := 1216) (n := 16 * 58) (by decide)) hX.ends, hdv, ?_, ?_, ?_, ?_⟩,
      (hcs .rbp rfl).trans ((reg_of hm1 bp2).trans h32n), hnz, ob_new hX.yr.yb hFB hfa hk1 hb2, ?_, ?_⟩)
    · rw [hr .r13 (by simp), hX.yr.r13]
      unfold pR
      rw [h32]
    · refine (hcs .rbx rfl).trans ((reg_of hm1 bx2).trans ?_)
      rw [hp96]
      show E.load 0 120 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 104]
      unfold ptrAt
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hw1 56 (by decide), h96, sp_r, hm1.word hwf (r := 0) (o := 16 + 56) (sz := 3392) (by rw [rg2]; rfl) rfl
        (by omega), m722]
      show E.load 0 112 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 96]
    · rw [hw1 128 (by decide), sp_r, hm1.word hwf (r := 0) (o := 16 + 128) (sz := 3392) (by rw [rg2]; rfl) rfl
        (by omega), m1442]
      show E.load 0 128 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 112, hlen hn, hn]
    · exact (hcs .r12 rfl).trans ((reg_of hm1 r122).trans hsh)
    · rw [hp96, show capAt st2.data.dmem (SP m + BitVec.ofNat 64 96) = capAt st.data.dmem (SP m + BitVec.ofNat 64 96)
        by unfold capAt; rw [h96]]
      exact ap_ob hFB hfa hk1 hX.dv.blk
    · unfold pR cR
      rw [h32, h40]
      exact ap_ob hFB hfa hk1 hX.yr.rb.blk

end

end X86.Pilot.NewCall0XChSteps7
