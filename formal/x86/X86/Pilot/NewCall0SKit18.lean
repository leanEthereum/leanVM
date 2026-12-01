module

public import X86.Pilot.NewCall0SKit17
public import X86.Pilot.NewCall0SKit8
public import X86.Pilot.NewCall0SBytes
public import X86.Pilot.NewCall0SSteps9
public import X86.Pilot.FromIterGpDefs
public import X86.Code.F.From_iter_8f0289cc

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanSPHINCS slot's `exponent_bytes` call from a walk

`fi_callS`: `Vec::from_iter(bytes.iter().map(g_pow))` (`FromIterGp`) of `n` frame bytes at `SP m + s` into the
vector at frame `o`, from a walk's leaf: back at the return with `SH`, the vector a `VAt` of `expB` of the bytes (its
block fresh), apart from the hints' blocks, the callee-saved registers and the frame outside the header (`FKo`).
-/

namespace X86.Pilot.NewCall0SKit18

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XKit8 X86.Pilot.NewCall0XKit9
  X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit8
  X86.Pilot.NewCall0SSteps9

@[expose] public section

/-- `g_pow` of a byte reads the low table only. -/
theorem glo_gpE [XHostV] (mc : MachineData) {b : Nat} (hb : b < 256) :
    GPow.gLo mc b = DigH.gpE mc.dmem (BitVec.ofNat 64 b) := by
  have h : (BitVec.ofNat 64 b).toNat % 2 ^ 32 = b := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold DigH.gpE GPow.gLo
  rw [h, ite_eq_left_of_eq_true _ _ (eq_true (show b / 65536 = 0 by omega))]

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **The frame's bytes from offset 16 outside the header at `o` kept.** -/
def FKo (m : MachineData) (o : Nat) (d d' : DataMem) : Prop :=
  ∀ q, 16 ≤ q → q < 3392 → (q < 16 + o ∨ 16 + o + 24 ≤ q) →
    d'.get? (R m + BitVec.ofNat 64 q) = d.get? (R m + BitVec.ofNat 64 q)

/-- **An `exponent_bytes` call** from a walk's leaf: `n` frame bytes at `s`, the vector at `o`. -/
theorem fi_callS {k ret o s n : Nat} {env : Env} (hfi : Spec (Labels.label X86.Code.F.From_iter_8f0289cc.sym) FromIterGp.Pre
    FromIterGp.Post) (hpre : Pre m) (hP : PS m) {st st1 : MachineState} {hs : List Strm} (hsh : SH m i d0 hs st)
    (ho1 : 120 ≤ o) (ho2 : o + 24 + 16 ≤ 3392)
    (hox : xbO.all (fun w => decide (w + 8 ≤ 16 + o) || decide (16 + o + 24 ≤ w)) = true)
    (hn0 : 0 < n) (hn8 : n ≤ 8) (hs2 : s + n + 16 < 3392) (hso : s + n ≤ o ∨ o + 24 ≤ s)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))], (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = SP m + BitVec.ofNat 64 o)
    (hrsi : reg st1.data .rsi = SP m + BitVec.ofNat 64 s) (hrdx : reg st1.data .rdx = SP m + BitVec.ofNat 64 (s + n))
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.From_iter_8f0289cc.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → SH m i d0 hs st2 →
      VAt d0 st2.data.dmem (SP m + BitVec.ofNat 64 o)
        (expB m.dmem (bytesOf st.data.dmem (SP m + BitVec.ofNat 64 s) n)) →
      DSep st2.data.dmem (SP m + BitVec.ofNat 64 96) (SP m + BitVec.ofNat 64 o) hs →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) → FKo m o st.data.dmem st2.data.dmem →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  have hB := hsh.sb
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hv : (SP m + BitVec.ofNat 64 96).toNat = (R m).toNat + 112 := by rw [sp_r]; exact r_off hpre (by decide)
  have he : (SP m + BitVec.ofNat 64 o).toNat = (R m).toNat + 16 + o := by
    rw [sp_r, r_off hpre (o := 16 + o) (by omega)]
    omega
  have hc2 : (SP m + BitVec.ofNat 64 s).toNat = (R m).toNat + 16 + s := by
    rw [sp_r, r_off hpre (o := 16 + s) (by omega)]
    omega
  have hc3 : (SP m + BitVec.ofNat 64 (s + n)).toNat = (R m).toNat + 16 + s + n := by
    rw [sp_r, r_off hpre (o := 16 + (s + n)) (by omega)]
    omega
  have hW1 : (FromIterGp.W st1.data).toNat = (R m).toNat + 8 - (stack + 296) := by
    unfold FromIterGp.W
    rw [hsp1]
    rw [toNat_below (by rw [hR8]; omega_only [g0, g3, hK]), hR8]
  have kG := hpre.kG
  unfold Apart at kG
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_walk hpre hf1 (by decide)
  have hfr0 : ∀ q, (R m).toNat ≤ q.toNat → q.toNat < (R m).toNat + 3392 → (d0.get? q).isSome :=
    fun q h1 h2 => STKAt.mapped_in (z_d0 hpre hB) (r_in_Z hpre h1 h2)
  have tl := name_walk hpre hP hB hf1 loImg (by decide) (ImageFacts.gPow_tables hP.img).1 lo_len
  have th := name_walk hpre hP hB hf1 hiImg (by decide) (ImageFacts.gPow_tables hP.img).2 hi_len
  obtain ⟨gl, gh, gm⟩ := hP.gNw
  have hZ : ∀ {l : Label} {n : Nat}, ((X86.Code.image.find l).map fun p => usizes p.1) = some n → 0 < n →
      n < 2 ^ 64 → Apart (Labels.label l).toBitVec n (Z m) (stack + KS + 8) := fun hz h0 h1 =>
    ADEqT.apart_img hz h0 h1 hP.imgK (r := (Z m, stack + KS + 8)) List.mem_cons_self hpre.kNw
      (by show 0 < stack + KS + 8; omega_only [hK])
  have hG : ∀ {l : Label} {n : Nat}, ((X86.Code.image.find l).map fun p => usizes p.1) = some n → 0 < n →
      n < 2 ^ 64 → Apart (Labels.label l).toBitVec n base size := fun hz h0 h1 =>
    ADEqT.apart_img hz h0 h1 hP.imgK (r := (base, size)) (List.mem_cons_of_mem _ List.mem_cons_self) base_nw hP.sz
  have zl : Apart GPow.loT 524288 (Z m) (stack + KS + 8) := hZ loImg (by decide) (by decide)
  have zh : Apart GPow.hiT 524288 (Z m) (stack + KS + 8) := hZ hiImg (by decide) (by decide)
  have zm : Apart GPow.mT 8 (Z m) (stack + KS + 8) := hZ mImg (by decide) (by decide)
  have hwin : ∀ {a : BitVec 64} {n : Nat}, Apart a n (Z m) (stack + KS + 8) →
      Apart a n (FromIterGp.W st1.data) (stack + 304) := fun h => by
    unfold Apart at h ⊢; omega_only [h, hW1, g0, g2, g3, hK]
  have hout : FromIterGp.outOf st1.data = SP m + BitVec.ofNat 64 o := hrdi
  have hsrc : FromIterGp.srcOf st1.data = SP m + BitVec.ofNat 64 s := hrsi
  have hlen : FromIterGp.lenOf st1.data = n := by
    unfold FromIterGp.lenOf
    rw [hrdx, hrsi, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hc2, hc3]; omega), hc2, hc3]
    omega
  have hdf : st1.data.df = false := hdf1.trans (hB.cf.df.trans hpre.df)
  have hpre1 : FromIterGp.Pre st1.data := by
    refine ⟨by rw [hsp1, hR8]; omega_only [g0, g3, hK], by rw [hsp1, hR8]; omega_only [g5], ?_, ?_, ?_,
      by rw [hsrc, hrdx, hc2, hc3]; omega,
      by rw [hlen]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, gl, ?_, gh,
      name_walk (l := GPow.mL) (bs := GPow.mBytes) hpre hP hB hf1 mImg (by decide)
        (Loaded.bytesAt (l := GPow.mL) (bs := GPow.mBytes) hP.img (by decide +kernel)) (by decide), gm, hP.gA,
      hwin zl, hwin zh, hwin zm, hG loImg (by decide) (by decide), hG hiImg (by decide) (by decide),
      hG mImg (by decide) (by decide), hdf⟩
    · exact (part_ok hpre.kMap hpre.kNw hkm1 (by omega_only [hW1, g0, g2, g3, hK])
        (by omega_only [hW1, g0, g2, g3, hK])).1
    · exact (part_ok hpre.kMap hpre.kNw hkm1 (by omega_only [hW1, g0, g2, g3, hK])
        (by omega_only [hW1, g0, g2, g3, hK])).2
    · unfold Apart; omega_only [hW1, kG, g0, g2, g3, hK]
    · rw [hsrc, hlen]
      exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [hc2]; omega_only [g0, g2, g3, hK, hs2])
        (by rw [hc2]; omega_only [g0, g2, g3, hK, hs2])).1
    · rw [hsrc, hlen]; unfold Apart; rw [hc2]; omega_only [hW1, g0, g3, hK]
    · rw [hsrc, hlen]; unfold Apart; rw [hc2]; omega_only [kG, g0, g2, g3, hK, hs2]
    · rw [hsrc, hlen, hout]; unfold Apart; rw [hc2, he]; omega_only [hso]
    · rw [hout]
      exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [he]; omega_only [g0, g2, g3, hK, ho2])
        (by rw [he]; omega_only [g0, g2, g3, hK, ho2])).1
    · rw [hout]
      exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [he]; omega_only [g0, g2, g3, hK, ho2])
        (by rw [he]; omega_only [g0, g2, g3, hK, ho2])).2
    · rw [hout]; unfold Apart; rw [he]; omega_only [hW1, g0, g3, hK]
    · rw [hout]; unfold Apart; rw [he]; omega_only [kG, g0, g2, g3, hK, ho2]
    · have := Mapped.of_bytesAt tl
      rwa [lo_len] at this
    · have := Mapped.of_bytesAt th
      rwa [hi_len] at this
  refine call_leaf hpc hfi hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hcw, hlw, -, hne, hf2, hcs, hk2, hdf2⟩ := hQ
  rw [hlen] at hcw hlw hne hf2
  rw [hout] at hcw hlw hf2
  obtain ⟨hb0, ⟨hbnw, hbfr, hbmap, hbrg⟩, hadd, hel⟩ := hne (by omega)
  have hblk : FromIterGp.blk st1.data st2.data = ptrAt st2.data.dmem (SP m + BitVec.ofNat 64 o) := by
    unfold FromIterGp.blk ptrAt; rw [hout]
  rw [hblk] at hb0 hbnw hbfr hbmap hbrg hadd hel hf2
  have hvN : NoWrap (SP m + BitVec.ofNat 64 96) 24 := by unfold NoWrap; rw [hv]; omega_only [g0, g6]
  have heN : NoWrap (SP m + BitVec.ofNat 64 o) 24 := by unfold NoWrap; rw [he]; omega_only [g0, g6, ho2]
  have hWN : NoWrap (FromIterGp.W st1.data) (stack + 296) := by unfold NoWrap; omega_only [hW1, g0, g3, g6, hK]
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  have hnb : ∀ q, InRange (ptrAt st2.data.dmem (SP m + BitVec.ofNat 64 o)) (16 * n) q →
      st1.data.dmem.get? q = none := fun q h => fresh_at hbfr h
  have hfm : ∀ q, (R m).toNat ≤ q.toNat → q.toNat < (R m).toNat + 3392 → (st1.data.dmem.get? q).isSome :=
    fun q h1 h2 => hk01 q (hfr0 q h1 h2)
  have hlvq : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q := fun q hq =>
    hadd.2 q fun e => by
      have := hbfr 0 (by omega)
      rw [BitVec.add_zero, ← e] at this
      rw [this] at hq
      exact absurd hq (by decide)
  refine (hat_move2 hsh.h (hf1.trans hf2) ?hv ?hB ?hlv).elim fun H2 hbl => ?_
  case hv =>
    intro j hj hq
    have hq' : (SP m + BitVec.ofNat 64 96 + BitVec.ofNat 64 j).toNat = (R m).toNat + 112 + j := by
      rw [sp_add, r_off hpre (by omega_only [hj])]
      omega_only []
    rcases hq with ⟨p, hp, h1, h2⟩ | hq | hq | hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      rw [hq'] at h2
      omega
    · rw [inRange_iff heN, he, hq'] at hq
      omega
    · have h1 := hfm (SP m + BitVec.ofNat 64 96 + BitVec.ofNat 64 j) (by rw [hq']; omega) (by rw [hq']; omega)
      rw [hnb _ hq] at h1
      exact absurd h1 (by decide)
    · rw [inRange_iff hbn, hq'] at hq
      omega_only [hq, kG, g0, g2, g3, hK, hj]
    · rw [inRange_iff hWN, hW1, hq'] at hq
      omega_only [hq, g0, g3, hK, hj]
  case hB =>
    intro r hr hne k hk hq
    have fb := hsh.h.2.2 r hr hne
    have hf0 := fb.fresh k hk
    have hnw := fb.nw
    unfold NoWrap at hnw
    have hq' : (r.1 + BitVec.ofNat 64 k).toNat = r.1.toNat + k := toNat_add_ofNat _ _ (by omega)
    rcases hq with ⟨p, hp, h1, h2⟩ | hq | hq | hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      have h := hfr0 (r.1 + BitVec.ofNat 64 k) (by omega_only [h1]) (by omega_only [h2])
      rw [hf0] at h
      exact absurd h (by decide)
    · rw [inRange_iff heN, he] at hq
      have h := hfr0 (r.1 + BitVec.ofNat 64 k) (by omega_only [hq]) (by omega_only [hq, ho2])
      rw [hf0] at h
      exact absurd h (by decide)
    · have h := hk1 _ (fb.map k hk)
      rw [hnb _ hq] at h
      exact absurd h (by decide)
    · have hrg := fb.rg
      unfold Apart at hrg
      rw [inRange_iff hbn, hq'] at hq
      omega_only [hq, hrg, hk]
    · rw [inRange_iff hWN, hW1] at hq
      have h : (d0.get? (r.1 + BitVec.ofNat 64 k)).isSome :=
        STKAt.mapped_in (z_d0 hpre hB) (by rw [inRange_iff g4]; omega_only [hq, g0, g2, g3, hK])
      rw [hf0] at h
      exact absurd h (by decide)
  case hlv =>
    intro r hr hne
    have fb := hsh.h.2.2 r hr hne
    have h0' := fb.map 0 fb.pos
    rw [BitVec.add_zero] at h0'
    rw [hlvq _ (hk1 _ h0'), hlv1]
  have hB2 : SB m i d0 st2 := by
    refine sb_move hpre hB (hf1.trans hf2) (fun q hq => ?_) (fun q hq => ?_) (hk01.trans hk2)
      (hdf2.trans hdf1) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl)
      (fun q hq => by rw [hlvq q (hk01 q hq), hlv1])
    · rcases hq with ⟨p, hp, h1, h2⟩ | hq | hq | hq | hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        dsimp only at h1 h2
        exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
      · rw [inRange_iff heN, he] at hq
        exact .inl (r_in_Z hpre (by omega_only [hq]) (by omega_only [hq, ho2]))
      · exact .inr (.inr (STPush.none_of_kept hk01 (hnb q hq)))
      · exact .inr (.inl hq)
      · rw [inRange_iff hWN, hW1] at hq
        exact .inl (by rw [inRange_iff g4]; omega_only [hq, g0, g2, g3, hK])
    · intro o' ho'
      have h832 : 832 ≤ o' ∧ o' + 8 ≤ 3392 := by
        simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      rcases hq with ⟨p, hp, h1, h2⟩ | hq | hq | hq | hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        dsimp only at h1 h2
        exact .inl (by omega_only [h2, h832])
      · rw [inRange_iff heN, he] at hq
        have hfar := List.all_eq_true.mp hox o' ho'
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hfar
        rcases hfar with h | h
        · exact .inr (by omega_only [hq, h])
        · exact .inl (by omega_only [hq, h])
      · exact fresh_sbO hpre hB (by omega) hbnw (fun j hj => STPush.none_of_kept hk01 (hbfr j hj)) hq o' ho'
      · rw [inRange_iff hbn] at hq
        omega_only [hq, kG, g0, g2, g3, hK, h832]
      · rw [inRange_iff hWN, hW1] at hq
        exact .inl (by omega_only [hq, h832, g0, g3, hK])
  -- The vector.
  have hcap : capAt st2.data.dmem (SP m + BitVec.ofNat 64 o) = n := by
    unfold capAt; rw [hcw, BitVec.toNat_ofNat]; omega
  have hlenA : lenAt st2.data.dmem (SP m + BitVec.ofNat 64 o) = n := by
    unfold lenAt; rw [hlw, BitVec.toNat_ofNat]; omega
  have hpH : Mapped st1.data.dmem (SP m + BitVec.ofNat 64 o) 24 :=
    (part_ok hpre.kMap hpre.kNw hkm1 (by rw [he]; omega_only [g0, g2, g3, hK, ho2])
      (by rw [he]; omega_only [g0, g2, g3, hK, ho2])).1
  have hn16 : n * 16 = 16 * n := Nat.mul_comm _ _
  have hVA : VecAt st2.data.dmem (SP m + BitVec.ofNat 64 o) 16 := by
    refine ⟨by rw [hlenA, hcap]; exact Nat.le_refl _, by rw [hcap]; omega, fun _ => ?_⟩
    rw [hcap, hn16]
    exact ⟨hb0, hadd.1, hbmap, hbnw, hbrg, apart_fresh (by omega) (by decide) hbnw hbfr hpH⟩
  have hbytes : ∀ t < n, ((st.data.dmem.get? (SP m + BitVec.ofNat 64 s + BitVec.ofNat 64 t)).getD 0).toNat =
      FromIterGp.bAt st1.data t := fun t ht => by
    have hM : Mapped st1.data.dmem (SP m + BitVec.ofNat 64 s + BitVec.ofNat 64 t) 1 := by
      have := (part_ok hpre.kMap hpre.kNw hkm1 (b := SP m + BitVec.ofNat 64 s) (n := n)
        (by rw [hc2]; omega_only [g0, g2, g3, hK, hs2]) (by rw [hc2]; omega_only [g0, g2, g3, hK, hs2])).1
      exact NewCall0SBytes.mapped_shift this (by omega)
    have e1 := NewCall0SBytes.bytes_wordN (by decide) hM
    have e2 : st1.data.dmem.get? (SP m + BitVec.ofNat 64 s + BitVec.ofNat 64 t) =
        st.data.dmem.get? (SP m + BitVec.ofNat 64 s + BitVec.ofNat 64 t) := hf1 _ fun ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      rw [sp_add, r_off hpre (by omega)] at h1 h2
      omega
    have e3 := congrArg (·.head?) e1
    simp only [bytesOf, show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.head?_cons,
      Option.some.injEq, BitVec.add_zero] at e3
    rw [← e2]
    unfold FromIterGp.bAt
    rw [hsrc, e3]
    simp only [byteOf, UInt8.toNat_ofNat']
    omega
  have hes : vecV st2.data.dmem (SP m + BitVec.ofNat 64 o) =
      expB m.dmem (bytesOf st.data.dmem (SP m + BitVec.ofNat 64 s) n) := by
    unfold vecV elV expB bytesOf
    rw [hlenA, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    have ht' := List.mem_range.mp ht
    obtain ⟨w0, w8⟩ := hel t ht'
    unfold word128 cnt
    dsimp only [Function.comp]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, w8, w0, hbytes t ht',
      glo_gpE _ (show FromIterGp.bAt st1.data t < 256 from Nat.mod_lt _ (by decide)),
      gpE_eq tl th (ImageFacts.gPow_tables hP.img).1 (ImageFacts.gPow_tables hP.img).2]
    rfl
  have hVt : VAt d0 st2.data.dmem (SP m + BitVec.ofNat 64 o)
      (expB m.dmem (bytesOf st.data.dmem (SP m + BitVec.ofNat 64 s) n)) :=
    ⟨hVA, hes, fun _ => by
      rw [hcap, hn16]
      exact ⟨by omega, hbnw, hbmap, hbrg, fun j hj => STPush.none_of_kept hk01 (hbfr j hj), hadd.1⟩⟩
  have hDs : DSep st2.data.dmem (SP m + BitVec.ofNat 64 96) (SP m + BitVec.ofNat 64 o) hs := fun x hx hne _ => by
    rw [hbl] at hx
    have fb := hsh.h.2.2 x hx hne
    rw [hcap, hn16]
    exact apart_fresh (by omega) fb.pos hbnw hbfr (fb.map.of_kept hk1)
  refine cont st2 hpc2 ⟨hB2, H2⟩ hVt hDs hcs fun q' h16 h3 hh => (hf1.trans hf2) _ fun hq => ?_
  have hq' : (R m + BitVec.ofNat 64 q').toNat = (R m).toNat + q' := r_off hpre h3
  rcases hq with ⟨p, hp, h1, h2⟩ | hq | hq | hq | hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    dsimp only at h1 h2
    omega_only [h2, hq', h16]
  · rw [inRange_iff heN, he, hq'] at hq
    omega_only [hq, hh]
  · have h1 := hfm (R m + BitVec.ofNat 64 q') (by omega_only [hq']) (by omega_only [hq', h3])
    rw [hnb _ hq] at h1
    exact absurd h1 (by decide)
  · rw [inRange_iff hbn, hq'] at hq
    omega_only [hq, kG, g0, g2, g3, hK, h3]
  · rw [inRange_iff hWN, hW1, hq'] at hq
    omega_only [hq, h16, g0, g3, hK]

end

end X86.Pilot.NewCall0SKit18
