module

public import X86.Pilot.NewCall0XKit21
public import X86.Pilot.NewCall0XKit11
public import X86.Pilot.NewCall0XSteps1
public import X86.Pilot.NewCall0XSteps5
public import X86.Pilot.NewCall0XW153
public import X86.Pilot.DRdFoldKit2

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's index entry

`X160`: the index loop at 160, the index vector with room. `from160g`: one walk of the family `w160a..d` (shift `s`,
region 1 the index vector's first `s + 1` entries): the entry `index >> 8 s` and the length `s + 1` stored, `g_pow` of
the entry's low byte (`gp_call`), back at 168 (`X168`). `from160` over the four walks.
-/

namespace X86.Pilot.NewCall0XSteps17

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.PushKit
  X86.Pilot.ADCallees X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel
  X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2
  X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XKit11 X86.Pilot.NewCall0XKit21 X86.Pilot.NewCall0XSteps1
  X86.Pilot.NewCall0XW153

@[expose] public section

theorem zext8 (x : Nat) : UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 x) = BitVec.ofNat 64 (x % 256) := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
  omega

theorem vecV_len (d : DataMem) (v : BitVec 64) : (vecV d v).length = lenAt d v := by simp [vecV, elV]

theorem in_self {a : BitVec 64} {n : Nat} (h : 0 < n) : InRange a n a := by
  unfold InRange; rw [BitVec.sub_self]; exact h

section

theorem lxIdx_len {d : DataMem} {T : BitVec 64} {s : Nat} (hs : s ≤ 4) : ((lxIdx d T).take s).length = s := by
  simp only [List.length_take, lxIdx, List.length_map, List.length_cons, List.length_nil]
  omega

theorem lxIdx_take (d : DataMem) (T : BitVec 64) {s : Nat} (hs : s < 4) :
    (lxIdx d T).take (s + 1) = (lxIdx d T).take s ++ [0#64 ++ BitVec.ofNat 64 (idxN d T >>> (8 * s))] := by
  obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  all_goals rfl

variable [XHost]

theorem lxWin_len {d : DataMem} {T : BitVec 64} {s : Nat} (hs : s ≤ 4) : ((lxWin d T).take s).length = s := by
  simp only [List.length_take, lxWin, List.length_map, List.length_cons, List.length_nil]
  omega

theorem lxWin_take (d : DataMem) (T : BitVec 64) {s : Nat} (hs : s < 4) :
    (lxWin d T).take (s + 1) = (lxWin d T).take s ++ [cnt d (idxN d T >>> (8 * s) % 256)] := by
  obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  all_goals rfl

end

variable [AllocModel] [XHost]

/-- **At 160** at shift `s`: as at 153, the index vector with room, R13 its capacity, R14 its block. -/
structure X160 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (s : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 160)
  xb : XB m i d0 st
  lt : s < 4
  ws : WordsAt st.data.dmem (SP m) (tbT m i)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (8 * s)
  r13 : st.data.regs.get64 .r13 = word st.data.dmem (SP m + BitVec.ofNat 64 848)
  r14 : st.data.regs.get64 .r14 = word st.data.dmem (SP m + BitVec.ofNat 64 856)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 s
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (idxN m.dmem (xT m i))
  vi : VAt d0 st.data.dmem (SP m + BitVec.ofNat 64 848) ((lxIdx m.dmem (xT m i)).take s)
  room : s < capAt st.data.dmem (SP m + BitVec.ofNat 64 848)
  vw : VAt d0 st.data.dmem (SP m + BitVec.ofNat 64 824) ((lxWin m.dmem (xT m i)).take s)
  vfit : capAt st.data.dmem (SP m + BitVec.ofNat 64 848) < 2 ^ 32 ∧
    capAt st.data.dmem (SP m + BitVec.ofNat 64 824) < 2 ^ 32
  vsep : VSep st.data.dmem (SP m + BitVec.ofNat 64 848) (SP m + BitVec.ofNat 64 824)

/-- **From 160 to 168**, one walk of the family. -/
theorem from160g {k : Nat} (hp : Placed code k)
    (hgp : Spec (Labels.label X86.Code.F.Field_g_pow.sym) GPow.Pre GPow.Post) {s : Nat} {S : SState}
    (hw : run code jumps cuts 160 (I160 s) = some [⟨[], S, .call X86.Code.F.Field_g_pow.sym 168⟩])
    (hok : ok160 S s = true) {m : MachineData} (hpre : Pre m) (hx : PX m) {i : Nat} {d0 : DataMem}
    (h0 : M0 m i d0) {st : MachineState} (hX : X160 k m i d0 s st) : Eventually (stepX) (X168 k m i d0 s) st := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hB := hX.xb
  have hs := hX.lt
  have hr := hX.room
  have he32 : idxN m.dmem (xT m i) < 2 ^ 32 := Nat.mod_lt _ (by decide)
  obtain ⟨hVi, hesi, hFi⟩ := hX.vi
  have hlen : lenAt st.data.dmem (SP m + BitVec.ofNat 64 848) = s := by
    have := congrArg List.length hesi
    rwa [vecV_len, lxIdx_len (by omega)] at this
  obtain ⟨P, hP⟩ : ∃ P, ptrAt st.data.dmem (SP m + BitVec.ofNat 64 848) = P := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, capAt st.data.dmem (SP m + BitVec.ofNat 64 848) = c := ⟨_, rfl⟩
  rw [hc] at hr
  have fbi := hFi (by omega)
  rw [hP, hc] at fbi
  have hsc : 16 * (s + 1) ≤ c * 16 := by omega
  obtain ⟨hmR, hnR⟩ := mapR hpre hB.cf.kept
  have aZ : Apart P (c * 16) (Z m) (stack + KS + 8) :=
    apart_fresh fbi.pos (by omega_only []) fbi.nw fbi.fresh (z_d0 hpre hB)
  have aRP : Apart (R m) 3392 P (16 * (s + 1)) :=
    ((apart_fresh fbi.pos (by decide) fbi.nw fbi.fresh (mapR hpre hB.k0).1).symm).mono (Nat.le_refl _) hsc
  have fnw := fbi.nw
  unfold NoWrap at fnw
  unfold Apart at aZ
  have aRP' := aRP
  unfold Apart at aRP'
  have rgP := fbi.rg
  unfold Apart at rgP
  have kG := hpre.kG
  unfold Apart at kG
  have hbnw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbnw
  let E := Env.ofMachine st.data [(R m, 3392), (P, 16 * (s + 1))] (fun _ => 0) (Host.addrOf (k + 168)).toBitVec
  have hwf : E.WF :=
    Env.wf_of ⟨⟨hmR, hnR⟩, ⟨fbi.map.mono hsc, fbi.nw.mono hsc⟩, trivial⟩ (List.pairwise_pair.mpr aRP)
  have hr14 : st.data.regs.get64 .r14 = P := by
    rw [hX.r14, ← hP]
    unfold ptrAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hm : Match E (I160 s) st.data := by
    have h0' : Match E (init [3392, 16 * (s + 1)] [(.r12, .lit (8 * s)), (.r14, .ptr 1 0), (.rsp, .ptr 0 16)])
        st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.r12,
        hr14.trans ((BitVec.add_zero P).symm.trans (eval_ptr rfl 0).symm), hB.rsp.trans (eval_ptr rfl 16).symm,
        trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  unfold ok160 at hok
  ok_split hok with kp r12 r14 r15 rdi rsp ra l880 le0 le8 ww rg
  walk_open hp hw hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8 := (reg_of hm1 rsp).trans (eval_ptr rfl 8)
  have hrdi1 : reg st1.data .rdi = BitVec.ofNat 64 (idxN m.dmem (xT m i) >>> (8 * s) % 256) := by
    refine (reg_of hm1 rdi).trans ?_
    show UnOp.apply (.zext .W8) .W32 (BinOp.apply .shr .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 (8 * s))) = _
    rw [hX.rbp, shr_nat (by omega_only [he32]) (by omega), zext8]
  -- The walk's writes: the return address, the length, the entry.
  have hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ((R m).toNat + 8 ≤ q.toNat ∧ q.toNat < (R m).toNat + 16) ∨
      ((R m).toNat + 880 ≤ q.toNat ∧ q.toNat < (R m).toNat + 888) ∨
      (P.toNat + 16 * s ≤ q.toNat ∧ q.toNat < P.toNat + (16 * s + 16)) :=
    (hm1.sameOutside_within hwf ww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inl ⟨h1, h2⟩
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr (.inl ⟨h1, h2⟩)
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr (.inr ⟨h1, h2⟩)
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_congr fun j hj => hf1 _ fun hy => by
    have e : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := toNat_add_ofNat _ _ (by omega_only [hbnw, hj])
    dsimp only at hy
    rw [e] at hy
    rcases hy with hy | hy | hy
    · omega_only [hy, kG, g0, g2, g3, hK, hj]
    · omega_only [hy, kG, g0, g2, g3, hK, hj]
    · omega_only [hy, rgP, hj, hsc]
  have hinP : ∀ q, P.toNat + 16 * s ≤ q.toNat → q.toNat < P.toNat + (16 * s + 16) → InRange P (c * 16) q :=
    fun q h1 h2 => by rw [inRange_iff fbi.nw]; omega_only [h1, h2, hsc]
  have hB1 : XB m i d0 (vst st st1) := by
    refine xb_vst hpre hB hf1 (fun q hq => ?_) (fun q hq o ho => ?_) (hm1.kept hwf) hm1.df fun q _ => by rw [hlv1]
    · rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
      · exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
      · exact .inr (.inr (fresh_at fbi.fresh (hinP q h1 h2)))
    · have h832 : (o = 832 ∨ 1072 ≤ o) ∧ o + 8 ≤ 3392 := by
        simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl (by omega_only [h2, h832])
      · omega_only [h1, h2, h832]
      · exact fresh_xbO hpre hB fbi.pos fbi.nw fbi.fresh (hinP q h1 h2) o ho
  refine NewCall0XKit20.gp_call hgp hpre hx h0 hB1 (st1 := st1) (lim := []) (SameOutside.refl _ _) (by decide)
    (Kept.refl _) rfl hsp1 hpc1 fun st2 hpc2 hB2 hcs hfn hlv2 hrax => .done _ ?_
  have hrq : ∀ {o : Nat}, o < 3392 → (R m + BitVec.ofNat 64 o).toNat = (R m).toNat + o := fun h => r_off hpre h
  -- The frame outside the length, the block outside the entry: as at 160.
  have hkf : ∀ o, 16 ≤ o → o < 3392 → (o < 880 ∨ 888 ≤ o) →
      st2.data.dmem.get? (R m + BitVec.ofNat 64 o) = st.data.dmem.get? (R m + BitVec.ofNat 64 o) := fun o h1 h2 h3 => by
    have e := hrq h2
    refine (hfn _ fun h => by dsimp only at h; rw [e] at h; omega_only [h, h1]).trans (hf1 _ fun h => ?_)
    dsimp only at h
    rw [e] at h
    rcases h with h | h | h
    · omega_only [h, h1]
    · omega_only [h, h3]
    · omega_only [h, aRP', h2]
  have hkP : ∀ j, j < c * 16 → (j < 16 * s ∨ 16 * s + 16 ≤ j) →
      st2.data.dmem.get? (P + BitVec.ofNat 64 j) = st.data.dmem.get? (P + BitVec.ofNat 64 j) := fun j h1 h2 => by
    have e : (P + BitVec.ofNat 64 j).toNat = P.toNat + j := toNat_add_ofNat _ _ (by omega_only [fnw, h1])
    refine (hfn _ fun h => by dsimp only at h; rw [e] at h; omega_only [h, aZ, h1, g0, g2, g3, hK]).trans
      (hf1 _ fun h => ?_)
    dsimp only at h
    rw [e] at h
    rcases h with h | h | h
    · omega_only [h, aZ, h1, g0, g2, g3, hK]
    · omega_only [h, aZ, h1, g0, g2, g3, hK]
    · omega_only [h, h2]
  have hP1 : ∀ j, 16 * s ≤ j → j < 16 * s + 16 →
      st2.data.dmem.get? (P + BitVec.ofNat 64 j) = st1.data.dmem.get? (P + BitVec.ofNat 64 j) := fun j h1 h2 => by
    have e : (P + BitVec.ofNat 64 j).toNat = P.toNat + j := toNat_add_ofNat _ _ (by omega_only [fnw, h2, hsc])
    exact hfn _ fun h => by dsimp only at h; rw [e] at h; omega_only [h, aZ, h2, hsc, g0, g2, g3, hK]
  have hwk : ∀ o, o + 8 ≤ 864 ∨ 872 ≤ o → o + 8 ≤ 3376 →
      word st2.data.dmem (SP m + BitVec.ofNat 64 o) = word st.data.dmem (SP m + BitVec.ofNat 64 o) :=
    fun o h2 h3 => word_congr fun j hj => by
      rw [sp_add]
      exact hkf _ (by omega) (by omega) (by omega)
  have hcap2 : capAt st2.data.dmem (SP m + BitVec.ofNat 64 848) = c := by
    rw [← hc]; unfold capAt; rw [hwk 848 (by decide) (by decide)]
  have hptr2 : ptrAt st2.data.dmem (SP m + BitVec.ofNat 64 848) = P := by
    rw [← hP]; unfold ptrAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hwk 856 (by decide) (by decide)
  have hlen2 : lenAt st2.data.dmem (SP m + BitVec.ofNat 64 848) = s + 1 := by
    unfold lenAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have e1 : word st2.data.dmem (SP m + BitVec.ofNat 64 (848 + 16)) =
        word st1.data.dmem (SP m + BitVec.ofNat 64 (848 + 16)) := word_congr fun j hj => by
      rw [sp_add]
      exact hfn _ fun h => by dsimp only at h; rw [hrq (by omega)] at h; omega_only [h]
    rw [e1, sp_r, hm1.word hwf (r := 0) (o := 16 + (848 + 16)) (sz := 3392) (by rw [rg]; rfl) rfl (by omega), l880]
    show (BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1)).toNat = _
    rw [hX.r15, NewCall0XSteps5.add_lit, BitVec.toNat_ofNat]
    omega
  -- The entry.
  have hent : word128 st2.data.dmem (P + BitVec.ofNat 64 (16 * s)) =
      0#64 ++ BitVec.ofNat 64 (idxN m.dmem (xT m i) >>> (8 * s)) := by
    rw [word128_congr (d := st1.data.dmem) fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hP1 _ (by omega) (by omega)]
    unfold word128
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      hm1.word hwf (r := 1) (o := 16 * s + 8) (sz := 16 * (s + 1)) (by rw [rg]; rfl) rfl (by omega), le8,
      hm1.word hwf (r := 1) (o := 16 * s) (sz := 16 * (s + 1)) (by rw [rg]; rfl) rfl (by omega), le0]
    show BitVec.ofNat 64 0 ++ BinOp.apply .shr .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 (8 * s)) =
      0#64 ++ BitVec.ofNat 64 (idxN m.dmem (xT m i) >>> (8 * s))
    rw [hX.rbp, shr_nat (by omega_only [he32]) (by omega)]
  have hlvP : live st2.data.dmem P = live st.data.dmem P := by rw [hlv2, hlv1]
  have hVi2 : VAt d0 st2.data.dmem (SP m + BitVec.ofNat 64 848) ((lxIdx m.dmem (xT m i)).take (s + 1)) := by
    obtain ⟨o1, o2, -, -, o5, o6⟩ := hVi.own (by omega)
    rw [hP] at o1
    rw [hP, hc] at o2 o5 o6
    have hmap : Mapped st2.data.dmem P (c * 16) := fun j hj => by
      by_cases hj' : j < 16 * s ∨ 16 * s + 16 ≤ j
      · rw [hkP j hj hj']; exact fbi.map j hj
      · rw [hP1 j (by omega) (by omega)]; exact hm1.kept hwf _ (fbi.map j hj)
    refine ⟨⟨by rw [hlen2, hcap2]; omega, by rw [hcap2, ← hc]; exact hVi.capOk, fun _ => ?_⟩, ?_, fun _ => ?_⟩
    · rw [hcap2, hptr2, hlvP]
      exact ⟨o1, o2, hmap, fbi.nw, o5, o6⟩
    · have hk : elV st2.data.dmem P s = vecV st.data.dmem (SP m + BitVec.ofNat 64 848) := by
        unfold vecV
        rw [hP, hlen]
        exact DRd.F2.elV_keep fun j hj => hkP j (by omega) (.inl hj)
      unfold vecV
      rw [hptr2, hlen2, DRd.F2.elV_snoc, hent, lxIdx_take _ _ hs, ← hesi, hk]
    · rw [hcap2, hptr2]
      exact ⟨fbi.pos, fbi.nw, hmap, fbi.rg, fbi.fresh, by rw [hlvP]; exact fbi.lv⟩
  -- The windows vector, kept.
  have hww : ∀ k < 24, ¬((((R m).toNat + 8 ≤ (SP m + BitVec.ofNat 64 824 + BitVec.ofNat 64 k).toNat ∧
      (SP m + BitVec.ofNat 64 824 + BitVec.ofNat 64 k).toNat < (R m).toNat + 16) ∨
      ((R m).toNat + 880 ≤ (SP m + BitVec.ofNat 64 824 + BitVec.ofNat 64 k).toNat ∧
        (SP m + BitVec.ofNat 64 824 + BitVec.ofNat 64 k).toNat < (R m).toNat + 888) ∨
      (P.toNat + 16 * s ≤ (SP m + BitVec.ofNat 64 824 + BitVec.ofNat 64 k).toNat ∧
        (SP m + BitVec.ofNat 64 824 + BitVec.ofNat 64 k).toNat < P.toNat + (16 * s + 16))) ∨
      ((R m).toNat - 96 ≤ (SP m + BitVec.ofNat 64 824 + BitVec.ofNat 64 k).toNat ∧
        (SP m + BitVec.ofNat 64 824 + BitVec.ofNat 64 k).toNat < (R m).toNat + 8)) := fun j hj h => by
    rw [sp_add, hrq (by omega)] at h
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · omega_only [h1, h2, hj]
    · omega_only [h1, h2, hj]
    · omega_only [h1, h2, aRP', hj]
    · omega_only [h1, h2]
  have hwY : ∀ q, ((((R m).toNat + 8 ≤ q.toNat ∧ q.toNat < (R m).toNat + 16) ∨
      ((R m).toNat + 880 ≤ q.toNat ∧ q.toNat < (R m).toNat + 888) ∨
      (P.toNat + 16 * s ≤ q.toNat ∧ q.toNat < P.toNat + (16 * s + 16))) ∨
      ((R m).toNat - 96 ≤ q.toNat ∧ q.toNat < (R m).toNat + 8)) →
      InRange (Z m) (stack + KS + 8) q ∨ InRange (P, 16 * (s + 1)).1 (P, 16 * (s + 1)).2 q := fun q hq => by
    rcases hq with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
    · exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
    · exact .inr (by rw [inRange_iff (fbi.nw.mono hsc)]; omega_only [h1, h2])
    · exact .inl (by rw [inRange_iff g4]; omega_only [h1, h2, g0, g2, g3, hK])
  have hwX : capAt st.data.dmem (SP m + BitVec.ofNat 64 824) ≠ 0 → (P, 16 * (s + 1)).2 ≠ 0 →
      Apart (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 824)) (capAt st.data.dmem (SP m + BitVec.ofNat 64 824) * 16)
        (P, 16 * (s + 1)).1 (P, 16 * (s + 1)).2 := fun h1 _ => by
    have := hX.vsep (by rw [hc]; omega) h1
    rw [hP, hc] at this
    exact this.symm.mono (Nat.le_refl _) hsc
  obtain ⟨hVw2, hpw2, hcw2⟩ := vat_keepY hpre hB (hf1.trans hfn) hX.vw hww (fbi.nw.mono hsc) hwY hwX
    (fun _ => by rw [hlv2, hlv1])
  have hw848 : word st2.data.dmem (SP m + BitVec.ofNat 64 848) = word st.data.dmem (SP m + BitVec.ofNat 64 848) :=
    hwk 848 (by decide) (by decide)
  have hw856 : word st2.data.dmem (SP m + BitVec.ofNat 64 856) = P := by
    rw [← hptr2]; unfold ptrAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨hpc2, hB2, hs, ws_keep hX.ws fun p hp j hj => ?_, ?_, (hcs .r12 rfl).trans (reg_of hm1 r12),
    (hcs .r13 rfl).trans ((reg_all hm1 kp (q := .r13) (by simp)).trans (hX.r13.trans hw848.symm)),
    (hcs .r14 rfl).trans ((reg_of hm1 r14).trans ((eval_ptr rfl 0).trans ((BitVec.add_zero P).trans hw856.symm))),
    (hcs .r15 rfl).trans ((reg_of hm1 r15).trans ?_), hVi2, hVw2,
    ⟨by rw [hcap2, ← hc]; exact hX.vfit.1, by rw [hcw2]; exact hX.vfit.2⟩, fun h1 h2 => ?_⟩
  · have hp1 : p.1 = 16 ∨ p.1 = 24 := by
      simp only [tbT, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp
    exact hkf _ (by omega) (by omega) (by omega)
  · show 0#64 ++ reg st2.data .rax = cnt m.dmem (idxN m.dmem (xT m i) >>> (8 * s) % 256)
    rw [hrax, hrdi1]
    rfl
  · show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
    rw [hX.r15, NewCall0XSteps5.add_lit]
  · rw [hcap2] at h1
    rw [hcw2] at h2
    rw [hcap2, hptr2, hcw2, hpw2]
    have := hX.vsep (by rw [hc]; exact h1) h2
    rwa [hP, hc] at this

end

end X86.Pilot.NewCall0XSteps17
