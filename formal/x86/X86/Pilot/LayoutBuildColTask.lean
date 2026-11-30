module

public import X86.Pilot.LayoutBuildColMid

/-!
# `cpu::layout::build`: a column's chunk pushed to a task (`colTask`, `ColOk`)

`LayoutBuildGenWalks.w472` from `AtIk i` (region 1 task `i`'s vector header, region 2 its entry `c`): `grow_one`
refuted (`c < tw`, the capacity), the chunk `(chunkP, chunkN)` pushed (`afterPush`), on to task `i + 1` or back to
the column loop at `c + 1`. `colOk`: `colPick`, `colMid` and the tasks' loop.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- The tasks' loop's environment. -/
def E472 (m d : MachineData) (T : BitVec 64) (vp : Nat → BitVec 64) (c i : Nat) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(B0 m, 760), (T + BitVec.ofNat 64 (24 * i), 24), (vp i + BitVec.ofNat 64 (16 * c), 16)]
    (fun _ => 0) ret

/-- The regions of `E472` as numbers: the slot, the entry, apart from the frame and each other. -/
structure R472 (m : MachineData) (T : BitVec 64) (vp : Nat → BitVec 64) (c i N w : Nat) : Prop where
  sT : (T + BitVec.ofNat 64 (24 * i)).toNat = T.toNat + 24 * i
  sV : (vp i + BitVec.ofNat 64 (16 * c)).toNat = (vp i).toNat + 16 * c
  nT : T.toNat + 24 * N ≤ 2 ^ 64
  nV : (vp i).toNat + 16 * w ≤ 2 ^ 64
  aT : T.toNat + 24 * N ≤ (B0 m).toNat ∨ (B0 m).toNat + 760 ≤ T.toNat
  aV : (vp i).toNat + 16 * w ≤ (B0 m).toNat ∨ (B0 m).toNat + 760 ≤ (vp i).toNat
  aTV : T.toNat + 24 * N ≤ (vp i).toNat ∨ (vp i).toNat + 16 * w ≤ T.toNat

theorem r472 {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {T : BitVec 64} {vp : Nat → BitVec 64} {L : List (Nat × BitVec 64)}
    {done : Nat → Prop} {d : MachineData}
    (hT : TS D V m B t Pd pcap ((T, 24 * nT m t) :: vecs vp (nT m t) (tw t)) L done d) {c i : Nat}
    (hi : i < nT m t) (hc : c < tw t) :
    R472 m T vp c i (nT m t) (tw t) ∧ Mapped d.dmem (T + BitVec.ofNat 64 (24 * i)) 24 ∧
      Mapped d.dmem (vp i + BitVec.ofNat 64 (16 * c)) 16 ∧ Own m d.dmem (vp i) (16 * tw t) := by
  obtain ⟨b0m, -, -⟩ := reg0 h
  obtain ⟨sm, snw, se, sap, -⟩ := slot_facts h hT (T := T) (n := nT m t) (by simp) hi
  have vO := hT.xo (vp i, 16 * tw t) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_vecs hi)))
  obtain ⟨-, -, vm, vnw, -, vnone⟩ := vO.2 (by simp only; omega)
  dsimp only at vm vnw vnone
  have ap := fApart vnone vnw b0m (by omega) (by decide)
  have dj := hT.xd
  rw [ts_split] at dj
  have aTV := vecs_apartT dj hi (by omega) (by omega)
  unfold NoWrap at vnw
  unfold Apart at ap aTV
  exact ⟨⟨se, toNat_add_ofNat _ _ (by omega), snw, vnw, sap, ap, aTV⟩, sm, vm.shift (by omega), vO⟩

/-- **After a chunk's push** to task `i`: `TS` kept, the chunk pushed to the tasks to `i`. -/
theorem afterPush {D k : Nat} {TP : MachineData → Prop} {V : Vals} {m : MachineData} {B : Bufs} {t : Nat}
    {Pd : BitVec 64} {pcap : Nat} {T : BitVec 64} {vp : Nat → BitVec 64} {c i : Nat} {st : MachineState}
    (h : Pre D TP m) (hA : AtIk D V k m B t Pd pcap T vp c i st) {S : SState} {ret : BitVec 64}
    (hww : writesWithin S [(1, 16, 24), (2, 0, 16)] = true) (hrg1 : S.regions[1]? = some 24)
    (hrg2 : S.regions[2]? = some 16) {d1 : MachineData} (hm1 : Match (E472 m st.data T vp c i ret) S d1)
    (m16 : (loadSym S.mem 1 16 8).eval (E472 m st.data T vp c i ret) = BitVec.ofNat 64 (c + 1))
    (m0 : (loadSym S.mem 2 0 8).eval (E472 m st.data T vp c i ret) = chunkP m B t c i)
    (m8 : (loadSym S.mem 2 8 8).eval (E472 m st.data T vp c i ret) = BitVec.ofNat 64 (chunkN m t i)) :
    TS D V m B t Pd pcap ((T, 24 * nT m t) :: vecs vp (nT m t) (tw t)) (LK m B t T c) (DoneB t) d1 ∧
      TasksI m B t T vp c (i + 1) d1.dmem := by
  obtain ⟨b0m, b0n, b0g⟩ := reg0 h
  have hT := hA.ts
  have hk0 := hT.bd.cf.kept
  have hi := hA.ilt
  have hc := hA.clt
  have tw7 := (tw_fin ⟨t, hT.t6⟩).1
  obtain ⟨R, sm, vm, vO⟩ := r472 h hT hi hc
  obtain ⟨sT, sV, nT', nV, aT, aV, aTV⟩ := R
  have tO := hT.xo (T, 24 * nT m t) (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨-, -, -, -, tg, -⟩ := tO.2 (by simp only; omega)
  obtain ⟨-, -, -, -, vg, -⟩ := vO.2 (by omega)
  dsimp only at tg
  have nb := b0n
  unfold NoWrap at nb
  have bn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at bn
  unfold Apart at tg vg b0g
  have hwf : (E472 m st.data T vp c i ret).WF := by
    env_with [⟨b0m.of_kept hk0, b0n⟩, ⟨sm, by unfold NoWrap; omega⟩, ⟨vm, by unfold NoWrap; omega⟩]
      [sT, sV, nT', nV, aT, aV, aTV, nb, hi, hc] using [E472]
  have hf := hm1.sameOutside_within hwf hww
  have cls : ∀ a : BitVec 64, (∃ p ∈ [(1, 16, 24), (2, 0, 16)], ∃ b sz,
      (E472 m st.data T vp c i ret).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) →
      (T.toNat + 24 * i + 16 ≤ a.toNat ∧ a.toNat < T.toNat + 24 * i + 24) ∨
        ((vp i).toNat + 16 * c ≤ a.toNat ∧ a.toNat < (vp i).toNat + 16 * c + 16) := by
    rintro a ⟨p, hp, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [E472, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [sT] at h1 h2
      exact .inl ⟨by omega, by omega⟩
    · simp only [E472, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [sV] at h1 h2
      exact .inr ⟨by omega, by omega⟩
  have inT : ∀ a : BitVec 64, T.toNat + 24 * i + 16 ≤ a.toNat ∧ a.toNat < T.toNat + 24 * i + 24 →
      InRange T (24 * nT m t) a := fun a ha => by rw [inRange_iff (by omega)]; omega
  have inV : ∀ a : BitVec 64, (vp i).toNat + 16 * c ≤ a.toNat ∧ a.toNat < (vp i).toNat + 16 * c + 16 →
      InRange (vp i) (16 * tw t) a := fun a ha => by rw [inRange_iff (by omega)]; omega
  have hl : ∀ q, live d1.dmem q = live st.data.dmem q := live_eq hf fun j hj hx => by
    have e : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := toNat_add_ofNat _ _ (by omega)
    rcases cls _ hx with hx | hx <;> rw [e] at hx <;> omega
  have kp : Keep D m d1.dmem := ⟨(hT.bd.kp.fr.trans hf).mono fun a ha => ha.elim id fun hx => by
      rcases cls a hx with hx | hx
      · exact .inr (.inr (tO.none (inT a hx)))
      · exact .inr (.inr (vO.none (inV a hx))), fun q hq => (hl q).trans (hT.bd.kp.lv q hq)⟩
  have cfx : CallFrame m (F m) (ws m ++ (fws m B ++ LT m t Pd pcap ++ LK m B t T c)) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hT.bd.cf.words p) (hT.fw p), hT.bd.cf.df, hk0⟩
  have cf1 := cfW2 (st := ⟨d1, 0⟩) cfx hm1 hwf hww rfl (by simp [wordsAvoid, sh, ws, fws, LT, LK, LCt])
    (fun q hq _ b sz' hb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;>
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨-, rfl⟩ := hb
      decide)
  have ord1 : OrdAt t d1.dmem (F m) := hT.ordAt.keep fun o ho => hf _ fun hx => by
    have eo : (F m + BitVec.ofNat 64 o).toNat = (B0 m).toNat + (o + 8) := by
      rw [f_b0, toNat_add_ofNat _ _ (by omega)]
    rcases cls _ hx with hx | hx <;> rw [eo] at hx <;> omega
  have ts1 := TS.keep h hT ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ (hm1.kept hwf) hf
    (fun a hx => by
      rcases cls a hx with hx | hx
      · exact .inr (.inr (.inr ⟨_, List.mem_cons_self, inT a hx⟩))
      · exact .inr (.inr (.inr ⟨_, List.mem_cons_of_mem _ (mem_vecs hi), inV a hx⟩))) (fun b _ _ => hl _) kp
    (fun p hp => cf1.words p (List.mem_append_right _ hp)) ord1
  refine ⟨ts1, fun i' hi' => ?_⟩
  -- A word outside the push is kept.
  have kw : ∀ a : BitVec 64, (∀ j < 8, ¬((T.toNat + 24 * i + 16 ≤ (a + BitVec.ofNat 64 j).toNat ∧
      (a + BitVec.ofNat 64 j).toNat < T.toNat + 24 * i + 24) ∨ ((vp i).toNat + 16 * c ≤
        (a + BitVec.ofNat 64 j).toNat ∧ (a + BitVec.ofNat 64 j).toNat < (vp i).toNat + 16 * c + 16))) →
      word d1.dmem a = word st.data.dmem a := fun a ha => hf.word fun j hj hx => ha j hj (cls _ hx)
  have vO' := hT.xo (vp i', 16 * tw t) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_vecs hi')))
  obtain ⟨-, -, -, vnw', -, -⟩ := vO'.2 (by omega)
  dsimp only at vnw'
  unfold NoWrap at vnw'
  have dj := hT.xd
  rw [ts_split] at dj
  have aTV' := vecs_apartT dj hi' (by omega) (by omega)
  unfold Apart at aTV'
  have aVV : i' ≠ i → (vp i').toNat + 16 * tw t ≤ (vp i).toNat ∨ (vp i).toNat + 16 * tw t ≤ (vp i').toNat :=
    fun hne => by have := vecs_apart dj hi' hi hne (by omega); unfold Apart at this; exact this
  have eT : ∀ o, o < 24 * nT m t → (T + BitVec.ofNat 64 o).toNat = T.toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega)
  have eV : ∀ o, o < 16 * tw t → (vp i' + BitVec.ofNat 64 o).toNat = (vp i').toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega)
  have kT : ∀ o, o + 8 ≤ 24 → (i' = i → o + 8 ≤ 16) → word d1.dmem (T + BitVec.ofNat 64 (24 * i' + o)) =
      word st.data.dmem (T + BitVec.ofNat 64 (24 * i' + o)) := fun o ho hn => kw _ fun j hj hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, eT _ (by omega)] at hx
    rcases hx with hx | hx
    · rcases Nat.lt_or_ge i' i with h' | h'
      · omega
      · rcases Nat.lt_or_ge i i' with h'' | h''
        · omega
        · have := hn (by omega)
          omega
    · omega
  have kV : ∀ o, o + 8 ≤ 16 * tw t → (i' = i → o + 8 ≤ 16 * c ∨ 16 * c + 16 ≤ o) →
      word d1.dmem (vp i' + BitVec.ofNat 64 o) = word st.data.dmem (vp i' + BitVec.ofNat 64 o) := fun o ho hn =>
    kw _ fun j hj hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, eV _ (by omega)] at hx
      rcases hx with hx | hx
      · omega
      · by_cases e : i' = i
        · subst e
          have := hn rfl
          omega
        · have := aVV e
          omega
  obtain ⟨h1, h2, h3, h4⟩ := hA.tasks i' hi'
  by_cases e : i' = i
  · subst e
    simp only [Nat.lt_irrefl, ↓reduceIte] at h3 h4
    simp only [Nat.lt_succ_self, ↓reduceIte]
    have sw : ∀ (r o sz : Nat) (b : BitVec 64), S.regions[r]? = some sz →
        (E472 m st.data T vp c i' ret).regions[r]? = some (b, sz) → o + 8 ≤ sz →
        word d1.dmem (b + BitVec.ofNat 64 o) = (loadSym S.mem r o 8).eval (E472 m st.data T vp c i' ret) :=
      fun r o sz b h1 h2 h3 => Sym.Match.word hm1 hwf h1 h2 h3
    refine ⟨?_, ?_, ?_, fun c' hc' => ?_⟩
    · rw [show 24 * i' = 24 * i' + 0 from rfl, kT 0 (by decide) (fun _ => by decide)]
      exact h1
    · rw [kT 8 (by decide) (fun _ => by decide)]
      exact h2
    · rw [show T + BitVec.ofNat 64 (24 * i' + 16) = T + BitVec.ofNat 64 (24 * i') + BitVec.ofNat 64 16 by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add], sw 1 16 24 _ hrg1 rfl (by decide), m16]
    · by_cases ec : c' = c
      · subst ec
        refine ⟨?_, ?_⟩
        · rw [show vp i' + BitVec.ofNat 64 (16 * c') = vp i' + BitVec.ofNat 64 (16 * c') + BitVec.ofNat 64 0 by
            rw [BitVec.add_zero], sw 2 0 16 _ hrg2 rfl (by decide), m0]
        · rw [show vp i' + BitVec.ofNat 64 (16 * c' + 8) = vp i' + BitVec.ofNat 64 (16 * c') + BitVec.ofNat 64 8 by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add], sw 2 8 16 _ hrg2 rfl (by decide), m8]
      · obtain ⟨g1, g2⟩ := h4 c' (by omega)
        exact ⟨(kV _ (by omega) fun _ => by omega).trans g1, (kV _ (by omega) fun _ => by omega).trans g2⟩
  · have hlt : (i' < i + 1) = (i' < i) := propext ⟨fun h => by omega, fun h => by omega⟩
    simp only [hlt]
    refine ⟨?_, ?_, ?_, fun c' hc' => ?_⟩
    · rw [show 24 * i' = 24 * i' + 0 from rfl, kT 0 (by decide) (fun h => absurd h e)]
      exact h1
    · rw [kT 8 (by decide) (fun h => absurd h e)]
      exact h2
    · rw [kT 16 (by decide) (fun h => absurd h e)]
      exact h3
    · obtain ⟨g1, g2⟩ := h4 c' hc'
      have hc'' : c' < tw t := by split at hc' <;> omega
      exact ⟨(kV _ (by omega) fun h => absurd h e).trans g1, (kV _ (by omega) fun h => absurd h e).trans g2⟩

/-- `TS` over fewer frame words. -/
theorem TS.sub {D : Nat} {V : Vals} {m : MachineData} {B : Bufs} {t : Nat} {Pd : BitVec 64} {pcap : Nat}
    {xs : List (BitVec 64 × Nat)} {L L' : List (Nat × BitVec 64)} {done : Nat → Prop} {d : MachineData}
    (hT : TS D V m B t Pd pcap xs L done d) (hs : ∀ p ∈ L', p ∈ L) : TS D V m B t Pd pcap xs L' done d :=
  ⟨hT.t6, fun p hp => hT.fw p (by
    rcases List.mem_append.mp hp with hp | hp
    · exact List.mem_append_left _ hp
    · exact List.mem_append_right _ (hs p hp)), hT.order, hT.tb, hT.out, hT.cols, hT.bd, hT.pcB, hT.pad, hT.xo,
    hT.xd⟩

omit [AllocModel] [XHost] in
theorem minN (x : Nat) (hx : x < 2 ^ 64) :
    (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 4096) = true then BitVec.ofNat 64 x
      else BitVec.ofNat 64 4096) = BitVec.ofNat 64 (min 4096 x) := by
  rw [ultN hx (by decide)]
  by_cases h : x < 4096
  · simp only [h, decide_true, ↓reduceIte]
    rw [Nat.min_eq_right (by omega)]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.min_eq_left (by omega)]

/-- **A chunk pushed to task `i`**: `w472` from `AtIk i`, on to task `i + 1` or back to the columns at `c + 1`. -/
theorem colTask {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) {m : MachineData} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {T : BitVec 64} {vp : Nat → BitVec 64} {c i : Nat} {st : MachineState}
    (h : Pre D TP m) (hA : AtIk D V k m B t Pd pcap T vp c i st) :
    Eventually stepX (fun st' => (i + 1 < nT m t ∧ AtIk D V k m B t Pd pcap T vp c (i + 1) st') ∨
      (i + 1 = nT m t ∧ AtC D V k m B t Pd pcap T vp (c + 1) st')) st := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hT := hA.ts
  have hk0 := hT.bd.cf.kept
  have hi := hA.ilt
  have hc := hA.clt
  have tw7 := (tw_fin ⟨t, hT.t6⟩).1
  have hht := ht_le (m := m) (t := t)
  have hnT : nT m t = (ht m t + 4095) / 4096 := by unfold nT nChunks chunk; rfl
  obtain ⟨R, sm, vm, vO⟩ := r472 h hT hi hc
  obtain ⟨sT, sV, nT', nV, aT, aV, aTV⟩ := R
  have nb := b0n
  unfold NoWrap at nb
  let E := E472 m st.data T vp c i (Host.addrOf (k + 482)).toBitVec
  have hwf : E.WF := by
    env_with [⟨b0m.of_kept hk0, b0n⟩, ⟨sm, by unfold NoWrap; omega⟩, ⟨vm, by unfold NoWrap; omega⟩]
      [sT, sV, nT', nV, aT, aV, aTV, nb, hi, hc] using [E472]
  obtain ⟨t1, t2, t3, -⟩ := hA.tasks i hi
  simp only [Nat.lt_irrefl, ↓reduceIte] at t3
  have R3 : [(B0 m, 760), (T + BitVec.ofNat 64 (24 * i), 24), (vp i + BitVec.ofNat 64 (16 * c), 16)][1]? =
      some (T + BitVec.ofNat 64 (24 * i), 24) := rfl
  have l8 : E.load 1 8 8 = vp i := (load_eq R3 sm (by decide)).trans
    (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact t2)
  have l16 : E.load 1 16 8 = BitVec.ofNat 64 c := (load_eq R3 sm (by decide)).trans
    (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact t3)
  have l0 : E.load 1 0 8 = BitVec.ofNat 64 (tw t) := (load_eq R3 sm (by decide)).trans
    (by rw [BitVec.add_zero]; exact t1)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hr14 : st.data.regs.get64 .r14 = T + BitVec.ofNat 64 (24 * i) := hA.r14
  have hm : Match E LayoutBuildGenWalks.S472 st.data := by
    match_with using [LayoutBuildGenWalks.S472] [hrsp] []
    all_goals first
      | (show st.data.regs.get64 .r14 = _
         rw [hr14, Env.base_eq (r := 1) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
      | (show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .shl .W64 (E.load 1 16 8)
           (BitVec.ofNat 64 4)) = _
         rw [l8, l16, shl4 _ (by omega), Env.base_eq (r := 2) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
           BitVec.add_zero]
         simp only [BinOp.apply, low_W64, ext_W64])
  have fw := hT.fw
  have ld0 : ∀ o w, (o, w) ∈ fws m B ++ LT m t Pd pcap ++ LK m B t T c → o ≤ 744 → E.load 0 (o + 8) 8 = w :=
    fun o w hw ho => by
      refine (load_eq (R := [(B0 m, 760), (T + BitVec.ofNat 64 (24 * i), 24),
        (vp i + BitVec.ofNat 64 (16 * c), 16)]) (r := 0) rfl (b0m.of_kept hk0) (by omega)).trans ?_
      rw [← f_b0]
      exact fw (o, w) hw
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (ht m t - 4096 * i) := hA.rbx
  have hr12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (nT m t - i) := hA.r12
  have hrbp : st.data.regs.get64 .rbp = chunkP m B t c i := hA.rbp
  have hnTi : 4096 * i < ht m t := by rw [hnT] at hi; omega
  have m8v : (Sym.ite (.cmp .ult .W64 (.reg .rbx) (.lit 4096)) (.reg .rbx) (.lit 4096)).eval E =
      BitVec.ofNat 64 (chunkN m t i) := by
    show (if CmpOp.apply .ult .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 4096) = true then
      st.data.regs.get64 .rbx else BitVec.ofNat 64 4096) = _
    rw [hrbx, minN _ (by omega)]
    rfl
  have m16v : (Sym.bin .add .W64 (.load 1 16 8) (.lit 1)).eval E = BitVec.ofNat 64 (c + 1) := by
    show BinOp.apply .add .W64 (E.load 1 16 8) (BitVec.ofNat 64 1) = _
    rw [l16, add1]
  have sub1 : (Sym.bin .sub .W64 (.reg .r12) (.lit 1)).eval E = BitVec.ofNat 64 (nT m t - i - 1) := by
    show BinOp.apply .sub .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1) = _
    have e : nT m t - i = (nT m t - i - 1) + 1 := by omega
    rw [hr12, e]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.ofNat_add, BitVec.add_sub_cancel, ← e]
  ok_split LayoutBuildGenWalks.w472_ok with a_k a_ax a_bx a_cx a_bp a_sp a_12 a_13 a_14 a_15 a_m16 a_m8 a_m0 a_ww
    a_rg b_k b_ax b_bx b_cx b_dx b_bp b_sp b_12 b_13 b_14 b_15 b_m16 b_m8 b_m0 b_ww b_rg c_k c_ax c_di c_sp c_13 c_15
    c_ra c_ww c_rg
  refine walk_then hp LayoutBuildGenWalks.w472 hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true, E472]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  repeat' apply And.intro
  all_goals
    intro st1 hl
    have hm1 := hl.1
    have hc1 := hl.2.1
    have hpc1 := hl.2.2
    clear hl
    dsimp -failIfUnchanged only at hm1 hc1 hpc1
  · -- On to task `i + 1`.
    have c1 := hc1.1
    change (!CmpOp.apply .eq .W64 ((Sym.bin .sub .W64 (.reg .r12) (.lit 1)).eval E) (BitVec.ofNat 64 0)) = true at c1
    rw [sub1, eqN (by rw [hnT]; omega) (by decide)] at c1
    have hlt : i + 1 < nT m t := by simp at c1; omega
    have hrg1 : LayoutBuildGenWalks.w472.S0.regions[1]? = some 24 := by rw [a_rg]; rfl
    have hrg2 : LayoutBuildGenWalks.w472.S0.regions[2]? = some 16 := by rw [a_rg]; rfl
    obtain ⟨ts1, tk1⟩ := afterPush h hA a_ww hrg1 hrg2 hm1 (by rw [a_m16]; exact m16v) (by rw [a_m0]; exact hrbp)
      (by rw [a_m8]; exact m8v)
    refine .done _ (.inl ⟨hlt, hpc1, hlt, hc, (hm1.regs .rsp _ a_sp).trans ((eval_ptr rfl 8).trans (fB hN)), ?_, ?_,
      ?_, ?_, ts1, tk1⟩)
    · refine (hm1.regs .rbx _ a_bx).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709547520) (st.data.regs.get64 .rbx) = _
      have : 4096 * (i + 1) < ht m t := by rw [hnT] at hlt; omega
      rw [hrbx, show ht m t - 4096 * i = (ht m t - 4096 * (i + 1)) + 4096 by omega]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.ofNat_add, BitVec.add_comm, BitVec.add_assoc,
        show (4096#64 : BitVec 64) + 18446744073709547520#64 = 0#64 from rfl, BitVec.add_zero]
    · refine (hm1.regs .rbp _ a_bp).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32768) (st.data.regs.get64 .rbp) = _
      rw [hrbp]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold chunkP
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 32768 * i + 32768 = 32768 * (i + 1) by omega]
    · refine (hm1.regs .r14 _ a_14).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .r14) = _
      rw [hr14]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * i + 24 = 24 * (i + 1) by omega]
    · refine (hm1.regs .r12 _ a_12).trans ?_
      rw [sub1, show nT m t - i - 1 = nT m t - (i + 1) by omega]
  · -- Back to the columns.
    have c1 := hc1.1
    change (!CmpOp.apply .eq .W64 ((Sym.bin .sub .W64 (.reg .r12) (.lit 1)).eval E) (BitVec.ofNat 64 0)) = false at c1
    rw [sub1, eqN (by rw [hnT]; omega) (by decide)] at c1
    have heq : i + 1 = nT m t := by simp at c1; omega
    have hrg1 : LayoutBuildGenWalks.w472.S1.regions[1]? = some 24 := by rw [b_rg]; rfl
    have hrg2 : LayoutBuildGenWalks.w472.S1.regions[2]? = some 16 := by rw [b_rg]; rfl
    obtain ⟨ts1, tk1⟩ := afterPush h hA b_ww hrg1 hrg2 hm1 (by rw [b_m16]; exact m16v) (by rw [b_m0]; exact hrbp)
      (by rw [b_m8]; exact m8v)
    refine .done _ (.inr ⟨heq, hpc1, hc, (hm1.regs .rsp _ b_sp).trans ((eval_ptr rfl 8).trans (fB hN)),
      (hm1.regs .rdx _ b_dx).trans (ld0 80 _ (by simp [LK]) (by decide)),
      (hm1.regs .rcx _ b_cx).trans (ld0 224 _ (by simp [LK, LCt]) (by decide)),
      (hm1.regs .r14 _ b_14).trans (ld0 48 _ (by simp [LK]) (by decide)),
      (hm1.regs .rbx _ b_bx).trans (ld0 96 _ (by simp [LT]) (by decide)),
      (hm1.regs .r12 _ b_12).trans (ld0 216 _ (by simp [LK, LCt]) (by decide)),
      (hm1.regs .r13 _ b_13).trans (ld0 200 _ (by simp [fws]) (by decide)),
      (hm1.regs .r15 _ b_15).trans (ld0 32 _ (by simp [fws]) (by decide)),
      ts1.sub fun p hp => by
        simp only [LK, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
        rcases hp with hp | hp | hp | hp
        · exact .inl hp
        · exact .inr (.inl hp)
        · exact .inr (.inr (.inl hp))
        · exact .inr (.inr (.inr (.inl hp))), fun i' hi' => ?_⟩)
    obtain ⟨h1, h2, h3, h4⟩ := tk1 i' hi'
    have hlt : i' < i + 1 := by omega
    simp only [hlt, ↓reduceIte] at h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · exfalso
    have c1 := hc1.1
    change (!CmpOp.apply .eq .W64 (E.load 1 16 8) (E.load 1 0 8)) = false at c1
    rw [l16, l0, eqN (by omega) (by omega)] at c1
    simp at c1
    omega

/-- The tasks' loop from task `i`, `n` left. -/
theorem taskLoop {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) {m : MachineData} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {T : BitVec 64} {vp : Nat → BitVec 64} {c : Nat} (h : Pre D TP m) :
    ∀ n i st, i + n = nT m t → AtIk D V k m B t Pd pcap T vp c i st →
      Eventually stepX (AtC D V k m B t Pd pcap T vp (c + 1)) st
  | 0, _, _, hn, hA => absurd hA.ilt (by omega)
  | n + 1, i, st, hn, hA => (colTask hp h hA).bind fun st' h' => by
    rcases h' with ⟨_, h'⟩ | ⟨_, h'⟩
    · exact taskLoop hp h n (i + 1) st' (by omega) h'
    · exact .done _ h'

/-- **`ColOk`**. -/
theorem colOk {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) : ColOk D TP V k :=
  fun m _ t _ _ _ _ _ _ h hA hc => (colPick hp h hA hc).bind fun _ h1 => (colMid hp h h1).bind fun st2 h2 =>
    taskLoop hp h (nT m t) 0 st2 (by omega) h2

end

end

end X86.Pilot.LayoutBuild
