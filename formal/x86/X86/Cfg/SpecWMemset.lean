module

public import X86.Pilot.Memset
public import X86.Cfg.SpecWMemKit
public meta import X86.Code.F.Memset
public meta import X86.Sym
public meta import X86.Pilot.Memset

/-!
# `memset`, every step's writes confined

The pilot's walks and `rep stosb` over `wstep (Wt m)`, `Wt m` what its `Post` frames: the destination and the red
zone's 40 bytes below the return address. Covers: `zoneIn` (the red zone), `dstIn` (a part of the destination), `covS`
(the short lengths' walks, by `writesBelow`), `covT` (the tail). The walks run again here (`mLoopL`, ...),
so that a proof can unfold their states.
-/

namespace X86.Pilot.Memset

open X86.Sym X86.Code.F.Memset
open X86.Pilot.Memcpy (mask16 mask8 mask4 mask2 add_m32)

@[expose] public section

sym_walk mEntryL := run code jumps cutsM 0 SE
sym_walk mLoopL := run code jumps cutsM 63 SL
sym_walk mTailL := run code jumps cutsM 70 STl
sym_walk mRetL := run code jumps cutsM 80 SE
theorem mEntryL_fill : fillOk mEntryL.S3.mem 0 0 32 (.reg .rsi) = true := by decide +kernel
theorem mEntryL_writes : writesBelow mEntryL.S3 [(0, 32)] = true := by decide +kernel
theorem mLoopL_copy : copyOk mLoopL.S0.mem 1 0 0 0 32 = true := by decide +kernel
theorem mLoopL_only : writesOnly mLoopL.S0 [1] = true := by decide +kernel
theorem mLoopL_keeps : keeps SL mLoopL.S0 = true := by decide +kernel
theorem mTailL_head : fillOk mTailL.S0.mem 0 0 32 (.reg .rsi) = true := by decide +kernel
theorem mTailL_tail : fillOk mTailL.S0.mem 1 0 32 (.reg .rsi) = true := by decide +kernel
theorem mTailL_writes : writesBelow mTailL.S0 [(0, 32), (1, 32), (2, 40)] = true := by decide +kernel
theorem mTailL_keeps : keeps STl mTailL.S0 = true := by decide +kernel

theorem mEntryL_w : allWithin (run code jumps cutsM 0 SE) [(0, 0, 40)] =
    true := by decide +kernel
theorem mLoopL_w : allWithin (run code jumps cutsM 63 SL) [(1, 0, 32)] =
    true := by decide +kernel
theorem mTailL_w : allWithin (run code jumps cutsM 70 STl) [(0, 0, 32), (1, 0, 32), (2, 0, 40)] =
    true := by decide +kernel
theorem mRetL_w : allWithin (run code jumps cutsM 80 SE) [(0, 0, 40)] =
    true := by decide +kernel

section
variable [XHostV]

/-- What every step may write: the destination, the red zone below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun p => InRange (dst m) (len m) p ∨ InRange (zone m) 40 p

omit [XHostV] in
theorem zoneIn {m : MachineData} (hpre : Pre m) :
    ∀ a : BitVec 64, (zone m).toNat + 0 ≤ a.toNat → a.toNat < (zone m).toNat + 40 → Wt m a :=
  fun _ h1 h2 => .inr (inRange_of_nat (hpre.zNw.mono (by omega)) (by omega) h2)

omit [XHostV] in
theorem dstIn {m : MachineData} (hpre : Pre m) {o w : Nat} (h : o + w ≤ len m) :
    ∀ a : BitVec 64, (dst m + BitVec.ofNat 64 o).toNat + 0 ≤ a.toNat →
      a.toNat < (dst m + BitVec.ofNat 64 o).toNat + w → Wt m a := by
  intro a h1 h2
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · omega
  have d0 := hpre.dNw
  unfold NoWrap at d0
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  exact .inl (inRange_of_nat hpre.dNw (by omega) (by omega))

omit [XHostV] in
theorem covS {m : MachineData} (hpre : Pre m) {env : Env} (r0 : env.regions[0]? = some (dst m, len m))
    (r2 : env.regions[1]? = some (zone m, 48)) {a : BitVec 64}
    (h : ∃ p ∈ [(0, len m), (1, 40)], ∃ b sz, env.regions[p.1]? = some (b, sz) ∧ b.toNat ≤ a.toNat ∧
      a.toNat < b.toNat + p.2) : Wt m a := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [r0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inl (inRange_of_nat hpre.dNw h1 h2)
  · simp only [r2, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact zoneIn hpre a (by omega) h2

omit [XHostV] in
theorem covT {m : MachineData} (hpre : Pre m) (h32 : 32 ≤ len m) {env : Env}
    (r2 : env.regions[0]? = some (dst m, 32)) (r3 : env.regions[1]? = some (dst m + BitVec.ofNat 64 (len m - 32), 32))
    (r4 : env.regions[2]? = some (zone m, 48)) :
    ∀ p ∈ [(0, 0, 32), (1, 0, 32), (2, 0, 40)], ∀ b sz, env.regions[p.1]? = some (b, sz) → ∀ a : BitVec 64,
      b.toNat + p.2.1 ≤ a.toNat → a.toNat < b.toNat + p.2.2 → Wt m a := by
  intro p hp b sz hb a h1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> dsimp only at h1 h2
  · simp only [r2, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inl (inRange_of_nat hpre.dNw (by omega) (by omega))
  · simp only [r3, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact dstIn hpre (o := len m - 32) (w := 32) (by omega) a (by omega) (by omega)
  · simp only [r4, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact zoneIn hpre a (by omega) (by omega)

/-- **Up to 64 bytes.** -/
theorem small_specW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hn : len m < 65) :
    Eventually (wstep (Wt m))
      (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data) ⟨m, Host.addrOf k⟩ := by
  let RM : List (BitVec 64 × Nat) := [(dst m, len m), (zone m, 48)]
  let EM := Env.ofMachine m RM
  have hwf : EM.WF := Env.wf_of ⟨⟨hpre.dMap, hpre.dNw⟩, ⟨hpre.zMap, hpre.zNw⟩, trivial⟩
    (by simp [EM, RM, List.pairwise_cons, hpre.dz])
  have hm0 : Match EM (init [len m, 48] [(.rdi, .ptr 0 0), (.rdx, .lit (len m)), (.rsp, .ptr 1 40)]) m := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ trivial trivial trivial
    · exact (BitVec.add_zero _).symm
    · show reg m .rdx = BitVec.ofNat 64 (len m)
      unfold len; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · show rspOf m = zone m + BitVec.ofInt 64 40
      rw [← zone_add]; rfl
  have hm : Match EM (SM (len m)) m := hm0.withAlign (r := 1) (by
    show (zone m).toNat % 2 ^ 4 = 0
    have := hpre.al; have := zone_toNat hpre; omega)
  obtain ⟨lv, hlv⟩ := Option.isSome_iff_exists.mp (show (run code jumps [] 0 (SM (len m))).isSome by
    have h := small_ok _ hn
    unfold smallOk at h
    split at h
    · rename_i lv' hlv'; rw [hlv']; rfl
    · cases h)
  have hall : ∀ lf ∈ lv, _ := List.all_eq_true.mp (by have h := small_ok _ hn; unfold smallOk at h; rwa [hlv] at h)
  refine Eventually.monoW (run_reachesW hp hlv hwf (fun lf hlf => ?_) (fun lf hlf a hw => by
    have h := hall lf hlf
    simp only [Bool.and_eq_true] at h
    exact covS hpre rfl rfl (written_below h.1.1.1.2 hw)) hm) fun st ⟨lf, hlf, hm', _, hpc⟩ => ?_
  · have h := hall lf hlf
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1.1.1.2]
    trivial
  have h := hall lf hlf
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨-, hstop⟩, hfill⟩, hwr⟩, hkeep⟩, hrsp⟩, hrax⟩ := h
  rw [hstop] at hpc
  refine ⟨?_, (hm'.regs .rsp _ hrsp).trans ?_, ?_, (hm'.regs .rax _ hrax).trans (BitVec.add_zero _), ?_,
    hm.saved hm' hwf rfl hkeep⟩
  · simp only [Stop.Ok, Sym.eval] at hpc
    rw [hpc, load_eq rfl hpre.zMap (by decide), zone_add]
    rfl
  · show zone m + BitVec.ofInt 64 48 = rspOf m + 8#64
    rw [← zone_add, BitVec.add_assoc]; rfl
  · refine bytesOf_fill fun t ht => ?_
    have := hm'.fill hfill (bd := dst m) rfl (by omega) ht
    rwa [Nat.zero_add] at this
  · refine (hm'.sameOutside_below hwf hwr).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [EM, RM, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl ((inRange_iff hpre.dNw).mpr ⟨h1, h2⟩)
    · simp only [EM, RM, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr ((inRange_iff (hpre.zNw.mono (by omega))).mpr ⟨h1, h2⟩)

/-- **The entry, 65 to 4096 bytes**: the broadcast stored in the red zone, the machine reaches the loop's head with
no turn done. -/
theorem entry_midW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (h65 : 65 ≤ len m)
    (hsmall : len m ≤ 4096) : Eventually (wstep (Wt m)) (Inv k m 0) ⟨m, Host.addrOf k⟩ := by
  have hx : (m.regs.get64 .rdx).toNat = len m := rfl
  have z0 := hpre.zNw
  have dz := hpre.dz
  unfold NoWrap at z0
  unfold Apart at dz
  let RE : List (BitVec 64 × Nat) := [(zone m, 48)]
  have hwf : (Env.ofMachine m RE).WF := Env.wf_of ⟨⟨hpre.zMap, hpre.zNw⟩, trivial⟩ (by simp [RE])
  have hm0 : Match (Env.ofMachine m RE) (init [48] [(.rsp, .ptr 0 40)]) m := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf m = zone m + BitVec.ofInt 64 40
    rw [← zone_add]; rfl
  have hm : Match (Env.ofMachine m RE) SE m := hm0.withAlign (r := 0) (by
    show (zone m).toNat % 2 ^ 4 = 0
    have := hpre.al; have := zone_toNat hpre; omega)
  have e65 : (m.regs.get64 .rdx + 18446744073709551551#64).toNat = len m - 65 := by
    rw [BitVec.toNat_add, hx, show (18446744073709551551#64 : BitVec 64).toNat = 2 ^ 64 - 65 from rfl]
    simp only [Width.bits]; omega
  have hr64 : m.regs.get64 .rdx = BitVec.ofNat 64 (len m) := by
    apply BitVec.eq_of_toNat_eq; rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine walk_thenW hp mEntryL hwf (by walk_ret) (allWithin_box mEntryL mEntryL_w (r := 0) rfl (by decide) (zoneIn
    hpre)) rfl hm ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    rw [BitVec.and_self] at hc
    have := congrArg BitVec.toNat hc
    rw [hx, show (0#64 : BitVec 64).toNat = 0 from rfl] at this
    omega
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    have e : (m.regs.get64 .rdx + 18446744073709551584#64).toNat = len m - 32 := by
      rw [BitVec.toNat_add, hx, show (18446744073709551584#64 : BitVec 64).toNat = 2 ^ 64 - 32 from rfl]
      simp only [Width.bits]; omega
    have h1 := hc.1
    unfold BitVec.ult at h1
    have := of_decide_eq_true h1
    rw [e, show (33#64 : BitVec 64).toNat = 33 from rfl] at this
    omega
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    have h1 := hc.1
    unfold BitVec.ult at h1
    have := of_decide_eq_false h1
    rw [e65, show (4032#64 : BitVec 64).toNat = 4032 from rfl] at this
    omega
  · rintro st ⟨hm', hc, hpc⟩
    have hfr : SameOutside m.dmem st.data.dmem (InRange (zone m) 32) :=
      (hm'.sameOutside_below hwf mEntryL_writes).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        simp only [RE, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact (inRange_iff (by omega)).mpr ⟨h1, h2⟩
    refine .done _ ⟨hpc, by omega, (hm'.regs .rcx _ rfl).trans (by rw [Nat.mul_zero, Nat.sub_zero]; exact hr64),
      (hm'.regs .rdi _ rfl).trans (BitVec.add_zero _), (hm'.regs .r8 _ rfl).trans
      (by rw [Nat.mul_zero]; exact (BitVec.add_zero _).symm), hm'.regs .rdx _ rfl, (hm'.regs .rax _ rfl).trans ?_,
      hm'.regs .rsi _ rfl,
      (hm'.regs .rsp _ rfl).trans (by show zone m + BitVec.ofInt 64 40 = rspOf m; rw [← zone_add]; rfl),
      hm.saved hm' hwf rfl (by decide +kernel), fun t ht => ?_, fun t ht => absurd ht (Nat.not_lt_zero _),
      hfr.mono fun q h => .inr h⟩
    · rw [eval_add_lit]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show (BitVec.ofNat 64 18446744073709551584).toNat = 2 ^ 64 - 32 from rfl,
        BitVec.toNat_ofNat]
      show ((m.regs.get64 .rdx).toNat + (2 ^ 64 - 32)) % 2 ^ Width.W64.bits = (len m - 32) % 2 ^ 64
      rw [hx]
      simp only [Width.bits]
      omega
    · have := hm'.fill mEntryL_fill (bd := zone m) rfl (by decide) ht
      rwa [Nat.zero_add] at this
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    exact absurd hc.1 (mask16 _ (by rw [hx]; exact h65))
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    exact absurd hc.1 (mask8 _ (by rw [hx]; exact h65))
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    exact absurd hc.1 (mask4 _ (by rw [hx]; exact h65))
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    exact absurd hc.1 (mask2 _ (by rw [hx]; exact h65))
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    have := congrArg BitVec.toNat hc.1
    rw [hx, show (1#64 : BitVec 64).toNat = 1 from rfl] at this
    omega

/-- **A turn**: the next 32 bytes copied from the broadcast, the machine at the head with `i + 1` done or the tail. -/
theorem loop_midW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hsmall : len m ≤ 4096) (i : Nat)
    (st : MachineState) (hI : Inv k m i st) :
    Eventually (wstep (Wt m)) (fun st' => Inv k m (i + 1) st' ∨ AtTail k m (i + 1) st') st := by
  have hlt := hI.lt
  have d0 := hpre.dNw
  have z0 := hpre.zNw
  have dz := hpre.dz
  unfold NoWrap at d0 z0
  unfold Apart at dz
  let RL : List (BitVec 64 × Nat) := [(zone m, 32), (dst m + BitVec.ofNat 64 (32 * i), 32)]
  let EL := Env.ofMachine st.data RL
  have hwf : EL.WF := Env.wf_of ⟨⟨(hpre.zMap.mono (by omega)).of_kept hI.saved.2.1, hpre.zNw.mono (by omega)⟩,
    ⟨(hpre.dMap.shift (by omega)).of_kept hI.saved.2.1, hpre.dNw.shift (by omega) (by omega)⟩, trivial⟩
    (by
      have : Apart (zone m) 32 (dst m + BitVec.ofNat 64 (32 * i)) 32 := by range_omega
      simpa [EL, RL, List.pairwise_cons] using this)
  have hm : Match EL SL st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial
      ⟨hI.rdi.trans (BitVec.add_zero _).symm, hI.r8.trans (BitVec.add_zero _).symm, trivial⟩
  have hrcx : EL.regs .rcx = BitVec.ofNat 64 (len m - 32 * i) := hI.rcx
  have hnext : BitVec.ofNat 64 18446744073709551584 + EL.regs .rcx = BitVec.ofNat 64 (len m - 32 * (i + 1)) := by
    rw [hrcx, add_m32 _ (by omega) (by omega)]; congr 1
  have hpost : ∀ d : MachineData, Match EL mLoopL.S0 d →
      Saved m d ∧ (∀ t < 32, d.dmem.get? (zone m + BitVec.ofNat 64 t) = some (byte m)) ∧
      (∀ t < 32 * (i + 1), d.dmem.get? (dst m + BitVec.ofNat 64 t) = some (byte m)) ∧
      SameOutside m.dmem d.dmem (fun p => InRange (dst m) (len m) p ∨ InRange (zone m) 32 p) := fun d hd => by
    have hfr : SameOutside st.data.dmem d.dmem (InRange (dst m + BitVec.ofNat 64 (32 * i)) 32) :=
      hd.sameOutside_one hwf (r := 1) mLoopL_only rfl
    refine ⟨hI.saved.trans (hm.saved hd hwf rfl mLoopL_keeps), fun t ht => ?_, fun t ht => ?_, fun q hq => ?_⟩
    · rw [hfr _ (by range_omega)]; exact hI.bcast t ht
    · by_cases hti : t < 32 * i
      · rw [hfr _ (by range_omega)]
        exact hI.filled t hti
      · obtain ⟨j, rfl⟩ : ∃ j, t = 32 * i + j := ⟨t - 32 * i, by omega⟩
        have hc := hd.copy mLoopL_copy (bd := dst m + BitVec.ofNat 64 (32 * i)) (bs := zone m) rfl (by decide) rfl
          (show j < 32 by omega)
        rw [Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add] at hc
        rw [hc]
        show some ((st.data.dmem.get? (zone m + BitVec.ofNat 64 j)).getD 0) = _
        rw [hI.bcast j (by omega)]
        rfl
    · rw [hfr q fun h => hq (.inl (h.widen (by omega) hpre.dNw (by omega))), hI.frame q hq]
  refine walk_thenW hp mLoopL hwf (by walk_ret) (allWithin_box mLoopL mLoopL_w (r := 1) rfl (by decide)
    (dstIn hpre (o := 32 * i) (w := 32) (by omega))) hI.pc hm ⟨fun st' ⟨hm', hc, hpc⟩ => ?_,
    fun st' ⟨hm', hc, hpc⟩ => ?_, trivial⟩
  · obtain ⟨hsv, hbc, hfl, hfr⟩ := hpost _ hm'
    walk_conds at hc
    rw [hnext] at hc
    obtain ⟨h1, h2⟩ := hc
    unfold BitVec.ult at h1
    have e1 := of_decide_eq_false h1
    rw [BitVec.toNat_ofNat, show (32#64 : BitVec 64).toNat = 32 from rfl] at e1
    simp only [Width.bits] at e1
    rw [Nat.mod_eq_of_lt (by omega)] at e1
    have e2 : len m - 32 * (i + 1) ≠ 32 := fun h => h2 (by rw [h])
    refine .done _ (.inl ⟨hpc, by omega, (hm'.regs .rcx _ rfl).trans ?_, (hm'.regs .rdi _ rfl).trans hI.rdi,
      (hm'.regs .r8 _ rfl).trans ?_, (hm'.regs .rdx _ rfl).trans hI.rdx, (hm'.regs .rax _ rfl).trans hI.rax,
      (hm'.regs .rsi _ rfl).trans hI.rsi, (hm'.regs .rsp _ rfl).trans hI.rsp, hsv, hbc, hfl, hfr⟩)
    · rw [eval_lit_add]; exact hnext
    · rw [eval_lit_add, show (Sym.reg .r8).eval EL = _ from hI.r8, BitVec.add_comm, BitVec.add_assoc,
        ← BitVec.ofNat_add]; congr 2
  · obtain ⟨hsv, hbc, hfl, hfr⟩ := hpost _ hm'
    have hle : len m - 32 * (i + 1) ≤ 32 := by
      rcases Nat.lt_or_ge 32 (len m - 32 * (i + 1)) with h | h
      · exfalso
        have e1 : BitVec.ult (BitVec.ofNat 64 (len m - 32 * (i + 1))) 32#64 = false := by
          unfold BitVec.ult
          rw [BitVec.toNat_ofNat, show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]
          exact decide_eq_false (by omega)
        have e2 : (BitVec.ofNat 64 (len m - 32 * (i + 1)) == 32#64) = false := by
          rw [beq_eq_false_iff_ne]
          intro h'
          have := congrArg BitVec.toNat h'
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (32#64 : BitVec 64).toNat = 32 from rfl] at this
          omega
        have h := hc.1
        simp only [SBool.eval, CmpOp.apply, low_W64, eval_lit_add] at h
        rw [show (Sym.reg Reg64.rcx).eval EL = EL.regs .rcx from rfl, hnext,
          show (Sym.lit 32).eval EL = 32#64 from rfl, e1, e2] at h
        simp at h
      · exact h
    exact .done _ (.inr ⟨hpc, by omega, by omega, (hm'.regs .rdx _ rfl).trans hI.rdx,
      (hm'.regs .rax _ rfl).trans hI.rax, (hm'.regs .rsi _ rfl).trans hI.rsi, (hm'.regs .rsp _ rfl).trans hI.rsp,
      hsv, hfl, hfr⟩)

/-- **The tail**: the broadcast stored at the first and the last 32 bytes, the machine returns with the fill. -/
theorem tail_midW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (h65 : 65 ≤ len m)
    (hsmall : len m ≤ 4096) (c : Nat) (st : MachineState) (hT : AtTail k m c st) :
    Eventually (wstep (Wt m)) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data) st := by
  have hlt := hT.lt
  have hge := hT.ge
  have d0 := hpre.dNw
  have z0 := hpre.zNw
  have dz := hpre.dz
  unfold NoWrap at d0 z0
  unfold Apart at dz
  have hk := hT.saved.2.1
  let n32 := BitVec.ofNat 64 (len m - 32)
  let RT : List (BitVec 64 × Nat) := [(dst m, 32), (dst m + n32, 32), (zone m, 48)]
  let ET := Env.ofMachine st.data RT
  have hwf : ET.WF := Env.wf_of ⟨⟨(hpre.dMap.mono (by omega)).of_kept hk, hpre.dNw.mono (by omega)⟩,
    ⟨(hpre.dMap.shift (by omega)).of_kept hk, hpre.dNw.shift (by omega) (by omega)⟩,
    ⟨hpre.zMap.of_kept hk, hpre.zNw⟩, trivial⟩ (by
      have a01 : Apart (dst m) 32 (dst m + n32) 32 := by simp only [n32]; range_omega
      have a02 : Apart (dst m) 32 (zone m) 48 := by range_omega
      have a12 : Apart (dst m + n32) 32 (zone m) 48 := by simp only [n32]; range_omega
      simp [ET, RT, List.pairwise_cons, a01, a02, a12])
  have hsum : ∀ x y : Reg64, (Sym.bin .add .W64 (.reg x) (.reg y)).eval ET = ET.regs x + ET.regs y := fun x y => by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  have hm : Match ET STl st.data := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show rspOf st.data = zone m + BitVec.ofInt 64 40
      rw [hT.rsp, ← zone_add]; rfl
    · exact hT.rdx.trans (BitVec.add_zero _).symm
    · show (Sym.bin .add .W64 (.reg .rdx) (.reg .rax)).eval ET = ET.base 1 + BitVec.ofInt 64 0
      rw [hsum, show ET.regs .rdx = dst m from hT.rdx, show ET.regs .rax = n32 from hT.rax]
      exact (BitVec.add_zero _).symm
  have hrsi : (Sym.reg .rsi).eval ET = reg m .rsi := hT.rsi
  refine walk_thenW hp mTailL hwf (by walk_ret) (allWithin_cov mTailL mTailL_w (covT hpre (by omega) rfl rfl
    rfl)) hT.pc hm ⟨fun st' ⟨hm', _, hpc⟩ => ?_, trivial⟩
  have hfr : SameOutside st.data.dmem st'.data.dmem fun q =>
      InRange (dst m) 32 q ∨ InRange (dst m + n32) 32 q ∨ InRange (zone m) 40 q :=
    (hm'.sameOutside_below hwf mTailL_writes).mono fun q ⟨p, hp, b, sz', hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · simp only [ET, RT, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inl ((inRange_iff (by omega)).mpr ⟨h1, h2⟩)
      · simp only [ET, RT, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr (.inl ((inRange_iff (by simp only [n32]; range_omega)).mpr ⟨h1, h2⟩))
      · simp only [ET, RT, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr (.inr ((inRange_iff (by omega)).mpr ⟨h1, h2⟩))
  refine .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Stop.Ok, Sym.eval] at hpc
    rw [hpc, load_eq rfl (hpre.zMap.of_kept hk) (by decide), zone_add,
      hT.frame.word fun t ht => by rw [← zone_add]; range_omega]
    rfl
  · refine (hm'.regs .rsp _ rfl).trans ?_
    show zone m + BitVec.ofInt 64 48 = rspOf m + 8#64
    rw [← zone_add, BitVec.add_assoc]; rfl
  · refine bytesOf_fill fun t h1 => ?_
    by_cases hh : t < 32
    · have hc := hm'.fill mTailL_head (bd := dst m) rfl (by decide) hh
      rw [Nat.zero_add, hrsi] at hc
      exact hc
    · by_cases ht : len m - 32 ≤ t
      · obtain ⟨j, rfl⟩ : ∃ j, t = len m - 32 + j := ⟨t - (len m - 32), by omega⟩
        have hc := hm'.fill mTailL_tail (bd := dst m + n32) rfl (by decide) (show j < 32 by omega)
        simp only [n32] at hc
        rw [Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add, hrsi] at hc
        exact hc
      · rw [hfr _ (by simp only [n32]; range_omega), hT.filled t (by omega)]
  · exact (hm'.regs .rax _ rfl).trans hT.rdx
  · intro q hq
    rw [show st'.data.dmem.get? q = st.data.dmem.get? q from (by
      apply hfr
      rintro (h | h | h)
      · exact hq (.inl (h.mono (by omega)))
      · exact hq (.inl (h.widen (by omega) hpre.dNw (by omega)))
      · exact hq (.inr h)), hT.frame q fun h => hq (h.elim .inl fun h => .inr (h.mono (by omega)))]
  · exact hT.saved.trans (hm.saved hm' hwf rfl mTailL_keeps)

/-- **From 65 to 4096 bytes.** -/
theorem mid_specW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (h65 : 65 ≤ len m)
    (hsmall : len m ≤ 4096) :
    Eventually (wstep (Wt m))
      (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data) ⟨m, Host.addrOf k⟩ := by
  refine Eventually.bindW (entry_midW hp hpre h65 hsmall) fun st hI => ?_
  refine Eventually.bindW (Sym.loop (tr := wstep (Wt m)) (Q := fun st => ∃ c, AtTail k m c st)
    (fun j st => ∃ i, j = len m - 32 * i ∧ Inv k m i st)
    (fun j st ⟨i, hj, hI⟩ => Eventually.monoW (loop_midW hp hpre hsmall i st hI) fun st' h =>
      h.elim (fun hI' => .inr ⟨len m - 32 * (i + 1), by have := hI.lt; omega, i + 1, rfl, hI'⟩)
        fun hT => .inl ⟨i + 1, hT⟩)
    (n := len m - 32 * 0) ⟨0, rfl, hI⟩) fun st ⟨c, hT⟩ => tail_midW hp hpre h65 hsmall c st hT

/-- **More than 4096 bytes**: `rep stosb` fills (`rep_stosb_ok`), then the return. -/
theorem rep_specW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hbig : 4097 ≤ len m) :
    Eventually (wstep (Wt m))
      (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data) ⟨m, Host.addrOf k⟩ := by
  have hx : (m.regs.get64 .rdx).toNat = len m := rfl
  have h65 : 65 ≤ len m := by omega
  have d0 := hpre.dNw
  have z0 := hpre.zNw
  have dz := hpre.dz
  unfold NoWrap at d0 z0
  unfold Apart at dz
  let RE : List (BitVec 64 × Nat) := [(zone m, 48)]
  have hwf : (Env.ofMachine m RE).WF := Env.wf_of ⟨⟨hpre.zMap, hpre.zNw⟩, trivial⟩ (by simp [RE])
  have hm0 : Match (Env.ofMachine m RE) (init [48] [(.rsp, .ptr 0 40)]) m := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf m = zone m + BitVec.ofInt 64 40
    rw [← zone_add]; rfl
  have hal : (zone m).toNat % 2 ^ 4 = 0 := by have := hpre.al; have := zone_toNat hpre; omega
  have hm : Match (Env.ofMachine m RE) SE m := hm0.withAlign (r := 0) hal
  have e65 : (m.regs.get64 .rdx + 18446744073709551551#64).toNat = len m - 65 := by
    rw [BitVec.toNat_add, hx, show (18446744073709551551#64 : BitVec 64).toNat = 2 ^ 64 - 65 from rfl]
    simp only [Width.bits]; omega
  refine walk_thenW hp mEntryL hwf (by walk_ret) (allWithin_box mEntryL mEntryL_w (r := 0) rfl (by decide) (zoneIn
    hpre)) rfl hm ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    rw [BitVec.and_self] at hc
    have := congrArg BitVec.toNat hc
    rw [hx, show (0#64 : BitVec 64).toNat = 0 from rfl] at this
    omega
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    have e : (m.regs.get64 .rdx + 18446744073709551584#64).toNat = len m - 32 := by
      rw [BitVec.toNat_add, hx, show (18446744073709551584#64 : BitVec 64).toNat = 2 ^ 64 - 32 from rfl]
      simp only [Width.bits]; omega
    have h1 := hc.1
    unfold BitVec.ult at h1
    have := of_decide_eq_true h1
    rw [e, show (33#64 : BitVec 64).toNat = 33 from rfl] at this
    omega
  · -- `rep stosb`.
    rintro ⟨d, pc⟩ ⟨hm', -, hpc⟩
    simp only [Stop.Ok] at hpc
    subst hpc
    have hd : d.dmem = m.dmem := Match.dmem_eq hm' hwf rfl
    have hdp : (stosbD :: code.drop 80).IsInfixAt Host.prog (k + 79) :=
      List.IsInfixAt.trans (show (stosbD :: code.drop 80).IsInfixAt code 79 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    have hrsp : rspOf d = zone m + BitVec.ofInt 64 40 := hm'.regs .rsp _ rfl
    have hal8 : byteOf (d.regs.get64 .rax) 0 = byte m := by
      rw [show d.regs.get64 .rax = _ from hm'.regs .rax _ rfl]
      exact byteOf_trunc _ _ (by decide)
    refine Eventually.bindW (rep_stosb_okW hdp (hm'.df.trans hpre.df) (t := dst m)
      (show d.regs.get64 .rdi = dst m from hm'.regs .rdi _ rfl)
      ((hm'.regs .rcx _ rfl).trans (by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl)) (by omega)
      (hd ▸ hpre.dMap) hpre.dNw (fun _ h => .inl h)) fun st2 ⟨hpc2, hout⟩ => ?_
    have hk2 : Kept m.dmem st2.data.dmem := fun q hq => by
      by_cases hin : InRange (dst m) (len m) q
      · rw [inRange_iff hpre.dNw] at hin
        obtain ⟨i, hi, rfl⟩ : ∃ i, i < len m ∧ q = dst m + BitVec.ofNat 64 i :=
          ⟨q.toNat - (dst m).toNat, by omega, by
            apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
        rw [hout.filled i hi]; rfl
      · rw [hout.frame q hin, hd]; exact hq
    have hrsp2 : rspOf st2.data = zone m + BitVec.ofInt 64 40 :=
      (hout.regs .rsp (by decide) (by decide)).trans hrsp
    have hwf2 : (Env.ofMachine st2.data RE).WF :=
      Env.wf_of ⟨⟨hpre.zMap.of_kept hk2, hpre.zNw⟩, trivial⟩ (by simp [RE])
    have hm20 : Match (Env.ofMachine st2.data RE) (init [48] [(.rsp, .ptr 0 40)]) st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp2, trivial⟩ trivial trivial trivial
    have hm2 : Match (Env.ofMachine st2.data RE) SE st2.data := hm20.withAlign (r := 0) hal
    refine walk_thenW hp mRetL hwf2 (by walk_ret) (allWithin_box mRetL mRetL_w (r := 0) rfl (by decide) (zoneIn
      hpre)) hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
    have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwf2 rfl
    have hsv3 : Saved st2.data st3.data := hm2.saved hm3 hwf2 rfl (by decide +kernel)
    refine .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Stop.Ok, Sym.eval] at hpc3
      rw [hpc3, load_eq rfl (hpre.zMap.of_kept hk2) (by decide), zone_add,
        hout.frame.word fun t ht => by rw [← zone_add]; rw [inRange_iff hpre.dNw]; range_omega, hd]
      rfl
    · refine (hm3.regs .rsp _ rfl).trans ?_
      show zone m + BitVec.ofInt 64 48 = rspOf m + 8#64
      rw [← zone_add, BitVec.add_assoc]; rfl
    · exact bytesOf_fill fun t h1 => by rw [hd3, hout.filled t h1, hal8]
    · exact (hm3.regs .rax _ rfl).trans ((hout.regs .rdx (by decide) (by decide)).trans (hm'.regs .rdx _ rfl))
    · intro q hq
      rw [hd3, hout.frame q fun h => hq (.inl h), hd]
    · refine ⟨fun r hr => ?_, fun q hq => hd3 ▸ hk2 q hq, hsv3.2.2.trans (hout.df.trans hm'.df)⟩
      have hr' : r ≠ .rdi ∧ r ≠ .rcx := by cases r <;> simp_all [calleeSaved]
      rw [hsv3.1 r hr, hout.regs r hr'.1 hr'.2]
      exact (Match.saved hm hm' hwf rfl (by decide +kernel)).1 r hr
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    have h1 := hc.1
    unfold BitVec.ult at h1
    have := of_decide_eq_true h1
    rw [e65, show (4032#64 : BitVec 64).toNat = 4032 from rfl] at this
    omega
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    exact absurd hc.1 (mask16 _ (by rw [hx]; exact h65))
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    exact absurd hc.1 (mask8 _ (by rw [hx]; exact h65))
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    exact absurd hc.1 (mask4 _ (by rw [hx]; exact h65))
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    exact absurd hc.1 (mask2 _ (by rw [hx]; exact h65))
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    have := congrArg BitVec.toNat hc.1
    rw [hx, show (1#64 : BitVec 64).toNat = 1 from rfl] at this
    omega

/-- **The contract**: placed anywhere, `memset` returns with the destination filled with the byte, any length. -/
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := fun m hpre => by
  rcases Nat.lt_or_ge (len m) 65 with h | h
  · exact small_specW hp hpre h
  · rcases Nat.lt_or_ge (len m) 4097 with h' | h'
    · exact mid_specW hp hpre h (by omega)
    · exact rep_specW hp hpre h'

end

end

end X86.Pilot.Memset
