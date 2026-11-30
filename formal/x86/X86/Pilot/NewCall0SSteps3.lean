module

public import X86.Pilot.NewCall0SKit2
import all X86.Pilot.NewCall0W1
import all X86.Pilot.NewCall0W2
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): `H_msg`'s four `update`s

`s527`, `s531`, `s536`, `s540`: the randomizer, `PK.seed`, `PK.root`, the message absorbed by the hasher at 2240
(`Hasher::update`), each by `zcall` from its walk to the call.
-/

namespace X86.Pilot.NewCall0SSteps3

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.HasherModel X86.Pilot.NewCall0W1 X86.Pilot.NewCall0W2

@[expose] public section

/-- `Z`'s prefixes. -/
theorem zP_eqs (m : MachineData) (i : Nat) :
    zP m i 0 ++ bytesOf m.dmem (tO m i 4704) 16 = zP m i 16 ∧
      zP m i 16 ++ bytesOf m.dmem (tO m i 0) 16 = zP m i 32 ∧
      zP m i 32 ++ bytesOf m.dmem (tO m i 16) 16 = zP m i 48 ∧
      zP m i 48 ++ bytesOf m.dmem (tO m i 32) 32 = zP m i 80 := by
  have e0 : tO m i 0 = sT m i := by rw [tO, BitVec.add_zero]
  rw [e0]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [zP, zB, seedB, rootS, msgS, randA, tO, List.take_append, bytesOf_length, List.take_of_length_le]

/-- The table `XZ` asks at `n` bytes. -/
def tZ (m : MachineData) (i n : Nat) : List (Nat × BitVec 64) :=
  (24, tO m i 32) :: if 32 ≤ n then [(56, sT m i)] else []

variable [AllocModel] [XHost]

/-- **An `update` of `H_msg`'s hasher**: from `XZ` at `p` with `n` bytes, through a walk to the call writing the frame
(`lim`), with `len` bytes of the tuple at `o`, to `XZ` at `p'` with `n'` bytes. -/
theorem zcall {k : Nat} (hup : Spec (Labels.label HashTh.updL) HasherUpdate.Pre HasherUpdate.Post) {m : MachineData}
    (hpre : Pre m) (hP : PS m) {i : Nat} {d0 : DataMem} {p n p' n' : Nat} {st st1 : MachineState}
    (hX : XZ k m i d0 p n st) {env : Env} (hpc1 : Stop.Ok env k st1 (.call HashTh.updL p'))
    {lim : List (Nat × Nat × Nat)} (hf1 : SameOutside st.data.dmem st1.data.dmem (WY m lim))
    (hl : shLim lim = true) (hl2 : offLim 2240 344 lim = true) (hl8 : lim.all (fun q => decide (8 ≤ q.2.1)) = true)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8)
    (hrdi : st1.data.regs.get64 .rdi = SP m + BitVec.ofNat 64 2240) {o len : Nat}
    (hrsi : st1.data.regs.get64 .rsi = tO m i o) (hrdx : (st1.data.regs.get64 .rdx).toNat = len)
    (hon : o + len ≤ 7804) (hl0 : 0 < len) (hz : zP m i n ++ bytesOf m.dmem (tO m i o) len = zP m i n')
    (hws1 : WordsAt st1.data.dmem (SP m) (tZ m i n'))
    (hregs : st1.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240 ∧ st1.data.regs.get64 .r12 = tO m i 16 ∧
      st1.data.regs.get64 .rbp = sT m i ∧ st1.data.regs.get64 .r15 = randA (sT m i) ∧
      st1.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 896 ∧ st1.data.regs.get64 .r14 = 0) :
    Eventually (stepX) (XZ k m i d0 p' n') st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨tM, tN, tZ', tB, tO'⟩ := hP.tM i hX.sh.sb.rng.1 hX.sh.sb.rng.2
  unfold Apart at tZ'
  have hT : (tO m i o).toNat = (sT m i).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hkm : Kept m.dmem st1.data.dmem := hX.sh.sb.cf.kept.trans hk1
  have hl8' : ∀ q ∈ lim, 8 ≤ q.2.1 := fun q hq => by
    have := List.all_eq_true.mp hl8 q hq
    simpa using this
  have hl' : ∀ q ∈ lim, q.2.2 ≤ 3392 := fun q hq => by
    simp only [shLim, Bool.and_eq_true] at hl
    have := List.all_eq_true.mp hl.1 q hq
    simp only [Bool.and_eq_true] at this
    exact of_decide_eq_true this.1.2
  have hxl : ∀ q ∈ lim, ∀ o' ∈ xbO, q.2.2 ≤ o' ∨ o' + 8 ≤ q.2.1 := fun q hq o' ho' => by
    simp only [shLim, Bool.and_eq_true] at hl
    have := List.all_eq_true.mp hl.1 q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
    exact this.2 o' ho'
  have hhl : ∀ q ∈ lim, q.2.2 ≤ 112 ∨ 136 ≤ q.2.1 := fun q hq => by
    simp only [shLim, Bool.and_eq_true] at hl
    have := List.all_eq_true.mp hl.2 q hq
    simpa using this
  have hv1 := hv_walk hpre hf1 hX.hv hl2
  refine upd_call (o := 2240) (a := tO m i o) (len := len) hpre hP hX.sh hf1 (fun q ⟨r, hr, h1, h2⟩ => ?_) hk1 hdf1
    hsp1 (by decide) (by decide) (by decide) hrdi hrsi hrdx ?_ (by omega) ?_ ?_ hv1 hup hpc1
    fun st2 hpc2 hsp hsh hv2 hcs hf2 => .done _ ⟨hpc2, hsh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hl8' r hr
    have := hl' r hr
    refine ⟨by omega, by omega, by have := hhl r hr; omega, fun o' ho' => by have := hxl r hr o' ho'; omega⟩
  · intro j hj
    rw [show tO m i o + BitVec.ofNat 64 j = sT m i + BitVec.ofNat 64 (o + j) by
      rw [tO, BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact hkm _ (tM (o + j) (by omega))
  · unfold Apart
    rw [sp_r, r_off hpre (by omega), hT]
    omega
  · unfold Apart
    rw [hT, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · exact ws_stack hpre hws1 hf2 (by split <;> simp) fun q hq p hp => by
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp
      · dsimp only
        omega
      · split at hp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp
          dsimp only
          omega
        · simp at hp
  · have e : bytesOf st1.data.dmem (tO m i o) len = bytesOf m.dmem (tO m i o) len := by
      rw [tO]
      refine (List.map_congr_left fun j hj => ?_).trans (tuple_bytes hpre hP hX.sh.sb hon)
      have hj' := List.mem_range.mp hj
      have hn : ¬WY m lim (sT m i + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun ⟨r, hr, h1, h2⟩ => by
        have := hl8' r hr
        have := hl' r hr
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at h1 h2
        omega
      rw [hf1 _ hn]
    rwa [e, hz] at hv2
  · rw [hcs .rbx rfl]
    exact hregs.1
  · rw [hcs .r12 rfl]
    exact hregs.2.1
  · rw [hcs .rbp rfl]
    exact hregs.2.2.1
  · rw [hcs .r15 rfl]
    exact hregs.2.2.2.1
  · rw [hcs .r13 rfl]
    exact hregs.2.2.2.2.1
  · rw [hcs .r14 rfl]
    exact hregs.2.2.2.2.2

/-- The walks' environment and match: region 0 the frame, R13 896, RBX 2240. -/
theorem zmatch {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {p n : Nat} {st : MachineState}
    (hX : XZ k m i d0 p n st) (ret : BitVec 64) :
    let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) ret
    E.WF ∧ Match E ((init [3392] [(.r13, .ptr 0 912), (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]).withAlign 0 4)
      st.data := by
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  refine ⟨env0 hpre hX.sh.sb.cf.kept _, ?_⟩
  have h0 : Match (Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) ret)
      (init [3392] [(.r13, .ptr 0 912), (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r13.trans (sp_r m 896)).trans (eval_ptr rfl 912).symm,
      (hX.rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm, hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm,
      trivial⟩ trivial trivial trivial
  exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])

/-- **Absorbing the randomizer** (527 to 531). -/
theorem s527 {k : Nat} (hp : Placed code k)
    (hup : Spec (Labels.label HashTh.updL) HasherUpdate.Pre HasherUpdate.Post) : S527 k := by
  intro m hpre hP i d0 _ st hX
  obtain ⟨hwf, hm⟩ := zmatch hpre hX (Host.addrOf (k + 531)).toBitVec
  ok_split w527_ok with kp bx dx si di sp r13 ra ww rg
  walk_open hp w527 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hws : WordsAt st.data.dmem (SP m) [(24, tO m i 32)] := hX.ws
  have hws1 : WordsAt st1.data.dmem (SP m) [(24, tO m i 32)] :=
    ws_walk hpre hws (frR hm1 hwf ww (r := 0) rfl (by decide)) (by simp [tblLim])
  refine zcall (o := 4704) (len := 16) hup hpre hP hX hpc1 (frR hm1 hwf ww (r := 0) rfl (by decide)) (by decide)
    (by decide) (by decide) (hm1.kept hwf) hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    ((reg_of hm1 di).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)) ((reg_of hm1 si).trans hX.r15)
    (by rw [reg_of hm1 dx]; rfl) (by decide) (by decide) (zP_eqs m i).1 hws1
    ⟨(reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm),
      (reg_all hm1 kp (q := .r12) (by simp)).trans hX.r12, (reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp,
      (reg_all hm1 kp (q := .r15) (by simp)).trans hX.r15,
      (reg_of hm1 r13).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm),
      (reg_all hm1 kp (q := .r14) (by simp)).trans hX.r14⟩

/-- **Absorbing `PK.seed`** (531 to 536): the tuple stored at 56. -/
theorem s531 {k : Nat} (hp : Placed code k)
    (hup : Spec (Labels.label HashTh.updL) HasherUpdate.Pre HasherUpdate.Post) : S531 k := by
  intro m hpre hP i d0 _ st hX
  obtain ⟨hwf, hm⟩ := zmatch hpre hX (Host.addrOf (k + 536)).toBitVec
  ok_split w531_ok with kp bx dx si di sp r13 ra s72 ww rg
  walk_open hp w531 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hws : WordsAt st.data.dmem (SP m) [(24, tO m i 32)] := hX.ws
  have hws1 := ws_walk hpre hws hf1 (by simp [tblLim])
  have e0 : sT m i = tO m i 0 := by rw [tO, BitVec.add_zero]
  have h56 : word st1.data.dmem (SP m + BitVec.ofNat 64 56) = sT m i := by
    rw [sp_r, hm1.word hwf (r := 0) (o := 72) (sz := 3392) (by rw [rg]; rfl) rfl (by decide), s72]
    exact hX.rbp
  refine zcall (o := 0) (len := 16) hup hpre hP hX hpc1 hf1 (by decide) (by decide) (by decide) (hm1.kept hwf)
    hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    ((reg_of hm1 di).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)) ((reg_of hm1 si).trans (hX.rbp.trans e0))
    (by rw [reg_of hm1 dx]; rfl) (by decide) (by decide) (zP_eqs m i).2.1 (fun p hp => ?_)
    ⟨(reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm),
      (reg_all hm1 kp (q := .r12) (by simp)).trans hX.r12, (reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp,
      (reg_all hm1 kp (q := .r15) (by simp)).trans hX.r15,
      (reg_of hm1 r13).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm),
      (reg_all hm1 kp (q := .r14) (by simp)).trans hX.r14⟩
  simp only [tZ, show 32 ≤ 32 from Nat.le_refl _, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact hws1 _ (by simp)
  · exact h56

/-- **Absorbing `PK.root`** (536 to 540). -/
theorem s536 {k : Nat} (hp : Placed code k)
    (hup : Spec (Labels.label HashTh.updL) HasherUpdate.Pre HasherUpdate.Post) : S536 k := by
  intro m hpre hP i d0 _ st hX
  obtain ⟨hwf, hm⟩ := zmatch hpre hX (Host.addrOf (k + 540)).toBitVec
  ok_split w536_ok with kp bx dx si di sp r13 ra ww rg
  walk_open hp w536 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hws : WordsAt st.data.dmem (SP m) [(24, tO m i 32), (56, sT m i)] := hX.ws
  have hws1 : WordsAt st1.data.dmem (SP m) [(24, tO m i 32), (56, sT m i)] :=
    ws_walk hpre hws (frR hm1 hwf ww (r := 0) rfl (by decide)) (by simp [tblLim])
  refine zcall (o := 16) (len := 16) hup hpre hP hX hpc1 (frR hm1 hwf ww (r := 0) rfl (by decide)) (by decide)
    (by decide) (by decide) (hm1.kept hwf) hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    ((reg_of hm1 di).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)) ((reg_of hm1 si).trans hX.r12)
    (by rw [reg_of hm1 dx]; rfl) (by decide) (by decide) (zP_eqs m i).2.2.1 hws1
    ⟨(reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm),
      (reg_all hm1 kp (q := .r12) (by simp)).trans hX.r12, (reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp,
      (reg_all hm1 kp (q := .r15) (by simp)).trans hX.r15,
      (reg_of hm1 r13).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm),
      (reg_all hm1 kp (q := .r14) (by simp)).trans hX.r14⟩

/-- **Absorbing the message** (540 to 544). -/
theorem s540 {k : Nat} (hp : Placed code k)
    (hup : Spec (Labels.label HashTh.updL) HasherUpdate.Pre HasherUpdate.Post) : S540 k := by
  intro m hpre hP i d0 _ st hX
  obtain ⟨hwf, hm⟩ := zmatch hpre hX (Host.addrOf (k + 544)).toBitVec
  obtain ⟨hmR, -⟩ := mapR hpre hX.sh.sb.cf.kept
  ok_split w540_ok with kp bx dx si di sp r13 ra ww rg
  walk_open hp w540 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hws : WordsAt st.data.dmem (SP m) [(24, tO m i 32), (56, sT m i)] := hX.ws
  have hws1 : WordsAt st1.data.dmem (SP m) [(24, tO m i 32), (56, sT m i)] :=
    ws_walk hpre hws (frR hm1 hwf ww (r := 0) rfl (by decide)) (by simp [tblLim])
  have h40 : (Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 544)).toBitVec).load 0 40 8 =
      tO m i 32 := by
    rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 24]
    exact hws (24, tO m i 32) (by simp)
  refine zcall (o := 32) (len := 32) hup hpre hP hX hpc1 (frR hm1 hwf ww (r := 0) rfl (by decide)) (by decide)
    (by decide) (by decide) (hm1.kept hwf) hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    ((reg_of hm1 di).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)) ((reg_of hm1 si).trans h40)
    (by rw [reg_of hm1 dx]; rfl) (by decide) (by decide) (zP_eqs m i).2.2.2 hws1
    ⟨(reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm),
      (reg_all hm1 kp (q := .r12) (by simp)).trans hX.r12, (reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp,
      (reg_all hm1 kp (q := .r15) (by simp)).trans hX.r15,
      (reg_of hm1 r13).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm),
      (reg_all hm1 kp (q := .r14) (by simp)).trans hX.r14⟩

end

end X86.Pilot.NewCall0SSteps3
