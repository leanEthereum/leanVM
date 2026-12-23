module

public import ProverAsm.Keccak.X64.HashMany.PartCall

/-!
# The partial word's steps

From lane `w`'s load (`p1C`) to the padding's head (`padC`) when the tail has no partial word, else
to the first `memcpy` and after it (`p1_step`); from after call `j` to after call `j + 1`
(`mc_step`); from after the last call to the padding's head, the partial words XORed into the
lanes (`mc4_step`).
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak.Sponge

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

theorem mcC_rs : ∀ j, (mcC j).rs = pwRs := by intro j; unfold mcC; split <;> rfl

theorem mcC_dirty : ∀ j, (mcC j).dirty = [(0, 0, 48), (9, 0, 3136), (10, 0, 8)] := by
  intro j; unfold mcC; split <;> rfl

theorem mcC_bounds : ∀ j, (mcC j).bounds = frameC.bounds := by intro j; unfold mcC; split <;> rfl

theorem mcC_aliases : ∀ j, (mcC j).aliases = [(.ptr 9 (-8), 10, 0)] := by
  intro j; unfold mcC; split <;> rfl

theorem mcC_labels : ∀ j, (mcC j).labels = frameC.labels := by intro j; unfold mcC; split <;> rfl

theorem sv_pz_lane {j : Nat} (hj : j < 4) : sv σpz (90 + j) = .var (94 + j) := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem sv_pz_ne {i : Nat} (h : i < 90 ∨ 93 < i) : sv σpz i = .var i :=
  lookup_none' fun p hp => by
    simp only [σpz, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    dsimp only; omega

theorem sv_pd_lane (S : SState) {j : Nat} (hj : j < 4) :
    sv (σpd S) (90 + j) = vlaneAt ((S.vreg .mm0).getD []) j := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem sv_pd_ne (S : SState) {i : Nat} (h : i < 90 ∨ 93 < i) : sv (σpd S) i = .var i :=
  lookup_none' fun p hp => by
    simp only [σpd, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    dsimp only; omega

theorem sv_σ4_ne (S : SState) {i : Nat} (h : i < 84 ∨ 87 < i) : sv (σ4 S) i = .var i :=
  lookup_none' fun p hp => by
    simp only [σ4, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hp
    rcases hp with ⟨j, hj, rfl⟩ | rfl
    · dsimp only; omega
    · dsimp only; omega

section
variable [Kraken.Labels] {m0 : MachineData}

omit [Kraken.Labels] in
/-- No partial word: the partial words are zero. -/
theorem partW_zero (h : partN m0 = 0) (G j : Nat) : partW m0 G j = 0 := by
  have hXp : blkN m0 + 8 * wordsN m0 + partN m0 = lenN m0 := by
    have := Nat.div_add_mod (lenN m0) 136
    have := Nat.div_add_mod (lenN m0 % 136) 8
    unfold blkN wordsN partN; omega
  have hlen : (inputJ m0 G j).length ≤ blkN m0 + 8 * wordsN m0 := by
    unfold inputJ input
    have := List.length_take_le (lenN m0) ((dataB m0).drop ((4 * G + j) * lenN m0))
    omega
  unfold partW fromLeBytes
  rw [laneOf_congr (g := fun _ => 0) fun t _ => getD_of_length_le _ (by omega)]
  decide

/-- The partial word's base facts, for ghosts that agree below `80`, above `97` and at `88`, and a
state with the direction flag clear and `out` as it was. -/
theorem pwBase_of {g g' : Nat → BitVec 64} {d d' : MachineData} {G : Nat} (hb : PwBase m0 g d G)
    (hg : ∀ i, (i < 80 ∨ 97 < i ∨ i = 88) → g' i = g i) (hdf : d'.df = false)
    (hout : BytesAt d'.dmem (reg m0 .r8) (groupsOut m0 G)) : PwBase m0 g' d' G := by
  obtain ⟨-, h40, h64, hst, ⟨hG, hGA, -, h78, hlanes⟩, h88⟩ := hb
  exact ⟨hdf, by rw [hg 40 (by omega)]; exact h40, by rw [hg 64 (by omega)]; exact h64,
    fun i hi => by rw [hg _ (by omega)]; exact hst i hi,
    ⟨hG, groupAt_of_low (fun i hi => hg i (by omega)) hGA, hout, by rw [hg 78 (by omega)]; exact h78,
      fun i hi j hj => by rw [hg _ (by omega)]; exact hlanes i hi j hj⟩,
    by rw [hg 88 (by omega)]; exact h88⟩

end

section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}

/-- A walk whose calls return to the cut's return address. -/
theorem allOf_retIs {c : Cut2} {d : MachineData} :
    ∀ {lv : List Leaf}, lv.all (fun lf => retIs c.ret lf.stop) = true →
      AllOf (fun lf => lf.stop.RetOk (c.envAt k g d) k) lv
  | [], _ => trivial
  | x :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    refine ⟨?_, allOf_retIs h.2⟩
    have h1 := h.1
    show x.stop.RetOk (c.envAt k g d) k
    cases hs : x.stop with
    | call l i =>
      rw [hs] at h1
      simp only [retIs, beq_iff_eq] at h1
      show (c.envAt k g d).ret = (Host.addrOf (k + i)).toBitVec
      rw [h1]
      rfl
    | callAt t i => rw [hs] at h1; simp [retIs] at h1
    | _ => trivial

/-- A refuted leaf of a partial word's cut: its conditions do not hold. -/
theorem pw_refuted (hpre : HashManyPre S m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st) {G : Nat} (hG : G < outLenN m0 / 128)
    {lf : Leaf} (hr : refutes pwAtom 0 lf = true) : ¬CondsOk (A.envAt k g st.data) lf.conds := by
  obtain ⟨h4, hwl⟩ := len_facts hpre hG
  have h3 : ((A.envAt k g st.data).vars 3).toNat = lenN m0 := by
    show (g 3).toNat = _
    rw [show g 3 = m0.regs.get64 .rdx from hA.fixed.regs .rdx]; rfl
  exact not_condsOk (pw_atoms h3 h4) (by unfold blkN wordsN at hwl; omega) h4 hr

/-- `out` at a leaf of a partial word's cut, its writes in the frame and the return address's
slot. -/
theorem out_kept (hpre : HashManyPre S m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st) (hArs : A.rs = pwRs)
    (h40 : g 40 = alignedBase m0) (h64 : g 64 = alignedBase m0 - BitVec.ofNat 64 8) {G : Nat}
    (hG : G < outLenN m0 / 128) {S' : SState} (hm : Match (A.envAt k g st.data) S' st'.data)
    (hww : writesWithin S' pwLim = true) (hout : BytesAt st.data.dmem (reg m0 .r8) (groupsOut m0 G)) :
    BytesAt st'.data.dmem (reg m0 .r8) (groupsOut m0 G) := by
  obtain ⟨-, r9, r10, -⟩ := pw_regions (c := A.toCut) hArs g
  have r9' : (A.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    rw [← h40]; exact r9
  have r10' : (A.envAt k g st.data).regions[10]? =
      some (alignedBase m0 - BitVec.ofNat 64 8, 8) := by
    rw [← h64]; exact r10
  exact bytes_kept (hm.sameOutside_within hA.wf hww) hout fun i hi => out_not_pw hpre r9' (.inr r10')
    (by rw [groupsOut_length] at hi; unfold outLenN at hG ⊢; omega)

omit [Host] in
theorem writes_of_edge {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S' : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p S' lim = true) : writesWithin S' lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

omit [Host] in
theorem writes_of_call {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {A B : Cut2} {p : Nat} {S' : SState}
    {lim clim cp : List (Nat × Nat × Nat)} (h : callOk2 σ res resM A B p S' lim clim cp = true) :
    writesWithin S' lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, hww⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact hww

/-- **A call of the partial word**, its walk's checks: its leaves refuted or at the call. -/
theorem pw_call_step {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0) {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {j r : Nat} (hj : j < 4)
    (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st) {G : Nat} (hb : PwBase m0 g st.data G)
    (hl : ∀ i < 4, g (94 + i) = g (200 + 4 * wordsN m0 + i))
    (hw : ∀ i < j, g (80 + i) = partW m0 G i)
    (hArs : A.rs = pwRs) (hAd : A.dirty = [(0, 0, 48), (9, 0, 3136), (10, 0, 8)])
    (hbd : ∀ q ∈ frameC.bounds, q ∈ A.S.bounds) (hlab : A.labels = frameC.labels)
    (hAro : ∀ r ∈ roE, r ∈ A.ro) (hBrs : B.rs = pwRs)
    (hBd : B.dirty = [(0, 0, 48), (9, 0, 3136), (10, 0, 8)])
    (hBb : B.bounds = frameC.bounds) (hBal : B.aliases = [(.ptr 9 (-8), 10, 0)]) (hBi : B.i = r)
    {l : List Leaf} (hwk : pwWalk A = some l) (hret : l.all (fun lf => retIs A.ret lf.stop) = true)
    (hlv : l.all (pwLeaf l [.call "memcpy" r]) = true) {σ : List (Nat × Sym)}
    (hok : callOkF σ [] [(9, 1280, 80 + j)] A B 11 (leafSt l (.call "memcpy" r)) pwLim
      [(9, 1280, 1288)] [] = true)
    (hargs : argsOk j (leafSt l (.call "memcpy" r)) = true)
    (hσ : ∀ i, (i < 84 ∨ 87 < i) → sv σ i = .var i)
    (h4 : j = 3 → ∀ i < 3, (sv σ (84 + i)).eval (A.envAt k g st.data) = g (80 + i))
    (hn : NoNew m0 st.data) :
    Eventually tr (fun st2 =>
      ∃ g', At2 k m0 48 (Out S m0) (outH m0) B (McP (j + 1) m0) g' st2 ∧ NoNew m0 st2.data ∧
        g' 30 = g 30) st := by
  refine At2.walkR hR.lift hp hA (in_slot hpre hA (X := []) (by rw [hArs]; rfl) hlab hAro hb.2.1
    hb.2.2.1 fun _ _ h => by simp at h) hwk (allOf_retIs hret)
    (allOf_of_forall fun lf hlf st' hh => ?_)
  have hi := List.all_eq_true.mp hlv lf hlf
  simp only [pwLeaf, Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
    beq_iff_eq] at hi
  rcases hi with hr | ⟨hs, hS⟩
  · exact absurd hh.2.1 (pw_refuted hpre hA hb.2.2.2.2.1.1 hr)
  · obtain ⟨hm, -, hpc⟩ := hh
    rw [hS] at hm
    rw [hs] at hpc
    exact pw_call (B := B) (r := r) hR hpre hj hA hb hl hw hArs hAd hbd hlab hBrs hBd hBb hBal hBi hm hpc
      (callOk2_of_callOkF hok) hargs hσ h4 hn

/-- **After lane `w`'s load**: to the padding's head when the tail has no partial word, else
through the first call. -/
theorem p1_step {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) p1C (P1P m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      (∃ g', At2 k m0 48 (Out S m0) (outH m0) padC (PadP m0) g' st' ∧ NoNew m0 st'.data ∧
        g' 30 = g 30) ∨
        ∃ g', At2 k m0 48 (Out S m0) (outH m0) (mcC 1) (McP 1 m0) g' st' ∧ NoNew m0 st'.data ∧
          g' 30 = g 30) st := by
  obtain ⟨G, hb, hl⟩ := hA.p
  have hb' := hb
  obtain ⟨hdf, h40, h64, hst, ⟨hG, hGA, hout, h78, hlanes⟩, h88⟩ := hb'
  obtain ⟨l, hwk, hok⟩ := p1_ok
  simp only [pwOk0, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hret, hlv⟩, hz⟩, he⟩, hc⟩, hargs⟩ := hok
  refine At2.walkR hR.lift hp hA (in_slot hpre hA (X := []) rfl rfl (by decide) h40 h64
    fun _ _ h => by simp at h) hwk (allOf_retIs hret) (allOf_of_forall fun lf hlf st' hh => ?_)
  have hi := List.all_eq_true.mp hlv lf hlf
  simp only [pwLeaf, Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
    beq_iff_eq] at hi
  rcases hi with hr | ⟨hs, hS⟩ | ⟨hs, hS⟩
  · exact absurd hh.2.1 (pw_refuted hpre hA hG hr)
  · obtain ⟨hm, hcs, hpc⟩ := hh
    have hz1 := List.all_eq_true.mp hz lf hlf
    have hz2 : lf.conds.head? = some (partZero, true) := by simpa [hs] using hz1
    rw [hS] at hm
    rw [hs] at hpc
    obtain ⟨rest, hrest⟩ : ∃ rest, lf.conds = (partZero, true) :: rest := by
      cases h : lf.conds with
      | nil => rw [h] at hz2; cases hz2
      | cons x rest => rw [h] at hz2; cases hz2; exact ⟨rest, rfl⟩
    rw [hrest] at hcs
    have h3 : ((p1C.envAt k g st.data).vars 3).toNat = lenN m0 := by
      show (g 3).toNat = _
      rw [show g 3 = m0.regs.get64 .rdx from hA.fixed.regs .rdx]; rfl
    obtain ⟨h4, -⟩ := len_facts hpre hG
    have e9 := (pw_slots h3 h4).2.2.2.2.2.2.2.2
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((slotV 1136).eval (p1C.envAt k g st.data))
        ((slotV 1136).eval (p1C.envAt k g st.data))) (BitVec.ofNat 64 0) = true := hcs.1
    rw [e9] at h1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h1
    have hp0 : partN m0 = 0 := by
      have := congrArg BitVec.toNat h1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have he2 := edgeOk2_of_edgeOkF he
    have hg : ∀ i, (i < 90 ∨ 93 < i) → gOf σpz (p1C.envAt k g st.data) i = g i := fun i h => by
      simp only [gOf, sv_pz_ne h]; rfl
    refine .done _ (.inl ⟨_, next_pw (B := padC) hA hm hpc he2 rfl rfl (fun q hq => hq) rfl rfl rfl rfl
      (fun j hj => sv_pz_ne (by omega)) (sv_pz_ne (by omega)) (by rw [h64, h40]) ?_,
      hn.of_match hA.wf rfl hm, hg 30 (by omega)⟩)
    refine ⟨G, pwBase_of hb (fun i hi => hg i (by omega)) (hm.df.trans hdf)
      (out_kept hpre hA rfl h40 h64 hG hm (writes_of_edge he2) hout), fun j hj => ?_⟩
    have hw25 : wordsN m0 < 25 := by unfold wordsN; omega
    show (sv σpz (90 + j)).eval _ = _
    rw [sv_pz_lane hj, laneAt_xorWords_eq _ _ _ _ hw25, ← hlanes _ hw25 j hj, ← hl j hj]
    have := partW_zero hp0 G j
    unfold partW at this
    rw [this]
    exact BitVec.xor_zero.symm
  · obtain ⟨hm, -, hpc⟩ := hh
    rw [hS] at hm
    rw [hs] at hpc
    exact Eventually.monoR (pw_call (j := 0) (B := mcC 1) (r := 308) hR hpre (by decide)
      hA hb hl (fun i hi => absurd hi
      (Nat.not_lt_zero _)) rfl rfl (fun q hq => hq) rfl rfl rfl rfl rfl rfl hm hpc
      (callOk2_of_callOkF hc) hargs (fun i _ => rfl) (fun h => absurd h (by decide)) hn) fun _ h => .inr h

/-- **After call `j`** (1 to 3): to after call `j + 1`. -/
theorem mc_step {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    {j : Nat} (hj1 : 1 ≤ j) (hj : j < 4)
    (hA : At2 k m0 48 (Out S m0) (outH m0) (mcC j) (McP j m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      ∃ g', At2 k m0 48 (Out S m0) (outH m0) (mcC (j + 1)) (McP (j + 1) m0) g' st' ∧
        NoNew m0 st'.data ∧ g' 30 = g 30) st := by
  obtain ⟨G, hb, hl, hw, -⟩ := hA.p
  match j, hj1, hj with
  | 1, _, _ =>
    obtain ⟨l, hwk, hok⟩ := mc1_ok
    simp only [pwOkC, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hret, hlv⟩, hc⟩, hargs⟩ := hok
    exact pw_call_step (A := mcC 1) (B := mcC 2) (r := 321) hR hp hpre (by decide)
      hA hb hl hw rfl rfl (fun q hq => hq) rfl (by decide) rfl rfl rfl
      rfl rfl hwk hret hlv hc hargs (fun i _ => rfl) (fun h => absurd h (by decide)) hn
  | 2, _, _ =>
    obtain ⟨l, hwk, hok⟩ := mc2_ok
    simp only [pwOkC, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hret, hlv⟩, hc⟩, hargs⟩ := hok
    exact pw_call_step (A := mcC 2) (B := mcC 3) (r := 335) hR hp hpre (by decide)
      hA hb hl hw rfl rfl (fun q hq => hq) rfl (by decide) rfl rfl rfl
      rfl rfl hwk hret hlv hc hargs (fun i _ => rfl) (fun h => absurd h (by decide)) hn
  | 3, _, _ =>
    obtain ⟨l, hwk, hok, h3⟩ := mc3_ok
    simp only [pwOkC, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hret, hlv⟩, hc⟩, hargs⟩ := hok
    refine pw_call_step (A := mcC 3) (B := mcC 4) (r := 352) hR hp hpre (by decide)
      hA hb hl hw rfl rfl (fun q hq => hq) rfl (by decide) rfl rfl rfl
      rfl rfl hwk hret hlv hc hargs (fun i h => sv_σ4_ne _ h) (fun _ i hi => ?_) hn
    have := List.all_eq_true.mp h3 i (List.mem_range.mpr hi)
    rw [beq_iff_eq] at this
    rw [← eval_unblend, this]
    rfl

/-- **After the last call**: to the padding's head, the partial words XORed into the lanes. -/
theorem mc4_step {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) (mcC 4) (McP 4 m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      ∃ g', At2 k m0 48 (Out S m0) (outH m0) padC (PadP m0) g' st' ∧ NoNew m0 st'.data ∧
        g' 30 = g 30) st := by
  obtain ⟨G, hb, hl, hw, h84⟩ := hA.p
  have hb' := hb
  obtain ⟨hdf, h40, h64, hst, ⟨hG, hGA, hout, h78, hlanes⟩, h88⟩ := hb'
  obtain ⟨l, hwk, hok⟩ := mc4_ok
  simp only [pwOk4, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hret, hlv⟩, he⟩, hx⟩ := hok
  refine At2.walkR hR.lift hp hA (in_slot hpre hA (X := []) (by rw [mcC_rs]; rfl) (mcC_labels 4)
    (by decide) h40 h64 fun _ _ h => by simp at h) hwk (allOf_retIs hret)
    (allOf_of_forall fun lf hlf st' hh => ?_)
  have hi := List.all_eq_true.mp hlv lf hlf
  simp only [pwLeaf, Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
    beq_iff_eq] at hi
  rcases hi with hr | ⟨hs, hS⟩
  · exact absurd hh.2.1 (pw_refuted hpre hA hG hr)
  · obtain ⟨hm, -, hpc⟩ := hh
    rw [hS] at hm
    rw [hs] at hpc
    have he2 := edgeOk2_of_edgeOkF he
    have hg : ∀ i, (i < 90 ∨ 93 < i) →
        gOf (σpd (leafSt l (.at 994))) ((mcC 4).envAt k g st.data) i = g i := fun i h => by
      simp only [gOf, sv_pd_ne _ h]; rfl
    refine .done _ ⟨_, next_pw (B := padC) hA hm hpc he2 rfl rfl (fun q hq => hq) rfl rfl rfl rfl
      (fun j hj => sv_pd_ne _ (by omega)) (sv_pd_ne _ (by omega)) (by rw [h64, h40]) ?_,
      hn.of_match hA.wf rfl hm, hg 30 (by omega)⟩
    refine ⟨G, pwBase_of hb (fun i hi => hg i (by omega)) (hm.df.trans hdf)
      (out_kept hpre hA rfl h40 h64 hG hm (writes_of_edge he2) hout), fun j hj => ?_⟩
    have hw25 : wordsN m0 < 25 := by unfold wordsN; omega
    have hxj := List.all_eq_true.mp hx j (List.mem_range.mpr hj)
    rw [beq_iff_eq] at hxj
    show (sv (σpd (leafSt l (.at 994))) (90 + j)).eval _ = _
    rw [sv_pd_lane _ hj, ← eval_unblend, hxj, laneAt_xorWords_eq _ _ _ _ hw25, ← hlanes _ hw25 j hj,
      ← hl j hj]
    have hpw : g (if j < 3 then 84 + j else 83) = partW m0 G j := by
      by_cases h3 : j < 3
      · simp only [h3, ↓reduceIte]; exact h84 rfl j h3
      · simp only [h3, ↓reduceIte]; rw [show j = 3 by omega]; exact hw 3 (by decide)
    show BinOp.apply .xor .W64 (g (if j < 3 then 84 + j else 83)) (g (94 + j)) = _
    rw [hpw]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.xor_comm _ _

end

end

end ProverAsm.Keccak.X64.HashMany
