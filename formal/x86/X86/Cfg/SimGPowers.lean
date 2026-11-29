module

public import X86.Cfg.SimAt
public import X86.Pilot.GPowersTask
public meta import X86.Code.F.New_call_40
public meta import X86.Sym
public meta import X86.Cfg.SimAt

/-!
# `field::g_powers`' pool task, by symbolic cuts

`X86.Pilot.GPowersTask.spec` again, by `X86.Cfg.At`: three cuts (the entry, the loop's head at 12, back from `g_pow`
at 16), each edge one decision; what is left is the frame's growth, slot `i`'s region and the slots' values.
-/

namespace X86.Cfg.GPowers

open X86 X86.Sym X86.Code.F.New_call_40 X86.Pilot X86.Pilot.GPowersTask

@[expose] public section

/-- The caller's words: the pushes and the return address. -/
def ws : List Write :=
  [⟨0, 120, 8, .var 1⟩, ⟨0, 128, 8, .var 12⟩, ⟨0, 136, 8, .var 14⟩, ⟨0, 144, 8, .var 15⟩, ⟨0, 152, 8, .var 16⟩]

def cE : Cut := Cut.entry 152 [(5, 8)]

/-- The loop's head: `i` (ghost 18) in R14, the slots' base (19) in R15. -/
def cH : Cut where
  i := 12
  rs := [(17, 160)]
  regs := [(.rsp, .ptr 0 112), (.rbx, .var 3), (.r14, .var 18), (.r15, .var 19), (.rbp, .var 7), (.r13, .var 13)]
  words := ws
  ret := 16

/-- Slot `i`'s address. -/
def slot : Sym := .bin .add .W64 (.var 19) (.bin .mul .W64 (.var 18) (.lit 8))

/-- Back from `g_pow`: its result (21) in RAX, slot `i` a region (base 20). -/
def cC : Cut where
  i := 16
  rs := [(17, 160), (20, 8)]
  regs := [(.rsp, .ptr 0 112), (.rax, .var 21), (.rbx, .var 3), (.r12, .bin .add .W64 (.var 18) (.lit 1)),
    (.r14, .var 18), (.r15, .var 19), (.rbp, .var 7), (.r13, .var 13)]
  words := ws
  aliases := [(slot, 1, 0)]

sym_walk wA := run code jumps [12] 0 cE.S
sym_walk wL := run code jumps [12] 12 cH.S
sym_walk wC := run code jumps [12] 16 cC.S

def σH : List (Nat × Sym) := [(18, .var 4), (19, .load 1 0 8)]
def σN : List (Nat × Sym) := [(18, .bin .add .W64 (.var 18) (.lit 1))]

theorem okE : exitOk 152 cE wA.S0 (.var 16) [] = true := by decide +kernel
theorem okH : edgeOk σH cE cH 1 wA.S1 [(0, 112, 152)] = true := by decide +kernel
theorem okL : callOk [(20, slot)] [(.rax, 21)] cH cC 1 wL.S0 [(0, 104, 112)] [(0, 0, 104)] = true := by
  decide +kernel
theorem okN : edgeOk σN cC cH 1 wC.S0 [(1, 0, 8)] = true := by decide +kernel
theorem okR : exitOk 152 cC wC.S1 (.var 16) [(1, 0, 8)] = true := by decide +kernel


section
variable [Host]

/-- The head's index `i`. -/
def iOf (g : Nat → BitVec 64) : Nat := (g 18).toNat

/-- What the head and back from `g_pow` may have changed: the slots before `i`, the frame. -/
def XG (m : MachineData) (g : Nat → BitVec 64) : BitVec 64 → Prop := Xr m (8 * (iOf g - sOf m))

/-- At the head: `s ≤ i < e`, the slots' base in R15, slots `s..i` written. -/
def PH (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  sOf m ≤ iOf g ∧ iOf g < eOf m ∧ g 19 = baseOf m ∧
    ∀ t, sOf m ≤ t → t < iOf g → word d.dmem (slotA m t) = gpowE m (t % 2 ^ 32)

/-- Back from `g_pow`: the head's facts, slot `i` region 1, `g_pow(i as u32)` in RAX. -/
def PC (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PH m g d ∧ g 20 = slotA m (iOf g) ∧ g 21 = gpowE m (iOf g % 2 ^ 32)

/-- **The call**: from the head, `g_pow(i as u32)`. -/
theorem callStep {k : Nat} (hp : Placed code k) (hg : Spec (Labels.label gpowL) GPow.Pre GPow.Post) {m : MachineData}
    (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState} (hH : At k m 152 cH (XG m) (PH m) g st) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At k m 152 cC (XG m) (PC m) g' st2 ∧ iOf g' = iOf g) st := by
  obtain ⟨hge, hlt, h19, hdone⟩ := hH.p
  have hF : g 17 = F m := hH.fixed.base_eq
  have k0 := hpre.kNw
  have o0 := hpre.oNw
  have oK := hpre.oK
  unfold NoWrap at k0 o0
  unfold Apart at oK
  have hn : 8 * (iOf g - sOf m) ≤ 8 * (eOf m - sOf m) := by omega
  have hR0 : (cH.envAt k g st.data).regions[0]? = some (F m, 160) := by rw [← hF]; rfl
  have f152 : ∀ {a lo hi}, hi ≤ 152 → InLim (cH.envAt k g st.data) [(0, lo, hi)] a → InRange (F m) 152 a :=
    fun hle h => (inLim_single hR0 (hpre.kNw.mono (by omega)) h).mono hle
  refine hH.walk hp wL (by walk_ret) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hk1, hs1⟩ := hH.leaf hm1 (lim := [(0, 104, 112)]) (by decide +kernel)
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 104 :=
    (hm1.regs .rsp (.ptr 0 104) (by decide +kernel)).trans (eval_ptr hR0 104)
  have hfr1 : SameOutside m.dmem st1.data.dmem (Xr m (8 * (iOf g - sOf m))) :=
    (hH.frame.trans hs1).mono fun a h => h.elim id fun h => Or.inr (f152 (by decide) h)
  have hFd : GPow.F st1.data = F m := by unfold GPow.F; rw [hsp1]; exact BitVec.add_sub_cancel _ _
  obtain ⟨t1, t2⟩ := tbl hpre hn hfr1
  have he : GPow.eOf st1.data = iOf g % 2 ^ 32 := by
    unfold GPow.eOf
    rw [hm1.regs .rdi (.un .trunc .W32 (.var 18)) (by decide +kernel)]
    exact trunc_mod (g 18)
  have hslot : slot.eval (cH.envAt k g st.data) = slotA m (iOf g) := by
    show BinOp.apply .add .W64 (g 19) (BinOp.apply .mul .W64 (g 18) (BitVec.ofNat 64 8)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h19]
    unfold slotA iOf
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
    omega
  have hsE := slot_eq (m := m) hge
  refine (hH.call hm1 hpc1 hg (gpre hpre hsp1 hk1 hn hfr1) (clim := [(0, 0, 104)])
    (fun d2 hq => ⟨hq.2.1.mono fun a h => inLim_of_inRange hR0 (hpre.kNw.mono (by omega)) (by rwa [hFd] at h),
      hq.2.2⟩) rfl okL fun st2 hq =>
      ⟨?_, fun q hq => ?_, fun a h => ?_, ⟨⟨hge, hlt, h19, fun t h1 h2 => ?_⟩, hslot, ?_⟩⟩
    ).mono fun st2 h => ⟨_, h, rfl⟩
  · intro r hr b n hb
    obtain _ | _ | r := r
    · omega
    · simp only [Cut.regions_get, cC, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      change Mapped m.dmem (slot.eval (cH.envAt k g st.data)) 8 ∧ NoWrap (slot.eval (cH.envAt k g st.data)) 8 ∧ _
      rw [hslot, hsE]
      refine ⟨hpre.oMap.shift (by omega), hpre.oNw.shift (by omega) (by omega),
        fun r2 b2 n2 hne hb2 => ?_⟩
      obtain _ | _ | r2 := r2
      · simp only [Cut.regions_get, cC, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        change Apart (slot.eval (cH.envAt k g st.data)) 8 (g 17) 160
        rw [hslot, hsE, hF]
        range_omega
      · exact absurd rfl hne
      · simp [Cut.regions, cC] at hb2
    · simp [Cut.regions, cC] at hb
  · simp only [cC, List.mem_singleton] at hq
    subst hq
    exact (BitVec.add_zero _).symm
  · rcases h with h | h | h
    · exact h
    · exact Or.inr (f152 (by decide) h)
    · exact Or.inr (f152 (by decide) h)
  · change t < iOf g at h2
    rw [((hs1.trans hq.2.1).word fun j hj hin => hin.elim
      (fun h => slot_notF hpre h1 (by omega) hj (f152 (by decide) h))
      fun h => slot_notF hpre h1 (by omega) hj ((by rwa [hFd] at h : InRange (F m) 104 _).mono (by omega)))]
    exact hdone t h1 h2
  · show st2.data.regs.get64 .rax = gpowE m (iOf g % 2 ^ 32)
    rw [hq.1, gpowM_eq, he]
    exact gpowE_congr t1 t2 (Nat.mod_lt _ (by decide))

/-- **The slot**: `g_pow(i as u32)` into slot `i`; the head at `i + 1`, or the return. -/
theorem slotStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g : Nat → BitVec 64}
    {st : MachineState} (hC : At k m 152 cC (XG m) (PC m) g st) :
    Eventually (step1 Host.exe)
      (fun st' => Ret m st' ∨ ∃ g', At k m 152 cH (XG m) (PH m) g' st' ∧ iOf g' = iOf g + 1) st := by
  obtain ⟨⟨hge, hlt, h19, hdone⟩, h20, h21⟩ := hC.p
  have o0 := hpre.oNw
  unfold NoWrap at o0
  have h64 : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hlt' : (g 18).toNat < eOf m := hlt
  have hR1 : (cC.envAt k g st.data).regions[1]? = some (slotA m (iOf g), 8) := by rw [← h20]; rfl
  have hsE := slot_eq (m := m) hge
  have hsn : NoWrap (slotA m (iOf g)) 8 := by rw [hsE]; exact hpre.oNw.shift (by omega) (by omega)
  have h3 : g 3 = m.regs.get64 .rdx := hC.fixed.regs .rdx
  have key : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.var 3) (.bin .add .W64 (.var 18) (.lit 1)))).eval
      (cC.envAt k g st.data) = b → (b = true ↔ iOf g + 1 ≠ eOf m) := by
    intro b hb
    change (!(CmpOp.apply .eq .W64 (g 3) (BinOp.apply .add .W64 (g 18) (BitVec.ofNat 64 1)))) = b at hb
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, h3] at hb
    rw [← hb, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [Width.bits]
    unfold iOf eOf at *
    omega
  have hX : ∀ a, XG m g a ∨ InLim (cC.envAt k g st.data) [(1, 0, 8)] a → Xr m (8 * (iOf g + 1 - sOf m)) a := by
    rintro a ((h | h) | h)
    · exact Or.inl (h.mono (by omega))
    · exact Or.inr h
    · have := inLim_single hR1 hsn h
      rw [hsE] at this
      exact Or.inl (this.widen (by omega) (hpre.oNw.mono (by unfold eOf at hlt ⊢; omega)) (by decide))
  have after : ∀ (S : SState) (st' : MachineState), Match (cC.envAt k g st.data) S st'.data →
      loadSym S.mem 1 0 8 = .var 21 → writesWithin S [(1, 0, 8)] = true → S.regions = [160, 8] →
      ∀ t, sOf m ≤ t → t < iOf g + 1 → word st'.data.dmem (slotA m t) = gpowE m (t % 2 ^ 32) := by
    intro S st' hm' hw hww hr t h1 h2
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (slotA m (iOf g)) 8) :=
      (hC.leaf hm' hww).2.mono fun a h => inLim_single hR1 hsn h
    rcases Nat.lt_or_ge t (iOf g) with h | h
    · rw [hf.word fun j hj => by rw [slot_eq h1, hsE]; unfold eOf at o0 hlt; range_omega]
      exact hdone t h1 h
    · obtain rfl : t = iOf g := by omega
      rw [show slotA m (iOf g) = slotA m (iOf g) + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm,
        hm'.word hC.wf (r := 1) (sz := 8) (by rw [hr]; rfl) hR1 (by decide), hw]
      exact h21
  have hi1 : iOf (gOf σN (cC.envAt k g st.data)) = iOf g + 1 := by
    show (BinOp.apply .add .W64 (g 18) (BitVec.ofNat 64 1)).toNat = (g 18).toNat + 1
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine hC.walk hp wC (by walk_ret) ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hn := (key _ hc.1).mp rfl
    have hd := after _ st' hm' (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine ⟨_, hC.next (B := cH) hm' hpc' okN (fresh_none (by decide)) (fun q hq => by cases hq)
      (fun a h => by show Xr m _ a; rw [hi1]; exact hX a h) ⟨by rw [hi1]; omega, by rw [hi1]; omega, h19,
        by rw [hi1]; exact hd⟩, hi1⟩
  · have hn : iOf g + 1 = eOf m := by
      have := key _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hd := after _ st' hm' (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨hpc2, hsp2, hsv, hso⟩ := hC.exit hm' hpc' okR
    exact ⟨hpc2, hsp2, fun t h1 h2 => hd t h1 (by omega), hso.mono fun a h => by rw [← hn]; exact hX a h, hsv⟩

/-- **The contract**, `GPowersTask.spec`'s. -/
theorem spec {k : Nat} (hp : Placed code k) (hg : Spec (Labels.label gpowL) GPow.Pre GPow.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hwf : (Env.ofMachine m [(F m, 160), (m.regs.get64 .rdi, 8)] (fixedG m 152) (Host.addrOf (k + 0)).toBitVec).WF :=
    Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.cMap, hpre.cNw⟩, trivial⟩ (List.pairwise_pair.mpr hpre.cK.symm)
  have hE : At k m 152 cE (fun _ => InRange (F m) 152) (fun _ _ => True) (fixedG m 152) ⟨m, Host.addrOf k⟩ :=
    At.entry hwf trivial
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.var 4) (.var 3))).eval
      (cE.envAt k (fixedG m 152) m) = b → (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    change (!(CmpOp.apply .ult .W64 (m.regs.get64 .rsi) (m.regs.get64 .rdx))) = b at hb
    simp only [CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine hE.walk hp wA (by walk_ret) ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · have hes := (hcond _ hc.1).mp rfl
    obtain ⟨hpc2, hsp2, hsv, hso⟩ := hE.exit hm' hpc' okE
    exact ⟨hpc2, hsp2, fun t h1 h2 => absurd h2 (by omega),
      hso.mono fun a h => h.elim Or.inr fun h => absurd h not_inLim_nil, hsv⟩
  · have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hi0 : iOf (gOf σH (cE.envAt k (fixedG m 152) (⟨m, Host.addrOf k⟩ : MachineState).data)) = sOf m := rfl
    have h19 : gOf σH (cE.envAt k (fixedG m 152) m) 19 = baseOf m :=
      (load_eq (m := m) (R := [(F m, 160), (m.regs.get64 .rdi, 8)]) (vars := fixedG m 152)
        (ret := (Host.addrOf (k + 0)).toBitVec) (r := 1) rfl hpre.cMap (by decide)).trans (by rw [BitVec.add_zero]; rfl)
    have hH := hE.next (B := cH) hm' hpc' okH (fresh_none (by decide)) (fun q hq => by cases hq) (X' := XG m)
      (P' := PH m)
      (fun a h => Or.inr (h.elim id fun h => inLim_single (b := F m) rfl (hpre.kNw.mono (by omega)) h))
      ⟨by omega, by omega, h19, fun t h1 h2 => absurd h2 (by omega)⟩
    exact Sym.loop (Q := Ret m) (fun n st => ∃ g, n = eOf m - iOf g ∧ At k m 152 cH (XG m) (PH m) g st)
      (fun _ st ⟨g, hn, hH⟩ => (callStep hp hg hpre hH).bind fun st2 ⟨g2, hC, hi2⟩ =>
        (slotStep hp hpre hC).mono fun st' h => h.elim .inl fun ⟨g3, hH3, hi3⟩ =>
          .inr ⟨_, by have := hH.p.2.1; omega, g3, rfl, hH3⟩) ⟨_, rfl, hH⟩

end

end

end X86.Cfg.GPowers
