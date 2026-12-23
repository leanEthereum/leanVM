module

public import NativeRustcVmX64.Field.ScaledFill.Model
public import NativeRustcVmX64.Spec.Scaled
public import NativeRustcVm.MemLemmas

/-!
# A cubic window of `Scaled::fill` on x86-64

The table invariant tracks the current monomial, its active window's power, the descriptors
and completed tables. A table step executes the unrolled lower half and the upper-half loop;
its symbolic expressions are checked against the three projections of `Scaled.window`.
-/

namespace NativeRustcVmX64.Field.ScaledFill

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Vm.ScaledFill
  NativeRustcVmX64.Field NativeRustcVmX64.Arrays NativeRustcVmX64.Field.Lin
  NativeRustcVmX64.Field.LinS
open NativeRustcVm (WordAt EWsAt EWAt ewOf)

@[expose] public section

/-- The tables. -/
abbrev dst (m : MachineData) : BitVec 64 := reg m .rdi
/-- `r`. -/
abbrev r0 (m : MachineData) : EW := ewOf m.dmem (reg m .rsi)
/-- Limb `t`'s monomial: `r`, `r·y`, then `r·y²`. -/
def mono (m : MachineData) : Nat → EW
  | 0 => r0 m
  | t + 1 => (mono m t).timesY
/-- The frame's base. -/
abbrev fb (m : MachineData) : BitVec 64 := stackBelow m 280
/-- Table `j`'s address. -/
abbrev tab (m : MachineData) (j : Nat) : BitVec 64 := dst m + BitVec.ofNat 64 (1536 * j)
/-- Completed groups of eleven tables. -/
def groups (m : MachineData) : Nat → Array (Array EW)
  | 0 => #[]
  | t + 1 => groups m t ++ Scaled.limb (mono m t)
/-- The tables done at limb `t`'s table `k`. -/
def done (m : MachineData) (t k : Nat) : Array (Array EW) :=
  groups m t ++ (limbAcc (mono m t) k).1
/-- The body's state. -/
abbrev B (m0 : MachineData) : MachineData → Prop :=
  Body m0 280 scaledFillStack ScaledFill.slots (dst m0) 50688

/-- The three `(base, count)` descriptors' words. -/
def Descs (m0 : MachineData) (d : DataMem) : Prop :=
  ∀ t < 3, WordAt d (fb m0 + BitVec.ofNat 64 (184 + 16 * t)) (UInt64.ofBitVec (tab m0 (11 * t))) ∧
      WordAt d (fb m0 + BitVec.ofNat 64 (192 + 16 * t)) 11

/-- The frame's words at limb `t`. -/
structure Loc (m0 : MachineData) (t : Nat) (d : DataMem) : Prop where
  w8 : WordAt d (fb m0 + BitVec.ofNat 64 8) (mono m0 t).c2
  w16 : WordAt d (fb m0 + BitVec.ofNat 64 16) (mono m0 t).c0
  w24 : WordAt d (fb m0 + BitVec.ofNat 64 24) (mono m0 t).c1
  w56 : WordAt d (fb m0 + BitVec.ofNat 64 56) t.toUInt64
  w64 : WordAt d (fb m0 + BitVec.ofNat 64 64) (UInt64.ofBitVec (tab m0 (11 * t + 11)))
  descs : Descs m0 d

/-- **At a table's head** (`NativeRustcVmX64.Vm.ScaledFill.label_3`, or past limb `t`'s last
table at `k = 11`): limb `t`, `k` of its tables done. -/
structure TInv (m0 : MachineData) (t k : Nat) (st : MachineData) : Prop where
  body : B m0 st
  loc : Loc m0 t st.dmem
  t3 : t < 3
  k11 : k ≤ 11
  r8 : reg st .r8 = tab m0 (11 * t + k)
  rbp : reg st .rbp = tab m0 (11 * t + k) + BitVec.ofNat 64 16
  r9 : reg st .r9 = (limbAcc (mono m0 t) k).2.c0.toBitVec
  r13 : reg st .r13 = (limbAcc (mono m0 t) k).2.c1.toBitVec
  r10 : reg st .r10 = (limbAcc (mono m0 t) k).2.c2.toBitVec
  sizes : ∀ j < 11 * t + k, ((done m0 t k).getD j #[]).size = 64
  tabs : ∀ j < 11 * t + k, EWsAt st.dmem (tab m0 j) ((done m0 t k).getD j #[]).toList

end

public section

/-! ## Addresses -/

section geo
variable {m0 : MachineData} (hpre : ScaledFillPre m0)
include hpre

theorem fb_toNat : (fb m0).toNat = (rspOf m0).toNat - 280 := stackBelow_toNat hpre.1.1

/-- The numbers: the tables don't wrap, the frame doesn't, they are apart. -/
theorem geo : (dst m0).toNat + 50688 ≤ 2 ^ 64 ∧ (fb m0).toNat + 288 ≤ 2 ^ 64 ∧
    ((dst m0).toNat + 50688 ≤ (fb m0).toNat ∨ (fb m0).toNat + 288 ≤ (dst m0).toNat) :=
  ⟨hpre.2.1.2, frame_noWrap hpre.1, hpre.2.2.1⟩

theorem tab_toNat {j : Nat} (hj : j < 33) : (tab m0 j).toNat = (dst m0).toNat + 1536 * j :=
  toNat_add_ofNat _ _ (by have := (geo hpre).1; omega)

theorem fbo_toNat {j : Nat} (hj : j < 288) :
    (fb m0 + BitVec.ofNat 64 j).toNat = (fb m0).toNat + j :=
  toNat_add_ofNat _ _ (by have := (geo hpre).2.1; omega)

end geo

theorem all_slotted (r : Reg64) (h : calleeSaved r = true) : r ∈ ScaledFill.slots.map (·.2) := by
  cases r <;> simp_all [calleeSaved, ScaledFill.slots]

/-! ## The model's tables -/

theorem size_groups (m : MachineData) (t : Nat) : (groups m t).size = 11 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [groups, Array.size_append, ih, limb_eq, size_limbAcc, Nat.mul_succ]

theorem size_done (m : MachineData) (t k : Nat) : (done m t k).size = 11 * t + k := by
  rw [done, Array.size_append, size_limbAcc, size_groups]

theorem done_succ_lt (m : MachineData) {t : Nat} (k : Nat) {j : Nat}
    (hj : j < 11 * t + k) : (done m t (k + 1)).getD j #[] = (done m t k).getD j #[] := by
  unfold done
  rw [limbAcc_succ, ← Array.push_append]
  have := size_done m t k
  unfold done at this
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, this]
  rw [ite_eq_right (by omega)]

theorem done_succ_eq (m : MachineData) (t k : Nat) :
    (done m t (k + 1)).getD (11 * t + k) #[] =
      (Scaled.window (limbAcc (mono m t) k).2).1 := by
  unfold done
  rw [limbAcc_succ, ← Array.push_append]
  have := size_done m t k
  unfold done at this
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, this, ite_true, Option.getD_some]

theorem done_next (m : MachineData) (t : Nat) : done m (t + 1) 0 = done m t 11 := by
  simp [done, groups, limb_eq, limbAcc]

end

/-! ## A table -/

public section

section table
variable [Host] {k : Nat}

theorem hb4 (hp : Placed code k) : b4.IsInfixAt Host.prog (k + b4Offset) :=
  b4_in_code.trans hp.1 (by simp [b4])
theorem hb5 (hp : Placed code k) : b5.IsInfixAt Host.prog (k + b5Offset) :=
  b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb6 (hp : Placed code k) : b6.IsInfixAt Host.prog (k + b6Offset) :=
  b6_in_code.trans hp.1 (by simp [b6])

/-- The upper-half loop, as `tableChain` runs it. -/
theorem tableChain_sound (hp : Placed code k) {env : Env} (hwf : env.WF) :
    ∀ (n : Nat) (S S' : SState) (st : MachineState), tableChain (n + 1) S = some S' →
      st.pc = Host.addrOf (k + b6Offset) → Match env S st.data →
      Eventually (step1 Host.exe)
        (fun st' ↦ st'.pc = Host.addrOf (k + b7Offset) ∧ Match env S' st'.data) st := by
  intro n
  induction n with
  | zero =>
    intro S S' st h hpc hm
    simp only [tableChain] at h
    split at h
    · rename_i S'' x hx
      split at h
      · rename_i hxe
        subst hxe
        cases h
        refine exec_at (hb6 hp) hx hwf (by intro l h; cases h) hpc hm fun st1 hm1 hpc1 ↦ ?_
        refine .done _ ⟨?_, hm1⟩
        simp only [PcOk, SBool.eval] at hpc1
        rw [hpc1, Nat.add_assoc, b6_next]
        rfl
      · cases h
    · cases h
  | succ n ih =>
    intro S S' st h hpc hm
    rw [tableChain] at h
    split at h
    · rename_i S'' x hx
      split at h
      · rename_i hxe
        subst hxe
        refine exec_at (hb6 hp) hx hwf (by intro l h; cases h) hpc hm fun st1 hm1 hpc1 ↦ ?_
        simp only [PcOk, SBool.eval] at hpc1
        exact ih S'' S' st1 h (hpc1.trans (hp.label label_4_at)) hm1
      · cases h
    · cases h

end table

/-! ## Frame words and table words -/

theorem wordOk_spec {S : SState} {o : Nat} {f : Form} (h : wordOk S o f = true) :
    ∃ v, (∀ i < 8, findWrite 1 (o + i) S.mem = some (v, i)) ∧ checkF 40 v f = true := by
  unfold wordOk at h
  split at h
  · rename_i v hv
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    exact ⟨v, fun i hi ↦ h.2 i hi, h.1⟩
  · cases h

theorem Descs.congr {m0 : MachineData} {d d' : DataMem} (hl : Descs m0 d)
    (h : ∀ j, 184 ≤ j → j < 232 →
      d'.get? (fb m0 + BitVec.ofNat 64 j) = d.get? (fb m0 + BitVec.ofNat 64 j)) : Descs m0 d' := by
  intro t ht
  obtain ⟨hb, hc⟩ := hl t ht
  exact ⟨wordAt_congr hb fun i hi ↦ by rw [addr_add, h _ (by omega) (by omega), ← addr_add],
    wordAt_congr hc fun i hi ↦ by rw [addr_add, h _ (by omega) (by omega), ← addr_add]⟩

theorem Loc.congr {m0 : MachineData} {t : Nat} {d d' : DataMem} (hl : Loc m0 t d)
    (h : ∀ j, (j < 32 ∨ (56 ≤ j ∧ j < 72) ∨ (168 ≤ j ∧ j < 288)) →
      d'.get? (fb m0 + BitVec.ofNat 64 j) = d.get? (fb m0 + BitVec.ofNat 64 j)) : Loc m0 t d' := by
  have hw : ∀ {o : Nat} {w : UInt64}, (o + 8 ≤ 32 ∨ (56 ≤ o ∧ o + 8 ≤ 72)) →
      WordAt d (fb m0 + BitVec.ofNat 64 o) w → WordAt d' (fb m0 + BitVec.ofNat 64 o) w :=
    fun ho hw ↦ wordAt_congr hw fun i hi ↦ by rw [addr_add, h _ (by omega), ← addr_add]
  exact ⟨hw (by omega) hl.w8, hw (by omega) hl.w16, hw (by omega) hl.w24,
    hw (by omega) hl.w56, hw (by omega) hl.w64, hl.descs.congr fun j hj hj' ↦ h j (by omega)⟩

theorem ofInt_ofNat_eq (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  rw [BitVec.ofInt_natCast]

theorem getD_lt {α : Type} {l : List α} {i : Nat} {d : α} (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

section table2
variable [Host] {k : Nat}

theorem hb7 (hp : Placed code k) : b7.IsInfixAt Host.prog (k + b7Offset) :=
  b7_in_code.trans hp.1 (by simp [b7])

/-- A table step writes its window and advances to the next table or the end of the group. -/
theorem table_step (hp : Placed code k) {m0 : MachineData} (hpre : ScaledFillPre m0) {t kk : Nat}
    (hk : kk < 11) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b5Offset))
    (hI : TInv m0 t kk st.data) :
    Eventually (step1 Host.exe) (fun st' ↦
      (kk + 1 < 11 ∧ st'.pc = Host.addrOf (k + b5Offset) ∧ TInv m0 t (kk + 1) st'.data) ∨
      (kk + 1 = 11 ∧ st'.pc = Host.addrOf (k + b8Offset) ∧ TInv m0 t 11 st'.data)) st := by
  have ht := hI.t3
  obtain ⟨hD, hFb, hap⟩ := geo hpre
  set j := 11 * t + kk with hjdef
  have hj : j < 33 := by omega
  have htj := tab_toNat hpre hj
  let E := Env.ofMachine st.data [(fb m0, 288), (tab m0 j, 1536)]
  have hwf : E.WF := by
    refine wf_two (stackOk_mono hpre.1 le_rfl) hI.body.kept ⟨fun i hi ↦ ?_, ?_⟩ ?_
    · rw [addr_add]; exact hI.body.kept _ (hpre.2.1.1 _ (by rw [NativeRustcVm.Field.scaledBytes_val]; omega))
    · show (tab m0 j).toNat + 1536 ≤ 2 ^ 64; omega
    · show (fb m0).toNat + 288 ≤ (tab m0 j).toNat ∨ (tab m0 j).toNat + 1536 ≤ (fb m0).toNat
      omega
  have hm : Match E tabS st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hI.body.rsp, ?_, ?_, trivial⟩ trivial trivial trivial
    · show reg st.data .r8 = tab m0 j + BitVec.ofInt 64 0
      rw [hI.r8, show BitVec.ofInt 64 0 = 0#64 by native_decide, BitVec.add_zero]
    · show reg st.data .rbp = tab m0 j + BitVec.ofInt 64 16
      rw [hI.rbp]; rfl
  have hr := tr.run
  unfold tableRun at hr
  split at hr
  rotate_left
  · cases hr
  rename_i S1 h5
  obtain ⟨S32, h32, h7⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨hx, hsp, hr8, hbp, hr9, hr13, hr10, hw, hent⟩ := tr_facts
  obtain ⟨hlen0, hlen8, hlen16⟩ := length_F
  refine exec_at (hb5 hp) h5 hwf (by intro l h; cases h) hpc hm fun st1 hm1 hpc1 ↦ ?_
  simp only [PcOk] at hpc1
  rw [Nat.add_assoc, b5_next] at hpc1
  refine Eventually.bind (tableChain_sound hp hwf 31 S1 S32 st1 h32 hpc1 hm1) fun st2 ⟨hpc2, hm2⟩ ↦ ?_
  refine exec_at (hb7 hp) h7 hwf (by intro l h; rw [tr_facts.1] at h; cases h) hpc2 hm2 fun st3 hm3 hpc3 ↦ .done _ ?_
  have hsame : ∀ p, ¬InRange (tab m0 j) 1536 p →
      ¬((fb m0).toNat + 32 ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 168 ∧
        (p.toNat < (fb m0).toNat + 56 ∨ (fb m0).toNat + 72 ≤ p.toNat)) →
      st3.data.dmem.get? p = st.data.dmem.get? p := fun p h1 h2 ↦
    hm3.get?_mem0 hwf fun ⟨w, hw', b, sz, hb, hlo, hhi⟩ ↦ by
      rcases hw w hw' with ⟨hr', hoff⟩ | ⟨hr', h32, hoff, hgap⟩
      · rw [hr'] at hb
        change some (tab m0 j, 1536) = some (b, sz) at hb
        cases hb
        exact h1 (by rw [Sym.inRange_iff (by omega)]; omega)
      · rw [hr'] at hb
        change some (fb m0, 288) = some (b, sz) at hb
        cases hb
        exact h2 ⟨by omega, by omega, by omega⟩
  have hfr : ∀ o, o < 32 ∨ (56 ≤ o ∧ o < 72) ∨ (168 ≤ o ∧ o < 288) →
      st3.data.dmem.get? (fb m0 + BitVec.ofNat 64 o) = st.data.dmem.get? (fb m0 + BitVec.ofNat 64 o) :=
    fun o ho ↦ hsame _ (by rw [Sym.inRange_iff (by omega), fbo_toNat hpre (by omega)]; omega)
      (by rw [fbo_toNat hpre (by omega)]; omega)
  have hbody : B m0 st3.data := by
    refine ⟨?_, fun p hp i hi ↦ ?_, fun r hr hn ↦ absurd (all_slotted r hr) hn, fun p hp ↦ ?_,
      fun p h ↦ hm3.kept hwf p (hI.body.kept p h)⟩
    · show st3.data.regs.get64 .rsp = _
      rw [hm3.regs .rsp _ hsp]; rfl
    · simp only [List.length_map, List.length_range] at hi
      have := slots_ok p hp
      rw [addr_add, hfr _ (by omega), ← addr_add]
      exact hI.body.frame p hp i (by simpa using hi)
    · rw [hsame p (fun h ↦ hp (Or.inl (inRange_sub hD (by omega) h))) fun h ↦ hp (Or.inr ?_)]
      · exact hI.body.same p hp
      · show InRange (fb m0) 280 p
        rw [Sym.inRange_iff (by omega)]
        omega
  have hloc : Loc m0 t st3.data.dmem := hI.loc.congr fun o ho ↦ hfr o (by omega)
  set q := (limbAcc (mono m0 t) kk).2
  have atom {r : Reg64} {c : UInt64} (h : reg st.data r = c.toBitVec) :
      Sound E [] c.toBitVec (atomF (r.idx + 1)) := by
    rw [← h, show reg st.data r = keyVal E [] (r.idx + 1) from
      (keyVal_reg (env := E) (tbl := []) r).symm]
    exact sound_atom _
  obtain ⟨hw0, hp0⟩ := window_forms limbProj_c0 (q := q) (atom hI.r9)
  obtain ⟨hw8, hp8⟩ := window_forms limbProj_c1 (q := q) (atom hI.r13)
  obtain ⟨hw16, hp16⟩ := window_forms limbProj_c2 (q := q) (atom hI.r10)
  have hlenW : (Scaled.window q).1.toList.length = 64 := hw0.length_eq.trans hlen0
  have written {pr : EW → UInt64} {fs : List Form} (hsz : fs.length = 64)
      (hwpr : List.Forall₂ (fun e F ↦ Sound E [] (pr e).toBitVec F) (Scaled.window q).1.toList fs)
      {i o : Nat} (hi : i < (Scaled.window q).1.toList.length) (ho : o ≤ 16)
      (hc : wordOk tr.out (24 * i + o) (fs.getD i []) = true) :
      WordAt st3.data.dmem (tab m0 j + BitVec.ofNat 64 (24 * i + o)) (pr (Scaled.window q).1.toList[i]) := by
    obtain ⟨v, hv, hc⟩ := wordOk_spec hc
    have a := wordAt_of_write hm3 (r := 1) rfl (by omega) hv
    have hs := sound_of_checkF (env := E) hc
    rw [getD_lt (by omega)] at hs
    have hm' := hwpr.get hi (by omega)
    simp only [List.get_eq_getElem] at hm'
    rwa [hs.eq hm', UInt64.ofBitVec_toBitVec] at a
  have hnew : EWsAt st3.data.dmem (tab m0 j) (Scaled.window q).1.toList := by
    refine NativeRustcVm.ewsAt_iff.mpr fun i hi ↦ NativeRustcVm.ewAt_iff.mpr ⟨?_, ?_, ?_⟩
    · simpa only [Nat.add_zero] using written hlen0 hw0 hi (o := 0) (by native_decide)
        (by simpa only [Nat.add_zero] using (hent i (by omega)).1)
    · rw [addr_add]
      exact written hlen8 hw8 hi (by native_decide) (hent i (by omega)).2.1
    · rw [addr_add]
      exact written hlen16 hw16 hi (by native_decide) (hent i (by omega)).2.2
  have hinv : ∀ kk', kk' = kk + 1 → TInv m0 t kk' st3.data := by
    rintro kk' rfl
    refine ⟨hbody, hloc, ht, by omega, ?_, ?_, ?_, ?_, ?_, fun j' hj' ↦ ?_, fun j' hj' ↦ ?_⟩
    · show st3.data.regs.get64 .r8 = _
      rw [hm3.regs .r8 _ hr8]
      change tab m0 j + BitVec.ofNat 64 1536 = _
      rw [addr_add]
      exact addr_eq (by omega)
    · show st3.data.regs.get64 .rbp = _
      rw [hm3.regs .rbp _ hbp]
      change tab m0 j + BitVec.ofNat 64 1552 = _
      rw [addr_add, addr_add]
      exact addr_eq (by omega)
    · obtain ⟨v, hv, hc⟩ := Option.map_eq_some_iff.mp hr9
      show st3.data.regs.get64 .r9 = _
      rw [hm3.regs .r9 v hv, (sound_of_checkF (env := E) hc).eq hp0, limbAcc_succ]
    · obtain ⟨v, hv, hc⟩ := Option.map_eq_some_iff.mp hr13
      show st3.data.regs.get64 .r13 = _
      rw [hm3.regs .r13 v hv, (sound_of_checkF (env := E) hc).eq hp8, limbAcc_succ]
    · obtain ⟨v, hv, hc⟩ := Option.map_eq_some_iff.mp hr10
      show st3.data.regs.get64 .r10 = _
      rw [hm3.regs .r10 v hv, (sound_of_checkF (env := E) hc).eq hp16, limbAcc_succ]
    · by_cases hlt : j' < j
      · rw [done_succ_lt m0 kk hlt]; exact hI.sizes j' hlt
      · rw [show j' = j by omega, done_succ_eq m0 t kk, ← Array.length_toList]; exact hlenW
    · by_cases hlt : j' < j
      · rw [done_succ_lt m0 kk hlt]
        refine ewsAt_congr (hI.tabs j' hlt) fun x hx ↦ ?_
        have hsz := hI.sizes j' hlt
        rw [Array.length_toList, hsz] at hx
        have htj' := tab_toNat hpre (show j' < 33 by omega)
        refine hsame _ ?_ ?_
        · rw [Sym.inRange_iff (by omega), toNat_add_ofNat (tab m0 j') x (by omega), htj']; omega
        · rw [toNat_add_ofNat (tab m0 j') x (by omega), htj']; omega
      · rw [show j' = j by omega, done_succ_eq m0 t kk]; exact hnew
  -- the exit
  rw [hx] at hpc3
  simp only [PcOk] at hpc3
  rw [eval_not, eval_cmp_eq] at hpc3
  have e1 : (Sym.ptr 1 1536).eval E = tab m0 j + BitVec.ofNat 64 1536 := rfl
  have e2 : (Sym.load 0 64 8).eval E = tab m0 (11 * t + 11) := by
    rw [eval_load, load_word (env := E) (r := 0) (o := 64) hI.loc.w64, UInt64.toBitVec_ofBitVec]
  have hcmp : (tab m0 j + BitVec.ofNat 64 1536 == tab m0 (11 * t + 11)) = decide (kk + 1 = 11) := by
    rw [addr_add, beq_add_left, ofNat_beq (by omega) (by omega)]
    simp only [decide_eq_decide]
    omega
  rw [e1, e2, hcmp] at hpc3
  by_cases hlast : kk + 1 = 11
  · rw [decide_eq_true hlast] at hpc3
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc3
    refine Or.inr ⟨hlast, ?_, hinv 11 hlast.symm⟩
    rw [hpc3, Nat.add_assoc, b7_next]
  · rw [decide_eq_false hlast] at hpc3
    simp only [Bool.not_false, ↓reduceIte] at hpc3
    have hlabel : label_3Offset = b5Offset := by native_decide
    exact Or.inl ⟨by omega, by simpa only [hlabel] using hpc3.trans (hp.label label_3_at), hinv _ rfl⟩

end table2

end

end NativeRustcVmX64.Field.ScaledFill
