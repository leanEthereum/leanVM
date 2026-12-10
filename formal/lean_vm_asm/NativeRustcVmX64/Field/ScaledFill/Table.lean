module

public import NativeRustcVmX64.Field.ScaledFill.Model
public import NativeRustcVmX64.Spec.Scaled
public import NativeRustcVm.MemLemmas

/-!
# `Scaled::fill` on x86-64: the state, and a table

The body (`B`: `Arrays.Body` with the 176-byte frame, the outputs the tables), the frame's words
(`Loc`: the limb's monomial, its flag, its end, the two limbs' tables and counts), the invariant
at a table's head (`TInv t k`: limb `t`, `k` of its tables done, `done` the tables written so far
with their 64 entries each), and **`table_step`**: a table (`tableRun`) writes the model's
window of the power in R8's table (`window_forms`, `LinS.checkF`) and returns to the head with
the next window's power, or falls out of the limb after its eleventh table.
-/

namespace NativeRustcVmX64.Field.ScaledFill

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Vm.ScaledFill
  NativeRustcVmX64.Field NativeRustcVmX64.Arrays NativeRustcVmX64.Field.Lin
  NativeRustcVmX64.Field.LinS
open NativeRustcVm (WordAt EWsAt EWAt)

@[expose] public section

/-- The tables. -/
abbrev dst (m : MachineData) : BitVec 64 := reg m .rdi
/-- `r`. -/
abbrev r0 (m : MachineData) : EW := ewArg (reg m .rsi) (reg m .rdx)
/-- Limb `t`'s monomial: `r`, then `r·y`. -/
def mono (m : MachineData) (t : Nat) : EW := if t = 0 then r0 m else (r0 m).timesY
/-- The frame's base. -/
abbrev fb (m : MachineData) : BitVec 64 := stackBelow m 176
/-- Table `j`'s address. -/
abbrev tab (m : MachineData) (j : Nat) : BitVec 64 := dst m + BitVec.ofNat 64 (1024 * j)
/-- The tables done at limb `t`'s table `k`. -/
def done (m : MachineData) (t k : Nat) : Array (Array EW) :=
  (if t = 0 then #[] else Scaled.limb (r0 m)) ++ (limbAcc (mono m t) k).1
/-- The body's state. -/
abbrev B (m0 : MachineData) : MachineData → Prop :=
  Body m0 176 scaledFillStack ScaledFill.slots (dst m0) 22528

/-- The frame's words at limb `t`. -/
structure Loc (m0 : MachineData) (t : Nat) (d : DataMem) : Prop where
  w8 : WordAt d (fb m0 + BitVec.ofNat 64 8) (mono m0 t).c0
  w16 : WordAt d (fb m0 + BitVec.ofNat 64 16) (mono m0 t).c1
  flag : BytesAt d (fb m0 + BitVec.ofNat 64 24) [UInt8.ofNat t]
  w32 : WordAt d (fb m0 + BitVec.ofNat 64 32) (UInt64.ofBitVec (tab m0 (11 * t + 11)))
  w96 : WordAt d (fb m0 + BitVec.ofNat 64 96) (UInt64.ofBitVec (dst m0))
  w104 : WordAt d (fb m0 + BitVec.ofNat 64 104) 11
  w112 : WordAt d (fb m0 + BitVec.ofNat 64 112) (UInt64.ofBitVec (tab m0 11))
  w120 : WordAt d (fb m0 + BitVec.ofNat 64 120) 11

/-- **At a table's head** (`NativeRustcVmX64.Vm.ScaledFill.label_3`, or past limb `t`'s last
table at `k = 11`): limb `t`, `k` of its tables done. -/
structure TInv (m0 : MachineData) (t k : Nat) (st : MachineData) : Prop where
  body : B m0 st
  loc : Loc m0 t st.dmem
  t2 : t < 2
  k11 : k ≤ 11
  r8 : reg st .r8 = tab m0 (11 * t + k)
  r15 : reg st .r15 = tab m0 (11 * t + k) + BitVec.ofNat 64 24
  rsi : reg st .rsi = (limbAcc (mono m0 t) k).2.c0.toBitVec
  rdx : reg st .rdx = (limbAcc (mono m0 t) k).2.c1.toBitVec
  sizes : ∀ j < 11 * t + k, ((done m0 t k).getD j #[]).size = 64
  tabs : ∀ j < 11 * t + k, EWsAt st.dmem (tab m0 j) ((done m0 t k).getD j #[]).toList

end

public section

/-! ## Addresses -/

section geo
variable {m0 : MachineData} (hpre : ScaledFillPre m0)
include hpre

theorem fb_toNat : (fb m0).toNat = (rspOf m0).toNat - 176 := stackBelow_toNat hpre.1.1

/-- The numbers: the tables don't wrap, the frame doesn't, they are apart. -/
theorem geo : (dst m0).toNat + 22528 ≤ 2 ^ 64 ∧ (fb m0).toNat + 184 ≤ 2 ^ 64 ∧
    ((dst m0).toNat + 22528 ≤ (fb m0).toNat ∨ (fb m0).toNat + 184 ≤ (dst m0).toNat) :=
  ⟨hpre.2.1.2, frame_noWrap hpre.1, hpre.2.2⟩

theorem tab_toNat {j : Nat} (hj : j < 22) : (tab m0 j).toNat = (dst m0).toNat + 1024 * j :=
  toNat_add_ofNat _ _ (by have := (geo hpre).1; omega)

theorem fbo_toNat {j : Nat} (hj : j < 184) :
    (fb m0 + BitVec.ofNat 64 j).toNat = (fb m0).toNat + j :=
  toNat_add_ofNat _ _ (by have := (geo hpre).2.1; omega)

end geo

theorem all_slotted (r : Reg64) (h : calleeSaved r = true) : r ∈ ScaledFill.slots.map (·.2) := by
  cases r <;> simp_all [calleeSaved, ScaledFill.slots]

/-! ## The model's tables -/

theorem mono_zero (m : MachineData) : mono m 0 = r0 m := rfl
theorem mono_one (m : MachineData) : mono m 1 = (r0 m).timesY := rfl

theorem size_done (m : MachineData) {t : Nat} (ht : t < 2) (k : Nat) :
    (done m t k).size = 11 * t + k := by
  unfold done
  rw [Array.size_append, size_limbAcc]
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · rfl
  · rw [ite_eq_right (by decide), limb_eq, size_limbAcc]

theorem done_succ_lt (m : MachineData) {t : Nat} (ht : t < 2) (k : Nat) {j : Nat}
    (hj : j < 11 * t + k) : (done m t (k + 1)).getD j #[] = (done m t k).getD j #[] := by
  unfold done
  rw [limbAcc_succ, ← Array.push_append]
  have := size_done m ht k
  unfold done at this
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, this]
  rw [ite_eq_right (by omega)]

theorem done_succ_eq (m : MachineData) {t : Nat} (ht : t < 2) (k : Nat) :
    (done m t (k + 1)).getD (11 * t + k) #[] =
      (Scaled.window (limbAcc (mono m t) k).2).1 := by
  unfold done
  rw [limbAcc_succ, ← Array.push_append]
  have := size_done m ht k
  unfold done at this
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, this, ite_true, Option.getD_some]

theorem done_one_zero (m : MachineData) (j : Nat) :
    (done m 1 0).getD j #[] = (done m 0 11).getD j #[] := by
  simp [done, limb_eq, limbAcc, mono_zero]

end

/-! ## A table -/

public section

section table
variable [Host] {k : Nat}

theorem hb4 (hp : Placed code k) : b4.IsInfixAt Host.prog (k + b4Offset) :=
  b4_in_code.trans hp.1 (by simp [b4])
theorem hb5 (hp : Placed code k) : b5.IsInfixAt Host.prog (k + b5Offset) :=
  b5_in_code.trans hp.1 (by simp [b5])
theorem hb6 (hp : Placed code k) : b6.IsInfixAt Host.prog (k + b6Offset) :=
  b6_in_code.trans hp.1 (by simp [b6])

/-- **Sixteen turns** of `b5`, as `tableChain` runs them. -/
theorem tableChain_sound (hp : Placed code k) {env : Env} (hwf : env.WF) :
    ∀ (n : Nat) (S S' : SState) (st : MachineState), tableChain (n + 1) S = some S' →
      st.pc = Host.addrOf (k + b5Offset) → Match env S st.data →
      Eventually (step1 Host.exe)
        (fun st' ↦ st'.pc = Host.addrOf (k + b6Offset) ∧ Match env S' st'.data) st := by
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
        refine exec_at (hb5 hp) hx hwf (by intro l h; cases h) hpc hm fun st1 hm1 hpc1 ↦ ?_
        refine .done _ ⟨?_, hm1⟩
        simp only [PcOk, SBool.eval] at hpc1
        rw [hpc1, Nat.add_assoc, b5_next]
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
        refine exec_at (hb5 hp) hx hwf (by intro l h; cases h) hpc hm fun st1 hm1 hpc1 ↦ ?_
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

theorem Loc.congr {m0 : MachineData} {t : Nat} {d d' : DataMem} (hl : Loc m0 t d)
    (h : ∀ j, (j < 40 ∨ (96 ≤ j ∧ j < 128)) →
      d'.get? (fb m0 + BitVec.ofNat 64 j) = d.get? (fb m0 + BitVec.ofNat 64 j)) : Loc m0 t d' := by
  have hw : ∀ {o : Nat} {w : UInt64}, (o + 8 ≤ 40 ∨ (96 ≤ o ∧ o + 8 ≤ 128)) →
      WordAt d (fb m0 + BitVec.ofNat 64 o) w → WordAt d' (fb m0 + BitVec.ofNat 64 o) w :=
    fun ho hw ↦ wordAt_congr hw fun i hi ↦ by rw [addr_add, h _ (by omega), ← addr_add]
  exact ⟨hw (by omega) hl.w8, hw (by omega) hl.w16,
    fun i hi ↦ by
      simp only [List.length_singleton] at hi
      rw [addr_add, h _ (by omega), ← addr_add]; exact hl.flag i hi,
    hw (by omega) hl.w32, hw (by omega) hl.w96, hw (by omega) hl.w104, hw (by omega) hl.w112,
    hw (by omega) hl.w120⟩

theorem ofInt_ofNat_eq (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  rw [BitVec.ofInt_natCast]

theorem getD_lt {α : Type} {l : List α} {i : Nat} {d : α} (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

section table2
variable [Host] {k : Nat}

theorem hb7 (hp : Placed code k) : b7.IsInfixAt Host.prog (k + b7Offset) :=
  b7_in_code.trans hp.1 (by simp [b7])

/-- **A table**: from its head, the model's window of the power written in R8's table, back at
the head with the next window's power, or past the limb's last table at `b7`. -/
theorem table_step (hp : Placed code k) {m0 : MachineData} (hpre : ScaledFillPre m0) {t kk : Nat}
    (hk : kk < 11) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b4Offset))
    (hI : TInv m0 t kk st.data) :
    Eventually (step1 Host.exe) (fun st' ↦
      (kk + 1 < 11 ∧ st'.pc = Host.addrOf (k + b4Offset) ∧ TInv m0 t (kk + 1) st'.data) ∨
      (kk + 1 = 11 ∧ st'.pc = Host.addrOf (k + b7Offset) ∧ TInv m0 t 11 st'.data)) st := by
  have ht := hI.t2
  obtain ⟨hD, hFb, hap⟩ := geo hpre
  set j := 11 * t + kk with hjdef
  have hj : j < 22 := by omega
  have htj := tab_toNat hpre hj
  let E := Env.ofMachine st.data [(fb m0, 184), (tab m0 j, 1024)]
  have hwf : E.WF := by
    refine wf_two (stackOk_mono hpre.1 le_rfl) hI.body.kept ⟨fun i hi ↦ ?_, ?_⟩ ?_
    · rw [addr_add]; exact hI.body.kept _ (hpre.2.1.1 _ (by rw [NativeRustcVm.Field.scaledBytes_val]; omega))
    · show (tab m0 j).toNat + 1024 ≤ 2 ^ 64; omega
    · show (fb m0).toNat + (176 + 8) ≤ (tab m0 j).toNat ∨ (tab m0 j).toNat + 1024 ≤ (fb m0).toNat
      omega
  have hm : Match E tabS st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hI.body.rsp, ?_, ?_, trivial⟩ trivial trivial trivial
    · show reg st.data .r8 = tab m0 j + BitVec.ofInt 64 0
      rw [hI.r8, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    · show reg st.data .r15 = tab m0 j + BitVec.ofInt 64 24
      rw [hI.r15]; rfl
  have hr := tr.run
  unfold tableRun at hr
  split at hr
  rotate_left
  · cases hr
  rename_i S1 h5
  obtain ⟨S16, h16, h7⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨hx, hsp, hr8, hr15, hsi, hdx, hw, hent⟩ := tr_facts
  obtain ⟨hlen0, hlen8⟩ := length_F
  refine exec_at (hb4 hp) h5 hwf (by intro l h; cases h) hpc hm fun st1 hm1 hpc1 ↦ ?_
  simp only [PcOk] at hpc1
  rw [Nat.add_assoc, b4_next] at hpc1
  refine Eventually.bind (tableChain_sound hp hwf 15 S1 S16 st1 h16 hpc1 hm1) fun st2 ⟨hpc2, hm2⟩ ↦ ?_
  refine exec_at (hb6 hp) h7 hwf (by intro l h; rw [tr_facts.1] at h; cases h) hpc2 hm2 fun st3 hm3 hpc3 ↦ .done _ ?_
  -- memory
  have hsame : ∀ p, ¬InRange (tab m0 j) 1024 p →
      ¬((fb m0).toNat + 40 ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 80) →
      st3.data.dmem.get? p = st.data.dmem.get? p := fun p h1 h2 ↦
    hm3.get?_mem0 hwf fun ⟨w, hw', b, sz, hb, hlo, hhi⟩ ↦ by
      rcases hw w hw' with ⟨hr', hoff⟩ | ⟨hr', h40, hoff⟩
      · rw [hr'] at hb
        change some (tab m0 j, 1024) = some (b, sz) at hb
        cases hb
        exact h1 (by rw [Sym.inRange_iff (by omega)]; omega)
      · rw [hr'] at hb
        change some (fb m0, 184) = some (b, sz) at hb
        cases hb
        exact h2 ⟨by omega, by omega⟩
  have hfr : ∀ o, o < 40 ∨ (96 ≤ o ∧ o < 184) →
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
      · show InRange (fb m0) 176 p
        rw [Sym.inRange_iff (by omega)]
        omega
  have hloc : Loc m0 t st3.data.dmem := hI.loc.congr fun o ho ↦ hfr o (by omega)
  -- the model
  set q := (limbAcc (mono m0 t) kk).2 with hq
  have hq0 : Sound E [] (q.c0.toBitVec) (atomF (Reg64.rsi.idx + 1)) := by
    rw [← hI.rsi, show reg st.data .rsi = keyVal E [] (Reg64.rsi.idx + 1) from
      (keyVal_reg (env := E) (tbl := []) .rsi).symm]
    exact sound_atom _
  have hq8 : Sound E [] (q.c1.toBitVec) (atomF (Reg64.rdx.idx + 1)) := by
    rw [← hI.rdx, show reg st.data .rdx = keyVal E [] (Reg64.rdx.idx + 1) from
      (keyVal_reg (env := E) (tbl := []) .rdx).symm]
    exact sound_atom _
  obtain ⟨hw0, hp0⟩ := window_forms limbProj_c0 hq0
  obtain ⟨hw8, hp8⟩ := window_forms limbProj_c1 hq8
  have hlenW : (Scaled.window q).1.toList.length = 64 := hw0.length_eq.trans hlen0
  have hl0 : (windowF (atomF (Reg64.rsi.idx + 1))).1.length = 64 := hlen0
  have hl8 : (windowF (atomF (Reg64.rdx.idx + 1))).1.length = 64 := hlen8
  -- the new table
  have hnew : EWsAt st3.data.dmem (tab m0 j) (Scaled.window q).1.toList := by
    refine NativeRustcVm.ewsAt_iff.mpr fun i hi ↦ NativeRustcVm.ewAt_iff.mpr ⟨?_, ?_⟩
    · obtain ⟨v, hv, hc⟩ := wordOk_spec (hent i (by omega)).1
      have a := wordAt_of_write hm3 (r := 1) rfl (by omega) hv
      have hs := sound_of_checkF (env := E) hc
      rw [getD_lt (by omega)] at hs
      have hm' := hw0.get hi (by omega)
      simp only [List.get_eq_getElem] at hm'
      rw [hs.eq hm', UInt64.ofBitVec_toBitVec] at a
      exact a
    · obtain ⟨v, hv, hc⟩ := wordOk_spec (hent i (by omega)).2
      have a := wordAt_of_write hm3 (r := 1) rfl (by omega) hv
      have hs := sound_of_checkF (env := E) hc
      rw [getD_lt (by omega)] at hs
      have hm' := hw8.get hi (by omega)
      simp only [List.get_eq_getElem] at hm'
      rw [hs.eq hm', UInt64.ofBitVec_toBitVec, ← addr_add] at a
      exact a
  have hinv : ∀ kk', kk' = kk + 1 → TInv m0 t kk' st3.data := by
    rintro kk' rfl
    refine ⟨hbody, hloc, ht, by omega, ?_, ?_, ?_, ?_, fun j' hj' ↦ ?_, fun j' hj' ↦ ?_⟩
    · show st3.data.regs.get64 .r8 = _
      rw [hm3.regs .r8 _ hr8]
      show tab m0 j + BitVec.ofInt 64 1024 = _
      rw [show BitVec.ofInt 64 1024 = BitVec.ofNat 64 1024 by decide, addr_add]
      exact addr_eq (by omega)
    · show st3.data.regs.get64 .r15 = _
      rw [hm3.regs .r15 _ hr15]
      show tab m0 j + BitVec.ofInt 64 1048 = _
      rw [show BitVec.ofInt 64 1048 = BitVec.ofNat 64 1048 by decide, addr_add, addr_add]
      exact addr_eq (by omega)
    · obtain ⟨v, hv, hc⟩ := Option.map_eq_some_iff.mp hsi
      show st3.data.regs.get64 .rsi = _
      rw [hm3.regs .rsi v hv, (sound_of_checkF (env := E) hc).eq hp0, limbAcc_succ]
    · obtain ⟨v, hv, hc⟩ := Option.map_eq_some_iff.mp hdx
      show st3.data.regs.get64 .rdx = _
      rw [hm3.regs .rdx v hv, (sound_of_checkF (env := E) hc).eq hp8, limbAcc_succ]
    · by_cases hlt : j' < j
      · rw [done_succ_lt m0 ht kk hlt]; exact hI.sizes j' hlt
      · rw [show j' = j by omega, done_succ_eq m0 ht kk, ← Array.length_toList]; exact hlenW
    · by_cases hlt : j' < j
      · rw [done_succ_lt m0 ht kk hlt]
        refine ewsAt_congr (hI.tabs j' hlt) fun x hx ↦ ?_
        have hsz := hI.sizes j' hlt
        rw [Array.length_toList, hsz] at hx
        have htj' := tab_toNat hpre (show j' < 22 by omega)
        refine hsame _ ?_ ?_
        · rw [Sym.inRange_iff (by omega), toNat_add_ofNat (tab m0 j') x (by omega), htj']; omega
        · rw [toNat_add_ofNat (tab m0 j') x (by omega), htj']; omega
      · rw [show j' = j by omega, done_succ_eq m0 ht kk]; exact hnew
  -- the exit
  rw [hx] at hpc3
  simp only [PcOk] at hpc3
  rw [eval_not, eval_cmp_eq] at hpc3
  have e1 : (Sym.ptr 1 1024).eval E = tab m0 j + BitVec.ofNat 64 1024 := by
    rw [show BitVec.ofNat 64 1024 = BitVec.ofInt 64 1024 by decide]
    rfl
  have e2 : (Sym.load 0 32 8).eval E = tab m0 (11 * t + 11) := by
    have hb0 : E.base 0 = fb m0 := rfl
    have hm0 : E.mem0 = st.data.dmem := rfl
    rw [eval_load, load_word (env := E) (r := 0) (o := 32) (by rw [hb0, hm0]; exact hI.loc.w32),
      UInt64.toBitVec_ofBitVec]
  have hcmp : (tab m0 j + BitVec.ofNat 64 1024 == tab m0 (11 * t + 11)) = decide (kk + 1 = 11) := by
    rw [addr_add, beq_add_left, ofNat_beq (by omega) (by omega)]
    simp only [decide_eq_decide]
    omega
  rw [e1, e2, hcmp] at hpc3
  by_cases hlast : kk + 1 = 11
  · rw [decide_eq_true hlast] at hpc3
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc3
    refine Or.inr ⟨hlast, ?_, hinv 11 hlast.symm⟩
    rw [hpc3, Nat.add_assoc, b6_next]
  · rw [decide_eq_false hlast] at hpc3
    simp only [Bool.not_false, ↓reduceIte] at hpc3
    exact Or.inl ⟨by omega, hpc3.trans (hp.label label_3_at), hinv _ rfl⟩

end table2

end

end NativeRustcVmX64.Field.ScaledFill
