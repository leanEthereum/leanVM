module

public import NativeRustcVmArm.Field.ScaledFill.Model
public import NativeRustcVmArm.Spec.Scaled
public import NativeRustcVm.MemLemmas
public import NativeRustcVmArm.Basic
public import NativeRustcVmArm.Arrays.Common

/-!
# `Scaled::fill` on AArch64: the state, and a table

The body (`B`: `Arrays.Body` with the 272-byte frame, the outputs the tables), the frame's words
(`Loc`: the descriptors' address, the limb flag, the limb's monomial, its end, the two limbs'
tables and counts), the invariant at a table's head (`TInv t k`: limb `t`, `k` of its tables done,
`done` the tables written so far with their 64 entries each), and **`table_step`**: a table (`b4`)
writes the model's window of the power in X11's table (`window_forms`, `LinS.checkF`) and returns
to the head with the next window's power, or falls out of the limb after its eleventh table.
-/

namespace NativeRustcVmArm.Field.ScaledFill

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Vm.ScaledFill
  NativeRustcVmArm.Field NativeRustcVmArm.Arrays NativeRustcVmArm.Field.Lin
  NativeRustcVmArm.Field.LinS
open NativeRustcVm (WordAt EWsAt EWAt)

@[expose] public section

/-- The tables. -/
abbrev dst (m : MachineData) : BitVec 64 := m.regs.X0.toBitVec
/-- `r`. -/
abbrev r0 (m : MachineData) : EW := ⟨m.regs.X1, m.regs.X2⟩
/-- Limb `t`'s monomial: `r`, then `r·y`. -/
def mono (m : MachineData) (t : Nat) : EW := if t = 0 then r0 m else (r0 m).timesY
/-- The frame's base. -/
abbrev fb (m : MachineData) : BitVec 64 := stackBelow m 272
/-- Table `j`'s address. -/
abbrev tab (m : MachineData) (j : Nat) : BitVec 64 := dst m + BitVec.ofNat 64 (1024 * j)
/-- The tables done at limb `t`'s table `k`. -/
def done (m : MachineData) (t k : Nat) : Array (Array EW) :=
  (if t = 0 then #[] else Scaled.limb (r0 m)) ++ (limbAcc (mono m t) k).1
/-- The body's state. -/
abbrev B (m0 : MachineData) : MachineData → Prop :=
  Body m0 272 scaledFillStack ScaledFill.slots (dst m0) 22528

/-- The flag's four bytes. -/
def flagBytes (t : Nat) : List UInt8 := (List.range 4).map (byteOf (BitVec.ofNat 64 t))

/-- The frame's words at limb `t`. -/
structure Loc (m0 : MachineData) (t : Nat) (d : DataMem) : Prop where
  w8 : WordAt d (fb m0 + BitVec.ofNat 64 8) (UInt64.ofBitVec (fb m0 + BitVec.ofNat 64 144))
  flag : BytesAt d (fb m0 + BitVec.ofNat 64 20) (flagBytes t)
  w24 : WordAt d (fb m0 + BitVec.ofNat 64 24) (mono m0 t).c0
  w32 : WordAt d (fb m0 + BitVec.ofNat 64 32) (mono m0 t).c1
  w40 : WordAt d (fb m0 + BitVec.ofNat 64 40) (UInt64.ofBitVec (tab m0 (11 * t + 11)))
  w144 : WordAt d (fb m0 + BitVec.ofNat 64 144) (UInt64.ofBitVec (dst m0))
  w152 : WordAt d (fb m0 + BitVec.ofNat 64 152) 11
  w160 : WordAt d (fb m0 + BitVec.ofNat 64 160) (UInt64.ofBitVec (tab m0 11))
  w168 : WordAt d (fb m0 + BitVec.ofNat 64 168) 11

/-- **At a table's head** (`label_4`, or past limb `t`'s last table at `k = 11`): limb `t`, `k`
of its tables done. -/
structure TInv (m0 : MachineData) (t k : Nat) (st : MachineData) : Prop where
  body : B m0 st
  loc : Loc m0 t st.dmem
  t2 : t < 2
  k11 : k ≤ 11
  r11 : st.regs.X11.toBitVec = tab m0 (11 * t + k)
  r13 : st.regs.X13.toBitVec = 27#64
  r8 : st.regs.X8 = (limbAcc (mono m0 t) k).2.c0
  r9 : st.regs.X9 = (limbAcc (mono m0 t) k).2.c1
  sizes : ∀ j < 11 * t + k, ((done m0 t k).getD j #[]).size = 64
  tabs : ∀ j < 11 * t + k, EWsAt st.dmem (tab m0 j) ((done m0 t k).getD j #[]).toList

end

public section

/-! ## Helpers -/

theorem getD_lt {α : Type} {l : List α} {i : Nat} {d : α} (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem addr_eq {a : BitVec 64} {x y : Nat} (h : x = y) :
    a + BitVec.ofNat 64 x = a + BitVec.ofNat 64 y := by rw [h]

theorem beq_add_left (a x y : BitVec 64) : (a + x == a + y) = (x == y) := by
  by_cases h : x = y
  · simp [h]
  · have : a + x ≠ a + y := fun e ↦ h (by
      have := congrArg (· - a) e
      bv_omega)
    simp [h, this]

theorem wordAt_congr {d d' : DataMem} {a : BitVec 64} {w : UInt64} (h : WordAt d a w)
    (he : ∀ j < 8, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) :
    WordAt d' a w := fun j hj ↦ by
  rw [he j (by rw [NativeRustcVm.length_wordBytes] at hj; exact hj)]; exact h j hj

theorem ewsAt_congr {d d' : DataMem} {a : BitVec 64} {xs : List EW} (h : EWsAt d a xs)
    (he : ∀ j < 16 * xs.length, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) :
    EWsAt d' a xs := fun j hj ↦ by
  rw [he j (by rw [length_flatMap_ewBytes] at hj; exact hj)]; exact h j hj

/-- **A stored word**: a block's write of `v` at offset `o` of region `r`. -/
theorem wordAt_write [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o sz : Nat} {b : BitVec 64} (hb : env.regions[r]? = some (b, sz)) (hle : o + 8 ≤ sz)
    {v : Sym} (hw : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) (UInt64.ofBitVec (v.eval env)) := by
  have := hm.bytesAt_write hb hle hw
  rw [show (v.eval env) = (UInt64.ofBitVec (v.eval env)).toBitVec from rfl, byteOf_wordBytes] at this
  exact this

/-! ## Addresses -/

section geo
variable {m0 : MachineData} (hpre : ScaledFillPre m0)
include hpre

/-- The numbers: the tables don't wrap, the frame doesn't, they are apart. -/
theorem geo : (dst m0).toNat + 22528 ≤ 2 ^ 64 ∧ (fb m0).toNat + 272 ≤ 2 ^ 64 ∧
    ((dst m0).toNat + 22528 ≤ (fb m0).toNat ∨ (fb m0).toNat + 272 ≤ (dst m0).toNat) ∧
    (fb m0).toNat = m0.regs.SP.toNat - 272 ∧ 272 ≤ m0.regs.SP.toNat := by
  have h1 : (fb m0).toNat = m0.regs.SP.toNat - 272 := NativeRustcVmArm.stackBelow_toNat hpre.1.2.1
  have := m0.regs.SP.toNat_lt
  have := hpre.1.2.1
  exact ⟨hpre.2.1.2, by rw [h1]; omega, hpre.2.2, h1, hpre.1.2.1⟩

theorem tab_toNat {j : Nat} (hj : j < 22) : (tab m0 j).toNat = (dst m0).toNat + 1024 * j :=
  toNat_add_ofNat _ _ (by have := (geo hpre).1; omega)

theorem fbo_toNat {j : Nat} (hj : j < 272) :
    (fb m0 + BitVec.ofNat 64 j).toNat = (fb m0).toNat + j :=
  toNat_add_ofNat _ _ (by have := (geo hpre).2.1; omega)

end geo

/-! ## The model's tables -/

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
  simp [done, limb_eq, limbAcc, mono]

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
    (h : ∀ j, (j < 48 ∨ (128 ≤ j ∧ j < 176)) →
      d'.get? (fb m0 + BitVec.ofNat 64 j) = d.get? (fb m0 + BitVec.ofNat 64 j)) : Loc m0 t d' := by
  have hw : ∀ {o : Nat} {w : UInt64}, (o + 8 ≤ 48 ∨ (128 ≤ o ∧ o + 8 ≤ 176)) →
      WordAt d (fb m0 + BitVec.ofNat 64 o) w → WordAt d' (fb m0 + BitVec.ofNat 64 o) w :=
    fun ho hw ↦ wordAt_congr hw fun i hi ↦ by rw [addr_add, h _ (by omega), ← addr_add]
  exact ⟨hw (by omega) hl.w8,
    fun i hi ↦ by
      simp only [flagBytes, List.length_map, List.length_range] at hi
      rw [addr_add, h _ (by omega), ← addr_add]; exact hl.flag i (by simpa [flagBytes] using hi),
    hw (by omega) hl.w24, hw (by omega) hl.w32, hw (by omega) hl.w40, hw (by omega) hl.w144,
    hw (by omega) hl.w152, hw (by omega) hl.w160, hw (by omega) hl.w168⟩

section table
variable [Host] {k : Nat}

theorem hb4 (hp : Placed code k) : b4.IsInfixAt Host.prog (k + b4Offset) :=
  b4_in_code.trans hp.1 (by rw [b4]; exact List.cons_ne_nil _ _)

/-- **A table**: from its head, the model's window of the power written in X11's table, back at
the head with the next window's power, or past the limb's last table at `b5`. -/
theorem table_step (hp : Placed code k) {m0 : MachineData} (hpre : ScaledFillPre m0) {t kk : Nat}
    (hk : kk < 11) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b4Offset))
    (hI : TInv m0 t kk st.data) :
    Eventually (step1 Host.exe) (fun st' ↦
      (kk + 1 < 11 ∧ st'.pc = Host.addrOf (k + b4Offset) ∧ TInv m0 t (kk + 1) st'.data) ∨
      (kk + 1 = 11 ∧ st'.pc = Host.addrOf (k + b5Offset) ∧ TInv m0 t 11 st'.data)) st := by
  have ht := hI.t2
  obtain ⟨hD, hFb, hap, hfbv, hsp⟩ := geo hpre
  have hal : (fb m0).toNat % 16 = 0 := by have := hpre.1.1; omega
  set j := 11 * t + kk with hjdef
  have hj : j < 22 := by omega
  have htj := tab_toNat hpre hj
  let E := Env.ofMachine st.data [(fb m0, 272), (tab m0 j, 1024)]
  have hwf : E.WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ hI.body.kept _ ?_, by show (fb m0).toNat + 272 ≤ _; omega⟩,
      ⟨fun i hi ↦ ?_, by show (tab m0 j).toNat + 1024 ≤ 2 ^ 64; omega⟩, trivial⟩
      (List.pairwise_pair.mpr (by
        show (fb m0).toNat + 272 ≤ (tab m0 j).toNat ∨ (tab m0 j).toNat + 1024 ≤ (fb m0).toNat
        omega))
    · exact (frame_ok hpre.1 le_rfl).1 i hi
    · rw [addr_add]; exact hI.body.kept _ (hpre.2.1.1 _ (by rw [NativeRustcVm.Field.scaledBytes_val]; omega))
  have hm : Match E tabS st.data := by
    refine match_ofMachine ⟨rfl, fun _ ↦ hal, rfl, fun h ↦ absurd h Bool.false_ne_true, trivial⟩ ?_
      ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show st.data.regs.SP.toBitVec = fb m0 + BitVec.ofInt 64 0
      rw [hI.body.sp]; simp [stackBelow]
    · show st.data.regs.X11.toBitVec = tab m0 j + BitVec.ofInt 64 0
      rw [hI.r11]; simp [hjdef]
    · exact hI.r13
  obtain ⟨hsp', hr11, hr13, -, hsi, hdx, hw, hent⟩ := tab_facts
  obtain ⟨hlen0, hlen8⟩ := length_F
  refine exec_at (hb4 hp) tab_exit hwf hpc hm fun st3 hm3 hpc3 ↦ .done _ ?_
  -- memory
  have hsame : ∀ p, ¬InRange (tab m0 j) 1024 p →
      ¬((fb m0).toNat + 48 ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 128) →
      st3.data.dmem.get? p = st.data.dmem.get? p := fun p h1 h2 ↦
    hm3.get?_mem0 hwf fun ⟨w, hw', b, sz, hb, hlo, hhi⟩ ↦ by
      rcases hw w hw' with ⟨hr', hoff⟩ | ⟨hr', h48, hoff⟩
      · rw [hr'] at hb
        change some (tab m0 j, 1024) = some (b, sz) at hb
        cases hb
        exact h1 (by rw [NativeRustcArm.Sym.inRange_iff (by omega)]; omega)
      · rw [hr'] at hb
        change some (fb m0, 272) = some (b, sz) at hb
        cases hb
        exact h2 ⟨by omega, by omega⟩
  have hfr : ∀ o, o < 48 ∨ (128 ≤ o ∧ o < 272) →
      st3.data.dmem.get? (fb m0 + BitVec.ofNat 64 o) = st.data.dmem.get? (fb m0 + BitVec.ofNat 64 o) :=
    fun o ho ↦ hsame _ (by rw [NativeRustcArm.Sym.inRange_iff (by omega), fbo_toNat hpre (by omega)]; omega)
      (by rw [fbo_toNat hpre (by omega)]; omega)
  have hbody : B m0 st3.data := by
    refine ⟨?_, fun p hp i hi ↦ ?_, fun r hr hn ↦ absurd (slots_all r hr) hn, fun p hp ↦ ?_,
      fun p h ↦ hm3.kept hwf p (hI.body.kept p h)⟩
    · rw [hm3.sp, hsp']
      show fb m0 + BitVec.ofInt 64 0 = _
      simp; rfl
    · simp only [List.length_map, List.length_range] at hi
      have := slots_ok p hp
      have hb := hI.body.frame p hp i (by simpa using hi)
      rw [addr_add] at hb ⊢
      rw [show m0.regs.SP.toBitVec - BitVec.ofNat 64 272 = fb m0 from rfl] at hb ⊢
      rw [hfr _ (by omega)]
      exact hb
    · rw [hsame p (fun h ↦ hp (Or.inl (NativeRustcVmArm.Arrays.inRange_mono (a := dst m0) (c := 1024 * j) (n := 1024) h (by omega)))) fun h ↦ hp (Or.inr ?_)]
      · exact hI.body.same p hp
      · rw [NativeRustcArm.Sym.inRange_iff (stack_noWrap hpre.1),
          show scaledFillStack = 272 from rfl, NativeRustcVmArm.stackBelow_toNat hsp]
        show m0.regs.SP.toNat - 272 ≤ p.toNat ∧ p.toNat < m0.regs.SP.toNat - 272 + 272
        omega
  have hloc : Loc m0 t st3.data.dmem := hI.loc.congr fun o ho ↦ hfr o (by omega)
  -- the model
  set q := (limbAcc (mono m0 t) kk).2 with hq
  have hq0 : Sound E [] (q.c0.toBitVec) (atomF (XReg.X8.idx + 1)) := by
    rw [← hI.r8, show st.data.regs.X8.toBitVec = keyVal E [] (XReg.X8.idx + 1) from
      (keyVal_reg (env := E) (tbl := []) .X8).symm]
    exact sound_atom _
  have hq8 : Sound E [] (q.c1.toBitVec) (atomF (XReg.X9.idx + 1)) := by
    rw [← hI.r9, show st.data.regs.X9.toBitVec = keyVal E [] (XReg.X9.idx + 1) from
      (keyVal_reg (env := E) (tbl := []) .X9).symm]
    exact sound_atom _
  obtain ⟨hw0, hp0⟩ := window_forms limbProj_c0 hq0
  obtain ⟨hw8, hp8⟩ := window_forms limbProj_c1 hq8
  have hlenW : (Scaled.window q).1.toList.length = 64 := hw0.length_eq.trans hlen0
  have hl0 : (windowF (atomF (XReg.X8.idx + 1))).1.length = 64 := hlen0
  have hl8 : (windowF (atomF (XReg.X9.idx + 1))).1.length = 64 := hlen8
  -- the new table
  have hnew : EWsAt st3.data.dmem (tab m0 j) (Scaled.window q).1.toList := by
    refine NativeRustcVm.ewsAt_iff.mpr fun i hi ↦ NativeRustcVm.ewAt_iff.mpr ⟨?_, ?_⟩
    · obtain ⟨v, hv, hc⟩ := wordOk_spec (hent i (by omega)).1
      have a := wordAt_write hm3 (r := 1) rfl (by omega) hv
      have hs := sound_of_checkF (env := E) hc
      rw [getD_lt (by omega)] at hs
      have hm' := hw0.get hi (by omega)
      simp only [List.get_eq_getElem] at hm'
      rw [hs.eq hm', UInt64.ofBitVec_toBitVec] at a
      exact a
    · obtain ⟨v, hv, hc⟩ := wordOk_spec (hent i (by omega)).2
      have a := wordAt_write hm3 (r := 1) rfl (by omega) hv
      have hs := sound_of_checkF (env := E) hc
      rw [getD_lt (by omega)] at hs
      have hm' := hw8.get hi (by omega)
      simp only [List.get_eq_getElem] at hm'
      rw [hs.eq hm', UInt64.ofBitVec_toBitVec, ← addr_add] at a
      exact a
  have hinv : ∀ kk', kk' = kk + 1 → TInv m0 t kk' st3.data := by
    rintro kk' rfl
    refine ⟨hbody, hloc, ht, by omega, ?_, ?_, ?_, ?_, fun j' hj' ↦ ?_, fun j' hj' ↦ ?_⟩
    · show (st3.data.regs.getXReg .X11).toBitVec = _
      rw [hm3.regs .X11 _ hr11]
      show tab m0 j + BitVec.ofInt 64 1024 = _
      rw [show BitVec.ofInt 64 1024 = BitVec.ofNat 64 1024 by decide, addr_add]
      exact addr_eq (by omega)
    · show (st3.data.regs.getXReg .X13).toBitVec = _
      rw [hm3.regs .X13 _ hr13]; rfl
    · obtain ⟨v, hv, hc⟩ := Option.map_eq_some_iff.mp hsi
      apply UInt64.toBitVec_inj.mp
      show (st3.data.regs.getXReg .X8).toBitVec = _
      rw [hm3.regs .X8 v hv, (sound_of_checkF (env := E) hc).eq hp0, limbAcc_succ]
    · obtain ⟨v, hv, hc⟩ := Option.map_eq_some_iff.mp hdx
      apply UInt64.toBitVec_inj.mp
      show (st3.data.regs.getXReg .X9).toBitVec = _
      rw [hm3.regs .X9 v hv, (sound_of_checkF (env := E) hc).eq hp8, limbAcc_succ]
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
        · rw [NativeRustcArm.Sym.inRange_iff (by omega), toNat_add_ofNat (tab m0 j') x (by omega), htj']; omega
        · rw [toNat_add_ofNat (tab m0 j') x (by omega), htj']; omega
      · rw [show j' = j by omega, done_succ_eq m0 ht kk]; exact hnew
  -- the exit
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64] at hpc3
  have e1 : (Sym.ptr 1 1024).eval E = tab m0 j + BitVec.ofNat 64 1024 := by
    rw [show BitVec.ofNat 64 1024 = BitVec.ofInt 64 1024 by decide]
    rfl
  have e2 : (Sym.load 0 40 8).eval E = tab m0 (11 * t + 11) := by
    have hb0 : E.base 0 = fb m0 := rfl
    have hm0 : E.mem0 = st.data.dmem := rfl
    show E.load 0 40 8 = _
    rw [load8_eq, hb0, hm0, NativeRustcVm.wordOf_of_wordAt hI.loc.w40, UInt64.toBitVec_ofBitVec]
  have hcmp : (tab m0 j + BitVec.ofNat 64 1024 == tab m0 (11 * t + 11)) = decide (kk + 1 = 11) := by
    rw [addr_add, beq_add_left, ofNat_beq (by omega) (by omega)]
    simp only [decide_eq_decide]
    omega
  rw [e1, e2, hcmp] at hpc3
  by_cases hlast : kk + 1 = 11
  · rw [decide_eq_true hlast] at hpc3
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc3
    refine Or.inr ⟨hlast, ?_, hinv 11 hlast.symm⟩
    rw [hpc3, Nat.add_assoc, b4_next]
  · rw [decide_eq_false hlast] at hpc3
    simp only [Bool.not_false, ↓reduceIte] at hpc3
    exact Or.inl ⟨by omega, hpc3.trans (hp.label label_4_at), hinv _ rfl⟩

end table

end

end NativeRustcVmArm.Field.ScaledFill
