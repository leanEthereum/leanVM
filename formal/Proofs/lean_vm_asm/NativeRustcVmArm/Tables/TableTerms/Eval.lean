module

public import Bridge.NativeRustcVmArm.Code.Vm.Evaluate.Names
public import NativeRustcVmArm.Tables.TableTerms.Body

/-!
# `table_terms`: one of table `i`'s forms

`b4`, `b5`, `b6` each copy the previous form value into the frame (`b5`, `b6`) and call `evaluate`
on form `j` of table `i` (`fm`, its `FormBuf` at `form_at`) and the table's evaluations, its value
at the frame's byte `152` (`eval_step`).
-/

namespace NativeRustcVmArm.Tables.TableTerms

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVmArm.Vm.TableTerms
open NativeRustcVm (wordOf ewsOf BufEWAt)
open NativeRustcVmArm.Bus (after)
open NativeRustcVm.Tables.TableTerms

@[expose] public section

/-- Form `j` of table `i`. -/
def fm (forms : Array (Array FormW)) (i j : Nat) : FormW := (forms.getD i #[]).getD j #[]

end

public section

theorem ev_le : 272 + evaluateStack ≤ N := Nat.le_refl _

/-- An offset `fok` lists is a word of the frame. -/
theorem mem_of_all {L : List (Nat × BitVec 64)} {os : List Nat}
    (h : (L.map Prod.fst).all (fun o ↦ os.contains o) = true) {p : Nat × BitVec 64}
    (hp : p ∈ L) : p.1 ∈ os := by
  have := List.all_eq_true.mp h p.1 (List.mem_map_of_mem hp)
  simpa using this

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat} {forms : Array (Array FormW)}
  {m0 : MachineData}

/-- **Form `j` of table `i`** at the entry. -/
theorem form_at (h : TableTermsPre a s heights forms m0) {i j : Nat} (hi : i < 6) (hj : j < 3) :
    FormBufAt m0.dmem (m0.regs.X6.toBitVec + BitVec.ofNat 64 (lit% (3 * formBufBytes) * i) +
      BitVec.ofNat 64 (lit% formBufBytes * j)) (fm forms i j) := by
  have hF := Pre.fms h
  have hi' : i < forms.size := by rw [hF.size, nTables, NativeVm.Math.Tables.tablesW_size]; exact hi
  have hj' : j < forms[i].size := by rw [hF.row_size i hi']; exact hj
  have := hF.forms i hi' j hj'
  have e1 : forms.getD i #[] = forms[i] := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some]
  have e2 : forms[i].getD j #[] = forms[i][j] := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj', Option.getD_some]
  rw [fm, e1, e2]
  rw [NativeRustcVm.addr_add_add, show lit% (3 * formBufBytes) * i + lit% formBufBytes * j =
    formBufBytes * (3 * i + j) by
    rw [formBufBytes_eq]; ring]
  exact this

end

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat}
  {forms : Array (Array FormW)} {m0 : MachineData}

/-- **Evaluate form `j`** after the block `ds`, its value at the frame's byte `152`. The block
copies the previous value to the words `L'`, keeps the words `L` and sets X23 to `z`. -/
theorem eval_step (h : TableTermsPre a s heights forms m0)
    (hev : ∀ f, Spec (Labels.label NativeRustcVmArm.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f))
    {ds : List Directive} {j0 : Nat} {S' : SState} (hb : ds.IsInfixAt Host.prog j0)
    (hx : exec ds formS = some (S', .call NativeRustcVmArm.Vm.Evaluate.entryLabel)) {j : Nat}
    (hj : j < 3) {d : Sym} (ha : evalArgs (after ds formS) (lit% formBufBytes * j) d)
    (hW : wok (after ds formS) [272, lit% (3 * formBufBytes)] [false, false] = true)
    {os : List Nat} (hos : fok (after ds formS) os = true)
    (hcos : ([16, 24, 32, 40, 48] : List Nat).all (fun o ↦ os.contains o) = true)
    {R : MachineState → Prop} {i : Nat} (hi : i < 6) {f : EW} {o : Array (Array EW × Array EW)}
    {xs : Array EW} {s' : TState} {m : MachineData} (H : It a m0 i f o xs s' m)
    {L L' : List (Nat × BitVec 64)} (hL : (L.map Prod.fst).all (fun o ↦ os.contains o) = true)
    (hw : FW m0 m L)
    (hcopy : ∀ p ∈ L', ∃ src, p.1 + 8 ≤ 152 ∧
      loadSym (after ds formS).mem 0 p.1 8 = .load 0 src 8 ∧ fw m0 m src = p.2)
    (hbound : ∀ p ∈ L, p.1 + 8 ≤ 152)
    (hk : keeps (after ds formS) lr = true)
    {z : Sym} (hz : (after ds formS).reg .X23 = some z) (hxs : xs.size = (tb i).width)
    (cont : ∀ m', It a m0 i f o xs s' m' → FW m0 m' (L ++ L') →
      rg m' .X23 = z.eval (E1 m0 m (m0.regs.X6.toBitVec + BitVec.ofNat 64 (lit% (3 * formBufBytes) * i))
        lit% (3 * formBufBytes)) →
      NativeRustcVm.EWAt m'.dmem (base m0 272 + BitVec.ofNat 64 152) ((fm forms i j).evaluate xs) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (j0 + ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf j0⟩ := by
  have hS := Pre.stack h
  have hN := spN h
  have fr := form_rin h hi
  have hwf : (E1 m0 m (m0.regs.X6.toBitVec + BitVec.ofNat 64 (lit% (3 * formBufBytes) * i))
    lit% (3 * formBufBytes)).WF :=
    wf1 hS H.fr.kept fr.1 fr.2.1
  have hm : Match (E1 m0 m (m0.regs.X6.toBitVec + BitVec.ofNat 64 (lit% (3 * formBufBytes) * i))
    lit% (3 * formBufBytes)) formS m :=
    match1 hS H.fr.sp (by show rg m .X21 = _; rw [H.x21]; exact (BitVec.add_zero _).symm)
  refine exec_then hb hx hwf hm fun st hma0 hpc ↦ ?_
  have hma : Match (E1 m0 m (m0.regs.X6.toBitVec + BitVec.ofNat 64 (lit% (3 * formBufBytes) * i))
    lit% (3 * formBufBytes))
      (after ds formS) st.data := by rw [Bus.after_eq hx]; exact hma0
  obtain ⟨sp1, a0, a1, a2, a3, a4⟩ := ha
  have hfr1 := fr_block (szs := [272, lit% (3 * formBufBytes)]) H.fr hN hm hma hwf (sp1.trans rfl) rfl
    (hout_none (L := [false, false]) (by decide)) hW
  have kr : ∀ r ∈ lr, st.data.regs.getXReg r = m.regs.getXReg r :=
    fun r hr ↦ rk hma (keeps_get hk hr)
  have It1 : It a m0 i f o xs s' st.data :=
    It.step h hi H hfr1 (hma.kept hwf) (hma.sameOutside hwf)
      (fun q hq ↦ .inl (written_stack hN (wok_frame (by decide) hW) hq))
      (FW.block hma hwf (fun p hp ↦ by
        have := List.all_eq_true.mp hcos p.1 (by
          simp only [cws, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp)
        simpa using this) hos H.cw) kr
  have fw1 : FW m0 st.data (L ++ L') := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact FW.block hma hwf (fun p hp ↦ mem_of_all hL hp) hos hw p hp
    · obtain ⟨src, hle, hsym, hv⟩ := hcopy p hp
      rw [fw_write hma hwf (by omega), hsym, ld0, hv]
  -- The form.
  have hfj : lit% formBufBytes * j + lit% formBufBytes ≤ lit% (3 * formBufBytes) := by omega
  have hform := form_at h hi hj
  have hfm : FormBufAt m.dmem (m0.regs.X6.toBitVec + BitVec.ofNat 64 (lit% (3 * formBufBytes) * i) +
      BitVec.ofNat 64 (lit% formBufBytes * j)) (fm forms i j) :=
    FormBufAt.of_same hform (readIn_same h H.fr (rin_sub fr hfj))
  have hfs : FormBufAt st.data.dmem (m0.regs.X6.toBitVec + BitVec.ofNat 64 (lit% (3 * formBufBytes) * i) +
      BitVec.ofNat 64 (lit% formBufBytes * j)) (fm forms i j) :=
    FormBufAt.of_same hform (readIn_same h hfr1 (rin_sub fr hfj))
  have hsz : (fm forms i j).size ≤ lit% formCap := hfm.len_le
  have hcnt : (Sym.load 1 (lit% formBufBytes * j) 8).eval
      (E1 m0 m (m0.regs.X6.toBitVec + BitVec.ofNat 64 (lit% (3 * formBufBytes) * i)) lit% (3 * formBufBytes)) =
      (fm forms i j).size.toUInt64.toBitVec := by
    rw [ld1, NativeRustcVm.wordOf_of_wordAt hfm.len]
  have hlt : SBool.eval (E1 m0 m (m0.regs.X6.toBitVec + BitVec.ofNat 64 (lit% (3 * formBufBytes) * i))
    lit% (3 * formBufBytes))
      (.cmp .ult .W64 (.load 1 (lit% formBufBytes * j) 8) (.lit lit% (formCap + 1))) = true := by
    show CmpOp.ult.apply .W64 ((Sym.load 1 (lit% formBufBytes * j) 8).eval _) (BitVec.ofNat 64 lit% (formCap + 1)) =
      true
    rw [hcnt, cmp_ult_lit _ _ (by norm_num), toNat_toUInt64 (by omega)]
    exact decide_eq_true (by omega)
  have e0 : st.data.regs.X0.toBitVec = base m0 272 + BitVec.ofNat 64 152 := by
    show rg st.data .X0 = _
    rw [rv hma a0, eval_ptr0]; rfl
  have e1 : st.data.regs.X1.toBitVec = m0.regs.X6.toBitVec + BitVec.ofNat 64 (lit% (3 * formBufBytes) * i) +
      BitVec.ofNat 64 (lit% formBufBytes * j) + BitVec.ofNat 64 8 := by
    show rg st.data .X1 = _
    rw [rv hma a1]
    simp only [Sym.eval, hlt, ↓reduceIte, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    show rg m .X21 + _ = _
    rw [H.x21, NativeRustcVm.addr_add_add _ (lit% formBufBytes * j) 8]
    rfl
  have e2 : st.data.regs.X2.toNat = (fm forms i j).size := by
    show (rg st.data .X2).toNat = _
    rw [rv hma a2]
    simp only [Sym.eval, hlt, ↓reduceIte]
    rw [show (E1 m0 m (m0.regs.X6.toBitVec + BitVec.ofNat 64 (lit% (3 * formBufBytes) * i))
      lit% (3 * formBufBytes)).load 1
      (lit% formBufBytes * j) 8 = (fm forms i j).size.toUInt64.toBitVec from hcnt]
    exact toNat_toUInt64 (by omega)
  have e3 : st.data.regs.X3.toBitVec = evi m0 i + BitVec.ofNat 64 736 := by
    show rg st.data .X3 = _
    rw [rv hma a3]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    exact congrArg (· + BitVec.ofNat 64 736) H.x27
  have e4 : st.data.regs.X4.toNat = (tb i).width := by
    show (rg st.data .X4).toNat = _
    rw [rv hma a4]
    exact H.x28
  have hle := ev_le
  have hsub : 736 + 24 * (tb i).width ≤ lit% tableEvalBytes := by have := width_le hi; omega
  have eos := outOk_sub (evi_out h hi) hsub
  have hterm : lit% formBufBytes * j + 8 + termBytes * (fm forms i j).size ≤ lit% (3 * formBufBytes) := by
    unfold termBytes; omega
  have tr := rin_sub fr hterm
  rw [← NativeRustcVm.addr_add_add] at tr
  have hpre : EvaluatePre (fm forms i j) st.data := by
    simp only [EvaluatePre]
    rw [e0, e1, e2, SliceOk, e3, e4]
    exact ⟨hfr1.stackOk hS rfl hle, rfl, hfs.terms, Bus.Fr.readable hfr1 tr.1,
      Bus.Fr.offStack hfr1 hS tr.2.1 hle,
      ⟨Bus.Fr.readable hfr1 ⟨eos.1, eos.2.1⟩, Bus.Fr.offStack hfr1 hS eos.2.2.2.2.1 hle⟩,
      Bus.local_ok hS hle (by decide) hfr1.kept hfr1.sp⟩
  have hsl : slice st.data st.data.regs.X3 st.data.regs.X4 = xs := by
    refine slice_of_ewsAt ?_ (e4.trans hxs.symm)
    rw [e3]
    have := It1.vals.2.2
    rwa [show evi m0 i + BitVec.ofNat 64 728 + 8#64 = evi m0 i + BitVec.ofNat 64 736 from
      NativeRustcVm.addr_add_add _ 728 8] at this
  refine Bus.Gkr.Fr.callLocal (X := fun q ↦ InRange (base m0 272 + BitVec.ofNat 64 152) 24 q)
    (o := 152) (n := 24) hfr1 hN hle (fun _ h ↦ nomatch h) (by decide) (by decide) (outs_frame h)
    (fun q hq ↦ .inr hq) (hev (fm forms i j)) ⟨hpc.1, hpc.2⟩ hpre
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 (fun _ hw ↦ by rwa [e0, or_comm] at hw),
      hq.2.2⟩) fun m2 hfr2 hq2 hcs2 hs2 ↦ ?_
  have disj : ∀ {p : Nat × BitVec 64}, p.1 + 8 ≤ 152 → ∀ j < 8,
      ¬InRange (base m0 272 + BitVec.ofNat 64 152) 24 (base m0 272 + BitVec.ofNat 64 (p.1 + j)) :=
    fun hp j hj ↦ Bus.Gkr.not_loc (by rw [N_eq] at hN; omega) (by omega)
      (by omega) (.inl (by omega))
  have hb' : ∀ p ∈ L ++ L', p.1 + 8 ≤ 152 := fun p hp ↦
    (List.mem_append.mp hp).elim (hbound p) (fun hp ↦ (hcopy p hp).choose_spec.1)
  refine cont m2 (It.call h hi It1 hfr2 hle hs2
    (fun _ hq ↦ .inl (Bus.inRange_local hN (by rw [N_eq]; omega) (by omega) hq))
    (fun p hp ↦ disj (by have := cws_lt hp; omega)) hq2.2.2)
    (FW.call hfr1.sp (le_trans hle hN) hs2 (fun p hp ↦ by have := hb' p hp; omega)
      (fun p hp ↦ disj (hb' p hp)) fw1) ?_ ?_
  · unfold rg
    rw [hcs2 .X23 (by decide)]
    exact rv hma hz
  · simpa only [e0, hsl] using hq2.1

end

end NativeRustcVmArm.Tables.TableTerms
