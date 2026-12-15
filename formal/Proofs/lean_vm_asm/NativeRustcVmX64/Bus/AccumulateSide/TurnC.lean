module

public import NativeRustcVmX64.Bus.AccumulateSide.TurnB
public import Bridge.NativeRustcVmX64.Code.Vm.FormBufAddScaled.Names

/-! Read the selected table's metadata and update precisely its form slot. -/
namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVmX64.Vm.AccumulateSide

public section

abbrev tableFive : Sym := .bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 4))
abbrev tableFive8 : Sym := .bin .mul .W64 tableFive (.lit 8)

theorem table_mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x*y := by
  simp only [BinOp.apply, low_W64, ext_W64]

private theorem five_eval [Labels] {e : Env} {o : Nat} (h : e.regs .r14 = BitVec.ofNat 64 o) :
    tableFive.eval e = BitVec.ofNat 64 (5*o) := by
  change BinOp.apply .add .W64 (e.regs .r14) (BinOp.apply .mul .W64 (e.regs .r14) 4#64) = _
  rw [table_add64, table_mul64, h, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1; omega

private theorem five8_eval [Labels] {e : Env} {o : Nat} (ho : o < 6)
    (h : e.regs .r14 = BitVec.ofNat 64 o) : (tableFive8.eval e).toNat = 40*o := by
  change (BinOp.apply .mul .W64 (tableFive.eval e) 8#64).toNat = _
  rw [table_mul64, five_eval h, ← BitVec.ofNat_mul, table_u64 (by omega)]
  omega

theorem table_in_slice {m : MachineData} {a : BitVec 64} {N n o l : Nat}
    (hi : InOk m a n N) (hn : o+l ≤ n) (hl : 0 < l) : InOk m (off a o) l N :=
  ⟨⟨mapped_off hi.1.1 hn, NativeRustcVm.NoWrap.sub hi.1.2 hn⟩,
    Apart.symm' (apart_sub (Apart.symm' hi.2) hi.1.2 hn hl)⟩

theorem table_in_prefix {m : MachineData} {a : BitVec 64} {N n l : Nat}
    (hi : InOk m a n N) (hn : l ≤ n) : InOk m a l N :=
  ⟨⟨fun i hi' ↦ hi.1.1 i (by omega), NativeRustcVm.NoWrap.mono hi.1.2 hn⟩, hi.2.imp (by omega) id⟩

variable [Host] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData} {k : Nat}

private theorem slot_bound (h : Pre L rows bl Fm SL m0) {o : Nat} (ho : o < 6) :
    formBufBytes*(3*o+(reg m0 .rcx).toNat) + formBufBytes ≤ formsBytes := by
  have := h.side
  simp only [show formBufBytes = 7912 from rfl, show formsBytes = 142416 by decide +kernel]
  omega

theorem table_terms_ok (h : Pre L rows bl Fm SL m0) {m : MachineData} {V D} {Nc g : Nat}
    (hs : St m0 (outs m0) V D 0 m) (hle : F+Nc ≤ N) (hg : g ≤ 247) :
    InOk m (off (reg m0 .rdx) 8) (termBytes*g) Nc :=
  hs.inOk h hle (table_in_prefix (table_in_slice h.scratchOk (l := 7904) (by decide) (by decide))
    (by change 32*g ≤ 7904; omega))

/-- **`b17` and `b18`**: update the form for this owner and side. -/
theorem turnC (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (has : ∀ f g, Spec (Labels.label NativeRustcVmX64.Vm.FormBufAddScaled.entryLabel)
      (FormBufAddScaledPre f g) (FormBufAddScaledPost f g))
    {j : Nat} (hj : j < bl.length) {m : MachineData}
    (hs : St m0 (outs m0) (TV h j) DOwner 8 m)
    (hx : NativeRustcVm.EWAt m.dmem (localAt m0 208) (tsel SL (ptA m0) j))
    (hfb : FB m0 m.dmem (fmA L rows bl m0 j))
    (hG : FormsAt m.dmem (reg m0 .rsi) (stA L rows bl Fm SL m0 j).1) {R : MachineState → Prop}
    (cont : ∀ m', St m0 (outs m0) (TV h j) DAdded 8 m' →
      NativeRustcVm.EWAt m'.dmem (localAt m0 208) (tsel SL (ptA m0) j) →
      FB m0 m'.dmem (fmA L rows bl m0 j) →
      FormsAt m'.dmem (reg m0 .rsi) (stA L rows bl Fm SL m0 (j+1)).1 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k+b19Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b17Offset)⟩ := by
  let o := (bkA L rows bl j).owner
  let s := (reg m0 .rcx).toNat
  let G := (stA L rows bl Fm SL m0 j).1
  let g := fmA L rows bl m0 j
  let p := formSlot m0 o
  have ho : o < 6 := (table_owner h hj).2
  have hlo : o < G.size := by rw [(sta_shape h j).1]; exact ho
  have hls : s < G[o].size := by rw [(sta_shape h j).2 o hlo]; exact h.side
  let f := G[o][s]
  have hslot := table_in_slice h.formsOk (slot_bound h ho) (by decide)
  have hT : In m0 (rodataAddr .tables) 240 := by simpa only [tables_len] using table_ro_in h .tables
  let rest := [(rodataAddr .tables, 240), (reg m0 .rdx, 8)]
  let ret := (Host.addrOf (k+b17Offset+b17.length)).toBitVec
  let e := envRo m0 m rest ret
  have hwf : e.WFRo := wfRo h hs.fr.kept fun q hq ↦ by
    simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hT.1
    · exact table_in_prefix h.scratchOk (show 8 ≤ formBufBytes by decide)
  have eo : e.regs .r14 = BitVec.ofNat 64 o := hs.hd.reg (r := .r14) (i := 27) (by decide)
  have es : e.load 0 80 8 = reg m0 .rdx := table_load hs.hd (o := 72) (i := 1) (by decide)
  have Hb : (tableFive.eval e).toNat < 26 := by rw [five_eval eo, table_u64 (by omega)]; omega
  have hm : Match e tableS m := hs.mt ⟨rfl,rfl,rfl,trivial⟩ ⟨rfl,trivial⟩ ⟨Hb,trivial⟩
    ⟨by change e.load 0 80 8 = _ + 0#64; rw [es,BitVec.add_zero]; rfl, trivial⟩
  let D := DTableCore ++ DTablePad ++ DTableOnes ++ [(Lw 64,9),(Rg .r14,27)]
  refine St.run h (rest := rest) (sz := [296,240,8]) (ret := ret) (vs := fun _ ↦ 0) (o' := 0) rfl
    (infix_of b17_in_code (by simp [b17]) hp) run_b17 (fun _ _ ↦ rfl) hs.fr hs.same
    (hs.hd.reg0 (by decide) rfl) (by decide) hwf hm (by decide) (by decide)
    (D' := D) (by decide) (by decide +kernel) fun st hm' hpc hs' hc ↦ ?_
  have hlen : g.size ≤ 247 := hfb.len_le
  have hnum : e.load 2 0 8 = BitVec.ofNat 64 g.size :=
    load_ofMachine (r := 2) (o := 0) (vs := fun _ ↦ 0) (ret := ret) (w := g.size.toUInt64) rfl
      (by simpa only [off_zero] using hfb.len)
  have hsmall : CmpOp.apply .ult .W64 (e.load 2 0 8) 248#64 = true := by
    change (e.load 2 0 8).ult 248#64 = true
    rw [hnum]; simp only [BitVec.ult, table_u64 (by omega : g.size < 2^64), decide_eq_true_eq]
    exact Nat.lt_succ_of_le hlen
  have elen : (Sym.ite (.not (.cmp .ult .W64 (.load 2 0 8) (.lit 248))) (.lit 0) (.load 2 0 8)).eval e =
      BitVec.ofNat 64 g.size := by
    change (if !CmpOp.apply .ult .W64 (e.load 2 0 8) 248#64 then 0#64 else e.load 2 0 8) = _
    rw [hsmall]; exact hnum
  have eterms : (Sym.ite (.cmp .ult .W64 (.load 2 0 8) (.lit 248)) (Lw 152) (.lit 8)).eval e =
      off (reg m0 .rdx) 8 := by
    change (if CmpOp.apply .ult .W64 (e.load 2 0 8) 248#64 then e.load 0 160 8 else 8#64) = _
    rw [hsmall]; exact table_load hs.hd (o := 152) (i := 8) (by decide)
  have edi : reg st.data .rdi = p := by
    change st.data.regs.get64 .rdi = _
    rw [hm'.regs .rdi _ rfl]
    change BinOp.apply .add .W64 (e.load 0 144 8) (BinOp.apply .mul .W64 (e.regs .r14) 23736#64) = p
    rw [table_add64, table_mul64, eo, table_load hs.hd (o := 136) (i := 6) (by decide), ← BitVec.ofNat_mul]
    rw [Nat.mul_comm o 23736]
    exact table_slot (reg m0 .rsi) o s
  have ecx : reg st.data .rcx = localAt m0 208 :=
    (hm'.regs .rcx _ rfl).trans (hs.hd.reg (r := .rcx) (i := 16) (by decide))
  have esi : reg st.data .rsi = off (reg m0 .rdx) 8 := (hm'.regs .rsi _ rfl).trans eterms
  have edx : (reg st.data .rdx).toNat = g.size := by
    change (st.data.regs.get64 .rdx).toNat = _
    rw [(hm'.regs .rdx _ rfl).trans elen, table_u64 (by omega)]
  have er12 : st.data.regs.get64 .r12 = (TV h j 8).toBitVec := (hm'.regs .r12 _ rfl).trans eterms
  have er15 : st.data.regs.get64 .r15 = (TV h j 29).toBitVec := (hm'.regs .r15 _ rfl).trans elen
  have ew (i : Nat) (hi : i < 30) : e.load 1 (8*i) 8 = (twA i).toBitVec :=
    load_ofMachine (r := 1) (vs := fun _ ↦ 0) (ret := ret) rfl
      (hs.word h (fun _ q ↦ q) hT (by omega) (tables_word h.rodata hi))
  have ew3 : (Sym.loadx 1 24 tableFive8 8).eval e = (TV h j 31).toBitVec := by
    change e.load 1 (24+(tableFive8.eval e).toNat) 8 = (twA (5*o+3)).toBitVec
    rw [five8_eval ho eo, show 24+40*o = 8*(5*o+3) by omega]
    exact ew _ (by omega)
  have ew4 : (Sym.loadx 1 32 tableFive8 8).eval e = (TV h j 32).toBitVec := by
    change e.load 1 (32+(tableFive8.eval e).toNat) 8 = (twA (5*o+4)).toBitVec
    rw [five8_eval ho eo, show 32+40*o = 8*(5*o+4) by omega]
    exact ew _ (by omega)
  have hw3 : tval [(fb m0,F+8)] st.data (Lw 16) = TV h j 31 := by
    rw [hc _ (Sym.loadx 1 24 tableFive8 8) rfl (by decide +kernel), ew3, UInt64.ofBitVec_toBitVec]
  have hw4 : tval [(fb m0,F+8)] st.data (Lw 8) = TV h j 32 := by
    rw [hc _ (Sym.loadx 1 32 tableFive8 8) rfl (by decide +kernel), ew4, UInt64.ofBitVec_toBitVec]
  have hsc : St m0 (outs m0) (TV h j) DAdded 0 st.data := St.sub
    ⟨hs'.fr, hs'.same, holds_cons hw3 (holds_cons hw4 (table_holds_reg er12 (table_holds_reg er15 hs'.hd)))⟩
    (by decide)
  have hkeep := NativeRustcVm.SameOutside.mono
    (table_block_same h hm' hwf rfl (by decide +kernel)) (fun _ q ↦ Or.inl (b := False) q)
  have hG' := forms_kept h hkeep (fun _ _ q ↦ q) hG
  have hfb' := scratch_kept h hkeep (fun _ _ q ↦ q) hfb
  have hx' : NativeRustcVm.EWAt st.data.dmem (localAt m0 208) (tsel SL (ptA m0) j) :=
    table_block_keep h hm' hwf rfl (o := 216) (by rw [NativeRustcVm.length_ewBytes]; decide)
      (by rw [NativeRustcVm.length_ewBytes]; decide +kernel) hx
  have hterms := table_terms_ok h hsc le_as hlen
  have hap : Apart p formBufBytes (off (reg m0 .rdx) 8) (termBytes*g.size) := by
    have hb : Apart (reg m0 .rdx) formBufBytes p formBufBytes :=
      apart_sub (Apart.symm' h.formsScratch) h.forms_nw (slot_bound h ho) (by decide)
    have hb' : Apart p formBufBytes (off (reg m0 .rdx) 8) 7904 :=
      apart_sub (Apart.symm' hb) h.scratchOk.1.2 (o := 8) (l := 7904) (by decide) (by decide)
    have hlen' : termBytes*g.size ≤ 7904 := by change 32*g.size ≤ 7904; omega
    exact hb'.imp id (fun h ↦ by omega)
  have hPre : FormBufAddScaledPre f g st.data := by
    refine ⟨hsc.stackOk h le_as, edx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [edi]; exact hG'.forms o hlo s hls
    · rw [esi]; exact hfb'.terms
    · rw [edi]; exact (hsc.inOk h le_as hslot).1
    · rw [edi]; exact (hsc.inOk h le_as hslot).2
    · rw [esi,edx]; exact hterms.1
    · rw [esi,edx]; exact hterms.2
    · rw [edi,esi,edx]; exact hap
    · rw [ecx]; exact local_arg h hsc le_as (o := 208) (by decide)
    · rw [edi,ecx]; exact Apart.symm' (h.slotSliceApart hslot (j := 216) (by decide))
  let W := NativeRustcVm.InRange p formBufBytes
  have hWF : ∀ q, W q → FormWrites m0 q := fun _ q ↦ inRange_of_off h.forms_nw (slot_bound h ho) q
  have hW : ∀ q, W q → outs m0 q ∧ ¬NativeRustcVm.InRange (fb m0) (F+8) q :=
    fun q hq ↦ ⟨.inl (hWF q hq), h.outs_frame (.inl (hWF q hq))⟩
  have hPost : ∀ d, FormBufAddScaledPost f g st.data d → NativeRustcVm.SameOutside st.data.dmem d.dmem
      (fun q ↦ NativeRustcVm.InRange (stackBelow st.data formBufAddScaledStack) formBufAddScaledStack q ∨
        NativeRustcVm.InRange (off (fb m0) 0) 0 q ∨ W q) ∧ Saved st.data d := fun d hq ↦
    ⟨NativeRustcVm.SameOutside.mono hq.2.1 (fun _ q ↦ q.elim (fun q ↦ .inr (.inr (by unfold W; rwa [← edi]))) .inl), hq.2.2⟩
  refine St.call h hsc le_as (lo := 0) (n := 0) (by decide) (by decide) (has _ _) hpc hPre
    hW hPost fun d hd hq ↦ ?_
  have hsp : rspOf st.data = fb m0 := by rw [hsc.fr.sp, off_zero]
  have hc' := (hPost d hq).1
  have hfbD := scratch_kept h (table_call_same h hsp le_as (by decide) hc')
    (fun _ hi q ↦ NativeRustcVm.Apart.not_inRange_add (Apart.symm' h.formsScratch) h.scratchOk.1.2 h.forms_nw hi (hWF _ q)) hfb'
  have hxD : NativeRustcVm.EWAt d.dmem (localAt m0 208) (tsel SL (ptA m0) j) :=
    keep_local h hsp le_as (by decide) (o := 216) (by rw [NativeRustcVm.length_ewBytes]; decide)
      (Or.inr (by decide)) (fun _ q ↦ (hW _ q).2) hc' hx'
  have hfit : (f.addScaled g (tsel SL (ptA m0) j)).size ≤ formCap := by
    have hs := slot_fits h (j := j+1) (by omega) ho h.side
    rw [table_slot_succ h j ho, slotOf_eq hlo hls] at hs
    exact hs
  have hsuccess := hq.1
  change (if (f.addScaled g (NativeRustcVm.ewOf st.data.dmem (reg st.data .rcx))).size ≤ formCap then _ else _) at hsuccess
  rw [ecx, NativeRustcVm.ewOf_of_ewAt hx', ite_eq_left hfit] at hsuccess
  have hf' := hsuccess.2
  rw [edi] at hf'
  have hNew : FormsAt d.dmem (reg m0 .rsi) (stA L rows bl Fm SL m0 (j+1)).1 := by
    rw [stA_succ_fst]
    refine FormsAt.modify hG' hlo hls _ hf' h.forms_nw (Z := StackWrites m0) ?_ (fun _ hi ↦ forms_not_stack h hi)
    exact NativeRustcVm.SameOutside.mono (table_call_same h hsp le_as (by decide) hc') (fun _ q ↦ q.symm)
  refine table_pass h (infix_of b18_in_code (by simp [b18]) hp) run_b18 hd hsuccess.1
    (by decide) (by decide) (by decide) (by decide +kernel) rfl fun d' hd' hsame ↦ ?_
  exact cont d' hd' (bytesAt_congr hxD fun _ _ ↦ hsame _)
    (NativeRustcVm.Tables.FormBufAt.of_same hfbD fun _ _ ↦ hsame _)
    (FormsAt.of_same hNew fun _ _ ↦ hsame _)

end
end NativeRustcVmX64.Bus.AccumulateSide
