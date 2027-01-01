module

public import Bridge.NativeRustcVmArm.Code.Vm.BufEW30Extend.Names
public import NativeRustcVmArm.Tables.TableTerms.Forms

/-!
# `table_terms`: table `i`'s point

`b9` loads the weighted sum's limbs into X28, X23, X25, empties entry `i`'s point, advances the
height's address and calls `Buf::extend` with the point's first `min height |point|` elements (it
fits: `|point| ≤ 30`); `b10` goes on (`ext_step`). Entry `i` then holds the table's point and
evaluations (`Ex`).
-/

namespace NativeRustcVmArm.Tables.TableTerms

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVmArm.Vm.TableTerms
open NativeRustcVm (wordOf ewsOf ewOf BufEWAt EWAt)
open NativeRustcVmArm.Bus (after)
open NativeRustcVm.Tables.TableTerms

@[expose] public section

/-- Table `i`'s point. -/
abbrev pti (heights : Array Nat) (m0 : MachineData) (i : Nat) : Array EW :=
  (ptw m0).extract 0 (heights.getD i 0)

/-- The frame and two regions. -/
abbrev E2 (m0 m : MachineData) (b : BitVec 64) (n : Nat) (c : BitVec 64) (p : Nat) : Env :=
  Env.ofMachine m [(base m0 272, 272), (b, n), (c, p)]

/-- **After table `i`'s point** (`b11`), the running sum `f`, the weighted sum `p`: the frame, its
argument words, the loop's registers (the heights' address past table `i`), the running sum (X19,
X24, X29), the weighted sum (X28, X23, X25), the `TState`, entry `i` and the entries before it. -/
structure Ex [Labels] (a : NativeRustcVm.Region) (heights : Array Nat) (m0 : MachineData) (i : Nat)
    (f : EW) (o : Array (Array EW × Array EW)) (xs : Array EW) (s' : TState) (p : EW)
    (m : MachineData) : Prop where
  fr : Fr m0 272 N slots [] (outs m0) m
  cw : FW m0 m (cws m0)
  x26 : rg m .X26 = BitVec.ofNat 64 (8 + 32 * i)
  x20 : rg m .X20 = wp m0 + BitVec.ofNat 64 (24 * i)
  x21 : rg m .X21 = rg m0 .X6 + BitVec.ofNat 64 (lit% (3 * formBufBytes) * i)
  x22 : rg m .X22 = rg m0 .X5 + BitVec.ofNat 64 (8 * (i + 1))
  x27 : rg m .X27 = evi m0 i
  x19 : m.regs.X19 = f.c0
  x24 : m.regs.X24 = f.c1
  x29 : m.regs.X29 = f.c2
  x28 : m.regs.X28 = p.c0
  x23 : m.regs.X23 = p.c1
  x25 : m.regs.X25 = p.c2
  ts : TStateAt m.dmem m0.regs.X1.toBitVec a s'
  ent : TableEvalAt m.dmem (evi m0 i) (pti heights m0 i, xs)
  evs : ∀ j (h : j < o.size), TableEvalAt m.dmem (evi m0 j) o[j]
  osz : o.size = i

end

public section

theorem rin_mono {m : MachineData} {x : BitVec 64} {n N k : Nat} {ws : List NativeRustcVm.Region}
    (h : ReadIn m x n N ws) (hk : k ≤ n) : ReadIn m x k N ws :=
  ⟨⟨NativeRustcVm.Mapped.mono h.1.1 hk, NativeRustcVm.NoWrap.mono h.1.2 hk⟩,
    by have := h.2.1; unfold OffStack Apart at this ⊢; omega,
    fun w hw ↦ by have := h.2.2 w hw; unfold Apart at this ⊢; omega⟩

/-- **Where a block wrote**: the first `n0` bytes of region 0 or the first `n1` of region 1. -/
theorem written_two {env : Env} {S : SState} {b0 b1 : BitVec 64} {s0 s1 n0 n1 : Nat}
    (h0 : env.regions[0]? = some (b0, s0)) (h1 : env.regions[1]? = some (b1, s1))
    (hn0 : NoWrap b0 n0) (hn1 : NoWrap b1 n1)
    (hS : ∀ w ∈ S.mem, (w.r = 0 ∧ w.off + w.n ≤ n0) ∨ (w.r = 1 ∧ w.off + w.n ≤ n1))
    {q : BitVec 64} (h : Written env S q) : InRange b0 n0 q ∨ InRange b1 n1 q := by
  obtain ⟨w, hw, b, sz, hb, hlo, hhi⟩ := h
  unfold NoWrap at hn0 hn1
  rcases hS w hw with ⟨hr, hle⟩ | ⟨hr, hle⟩
  · rw [hr, h0] at hb
    cases hb
    exact .inl ((NativeRustcVm.inRange_iff hn0).mpr ⟨by omega, by omega⟩)
  · rw [hr, h1] at hb
    cases hb
    exact .inr ((NativeRustcVm.inRange_iff hn1).mpr ⟨by omega, by omega⟩)

theorem ext_le : 272 + bufExtendStack ≤ N := by rw [N_eq]; decide

/-- A word of region 2 the block's environment loads. -/
theorem ld2 [Labels] (m0 m : MachineData) (b c : BitVec 64) (n p o : Nat) :
    (Sym.load 2 o 8).eval (E2 m0 m b n c p) = (wordOf m.dmem (c + BitVec.ofNat 64 o)).toBitVec := by
  show Env.load _ 2 o 8 = _
  rw [load_eq_wordOf]
  rfl

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat} {forms : Array (Array FormW)}
  {m0 : MachineData}

/-- The frame and two regions at `x`, `y` (offsets `ox`, `oy`). -/
theorem match2 (hS : StackOk m0 N) {m : MachineData} (hsp : m.regs.SP.toBitVec = base m0 272)
    {b c : BitVec 64} {n p : Nat} {x y : Sym} {ox oy : Int}
    (hx : x.eval (E2 m0 m b n c p) = b + BitVec.ofInt 64 ox)
    (hy : y.eval (E2 m0 m b n c p) = c + BitVec.ofInt 64 oy) :
    Match (E2 m0 m b n c p)
      (init [(272, true), (n, false), (p, false)] (.ptr 0 0) [] [] [] [(x, (1, ox)), (y, (2, oy))])
      m :=
  match_ofMachine (sregions := [(272, true), (n, false), (p, false)])
    (regions := [(base m0 272, 272), (b, n), (c, p)])
    ⟨rfl, fun _ ↦ Bus.base_aligned hS (by decide) rfl, rfl, nofun, rfl, nofun, trivial⟩
    (by simp only [Sym.eval, Env.base_ofMachine_eq, List.getElem?_cons_zero, Option.map_some,
          Option.getD_some]; rw [hsp]; simp)
    trivial trivial trivial ⟨hx, hy, trivial⟩

omit [Labels] in
/-- The frame and two regions apart from the stack and each other. -/
theorem wf2 (hS : StackOk m0 N) {m : MachineData} (hk : Kept m0.dmem m.dmem) {b c : BitVec 64}
    {n p : Nat} (hb : Readable m0 b n) (hc : Readable m0 c p) (hbs : OffStack m0 b n N)
    (hcs : OffStack m0 c p N) (hbc : Apart b n c p) : (E2 m0 m b n c p).WF := by
  have hN := hS.2.1
  have hbs' := hbs
  have hcs' := hcs
  unfold OffStack Apart at hbs' hcs'
  have hN' : N = 1056 := N_eq
  have h1 := base_toNat (m0 := m0) (F := 272) (by omega)
  have h2 : (stackBelow m0 N).toNat = m0.regs.SP.toNat - N := base_toNat hN
  refine Env.wf_of ⟨⟨fun i hi ↦ hk _ ((Bus.frame_mapped hS (by decide)).1 i hi),
    (Bus.frame_mapped hS (by decide)).2⟩, ⟨fun i hi ↦ hk _ (hb.1 i hi), hb.2⟩,
    ⟨fun i hi ↦ hk _ (hc.1 i hi), hc.2⟩, trivial⟩ ?_
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    unfold Apart
    constructor <;> omega
  · simp only [List.mem_singleton, forall_eq]
    exact hbc

/-- Table `i`'s height in a state of the frame. -/
theorem height_word (h : TableTermsPre a s heights forms m0) {m : MachineData}
    (hfr : Fr m0 272 N slots [] (outs m0) m) {i : Nat} (hi : i < 6) :
    (wordOf m.dmem (rg m0 .X5 + BitVec.ofNat 64 (8 * i))).toNat = heights.getD i 0 := by
  have hH := Pre.hts h
  have hi' : i < heights.size := by rw [hH.1, nTables, NativeVm.Math.Tables.tablesW_size]; exact hi
  have hl : i < (heights.toList.map Nat.toUInt64).length := by simp [hi']
  have hw := NativeRustcVm.Layout.WordAt.of_same (hH.2.2.getElem hl)
    (readIn_same h hfr (h_rin h hi)) (Nat.le_refl _)
  show (wordOf m.dmem (m0.regs.X5.toBitVec + BitVec.ofNat 64 (8 * i))).toNat = _
  rw [NativeRustcVm.wordOf_of_wordAt hw, List.getElem_map, Array.getElem_toList,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some]
  have := hH.2.1 heights[i] (Array.getElem_mem hi')
  exact toNat_toUInt64 (by omega)

end

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat}
  {forms : Array (Array FormW)} {m0 : MachineData}

/-- **Table `i`'s point**, the weighted sum `p` at the frame's byte `128`. -/
theorem ext_step (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    (hext : Spec (Labels.label NativeRustcVmArm.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    {R : MachineState → Prop} {i : Nat} (hi : i < 6) {f : EW} {o : Array (Array EW × Array EW)}
    {xs : Array EW} {s' : TState} {m : MachineData} (H : It a m0 i f o xs s' m) {p : EW}
    (hprod : EWAt m.dmem (base m0 272 + BitVec.ofNat 64 128) p)
    (cont : ∀ m', Ex a heights m0 i f o xs s' p m' →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b11Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b9Offset)⟩ := by
  have hS := Pre.stack h
  have hN := spN h
  have eo := evi_out h hi
  have hr := h_rin h hi
  have hec : Apart (evi m0 i) lit% tableEvalBytes (rg m0 .X5 + BitVec.ofNat 64 (8 * i)) 8 :=
    (apart_sub (o := lit% tableEvalBytes * i) (k := lit% tableEvalBytes)
      (hr.2.2 ⟨ev m0, tableEvalsBytes⟩ (by simp [wsL])).symm (ev_noWrap h)
      (by show lit% tableEvalBytes * i + lit% tableEvalBytes ≤ tableEvalsBytes
          simp only [tableEvalsBytes, nTables, NativeVm.Math.Tables.tablesW_size,
            show tableEvalBytes = lit% tableEvalBytes by decide]; omega) : _)
  have hwf : (E2 m0 m (evi m0 i) lit% tableEvalBytes (rg m0 .X5 + BitVec.ofNat 64 (8 * i)) 8).WF :=
    wf2 hS H.fr.kept ⟨eo.1, eo.2.1⟩ hr.1 eo.2.2.2.2.1 hr.2.1 hec
  have hm : Match (E2 m0 m (evi m0 i) lit% tableEvalBytes (rg m0 .X5 + BitVec.ofNat 64 (8 * i)) 8) ptS m :=
    match2 hS H.fr.sp (by show rg m .X27 = _; rw [H.x27]; exact (BitVec.add_zero _).symm)
      (by show rg m .X22 = _; rw [H.x22]; exact (BitVec.add_zero _).symm)
  refine exec_then (hb9 hp) run_b9 hwf hm fun st hma0 hpc ↦ ?_
  have hma : Match (E2 m0 m (evi m0 i) lit% tableEvalBytes (rg m0 .X5 + BitVec.ofNat 64 (8 * i)) 8)
      (after b9 ptS) st.data := by rw [Bus.after_eq run_b9]; exact hma0
  obtain ⟨sp9, mem9, k9, r0, r1, r2, r22, r28, r23, r25⟩ := ok_b9
  have hfr9 := fr_block (szs := [272, lit% tableEvalBytes, 8]) H.fr hN hm hma hwf (sp9.trans rfl) rfl
    (hout_mid fun _ hj ↦ evi_outs h hi hj) (by rw [Bus.after_eq run_b9]; decide)
  have hsplit : ∀ w ∈ (after b9 ptS).mem, (w.r = 0 ∧ w.off + w.n ≤ 272) ∨
      (w.r = 1 ∧ w.off + w.n ≤ 8) := by
    rw [mem9]; decide
  have k9r : ∀ r ∈ [XReg.X19, .X20, .X21, .X24, .X26, .X27, .X29],
      st.data.regs.getXReg r = m.regs.getXReg r := fun r hr ↦ rk hma (keeps_get k9 hr)
  have hW9 : ∀ q, Written (E2 m0 m (evi m0 i) lit% tableEvalBytes (rg m0 .X5 + BitVec.ofNat 64 (8 * i)) 8)
      (after b9 ptS) q → InRange (stackBelow m0 N) N q ∨ InRange (evi m0 i) 728 q :=
    fun q hq ↦ (written_two rfl rfl (base_noWrap (by rw [N_eq] at hN; omega))
      (NativeRustcVm.NoWrap.mono (evi_noWrap h hi) (by omega)) hsplit hq).elim
      (fun hq ↦ .inl (Bus.frame_inRange hN (by decide) hq))
      fun hq ↦ .inr (NativeRustcVm.InRange.mono hq
        (NativeRustcVm.NoWrap.mono (evi_noWrap h hi) (by omega))
        (NativeRustcVm.NoWrap.mono (evi_noWrap h hi) (by omega)) le_rfl (by omega))
  obtain ⟨ts9, vals9, evs9⟩ :=
    keep_mem h hi (hma.kept hwf) (hma.sameOutside hwf) hW9 H.ts H.vals H.evs H.osz
  have fw9 : FW m0 st.data (cws m0) :=
    FW.block hma hwf (os := [16, 24, 32, 40, 48]) (fun p hp ↦ cws_mem hp)
      (by rw [Bus.after_eq run_b9]; decide) H.cw
  -- The point's count is `0`.
  have hw0 : (wordOf st.data.dmem (evi m0 i)).toNat = 0 := by
    have := wordAt_of_load hma hwf (r := 1) (o := 0) rfl (by omega) (by rw [mem9])
    rw [NativeRustcVm.addr_add_zero] at this
    rw [NativeRustcVm.wordOf_of_wordAt this]
    rfl
  -- The arguments.
  have e0 : st.data.regs.X0.toBitVec = evi m0 i := by
    show rg st.data .X0 = _
    rw [rv hma r0]; exact H.x27
  have e1 : st.data.regs.X1 = m0.regs.X3 := by
    apply UInt64.toBitVec_inj.mp
    show rg st.data .X1 = _
    rw [rv hma r1, ld0, H.cw (32, rg m0 .X3) (by simp [cws])]; rfl
  have hx4 := Pre.x4 h
  have e2 : st.data.regs.X2.toNat = min (heights.getD i 0) m0.regs.X4.toNat := by
    show (rg st.data .X2).toNat = _
    have hh : (wordOf m.dmem (rg m0 .X5 + BitVec.ofNat 64 (8 * i))).toBitVec.toNat =
        heights.getD i 0 := height_word h H.fr hi
    have l2 : (Sym.load 2 0 8).eval
        (E2 m0 m (evi m0 i) lit% tableEvalBytes (rg m0 .X5 + BitVec.ofNat 64 (8 * i)) 8) =
        (wordOf m.dmem (rg m0 .X5 + BitVec.ofNat 64 (8 * i))).toBitVec := by
      rw [ld2, NativeRustcVm.addr_add_zero]
    have l40 : (Sym.load 0 40 8).eval
        (E2 m0 m (evi m0 i) lit% tableEvalBytes (rg m0 .X5 + BitVec.ofNat 64 (8 * i)) 8) = m0.regs.X4.toBitVec :=
      by rw [ld0, H.cw (40, rg m0 .X4) (by simp [cws])]; rfl
    have h4 : m0.regs.X4.toBitVec.toNat = m0.regs.X4.toNat := rfl
    rw [rv hma r2, eval_min, l2, l40]
    split <;> omega
  have hmin : min (heights.getD i 0) m0.regs.X4.toNat ≤ 30 := by
    unfold tablePointCap at hx4; omega
  have pr := rin_mono (Pre.pt h) (k := 24 * min (heights.getD i 0) m0.regs.X4.toNat) (by omega)
  have hle := ext_le
  have hpre : BufEWExtendPre 30 st.data := by
    simp only [BufEWExtendPre]
    rw [e0, e1, e2, hw0]
    refine ⟨by omega, Bus.Fr.readable hfr9 ⟨NativeRustcVm.Mapped.mono eo.1 (by omega),
      NativeRustcVm.NoWrap.mono eo.2.1 (by omega)⟩, Bus.Fr.readable hfr9 pr.1, ?_⟩
    exact (apart_sub (o := lit% tableEvalBytes * i) (k := 728)
      (pr.2.2 ⟨ev m0, tableEvalsBytes⟩ (by simp)).symm (ev_noWrap h)
      (by show lit% tableEvalBytes * i + 728 ≤ tableEvalsBytes
          simp only [tableEvalsBytes, nTables, NativeVm.Math.Tables.tablesW_size,
            show tableEvalBytes = lit% tableEvalBytes by decide]; omega) : _)
  have hin : ∀ q, InRange (evi m0 i) (8 + 24 * 30) q → outs m0 q := fun q hq ↦
    .inr (.inr (evi_in h hi (NativeRustcVm.InRange.mono hq
      (NativeRustcVm.NoWrap.mono (evi_noWrap h hi) (by omega)) (evi_noWrap h hi) le_rfl
      (by omega))))
  have hpc' : st.pc = Labels.label NativeRustcVmArm.Vm.BufEW30Extend.entryLabel ∧
      retOf st.data = Host.addrOf (k + b10Offset) :=
    ⟨hpc.1, hpc.2.trans (addr_eq (by rw [Nat.add_assoc, b9_next]))⟩
  have hch : ∀ m', BufEWExtendPost 30 st.data m' → SameOutside st.data.dmem m'.dmem
      (fun q ↦ InRange (stackBelow st.data bufExtendStack) bufExtendStack q ∨
        InRange (evi m0 i) (8 + 24 * 30) q) := fun m' hq ↦ by
    have := hq.2.1
    unfold Changes at this
    rw [e0] at this
    exact NativeRustcVm.SameOutside.mono this fun q hq ↦ hq.elim .inr .inl
  refine Bus.Gkr.Fr.callSpec hfr9 hN hle (fun _ h ↦ nomatch h) slots_le (outs_frame h) hext
    hpc' hpre (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono (hch m' hq) fun q hq ↦
      hq.elim .inl fun hq ↦ .inr (hin q hq), hq.2.2⟩) fun m5 hfr5 hq5 hcs5 ↦ ?_
  have hs5 := hch m5 hq5
  have hfit : (wordOf st.data.dmem st.data.regs.X0.toBitVec).toNat + st.data.regs.X2.toNat ≤ 30 :=
    by rw [e0, hw0, e2]; omega
  have hq5' := hq5.1
  split at hq5'
  rotate_left
  · exact absurd hfit ‹_›
  obtain ⟨hx0, hbuf⟩ := hq5'
  have hpt : (NativeRustcVm.bufEWOf st.data.dmem st.data.regs.X0.toBitVec ++
      (slice st.data st.data.regs.X1 st.data.regs.X2).toList) = (pti heights m0 i).toList := by
    rw [NativeRustcVm.bufEWOf, e0, hw0, e1]
    unfold slice
    rw [e2, ewsOf_in h hfr9 pr, ewsOf_take,
      show ewsOf st.data.dmem (evi m0 i + 8#64) 0 = [] from rfl]
    show _ = ((ptw m0).extract 0 (heights.getD i 0)).toList
    rw [Array.toList_extract]
    simp [ptw, slice]
  rw [hpt, e0] at hbuf
  have hat := Bus.Gkr.Fr.at_ (ctx h) hfr9 (outs_rc h)
  obtain ⟨ts5, vals5, evs5⟩ := keep_mem h hi hq5.2.2.2.2 hs5
    (fun q hq ↦ hq.elim (fun hq ↦ .inl ((ctx h).inRange_stack hat hle hq))
      fun hq ↦ .inr (NativeRustcVm.InRange.mono hq
        (NativeRustcVm.NoWrap.mono (evi_noWrap h hi) (by omega))
        (NativeRustcVm.NoWrap.mono (evi_noWrap h hi) (by omega)) le_rfl (by omega)))
    ts9 vals9 evs9 H.osz
  have fw5 : FW m0 m5 (cws m0) :=
    FW.out h hfr9 hle (fun p hp ↦ by have := cws_lt hp; omega)
      (NativeRustcVm.SameOutside.mono hs5 fun q hq ↦ hq.elim .inl fun hq ↦ .inr (hin q hq)) fw9
  -- `b10`: `Some`.
  refine Bus.Gkr.Fr.runBlock hS (by rw [N_eq]; omega) rfl hfr5 (hb10 hp) run_b10 rfl rfl
    (by decide) (by decide) fun st6 hfr6 hd6 hm6 hpc6 ↦ ?_
  have hm6' : Match (E0 m0 m5) (after b10 sF) st6.data := by rw [Bus.after_eq run_b10]; exact hm6
  obtain ⟨-, -, k10⟩ := ok_b10
  have hc : SBool.eval (E0 m0 m5) (.cmp .eq .W32 (.reg .X0) (.lit 0)) = false := by
    show CmpOp.eq.apply .W32 (m5.regs.getXReg .X0).toBitVec (BitVec.ofNat 64 0) = false
    rw [show m5.regs.getXReg .X0 = m5.regs.X0 from rfl, hx0]
    rfl
  simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte] at hpc6
  have kr : ∀ r ∈ cs, st6.data.regs.getXReg r = st.data.regs.getXReg r := fun r hr ↦ by
    rw [rk hm6' (keeps_get k10 hr), hcs5 r (cs_saved r hr)]
  have G : ∀ r ∈ [XReg.X19, .X20, .X21, .X24, .X26, .X27, .X29],
      st6.data.regs.getXReg r = m.regs.getXReg r := fun r hr ↦ by
    rw [kr r (by revert r hr; simp [cs]), k9r r hr]
  have G' : ∀ {r : XReg}, r ∈ [XReg.X19, .X20, .X21, .X24, .X26, .X27, .X29] →
      rg st6.data r = rg m r := fun hr ↦ by unfold rg; rw [G _ hr]
  have pw := fw_ewWords hprod
  have x22 : rg st6.data .X22 = rg m0 .X5 + BitVec.ofNat 64 (8 * (i + 1)) := by
    unfold rg
    rw [kr .X22 (by simp [cs])]
    show rg st.data .X22 = _
    rw [rv hma r22, eval_add_lit]
    show rg m .X22 + _ = _
    rw [H.x22, NativeRustcVm.addr_add_add, show 8 * i + 8 = 8 * (i + 1) by ring]
  have x28 : st6.data.regs.X28 = p.c0 := by
    apply UInt64.toBitVec_inj.mp
    show rg st6.data .X28 = _
    unfold rg; rw [kr .X28 (by simp [cs]), ← rg, rv hma r28, ld0]
    exact pw (128, _) (by simp [ewWords])
  have x23 : st6.data.regs.X23 = p.c1 := by
    apply UInt64.toBitVec_inj.mp
    show rg st6.data .X23 = _
    unfold rg; rw [kr .X23 (by simp [cs]), ← rg, rv hma r23, ld0]
    exact pw (136, _) (by simp [ewWords])
  have x25 : st6.data.regs.X25 = p.c2 := by
    apply UInt64.toBitVec_inj.mp
    show rg st6.data .X25 = _
    unfold rg; rw [kr .X25 (by simp [cs]), ← rg, rv hma r25, ld0]
    exact pw (144, _) (by simp [ewWords])
  have ent : TableEvalAt st6.data.dmem (evi m0 i) (pti heights m0 i, xs) := by
    rw [hd6]; exact ⟨hbuf, vals5⟩
  have ts6 : TStateAt st6.data.dmem m0.regs.X1.toBitVec a s' := by rw [hd6]; exact ts5
  have evs6 : ∀ j (h : j < o.size), TableEvalAt st6.data.dmem (evi m0 j) o[j] := by
    rw [hd6]; exact evs5
  refine Bus.Gkr.at_pc (hpc6.trans (addr_eq (by rw [Nat.add_assoc, b10_next]))) (cont st6.data
    ⟨hfr6, FW.of_dmem hd6 fw5, (G' (by simp)).trans H.x26, (G' (by simp)).trans H.x20,
      (G' (by simp)).trans H.x21, x22, (G' (by simp)).trans H.x27,
      (G .X19 (by simp)).trans H.x19, (G .X24 (by simp)).trans H.x24,
      (G .X29 (by simp)).trans H.x29, x28, x23, x25, ts6, ent, evs6, H.osz⟩)

end

end NativeRustcVmArm.Tables.TableTerms
