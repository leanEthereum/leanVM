module

public import ProverAsm.Bus.X64.LayoutTables.Memory.Counted
public import ProverAsm.Bus.X64.LayoutTables.Memory.TailDrop

/-!
# From a `Flushes` method's precondition

`SelfAt` and `ArgsOk`, which the methods' preconditions share, give the tail's arguments (`rw_ok`) and, for `memory`
and `memory_if_any`, the address and the values (`mem_args`). Then the tail that these two share: `mem_pair`,
`slice_drop`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Memory

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Arith (LabOk)
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape hasWord usize_has live_pairwise)
open ProverAsm.Statement.TranscriptTier (stackRegion)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S H : Nat} {σ0 : RtState} {m0 : MachineData} {bP bL : Buf} {lP lL : Nat}
  {rs blocks : List (BitVec 64 × Nat)}

/-- **A region that the method reads or writes**: data memory off the stack, none of it the runtime's. -/
theorem args_lab (hA : ArgsOk σ0 S bP bL rs blocks m0) {r : BitVec 64 × Nat} (hr : r ∈ rs) : LabOk σ0 S m0 r :=
  ⟨(hA.1 r hr).1, ⟨hA.2.2.2.1 r (List.mem_append_left _ hr),
    (List.pairwise_append.mp hA.2.2.2.2).2.2 r hr _ (List.mem_cons_self ..)⟩,
    fun _ hi => hA.2.1 _ ⟨r, hr, inRange_add hi⟩⟩

/-- **An old buffer or a block of the forms passed**: live, data memory off the stack, none of it the runtime's. -/
theorem args_blk (hR : RtPre rt S σ0 m0) {a : BitVec 64} (hS : SelfAt σ0 m0.dmem a bP bL lP lL)
    (hA : ArgsOk σ0 S bP bL rs blocks m0) {x : BitVec 64 × Nat} (hx : x ∈ bP.block 24 ++ bL.block 24 ++ blocks) :
    x ∈ σ0.live ∧ LabOk σ0 S m0 x := by
  obtain ⟨hl, hmap, hnw⟩ : x ∈ σ0.live ∧ Mapped m0.dmem x.1 x.2 ∧ NoWrap x.1 x.2 := by
    rcases List.mem_append.mp hx with hx | hx
    exacts [hS.2.2.2.2 x hx, hA.2.2.1 x hx]
  have hap := (List.pairwise_cons.mp (List.pairwise_append.mp hA.2.2.2.2).2.1).1 x hx
  exact ⟨hl, hmap, ⟨hnw, Tables.apart_symm hap⟩, fun i hi => hR.2.2.1.1 x hl i hi⟩

/-- `free`'s GOT slot is the method's to read, the region `r` and the live blocks `bs` apart. -/
theorem slot_ok (hR : RtPre rt S σ0 m0) {bs : List (BitVec 64 × Nat)} (hbs : ∀ x ∈ bs, x ∈ σ0.live)
    {r : BitVec 64 × Nat} (hr : GotApart r.1 r.2) {i : Nat} (hi : i < 8) :
    Mine [r] (give σ0 bs) S m0 (gotAddr "free" + BitVec.ofNat 64 i) :=
  got_mine hR hbs (fun x hx => by rw [List.mem_singleton.mp hx]; exact hr) hi

/-- **The tail's arguments** from the precondition: `gone` some of the blocks of the forms passed. -/
theorem rw_ok (hR : RtPre rt S σ0 m0) {a : BitVec 64} (hS : SelfAt σ0 m0.dmem a bP bL lP lL)
    (hA : ArgsOk σ0 S bP bL ((a, 48) :: rs) blocks m0) {gone : List (BitVec 64 × Nat)} (hg : gone.Sublist blocks)
    (hpos : ∀ x ∈ gone, 0 < x.2) {push pull : List FormRs} :
    (Rw.mk a bP bL lP lL push pull gone).Ok σ0 S m0 where
  hdrP := hS.1
  hdrL := hS.2.1
  capP := hS.2.2.1
  capL := hS.2.2.2.1
  self := args_lab hA (List.mem_cons_self ..)
  got := (hA.1 _ (List.mem_cons_self ..)).2
  live x hx := (args_blk hR hS hA ((List.Sublist.append_left hg _).subset hx)).1
  blk x hx := (args_blk hR hS hA ((List.Sublist.append_left hg _).subset hx)).2
  pos x hx := by
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx <;> exact Tables.Buf.block_pos (by decide) hx
    · exact hpos x hx
  pw := hA.2.2.2.2.sublist (List.Sublist.cons_cons _ ((List.Sublist.append_left hg _).trans
    ((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _))))
  slot i hi := slot_ok hR (fun x hx => (args_blk hR hS hA ((List.Sublist.append_left hg _).subset hx)).1)
    (hA.1 _ (List.mem_cons_self ..)).2 hi

/-- **`memory`'s and `memory_if_any`'s address and values** from the precondition. -/
theorem mem_args (hR : RtPre rt S σ0 m0) {a pA pV : BitVec 64} (hS : SelfAt σ0 m0.dmem a bP bL lP lL) {fA : FormRs}
    {tA : Option Node} {vs : Vector FormRs 3} {tv : List (Option Node)}
    (hA : ArgsOk σ0 S bP bL rs (formBlocks tA ++ tv.flatMap formBlocks) m0) (hpA : (pA, 24) ∈ rs)
    (hpV : (pV, 72) ∈ rs) (hfA : FormAt m0.dmem pA fA tA) (hhA : HeightsAt m0.dmem pA 1 H)
    (hfV : FormSliceAt m0.dmem pV vs.toList tv) (hhV : HeightsAt m0.dmem pV 3 H) :
    MemArgs S H σ0 pA pV fA tA vs tv m0 where
  addr := args_lab hA hpA
  vals := args_lab hA hpV
  fA := hfA
  hA := hhA
  fV := hfV
  hV := hhV
  live _ hx := (args_blk hR hS hA (List.mem_append_right _ hx)).1
  blk _ hx := (args_blk hR hS hA (List.mem_append_right _ hx)).2
  pw := hA.2.2.2.2.sublist (List.Sublist.append (List.singleton_sublist.mpr hpV)
    ((List.sublist_append_right _ _).trans (List.sublist_cons_self _ _)))

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F N H : Nat} {σ0 : RtState} {m0 : MachineData} {R : Rw}
  {pA pV : BitVec 64} {fA f0 : FormRs} {tA t0 : Option Node} {vs : Vector FormRs 3} {tv : List (Option Node)}

/-- The last record's height `0`, after a leaf. -/
theorem counter_height {P : (Nat → BitVec 64) → Prop} {rk : GRecs} {oc : Nat} {fc : FormRs}
    {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData}
    (h : Held rt σ0 m0 F P { rk with fs := rk.fs ++ [(oc, fc)] } pad g d) (hz : oc ∈ rk.hz) :
    HeightsAt d.dmem (frB F m0 + BitVec.ofNat 64 oc) 1 0 := by
  obtain ⟨-, -, -, σ, s, -, -, -, hat⟩ := h
  exact (gat_last hat).2.2.1 hz

/-- **`pair` in `memory` and `memory_if_any`**: the records are `constant(SEP_MEM)` at the frame's `op` and the two
rows; the address's copy, whose words the cut knows, follows the constant. The method then owns the prefix's two
trees. -/
theorem mem_pair (hpair : PairSpec rt Sr) (h : MemArgs S H σ0 pA pV fA tA vs tv m0) (hO : R.Ok σ0 S m0)
    (hgone : R.gone = formBlocks tA) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) {A B : Cut2} (hAc : FrameCut F A)
    (hBc : FrameCut F B) {p : Nat} (hBp : B.rs.length ≤ p) (hd : DirtyOk F A = true)
    {hz : List Nat} {oP oL op : Nat} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtF k F S σ0 m0 A (Held rt σ0 m0 F (AddrG m0 pA)
      { ts := [], cl := [], buf := false, hz := hz, fs := [(op, f0)], vs := [(oP, R.push), (oL, R.pull)] } []) g st)
    {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call pairLabel B.i))
    (hok : callOk2 [] [] [] A B p Sy [(0, 0, F)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, F)] ++ []).all (covered [] (exOf [] []) A B) = true)
    (hw : ∀ w ∈ [(oP, 24), (oL, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ F + 8 ∧ 0 < w.2)
    (hwp : [(oP, 24), (oL, 24)].Pairwise fun w w' : Nat × Nat => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hop : op + 48 ≤ F + 8) (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : reg st1.data .rdi = R.a)
    (hrsi : Sy.reg .rsi = some (.ptr 0 oP)) (hrdx : Sy.reg .rdx = some (.ptr 0 oL))
    (hwo : WriteOk 2 [] A [(0, 0, F)] = true) (hlo : LimOk A [(0, 0, F)] = true)
    (hun : (([(op, 24), (oP, 24), (oL, 24)] : List (Nat × Nat)).all fun q => untouched Sy 0 q.1 q.2) = true)
    (hwd : (addrWr (op + 24)).all (hasWord A Sy) = true) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ t0 g', AtTail k F S σ0 m0 R B (TailP rt σ0 m0 R
      ([t0, tA].flatMap formBlocks) fun d => FormSliceAt d.dmem (frB F m0 + BitVec.ofNat 64 op) [f0, fA] [t0, tA])
        g' st2) st1 := by
  have hstd : RegsOk F 2 σ0 S m0 A g := (hAc.std hA fun i hi => by
    obtain ⟨h1, h2, h3, -⟩ := hO.slot i hi
    exact ⟨h1, fun h => h2 (.inl h), h3, not_inRegions_nil⟩).regsOk
  have hF := Held.leaf hC hA hA.p hstd (blkIn_none hAc.len hAc.born) hm
    (callOk2_within hok) hwo hun (fun q hq => by
      simp only [GRecs.recs, List.map_nil, List.nil_append, Bool.false_eq_true, ite_false, Option.isSome_none,
        List.map_cons, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · show op + 24 ≤ F + 8; omega
      · exact (hw _ (by simp)).2.1
      · exact (hw _ (by simp)).2.1)
  have hkm := keptMine_leaf hC hA hd hm (callOk2_within hok) hlo
  have hr : ∀ (r : Reg64) (q : Nat), Sy.reg r = some (.ptr 0 q) → reg st1.data r = frB F m0 + BitVec.ofNat 64 q :=
    fun r q hr => (hm.regs r _ hr).trans (hstd.ptr q)
  have hoff : ∀ a b, off (frB F m0 + BitVec.ofNat 64 a) b = frB F m0 + BitVec.ofNat 64 (a + b) := fun a b => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  -- the address's copy
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have haddr : FormAt st1.data.dmem (off (frB F m0 + BitVec.ofNat 64 op) 24) fA tA := by
    rw [hoff]
    obtain ⟨h22, h23, h24⟩ := hA.p.2.1
    have hu : ∀ {o : Nat} {v : Sym}, (⟨0, o, 8, v⟩ : Write) ∈ addrWr (op + 24) → o + 8 ≤ F + 8 →
        UsizeAt st1.data.dmem (frB F m0 + BitVec.ofNat 64 o) (v.eval (A.envAt k g st.data)).toNat := fun hw' ho =>
      usize_has hA hm (List.all_eq_true.mp hwd _ hw') hb0 ho
    refine (addr_moved h hC hkm fun j hj => ?_).1
    match j, hj with
    | 0, _ => exact h22 ▸ hu (o := op + 24) (v := .var 22) (by simp [addrWr]) (by omega)
    | 1, _ => exact h23 ▸ hu (o := op + 24 + 8) (v := .var 23) (by simp [addrWr]) (by omega)
    | 2, _ => exact h24 ▸ hu (o := op + 24 + 16) (v := .var 24) (by simp [addrWr]) (by omega)
  -- the records at the call
  obtain ⟨hdf, -, -, σ1, s, hrt, hperm, hnb, hat⟩ := hF
  obtain ⟨t0, hsf⟩ : ∃ t0, s.forms = [t0] := List.length_eq_one_iff.mp hat.2.2.2.1
  obtain ⟨sP, sL, hsv⟩ : ∃ sP sL, s.vecs = [sP, sL] := by
    have hvl : s.vecs.length = 2 := hat.1.2.1
    match hv : s.vecs, hvl with
    | [sP, sL], _ => exact ⟨sP, sL, rfl⟩
  have hst : s.t = [] := List.length_eq_zero_iff.mp hat.1.1.1
  have hf0 := (hat.2.2.2.2 0 (by simp) (by rw [hsf]; simp)).1
  have hfP := (hat.1.2.2 0 (by simp) (by rw [hsv]; simp)).1
  have hfL := (hat.1.2.2 1 (by simp) (by rw [hsv]; simp)).1
  simp only [hsf, List.getElem_cons_zero] at hf0
  simp only [hsv, List.getElem_cons_zero, List.getElem_cons_succ] at hfP hfL
  have hblk : ([] : List (BitVec 64 × Nat)) ++ s.blocks
      { ts := [], cl := [], buf := false, hz := hz, fs := [(op, f0)], vs := [(oP, R.push), (oL, R.pull)] } =
        (sP.blocks ++ sL.blocks) ++ formBlocks t0 := by
    simp [GShape.blocks, Tables.tabsBlocks, hst, hsv, hsf]
  rw [hblk] at hperm hnb
  have hX : ∀ d2 : MachineData, Agree st1.data.dmem d2.dmem (formBlocks t0 ++ R.gone) →
      Same st1.data.dmem d2.dmem (frB F m0) (frB F m0) (F + 8) →
      FormSliceAt d2.dmem (frB F m0 + BitVec.ofNat 64 op) [f0, fA] [t0, tA] := fun d2 hag hfr => by
    have hs : ∀ j, j + 24 ≤ 48 → Same st1.data.dmem d2.dmem (off (frB F m0 + BitVec.ofNat 64 op) j)
        (off (frB F m0 + BitVec.ofNat 64 op) j) 24 := fun j hj i hi => by
      rw [hoff, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hfr _ (by omega)
    refine ⟨rfl, fun i hi hi' => ?_⟩
    match i, hi with
    | 0, _ =>
      exact FormAt.move (by simpa [off] using hf0) (hs 0 (by omega)) (hag.mono fun x hx => List.mem_append_left _ hx)
    | 1, _ =>
      exact haddr.move (hs 24 (by omega)) (hag.mono fun x hx => List.mem_append_right _ (by rw [hgone]; exact hx))
  refine Eventually.mono (tail_pair hpair (hO.pre0 hC) hO hC hSr hAc hBc hBp hA hm hpc hok hcv hw hwp
    ((hr .rsp 0 hrsp).trans (BitVec.add_zero _)) hrdi (hr .rsi oP hrsi) (hr .rdx oL hrdx) hdf hrt hperm hnb hfP hfL hkm
    hX) fun st2 h => h.imp_right fun ⟨g', h⟩ => ⟨t0, g', ?_⟩
  have e : formBlocks t0 ++ R.gone = [t0, tA].flatMap formBlocks := by rw [hgone]; simp
  rw [e] at h
  exact h

/-- **The drop of a slice of forms on the frame**, the method's last blocks. -/
theorem slice_drop (hdrop : DropFormsSpec rt Sr) (hO : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S)
    {A B : Cut2} (hAc : FrameCut F A) (hBc : FrameCut F B) {p : Nat} (hBp : B.rs.length ≤ p)
    {op : Nat} {fs : List FormRs} {ns : List (Option Node)}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtTail k F S σ0 m0 R A (TailP rt σ0 m0 R (ns.flatMap formBlocks)
      fun d => FormSliceAt d.dmem (frB F m0 + BitVec.ofNat 64 op) fs ns) g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call dropFormsLabel B.i))
    (hok : callOk2 [] [] [] A B p Sy [(0, 0, F)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, F)] ++ []).all (covered [] (exOf [] []) A B) = true) (h8 : 8 ≤ op)
    (hop : op + 24 * fs.length ≤ F + 8) (hn : 0 < fs.length)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 op))
    (hrsi : (reg st1.data .rsi).toNat = fs.length) (hun : untouched Sy 0 op (24 * fs.length) = true) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', AtTail k F S σ0 m0 R B (TailP rt σ0 m0 R [] fun _ => True) g' st2) st1 := by
  have hstd : StdCut F 2 [] R.xs (R.X σ0) S m0 A g := hAc.std hA hO.slot
  refine tail_drop hdrop hO hC hSr hAc hBc hBp hA hm hpc hok hcv hrsp (Bl' := []) (by simp) hn (.inl ⟨op, h8, hop, rfl⟩)
    ((hm.regs .rdi _ hrdi).trans (hstd.ptr op)) hrsi (Xr := fun _ => True) (fun hf hag => ⟨⟨hf.1, fun i hi hi' => ?_⟩,
      trivial⟩) fun _ _ _ _ => trivial
  refine (hf.2 i hi hi').move (fun j hj => ?_) (hag.mono fun x hx =>
    List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hx⟩)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact untouched_same hm (hstd.frame' (k := k) (d := st.data)) (o := op) (n := 24 * fs.length) hop hun
    (24 * i + j) (by omega)

end

end

end ProverAsm.Bus.X64.LayoutTables.Memory
