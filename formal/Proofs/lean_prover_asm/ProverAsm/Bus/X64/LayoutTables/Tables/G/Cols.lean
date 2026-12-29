module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Rod
public import ProverAsm.Bus.X64.LayoutTables.Tables.DFacts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W1

/-!
# `tables`' phase G: the two `cols`

`flushes_jump`'s `cols(JUMP_COLUMNS, [..])`, nine names then five, each `[&str; n]::try_map` (`ColsSpec n`): the
leaf writes the names' `&str`s at the frame's 408, the call writes the columns at the frame's 200, which the next
cut has as ghosts from 31 (`GP`). `cols_call` is the call for any table of names and offset (F's are
`DEREF_COLUMNS`' at 88 and 824); `gN_step` and `gC9_step` are G's two instances.

The facts every call of G shares are here too: a byte of a block the function allocated is neither the caller's
nor on the stack, so the leaf's frame writes and a callee's stack miss the blocks (`blk_safe`); `.LCPI1172_22`'s
alignment (`alignedG_ok`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

theorem strsOk_spec {Sy : SState} {ns : List (Label × Nat)} (h : strsOk Sy ns = true) {i : Nat}
    (hi : i < ns.length) : wrote Sy 0 (408 + 16 * i) (.label ns[i].1) = true ∧
      wrote Sy 0 (416 + 16 * i) (.lit ns[i].2) = true := by
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
  exact this

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

omit [Host] in
/-- The low five bits of a word. -/
theorem and31_toNat (x : BitVec 64) :
    (BinOp.apply .and .W64 x (BitVec.ofNat 64 31)).toNat = x.toNat % 32 := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 5

/-- **`alignedG`'s facts** at a cut of G: RSP 8 into the frame 16-aligned, `.LCPI1172_22` 32-aligned. -/
theorem alignedG_ok (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2} (hc : Std0 c = true)
    {buf : Bool} (hr : c.rs.take 10 = rsGb buf) {g : Nat → BitVec 64} {d : MachineData}
    (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 2064)
    (h46 : g 46 = (Kraken.label! constLabel).toBitVec) : ∀ q ∈ alignedG, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact aligned_ok hpre hS hc h17 q hq
  · rw [List.mem_singleton] at hq
    subst hq
    have hT : Statement.TablesAt m0 S tablesRodataI := hpre.2.2.2.2.2.2.2.2.2.1
    have hal : (Kraken.label! constLabel).toBitVec.toNat % Statement.tableAlign constLabel = 0 :=
      (hT (constLabel, wordsLE [0, 0, 8, 0]) (by decide)).1.2
    have hb : (c.envAt k g d).base 8 = g 46 := by
      apply Env.base_eq (n := 32)
      show (c.regions g)[8]? = _
      rw [Cut.regions_get, ← List.take_append_drop 10 c.rs, hr]
      rfl
    show (BinOp.apply .and .W64 ((c.envAt k g d).base 8 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
    rw [and31_toNat, hb, h46, BitVec.ofInt_ofNat, BitVec.add_zero]
    have : Statement.tableAlign constLabel = 32 := by decide
    rw [this] at hal
    omega

/-- **A byte of a new block**: not the caller's, not on the stack. -/
theorem blk_safe (hpre : TablesPreI rt S σ0 m0) {σ : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)}
    (hnb : ∀ x ∈ L, NewBlk σ0 m0 σ d x.1 x.2) {p : BitVec 64} (hp : InRegions L p) :
    ¬Mine σ0 S m0 p ∧ ¬scratchRet m0 S p := by
  obtain ⟨x, hx, hxp⟩ := hp
  have hb := hnb x hx
  have hnw := hb.2.1
  unfold NoWrap at hnw
  have hxp' := (inRange_iff hnw).mp hxp
  obtain ⟨i, hi, rfl⟩ := addr_of_range hxp'.1 hxp'.2
  exact ⟨NewBlk.not_mine hb hi, NewBlk.not_stack hpre hb hi⟩

/-- A frame byte at `o`. -/
theorem frame_off (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {o : Nat} (ho : o < 2072) :
    (fr0 m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 2064 + o := frame_toNat hpre hS ho

/-- A table off the stack is apart from the frame's bytes. -/
theorem apart_frame (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {b : BitVec 64} {n : Nat}
    (h : Apart b n (Statement.stackOf m0 S) (S + 8)) {o l : Nat} (ho : o < 2072) (hol : o + l ≤ 2072) :
    Apart b n (fr0 m0 + BitVec.ofNat 64 o) l := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold Apart Statement.stackOf at *
  rw [rsp_sub hS0] at h
  rw [frame_off hpre hS ho]
  omega

/-- **A range off the entry's stack is off a callee's**, entered at the frame's base. -/
theorem offStack_callee (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {d1 : MachineData}
    (hrsp : rspOf d1 = fr0 m0) {a : BitVec 64} {n : Nat} (h : OffStack m0 S a n) : OffStack d1 Sr a n := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hnw, hap⟩ := h
  refine ⟨hnw, ?_⟩
  unfold Apart at hap ⊢
  unfold NoWrap at hnw
  have hfr : (fr0 m0).toNat = (rspOf m0).toNat - 2064 := rsp_sub (by omega)
  rw [rsp_sub hS0] at hap
  rw [hrsp, rsp_sub (by omega), hfr]
  omega

/-- **The frame's bytes from 8 on are off a callee's stack**, entered at the frame's base. -/
theorem frame_offStack_callee (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {d1 : MachineData}
    (hrsp : rspOf d1 = fr0 m0) {o l : Nat} (ho : 8 ≤ o) (ho2 : o < 2072) (hol : o + l ≤ 2072) :
    OffStack d1 Sr (fr0 m0 + BitVec.ofNat 64 o) l := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hfr : (fr0 m0).toNat = (rspOf m0).toNat - 2064 := rsp_sub (by omega)
  unfold OffStack NoWrap Apart
  rw [hrsp, rsp_sub (by omega), hfr, frame_off hpre hS (by omega)]
  omega

/-- `cols`' memory results: the `n` words from the frame's `o`, ghosts from `j`. -/
def colsResAt (o n j : Nat) : List (Nat × Nat × Nat) := (List.range n).map fun i => (0, o + 8 * i, j + i)

omit [Host] in
theorem colsRes_eq {n j : Nat} : colsRes n j = colsResAt 200 n j := rfl

/-- **`cols`**, from a cut `A` to `B`: the leaf has written the `n` names' `&str`s (`nl`: label, length) at the
frame's 408 and points RDI at the frame's `o`; the call writes `cols rs ns` there, `rs` the strings of a table of
names (`StrTab`, at the label `l`), the ghosts from `31 + n0` at `B`. `A`'s regions are G's ten, then its label
regions (`labs`), none born but the result's buffer; `B` keeps them. -/
theorem cols_call {n n0 : Nat} (hcols : ColsSpec n Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) (hAd : DirtyG A = true) {r : GRecs}
    (hAl : LabsOk A = true) (hAb : A.born = [6])
    (hBal : B.aliases = []) (hBb : B.bounds = alignedG) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 A (GFacts rt σ0 m0 n0 r []) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call (colsLabel n) B.i))
    {l : Label} {tn : List (Label × List UInt8)} {rs : List String} (ht : StrTab σ0 S m0 l tn rs)
    (htn : tn.length < 2 ^ 64) {o : Nat} (ho : 8 ≤ o) (hoe : o + 8 * n ≤ 2064)
        (hon : o + 8 * n ≤ 408 ∨ 408 + 16 * n ≤ o)
    {ns : List String} (hn : ns.length = n) (hn9 : n ≤ 9) {nl : List (Label × Nat)}
    {p : Nat} (hok : callOk2 [] [] (colsResAt o n (31 + n0)) A B p Sy [(0, 0, 2064)] [(0, o, o + 8 * n)] [] = true)
    (hcv : (A.dirty ++ [(0, 0, 2064)] ++ [(0, o, o + 8 * n)]).all
      (covered [] (exOf [] (colsResAt o n (31 + n0))) A B) = true)
    (hregs : Sy.reg .rsp = some (.ptr 0 0) ∧ Sy.reg .rdi = some (.ptr 0 o) ∧ Sy.reg .rsi = some (.ptr 0 408) ∧
      Sy.reg .rdx = some (.label l) ∧ Sy.reg .rcx = some (.lit tn.length) ∧ strsOk Sy nl = true)
    (hnl : nl.length = ns.length)
    (hnl' : ∀ q ∈ nl.zip ns, q.1.2 = q.2.utf8ByteSize ∧ q.2.toUTF8.toList.length = q.2.utf8ByteSize ∧
      q.1.2 < 18446744073709551616 ∧ (q.1.1, q.2.toUTF8.toList) ∈ tablesRodataI) (hn46 : n0 + n ≤ 15)
    (hsub : ∀ x ∈ ns, x ∈ rs)
    (hcg : ∀ i < n, (cols rs ns).getD i 0 = r.cl.getD (n0 + i) 0)
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec : ∀ q ∈ r.recs, q.1 + q.2 ≤ o ∨ o + 8 * n ≤ q.1) (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2, ∀ j, (j < 31 + n0 ∨ 31 + n0 + n ≤ j) →
      gC [] [] (colsResAt o n (31 + n0)) (A.envAt k g st.data) d2 j = g j)
    (hres : ∀ d2, ∀ i < n, gC [] [] (colsResAt o n (31 + n0)) (A.envAt k g st.data) d2 (31 + n0 + i) =
      word d2.dmem ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + 8 * i)))
    (hpl : A.rs.length = p := by rfl) (hAr : A.rs.take 10 = rsGb r.buf := by rfl) (hBr : B.rs = A.rs := by rfl) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', AtT k S σ0 m0 B (GFacts rt σ0 m0 (n0 + n) r []) g' st2) st1 := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨⟨hdf, ⟨hrb, hcol⟩, σ, s, hrt, hperm, hnb, hat⟩, -⟩ := hA.p
  set E0 := A.envAt k g st.data with hE0
  have hb0 : E0.regions[0]? = some (fr0 m0, 2072) := frame_region hA hA0
  have hbase : E0.base 0 = fr0 m0 := Env.base_eq hb0
  have hfr : (fr0 m0).toNat = (rspOf m0).toNat - 2064 := rsp_sub (by omega)
  have h46 : g 46 = (Kraken.label! constLabel).toBitVec := by
    have := hA.m.labels constLabel 8 (LabsOk.lookup hAl rfl)
    rwa [Env.base_eq (show E0.regions[8]? = some (g 46, 32) by
      show (A.regions g)[8]? = _
      rw [Cut.regions_get, ← List.take_append_drop 10 A.rs, ← List.take_append_drop 10 A.rs, hAr]
      rfl)] at this
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hw : writesWithin Sy [(0, 0, 2064)] = true := callOk2_within hok
  have hs1 := hm.sameOutside_within hA.wf hw
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hstrs⟩ := hregs
  have hrsp : rspOf st1.data = fr0 m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hr1]
    show E0.base 0 + BitVec.ofInt 64 0 = _
    rw [hbase]
    exact BitVec.add_zero _
  have hptr : ∀ o : Nat, (Sym.ptr 0 o).eval E0 = fr0 m0 + BitVec.ofNat 64 o := fun o => by
    show E0.base 0 + BitVec.ofInt 64 (o : Int) = _
    rw [BitVec.ofInt_natCast, hbase]
  have hrdi : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 o := (hm.regs .rdi _ hr2).trans (hptr o)
  have hrsi : reg st1.data .rsi = fr0 m0 + BitVec.ofNat 64 408 := (hm.regs .rsi _ hr3).trans (hptr 408)
  have hrdx : reg st1.data .rdx = (Kraken.label! l).toBitVec := hm.regs .rdx _ hr4
  have hrcx : (reg st1.data .rcx).toNat = rs.length := by
    rw [show reg st1.data .rcx = _ from hm.regs .rcx _ hr5, ← ht.length]
    show (BitVec.ofNat 64 tn.length).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htn]
  -- the bytes never written, the leaf's frame writes
  have hrod := rod_leaf hpre hS hA hA0 hAd hm hw (by simp [LimG])
  have hF := fun {a} (h : InLim E0 [(0, 0, 2064)] a) => frame_write hpre hS hA hA0 h
  have hrt1 : RtOk rt σ0 m0 σ st1.data :=
    RtOk.write hrt hs1 hk1 (holeKept_of_match hm hA.wf rfl) fun a ha => ⟨(hF ha).1.not_own hrt, (hF ha).2.2⟩
  have hT : Statement.TablesAt m0 S tablesRodataI := hpre.2.2.2.2.2.2.2.2.2.1
  have hTo : ∀ t ∈ tablesRodataI, ∀ i < t.2.length, ¬σ0.own (off (Kraken.label! t.1).toBitVec i) :=
    hpre.2.2.2.2.2.2.2.2.2.2.1
  have hzip : ∀ i (h : i < nl.length) (h' : i < ns.length),
      nl[i].2 = ns[i].utf8ByteSize ∧ ns[i].toUTF8.toList.length = ns[i].utf8ByteSize ∧
        nl[i].2 < 18446744073709551616 ∧ (nl[i].1, ns[i].toUTF8.toList) ∈ tablesRodataI := fun i h h' =>
    hnl' (nl[i], ns[i]) (by
      have := List.getElem_mem (l := nl.zip ns) (n := i) (by simp [h, h'])
      simpa using this)
  -- the names' `&str`s at the frame's 408
  let pn : List (BitVec 64) := nl.map fun q => (Kraken.label! q.1).toBitVec
  have hstr : StrsAt st1.data.dmem (reg st1.data .rsi) ns pn := by
    refine ⟨by simp [pn, hnl], fun i hi hi' => ?_⟩
    have hil : i < nl.length := by omega
    obtain ⟨hw1, hw2⟩ := strsOk_spec hstrs hil
    obtain ⟨hz1, -, hlt, hz2⟩ := hzip i hil hi
    have hi9 : i < 9 := by omega
    rw [hrsi]
    refine ⟨?_, ?_, ?_⟩
    · have := usize_leaf hm hb0 (off := 408 + 16 * i) (by omega) (wrote_spec hw1)
      rw [off, addr_add]
      simp only [pn, List.getElem_map]
      exact this
    · have := usize_leaf hm hb0 (off := 416 + 16 * i) (by omega) (wrote_spec hw2)
      rw [off, addr_add, show 408 + (16 * i + 8) = 416 + 16 * i by omega, ← hz1]
      simp only [Sym.eval, BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt hlt] at this
      exact this
    · simp only [pn, List.getElem_map]
      exact BytesAt.rod hrod (hT _ hz2).1.1 fun j hj => rod_of_buf hpre (hT _ hz2).2 (hTo _ hz2) hj
  -- `cols`' precondition
  have hPc : ColsPre Sr rs ns (ptrsOf tn) pn st1.data := by
    refine ⟨rtPre_callee_stackOk_rt (pre_rt hpre) hSr hrsp hk0, hstr, by rw [hrdx]; exact strs_of hpre ht hrod,
      hrcx, hsub, fun i hi => ?_, ⟨?_, ?_⟩, fun q hq => ?_⟩
    · rw [hrdi, addr_add]
      exact hk1 _ (hA.wf.mapped 0 _ _ hb0 (o + i) (by omega))
    · show (reg st1.data .rdi).toNat + 8 * ns.length ≤ 2 ^ 64
      rw [hrdi, frame_off hpre hS (by omega)]
      omega
    · unfold Apart
      rw [hrdi, hrsp, frame_off hpre hS (by omega), rsp_sub (by omega)]
      omega
    · rw [hrdi, hn]
      rcases List.mem_append.mp hq with hq | hq <;> simp only [strsRegions, List.mem_cons, List.mem_map] at hq
      · rcases hq with rfl | ⟨⟨p, x⟩, hpx, rfl⟩
        · refine ⟨?_, by rw [hrsi]; exact frame_offStack_callee hpre hSr hrsp (by omega) (by omega) (by omega)⟩
          unfold Apart
          rw [hrsi, frame_off hpre hS (by omega), frame_off hpre hS (by omega)]
          omega
        · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hpx
          simp only [List.getElem_zip, Prod.mk.injEq, pn, List.getElem_map] at he
          obtain ⟨rfl, rfl⟩ := he
          have hil : i < nl.length := by simp at hi; omega
          have hin : i < ns.length := by simp at hi; omega
          obtain ⟨-, hz1, -, hz2⟩ := hzip i hil hin
          have hbuf := (hT _ hz2).2
          rw [hz1] at hbuf
          exact ⟨apart_frame hpre hS hbuf.2.2 (by omega) (by omega), offStack_callee hpre hSr hrsp hbuf.2⟩
      · rcases hq with rfl | ⟨⟨p, x⟩, hpx, rfl⟩
        · rw [hrdx]
          have := ht.1.1.2
          simp only [strRefs, List.length_map] at this
          rw [← ht.length]
          exact ⟨apart_frame hpre hS this.2 (by omega) (by omega), offStack_callee hpre hSr hrsp this⟩
        · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hpx
          simp only [List.getElem_zip, Prod.mk.injEq, ptrsOf, List.getElem_map] at he
          obtain ⟨rfl, rfl⟩ := he
          have hit : i < tn.length := by simp at hi; omega
          have hir : i < rs.length := by rw [← ht.length]; exact hit
          have hm' : tn[i] ∈ namesRod := ht.2.1 _ (List.getElem_mem _)
          have hbuf := ((namesRod_at hpre).1 _ hm').2
          rw [ht.len_get hit hir] at hbuf
          exact ⟨apart_frame hpre hS hbuf.2.2 (by omega) (by omega), offStack_callee hpre hSr hrsp hbuf.2⟩
  -- the call
  refine Eventually.mono (At2.call hA hm hpc (hcols rs ns (ptrsOf tn) pn hn) hPc rfl
    (σ := []) (res := []) (resM := colsResAt o n (31 + n0)) (p := p) (lim := [(0, 0, 2064)])
    (clim := [(0, o, o + 8 * n)]) (cp := []) (Rc := fun a => scratch st1.data Sr a) hok ?_)
    fun st2 h => ⟨_, h⟩
  intro st2 ⟨hsv, hnats, hso, hdf2⟩
  set g' := gC [] [] (colsResAt o n (31 + n0)) E0 st2.data with hg'
  -- what the call wrote: the result, on the frame, and the callee's stack
  have hresIn : ∀ {a}, InRange (reg st1.data .rdi) (8 * ns.length) a →
      (rspOf m0).toNat - 2064 + o ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 2064 + o + 8 * n := fun {a} h => by
    rw [hrdi, inRange_iff (by rw [frame_off hpre hS (by omega)]; omega), frame_off hpre hS (by omega), hn] at h
    exact h
  have hW : ∀ {a}, scratch st1.data Sr a ∨ InRange (reg st1.data .rdi) (8 * ns.length) a → Safe σ a :=
    fun {a} h => by
      rcases h with h | h
      · exact safe_stack hpre hrt1 (rtPre_callee_scratch (pre_rt hpre) hSr hrsp h).2.1
      · obtain ⟨h1, h2⟩ := hresIn h
        obtain ⟨hmn, -, hgot⟩ := frame_byte hpre hS (a := a) (by omega) (by omega)
        exact ⟨hmn.not_own hrt1, hgot⟩
  have hblk : ∀ p, InRegions (r.rb g ++ s.blocks r) p → st2.data.dmem.get? p = st.data.dmem.get? p :=
    fun p hp => by
      have hnp := blk_safe (S := S) hpre (L := r.rb g ++ s.blocks r)
        (fun x hx => hnb x (by simpa only [List.nil_append] using hx)) hp
      refine (hso p fun h => ?_).trans (hs1 p fun h => hnp.1 (hF h).1)
      rcases h with h | h
      · exact hnp.2 (rtPre_callee_scratch (pre_rt hpre) hSr hrsp h).2.1
      · obtain ⟨h1, h2⟩ := hresIn h
        exact hnp.1 (frame_byte hpre hS (a := p) (by omega) (by omega)).1
  have hg22 : g' 22 = g 22 := hg st2.data 22 (by omega)
  have hB17 : g' 17 = rspOf m0 - BitVec.ofNat 64 2064 := (hg st2.data 17 (by omega)).trans (base0 hA hA0).1
  have hB46 : g' 46 = (Kraken.label! constLabel).toBitVec := (hg st2.data 46 (by omega)).trans h46
  -- the facts at `B`
  have hP : GFacts rt σ0 m0 (n0 + n) r [] g' st2.data := by
    refine ⟨?_, fun x hx => nomatch hx⟩
    unfold Stage
    have hhk : HoleKept st1.data st2.data := holeKept_of_entry_rt hso hk0 fun a h => by
      rcases h with h | h
      · exact rtPre_stack_ok (pre_rt hpre) (rtPre_callee_scratch (pre_rt hpre) hSr hrsp h).2.1
      · obtain ⟨h1, h2⟩ := hresIn h
        exact ⟨(frame_byte hpre hS (a := a) (by omega) (by omega)).1.1,
          (frame_byte hpre hS (a := a) (by omega) (by omega)).1.not_own0⟩
    refine ⟨hdf2.trans (hm.df.trans hdf), ⟨?_, fun i hi => ?_⟩, σ, s, RtOk.write hrt1 hso hsv.2 hhk fun a h => hW h,
      ?_, fun x hx => ?_, ?_⟩
    · unfold ResultBuf at hrb ⊢
      rw [hg22]
      exact hrb
    · rcases Nat.lt_or_ge i n0 with hi0 | hi0
      · have hgi : g' (31 + i) = g (31 + i) := hg st2.data (31 + i) (by omega)
        rw [hgi]
        exact hcol i hi0
      · obtain ⟨j, rfl⟩ : ∃ j, i = n0 + j := ⟨i - n0, by omega⟩
        have hj : j < n := by omega
        have hgj : g' (31 + n0 + j) = _ := hres st2.data j hj
        rw [show 31 + (n0 + j) = 31 + n0 + j by omega, hgj, hbase]
        have hu := hnats j (by simp [cols, hn, hj])
        rw [hrdi, off, addr_add] at hu
        rw [word_of_usizeAt hu, ← hcg j hj, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [cols, hn, hj])]
        rfl
    · simp only [List.nil_append, GRecs.rb_eq (r := r) hg22]
      simpa only [List.nil_append] using hperm
    · simp only [List.nil_append, GRecs.rb_eq (r := r) hg22] at hx
      exact (hnb x (by simpa only [List.nil_append] using hx)).kept (hk1.trans hsv.2)
    · refine hat.move (fun p hp => hblk p (by
        obtain ⟨x, hx, hxp⟩ := hp
        exact ⟨x, List.mem_append_right _ hx, hxp⟩)) fun q hq => ?_
      have hq2 := hrec2 q hq
      have h1 : Same st.data.dmem st1.data.dmem (off (fr0 m0) q.1) (off (fr0 m0) q.1) q.2 :=
        untouched_same hm hb0 hq2 (List.all_eq_true.mp hun q hq)
      refine fun i hi => (hso _ fun h => ?_).trans (h1 i hi)
      rw [off, addr_add] at h
      have hb : (rspOf m0 - BitVec.ofNat 64 2064 + BitVec.ofNat 64 (q.1 + i)).toNat =
          (rspOf m0).toNat - 2064 + (q.1 + i) := frame_off hpre hS (by omega)
      rcases h with h | h
      · exact (callee_out hpre hSr hrsp h).2 (frame_mine hpre hS (by omega)) rfl
      · obtain ⟨h1', h2'⟩ := hresIn h
        rcases hrec q hq with h' | h' <;> omega
  -- the callee's footprint
  have hap : ∀ (r' : Nat) (b : BitVec 64) (n' : Nat), E0.regions[r']? = some (b, n') →
      ∀ i < n', ¬scratch st1.data Sr (b + BitVec.ofNat 64 i) := fun r' b n' hr i hi h => by
    have hr' : (A.regions g)[r']? = some (b, n') := hr
    by_cases hrb' : r' ∈ A.born
    · rw [hAb, List.mem_singleton] at hrb'
      subst hrb'
      rw [Cut.regions_get, ← List.take_append_drop 10 A.rs, hAr,
        show (rsGb r.buf ++ A.rs.drop 10)[6]? = some (22, rbSize r.buf) from rfl, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      cases hbf : r.buf
      · rw [hbf] at hi
        exact absurd hi (Nat.not_lt_zero _)
      have hN := hnb (g 22, 624) (by simp [hbf])
      rw [hbf] at hi
      exact NewBlk.not_stack hpre hN hi (rtPre_callee_scratch (pre_rt hpre) hSr hrsp h).2.1
    · exact hA.outer r' b n' hr' hrb' i hi (callee_out hpre hSr hrsp h).1
  have hcl : ∀ a, InRange (reg st1.data .rdi) (8 * ns.length) a → InLim E0 [(0, o, o + 8 * n)] a :=
    fun a h => by
      obtain ⟨h1, h2⟩ := hresIn h
      exact ⟨_, List.mem_singleton_self _, fr0 m0, 2072, hb0, by simp only; omega, by simp only; omega⟩
  exact ⟨⟨hso.mono fun a h => h.elim (fun h => .inr (.inl h)) fun h => .inl (hcl a h),
      fun a h => .inl (callee_out hpre hSr hrsp h).1, hap, Kept.toRel hsv.2, hsv.1⟩,
    (fun c hc => by cases hc), fresh2_none (by rw [hBr, hpl]),
    (by rw [hBal]; exact fun q hq => by cases hq),
    (by rw [hBb]; exact alignedG_ok hpre hS hB0 (by rw [hBr]; exact hAr) hB17 hB46),
    fun a h => h.elim (fun h => .inl (covered_all (gC_gok _ _ _ _ _) hcv h)) (fun h => .inr (.inl h)), hP⟩

/-- The ghosts outside `cols`' results are the cut's. -/
theorem gC_cols_other {A : Cut2} {g : Nat → BitVec 64} {d d2 : MachineData} {o n j0 j : Nat}
    (h : j < j0 ∨ j0 + n ≤ j) : gC [] [] (colsResAt o n j0) (A.envAt k g d) d2 j = g j := by
  have hnone : (colsResAt o n j0).find? (fun q => q.2.2 == j) = none :=
    List.find?_eq_none.mpr fun q hq => by
      simp only [colsResAt, List.mem_map, List.mem_range] at hq
      obtain ⟨i, hi, rfl⟩ := hq
      simp only [beq_iff_eq]
      omega
  simp only [gC, List.find?_nil, hnone]
  rfl

omit [Host] in
theorem colsLabel_9 : colsLabel 9 =
    "_RINvMsm_NtCskADBYZwJmSU_4core5arrayARej9_7try_mapINtNtNtB8_3ops9try_trait17NeverShortCircuitjENCINvMBO_BL_10wrap_mut_1By_NCINvNtCs2L9M1WNSt1a_8verifier6layout4colsKBA_E0E0EB22_" := by
  simp [colsLabel]

omit [Host] in
theorem colsLabel_5 : colsLabel 5 =
    "_RINvMsm_NtCskADBYZwJmSU_4core5arrayARej5_7try_mapINtNtNtB8_3ops9try_trait17NeverShortCircuitjENCINvMBO_BL_10wrap_mut_1By_NCINvNtCs2L9M1WNSt1a_8verifier6layout4colsKBA_E0E0EB22_" := by
  simp [colsLabel]

omit [Host] in
theorem colsLabel_3 : colsLabel 3 =
    "_RINvMsm_NtCskADBYZwJmSU_4core5arrayARej3_7try_mapINtNtNtB8_3ops9try_trait17NeverShortCircuitjENCINvMBO_BL_10wrap_mut_1By_NCINvNtCs2L9M1WNSt1a_8verifier6layout4colsKBA_E0E0EB22_" := by
  simp [colsLabel]

/-- **The first `cols`**, from `gN` to `gC9`: `pc`, `fp`, `o_c`, `o_d`, `o_f`, `v_cond`, `v_pc`, `v_fp`, `b`. -/
theorem gN_step (hp : Placed code k) (hcols : ColsSpec 9 Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gN (GFacts rt σ0 m0 0 { named := true } []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gC9 (GFacts rt σ0 m0 9 { named := true } []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGN ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact cols_call (n0 := 0) (ns := ["pc", "fp", "o_c", "o_d", "o_f", "v_cond", "v_pc", "v_fp", "b"]) (nl := names9)
    hcols hSr hpre (by decide) (by decide) (by decide) rfl rfl rfl rfl hA hm (by rw [colsLabel_9]; exact hpc)
    (jumpTab hpre) (by decide) (by decide) (by decide) (by decide) rfl (by decide) gN_call
    (by decide) gN_regs rfl (by decide +kernel) (by decide) (by decide) (by decide) gN_writes (by decide)
    (by decide) (fun d2 j h => gC_cols_other h) (fun d2 i hi => by interval_cases i <;> rfl)

/-- **The second `cols`**, from `gC9` to `gC5`: `cnt_c`, `cnt_d`, `cnt_f`, `cnt_bc`, `w`. -/
theorem gC9_step (hp : Placed code k) (hcols : ColsSpec 5 Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gC9 (GFacts rt σ0 m0 9 { named := true } []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gC5 (GFacts rt σ0 m0 14 { named := true } []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGC9 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact cols_call (n0 := 9) (ns := ["cnt_c", "cnt_d", "cnt_f", "cnt_bc", "w"]) (nl := names5)
    hcols hSr hpre (by decide) (by decide) (by decide) rfl rfl rfl rfl hA hm (by rw [colsLabel_5]; exact hpc)
    (jumpTab hpre) (by decide) (by decide) (by decide) (by decide) rfl (by decide) gC9_call
    (by decide) gC9_regs rfl (by decide +kernel) (by decide) (by decide) (by decide) gC9_writes (by decide)
    (by decide) (fun d2 j h => gC_cols_other h) (fun d2 i hi => by interval_cases i <;> rfl)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
