module

public import ProverAsm.Commit.X64.RunLayers.Oct.Entry

/-!
# The radix-8 closure: the calls to `twiddle`

From `c11`, `c66` and `c71` the closure calls `twiddle(self, layer, gb)`,
`twiddle(self, layer + 1, 2 gb)` and `twiddle(self, layer + 2, 4 gb)`, `gb = sub · num_blocks + b`,
with the frame below RSP; `twiddle`'s contract (`TwiddleSpecT`, 24 bytes of stack) returns the
twiddle in RAX (ghosts `30`, `31`, `32` at `c66`, `c71`, `c78`); `tw_call` is the call from any of
them. Its preconditions: the stack, `twiddle`'s tables and the table of
`standard(N)` hold as at the entry, being off the stack and apart from the block (`agree_of`); RSP
is the frame's base, at most 1463 bytes below the entry RSP, so `twiddle`'s 24 bytes are the
closure's outer memory.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open ProverX64V3Clmul.Ntt.RunLayersClosure2
open ProverAsm.Commit.X64.RunLayers.Lone (rsp_sub scratch_iff offStack_iff not_inRange_of base_of load_eq
  ofNat_word Agree)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-! ## The entry's memory at a call below the frame -/

omit [Host] in
/-- Bytes off the stack and apart from the block are as at the entry. -/
theorem agree_of (hS0 : S ≤ (rspOf m0).toNat) (hblk : a.blk.toNat + 8 * a.be ≤ 2 ^ 64)
    {d : MachineData} (hb : OctBase S a m0 d) {x : BitVec 64} {n : Nat} (ho : OffStackL m0 S x n)
    (hap : Apart x n a.blk (8 * a.be)) : Agree m0.dmem d.dmem x n := by
  rw [offStack_iff hS0] at ho
  intro i hi
  refine hb.2 _ fun hr => hr.elim (fun hr => not_inRange_of hblk ?_ hr) fun hr => ?_
  · unfold Apart at hap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [scratch_iff hS0, toNat_add_ofNat _ _ (by omega)] at hr; omega

omit [Host] in
/-- Off the entry's stack is off the stack of a call from the frame's base. -/
theorem offStack_call (hS0 : S ≤ (rspOf m0).toNat) (hS : 1600 ≤ S) {d : MachineData}
    (hd : rspOf d = fBase m0) {x : BitVec 64} {n : Nat} (ho : OffStackL m0 S x n) :
    OffStackL d 24 x n := by
  have hg := frame_geom (m0 := m0) (by omega)
  rw [offStack_iff hS0] at ho
  rw [offStack_iff (by rw [hd]; omega), hd]
  omega

/-- The stack of a call from the frame's base: `n` bytes below it, within the entry's `S`. -/
theorem stackOk_call (h : OctPre S a m0) (hS : 1600 ≤ S) {d : MachineData}
    (hd : rspOf d = fBase m0) (hk : Kept m0.dmem d.dmem) {n : Nat} (hn : n + 1464 ≤ S) : StackOk d n := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom (m0 := m0) (by omega)
  refine ⟨by rw [hd]; omega, by rw [hd]; omega, fun i hi => hk _ ?_⟩
  rw [hd]
  have := stack_mapped h (b := fBase m0 - BitVec.ofNat 64 n) (n := n + 8)
    (by rw [rsp_sub (by omega)]; omega) (by rw [rsp_sub (by omega)]; omega)
  exact this i hi

/-- The scratch stack of a call from the frame's base is outer memory. -/
theorem scratch_out (h : OctPre S a m0) (hS : 1600 ≤ S) {d : MachineData}
    (hd : rspOf d = fBase m0) {n : Nat} (hn : n + 1464 ≤ S) {x : BitVec 64} (hx : scratch d n x) :
    Out S m0 x := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom (m0 := m0) (by omega)
  rw [scratch_iff (by rw [hd]; omega), hd] at hx
  rw [out_iff hS0 hS]
  omega

/-- A table of `OctPre`'s at a call from the frame's base. -/
theorem table_call (h : OctPre S a m0) (hS : 1600 ≤ S) {d : MachineData}
    (hd : rspOf d = fBase m0) (hk : Kept m0.dmem d.dmem) (hb : OctBase S a m0 d)
    {t : Label × List UInt8} (ht : t ∈ twiddleTablesL ++ [(".LCPI635_0", layersShuffleBytes)]) :
    TableAtL d 24 t := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, htab, -⟩ := pre_parts h
  have htap : TablesApart a.blk (8 * a.be) (twiddleTablesL ++ [(".LCPI635_0", layersShuffleBytes)]) :=
    h.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hby, hm, ho, hal⟩ := htab t ht
  exact ⟨BytesAt.agree hby (agree_of hS0 (blk_nw h) hb ho (htap t ht)), fun i hi => hk _ (hm i hi),
    offStack_call hS0 hS hd ho, hal⟩

omit [Host] in
/-- `b + nb · sub` in a word, its value. -/
theorem blockIdx (b nb sub : Nat) (h : sub * nb + b < 2 ^ 64) (hb : b < 2 ^ 64) (hnb : nb < 2 ^ 64)
    (hsub : sub < 2 ^ 64) :
    (BitVec.ofNat 64 b + BitVec.ofNat 64 nb * BitVec.ofNat 64 sub).toNat = sub * nb + b := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hnb, Nat.mod_eq_of_lt hsub, Nat.mul_comm nb sub,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- A captured word read at a cut with the regions `R14`. -/
theorem load14 (h : OctPre S a m0) {B : Cut} {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} (hR : B.regions g = R14 a m0) (hb : OctBase S a m0 d) {r o : Nat}
    {x : BitVec 64 × Nat} (hx : x ∈ offs a) (hr : (R14 a m0)[r]? = some x) (ho : o + 8 ≤ x.2)
    {v : BitVec 64} (hv : (x.1 + BitVec.ofNat 64 o, v) ∈ a.cells) :
    (Sym.load r o 8).eval (B.env g d ret) = v := by
  show (B.env g d ret).load r o 8 = v
  rw [load_eq, base_of hR, hr]
  exact ofNat_word (cell_word h hb hx ho hv)

/-- The regions `R14`: off the stack, the pushes' frame or the frame. -/
theorem R14_cases {r : Nat} {x : BitVec 64 × Nat} (h : (R14 a m0)[r]? = some x) :
    x ∈ offs a ∨ x = (rspOf m0 - BitVec.ofNat 64 48, 56) ∨ x = (fBase m0, 1384) := by
  simp only [R14, R10, List.cons_append, List.nil_append] at h
  match r, h with
  | 0, h => cases h; exact .inr (.inl rfl)
  | 4, h => cases h; exact .inr (.inr rfl)
  | 1, h | 2, h | 3, h | 5, h | 6, h | 7, h | 8, h | 9, h | 10, h | 11, h | 12, h | 13, h =>
    cases h; exact .inl (by simp [offs])

/-- No byte of `R14`'s regions is below the frame's base on the stack. -/
theorem R14_above (h : OctPre S a m0) (hS : 1600 ≤ S) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (R14 a m0)[r]? = some (b, n)) {i : Nat} (hi : i < n) {x : BitVec 64}
    (hx : x = b + BitVec.ofNat 64 i) (hlo : (rspOf m0).toNat - S ≤ x.toNat)
    (hhi : x.toNat < (fBase m0).toNat) : False := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom (m0 := m0) (by omega)
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  subst hx
  rcases R14_cases hr with hx | hx | hx
  · obtain ⟨hnw, -, hs, -⟩ := offs_ok h _ hx
    dsimp only at hnw hs
    rw [toNat_add_ofNat _ _ (by omega)] at hlo hhi
    omega
  · cases hx
    rw [toNat_add_ofNat _ _ (by rw [h48]; omega), h48] at hhi
    omega
  · cases hx
    rw [toNat_add_ofNat _ _ (by omega)] at hhi
    omega

/-- The scratch stack of a call from the frame's base is the entry's. -/
theorem scratch_call (h : OctPre S a m0) (hS : 1600 ≤ S) {d : MachineData}
    (hd : rspOf d = fBase m0) {n : Nat} (hn : n + 1464 ≤ S) {x : BitVec 64} (hx : scratch d n x) :
    scratch m0 S x := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom (m0 := m0) (by omega)
  rw [scratch_iff (by rw [hd]; omega), hd] at hx
  rw [scratch_iff hS0]
  omega

omit [Host] in
/-- The ghosts after a call whose result is RAX in ghost `j`: the others as they were. -/
theorem gC_ne [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {d : MachineData} {j i : Nat}
    (hij : i ≠ j) : gC σ [(.rax, j)] [] env d i = gOf σ env i := by
  have : [(Reg64.rax, j)].find? (fun q => q.2 == i) = none := by
    simp only [List.find?_cons, List.find?_nil]
    rw [show (j == i) = false from by simpa using Ne.symm hij]
  unfold gC
  rw [this]
  rfl

omit [Host] in
theorem gC_res [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {d : MachineData} {j : Nat} :
    gC σ [(.rax, j)] [] env d j = d.regs.get64 .rax := by
  unfold gC
  simp


omit [Host] in
/-- The ghosts below `m`, kept by an edge that sets only ghosts from `m` on. -/
theorem gOf_below [Kraken.Labels] {E : Env} {m j : Nat} (hj : j < m) :
    ∀ {σ : List (Nat × Sym)}, (∀ q ∈ σ, m ≤ q.1) → gOf σ E j = E.vars j
  | [], _ => rfl
  | q :: σ, hσ => by
    have h1 := hσ q List.mem_cons_self
    have ih := gOf_below (E := E) hj (σ := σ) fun q' hq' => hσ q' (List.mem_cons_of_mem _ hq')
    unfold gOf sv at ih ⊢
    simp only [List.lookup, show (j == q.1) = false from beq_false_of_ne (by omega)]
    exact ih

/-- **A call to `twiddle`** from a cut `A` with `R14`'s regions to `B`, its result RAX in ghost `j`:
`twiddle(self, L, blk)`, `B`'s facts given. -/
theorem tw_call (htw : TwiddleSpecT) (h : OctPre S a m0) (hS : 1600 ≤ S)
    {A B : Cut2} {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k m0 48 (Out S m0) NoH A P g st) (hb0 : OctBase S a m0 st.data)
    (hG : G11 a m0 g) (hAR : A.rs = rs14) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call twiddleLabelL B.i))
    (hBR : B.rs = rs14) (hBal : B.aliases = twAl) (hBbd : B.bounds = bnds) {j : Nat} (hj : 30 ≤ j)
    {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 30 ≤ q.1)
    (hok : callOk2 σ [(.rax, j)] [] A B 14 Sy [(4, 0, 1384)] [] [] = true)
    (hcov : (A.dirty ++ [(4, 0, 1384)] ++ []).all (covered σ (exOf [(.rax, j)] []) A B) = true)
    (h40 : gOf σ (A.envAt k g st.data) 40 = a.self) (hj40 : j ≠ 40)
    (hrsp : Sy.reg .rsp = some (.ptr 4 0)) {L blk : Nat} (vrdi : NativeRustcX64.reg st1.data .rdi = a.self)
    (vrsi : (NativeRustcX64.reg st1.data .rsi).toNat = L)
    (vrdx : (NativeRustcX64.reg st1.data .rdx).toNat = blk) (hL : L < a.N) (hblk : blk < 2 ^ L)
    (hQ : ∀ (d2 : MachineData) (g2 : Nat → BitVec 64), OctBase S a m0 d2 → G11 a m0 g2 →
      (∀ i, i ≠ j → g2 i = gOf σ (A.envAt k g st.data) i) →
      g2 j = (twiddleOf a.N L blk).lane.toBitVec → Q g2 d2) :
    Eventually (step1 Host.exe) (fun s => ∃ g', At2 k m0 48 (Out S m0) NoH B Q g' s) st1 := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  obtain ⟨hN, -, -, -, -, -, -, -, -⟩ := pre_nums h
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hA.fixed.base_eq
  have h5 : g 5 = a.env := (hA.fixed.regs .rdi).trans hrdi
  have hR := rs14_R (B := A.toCut) hAR h17 h5 hG
  have hg := frame_geom (m0 := m0) (by omega)
  let E := A.envAt k g st.data
  have hw : writesWithin Sy [(4, 0, 1384)] = true := by
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hb1 := base_step (lim := [(4, 0, 1384)]) hb0 rfl rfl hA.wf hm hw
    fun x hx => .inr (scr_of_inLim h hS (by rw [show E.regions = _ from hR]; rfl)
      (.inl (by rw [show E.regions = _ from hR]; rfl)) (by decide) hx)
  have hrsp1 : rspOf st1.data = fBase m0 := by
    rw [rspOf, hm.regs _ _ hrsp]
    show E.base 4 + BitVec.ofInt 64 0 = _
    have : E.base 4 = fBase m0 := (base_of hR 4).trans rfl
    rw [this, show (0 : Int) = ((0 : Nat) : Int) from rfl, BitVec.ofInt_natCast, BitVec.add_zero]
  obtain ⟨ev, tb, hntt, hnreg⟩ : ∃ ev tb, NttAt m0.dmem a.self ev tb a.N ∧
      (∀ r ∈ nttRegionsL a.self ev tb a.N, OffStackL m0 S r.1 r.2 ∧ Apart r.1 r.2 a.blk (8 * a.be)) :=
    h.2.2.2.2.2.2.2.1
  have hPc : TwiddlePreT a.N L blk st1.data :=
    ⟨stackOk_call h hS hrsp1 hk1 (by unfold twiddleStackL; omega),
      fun t ht => table_call h hS hrsp1 hk1 hb1 (List.mem_append_left _ ht),
      ⟨ev, tb, (by rw [vrdi]; exact hntt.agree fun r hr => agree_of hS0 (blk_nw h) hb1 (hnreg r hr).1 (hnreg r hr).2),
        fun r hr => by rw [vrdi] at hr; exact offStack_call hS0 hS hrsp1 (hnreg r hr).1⟩,
      hN, vrsi, hL, vrdx, hblk⟩
  refine Eventually.mono (hA.call (B := B) hm hpc (htw a.N L blk) hPc rfl
    (σ := σ) (res := [(.rax, j)]) (resM := []) (p := 14) (lim := [(4, 0, 1384)]) (clim := [])
    (cp := []) (Rc := scratch st1.data 24) hok fun st2 hq => ?_) fun s hs => ⟨_, hs⟩
  obtain ⟨hrax, hso, hsv, hdf⟩ := hq
  let g2 := gC σ [(.rax, j)] [] E st2.data
  have hg2' : ∀ i, i ≠ j → g2 i = gOf σ E i := fun i hi => gC_ne hi
  have hg2 : ∀ i < 30, g2 i = g i := fun i hi =>
    (hg2' i (by omega)).trans (gOf_below hi fun q hq => hσ q hq)
  have hG2 : G11 a m0 g2 := by
    obtain ⟨⟨g18, g19, g20, g21, g22, g25, g26, g27, g28⟩, g23, g24, g29⟩ := hG
    exact ⟨⟨(hg2 18 (by omega)).trans g18, (hg2 19 (by omega)).trans g19,
      (hg2 20 (by omega)).trans g20, (hg2 21 (by omega)).trans g21, (hg2 22 (by omega)).trans g22,
      (hg2 25 (by omega)).trans g25, (hg2 26 (by omega)).trans g26, (hg2 27 (by omega)).trans g27,
      (hg2 28 (by omega)).trans g28⟩, (hg2 23 (by omega)).trans g23, (hg2 24 (by omega)).trans g24,
      (hg2 29 (by omega)).trans g29⟩
  have hR2 := rs14_R (B := B.toCut) hBR ((hg2 17 (by omega)).trans h17)
    ((hg2 5 (by omega)).trans h5) hG2
  have hb2 : OctBase S a m0 st2.data :=
    ⟨hdf.trans hb1.1, (hb1.2.trans hso).mono fun x hx => hx.elim id fun hx =>
      .inr (scratch_call h hS hrsp1 (by unfold twiddleStackL; omega) hx)⟩
  refine ⟨⟨hso.mono fun x hx => .inr (.inl hx), fun x hx => .inl (scratch_out h hS hrsp1 (by omega) hx),
    fun r b n hr i hi hx => ?_, hsv.2, hsv.1⟩, (fun c hc => by cases hc),
    (fresh2_none (by rw [hBR]; decide)), ?_, (by rw [hBbd]; exact bnds_ok h hS (base_of hR2 4) (base_of hR2 3)),
    (fun x hx => hx.elim (fun hx => .inl (covered_all (gC_gok _ _ _ _ _) hcov hx)) fun hx => hx.elim),
    hQ _ _ hb2 hG2 hg2' (gC_res.trans hrax)⟩
  · have hr' : (R14 a m0)[r]? = some (b, n) := by rw [← hR]; exact hr
    rw [scratch_iff (by rw [hrsp1]; omega), hrsp1] at hx
    exact R14_above h hS hr' hi rfl (by omega) hx.2
  · intro q hq
    rw [hBal] at hq
    simp only [twAl, cellAl, cellAl11, List.mem_cons, List.not_mem_nil, or_false,
      List.cons_append, List.nil_append] at hq
    have hwe : ∀ (o : Nat) (v : BitVec 64), (a.env + BitVec.ofNat 64 o, v) ∈ a.cells → o + 8 ≤ 72 →
        wordOf st2.data.dmem (a.env + BitVec.ofNat 64 o) 8 = v.toNat := fun o v hv ho =>
      cell_word h hb2 (x := (a.env, 72)) (by simp [offs]) ho hv
    have hwg : ∀ (o : Nat) (v : BitVec 64), (a.pGlobal + BitVec.ofNat 64 o, v) ∈ a.cells →
        o + 8 ≤ 16 → wordOf st2.data.dmem (a.pGlobal + BitVec.ofNat 64 o) 8 = v.toNat :=
      fun o v hv ho => cell_word h hb2 (x := (a.pGlobal, 16)) (by simp [offs]) ho hv
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    iterate 6 exact alias_load hR2 rfl rfl (hwe _ _ (by simp [OctArgs.cells]) (by omega))
    iterate 2 exact alias_load hR2 rfl rfl (hwg _ _ (by simp [OctArgs.cells]) (by omega))
    · exact alias_load hR2 rfl rfl (hwe 0 _ (by rw [BitVec.add_zero]; simp [OctArgs.cells]) (by omega))
    show g2 40 = (B.envAt k g2 st2.data).base 13 + BitVec.ofInt 64 0
    rw [show (B.envAt k g2 st2.data).base 13 = _ from base_of hR2 13, hg2' 40 (Ne.symm hj40), h40]
    simp [R14, R10]

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
