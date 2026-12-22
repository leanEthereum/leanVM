module

public import ProverAsm.Commit.X64.RunLayers.Lone.Entry

/-!
# The lone-layer closure: the call to `twiddle`

From `c11` the closure calls `twiddle(self, layer, sub · num_blocks + b)` with the frame below RSP;
`twiddle`'s contract (`TwiddleSpecT`, 24 bytes of stack) returns the block's twiddle in RAX
(ghost `29` at `c22`). Its preconditions: the stack, `twiddle`'s tables and the table of
`standard(N)` hold as at the entry, being off the stack and apart from the block (`agree_of`); RSP
is the frame's base, at most 375 bytes below the entry RSP, so `twiddle`'s 24 bytes are the
closure's outer memory.
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open ProverX64V3Clmul.Ntt.RunLayersClosure4

set_option Elab.async false

@[expose] public section

sym_walk w11 := run code (jumpTable code) cuts c11.i c11.S

section
variable [Host] {k S : Nat} {a : LoneArgs} {m0 : MachineData}

/-! ## The entry's memory at a call below the frame -/

omit [Host] in
/-- Bytes off the stack and apart from the block are as at the entry. -/
theorem agree_of (hS0 : S ≤ (rspOf m0).toNat) (hblk : a.blk.toNat + 8 * a.be ≤ 2 ^ 64)
    {d : MachineData} (hb : LoneBase S a m0 d) {x : BitVec 64} {n : Nat} (ho : OffStackL m0 S x n)
    (hap : Apart x n a.blk (8 * a.be)) : Agree m0.dmem d.dmem x n := by
  rw [offStack_iff hS0] at ho
  intro i hi
  refine hb.2 _ fun hr => hr.elim (fun hr => not_inRange_of hblk ?_ hr) fun hr => ?_
  · unfold Apart at hap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [scratch_iff hS0, toNat_add_ofNat _ _ (by omega)] at hr; omega

omit [Host] in
/-- Off the entry's stack is off the stack of a call from the frame's base. -/
theorem offStack_call (hS0 : S ≤ (rspOf m0).toNat) (hS : 400 ≤ S) {d : MachineData}
    (hd : rspOf d = fBase m0) {x : BitVec 64} {n : Nat} (ho : OffStackL m0 S x n) :
    OffStackL d 24 x n := by
  have hg := frame_geom (m0 := m0) (by omega)
  rw [offStack_iff hS0] at ho
  rw [offStack_iff (by rw [hd]; omega), hd]
  omega

/-- The stack of a call from the frame's base: `n` bytes below it, within the entry's `S`. -/
theorem stackOk_call (h : LonePre S a m0) (hS : 400 ≤ S) {d : MachineData}
    (hd : rspOf d = fBase m0) (hk : Kept m0.dmem d.dmem) {n : Nat} (hn : n + 376 ≤ S) : StackOk d n := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom (m0 := m0) (by omega)
  refine ⟨by rw [hd]; omega, by rw [hd]; omega, fun i hi => hk _ ?_⟩
  rw [hd]
  have := stack_mapped h (b := fBase m0 - BitVec.ofNat 64 n) (n := n + 8)
    (by rw [rsp_sub (by omega)]; omega) (by rw [rsp_sub (by omega)]; omega)
  exact this i hi

/-- The scratch stack of a call from the frame's base is outer memory. -/
theorem scratch_out (h : LonePre S a m0) (hS : 400 ≤ S) {d : MachineData}
    (hd : rspOf d = fBase m0) {n : Nat} (hn : n + 376 ≤ S) {x : BitVec 64} (hx : scratch d n x) :
    Out S m0 x := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom (m0 := m0) (by omega)
  rw [scratch_iff (by rw [hd]; omega), hd] at hx
  rw [out_iff hS0 hS]
  omega

/-- A table of `LonePre`'s at a call from the frame's base. -/
theorem table_call (h : LonePre S a m0) (hS : 400 ≤ S) {d : MachineData}
    (hd : rspOf d = fBase m0) (hk : Kept m0.dmem d.dmem) (hb : LoneBase S a m0 d)
    {t : Label × List UInt8} (ht : t ∈ twiddleTablesL ++ [(".LCPI637_0", layersShuffleBytes)]) :
    TableAtL d 24 t := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, htab, -⟩ := pre_parts h
  have htap : TablesApart a.blk (8 * a.be) (twiddleTablesL ++ [(".LCPI637_0", layersShuffleBytes)]) :=
    h.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hby, hm, ho, hal⟩ := htab t ht
  exact ⟨BytesAt.agree hby (agree_of hS0 (blk_nw h) hb ho (htap t ht)), fun i hi => hk _ (hm i hi),
    offStack_call hS0 hS hd ho, hal⟩

/-! ## The call -/

/-- At `c22`: `twiddle`'s result, the block's twiddle, in ghost `29`. -/
def P22 (S : Nat) (a : LoneArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P11 S a m0 g d ∧ g 29 = a.tw.lane.toBitVec

omit [Host] in
theorem e11 : callOk2 [] [(.rax, 29)] [] c11 c22 13 w11.S0 [(4, 0, 8)] [] [] = true := by
  heavy_decide

omit [Host] in
theorem c11c : (c11.dirty ++ [(4, 0, 8)] ++ []).all (covered [] (exOf [(.rax, 29)] []) c11 c22) =
    true := by decide

omit [Host] in
/-- The leaf's registers at the call. -/
theorem w11_regs : w11.S0.reg .rsp = some (.ptr 4 0) ∧ w11.S0.reg .rdi = some (.load 1 0 8) ∧
    w11.S0.reg .rsi = some (.load 5 0 8) ∧
    w11.S0.reg .rdx = some (.bin .add .W64 (.var 4) (.bin .mul .W64 (.load 12 0 8) (.load 11 0 8))) :=
  ⟨rfl, rfl, rfl, rfl⟩

omit [Host] in
/-- `b + nb · sub` in a word, its value. -/
theorem blockIdx (b nb sub : Nat) (h : sub * nb + b < 2 ^ 64) (hb : b < 2 ^ 64) (hnb : nb < 2 ^ 64)
    (hsub : sub < 2 ^ 64) :
    (BitVec.ofNat 64 b + BitVec.ofNat 64 nb * BitVec.ofNat 64 sub).toNat = sub * nb + b := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hnb, Nat.mod_eq_of_lt hsub, Nat.mul_comm nb sub,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- A captured word read at a cut with the regions `R13`. -/
theorem load13 (h : LonePre S a m0) {B : Cut} {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} (hR : B.regions g = R13 a m0) (hb : LoneBase S a m0 d) {r o : Nat}
    {x : BitVec 64 × Nat} (hx : x ∈ offs a) (hr : (R13 a m0)[r]? = some x) (ho : o + 8 ≤ x.2)
    {v : BitVec 64} (hv : (x.1 + BitVec.ofNat 64 o, v) ∈ a.cells) :
    (Sym.load r o 8).eval (B.env g d ret) = v := by
  show (B.env g d ret).load r o 8 = v
  rw [load_eq, base_of hR, hr]
  exact ofNat_word (cell_word h hb hx ho hv)

/-- The regions `R13`: off the stack, the pushes' frame or the frame. -/
theorem R13_cases {r : Nat} {x : BitVec 64 × Nat} (h : (R13 a m0)[r]? = some x) :
    x ∈ offs a ∨ x = (rspOf m0 - BitVec.ofNat 64 48, 56) ∨ x = (fBase m0, 296) := by
  simp only [R13, R10, List.cons_append, List.nil_append] at h
  match r, h with
  | 0, h => cases h; exact .inr (.inl rfl)
  | 4, h => cases h; exact .inr (.inr rfl)
  | 1, h | 2, h | 3, h | 5, h | 6, h | 7, h | 8, h | 9, h | 10, h | 11, h | 12, h =>
    cases h; exact .inl (by simp [offs])

/-- No byte of `R13`'s regions is below the frame's base on the stack. -/
theorem R13_above (h : LonePre S a m0) (hS : 400 ≤ S) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (R13 a m0)[r]? = some (b, n)) {i : Nat} (hi : i < n) {x : BitVec 64}
    (hx : x = b + BitVec.ofNat 64 i) (hlo : (rspOf m0).toNat - S ≤ x.toNat)
    (hhi : x.toNat < (fBase m0).toNat) : False := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom (m0 := m0) (by omega)
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  subst hx
  rcases R13_cases hr with hx | hx | hx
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
theorem scratch_call (h : LonePre S a m0) (hS : 400 ≤ S) {d : MachineData}
    (hd : rspOf d = fBase m0) {n : Nat} (hn : n + 376 ≤ S) {x : BitVec 64} (hx : scratch d n x) :
    scratch m0 S x := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hg := frame_geom (m0 := m0) (by omega)
  rw [scratch_iff (by rw [hd]; omega), hd] at hx
  rw [scratch_iff hS0]
  omega

omit [Host] in
/-- The ghosts after a call whose result is RAX in ghost `j`: the others as they were. -/
theorem gC_ne [Kraken.Labels] {env : Env} {d : MachineData} {j i : Nat} (hij : i ≠ j) :
    gC [] [(.rax, j)] [] env d i = env.vars i := by
  have : [(Reg64.rax, j)].find? (fun q => q.2 == i) = none := by
    simp only [List.find?_cons, List.find?_nil]
    rw [show (j == i) = false from by simpa using Ne.symm hij]
  unfold gC
  rw [this]
  rfl

omit [Host] in
theorem gC_res [Kraken.Labels] {env : Env} {d : MachineData} {j : Nat} :
    gC [] [(.rax, j)] [] env d j = d.regs.get64 .rax := by
  unfold gC
  simp

set_option maxHeartbeats 1000000 in
/-- **The call to `twiddle`**, from `c11` to `c22`. -/
theorem c11_step (hp : Placed code k) (htw : TwiddleSpecT) (h : LonePre S a m0) (hS : 400 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) NoH c11 (P11 S a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out S m0) NoH c22 (P22 S a m0) g st)
      st := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, hrdi, hrsi, -, -, -, -, -⟩ := pre_parts h
  obtain ⟨hb0, hG⟩ := hA.p
  obtain ⟨hN, hlN, hblk, hwsub, hwnb, -, -, -, -⟩ := pre_nums h
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hA.fixed.base_eq
  have h5 : g 5 = a.env := (hA.fixed.regs .rdi).trans hrdi
  have hR := rs13_R (B := c11.toCut) rfl h17 h5 hG
  have hg := frame_geom (m0 := m0) (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w11 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let E := c11.envAt k g st.data
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hb1 := base_step (lim := [(4, 0, 8)]) hb0 rfl rfl hA.wf hm (by heavy_decide)
    fun x hx => .inr (scr_of_inLim h hS (by rw [show E.regions = _ from hR]; rfl)
      (.inl (by rw [show E.regions = _ from hR]; rfl)) (by decide) hx)
  obtain ⟨rrsp, rrdi, rrsi, rrdx⟩ := w11_regs
  have hrsp : rspOf st1.data = fBase m0 := by
    rw [rspOf, hm.regs _ _ rrsp]
    show E.base 4 + BitVec.ofInt 64 0 = _
    have : E.base 4 = fBase m0 := (base_of hR 4).trans rfl
    rw [this, show (0 : Int) = ((0 : Nat) : Int) from rfl, BitVec.ofInt_natCast, BitVec.add_zero]
  have ld : ∀ {r o : Nat} {x : BitVec 64 × Nat}, x ∈ offs a → (R13 a m0)[r]? = some x → o + 8 ≤ x.2 →
      ∀ {v : BitVec 64}, (x.1 + BitVec.ofNat 64 o, v) ∈ a.cells → (Sym.load r o 8).eval E = v :=
    fun hx hr ho _ hv => load13 h hR hb0 hx hr ho hv
  have hsrc0 : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x => by simp
  have vrdi : NativeRustcX64.reg st1.data .rdi = a.self := by
    rw [NativeRustcX64.reg, hm.regs _ _ rrdi]
    exact ld (x := (a.env, 72)) (by simp [offs]) rfl (by omega)
      (by rw [hsrc0]; simp [LoneArgs.cells])
  have vlayer : (Sym.load 5 0 8).eval E = BitVec.ofNat 64 a.layer :=
    ld (x := (a.pLayer, 8)) (by simp [offs]) rfl (by omega) (by rw [hsrc0]; simp [LoneArgs.cells])
  have vsub : (Sym.load 11 0 8).eval E = BitVec.ofNat 64 a.sub :=
    ld (x := (a.pSub, 8)) (by simp [offs]) rfl (by omega) (by rw [hsrc0]; simp [LoneArgs.cells])
  have vnb : (Sym.load 12 0 8).eval E = BitVec.ofNat 64 a.nb :=
    ld (x := (a.pNb, 8)) (by simp [offs]) rfl (by omega) (by rw [hsrc0]; simp [LoneArgs.cells])
  have hlt : 2 ^ a.layer ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hwl : a.layer < 2 ^ 64 := by omega
  have hwb : a.b < 2 ^ 64 := by omega
  have vrsi : (NativeRustcX64.reg st1.data .rsi).toNat = a.layer := by
    rw [NativeRustcX64.reg, hm.regs _ _ rrsi, vlayer, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwl]
  have vrdx : (NativeRustcX64.reg st1.data .rdx).toNat = a.sub * a.nb + a.b := by
    rw [NativeRustcX64.reg, hm.regs _ _ rrdx]
    have h4 : g 4 = BitVec.ofNat 64 a.b := by
      rw [show (4 : Nat) = Reg64.rsi.idx from rfl, hA.fixed.regs]
      exact BitVec.eq_of_toNat_eq (by rw [← hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (NativeRustcX64.reg m0 .rsi).isLt])
    show (BinOp.apply .add .W64 (g 4) (BinOp.apply .mul .W64 ((Sym.load 12 0 8).eval E)
      ((Sym.load 11 0 8).eval E))).toNat = _
    rw [vnb, vsub, h4]
    simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
    exact blockIdx _ _ _ (by omega) hwb hwnb hwsub
  obtain ⟨ev, tb, hntt, hnreg⟩ : ∃ ev tb, NttAt m0.dmem a.self ev tb a.N ∧
      (∀ r ∈ nttRegionsL a.self ev tb a.N, OffStackL m0 S r.1 r.2 ∧ Apart r.1 r.2 a.blk (8 * a.be)) :=
    h.2.2.2.2.2.2.2.1
  have hPc : TwiddlePreT a.N a.layer (a.sub * a.nb + a.b) st1.data :=
    ⟨stackOk_call h hS hrsp hk1 (by omega),
      fun t ht => table_call h hS hrsp hk1 hb1 (List.mem_append_left _ ht),
      ⟨ev, tb, (by rw [vrdi]; exact hntt.agree fun r hr => agree_of hS0 (blk_nw h) hb1 (hnreg r hr).1 (hnreg r hr).2),
        fun r hr => by rw [vrdi] at hr; exact offStack_call hS0 hS hrsp (hnreg r hr).1⟩,
      hN, vrsi, hlN, vrdx, hblk⟩
  refine Eventually.mono (hA.call (B := c22) hm hpc (htw a.N a.layer (a.sub * a.nb + a.b)) hPc rfl
    (σ := []) (res := [(.rax, 29)]) (resM := []) (p := 13) (lim := [(4, 0, 8)]) (clim := [])
    (cp := []) (Rc := scratch st1.data 24) e11 fun st2 hq => ?_) fun s hs => ⟨_, hs⟩
  obtain ⟨hrax, hso, hsv, hdf⟩ := hq
  let g2 := gC [] [(.rax, 29)] [] E st2.data
  have hg2 : ∀ i, i ≠ 29 → g2 i = g i := fun i hi => gC_ne hi
  have hG2 : G11 a m0 g2 := by
    obtain ⟨⟨g18, g19, g20, g21, g22, g25, g26, g27, g28⟩, g23, g24⟩ := hG
    exact ⟨⟨(hg2 18 (by decide)).trans g18, (hg2 19 (by decide)).trans g19,
      (hg2 20 (by decide)).trans g20, (hg2 21 (by decide)).trans g21, (hg2 22 (by decide)).trans g22,
      (hg2 25 (by decide)).trans g25, (hg2 26 (by decide)).trans g26, (hg2 27 (by decide)).trans g27,
      (hg2 28 (by decide)).trans g28⟩, (hg2 23 (by decide)).trans g23, (hg2 24 (by decide)).trans g24⟩
  have hR2 := rs13_R (B := c22.toCut) rfl ((hg2 17 (by decide)).trans h17)
    ((hg2 5 (by decide)).trans h5) hG2
  have hb2 : LoneBase S a m0 st2.data :=
    ⟨hdf.trans hb1.1, (hb1.2.trans hso).mono fun x hx => hx.elim id fun hx =>
      .inr (scratch_call h hS hrsp (by omega) hx)⟩
  refine ⟨⟨hso.mono fun x hx => .inr (.inl hx), fun x hx => .inl (scratch_out h hS hrsp (by omega) hx),
    fun r b n hr i hi hx => ?_, hsv.2, hsv.1⟩, (fun c hc => by cases hc), (fresh2_none (by decide)),
    ?_, (bnds_ok h hS (base_of hR2 4) (base_of hR2 3)),
    (fun x hx => hx.elim (fun hx => .inl (covered_all (gC_gok _ _ _ _ _) c11c hx)) fun hx => hx.elim),
    ⟨hb2, hG2⟩, gC_res.trans hrax⟩
  · have hr' : (R13 a m0)[r]? = some (b, n) := by rw [← hR]; exact hr
    have hg := frame_geom (m0 := m0) (by omega)
    rw [scratch_iff (by rw [hrsp]; omega), hrsp] at hx
    exact R13_above h hS hr' hi rfl (by omega) hx.2
  · intro q hq
    simp only [c22, cellAl, cellAl11, List.mem_cons, List.not_mem_nil, or_false,
      List.cons_append, List.nil_append] at hq
    have hwe : ∀ (o : Nat) (v : BitVec 64), (a.env + BitVec.ofNat 64 o, v) ∈ a.cells → o + 8 ≤ 72 →
        wordOf st2.data.dmem (a.env + BitVec.ofNat 64 o) 8 = v.toNat := fun o v hv ho =>
      cell_word h hb2 (x := (a.env, 72)) (by simp [offs]) ho hv
    have hwg : ∀ (o : Nat) (v : BitVec 64), (a.pGlobal + BitVec.ofNat 64 o, v) ∈ a.cells →
        o + 8 ≤ 16 → wordOf st2.data.dmem (a.pGlobal + BitVec.ofNat 64 o) 8 = v.toNat :=
      fun o v hv ho => cell_word h hb2 (x := (a.pGlobal, 16)) (by simp [offs]) ho hv
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    iterate 6 exact alias_load hR2 rfl rfl (hwe _ _ (by simp [LoneArgs.cells]) (by omega))
    iterate 2 exact alias_load hR2 rfl rfl (hwg _ _ (by simp [LoneArgs.cells]) (by omega))


end

end

end ProverAsm.Commit.X64.RunLayers.Lone
