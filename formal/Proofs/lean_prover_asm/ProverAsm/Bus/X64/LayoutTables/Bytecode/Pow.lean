module

public import ProverAsm.Bus.X64.LayoutTables.Bytecode.Facts
public import ProverAsm.Bus.X64.LayoutTables.Bytecode.W1
public import ProverAsm.Bus.X64.LayoutTables.Prod.Inv
public import ProverAsm.Bus.X64.LayoutTables.Recs.Pure

/-!
# `Flushes::bytecode`: `gpow(opcode)`

From the entry: the buffer of `vec![constant(gpow(opcode))]` (`entry_step`, `m1_step`), then `gpow` by squaring
(`b1_step`, `loop`): at `e0` the accumulator is `gpow(opcode)`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Bytecode

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Memory
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt coveredP)
open ProverAsm.Bus.X64.LayoutTables.Prod (Pow bit_test shr_test shr_toNat)
open ProverX64V3Clmul.Verifier.FlushesBytecode

set_option Elab.async false

@[expose] public section

/-- The records of a cut: the forms `fs` and the vectors `vs`, those at `hz` of height `0`. -/
abbrev rB (fs : List (Nat × FormRs)) (vs : List (Nat × List FormRs) := [])
    (hz : List Nat := [8, 40, 64, 136, 208]) : GRecs :=
  { ts := [], cl := [], buf := false, hz := hz, fs := fs, vs := vs }

/-- The accumulator's and the base's ghosts. -/
def acc (g : Nat → BitVec 64) : E := ofWords (g 24) (g 25) (g 26)
def bas (g : Nat → BitVec 64) : E := ofWords (g 27) (g 28) (g 29)

/-- At the loop's head: the counter nonzero, `Pow` of the base, the counter and the accumulator. -/
def PH (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  (g 30).toNat ≠ 0 ∧ Pow (reg m0 .rcx).toNat (bas g) (g 30).toNat (acc g)

/-- After the product, its words the ghosts 34 to 36. -/
def PM (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  (g 30).toNat ≠ 0 ∧ Pow (reg m0 .rcx).toNat (bas g * bas g) ((g 30).toNat / 2) (ofWords (g 34) (g 35) (g 36))

/-- Before the square: the accumulator updated. -/
def PQ (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  (g 30).toNat ≠ 0 ∧ Pow (reg m0 .rcx).toNat (bas g * bas g) ((g 30).toNat / 2) (acc g)

/-- After the square, its words the ghosts 37 to 39. -/
def PR (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  (g 30).toNat ≠ 0 ∧ Pow (reg m0 .rcx).toNat (ofWords (g 37) (g 38) (g 39)) ((g 30).toNat / 2) (acc g)

/-- After the loop: the accumulator is `gpow(opcode)`. -/
def PE (m0 : MachineData) (g : Nat → BitVec 64) : Prop := acc g = gpowRs (reg m0 .rcx).toNat

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat}
  {ops : List FormRs} {so : FormsShape} {m0 : MachineData}

/-- No record, the first vector's buffer. -/
abbrev HB (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (P : (Nat → BitVec 64) → Prop) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => Held rt σ0 m0 304 P (rB [] [] []) [(g 50, 24)] g d

omit [Host] in
/-- A cut whose block is the first vector's buffer. -/
theorem blk1 [Kraken.Labels] {c : Cut2} (h1 : c.rs = rs0 ++ [(50, 24)]) (h2 : c.born = [8]) {g : Nat → BitVec 64} :
    BlkIn 8 c g [(g 50, 24)] :=
  mk_blkIn (rs0 := rs0) (bl := [(50, 24)]) h1 rfl (fun q hq => by
    have hq : q < 1 := hq
    obtain rfl : q = 0 := by omega
    rw [h2]; exact List.mem_singleton_self _) (fun j hj => by
    rw [h2] at hj; exact (List.mem_singleton.mp hj).ge) fun x hx => hx

/-- **`malloc(24)`**, from the entry to `m1`: the buffer null or a new block. -/
theorem entry_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 304 ≤ S)
    (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 304 S σ0 m0 m1
      (HMal rt σ0 m0 304 (fun _ => True) (rB [] [] []) [] 50 24) g' st') ⟨m0, Host.addrOf k⟩ := by
  have hS : 304 ≤ S := by omega
  have hC := ctxB h hS
  have hA : AtF k 304 S σ0 m0 entry (Held rt σ0 m0 304 (fun _ => True) (rB [] [] []) []) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := (entry_at h hC).reP (held_entry h.1.1 h.1.2.1 trivial)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := entry_regs
  exact a_mal (padF := fun _ => []) (A := entry) (B := m1) (σs := []) (j := 50) (N := 8) (p := 8) hmal hC hSr
    (by decide) rfl rfl hA (regsB h hS hA (by decide)) (fun _ _ => blkIn_none (by decide) rfl) hm hpc entry_call
    (by decide) (by decide) hr1 hr2 (by decide) (by decide) rfl (by decide) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => trivial)

/-- **The buffer**, from `m1` to `b1`: a null block stops at `handle_alloc_error`; a block is region 8. -/
theorem m1_step (hp : Placed code k) (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S σ0 m0 m1 (HMal rt σ0 m0 304 (fun _ => True) (rB [] [] []) [] 50 24) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 304 S σ0 m0 b1
      (HB rt σ0 m0 fun _ => True) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wM1 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  have hB := held_blk (A := m1) (B := b1) (ctxB h hS) rfl (by decide) rfl (by decide) (by decide) hA
    (regsB h hS hA (by decide)) hA.p hnz (blkIn_none (by decide) rfl) hm hpc m1_edge m1_within
    (by decide) (alignB h hS (c := b1) (g := gOf [] (m1.envAt k g st.data)) (show g 17 = _ from base17 hA) rfl
      (os := [8, 88]) (by simp))
  exact ⟨_, hB.reP hB.p⟩

/-- **An edge with the buffer alone**: the ghosts' facts `P` become `Q`. -/
theorem edge_b (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S) {A B : Cut2} (hAs : Std A = true)
    (hA1 : A.rs = rs0 ++ [(50, 24)]) (hA2 : A.born = [8]) (hBl : B.rs.length ≤ 9) (hBal : B.aliases = [])
    (hBb : B.bounds = []) {P Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S σ0 m0 A (HB rt σ0 m0 P) g st) {Sy : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σs A B 9 Sy lim = true) (hwo : WriteOk 8 [] A lim = true)
    (hcv : (A.dirty ++ lim).all (coveredP σs [] A B 8) = true)
    (h50 : gOf σs (A.envAt k g st.data) 50 = g 50) (hQ : P g → Q (gOf σs (A.envAt k g st.data))) :
    AtF k 304 S σ0 m0 B (HB rt σ0 m0 Q) (gOf σs (A.envAt k g st.data)) st' := by
  have hF : Held rt σ0 m0 304 P (rB [] [] []) [(g 50, 24)] g st'.data :=
    Held.leaf (ctxB h hS) hA hA.p (regsB h hS hA hAs) (blk1 hA1 hA2) hm (edgeOk2_within hok) hwo rfl (by decide)
  obtain ⟨-, -, -, σ, s, -, -, hnb, -⟩ := hA.p
  refine held_edge (N := 8) hBl hBal hA hnb (Arith.blkIn_mono (blk1 hA1 hA2) fun x hx => List.mem_append_left _ hx) hm
    hpc hok hcv (fun q hq => by rw [hBb] at hq; cases hq) ?_
  show Held rt σ0 m0 304 Q (rB [] [] []) [(gOf σs (A.envAt k g st.data) 50, 24)] _ st'.data
  rw [h50]
  exact ⟨hF.1, hQ hF.2.1, hF.2.2⟩

/-- **From `b1`**: with `opcode = 0` to `e0`, else to the loop's head. -/
theorem b1_step (hp : Placed code k) (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k 304 S σ0 m0 b1 (HB rt σ0 m0 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', AtF k 304 S σ0 m0 e0 (HB rt σ0 m0 (PE m0)) g' st') ∨
      ∃ g', AtF k 304 S σ0 m0 lh (HB rt σ0 m0 (PH m0)) g' st') st := by
  have h2 : (Sym.var 2).eval (b1.envAt k g st.data) = reg m0 .rcx := hA.fixed.regs .rcx
  have ha : ofWords (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = eNew 1 0 0 := by decide
  have hb : ofWords (BitVec.ofNat 64 2) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = eGen := by decide
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wB1 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨_, edge_b (B := e0) h hS (by decide) rfl rfl (by decide) rfl rfl hA hm hpc
        b1_e0 (by decide) (by decide +kernel) rfl fun _ => ?_⟩),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨_, edge_b (B := lh) h hS (by decide) rfl rfl (by decide) rfl rfl hA hm hpc
        b1_lh (by decide) (by decide +kernel) rfl fun _ => ?_⟩), trivial⟩
  · have h0 := (zero_test (.var 2) hc.1).mp rfl
    rw [h2] at h0
    show ofWords (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = _
    rw [ha, h0]
    exact (Pow.init 0).done
  · have h0 : (Sym.var 2).eval (b1.envAt k g st.data) ≠ 0 := fun h0 => by
      have := (zero_test (.var 2) hc.1).mpr h0
      cases this
    refine ⟨fun h1 => h0 (BitVec.eq_of_toNat_eq h1), ?_⟩
    show Pow _ (ofWords (BitVec.ofNat 64 2) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0))
      ((Sym.var 2).eval (b1.envAt k g st.data)).toNat
      (ofWords (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0))
    rw [ha, hb, h2]
    exact Pow.init _

/-! ## What `mul` and `square` are given -/

/-- The frame's 24 bytes at `o` are data memory. -/
theorem fr_mapped (hC : Ctx 304 S [] σ0 m0) {d : MachineData} (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem) {o : Nat}
    (ho : o + 24 ≤ 312) : Mapped d.dmem (frB 304 m0 + BitVec.ofNat 64 o) 24 := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hfb := frame_byte hC (j := o + i) (by omega)
  exact hk0.getRt hfb.2.1 hfb.1

/-- The frame's 24 bytes at `o` are off a callee's stack. -/
theorem fr_off (hC : Ctx 304 S [] σ0 m0) (hSr : Sr + 304 ≤ S) {d : MachineData} (hrsp : rspOf d = frB 304 m0) {o : Nat}
    (h8 : 8 ≤ o) (ho : o + 24 ≤ 312) : OffStack d Sr (frB 304 m0 + BitVec.ofNat 64 o) 24 :=
  frame_offStack hC hSr hrsp h8 (n := 24) (by decide) ho

/-- **A call of `mul` or `square`**, its result at the frame's 40, from a cut `A` of the loop to `B`. -/
theorem e_call {l : Label} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop} {y : E}
    (hspec : Spec (Kraken.label! l) Pc Qc) (hSr : Sr + 304 ≤ S) (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0)
    {A B : Cut2} (hAs : Std A = true) (hA1 : A.rs = rs0 ++ [(50, 24)]) (hA2 : A.born = [8])
    (hAd : DirtyOk 304 A = true) (hBl : B.rs.length ≤ 9) (hBal : B.aliases = []) {os : List Nat}
    (hBb : B.bounds = alignAt os) (hos : ∀ o ∈ os, o % 16 = 8 ∧ o ≤ 304) (hB0 : B.rs[0]? = some (17, 312))
    {P : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S σ0 m0 A (HB rt σ0 m0 P) g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {j : Nat} (hok : callOk2 [] [] [(0, 40, j), (0, 48, j + 1), (0, 56, j + 2)] A B 9 Sy [(0, 0, 304)]
      [(0, 40, 64)] [] = true) (hwo : WriteOk 8 [] A [(0, 0, 304)] = true) (hlo : LimOk A [(0, 0, 304)] = true)
    (hcv : (A.dirty ++ [(0, 0, 304)] ++ [(0, 40, 64)]).all
      (coveredP [] (exOf [] [(0, 40, j), (0, 48, j + 1), (0, 56, j + 2)]) A B 8) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : reg st1.data .rdi = frB 304 m0 + BitVec.ofNat 64 40)
    (hPc : rspOf st1.data = frB 304 m0 → KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem →
      (∀ ts ∈ [clmulRodata, squareRodata], Statement.TablesAt st1.data Sr ts) → Pc st1.data)
    (hQc : ∀ d2, Qc st1.data d2 → Saved st1.data d2 ∧ EsAt d2.dmem (reg st1.data .rdi) [y] ∧
      SameOutside st1.data.dmem d2.dmem (fun p => InRange (reg st1.data .rdi) 24 p ∨ scratch st1.data Sr p) ∧
      d2.df = st1.data.df) {Q : (Nat → BitVec 64) → Prop}
    (hQ : ∀ d2, ofWords (word d2.dmem (frB 304 m0 + BitVec.ofNat 64 40))
      (word d2.dmem (frB 304 m0 + BitVec.ofNat 64 48)) (word d2.dmem (frB 304 m0 + BitVec.ofNat 64 56)) = y → P g →
        Q (gC [] [] [(0, 40, j), (0, 48, j + 1), (0, 56, j + 2)] (A.envAt k g st.data) d2))
    (hg : ∀ d2, ∀ i ∈ [17, 30, 50],
      gC [] [] [(0, 40, j), (0, 48, j + 1), (0, 56, j + 2)] (A.envAt k g st.data) d2 i = g i) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', AtF k 304 S σ0 m0 B (HB rt σ0 m0 Q) g' st2 ∧ g' 30 = g 30) st1 := by
  have hS : 304 ≤ S := by omega
  have hC := ctxB h hS
  have hstd := regsB h hS hA hAs
  have hwi := callOk2_within hok
  have hF : Held rt σ0 m0 304 P (rB [] [] []) [(g 50, 24)] g st1.data :=
    Held.leaf hC hA hA.p hstd (blk1 hA1 hA2) hm hwi hwo rfl (by decide)
  have hkm := keptMine_leaf hC hA hAd hm hwi hlo
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrsp1 : rspOf st1.data = frB 304 m0 := (hm.regs .rsp _ hrsp).trans ((hstd.ptr 0).trans (BitVec.add_zero _))
  obtain ⟨-, -, -, σ1, s1, hrt1, -, -, -⟩ := id hF
  have hcs := consts_frame hC hSr hrsp1 hrt1 hkm (constsB h) (ws := []) nofun (bl := []) (d0 := st1.data) nofun
  have hts : ∀ ts ∈ [clmulRodata, squareRodata], Statement.TablesAt st1.data Sr ts := fun ts hts =>
    (hcs.2 ts (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hts ⊢
      rcases hts with rfl | rfl <;> simp)).1
  have hw : ∀ d2, Qc st1.data d2 → ofWords (word d2.dmem (frB 304 m0 + BitVec.ofNat 64 40))
      (word d2.dmem (frB 304 m0 + BitVec.ofNat 64 48)) (word d2.dmem (frB 304 m0 + BitVec.ofNat 64 56)) = y :=
    fun d2 hq => by
      have := (hQc d2 hq).2.1
      rw [hrdi] at this
      exact ofWords_of_esAt this
  refine Eventually.mono (held_pure (N := 8) (p := 9) (o := 40) (len := 24) (Pc := Pc) (Qc := Qc) hspec hC hSr hBl hBal
    hA hstd hm hpc hF
    (fun s _ => Arith.blkIn_mono (blk1 hA1 hA2) fun x hx => List.mem_append_left _ hx) (by omega) hok hcv hrsp nofun
    (by decide) (fun d2 => ?_) (hPc hrsp1 hk0 hts) (fun d2 hq => ?_)
    (Q := fun g' => Q g' ∧ g' 50 = g 50 ∧ g' 30 = g 30) fun d2 hq => ?_) fun st2 ⟨g', h2⟩ => ?_
  · rw [hBb]
    exact alignB h hS (c := B) ((hg d2 17 (by simp)).trans (base17 hA)) hB0 hos
  · obtain ⟨h1, -, h3, h4⟩ := hQc d2 hq
    refine ⟨h1, h3.mono fun a ha => ?_, h4⟩
    rw [← hrdi]
    exact ha.symm
  · exact ⟨hQ d2 (hw d2 hq) hA.p.2.1, hg d2 50 (by simp), hg d2 30 (by simp)⟩
  · obtain ⟨hdf, ⟨hq, h50, h30⟩, hr⟩ := h2.p
    exact ⟨g', h2.reP ⟨hdf, hq, by rw [h50]; exact hr⟩, h30⟩

/-! ## The loop -/

/-- **The loop's head**: an even counter goes to the square; an odd one multiplies the accumulator by the base. -/
theorem lh_step (hp : Placed code k) (hmul : EMulSpec Sr) (hSr : Sr + 304 ≤ S)
    (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S σ0 m0 lh (HB rt σ0 m0 (PH m0)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', (AtF k 304 S σ0 m0 sq (HB rt σ0 m0 (PQ m0)) g' st' ∨
      AtF k 304 S σ0 m0 mr (HB rt σ0 m0 (PM m0)) g' st') ∧ g' 30 = g 30) st := by
  have hS : 304 ≤ S := by omega
  have hC := ctxB h hS
  have hstd := regsB h hS hA (by decide)
  obtain ⟨hc0, hpow⟩ := hA.p.2.1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wLh ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ ⟨_, .inl (edge_b (B := sq) h hS (by decide) rfl rfl (by decide) rfl rfl hA hm hpc
        lh_even (by decide) (by decide +kernel) rfl fun _ => ⟨hc0, ?_⟩), rfl⟩,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hev : (g 30).toNat % 2 = 0 := (bit_test 30 hc.1).mp rfl
    have := hpow.step hc0
    simp only [show ¬(g 30).toNat % 2 = 1 by omega, ↓reduceIte] at this
    exact this
  · have hodd : (g 30).toNat % 2 = 1 := by
      have : ¬(g 30).toNat % 2 = 0 := fun h => by
        have := (bit_test 30 hc.1).mpr h
        cases this
      omega
    obtain ⟨hr1, hr2, hr3, hr4⟩ := lh_regs
    have hr : ∀ (r : Reg64) (q : Nat), wLh.S1.reg r = some (.ptr 0 q) →
        reg st1.data r = frB 304 m0 + BitVec.ofNat 64 q := fun r q hr => (hm.regs r _ hr).trans (hstd.ptr q)
    have hb0 := hstd.frame' (k := k) (d := st.data)
    have hun : ∀ i < 24, findWrite 0 (88 + i) wLh.S1.mem = none ∧ findWrite 0 (8 + i) wLh.S1.mem = none :=
      fun i hi => by
        have := List.all_eq_true.mp lh_un i (List.mem_range.mpr hi)
        simpa using this
    have hx : EsAt st1.data.dmem (frB 304 m0 + BitVec.ofNat 64 88) [acc g] :=
      esAt_known hA hm (r := 0) (o := 88) (a0 := 24) (a1 := 25) (a2 := 26) (by decide) (by decide) (by decide) hb0
        (by decide) fun i hi => (hun i hi).1
    have hy : EsAt st1.data.dmem (frB 304 m0 + BitVec.ofNat 64 8) [bas g] :=
      esAt_known hA hm (r := 0) (o := 8) (a0 := 27) (a1 := 28) (a2 := 29) (by decide) (by decide) (by decide) hb0
        (by decide) fun i hi => (hun i hi).2
    refine Eventually.mono (e_call (A := lh) (B := mr) (j := 34) (os := [88]) (Q := PM m0) (hmul (acc g) (bas g)) hSr h
      (by decide) rfl rfl (by decide) (by decide) rfl rfl (by simp) rfl hA hm hpc lh_call (by decide) (by decide)
      (by decide +kernel) hr1 (hr _ _ hr2) (fun hrsp hk0 hts => ?_) (fun d2 hq => hq)
      (fun d2 hw _ => ⟨hc0, ?_⟩) (by
        intro d2 i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> rfl)) fun st2 ⟨g', h2, h3⟩ => ⟨g', .inr h2, h3⟩
    · refine ⟨callee_stackOk_rt hC hSr hrsp hk0, hts _ (by simp), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hr _ _ hr3]; exact hx
      · rw [hr _ _ hr4]; exact hy
      · rw [hr _ _ hr2]; exact fr_mapped hC hk0 (by decide)
      · rw [hr _ _ hr2]; exact fr_off hC hSr hrsp (by decide) (by decide)
      · rw [hr _ _ hr3]; exact fr_off hC hSr hrsp (by decide) (by decide)
      · rw [hr _ _ hr4]; exact fr_off hC hSr hrsp (by decide) (by decide)
    · have := hpow.step hc0
      simp only [hodd, ↓reduceIte] at this
      rw [← hw] at this
      have hbase : (lh.envAt k g st.data).base 0 = frB 304 m0 := Env.base_eq hb0
      show Pow _ (bas g * bas g) ((g 30).toNat / 2) (ofWords
        (word d2.dmem ((lh.envAt k g st.data).base 0 + BitVec.ofNat 64 40))
        (word d2.dmem ((lh.envAt k g st.data).base 0 + BitVec.ofNat 64 48))
        (word d2.dmem ((lh.envAt k g st.data).base 0 + BitVec.ofNat 64 56)))
      rw [hbase]
      exact this

/-- **The product copied to the accumulator**, from `mr` to `sq`. -/
theorem mr_step (hp : Placed code k) (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k 304 S σ0 m0 mr (HB rt σ0 m0 (PM m0)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 304 S σ0 m0 sq (HB rt σ0 m0 (PQ m0)) g' st' ∧ g' 30 = g 30)
      st :=
  At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMr ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, edge_b (B := sq) h hS (by decide) rfl rfl (by decide) rfl rfl hA hm hpc
      mr_edge (by decide) (by decide +kernel) rfl fun hP => hP, rfl⟩, trivial⟩

/-- **`E::square`**, from `sq` to `sr`. -/
theorem sq_step (hp : Placed code k) (hsq : ESquareSpec Sr) (hSr : Sr + 304 ≤ S)
    (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S σ0 m0 sq (HB rt σ0 m0 (PQ m0)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 304 S σ0 m0 sr (HB rt σ0 m0 (PR m0)) g' st' ∧ g' 30 = g 30)
      st := by
  have hS : 304 ≤ S := by omega
  have hC := ctxB h hS
  have hstd := regsB h hS hA (by decide)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wSq ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := sq_regs
  have hr : ∀ (r : Reg64) (q : Nat), wSq.S0.reg r = some (.ptr 0 q) →
      reg st1.data r = frB 304 m0 + BitVec.ofNat 64 q := fun r q hr => (hm.regs r _ hr).trans (hstd.ptr q)
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hy : EsAt st1.data.dmem (frB 304 m0 + BitVec.ofNat 64 8) [bas g] :=
    esAt_known hA hm (r := 0) (o := 8) (a0 := 27) (a1 := 28) (a2 := 29) (by decide) (by decide) (by decide) hb0
      (by decide) fun i hi => by simpa using List.all_eq_true.mp sq_un i (List.mem_range.mpr hi)
  refine e_call (A := sq) (B := sr) (j := 37) (os := [8]) (Q := PR m0) (hsq (bas g)) hSr h
    (by decide) rfl rfl (by decide) (by decide) rfl rfl (by simp) rfl hA hm hpc sq_call (by decide) (by decide)
    (by decide +kernel) hr1 (hr _ _ hr2) (fun hrsp hk0 hts => ?_) (fun d2 hq => hq)
    (fun d2 hw hP => ⟨hP.1, ?_⟩) (by
      intro d2 i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> rfl)
  · refine ⟨callee_stackOk_rt hC hSr hrsp hk0, hts _ (by simp), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr _ _ hr3]; exact hy
    · rw [hr _ _ hr2]; exact fr_mapped hC hk0 (by decide)
    · rw [hr _ _ hr2]; exact fr_off hC hSr hrsp (by decide) (by decide)
    · rw [hr _ _ hr3]; exact fr_off hC hSr hrsp (by decide) (by decide)
    · rw [hr _ _ hr2]; exact apartTables_frame hC ((constsB h).2 squareRodata (by simp)).1 (by decide)
  · have hbase : (sq.envAt k g st.data).base 0 = frB 304 m0 := Env.base_eq hb0
    show Pow _ (ofWords
      (word d2.dmem ((sq.envAt k g st.data).base 0 + BitVec.ofNat 64 40))
      (word d2.dmem ((sq.envAt k g st.data).base 0 + BitVec.ofNat 64 48))
      (word d2.dmem ((sq.envAt k g st.data).base 0 + BitVec.ofNat 64 56))) ((g 30).toNat / 2) (acc g)
    rw [hbase, hw]
    exact hP.2

/-- **The square copied to the base, the counter shifted right**: zero ends the loop, anything else goes back to the
head with half the counter. -/
theorem sr_step (hp : Placed code k) (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k 304 S σ0 m0 sr (HB rt σ0 m0 (PR m0)) g st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', AtF k 304 S σ0 m0 e0 (HB rt σ0 m0 (PE m0)) g' st') ∨
      ∃ g', AtF k 304 S σ0 m0 lh (HB rt σ0 m0 (PH m0)) g' st' ∧ (g' 30).toNat = (g 30).toNat / 2) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wSr ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨_, edge_b (B := e0) h hS (by decide) rfl rfl (by decide) rfl rfl hA hm hpc
        sr_e0 (by decide) (by decide +kernel) rfl fun hP => ?_⟩),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨_, edge_b (B := lh) h hS (by decide) rfl rfl (by decide) rfl rfl hA hm hpc
        sr_lh (by decide) (by decide +kernel) rfl fun hP => ?_, shr_toNat (g 30)⟩), trivial⟩
  · have hz : (g 30).toNat / 2 = 0 := (shr_test 30 hc.1).mp rfl
    have hP2 := hP.2
    rw [hz] at hP2
    exact hP2.done
  · have hnz : (g 30).toNat / 2 ≠ 0 := fun h => by
      have := (shr_test 30 hc.1).mpr h
      cases this
    have hct : (gOf σSr (sr.envAt k g st.data) 30).toNat = (g 30).toNat / 2 := shr_toNat (g 30)
    refine ⟨by rw [hct]; exact hnz, ?_⟩
    rw [hct]
    exact hP.2

/-- **The loop ends at `e0`**: each turn halves the counter. -/
theorem loop (hp : Placed code k) (hmul : EMulSpec Sr) (hsq : ESquareSpec Sr) (hSr : Sr + 304 ≤ S)
    (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (c : Nat) :
    ∀ g st, AtF k 304 S σ0 m0 lh (HB rt σ0 m0 (PH m0)) g st → (g 30).toNat = c →
      Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 304 S σ0 m0 e0 (HB rt σ0 m0 (PE m0)) g' st') st := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro g st hA hc
  have hS : 304 ≤ S := by omega
  -- the square, then the head again or the end
  have turn : ∀ g st, (g 30).toNat = c → AtF k 304 S σ0 m0 sq (HB rt σ0 m0 (PQ m0)) g st →
      Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 304 S σ0 m0 e0 (HB rt σ0 m0 (PE m0)) g' st') st :=
    fun g2 st2 hc2 hA2 =>
      Eventually.bind (sq_step hp hsq hSr h hA2) fun st3 ⟨g3, hA3, hc3⟩ =>
        Eventually.bind (sr_step hp h hS hA3) fun st4 h4 => by
          rcases h4 with h4 | ⟨g4, hA4, hc4⟩
          · exact .done _ h4
          · have h0 : (g3 30).toNat ≠ 0 := hA3.p.2.1.1
            rw [hc3] at h0 hc4
            exact ih (g4 30).toNat (by omega) g4 st4 hA4 rfl
  refine Eventually.bind (lh_step hp hmul hSr h hA) fun st1 ⟨g1, h1, hc1⟩ => ?_
  rcases h1 with hA1 | hA1
  · exact turn g1 st1 (by rw [hc1]; exact hc) hA1
  · exact Eventually.bind (mr_step hp h hS hA1) fun st2 ⟨g2, hA2, hc2⟩ => turn g2 st2 (by rw [hc2, hc1]; exact hc) hA2

end

end

end ProverAsm.Bus.X64.LayoutTables.Bytecode
