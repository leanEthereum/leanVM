module

public import ProverAsm.Bus.X64.Balance.Decompose.KPtCopy
import ProverAsm.Bus.X64.Balance.Forms.State
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.StepA
import ProverAsm.Bus.X64.Balance.Edge
import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `prove_balance`'s jobs loop: the claims grown

With the claims full (their length their capacity), the code calls `RawVec<ColumnClaim>::grow_one` on the claims'
`Vec` in the frame (5306), from `cJs s` at `κ = 0` (the point's copy dangling) or from `cJp s`, and returns at
`cJg s`. The call regrows the claims' block into one of the new capacity, which holds the old claims' bytes
(`ClaimsInP.move`); every other block keeps its bytes (`PSideG.call`). `claims_grow`: `PJp s j`'s facts to
`PJg s j` (`JgF`: room for one more claim), or a stop. `pjp_of_pjs0`: at `κ = 0`, `PJs s j` gives `PJp s j` with the
point's copy dangling.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Commit.X64 (toNat_sub_ofNat unm_of_kept)
open ProverAsm.Statement.RawVec ProverAsm.Contract.Bus.BalanceCallees
open ProverAsm.Statement.TranscriptTier (VecHdr Disjoint NotOwned BlocksLive Moved stackRegion)

@[expose] public section

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)

/-- **Room for one more claim**: `JpF`, the claims' length (ghost 36) below their capacity (34). -/
def JgF (s j : Nat) (r : List E × E × List E) (cs : List ColumnClaim) (L : List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  JpF m0 a s j r cs L g d ∧ (g 36).toNat < (g 34).toNat

/-- **After `grow_one` on the claims** (`cJg s`): room for one more claim. -/
def PJg (s j : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSideG rt S σ0 m0 a s (fun r => jobsRun a r s j) claimsW jpW (sentJ a s j) (JgF m0 a s j)

end

/-! ## The claims moved -/

theorem off_off' (x : BitVec 64) (i o : Nat) : off (off x i) o = off x (i + o) := by
  simp only [off]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **Bytes moved**: the bytes of `N` from `b` now at `b'`. -/
theorem BytesAt.of_bytesOf {d d' : DataMem} {b b' : BitVec 64} {N o : Nat} {bs : List UInt8}
    (hby : BytesAt d' b' (NativeRustcX64.bytesOf d b N)) (ho : o + bs.length ≤ N) (h : BytesAt d (off b o) bs) :
    BytesAt d' (off b' o) bs := by
  intro t ht
  have hb := hby (o + t) (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; omega)
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range] at hb
  have e : ∀ x : BitVec 64, off x o + BitVec.ofNat 64 t = x + BitVec.ofNat 64 (o + t) := fun x => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e, hb, ← e, h t ht]
  rfl

/-- **A claim moved**: its 56 bytes from `b` now at `b'`, its point in a memory that agrees on `Lp`. -/
theorem ClaimIn.move {d d' : DataMem} {Lp : List (BitVec 64 × Nat)} (hnw : ∀ x ∈ Lp, NoWrap x.1 x.2)
    (hag : ∀ q, InBlk Lp q → d'.get? q = d.get? q) {b b' : BitVec 64} {N i : Nat}
    (hby : BytesAt d' b' (NativeRustcX64.bytesOf d b N)) (hi : 56 * i + 56 ≤ N) {c : ColumnClaim}
    (h : ClaimIn d Lp (off b (56 * i)) c) : ClaimIn d' Lp (off b' (56 * i)) c := by
  obtain ⟨⟨q, ⟨⟨cap, h0, h8, h16, hr⟩, he⟩, hq⟩, h24, h32⟩ := h
  rw [off_off'] at h8 h16 h24 h32
  refine ⟨⟨q, ⟨⟨cap, UsizeAt.of_bytesOf hby (by omega) h0, ?_, ?_, hr⟩, es_in hnw hag hq he⟩, hq⟩, ?_, ?_⟩
  · rw [off_off']; exact UsizeAt.of_bytesOf hby (by omega) h8
  · rw [off_off']; exact UsizeAt.of_bytesOf hby (by omega) h16
  · rw [off_off']; exact UsizeAt.of_bytesOf hby (by omega) h24
  · rw [off_off']; exact BytesAt.of_bytesOf hby (by rw [E_toBytes_length]; omega) h32

/-- **The claims moved**: the old buffer's `56 · cap` bytes now at the new one, of at least the old capacity. -/
theorem ClaimsInP.move {d d' : DataMem} {Lb Lp Lb' : List (BitVec 64 × Nat)} (hnw : ∀ x ∈ Lp, NoWrap x.1 x.2)
    (hag : ∀ q, InBlk Lp q → d'.get? q = d.get? q) {g g' : Nat → BitVec 64} {cs : List ColumnClaim}
    (h : ClaimsInP d Lb Lp g cs) (hby : BytesAt d' (g' 35) (NativeRustcX64.bytesOf d (g 35) (56 * (g 34).toNat)))
    (h36 : g' 36 = g 36) (hcap : (g 34).toNat ≤ (g' 34).toNat) (hblk : InBlks Lb' (g' 35) (56 * cs.length))
    (h8 : g' 34 = 0 → g' 35 = BitVec.ofNat 64 8) : ClaimsInP d' Lb' Lp g' cs := by
  obtain ⟨h36', h34, -, hc, -⟩ := h
  exact ⟨by rw [h36]; exact h36', by omega, hblk, fun i hi => ClaimIn.move hnw hag hby (by omega) (hc i hi), h8⟩

/-- `JmF` in a memory that agrees on the jobs' block and `L`. -/
theorem JmF.frameJ [Kraken.Labels] {m0 : MachineData} {a : BalanceArgs} {s j : Nat} {r : List E × E × List E}
    {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d d' : MachineData}
    (hnw : ∀ x ∈ jobsW g ++ L, NoWrap x.1 x.2)
    (hag : ∀ q, InBlk (jobsW g ++ L) q → d'.dmem.get? q = d.dmem.get? q)
    (h : JmF m0 a s j r cs L g d) : JmF m0 a s j r cs L g d' := by
  obtain ⟨cs0, ⟨⟨hcs, hj, hF, hJ, h143, hmu, hv0⟩, h142, h141, hc, hk, h148⟩, hv⟩ := h
  have hnwL : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => hnw x (List.mem_append_right _ hx)
  exact ⟨cs0, ⟨⟨hcs, hj, hF.keep hnwL fun q hq => hag q hq.right, JobsAt.keep hnw hag
    (fun x hx => List.mem_append_left _ hx) hJ, h143, hmu, hv0⟩, h142, h141, hc, hk, h148⟩, hv⟩

/-- `PtF` in a memory that agrees on the point's copy's block. -/
theorem PtF.frame {r : List E × E × List E} {g : Nat → BitVec 64} {d d' : MachineData}
    (hnw : ∀ x ∈ ptW g, NoWrap x.1 x.2) (hag : ∀ q, InBlk (ptW g) q → d'.dmem.get? q = d.dmem.get? q)
    (h : PtF r g d) : PtF r g d' := by
  rcases h with h | ⟨h141, h147, hal, hes⟩
  · exact .inl h
  · refine .inr ⟨h141, h147, hal, ?_⟩
    have hB : InBlks (ptW g) (g 147) (24 * (r.2.2.take (g 141).toNat).length) := by
      rw [ptW_pos h141]
      exact .inr ⟨_, List.mem_singleton_self _, le_rfl, by
        rw [List.length_take]; exact Nat.add_le_add_left (by omega) _⟩
    exact es_in hnw hag hB hes

/-- `JpF` in a memory that agrees on the jobs', the point's copy's blocks and `L`. -/
theorem JpF.frame [Kraken.Labels] {m0 : MachineData} {a : BalanceArgs} {s j : Nat} {r : List E × E × List E}
    {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d d' : MachineData}
    (hnw : ∀ x ∈ jpW g ++ L, NoWrap x.1 x.2)
    (hag : ∀ q, InBlk (jpW g ++ L) q → d'.dmem.get? q = d.dmem.get? q)
    (h : JpF m0 a s j r cs L g d) : JpF m0 a s j r cs L g d' :=
  have hJ : ∀ x ∈ jobsW g ++ L, x ∈ jpW g ++ L := fun _ hx => (List.mem_append.mp hx).elim
    (fun hx => List.mem_append_left _ (List.mem_append_left _ hx)) (List.mem_append_right _)
  have hP : ∀ x ∈ ptW g, x ∈ jpW g ++ L := fun _ hx => List.mem_append_left _ (List.mem_append_right _ hx)
  ⟨JmF.frameJ (fun x hx => hnw x (hJ x hx)) (fun q hq => hag q (InBlk.mono hJ hq)) h.1,
    PtF.frame (fun x hx => hnw x (hP x hx)) (fun q hq => hag q (InBlk.mono hP hq)) h.2⟩

/-! ## The point's copy dangling -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **At `κ = 0`, the point's copy dangling**: `PJs s j`'s facts on ghosts with `8` at 147 are `PJp s j`'s. -/
theorem pjp_of_pjs0 (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s j : Nat} (hs : s < 3) {g g1 : Nat → BitVec 64}
    {d : MachineData} (hP : PJs rt S σ0 m0 a s j g d) (h141 : g 141 = 0) (h147 : g1 147 = BitVec.ofNat 64 8)
    (hg : ∀ i, i ≠ 147 → g1 i = g i) : PJp rt S σ0 m0 a s j g1 d :=
  PSideG.keep h (by omega) hP hP.1 hP.2.1 (fun _ h => h) (fun _ h => h) (fun _ hne => absurd rfl hne)
    (fun i hi => hg i (by omega))
    (by rw [jpW, ptW_zero (by rw [hg 141 (by decide)]; exact h141), List.append_nil]
        exact jobsW_ghosts (hg 82 (by decide)) (hg 84 (by decide)))
    (claimsW_ghosts (hg 34 (by decide)) (hg 35 (by decide)))
    fun _ _ _ _ _ _ _ hq => ⟨JmF.ghosts hs (fun i _ _ hi => hg i hi) hq,
      .inl ⟨by rw [hg 141 (by decide)]; exact h141, h147⟩⟩

end

/-! ## The call -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **`grow_one` on the full claims** (5306): from a cut `A` of the jobs loop (no regions of its own) whose words hold
the claims' capacity and buffer at `256`, `264`, the ghosts `sg` (from 141 on) set on the way, the claims' length
their capacity, after the call at `cJg s` with the claims' new capacity and buffer (ghosts 34, 35), or a stop;
`PJp s j`'s facts to `PJg s j`. -/
theorem claims_grow (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    (hgo : ColumnClaimGrowOneSpec rt Sr) {s j : Nat} (hs : s < 3) {A : Cut2} (hArs : A.rs = c0.rs ++ [])
    (hlab : A.labels = c0.labels) (hborn : A.born = []) (hw34 : (⟨0, 256, 8, .var 34⟩ : Write) ∈ A.words)
    (hw35 : (⟨0, 264, 8, .var 35⟩ : Write) ∈ A.words) {sg : List (Nat × Sym)} (hsg : ∀ q ∈ sg, 141 ≤ q.1)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A P g st)
    (hP : PJp rt S σ0 m0 a s j (gOf sg (A.envAt k g st.data)) st.data)
    {lf : Leaf} (hok : leafOk A (.callTo (cbCg s sg)) lf = true) {st1 : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st1) (hstop : lf.stop = .call columnClaimGrowOneLabel 5307)
    (hfull : g 36 = g 34) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJg s)
      (PJg rt S σ0 m0 a s j) g' st2) ∨ AtStop st2) st1 := by
  have hS : fsz ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  have hlf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  obtain ⟨-, -, -, hrsp⟩ := leafOk_call_low hok
  have hws : lf.S.mem = [⟨0, 0, 8, .retAddr⟩] := leafOk_call_ws (c := cbCg s sg) rfl hok
  have hσ := leafOk_call_sigma (c := cbCg s sg) rfl hok
  have hm := hl.1
  have h0 : A.rs[0]? = some (17, fsz + 72) := by rw [hArs, c0_rs]; rfl
  have hb0 := Balance.region0 hA h0 (d := st.data)
  set fb := rspOf m0 - BitVec.ofNat 64 fsz with hfb
  have hfr : ∀ o, o < fsz + 72 → (fb + BitVec.ofNat 64 o).toNat = fb.toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by rw [hlf]; omega)
  have hrsp1 := call_rsp hA h0 hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hw : writesWithin lf.S [(0, 0, fsz)] = true := by unfold writesWithin; rw [hws]; decide
  set env := A.envAt k g st.data with henv
  set g0 := gOf sg env with hg0
  have g0lo : ∀ i, i < 141 → g0 i = g i := fun i hi =>
    sv_eval_of (fun q hq he => by have := hsg q hq; omega) _
  have hP1 : PJp rt S σ0 m0 a s j g0 st1.data :=
    PSideG.leaf (C := claimsW) (W := jpW) (Q := JpF m0 a s j) h hS (s := s) (by omega)
      (fun _ _ _ _ _ _ hnw hk hq => JpF.frame (fun x hx => hnw x (by
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ (List.mem_append_left _ hx)
        · exact List.mem_append_right _ hx)) (fun q hq => hk q (InBlk.mono (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ (List.mem_append_left _ hx)
        · exact List.mem_append_right _ hx) hq)) hq) hA hP h0 hm hw
  obtain ⟨hdf1, hin1, hag1, ρ, hPI⟩ := id hP1
  obtain ⟨hrt1, hk01, -, -, -, -, -, -, -, -, -, -, -, -, L1, -, -, -, hB1, -⟩ := id hPI
  have h34 : g0 34 = g 34 := g0lo 34 (by decide)
  have h35 : g0 35 = g 35 := g0lo 35 (by decide)
  have hblk : VecHdr.block ⟨g 34, g 35⟩ 56 = claimsW g0 := by rw [claimsW, h34, h35]; rfl
  have hCin : ∀ x ∈ claimsW g0, x ∈ jpW g0 ++ claimsW g0 ++ L1 := fun x hx =>
    List.mem_append_left _ (List.mem_append_right _ hx)
  have hCnw : ∀ x ∈ claimsW g0, NoWrap x.1 x.2 := fun x hx => hB1.nw x (hCin x hx)
  have h63 : 56 * (g 34).toNat < 2 ^ 63 := by
    by_cases h0' : g 34 = 0
    · rw [h0']; decide
    · have hx : (g 35, 56 * (g 34).toNat) ∈ claimsW g0 := by
        rw [claimsW, h34, h35]; simp only [h0', ↓reduceIte, List.mem_singleton]
      exact (hrt1.2.1.1.2.2 _ (hB1.2 _ (hCin _ hx)).2.2).2.2.2.1
  -- the claims' `RawVecInner` in the frame, at `256`
  have hnone : ∀ o, 8 ≤ o → ∀ t < 8, findWrite 0 (o + t) lf.S.mem = none := fun o ho t ht => by
    rw [hws]
    simp only [findWrite]
    split
    · rename_i hc
      omega
    · rfl
  have hcapU : UsizeAt st1.data.dmem (fb + BitVec.ofNat 64 256) (g 34).toNat :=
    LayoutTables.known_usize hA hm (r := 0) (o := 256) (v := .var 34) hw34 hb0 (by omega) (hnone 256 (by omega))
  have hptrU : UsizeAt st1.data.dmem (fb + BitVec.ofNat 64 264) (g 35).toNat :=
    LayoutTables.known_usize hA hm (r := 0) (o := 264) (v := .var 35) hw35 hb0 (by omega) (hnone 264 (by omega))
  have hrdi : reg st1.data .rdi = fb + BitVec.ofNat 64 256 := by
    have e : reg st1.data .rdi = (Sym.ptr 0 256).eval env :=
      hm.regs .rdi _ (leafOk_call_arg hok (c := cbCg s sg) (by simp [cbCg]))
    rw [e]
    show env.base 0 + BitVec.ofInt 64 256 = _
    rw [Env.base_eq hb0]
    rfl
  have hframe : ∀ t < 16, (m0.dmem.get? (fb + BitVec.ofNat 64 256 + BitVec.ofNat 64 t)).isSome ∧
      ¬(widen a σ0).own (fb + BitVec.ofNat 64 256 + BitVec.ofNat 64 t) := fun t ht => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨h1, h2, -⟩ := frame_entry h hS (i := 256 + t) (by omega)
    exact ⟨h1, fun ho => ho.elim h2 (frame_pb h hS (by omega))⟩
  have hinR : ∀ q, InRange (fb + BitVec.ofNat 64 256) 16 q →
      ∃ t < 16, q = fb + BitVec.ofNat 64 256 + BitVec.ofNat 64 t := fun q hq => by
    rw [inRange_iff (by rw [hfr 256 (by omega)]; omega)] at hq
    exact addr_of_range hq.1 hq.2
  have hstkU : ∀ t < Sr + 8, scratchRet m0 S (rspOf st1.data - BitVec.ofNat 64 Sr + BitVec.ofNat 64 t) :=
    fun t ht => (callee_stack h hSr hrsp1 (by
      unfold scratchRet InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, toNat_ofNat_lt (by omega)]
      exact ht)).1
  have hdr : GrowOnePreFor 56 rt Sr ρ ⟨g 34, g 35⟩ st1.data := by
    refine ⟨hdf1, callee_rtPreW h hSr hrsp1 hk01 hrt1, ?_, h63, ?_, ?_, ?_, ?_⟩
    · show RawVecAt st1.data.dmem (reg st1.data .rdi) _
      rw [hrdi]
      refine ⟨wordAt_of_usizeAt hcapU, ?_⟩
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact wordAt_of_usizeAt hptrU
    · rw [hblk]
      intro x hx
      obtain ⟨-, hnb, hlv⟩ := hB1.2 x (hCin x hx)
      exact ⟨hlv, hnb.1, hnb.2.1⟩
    · show Disjoint ((reg st1.data .rdi, 16) :: stackRegion st1.data Sr :: VecHdr.block ⟨g 34, g 35⟩ 56)
      rw [hblk, hrdi]
      unfold stackRegion
      have hst := toNat_sub_ofNat (x := rspOf st1.data) (n := Sr) (by rw [hrsp1, hlf]; omega)
      rw [hrsp1] at hst ⊢
      have hapF : ∀ x ∈ claimsW g0, Apart x.1 x.2 (fb + BitVec.ofNat 64 256) 16 := fun x hx =>
        blk_apart hB1 (hCin x hx) (by decide) hframe
      have hapS : ∀ x ∈ claimsW g0, Apart x.1 x.2 (fb - BitVec.ofNat 64 Sr) (Sr + 8) := fun x hx =>
        blk_apart hB1 (hCin x hx) (by omega) fun t ht => by
          have := hstkU t ht
          rw [hrsp1] at this
          exact ⟨(stack_entry h this).1, fun ho => ho.elim (stack_entry h this).2 (stack_pb h this)⟩
      refine ⟨fun r hr => ?_, List.Pairwise.cons (fun r hr => ?_) (List.Pairwise.cons (fun r hr => ?_) ?_)⟩
      · simp only [List.mem_cons] at hr
        rcases hr with rfl | rfl | hr
        · unfold NoWrap; rw [hfr 256 (by omega)]; omega
        · unfold NoWrap; dsimp only; rw [hst, hlf]; omega
        · exact hCnw r hr
      · rcases List.mem_cons.mp hr with rfl | hr
        · unfold Apart; dsimp only; rw [hfr 256 (by omega), hst, hlf]; omega
        · exact Or.symm (hapF r hr)
      · exact Or.symm (hapS r hr)
      · unfold claimsW
        split <;> simp
    · rintro x ⟨r, hr, hin⟩
      rw [List.mem_singleton] at hr
      subst hr
      rw [hrdi] at hin
      obtain ⟨t, ht, rfl⟩ := hinR x hin
      exact entry_not_ownW hrt1 (hframe t ht).1 (fun ho => (hframe t ht).2 (.inl ho))
        fun hp => (hframe t ht).2 (.inr hp)
    · intro l hl t ht hin
      rw [hrdi] at hin
      obtain ⟨u, hu, he⟩ := hinR _ hin
      refine (pre_rt h).2.2.2.2.2 l hl t ht ?_
      rw [he, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact frame_scr h hS (by omega)
  have he : callEntry env lf.stop = some (Kraken.Labels.label! columnClaimGrowOneLabel) := by
    rw [hstop]; rfl
  refine (Balance.At2.callStep (Stp := AtStop) hA hok hl he (hgo ρ ⟨g 34, g 35⟩) hdr
    (Rc := fun q => ρ.own q ∨ scratch st1.data Sr q ∨ InBlk (claimsW g0) q ∨ (st1.data.dmem.get? q).isNone)
    (H' := Hp σ0 m0) (P' := PJg rt S σ0 m0 a s j) (fun _ _ h => .inl h) fun st2 hq2 => ?_).mono
    fun _ h => h.imp (fun h => ⟨_, h⟩) id
  obtain ⟨σ', h', hpost, hraw, hcap', h63', -, hbl', hby, hlive, hmv, hno, -, hdf2⟩ := hq2
  dsimp only at hcap' hby hlive hmv hpost hraw hno
  rw [hrdi] at hraw hno hpost
  rw [hblk] at hpost hlive hmv
  have hcap0 : h'.cap ≠ 0 := fun he => by
    have h1 : h'.cap.toNat = 0 := by rw [he]; rfl
    rw [h1] at hcap'
    omega
  have hblk' : h'.block 56 = [(h'.ptr, 56 * h'.cap.toNat)] := by
    unfold VecHdr.block
    simp only [hcap0, ↓reduceIte]
  rw [hblk'] at hlive hmv hbl'
  have hGs : ∀ q, (InRange (fb + BitVec.ofNat 64 256) 16 q ∨
      ProverAsm.Statement.TranscriptTier.InRegions (claimsW g0) q) →
      InRange (fb + BitVec.ofNat 64 256) 16 q ∨ InBlk (claimsW g0) q :=
    fun q hq => hq.imp_right (inBlk_of_inRegions hCnw)
  have hcall := rt_call_eff_mixW (B := cJg s) (g' := (cbCg s sg).ghosts A lf.S env st2.data)
    (p := 7) h hSr hA h0 hrsp1 hk1 hrt1 hpost (Gx := InBlk (claimsW g0)) (clim := [(0, 256, 272)])
    (fun q hq => (hGs q hq).imp_left fun hq => by
      rw [inRange_iff (by rw [hfr 256 (by omega)]; omega), hfr 256 (by omega)] at hq
      exact ⟨(0, 256, 272), List.mem_singleton_self _, fb, fsz + 72, hb0, hq.1, by dsimp only; omega⟩)
    (fun q hq => (blk_byte hB1 (InBlk.mono hCin hq)).1)
    (fun r b' n hr t ht hc => by
      obtain ⟨hm0, hno', -, -⟩ := jcut_bytes h hS hArs hlab hborn hA hr t ht
      exact not_srcW hm0 (fun ho => hno' (.inl ho)) (fun hp => hno' (.inr hp))
        (blk_byte hB1 (InBlk.mono hCin hc)).1)
    (fun r b' n hr t ht => by
      obtain ⟨hm0, hno', -, hsc'⟩ := jcut_bytes h hS hArs hlab hborn hA hr t ht
      exact ⟨entry_not_ownW hrt1 hm0 (fun ho => hno' (.inl ho)) (fun hp => hno' (.inr hp)), hsc'⟩)
  -- the ghosts after the call
  set g' := (cbCg s sg).ghosts A lf.S env st2.data with hg'
  have gv : ∀ i, g' i = gC sg [] [(0, 256, 34), (0, 264, 35)] env st2.data i := fun i => by
    show gC (sigmaOf A (cbCg s sg).B lf.S (exOf (cbCg s sg).res (cbCg s sg).resM)) (cbCg s sg).res (cbCg s sg).resM
      _ _ i = _
    rw [hσ]
    rfl
  have gne : ∀ i, i ≠ 34 → i ≠ 35 → g' i = g0 i := fun i h1 h2 => by
    rw [gv]
    unfold gC
    simp only [List.find?, beq_false_of_ne h1.symm, beq_false_of_ne h2.symm]
    rfl
  have g34 : g' 34 = h'.cap := by
    rw [gv]
    show word st2.data.dmem (env.base 0 + BitVec.ofNat 64 256) = _
    rw [Env.base_eq hb0, word_of_usizeAt (usizeAt_of_wordAt hraw.1 h'.cap.isLt), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have g35 : g' 35 = h'.ptr := by
    rw [gv]
    show word st2.data.dmem (env.base 0 + BitVec.ofNat 64 264) = _
    rw [Env.base_eq hb0]
    have := hraw.2
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add] at this
    rw [word_of_usizeAt (usizeAt_of_wordAt this h'.ptr.isLt), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hnwN : NoWrap h'.ptr (56 * h'.cap.toNat) := (hbl' _ List.mem_cons_self).2.2
  refine ⟨hcall, fun q hq => by simp [cbCg] at hq,
    fresh2_none (by show (cJg s).rs.length ≤ 7; rw [show (cJg s).rs = c0.rs ++ [] from rfl, c0_rs]; decide),
    fun q hq => by simp [cbCg, cJg, jCut] at hq,
    fun q hq => alignD_ok h hS (region0 (c := cJg s) rfl ((gne 17 (by decide) (by decide)).trans
      ((g0lo 17 (by decide)).trans (base17 hA)))) q hq, ?_⟩
  -- the side's facts
  have hcw' : claimsW g' = [(h'.ptr, 56 * h'.cap.toNat)] := by
    simp only [claimsW, g34, g35, hcap0, ↓reduceIte]
  have hjw' : jpW g' = jpW g0 := by
    rw [jpW, jpW, jobsW_ghosts (gne 82 (by decide) (by decide)) (gne 84 (by decide) (by decide)),
      ptW_ghosts (gne 141 (by decide) (by decide)) (gne 147 (by decide) (by decide))]
  have hpos' : 0 < 56 * h'.cap.toNat := by
    have : h'.cap.toNat ≠ 0 := fun he => hcap0 (BitVec.eq_of_toNat_eq he)
    omega
  -- the new block's bytes: the runtime's, unmapped or the old block's
  have hnewb : ∀ t < 56 * h'.cap.toNat, ρ.own (h'.ptr + BitVec.ofNat 64 t) ∨
      (st1.data.dmem.get? (h'.ptr + BitVec.ofNat 64 t)).isNone ∨ InBlk (claimsW g0) (h'.ptr + BitVec.ofNat 64 t) := by
    intro t ht
    rcases hmv with he | hH
    · have hJW : (h'.ptr, 56 * h'.cap.toNat) ∈ claimsW g0 := by rw [← he]; exact List.mem_singleton_self _
      unfold NoWrap at hnwN
      have e := toNat_add_ofNat h'.ptr t (by omega)
      exact .inr (.inr ⟨_, hJW, show h'.ptr.toNat ≤ _ by omega, show _ < h'.ptr.toNat + 56 * h'.cap.toNat by omega⟩)
    · obtain ⟨-, -, hH⟩ := hH _ List.mem_cons_self
      exact (hH t ht).1.imp_right fun h => h.imp_right (inBlk_of_inRegions hCnw)
  -- a written block: none of the claims' block, and not the new one
  have hWC : ∀ x ∈ jpW g0, x ∉ claimsW g0 ∧ 0 < x.2 ∧ ∀ t < x.2, ¬ρ.own (x.1 + BitVec.ofNat 64 t) ∧
      (st1.data.dmem.get? (x.1 + BitVec.ofNat 64 t)).isSome ∧ ¬InBlk (claimsW g0) (x.1 + BitVec.ofNat 64 t) := by
    intro x hx
    have hxL : x ∈ jpW g0 ++ claimsW g0 ++ L1 := List.mem_append_left _ (List.mem_append_left _ hx)
    obtain ⟨hp, hnb, -⟩ := hB1.2 x hxL
    have hB2 : Blocks (widen a σ0) m0 ρ st1.data (jpW g0 ++ claimsW g0) :=
      ⟨hB1.1.sublist (List.sublist_append_left _ _), fun y hy => hB1.2 y (List.mem_append_left _ hy)⟩
    refine ⟨fun hxC => ?_, hp, fun t ht => ⟨(hnb.2.2 t ht).2, hnb.1 t ht, fun hc =>
      hB2.not_left hc (inBlk_of hx hnb.2.1 ht)⟩⟩
    exact hB2.not_left (inBlk_of hxC hnb.2.1 hp) (inBlk_of hx hnb.2.1 hp)
  have hnd : (jpW g' ++ claimsW g').Nodup := by
    rw [hjw', hcw']
    refine List.nodup_append.2 ⟨nodup_of_apart (hB1.1.sublist ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _))) (fun x hx => (hWC x hx).2.1), List.nodup_singleton _, fun x hx y hy he => ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    obtain ⟨-, hp, hb⟩ := hWC x hx
    rw [he] at hb hp
    obtain ⟨h1, h2, h3⟩ := hb 0 hp
    rcases hnewb 0 hp with hc | hc | hc
    · exact h1 hc
    · rw [Option.isNone_iff_eq_none.mp hc] at h2; cases h2
    · exact h3 hc
  have hlt : (g 36).toNat < h'.cap.toNat := by rw [hcap', hfull]; omega
  refine PSideG.call h hSr (by omega) hPI hin1 hag1 hdf2.2 hrsp1 hpost (X := claimsW g0) (W' := jpW) (C' := claimsW)
    (fun x hx => List.mem_append_right _ hx)
    (fun q hq => (hGs q hq).imp_left fun hq => by
      obtain ⟨t, ht, rfl⟩ := hinR q hq
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact frame_scr h hS (by omega))
    (fun q hq ho => (hGs q hq).resolve_left fun hq' => hno q ⟨_, List.mem_singleton_self _, hq'⟩ ho)
    (fun x hx hxX => by rw [hlive]; exact List.mem_append_right _ (mem_foldl_erase hxX hx)) hnd ?_
    (fun i _ h1 h2 _ => gne i h1 h2) ?_ ?_
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [hjw'] at hx
      exact .inl ⟨List.mem_append_left _ hx, (hWC x hx).1⟩
    · rw [hcw', List.mem_singleton] at hx
      subst hx
      exact .inr ⟨hpos', (hbl' _ List.mem_cons_self).1, hnewb⟩
  · intro cs L hB hK hC
    have hLk : ∀ q, InBlk L q → st2.data.dmem.get? q = st1.data.dmem.get? q := fun q hq =>
      hK q hq.right (hB.right_mid.not_left (W := claimsW g0) hq)
    have hnwL : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => hB.nw x (List.mem_append_right _ hx)
    have hlen : (g 36).toNat = cs.length := by rw [← g0lo 36 (by decide)]; exact hC.1
    refine ClaimsInP.move hnwL hLk hC ?_ (gne 36 (by decide) (by decide)) ?_ ?_ ?_
    · rw [g35, h35, h34]; exact hby
    · rw [g34, h34]; omega
    · rw [hcw']
      exact .inr ⟨_, List.mem_cons_self, by rw [g35], by rw [g35]; dsimp only; omega⟩
    · intro h0'; rw [g34] at h0'; exact absurd h0' hcap0
  · intro r cs L _ hB hK hq
    have hB2 : Blocks (widen a σ0) m0 ρ st1.data (jpW g0 ++ claimsW g0) :=
      ⟨hB.1.sublist (List.sublist_append_left _ _), fun y hy => hB.2 y (List.mem_append_left _ hy)⟩
    have hsub : ∀ x ∈ jpW g0 ++ L, x ∈ jpW g0 ++ claimsW g0 ++ L := fun x hx =>
      (List.mem_append.mp hx).elim (fun hx => List.mem_append_left _ (List.mem_append_left _ hx))
        (List.mem_append_right _)
    have hKx : ∀ q, InBlk (jpW g0 ++ L) q → st2.data.dmem.get? q = st1.data.dmem.get? q := fun q hq =>
      hK q (InBlk.mono hsub hq) fun hc => by
        obtain ⟨y, hy, h1, h2⟩ := hq
        rcases List.mem_append.mp hy with hy | hy
        · exact hB2.not_left hc ⟨y, hy, h1, h2⟩
        · exact hB.right_mid.not_left ⟨y, hy, h1, h2⟩ hc
    obtain ⟨hJ, hpt⟩ := JpF.frame (fun x hx => hB.nw x (hsub x hx)) hKx hq
    refine ⟨⟨JmF.ghosts hs (fun i h1 _ _ => gne i (by omega) (by omega)) hJ, ?_⟩, ?_⟩
    · unfold PtF at hpt ⊢
      rw [gne 141 (by decide) (by decide), gne 147 (by decide) (by decide)]
      exact hpt
    · rw [gne 36 (by decide) (by decide), g0lo 36 (by decide), g34]; exact hlt

end

end

end ProverAsm.Bus.X64.Balance.Decompose
