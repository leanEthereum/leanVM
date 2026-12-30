module

public import NativeRustcVmArm.Sumcheck.QueryOpenings.Frame
import NativeRustcVmArm.Sumcheck.InsD.Arith
import NativeRustcVmArm.Sumcheck.RowsLeaf.Base
import NativeRustcVm.Transcript.Bytes
import NativeRustcVm.Transcript.Update
import NativeVm.Equiv.Opening

/-! Read all opened rows as one token from the proof's back cursor, then build their descriptor. -/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateQueryOpenings
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeVm.Transcript (sortD)
open NativeRustcVm (Region WordAt WordsAt)

public section

/-- The selected root and the stable registers at the end of position sorting. -/
structure RowsStart (m0 : MachineData) (root : RootW) (d : MachineData) : Prop where
  x19 : d.regs.X19.toBitVec = result m0
  x20 : d.regs.X20.toBitVec = merkle m0
  x21 : d.regs.X21.toBitVec = transcript m0
  x23 : d.regs.X23.toNat = root.width
  x26 : d.regs.X26 = root.digest[0]
  x27 : d.regs.X27 = root.digest[1]
  x28 : d.regs.X28 = root.digest[2]
  x29 : d.regs.X29.toNat = root.height
  digest : WordAt d.dmem (off (fb m0) 32) root.digest[3]

/-- The row descriptor, the advanced transcript, and the inputs to the leaf loop. -/
structure RowsReady (a : Region) (m0 : MachineData) (root : RootW) (sr : TState) (rws : RowsW)
    (d : MachineData) : Prop where
  body : BodyAt m0 d
  ts : TStateAt d.dmem (transcript m0) a sr
  rows : RowsAt d.dmem (off (fb m0) 40) a (merkle m0) rws
  digest : WordsAt d.dmem (off (fb m0) 8) [root.digest[2], root.digest[1], root.digest[0], root.digest[3]]
  x19 : d.regs.X19.toBitVec = result m0
  x20 : d.regs.X20.toBitVec = merkle m0
  x21 : d.regs.X21.toBitVec = transcript m0
  x22 : d.regs.X22.toNat = rws.positions.size
  x23 : d.regs.X23.toNat = root.width
  x24 : d.regs.X24.toNat = 8 * root.width
  x25 : d.regs.X25.toBitVec = off (merkle m0) 1784
  x29 : d.regs.X29.toNat = root.height
  width : root.width = rws.width

private abbrev positions (Q : Array UInt64) := sortD Q.toList
private abbrev nbytes (root : RootW) (Q : Array UInt64) := 8 * root.width * (positions Q).length
private abbrev rowSize : Sym := .un (.ubfm 61 60) .W64 (.reg .X23)
private abbrev readLen : Sym := .bin .sub .W64 (.reg .X10) (.reg .X8)
private abbrev rowPtr : Sym := .bin .add .W64 (.reg .X9) (.reg .X10)
private def rootRegs : List XReg := [.X19, .X20, .X21, .X23, .X26, .X27, .X28, .X29]

private theorem RowsStart.keep {m0 d d' : MachineData} {root : RootW} (h : RowsStart m0 root d)
    (hr : ∀ r ∈ rootRegs, d'.regs.getXReg r = d.regs.getXReg r)
    (hd : WordAt d'.dmem (off (fb m0) 32) root.digest[3]) :
    RowsStart m0 root d' := by
  have h19 : d'.regs.X19 = d.regs.X19 := hr .X19 (by simp [rootRegs])
  have h20 : d'.regs.X20 = d.regs.X20 := hr .X20 (by simp [rootRegs])
  have h21 : d'.regs.X21 = d.regs.X21 := hr .X21 (by simp [rootRegs])
  have h23 : d'.regs.X23 = d.regs.X23 := hr .X23 (by simp [rootRegs])
  have h26 : d'.regs.X26 = d.regs.X26 := hr .X26 (by simp [rootRegs])
  have h27 : d'.regs.X27 = d.regs.X27 := hr .X27 (by simp [rootRegs])
  have h28 : d'.regs.X28 = d.regs.X28 := hr .X28 (by simp [rootRegs])
  have h29 : d'.regs.X29 = d.regs.X29 := hr .X29 (by simp [rootRegs])
  exact ⟨h19 ▸ h.x19, h20 ▸ h.x20, h21 ▸ h.x21, h23 ▸ h.x23, h26 ▸ h.x26, h27 ▸ h.x27, h28 ▸ h.x28,
    h29 ▸ h.x29, hd⟩

private theorem bodyRead {m0 d d' : MachineData} (h : BodyAt m0 d)
    (hsp : d'.regs.SP = d.regs.SP) (hd : d'.dmem = d.dmem) : BodyAt m0 d' := by
  refine ⟨⟨hsp ▸ h.frame.sp, fun p hp ↦ hd ▸ h.frame.slot p hp, hd ▸ h.frame.kept, ?_⟩, hd ▸ h.same⟩
  intro r hr hn
  have hcontra : ∀ r : XReg, calleeSaved r = true → slots.any (·.2 == r) = true := by
    intro r
    cases r <;> decide
  rw [hcontra r hr] at hn
  cases hn

private theorem wordBits (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, UInt64.toNat_toBitVec, Nat.mod_eq_of_lt x.toNat_lt]

private theorem bvNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem proofLen_lt {d : DataMem} {t : BitVec 64} {a : Region} {s : TState}
    (h : TStateAt d t a s) : s.proof.length < 2 ^ 64 := by
  obtain ⟨q, -, -, -, -, hq⟩ := h.proof
  have he := h.proof_end
  rcases Nat.eq_zero_or_pos s.proof.length with h0 | h0
  · omega
  · have := (hq h0).2; omega

private theorem addProofBytes {d d' : DataMem} {a : Region} {q : BitVec 64} {bs : List UInt8}
    {W : BitVec 64 → Prop} (h : NativeRustcVm.BytesAt d q bs) (ha : InArea a q bs.length)
    (hn : NativeRustcVm.NoWrap a.addr a.size) (hs : NativeRustcVm.SameOutside d d' W)
    (hW : ∀ x, W x → ¬ NativeRustcVm.InRange a.addr a.size x) : NativeRustcVm.BytesAt d' q bs := by
  refine bytesAt_congr h fun i hi ↦ hs _ fun hx ↦ hW _ hx ?_
  obtain ⟨hlo, hhi⟩ := ha (by omega)
  have hn' : a.addr.toNat + a.size ≤ 2 ^ 64 := hn
  rw [inRange_iff' hn, show q + BitVec.ofNat 64 i = off q i from rfl, toNat_off (by omega)]
  omega

private theorem keepPositions {d d' : DataMem} {b m : BitVec 64} {N : Nat} {ps : List UInt64}
    (h : PositionsAt d m ps) (hb : NativeRustcVm.NoWrap b N) (hm : NativeRustcVm.NoWrap m merkleBytes)
    (hap : NativeRustcVm.Apart b N m merkleBytes) {W : Nat → Prop}
    (hs : NativeRustcVm.SameOutside d d' (fun q ↦ Touch b N W q ∨ False)) : PositionsAt d' m ps := by
  refine ⟨h.1, ?_⟩
  have hp : WordsAt d (off m 0) ps := by rw [off_zero]; exact h.2
  have hpLen : (ps.flatMap NativeRustcVm.wordBytes).length ≤ merkleBytes := by
    rw [length_flatMap_wordBytes]
    exact (Nat.mul_le_mul_left 8 h.1).trans (by decide)
  have hk := bytesAt_keep_ext hb hm hap (fun _ hf ↦ hf.elim) hs (o := 0)
    (bs := ps.flatMap NativeRustcVm.wordBytes) (by rwa [Nat.zero_add]) hp
  rw [off_zero] at hk
  exact hk

variable [Host] {k : Nat} {a : Region} {s : TState} {Q : Array UInt64} {m0 : MachineData} {root : RootW}

private theorem keptRegs {env : Env} {d d' : MachineData} {S S' : SState} {rs : List XReg}
    (hm : Match env S d) (hm' : Match env S' d') (hk : NativeRustcVmArm.Top.keepsRegs S S' rs = true) :
    ∀ r ∈ rs, d'.regs.getXReg r = d.regs.getXReg r := by
  simp only [NativeRustcVmArm.Top.keepsRegs, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hk
  intro r hr
  obtain ⟨hs, he⟩ := hk.1 r hr
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
  exact Match.reg_eq hm hm' hv (he.trans hv)

private theorem rowShift {env : Env} {d : MachineData} {rs : List (BitVec 64 × Nat)}
    (he : env = Env.ofMachine d rs) (h : RowsStart m0 root d) :
    rowSize.eval env = BitVec.ofNat 64 (8 * root.width) := by
  subst env
  simp only [Sym.eval, Env.ofMachine_regs, NativeRustcVmArm.Sumcheck.RowsLeaf.lsl3]
  exact congrArg (fun n ↦ BitVec.ofNat 64 (8 * n)) h.x23

omit [Host] in
private theorem highMulZero {x y : BitVec 64} (h : x.toNat * y.toNat < 2 ^ 64) :
    BinOp.apply .umulh .W64 x y = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [NativeRustcVmArm.Sumcheck.InsD.umulh_toNat, Nat.div_eq_of_lt h]
  rfl

private theorem enterRows (hp : Placed code k) {st : MachineState} (hbody : BodyAt m0 st.data)
    (h : RowsStart m0 root st.data) (hb : nbytes root Q < 2 ^ 64) (hr : 8 * root.width < 2 ^ 64)
    (hpc : (st.pc = Host.addrOf (k + b7Offset) ∧ st.data.regs.X22.toNat = (positions Q).length) ∨
      (st.pc = Host.addrOf (k + b9Offset) ∧ (positions Q).length = 0))
    (P : MachineState → Prop)
    (cont : ∀ u, u.pc = Host.addrOf (k + b10Offset) → BodyAt m0 u.data → RowsStart m0 root u.data →
      u.data.dmem = st.data.dmem → u.data.regs.X24.toBitVec = BitVec.ofNat 64 (8 * root.width) →
      u.data.regs.X22.toNat = (positions Q).length → Eventually (step1 Host.exe) P u) :
    Eventually (step1 Host.exe) P st := by
  let env := Env.ofMachine st.data []
  have hwf : env.WF := Env.wf_nil _
  have hm : Match env regsS st.data := match_ofMachine trivial rfl trivial trivial trivial trivial
  have hshift := rowShift (env := env) rfl h
  rcases hpc with ⟨hpc, hn⟩ | ⟨hpc, hn⟩
  · refine exec_at (infix_of b7_in_code (by simp [b7]) hp) run_b7 hwf hpc hm fun u hu hpu ↦ ?_
    have hd := hu.dmem_eq hwf rfl
    have hb' := bodyRead hbody (Match.sp_eq hm hu rfl) hd
    have hstart := h.keep (keptRegs hm hu (rs := rootRegs) (by decide)) (hd ▸ h.digest)
    have hhi : (Sym.bin .umulh .W64 rowSize (.reg .X22)).eval env = 0 := by
      refine highMulZero ?_
      have hn' : (env.regs .X22).toNat = (positions Q).length := by
        rw [show env.regs .X22 = st.data.regs.X22.toBitVec from rfl, UInt64.toNat_toBitVec, hn]
      rw [hshift, bvNat hr]
      change 8 * root.width * (env.regs .X22).toNat < 2 ^ 64
      rwa [hn']
    have hc : (SBool.cmp .eq .W64 (.lit 0) (.bin .umulh .W64 rowSize (.reg .X22))).eval env = true := by
      simp only [SBool.eval, CmpOp.apply, low_W64, hhi]
      rfl
    simp only [PcOk, hc, ↓reduceIte] at hpu
    have hnext : u.pc = Host.addrOf (k + b10Offset) := hpu.trans (hp.label label_8_at)
    have hx22 : u.data.regs.X22 = st.data.regs.X22 := Match.reg_eq hm hu (r := .X22) (v := .reg .X22) rfl rfl
    exact cont u hnext hb' hstart hd ((hu.regs .X24 rowSize rfl).trans hshift) (hx22 ▸ hn)
  · refine exec_at (infix_of b9_in_code (by simp [b9]) hp) run_b9 hwf hpc hm fun u hu hpu ↦ ?_
    have hd := hu.dmem_eq hwf rfl
    have hb' := bodyRead hbody (Match.sp_eq hm hu rfl) hd
    have hstart := h.keep (keptRegs hm hu (rs := rootRegs) (by decide)) (hd ▸ h.digest)
    have hhi : (Sym.bin .umulh .W64 rowSize (.lit 0)).eval env = 0 := by
      apply highMulZero
      rw [show ((Sym.lit 0).eval env).toNat = 0 from rfl, Nat.mul_zero]
      decide
    have hc : (SBool.cmp .eq .W64 (.lit 0) (.bin .umulh .W64 rowSize (.lit 0))).not.eval env =
        false := by
      simp only [SBool.eval, CmpOp.apply, low_W64, hhi]
      rfl
    simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b9_next] at hpu
    have hz : u.data.regs.X22 = 0 := UInt64.toBitVec_inj.mp (hu.regs .X22 (.lit 0) rfl)
    exact cont u hpu hb' hstart hd ((hu.regs .X24 rowSize rfl).trans hshift) (by rw [hz, hn]; rfl)

omit [Host] in
private theorem tailRun (hroot : s.roots[m0.regs.X2.toNat]? = some root)
    (hlen : nbytes root Q ≤ s.proof.length) :
    (queryOpenings m0.regs.X2.toNat Q).run s =
      let rows := rowsOf root (positions Q) (s.proof.drop (s.proof.length - nbytes root Q))
      (do
        let top ← climbLevels root.height (leavesOf rows)
        require (top.all (·.digest == root.digest))
        pure rows).run { s with proof := s.proof.take (s.proof.length - nbytes root Q) } := by
  rw [NativeVm.Equiv.queryOpenings_run, hroot]
  simp only [↓reduceIte, hlen, leavesOf, rowsOf, List.toList_toArray, StateT.run_bind,
    Option.bind_eq_bind]
  generalize (climbLevels root.height _).run _ = r
  cases r with
  | none => rfl
  | some p =>
    obtain ⟨ns, u⟩ := p
    cases h : ns.all (·.digest == root.digest) <;> simp only [Option.bind_some, h, Bool.false_eq_true,
      ↓reduceIte, require] <;> rfl

/-- A short back read rejects; otherwise the row descriptor and the advanced transcript are ready
for the leaf loop (`b13`) or for the climb directly (`b16`). -/
theorem rows_spec (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    (hroot : s.roots[m0.regs.X2.toNat]? = some root) (hwidth : root.width ≤ maxLeafWords)
    {st : MachineState}
    (hpc : (st.pc = Host.addrOf (k + b7Offset) ∧ st.data.regs.X22.toNat = (sortD Q.toList).length) ∨
      (st.pc = Host.addrOf (k + b9Offset) ∧ (sortD Q.toList).length = 0))
    (hbody : BodyAt m0 st.data) (hts : TStateAt st.data.dmem (transcript m0) a s)
    (hpos : PositionsAt st.data.dmem (merkle m0) (sortD Q.toList)) (hstart : RowsStart m0 root st.data)
    (reject : ∀ u, u.pc = Host.addrOf (k + b23Offset) → BodyAt m0 u.data →
      u.data.regs.X19.toBitVec = result m0 → (queryOpenings m0.regs.X2.toNat Q).run s = none →
      Eventually (step1 Host.exe) (Fin a s Q m0) u)
    (cont : ∀ u sr rows, RowsReady a m0 root sr rows u.data →
      ((u.pc = Host.addrOf (k + b13Offset) ∧ rows.positions.size ≠ 0) ∨
        (u.pc = Host.addrOf (k + b16Offset) ∧ rows.positions.size = 0)) →
      (queryOpenings m0.regs.X2.toNat Q).run s =
        (do
          let top ← climbLevels root.height (leavesOf rows)
          require (top.all (·.digest == root.digest))
          pure rows).run sr → Eventually (step1 Host.exe) (Fin a s Q m0) u) :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  have hcount : (positions Q).length ≤ 223 := hpos.1
  have hw64 : root.width ≤ 64 := hwidth
  have hsize : 8 * root.width ≤ 512 := by omega
  have hbytes : nbytes root Q < 2 ^ 64 :=
    (Nat.mul_le_mul hsize hcount).trans_lt (by decide)
  have hrowSize : 8 * root.width < 2 ^ 64 := by omega
  have hlen := proofLen_lt hts
  have hTn : NativeRustcVm.NoWrap (transcript m0) tstateBytes := hts.footprint.1.2
  have hAn : NativeRustcVm.NoWrap a.addr a.size := hts.footprint.2.1.2
  have hTA := hts.footprint.2.2
  have hFn := frame_no_wrap hpre
  have hM := pre_merkle hpre
  have hTF := apart_frame (pre_state_ok hpre).1 hpre.1.2.1 frame_le
  have hAF := apart_frame (pre_state_ok hpre).2.1 hpre.1.2.1 frame_le
  have hMF := apart_frame hM.2.2.2.2.1 hpre.1.2.1 frame_le
  have hTenv (d : MachineData) (hd : BodyAt m0 d) : (Env.ofMachine d [(transcript m0, 728)]).WF :=
    Env.wf_of ⟨⟨Mapped.keeps (pre_tstate hpre).footprint.1.1 hd.frame.kept, hTn⟩, trivial⟩
      (List.pairwise_singleton _ _)
  refine enterRows hp hbody hstart hbytes hrowSize hpc _ fun u hpu hbu hru hdu hx24 hx22 ↦ ?_
  let env := Env.ofMachine u.data [(transcript m0, 728)]
  have hwf : env.WF := hTenv u.data hbu
  have hm : Match env rowsS u.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨known_ptr rfl hru.x21, trivial⟩ trivial trivial trivial
  have htU : TStateAt u.data.dmem (transcript m0) a s := hdu ▸ hts
  obtain ⟨q, hq0, hqw, hlw, hqb, hqa⟩ := htU.proof
  rw [off_off] at hlw
  have hload : env.load 0 376 8 = BitVec.ofNat 64 s.proof.length := load_ofMachine rfl hlw
  let bytesSym : Sym := .bin .mul .W64 (.reg .X24) (.reg .X22)
  have hmul : bytesSym.eval env = BitVec.ofNat 64 (nbytes root Q) := by
    have h22 : env.regs .X22 = BitVec.ofNat 64 (positions Q).length := by
      rw [← hx22]; exact (wordBits _).symm
    simp only [bytesSym, Sym.eval, BinOp.apply, low_W64, ext_W64, show env.regs .X24 = _ from hx24, h22]
    rw [← BitVec.ofNat_mul]
  refine exec_at (infix_of b10_in_code (by simp [b10]) hp) run_b10 hwf hpu hm fun v hv hpv ↦ ?_
  have hdv : v.data.dmem = u.data.dmem := hv.dmem_eq hwf rfl
  have hbv := bodyRead hbu (Match.sp_eq hm hv rfl) hdv
  have hrv := hru.keep (keptRegs hm hv (rs := rootRegs) (by decide)) (hdv ▸ hru.digest)
  have hc : (SBool.cmp .ult .W64 (.load 0 376 8) bytesSym).eval env =
      decide (s.proof.length < nbytes root Q) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, hmul, Sym.eval, hload, BitVec.ult,
      bvNat hlen, bvNat hbytes]
  simp only [PcOk, ← show bytesSym = .bin .mul .W64 (.reg .X24) (.reg .X22) from rfl, hc] at hpv
  by_cases hshort : s.proof.length < nbytes root Q
  · simp only [hshort, decide_true, ↓reduceIte] at hpv
    refine reject v (hpv.trans (hp.label label_19_at)) hbv hrv.x19 ?_
    rw [NativeVm.Equiv.queryOpenings_run, hroot]
    simp only [↓reduceIte, Nat.not_le.mpr hshort]
  have hle : nbytes root Q ≤ s.proof.length := Nat.le_of_not_gt hshort
  simp only [hshort, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b10_next] at hpv
  have h8v : v.data.regs.X8.toBitVec = BitVec.ofNat 64 (nbytes root Q) := (hv.regs .X8 bytesSym rfl).trans hmul
  have h10v : v.data.regs.X10.toBitVec = BitVec.ofNat 64 s.proof.length :=
    (hv.regs .X10 (.load 0 376 8) rfl).trans hload
  have hx22v : v.data.regs.X22 = u.data.regs.X22 := Match.reg_eq hm hv (r := .X22) (v := .reg .X22) rfl rfl
  have h22v : v.data.regs.X22.toNat = (positions Q).length := hx22v ▸ hx22
  have hx24v : v.data.regs.X24 = u.data.regs.X24 := Match.reg_eq hm hv (r := .X24) (v := .reg .X24) rfl rfl
  have h24v : v.data.regs.X24.toBitVec = BitVec.ofNat 64 (8 * root.width) := hx24v ▸ hx24
  let env' := Env.ofMachine v.data [(transcript m0, 728)]
  have hwf' : env'.WF := hTenv v.data hbv
  have hm' : Match env' rowsS v.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨known_ptr rfl hrv.x21, trivial⟩ trivial trivial trivial
  have hpLen : readLen.eval env' = BitVec.ofNat 64 (s.proof.length - nbytes root Q) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, show env'.regs .X10 = _ from h10v,
      show env'.regs .X8 = _ from h8v]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bvNat hlen, bvNat hbytes,
      bvNat (by omega : s.proof.length - nbytes root Q < 2 ^ 64)]
    change (2 ^ 64 - nbytes root Q + s.proof.length) % (2 ^ 64) = s.proof.length - nbytes root Q
    omega
  have h22bits : env'.regs .X22 = BitVec.ofNat 64 (positions Q).length := by
    rw [← h22v]; exact (wordBits _).symm
  let overCap := (SBool.cmp .ult .W64 (.reg .X22) (.lit 223)).not.and
    (SBool.cmp .eq .W64 (.reg .X22) (.lit 223)).not
  have hcap : overCap.eval env' = false := by
    simp only [overCap, SBool.eval, Sym.eval, CmpOp.apply, low_W64, h22bits]
    by_cases hlt : (positions Q).length < 223
    · have hlt' : (BitVec.ofNat 64 (positions Q).length).ult 223#64 = true := by
        simp only [BitVec.ult, decide_eq_true_eq, bvNat (by omega : (positions Q).length < 2 ^ 64)]
        exact hlt
      rw [hlt']; rfl
    · rw [show (positions Q).length = 223 by omega]; rfl
  refine exec_at (infix_of b11_in_code (by simp [b11]) hp) run_b11 hwf' hpv hm' fun w hw hpw ↦ ?_
  simp only [PcOk, Nat.add_assoc, b11_next] at hpw
  have hpw' : w.pc = Host.addrOf (k + b12Offset) := by
    change w.pc = (if overCap.eval env' then Labels.label label_19 else Host.addrOf (k + b12Offset)) at hpw
    simpa only [hcap, Bool.false_eq_true, ↓reduceIte] using hpw
  have hs11 : NativeRustcVm.SameOutside v.data.dmem w.data.dmem
      (fun p ↦ Touch (transcript m0) tstateBytes (fun j ↦ 376 ≤ j ∧ j < 384) p ∨ False) :=
    sameOutside_touch hwf' hw (r := 0) rfl (by decide) (by decide)
  have htag11 : ∀ p, (Touch (transcript m0) tstateBytes (fun j ↦ 376 ≤ j ∧ j < 384) p ∨ False) →
      NativeRustcVm.InRange (transcript m0) tstateBytes p := fun p hp' ↦
    hp'.elim (inRange_of_touch hTn) False.elim
  have hsave := Match.saved hm' hw hwf' rfl (by decide)
  have hbw : BodyAt m0 w.data :=
    ⟨hbv.frame.call hsave hs11 (fun p hp' ↦ not_inRange_of_apart hTF hTn hFn (htag11 p hp')) hFn slots_le,
      fun p hp' ↦ (hs11 p (fun h ↦ hp' (Or.inl (htag11 p h)))).trans (hbv.same p hp')⟩
  have hdigestW : WordAt w.data.dmem (off (fb m0) 32) root.digest[3] :=
    bytesAt_keep_ext hTn hFn hTF (fun _ hf ↦ hf.elim) hs11
      (by rw [length_wordBytes]; decide) hrv.digest
  have hrw := hrv.keep (keptRegs hm' hw (rs := rootRegs) (by decide)) hdigestW
  have hposV : PositionsAt v.data.dmem (merkle m0) (positions Q) := by rw [hdv, hdu]; exact hpos
  have hposW := keepPositions hposV hTn hM.2.1 hM.2.2.1.symm hs11
  have hqwW : WordAt w.data.dmem (off (transcript m0) 368) (UInt64.ofBitVec q) :=
    bytesAt_keep hTn (fun _ hf ↦ hf.elim) hs11 (by rw [length_wordBytes]; decide) (fun i hi hi' ↦ by
      rw [length_wordBytes] at hi
      omega) (hdv ▸ hqw)
  have hqbV : NativeRustcVm.BytesAt v.data.dmem q s.proof := hdv ▸ hqb
  have hqbW := addProofBytes hqbV hqa hAn hs11 fun p hp' ↦
    not_inRange_of_apart hTA hTn hAn (htag11 p hp')
  let cursor := s.proof.length - nbytes root Q
  let sr : TState := { s with proof := s.proof.take cursor }
  have htake : (s.proof.take cursor).length = cursor := by rw [List.length_take, Nat.min_eq_left (by omega)]
  have hwriteLen := wordAt_write hw (r := 0) (o := 376) rfl (by decide) (v := readLen) (by decide)
  have hsliceW : SliceAt w.data.dmem (off (transcript m0) 368) a (s.proof.take cursor) := by
    refine ⟨q, hq0, hqwW, ?_, bytesAt_take hqbW cursor, ?_⟩
    · rw [off_off, htake]
      rw [hpLen] at hwriteLen
      exact hwriteLen
    · intro h0
      rw [htake] at h0 ⊢
      have := hqa (by omega : 0 < s.proof.length)
      omega
  have htsW : TStateAt w.data.dmem (transcript m0) a sr :=
    (hdv ▸ htU).with_proof hsave.2.2 (R := fun _ ↦ False) (fun _ hf ↦ hf.elim)
      (hs11.mono fun _ h ↦ h.elim (fun ⟨j, hj, hj', eq⟩ ↦ Or.inl ⟨j, hj, ⟨by omega, hj'.2⟩, eq⟩) Or.inr) hsliceW
  have hx22w : w.data.regs.X22 = v.data.regs.X22 := Match.reg_eq hm' hw (r := .X22) (v := .reg .X22) rfl rfl
  have h22w : w.data.regs.X22.toNat = (positions Q).length := hx22w ▸ h22v
  have hx24w : w.data.regs.X24 = v.data.regs.X24 := Match.reg_eq hm' hw (r := .X24) (v := .reg .X24) rfl rfl
  have h24w : w.data.regs.X24.toBitVec = BitVec.ofNat 64 (8 * root.width) := hx24w ▸ h24v
  have hx8w : w.data.regs.X8 = v.data.regs.X8 := Match.reg_eq hm' hw (r := .X8) (v := .reg .X8) rfl rfl
  have h8w : w.data.regs.X8.toBitVec = BitVec.ofNat 64 (nbytes root Q) := hx8w ▸ h8v
  have h9w : w.data.regs.X9.toBitVec = q :=
    (hw.regs .X9 (.load 0 368 8) rfl).trans (load_ofMachine rfl (hdv ▸ hqw))
  have h10w : w.data.regs.X10.toBitVec = BitVec.ofNat 64 cursor := (hw.regs .X10 readLen rfl).trans hpLen
  let ef := frameEnv m0 w.data frameBytes []
  have hwff : ef.WF := Env.wf_of ⟨⟨frame_mapped_at hpre hbw, hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmf : Match ef frameS w.data := match_ofMachine
    ⟨rfl, fun _ ↦ frame_aligned hpre.1 frame_le (by decide), trivial⟩
    (hbw.frame.sp.trans (eval_ptr (i := 0) rfl).symm) trivial trivial trivial trivial
  refine exec_at (infix_of b12_in_code (by simp [b12]) hp) run_b12 hwff hpw' hmf fun z hz hpz ↦ ?_
  have hmem12 : ∀ v ∈ (after b12 frameS).mem, v.r = 0 ∧ v.off + v.n ≤ 208 ∧
      (8 ≤ v.off ∧ v.off + v.n ≤ 32 ∨ 40 ≤ v.off ∧ v.off + v.n ≤ 80) := by decide +kernel
  rw [after_eq run_b12] at hmem12
  let Fwrite := fun j : Nat ↦ 8 ≤ j ∧ j < 32 ∨ 40 ≤ j ∧ j < 80
  have hs12 : NativeRustcVm.SameOutside w.data.dmem z.data.dmem
      (fun p ↦ Touch (fb m0) frameBytes Fwrite p ∨ False) := fun p hp' ↦
    hz.get?_mem0 hwff fun hp'' ↦ hp' (Or.inl (touch_of_written_W hwff (r := 0) rfl
      (fun v hv' ↦ by
        obtain ⟨ha', hb', hc'⟩ := hmem12 v hv'
        exact ⟨ha', hb', fun j hj hj' ↦ by unfold Fwrite; omega⟩) hp''))
  have htag12 : ∀ p, (Touch (fb m0) frameBytes Fwrite p ∨ False) → NativeRustcVm.InRange (fb m0) frameBytes p :=
    fun p hp' ↦ hp'.elim (inRange_of_touch hFn) False.elim
  have hbz : BodyAt m0 z.data := ⟨hbw.frame.of_block hwff hz (by decide +kernel) slots_le,
    fun p hp' ↦ (hs12 p (fun h ↦ hp' (frame_work hpre (htag12 p h)))).trans (hbw.same p hp')⟩
  have htsZ := htsW.frame (hz.kept hwff) (fun p hp' ↦
    ⟨fun ht ↦ not_inRange_of_apart hTF hTn hFn ht (htag12 p hp'),
      fun ha ↦ not_inRange_of_apart hAF hAn hFn ha (htag12 p hp')⟩) hs12
  have hqbZ := addProofBytes hqbW hqa hAn hs12 fun p hp' ha ↦
    not_inRange_of_apart hAF hAn hFn ha (htag12 p hp')
  have hposZ := keepPositions hposW hFn hM.2.1 hMF.symm hs12
  have hd3 : WordAt z.data.dmem (off (fb m0) 32) root.digest[3] :=
    bytesAt_keep hFn (fun _ hf ↦ hf.elim) hs12 (by rw [length_wordBytes]; decide) (fun i hi hi' ↦ by
      rw [length_wordBytes] at hi
      unfold Fwrite at hi'
      omega) hdigestW
  have wr {o : Nat} (ho : o + 8 ≤ frameBytes) {v : Sym} {val : UInt64}
      (hwrite : ∀ i < 8, findWrite 0 (o + i) (after b12 frameS).mem = some (v, i))
      (he : v.eval ef = val.toBitVec) :
      WordAt z.data.dmem (off (fb m0) o) val := by
    rw [after_eq run_b12] at hwrite
    have hword := wordAt_write hz (r := 0) (o := o) rfl ho hwrite
    rw [he] at hword
    exact hword
  let p := off q cursor
  have hpn : p.toNat = q.toNat + cursor := toNat_off (by
    rcases Nat.eq_zero_or_pos s.proof.length with h0 | h0
    · have := q.isLt; omega
    · have := (hqa h0).2; have := htU.proof_end; omega)
  have hpn0 : p ≠ 0 := by
    intro hp'
    have h0 : p.toNat = 0 := by rw [hp']; rfl
    have hqN : q.toNat ≠ 0 := fun h' ↦ hq0 (BitVec.eq_of_toNat_eq h')
    omega
  have hdl : (s.proof.drop cursor).length = nbytes root Q := by
    rw [List.length_drop]
    show s.proof.length - (s.proof.length - nbytes root Q) = _
    omega
  let rows := rowsOf root (positions Q) (s.proof.drop cursor)
  have hre : rows.positions.size = (positions Q).length := List.size_toArray
  have hrows : RowsAt z.data.dmem (off (fb m0) 40) a (merkle m0) rows := by
    refine ⟨⟨p, hpn0, ?_, ?_, bytesAt_drop hqbZ cursor, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine wr (o := 40) (by decide) (v := rowPtr) (by decide +kernel) ?_
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64,
        show ef.regs .X9 = _ from h9w, show ef.regs .X10 = _ from h10w]
      rfl
    · rw [off_off]
      exact wr (o := 48) (by decide) (v := .reg .X8) (by decide +kernel)
        (h8w.trans (congrArg (BitVec.ofNat 64) hdl.symm))
    · intro h0
      change 0 < (s.proof.drop cursor).length at h0
      rw [hdl] at h0
      have := hqa (by omega : 0 < s.proof.length)
      change a.addr.toNat ≤ p.toNat ∧ p.toNat + (s.proof.drop cursor).length ≤ a.addr.toNat + a.size
      rw [hpn, hdl]
      dsimp only [cursor]
      omega
    · rw [off_off]
      exact wr (o := 56) (by decide) (v := .reg .X20) (by decide +kernel) hrw.x20
    · rw [off_off]
      refine wr (o := 64) (by decide) (v := .reg .X22) (by decide +kernel) ?_
      exact (wordBits _).symm.trans (congrArg (BitVec.ofNat 64) (h22w.trans hre.symm))
    · simpa only [rows, rowsOf, List.toList_toArray] using hposZ
    · rw [off_off]
      refine wr (o := 72) (by decide) (v := .reg .X23) (by decide +kernel) ?_
      exact (wordBits _).symm.trans (congrArg (BitVec.ofNat 64) hrw.x23)
    · exact hwidth
    · change (s.proof.drop cursor).length = 8 * root.width * rows.positions.size
      rw [hdl, hre]
  have hd8 : WordAt z.data.dmem (off (fb m0) 8) root.digest[2] :=
    wr (o := 8) (by decide) (v := .reg .X28) (by decide +kernel) (congrArg UInt64.toBitVec hrw.x28)
  have hd16 : WordAt z.data.dmem (off (fb m0) 16) root.digest[1] :=
    wr (o := 16) (by decide) (v := .reg .X27) (by decide +kernel) (congrArg UInt64.toBitVec hrw.x27)
  have hd24 : WordAt z.data.dmem (off (fb m0) 24) root.digest[0] :=
    wr (o := 24) (by decide) (v := .reg .X26) (by decide +kernel) (congrArg UInt64.toBitVec hrw.x26)
  have hdZ : WordsAt z.data.dmem (off (fb m0) 8)
      [root.digest[2], root.digest[1], root.digest[0], root.digest[3]] := by
    refine wordsAt_cons.mpr ⟨hd8, wordsAt_cons.mpr ?_⟩
    rw [off_off]
    refine ⟨hd16, wordsAt_cons.mpr ?_⟩
    rw [off_off]
    refine ⟨hd24, wordsAt_cons.mpr ?_⟩
    rw [off_off]
    exact ⟨hd3, by simp [NativeRustcVm.WordsAt, NativeRustcVm.BytesAt]⟩
  have hx22z : z.data.regs.X22 = w.data.regs.X22 := Match.reg_eq hmf hz (r := .X22) (v := .reg .X22) rfl rfl
  have h22z : z.data.regs.X22.toNat = rows.positions.size := hx22z ▸ (h22w.trans hre.symm)
  have h25z : z.data.regs.X25.toBitVec = off (merkle m0) 1784 := by
    refine (hz.regs .X25 (.bin .add .W64 (.reg .X20) (.lit 1784)) rfl).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, show ef.regs .X20 = _ from hrw.x20]
  have hx24z : z.data.regs.X24 = w.data.regs.X24 := Match.reg_eq hmf hz (r := .X24) (v := .reg .X24) rfl rfl
  have h24z : z.data.regs.X24.toNat = 8 * root.width := by
    rw [hx24z, ← UInt64.toNat_toBitVec, h24w, bvNat hrowSize]
  have hkeep := keptRegs hmf hz (rs := [.X19, .X20, .X21, .X23, .X29]) (by decide +kernel)
  have hready : RowsReady a m0 root sr rows z.data :=
    ⟨hbz, htsZ, hrows, hdZ,
      (show z.data.regs.X19 = w.data.regs.X19 from hkeep .X19 (by simp)) ▸ hrw.x19,
      (show z.data.regs.X20 = w.data.regs.X20 from hkeep .X20 (by simp)) ▸ hrw.x20,
      (show z.data.regs.X21 = w.data.regs.X21 from hkeep .X21 (by simp)) ▸ hrw.x21, h22z,
      (show z.data.regs.X23 = w.data.regs.X23 from hkeep .X23 (by simp)) ▸ hrw.x23, h24z, h25z,
      (show z.data.regs.X29 = w.data.regs.X29 from hkeep .X29 (by simp)) ▸ hrw.x29, rfl⟩
  have hc12 : (SBool.cmp .eq .W64 (.reg .X22) (.lit 0)).eval ef = decide (rows.positions.size = 0) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
    change w.data.regs.X22.toBitVec.toNat = 0 ↔ rows.positions.size = 0
    rw [UInt64.toNat_toBitVec, h22w, hre]
  simp only [PcOk, hc12] at hpz
  refine cont z sr rows hready ?_ (tailRun hroot hle)
  by_cases hzero : rows.positions.size = 0
  · simp only [hzero, decide_true, ↓reduceIte] at hpz
    exact Or.inr ⟨hpz.trans (hp.label label_13_at), hzero⟩
  · simp only [hzero, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b12_next] at hpz
    exact Or.inl ⟨hpz, hzero⟩

end
end NativeRustcVmArm.Sumcheck.QueryOpenings
