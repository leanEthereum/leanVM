module

public import NativeRustcVmArm.Sumcheck.QueryOpenings.Frame
import NativeRustcVmArm.Sumcheck.InsD.Arith
import NativeRustcVmArm.Sumcheck.RowsLeaf.Base
import NativeRustcVm.Transcript.Bytes
import NativeRustcVm.Transcript.Update
import NativeVm.Equiv.Opening
public meta import NativeRustcVmArm.Transcript.FrameRun

/-! Read all opened rows as one token from the proof's back cursor, then build their descriptor. -/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateQueryOpenings
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeVm.Transcript (sortD)
open NativeRustcVm (Region WordAt WordsAt)

public section

/-- The selected root and the stable addresses at the end of position sorting. -/
structure RowsStart (m0 : MachineData) (root : RootW) (d : MachineData) : Prop where
  x19 : d.regs.X19.toBitVec = merkle m0
  x21 : d.regs.X21.toNat = root.width
  x23 : d.regs.X23.toNat = root.row
  x24 : d.regs.X24.toNat = root.width - root.row
  x25 : d.regs.X25 = root.digest[0]
  x27 : d.regs.X27.toNat = root.height
  x28 : d.regs.X28.toBitVec = result m0
  x29 : d.regs.X29.toBitVec = transcript m0
  digest : WordsAt d.dmem (off (fb m0) 8) [root.digest[3], root.digest[2], root.digest[1]]

/-- The row descriptor, the advanced transcript, and the inputs to the leaf loop. -/
structure RowsReady (a : Region) (m0 : MachineData) (root : RootW) (sr : TState) (rws : RowsW)
    (d : MachineData) : Prop where
  body : BodyAt m0 d
  ts : TStateAt d.dmem (transcript m0) a sr
  rows : RowsAt d.dmem (off (fb m0) 32) a (merkle m0) rws
  digest : WordsAt d.dmem (fb m0) [root.digest[0], root.digest[3], root.digest[2], root.digest[1]]
  x19 : d.regs.X19.toBitVec = merkle m0
  x20 : d.regs.X20.toNat = rws.positions.size
  x21 : d.regs.X21.toNat = root.width
  x23 : d.regs.X23.toBitVec = off (merkle m0) 1808
  x27 : d.regs.X27.toNat = root.height
  x28 : d.regs.X28.toBitVec = result m0
  x29 : d.regs.X29.toBitVec = transcript m0
  width : root.width = rws.zeros + rws.row

private abbrev positions (Q : Array UInt64) := sortD Q.toList
private abbrev nbytes (root : RootW) (Q : Array UInt64) := 8 * root.row * (positions Q).length
private abbrev rowSize : Sym := .un (.ubfm 61 60) .W64 (.reg .X23)
private abbrev readLen : Sym := .bin .sub .W64 (.reg .X11) (.reg .X8)
private abbrev rowPtr : Sym := .bin .add .W64 (.reg .X10) (.reg .X11)
private def rootRegs : List XReg := [.X19, .X21, .X23, .X24, .X25, .X27, .X28, .X29]

private theorem RowsStart.keep {m0 d d' : MachineData} {root : RootW} (h : RowsStart m0 root d)
    (hr : ∀ r ∈ rootRegs, d'.regs.getXReg r = d.regs.getXReg r)
    (hd : WordsAt d'.dmem (off (fb m0) 8) [root.digest[3], root.digest[2], root.digest[1]]) :
    RowsStart m0 root d' := by
  have h19 : d'.regs.X19 = d.regs.X19 := hr .X19 (by simp [rootRegs])
  have h21 : d'.regs.X21 = d.regs.X21 := hr .X21 (by simp [rootRegs])
  have h23 : d'.regs.X23 = d.regs.X23 := hr .X23 (by simp [rootRegs])
  have h24 : d'.regs.X24 = d.regs.X24 := hr .X24 (by simp [rootRegs])
  have h25 : d'.regs.X25 = d.regs.X25 := hr .X25 (by simp [rootRegs])
  have h27 : d'.regs.X27 = d.regs.X27 := hr .X27 (by simp [rootRegs])
  have h28 : d'.regs.X28 = d.regs.X28 := hr .X28 (by simp [rootRegs])
  have h29 : d'.regs.X29 = d.regs.X29 := hr .X29 (by simp [rootRegs])
  exact ⟨h19 ▸ h.x19, h21 ▸ h.x21, h23 ▸ h.x23, h24 ▸ h.x24, h25 ▸ h.x25, h27 ▸ h.x27,
    h28 ▸ h.x28, h29 ▸ h.x29, hd⟩

private theorem bodyRead {m0 d d' : MachineData} (h : BodyAt m0 d)
    (hsp : d'.regs.SP = d.regs.SP) (hd : d'.dmem = d.dmem) : BodyAt m0 d' := by
  refine ⟨⟨hsp ▸ h.frame.sp, fun p hp ↦ hd ▸ h.frame.slot p hp, hd ▸ h.frame.kept, ?_⟩, hd ▸ h.same⟩
  intro r hr hn
  have hcontra : ∀ r : XReg, calleeSaved r = true → slots.any (·.2 == r) = true := by
    intro r
    cases r <;> native_decide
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
    exact (Nat.mul_le_mul_left 8 h.1).trans (by native_decide)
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
    rowSize.eval env = BitVec.ofNat 64 (8 * root.row) := by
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
    (h : RowsStart m0 root st.data) (hb : nbytes root Q < 2 ^ 64) (hr : 8 * root.row < 2 ^ 64)
    (hpc : (st.pc = Host.addrOf (k + b8Offset) ∧ st.data.regs.X20.toNat = (positions Q).length) ∨
      (st.pc = Host.addrOf (k + b11Offset) ∧ (positions Q).length = 0))
    (P : MachineState → Prop)
    (cont : ∀ u, u.pc = Host.addrOf (k + b12Offset) → BodyAt m0 u.data → RowsStart m0 root u.data →
      u.data.dmem = st.data.dmem → u.data.regs.X0.toBitVec = result m0 →
      u.data.regs.X8.toBitVec = BitVec.ofNat 64 (8 * root.row) →
      u.data.regs.X20.toNat = (positions Q).length → Eventually (step1 Host.exe) P u) :
    Eventually (step1 Host.exe) P st := by
  let env := Env.ofMachine st.data []
  have hwf : env.WF := Env.wf_nil _
  have hm : Match env regsS st.data := match_ofMachine trivial rfl trivial trivial trivial trivial
  have hshift := rowShift (env := env) rfl h
  rcases hpc with ⟨hpc, hn⟩ | ⟨hpc, hn⟩
  · refine exec_at (infix_of b8_in_code (by simp [b8]) hp) run_b8 hwf hpc hm fun u hu hpu ↦ ?_
    have hd := hu.dmem_eq hwf rfl
    have hb' := bodyRead hbody (Match.sp_eq hm hu rfl) hd
    have hstart := h.keep (keptRegs hm hu (rs := rootRegs) (by native_decide)) (hd ▸ h.digest)
    have hhi : (Sym.bin .umulh .W64 rowSize (.reg .X20)).eval env = 0 := by
      refine highMulZero ?_
      have hn' : (env.regs .X20).toNat = (positions Q).length := by
        rw [show env.regs .X20 = st.data.regs.X20.toBitVec from rfl, UInt64.toNat_toBitVec, hn]
      rw [hshift, bvNat hr]
      change 8 * root.row * (env.regs .X20).toNat < 2 ^ 64
      rwa [hn']
    have hc : (SBool.cmp .eq .W64 (.lit 0) (.bin .umulh .W64 rowSize (.reg .X20))).eval env = true := by
      simp only [SBool.eval, CmpOp.apply, low_W64, hhi]
      rfl
    simp only [PcOk, hc, ↓reduceIte] at hpu
    have hnext : u.pc = Host.addrOf (k + b12Offset) := hpu.trans (hp.label label_10_at)
    have hx20 : u.data.regs.X20 = st.data.regs.X20 := Match.reg_eq hm hu (r := .X20) (v := .reg .X20) rfl rfl
    exact cont u hnext hb' hstart hd ((hu.regs .X0 (.reg .X28) rfl).trans h.x28)
      ((hu.regs .X8 rowSize rfl).trans hshift) (hx20 ▸ hn)
  · refine exec_at (infix_of b11_in_code (by simp [b11]) hp) run_b11 hwf hpc hm fun u hu hpu ↦ ?_
    have hd := hu.dmem_eq hwf rfl
    have hb' := bodyRead hbody (Match.sp_eq hm hu rfl) hd
    have hstart := h.keep (keptRegs hm hu (rs := rootRegs) (by native_decide)) (hd ▸ h.digest)
    have hhi : (Sym.bin .umulh .W64 rowSize (.lit 0)).eval env = 0 := by
      apply highMulZero
      rw [show ((Sym.lit 0).eval env).toNat = 0 from rfl, Nat.mul_zero]
      native_decide
    have hc : (SBool.cmp .eq .W64 (.lit 0) (.bin .umulh .W64 rowSize (.lit 0))).not.eval env =
        false := by
      simp only [SBool.eval, CmpOp.apply, low_W64, hhi]
      rfl
    simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b11_next] at hpu
    have hz : u.data.regs.X20 = 0 := UInt64.toBitVec_inj.mp (hu.regs .X20 (.lit 0) rfl)
    exact cont u hpu hb' hstart hd ((hu.regs .X0 (.reg .X28) rfl).trans h.x28)
      ((hu.regs .X8 rowSize rfl).trans hshift) (by rw [hz, hn]; rfl)

omit [Host] in
private theorem tailRun (hroot : s.roots[m0.regs.X2.toNat]? = some root) (hrow : root.row ≤ root.width)
    (hlen : nbytes root Q ≤ s.proof.length) :
    (queryOpenings m0.regs.X2.toNat Q).run s =
      let rows := rowsOf root (positions Q) (s.proof.drop (s.proof.length - nbytes root Q))
      (do
        let top ← climbLevels root.height (leavesOf rows)
        require (top.all (·.digest == root.digest))
        pure rows).run { s with proof := s.proof.take (s.proof.length - nbytes root Q) } := by
  rw [NativeVm.Equiv.queryOpenings_run, hroot]
  simp only [hrow, ↓reduceIte, hlen, leavesOf, rowsOf, List.toList_toArray, StateT.run_bind,
    Option.bind_eq_bind]
  generalize (climbLevels root.height _).run _ = r
  cases r with
  | none => rfl
  | some p =>
    obtain ⟨ns, u⟩ := p
    cases h : ns.all (·.digest == root.digest) <;> simp only [Option.bind_some, h, Bool.false_eq_true,
      ↓reduceIte, require] <;> rfl

/-- A short back read rejects; otherwise the row descriptor and the advanced transcript are ready
for the leaf loop (`b15`) or for the climb directly (`b18`). -/
theorem rows_spec (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    (hroot : s.roots[m0.regs.X2.toNat]? = some root) (hrow : root.row ≤ root.width)
    (hwidth : root.width ≤ maxLeafWords) {st : MachineState}
    (hpc : (st.pc = Host.addrOf (k + b8Offset) ∧ st.data.regs.X20.toNat = (sortD Q.toList).length) ∨
      (st.pc = Host.addrOf (k + b11Offset) ∧ (sortD Q.toList).length = 0))
    (hbody : BodyAt m0 st.data) (hts : TStateAt st.data.dmem (transcript m0) a s)
    (hpos : PositionsAt st.data.dmem (merkle m0) (sortD Q.toList)) (hstart : RowsStart m0 root st.data)
    (reject : ∀ u, u.pc = Host.addrOf (k + b25Offset) → BodyAt m0 u.data →
      u.data.regs.X0.toBitVec = result m0 → (queryOpenings m0.regs.X2.toNat Q).run s = none →
      Eventually (step1 Host.exe) (Fin a s Q m0) u)
    (cont : ∀ u sr rows, RowsReady a m0 root sr rows u.data →
      ((u.pc = Host.addrOf (k + b15Offset) ∧ rows.positions.size ≠ 0) ∨
        (u.pc = Host.addrOf (k + b18Offset) ∧ rows.positions.size = 0)) →
      (queryOpenings m0.regs.X2.toNat Q).run s =
        (do
          let top ← climbLevels root.height (leavesOf rows)
          require (top.all (·.digest == root.digest))
          pure rows).run sr → Eventually (step1 Host.exe) (Fin a s Q m0) u) :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  have hcount : (positions Q).length ≤ 226 := hpos.1
  have hw64 : root.width ≤ 64 := hwidth
  have hsize : 8 * root.row ≤ 512 := by omega
  have hbytes : nbytes root Q < 2 ^ 64 :=
    (Nat.mul_le_mul hsize hcount).trans_lt (by native_decide)
  have hrowSize : 8 * root.row < 2 ^ 64 := by omega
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
  refine enterRows hp hbody hstart hbytes hrowSize hpc _ fun u hpu hbu hru hdu hx0 hx8 hx20 ↦ ?_
  let env := Env.ofMachine u.data [(transcript m0, 728)]
  have hwf : env.WF := hTenv u.data hbu
  have hm : Match env checkRowsS u.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨known_ptr rfl hru.x29, trivial⟩ trivial trivial trivial
  have htU : TStateAt u.data.dmem (transcript m0) a s := hdu ▸ hts
  obtain ⟨q, hq0, hqw, hlw, hqb, hqa⟩ := htU.proof
  rw [off_off] at hlw
  have hload : env.load 0 376 8 = BitVec.ofNat 64 s.proof.length := load_ofMachine rfl hlw
  let bytesSym : Sym := .bin .mul .W64 (.reg .X8) (.reg .X20)
  have hmul : bytesSym.eval env = BitVec.ofNat 64 (nbytes root Q) := by
    have h20 : env.regs .X20 = BitVec.ofNat 64 (positions Q).length := by
      rw [← hx20]; exact (wordBits _).symm
    simp only [bytesSym, Sym.eval, BinOp.apply, low_W64, ext_W64, show env.regs .X8 = _ from hx8, h20]
    rw [← BitVec.ofNat_mul]
  refine exec_at (infix_of b12_in_code (by simp [b12]) hp) run_b12 hwf hpu hm fun v hv hpv ↦ ?_
  have hdv : v.data.dmem = u.data.dmem := hv.dmem_eq hwf rfl
  have hbv := bodyRead hbu (Match.sp_eq hm hv rfl) hdv
  have hrv := hru.keep (keptRegs hm hv (rs := rootRegs) (by native_decide)) (hdv ▸ hru.digest)
  have hc : (SBool.cmp .ult .W64 (.load 0 376 8) bytesSym).eval env =
      decide (s.proof.length < nbytes root Q) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, hmul, Sym.eval, hload, BitVec.ult,
      bvNat hlen, bvNat hbytes]
  simp only [PcOk, ← show bytesSym = .bin .mul .W64 (.reg .X8) (.reg .X20) from rfl, hc] at hpv
  by_cases hshort : s.proof.length < nbytes root Q
  · simp only [hshort, decide_true, ↓reduceIte] at hpv
    refine reject v (hpv.trans (hp.label label_21_at)) hbv ((hv.regs .X0 (.reg .X0) rfl).trans hx0) ?_
    rw [NativeVm.Equiv.queryOpenings_run, hroot]
    simp only [hrow, ↓reduceIte, Nat.not_le.mpr hshort]
  have hle : nbytes root Q ≤ s.proof.length := Nat.le_of_not_gt hshort
  simp only [hshort, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b12_next] at hpv
  have h8v : v.data.regs.X8.toBitVec = BitVec.ofNat 64 (nbytes root Q) := (hv.regs .X8 bytesSym rfl).trans hmul
  have h11v : v.data.regs.X11.toBitVec = BitVec.ofNat 64 s.proof.length :=
    (hv.regs .X11 (.load 0 376 8) rfl).trans hload
  have hx20v : v.data.regs.X20 = u.data.regs.X20 := Match.reg_eq hm hv (r := .X20) (v := .reg .X20) rfl rfl
  have h20v : v.data.regs.X20.toNat = (positions Q).length := hx20v ▸ hx20
  let env' := Env.ofMachine v.data [(transcript m0, 728)]
  have hwf' : env'.WF := hTenv v.data hbv
  have hx9 : v.data.regs.X9.toBitVec = transcript m0 :=
    (hv.regs .X9 (.ptr 0 0) rfl).trans (eval_ptr (i := 0) rfl)
  have hm' : Match env' readRowsS v.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨known_ptr rfl hx9, trivial⟩ trivial trivial trivial
  have hpLen : readLen.eval env' = BitVec.ofNat 64 (s.proof.length - nbytes root Q) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, show env'.regs .X11 = _ from h11v,
      show env'.regs .X8 = _ from h8v]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bvNat hlen, bvNat hbytes,
      bvNat (by omega : s.proof.length - nbytes root Q < 2 ^ 64)]
    change (2 ^ 64 - nbytes root Q + s.proof.length) % (2 ^ 64) = s.proof.length - nbytes root Q
    omega
  have h20bits : env'.regs .X20 = BitVec.ofNat 64 (positions Q).length := by
    rw [← h20v]; exact (wordBits _).symm
  let overCap := (SBool.cmp .ult .W64 (.reg .X20) (.lit 226)).not.and
    (SBool.cmp .eq .W64 (.reg .X20) (.lit 226)).not
  have hcap : overCap.eval env' = false := by
    simp only [overCap, SBool.eval, Sym.eval, CmpOp.apply, low_W64, h20bits]
    by_cases hlt : (positions Q).length < 226
    · have hlt' : (BitVec.ofNat 64 (positions Q).length).ult 226#64 = true := by
        simp only [BitVec.ult, decide_eq_true_eq, bvNat (by omega : (positions Q).length < 2 ^ 64)]
        exact hlt
      rw [hlt']; rfl
    · rw [show (positions Q).length = 226 by omega]; rfl
  refine exec_at (infix_of b13_in_code (by simp [b13]) hp) run_b13 hwf' hpv hm' fun w hw hpw ↦ ?_
  simp only [PcOk, Nat.add_assoc, b13_next] at hpw
  have hpw' : w.pc = Host.addrOf (k + b14Offset) := by
    change w.pc = (if overCap.eval env' then Labels.label label_21 else Host.addrOf (k + b14Offset)) at hpw
    simpa only [hcap, Bool.false_eq_true, ↓reduceIte] using hpw
  have hs13 : NativeRustcVm.SameOutside v.data.dmem w.data.dmem
      (fun p ↦ Touch (transcript m0) tstateBytes (fun j ↦ 376 ≤ j ∧ j < 384) p ∨ False) :=
    sameOutside_touch hwf' hw (r := 0) rfl (by native_decide) (by native_decide)
  have htag13 : ∀ p, (Touch (transcript m0) tstateBytes (fun j ↦ 376 ≤ j ∧ j < 384) p ∨ False) →
      NativeRustcVm.InRange (transcript m0) tstateBytes p := fun p hp' ↦
    hp'.elim (inRange_of_touch hTn) False.elim
  have hsave := Match.saved hm' hw hwf' rfl (by native_decide)
  have hbw : BodyAt m0 w.data :=
    ⟨hbv.frame.call hsave hs13 (fun p hp' ↦ not_inRange_of_apart hTF hTn hFn (htag13 p hp')) hFn slots_le,
      fun p hp' ↦ (hs13 p (fun h ↦ hp' (Or.inl (htag13 p h)))).trans (hbv.same p hp')⟩
  have hdigestW : WordsAt w.data.dmem (off (fb m0) 8) [root.digest[3],root.digest[2],root.digest[1]] :=
    bytesAt_keep_ext hTn hFn hTF (fun _ hf ↦ hf.elim) hs13
      (by rw [length_flatMap_wordBytes]; simp only [List.length_cons, List.length_nil]; native_decide) hrv.digest
  have hrw := hrv.keep (keptRegs hm' hw (rs := rootRegs) (by native_decide)) hdigestW
  have hposV : PositionsAt v.data.dmem (merkle m0) (positions Q) := by rw [hdv, hdu]; exact hpos
  have hposW := keepPositions hposV hTn hM.2.1 hM.2.2.1.symm hs13
  have hqwW : WordAt w.data.dmem (off (transcript m0) 368) (UInt64.ofBitVec q) :=
    bytesAt_keep hTn (fun _ hf ↦ hf.elim) hs13 (by rw [length_wordBytes]; native_decide) (fun i hi hi' ↦ by
      rw [length_wordBytes] at hi
      omega) (hdv ▸ hqw)
  have hqbV : NativeRustcVm.BytesAt v.data.dmem q s.proof := hdv ▸ hqb
  have hqbW := addProofBytes hqbV hqa hAn hs13 fun p hp' ↦
    not_inRange_of_apart hTA hTn hAn (htag13 p hp')
  let cursor := s.proof.length - nbytes root Q
  let sr : TState := { s with proof := s.proof.take cursor }
  have htake : (s.proof.take cursor).length = cursor := by rw [List.length_take, Nat.min_eq_left (by omega)]
  have hwriteLen := wordAt_write hw (r := 0) (o := 376) rfl (by native_decide) (v := readLen) (by native_decide)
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
      (hs13.mono fun _ h ↦ h.elim (fun ⟨j, hj, hj', eq⟩ ↦ Or.inl ⟨j, hj, ⟨by omega, hj'.2⟩, eq⟩) Or.inr) hsliceW
  have hx20w : w.data.regs.X20 = v.data.regs.X20 := Match.reg_eq hm' hw (r := .X20) (v := .reg .X20) rfl rfl
  have h20w : w.data.regs.X20.toNat = (positions Q).length := hx20w ▸ h20v
  have hx8w : w.data.regs.X8 = v.data.regs.X8 := Match.reg_eq hm' hw (r := .X8) (v := .reg .X8) rfl rfl
  have h8w : w.data.regs.X8.toBitVec = BitVec.ofNat 64 (nbytes root Q) := hx8w ▸ h8v
  have h10w : w.data.regs.X10.toBitVec = q :=
    (hw.regs .X10 (.load 0 368 8) rfl).trans (load_ofMachine rfl (hdv ▸ hqw))
  have h11w : w.data.regs.X11.toBitVec = BitVec.ofNat 64 cursor := (hw.regs .X11 readLen rfl).trans hpLen
  let ef := frameEnv m0 w.data frameBytes []
  have hwff : ef.WF := Env.wf_of ⟨⟨frame_mapped_at hpre hbw, hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmf : Match ef frameS w.data := match_ofMachine
    ⟨rfl, fun _ ↦ frame_aligned hpre.1 frame_le (by native_decide), trivial⟩
    (hbw.frame.sp.trans (eval_ptr (i := 0) rfl).symm) trivial trivial trivial trivial
  refine exec_at (infix_of b14_in_code (by simp [b14]) hp) run_b14 hwff hpw' hmf fun z hz hpz ↦ ?_
  have hmem14 : ∀ v ∈ (after b14 frameS).mem, v.r = 0 ∧ v.off + v.n ≤ 208 ∧
      (v.off + v.n ≤ 8 ∨ 32 ≤ v.off ∧ v.off + v.n ≤ 80) := by native_decide
  rw [after_eq run_b14] at hmem14
  let Fwrite := fun j : Nat ↦ j < 8 ∨ 32 ≤ j ∧ j < 80
  have hs14 : NativeRustcVm.SameOutside w.data.dmem z.data.dmem
      (fun p ↦ Touch (fb m0) frameBytes Fwrite p ∨ False) := fun p hp' ↦
    hz.get?_mem0 hwff fun hp'' ↦ hp' (Or.inl (touch_of_written_W hwff (r := 0) rfl
      (fun v hv' ↦ by
        obtain ⟨ha', hb', hc'⟩ := hmem14 v hv'
        exact ⟨ha', hb', fun j hj hj' ↦ by unfold Fwrite; omega⟩) hp''))
  have htag14 : ∀ p, (Touch (fb m0) frameBytes Fwrite p ∨ False) → NativeRustcVm.InRange (fb m0) frameBytes p :=
    fun p hp' ↦ hp'.elim (inRange_of_touch hFn) False.elim
  have hbz : BodyAt m0 z.data := ⟨hbw.frame.of_block hwff hz (by native_decide) slots_le,
    fun p hp' ↦ (hs14 p (fun h ↦ hp' (frame_work hpre (htag14 p h)))).trans (hbw.same p hp')⟩
  have htsZ := htsW.frame (hz.kept hwff) (fun p hp' ↦
    ⟨fun ht ↦ not_inRange_of_apart hTF hTn hFn ht (htag14 p hp'),
      fun ha ↦ not_inRange_of_apart hAF hAn hFn ha (htag14 p hp')⟩) hs14
  have hqbZ := addProofBytes hqbW hqa hAn hs14 fun p hp' ha ↦
    not_inRange_of_apart hAF hAn hFn ha (htag14 p hp')
  have hposZ := keepPositions hposW hFn hM.2.1 hMF.symm hs14
  have hdigestZ : WordsAt z.data.dmem (off (fb m0) 8) [root.digest[3],root.digest[2],root.digest[1]] :=
    bytesAt_keep hFn (fun _ hf ↦ hf.elim) hs14
      (by rw [length_flatMap_wordBytes]; simp only [List.length_cons, List.length_nil]; native_decide) (fun i hi hi' ↦ by
      have hi'': i < 24 := by simpa only [length_flatMap_wordBytes, List.length_cons, List.length_nil] using hi
      unfold Fwrite at hi'
      omega) hdigestW
  have wr {o : Nat} (ho : o + 8 ≤ frameBytes) {v : Sym} {val : UInt64}
      (hwrite : ∀ i < 8, findWrite 0 (o + i) (after b14 frameS).mem = some (v, i))
      (he : v.eval ef = val.toBitVec) :
      WordAt z.data.dmem (off (fb m0) o) val := by
    rw [after_eq run_b14] at hwrite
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
  have hrows : RowsAt z.data.dmem (off (fb m0) 32) a (merkle m0) rows := by
    refine ⟨⟨p, hpn0, ?_, ?_, bytesAt_drop hqbZ cursor, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine wr (o := 32) (by native_decide) (v := rowPtr) (by native_decide) ?_
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64,
        show ef.regs .X10 = _ from h10w, show ef.regs .X11 = _ from h11w]
      rfl
    · rw [off_off]
      exact wr (o := 40) (by native_decide) (v := .reg .X8) (by native_decide)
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
      exact wr (o := 48) (by native_decide) (v := .reg .X19) (by native_decide) hrw.x19
    · rw [off_off]
      refine wr (o := 56) (by native_decide) (v := .reg .X20) (by native_decide) ?_
      exact (wordBits _).symm.trans (congrArg (BitVec.ofNat 64) (h20w.trans hre.symm))
    · simpa only [rows, rowsOf, List.toList_toArray] using hposZ
    · rw [off_off]
      refine wr (o := 64) (by native_decide) (v := .reg .X23) (by native_decide) ?_
      exact (wordBits _).symm.trans (congrArg (BitVec.ofNat 64) hrw.x23)
    · rw [off_off]
      refine wr (o := 72) (by native_decide) (v := .reg .X24) (by native_decide) ?_
      exact (wordBits _).symm.trans (congrArg (BitVec.ofNat 64) hrw.x24)
    · change root.width - root.row + root.row ≤ maxLeafWords
      omega
    · change (s.proof.drop cursor).length = 8 * root.row * rows.positions.size
      rw [hdl, hre]
  have hd0 : WordAt z.data.dmem (fb m0) root.digest[0] := by
    have hv' := wr (o := 0) (by native_decide) (v := .reg .X25) (by native_decide) (congrArg UInt64.toBitVec hrw.x25)
    rwa [off_zero] at hv'
  have hdZ := wordsAt_cons.mpr ⟨hd0, hdigestZ⟩
  have hx20z : z.data.regs.X20 = w.data.regs.X20 := Match.reg_eq hmf hz (r := .X20) (v := .reg .X20) rfl rfl
  have h20z : z.data.regs.X20.toNat = rows.positions.size := hx20z ▸ (h20w.trans hre.symm)
  have h23z : z.data.regs.X23.toBitVec = off (merkle m0) 1808 := by
    refine (hz.regs .X23 (.bin .add .W64 (.reg .X19) (.lit 1808)) rfl).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, show ef.regs .X19 = _ from hrw.x19]
  have hkeep := keptRegs hmf hz (rs := [.X19, .X21, .X27, .X28, .X29]) (by native_decide)
  have hready : RowsReady a m0 root sr rows z.data :=
    ⟨hbz, htsZ, hrows, hdZ,
      (show z.data.regs.X19 = w.data.regs.X19 from hkeep .X19 (by simp)) ▸ hrw.x19, h20z,
      (show z.data.regs.X21 = w.data.regs.X21 from hkeep .X21 (by simp)) ▸ hrw.x21, h23z,
      (show z.data.regs.X27 = w.data.regs.X27 from hkeep .X27 (by simp)) ▸ hrw.x27,
      (show z.data.regs.X28 = w.data.regs.X28 from hkeep .X28 (by simp)) ▸ hrw.x28,
      (show z.data.regs.X29 = w.data.regs.X29 from hkeep .X29 (by simp)) ▸ hrw.x29,
      by change root.width = root.width - root.row + root.row; omega⟩
  have hc14 : (SBool.cmp .eq .W64 (.reg .X20) (.lit 0)).eval ef = decide (rows.positions.size = 0) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
    change w.data.regs.X20.toBitVec.toNat = 0 ↔ rows.positions.size = 0
    rw [UInt64.toNat_toBitVec, h20w, hre]
  simp only [PcOk, hc14] at hpz
  refine cont z sr rows hready ?_ (tailRun hroot hrow hle)
  by_cases hzero : rows.positions.size = 0
  · simp only [hzero, decide_true, ↓reduceIte] at hpz
    exact Or.inr ⟨hpz.trans (hp.label label_15_at), hzero⟩
  · simp only [hzero, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b14_next] at hpz
    exact Or.inl ⟨hpz, hzero⟩

end
end NativeRustcVmArm.Sumcheck.QueryOpenings
