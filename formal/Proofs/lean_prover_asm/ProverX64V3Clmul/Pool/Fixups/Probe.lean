module

public import ProverX64V3Clmul.Pool.Fixups.ProbeValues
public import ProverX64V3Clmul.Pool.Fixups.Common
public import ProverX64V3Clmul.Pool.Fixups.Panic

/-!
# The overlay's probe on the machine (x86-64)

`probe_spec`: from a group (`L13`, directive `102`) of the probe for the key `key` of a table `t`
(its control bytes at `ctrl`), with RDI's masked position and R14's stride those of a call of
`RawTable.probe` that finds the bucket `I`, the machine reaches the hit (`L18`, `133`) with R11 at
`-48 · I` (`ProbeDone`), or a panic. Memory, RSP, the registers of `probeKept` and XMM1 are kept
(`PSame`).

The proof runs the walks of `ExecProbe`: `group_loop` over the groups (on `probe`'s fuel), and
`bit_loop` over a group's matching bytes (on the bytes left), whose mask meets `BitInv`.
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02
open ProverAsm.Runtime (EnvIn walk_thenIn WordAt AtStop bucketAt)
open ProverAsm.Model.Segments (RawTable Over foldHash h2)

@[expose] public section

/-- The probe's facts at `st`, in a run from `m`: the frame, RBP the control bytes, R10 the mask,
RDX the key, XMM1's bytes the key's `h2`; the control bytes and the buckets' keys in memory, none
in the frame and none the last address. -/
structure ProbeAt (m : MachineData) (t : RawTable Over) (ctrl : BitVec 64) (key : Nat)
    (st : MachineData) : Prop where
  rsp : rspOf st = stackBelow m 200
  frame : Mapped st.dmem (stackBelow m 208) 216
  noWrap : NoWrap (stackBelow m 208) 216
  rbp : reg st .rbp = ctrl
  r10 : reg st .r10 = BitVec.ofNat 64 t.mask
  rdx : reg st .rdx = BitVec.ofNat 64 key
  h2 : H2At (st.zmms.get512 .mm1) (h2 (foldHash key)).toNat
  ctrlB : ∀ j < t.mask + 16, st.dmem.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)
  ctrlA : ∀ j < t.mask + 16,
    (ctrl + BitVec.ofNat 64 j).toNat + 1 < 2 ^ 64 ∧ ¬ InFrame m (ctrl + BitVec.ofNat 64 j)
  emptyCtrl : t.mask = 0 → ∀ j < 16, 0x80 ≤ (t.ctrl j).toNat
  keyW : ∀ j < t.mask + 16, (t.ctrl j).toNat < 0x80 →
    WordAt st.dmem (bucketAt ctrl (j &&& t.mask)) 4 (t.key (j &&& t.mask))
  keyA : ∀ j < t.mask + 16, (t.ctrl j).toNat < 0x80 → ∀ q < 4,
    (bucketAt ctrl (j &&& t.mask) + BitVec.ofNat 64 q).toNat + 1 < 2 ^ 64 ∧
      ¬ InFrame m (bucketAt ctrl (j &&& t.mask) + BitVec.ofNat 64 q)
  maskLt : t.mask < 2 ^ 64
  keyLt : key < 2 ^ 32

/-- What the probe keeps from `st0` in `st`. -/
def PSame (st0 st : MachineData) : Prop :=
  st.dmem = st0.dmem ∧ rspOf st = rspOf st0 ∧ (∀ r ∈ probeKept, reg st r = reg st0 r) ∧
    (∀ j < 8, lane64 (st.zmms.get512 .mm1) j = lane64 (st0.zmms.get512 .mm1) j) ∧ st.df = st0.df

/-- The hit of a probe from `st0`: at `L18`, R11 at `-48 · I`. -/
def ProbeDone [Host] (k : Nat) (st0 : MachineData) (I : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 133) ∧ PSame st0 st.data ∧
    reg st.data .r11 = 0 - BitVec.ofNat 64 (48 * I)

end

public section

theorem PSame.refl (st : MachineData) : PSame st st :=
  ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

theorem PSame.trans {a b c : MachineData} (h1 : PSame a b) (h2 : PSame b c) : PSame a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun r hr ↦ (h2.2.2.1 r hr).trans (h1.2.2.1 r hr),
    fun j hj ↦ (h2.2.2.2.1 j hj).trans (h1.2.2.2.1 j hj), h2.2.2.2.2.trans h1.2.2.2.2⟩

theorem ProbeAt.of_same {m : MachineData} {t : RawTable Over} {ctrl : BitVec 64} {key : Nat}
    {st0 st : MachineData} (h : ProbeAt m t ctrl key st0) (hs : PSame st0 st) :
    ProbeAt m t ctrl key st := by
  obtain ⟨hd, hr, hk, hl, -⟩ := hs
  refine ⟨hr.trans h.rsp, hd ▸ h.frame, h.noWrap, (hk .rbp (by simp [probeKept])).trans h.rbp,
    (hk .r10 (by simp [probeKept])).trans h.r10, (hk .rdx (by simp [probeKept])).trans h.rdx,
    fun q hq ↦ ?_,
    hd ▸ h.ctrlB, h.ctrlA, h.emptyCtrl, hd ▸ h.keyW, h.keyA, h.maskLt, h.keyLt⟩
  rw [vbyte, hl _ (by omega)]
  exact h.h2 q hq

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-! ## Leaves -/

/-- A probe walk's leaf keeps memory, RSP, `probeKept` and XMM1. -/
theorem leaf_same {m st st' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {S : SState} (hwf : (fenv m st rs ro).WFRo) (hm : Match (fenv m st rs ro) S st')
    (hst : rspOf st = stackBelow m 200) (hmem : S.mem = []) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hk : keepsAll S probeKept = true) (hv : S.vreg .mm1 = some h2L) : PSame st st' := by
  refine ⟨hm.dmem_eq_ro hwf hmem, (leaf_rsp hm hrsp).trans hst.symm,
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hk hr, fun j hj ↦ ?_, hm.df⟩
  rw [hm.vregs .mm1 _ hv j (by rw [show AvxWidth.W512.bits = 512 from rfl]; omega)]
  simp [vlaneAt, h2L, mkLanes, hj, Sym.eval]
  rfl

/-- The probe's reads, the table's control bytes and its keys, are among those a run may read. -/
@[expose] def ProbeIn (Rd : BitVec 64 → Prop) (t : RawTable Over) (ctrl : BitVec 64) : Prop :=
  (∀ j < t.mask + 16, Rd (ctrl + BitVec.ofNat 64 j)) ∧
    ∀ I ≤ t.mask, ∀ q < 4, Rd (bucketAt ctrl I + BitVec.ofNat 64 q)

/-- A leaf at a panic block reaches a stop. -/
theorem leaf_panic (hp : Placed code k) {i : Nat} (hi : i ∈ panics) {m st : MachineData}
    {st' : MachineState} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {S : SState}
    (hwf : (fenv m st rs ro).WFRo) (hm : Match (fenv m st rs ro) S st'.data)
    (hf : Mapped st.dmem (stackBelow m 208) 216) (hnf : NoWrap (stackBelow m 208) 216)
    (hfr : FrameIn Rd Wr m)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hpc : st'.pc = Host.addrOf (k + i))
    {R : MachineState → Prop} (hR : ∀ st, AtStop st → R st) :
    Eventually (step1Acc Rd Wr Host.exe) R st' :=
  (panic_spec hp hi hpc (leaf_rsp hm hrsp) (leaf_frame hm hwf hf) hnf hfr).monoR fun _ h ↦ hR _ h

/-! ## Regions -/

omit [Host] in
theorem ctrl_add {ctrl : BitVec 64} {pos i : Nat} :
    ctrl + BitVec.ofNat 64 pos + BitVec.ofNat 64 i = ctrl + BitVec.ofNat 64 (pos + i) :=
  ProverAsm.Runtime.add_ofNat_ofNat _ rfl

omit [Host] in
/-- The group's region: mapped, not wrapping, apart from the frame. -/
theorem group_region {m st : MachineData} {t : RawTable Over} {ctrl : BitVec 64} {key : Nat}
    (hA : ProbeAt m t ctrl key st) {pos : Nat} (hpos : pos ≤ t.mask) :
    Mapped st.dmem (ctrl + BitVec.ofNat 64 pos) 16 ∧ NoWrap (ctrl + BitVec.ofNat 64 pos) 16 ∧
      Apart (stackBelow m 208) 216 (ctrl + BitVec.ofNat 64 pos) 16 := by
  refine ⟨fun i hi ↦ ?_, noWrap_of_low (fun i hi ↦ by
      rw [ctrl_add]; exact (hA.ctrlA (pos + i) (by omega)).1),
    apart_of_bytes hA.noWrap (by decide) (by decide) fun i hi hin ↦
      (hA.ctrlA (pos + i) (by omega)).2 (by rw [← ctrl_add]; exact hin)⟩
  rw [ctrl_add, hA.ctrlB (pos + i) (by omega)]
  rfl

omit [Host] in
/-- A full control byte's bucket's key's region: mapped, not wrapping, apart from the frame. -/
theorem key_region {m st : MachineData} {t : RawTable Over} {ctrl : BitVec 64} {key : Nat}
    (hA : ProbeAt m t ctrl key st) {j : Nat} (hj : j < t.mask + 16) (hf : (t.ctrl j).toNat < 0x80) :
    Mapped st.dmem (bucketAt ctrl (j &&& t.mask)) 4 ∧ NoWrap (bucketAt ctrl (j &&& t.mask)) 4 ∧
      Apart (stackBelow m 208) 216 (bucketAt ctrl (j &&& t.mask)) 4 := by
  refine ⟨(hA.keyW j hj hf).1, noWrap_of_low fun i hi ↦ (hA.keyA j hj hf i hi).1,
    apart_of_bytes hA.noWrap (by decide) (by decide) fun i hi hin ↦
      (hA.keyA j hj hf i hi).2 hin⟩

omit [Host] in
theorem uint8_beq_toNat (a b : UInt8) : decide (a.toNat = b.toNat) = (a == b) := by
  by_cases h : a = b
  · simp [h]
  · have : a.toNat ≠ b.toNat := fun he ↦ h (UInt8.toNat_inj.mp he)
    simp [h, this]

omit [Host] in
theorem toNat_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Host] in
/-- **A table that holds a key has a full control byte naming its bucket**: the probe's hit. -/
theorem find_full {t : RawTable Over} {key i : Nat} (hfind : t.find key = some i) :
    ∃ j < t.mask + 16, (t.ctrl j).toNat < 0x80 ∧ i = j &&& t.mask := by
  obtain ⟨p, hp, j, hj, hh, hi⟩ := RawTable.probe_some t key (t.mask + 1) (foldHash key &&& t.mask)
    0 i Nat.and_le_right hfind
  have hc : t.ctrl (p + j) = h2 (foldHash key) := by
    simp only [RawTable.hit, Bool.and_eq_true, beq_iff_eq] at hh
    exact hh.1
  refine ⟨p + j, by omega, ?_, hi⟩
  rw [hc]
  exact RawTable.h2_lt key

/-! ## The scan of a group's matching bytes -/

/-- **A group's matching bytes** (`L14`, directive `109`): from the mask `R` of `BitInv`, the
machine reaches the hit at `find?`'s byte, or `L13` for the next group (`RDI` at
`16 + R14 + pos`, R14 16 up) when the group has no hit, or a panic. -/
theorem bit_loop (hp : Placed code k) {m st0 : MachineData} {t : RawTable Over}
    {ctrl : BitVec 64} {key pos : Nat} (hA : ProbeAt m t ctrl key st0) (hfr : FrameIn Rd Wr m)
    (hPI : ProbeIn Rd t ctrl) (hpos : pos ≤ t.mask) :
    ∀ n R j0 (st : MachineState), 16 - j0 < n → st.pc = Host.addrOf (k + 109) →
      PSame st0 st.data → reg st.data .rdi = BitVec.ofNat 64 pos →
      reg st.data .r14 = reg st0 .r14 →
      reg st.data .r15 = BitVec.ofNat 64 R → R ≠ 0 → R < 2 ^ 16 → BitInv t key pos R j0 →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ AtStop st' ∨
        (∃ j, (List.range 16).find? (t.hit key pos) = some j ∧
          ProbeDone k st0 ((pos + j) &&& t.mask) st') ∨
        ((List.range 16).find? (t.hit key pos) = none ∧ st'.pc = Host.addrOf (k + 102) ∧
          PSame st0 st'.data ∧
          reg st'.data .rdi = 16#64 + (reg st0 .r14 + BitVec.ofNat 64 pos) ∧
          reg st'.data .r14 = 16#64 + reg st0 .r14)) st
  | 0, _, _, _, h, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, R, j0, st, hn, hpc, hs, hrdi, hr14, hr15, hR0, hR, hinv => by
    have hA' := hA.of_same hs
    -- The lowest bit.
    obtain ⟨hbit, hlow, hb16⟩ := ctz_spec hR hR0
    set b := (BitVec.ofNat 32 R).ctz.toNat with hb
    have hj0b := (hinv.lowest_ge hbit).1
    set I := (pos + b) &&& t.mask with hI
    have hIm : I ≤ t.mask := Nat.and_le_right
    -- `wBit`: R11 the bucket's offset.
    let env1 := fenv m st.data [] []
    have hwf1 : env1.WFRo := fenv_wf hA'.frame hA'.noWrap (by simp) (.inl (by simp))
    have hin1 : EnvIn Rd Wr env1 := fenv_in0 hfr
    have hm1a : Match env1 frameS st.data :=
      match_ofMachine_ro (ro := []) ⟨rfl, trivial⟩ ⟨fenv_rsp hA'.rsp, trivial⟩ trivial trivial
        trivial
    have hm1 : Match env1 bitS st.data :=
      ((hm1a.withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)).withVReg .mm2
        (vecOk_vreg .mm2)
    obtain ⟨hrsp1, hr11, hk1, hmem1, hv1⟩ := wBit_S0
    refine walk_thenIn hp wBit_eq hwf1 hin1 (by simp [AllOf, Stop.RetOk]) hpc hm1
      ⟨fun st1 ⟨hm1', _, hpc1⟩ ↦ ?_, trivial⟩
    simp only [Stop.Ok] at hpc1
    have hs1 : PSame st.data st1.data := leaf_same hwf1 hm1' hA'.rsp hmem1 hrsp1
      (by simp only [keepsAll, List.all_cons] at hk1 ⊢; simp_all) hv1
    have hk1' : ∀ r ∈ [Reg64.rdi, .r14, .r15], reg st1.data r = reg st.data r :=
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm1'.regs r v h) hk1 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp)
    have hoff : reg st1.data .r11 = 0 - BitVec.ofNat 64 (48 * I) :=
      (hm1'.regs .r11 _ hr11).trans (eval_bucketOff (eval_bucketIdx hrdi hr15
        hA'.r10 hA'.maskLt))
    have hA1 := hA'.of_same hs1
    -- `wCmp`: the bucket's key against the key.
    let env2 := fenv m st1.data [(bucketAt ctrl I, 4)] [1]
    -- the matching byte is a full one, naming bucket `I`
    have hjb : pos + b < t.mask + 16 := by have := (hinv.lowest_ge hbit).2.1; omega
    have hfb : (t.ctrl (pos + b)).toNat < 0x80 := by
      rw [(hinv.lowest_ge hbit).2.2]; exact RawTable.h2_lt key
    obtain ⟨hkm, hknw, hkap⟩ := key_region hA1 hjb hfb
    have hwf2 : env2.WFRo := fenv_wf hA1.frame hA1.noWrap (by simpa using ⟨hkm, hknw, hkap⟩)
      (.inl (by simp))
    have hin2 : EnvIn Rd Wr env2 := fenv_in1 hfr (hPI.2 I hIm)
    have hb2 : env2.base 1 = bucketAt ctrl I := fenv_base (r := 0) rfl
    have hm2a : Match env2 (initRo [1] [216, 4] frameRsp [] []
        [(mkAdd64 (.reg .rbp) (.reg .r11), 1, 48)]) st1.data :=
      match_ofMachine_ro (ro := [1]) ⟨rfl, rfl, trivial⟩ ⟨fenv_rsp hA1.rsp, trivial⟩ trivial
        trivial ⟨by
          simp only [eval_mkAdd64, Sym.eval]
          change reg st1.data .rbp + reg st1.data .r11 = _
          rw [hA1.rbp, hoff, hb2]
          exact bucket_alias ctrl I, trivial⟩
    have hm2 : Match env2 cmpS st1.data :=
      ((hm2a.withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)).withVReg .mm2
        (vecOk_vreg .mm2)
    have hkey : env2.load 1 0 4 = BitVec.ofNat 64 (t.key I) :=
      load0_eval (env := env2) (r := 1) (by rw [hb2]; exact hA1.keyW (pos + b) hjb hfb)
    have hzK : zK.eval env2 = decide (key = t.key I) :=
      eval_zK hA1.rdx hA1.keyLt hkey (by have := wordAt_lt (hA1.keyW (pos + b) hjb hfb); omega)
    have hrdi1 : reg st1.data .rdi = BitVec.ofNat 64 pos := (hk1' .rdi (by simp)).trans hrdi
    have hr14' : reg st1.data .r14 = reg st0 .r14 := (hk1' .r14 (by simp)).trans hr14
    have hr151 : reg st1.data .r15 = BitVec.ofNat 64 R := (hk1' .r15 (by simp)).trans hr15
    have hs01 : PSame st0 st1.data := hs.trans hs1
    obtain ⟨hrsp2a, hk2a, hmem2a, hv2a⟩ := wCmp_S0
    obtain ⟨hrsp2b, hr15b, hk2b, hmem2b, hv2b⟩ := wCmp_S1
    obtain ⟨hrsp2d, hrdid, hr14d, hk2d, hmem2d, hv2d⟩ := wCmp_S3
    refine walk_thenIn hp wCmp_eq hwf2 hin2 (by simp [AllOf, Stop.RetOk]) hpc1 hm2
      ⟨fun st2 ⟨hm2', hc, hpc2⟩ ↦ ?_, fun st2 ⟨hm2', hc, hpc2⟩ ↦ ?_,
        fun st2 ⟨hm2', _, hpc2⟩ ↦ leaf_panic hp (by decide) hwf2 hm2' hA1.frame hA1.noWrap hfr
          wCmp_S2 hpc2 fun _ h ↦ .inl h,
        fun st2 ⟨hm2', hc, hpc2⟩ ↦ ?_, trivial⟩
    · -- The hit.
      simp only [CondsOk, AllOf, hzK, decide_eq_true_eq, and_true] at hc
      have hs2 : PSame st1.data st2.data := leaf_same hwf2 hm2' hA1.rsp hmem2a hrsp2a
        (by simp only [keepsAll, List.all_cons] at hk2a ⊢; simp_all) hv2a
      have hr112 : reg st2.data .r11 = reg st1.data .r11 :=
        reg_of_keepsAll (fun r v h ↦ hm2'.regs r v h) hk2a (by simp)
      exact .done _ (.inr (.inl ⟨b, bitInv_hit hinv hbit hlow hc.symm, hpc2, hs01.trans hs2,
        hr112.trans hoff⟩))
    · -- The next matching byte.
      simp only [CondsOk, AllOf, hzK, eval_zB (env := env2) hr151 (by omega) hR,
        Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, and_true] at hc
      obtain ⟨hR', hk⟩ := hc
      have hs2 : PSame st1.data st2.data := leaf_same hwf2 hm2' hA1.rsp hmem2b hrsp2b
        (by simp only [keepsAll, List.all_cons] at hk2b ⊢; simp_all) hv2b
      have hk2 : ∀ r ∈ [Reg64.rdi, .r14], reg st2.data r = reg st1.data r :=
        fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm2'.regs r v h) hk2b (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> simp)
      have hlt : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
      exact bit_loop hp hA hfr hPI hpos n (R &&& (R - 1)) (b + 1) st2 (by omega) hpc2 (hs01.trans hs2)
        ((hk2 .rdi (by simp)).trans hrdi1) ((hk2 .r14 (by simp)).trans hr14')
        ((hm2'.regs .r15 _ hr15b).trans (eval_clrLow hr151 (by omega) hR)) hR' hlt
        (bitInv_next hinv hbit hlow (Ne.symm hk))
    · -- No hit in the group: the next group.
      simp only [CondsOk, AllOf, hzK, eval_zB (env := env2) hr151 (by omega) hR,
        Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq, decide_eq_false_iff_not,
        and_true] at hc
      obtain ⟨-, hR', hk⟩ := hc
      have hs2 : PSame st1.data st2.data := leaf_same hwf2 hm2' hA1.rsp hmem2d hrsp2d
        (by simp only [keepsAll] at hk2d ⊢; exact hk2d) hv2d
      have hinv' := bitInv_next hinv hbit hlow (Ne.symm hk)
      rw [hR'] at hinv'
      refine .done _ (.inr (.inr ⟨bitInv_none hinv', hpc2, hs01.trans hs2, ?_, ?_⟩))
      · refine (hm2'.regs .rdi _ hrdid).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        change BitVec.ofNat 64 16 + (reg st1.data .r14 + reg st1.data .rdi) = _
        rw [hr14', hrdi1]
      · refine (hm2'.regs .r14 _ hr14d).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        change BitVec.ofNat 64 16 + reg st1.data .r14 = _
        rw [hr14']

/-! ## The groups -/

/-- **The groups** (`L13`, directive `102`): from a group whose position and stride are those of a
call of `RawTable.probe` that finds bucket `i`, the machine reaches the hit at `i`, or a panic. -/
theorem group_loop (hp : Placed code k) {m st0 : MachineData} {t : RawTable Over}
    {ctrl : BitVec 64} {key i : Nat} (hA : ProbeAt m t ctrl key st0) (hfr : FrameIn Rd Wr m)
    (hPI : ProbeIn Rd t ctrl) :
    ∀ fuel pos stride (st : MachineState), st.pc = Host.addrOf (k + 102) →
      PSame st0 st.data → (reg st.data .rdi).toNat &&& t.mask = pos →
      (reg st.data .r14).toNat = stride % 2 ^ 64 → t.probe key fuel pos stride = some i →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ AtStop st' ∨ ProbeDone k st0 i st') st
  | 0, _, _, _, _, _, _, _, h => by simp [RawTable.probe] at h
  | fuel + 1, pos, stride, st, hpc, hs, hpos, hstr, hprobe => by
    have hA' := hA.of_same hs
    have hposm : pos ≤ t.mask := hpos ▸ Nat.and_le_right
    obtain ⟨hgm, hgnw, hgap⟩ := group_region hA' hposm
    let env := fenv m st.data [(ctrl + BitVec.ofNat 64 pos, 16)] [1]
    have hwf : env.WFRo := fenv_wf hA'.frame hA'.noWrap (by simpa using ⟨hgm, hgnw, hgap⟩)
      (.inl (by simp))
    have hin : EnvIn Rd Wr env := fenv_in1 hfr fun i hi ↦ by
      rw [ctrl_add]
      exact hPI.1 _ (by omega)
    have hb1 : env.base 1 = ctrl + BitVec.ofNat 64 pos := fenv_base (r := 0) rfl
    have hand : reg st.data .rdi &&& reg st.data .r10 = BitVec.ofNat 64 pos := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, hA'.r10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA'.maskLt, hpos,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hposm hA'.maskLt)]
    have hma : Match env (initRo [1] [216, 16] frameRsp [] []
        [(mkAdd64 (.reg .rbp) (mkBin .and .W64 (.reg .rdi) (.reg .r10)), 1, 0)]) st.data :=
      match_ofMachine_ro (ro := [1]) ⟨rfl, rfl, trivial⟩ ⟨fenv_rsp hA'.rsp, trivial⟩ trivial
        trivial ⟨by
          simp only [eval_mkAdd64, eval_mkBin, Sym.eval, BinOp.apply, low_W64, ext_W64]
          change reg st.data .rbp + (reg st.data .rdi &&& reg st.data .r10) = _
          rw [hA'.rbp, hand, hb1]
          exact (BitVec.add_zero _).symm, trivial⟩
    have hm : Match env grpS st.data :=
      ((hma.withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)).withVReg .mm2
        (vecOk_vreg .mm2)
    -- The group's `h2` mask.
    have hbytes : ∀ j, ((grpMask.eval env).toNat).testBit j =
        (decide (j < 16) && t.ctrl (pos + j) == h2 (foldHash key)) := fun j ↦ by
      rw [grpMask_testBit]
      by_cases hj : j < 16
      · rw [byteV_grpL hj, byteV_h2L hj, hb1, ctrl_add]
        simp only [show env.mem0 = st.data.dmem from rfl,
          show env.zmms .mm1 = st.data.zmms.get512 .mm1 from rfl]
        rw [hA'.ctrlB (pos + j) (by omega), hA'.h2 j hj, Option.getD_some, uint8_beq_toNat]
      · simp [hj]
    set R := (grpMask.eval env).toNat with hRdef
    have hinv : BitInv t key pos R 0 := bitInv_start hbytes
    have hRlt : R < 2 ^ 16 := grpMask_lt
    obtain ⟨hrsp1, hrdi1, hr141, hk1, hmem1, hv1⟩ := wGrp_S1
    obtain ⟨hrsp2, hrdi2, hr152, hk2, hmem2, hv2⟩ := wGrp_S2
    -- The next group, from either walk.
    have hnext : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 102) → PSame st0 st'.data →
        (List.range 16).find? (t.hit key pos) = none →
        reg st'.data .rdi = 16#64 + (reg st.data .r14 + BitVec.ofNat 64 pos) →
        reg st'.data .r14 = 16#64 + reg st.data .r14 →
        Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ AtStop st' ∨ ProbeDone k st0 i st') st' := by
      intro st' hpc' hs' hf hrdi' hr14'
      have := hA'.maskLt
      refine group_loop hp hA hfr hPI fuel ((pos + stride + 16) &&& t.mask) (stride + 16) st' hpc' hs'
        ?_ ?_ (probe_next hf hprobe)
      · rw [hrdi', BitVec.toNat_add, BitVec.toNat_add, hstr, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, ← and_mask_mod (x := pos + stride + 16) hA'.maskLt]
        congr 1
        omega
      · rw [hr14', BitVec.toNat_add, hstr, BitVec.toNat_ofNat]
        omega
    refine walk_thenIn hp wGrp_eq hwf hin (by simp [AllOf, Stop.RetOk]) hpc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ leaf_panic hp (by decide) hwf hm1 hA'.frame hA'.noWrap hfr wGrp_S0
          hpc1 fun _ h ↦ .inl h,
        fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
    · -- No `h2` byte: the next group.
      simp only [CondsOk, AllOf, eval_zX, decide_eq_true_eq, and_true] at hc
      have hs1 : PSame st.data st1.data := leaf_same hwf hm1 hA'.rsp hmem1 hrsp1 hk1 hv1
      have hR0 : R = 0 := hc.2
      have hinv0 : BitInv t key pos 0 0 := hR0 ▸ hinv
      refine hnext st1 hpc1 (hs.trans hs1) (bitInv_none hinv0) ?_ ?_
      · refine (hm1.regs .rdi _ hrdi1).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        change BitVec.ofNat 64 16 + (reg st.data .r14 + (reg st.data .rdi &&& reg st.data .r10)) = _
        rw [hand]
      · refine (hm1.regs .r14 _ hr141).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rfl
    · -- A matching byte: the scan.
      simp only [CondsOk, AllOf, eval_zX, decide_eq_false_iff_not, and_true] at hc
      have hs1 : PSame st.data st1.data := leaf_same hwf hm1 hA'.rsp hmem2 hrsp2
        (by simp only [keepsAll, List.all_cons] at hk2 ⊢; simp_all) hv2
      have hr14k : reg st1.data .r14 = reg st.data .r14 :=
        reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hk2 (by simp)
      have hrdi : reg st1.data .rdi = BitVec.ofNat 64 pos := by
        refine (hm1.regs .rdi _ hrdi2).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        exact hand
      have hr15 : reg st1.data .r15 = BitVec.ofNat 64 R :=
        (hm1.regs .r15 _ hr152).trans (toNat_ofNat_toNat _).symm
      -- The scan, from the walk's state: its outcomes in `st`'s terms.
      have hscan := bit_loop hp (hA.of_same hs) hfr hPI hposm 17 R 0 st1 (by omega) hpc1 hs1 hrdi hr14k
        hr15 hc hRlt hinv
      refine hscan.bindR fun st2 h ↦ ?_
      rcases h with h | ⟨j, hf, hpc2, hs2, hr11⟩ | ⟨hf, hpc2, hs2, hrdi2', hr142⟩
      · exact .done _ (.inl h)
      · rw [← probe_hit hf hprobe] at hr11
        exact .done _ (.inr ⟨hpc2, hs.trans hs2, hr11⟩)
      · exact hnext st2 hpc2 (hs.trans hs2) hf hrdi2' hr142

/-- **The probe** from `L13` (directive `102`), RDI the key's hash and R14 zero, for a key the
table holds at bucket `i` (`RawTable.find`): the hit at `i`, or a panic. -/
theorem probe_spec (hp : Placed code k) {m : MachineData} {t : RawTable Over}
    {ctrl : BitVec 64} {key i : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 102))
    (hA : ProbeAt m t ctrl key st.data) (hfr : FrameIn Rd Wr m) (hPI : ProbeIn Rd t ctrl)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 (foldHash key)) (hr14 : reg st.data .r14 = 0#64)
    (hfind : t.find key = some i) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ AtStop st' ∨ ProbeDone k st.data i st') st :=
  group_loop hp hA hfr hPI (t.mask + 1) _ 0 st hpc (PSame.refl _) (by
      rw [hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverAsm.Model.Segments.RawTable.foldHash_lt
        key)]) (by rw [hr14]; rfl) hfind

end

end ProverX64V3Clmul.Pool.Fixups
