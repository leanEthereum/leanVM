module

public import X86.Pilot.MapErrFree
public import X86.Pilot.PushKit
public meta import X86.Code.F.Map_err
public meta import X86.Sym
import all Kraken.Mem

/-!
# `Result::map_err`: from directive 37 and from directive 68

A point's walk runs in an environment of the frame and the destination's first 16 bytes (`envPt`). From 37 (`from37`)
the fault's buffer is freed or not, as `innerP` says, to the point at 68 with every block freed; from 68 (`from68`) the
error is written and the function returns with `Post`.
-/

namespace X86.Pilot.MapErr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DropKit X86.Pilot.MapErrWalks
  X86.Code.F.Map_err

@[expose] public section

theorem wordN_shift {d d' : DataMem} {a a' : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    wordN d' a' n = wordN d a n := by
  unfold wordN Mem.loadInt Mem.loadBytes
  rw [List.map_congr_left fun i hi => h i (List.mem_range.mp hi)]

theorem off_add (b : BitVec 64) {o i : Nat} (ho : 8 ≤ o) :
    b + BitVec.ofNat 64 o + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (8 + (o - 8 + i)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show o + i = 8 + (o - 8 + i) by omega]

theorem and0_ne2 {y : BitVec 64} (h : eqW .W64 (BinOp.apply .and .W64 y y) 0 = true) : eqW .W64 y 2 = false := by
  simp only [eqW, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h ⊢
  rw [h]
  decide

theorem eq1_ne2 {y : BitVec 64} (h : eqW .W64 y 1 = true) : eqW .W64 y 2 = false := by
  simp only [eqW, CmpOp.apply, low_W64, beq_iff_eq] at h ⊢
  rw [h]
  decide

theorem not_true {b : Bool} (h : (!b) = true) : b = false := by simpa using h
theorem not_false {b : Bool} (h : (!b) = false) : b = true := by simpa using h

variable [AllocModel]

/-- A word of the error's copy is the source's. -/
theorem loc_word {m d : MachineData} {L : List (BitVec 64 × Nat)} (hk : Keep m L d) {o : Nat} (ho : 8 ≤ o)
    (ho' : o + 8 ≤ 96) : word d.dmem (R m + BitVec.ofNat 64 o) = eAt m o :=
  PushKit.word_shift fun i hi => by rw [off_add _ ho, off_add _ ho]; exact hk.loc _ (by omega)

theorem loc_word4 {m d : MachineData} {L : List (BitVec 64 × Nat)} (hk : Keep m L d) :
    wordN d.dmem (R m + BitVec.ofNat 64 32) 4 = e4At m 32 :=
  wordN_shift fun i hi => by rw [off_add _ (by decide), off_add _ (by decide)]; exact hk.loc _ (by omega)

/-- A block of `blks` and the frame, the destination. -/
theorem blk_apart {m : MachineData} (hpre : Pre m) {b : BitVec 64 × Nat} (hb : b ∈ blks m) :
    NoWrap b.1 b.2 ∧ Apart (R m) 120 b.1 b.2 ∧ Apart (outOf m) 120 b.1 b.2 := by
  obtain ⟨hR, hW, h0, w0, -, -, -, -, -, -, -, -⟩ := geo hpre
  obtain ⟨-, -, -, bN, -, bW, bO⟩ := hpre.own b hb
  refine ⟨bN, ?_, bO.symm⟩
  unfold Apart at bW ⊢
  omega_only [bW, hR, hW, h0]

/-- The frame and the destination's first 16 bytes stay data memory at a point. -/
theorem pt_mapped {m d : MachineData} (hpre : Pre m) {L : List (BitVec 64 × Nat)} (hp : Keep m L d)
    (hpf : ∃ r, blks m = L ++ r) : Mapped d.dmem (R m) 120 ∧ Mapped d.dmem (outOf m) 120 := by
  obtain ⟨r, hr⟩ := hpf
  exact ⟨hp.eff.mapped (frame_ok hpre).1 (frame_ok hpre).2 fun b hb =>
    ⟨(blk_apart hpre (mem_of_pfx hr hb)).1, (blk_apart hpre (mem_of_pfx hr hb)).2.1⟩,
    hp.eff.mapped hpre.oM hpre.oN fun b hb =>
    ⟨(blk_apart hpre (mem_of_pfx hr hb)).1, (blk_apart hpre (mem_of_pfx hr hb)).2.2⟩⟩

/-- The stack window as a number, for `Eff.walk`. -/
theorem wNG {m : MachineData} (hpre : Pre m) :
    NoWrap (W m) (stack + 112) ∧ Apart (W m) (stack + 112) base size := by
  have wN : NoWrap (W m) (stack + 112 + 8) := hpre.stk.wNw
  have wG : Apart (W m) (stack + 112 + 8) base size := hpre.stk.wG
  exact ⟨wN.mono (by omega), wG.mono (by omega) (Nat.le_refl _)⟩

/-- A frame byte from offset 8 misses the call slot. -/
theorem slot_out {m : MachineData} (hpre : Pre m) {o j : Nat} (hj : 8 ≤ o + j) (hj' : o + j < 120) :
    ¬InRange (R m) 8 (R m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  obtain ⟨hR, hW, h0, w0, -, -, -, -, -, -, -, -⟩ := geo hpre
  have := frame_byte hpre hj hj'
  rw [inRange_iff (by omega_only [hR, hW, h0, w0])]
  omega_only [this]

variable [Host]

/-- The environment of a point: the frame, the destination's first 16 bytes. -/
def envPt (m d : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(R m, 120), (outOf m, 16)] (fun _ => 0) ret

theorem envPt_ok {m d : MachineData} (hpre : Pre m) {L : List (BitVec 64 × Nat)} (hp : Pt m L d) (ret : BitVec 64) :
    (envPt m d ret).WF ∧ Match (envPt m d ret) S37 d := by
  obtain ⟨hR, hW, h0, w0, oN, -, oW, -, -, -, -, -⟩ := geo hpre
  obtain ⟨r, hr⟩ := hp.pfx
  have hRm := hp.keep.eff.mapped (frame_ok hpre).1 (frame_ok hpre).2 fun b hb =>
    ⟨(blk_apart hpre (mem_of_pfx hr hb)).1, (blk_apart hpre (mem_of_pfx hr hb)).2.1⟩
  have hoM := hp.keep.eff.mapped (hpre.oM.mono (n' := 16) (by decide)) (hpre.oN.mono (n' := 16) (by decide))
    fun b hb => ⟨(blk_apart hpre (mem_of_pfx hr hb)).1,
      ((blk_apart hpre (mem_of_pfx hr hb)).2.2).mono (by decide) (Nat.le_refl _)⟩
  have hRn := (frame_ok hpre).2
  have hoN : NoWrap (outOf m) 16 := hpre.oN.mono (by decide)
  have ro : (R m).toNat + 120 ≤ (outOf m).toNat ∨ (outOf m).toNat + 16 ≤ (R m).toNat := by
    omega_only [hR, hW, h0, w0, oW]
  have hRn' := hRn
  have hoN' := hoN
  unfold NoWrap at hRn' hoN'
  have hrsp := hp.rsp
  have hrbx := hp.keep.rbx
  refine ⟨by unfold envPt; env_with [⟨hRm, hRn⟩, ⟨hoM, hoN⟩] [ro, hRn', hoN'], ?_⟩
  unfold envPt
  match_with using [S37] [hrsp, hrbx] []

/-- A point after a walk that writes nothing. -/
theorem pt_cut {m d d' : MachineData} (hpre : Pre m) {L : List (BitVec 64 × Nat)} (hp : Pt m L d)
    {ret : BitVec 64} {S : SState} (hm' : Match (envPt m d ret) S d') (hc : cOk S = true) : Pt m L d' := by
  obtain ⟨hwf, -⟩ := envPt_ok hpre hp ret
  obtain ⟨r, hr⟩ := hp.pfx
  simp only [cOk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hbx, hsp⟩, hks⟩, hmem⟩, -⟩ := hc
  have hd : d'.dmem = d.dmem := hm'.dmem_eq hwf hmem
  have k := hp.keep
  obtain ⟨wN, wG⟩ := wNG hpre
  refine ⟨(reg_of hm' hsp).trans (eval_ptr rfl 8), ⟨(reg_of hm' hbx).trans (ptr0 rfl),
    (reg_all hm' hks (by simp)).trans k.rbp,
    (reg_all hm' hks (by simp)).trans k.r12, (reg_all hm' hks (by simp)).trans k.r13,
    (reg_all hm' hks (by simp)).trans k.r14, (reg_all hm' hks (by simp)).trans k.r15, by rw [hd]; exact k.push,
    by rw [hd]; exact k.ret, fun i hi => by rw [hd]; exact k.loc i hi,
    Eff.walk k.eff (fun b hb => clear_of hpre (mem_of_pfx hr hb)) wN wG (SameOutside.of_eq hd _)
      (fun q h => by rw [hd]; exact h) hm'.df⟩, hp.pfx⟩

/-- A call of `free` after a walk that writes the return address only, on the copy's word at `o`. -/
theorem cl_call {m d d' : MachineData} (hpre : Pre m) {L : List (BitVec 64 × Nat)} (hp : Pt m L d)
    {ret : BitVec 64} {S : SState} (hm' : Match (envPt m d ret) S d') (hk : kOk S = true) {o : Nat} (ho : 8 ≤ o)
    (ho' : o + 8 ≤ 96) (hdi : S.reg .rdi = some (.load 0 o 8)) (hb : ∃ r, blks m = L ++ blk m (eAt m o) :: r) :
    Cl m L (blk m (eAt m o)) d' := by
  obtain ⟨hwf, -⟩ := envPt_ok hpre hp ret
  obtain ⟨r, hr⟩ := hp.pfx
  obtain ⟨hRm, -⟩ := pt_mapped hpre hp.keep hp.pfx
  simp only [kOk, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨⟨hbx, hsp⟩, hks⟩, -⟩, hww⟩, -⟩ := hk
  have k := hp.keep
  obtain ⟨wN, wG⟩ := wNG hpre
  have hf : SameOutside d.dmem d'.dmem (InRange (R m) 8) := by
    have h := hm'.sameOutside_range hwf hww (r := 0) (sz := 120) (lo := 0) (hi := 8) rfl
      ((frame_ok hpre).2.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  refine ⟨(reg_of hm' hsp).trans (ptr0 rfl), ?_, ⟨(reg_of hm' hbx).trans (ptr0 rfl),
    (reg_all hm' hks (by simp)).trans k.rbp, (reg_all hm' hks (by simp)).trans k.r12,
    (reg_all hm' hks (by simp)).trans k.r13, (reg_all hm' hks (by simp)).trans k.r14,
    (reg_all hm' hks (by simp)).trans k.r15,
    (hf.word fun j hj => slot_out hpre (o := 104) (j := j) (by omega) (by omega)).trans k.push,
    (hf.word fun j hj => slot_out hpre (o := 112) (j := j) (by omega) (by omega)).trans k.ret, fun i hi => ?_,
    Eff.walk k.eff (fun b hb => clear_of hpre (mem_of_pfx hr hb)) wN wG
      (hf.mono fun q h => frame_in hpre (h.mono (by decide))) (hm'.kept hwf) hm'.df⟩, hb⟩
  · refine (reg_of hm' hdi).trans ?_
    show (envPt m d ret).load 0 o 8 = _
    rw [envPt, load_eq (r := 0) rfl hRm (by omega), loc_word k ho ho']
    rfl
  · have := slot_out hpre (o := 8) (j := i) (by omega) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    rw [hf _ this]
    exact k.loc i hi

/-- **From directive 37**: the fault's buffer freed as `innerP` says, to the point at 68, every block freed. -/
theorem from37 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {L : List (BitVec 64 × Nat)} (hL : blks m = L ++ (innerP m).map (blk m))
    {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 37)) (hpt : Pt m L st.data) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 68) ∧ Pt m (blks m) st'.data) st := by
  obtain ⟨hwf, hm⟩ := envPt_ok hpre hpt (Host.addrOf (k + 68)).toBitVec
  obtain ⟨hRm, -⟩ := pt_mapped hpre hpt.keep hpt.pfx
  ok_split w37_ok with c0 c1 k2 r2 c3 k4 r4
  have h32 : (envPt m st.data (Host.addrOf (k + 68)).toBitVec).load 0 32 4 = e4At m 32 := by
    rw [envPt, load_eqN (r := 0) rfl hRm (by decide)]
    exact loc_word4 hpt.keep
  have hw : ∀ o, 8 ≤ o → o + 8 ≤ 96 →
      (envPt m st.data (Host.addrOf (k + 68)).toBitVec).load 0 o 8 = eAt m o :=
    fun o h1 h2 => by rw [envPt, load_eq (r := 0) rfl hRm (by omega)]; exact loc_word hpt.keep h1 h2
  have h40 := hw 40 (by decide) (by decide)
  have h48 := hw 48 (by decide) (by decide)
  have cut : innerP m = [] → ∀ st' : MachineState, st'.pc = Host.addrOf (k + 68) →
      Match (envPt m st.data (Host.addrOf (k + 68)).toBitVec) w37.S0 st'.data ∨
        Match (envPt m st.data (Host.addrOf (k + 68)).toBitVec) w37.S1 st'.data ∨
        Match (envPt m st.data (Host.addrOf (k + 68)).toBitVec) w37.S3 st'.data →
      Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 68) ∧ Pt m (blks m) st'.data) st' := by
    intro hi st' hpc' hm'
    have hb : blks m = L := by rw [hL, hi, List.map_nil, List.append_nil]
    rw [hb]
    rcases hm' with hm' | hm' | hm'
    · exact .done _ ⟨hpc', pt_cut hpre hpt hm' c0⟩
    · exact .done _ ⟨hpc', pt_cut hpre hpt hm' c1⟩
    · exact .done _ ⟨hpc', pt_cut hpre hpt hm' c3⟩
  have call : ∀ o, 8 ≤ o → o + 8 ≤ 96 → innerP m = [eAt m o] → ∀ (S : SState) (st' : MachineState),
      Stop.Ok (envPt m st.data (Host.addrOf (k + 68)).toBitVec) k st' (.call "free" 68) →
      Match (envPt m st.data (Host.addrOf (k + 68)).toBitVec) S st'.data → kOk S = true →
      S.reg .rdi = some (.load 0 o 8) →
      Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 68) ∧ Pt m (blks m) st'.data) st' := by
    intro o h1 h2 hi S st' hpc' hm' hk hdi
    have hb : blks m = L ++ [blk m (eAt m o)] := by rw [hL, hi]; rfl
    refine Eventually.mono (free_step hfree hpre hpc' (cl_call hpre hpt hm' hk h1 h2 hdi ⟨[], hb⟩))
      fun st2 ⟨hpc2, hpt2⟩ => ⟨hpc2, by rw [hb]; exact hpt2⟩
  refine walk_then hp w37 hwf (by unfold envPt; walk_ret) hpc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · have a5 : eqW .W32 (e4At m 32) 5 = false := not_true (by rw [← h32]; exact hc.1)
    exact cut (by simp only [innerP, a5]; rfl) st' hpc' (.inl hm')
  · have a5 : eqW .W32 (e4At m 32) 5 = true := not_false (by rw [← h32]; exact hc.2.2.1)
    have a0 : eqW .W64 (BinOp.apply .and .W64 (tagF (eAt m 40)) (tagF (eAt m 40))) 0 = true := by
      rw [← h40]; exact hc.2.1
    have a48 : eqW .W64 (eAt m 48) 0 = true := by rw [← h48]; exact hc.1
    exact cut (by simp only [innerP, a5, and0_ne2 a0, a48]; rfl) st' hpc' (.inr (.inl hm'))
  · have a5 : eqW .W32 (e4At m 32) 5 = true := not_false (by rw [← h32]; exact hc.2.2.1)
    have a0 : eqW .W64 (BinOp.apply .and .W64 (tagF (eAt m 40)) (tagF (eAt m 40))) 0 = true := by
      rw [← h40]; exact hc.2.1
    have a48 : eqW .W64 (eAt m 48) 0 = false := by rw [← h48]; exact hc.1
    exact call 56 (by decide) (by decide) (by simp only [innerP, a5, and0_ne2 a0, a48]; rfl) _ st' hpc' hm' k2 r2
  · have a5 : eqW .W32 (e4At m 32) 5 = true := not_false (by rw [← h32]; exact hc.2.2.2.1)
    have a1 : eqW .W64 (tagF (eAt m 40)) 1 = true := by rw [← h40]; exact hc.2.1
    have a48 : eqW .W64 (eAt m 48) 0 = true := by rw [← h48]; exact hc.1
    exact cut (by simp only [innerP, a5, eq1_ne2 a1, a48]; rfl) st' hpc' (.inr (.inl hm'))
  · have a5 : eqW .W32 (e4At m 32) 5 = true := not_false (by rw [← h32]; exact hc.2.2.2.1)
    have a1 : eqW .W64 (tagF (eAt m 40)) 1 = true := by rw [← h40]; exact hc.2.1
    have a48 : eqW .W64 (eAt m 48) 0 = false := by rw [← h48]; exact hc.1
    exact call 56 (by decide) (by decide) (by simp only [innerP, a5, eq1_ne2 a1, a48]; rfl) _ st' hpc' hm' k2 r2
  · have a5 : eqW .W32 (e4At m 32) 5 = true := not_false (by rw [← h32]; exact hc.2.2.2.2.1)
    have a2 : eqW .W64 (tagF (eAt m 40)) 2 = false := not_true (by rw [← h40]; exact hc.2.1)
    have a48 : eqW .W64 (eAt m 48) 0 = true := by rw [← h48]; exact hc.1
    exact cut (by simp only [innerP, a5, a2, a48]; rfl) st' hpc' (.inr (.inl hm'))
  · have a5 : eqW .W32 (e4At m 32) 5 = true := not_false (by rw [← h32]; exact hc.2.2.2.2.1)
    have a2 : eqW .W64 (tagF (eAt m 40)) 2 = false := not_true (by rw [← h40]; exact hc.2.1)
    have a48 : eqW .W64 (eAt m 48) 0 = false := by rw [← h48]; exact hc.1
    exact call 56 (by decide) (by decide) (by simp only [innerP, a5, a2, a48]; rfl) _ st' hpc' hm' k2 r2
  · have a5 : eqW .W32 (e4At m 32) 5 = true := not_false (by rw [← h32]; exact hc.2.2.2.2.1)
    have a2 : eqW .W64 (tagF (eAt m 40)) 2 = true := not_false (by rw [← h40]; exact hc.2.1)
    have a40 : eqW .W64 (eAt m 40) 0 = true := by rw [← h40]; exact hc.1
    exact cut (by simp only [innerP, a5, a2, a40]; rfl) st' hpc' (.inr (.inr hm'))
  · have a5 : eqW .W32 (e4At m 32) 5 = true := not_false (by rw [← h32]; exact hc.2.2.2.2.1)
    have a2 : eqW .W64 (tagF (eAt m 40)) 2 = true := not_false (by rw [← h40]; exact hc.2.1)
    have a40 : eqW .W64 (eAt m 40) 0 = false := by rw [← h40]; exact hc.1
    exact call 48 (by decide) (by decide) (by simp only [innerP, a5, a2, a40]; rfl) _ st' hpc' hm' k4 r4

/-- **From directive 34**: the function name's buffer freed, to the point at 37. -/
theorem from34 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) (hL : blks m = blk m (eAt m 16) :: (innerP m).map (blk m)) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 34)) (hpt : Pt m [] st.data) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 37) ∧
      Pt m [blk m (eAt m 16)] st'.data) st := by
  obtain ⟨hwf, hm⟩ := envPt_ok hpre hpt (Host.addrOf (k + 37)).toBitVec
  ok_split w34_ok with k0 r0
  exact walk_then hp w34 hwf (by unfold envPt; walk_ret) hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ =>
    free_step hfree hpre hpc' (cl_call hpre hpt hm' k0 (o := 16) (by decide) (by decide) r0 ⟨_, hL⟩), trivial⟩

/-- **From directive 68**: the error written, the return. -/
theorem from68 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hE : isErr m = true)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 68)) (hpt : Pt m (blks m) st.data) :
    Eventually (step1 Host.exe) (Ret m) st := by
  obtain ⟨hwf, hm⟩ := envPt_ok hpre hpt 0
  obtain ⟨hRm, hoM⟩ := pt_mapped hpre hpt.keep hpt.pfx
  ok_split w68_ok with pops sp m0 m8 ww rg
  have k := hpt.keep
  have b0 := base_nw (self := ‹AllocModel›)
  refine walk_then hp w68 hwf (by unfold envPt; walk_ret) hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (outOf m) 16) := by
    have h := hm'.sameOutside_range hwf ww (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl
      (hpre.oN.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hoN16 : NoWrap (outOf m) 16 := hpre.oN.mono (by decide)
  have hl : ∀ q, live st'.data.dmem q = live st.data.dmem q :=
    MallocKit.live_eq hf fun i hi => not_inRange_of_apart (hpre.oG.mono (by decide) (Nat.le_refl _)).symm b0 hoN16 hi
  have hw : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym w68.S0.mem 1 o 8).eval (envPt m st.data 0) := fun o ho =>
    hm'.word hwf (r := 1) (sz := 16) (by rw [rg]; rfl) rfl ho
  obtain ⟨f1, l1, s1, k1, d1⟩ := k.eff
  refine ⟨exit_ret (r := 0) rfl hRm (o := 112) (by decide) k.ret hpc',
    exit_rsp hm' rfl sp (k := 120) (R_ret8 m), ?_⟩
  unfold Post
  refine ⟨fun h => Bool.noConfusion (hE.symm.trans h), fun _ => ⟨?_, ?_⟩, fun b hb => ⟨fun i hi => ?_, ?_⟩,
    fun q hq => ?_, ?_,
    ⟨exit_saved hm' (r := 0) rfl hRm pops (fun p hp => ?_) fun q hq hn => ?_,
      fun q hq hd => hm'.kept hwf q (k1 q hq hd), hm'.df.trans d1⟩⟩
  · have := hw 0 (by decide)
    rw [m0] at this
    simp only [BitVec.add_zero] at this
    exact this
  · rw [hw 8 (by decide), m8]
    rfl
  · obtain ⟨bN, -, bO⟩ := blk_apart hpre hb
    rw [hf _ (not_inRange_of_apart (bO.symm.mono (Nat.le_refl _) (by decide)) bN hoN16 hi)]
    exact (f1 b hb).1 i hi
  · rw [hl]; exact (f1 b hb).2
  · rw [hl]; exact l1 q hq
  · refine (s1.trans hf).mono fun q h => ?_
    rcases h with (h | h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (h.mono (by decide))))
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨by decide, k.push⟩
  · have hm6 := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm6
    rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) hn
    · exact k.rbp
    · exact k.r12
    · exact k.r13
    · exact k.r14
    · exact k.r15

end

end X86.Pilot.MapErr
