module

public import NativeRustcX64.SphincsVerify.Layers.Cmp
public import NativeRustcX64.SphincsVerify.Layers.Tree1

/-!
# The final comparison (`b95` to `b113`, x86-64)

`b95` copies the last root (`3272`, 18 bytes) to `72` and compares its first byte with `PK.root`'s
(`34`); `b96` to `b112` compare the other 17; `b113` returns `1` through the epilogue, and any
difference returns `0` (`b116`). `final_cmp`: the machine returns whether the root is `PK.root`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.SphincsVerifyProof.Parse
  NativeRustcX64.Sphincs.SphincsVerify LeanVM.Protocol.KeccakHash

public section

theorem low8_load8 [Labels] (env : Env) {r o : Nat} {bs : List UInt8}
    (h : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 o) bs) (hl : 8 ≤ bs.length) :
    low .W8 (env.load r o 8) = BitVec.ofNat 8 (bs[0]'(by omega)).toNat := by
  cases bs with
  | nil => simp at hl
  | cons a rest =>
    have h8 := bytesAt_take h 8
    simp only [List.take_succ_cons] at h8
    have := low8_load env (a := a) (rest := rest.take 7) (n := 8) h8 (by simp at hl ⊢; omega)
    simpa using this

theorem bytesAt_root [Labels] (r : Run) {d : DataMem} (h : BytesAt d (r.off 16) r.pkB) (k : Nat)
    (hk : k < 18) : BytesAt d (r.off (34 + k)) [(r.pkB.drop 18)[k]'(by simp [r.hpk]; omega)] := by
  have := bytesAt_get h (18 + k) (by rw [r.hpk]; omega)
  rw [Run.off_add, show 16 + (18 + k) = 34 + k by omega] at this
  simp only [List.getElem_drop] at *
  exact this

theorem bytesAt_msg [Labels] (r : Run) {d : DataMem} {s : List UInt8} (h : BytesAt d (r.off 72) s) (k : Nat)
    (hk : k < s.length) : BytesAt d (r.off (72 + k)) [s[k]] := by
  have := bytesAt_get h k hk
  rw [Run.off_add] at this
  exact this

variable (r : Run) [Host]

theorem cmp18 (hp : Placed code r.k) (hpre : r.Pre) {s : List UInt8} (hs : s.length = 18) :
    ∀ m : MachineData, r.Frame m → BytesAt m.dmem (r.off 72) s → BytesAt m.dmem (r.off 16) r.pkB →
      (∀ i (h : i < 18) (h' : i < 18), s[i]'(by omega) = (r.pkB.drop 18)[i]'(by simp [r.hpk]; omega)) →
      Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 18)) ⟨m, r.pc b113Offset⟩ := by
  intro m hF hs72 hpk hall
  have hR : (r.pkB.drop 18).length = 18 := by simp [r.hpk]
  have hsR : s = r.pkB.drop 18 :=
    List.ext_getElem (by omega) fun i hi _ ↦ hall i (by omega) (by omega)
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm₀ := r.match_frame hpre hF (vars := fun _ ↦ 0) (ret := 0) (known := []) (labels := [])
    (bounds := []) (aliases := []) trivial trivial trivial trivial
  have hk' : b113.IsInfixAt (Host.prog) (r.k + b113Offset) :=
    b113_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk' run_b113 hwf (fun _ h ↦ nomatch h) hm₀ fun st hm' hpc ↦ ?_
  have hreg := keepsRegs_regs (rs := [.rsp]) hm₀ hm' (by decide)
  have hd := hm'.dmem_eq hwf (by decide)
  have hF' : r.Frame st.data := Frame_of_same r hF hd (hreg .rsp (by simp))
  simp only [PcOk] at hpc
  have hl52 : Labels.label ".LSphincsVerify_52" = r.pc b117Offset := hp.label label_52_at
  have hpc' : st.pc = r.pc b117Offset := hpc.trans hl52
  obtain ⟨m', pc⟩ := st
  simp only at hpc' hF'
  subst hpc'
  have hax : reg m' .rax = BitVec.ofNat 64 1 := hm'.regs .rax _ rfl
  refine done_of_epilogue r hp hpre m' hF' (v := (s == r.pkB.drop 18)) ?_
  rw [show (s == r.pkB.drop 18) = true by simp [hsR], hax]
  rfl

theorem cmp17 (hp : Placed code r.k) (hpre : r.Pre) {s : List UInt8} (hs : s.length = 18) :
    ∀ m : MachineData, r.Frame m → BytesAt m.dmem (r.off 72) s → BytesAt m.dmem (r.off 16) r.pkB →
      (∀ i (h : i < 17) (h' : i < 18), s[i]'(by omega) = (r.pkB.drop 18)[i]'(by simp [r.hpk]; omega)) →
      Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 18)) ⟨m, r.pc b112Offset⟩ := by
  intro m hF hs72 hpk hpre'
  have hR : (r.pkB.drop 18).length = 18 := by simp [r.hpk]
  refine Eventually.bind (cmp_block r hp hpre b112_in_code (jn := b113Offset) rfl
    (hp.label label_51_at) run_b112 (by decide) (by decide) hF
    (a := s[17]'(by omega)) (b := (r.pkB.drop 18)[17]'(by omega))
    (by
      show low .W8 (UnOp.apply (.zext .W8) .W32 ((r.env m (fun _ ↦ 0) 0).load 0 89 1)) = _
      rw [low8_zext8]
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_msg r hs72 17 (by omega)) rfl)
    (by
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_root r hpk 17 (by omega)) rfl))
    fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
  have hF' : r.Frame m' := Frame_of_same r hF hd (hreg .rsp (by simp))
  by_cases hk : s[17]'(by omega) = (r.pkB.drop 18)[17]'(by omega)
  · have hpc : pc = r.pc b113Offset := h1 hk
    subst hpc
    refine cmp18 r hp hpre hs m' hF' (hd ▸ hs72) (hd ▸ hpk) ?_
    intro i hi hi'
    by_cases hik : i = 17
    · subst hik; exact hk
    · exact hpre' i (by omega) hi'
  · have hpc : pc = r.pc b116Offset := h2 hk
    subst hpc
    refine Eventually.mono (fail_return r hp hpre m' hF') fun st' hd' ↦ ?_
    have : (s == r.pkB.drop 18) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hk (by simp only [e])
    rw [this]
    exact hd'

theorem cmp16 (hp : Placed code r.k) (hpre : r.Pre) {s : List UInt8} (hs : s.length = 18) :
    ∀ m : MachineData, r.Frame m → BytesAt m.dmem (r.off 72) s → BytesAt m.dmem (r.off 16) r.pkB →
      (∀ i (h : i < 16) (h' : i < 18), s[i]'(by omega) = (r.pkB.drop 18)[i]'(by simp [r.hpk]; omega)) →
      Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 18)) ⟨m, r.pc b111Offset⟩ := by
  intro m hF hs72 hpk hpre'
  have hR : (r.pkB.drop 18).length = 18 := by simp [r.hpk]
  refine Eventually.bind (cmp_block r hp hpre b111_in_code (jn := b112Offset) rfl
    (hp.label label_51_at) run_b111 (by decide) (by decide) hF
    (a := s[16]'(by omega)) (b := (r.pkB.drop 18)[16]'(by omega))
    (by
      show low .W8 (UnOp.apply (.zext .W8) .W32 ((r.env m (fun _ ↦ 0) 0).load 0 88 1)) = _
      rw [low8_zext8]
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_msg r hs72 16 (by omega)) rfl)
    (by
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_root r hpk 16 (by omega)) rfl))
    fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
  have hF' : r.Frame m' := Frame_of_same r hF hd (hreg .rsp (by simp))
  by_cases hk : s[16]'(by omega) = (r.pkB.drop 18)[16]'(by omega)
  · have hpc : pc = r.pc b112Offset := h1 hk
    subst hpc
    refine cmp17 r hp hpre hs m' hF' (hd ▸ hs72) (hd ▸ hpk) ?_
    intro i hi hi'
    by_cases hik : i = 16
    · subst hik; exact hk
    · exact hpre' i (by omega) hi'
  · have hpc : pc = r.pc b116Offset := h2 hk
    subst hpc
    refine Eventually.mono (fail_return r hp hpre m' hF') fun st' hd' ↦ ?_
    have : (s == r.pkB.drop 18) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hk (by simp only [e])
    rw [this]
    exact hd'

theorem cmp15 (hp : Placed code r.k) (hpre : r.Pre) {s : List UInt8} (hs : s.length = 18) :
    ∀ m : MachineData, r.Frame m → BytesAt m.dmem (r.off 72) s → BytesAt m.dmem (r.off 16) r.pkB →
      (∀ i (h : i < 15) (h' : i < 18), s[i]'(by omega) = (r.pkB.drop 18)[i]'(by simp [r.hpk]; omega)) →
      Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 18)) ⟨m, r.pc b110Offset⟩ := by
  intro m hF hs72 hpk hpre'
  have hR : (r.pkB.drop 18).length = 18 := by simp [r.hpk]
  refine Eventually.bind (cmp_block r hp hpre b110_in_code (jn := b111Offset) rfl
    (hp.label label_51_at) run_b110 (by decide) (by decide) hF
    (a := s[15]'(by omega)) (b := (r.pkB.drop 18)[15]'(by omega))
    (by
      show low .W8 (UnOp.apply (.zext .W8) .W32 ((r.env m (fun _ ↦ 0) 0).load 0 87 1)) = _
      rw [low8_zext8]
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_msg r hs72 15 (by omega)) rfl)
    (by
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_root r hpk 15 (by omega)) rfl))
    fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
  have hF' : r.Frame m' := Frame_of_same r hF hd (hreg .rsp (by simp))
  by_cases hk : s[15]'(by omega) = (r.pkB.drop 18)[15]'(by omega)
  · have hpc : pc = r.pc b111Offset := h1 hk
    subst hpc
    refine cmp16 r hp hpre hs m' hF' (hd ▸ hs72) (hd ▸ hpk) ?_
    intro i hi hi'
    by_cases hik : i = 15
    · subst hik; exact hk
    · exact hpre' i (by omega) hi'
  · have hpc : pc = r.pc b116Offset := h2 hk
    subst hpc
    refine Eventually.mono (fail_return r hp hpre m' hF') fun st' hd' ↦ ?_
    have : (s == r.pkB.drop 18) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hk (by simp only [e])
    rw [this]
    exact hd'

theorem cmp14 (hp : Placed code r.k) (hpre : r.Pre) {s : List UInt8} (hs : s.length = 18) :
    ∀ m : MachineData, r.Frame m → BytesAt m.dmem (r.off 72) s → BytesAt m.dmem (r.off 16) r.pkB →
      (∀ i (h : i < 14) (h' : i < 18), s[i]'(by omega) = (r.pkB.drop 18)[i]'(by simp [r.hpk]; omega)) →
      Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 18)) ⟨m, r.pc b109Offset⟩ := by
  intro m hF hs72 hpk hpre'
  have hR : (r.pkB.drop 18).length = 18 := by simp [r.hpk]
  refine Eventually.bind (cmp_block r hp hpre b109_in_code (jn := b110Offset) rfl
    (hp.label label_51_at) run_b109 (by decide) (by decide) hF
    (a := s[14]'(by omega)) (b := (r.pkB.drop 18)[14]'(by omega))
    (by
      show low .W8 (UnOp.apply (.zext .W8) .W32 ((r.env m (fun _ ↦ 0) 0).load 0 86 1)) = _
      rw [low8_zext8]
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_msg r hs72 14 (by omega)) rfl)
    (by
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_root r hpk 14 (by omega)) rfl))
    fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
  have hF' : r.Frame m' := Frame_of_same r hF hd (hreg .rsp (by simp))
  by_cases hk : s[14]'(by omega) = (r.pkB.drop 18)[14]'(by omega)
  · have hpc : pc = r.pc b110Offset := h1 hk
    subst hpc
    refine cmp15 r hp hpre hs m' hF' (hd ▸ hs72) (hd ▸ hpk) ?_
    intro i hi hi'
    by_cases hik : i = 14
    · subst hik; exact hk
    · exact hpre' i (by omega) hi'
  · have hpc : pc = r.pc b116Offset := h2 hk
    subst hpc
    refine Eventually.mono (fail_return r hp hpre m' hF') fun st' hd' ↦ ?_
    have : (s == r.pkB.drop 18) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hk (by simp only [e])
    rw [this]
    exact hd'

theorem cmp13 (hp : Placed code r.k) (hpre : r.Pre) {s : List UInt8} (hs : s.length = 18) :
    ∀ m : MachineData, r.Frame m → BytesAt m.dmem (r.off 72) s → BytesAt m.dmem (r.off 16) r.pkB →
      (∀ i (h : i < 13) (h' : i < 18), s[i]'(by omega) = (r.pkB.drop 18)[i]'(by simp [r.hpk]; omega)) →
      Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 18)) ⟨m, r.pc b108Offset⟩ := by
  intro m hF hs72 hpk hpre'
  have hR : (r.pkB.drop 18).length = 18 := by simp [r.hpk]
  refine Eventually.bind (cmp_block r hp hpre b108_in_code (jn := b109Offset) rfl
    (hp.label label_51_at) run_b108 (by decide) (by decide) hF
    (a := s[13]'(by omega)) (b := (r.pkB.drop 18)[13]'(by omega))
    (by
      show low .W8 (UnOp.apply (.zext .W8) .W32 ((r.env m (fun _ ↦ 0) 0).load 0 85 1)) = _
      rw [low8_zext8]
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_msg r hs72 13 (by omega)) rfl)
    (by
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_root r hpk 13 (by omega)) rfl))
    fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
  have hF' : r.Frame m' := Frame_of_same r hF hd (hreg .rsp (by simp))
  by_cases hk : s[13]'(by omega) = (r.pkB.drop 18)[13]'(by omega)
  · have hpc : pc = r.pc b109Offset := h1 hk
    subst hpc
    refine cmp14 r hp hpre hs m' hF' (hd ▸ hs72) (hd ▸ hpk) ?_
    intro i hi hi'
    by_cases hik : i = 13
    · subst hik; exact hk
    · exact hpre' i (by omega) hi'
  · have hpc : pc = r.pc b116Offset := h2 hk
    subst hpc
    refine Eventually.mono (fail_return r hp hpre m' hF') fun st' hd' ↦ ?_
    have : (s == r.pkB.drop 18) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hk (by simp only [e])
    rw [this]
    exact hd'

theorem cmp12 (hp : Placed code r.k) (hpre : r.Pre) {s : List UInt8} (hs : s.length = 18) :
    ∀ m : MachineData, r.Frame m → BytesAt m.dmem (r.off 72) s → BytesAt m.dmem (r.off 16) r.pkB →
      (∀ i (h : i < 12) (h' : i < 18), s[i]'(by omega) = (r.pkB.drop 18)[i]'(by simp [r.hpk]; omega)) →
      Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 18)) ⟨m, r.pc b107Offset⟩ := by
  intro m hF hs72 hpk hpre'
  have hR : (r.pkB.drop 18).length = 18 := by simp [r.hpk]
  refine Eventually.bind (cmp_block r hp hpre b107_in_code (jn := b108Offset) rfl
    (hp.label label_51_at) run_b107 (by decide) (by decide) hF
    (a := s[12]'(by omega)) (b := (r.pkB.drop 18)[12]'(by omega))
    (by
      show low .W8 (UnOp.apply (.zext .W8) .W32 ((r.env m (fun _ ↦ 0) 0).load 0 84 1)) = _
      rw [low8_zext8]
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_msg r hs72 12 (by omega)) rfl)
    (by
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_root r hpk 12 (by omega)) rfl))
    fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
  have hF' : r.Frame m' := Frame_of_same r hF hd (hreg .rsp (by simp))
  by_cases hk : s[12]'(by omega) = (r.pkB.drop 18)[12]'(by omega)
  · have hpc : pc = r.pc b108Offset := h1 hk
    subst hpc
    refine cmp13 r hp hpre hs m' hF' (hd ▸ hs72) (hd ▸ hpk) ?_
    intro i hi hi'
    by_cases hik : i = 12
    · subst hik; exact hk
    · exact hpre' i (by omega) hi'
  · have hpc : pc = r.pc b116Offset := h2 hk
    subst hpc
    refine Eventually.mono (fail_return r hp hpre m' hF') fun st' hd' ↦ ?_
    have : (s == r.pkB.drop 18) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hk (by simp only [e])
    rw [this]
    exact hd'

theorem cmp11 (hp : Placed code r.k) (hpre : r.Pre) {s : List UInt8} (hs : s.length = 18) :
    ∀ m : MachineData, r.Frame m → BytesAt m.dmem (r.off 72) s → BytesAt m.dmem (r.off 16) r.pkB →
      (∀ i (h : i < 11) (h' : i < 18), s[i]'(by omega) = (r.pkB.drop 18)[i]'(by simp [r.hpk]; omega)) →
      Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 18)) ⟨m, r.pc b106Offset⟩ := by
  intro m hF hs72 hpk hpre'
  have hR : (r.pkB.drop 18).length = 18 := by simp [r.hpk]
  refine Eventually.bind (cmp_block r hp hpre b106_in_code (jn := b107Offset) rfl
    (hp.label label_51_at) run_b106 (by decide) (by decide) hF
    (a := s[11]'(by omega)) (b := (r.pkB.drop 18)[11]'(by omega))
    (by
      show low .W8 (UnOp.apply (.zext .W8) .W32 ((r.env m (fun _ ↦ 0) 0).load 0 83 1)) = _
      rw [low8_zext8]
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_msg r hs72 11 (by omega)) rfl)
    (by
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_root r hpk 11 (by omega)) rfl))
    fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
  have hF' : r.Frame m' := Frame_of_same r hF hd (hreg .rsp (by simp))
  by_cases hk : s[11]'(by omega) = (r.pkB.drop 18)[11]'(by omega)
  · have hpc : pc = r.pc b107Offset := h1 hk
    subst hpc
    refine cmp12 r hp hpre hs m' hF' (hd ▸ hs72) (hd ▸ hpk) ?_
    intro i hi hi'
    by_cases hik : i = 11
    · subst hik; exact hk
    · exact hpre' i (by omega) hi'
  · have hpc : pc = r.pc b116Offset := h2 hk
    subst hpc
    refine Eventually.mono (fail_return r hp hpre m' hF') fun st' hd' ↦ ?_
    have : (s == r.pkB.drop 18) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hk (by simp only [e])
    rw [this]
    exact hd'

theorem cmp10 (hp : Placed code r.k) (hpre : r.Pre) {s : List UInt8} (hs : s.length = 18) :
    ∀ m : MachineData, r.Frame m → BytesAt m.dmem (r.off 72) s → BytesAt m.dmem (r.off 16) r.pkB →
      (∀ i (h : i < 10) (h' : i < 18), s[i]'(by omega) = (r.pkB.drop 18)[i]'(by simp [r.hpk]; omega)) →
      Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 18)) ⟨m, r.pc b105Offset⟩ := by
  intro m hF hs72 hpk hpre'
  have hR : (r.pkB.drop 18).length = 18 := by simp [r.hpk]
  refine Eventually.bind (cmp_block r hp hpre b105_in_code (jn := b106Offset) rfl
    (hp.label label_51_at) run_b105 (by decide) (by decide) hF
    (a := s[10]'(by omega)) (b := (r.pkB.drop 18)[10]'(by omega))
    (by
      show low .W8 (UnOp.apply (.zext .W8) .W32 ((r.env m (fun _ ↦ 0) 0).load 0 82 1)) = _
      rw [low8_zext8]
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_msg r hs72 10 (by omega)) rfl)
    (by
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_root r hpk 10 (by omega)) rfl))
    fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
  have hF' : r.Frame m' := Frame_of_same r hF hd (hreg .rsp (by simp))
  by_cases hk : s[10]'(by omega) = (r.pkB.drop 18)[10]'(by omega)
  · have hpc : pc = r.pc b106Offset := h1 hk
    subst hpc
    refine cmp11 r hp hpre hs m' hF' (hd ▸ hs72) (hd ▸ hpk) ?_
    intro i hi hi'
    by_cases hik : i = 10
    · subst hik; exact hk
    · exact hpre' i (by omega) hi'
  · have hpc : pc = r.pc b116Offset := h2 hk
    subst hpc
    refine Eventually.mono (fail_return r hp hpre m' hF') fun st' hd' ↦ ?_
    have : (s == r.pkB.drop 18) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hk (by simp only [e])
    rw [this]
    exact hd'

theorem cmp9 (hp : Placed code r.k) (hpre : r.Pre) {s : List UInt8} (hs : s.length = 18) :
    ∀ m : MachineData, r.Frame m → BytesAt m.dmem (r.off 72) s → BytesAt m.dmem (r.off 16) r.pkB →
      (∀ i (h : i < 9) (h' : i < 18), s[i]'(by omega) = (r.pkB.drop 18)[i]'(by simp [r.hpk]; omega)) →
      Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 18)) ⟨m, r.pc b104Offset⟩ := by
  intro m hF hs72 hpk hpre'
  have hR : (r.pkB.drop 18).length = 18 := by simp [r.hpk]
  refine Eventually.bind (cmp_block r hp hpre b104_in_code (jn := b105Offset) rfl
    (hp.label label_51_at) run_b104 (by decide) (by decide) hF
    (a := s[9]'(by omega)) (b := (r.pkB.drop 18)[9]'(by omega))
    (by
      show low .W8 (UnOp.apply (.zext .W8) .W32 ((r.env m (fun _ ↦ 0) 0).load 0 81 1)) = _
      rw [low8_zext8]
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_msg r hs72 9 (by omega)) rfl)
    (by
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_root r hpk 9 (by omega)) rfl))
    fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
  have hF' : r.Frame m' := Frame_of_same r hF hd (hreg .rsp (by simp))
  by_cases hk : s[9]'(by omega) = (r.pkB.drop 18)[9]'(by omega)
  · have hpc : pc = r.pc b105Offset := h1 hk
    subst hpc
    refine cmp10 r hp hpre hs m' hF' (hd ▸ hs72) (hd ▸ hpk) ?_
    intro i hi hi'
    by_cases hik : i = 9
    · subst hik; exact hk
    · exact hpre' i (by omega) hi'
  · have hpc : pc = r.pc b116Offset := h2 hk
    subst hpc
    refine Eventually.mono (fail_return r hp hpre m' hF') fun st' hd' ↦ ?_
    have : (s == r.pkB.drop 18) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hk (by simp only [e])
    rw [this]
    exact hd'

theorem cmp8 (hp : Placed code r.k) (hpre : r.Pre) {s : List UInt8} (hs : s.length = 18) :
    ∀ m : MachineData, r.Frame m → BytesAt m.dmem (r.off 72) s → BytesAt m.dmem (r.off 16) r.pkB →
      (∀ i (h : i < 8) (h' : i < 18), s[i]'(by omega) = (r.pkB.drop 18)[i]'(by simp [r.hpk]; omega)) →
      Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 18)) ⟨m, r.pc b103Offset⟩ := by
  intro m hF hs72 hpk hpre'
  have hR : (r.pkB.drop 18).length = 18 := by simp [r.hpk]
  refine Eventually.bind (cmp_block r hp hpre b103_in_code (jn := b104Offset) rfl
    (hp.label label_51_at) run_b103 (by decide) (by decide) hF
    (a := s[8]'(by omega)) (b := (r.pkB.drop 18)[8]'(by omega))
    (by
      show low .W8 (UnOp.apply (.zext .W8) .W32 ((r.env m (fun _ ↦ 0) 0).load 0 80 1)) = _
      rw [low8_zext8]
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_msg r hs72 8 (by omega)) rfl)
    (by
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_root r hpk 8 (by omega)) rfl))
    fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
  have hF' : r.Frame m' := Frame_of_same r hF hd (hreg .rsp (by simp))
  by_cases hk : s[8]'(by omega) = (r.pkB.drop 18)[8]'(by omega)
  · have hpc : pc = r.pc b104Offset := h1 hk
    subst hpc
    refine cmp9 r hp hpre hs m' hF' (hd ▸ hs72) (hd ▸ hpk) ?_
    intro i hi hi'
    by_cases hik : i = 8
    · subst hik; exact hk
    · exact hpre' i (by omega) hi'
  · have hpc : pc = r.pc b116Offset := h2 hk
    subst hpc
    refine Eventually.mono (fail_return r hp hpre m' hF') fun st' hd' ↦ ?_
    have : (s == r.pkB.drop 18) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hk (by simp only [e])
    rw [this]
    exact hd'

theorem cmp7 (hp : Placed code r.k) (hpre : r.Pre) {s : List UInt8} (hs : s.length = 18) :
    ∀ m : MachineData, r.Frame m → BytesAt m.dmem (r.off 72) s → BytesAt m.dmem (r.off 16) r.pkB →
      (∀ i (h : i < 7) (h' : i < 18), s[i]'(by omega) = (r.pkB.drop 18)[i]'(by simp [r.hpk]; omega)) →
      Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 18)) ⟨m, r.pc b102Offset⟩ := by
  intro m hF hs72 hpk hpre'
  have hR : (r.pkB.drop 18).length = 18 := by simp [r.hpk]
  refine Eventually.bind (cmp_block r hp hpre b102_in_code (jn := b103Offset) rfl
    (hp.label label_51_at) run_b102 (by decide) (by decide) hF
    (a := s[7]'(by omega)) (b := (r.pkB.drop 18)[7]'(by omega))
    (by
      show low .W8 (UnOp.apply (.zext .W8) .W32 ((r.env m (fun _ ↦ 0) 0).load 0 79 1)) = _
      rw [low8_zext8]
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_msg r hs72 7 (by omega)) rfl)
    (by
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_root r hpk 7 (by omega)) rfl))
    fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
  have hF' : r.Frame m' := Frame_of_same r hF hd (hreg .rsp (by simp))
  by_cases hk : s[7]'(by omega) = (r.pkB.drop 18)[7]'(by omega)
  · have hpc : pc = r.pc b103Offset := h1 hk
    subst hpc
    refine cmp8 r hp hpre hs m' hF' (hd ▸ hs72) (hd ▸ hpk) ?_
    intro i hi hi'
    by_cases hik : i = 7
    · subst hik; exact hk
    · exact hpre' i (by omega) hi'
  · have hpc : pc = r.pc b116Offset := h2 hk
    subst hpc
    refine Eventually.mono (fail_return r hp hpre m' hF') fun st' hd' ↦ ?_
    have : (s == r.pkB.drop 18) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hk (by simp only [e])
    rw [this]
    exact hd'

theorem cmp6 (hp : Placed code r.k) (hpre : r.Pre) {s : List UInt8} (hs : s.length = 18) :
    ∀ m : MachineData, r.Frame m → BytesAt m.dmem (r.off 72) s → BytesAt m.dmem (r.off 16) r.pkB →
      (∀ i (h : i < 6) (h' : i < 18), s[i]'(by omega) = (r.pkB.drop 18)[i]'(by simp [r.hpk]; omega)) →
      Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 18)) ⟨m, r.pc b101Offset⟩ := by
  intro m hF hs72 hpk hpre'
  have hR : (r.pkB.drop 18).length = 18 := by simp [r.hpk]
  refine Eventually.bind (cmp_block r hp hpre b101_in_code (jn := b102Offset) rfl
    (hp.label label_51_at) run_b101 (by decide) (by decide) hF
    (a := s[6]'(by omega)) (b := (r.pkB.drop 18)[6]'(by omega))
    (by
      show low .W8 (UnOp.apply (.zext .W8) .W32 ((r.env m (fun _ ↦ 0) 0).load 0 78 1)) = _
      rw [low8_zext8]
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_msg r hs72 6 (by omega)) rfl)
    (by
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_root r hpk 6 (by omega)) rfl))
    fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
  have hF' : r.Frame m' := Frame_of_same r hF hd (hreg .rsp (by simp))
  by_cases hk : s[6]'(by omega) = (r.pkB.drop 18)[6]'(by omega)
  · have hpc : pc = r.pc b102Offset := h1 hk
    subst hpc
    refine cmp7 r hp hpre hs m' hF' (hd ▸ hs72) (hd ▸ hpk) ?_
    intro i hi hi'
    by_cases hik : i = 6
    · subst hik; exact hk
    · exact hpre' i (by omega) hi'
  · have hpc : pc = r.pc b116Offset := h2 hk
    subst hpc
    refine Eventually.mono (fail_return r hp hpre m' hF') fun st' hd' ↦ ?_
    have : (s == r.pkB.drop 18) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hk (by simp only [e])
    rw [this]
    exact hd'

theorem cmp5 (hp : Placed code r.k) (hpre : r.Pre) {s : List UInt8} (hs : s.length = 18) :
    ∀ m : MachineData, r.Frame m → BytesAt m.dmem (r.off 72) s → BytesAt m.dmem (r.off 16) r.pkB →
      (∀ i (h : i < 5) (h' : i < 18), s[i]'(by omega) = (r.pkB.drop 18)[i]'(by simp [r.hpk]; omega)) →
      Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 18)) ⟨m, r.pc b100Offset⟩ := by
  intro m hF hs72 hpk hpre'
  have hR : (r.pkB.drop 18).length = 18 := by simp [r.hpk]
  refine Eventually.bind (cmp_block r hp hpre b100_in_code (jn := b101Offset) rfl
    (hp.label label_51_at) run_b100 (by decide) (by decide) hF
    (a := s[5]'(by omega)) (b := (r.pkB.drop 18)[5]'(by omega))
    (by
      show low .W8 (UnOp.apply (.zext .W8) .W32 ((r.env m (fun _ ↦ 0) 0).load 0 77 1)) = _
      rw [low8_zext8]
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_msg r hs72 5 (by omega)) rfl)
    (by
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_root r hpk 5 (by omega)) rfl))
    fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
  have hF' : r.Frame m' := Frame_of_same r hF hd (hreg .rsp (by simp))
  by_cases hk : s[5]'(by omega) = (r.pkB.drop 18)[5]'(by omega)
  · have hpc : pc = r.pc b101Offset := h1 hk
    subst hpc
    refine cmp6 r hp hpre hs m' hF' (hd ▸ hs72) (hd ▸ hpk) ?_
    intro i hi hi'
    by_cases hik : i = 5
    · subst hik; exact hk
    · exact hpre' i (by omega) hi'
  · have hpc : pc = r.pc b116Offset := h2 hk
    subst hpc
    refine Eventually.mono (fail_return r hp hpre m' hF') fun st' hd' ↦ ?_
    have : (s == r.pkB.drop 18) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hk (by simp only [e])
    rw [this]
    exact hd'

theorem cmp4 (hp : Placed code r.k) (hpre : r.Pre) {s : List UInt8} (hs : s.length = 18) :
    ∀ m : MachineData, r.Frame m → BytesAt m.dmem (r.off 72) s → BytesAt m.dmem (r.off 16) r.pkB →
      (∀ i (h : i < 4) (h' : i < 18), s[i]'(by omega) = (r.pkB.drop 18)[i]'(by simp [r.hpk]; omega)) →
      Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 18)) ⟨m, r.pc b99Offset⟩ := by
  intro m hF hs72 hpk hpre'
  have hR : (r.pkB.drop 18).length = 18 := by simp [r.hpk]
  refine Eventually.bind (cmp_block r hp hpre b99_in_code (jn := b100Offset) rfl
    (hp.label label_51_at) run_b99 (by decide) (by decide) hF
    (a := s[4]'(by omega)) (b := (r.pkB.drop 18)[4]'(by omega))
    (by
      show low .W8 (UnOp.apply (.zext .W8) .W32 ((r.env m (fun _ ↦ 0) 0).load 0 76 1)) = _
      rw [low8_zext8]
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_msg r hs72 4 (by omega)) rfl)
    (by
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_root r hpk 4 (by omega)) rfl))
    fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
  have hF' : r.Frame m' := Frame_of_same r hF hd (hreg .rsp (by simp))
  by_cases hk : s[4]'(by omega) = (r.pkB.drop 18)[4]'(by omega)
  · have hpc : pc = r.pc b100Offset := h1 hk
    subst hpc
    refine cmp5 r hp hpre hs m' hF' (hd ▸ hs72) (hd ▸ hpk) ?_
    intro i hi hi'
    by_cases hik : i = 4
    · subst hik; exact hk
    · exact hpre' i (by omega) hi'
  · have hpc : pc = r.pc b116Offset := h2 hk
    subst hpc
    refine Eventually.mono (fail_return r hp hpre m' hF') fun st' hd' ↦ ?_
    have : (s == r.pkB.drop 18) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hk (by simp only [e])
    rw [this]
    exact hd'

theorem cmp3 (hp : Placed code r.k) (hpre : r.Pre) {s : List UInt8} (hs : s.length = 18) :
    ∀ m : MachineData, r.Frame m → BytesAt m.dmem (r.off 72) s → BytesAt m.dmem (r.off 16) r.pkB →
      (∀ i (h : i < 3) (h' : i < 18), s[i]'(by omega) = (r.pkB.drop 18)[i]'(by simp [r.hpk]; omega)) →
      Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 18)) ⟨m, r.pc b98Offset⟩ := by
  intro m hF hs72 hpk hpre'
  have hR : (r.pkB.drop 18).length = 18 := by simp [r.hpk]
  refine Eventually.bind (cmp_block r hp hpre b98_in_code (jn := b99Offset) rfl
    (hp.label label_51_at) run_b98 (by decide) (by decide) hF
    (a := s[3]'(by omega)) (b := (r.pkB.drop 18)[3]'(by omega))
    (by
      show low .W8 (UnOp.apply (.zext .W8) .W32 ((r.env m (fun _ ↦ 0) 0).load 0 75 1)) = _
      rw [low8_zext8]
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_msg r hs72 3 (by omega)) rfl)
    (by
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_root r hpk 3 (by omega)) rfl))
    fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
  have hF' : r.Frame m' := Frame_of_same r hF hd (hreg .rsp (by simp))
  by_cases hk : s[3]'(by omega) = (r.pkB.drop 18)[3]'(by omega)
  · have hpc : pc = r.pc b99Offset := h1 hk
    subst hpc
    refine cmp4 r hp hpre hs m' hF' (hd ▸ hs72) (hd ▸ hpk) ?_
    intro i hi hi'
    by_cases hik : i = 3
    · subst hik; exact hk
    · exact hpre' i (by omega) hi'
  · have hpc : pc = r.pc b116Offset := h2 hk
    subst hpc
    refine Eventually.mono (fail_return r hp hpre m' hF') fun st' hd' ↦ ?_
    have : (s == r.pkB.drop 18) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hk (by simp only [e])
    rw [this]
    exact hd'

theorem cmp2 (hp : Placed code r.k) (hpre : r.Pre) {s : List UInt8} (hs : s.length = 18) :
    ∀ m : MachineData, r.Frame m → BytesAt m.dmem (r.off 72) s → BytesAt m.dmem (r.off 16) r.pkB →
      (∀ i (h : i < 2) (h' : i < 18), s[i]'(by omega) = (r.pkB.drop 18)[i]'(by simp [r.hpk]; omega)) →
      Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 18)) ⟨m, r.pc b97Offset⟩ := by
  intro m hF hs72 hpk hpre'
  have hR : (r.pkB.drop 18).length = 18 := by simp [r.hpk]
  refine Eventually.bind (cmp_block r hp hpre b97_in_code (jn := b98Offset) rfl
    (hp.label label_51_at) run_b97 (by decide) (by decide) hF
    (a := s[2]'(by omega)) (b := (r.pkB.drop 18)[2]'(by omega))
    (by
      show low .W8 (UnOp.apply (.zext .W8) .W32 ((r.env m (fun _ ↦ 0) 0).load 0 74 1)) = _
      rw [low8_zext8]
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_msg r hs72 2 (by omega)) rfl)
    (by
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_root r hpk 2 (by omega)) rfl))
    fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
  have hF' : r.Frame m' := Frame_of_same r hF hd (hreg .rsp (by simp))
  by_cases hk : s[2]'(by omega) = (r.pkB.drop 18)[2]'(by omega)
  · have hpc : pc = r.pc b98Offset := h1 hk
    subst hpc
    refine cmp3 r hp hpre hs m' hF' (hd ▸ hs72) (hd ▸ hpk) ?_
    intro i hi hi'
    by_cases hik : i = 2
    · subst hik; exact hk
    · exact hpre' i (by omega) hi'
  · have hpc : pc = r.pc b116Offset := h2 hk
    subst hpc
    refine Eventually.mono (fail_return r hp hpre m' hF') fun st' hd' ↦ ?_
    have : (s == r.pkB.drop 18) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hk (by simp only [e])
    rw [this]
    exact hd'

theorem cmp1 (hp : Placed code r.k) (hpre : r.Pre) {s : List UInt8} (hs : s.length = 18) :
    ∀ m : MachineData, r.Frame m → BytesAt m.dmem (r.off 72) s → BytesAt m.dmem (r.off 16) r.pkB →
      (∀ i (h : i < 1) (h' : i < 18), s[i]'(by omega) = (r.pkB.drop 18)[i]'(by simp [r.hpk]; omega)) →
      Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 18)) ⟨m, r.pc b96Offset⟩ := by
  intro m hF hs72 hpk hpre'
  have hR : (r.pkB.drop 18).length = 18 := by simp [r.hpk]
  refine Eventually.bind (cmp_block r hp hpre b96_in_code (jn := b97Offset) rfl
    (hp.label label_51_at) run_b96 (by decide) (by decide) hF
    (a := s[1]'(by omega)) (b := (r.pkB.drop 18)[1]'(by omega))
    (by
      show low .W8 (UnOp.apply (.zext .W8) .W32 ((r.env m (fun _ ↦ 0) 0).load 0 73 1)) = _
      rw [low8_zext8]
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_msg r hs72 1 (by omega)) rfl)
    (by
      exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_root r hpk 1 (by omega)) rfl))
    fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
  have hF' : r.Frame m' := Frame_of_same r hF hd (hreg .rsp (by simp))
  by_cases hk : s[1]'(by omega) = (r.pkB.drop 18)[1]'(by omega)
  · have hpc : pc = r.pc b97Offset := h1 hk
    subst hpc
    refine cmp2 r hp hpre hs m' hF' (hd ▸ hs72) (hd ▸ hpk) ?_
    intro i hi hi'
    by_cases hik : i = 1
    · subst hik; exact hk
    · exact hpre' i (by omega) hi'
  · have hpc : pc = r.pc b116Offset := h2 hk
    subst hpc
    refine Eventually.mono (fail_return r hp hpre m' hF') fun st' hd' ↦ ?_
    have : (s == r.pkB.drop 18) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hk (by simp only [e])
    rw [this]
    exact hd'

/-- **The final comparison** from `b95`: the machine returns whether the last root is `PK.root`. -/
theorem final_cmp (hp : Placed code r.k) (hpre : r.Pre) {m : MachineData} {w : UInt64} {s : List UInt8}
    (hF : r.Frame m) (hL : Facts r m.dmem (LB r w ++ [(3272, 18, s)])) :
    Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 18)) ⟨m, r.pc b95Offset⟩ := by
  have hs : s.length = 18 := (Facts.mem hL (o := 3272) (n := 18) (bs := s) (by simp [LB])).1
  have hs3 : BytesAt m.dmem (r.off 3272) s := hL.get (o := 3272) (n := 18) (by simp [LB])
  have hpk : BytesAt m.dmem (r.off 16) r.pkB := hL.get (o := 16) (n := 36) (by simp [LB])
  have hR : (r.pkB.drop 18).length = 18 := by simp [r.hpk]
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm₀ := r.match_frame hpre hF (vars := fun _ ↦ 0) (ret := 0) (known := []) (labels := [])
    (bounds := []) (aliases := []) trivial trivial trivial trivial
  have hk' : b95.IsInfixAt (Host.prog) (r.k + b95Offset) := b95_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk' run_b95 hwf (fun _ h ↦ nomatch h) hm₀ fun st hm' hpc ↦ ?_
  have hX : low .W8 (Sym.eval (r.env m (fun _ ↦ 0) 0) (.load 0 3272 8)) =
      BitVec.ofNat 8 (s[0]'(by omega)).toNat :=
    low8_load8 _ (by rw [Run.env_base0]; exact hs3) (by omega)
  have hY : low .W8 (Sym.eval (r.env m (fun _ ↦ 0) 0) (.load 0 34 1)) =
      BitVec.ofNat 8 ((r.pkB.drop 18)[0]'(by omega)).toNat :=
    low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_root r hpk 0 (by omega)) rfl
  have hc := cmp_not_eval (r.env m (fun _ ↦ 0) 0) hX hY
  simp only [PcOk] at hpc
  rw [hc] at hpc
  have hreg := keepsRegs_regs (rs := [.rsp]) hm₀ hm' (by decide)
  have hF₁ : r.Frame st.data := Run.Frame.of_match r hpre hF hm' hwf rfl (by decide)
  have hL₁ : Facts r st.data.dmem (LB r w ++ [(3272, 18, s)]) := Facts.of_block r rfl hm' hL (by facts_decL)
  have hmsg : BytesAt st.data.dmem (r.off 72) s :=
    copy hm' (r := 0) (o := 72) (r' := 0) (o' := 3272) (n := 18) rfl (by decide) (by decide) hs
      (by rw [Run.env_base0]; exact hs3)
  have hpk₁ : BytesAt st.data.dmem (r.off 16) r.pkB := hL₁.get (o := 16) (n := 36) (by simp [LB])
  have hl51 : Labels.label ".LSphincsVerify_51" = r.pc b116Offset := hp.label label_51_at
  by_cases hk : s[0]'(by omega) = (r.pkB.drop 18)[0]'(by omega)
  · have hpcn : st.pc = r.pc b96Offset := by
      rw [show decide (s[0]'(by omega) ≠ (r.pkB.drop 18)[0]'(by omega)) = false by simp [hk]] at hpc
      exact pc_next r (by simpa using hpc) rfl
    obtain ⟨m', pc⟩ := st
    simp only at hpcn hF₁ hmsg hpk₁
    subst hpcn
    refine cmp1 r hp hpre hs m' hF₁ hmsg hpk₁ ?_
    intro i hi hi'
    have : i = 0 := by omega
    subst this
    exact hk
  · have hpcn : st.pc = r.pc b116Offset := by
      rw [show decide (s[0]'(by omega) ≠ (r.pkB.drop 18)[0]'(by omega)) = true from decide_eq_true hk] at hpc
      exact (by simpa using hpc : st.pc = Labels.label ".LSphincsVerify_51").trans hl51
    obtain ⟨m', pc⟩ := st
    simp only at hpcn hF₁
    subst hpcn
    refine Eventually.mono (fail_return r hp hpre m' hF₁) fun st' hd' ↦ ?_
    have : (s == r.pkB.drop 18) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hk (by simp only [e])
    rw [this]
    exact hd'

end

end NativeRustcX64.SphincsVerifyProof.Layers
