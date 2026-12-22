module

public import NativeRustcX64.SphincsVerify.Layers.Layer2

/-!
# The final comparison (`b85` to `b105`, x86-64)

`b85` copies the last root (`9944`, 20 bytes) to `8344` and compares its first byte with `PK.root`'s
(`60`); `b86` to `b104` compare the other 19 (`cmp_chain`); `b105` returns `1` through the
epilogue, and any difference returns `0` (`b108`). `final_cmp`: the machine returns whether the
root is `PK.root`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

public section

theorem bytesAt_take {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) (n : Nat) :
    BytesAt d a (bs.take n) := fun i hi ↦ by
  have := h i (by simp at hi; omega)
  simpa using this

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

/-- A byte of bytes in the frame, at the offset `o = a + k`. -/
theorem bytesAt_off_get [Labels] (r : Run) {d : DataMem} {a k o : Nat} {bs : List UInt8}
    (h : BytesAt d (r.off a) bs) (hk : k < bs.length) (ho : o = a + k) :
    BytesAt d (r.off o) [bs[k]] := by
  subst ho
  rw [← Run.off_add]
  exact bytesAt_get h k hk

/-- A byte of `PK.root`, at `60 + k`. -/
theorem bytesAt_root [Labels] (r : Run) {d : DataMem} (h : BytesAt d (r.off 40) r.pkB) {k : Nat}
    (hk : k < 20) : BytesAt d (r.off (60 + k)) [(r.pkB.drop 20)[k]'(by simp [r.hpk]; omega)] := by
  have := bytesAt_off_get r h (k := 20 + k) (o := 60 + k) (by rw [r.hpk]; omega) (by omega)
  simpa [List.getElem_drop] using this

/-- Block `i` of the comparison chain (`b86 + i`): the byte `8345 + i` of the message against the
byte `61 + i` of the root. -/
def CmpBlk (i : Nat) : Prop :=
  ∃ (ds : List Directive) (S' : SState), ds.IsInfixAt code (b86Offset + 3 * i) ∧
    b86Offset + 3 * i + ds.length = b86Offset + 3 * (i + 1) ∧
    exec ds (fS []) = some (S', .cond (SBool.cmp .eq .W8
      (.un (.zext .W8) .W32 (.load 0 (8344 + (i + 1)) 1)) (.load 0 (60 + (i + 1)) 1)).not
      ".LSphincsVerify_47") ∧
    keepsRegs [.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp] (fS []) S' = true ∧ S'.mem = []

theorem cmpBlk {i : Nat} (hi : i < 19) : CmpBlk i := by
  interval_cases i
  · exact ⟨b86, _, b86_in_code, rfl, run_b86, by native_decide, rfl⟩
  · exact ⟨b87, _, b87_in_code, rfl, run_b87, by native_decide, rfl⟩
  · exact ⟨b88, _, b88_in_code, rfl, run_b88, by native_decide, rfl⟩
  · exact ⟨b89, _, b89_in_code, rfl, run_b89, by native_decide, rfl⟩
  · exact ⟨b90, _, b90_in_code, rfl, run_b90, by native_decide, rfl⟩
  · exact ⟨b91, _, b91_in_code, rfl, run_b91, by native_decide, rfl⟩
  · exact ⟨b92, _, b92_in_code, rfl, run_b92, by native_decide, rfl⟩
  · exact ⟨b93, _, b93_in_code, rfl, run_b93, by native_decide, rfl⟩
  · exact ⟨b94, _, b94_in_code, rfl, run_b94, by native_decide, rfl⟩
  · exact ⟨b95, _, b95_in_code, rfl, run_b95, by native_decide, rfl⟩
  · exact ⟨b96, _, b96_in_code, rfl, run_b96, by native_decide, rfl⟩
  · exact ⟨b97, _, b97_in_code, rfl, run_b97, by native_decide, rfl⟩
  · exact ⟨b98, _, b98_in_code, rfl, run_b98, by native_decide, rfl⟩
  · exact ⟨b99, _, b99_in_code, rfl, run_b99, by native_decide, rfl⟩
  · exact ⟨b100, _, b100_in_code, rfl, run_b100, by native_decide, rfl⟩
  · exact ⟨b101, _, b101_in_code, rfl, run_b101, by native_decide, rfl⟩
  · exact ⟨b102, _, b102_in_code, rfl, run_b102, by native_decide, rfl⟩
  · exact ⟨b103, _, b103_in_code, rfl, run_b103, by native_decide, rfl⟩
  · exact ⟨b104, _, b104_in_code, rfl, run_b104, by native_decide, rfl⟩

variable (r : Run) [Host]

/-- **The rest of the comparison**: from block `i`, with the message's first `i + 1` bytes the
root's, the machine returns whether the message is the root. -/
theorem cmp_chain (hp : Placed code r.k) (hpre : r.Pre) {s : List UInt8} (hs : s.length = 20) :
    ∀ n i : Nat, i + n = 19 → ∀ m : MachineData, r.Frame m → BytesAt m.dmem (r.off 8344) s →
      BytesAt m.dmem (r.off 40) r.pkB → (∀ j < i + 1, s[j]? = (r.pkB.drop 20)[j]?) →
      Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 20)) ⟨m, r.pc (b86Offset + 3 * i)⟩ := by
  have hR : (r.pkB.drop 20).length = 20 := by simp [r.hpk]
  intro n
  induction n with
  | zero =>
    intro i hi m hF _ _ hall
    obtain rfl : i = 19 := by omega
    have hsR : s = r.pkB.drop 20 :=
      List.ext_getElem? fun j ↦ by
        by_cases hj : j < 20
        · exact hall j (by omega)
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
    have hm₀ := r.match_frame hpre hF (vars := fun _ ↦ 0) (ret := 0) (known := []) (labels := [])
      (bounds := []) (aliases := []) trivial trivial trivial trivial
    have hk' : b105.IsInfixAt (Host.prog) (r.k + b105Offset) :=
      b105_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine exec_then hk' run_b105 hwf (fun _ h ↦ nomatch h) hm₀ fun st hm' hpc ↦ ?_
    have hreg := keepsRegs_regs (rs := [.rsp]) hm₀ hm' (by native_decide)
    have hd := hm'.dmem_eq hwf (by native_decide)
    have hF' : r.Frame st.data := Frame_of_same r hF hd (hreg .rsp (by simp))
    simp only [PcOk] at hpc
    have hpc' : st.pc = r.pc b109Offset := hpc.trans (hp.label label_48_at)
    obtain ⟨m', pc⟩ := st
    simp only at hpc' hF'
    subst hpc'
    have hax : reg m' .rax = BitVec.ofNat 64 1 := hm'.regs .rax _ rfl
    refine done_of_epilogue r hp hpre m' hF' (v := (s == r.pkB.drop 20)) ?_
    rw [show (s == r.pkB.drop 20) = true by simp [hsR], hax]
    rfl
  | succ n ih =>
    intro i hi m hF hs80 hpk hall
    obtain ⟨ds, S', hb, hjn, hx, hkeep, hmem⟩ := cmpBlk (i := i) (by omega)
    have hsb : BytesAt m.dmem (r.off (8344 + (i + 1))) [s[i + 1]'(by omega)] :=
      bytesAt_off_get r hs80 (by omega) rfl
    have hrb := bytesAt_root r hpk (k := i + 1) (by omega)
    refine Eventually.bind (cmp_block r hp hpre hb hjn (label47 r hp) hx hkeep hmem hF
      (a := s[i + 1]'(by omega)) (b := (r.pkB.drop 20)[i + 1]'(by omega))
      (by
        show low .W8 (UnOp.apply (.zext .W8) .W32 ((r.env m (fun _ ↦ 0) 0).load 0 (8344 + (i + 1)) 1)) = _
        rw [low8_zext8]
        exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact hsb) rfl)
      (by
        exact low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact hrb) rfl))
      fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
    have hF' : r.Frame m' := Frame_of_same r hF hd (hreg .rsp (by simp))
    by_cases hk : s[i + 1]'(by omega) = (r.pkB.drop 20)[i + 1]'(by omega)
    · have hpc : pc = r.pc (b86Offset + 3 * (i + 1)) := h1 hk
      subst hpc
      refine ih (i + 1) (by omega) m' hF' (hd ▸ hs80) (hd ▸ hpk) fun j hj ↦ ?_
      by_cases hji : j = i + 1
      · subst hji
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), hk]
      · exact hall j (by omega)
    · have hpc : pc = r.pc b108Offset := h2 hk
      subst hpc
      refine Eventually.mono (fail_return r hp hpre m' hF') fun st' hd' ↦ ?_
      have : (s == r.pkB.drop 20) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        exact hk (by simp only [e])
      rw [this]
      exact hd'

/-- **The comparison from `b85`**: the last root `s` at `9944`; the machine returns whether it is
`PK.root`. -/
theorem final_cmp (hp : Placed code r.k) (hpre : r.Pre) {s : List UInt8} (hs : s.length = 20)
    {m : MachineData} (hF : r.Frame m) (hroot : BytesAt m.dmem (r.off 9944) s)
    (hpk : BytesAt m.dmem (r.off 40) r.pkB) :
    Eventually (step1 Host.exe) (r.Done (s == r.pkB.drop 20)) ⟨m, r.pc b85Offset⟩ := by
  have hR : (r.pkB.drop 20).length = 20 := by simp [r.hpk]
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm₀ := r.match_frame hpre hF (vars := fun _ ↦ 0) (ret := 0) (known := []) (labels := [])
    (bounds := []) (aliases := []) trivial trivial trivial trivial
  have hk' : b85.IsInfixAt (Host.prog) (r.k + b85Offset) :=
    b85_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk' run_b85 hwf (fun _ h ↦ nomatch h) hm₀ fun st hm' hpc ↦ ?_
  have hF' := Run.Frame.of_match r hpre hF hm' hwf rfl (by native_decide)
  have hs80 : BytesAt st.data.dmem (r.off 8344) s :=
    copy hm' (r := 0) (o := 8344) (r' := 0) (o' := 9944) (n := 20) rfl (by native_decide) (by native_decide) hs
      (by rw [Run.env_base0]; exact hroot)
  have hpk' : BytesAt st.data.dmem (r.off 40) r.pkB :=
    r.bytesAt_kept hpre hm' hwf (by rw [r.hpk]; omega) hpk (by rw [r.hpk]; native_decide)
  have hX : low .W8 (Sym.eval (r.env m (fun _ ↦ 0) 0) (.load 0 9944 8)) =
      BitVec.ofNat 8 (s[0]'(by omega)).toNat :=
    low8_load8 _ (by rw [Run.env_base0]; exact hroot) (by omega)
  have hY : low .W8 (Sym.eval (r.env m (fun _ ↦ 0) 0) (.load 0 60 1)) =
      BitVec.ofNat 8 ((r.pkB.drop 20)[0]'(by omega)).toNat :=
    low8_load _ (rest := []) (n := 1) (by rw [Run.env_base0]; exact bytesAt_root r hpk (k := 0) (by omega)) rfl
  have hc := cmp_not_eval (r.env m (fun _ ↦ 0) 0) hX hY
  simp only [PcOk] at hpc
  rw [hc] at hpc
  obtain ⟨m', pc⟩ := st
  simp only at hpc hF' hs80 hpk'
  by_cases hk : s[0]'(by omega) = (r.pkB.drop 20)[0]'(by omega)
  · have hpc' : pc = r.pc b86Offset := by
      have hc' : decide (s[0]'(by omega) ≠ (r.pkB.drop 20)[0]'(by omega)) = false := by simp [hk]
      rw [hpc]
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      show Host.addrOf (r.k + b85Offset + b85.length) = Host.addrOf (r.k + b86Offset)
      rw [Nat.add_assoc]
      rfl
    subst hpc'
    refine cmp_chain r hp hpre hs 19 0 rfl m' hF' hs80 hpk' fun j hj ↦ ?_
    obtain rfl : j = 0 := by omega
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), hk]
  · have hpc' : pc = r.pc b108Offset := by
      rw [hpc]
      simp only [decide_eq_true hk, ↓reduceIte]
      exact label47 r hp
    subst hpc'
    refine Eventually.mono (fail_return r hp hpre m' hF') fun st' hd' ↦ ?_
    have : (s == r.pkB.drop 20) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hk (by simp only [e])
    rw [this]
    exact hd'

end

end NativeRustcX64.SphincsVerifyProof.Layers
