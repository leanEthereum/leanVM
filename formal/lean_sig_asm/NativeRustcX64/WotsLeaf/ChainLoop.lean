module

public import NativeRustcX64.WotsLeaf.ChainHead

/-!
# The chains' loop on x86-64

`b6` stores chain `i`'s end at `2344 + 18 i` and goes on with chain `i + 1` or, after chain 71, to
`b42` (`seg_b6`). `chain_body` is chain `i` as a whole (`b7`, the steps, `b6`), `chains_loop` the loop
by induction on the chains left, `chainsSpec` the region.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf
open LeanVM.Protocol.KeccakHash

@[expose] public section

theorem idx2 (i : Nat) : BitVec.ofNat 64 (9 * i) * BitVec.ofNat 64 2 = BitVec.ofNat 64 (18 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem ofNat_succ (i : Nat) : BitVec.ofNat 64 i + BitVec.ofNat 64 1 = BitVec.ofNat 64 (i + 1) :=
  (BitVec.ofNat_add i 1).symm

section
variable [Host] {r : Run}

/-- **`b6`**: chain `i`'s end `e` stored after the ends so far; on to chain `i + 1` at `b7`, or
`b42` after chain 71. -/
theorem seg_b6 (hp : Placed Sphincs.WotsLeaf.code r.k) (hpre : r.Pre) {x : List UInt8}
    (hx : x.length = 72) {i : Nat} (hi : i < 72) {E e : List UInt8} (hE : E.length = 18 * i)
    {R : MachineState → Prop} {m : MachineData} (h : r.EndIn x i E e m)
    (contNext : i + 1 < 72 → ∀ m', r.LoopIn x (i + 1) (E ++ e) m' →
      Eventually (step1 Host.exe) R ⟨m', r.pcAt b7Offset⟩)
    (contDone : i + 1 = 72 → ∀ m', r.Frame m' → r.ChainKeep x m' →
      BytesAt m'.dmem (r.off 2344) (E ++ e) → Run.RegIs m' .r12 (Labels.label "memcpy").toBitVec →
      Eventually (step1 Host.exe) R ⟨m', r.pcAt b42Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pcAt b6Offset⟩ := by
  obtain ⟨hF, hS, h136, he, hf⟩ := h
  obtain ⟨hK, hEb, h160, h168⟩ := hS
  obtain ⟨m1, w1⟩ := r.frame_mapped hpre hF.2.2.2 (a := 2344 + 18 * i) (n := 18) (by omega)
  have hwf := Run.env2_wf hpre hF.2.2.2 (n := 2344) (by omega) m1 w1
    (r.apart_off hpre (a := 0) (n := 2344) (a' := 2344 + 18 * i) (n' := 18) (by omega) (by omega)
      (by omega))
  have hm : Match (r.env2 2344 (r.off (2344 + 18 * i)) m) s6 m := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨Run.rsp_env2 hF 2344 _, trivial⟩ trivial trivial
      ⟨?_, trivial⟩
    show BinOp.apply .add .W64 (r.off 0 + BitVec.ofInt 64 0)
        (BinOp.apply .mul .W64 ((r.env2 2344 (r.off (2344 + 18 * i)) m).load 0 168 8)
          (BitVec.ofNat 64 2)) =
        r.off (2344 + 18 * i) + BitVec.ofInt 64 (-2344)
    rw [load0_word h168]
    simp only [BinOp.apply, low_W64, ext_W64]
    show _ + (BitVec.ofNat 64 (9 * i) * BitVec.ofNat 64 2) = _
    rw [idx2, off_add_ofInt_c (2344 + 18 * i) (b := 18 * i) (by omega),
      off_add_ofInt_c 0 (b := 0) (by simp), Run.off_add, Nat.zero_add]
  refine blk_c r hp b6_in_code (List.cons_ne_nil _ _) run_b6 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  have hout := Run.written_two hm1 hwf hpre (Run.env2_region0 _ _ _) (Run.env2_region1 _ _ _)
    (a := 1056) (n := 10) (by decide) (by decide +kernel)
  have hsp : rspOf st.data = r.base := by
    rw [rspOf, hm1.regs .rsp _ rfl]
    show r.off 0 + BitVec.ofInt 64 0 = r.base
    rw [off_add_ofInt_c 0 (b := 0) (by simp), off_zero'_c]
  have hF1 : r.Frame st.data :=
    Run.Frame.of_change hF.2.1 hF.2.2.1 hF.2.2.2 hsp hout
      (fun _ hp ↦ hp.elim (r.inRange_off hpre (a := 1056) (n := 10) (by decide))
        (r.inRange_off hpre (a := 2344 + 18 * i) (n := 18) (by omega)))
      (hm1.kept hwf)
  have hK1 : r.ChainKeep x st.data :=
    Run.ChainKeep.of_out hx hK hout
      (fun o ho hk hp ↦ hp.elim (r.not_inRange_off hpre (by decide) ho (by omega))
        (r.not_inRange_off hpre (by omega) ho (by omega)))
  have hkeep : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 3688 →
      (o + bs.length ≤ 1056 ∨ 1066 ≤ o) → (o + bs.length ≤ 2344 + 18 * i ∨ 2344 + 18 * i + 18 ≤ o) →
      BytesAt m.dmem (r.off o) bs → BytesAt st.data.dmem (r.off o) bs :=
    fun {o} {bs} ho h1 h2 h ↦ bytesAt_of_sameOutside h hout fun j hj hp ↦ by
      rw [Run.off_add] at hp
      exact hp.elim (r.not_inRange_off hpre (by decide) (by omega) (by omega))
        (r.not_inRange_off hpre (by omega) (by omega) (by omega))
  have hE1 : BytesAt st.data.dmem (r.off 2344) E :=
    hkeep (by omega) (by omega) (by omega) hEb
  have h160' := hkeep (o := 160) (bs := wordBytes i.toUInt64) (by simp [NativeRustc.length_wordBytes])
    (by simp [NativeRustc.length_wordBytes]) (by simp [NativeRustc.length_wordBytes]; omega) h160
  have hslot : BytesAt st.data.dmem (r.off (2344 + 18 * i)) e := by
    have := copy18_c hm1 (k := 1) (b := r.off (2344 + 18 * i)) (sz := 18)
      (Run.env2_region1 _ _ _) (o := 0) (by omega) (k' := 0) (o' := 136) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) he (by
        show BytesAt m.dmem (r.off 0 + BitVec.ofNat 64 136) e
        rw [Run.off_add, Nat.zero_add]
        exact h136)
    simpa using this
  have hE' : BytesAt st.data.dmem (r.off 2344) (E ++ e) := BytesAt.cat_c hE1 hslot (by omega)
  have hrax : Run.RegIs st.data .rax (BitVec.ofNat 64 (i + 1)) := by
    unfold Run.RegIs reg
    rw [hm1.regs .rax _ rfl]
    show BinOp.apply .add .W64 ((r.env2 2344 (r.off (2344 + 18 * i)) m).load 0 160 8)
      (BitVec.ofNat 64 1) = _
    rw [load0_word h160]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact ofNat_succ i
  have hf1 : r.Funcs st.data :=
    ⟨regIs_reg_c hm1 rfl hf.1, regIs_reg_c hm1 rfl hf.2.1, regIs_reg_c hm1 rfl hf.2.2⟩
  have hcond : (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 160 8) (.lit 1)) (.lit 72)).eval
      (r.env2 2344 (r.off (2344 + 18 * i)) m) = decide (i + 1 = 72) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64
      ((r.env2 2344 (r.off (2344 + 18 * i)) m).load 0 160 8) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 72) = _
    rw [load0_word h160]
    simp only [BinOp.apply, low_W64, ext_W64, CmpOp.apply]
    rw [show (i.toUInt64.toBitVec) = BitVec.ofNat 64 i from rfl, ofNat_succ,
      beq_ofNat (by omega) (by decide)]
  have hpc' : st.pc = if decide (i + 1 = 72) = true then Labels.label ".LWotsLeaf_23"
      else r.pcAt b7Offset := by
    rw [← hcond]
    exact pc_cond_c hpc

  by_cases hd : i + 1 = 72
  · have hp' : st.pc = r.pcAt b42Offset := by
      rw [hpc']
      simp only [hd, decide_true, ↓reduceIte]
      exact labelAt_c r hp b42_in_code rfl
    exact pc_at_c hp' (contDone hd _ hF1 hK1 hE' hf1.2.1)
  · have hp' : st.pc = r.pcAt b7Offset := by
      rw [hpc']
      simp [hd]
    exact pc_at_c hp' (contNext (by omega) _ ⟨hF1, hK1, hE', by simp [hE]; omega, hrax, hf1⟩)

end

theorem digit_le {x : List UInt8} (hx : x.length = 72) (hd : ∀ b ∈ x, b.toNat ≤ 3) {i : Nat}
    (hi : i < 72) : (x.getD i 0).toNat ≤ 3 := by
  have hi' : i < x.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  exact hd _ (List.getElem_mem hi')

theorem length_chainEnd_c (r : Run) (x : List UInt8) {i : Nat} (hi : i < 72) :
    (r.chainEnd x i).length = 18 :=
  length_chain_c (Run.length_seedR r) _ _ _ _ (Run.length_sigGetD r hi)

/-- The ends of the first `i` chains. -/
def Run.endsTo (r : Run) (x : List UInt8) (i : Nat) : List UInt8 :=
  ((List.range i).map (r.chainEnd x)).flatten

theorem endsTo_succ (r : Run) (x : List UInt8) (i : Nat) :
    r.endsTo x (i + 1) = r.endsTo x i ++ r.chainEnd x i := by
  simp [Run.endsTo, List.range_succ]

theorem length_endsTo (r : Run) (x : List UInt8) : ∀ {i : Nat}, i ≤ 72 →
    (r.endsTo x i).length = 18 * i
  | 0, _ => rfl
  | i + 1, h => by
    rw [endsTo_succ, List.length_append, length_endsTo r x (by omega), length_chainEnd_c r x (by omega)]
    omega

section
variable [Host] {r : Run}

/-- **Chain `i` as a whole**: from `b7` to the next chain's `b7` or, after the last, `b42`. -/
theorem chain_body (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x : List UInt8} (hx : x.length = 72) (hd : ∀ b ∈ x, b.toNat ≤ 3) {i : Nat} (hi : i < 72)
    {E : List UInt8} (hE : E.length = 18 * i) {R : MachineState → Prop} {m : MachineData}
    (h : r.LoopIn x i E m)
    (contNext : i + 1 < 72 → ∀ m', r.LoopIn x (i + 1) (E ++ r.chainEnd x i) m' →
      Eventually (step1 Host.exe) R ⟨m', r.pcAt b7Offset⟩)
    (contDone : i + 1 = 72 → ∀ m', r.Frame m' → r.ChainKeep x m' →
      BytesAt m'.dmem (r.off 2344) (E ++ r.chainEnd x i) →
      Run.RegIs m' .r12 (Labels.label "memcpy").toBitVec →
      Eventually (step1 Host.exe) R ⟨m', r.pcAt b42Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pcAt b7Offset⟩ := by
  have hdi := digit_le hx hd hi
  have hv := Run.length_sigGetD r hi
  refine seg_b7 hp hpre hx hi hE h (fun h2 m' hEnd ↦ ?_) (fun h2 m' hStep ↦ ?_)
  · have h3 : (x.getD i 0).toNat = 3 := by omega
    have hce : r.chainEnd x i = r.sig.getD i [] := by
      unfold Run.chainEnd
      rw [h3]
      rfl
    rw [hce] at contNext contDone
    exact seg_b6 hp hpre hx hi hE hEnd contNext contDone
  · have hk : (x.getD i 0).toNat + (2 - (x.getD i 0).toNat + 1) = 3 := by omega
    refine steps hp hc hpre hx (by omega) (2 - (x.getD i 0).toNat) (x.getD i 0).toNat hk hv hStep
      fun m'' hS3 ↦ ?_
    have hce : r.chainEnd x i =
        chain r.seed r.key i (x.getD i 0).toNat (2 - (x.getD i 0).toNat + 1)
          (r.sig.getD i []) := by
      unfold Run.chainEnd
      rw [show 3 - (x.getD i 0).toNat = 2 - (x.getD i 0).toNat + 1 by omega]
    rw [← hce] at hS3
    exact seg_b6 hp hpre hx hi hE ⟨hS3.1, hS3.2.1, hS3.2.2.2.1, hS3.2.2.2.2.1, hS3.2.2.2.2.2.2⟩
      contNext contDone

/-- **The chains from chain `i`**: `b42` with the ends of all 72 chains. -/
theorem chains_loop (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x : List UInt8} (hx : x.length = 72) (hd : ∀ b ∈ x, b.toNat ≤ 3) :
    ∀ (n i : Nat) {m : MachineData}, i + n = 72 → 0 < n → r.LoopIn x i (r.endsTo x i) m →
      Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (r.k + b42Offset) ∧ r.AtEnds x st.data)
        ⟨m, r.pcAt b7Offset⟩
  | 0, _, _, _, hn, _ => absurd hn (by decide)
  | n + 1, i, m, hin, _, h => by
    have hi : i < 72 := by omega
    refine chain_body hp hc hpre hx hd hi (length_endsTo r x (by omega)) h ?_ ?_
    · intro hlt m' hL
      rw [← endsTo_succ] at hL
      exact chains_loop hp hc hpre hx hd n (i + 1) (by omega) (by omega) hL
    · intro hdone m' hF hK hB hr12
      rw [← endsTo_succ] at hB
      refine .done _ ⟨rfl, hF, hK, ?_, hr12⟩
      rw [hdone] at hB
      exact hB

/-- **The chains' region** (`ChainsSpec`): from `b7` to `b42`, the 72 chain ends at `2344`. -/
theorem chainsSpec : ChainsSpec := by
  intro x r hp hc hpre m ⟨hx, hd, hF, hK, hrax, hrbx, hr12, hr14⟩
  have h : r.LoopIn x 0 (r.endsTo x 0) m :=
    ⟨hF, hK, fun j hj ↦ absurd hj (by simp [Run.endsTo]), rfl, hrax, hrbx, hr12, hr14⟩
  exact chains_loop hp hc hpre hx hd 72 0 rfl (by decide) h

end

end

end NativeRustcX64.WotsLeafProof
