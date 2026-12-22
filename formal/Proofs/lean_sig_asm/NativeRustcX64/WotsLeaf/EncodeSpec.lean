module

public import NativeRustcX64.WotsLeaf.Encode
public import NativeRustcX64.WotsLeaf.LoopRun
public meta import Bridge.NativeRustcX64.Code.Sphincs.WotsLeaf
public meta import NativeRustcX64.WotsLeaf.Frame

/-!
# The encoding's region of `wots_leaf` (x86-64)

**`EncodeSpec`**: from the entry (`r.m0` at `b0`), the machine inevitably returns 0 (`Run.Done [0]`)
where `encode` gives no codeword, or reaches `b7` with `Run.AtChains x`, `x` the codeword. The
entry block and the encoder's hash (`entry_spec`), `b1` (RAX one), the digits' loop
(`loop_run`), the 375 test, the digits and the key's words (`tail_spec`).
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf

public section

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b1 := exec b1 (Run.frameState [])

/-- **The encoding's region**: from the entry to a return of 0 or to `b7`. -/
@[expose] def EncodeSpec [Host] : Prop :=
  ∀ r : Run, Placed Sphincs.WotsLeaf.code r.k → Callees → r.Pre →
    Eventually (step1 Host.exe) (fun st ↦
      (encode r.seed r.key r.msg r.counter = none ∧ r.Done [0] st) ∨
      ∃ x, encode r.seed r.key r.msg r.counter = some x ∧ st.pc = r.pc b7Offset ∧
        x.length = 40 ∧ r.AtChains x st.data)
      ⟨r.m0, r.pc b0Offset⟩

theorem length_encoding (r : Run) : (encoding r.seed r.key r.msg r.counter).length = 32 := by
  unfold encoding
  rw [Keccak.hashBytes_short (by rw [r.length_encodeInput]; native_decide), List.length_take,
    Keccak.keccakF, Keccak.length_stateBytes]
  rfl

/-- **The spills survive a change of `1560 .. 1599`.** -/
theorem Run.Spills.of_sameOutside [Labels] {r : Run} (hpre : r.Pre) {m m' : MachineData}
    (h : r.Spills m) (hs : SameOutside m.dmem m'.dmem (InRange (r.off 1560) 40)) :
    r.Spills m' := by
  have hk : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 1560 → BytesAt m.dmem (r.off o) bs →
      BytesAt m'.dmem (r.off o) bs := fun ho h ↦ bytesAt_of_sameOutside h hs fun i hi ↦ by
    rw [Run.off_add]
    exact r.not_inRange_off hpre (by omega) (by omega) (.inl (by omega))
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := h
  refine ⟨hk (by rw [NativeRustc.length_wordBytes]; native_decide) k1,
    hk (by rw [NativeRustc.length_wordBytes]; native_decide) k2,
    hk (by rw [NativeRustc.length_wordBytes]; native_decide) k3,
    hk (by rw [NativeRustc.length_wordBytes]; native_decide) k4, hk (by simp) k5,
    hk (by simp [length_be64]) k6, hk (by simp [length_be32]) k7⟩

/-- **The spills depend on the memory only.** -/
theorem Run.Spills.of_dmem [Labels] {r : Run} {m m' : MachineData} (h : r.Spills m)
    (hd : m'.dmem = m.dmem) : r.Spills m' := by
  unfold Run.Spills Run.WordAt at h ⊢
  rw [hd]
  exact h

variable [Host]

/-- **`b1`** sets RAX to 1 and keeps the memory and R15. -/
theorem b1_step (r : Run) (hp : Placed Sphincs.WotsLeaf.code r.k) (hpre : r.Pre) {m : MachineData}
    (hF : r.Frame m) (h15 : Run.RegIs m .r15 (r.off 528)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b2Offset ∧ r.Frame st.data ∧
      st.data.dmem = m.dmem ∧ Run.RegIs st.data .rax (BitVec.ofNat 64 (2 * 0 + 1)) ∧
      Run.RegIs st.data .r15 (r.off (528 + 0))) ⟨m, r.pc b1Offset⟩ := by
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0) (ret := 0) (known := []) (labels := [])
    (bounds := []) (aliases := []) trivial trivial trivial trivial
  refine blk r hp b1_in_code (List.cons_ne_nil _ _) run_b1 hwf (fun _ h ↦ by cases h) hm
    fun st hm1 hpc ↦ .done _ ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc, b1_next]
  · exact Run.Frame.of_match r hpre hF hm1 hwf (by native_decide) (by native_decide)
  · exact hm1.dmem_eq hwf rfl
  · exact regIs_lit hm1 (by native_decide)
  · exact regIs_reg hm1 (by native_decide) h15

/-- **The encoding's region.** -/
theorem encode_spec : EncodeSpec := by
  intro r hp hc hpre
  refine Eventually.bind (entry_spec r hp hc hpre) fun st ⟨hpc, hF, hbytes, hSp, h15⟩ ↦ ?_
  refine pc_at hpc (Eventually.bind (b1_step r hp hpre hF h15) fun st1 ⟨hpc1, hF1, hdm, h6, h7⟩ ↦ ?_)
  refine pc_at hpc1 ?_
  have hE := length_encoding r
  have hbytes1 : BytesAt st1.data.dmem (r.off 528) (encoding r.seed r.key r.msg r.counter) := by
    rw [hdm]; exact hbytes
  refine Eventually.bind (loop_run r hp hpre hE 19 0 (by omega) st1.data hF1 hbytes1 h6 h7
    fun t ht ↦ absurd ht (by omega)) fun st2 ⟨hpc2, hF2, hE2, hout, hd2⟩ ↦ ?_
  refine pc_at hpc2 ?_
  have hSp2 : r.Spills st2.data := by
    have h1 : r.Spills st1.data := hSp.of_dmem hdm
    exact Run.Spills.of_sameOutside hpre h1 (by simpa using hout)
  have hd2' : ∀ t < 40, st2.data.dmem.get? (r.off (1560 + t)) =
      some (digitAt (encoding r.seed r.key r.msg r.counter) t) := hd2
  refine Eventually.mono (tail_spec r hp hpre hF2 hSp2 hd2') fun st3 h ↦ ?_
  rcases h with ⟨hn, hd⟩ | ⟨x, hx, hpc3, hA⟩
  · exact Or.inl ⟨by simpa [encode] using hn, hd⟩
  · exact Or.inr ⟨x, by simpa [encode] using hx, hpc3, hA.1, hA⟩

end

end NativeRustcX64.WotsLeafProof
