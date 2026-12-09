module

public import NativeRustcX64.WotsLeaf.LeafGlue

/-!
# The leaf: the copy of the ends, the address and the hasher (x86-64)

`LeafK`: what the leaf reads after the chains and every block and call from `b42` keeps (the
digits, the output's and `PK.seed`'s addresses, the key's address bytes, R12). `stage1`: `b42`,
the ends copied to `1048`. `stage2`: `b43`, the address at `816` and the hasher at `2344` zeroed.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Keccak LeanVM.Protocol.KeccakHash NativeRustcX64.Sym
  NativeRustc.Sphincs

public section

section
variable (r : Run) [Labels]

/-- What the leaf reads after the chains, besides the frame. -/
structure Run.LeafK (x : List UInt8) (m : MachineData) : Prop where
  len : x.length = 72
  digits : BytesAt m.dmem (r.off 8) x
  out : r.WordAt m 216 r.outPtr.toNat.toUInt64
  seed : r.WordAt m 224 r.seedPtr.toNat.toUInt64
  layer : BytesAt m.dmem (r.off 7) [r.key.layer.toUInt8]
  tree : BytesAt m.dmem (r.off 256) (be64 r.key.tree)
  leaf : BytesAt m.dmem (r.off 212) (be32 r.key.leaf)
  r12 : Run.RegIs m .r12 (Labels.label "memcpy").toBitVec

end

/-- No write of a symbolic state reaches the frame's bytes below `816`. -/
@[expose] def keepW (S : SState) : Bool := Run.noWriteIn S 0 816

theorem noWriteIn_of_keepW {S : SState} (h : keepW S = true) {o n : Nat} (ho : o + n ≤ 816) :
    Run.noWriteIn S o n = true := by
  simp only [keepW, Run.noWriteIn, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h ⊢
  intro w hw
  rcases h w hw with ⟨h0, h1 | h1⟩ | h1
  · exact Or.inl ⟨h0, Or.inl (by omega)⟩
  · exact Or.inl ⟨h0, Or.inr (by omega)⟩
  · exact Or.inr h1

section
variable {r : Run} [Labels]

theorem Run.LeafK.of_block (hpre : r.Pre) {x : List UInt8} {m m' : MachineData}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} (h : r.LeafK x m)
    (hm : Match (r.env m vars ret) S m') (hwf : (r.env m vars ret).WF) (hk : keepW S = true)
    (h12 : S.reg .r12 = some (.label "memcpy")) : r.LeafK x m' := by
  have k := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 3688)
    (h : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn S o bs.length = true) ↦
    r.bytesAt_kept hpre hm hwf ho h hn
  have kw := fun {o v} (h : r.WordAt m o v) (ho : o + 8 ≤ 816) ↦
    k (o := o) (bs := wordBytes v) (by rw [length_wordBytes]; omega) h
      (noWriteIn_of_keepW hk (by rw [length_wordBytes]; omega))
  have hl := h.len
  exact ⟨hl, k (by omega) h.digits (noWriteIn_of_keepW hk (by omega)), kw h.out (by omega),
    kw h.seed (by omega),
    k (by simp) h.layer (noWriteIn_of_keepW hk (by simp)),
    k (by simp [be64]) h.tree (noWriteIn_of_keepW hk (by simp [be64])),
    k (by simp [be32]) h.leaf (noWriteIn_of_keepW hk (by simp [be32])), hm.regs _ _ h12⟩

theorem Run.LeafK.of_call (hpre : r.Pre) {x : List UInt8} {m m' : MachineData} (h : r.LeafK x m)
    (hc : r.AtCall m) (hS : Saved m m') {a n N : Nat} (ha : 816 ≤ a) (han : a + n ≤ 3688)
    (hN : N ≤ finalizeStack) (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) :
    r.LeafK x m' := by
  have k := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 816)
    (h : BytesAt m.dmem (r.off o) bs) ↦
    r.bytesAt_of_call hpre hc han hN hout (o := o) (bs := bs) (by omega) (Or.inl (by omega)) h
  have kw := fun {o v} (h : r.WordAt m o v) (ho : o + 8 ≤ 816) ↦
    k (o := o) (bs := wordBytes v) (by rw [length_wordBytes]; omega) h
  have hl := h.len
  exact ⟨hl, k (by omega) h.digits, kw h.out (by omega), kw h.seed (by omega),
    k (by simp) h.layer, k (by simp [be64]) h.tree, k (by simp [be32]) h.leaf,
    regIs_of_saved' rfl h.r12 hS⟩

end


theorem adrs1_eq (key : OtsKey) :
    key.adrs 1 0 0 = [key.layer.toUInt8] ++ (be64 key.tree ++ ([1] ++ (be32 key.leaf ++
      List.replicate 8 0))) := by
  simp [OtsKey.adrs, adrs, be32]

theorem length_keyAdrs (key : OtsKey) (t : UInt8) (a b : UInt32) : (key.adrs t a b).length = 22 :=
  length_adrs _ _ _ _ _ _

section
variable [Host] {r : Run}

/-- **`b42`**: the chain ends copied to `1048`. -/
theorem stage1 (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hEl : E.length = 1296) {m : MachineData} (hF : r.Frame m)
    (hK : r.LeafK x m) (hE : BytesAt m.dmem (r.off 2344) E) :
    Eventually (step1 Host.exe) (fun st ↦
      st.pc = Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b43Offset) ∧ r.Frame st.data ∧
        r.LeafK x st.data ∧ Run.RegIs st.data .rbx (r.off 1048) ∧
        BytesAt st.data.dmem (r.off 1048) E)
      ⟨m, Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b42Offset)⟩ := by
  refine leaf_block r hp hpre Sphincs.WotsLeaf.b42_in_code (List.cons_ne_nil _ _) run_b42 hF
    ⟨hK.r12, trivial⟩ fun st1 hwf1 hm1 hpc1 ↦ ?_
  have hc1 := Run.AtCall.of_match r hpre hF hm1 hwf1 rfl rfl
  have hK1 := hK.of_block hpre hm1 hwf1 (by decide) rfl
  have h0 : Run.RegIs st1.data .rdi (r.off 1048) := (hm1.regs .rdi _ rfl).trans (eval_ptr' 1048)
  have h1 : Run.RegIs st1.data .rsi (r.off 2344) := (hm1.regs .rsi _ rfl).trans (eval_ptr' 2344)
  have h2 : (reg st1.data .rdx).toNat = 1296 := regIs_toNat' (hm1.regs .rdx _ rfl) (by decide)
  have hE1 : BytesAt st1.data.dmem (r.off 2344) E :=
    r.bytesAt_kept hpre hm1 hwf1 (by omega) hE (by rw [hEl]; decide)
  refine Eventually.bind (Spec.apply hc.1 hpc1.1
    (r.memcpy_pre hpre hc1 h0 h1 h2 (by decide) (by decide) (by decide))) fun st2 h' ↦ ?_
  obtain ⟨hB, hout, hS⟩ := r.memcpy_out h0 h1 h2 h'.2.2
  refine .done _ ⟨?_, r.frame_of_call hpre hc1 hS h'.2.1 (by decide) (Nat.zero_le _) hout,
    hK1.of_call hpre hc1 hS (by decide) (by decide) (Nat.zero_le _) hout,
    regIs_of_saved' rfl ((hm1.regs .rbx _ rfl).trans (eval_ptr' 1048)) hS, ?_⟩
  · rw [h'.1, hpc1.2]
    exact pc_after' NativeRustcX64.Sphincs.WotsLeaf.b42_next
  · rw [bytesOf_eq hE1 hEl] at hB
    exact hB

end

end

end NativeRustcX64.WotsLeafProof
