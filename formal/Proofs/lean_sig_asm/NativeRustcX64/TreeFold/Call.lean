module

public import NativeRustcX64.TreeFold.Inv
public meta import NativeRustcX64.Spec.Keccak

/-!
# What a call from `tree_fold` needs (x86-64)

From the entry state `m0` and a state `st` of the function that keeps `m0`'s mapped bytes and its
memory outside the stack: the stack's bytes are mapped (`mapped_of_stack`), the bytes of the
inputs, the round constants and the loader's slots are as at the entry (`same_of_apart`).
-/

namespace NativeRustcX64.TreeFold

open NativeRustc NativeRustcX64.Sym NativeRustcX64.Hasher NativeRustcX64.KeccakF

public section

variable [Labels] {m0 st : MachineData}

omit [Labels] in
theorem toNat_add_ofNat'' (a : BitVec 64) {i : Nat} (h : a.toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat' h

/-- The stack's bytes are mapped in any state that keeps the entry's mapped bytes. -/
theorem mapped_of_stack (hpre : TreeFoldPre m0) (g : Geo m0) (hk : Kept m0.dmem st.dmem)
    {a : BitVec 64} {n : Nat} (h1 : (rspOf m0).toNat ≤ a.toNat + 1264)
    (h2 : a.toNat + n ≤ (rspOf m0).toNat + 8) : Mapped st.dmem a n := by
  have hmap := hpre.2.2.1.2.2
  have hb := stackBelow_add (m := m0) (n := treeFoldStack) g.s
  have hu : treeFoldStack = 1264 := rfl
  have hs8 := g.s8
  have ha := a.isLt
  intro i hi
  obtain ⟨d, hd⟩ : ∃ d, a.toNat = (stackBelow m0 treeFoldStack).toNat + d := ⟨a.toNat - (stackBelow m0 treeFoldStack).toNat, by omega⟩
  apply hk
  have := hmap (d + i) (by omega)
  have e : stackBelow m0 treeFoldStack + BitVec.ofNat 64 (d + i) = a + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat' (by omega), toNat_add_ofNat' (by omega)]
    omega
  rwa [show rspOf m0 - BitVec.ofNat 64 treeFoldStack = stackBelow m0 treeFoldStack from rfl, e] at this

omit [Labels] in
/-- Outside the stack, a state keeping the entry's memory has its bytes. -/
theorem same_of_apart (g : Geo m0) (hs : SameOutside m0.dmem st.dmem (Stk m0)) {a : BitVec 64}
    {n : Nat} (h : a.toNat + n + 1264 ≤ (rspOf m0).toNat ∨ (rspOf m0).toNat ≤ a.toNat)
    (hn : a.toNat + n ≤ 2 ^ 64) {i : Nat} (hi : i < n) :
    st.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  apply hs
  rw [stk_iff g, toNat_add_ofNat' (by omega)]
  omega

omit [Labels] in
theorem rcBytes_length : rcBytes.length = 192 := by native_decide

omit [Labels] in
/-- Below the frame, a callee's stack is `n'` bytes below `fr`. -/
theorem below_frame {st : MachineData} {n' : Nat} (g : Geo m0) (hsp : reg st .rsp = fr m0)
    (hn' : n' ≤ 672) : (stackBelow st n').toNat + n' = (fr m0).toNat := by
  have hf := fr_toNat g
  have := g.s
  have h : n' ≤ (rspOf st).toNat := by
    show n' ≤ (reg st .rsp).toNat
    rw [hsp]; omega
  have := stackBelow_add (m := st) h
  have e : (rspOf st).toNat = (fr m0).toNat := by show (reg st .rsp).toNat = _; rw [hsp]
  omega

/-- The round constants for a callee. -/
theorem rc_call (hpre : TreeFoldPre m0) (g : Geo m0) (gr : GeoRc m0)
    (hs : SameOutside m0.dmem st.dmem (Stk m0)) (hsp : reg st .rsp = fr m0) {n' : Nat}
    (hn' : n' ≤ 672) : RcAt st n' := by
  obtain ⟨hb, hnw, -⟩ := hpre.2.2.2.1
  have hB := below_frame (st := st) g hsp hn'
  have hf := fr_toNat g
  refine ⟨?_, hnw, ?_⟩
  · intro i hi
    rw [rcBytes_length] at hi
    have := hb i (by rw [rcBytes_length]; exact hi)
    rw [same_of_apart g hs (a := rcAddr) (n := 192) (by have := gr.rs; omega) hnw hi]
    exact this
  · unfold Apart
    have := gr.rs
    omega

/-- The loader's slots for a callee. -/
theorem got_call (hpre : TreeFoldPre m0) (g : Geo m0) (hs : SameOutside m0.dmem st.dmem (Stk m0))
    (hsp : reg st .rsp = fr m0) {n' : Nat} (hn' : n' ≤ 672)
    {areas : List (BitVec 64 × Nat)} {syms : List Label}
    (hsub : syms.Sublist ["memcpy", "memset"])
    (harea : ∀ a ∈ areas, (fr m0).toNat ≤ a.1.toNat ∧ a.1.toNat + a.2 ≤ (fr m0).toNat + 592) :
    GotAt st n' areas syms := by
  have hgot := (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).symbols hsub
  have hB := below_frame (st := st) g hsp hn'
  have hf := fr_toNat g
  have hB0 := stackBelow_add (m := m0) (n := treeFoldStack) g.s
  have hu : treeFoldStack = 1264 := rfl
  have key : ∀ l ∈ syms, (gotAddr l).toNat + 8 + 1264 ≤ (rspOf m0).toNat ∨
      (rspOf m0).toNat + 8 ≤ (gotAddr l).toNat := by
    intro l hl
    have := (hgot.1 l hl).2.2.1
    have e0 : (rspOf m0 - BitVec.ofNat 64 treeFoldStack).toNat = (stackBelow m0 treeFoldStack).toNat := rfl
    unfold Apart at this
    omega
  refine GotAt.transport (n := treeFoldStack) hgot ?_ ?_ ?_
  · intro l hl i hi
    exact same_of_apart g hs (a := gotAddr l) (n := 8) (by have := key l hl; omega)
      (by have := (hgot.1 l hl).2.1; unfold NoWrap at this; omega) hi
  · intro l hl
    unfold Apart
    have := key l hl
    have e : (rspOf st - BitVec.ofNat 64 n').toNat = (stackBelow st n').toNat := rfl
    rw [e]
    omega
  · intro l hl a ha
    have := harea a ha
    have := key l hl
    unfold Apart
    omega

omit [Labels] in
theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- `memset` of the hasher. -/
theorem memset_pre (hpre : TreeFoldPre m0) (g : Geo m0) (hk : Kept m0.dmem st.dmem)
    (hsp : reg st .rsp = fr m0) (hrdi : reg st .rdi = fr m0 + 200#64)
    (hrdx : reg st .rdx = 344#64) : MemsetPre st := by
  have hf := fr_toNat g
  have := g.s
  have := g.s8
  have hd : (reg st .rdi).toNat = (fr m0).toNat + 200 := by
    rw [hrdi]; exact toNat_add_ofNat' (by omega)
  have hn : (reg st .rdx).toNat = 344 := by rw [hrdx]; rfl
  have hh2 : (fr m0 + 200#64).toNat = (fr m0).toNat + 200 := toNat_add_ofNat' (by omega)
  have hsp' : (rspOf st).toNat = (fr m0).toNat := by show (reg st .rsp).toNat = _; rw [hsp]
  show StackOk st 0 ∧ Mapped st.dmem (reg st .rdi) (reg st .rdx).toNat ∧
    NoWrap (reg st .rdi) (reg st .rdx).toNat ∧
    Apart (reg st .rdi) (reg st .rdx).toNat (rspOf st) 8
  rw [hn]
  refine ⟨⟨by omega, by omega, ?_⟩, ?_, ?_, ?_⟩
  · rw [show rspOf st - BitVec.ofNat 64 0 = fr m0 by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]; exact hsp]
    exact mapped_of_stack hpre g hk (by omega) (by omega)
  · rw [hrdi]
    exact mapped_of_stack hpre g hk (by omega) (by omega)
  · unfold NoWrap; omega
  · unfold Apart; omega

/-- `Hasher::update` of the hasher with `len` bytes at `d`, in the frame or outside the stack. -/
theorem update_pre (hpre : TreeFoldPre m0) (g : Geo m0) (gr : GeoRc m0) (hk : Kept m0.dmem st.dmem)
    (hs : SameOutside m0.dmem st.dmem (Stk m0)) (hsp : reg st .rsp = fr m0)
    (hrdi : reg st .rdi = fr m0 + 200#64) {d : BitVec 64} {len : Nat} (hrsi : reg st .rsi = d)
    (hrdx : reg st .rdx = BitVec.ofNat 64 len) (hlen : len ≤ 40)
    (hdm : Mapped st.dmem d len) (hdn : d.toNat + len ≤ 2 ^ 64)
    (hd : (d.toNat + len + 1264 ≤ (rspOf m0).toNat ∨ (rspOf m0).toNat + 8 ≤ d.toNat) ∨
      ((fr m0).toNat + 8 ≤ d.toNat ∧ d.toNat + len ≤ (fr m0).toNat + 200))
    (hhold : ∃ a, Keccak.HasherHolds (bytesOf st.dmem (fr m0 + 200#64) 344) a) : UpdatePre st := by
  have hf := fr_toNat g
  have := g.s
  have := g.s8
  have hB := below_frame (st := st) (n' := updateStack) g hsp (by native_decide)
  have hu : updateStack = 400 := rfl
  have hh : (reg st .rdi).toNat = (fr m0).toNat + 200 := by
    rw [hrdi]; exact toNat_add_ofNat' (by omega)
  have hh2 : (fr m0 + 200#64).toNat = (fr m0).toNat + 200 := toNat_add_ofNat' (by omega)
  have e0 : (rspOf st - BitVec.ofNat 64 updateStack).toNat = (stackBelow st updateStack).toNat := rfl
  have hn : (reg st .rdx).toNat = len := by rw [hrdx]; exact toNat_ofNat_lt (by omega)
  have hsp' : (rspOf st).toNat = (fr m0).toNat := by show (reg st .rsp).toNat = _; rw [hsp]
  have hStk : StackOk st updateStack := by
    refine ⟨by omega, by omega, fun i hi => ?_⟩
    exact mapped_of_stack hpre g hk (a := rspOf st - BitVec.ofNat 64 updateStack) (n := updateStack + 8)
      (by omega) (by omega) i hi
  show StackOk st updateStack ∧ RcAt st updateStack ∧
    (∃ a, Keccak.HasherHolds (bytesOf st.dmem (reg st .rdi) 344) a) ∧
    Mapped st.dmem (reg st .rdi) 344 ∧ NoWrap (reg st .rdi) 344 ∧
    Mapped st.dmem (reg st .rsi) (reg st .rdx).toNat ∧ NoWrap (reg st .rsi) (reg st .rdx).toNat ∧
    Apart (reg st .rdi) 344 (reg st .rsi) (reg st .rdx).toNat ∧
    Apart (reg st .rdi) 344 (stackBelow st updateStack) (updateStack + 8) ∧
    Apart (reg st .rsi) (reg st .rdx).toNat (stackBelow st updateStack) (updateStack + 8) ∧
    Apart (reg st .rdi) 344 rcAddr 192 ∧ GotAt st updateStack [(reg st .rdi, 344)] ["memcpy"]
  rw [hrsi, hn]
  have hr := gr.rs
  have hrn := gr.nw
  refine ⟨hStk, rc_call hpre g gr hs hsp (by native_decide), by rw [hrdi]; exact hhold, ?_, ?_, hdm, hdn, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hrdi]; exact mapped_of_stack hpre g hk (by omega) (by omega)
  · unfold NoWrap; omega
  · unfold Apart; omega
  · unfold Apart; omega
  · unfold Apart; omega
  · unfold Apart; omega
  · refine got_call hpre g hs hsp (by native_decide) (List.Sublist.cons_cons _ (List.nil_sublist _)) ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    rw [hrdi, hh2]
    omega

/-- `Hasher::finalize` of the hasher into the frame's 32 bytes at 128. -/
theorem finalize_pre (hpre : TreeFoldPre m0) (g : Geo m0) (gr : GeoRc m0)
    (hk : Kept m0.dmem st.dmem) (hs : SameOutside m0.dmem st.dmem (Stk m0))
    (hsp : reg st .rsp = fr m0) (hrdi : reg st .rdi = fr m0 + 128#64)
    (hrsi : reg st .rsi = fr m0 + 200#64)
    (hhold : ∃ a, Keccak.HasherHolds (bytesOf st.dmem (fr m0 + 200#64) 344) a) :
    FinalizePre st := by
  have hf := fr_toNat g
  have := g.s
  have := g.s8
  have hB := below_frame (st := st) (n' := finalizeStack) g hsp (by native_decide)
  have hu : finalizeStack = 672 := rfl
  have ho : (reg st .rdi).toNat = (fr m0).toNat + 128 := by
    rw [hrdi]; exact toNat_add_ofNat' (by omega)
  have hh : (reg st .rsi).toNat = (fr m0).toNat + 200 := by
    rw [hrsi]; exact toNat_add_ofNat' (by omega)
  have hh2 : (fr m0 + 200#64).toNat = (fr m0).toNat + 200 := toNat_add_ofNat' (by omega)
  have ho2 : (fr m0 + 128#64).toNat = (fr m0).toNat + 128 := toNat_add_ofNat' (by omega)
  have e0 : (rspOf st - BitVec.ofNat 64 finalizeStack).toNat = (stackBelow st finalizeStack).toNat := rfl
  have hsp' : (rspOf st).toNat = (fr m0).toNat := by show (reg st .rsp).toNat = _; rw [hsp]
  have hStk : StackOk st finalizeStack := by
    refine ⟨by omega, by omega, fun i hi => ?_⟩
    exact mapped_of_stack hpre g hk (a := rspOf st - BitVec.ofNat 64 finalizeStack)
      (n := finalizeStack + 8) (by omega) (by omega) i hi
  show StackOk st finalizeStack ∧ RcAt st finalizeStack ∧
    (∃ a, Keccak.HasherHolds (bytesOf st.dmem (reg st .rsi) 344) a) ∧
    Mapped st.dmem (reg st .rsi) 344 ∧ NoWrap (reg st .rsi) 344 ∧
    Mapped st.dmem (reg st .rdi) 32 ∧ NoWrap (reg st .rdi) 32 ∧
    Apart (reg st .rdi) 32 (reg st .rsi) 344 ∧
    Apart (reg st .rsi) 344 (stackBelow st finalizeStack) (finalizeStack + 8) ∧
    Apart (reg st .rdi) 32 (stackBelow st finalizeStack) (finalizeStack + 8) ∧
    Apart (reg st .rdi) 32 rcAddr 192 ∧
    GotAt st finalizeStack [(reg st .rdi, 32), (reg st .rsi, 344)] ["memcpy", "memset"]
  have hr := gr.rs
  have hrn := gr.nw
  refine ⟨hStk, rc_call hpre g gr hs hsp (by native_decide), by rw [hrsi]; exact hhold, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hrsi]; exact mapped_of_stack hpre g hk (by omega) (by omega)
  · unfold NoWrap; omega
  · rw [hrdi]; exact mapped_of_stack hpre g hk (by omega) (by omega)
  · unfold NoWrap; omega
  · unfold Apart; omega
  · unfold Apart; omega
  · unfold Apart; omega
  · unfold Apart; omega
  · refine got_call hpre g hs hsp (by native_decide) (List.Sublist.refl _) ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rw [hrdi, ho2]; omega
    · rw [hrsi, hh2]; omega

end

end NativeRustcX64.TreeFold
