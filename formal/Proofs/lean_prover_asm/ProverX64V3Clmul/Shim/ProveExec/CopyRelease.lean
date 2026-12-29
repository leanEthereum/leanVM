module

public import ProverX64V3Clmul.Shim.ProveExec.PageLoop
import ProverX64V3Clmul.Shim.Drop.Run

/-!
# From the copy of the built object to the release of its pages, in `cpu::prove_execution` (x86-64)

`copy_release`, directives 2624 to 2645: `memcpy` moves the object's 296 bytes to the frame, and the run frees every page that the copied `Vec` names, none if it
is empty. The words of the `Vec` are read from the source object: the buffer's address at its byte 8, the count at its byte 16.

The state at 2624, that the pages and the buffer are live blocks, and the contracts of `memcpy` and `free` are hypotheses.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime

public section

/-- A word of the copied bytes. -/
theorem copied_word {d d' : DataMem} {src dst : BitVec 64} {n o v : Nat} (h : BytesAt d' dst (NativeRustcX64.bytesOf d src n))
    (hw : ProverAsm.Runtime.WordAt d (src + BitVec.ofNat 64 o) 8 v) (ho : o + 8 ≤ n) :
    ProverAsm.Runtime.WordAt d' (dst + BitVec.ofNat 64 o) 8 v := by
  have e : ∀ i < 8, d'.get? (dst + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = d.get? (src + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hw.1 i hi)
    have hl : o + i < (NativeRustcX64.bytesOf d src n).length := by
      simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]
      omega
    have := h (o + i) hl
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range] at this
    rw [BitVec.add_assoc] at hx
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add] at *
    rw [this, hx]
    rfl
  refine ⟨fun i hi => by rw [e i hi]; exact hw.1 i hi, Eq.trans ?_ hw.2⟩
  unfold ProverAsm.Runtime.wordOf
  congr 1
  exact List.map_congr_left fun i hi => by rw [e i (List.mem_range.mp hi)]

section
variable [Host] {k S N : Nat} {rt : Runtime} {σ : RtState} {st : MachineState} {src b : BitVec 64} {cap : Nat}

/-- **The copy and the pages' release** (2624 to 2645): `ps` the pages that the `Vec` at the source names, each a live block of `N` bytes, the buffer a live block of
`cap` bytes. A byte that is data memory, not the runtime's, off the stack, the frame and the pages is as it was, and not the runtime's at 2645. -/
theorem copy_release (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 2624)) (hF : FrameOk st.data) (hO : FrameOff σ st.data)
    (hrt : RtPre rt (S + 8) σ st.data) (hdf : st.data.df = false)
    (hs : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 192#64) 8 src.toNat) (hm : Mapped st.data.dmem src 296) (hn : NoWrap src 296)
    (ha : Apart (rspOf st.data) 2208 src 296) (hoff : ∀ q, InRange src 296 q → ¬ scratchRet st.data (S + 8) q ∧ ¬ σ.own q)
    (hcpy : MemcpySpec S) (hfree : FreeSpec rt S) (ps : List (BitVec 64))
    (hb : ProverAsm.Runtime.WordAt st.data.dmem (src + 8#64) 8 b.toNat) (hc : ProverAsm.Runtime.WordAt st.data.dmem (src + 16#64) 8 ps.length)
    (hcap : 8 * ps.length ≤ cap) (hlen : ps.length < 2 ^ 64)
    (hw : ∀ j (hj : j < ps.length), ProverAsm.Runtime.WordAt st.data.dmem (b + BitVec.ofNat 64 (8 * j)) 8 ps[j].toNat)
    (hnd : ps ≠ [] → ((b, cap) :: ps.map fun p => (p, N)).Nodup)
    (hin : ps ≠ [] → ∀ x ∈ (b, cap) :: ps.map fun p => (p, N),
      x ∈ σ.live ∧ ∀ q, InRange x.1 x.2 q → ¬ scratchRet st.data (S + 8) q ∧ ¬ InRange (rspOf st.data) 2208 q) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 2645) ∧ rspOf s.data = rspOf st.data ∧ s.data.df = false ∧ reg s.data .rbx = b ∧
      BytesAt s.data.dmem (rspOf st.data + 480#64) (NativeRustcX64.bytesOf st.data.dmem src 296) ∧ FrameOk s.data ∧
      (∀ o, 8 ≤ o → o < 2208 → (o < 448 ∨ 456 ≤ o ∧ o < 480 ∨ 776 ≤ o) →
        s.data.dmem.get? (rspOf st.data + BitVec.ofNat 64 o) = st.data.dmem.get? (rspOf st.data + BitVec.ofNat 64 o)) ∧
      reg s.data .rbp = reg st.data .rbp ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 448#64) 8 (ProverAsm.Runtime.wordOf st.data.dmem (src + 288#64) 8) ∧
      ∃ σ', RtPre rt (S + 8) σ' s.data ∧ FrameOff σ' s.data ∧ σ'.live = (ps.map fun p => (p, N)).foldl List.erase σ.live ∧
        ∀ q, (st.data.dmem.get? q).isSome → ¬ σ.own q → ¬ scratchRet st.data (S + 8) q → ¬ InRange (rspOf st.data) 2208 q →
          (∀ p ∈ ps, ¬ InRange p N q) → s.data.dmem.get? q = st.data.dmem.get? q ∧ ¬ σ'.own q) st := by
  refine Eventually.bind (copy_run hp hpc hF hO hrt hdf hs hm hn ha hoff hcpy) fun s1 ⟨hpc1, hr1, hdf1, hby, hk, hso', hkr1, h448⟩ => ?_
  have hso : SameOutside st.data.dmem s1.data.dmem fun q => InRange (rspOf st.data) 2208 q ∨ scratchRet st.data (S + 8) q := hso'.mono fun q hq => by
    rcases hq with hq | hq | hq
    · exact .inl (frame_part (o := 448) (by decide) (by decide) hq)
    · exact .inl (frame_part (o := 480) (by decide) (by decide) hq)
    · exact .inr hq
  have hrt1 : RtPre rt (S + 8) σ s1.data := RtPre.of_same hrt hr1 hk hso (fun q hq => hq.elim (hO.own q) (hrt.2.2.2.1 q))
    fun l hl i hi hq => hq.elim (hO.got l hl i hi) (hrt.2.2.2.2.2 l hl i hi)
  have hF1 : FrameOk s1.data := ⟨by rw [hr1]; exact fun i hi => hk _ (hF.1 i hi), by rw [hr1]; exact hF.2⟩
  have hfm : "free" ∈ runtimeSyms := by decide
  have hg := hrt1.2.2.2.2.1.1 "free" hfm
  have hga : Apart (rspOf s1.data) 2208 (gotAddr "free") 8 := by
    have := Drop.apart_of_off hg.2.1 hF.2 (by decide) (by decide) fun i hi => hO.got "free" hfm i hi
    rw [hr1]
    unfold Apart at this ⊢
    omega
  have hb1 : ProverAsm.Runtime.WordAt s1.data.dmem (rspOf s1.data + 488#64) 8 b.toNat := by
    have := copied_word (o := 8) hby hb (by decide)
    rwa [BitVec.add_assoc, ← hr1] at this
  have hc1 : ProverAsm.Runtime.WordAt s1.data.dmem (rspOf s1.data + 496#64) 8 (BitVec.ofNat 64 ps.length).toNat := by
    have := copied_word (o := 16) hby hc (by decide)
    rwa [BitVec.add_assoc, ← hr1, ← Nat.mod_eq_of_lt hlen, ← BitVec.toNat_ofNat] at this
  have stk : ∀ {s : MachineData}, rspOf s = rspOf st.data → ∀ {q}, scratchRet s (S + 8) q → scratchRet st.data (S + 8) q := fun h _ hq => by
    unfold scratchRet at hq ⊢
    rwa [h] at hq
  refine Eventually.bind (page_enter hp hpc1 hF1 hb1 hc1 hg.1 hg.2.1 hga) fun s2 ⟨hd2, hr2, hdf2, hbx, hkr2, h⟩ => ?_
  have hr2' : rspOf s2.data = rspOf st.data := hr2.trans hr1
  have hrt2 : RtPre rt (S + 8) σ s2.data := RtPre.of_same (W := fun _ => False) hrt1 hr2 (by rw [hd2]; exact fun _ h => h)
    (fun q _ => by rw [hd2]) (fun _ h => h.elim) fun _ _ _ _ h => h
  have keep : ∀ q, ¬ scratchRet st.data (S + 8) q → ¬ InRange (rspOf st.data) 2208 q → s2.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 => by
    rw [hd2]
    exact hso q fun h => h.elim h2 h1
  have hF2 : FrameOk s2.data := ⟨by rw [hr2, hd2]; exact hF1.1, by rw [hr2]; exact hF1.2⟩
  have hO2 : FrameOff σ s2.data := ⟨by rw [hr2']; exact hO.own, by rw [hr2']; exact hO.got⟩
  -- the frame's words that the copy leaves
  have fw : ∀ o, 8 ≤ o → o < 2208 → (o < 448 ∨ 456 ≤ o ∧ o < 480 ∨ 776 ≤ o) →
      s2.data.dmem.get? (rspOf st.data + BitVec.ofNat 64 o) = st.data.dmem.get? (rspOf st.data + BitVec.ofNat 64 o) := fun o h1 h2 h3 => by
    rw [hd2]
    refine hso' _ fun hx => ?_
    rcases hx with hx | hx | hx
    · exact off_part (o' := 448) hF.2 (by decide) (by decide) h2 (by omega) hx
    · exact off_part (o' := 480) hF.2 (by decide) (by decide) h2 (by omega) hx
    · exact frame_off_stack hrt.1 hF.2 h1 h2 hx
  rcases h with ⟨hpc2, h0⟩ | ⟨hpc2, h0, h14, h15, h12⟩
  · have hnil : ps = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat h0
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen] at this)
    subst hnil
    exact .done _ ⟨hpc2, hr2', hdf2.trans hdf1, hbx, by rw [hd2]; exact hby, hF2, fw, hkr2.trans hkr1, by rw [hd2]; exact h448, σ, hrt2, hO2, rfl, fun q _ h2 h3 h4 _ => ⟨keep q h3 h4, h2⟩⟩
  have hne : ps ≠ [] := fun h => h0 (by rw [h]; rfl)
  have fr : ∀ {m : MachineData} {σ' : RtState}, rspOf m = rspOf s2.data → RtPre rt (S + 8) σ' m →
      (∀ q, (s2.data.dmem.get? q).isSome → ¬ σ.own q → ¬ scratchRet s2.data (S + 8) q → (∀ p ∈ ps, ¬ InRange p N q) →
        m.dmem.get? q = s2.data.dmem.get? q ∧ ¬ σ'.own q) → ∀ o, 8 ≤ o → o < 2208 →
        m.dmem.get? (rspOf s2.data + BitVec.ofNat 64 o) = s2.data.dmem.get? (rspOf s2.data + BitVec.ofNat 64 o) ∧
          ¬ σ'.own (rspOf s2.data + BitVec.ofNat 64 o) := fun hr h hk o h1 h2 => by
    have hq : InRange (rspOf s2.data) 2208 (rspOf s2.data + BitVec.ofNat 64 o) := Runtime.inRange_add (by decide) h2
    refine hk _ (hF2.1 o h2) (hO2.own _ hq) (frame_off_stack hrt2.1 hF2.2 h1 h2) fun p hp hx => ?_
    exact ((hin hne (p, N) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hp, rfl⟩))).2 _ hx).2 (by rw [← hr2']; exact hq)
  refine (pages_loop hp hfree ps 0 σ s2 hne hpc2 hrt2 (hdf2.trans hdf1) h12 hbx (by rw [Nat.zero_add]; exact h14) h15 (by omega) (fun j hj => ?_) (hnd hne)
    fun x hx => ⟨(hin hne x hx).1, fun q hq h => ((hin hne x hx).2 q hq).1 (stk hr2' h)⟩).mono
    fun s ⟨a1, a2, a3, a4, _, akr, σ', a6, a7, a8⟩ => ⟨a1, a2.trans hr2', a3, a4, fun i hi => ?_, (frame_after hF2 hO2 a2 a6 (fr a2 a6 a8)).1,
      fun o h1 h2 h3 => by rw [← fw o h1 h2 h3, ← hr2']; exact (fr a2 a6 a8 o h1 h2).1,
      akr.trans (hkr2.trans hkr1), h448.of_agree fun i hi => ?_, σ', a6, (frame_after hF2 hO2 a2 a6 (fr a2 a6 a8)).2, a7, fun q h1 h2 h3 h4 h5 => ?_⟩
  · have hbl := hin hne (b, cap) (by simp)
    have hcl := (hrt.2.2.1.2.2 _ hbl.1).2.2.2.2.2
    simp only at hcl
    rw [Nat.zero_add]
    refine (hw j hj).of_agree fun t ht => ?_
    have hq : InRange b cap (b + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 t) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact Runtime.inRange_add (by omega) (by omega)
    exact keep _ (hbl.2 _ hq).1 (hbl.2 _ hq).2
  · -- a byte of the copied object: in the frame, off the stack, the runtime's memory and the pages
    have hi' : i < 296 := by simpa [NativeRustcX64.bytesOf] using hi
    have hnw := hF.2
    unfold NoWrap at hnw
    have hq : InRange (rspOf st.data) 2208 (rspOf st.data + 480#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, show (480#64 : BitVec 64) = BitVec.ofNat 64 480 from rfl, ← BitVec.ofNat_add]
      exact Runtime.inRange_add (by omega) (by omega)
    have hb2 := hby i hi
    rw [← hd2] at hb2
    refine (a8 _ (by rw [hb2]; rfl) (hO.own _ hq) (fun hx => ?_) fun p hp hx => ?_).1.trans hb2
    · have hx := stk hr2' hx
      have h1 := hrt.1.1
      have e : (rspOf st.data - BitVec.ofNat 64 (S + 8)).toNat = (rspOf st.data).toNat - (S + 8) := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      have hx := (Runtime.inRange_iff (by omega)).1 hx
      have e2 : (rspOf st.data + 480#64 + BitVec.ofNat 64 i).toNat = (rspOf st.data).toNat + 480 + i := by
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      omega
    · exact ((hin hne (p, N) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hp, rfl⟩))).2 _ hx).2 hq
  · rw [show (448#64 : BitVec 64) = BitVec.ofNat 64 448 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, ← hd2, ← hr2']
    exact (fr a2 a6 a8 (448 + i) (by omega) (by omega)).1
  · have hk2 := keep q h3 h4
    have := a8 q (by rw [hk2]; exact h1) h2 (fun hx => h3 (stk hr2' hx)) h5
    rwa [hk2] at this

end

end

#guard_axioms copied_word
#guard_axioms copy_release

end ProverX64V3Clmul.Shim.ProveExec
