module

public import NativeRustcArm.XmssVerify.Leaf.Glue

/-!
# The leaf's calls

From the chain ends at `2704` (`b48`): copied to `1616` (`memcpy`, `stage48`); the leaf's address
of type 2 written at `2704` and the leaf's hasher (`4184`) zeroed (`memset`, `stage49`); the
hasher updated with `P` (`stage50`), the address (`stage51`) and the ends (`stage52`); finalized
into `4144` (`stage53`): there the hash of `P | A | ends`.
-/

namespace NativeRustcArm.XmssVerifyProof.Leaf

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm
  LeanVM.Protocol.KeccakHash
open NativeRustcArm.Xmss.XmssVerify

public section

/-- The leaf's address. -/
@[expose] def leafAddr (r : Run) : List UInt8 := address (tweak 2 0 r.e)

theorem length_leafAddr (r : Run) : (leafAddr r).length = 16 := by
  rw [leafAddr, address_leaf]
  simp [length_u32Bytes]

variable [Host] (r : Run)

/-! ## The states -/

/-- At `b49`: the ends copied to `1616`, the leaf index at `8`. -/
@[expose] def At49 (ends : List (List UInt8)) (m : MachineData) : Prop :=
  Base r m ∧ BytesAt m.dmem (r.off 1616) ends.flatten ∧ ends.flatten.length = 1024 ∧
    r.WordAt m 8 r.e.toUInt64

/-- At `b50`: X24 the leaf index, the address at `2704`, the leaf's hasher new. -/
@[expose] def At50 (ends : List (List UInt8)) (m : MachineData) : Prop :=
  Base r m ∧ Run.RegIs m .X24 r.e.toUInt64.toBitVec ∧ BytesAt m.dmem (r.off 1616) ends.flatten ∧
    ends.flatten.length = 1024 ∧ BytesAt m.dmem (r.off 2704) (leafAddr r) ∧
    BytesAt m.dmem (r.off 4184) Keccak.new

/-- At `b51`: the hasher has absorbed `P`. -/
@[expose] def At51 (ends : List (List UInt8)) (m : MachineData) : Prop :=
  Base r m ∧ Run.RegIs m .X24 r.e.toUInt64.toBitVec ∧ BytesAt m.dmem (r.off 1616) ends.flatten ∧
    ends.flatten.length = 1024 ∧ BytesAt m.dmem (r.off 2704) (leafAddr r) ∧
    HasherHolds (bytesOf m.dmem (r.off 4184) 344) r.pp

/-- At `b52`: the hasher has absorbed `P | A`. -/
@[expose] def At52 (ends : List (List UInt8)) (m : MachineData) : Prop :=
  Base r m ∧ Run.RegIs m .X24 r.e.toUInt64.toBitVec ∧ BytesAt m.dmem (r.off 1616) ends.flatten ∧
    ends.flatten.length = 1024 ∧ HasherHolds (bytesOf m.dmem (r.off 4184) 344) (r.pp ++ leafAddr r)

/-- At `b53`: the hasher has absorbed `P | A | ends`. -/
@[expose] def At53 (ends : List (List UInt8)) (m : MachineData) : Prop :=
  Base r m ∧ Run.RegIs m .X24 r.e.toUInt64.toBitVec ∧
    HasherHolds (bytesOf m.dmem (r.off 4184) 344) (r.pp ++ leafAddr r ++ ends.flatten)

/-- At `b54`: the hash at `4144`. -/
@[expose] def At54 (ends : List (List UInt8)) (m : MachineData) : Prop :=
  Base r m ∧ Run.RegIs m .X24 r.e.toUInt64.toBitVec ∧
    BytesAt m.dmem (r.off 4144) (hashBytes (r.pp ++ leafAddr r ++ ends.flatten))

variable {r}

/-- The fresh symbolic state of a state of the leaf. -/
theorem match_leaf (hpre : r.Pre) {m : MachineData} (hB : Base r m) :
    Match (r.env m) leafS m :=
  r.match_frame hpre hB.1 (known := leafKnown) (labels := []) (bounds := []) (aliases := [])
    ⟨known_ptr hB.2.2.2, known_ptr hB.1.2.1, trivial⟩ trivial trivial trivial

/-! ## The stages -/

/-- **`b48`**: the ends copied to `1616` (`memcpy`). -/
theorem stage48 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : r.AtLeaf ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b49Offset ∧ At49 r ends st.data)
      ⟨m, r.pc b48Offset⟩ := by
  obtain ⟨hF, hIn, hE, hlen, h26, h0, h8⟩ := h
  have hB : Base r m := ⟨hF, hIn, h0, h26⟩
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  refine blk r hp b48_in_code (List.cons_ne_nil _ _) run_b48 hwf (match_leaf hpre hB)
    fun st hm hpc ↦ ?_
  have hmem : st.data.dmem = m.dmem := hm.dmem_eq hwf rfl
  have hB1 := Base.of_match hpre hB hm hwf rfl rfl rfl (by decide) (by decide)
  have h0' : Run.RegIs st.data .X0 (r.off 1616) := regIs_ptr hm rfl
  have h1' : Run.RegIs st.data .X1 (r.off 2704) := regIs_ptr hm rfl
  have h2' : st.data.regs.X2.toNat = 1024 := x2_eq hm rfl (by decide)
  refine call_then hpc hc.1 (r.memcpy_pre hpre hB1.1 h0' h1' h2' (by decide) (by decide)
    (by decide)) fun st' hpc' hpost ↦ ?_
  obtain ⟨hcp, hout, hS⟩ := r.memcpy_out h0' h1' h2' hpost
  refine .done _ ⟨by rw [hpc', b48_next], hB1.of_call hpre hS (by decide) (by decide)
    (by decide) hout, ?_, hlen, ?_⟩
  · have := bytesOf_of_bytesAt (d := st.data.dmem) (by rw [hmem]; exact hE)
    rw [hlen] at this
    rwa [this] at hcp
  · exact r.bytesAt_of_call hpre hB1.1 (by decide) (by decide) hout (by simp [length_wordBytes])
      (by simp only [length_wordBytes]; omega) (by rw [hmem]; exact h8)

/-- **`b49`**: the leaf's address at `2704`, the leaf's hasher zeroed (`memset`). -/
theorem stage49 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : At49 r ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b50Offset ∧ At50 r ends st.data)
      ⟨m, r.pc b49Offset⟩ := by
  obtain ⟨hB, hE, hlen, h8⟩ := h
  have hwf := r.frame_wf hpre hB.1 (fun _ ↦ 0)
  refine blk r hp b49_in_code (List.cons_ne_nil _ _) run_b49 hwf (match_leaf hpre hB)
    fun st hm hpc ↦ ?_
  have hB1 := Base.of_match hpre hB hm hwf rfl rfl rfl (by decide) (by decide)
  have he : (Sym.load 0 8 8).eval (r.env m) = r.e.toUInt64.toBitVec := load_word h8
  have h24 : Run.RegIs st.data .X24 r.e.toUInt64.toBitVec := (hm.regs .X24 _ rfl).trans he
  have hE1 : BytesAt st.data.dmem (r.off 1616) ends.flatten :=
    r.bytesAt_kept hpre hm hwf (by omega) hE (by rw [hlen]; decide)
  have hA : BytesAt st.data.dmem (r.off 2704) (leafAddr r) := by
    rw [leafAddr, address_leaf]
    refine BytesAt.cat ?_ (BytesAt.cat ?_ (frame_write_zero hm (o := 2712) (n := 8) (by decide)
      (by decide)) rfl) (by rw [length_u32Bytes])
    · have := frame_write_val hm (o := 2704) (n := 4) (v := .load 0 8 8) (by decide) (by decide)
      rwa [he, u32Bytes_byteOf] at this
    · have := frame_write_lit hm (o := 2708) (n := 4) (c := 33554432) (by decide) (by decide)
      rwa [show (List.range 4).map (byteOf (BitVec.ofNat 64 33554432)) = [0, 0, 0, 2] by decide]
        at this
  have h0' : Run.RegIs st.data .X0 (r.off 4184) := regIs_ptr hm rfl
  have h2' : st.data.regs.X2.toNat = 344 := x2_eq hm rfl (by decide)
  refine call_then hpc hc.2.1 (r.memset_pre hpre hB1.1 h0' h2' (by decide)) fun st' hpc' hpost ↦ ?_
  obtain ⟨hz, hout, hS⟩ := r.memset_out h0' h2' hpost
  refine .done _ ⟨by rw [hpc', b49_next], hB1.of_call hpre hS (by decide) (by decide)
    (by decide) hout, RegIs.of_saved hS rfl h24, ?_, hlen, ?_, ?_⟩
  · exact r.bytesAt_of_call hpre hB1.1 (by decide) (by decide) hout (by omega) (by omega) hE1
  · exact r.bytesAt_of_call hpre hB1.1 (by decide) (by decide) hout
      (by rw [length_leafAddr]; omega) (by rw [length_leafAddr]; omega) hA
  · rw [x1_zero hm rfl] at hz
    exact hz

/-- **`b50`**: the hasher updated with `P`. -/
theorem stage50 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : At50 r ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b51Offset ∧ At51 r ends st.data)
      ⟨m, r.pc b50Offset⟩ := by
  obtain ⟨hB, h24, hE, hlen, hA, hH⟩ := h
  have hwf := r.frame_wf hpre hB.1 (fun _ ↦ 0)
  refine blk r hp b50_in_code (List.cons_ne_nil _ _) run_b50 hwf (match_leaf hpre hB)
    fun st hm hpc ↦ ?_
  have hmem : st.data.dmem = m.dmem := hm.dmem_eq hwf rfl
  have hB1 := Base.of_match hpre hB hm hwf rfl rfl rfl (by decide) (by decide)
  have h0' : Run.RegIs st.data .X0 (r.off 4184) := regIs_ptr hm rfl
  have h1' : Run.RegIs st.data .X1 (r.off 32) := regIs_ptr hm rfl
  have h2' : st.data.regs.X2.toNat = 16 := x2_eq hm rfl (by decide)
  have hH1 : HasherHolds (bytesOf st.data.dmem (r.off 4184) 344) [] := by
    have := bytesOf_of_bytesAt hH
    rw [show Keccak.new.length = 344 from List.length_replicate] at this
    rw [hmem, this]
    exact holds_new
  refine call_then hpc hc.2.2.1 (r.update_pre hpre hB1.1 h0' h1' h2' (by decide) (by decide)
    (by decide) ⟨_, hH1⟩) fun st' hpc' hpost ↦ ?_
  obtain ⟨hh, hout, hS⟩ := r.update_out h0' h1' h2' hpost
  refine .done _ ⟨by rw [hpc', b50_next], hB1.of_call hpre hS (by decide) (by decide)
    (by decide) hout, RegIs.of_saved hS rfl (regIs_reg hm rfl h24), ?_, hlen, ?_, ?_⟩
  · exact r.bytesAt_of_call hpre hB1.1 (by decide) (by decide) hout (by omega) (by omega)
      (by rw [hmem]; exact hE)
  · exact r.bytesAt_of_call hpre hB1.1 (by decide) (by decide) hout
      (by rw [length_leafAddr]; omega) (by rw [length_leafAddr]; omega) (by rw [hmem]; exact hA)
  · have := hh _ hH1
    rwa [List.nil_append, pp_bytes hB1.2.1] at this

/-- **`b51`**: the hasher updated with the address. -/
theorem stage51 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : At51 r ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b52Offset ∧ At52 r ends st.data)
      ⟨m, r.pc b51Offset⟩ := by
  obtain ⟨hB, h24, hE, hlen, hA, hH⟩ := h
  have hwf := r.frame_wf hpre hB.1 (fun _ ↦ 0)
  refine blk r hp b51_in_code (List.cons_ne_nil _ _) run_b51 hwf (match_leaf hpre hB)
    fun st hm hpc ↦ ?_
  have hmem : st.data.dmem = m.dmem := hm.dmem_eq hwf rfl
  have hB1 := Base.of_match hpre hB hm hwf rfl rfl rfl (by decide) (by decide)
  have h0' : Run.RegIs st.data .X0 (r.off 4184) := regIs_ptr hm rfl
  have h1' : Run.RegIs st.data .X1 (r.off 2704) := regIs_ptr hm rfl
  have h2' : st.data.regs.X2.toNat = 16 := x2_eq hm rfl (by decide)
  have hH1 : HasherHolds (bytesOf st.data.dmem (r.off 4184) 344) r.pp := by
    rw [hmem]; exact hH
  refine call_then hpc hc.2.2.1 (r.update_pre hpre hB1.1 h0' h1' h2' (by decide) (by decide)
    (by decide) ⟨_, hH1⟩) fun st' hpc' hpost ↦ ?_
  obtain ⟨hh, hout, hS⟩ := r.update_out h0' h1' h2' hpost
  refine .done _ ⟨by rw [hpc', b51_next], hB1.of_call hpre hS (by decide) (by decide)
    (by decide) hout, RegIs.of_saved hS rfl (regIs_reg hm rfl h24), ?_, hlen, ?_⟩
  · exact r.bytesAt_of_call hpre hB1.1 (by decide) (by decide) hout (by omega) (by omega)
      (by rw [hmem]; exact hE)
  · have hb := bytesOf_of_bytesAt hA
    rw [length_leafAddr] at hb
    have := hh _ hH1
    rwa [hmem, hb] at this

/-- **`b52`**: the hasher updated with the ends. -/
theorem stage52 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : At52 r ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b53Offset ∧ At53 r ends st.data)
      ⟨m, r.pc b52Offset⟩ := by
  obtain ⟨hB, h24, hE, hlen, hH⟩ := h
  have hwf := r.frame_wf hpre hB.1 (fun _ ↦ 0)
  refine blk r hp b52_in_code (List.cons_ne_nil _ _) run_b52 hwf (match_leaf hpre hB)
    fun st hm hpc ↦ ?_
  have hmem : st.data.dmem = m.dmem := hm.dmem_eq hwf rfl
  have hB1 := Base.of_match hpre hB hm hwf rfl rfl rfl (by decide) (by decide)
  have h0' : Run.RegIs st.data .X0 (r.off 4184) := regIs_ptr hm rfl
  have h1' : Run.RegIs st.data .X1 (r.off 1616) := regIs_ptr hm rfl
  have h2' : st.data.regs.X2.toNat = 1024 := x2_eq hm rfl (by decide)
  have hH1 : HasherHolds (bytesOf st.data.dmem (r.off 4184) 344) (r.pp ++ leafAddr r) := by
    rw [hmem]; exact hH
  refine call_then hpc hc.2.2.1 (r.update_pre hpre hB1.1 h0' h1' h2' (by decide) (by decide)
    (by decide) ⟨_, hH1⟩) fun st' hpc' hpost ↦ ?_
  obtain ⟨hh, hout, hS⟩ := r.update_out h0' h1' h2' hpost
  refine .done _ ⟨by rw [hpc', b52_next], hB1.of_call hpre hS (by decide) (by decide)
    (by decide) hout, RegIs.of_saved hS rfl (regIs_reg hm rfl h24), ?_⟩
  have hb := bytesOf_of_bytesAt hE
  rw [hlen] at hb
  have := hh _ hH1
  rwa [hmem, hb] at this

/-- **`b53`**: the hasher finalized into `4144`. -/
theorem stage53 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : At53 r ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b54Offset ∧ At54 r ends st.data)
      ⟨m, r.pc b53Offset⟩ := by
  obtain ⟨hB, h24, hH⟩ := h
  have hwf := r.frame_wf hpre hB.1 (fun _ ↦ 0)
  refine blk r hp b53_in_code (List.cons_ne_nil _ _) run_b53 hwf (match_leaf hpre hB)
    fun st hm hpc ↦ ?_
  have hmem : st.data.dmem = m.dmem := hm.dmem_eq hwf rfl
  have hB1 := Base.of_match hpre hB hm hwf rfl rfl rfl (by decide) (by decide)
  have h0' : Run.RegIs st.data .X0 (r.off 4144) := regIs_ptr hm rfl
  have h1' : Run.RegIs st.data .X1 (r.off 4184) := regIs_ptr hm rfl
  have hH1 : HasherHolds (bytesOf st.data.dmem (r.off 4184) 344)
      (r.pp ++ leafAddr r ++ ends.flatten) := by
    rw [hmem]; exact hH
  refine call_then hpc hc.2.2.2.1 (r.finalize_pre hpre hB1.1 h0' h1' (by decide) (by decide)
    (by decide) ⟨_, hH1⟩) fun st' hpc' hpost ↦ ?_
  obtain ⟨hf, hout, hS⟩ := r.finalize_out h0' h1' hpost
  refine .done _ ⟨by rw [hpc', b53_next], hB1.of_call hpre hS (by decide) (by decide)
    le_rfl hout, RegIs.of_saved hS rfl (regIs_reg hm rfl h24), ?_⟩
  rw [finalize_eq hH1] at hf
  exact hf

end

end NativeRustcArm.XmssVerifyProof.Leaf
