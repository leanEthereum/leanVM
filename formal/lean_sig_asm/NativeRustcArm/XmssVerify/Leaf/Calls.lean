module

public import NativeRustcArm.XmssVerify.Leaf.Glue

/-!
# The leaf's calls

From the chain ends at `3328` (`b41`): copied to `1960` (`memcpy`, `stage41`); the leaf's address
of type 1 written at `3328` and the leaf's hasher (`4656`) zeroed (`memset`, `stage42`); the
hasher updated with `P` (`stage43`), the address (`stage44`) and the ends (`stage45`); finalized
into `4624` (`stage46`): there the hash of `P | A | ends`.
-/

namespace NativeRustcArm.XmssVerifyProof.Leaf

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm
  LeanVM.Protocol.KeccakHash
open NativeRustcArm.Xmss.XmssVerify

public section

/-- The leaf's address. -/
@[expose] def leafAddr (r : Run) : List UInt8 := adrs 1 r.e 0 0

theorem length_leafAddr (r : Run) : (leafAddr r).length = 22 := length_adrs _ _ _ _

variable [Host] (r : Run)

/-! ## The states -/

/-- At `b42`: the ends copied to `1960`. -/
@[expose] def At42 (ends : List (List UInt8)) (m : MachineData) : Prop :=
  Base r m ∧ BytesAt m.dmem (r.off 1960) ends.flatten ∧ ends.flatten.length = 1296

/-- At `b43`: X19 `1`, the address at `3328`, the leaf's hasher new. -/
@[expose] def At43 (ends : List (List UInt8)) (m : MachineData) : Prop :=
  Base r m ∧ Run.RegIs m .X19 1 ∧ BytesAt m.dmem (r.off 1960) ends.flatten ∧
    ends.flatten.length = 1296 ∧ BytesAt m.dmem (r.off 3328) (leafAddr r) ∧
    BytesAt m.dmem (r.off 4656) Keccak.new

/-- At `b44`: X26 the key, the hasher has absorbed `P`. -/
@[expose] def At44 (ends : List (List UInt8)) (m : MachineData) : Prop :=
  Base r m ∧ Run.RegIs m .X19 1 ∧ Run.RegIs m .X26 (r.off 24) ∧
    BytesAt m.dmem (r.off 1960) ends.flatten ∧ ends.flatten.length = 1296 ∧
    BytesAt m.dmem (r.off 3328) (leafAddr r) ∧ HasherHolds (bytesOf m.dmem (r.off 4656) 344) r.pp

/-- At `b45`: the hasher has absorbed `P | A`. -/
@[expose] def At45 (ends : List (List UInt8)) (m : MachineData) : Prop :=
  Base r m ∧ Run.RegIs m .X19 1 ∧ Run.RegIs m .X26 (r.off 24) ∧
    BytesAt m.dmem (r.off 1960) ends.flatten ∧ ends.flatten.length = 1296 ∧
    HasherHolds (bytesOf m.dmem (r.off 4656) 344) (r.pp ++ leafAddr r)

/-- At `b46`: the hasher has absorbed `P | A | ends`. -/
@[expose] def At46 (ends : List (List UInt8)) (m : MachineData) : Prop :=
  Base r m ∧ Run.RegIs m .X19 1 ∧ Run.RegIs m .X26 (r.off 24) ∧
    HasherHolds (bytesOf m.dmem (r.off 4656) 344) (r.pp ++ leafAddr r ++ ends.flatten)

/-- At `b47`: the hash at `4624`. -/
@[expose] def At47 (ends : List (List UInt8)) (m : MachineData) : Prop :=
  Base r m ∧ Run.RegIs m .X19 1 ∧ Run.RegIs m .X26 (r.off 24) ∧
    BytesAt m.dmem (r.off 4624) (hashBytes (r.pp ++ leafAddr r ++ ends.flatten))

variable {r}

/-- The fresh symbolic state of a state of the leaf. -/
theorem match_leaf (hpre : r.Pre) {m : MachineData} (hB : Base r m) :
    Match (r.env m) leafS m :=
  r.match_frame hpre hB.1 (known := leafKnown) (labels := []) (bounds := []) (aliases := [])
    ⟨known_ptr hB.2.2.2.2.1, known_ptr hB.2.2.2.2.2, known_ptr hB.1.2.1, trivial⟩ trivial trivial
    trivial

/-! ## The stages -/

/-- **`b41`**: the ends copied to `1960` (`memcpy`). -/
theorem stage41 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : r.AtLeaf ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b42Offset ∧ At42 r ends st.data)
      ⟨m, r.pc b41Offset⟩ := by
  obtain ⟨hF, hIn, hE, hlen, h23, h28, h0, h20⟩ := h
  have hB : Base r m := ⟨hF, hIn, h0, h20, h23, h28⟩
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  refine blk r hp b41_in_code (List.cons_ne_nil _ _) run_b41 hwf (match_leaf hpre hB)
    fun st hm hpc ↦ ?_
  have hmem : st.data.dmem = m.dmem := hm.dmem_eq hwf rfl
  have hB1 := Base.of_match hpre hB hm hwf rfl rfl rfl rfl (by decide) (by decide)
  have h0' : Run.RegIs st.data .X0 (r.off 1960) := regIs_ptr hm rfl
  have h1' : Run.RegIs st.data .X1 (r.off 3328) := regIs_ptr hm rfl
  have h2' : st.data.regs.X2.toNat = 1296 := x2_eq hm rfl (by decide)
  refine call_then hpc hc.1 (r.memcpy_pre hpre hB1.1 h0' h1' h2' (by decide) (by decide)
    (by decide)) fun st' hpc' hpost ↦ ?_
  obtain ⟨hcp, hout, hS⟩ := r.memcpy_out h0' h1' h2' hpost
  refine .done _ ⟨by rw [hpc', b41_next], hB1.of_call hpre hS (by decide) (by decide)
    (by decide) hout, ?_, hlen⟩
  have := bytesOf_of_bytesAt (d := st.data.dmem) (by rw [hmem]; exact hE)
  rw [hlen] at this
  rwa [this] at hcp

/-- **`b42`**: the leaf's address at `3328`, the leaf's hasher zeroed (`memset`). -/
theorem stage42 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : At42 r ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b43Offset ∧ At43 r ends st.data)
      ⟨m, r.pc b42Offset⟩ := by
  obtain ⟨hB, hE, hlen⟩ := h
  have hwf := r.frame_wf hpre hB.1 (fun _ ↦ 0)
  refine blk r hp b42_in_code (List.cons_ne_nil _ _) run_b42 hwf (match_leaf hpre hB)
    fun st hm hpc ↦ ?_
  have hB1 := Base.of_match hpre hB hm hwf rfl rfl rfl rfl (by decide) (by decide)
  have h19 : Run.RegIs st.data .X19 1 := regIs_lit hm rfl
  have hE1 : BytesAt st.data.dmem (r.off 1960) ends.flatten :=
    r.bytesAt_kept hpre hm hwf (by omega) hE (by rw [hlen]; decide)
  have hA : BytesAt st.data.dmem (r.off 3328) (leafAddr r) := by
    rw [leafAddr, adrs_leaf]
    refine BytesAt.cat (frame_write_zero hm (o := 3328) (n := 9) (by decide) (by decide))
      (BytesAt.cat ?_ (BytesAt.cat (frame_write_load hm (o := 3338) (o' := 20) (by decide)
        (by decide) (length_be32 _) (by decide) hB.2.2.2.1)
        (frame_write_zero hm (o := 3342) (n := 8) (by decide) (by decide))
        (by rw [length_be32])) rfl) (by rw [List.length_replicate])
    have := frame_write_lit hm (o := 3337) (n := 1) (c := 1) (by decide) (by decide)
    rwa [show (List.range 1).map (byteOf (BitVec.ofNat 64 1)) = [1] by decide] at this
  have h0' : Run.RegIs st.data .X0 (r.off 4656) := regIs_ptr hm rfl
  have h2' : st.data.regs.X2.toNat = 344 := x2_eq hm rfl (by decide)
  refine call_then hpc hc.2.1 (r.memset_pre hpre hB1.1 h0' h2' (by decide)) fun st' hpc' hpost ↦ ?_
  obtain ⟨hz, hout, hS⟩ := r.memset_out h0' h2' hpost
  refine .done _ ⟨by rw [hpc', b42_next], hB1.of_call hpre hS (by decide) (by decide)
    (by decide) hout, RegIs.of_saved hS rfl h19, ?_, hlen, ?_, ?_⟩
  · exact r.bytesAt_of_call hpre hB1.1 (by decide) (by decide) hout (by omega) (by omega) hE1
  · exact r.bytesAt_of_call hpre hB1.1 (by decide) (by decide) hout
      (by rw [length_leafAddr]; omega) (by rw [length_leafAddr]; omega) hA
  · rw [x1_zero hm rfl] at hz
    exact hz

/-- **`b43`**: the hasher updated with `P`. -/
theorem stage43 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : At43 r ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b44Offset ∧ At44 r ends st.data)
      ⟨m, r.pc b43Offset⟩ := by
  obtain ⟨hB, h19, hE, hlen, hA, hH⟩ := h
  have hwf := r.frame_wf hpre hB.1 (fun _ ↦ 0)
  refine blk r hp b43_in_code (List.cons_ne_nil _ _) run_b43 hwf (match_leaf hpre hB)
    fun st hm hpc ↦ ?_
  have hmem : st.data.dmem = m.dmem := hm.dmem_eq hwf rfl
  have hB1 := Base.of_match hpre hB hm hwf rfl rfl rfl rfl (by decide) (by decide)
  have h26 : Run.RegIs st.data .X26 (r.off 24) := regIs_ptr hm rfl
  have h0' : Run.RegIs st.data .X0 (r.off 4656) := regIs_ptr hm rfl
  have h1' : Run.RegIs st.data .X1 (r.off 42) := regIs_ptr hm rfl
  have h2' : st.data.regs.X2.toNat = 18 := x2_eq hm rfl (by decide)
  have hH1 : HasherHolds (bytesOf st.data.dmem (r.off 4656) 344) [] := by
    have := bytesOf_of_bytesAt hH
    rw [show Keccak.new.length = 344 from List.length_replicate] at this
    rw [hmem, this]
    exact holds_new
  refine call_then hpc hc.2.2.1 (r.update_pre hpre hB1.1 h0' h1' h2' (by decide) (by decide)
    (by decide) ⟨_, hH1⟩) fun st' hpc' hpost ↦ ?_
  obtain ⟨hh, hout, hS⟩ := r.update_out h0' h1' h2' hpost
  refine .done _ ⟨by rw [hpc', b43_next], hB1.of_call hpre hS (by decide) (by decide)
    (by decide) hout, RegIs.of_saved hS rfl (regIs_reg hm rfl h19), RegIs.of_saved hS rfl h26,
    ?_, hlen, ?_, ?_⟩
  · exact r.bytesAt_of_call hpre hB1.1 (by decide) (by decide) hout (by omega) (by omega)
      (by rw [hmem]; exact hE)
  · exact r.bytesAt_of_call hpre hB1.1 (by decide) (by decide) hout
      (by rw [length_leafAddr]; omega) (by rw [length_leafAddr]; omega) (by rw [hmem]; exact hA)
  · have := hh _ hH1
    rwa [List.nil_append, pp_bytes hB1.2.1] at this

/-- **`b44`**: the hasher updated with the address. -/
theorem stage44 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : At44 r ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b45Offset ∧ At45 r ends st.data)
      ⟨m, r.pc b44Offset⟩ := by
  obtain ⟨hB, h19, h26, hE, hlen, hA, hH⟩ := h
  have hwf := r.frame_wf hpre hB.1 (fun _ ↦ 0)
  refine blk r hp b44_in_code (List.cons_ne_nil _ _) run_b44 hwf (match_leaf hpre hB)
    fun st hm hpc ↦ ?_
  have hmem : st.data.dmem = m.dmem := hm.dmem_eq hwf rfl
  have hB1 := Base.of_match hpre hB hm hwf rfl rfl rfl rfl (by decide) (by decide)
  have h0' : Run.RegIs st.data .X0 (r.off 4656) := regIs_ptr hm rfl
  have h1' : Run.RegIs st.data .X1 (r.off 3328) := regIs_ptr hm rfl
  have h2' : st.data.regs.X2.toNat = 22 := x2_eq hm rfl (by decide)
  have hH1 : HasherHolds (bytesOf st.data.dmem (r.off 4656) 344) r.pp := by
    rw [hmem]; exact hH
  refine call_then hpc hc.2.2.1 (r.update_pre hpre hB1.1 h0' h1' h2' (by decide) (by decide)
    (by decide) ⟨_, hH1⟩) fun st' hpc' hpost ↦ ?_
  obtain ⟨hh, hout, hS⟩ := r.update_out h0' h1' h2' hpost
  refine .done _ ⟨by rw [hpc', b44_next], hB1.of_call hpre hS (by decide) (by decide)
    (by decide) hout, RegIs.of_saved hS rfl (regIs_reg hm rfl h19),
    RegIs.of_saved hS rfl (regIs_reg hm rfl h26), ?_, hlen, ?_⟩
  · exact r.bytesAt_of_call hpre hB1.1 (by decide) (by decide) hout (by omega) (by omega)
      (by rw [hmem]; exact hE)
  · have hb := bytesOf_of_bytesAt hA
    rw [length_leafAddr] at hb
    have := hh _ hH1
    rwa [hmem, hb] at this

/-- **`b45`**: the hasher updated with the ends. -/
theorem stage45 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : At45 r ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b46Offset ∧ At46 r ends st.data)
      ⟨m, r.pc b45Offset⟩ := by
  obtain ⟨hB, h19, h26, hE, hlen, hH⟩ := h
  have hwf := r.frame_wf hpre hB.1 (fun _ ↦ 0)
  refine blk r hp b45_in_code (List.cons_ne_nil _ _) run_b45 hwf (match_leaf hpre hB)
    fun st hm hpc ↦ ?_
  have hmem : st.data.dmem = m.dmem := hm.dmem_eq hwf rfl
  have hB1 := Base.of_match hpre hB hm hwf rfl rfl rfl rfl (by decide) (by decide)
  have h0' : Run.RegIs st.data .X0 (r.off 4656) := regIs_ptr hm rfl
  have h1' : Run.RegIs st.data .X1 (r.off 1960) := regIs_ptr hm rfl
  have h2' : st.data.regs.X2.toNat = 1296 := x2_eq hm rfl (by decide)
  have hH1 : HasherHolds (bytesOf st.data.dmem (r.off 4656) 344) (r.pp ++ leafAddr r) := by
    rw [hmem]; exact hH
  refine call_then hpc hc.2.2.1 (r.update_pre hpre hB1.1 h0' h1' h2' (by decide) (by decide)
    (by decide) ⟨_, hH1⟩) fun st' hpc' hpost ↦ ?_
  obtain ⟨hh, hout, hS⟩ := r.update_out h0' h1' h2' hpost
  refine .done _ ⟨by rw [hpc', b45_next], hB1.of_call hpre hS (by decide) (by decide)
    (by decide) hout, RegIs.of_saved hS rfl (regIs_reg hm rfl h19),
    RegIs.of_saved hS rfl (regIs_reg hm rfl h26), ?_⟩
  have hb := bytesOf_of_bytesAt hE
  rw [hlen] at hb
  have := hh _ hH1
  rwa [hmem, hb] at this

/-- **`b46`**: the hasher finalized into `4624`. -/
theorem stage46 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : At46 r ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b47Offset ∧ At47 r ends st.data)
      ⟨m, r.pc b46Offset⟩ := by
  obtain ⟨hB, h19, h26, hH⟩ := h
  have hwf := r.frame_wf hpre hB.1 (fun _ ↦ 0)
  refine blk r hp b46_in_code (List.cons_ne_nil _ _) run_b46 hwf (match_leaf hpre hB)
    fun st hm hpc ↦ ?_
  have hmem : st.data.dmem = m.dmem := hm.dmem_eq hwf rfl
  have hB1 := Base.of_match hpre hB hm hwf rfl rfl rfl rfl (by decide) (by decide)
  have h0' : Run.RegIs st.data .X0 (r.off 4624) := regIs_ptr hm rfl
  have h1' : Run.RegIs st.data .X1 (r.off 4656) := regIs_ptr hm rfl
  have hH1 : HasherHolds (bytesOf st.data.dmem (r.off 4656) 344)
      (r.pp ++ leafAddr r ++ ends.flatten) := by
    rw [hmem]; exact hH
  refine call_then hpc hc.2.2.2.1 (r.finalize_pre hpre hB1.1 h0' h1' (by decide) (by decide)
    (by decide) ⟨_, hH1⟩) fun st' hpc' hpost ↦ ?_
  obtain ⟨hf, hout, hS⟩ := r.finalize_out h0' h1' hpost
  refine .done _ ⟨by rw [hpc', b46_next], hB1.of_call hpre hS (by decide) (by decide)
    (by decide) hout, RegIs.of_saved hS rfl (regIs_reg hm rfl h19),
    RegIs.of_saved hS rfl (regIs_reg hm rfl h26), ?_⟩
  rw [finalize_eq hH1] at hf
  exact hf

end

end NativeRustcArm.XmssVerifyProof.Leaf
