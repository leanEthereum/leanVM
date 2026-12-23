module

public import NativeRustcArm.XmssVerify.Leaf.Glue

/-!
# The leaf's calls

From the chain ends at `4456` (`b39`): copied to `2856` (`memcpy`, `stage39`); the leaf's address
of type 1 written at `6168` and the leaf's hasher (`4456`) zeroed (`memset`, `stage40`); the
hasher updated with `P` (`stage41`), the address (`stage42`) and the ends (`stage43`); finalized
into `6056` (`stage44`): there the hash of `P | A | ends`. Along the way the blocks set the fold's
X19 (`base + 2856`), X28 (the key `base + 472`) and X21 (`base + 6168`).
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

/-- At `b40`: X19 `base + 2856`, the ends copied to `2856`. -/
@[expose] def At40 (ends : List (List UInt8)) (m : MachineData) : Prop :=
  Base r m ∧ Run.RegIs m .X19 (r.off 2856) ∧
    BytesAt m.dmem (r.off 2856) ends.flatten ∧ ends.flatten.length = 1600

/-- At `b41`: the address at `6168`, the leaf's hasher new. -/
@[expose] def At41 (ends : List (List UInt8)) (m : MachineData) : Prop :=
  Base r m ∧ Run.RegIs m .X19 (r.off 2856) ∧
    BytesAt m.dmem (r.off 2856) ends.flatten ∧ ends.flatten.length = 1600 ∧
    BytesAt m.dmem (r.off 6168) (leafAddr r) ∧ BytesAt m.dmem (r.off 4456) Keccak.new

/-- At `b42`: X28 the key `base + 472`, the hasher has absorbed `P`. -/
@[expose] def At42 (ends : List (List UInt8)) (m : MachineData) : Prop :=
  Base r m ∧ Run.RegIs m .X19 (r.off 2856) ∧ Run.RegIs m .X28 (r.off 472) ∧
    BytesAt m.dmem (r.off 2856) ends.flatten ∧ ends.flatten.length = 1600 ∧
    BytesAt m.dmem (r.off 6168) (leafAddr r) ∧ HasherHolds (bytesOf m.dmem (r.off 4456) 344) r.pp

/-- At `b43`: X21 `base + 6168`, the hasher has absorbed `P | A`. -/
@[expose] def At43 (ends : List (List UInt8)) (m : MachineData) : Prop :=
  Base r m ∧ Run.RegIs m .X19 (r.off 2856) ∧ Run.RegIs m .X28 (r.off 472) ∧
    Run.RegIs m .X21 (r.off 6168) ∧ BytesAt m.dmem (r.off 2856) ends.flatten ∧
    ends.flatten.length = 1600 ∧
    HasherHolds (bytesOf m.dmem (r.off 4456) 344) (r.pp ++ leafAddr r)

/-- At `b44`: the hasher has absorbed `P | A | ends`. -/
@[expose] def At44 (ends : List (List UInt8)) (m : MachineData) : Prop :=
  Base r m ∧ Run.RegIs m .X19 (r.off 2856) ∧ Run.RegIs m .X28 (r.off 472) ∧
    Run.RegIs m .X21 (r.off 6168) ∧
    HasherHolds (bytesOf m.dmem (r.off 4456) 344) (r.pp ++ leafAddr r ++ ends.flatten)

/-- At `b45`: the hash at `6056`. -/
@[expose] def At45 (ends : List (List UInt8)) (m : MachineData) : Prop :=
  Base r m ∧ Run.RegIs m .X19 (r.off 2856) ∧ Run.RegIs m .X28 (r.off 472) ∧
    Run.RegIs m .X21 (r.off 6168) ∧
    BytesAt m.dmem (r.off 6056) (hashBytes (r.pp ++ leafAddr r ++ ends.flatten))

variable {r}

/-- The fresh symbolic state of a state of the leaf. -/
theorem match_leaf (hpre : r.Pre) {m : MachineData} (hB : Base r m) :
    Match (r.env m) leafS m :=
  r.match_frame hpre hB.1 (known := leafKnown) (labels := []) (bounds := []) (aliases := [])
    ⟨known_ptr hB.2.2.2.2.1, known_ptr hB.2.2.2.2.2, known_ptr hB.1.2.1, trivial⟩ trivial trivial
    trivial

/-- The fresh symbolic state of a state of the leaf that holds the key in X28. -/
theorem match_leaf28 (hpre : r.Pre) {m : MachineData} (hB : Base r m)
    (h28 : Run.RegIs m .X28 (r.off 472)) : Match (r.env m) leafS28 m :=
  r.match_frame hpre hB.1 (known := leafKnown28) (labels := []) (bounds := []) (aliases := [])
    ⟨known_ptr h28, known_ptr hB.2.2.2.2.1, known_ptr hB.2.2.2.2.2, known_ptr hB.1.2.1, trivial⟩
    trivial trivial trivial

/-! ## The stages -/

/-- **`b39`**: the ends copied to `2856` (`memcpy`). -/
theorem stage39 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : r.AtLeaf ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b40Offset ∧ At40 r ends st.data)
      ⟨m, r.pc b39Offset⟩ := by
  obtain ⟨hF, hIn, hE, hlen, h23, h26, h8, h468⟩ := h
  have hB : Base r m := ⟨hF, hIn, h8, h468, h23, h26⟩
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  refine blk r hp b39_in_code (List.cons_ne_nil _ _) run_b39 hwf (match_leaf hpre hB)
    fun st hm hpc ↦ ?_
  have hmem : st.data.dmem = m.dmem := hm.dmem_eq hwf rfl
  have hB1 := Base.of_match hpre hB hm hwf rfl rfl rfl rfl (by native_decide) (by native_decide)
  have h19 : Run.RegIs st.data .X19 (r.off 2856) := regIs_ptr hm rfl
  have h0' : Run.RegIs st.data .X0 (r.off 2856) := regIs_ptr hm rfl
  have h1' : Run.RegIs st.data .X1 (r.off 4456) := regIs_ptr hm rfl
  have h2' : st.data.regs.X2.toNat = 1600 := x2_eq hm rfl (by native_decide)
  refine call_then hpc hc.memcpy (r.memcpy_pre hpre hB1.1 h0' h1' h2' (by native_decide) (by native_decide)
    (by native_decide)) fun st' hpc' hpost ↦ ?_
  obtain ⟨hcp, hout, hS⟩ := r.memcpy_out h0' h1' h2' hpost
  refine .done _ ⟨by rw [hpc', b39_next], hB1.of_call hpre hS (by native_decide) (by native_decide)
    (by native_decide) hout, RegIs.of_saved hS rfl h19, ?_, hlen⟩
  have := bytesOf_of_bytesAt (d := st.data.dmem) (by rw [hmem]; exact hE)
  rw [hlen] at this
  rwa [this] at hcp

/-- **`b40`**: the leaf's address at `6168`, the leaf's hasher zeroed (`memset`). -/
theorem stage40 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : At40 r ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b41Offset ∧ At41 r ends st.data)
      ⟨m, r.pc b40Offset⟩ := by
  obtain ⟨hB, h19, hE, hlen⟩ := h
  have hwf := r.frame_wf hpre hB.1 (fun _ ↦ 0)
  refine blk r hp b40_in_code (List.cons_ne_nil _ _) run_b40 hwf (match_leaf hpre hB)
    fun st hm hpc ↦ ?_
  have hB1 := Base.of_match hpre hB hm hwf rfl rfl rfl rfl (by native_decide) (by native_decide)
  have h19' : Run.RegIs st.data .X19 (r.off 2856) := regIs_reg hm rfl h19
  have hE1 : BytesAt st.data.dmem (r.off 2856) ends.flatten :=
    r.bytesAt_kept hpre hm hwf (by omega) hE (by rw [hlen]; native_decide)
  have hA : BytesAt st.data.dmem (r.off 6168) (leafAddr r) := by
    rw [leafAddr, adrs_leaf]
    refine BytesAt.cat (frame_write_zero hm (o := 6168) (n := 9) (by native_decide) (by native_decide))
      (BytesAt.cat ?_ (BytesAt.cat (frame_write_load hm (o := 6178) (o' := 468) (by native_decide)
        (by native_decide) (length_be32 _) (by native_decide) hB.2.2.2.1)
        (frame_write_zero hm (o := 6182) (n := 8) (by native_decide) (by native_decide))
        (by rw [length_be32])) rfl) (by rw [List.length_replicate])
    have := frame_write_lit hm (o := 6177) (n := 1) (c := 1) (by native_decide) (by native_decide)
    rwa [show (List.range 1).map (byteOf (BitVec.ofNat 64 1)) = [1] by native_decide] at this
  have h0' : Run.RegIs st.data .X0 (r.off 4456) := regIs_ptr hm rfl
  have h2' : st.data.regs.X2.toNat = 344 := x2_eq hm rfl (by native_decide)
  refine call_then hpc hc.memset (r.memset_pre hpre hB1.1 h0' h2' (by native_decide)) fun st' hpc' hpost ↦ ?_
  obtain ⟨hz, hout, hS⟩ := r.memset_out h0' h2' hpost
  refine .done _ ⟨by rw [hpc', b40_next], hB1.of_call hpre hS (by native_decide) (by native_decide)
    (by native_decide) hout, RegIs.of_saved hS rfl h19', ?_, hlen, ?_, ?_⟩
  · exact r.bytesAt_of_call hpre hB1.1 (by native_decide) (by native_decide) hout (by omega) (by omega) hE1
  · exact r.bytesAt_of_call hpre hB1.1 (by native_decide) (by native_decide) hout
      (by rw [length_leafAddr]; omega) (by rw [length_leafAddr]; omega) hA
  · rw [x1_zero hm rfl] at hz
    exact hz

/-- **`b41`**: the hasher updated with `P`. -/
theorem stage41 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : At41 r ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b42Offset ∧ At42 r ends st.data)
      ⟨m, r.pc b41Offset⟩ := by
  obtain ⟨hB, h19, hE, hlen, hA, hH⟩ := h
  have hwf := r.frame_wf hpre hB.1 (fun _ ↦ 0)
  refine blk r hp b41_in_code (List.cons_ne_nil _ _) run_b41 hwf (match_leaf hpre hB)
    fun st hm hpc ↦ ?_
  have hmem : st.data.dmem = m.dmem := hm.dmem_eq hwf rfl
  have hB1 := Base.of_match hpre hB hm hwf rfl rfl rfl rfl (by native_decide) (by native_decide)
  have h28' : Run.RegIs st.data .X28 (r.off 472) := regIs_ptr hm rfl
  have h0' : Run.RegIs st.data .X0 (r.off 4456) := regIs_ptr hm rfl
  have h1' : Run.RegIs st.data .X1 (r.off 492) := regIs_ptr hm rfl
  have h2' : st.data.regs.X2.toNat = 20 := x2_eq hm rfl (by native_decide)
  have hH1 : HasherHolds (bytesOf st.data.dmem (r.off 4456) 344) [] := by
    have := bytesOf_of_bytesAt hH
    rw [show Keccak.new.length = 344 from List.length_replicate] at this
    rw [hmem, this]
    exact holds_new
  refine call_then hpc hc.update (r.update_pre hpre hB1.1 h0' h1' h2' (by native_decide) (by native_decide)
    (by native_decide) ⟨_, hH1⟩) fun st' hpc' hpost ↦ ?_
  obtain ⟨hh, hout, hS⟩ := r.update_out h0' h1' h2' hpost
  refine .done _ ⟨by rw [hpc', b41_next], hB1.of_call hpre hS (by native_decide) (by native_decide)
    (by native_decide) hout, RegIs.of_saved hS rfl (regIs_reg hm rfl h19),
    RegIs.of_saved hS rfl h28', ?_, hlen, ?_, ?_⟩
  · exact r.bytesAt_of_call hpre hB1.1 (by native_decide) (by native_decide) hout (by omega) (by omega)
      (by rw [hmem]; exact hE)
  · exact r.bytesAt_of_call hpre hB1.1 (by native_decide) (by native_decide) hout
      (by rw [length_leafAddr]; omega) (by rw [length_leafAddr]; omega) (by rw [hmem]; exact hA)
  · have := hh _ hH1
    rwa [List.nil_append, pp_bytes hB1.2.1] at this

/-- **`b42`**: the hasher updated with the address. -/
theorem stage42 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : At42 r ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b43Offset ∧ At43 r ends st.data)
      ⟨m, r.pc b42Offset⟩ := by
  obtain ⟨hB, h19, h28, hE, hlen, hA, hH⟩ := h
  have hwf := r.frame_wf hpre hB.1 (fun _ ↦ 0)
  refine blk r hp b42_in_code (List.cons_ne_nil _ _) run_b42 hwf (match_leaf28 hpre hB h28)
    fun st hm hpc ↦ ?_
  have hmem : st.data.dmem = m.dmem := hm.dmem_eq hwf rfl
  have hB1 := Base.of_match hpre hB hm hwf rfl rfl rfl rfl (by native_decide) (by native_decide)
  have h21' : Run.RegIs st.data .X21 (r.off 6168) := regIs_ptr hm rfl
  have h0' : Run.RegIs st.data .X0 (r.off 4456) := regIs_ptr hm rfl
  have h1' : Run.RegIs st.data .X1 (r.off 6168) := regIs_ptr hm rfl
  have h2' : st.data.regs.X2.toNat = 22 := x2_eq hm rfl (by native_decide)
  have hH1 : HasherHolds (bytesOf st.data.dmem (r.off 4456) 344) r.pp := by
    rw [hmem]; exact hH
  refine call_then hpc hc.update (r.update_pre hpre hB1.1 h0' h1' h2' (by native_decide) (by native_decide)
    (by native_decide) ⟨_, hH1⟩) fun st' hpc' hpost ↦ ?_
  obtain ⟨hh, hout, hS⟩ := r.update_out h0' h1' h2' hpost
  refine .done _ ⟨by rw [hpc', b42_next], hB1.of_call hpre hS (by native_decide) (by native_decide)
    (by native_decide) hout, RegIs.of_saved hS rfl (regIs_reg hm rfl h19),
    RegIs.of_saved hS rfl (regIs_ptr hm rfl), RegIs.of_saved hS rfl h21', ?_, hlen, ?_⟩
  · exact r.bytesAt_of_call hpre hB1.1 (by native_decide) (by native_decide) hout (by omega) (by omega)
      (by rw [hmem]; exact hE)
  · have hb := bytesOf_of_bytesAt hA
    rw [length_leafAddr] at hb
    have := hh _ hH1
    rwa [hmem, hb] at this

/-- **`b43`**: the hasher updated with the ends. -/
theorem stage43 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : At43 r ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b44Offset ∧ At44 r ends st.data)
      ⟨m, r.pc b43Offset⟩ := by
  obtain ⟨hB, h19, h28, h21, hE, hlen, hH⟩ := h
  have hwf := r.frame_wf hpre hB.1 (fun _ ↦ 0)
  refine blk r hp b43_in_code (List.cons_ne_nil _ _) run_b43 hwf (match_leaf28 hpre hB h28)
    fun st hm hpc ↦ ?_
  have hmem : st.data.dmem = m.dmem := hm.dmem_eq hwf rfl
  have hB1 := Base.of_match hpre hB hm hwf rfl rfl rfl rfl (by native_decide) (by native_decide)
  have h0' : Run.RegIs st.data .X0 (r.off 4456) := regIs_ptr hm rfl
  have h1' : Run.RegIs st.data .X1 (r.off 2856) := regIs_ptr hm rfl
  have h2' : st.data.regs.X2.toNat = 1600 := x2_eq hm rfl (by native_decide)
  have hH1 : HasherHolds (bytesOf st.data.dmem (r.off 4456) 344) (r.pp ++ leafAddr r) := by
    rw [hmem]; exact hH
  refine call_then hpc hc.update (r.update_pre hpre hB1.1 h0' h1' h2' (by native_decide) (by native_decide)
    (by native_decide) ⟨_, hH1⟩) fun st' hpc' hpost ↦ ?_
  obtain ⟨hh, hout, hS⟩ := r.update_out h0' h1' h2' hpost
  refine .done _ ⟨by rw [hpc', b43_next], hB1.of_call hpre hS (by native_decide) (by native_decide)
    (by native_decide) hout, RegIs.of_saved hS rfl (regIs_reg hm rfl h19),
    RegIs.of_saved hS rfl (regIs_ptr hm rfl), RegIs.of_saved hS rfl (regIs_reg hm rfl h21), ?_⟩
  have hb := bytesOf_of_bytesAt hE
  rw [hlen] at hb
  have := hh _ hH1
  rwa [hmem, hb] at this

/-- **`b44`**: the hasher finalized into `6056`. -/
theorem stage44 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : At44 r ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b45Offset ∧ At45 r ends st.data)
      ⟨m, r.pc b44Offset⟩ := by
  obtain ⟨hB, h19, h28, h21, hH⟩ := h
  have hwf := r.frame_wf hpre hB.1 (fun _ ↦ 0)
  refine blk r hp b44_in_code (List.cons_ne_nil _ _) run_b44 hwf (match_leaf28 hpre hB h28)
    fun st hm hpc ↦ ?_
  have hmem : st.data.dmem = m.dmem := hm.dmem_eq hwf rfl
  have hB1 := Base.of_match hpre hB hm hwf rfl rfl rfl rfl (by native_decide) (by native_decide)
  have h0' : Run.RegIs st.data .X0 (r.off 6056) := regIs_ptr hm rfl
  have h1' : Run.RegIs st.data .X1 (r.off 4456) := regIs_ptr hm rfl
  have hH1 : HasherHolds (bytesOf st.data.dmem (r.off 4456) 344)
      (r.pp ++ leafAddr r ++ ends.flatten) := by
    rw [hmem]; exact hH
  refine call_then hpc hc.finalize (r.finalize_pre hpre hB1.1 h0' h1' (by native_decide) (by native_decide)
    (by native_decide) ⟨_, hH1⟩) fun st' hpc' hpost ↦ ?_
  obtain ⟨hf, hout, hS⟩ := r.finalize_out h0' h1' hpost
  refine .done _ ⟨by rw [hpc', b44_next], hB1.of_call hpre hS (by native_decide) (by native_decide)
    (by native_decide) hout, RegIs.of_saved hS rfl (regIs_reg hm rfl h19),
    RegIs.of_saved hS rfl (regIs_ptr hm rfl), RegIs.of_saved hS rfl (regIs_reg hm rfl h21), ?_⟩
  rw [finalize_eq hH1] at hf
  exact hf

end

end NativeRustcArm.XmssVerifyProof.Leaf
