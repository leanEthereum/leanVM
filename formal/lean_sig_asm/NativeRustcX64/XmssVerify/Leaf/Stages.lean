module

public import NativeRustcX64.XmssVerify.Leaf.Keep

/-!
# The leaf's stages (x86-64)

One theorem per block `b55` to `b61`, each with its call: the ends copied to `280`
(`stage55`), the leaf's address at `1776` and the leaf's hasher at `4368` zeroed (`stage56`),
updated with `P` (`stage57`), the address (`stage58`) and the ends (`stage59`), finalized to
`1744` (`stage60`); then the fold's first state (`stage61`). `Mid ends m`: the frame, the inputs,
the registers `Regs`, the ends at `280`.
-/

namespace NativeRustcX64.XmssVerifyProof.Leaf

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcX64.Sym
  NativeRustcX64.Xmss.XmssVerify LeanVM.Protocol.KeccakHash Native.Keccak

public section

/-- Between the leaf's calls: the frame, the inputs, the registers, the ends at `280`. -/
@[expose] def Mid (r : Run) (ends : List (List UInt8)) (m : MachineData) : Prop :=
  ends.flatten.length = 1024 ∧ r.Frame m ∧ r.Inputs m ∧ Regs r m ∧
    BytesAt m.dmem (r.off 280) ends.flatten

variable [Host] {r : Run}

/-- **`b55`**: `memcpy(280, 1776, 1024)`, the ends' copy. -/
theorem stage55 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : r.AtLeaf ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b56Offset ∧ Mid r ends st.data)
      ⟨m, r.pc b55Offset⟩ := by
  obtain ⟨hEl, hF, hI, hE, h13, hbp⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (b55Offset + b55.length)).toBitVec
  refine blk r hp b55_in_code (List.cons_ne_nil _ _) run_b55 hwf (fun _ _ ↦ rfl)
    (match_S0 hpre hF hbp _ _) fun st hm hpc ↦ ?_
  obtain ⟨hc', hI', hR'⟩ := keep_block hpre hF hI h13 hm hwf rfl (by decide) (by decide)
  have h0 : Run.RegIs st.data .rdi (r.off 280) := regIs_ptr (o := 280) hm rfl
  have h1 : Run.RegIs st.data .rsi (r.off 1776) := regIs_ptr (o := 1776) hm rfl
  have h2 : (reg st.data .rdx).toNat = 1024 := toNat_of_lit hm rfl (by decide)
  have hE' := r.bytesAt_kept hpre hm hwf (by omega) hE (by rw [hEl]; decide)
  refine call_then hpc hc.1 (r.memcpy_pre hpre hc' h0 h1 h2 (by decide) (by decide) (by decide))
    fun st' hpc' hsp hpost ↦ ?_
  obtain ⟨hcp, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  obtain ⟨hF2, hI2, hR2⟩ := keep_call hpre hc' hI' hR' hS hsp (by decide) (by decide)
    (by decide) hout
  have he := bytesOf_of_bytesAt hE'
  rw [hEl] at he
  rw [he] at hcp
  exact .done _ ⟨hpc'.trans (by rw [b55_next]), hEl, hF2, hI2, hR2, hcp⟩

/-- **`b56`**: the leaf's address at `1776`, `memset(4368, 0, 344)`, the leaf's hasher. -/
theorem stage56 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : Mid r ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b57Offset ∧ Mid r ends st.data ∧
      Run.RegIs st.data .rbx (r.off 4368) ∧
      BytesAt st.data.dmem (r.off 1776) (address (tweak 2 0 r.e)) ∧
      BytesAt st.data.dmem (r.off 4368) Keccak.new) ⟨m, r.pc b56Offset⟩ := by
  obtain ⟨hEl, hF, hI, hR, hE⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (b56Offset + b56.length)).toBitVec
  refine blk r hp b56_in_code (List.cons_ne_nil _ _) run_b56 hwf (fun _ _ ↦ rfl)
    (match_S1 hpre hF hR _ _) fun st hm hpc ↦ ?_
  obtain ⟨hc', hI', hR'⟩ := keep_block hpre hF hI hR.2.1 hm hwf rfl (by decide) (by decide)
  have h0 : Run.RegIs st.data .rdi (r.off 4368) := regIs_ptr (o := 4368) hm rfl
  have hbx : Run.RegIs st.data .rbx (r.off 4368) := regIs_ptr (o := 4368) hm rfl
  have h1 : Run.RegIs st.data .rsi (BitVec.ofNat 64 0) := regIs_lit hm rfl
  have h2 : (reg st.data .rdx).toNat = 344 := toNat_of_lit hm rfl (by decide)
  have hE' := r.bytesAt_kept hpre hm hwf (by omega) hE (by rw [hEl]; decide)
  have hA : BytesAt st.data.dmem (r.off 1776) (address (tweak 2 0 r.e)) := by
    have e1 := frame_write_val hm (o := 1776) (n := 4) (v := .un .trunc .W32 (.reg .r13))
      (by decide) (by decide)
    have e2 := frame_write_val hm (o := 1780) (n := 4) (v := .lit 33554432) (by decide)
      (by decide)
    have e3 := frame_write_val hm (o := 1784) (n := 8) (v := .lit 0) (by decide) (by decide)
    have v1 : (Sym.un .trunc .W32 (.reg .r13)).eval (r.env m (fun _ ↦ 0)
        (r.pc (b56Offset + b56.length)).toBitVec) = UnOp.apply .trunc .W32 r.eReg := by
      rw [← hR.2.1]
      rfl
    rw [v1, bytes_e] at e1
    rw [show (List.range 4).map (byteOf ((Sym.lit 33554432).eval (r.env m (fun _ ↦ 0)
      (r.pc (b56Offset + b56.length)).toBitVec))) = [0, 0, 0, 2] by simp only [Sym.eval]; decide]
      at e2
    rw [show (List.range 8).map (byteOf ((Sym.lit 0).eval (r.env m (fun _ ↦ 0)
      (r.pc (b56Offset + b56.length)).toBitVec))) = List.replicate 8 0 by
        simp only [Sym.eval]; decide] at e3
    rw [address_leaf]
    exact BytesAt.cat e1 (BytesAt.cat e2 e3 rfl) rfl
  refine call_then hpc hc.2.1 (r.memset_pre hpre hc' h0 h2 (by decide))
    fun st' hpc' hsp hpost ↦ ?_
  obtain ⟨hz, hout, hS⟩ := r.memset_out h0 h2 hpost
  obtain ⟨hF2, hI2, hR2⟩ := keep_call hpre hc' hI' hR' hS hsp (by decide) (by decide)
    (by decide) hout
  have k := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 4776)
    (hd : o + bs.length ≤ 4368 ∨ 4368 + 344 ≤ o) (hb : BytesAt st.data.dmem (r.off o) bs) ↦
    r.bytesAt_of_call hpre hc' (by decide) (by decide) hout ho hd hb
  rw [h1] at hz
  exact .done _ ⟨hpc'.trans (by rw [b56_next]),
    ⟨hEl, hF2, hI2, hR2, k (by omega) (by omega) hE'⟩, RegIs.of_saved hS rfl hbx,
    k (by rw [length_address]; decide) (by rw [length_address]; omega) hA, hz⟩

/-- **`b57`**: `update(4368, 96, 16)`, `P`. -/
theorem stage57 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : Mid r ends m) (hbx : Run.RegIs m .rbx (r.off 4368))
    (hA : BytesAt m.dmem (r.off 1776) (address (tweak 2 0 r.e)))
    (hH : BytesAt m.dmem (r.off 4368) Keccak.new) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b58Offset ∧ Mid r ends st.data ∧
      Run.RegIs st.data .rbx (r.off 4368) ∧
      BytesAt st.data.dmem (r.off 1776) (address (tweak 2 0 r.e)) ∧
      HasherHolds (bytesOf st.data.dmem (r.off 4368) 344) r.pp) ⟨m, r.pc b57Offset⟩ := by
  obtain ⟨hEl, hF, hI, hR, hE⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (b57Offset + b57.length)).toBitVec
  refine blk r hp b57_in_code (List.cons_ne_nil _ _) run_b57 hwf (fun _ _ ↦ rfl)
    (match_S hpre hF hR hbx _ _) fun st hm hpc ↦ ?_
  obtain ⟨hc', hI', hR'⟩ := keep_block hpre hF hI hR.2.1 hm hwf rfl (by decide) (by decide)
  have h0 : Run.RegIs st.data .rdi (r.off 4368) := regIs_ptr (o := 4368) hm rfl
  have hbx' : Run.RegIs st.data .rbx (r.off 4368) := regIs_ptr (o := 4368) hm rfl
  have h1 : Run.RegIs st.data .rsi (r.off 96) := regIs_ptr (o := 96) hm rfl
  have h2 : (reg st.data .rdx).toNat = 16 := toNat_of_lit hm rfl (by decide)
  have hl : Keccak.new.length = 344 := List.length_replicate
  have kb := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 4776)
    (hb : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn _ o bs.length = true) ↦
    r.bytesAt_kept hpre hm hwf ho hb hn
  have hE' := kb (by omega) hE (by rw [hEl]; decide)
  have hA' := kb (by rw [length_address]; decide) hA (by rw [length_address]; decide)
  have hH1 : HasherHolds (bytesOf st.data.dmem (r.off 4368) 344) [] := by
    have := bytesOf_of_bytesAt (kb (by rw [hl]; decide) hH (by rw [hl]; decide))
    rw [hl] at this
    rw [this]
    exact holds_new
  refine call_then hpc hc.2.2.1 (r.update_pre hpre hc' h0 h1 h2 (by decide) (by decide)
    (by decide) ⟨_, hH1⟩) fun st' hpc' hsp hpost ↦ ?_
  obtain ⟨hh, hout, hS⟩ := r.update_out h0 h1 h2 hpost
  obtain ⟨hF2, hI2, hR2⟩ := keep_call hpre hc' hI' hR' hS hsp (by decide) (by decide)
    (by decide) hout
  have k := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 4776)
    (hd : o + bs.length ≤ 4368 ∨ 4368 + 344 ≤ o) (hb : BytesAt st.data.dmem (r.off o) bs) ↦
    r.bytesAt_of_call hpre hc' (by decide) (by decide) hout ho hd hb
  have hP := hh [] hH1
  rw [List.nil_append, bytesOf_pp hI'] at hP
  exact .done _ ⟨hpc'.trans (by rw [b57_next]),
    ⟨hEl, hF2, hI2, hR2, k (by omega) (by omega) hE'⟩, RegIs.of_saved hS rfl hbx',
    k (by rw [length_address]; decide) (by rw [length_address]; omega) hA', hP⟩

/-- **`b58`**: `update(4368, 1776, 16)`, the leaf's address. -/
theorem stage58 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : Mid r ends m) (hbx : Run.RegIs m .rbx (r.off 4368))
    (hA : BytesAt m.dmem (r.off 1776) (address (tweak 2 0 r.e)))
    (hH : HasherHolds (bytesOf m.dmem (r.off 4368) 344) r.pp) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b59Offset ∧ Mid r ends st.data ∧
      Run.RegIs st.data .rbx (r.off 4368) ∧
      HasherHolds (bytesOf st.data.dmem (r.off 4368) 344) (r.pp ++ address (tweak 2 0 r.e)))
      ⟨m, r.pc b58Offset⟩ := by
  obtain ⟨hEl, hF, hI, hR, hE⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (b58Offset + b58.length)).toBitVec
  refine blk r hp b58_in_code (List.cons_ne_nil _ _) run_b58 hwf (fun _ _ ↦ rfl)
    (match_S hpre hF hR hbx _ _) fun st hm hpc ↦ ?_
  obtain ⟨hc', hI', hR'⟩ := keep_block hpre hF hI hR.2.1 hm hwf rfl (by decide) (by decide)
  have h0 : Run.RegIs st.data .rdi (r.off 4368) := regIs_ptr (o := 4368) hm rfl
  have hbx' : Run.RegIs st.data .rbx (r.off 4368) := regIs_ptr (o := 4368) hm rfl
  have h1 : Run.RegIs st.data .rsi (r.off 1776) := regIs_ptr (o := 1776) hm rfl
  have h2 : (reg st.data .rdx).toNat = 16 := toNat_of_lit hm rfl (by decide)
  have hE' := r.bytesAt_kept hpre hm hwf (by omega) hE (by rw [hEl]; decide)
  have hH1 : HasherHolds (bytesOf st.data.dmem (r.off 4368) 344) r.pp := by
    rw [bytesOf_kept hpre hF hm hwf (by decide) (by decide)]
    exact hH
  have hadr : bytesOf st.data.dmem (r.off 1776) 16 = address (tweak 2 0 r.e) := by
    rw [bytesOf_kept hpre hF hm hwf (by decide) (by decide)]
    have := bytesOf_of_bytesAt hA
    rwa [length_address] at this
  refine call_then hpc hc.2.2.1 (r.update_pre hpre hc' h0 h1 h2 (by decide) (by decide)
    (by decide) ⟨_, hH1⟩) fun st' hpc' hsp hpost ↦ ?_
  obtain ⟨hh, hout, hS⟩ := r.update_out h0 h1 h2 hpost
  obtain ⟨hF2, hI2, hR2⟩ := keep_call hpre hc' hI' hR' hS hsp (by decide) (by decide)
    (by decide) hout
  have hP := hh _ hH1
  rw [hadr] at hP
  exact .done _ ⟨hpc'.trans (by rw [b58_next]),
    ⟨hEl, hF2, hI2, hR2, r.bytesAt_of_call hpre hc' (by decide) (by decide) hout (by omega)
      (by omega) hE'⟩, RegIs.of_saved hS rfl hbx', hP⟩

/-- **`b59`**: `update(4368, 280, 1024)`, the ends. -/
theorem stage59 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : Mid r ends m) (hbx : Run.RegIs m .rbx (r.off 4368))
    (hH : HasherHolds (bytesOf m.dmem (r.off 4368) 344) (r.pp ++ address (tweak 2 0 r.e))) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b60Offset ∧ Mid r ends st.data ∧
      Run.RegIs st.data .rbx (r.off 4368) ∧
      HasherHolds (bytesOf st.data.dmem (r.off 4368) 344)
        (r.pp ++ address (tweak 2 0 r.e) ++ ends.flatten)) ⟨m, r.pc b59Offset⟩ := by
  obtain ⟨hEl, hF, hI, hR, hE⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (b59Offset + b59.length)).toBitVec
  refine blk r hp b59_in_code (List.cons_ne_nil _ _) run_b59 hwf (fun _ _ ↦ rfl)
    (match_S hpre hF hR hbx _ _) fun st hm hpc ↦ ?_
  obtain ⟨hc', hI', hR'⟩ := keep_block hpre hF hI hR.2.1 hm hwf rfl (by decide) (by decide)
  have h0 : Run.RegIs st.data .rdi (r.off 4368) := regIs_ptr (o := 4368) hm rfl
  have hbx' : Run.RegIs st.data .rbx (r.off 4368) := regIs_ptr (o := 4368) hm rfl
  have h1 : Run.RegIs st.data .rsi (r.off 280) := regIs_ptr (o := 280) hm rfl
  have h2 : (reg st.data .rdx).toNat = 1024 := toNat_of_lit hm rfl (by decide)
  have hE' := r.bytesAt_kept hpre hm hwf (by omega) hE (by rw [hEl]; decide)
  have hH1 : HasherHolds (bytesOf st.data.dmem (r.off 4368) 344)
      (r.pp ++ address (tweak 2 0 r.e)) := by
    rw [bytesOf_kept hpre hF hm hwf (by decide) (by decide)]
    exact hH
  have hends : bytesOf st.data.dmem (r.off 280) 1024 = ends.flatten := by
    rw [← hEl]
    exact bytesOf_of_bytesAt hE'
  refine call_then hpc hc.2.2.1 (r.update_pre hpre hc' h0 h1 h2 (by decide) (by decide)
    (by decide) ⟨_, hH1⟩) fun st' hpc' hsp hpost ↦ ?_
  obtain ⟨hh, hout, hS⟩ := r.update_out h0 h1 h2 hpost
  obtain ⟨hF2, hI2, hR2⟩ := keep_call hpre hc' hI' hR' hS hsp (by decide) (by decide)
    (by decide) hout
  have hP := hh _ hH1
  rw [hends] at hP
  exact .done _ ⟨hpc'.trans (by rw [b59_next]),
    ⟨hEl, hF2, hI2, hR2, r.bytesAt_of_call hpre hc' (by decide) (by decide) hout (by omega)
      (by omega) hE'⟩, RegIs.of_saved hS rfl hbx', hP⟩

/-- **`b60`**: `finalize(1744, 4368)`, the leaf's 32 bytes. -/
theorem stage60 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : Mid r ends m) (hbx : Run.RegIs m .rbx (r.off 4368))
    (hH : HasherHolds (bytesOf m.dmem (r.off 4368) 344)
      (r.pp ++ address (tweak 2 0 r.e) ++ ends.flatten)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b61Offset ∧ Mid r ends st.data ∧
      Run.RegIs st.data .rbx (r.off 4368) ∧
      BytesAt st.data.dmem (r.off 1744)
        (hashBytes (r.pp ++ address (tweak 2 0 r.e) ++ ends.flatten)))
      ⟨m, r.pc b60Offset⟩ := by
  obtain ⟨hEl, hF, hI, hR, hE⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (b60Offset + b60.length)).toBitVec
  refine blk r hp b60_in_code (List.cons_ne_nil _ _) run_b60 hwf (fun _ _ ↦ rfl)
    (match_S hpre hF hR hbx _ _) fun st hm hpc ↦ ?_
  obtain ⟨hc', hI', hR'⟩ := keep_block hpre hF hI hR.2.1 hm hwf rfl (by decide) (by decide)
  have h0 : Run.RegIs st.data .rdi (r.off 1744) := regIs_ptr (o := 1744) hm rfl
  have hbx' : Run.RegIs st.data .rbx (r.off 4368) := regIs_ptr (o := 4368) hm rfl
  have h1 : Run.RegIs st.data .rsi (r.off 4368) := regIs_ptr (o := 4368) hm rfl
  have hE' := r.bytesAt_kept hpre hm hwf (by omega) hE (by rw [hEl]; decide)
  have hH1 : HasherHolds (bytesOf st.data.dmem (r.off 4368) 344)
      (r.pp ++ address (tweak 2 0 r.e) ++ ends.flatten) := by
    rw [bytesOf_kept hpre hF hm hwf (by decide) (by decide)]
    exact hH
  refine call_then hpc hc.2.2.2.1 (r.finalize_pre hpre hc' h0 h1 (by decide) (by decide)
    (by decide) ⟨_, hH1⟩) fun st' hpc' hsp hpost ↦ ?_
  obtain ⟨hf, hout, hS⟩ := r.finalize_out h0 h1 hpost
  obtain ⟨hF2, hI2, hR2⟩ := keep_call hpre hc' hI' hR' hS hsp (by decide) (by decide)
    (by decide) hout
  rw [finalize_eq hH1] at hf
  exact .done _ ⟨hpc'.trans (by rw [b60_next]),
    ⟨hEl, hF2, hI2, hR2, r.bytesAt_of_call hpre hc' (by decide) (by decide) hout (by omega)
      (by omega) hE'⟩, RegIs.of_saved hS rfl hbx', hf⟩

/-- **`b61`**: the leaf's two words to RCX and RDX, the fold's registers; into `b62`. -/
theorem stage61 (hp : Placed code r.k) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : Mid r ends m) (hbx : Run.RegIs m .rbx (r.off 4368))
    (hL : BytesAt m.dmem (r.off 1744)
      (hashBytes (r.pp ++ address (tweak 2 0 r.e) ++ ends.flatten))) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b62Offset ∧
      r.AtFold 0 (wotsLeafHash r.pp r.e ends) st.data) ⟨m, r.pc b61Offset⟩ := by
  obtain ⟨hEl, hF, hI, hR, hE⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b61_in_code (List.cons_ne_nil _ _) run_b61 hwf (fun _ h ↦ nomatch h)
    (match_S hpre hF hR hbx _ _) fun st hm hpc ↦ ?_
  have hl : (sigMem r.sig).length = 1556 := SigMemBytes.length_sigMem r.sigB r.hsig
  have hI' : r.Inputs st.data :=
    ⟨r.bytesAt_kept hpre hm hwf (by rw [r.hpk]; decide) hI.1 (by rw [r.hpk]; decide),
      r.bytesAt_kept hpre hm hwf (by rw [hl]; decide) hI.2 (by rw [hl]; decide)⟩
  have hlen := length_hashBytes (r.pp ++ address (tweak 2 0 r.e) ++ ends.flatten)
  have w1 : wordBytes (UInt64.ofBitVec (reg st.data .rcx)) =
      (hashBytes (r.pp ++ address (tweak 2 0 r.e) ++ ends.flatten)).take 8 := by
    rw [show reg st.data .rcx = (r.env m (fun _ ↦ 0) 0).load 0 1744 8 from hm.regs .rcx _ rfl]
    exact load_bytes (take_of_bytesAt hL 8) (by simp only [List.length_take, hlen]; omega)
  have w2 : wordBytes (UInt64.ofBitVec (reg st.data .rdx)) =
      ((hashBytes (r.pp ++ address (tweak 2 0 r.e) ++ ends.flatten)).drop 8).take 8 := by
    rw [show reg st.data .rdx = (r.env m (fun _ ↦ 0) 0).load 0 1752 8 from hm.regs .rdx _ rfl]
    have := BytesAt.slice hL 8 8
    rw [Run.off_add] at this
    exact load_bytes this (by simp only [List.length_take, List.length_drop, hlen]; omega)
  have hnode : wordsBytes [UInt64.ofBitVec (reg st.data .rcx), UInt64.ofBitVec (reg st.data .rdx)] =
      wotsLeafHash r.pp r.e ends := by
    rw [wotsLeafHash, th, show (16 : Nat) = 8 + 8 from rfl, List.take_add, ← w1, ← w2]
    simp [wordsBytes]
  have h13 : Run.RegIs st.data .r14 r.eReg := by
    unfold Run.RegIs reg
    rw [hm.regs .r14 _ rfl]
    exact hR.2.1
  exact pc_at (show st.pc = r.pc b62Offset by simp only [PcOk] at hpc; rw [hpc, b61_next])
    (.done _ ⟨rfl, by decide, Run.Frame.of_match r hpre hF hm hwf rfl (by decide), hI', hnode,
      regIs_lit hm rfl, regIs_lit hm rfl, h13, regIs_ptr (o := 3836) hm rfl,
      regIs_ptr (o := 1776) hm rfl, regIs_ptr (o := 280) hm rfl, regIs_ptr (o := 96) hm rfl⟩)

end

end NativeRustcX64.XmssVerifyProof.Leaf
