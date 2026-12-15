module

public import NativeRustcX64.Code.Common.KeccakF.Names
public import NativeRustcProverX64.Transcript.Proof.ObserveInv
public import NativeRustcProverX64.Transcript.Proof.Frame
public import NativeRustcProverX64.Transcript.Proof.Rodata

/-!
# `transcript_observe` on x86-64

**`observe_spec`**: rustc's `transcript_observe`, placed anywhere in the program, meets its
contract (`ObservePre`, `ObservePost`) given the contract of `keccak_f`. The prologue (`b0`) pushes
the callee-saved registers and tests the tag of `ground`; `b1` reads the scalar's limbs and the
count. With room (`room_spec`) `b4` checks the lane index and `b5` stores the scalar and returns.
With four scalars waiting (`full_spec`) `b2` calls `keccak_f` on the lanes, `b3` zeroes the rate
and `b5` stores the scalar at lane 0.

**`observe_confined`**, **`observe_correct`**: the end lemmas of
`ProverAsm.Statement.Transcript.X64`, from the contract by the frame of a call
(`NativeRustcProverX64.Transcript.Proof.Frame`).
-/

namespace NativeRustcProverX64.Transcript

open NativeRustc NativeRustcX64 ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

namespace Observe

open NativeRustcX64.Sym NativeRustcX64.Hasher NativeRustcX64.KeccakF NativeProver.Transcript
open NativeRustcX64.Hasher.Update (toNat_sub_ofNat stackBelow_toNat rcBytes_length)

public section

variable [Host] {k : Nat}

/-- The entry's environment loads the tag of a state with no challenge waiting: zero. -/
theorem load_tag {m0 : MachineData} (hpre : ObservePre m0) {sponge : Sponge}
    (hst : StateBytes (state m0 m0) sponge) (hg : sponge.ground = none) :
    (entryEnv k m0).load 1 0 8 = 0 := by
  have := bytesAt_bytesOf (d := m0.dmem) (a := fsAt m0 + BitVec.ofNat 64 0) (n := 8)
    fun i hi => by rw [add_ofNat_add]; exact hpre.2.2.2.1 _ (by show 0 + i < 240; omega)
  rw [bytesOf_add _ _ (n := 240) (by omega), List.drop_zero] at this
  exact load_of_wordBytes (w := 0) (take_tag hst hg ▸ this)

/-- The entry's environment loads the count of waiting scalars. -/
theorem load_count {m0 : MachineData} (hpre : ObservePre m0) {c : Nat}
    (hcnt : (state m0 m0).drop 232 = wordBytes c.toUInt64) :
    (entryEnv k m0).load 1 232 8 = BitVec.ofNat 64 c := by
  have := bytesAt_bytesOf (d := m0.dmem) (a := fsAt m0 + BitVec.ofNat 64 232) (n := 8)
    fun i hi => by rw [add_ofNat_add]; exact hpre.2.2.2.1 _ (by show 232 + i < 240; omega)
  rw [bytesOf_add _ _ (n := 240) (by omega), List.take_of_length_le
    (by simp [length_bytesOf])] at this
  exact load_of_wordBytes (hcnt ▸ this)

/-- **With room**: from `.LObserve_4` with `c < 4` scalars waiting, the scalar is stored after them
and the function returns. -/
theorem room_spec (hp : Placed code k) {m0 m : MachineData} (hpre : ObservePre m0) {c : Nat}
    (hc : c < 4) (hcnt : (state m0 m0).drop 232 = wordBytes c.toUInt64)
    (hm : Match (entryEnv k m0) (roomS c) m) :
    Eventually (step1 Host.exe) (Done m0 c) ⟨m, Host.addrOf (k + b5Offset)⟩ := by
  have g := geo_of hpre
  have hwf := wf_entry (k := k) hpre
  have hfrN := frm_toNat g
  refine exec_then (hb5 hp) (exec_of_exit (b5_exit c hc)) hwf nofun hm fun st hm' hpc => ?_
  refine Eventually.done _ ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [PcOk] at hpc
    rw [hpc]
    simp only [Sym.eval]
    rw [retOf, load_ret (frm_mapped hpre) (fun _ _ => rfl) rfl]
  · show reg st.data .rsp = _
    rw [show reg st.data .rsp = _ from hm'.regs .rsp _ (b5_rsp c hc)]
    exact frm_add_56 m0
  · rw [absorbBytes_room _ _ (by omega)]
    refine stored_bytes (env := entryEnv k m0) (count := .bin .add .W64 (.load 1 232 8) (.lit 1))
      (x0 := .load 2 0 8) (x1 := .load 2 8 8) (x2 := .load 2 16 8) (length_bytesOf ..)
      (length_bytesOf ..) hc (fun j hj => ?_) ?_ (fun t ht => ?_) (fun t ht => ?_)
      (fun t ht => ?_)
    · rw [hm'.mem 1 (fsAt m0) 240 rfl j hj, getD_memByte, findWrite_b5 c hc j hj, state,
        getD_bytesOf _ _ hj]
      rfl
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [load_count hpre hcnt]
      exact (BitVec.ofNat_add ..).symm
    · simpa [Sym.eval] using byteOf_scalar (k := k) (m0 := m0) (o := 0) ht (by omega)
    · exact byteOf_scalar ht (by omega)
    · exact byteOf_scalar ht (by omega)
  · intro p hp'
    refine hm'.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ => hp' ?_
    change (regions m0)[w.r]? = some (b, sz) at hb
    rw [chg_iff g]
    rcases b5_mem c hc w hw with ⟨hr, h8, hle⟩ | ⟨hr, hle⟩
    · rw [hr] at hb
      obtain ⟨rfl, rfl⟩ : frm m0 = b ∧ 56 = sz := by simpa [regions] using hb
      rw [hfrN] at h1 h2
      have := g.s
      omega
    · rw [hr] at hb
      obtain ⟨rfl, rfl⟩ : fsAt m0 = b ∧ 240 = sz := by simpa [regions] using hb
      omega
  · exact (match_entry m0).saved hm' hwf rfl (b5_keeps c hc)

/-- **With four scalars waiting**: from `b2` the lanes are permuted, the rate zeroed, the scalar
stored at lane 0, and the function returns. -/
theorem full_spec (hp : Placed code k)
    (hkf : Spec (Labels.label NativeRustcX64.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {m0 m : MachineData} (hpre : ObservePre m0) (hm : Match (entryEnv k m0) countS m) :
    Eventually (step1 Host.exe) (Done m0 4) ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  have g := geo_of hpre
  have gr := geoRc_of hpre
  have hwf := wf_entry (k := k) hpre
  have hfrN := frm_toNat g
  have hs := g.s
  have hs8 := g.s8
  refine exec_then (hb2 hp) run_b2 hwf (fun _ _ => rfl) hm fun st2 hm2 hpc2 => ?_
  have hl := b2_mem
  rw [after_eq run_b2] at hl
  -- Before the call memory is the entry's but in the frame.
  have hnw2 : ∀ p, ¬((spAt m0).toNat - 48 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat) →
      st2.data.dmem.get? p = m0.dmem.get? p := fun p hp' =>
    hm2.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ => hp' (by
      obtain ⟨hr, hle⟩ := hl w hw
      change (regions m0)[w.r]? = some (b, sz) at hb
      rw [hr] at hb
      obtain ⟨rfl, rfl⟩ : frm m0 = b ∧ 56 = sz := by simpa [regions] using hb
      rw [hfrN] at h1 h2
      omega)
  have hrsp2 : rspOf st2.data = frm m0 := by
    show reg st2.data .rsp = _
    rw [show reg st2.data .rsp = _ from hm2.regs .rsp _ rfl]
    show frm m0 + BitVec.ofInt 64 0 = _
    exact BitVec.add_zero _
  have hrdi2 : reg st2.data .rdi = fsAt m0 + BitVec.ofNat 64 32 := hm2.regs .rdi _ rfl
  have hrdiN : (reg st2.data .rdi).toNat = (fsAt m0).toNat + 32 := by
    rw [hrdi2, toNat_add_ofNat' (by have := g.h; omega)]
  have hsbN : (rspOf m0 - BitVec.ofNat 64 336).toNat = (spAt m0).toNat - 336 :=
    stackBelow_toNat hs
  have hsb : stackBelow st2.data 288 = rspOf m0 - BitVec.ofNat 64 336 := by
    apply BitVec.eq_of_toNat_eq
    rw [stackBelow, hrsp2, toNat_sub_ofNat (by rw [hfrN]; omega), hfrN, hsbN]
    omega
  have hstate2 : state m0 st2.data = state m0 m0 := bytesOf_congr fun i hi => hnw2 _ (by
    rw [toNat_add_ofNat' (by have := g.h; omega)]
    have := g.hs
    omega)
  refine call_then hpc2 hkf ?pre fun st3 hpc3 hrsp3 hpost => ?_
  case pre =>
    refine ⟨⟨?_, ?_, fun i hi => ?_⟩, ⟨fun i hi => ?_, gr.nw, ?_⟩, fun i hi => ?_, ?_, ?_, ?_⟩
    · show 288 ≤ (rspOf st2.data).toNat
      rw [hrsp2, hfrN]
      omega
    · rw [hrsp2, hfrN]
      omega
    · show (st2.data.dmem.get? (stackBelow st2.data 288 + _)).isSome
      rw [hsb]
      exact hm2.kept hwf _ (hpre.1.2.2 i (by
        have h' : keccakFStack = 288 := rfl
        rw [h'] at hi
        show i < 336 + 8
        omega))
    · rw [rcBytes_length] at hi
      rw [hnw2 _ (by
        rw [toNat_add_ofNat' (by have := gr.nw; omega)]
        have := gr.rs
        omega)]
      exact hpre.2.1.1 i (by rw [rcBytes_length]; exact hi)
    · show _ + 192 ≤ (stackBelow st2.data 288).toNat ∨ (stackBelow st2.data 288).toNat + 296 ≤ _
      rw [hsb, hsbN]
      have := gr.rs
      omega
    · show (st2.data.dmem.get? (reg st2.data .rdi + _)).isSome
      rw [hrdi2, add_ofNat_add]
      exact hm2.kept hwf _ (hpre.2.2.2.1 _ (by show 32 + i < 240; omega))
    · show (reg st2.data .rdi).toNat + 200 ≤ _
      rw [hrdiN]
      have := g.h
      omega
    · show (reg st2.data .rdi).toNat + 200 ≤ (stackBelow st2.data 288).toNat ∨
        (stackBelow st2.data 288).toNat + (288 + 8) ≤ (reg st2.data .rdi).toNat
      rw [hrdiN, hsb, hsbN]
      have := g.hs
      omega
    · show (reg st2.data .rdi).toNat + 200 ≤ rcAddr.toNat ∨
        rcAddr.toNat + 192 ≤ (reg st2.data .rdi).toNat
      rw [hrdiN]
      have := gr.hr
      omega
  obtain ⟨hbytesK, hsameK, hsavedK⟩ := hpost
  have hrdi2' : reg st2.data .rdi = _ := hrdi2
  simp only [NativeRustcX64.reg] at hrdi2'
  simp only [hrdi2', show keccakFStack = 288 from rfl] at hbytesK hsameK
  rw [hsb] at hsameK
  rw [bytesOf_add _ _ (n := 240) (by omega)] at hbytesK
  change BytesAt _ _ (Keccak.keccakF (((state m0 st2.data).drop 32).take 200)) at hbytesK
  rw [hstate2] at hbytesK
  generalize hB : state m0 m0 = B at hbytesK
  have hBlen : B.length = 240 := by rw [← hB]; exact length_bytesOf ..
  generalize hK : Keccak.keccakF ((B.drop 32).take 200) = K at hbytesK
  have hKlen : K.length = 200 := by rw [← hK, Keccak.keccakF, Keccak.length_stateBytes]
  have hreg : ∀ r, calleeSaved r = true → st3.data.regs.get64 r = st2.data.regs.get64 r :=
    hsavedK.1
  -- After the call memory is the entry's but in the lanes and the stack.
  have hnw3 : ∀ p, ¬Chg m0 p → st3.data.dmem.get? p = m0.dmem.get? p := fun p hp' => by
    rw [chg_iff g] at hp'
    rw [hsameK p fun hr => hp' ?_, hnw2 p fun hr => hp' (by omega)]
    rcases hr with hr | hr
    · rw [inRange_iff (by rw [toNat_add_ofNat' (by have := g.h; omega)]; have := g.h; omega),
        toNat_add_ofNat' (by have := g.h; omega)] at hr
      omega
    · rw [inRange_iff (by rw [hsbN]; omega), hsbN] at hr
      omega
  -- The frame above the call's return address is as before the call.
  have hfr3 : ∀ o, 8 ≤ o → o < 56 → st3.data.dmem.get? (frm m0 + BitVec.ofNat 64 o) =
      st2.data.dmem.get? (frm m0 + BitVec.ofNat 64 o) := fun o ho ho' => by
    have hN : (frm m0 + BitVec.ofNat 64 o).toNat = (spAt m0).toNat - 48 + o := by
      rw [toNat_add_ofNat' (by rw [hfrN]; omega), hfrN]
    refine hsameK _ fun hr => ?_
    rcases hr with hr | hr
    · rw [inRange_iff (by rw [toNat_add_ofNat' (by have := g.h; omega)]; have := g.h; omega),
        toNat_add_ofNat' (by have := g.h; omega), hN] at hr
      have := g.hs
      omega
    · rw [inRange_iff (by rw [hsbN]; omega), hsbN, hN] at hr
      omega
  have hstate3 : state m0 st3.data = writeAt B 32 K := by
    refine ext_getD (by rw [state, length_bytesOf, length_writeAt (by omega), hBlen])
      fun j hj => ?_
    rw [state, length_bytesOf] at hj
    rw [state, getD_bytesOf _ _ hj, getD_writeAt _ _ _ _ (by omega), hKlen]
    by_cases h : 32 ≤ j ∧ j < 32 + 200
    · rw [ite_pos' h]
      have := hbytesK (j - 32) (by omega)
      rw [add_ofNat_add, show 32 + (j - 32) = j by omega] at this
      rw [this]
      simp [List.getD_eq_getElem?_getD, show j - 32 < K.length by omega]
    · rw [ite_neg' h, hsameK _ (fun hr => ?_), ← hB, ← hstate2, state, getD_bytesOf _ _ hj]
      rcases hr with hr | hr
      · rw [inRange_iff (by rw [toNat_add_ofNat' (by have := g.h; omega)]; have := g.h; omega),
          toNat_add_ofNat' (by have := g.h; omega), toNat_add_ofNat' (by have := g.h; omega)] at hr
        omega
      · rw [inRange_iff (by rw [hsbN]; omega), hsbN,
          toNat_add_ofNat' (by have := g.h; omega)] at hr
        have := g.hs
        omega
  -- The words the prologue pushed.
  have hpush : ∀ {o : Nat} {r : Reg64}, 8 ≤ o → o + 8 ≤ 56 →
      WordAt st2.data.dmem (frm m0 + BitVec.ofNat 64 o) (reg m0 r) →
      WordAt st3.data.dmem (frm m0 + BitVec.ofNat 64 o) (reg m0 r) := fun ho ho8 hw i hi => by
    simp only [List.length_map, List.length_range] at hi
    rw [add_ofNat_add, hfr3 _ (by omega) (by omega), ← add_ofNat_add]
    exact hw i (by simp [hi])
  have s16 := hpush (o := 16) (r := .rbx) (by decide) (by decide)
    (wordAt_write (v := .reg .rbx) (r := 0) (o := 16) (sz := 56) hm2 rfl (by decide) rfl)
  have s24 := hpush (o := 24) (r := .r12) (by decide) (by decide)
    (wordAt_write (v := .reg .r12) (r := 0) (o := 24) (sz := 56) hm2 rfl (by decide) rfl)
  have s32 := hpush (o := 32) (r := .r14) (by decide) (by decide)
    (wordAt_write (v := .reg .r14) (r := 0) (o := 32) (sz := 56) hm2 rfl (by decide) rfl)
  have s40 := hpush (o := 40) (r := .r15) (by decide) (by decide)
    (wordAt_write (v := .reg .r15) (r := 0) (o := 40) (sz := 56) hm2 rfl (by decide) rfl)
  have h12 : reg st3.data .r12 = (entryEnv k m0).load 2 16 8 :=
    (hreg .r12 rfl).trans (hm2.regs .r12 _ rfl)
  have h14 : reg st3.data .r14 = (entryEnv k m0).load 2 0 8 :=
    (hreg .r14 rfl).trans (hm2.regs .r14 _ rfl)
  have h15 : reg st3.data .r15 = (entryEnv k m0).load 2 8 8 :=
    (hreg .r15 rfl).trans (hm2.regs .r15 _ rfl)
  have hbp : reg st3.data .rbp = reg m0 .rbp := (hreg .rbp rfl).trans (hm2.regs .rbp _ rfl)
  have h13 : reg st3.data .r13 = reg m0 .r13 := (hreg .r13 rfl).trans (hm2.regs .r13 _ rfl)
  have hkept3 : Kept m0.dmem st3.data.dmem := fun p hp' => hsavedK.2 p (hm2.kept hwf p hp')
  rw [Nat.add_assoc, b2_next] at hpc3
  -- After the call: the rate zeroed, the scalar stored at lane 0, the epilogue.
  obtain ⟨d3, pc3⟩ := st3
  simp only at hpc3
  subst hpc3
  let env3 := Env.ofMachine d3 [(frm m0, 56), (fsAt m0, 240)]
  have hwf3 : env3.WF :=
    Env.wf_of ⟨⟨fun i hi => hkept3 _ (frm_mapped hpre i hi),
      by show (frm m0).toNat + 56 ≤ _; rw [hfrN]; omega⟩,
      ⟨fun i hi => hkept3 _ (hpre.2.2.2.1 i hi), g.h⟩, trivial⟩
      (List.pairwise_pair.mpr (frm_apart_state g))
  have hm3 : Match env3 postS d3 :=
    match_ofMachine (sregions := [56, 240]) (known := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, rfl, trivial⟩
      ⟨hrsp3.trans (by rw [hrsp2]; rfl), (hreg .rbx rfl).trans (hm2.regs .rbx _ rfl), trivial⟩
      trivial trivial trivial
  refine exec_then (hb3 hp) run_b3 hwf3 nofun hm3 fun st4 hm4 hpc4 => ?_
  obtain ⟨d4, pc4⟩ := st4
  simp only [PcOk, lbl_4 hp] at hpc4
  subst hpc4
  refine exec_then (hb5 hp) (exec_after run_b3 run_b5) hwf3 nofun hm4 fun st5 hm5 hpc5 => ?_
  have hfw := findWrite_post
  rw [after_eq run_b3, after_eq (exec_after run_b3 run_b5)] at hfw
  have hl5 := post_mem
  rw [after_eq run_b3, after_eq (exec_after run_b3 run_b5)] at hl5
  refine Eventually.done _ ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [PcOk] at hpc5
    rw [hpc5]
    simp only [Sym.eval]
    rw [retOf, load_ret (frm_mapped hpre) (fun j hj => hnw3 _ (by
      rw [chg_iff g, toNat_add_ofNat' (by show (spAt m0).toNat + j < _; omega)]
      have := g.hs
      have e : (rspOf m0).toNat = (spAt m0).toNat := rfl
      omega)) rfl]
  · show reg st5.data .rsp = _
    rw [show reg st5.data .rsp = _ from hm5.regs .rsp _ rfl]
    exact frm_add_56 m0
  · rw [absorbBytes_full, hB, hK]
    have hWlen : (writeAt B 32 K).length = 240 := by rw [length_writeAt (by omega), hBlen]
    refine stored_bytes (env := env3) (count := .lit 1) (x0 := .reg .r14) (x1 := .reg .r15)
      (x2 := .reg .r12) (by rw [length_writeAt (by simp; omega), hWlen]) (length_bytesOf ..)
      (by decide) (fun j hj => ?_) rfl (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    · rw [hm5.mem 1 (fsAt m0) 240 rfl j hj, getD_memByte, hfw j hj]
      have hd3 : (env3.mem0.get? (fsAt m0 + BitVec.ofNat 64 j)).getD 0 =
          (writeAt B 32 K).getD j 0 := by
        rw [← hstate3, state, getD_bytesOf _ _ hj]
        rfl
      rw [hd3]
      have hP : (writeAt (writeAt B 32 K) 32 (List.replicate 128 0)).getD j 0 =
          if 32 ≤ j ∧ j < 160 then 0 else (writeAt B 32 K).getD j 0 := by
        rw [getD_writeAt _ _ _ _ (by rw [List.length_replicate, hWlen]; omega),
          List.length_replicate]
        by_cases h : 32 ≤ j ∧ j < 32 + 128
        · rw [ite_pos' h, ite_pos' (show 32 ≤ j ∧ j < 160 by omega)]
          rw [List.getD_eq_getElem?_getD, List.getElem?_replicate,
            ite_pos' (show j - 32 < 128 by omega)]
          rfl
        · rw [ite_neg' h, ite_neg' (show ¬(32 ≤ j ∧ j < 160) by omega)]
      by_cases hz : 64 ≤ j ∧ j < 160
      · rw [ite_pos' hz, stored, ite_neg' (show ¬232 ≤ j by omega),
          ite_pos' (show j < 32 + 32 * 0 ∨ 64 + 32 * 0 ≤ j by omega), hP,
          ite_pos' (show 32 ≤ j ∧ j < 160 by omega)]
        simp [Sym.eval, byteOf]
      · rw [ite_neg' hz]
        refine getD_stored _ fun hout h232 => ?_
        rw [hP, ite_neg' (show ¬(32 ≤ j ∧ j < 160) by omega)]
    · simp only [Sym.eval]
      rw [show env3.regs .r14 = _ from h14]
      simpa using byteOf_scalar (k := k) (m0 := m0) (o := 0) ht (by omega)
    · simp only [Sym.eval]
      rw [show env3.regs .r15 = _ from h15]
      exact byteOf_scalar ht (by omega)
    · simp only [Sym.eval]
      rw [show env3.regs .r12 = _ from h12]
      exact byteOf_scalar ht (by omega)
  · intro p hp'
    refine (hm5.get?_mem0 hwf3 fun ⟨w, hw, b, sz, hb, h1, h2⟩ => hp' ?_).trans (hnw3 p hp')
    obtain ⟨hr, hle⟩ := hl5 w hw
    change ([(frm m0, 56), (fsAt m0, 240)] : List (BitVec 64 × Nat))[w.r]? = some (b, sz) at hb
    rw [hr] at hb
    obtain ⟨rfl, rfl⟩ : fsAt m0 = b ∧ 240 = sz := by simpa using hb
    rw [chg_iff g]
    omega
  · refine ⟨fun r hr => ?_, fun p hp' => hm5.kept hwf3 p (hkept3 p hp')⟩
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact (hm5.regs .rbx _ rfl).trans (load_of_wordAt (r := 0) s16)
    · exact (hm5.regs .rbp _ rfl).trans hbp
    · exact (hm5.regs .r12 _ rfl).trans (load_of_wordAt (r := 0) s24)
    · exact (hm5.regs .r13 _ rfl).trans h13
    · exact (hm5.regs .r14 _ rfl).trans (load_of_wordAt (r := 0) s32)
    · exact (hm5.regs .r15 _ rfl).trans (load_of_wordAt (r := 0) s40)

end

end Observe

open NativeRustcX64.Sym Observe

public section

/-- **`transcript_observe` meets its contract.** -/
theorem observe_spec [Host] {k : Nat} (hp : Placed Observe.code k)
    (hkf : Spec (Labels.label NativeRustcX64.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost) :
    Spec (Labels.label Observe.entryLabel) ObservePre ObservePost := by
  intro m0 hpre
  have hwf := wf_entry (k := k) hpre
  obtain ⟨sponge, hg, hst⟩ := hpre.2.2.1
  change StateBytes (state m0 m0) sponge at hst
  have htag := load_tag (k := k) hpre hst hg
  have hc4 : sponge.pending.length ≤ 4 := hst.1
  have hcnt := drop_count hst
  generalize sponge.pending.length = c at hc4 hcnt
  have hcount := load_count (k := k) hpre hcnt
  rw [lbl_entry hp]
  refine NativeRustcX64.Eventually.mono (p := Done m0 c) ?_
    fun st ⟨hpc, hrsp, hbytes, hsame, hsaved⟩ => ⟨hpc, hrsp, fun sp y hsp hy => ?_, hsame, hsaved⟩
  · -- The prologue and the count.
    refine exec_then (hb0 hp) run_b0 hwf nofun (match_entry m0) fun st0 hm0 hpc0 => ?_
    obtain ⟨d0, pc0⟩ := st0
    simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, htag, Nat.add_assoc,
      b0_next] at hpc0
    simp only [show ((0 : BitVec 64) == BitVec.ofNat 64 0) = true from rfl, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at hpc0
    subst hpc0
    rw [← after_eq run_b0] at hm0
    refine exec_then (hb1 hp) run_b1 hwf nofun hm0 fun st1 hm1 hpc1 => ?_
    obtain ⟨d1, pc1⟩ := st1
    simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hcount, Nat.add_assoc,
      b1_next] at hpc1
    rw [← after_eq run_b1] at hm1
    subst hpc1
    rcases Nat.lt_or_eq_of_le hc4 with hlt | rfl
    · -- With room: the bound check, then the scalar.
      rw [(by decide : ∀ c < 4, (BitVec.ofNat 64 c == 4#64) = false) c hlt]
      simp only [Bool.not_false, ↓reduceIte, lbl_3 hp]
      refine exec_then (hb4 hp) run_b4 hwf nofun hm1 fun st4 hm4 hpc4 => ?_
      obtain ⟨d4, pc4⟩ := st4
      have hrdi := hm4.regs .rdi _ rfl
      simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hcount,
        shiftCount_lit .W64 2 (by decide), Nat.add_assoc, b4_next] at hpc4 hrdi
      rw [(by decide : ∀ c < 4, (BitVec.ofNat 64 c <<< 2).ult 22#64 = true) c hlt] at hpc4
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc4
      subst hpc4
      rw [← after_eq run_b4] at hm4
      exact room_spec hp hpre hlt hcnt (hm4.withReg (r := .rdi) (v := .lit (4 * c)) (hrdi.trans
        ((by decide : ∀ c < 4, BitVec.ofNat 64 c <<< 2 = BitVec.ofNat 64 (4 * c)) c hlt)))
    · -- With four scalars waiting.
      simp only [BEq.rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact full_spec hp hkf hpre hm1
  · have hc : sp.pending.length = c :=
      count_unique hsp.1 hc4 ((drop_count hsp).symm.trans hcnt)
    show StateBytes (state m0 st.data) (observed sp y)
    rw [hbytes, ← hc, show scalar m0 = y.toBytes from hy.symm]
    exact stateBytes_absorb hsp y dsObserve

/-- **`transcript_observe` within its declared memory**: from an entry state with every byte
outside `observeRegions` unmapped, it returns with the state at `fs` having absorbed `x`. -/
theorem observe_confined : ObserveConfined := by
  intro host kObserve kKeccakF hObserve hKeccakF sponge x initState retAddr hyps
  have hspec := @observe_spec (stripZmmsDfHost host) kObserve
    (hObserve.toStripZmmsDf Observe.code_noZmmsDf)
    (@keccakF_spec (stripZmmsDfHost host) kKeccakF
      (hKeccakF.toStripZmmsDf Common.KeccakF.code_noZmmsDf))
  rw [show @instLabelsOfHost (stripZmmsDfHost host) = @instLabelsOfHost host from
    stripZmmsDfHost_labels host] at hspec
  have hcall := callHyps_confine (regions := observeRegions initState) hyps.call (by simp)
    (by simp)
  have hstate := writableBuf_confine (regions := observeRegions initState) hyps.state (by simp)
  have hscalar := readOnlyBuf_confine (regions := observeRegions initState) hyps.scalar
    (by simp [NativeProver.Transcript.length_toBytes])
  obtain ⟨bytes, hbytes, hat⟩ :=
    stateAt_confine (regions := observeRegions initState) hyps.holds (by simp)
  have hlen : bytes.length = stateSize := NativeProver.Transcript.length_stateBytes hbytes
  have hxlen : x.toBytes.length = scalarSize := NativeProver.Transcript.length_toBytes x
  have hB := Hasher.bytesOf_of_bytesAt hat
  have hX := Hasher.bytesOf_of_bytesAt hscalar.1
  rw [hlen] at hB
  rw [hxlen] at hX
  have hrc : roundConstsSize = 192 := by
    show rcTable.length = 192
    rw [rcTable_eq, Hasher.Update.rcBytes_length]
  refine ⟨unmapped_confine _ _, returns_of_post hspec hcall ?_ fun m' ⟨hQ, hsame, hsaved⟩ => ?_⟩
  · refine ⟨hcall.stackOk, rcAt_of_callHyps hcall, ⟨sponge, hyps.noGround, hB ▸ hbytes⟩,
      hstate.1, hstate.2.1, fun i hi => ?_, hxlen ▸ hscalar.2.1, hyps.apart, hstate.2.2.1,
      hxlen ▸ hscalar.2.2, hrc ▸ hstate.2.2.2⟩
    rw [hscalar.1 i (hxlen ▸ hi)]
    rfl
  · exact ⟨⟨_, hQ sponge x (hB ▸ hbytes) hX.symm,
      Hasher.bytesAt_bytesOf fun i hi => hsaved.2 _ (hstate.1 i hi)⟩, hsame, hsaved⟩

/-- **`transcript_observe` absorbs a scalar**: `observe_confined` on the whole memory, by the frame
of a restricted run. -/
theorem observe_correct : ObserveCorrect :=
  fun hObserve hKeccakF sponge x initState retAddr hyps ↦
    returns_of_frame (fun _ _ hsub h ↦ stateAt_of_memSub hsub h)
      (observe_confined hObserve hKeccakF sponge x initState retAddr hyps).2

end

end NativeRustcProverX64.Transcript
