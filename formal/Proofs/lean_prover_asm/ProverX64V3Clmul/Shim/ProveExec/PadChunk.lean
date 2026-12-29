module

public import ProverX64V3Clmul.Shim.ProveExec.PadArgs
import ProverAsm.Heavy

/-!
# The padding of `cpu::prove_execution`: its frame words, its loop's entry and one chunk (x86-64)

- `pad_frame`, directives 1038 to 1050: the slice's record at the frame's byte 1344, the pair `(RSP + 240, RSP + 1344)` at 2192, and the pair's address at 320.
- `pad_enter`, 1178 to 1186: the loop starts with R14 the pair's address, R15 zero and RBP `memset`'s address.
- `pad_chunk`, 1186 to 1226: one chunk of the slice is zeroed by `memset`, and nothing else changes but the call's stack.

The state at each first directive is a hypothesis, and so is `memset`'s contract. The way to 1038 is not here. The
loop over the chunks is in `PadLoop`, the code from 1050 to 1178 in `PadTail`.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64
open ProverAsm.Runtime.LibcWitness (wordAt_of_write)
open ProverX64V3Clmul.Shim.Drop (wf_of_list loadW)
open ProverX64V3Clmul.Shim.Drop.Trace (sl sl_in sl_len Runs)

public section

/-- `1038` to `1050`: the pad tail's slice at 1344, the pair at 2192, its address at 320. -/
theorem blk1038 : Runs (sl peCode 1038 12) fr0 fun S' x => x = .fall ∧ S'.reg .rsp = some (.ptr 0 0) ∧
    S'.reg .r14 = some (.reg .r14) ∧ writesWithin S' [(0, 240, 248), (0, 320, 328), (0, 1344, 1368), (0, 2192, 2208)] = true ∧
    ∀ p ∈ ([(1344, .reg .rbx), (1352, .lit 65536), (1360, .reg .r14), (2192, .ptr 0 240), (2200, .ptr 0 1344),
      (320, .ptr 0 2192)] : List (Nat × Sym)), ∀ t < 8, findWrite 0 (p.1 + t) S'.mem = some (p.2, t) := by
  decide +kernel

/-- `1178` to `1186`: the loop's registers. -/
theorem blk1178 : Runs (sl peCode 1178 4) (frG "memset@GOTPCREL" "memset") fun S' x => x = .jump ".LCpuProveExecution_193" ∧
    S'.mem = [] ∧ S'.reg .rsp = some (.ptr 0 0) ∧ S'.reg .rbx = some (.reg .rbx) ∧ S'.reg .r14 = some (.load 0 320 8) ∧
    S'.reg .r15 = some (.lit 0) ∧ S'.reg .rbp = some (.label "memset") := by
  decide +kernel

section
variable [Host] {k : Nat} {st : MachineState}

/-- **The pad tail's frame words**: R14 the padding's length, RBX its slice. The pair at 2192 is `(RSP+240, RSP+1344)`,
and its address goes to 320. The one other write is the word at 240. -/
theorem pad_frame (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 1038)) (hF : FrameOk st.data) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 1050) ∧ rspOf s.data = rspOf st.data ∧
      reg s.data .r14 = reg st.data .r14 ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 1344#64) 8 (reg st.data .rbx).toNat ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 1352#64) 8 65536 ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 1360#64) 8 (reg st.data .r14).toNat ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 2192#64) 8 (rspOf st.data + 240#64).toNat ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 2200#64) 8 (rspOf st.data + 1344#64).toNat ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 320#64) 8 (rspOf st.data + 2192#64).toNat ∧ s.data.df = st.data.df ∧
      Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem fun q => InRange (rspOf st.data + 240#64) 8 q ∨
        InRange (rspOf st.data + 320#64) 8 q ∨ InRange (rspOf st.data + 1344#64) 24 q ∨ InRange (rspOf st.data + 2192#64) 16 q) st := by
  obtain ⟨S1, x1, hx, rfl, hrsp, h14, hin, hw⟩ := blk1038
  refine blkE hp hx (by decide) (by decide) nofun (wf_fr hF)
    (match_ofMachine ⟨rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial) hpc fun s M hpc1 => ?_
  have W : ∀ (o : Nat) (v : Sym), (∀ t < 8, findWrite 0 (o + t) S1.mem = some (v, t)) → o + 8 ≤ 2208 →
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + BitVec.ofNat 64 o) 8
        (v.eval (Env.ofMachine st.data [(rspOf st.data, 2208)] (fun _ => 0) 0)).toNat := fun o v h ho =>
    wordAt_of_write M (r := 0) rfl ho h (Nat.mod_eq_of_lt (BitVec.isLt _))
  have P : ∀ {o : Nat} {z : Int}, BitVec.ofInt 64 z = BitVec.ofNat 64 o → rspOf st.data + BitVec.ofNat 64 o =
      (Sym.ptr 0 z).eval (Env.ofMachine st.data [(rspOf st.data, 2208)] (fun _ => 0) 0) := fun h => (ptr_eval h).symm
  refine .done _ ⟨hpc1, (M.regs _ _ hrsp).trans (BitVec.add_zero _), M.regs _ _ h14, ?_, ?_, ?_, ?_, ?_, ?_, M.df, M.kept (wf_fr hF),
    (M.sameOutside_within (wf_fr hF).toWFRo hin).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_⟩
  · exact W 1344 _ (hw (1344, .reg .rbx) (by simp)) (by decide)
  · exact W 1352 _ (hw (1352, .lit 65536) (by simp)) (by decide)
  · exact W 1360 _ (hw (1360, .reg .r14) (by simp)) (by decide)
  · rw [P (o := 240) (z := 240) (by decide)]
    exact W 2192 _ (hw (2192, .ptr 0 240) (by simp)) (by decide)
  · rw [P (o := 1344) (z := 1344) (by decide)]
    exact W 2200 _ (hw (2200, .ptr 0 1344) (by simp)) (by decide)
  · rw [P (o := 2192) (z := 2192) (by decide)]
    exact W 320 _ (hw (320, .ptr 0 2192) (by simp)) (by decide)
  · have hnw := hF.2
    unfold NoWrap at hnw
    have ea : ∀ {o : Nat}, o < 2208 → (rspOf st.data + BitVec.ofNat 64 o).toNat = (rspOf st.data).toNat + o := fun ho => by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have R : ∀ {o c : Nat}, o + c ≤ 2208 → 0 < c → (rspOf st.data).toNat + o ≤ q.toNat → q.toNat < (rspOf st.data).toNat + o + c →
        InRange (rspOf st.data + BitVec.ofNat 64 o) c q := fun ho hc h1 h2 =>
      (Runtime.inRange_iff (by rw [ea (by omega)]; omega)).2 (by rw [ea (by omega)]; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp | hp | hp <;> subst hp <;> cases hb
    · exact .inl (R (o := 240) (by decide) (by decide) h1 (by simp only at h2 ⊢; omega))
    · exact .inr (.inl (R (o := 320) (by decide) (by decide) h1 (by simp only at h2 ⊢; omega)))
    · exact .inr (.inr (.inl (R (o := 1344) (by decide) (by decide) h1 (by simp only at h2 ⊢; omega))))
    · exact .inr (.inr (.inr (R (o := 2192) (by decide) (by decide) h1 (by simp only at h2 ⊢; omega))))

/-- **The pad tail's loop is entered** with R14 the pair's address, R15 zero and RBP `memset`'s address. -/
theorem pad_enter (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 1178)) (hF : FrameOk st.data)
    (hs : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 320#64) 8 (rspOf st.data + 2192#64).toNat)
    (hg : ProverAsm.Runtime.WordAt st.data.dmem (gotAddr "memset") 8 (Kraken.label! "memset").toBitVec.toNat)
    (hgn : NoWrap (gotAddr "memset") 8) (hga : Apart (rspOf st.data) 2208 (gotAddr "memset") 8) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 1186) ∧ s.data.dmem = st.data.dmem ∧
      s.data.df = st.data.df ∧ rspOf s.data = rspOf st.data ∧ reg s.data .rbx = reg st.data .rbx ∧
      reg s.data .r14 = rspOf st.data + 2192#64 ∧ reg s.data .r15 = 0#64 ∧
      reg s.data .rbp = (Kraken.label! "memset").toBitVec) st := by
  obtain ⟨S1, x1, hx, rfl, hmem, hrsp, hbx, h14, h15, hbp⟩ := blk1178
  have hwf := wf_fr2 hF hg.1 hgn hga
  refine blkE hp hx (by decide) (by decide) nofun hwf (match_frG (by decide) hg) hpc fun s M hpc1 => ?_
  exact .done _ ⟨hpc1.trans (hp.label pad_code.1), M.dmem_eq hwf hmem, M.df,
    (M.regs _ _ hrsp).trans (BitVec.add_zero _), M.regs _ _ hbx,
    (M.regs _ _ h14).trans ((load_at (r := 0) rfl hs).trans (ofNat_toNat64 _)), M.regs _ _ h15, M.regs _ _ hbp⟩

/-- **One chunk is zeroed** (1186 to 1226): chunk `t` of the slice of `n` words at `base`, by `memset`. The slice's record is in the frame at 1344, and R14 has the
address of the pair at 2192, whose second word is the record's address. No other byte changes but the call's stack. -/
theorem pad_chunk {S : Nat} {rt : Runtime} {σ : RtState} {base : BitVec 64} {n t : Nat} (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 1186))
    (hrt : RtPre rt (S + 8) σ st.data) (h16 : (rspOf st.data).toNat % 16 = 0) (hdf : st.data.df = false)
    (hb : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 1344#64) 8 base.toNat)
    (hw : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 1352#64) 8 65536)
    (hn : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 1360#64) 8 n)
    (hs : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 2200#64) 8 (rspOf st.data + 1344#64).toNat)
    (h14 : reg st.data .r14 = rspOf st.data + 2192#64) (h15 : (reg st.data .r15).toNat = t) (hbp : reg st.data .rbp = addrOf "memset")
    (ht : 65536 * t < n) (hmap : Mapped st.data.dmem base (8 * n)) (hnw : NoWrap base (8 * n))
    (hoff : ∀ q, InRange base (8 * n) q → ¬ scratchRet st.data (S + 8) q) (hspec : MemsetSpec S) :
    let dst := base + BitVec.ofNat 64 (8 * (65536 * t))
    let size := 8 * min 65536 (n - 65536 * t)
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 1226) ∧ rspOf s.data = rspOf st.data ∧ s.data.df = false ∧
      BytesAt s.data.dmem dst (List.replicate size 0) ∧ Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (fun q => InRange dst size q ∨ scratchRet st.data (S + 8) q) ∧
      ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], s.data.regs.get64 r = st.data.regs.get64 r) st := by
  intro dst size
  have hst := hrt.1
  have hnw' : 8 * n ≤ 2 ^ 64 := by unfold NoWrap at hnw; omega
  have h15' : reg st.data .r15 = BitVec.ofNat 64 t := by rw [← h15, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine Eventually.bind (pad_head (t := t) hp hpc h16 hdf hw hn (by omega) hs h14 h15' hbp) fun s1 ⟨I1, hpc1⟩ => ?_
  refine Eventually.bind (pad_div hp (by omega) ht I1 hpc1) fun s2 ⟨I2, hpc2⟩ => ?_
  refine Eventually.bind (pad_args hp hnw' ht h16 hb I2 hpc2) fun s3 ⟨hpc3, hd, hdf3, hr3, hbp3, hdi, hsi, hdx, hsv⟩ => ?_
  have hst3 : StackOk s3.data (S + 8) := StackOk.of_same hst hr3 (by rw [hd]; exact fun _ h => h)
  refine .step _ _ (reg_edge hp memset_ok hst3 hbp3 hpc3) fun c e => ?_
  have hsz : size < 2 ^ 64 := by omega
  have h0 : 0 < size := by omega
  have ed : reg c.data .rdi = dst := (e.args .rdi (by simp)).trans hdi
  have es : reg c.data .rsi = 0 := (e.args .rsi (by simp)).trans hsi
  have en : (reg c.data .rdx).toNat = size := by
    rw [show reg c.data .rdx = _ from (e.args .rdx (by simp)).trans hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]
  -- the chunk is a part of the slice
  have hsub : ∀ i < size, dst + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (8 * (65536 * t) + i) := fun i _ => by
    show base + BitVec.ofNat 64 (8 * (65536 * t)) + BitVec.ofNat 64 i = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hle : 8 * (65536 * t) + size ≤ 8 * n := by omega
  have hin : ∀ i < size, InRange base (8 * n) (dst + BitVec.ofNat 64 i) := fun i hi => by
    rw [hsub i hi]
    unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  have hso : ∀ i < size, ¬ scratchRet s3.data (S + 8) (dst + BitVec.ofNat 64 i) := fun i hi hx =>
    hoff _ (hin i hi) (by unfold scratchRet at hx ⊢; rwa [hr3] at hx)
  have hmapd : Mapped s3.data.dmem dst size := fun i hi => by
    rw [hd, hsub i hi]; exact hmap _ (by omega)
  have hnwd : NoWrap dst size := by
    unfold NoWrap at hnw ⊢
    show (base + BitVec.ofNat 64 (8 * (65536 * t))).toNat + size ≤ 2 ^ 64
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hpre : MemsetPre c.data := by
    unfold MemsetPre
    rw [ed, en, e.rsp]
    exact ⟨StackOk.mono (e.stack hst3) (Nat.zero_le _), fun i hi => e.kept _ (hmapd i hi), hnwd,
      slot_apart hst3 h0 hnwd hso⟩
  refine (e.ret_of hspec ⟨hpre, e.stack hst3, e.df.trans hdf3⟩).mono fun s ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2.trans hr3, h4, ?_⟩
  obtain ⟨⟨d, ⟨-, h, h6, h7⟩, hsc⟩, hkept⟩ := h3
  simp only [ed, es, en] at h h6
  have hnsc : ∀ q, ¬ scratchRet s3.data (S + 8) q → ¬ scratch c.data S q := fun q hq hx => hq (e.scratch_in hst3 (by
    unfold scratch InRange at hx
    unfold scratchRet InRange
    omega))
  refine ⟨?_, fun q hq => hkept q (e.kept q (by rw [hd]; exact hq)), fun q hq => ?_, fun r hr => ?_⟩
  rotate_left
  · have hq' : ¬ scratchRet s3.data (S + 8) q := fun hx => hq (.inr (by unfold scratchRet at hx ⊢; rwa [hr3] at hx))
    exact (hsc q (hnsc q hq')).trans ((h6 q fun hx => hq (.inl hx)).trans ((e.get hst3 hq').trans (by rw [hd])))
  · refine (h7.1 r ?_).trans ((e.saved r hr).trans ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> subst h <;> rfl
    · by_cases h : r = .rbp
      · subst h
        exact hbp3.trans hbp.symm
      · exact hsv r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h' | h' | h' | h' | h' | h' <;> simp_all)
  refine BytesAt.of_same (d := d) h fun i hi => hsc _ (hnsc _ (hso i ?_))
  rwa [List.length_replicate] at hi

end

end

#guard_axioms pad_frame
#guard_axioms pad_enter
#guard_axioms pad_chunk

end ProverX64V3Clmul.Shim.ProveExec
