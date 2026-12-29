module

public import ProverX64V3Clmul.Shim.P04.MemoryStatement
public import ProverX64V3Clmul.Shim.P04.Pad
import ProverAsm.Heavy

/-!
# P.04's calls of the C library from `cpu::prove_execution`

- `p04_powersAlloc`: `P04PowersAlloc` (`malloc`, directive 186);
- `p04_paddingZero`: `P04PaddingZero` (`memset` through RBP, 1225), from the walk of `Pad.lean`;
- `p04_buildCopy`: `P04BuildCopy` (`memcpy`, 2631), from `build_copy` for any length of at least one byte;
- `p04_pagesFree`: `P04PagesFree` (`free` through R12, 2642, in the pages' loop);
- `p04_memory`: `P04Memory`, the four together.
-/

namespace ProverX64V3Clmul.Shim.P04

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime Wave0.Runtime
open ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Shim.Drop (apart_of_off)

public section

section
variable [Host] {k S : Nat} {rt : Runtime} {σ : RtState} {st : MachineState}

theorem Edge.callEdge {i : Nat} {l : Label} {c : MachineState} (e : Edge k i l st.data c) (hdf : st.data.df = false) :
    CallEdge k (i + 1) l st c := ⟨e.pc, e.rsp, e.ret, e.df.trans hdf⟩

/-- **The target**: `g_powers`' allocation. -/
theorem p04_powersAlloc (rt : Runtime) (S : Nat) : P04PowersAlloc rt S := by
  intro k σ st a hp hpc n hrt _ hdf _ hn _ hrdi hspec
  refine step1_mono (got_edge (l := "malloc") hp (by decide) (by decide +kernel) malloc_ok hrt hpc) fun c e => ?_
  have hc : (reg c.data .rdi).toNat = 8 * n := (congrArg BitVec.toNat (e.args .rdi (by simp))).trans hrdi
  refine ⟨e.callEdge hdf, e.rtPre hrt, hc, ?_⟩
  refine (e.ret_of (hspec σ) ⟨e.rtPre hrt, by omega, e.df.trans hdf⟩).mono fun s ⟨h1, h2, ⟨σ', h3⟩, h4⟩ =>
    ⟨h1, h2, h4, σ', ?_⟩
  rwa [hc] at h3

/-- **The copy after the build** (`memcpy`, 2631), of at least one byte. -/
theorem build_copy (hp : NativeRustcX64.Placed pe k) (hpc : st.pc = Host.addrOf (k + 2631))
    (hrt : RtPre rt (S + 8) σ st.data) (hdf : st.data.df = false) (hn : 0 < (reg st.data .rdx).toNat)
    (hmd : Mapped st.data.dmem (reg st.data .rdi) (reg st.data .rdx).toNat)
    (hms : Mapped st.data.dmem (reg st.data .rsi) (reg st.data .rdx).toNat)
    (hwd : NoWrap (reg st.data .rdi) (reg st.data .rdx).toNat)
    (hws : NoWrap (reg st.data .rsi) (reg st.data .rdx).toNat)
    (hap : Apart (reg st.data .rdi) (reg st.data .rdx).toNat (reg st.data .rsi) (reg st.data .rdx).toNat)
    (hoff : ∀ q, InRange (reg st.data .rdi) (reg st.data .rdx).toNat q ∨
      InRange (reg st.data .rsi) (reg st.data .rdx).toNat q → ¬ scratchRet st.data (S + 8) q ∧ ¬ σ.own q)
    (hspec : MemcpySpec S) :
    step1 Host.exe st (fun callee =>
      CallEdge k 2632 "memcpy" st callee ∧ StackOk callee.data S ∧ MemcpyPre callee.data ∧
      reg callee.data .rdi = reg st.data .rdi ∧ reg callee.data .rsi = reg st.data .rsi ∧
      (reg callee.data .rdx).toNat = (reg st.data .rdx).toNat ∧
      Eventually (step1 Host.exe) (fun st' =>
        st'.pc = Host.addrOf (k + 2632) ∧ rspOf st'.data = rspOf st.data ∧ st'.data.df = false ∧
        reg st'.data .rax = reg st.data .rdi ∧
        BytesAt st'.data.dmem (reg st.data .rdi)
          (NativeRustcX64.bytesOf st.data.dmem (reg st.data .rsi) (reg st.data .rdx).toNat) ∧
        UpToScratch S MemcpyPost callee.data st'.data) callee) := by
  refine step1_mono (got_edge (l := "memcpy") hp (by decide) (by decide +kernel) memcpy_ok hrt hpc) fun c e => ?_
  have hs := hrt.1
  have ed : reg c.data .rdi = reg st.data .rdi := e.args .rdi (by simp)
  have es : reg c.data .rsi = reg st.data .rsi := e.args .rsi (by simp)
  have en : reg c.data .rdx = reg st.data .rdx := e.args .rdx (by simp)
  have hlt := (reg st.data .rdx).isLt
  have od : ∀ i < (reg st.data .rdx).toNat, ¬ scratchRet st.data (S + 8) (reg st.data .rdi + BitVec.ofNat 64 i) :=
    fun i hi => (hoff _ (.inl (inRange_add hlt hi))).1
  have os : ∀ i < (reg st.data .rdx).toNat, ¬ scratchRet st.data (S + 8) (reg st.data .rsi + BitVec.ofNat 64 i) :=
    fun i hi => (hoff _ (.inr (inRange_add hlt hi))).1
  have hpre : MemcpyPre c.data := by
    unfold MemcpyPre
    rw [ed, es, en, e.rsp]
    exact ⟨StackOk.mono (e.stack hs) (Nat.zero_le _), fun i hi => e.kept _ (hmd i hi), fun i hi => e.kept _ (hms i hi),
      hwd, hws, hap, slot_apart hs hn hwd od⟩
  refine ⟨e.callEdge hdf, e.stack hs, hpre, ed, es, by rw [en], ?_⟩
  refine (e.ret_of hspec ⟨hpre, e.stack hs, e.df.trans hdf⟩).mono fun s ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h4, ?_, ?_, h3⟩
  · obtain ⟨⟨d, h, -⟩, -⟩ := h3
    exact h.1.trans ed
  · obtain ⟨⟨d, ⟨-, h, -⟩, hsc⟩, -⟩ := h3
    simp only [ed, es, en] at h
    rw [bytesOf_congr fun i hi => e.get hs (os i hi)] at h
    refine BytesAt.of_same h fun i hi => hsc _ fun hx => ?_
    rw [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
    refine od i hi (e.scratch_in hs ?_)
    unfold scratch InRange at hx
    unfold scratchRet InRange
    omega

/-- **A page's release** (`free`, 2642): the call of the pages' loop, with `free`'s address in R12. -/
theorem page_free {n : Nat} (hp : NativeRustcX64.Placed pe k) (hpc : st.pc = Host.addrOf (k + 2642))
    (hrt : RtPre rt (S + 8) σ st.data) (hdf : st.data.df = false) (h12 : reg st.data .r12 = addrOf "free")
    (hl : (reg st.data .rdi, n) ∈ σ.live) (hm : Mapped st.data.dmem (reg st.data .rdi) n)
    (hw : NoWrap (reg st.data .rdi) n)
    (hoff : ∀ q, InRange (reg st.data .rdi) n q → ¬ scratchRet st.data (S + 8) q) (hspec : FreeSpec rt S) :
    step1 Host.exe st (fun callee =>
      CallEdge k 2643 "free" st callee ∧ reg callee.data .rdi = reg st.data .rdi ∧ FreePre rt S σ n callee.data ∧
      Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 2643) ∧
        rspOf st'.data = rspOf st.data ∧ st'.data.df = false ∧ FreePost rt S σ n callee.data st'.data) callee) := by
  refine step1_mono (reg_edge hp free_ok hrt.1 h12 hpc) fun c e => ?_
  have ed : reg c.data .rdi = reg st.data .rdi := e.args .rdi (by simp)
  have hlt : n < 2 ^ 64 := by have := (hrt.2.2.1.2.2 _ hl).2.2.2.1; simp only at this; omega
  have hpre : FreePre rt S σ n c.data := by
    refine ⟨e.rtPre hrt, .inr ?_⟩
    rw [ed]
    exact ⟨hl, fun i hi => e.kept _ (hm i hi), hw, fun i hi hx =>
      hoff _ (inRange_add hlt hi) (e.scratch_in hrt.1 hx)⟩
  exact ⟨e.callEdge hdf, ed, hpre, (e.ret_of (hspec σ n) ⟨hpre, e.df.trans hdf⟩).mono fun s ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, h4, h3⟩⟩

/-- **The target**: the copy of the 296 bytes after the build. -/
theorem p04_buildCopy (rt : Runtime) (S : Nat) : P04BuildCopy rt S := by
  intro k σ st hp hpc dst src n hdx hrt _ hdf hmd hms hwd hws hap hoff hspec
  have h := build_copy (S := S) hp hpc hrt hdf (by rw [hdx]; decide)
  rw [hdx] at h
  exact h hmd hms hwd hws hap hoff hspec

/-- **The target**: a page's release. -/
theorem p04_pagesFree (rt : Runtime) (S : Nat) : P04PagesFree rt S := by
  intro k σ st n hp hpc h12 p hrt _ hdf _ hl hm hw hoff hspec
  exact page_free hp hpc hrt hdf h12 hl hm hw hoff hspec

end

/-- **The pad tail's zeros on the inline path.** -/
theorem p04_paddingZero [Host] (rt : Runtime) (S : Nat) : P04PaddingZero rt S := by
  intro k σ st base n t hp hpc hrt h16 hdf hb hw hn _ hs _ h14 h15 hbp ht hmap hnw hoff hspec dst size
  have hst := hrt.1
  have hnw' : 8 * n ≤ 2 ^ 64 := by unfold NoWrap at hnw; omega
  have h15' : reg st.data .r15 = BitVec.ofNat 64 t := by rw [← h15, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine Eventually.bind (pad_head (t := t) hp hpc h16 hdf hw hn (by omega) hs h14 h15' hbp) fun s1 ⟨I1, hpc1⟩ => ?_
  refine Eventually.bind (pad_div hp (by omega) ht I1 hpc1) fun s2 ⟨I2, hpc2⟩ => ?_
  refine Eventually.bind (pad_args hp hnw' ht h16 hb I2 hpc2) fun s3 ⟨hpc3, hd, hdf3, hr3, hbp3, hdi, hsi, hdx⟩ => ?_
  have hst3 : StackOk s3.data (S + 8) := StackOk.of_same hst hr3 (by rw [hd]; exact fun _ h => h)
  refine .step _ _ (reg_edge hp memset_ok hst3 hbp3 hpc3) fun c e => .done _ ?_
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
    (hoff _ (hin i hi)).1 (by unfold scratchRet at hx ⊢; rwa [hr3] at hx)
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
  refine ⟨⟨e.pc, by rw [e.rsp, hr3], e.ret, e.df.trans hdf3⟩, e.stack hst3, hpre, ed, by rw [es]; rfl, en, ?_⟩
  refine (e.ret_of hspec ⟨hpre, e.stack hst3, e.df.trans hdf3⟩).mono fun s ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2.trans hr3, h4, ?_, h3⟩
  obtain ⟨⟨d, ⟨-, h, -⟩, hsc⟩, -⟩ := h3
  simp only [ed, es, en] at h
  refine BytesAt.of_same (d := d) h fun i hi => hsc _ fun hx => ?_
  rw [List.length_replicate] at hi
  refine hso i hi (e.scratch_in hst3 ?_)
  unfold scratch InRange at hx
  unfold scratchRet InRange
  omega

/-- **P.04, the memory**: `P04Memory`. -/
theorem p04_memory [Host] (rt : Runtime) (S : Nat) : P04Memory rt S :=
  ⟨p04_powersAlloc rt S, p04_paddingZero rt S, p04_buildCopy rt S, p04_pagesFree rt S⟩

end

#guard_axioms p04_powersAlloc
#guard_axioms p04_paddingZero
#guard_axioms p04_buildCopy
#guard_axioms p04_pagesFree
#guard_axioms p04_memory

end ProverX64V3Clmul.Shim.P04
