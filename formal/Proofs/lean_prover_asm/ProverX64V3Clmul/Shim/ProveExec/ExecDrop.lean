module

public import ProverX64V3Clmul.Shim.ProveExec.CopyRelease
public import ProverX64V3Clmul.Shim.ProveExec.TraceDrop
import ProverX64V3Clmul.Shim.Drop.Trace.Caps
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Runtime.Ranges
import ProverAsm.Heavy

/-!
# The copy of the execution and its whole drop in `cpu::prove_execution` (x86-64)

`exec_drop`, directives 2624 to 2658: `memcpy` moves the 296 bytes of the source object to the frame's byte 480, and the run gives back every heap block that the
object owns (`execBlocks`): the memory's pages, the buffer of their `Vec`, the buffer of the `Vec` at byte 32, and the trace's blocks. All words are read from the
source object; the facts at 2632, 2645, 2650 and 2655 are derived.

The state at 2624 and the contracts of `memcpy` and `free` are hypotheses, with `DfKept`, which the trace's drop uses.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout

@[expose] public section

/-- **The heap blocks of the execution**, in the order the code gives them back: the pages `ps`, `N` bytes each; the buffer `b` of their `Vec`, `capP` pointers; the
buffer `b'` of the `Vec` at byte 32, `capR` words of 4 bytes; the trace's. A `Vec` with capacity zero owns none. -/
def execBlocks (ps : List (BitVec 64)) (N : Nat) (b : BitVec 64) (capP : Nat) (b' : BitVec 64) (capR : Nat) (tb : List (BitVec 64 × Nat)) :
    List (BitVec 64 × Nat) :=
  ps.map (fun p => (p, N)) ++ ((if capP = 0 then [] else [(b, 8 * capP)]) ++ ((if capR = 0 then [] else [(b', 4 * capR)]) ++ tb))

end

public section

theorem mem_foldl_erase {x : BitVec 64 × Nat} : ∀ {es l : List (BitVec 64 × Nat)}, x ∈ l → x ∉ es → x ∈ es.foldl List.erase l
  | [], _, h, _ => h
  | e :: es, l, h, hn => by
    rw [List.mem_cons, not_or] at hn
    exact mem_foldl_erase (es := es) ((List.mem_erase_of_ne hn.1).2 h) hn.2

section
variable [Host] {k kt S Sf N : Nat} {rt : Runtime} {σ : RtState} {st : MachineState} {src b b' : BitVec 64} {capP capR : Nat}

/-- **The copy and the whole drop of the execution** (2624 to 2658). A byte that is data memory, not the runtime's, off the stack, the frame and the object's blocks
is as it was, and not the runtime's at 2658. The frame's bytes from 8 on are as they were but for the word at 448, now the
source's word at 288, and the 296 bytes at 480. RBP is as it was. -/
theorem exec_drop (hp : NativeRustcX64.Placed peCode k) (hpT : NativeRustcX64.Placed ProverX64V3Clmul.Execute.TraceTraceTrace.code kt) (hdk : DfKept)
    (hcpy : MemcpySpec S) (hfree : FreeSpec rt S) (hfree' : FreeSpec rt Sf) (hS : Sf + 48 ≤ S)
    (hpc : st.pc = Host.addrOf (k + 2624)) (hF : FrameOk st.data) (hO : FrameOff σ st.data)
    (hrt : RtPre rt (S + 8) σ st.data) (hdf : st.data.df = false)
    (hs : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 192#64) 8 src.toNat) (hm : Mapped st.data.dmem src 296) (hn : NoWrap src 296)
    (ha : Apart (rspOf st.data) 2208 src 296) (hoff : ∀ q, InRange src 296 q → ¬ scratchRet st.data (S + 8) q ∧ ¬ σ.own q) {ps : List (BitVec 64)}
    (h0 : ProverAsm.Runtime.WordAt st.data.dmem (src + 0#64) 8 capP) (h8 : ProverAsm.Runtime.WordAt st.data.dmem (src + 8#64) 8 b.toNat)
    (h16 : ProverAsm.Runtime.WordAt st.data.dmem (src + 16#64) 8 ps.length) (hle : ps.length ≤ capP) (hcapP : capP < 2 ^ 64)
    (h32 : ProverAsm.Runtime.WordAt st.data.dmem (src + 32#64) 8 capR) (hcapR : capR < 2 ^ 64)
    (h40 : ProverAsm.Runtime.WordAt st.data.dmem (src + 40#64) 8 b'.toNat)
    (hw : ∀ j (hj : j < ps.length), ProverAsm.Runtime.WordAt st.data.dmem (b + BitVec.ofNat 64 (8 * j)) 8 ps[j].toNat)
    (hT : Drop.Trace.CapOk st.data.dmem (src + 56#64))
    (hnd : (execBlocks ps N b capP b' capR (traceBlocks st.data.dmem (src + 56#64))).Nodup)
    (hin : ∀ x ∈ execBlocks ps N b capP b' capR (traceBlocks st.data.dmem (src + 56#64)),
      x ∈ σ.live ∧ ∀ q, InRange x.1 x.2 q → ¬ scratchRet st.data (S + 8) q ∧ ¬ InRange (rspOf st.data) 2208 q) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 2658) ∧ rspOf s.data = rspOf st.data ∧ s.data.df = false ∧ FrameOk s.data ∧
      (∀ o, 8 ≤ o → o < 2208 → (o < 448 ∨ 456 ≤ o ∧ o < 480 ∨ 776 ≤ o) →
        s.data.dmem.get? (rspOf st.data + BitVec.ofNat 64 o) = st.data.dmem.get? (rspOf st.data + BitVec.ofNat 64 o)) ∧
      reg s.data .rbp = reg st.data .rbp ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 448#64) 8 (ProverAsm.Runtime.wordOf st.data.dmem (src + 288#64) 8) ∧
      ∃ σ', RtPre rt (S + 8) σ' s.data ∧ FrameOff σ' s.data ∧
        σ'.live = (execBlocks ps N b capP b' capR (traceBlocks st.data.dmem (src + 56#64))).foldl List.erase σ.live ∧
        ∀ q, (st.data.dmem.get? q).isSome → ¬ σ.own q → ¬ scratchRet st.data (S + 8) q → ¬ InRange (rspOf st.data) 2208 q →
          (∀ x ∈ execBlocks ps N b capP b' capR (traceBlocks st.data.dmem (src + 56#64)), ¬ InRange x.1 x.2 q) →
          s.data.dmem.get? q = st.data.dmem.get? q ∧ ¬ σ'.own q) st := by
  generalize htb : traceBlocks st.data.dmem (src + 56#64) = tb at *
  unfold execBlocks at *
  obtain ⟨ndP, nd1, dP⟩ := List.pairwise_append.1 hnd
  obtain ⟨ndB, nd2, dB⟩ := List.pairwise_append.1 nd1
  obtain ⟨ndR, ndT, dR⟩ := List.pairwise_append.1 nd2
  have inP : ∀ p ∈ ps, (p, N) ∈ ps.map (fun p => (p, N)) := fun p hp => List.mem_map.2 ⟨p, hp, rfl⟩
  have inB : capP ≠ 0 → (b, 8 * capP) ∈ (if capP = 0 then [] else [(b, 8 * capP)] : List (BitVec 64 × Nat)) := fun h => by
    rw [ite_eq_right h]
    exact List.mem_singleton_self _
  have inR : capR ≠ 0 → (b', 4 * capR) ∈ (if capR = 0 then [] else [(b', 4 * capR)] : List (BitVec 64 × Nat)) := fun h => by
    rw [ite_eq_right h]
    exact List.mem_singleton_self _
  have aP : ∀ x ∈ ps.map (fun p => (p, N)), _ := fun x hx => hin x (List.mem_append_left _ hx)
  have aB := fun h => hin _ (List.mem_append_right _ (List.mem_append_left _ (inB h)))
  have aR := fun h => hin _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (inR h))))
  have aT : ∀ x ∈ tb, _ := fun x hx => hin x (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hx)))
  have byte : ∀ {x : BitVec 64 × Nat}, x ∈ σ.live → ∀ q, InRange x.1 x.2 q → (st.data.dmem.get? q).isSome ∧ ¬ σ.own q := fun {x} hx q hq => by
    have eq : x.1 + BitVec.ofNat 64 (q - x.1).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have h1 := (hrt.2.2.1.2.2 x hx).1 _ hq
    have h2 := hrt.2.2.1.1 x hx _ hq
    rw [eq] at h1 h2
    exact ⟨h1, h2⟩
  -- the copy and the pages
  refine Eventually.bind (copy_release (cap := 8 * capP) (N := N) hp hpc hF hO hrt hdf hs hm hn ha hoff hcpy hfree ps h8 h16 (by omega) (by omega) hw
    (fun hne => List.nodup_cons.2 ⟨fun hx => dP _ hx _ (List.mem_append_left _ (inB ?_)) rfl, ndP⟩) (fun hne x hx => ?_))
    fun s1 ⟨pc1, r1, df1, bx1, by1, F1, fw1, kr1, w448, σ1, rt1, O1, l1, k1⟩ => ?_
  · have := List.length_pos_iff.2 hne
    omega
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact aB (by have := List.length_pos_iff.2 hne; omega)
    · exact aP x hx
  have w1 : ∀ {o v : Nat}, o + 8 ≤ 296 → ProverAsm.Runtime.WordAt st.data.dmem (src + BitVec.ofNat 64 o) 8 v →
      ProverAsm.Runtime.WordAt s1.data.dmem (rspOf s1.data + BitVec.ofNat 64 (480 + o)) 8 v := fun {o v} ho h => by
    have := copied_word by1 h ho
    rwa [BitVec.add_assoc, show (480#64 : BitVec 64) = BitVec.ofNat 64 480 from rfl, ← BitVec.ofNat_add, ← r1] at this
  have stk1 : ∀ {q}, scratchRet s1.data (S + 8) q ↔ scratchRet st.data (S + 8) q := by
    unfold scratchRet
    rw [r1]
  have nB : capP ≠ 0 → (b, 8 * capP) ∉ ps.map (fun p => (p, N)) := fun h hx => dP _ hx _ (List.mem_append_left _ (inB h)) rfl
  have nR : capR ≠ 0 → (b', 4 * capR) ∉ ps.map (fun p => (p, N)) := fun h hx => dP _ hx _ (List.mem_append_right _ (List.mem_append_left _ (inR h))) rfl
  -- the two buffers
  refine Eventually.bind (tail_free (cap := capP) (N := 8 * capP) (cap' := capR) (N' := 4 * capR) hp pc1 F1 O1 rt1 df1 (w1 (o := 0) (by decide) h0) hcapP bx1
    (w1 (o := 32) (by decide) h32) hcapR (w1 (o := 40) (by decide) h40)
    (fun h => ⟨by rw [l1]; exact mem_foldl_erase (aB h).1 (nB h), fun q hq => ⟨fun hx => ((aB h).2 q hq).1 (stk1.1 hx), by rw [r1]; exact ((aB h).2 q hq).2⟩⟩)
    (fun h => ⟨by rw [l1]; exact mem_foldl_erase (aR h).1 (nR h), fun q hq hx => ((aR h).2 q hq).1 (stk1.1 hx)⟩)
    (fun h h' e => dB _ (inB h) _ (List.mem_append_left _ (inR h')) e.symm) hfree) fun s2 ⟨pc2, r2, df2, g2, σ2, rt2, l2, k2⟩ => ?_
  have r2' : rspOf s2.data = rspOf st.data := r2.trans r1
  have stk2 : ∀ {q}, scratchRet s2.data (S + 8) q ↔ scratchRet st.data (S + 8) q := by
    unfold scratchRet
    rw [r2']
  -- a byte of the frame, from byte 8 on
  have fk : ∀ o, 8 ≤ o → o < 2208 → s2.data.dmem.get? (rspOf s1.data + BitVec.ofNat 64 o) = s1.data.dmem.get? (rspOf s1.data + BitVec.ofNat 64 o) ∧
      ¬ σ2.own (rspOf s1.data + BitVec.ofNat 64 o) := fun o ho1 ho2 => by
    have hq : InRange (rspOf s1.data) 2208 (rspOf s1.data + BitVec.ofNat 64 o) := ProverAsm.Runtime.inRange_add ho2
    have hq' : InRange (rspOf st.data) 2208 (rspOf s1.data + BitVec.ofNat 64 o) := by rw [← r1]; exact hq
    exact k2 _ (F1.1 o ho2) (O1.own _ hq) (frame_off_stack rt1.1 F1.2 ho1 ho2) (fun h hx => ((aB h).2 _ hx).2 hq') fun h hx => ((aR h).2 _ hx).2 hq'
  obtain ⟨F2, O2⟩ := frame_after F1 O1 r2 rt2 fk
  -- the trace's bytes
  have blk : ∀ x ∈ tb, ∀ q, InRange x.1 x.2 q → s2.data.dmem.get? q = st.data.dmem.get? q ∧ ¬ σ2.own q := fun x hx q hq => by
    obtain ⟨hl, ho⟩ := aT x hx
    obtain ⟨q1, q2⟩ := byte hl q hq
    obtain ⟨c1, c2⟩ := k1 q q1 q2 (ho q hq).1 (ho q hq).2 fun p hp hx' =>
      live_not_both hrt.2.2.1 (aP _ (inP p hp)).1 hl (dP _ (inP p hp) _ (List.mem_append_right _ (List.mem_append_right _ hx))) hx' hq
    obtain ⟨e1, e2⟩ := k2 q (by rw [c1]; exact q1) c2 (fun h => (ho q hq).1 (stk1.1 h))
      (fun h hx' => live_not_both hrt.2.2.1 (aB h).1 hl (dB _ (inB h) _ (List.mem_append_right _ hx)) hx' hq)
      fun h hx' => live_not_both hrt.2.2.1 (aR h).1 hl (dR _ (inR h) _ hx) hx' hq
    exact ⟨e1.trans c1, e2⟩
  have hhead : ∀ i < 224, s2.data.dmem.get? (rspOf s2.data + 536#64 + BitVec.ofNat 64 i) = st.data.dmem.get? (src + 56#64 + BitVec.ofNat 64 i) := fun i hi => by
    have hl : 56 + i < (NativeRustcX64.bytesOf st.data.dmem src 296).length := by
      simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]
      omega
    have h1 := by1 (56 + i) hl
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range] at h1
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hm (56 + i) (by omega))
    rw [hx, Option.getD_some] at h1
    have e1 : rspOf st.data + 480#64 + BitVec.ofNat 64 (56 + i) = rspOf s1.data + BitVec.ofNat 64 (536 + i) := by
      rw [r1, BitVec.add_assoc, show (480#64 : BitVec 64) = BitVec.ofNat 64 480 from rfl, ← BitVec.ofNat_add, show 480 + (56 + i) = 536 + i by omega]
    have e2 : rspOf s2.data + 536#64 + BitVec.ofNat 64 i = rspOf s1.data + BitVec.ofNat 64 (536 + i) := by
      rw [r2, BitVec.add_assoc, show (536#64 : BitVec 64) = BitVec.ofNat 64 536 from rfl, ← BitVec.ofNat_add]
    have e3 : src + 56#64 + BitVec.ofNat 64 i = src + BitVec.ofNat 64 (56 + i) := by
      rw [BitVec.add_assoc, show (56#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl, ← BitVec.ofNat_add]
    rw [e1] at h1
    rw [e2, e3, (fk (536 + i) (by omega) (by omega)).1, h1, hx]
  obtain ⟨T2, htb2⟩ := Drop.Trace.caps_moved (T' := rspOf s2.data + 536#64) hT hhead fun q hq => by
    obtain ⟨x, hx, hq⟩ := hq
    rw [htb] at hx
    exact (blk x hx q hq).1
  rw [htb] at htb2
  have l2' : ∀ x ∈ tb, x ∈ σ2.live := fun x hx => by
    have h1 : x ∈ σ1.live := by
      rw [l1]
      exact mem_foldl_erase (aT x hx).1 fun h => dP _ h _ (List.mem_append_right _ (List.mem_append_right _ hx)) rfl
    have h2 : x ∈ (if capP = 0 then σ1.live else σ1.live.erase (b, 8 * capP)) := by
      split
      · exact h1
      · rename_i h
        exact (List.mem_erase_of_ne fun e => dB _ (inB h) _ (List.mem_append_right _ hx) e.symm).2 h1
    rw [l2]
    split
    · exact h2
    · rename_i h
      exact (List.mem_erase_of_ne fun e => dR _ (inR h) _ hx e.symm).2 h2
  have hnw := hF.2
  unfold NoWrap at hnw
  have hR : Regions σ2 s2.data (S + 8) ((rspOf s2.data + 536#64, 224) :: tb) := by
    have hs1 := rt2.1.1
    have hst : NoWrap (rspOf s2.data - BitVec.ofNat 64 (S + 8)) (S + 8 + 8) := by
      unfold NoWrap
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := rt2.1.2.1
      omega
    have hTn : (rspOf s2.data + 536#64).toNat = (rspOf st.data).toNat + 536 := by
      rw [r2', BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hTw : NoWrap (rspOf s2.data + 536#64) 224 := by
      unfold NoWrap
      omega
    have hTf : ∀ q, InRange (rspOf s2.data + 536#64) 224 q → InRange (rspOf s2.data) 2208 q := fun q hq => by
      have h1 := (Runtime.inRange_iff hTw).1 hq
      rw [hTn] at h1
      refine (Runtime.inRange_iff F2.2).2 ?_
      rw [r2']
      omega
    have nw : ∀ x ∈ tb, NoWrap x.1 x.2 ∧ 0 < x.2 := fun x hx => by
      have := rt2.2.2.1.2.2 x (l2' x hx)
      exact ⟨this.2.1, this.2.2.2.2.1⟩
    refine ⟨fun r hr => ?_, List.pairwise_cons.2 ⟨fun x hx => ?_, ?_⟩⟩
    · rcases List.mem_cons.1 hr with rfl | hr
      · refine ⟨⟨hTw, ?_⟩, fun i hi => O2.own _ (hTf _ (ProverAsm.Runtime.inRange_add hi)), fun l hl i hi hx => O2.got l hl i hi (hTf _ hx)⟩
        unfold Apart
        rw [hTn, BitVec.toNat_sub, BitVec.toNat_ofNat, r2']
        rw [r2'] at hs1
        dsimp only
        omega
      · obtain ⟨hw1, hw2⟩ := nw r hr
        refine ⟨⟨hw1, Drop.apart_of_off hw1 hst hw2 (by omega) fun i hi hx => ?_⟩, fun i hi => rt2.2.2.1.1 r (l2' r hr) i hi, rt2.2.2.2.2.1.2.1 r (l2' r hr)⟩
        exact ((aT r hr).2 _ (ProverAsm.Runtime.inRange_add hi)).1 (stk2.1 hx)
    · obtain ⟨hw1, hw2⟩ := nw x hx
      refine Drop.apart_of_off hTw hw1 (Nat.succ_pos 223) hw2 fun i hi hx' => ?_
      dsimp only at hi hx'
      have : InRange (rspOf st.data) 2208 (rspOf s2.data + 536#64 + BitVec.ofNat 64 i) := by
        rw [← r2']
        exact hTf _ (ProverAsm.Runtime.inRange_add hi)
      exact ((aT x hx).2 _ hx').2 this
    · exact ndT.imp_of_mem fun hx hy hne => pairwise_of_mem (fun _ _ h => by unfold Apart at *; omega) rt2.2.2.1.2.1 (l2' _ hx) (l2' _ hy) hne
  -- the trace
  refine (trace_drop (S := S) hp hpT hdk hfree' hS pc2 F2 rt2 df2 T2 (by rw [htb2]; exact hR) (by rw [htb2]; exact l2')).mono
    fun s ⟨a1, a2, a3, a4, σ', a5, a6, a7⟩ => ?_
  rw [htb2] at a6 a7
  have fk3 : ∀ o, 8 ≤ o → o < 2208 → s.data.dmem.get? (rspOf s2.data + BitVec.ofNat 64 o) = s2.data.dmem.get? (rspOf s2.data + BitVec.ofNat 64 o) ∧
      ¬ σ'.own (rspOf s2.data + BitVec.ofNat 64 o) := fun o ho1 ho2 => by
    have hq : InRange (rspOf s2.data) 2208 (rspOf s2.data + BitVec.ofNat 64 o) := ProverAsm.Runtime.inRange_add ho2
    exact a7 _ (F2.1 o ho2) (O2.own _ hq) (frame_off_stack rt2.1 F2.2 ho1 ho2) fun ⟨x, hx, hx'⟩ => ((aT x hx).2 _ hx').2 (by rw [← r2']; exact hq)
  obtain ⟨F3, O3⟩ := frame_after F2 O2 a2 a5 fk3
  have hB : ∀ (c : Nat) (x : BitVec 64 × Nat) (l : List (BitVec 64 × Nat)), (if c = 0 then [] else [x]).foldl List.erase l = if c = 0 then l else l.erase x :=
    fun c x l => by split <;> rfl
  refine ⟨a1, a2.trans r2', a3, F3, fun o o1 o2 o3 => ?_, ((a4 .rbp (by simp)).trans (g2 .rbp (by simp))).trans kr1, w448.of_agree fun i hi => ?_, σ', a5, O3, ?_, fun q q1 q2 q3 q4 q5 => ?_⟩
  · have h3 := (fk3 o o1 o2).1
    rw [r2, (fk o o1 o2).1, r1, fw1 o o1 o2 o3] at h3
    exact h3
  · have h3 := (fk3 (448 + i) (by omega) (by omega)).1
    rw [r2, (fk (448 + i) (by omega) (by omega)).1, r1] at h3
    rw [show (448#64 : BitVec 64) = BitVec.ofNat 64 448 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h3
  · rw [a6, l2, l1, List.foldl_append, List.foldl_append, List.foldl_append, hB, hB]
  · obtain ⟨c1, c2⟩ := k1 q q1 q2 q3 q4 fun p hp => q5 _ (List.mem_append_left _ (inP p hp))
    obtain ⟨e1, e2⟩ := k2 q (by rw [c1]; exact q1) c2 (fun h => q3 (stk1.1 h)) (fun h => q5 _ (List.mem_append_right _ (List.mem_append_left _ (inB h))))
      fun h => q5 _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (inR h))))
    obtain ⟨f1, f2⟩ := a7 q (by rw [e1, c1]; exact q1) e2 (fun h => q3 (stk2.1 h)) fun ⟨x, hx, hx'⟩ =>
      q5 x (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hx))) hx'
    exact ⟨f1.trans (e1.trans c1), f2⟩

end

end

#guard_axioms exec_drop

end ProverX64V3Clmul.Shim.ProveExec
