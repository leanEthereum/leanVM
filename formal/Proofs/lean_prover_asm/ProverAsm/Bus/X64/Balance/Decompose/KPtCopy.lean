module

public import ProverAsm.Bus.X64.Balance.Decompose.KAlloc
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.StepS
import ProverAsm.Bus.X64.Balance.Forms.StepA
import ProverAsm.Bus.X64.Balance.Stops
import ProverAsm.Bus.X64.Balance.Edge
import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `prove_balance`'s jobs loop: the point copied

After `__rust_alloc` (`cJa s`), a null result goes to `handle_alloc_error` (5430), an allocation failure, a stop
(`cJa_walk`). Otherwise `memcpy` copies `ζ`'s first `κ` scalars into the new block (5297) and returns at `cJp s`:
the point's copy holds `ζ[..κ]` (`PtF`), or is dangling (`8`) at `κ = 0`. `cJa_copy`: `PJa s j` to `PJp s j`.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Commit.X64 (toNat_sub_ofNat unm_of_kept)

@[expose] public section

/-- **The point's copy** (ghost 147): dangling (`8`) at `κ = 0` (ghost 141), else `ζ`'s first `κ` scalars in a nonzero,
8-aligned buffer. -/
def PtF (r : List E × E × List E) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 141 = 0 ∧ g 147 = BitVec.ofNat 64 8) ∨
    (g 141 ≠ 0 ∧ g 147 ≠ 0 ∧ (g 147).toNat % 8 = 0 ∧ EsAt d.dmem (g 147) (r.2.2.take (g 141).toNat))

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)

/-- **The point copied**: `JmF`, the point's copy (`PtF`). -/
def JpF (s j : Nat) (r : List E × E × List E) (cs : List ColumnClaim) (L : List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  JmF m0 a s j r cs L g d ∧ PtF r g d

/-- **After `memcpy`** (`cJp s`): the point's copy's block among the written ones. -/
def PJp (s j : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSideG rt S σ0 m0 a s (fun r => jobsRun a r s j) claimsW jpW (sentJ a s j) (JpF m0 a s j)

end

/-- A block of the point's copy is one of the written blocks, the claims' or `L`'s. -/
theorem pt_mem {g : Nat → BitVec 64} {C L : List (BitVec 64 × Nat)} {x : BitVec 64 × Nat} (hx : x ∈ ptW g) :
    x ∈ jpW g ++ C ++ L :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))

/-- The jobs', the claims' blocks and `L` are among the written ones', the claims' and `L`. -/
theorem jcl_mem {g : Nat → BitVec 64} {C L : List (BitVec 64 × Nat)} {x : BitVec 64 × Nat}
    (hx : x ∈ jobsW g ++ C ++ L) : x ∈ jpW g ++ C ++ L := by
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
  · exact List.mem_append_right _ hx

/-- `n` bytes of `bs` copied from `src` to `dst`. -/
theorem bytesAt_copy {d d' : DataMem} {src dst : BitVec 64} {bs : List UInt8} {n : Nat} (hs : BytesAt d src bs)
    (hn : n ≤ bs.length) (h : BytesAt d' dst (NativeRustcX64.bytesOf d src n)) : BytesAt d' dst (bs.take n) := by
  intro i hi
  rw [List.length_take] at hi
  have hb := h i (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; omega)
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range] at hb
  rw [hb, hs i (by omega), Option.getD_some, List.getElem_take]

/-- The first `k` scalars' bytes. -/
theorem take_flatMap_toBytes : ∀ (xs : List E) (k : Nat),
    (xs.flatMap E.toBytes).take (24 * k) = (xs.take k).flatMap E.toBytes
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | x :: xs, k + 1 => by
    rw [List.flatMap_cons, List.take_succ_cons, List.flatMap_cons, List.take_append, E_toBytes_length,
      List.take_of_length_le (by rw [E_toBytes_length]; omega), show 24 * (k + 1) - 24 = 24 * k by omega,
      take_flatMap_toBytes xs k]

/-- `JaF` in a memory that agrees on the jobs', claims' blocks and `L`. -/
theorem JaF.frame [Kraken.Labels] {m0 : MachineData} {a : BalanceArgs} {s j : Nat} {r : List E × E × List E}
    {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d d' : MachineData}
    (hnw : ∀ x ∈ jpW g ++ claimsW g ++ L, NoWrap x.1 x.2)
    (hag : ∀ q, InBlk (jpW g ++ claimsW g ++ L) q → d'.dmem.get? q = d.dmem.get? q)
    (h : JaF m0 a s j r cs L g d) : JaF m0 a s j r cs L g d' :=
  have hsub : ∀ x ∈ jobsW g ++ claimsW g ++ L, x ∈ jpW g ++ claimsW g ++ L := fun _ hx => jcl_mem hx
  ⟨JmF.frame (fun x hx => hnw x (hsub x hx)) (fun q hq => hag q (InBlk.mono hsub hq)) h.1, h.2⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S Sm : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

omit [Host] in
theorem cJa_rs (s : Nat) : (cJa s).rs = c0.rs ++ [] := rfl

/-- **`memcpy` of the point** (5297): from `cJa s`, the copy nonnull, `ζ`'s first `κ` scalars into it, after the call
at `cJp s`; `PJa s j` to `PJp s j`. -/
theorem cJa_copy (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSm : Sm + fsz ≤ S) (hcpy : MemcpySpec Sm)
    {s j : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJa s) (PJa rt S σ0 m0 a s j) g st)
    {lf : Leaf} (hok : leafOk (cJa s) (.callTo (cbMc s)) lf = true) {st1 : MachineState}
    (hl : lf.Holds ((cJa s).envAt k g st.data) k st1) (hstop : lf.stop = .call "memcpy" 5298)
    (h147 : g 147 ≠ 0) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJp s)
      (PJp rt S σ0 m0 a s j) g' st2) st1 := by
  have hS : fsz ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  have hlf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  obtain ⟨-, -, -, hrsp⟩ := leafOk_call_low hok
  have hws : lf.S.mem = [⟨0, 0, 8, .retAddr⟩] := leafOk_call_ws (c := cbMc s) rfl hok
  have hσ := leafOk_call_sigma (c := cbMc s) rfl hok
  have hm := hl.1
  have h0 : (cJa s).rs[0]? = some (17, fsz + 72) := rfl
  have hrsp1 := call_rsp hA h0 hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hw : writesWithin lf.S [(0, 0, fsz)] = true := by unfold writesWithin; rw [hws]; decide
  have hP0 := hA.p.resolve_left h147
  have hP1 : PSideG rt S σ0 m0 a s (fun r => jobsRun a r s j) claimsW jpW (sentJ a s j) (JaF m0 a s j) g st1.data :=
    PSideG.leaf (C := claimsW) (W := jpW) (Q := JaF m0 a s j) h hS (s := s) (by omega)
      (fun _ _ _ _ _ _ hnw hk hq => JaF.frame hnw hk hq) hA hP0 h0 hm hw
  obtain ⟨hdf1, hin1, hag1, σ, hPI⟩ := id hP1
  have hPI0 := hPI
  obtain ⟨hrt1, hk01', w, beta, zeta, sp, bytes, hM, hDS, hDL, fs, cs, sp', bytes', L, hrun, hT, hWf, hB, hC, hF, hO,
    hq⟩ := hPI0
  have hk01 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  obtain ⟨hJm, h141, -, hal8⟩ := hq
  have hκ := JmF.kappa hJm
  have hpt : ptW g = [(g 147, 24 * (g 141).toNat)] := ptW_pos h141
  have hxW : (g 147, 24 * (g 141).toNat) ∈ jpW g ++ claimsW g ++ L := pt_mem (by rw [hpt]; exact List.mem_singleton_self _)
  obtain ⟨hpos, hnb, hlv⟩ := hB.2 _ hxW
  have hκ64 : 24 * (g 141).toNat < 2 ^ 64 := by have := hnb.2.1; unfold NoWrap at this; dsimp only at this; omega
  -- the arguments
  have hrdi : reg st1.data .rdi = g 147 :=
    (hm.regs .rdi (.var 147) (leafOk_call_arg hok (c := cbMc s) (by simp [cbMc]))).trans rfl
  have hrsi : reg st1.data .rsi = g 55 :=
    (hm.regs .rsi (.var 55) (leafOk_call_arg hok (c := cbMc s) (by simp [cbMc]))).trans rfl
  have hrdx : (reg st1.data .rdx).toNat = 24 * (g 141).toNat := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ (leafOk_call_arg hok (c := cbMc s) (v := ptBytes)
      (by simp [cbMc]))]
    exact ptBytes_eval hκ64
  -- `ζ`'s first `κ` scalars: none of the written blocks' bytes
  have hz := hDS.1
  have hzl : 24 * (g 141).toNat ≤ 24 * zeta.length := by have : (g 141).toNat ≤ zeta.length := hκ; omega
  have hznot : ∀ i < 24 * (g 141).toNat, ¬InBlk (ptW g) (g 55 + BitVec.ofNat 64 i) := fun i hi hb =>
    hWf.1 (g 55, 24 * zeta.length) List.mem_cons_self i (by omega)
      (InBlk.mono (fun _ hy => List.mem_append_left _ (List.mem_append_right _ hy)) hb)
  have hzmap : Mapped st1.data.dmem (g 55) (24 * zeta.length) := fun i hi => by
    rw [hz.2 i (by rw [length_flatMap_toBytes]; exact hi)]; rfl
  -- `memcpy`'s precondition
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sm ∧ st1.data.df = false := by
    refine ⟨⟨(callee_rtPreW (Sr := 0) h (by omega) hrsp1 hk01 hrt1).1, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      (callee_rtPreW h hSm hrsp1 hk01 hrt1).1, hdf1⟩
    · rw [hrdi, hrdx]; exact hnb.1
    · rw [hrsi, hrdx]; exact fun i hi => hzmap i (by omega)
    · rw [hrdi, hrdx]; exact hnb.2.1
    · rw [hrsi, hrdx]; have := hz.1; unfold NoWrap at this ⊢; omega
    · rw [hrdi, hrsi, hrdx]
      exact apart_of_split hpos hpos (P := InBlk (ptW g)) (fun i hi => by
        rw [hpt]; exact inBlk_of List.mem_cons_self hnb.2.1 hi) hznot
    · rw [hrdi, hrdx, hrsp1]
      exact apart_of_split hpos (by decide) (P := fun q => (widen a σ0).own q ∨ Unm m0 q)
        (fun i hi => (hnb.2.2 i hi).1) fun i hi => stack_srcW h (frame_scr h hS (by omega))
  have he : callEntry ((cJa s).envAt k g st.data) lf.stop = some (Kraken.Labels.label! "memcpy") := by
    rw [hstop]; rfl
  set G : BitVec 64 → Prop := InRange (g 147) (24 * (g 141).toNat) with hG
  have hGb : ∀ q, G q → InBlk (ptW g) q := fun q hq => by
    rw [hpt]; exact inBlk_of_inRegions (fun x hx => by simp at hx; rw [hx]; exact hnb.2.1)
      ⟨_, List.mem_singleton_self _, hq⟩
  have hGsrc : ∀ q, G q → (widen a σ0).own q ∨ Unm m0 q := fun q hq => (blk_byte hB (InBlk.mono
    (fun _ hy => pt_mem hy) (hGb q hq))).1
  refine (Balance.At2.callStep (Stp := fun _ => False) hA hok hl he
    (Qc := fun m m' => UpToScratch Sm MemcpyPost m m' ∧ m'.df = false)
    (fun m hm => (hcpy m hm).mono fun _ h => .inl h) hPc
    (Rc := fun q => σ.own q ∨ scratch st1.data Sm q ∨ InBlk (ptW g) q ∨ (st1.data.dmem.get? q).isNone)
    (H' := Hp σ0 m0) (P' := PJp rt S σ0 m0 a s j) (fun _ _ h => .inl h) fun st2 hq2 => ?_).mono
    fun _ h => h.elim (fun h => ⟨_, h⟩) False.elim
  obtain ⟨⟨⟨dm, ⟨-, hby, hso, hsav⟩, hsc⟩, hk2⟩, hdf2⟩ := hq2
  rw [hrdi, hrsi, hrdx] at hby
  rw [hrdi, hrdx] at hso
  -- the scratch stack and the copy: none of the runtime's
  have hscr : ∀ q, scratch st1.data Sm q → ¬σ.own q ∧ ¬G q := fun q hq =>
    have hs2 := (scratch_byte h hSm hrsp1 hq).2
    ⟨fun ho => stack_srcW h hs2 (hrt1.2.2 q ho), fun hg => stack_srcW h hs2 (hGsrc q hg)⟩
  have hsame : SameOutside st1.data.dmem st2.data.dmem (fun q => scratch st1.data Sm q ∨ G q) := fun q hq =>
    (hsc q fun h => hq (.inl h)).trans (hso q fun h => hq (.inr h))
  have hrt2 : RtAt rt (widen a σ0) m0 σ st2.data := hrt1.frame hsame hk2
    (fun q hq ho => hq.elim (fun hq => (hscr q hq).1 ho) fun hg => (blk_byte hB (InBlk.mono
      (fun _ hy => pt_mem hy) (hGb q hg))).2.1 ho)
    fun l hl i hi hq => hq.elim (fun hq => (pre_rt h).2.2.2.2.2 l hl i hi (scratch_byte h hSm hrsp1 hq).2)
      fun hg => got_srcW h hl hi (hGsrc _ hg)
  have hpost : RtPost rt Sm σ σ G st1.data st2.data :=
    ⟨⟨hsav.1, hk2⟩, hrt2.1, hrt2.2.1.1, fun q hq => hsame q fun hc => hq (hc.elim (fun h => .inr (.inl h))
      fun h => .inr (.inr (.inl h))), fun _ h => .inl h, hrt2.2.1.2⟩
  have hcall := rt_call_eff_mixW (B := cJp s) (g' := (cbMc s).ghosts (cJa s) lf.S ((cJa s).envAt k g st.data) st2.data)
    (p := 7) h hSm hA h0 hrsp1 hk1 hrt1 hpost (Gx := InBlk (ptW g)) (clim := []) (fun q hq => .inr (hGb q hq))
    (fun q hq => (blk_byte hB (InBlk.mono (fun _ hy => pt_mem hy) hq)).1)
    (fun r b' n hr t ht hc => by
      obtain ⟨hm0, hno', -, -⟩ := jcut_bytes h hS (cJa_rs s) rfl rfl hA hr t ht
      exact not_srcW hm0 (fun ho => hno' (.inl ho)) (fun hp => hno' (.inr hp))
        (blk_byte hB (InBlk.mono (fun _ hy => pt_mem hy) hc)).1)
    (fun r b' n hr t ht => by
      obtain ⟨hm0, hno', -, hsc'⟩ := jcut_bytes h hS (cJa_rs s) rfl rfl hA hr t ht
      exact ⟨entry_not_ownW hrt1 hm0 (fun ho => hno' (.inl ho)) (fun hp => hno' (.inr hp)), hsc'⟩)
  have gv : (cbMc s).ghosts (cJa s) lf.S ((cJa s).envAt k g st.data) st2.data = g := by
    funext i
    show gC (sigmaOf (cJa s) (cbMc s).B lf.S (exOf (cbMc s).res (cbMc s).resM)) (cbMc s).res (cbMc s).resM _ _ i = _
    rw [hσ]
    rfl
  rw [gv] at hcall ⊢
  refine ⟨hcall, fun q hq => by simp [cbMc] at hq,
    fresh2_none (by show (cJp s).rs.length ≤ 7; rw [show (cJp s).rs = c0.rs ++ [] from rfl, c0_rs]; decide),
    fun q hq => by simp [cbMc, cJp, jCut] at hq, fun q hq => alignD_ok h hS (region0 (c := cJp s) rfl
      (base17 hA)) q hq, ?_⟩
  -- the side's facts: the copy's bytes written
  have hXW : ∀ x ∈ ptW g, x ∈ jpW g ++ claimsW g := fun _ hx => List.mem_append_left _ (List.mem_append_right _ hx)
  have hBWC : (jpW g ++ claimsW g).Nodup := nodup_of_apart (hB.1.sublist (List.sublist_append_left _ _))
    fun x hx => (hB.2 x (List.mem_append_left _ hx)).1
  refine PSideG.call h hSm (by omega) hPI hin1 hag1 hdf2 hrsp1 hpost (X := ptW g) (W' := jpW) (C' := claimsW)
    hXW (fun q hq => .inr (hGb q hq)) (fun q hq _ => hGb q hq) (fun x hx _ => hx) hBWC ?_ (fun _ _ _ _ _ => rfl) ?_ ?_
  · intro x hx
    by_cases hxX : x ∈ ptW g
    · obtain ⟨hp, hnbx, hl'⟩ := hB.2 x (List.mem_append_left _ hx)
      exact .inr ⟨hp, hl', fun i hi => .inr (.inr (inBlk_of hxX hnbx.2.1 hi))⟩
    · exact .inl ⟨hx, hxX⟩
  · intro cs L hB' hK hC'
    have hB'' : Blocks (widen a σ0) m0 σ st1.data (jobsW g ++ ptW g ++ (claimsW g ++ L)) := by
      have : jpW g ++ claimsW g ++ L = jobsW g ++ ptW g ++ (claimsW g ++ L) := by simp [jpW]
      rw [← this]; exact hB'
    have hsubW : ∀ x ∈ ptW g, x ∈ jobsW g ++ ptW g := fun x hx => List.mem_append_right _ hx
    exact ClaimsInP.keep hB'.right_mid.nw (fun q hq => hK q (by rw [List.append_assoc]; exact hq.right)
      fun hx => hB''.not_left (W := jobsW g ++ ptW g) hq (InBlk.mono hsubW hx))
      (fun _ h => List.mem_append_right _ h) hC'
  · intro r cs L hDS' hB' hK hq'
    have hB'' : Blocks (widen a σ0) m0 σ st1.data (ptW g ++ (jobsW g ++ claimsW g ++ L)) := hB'.perm
      (List.perm_iff_count.mpr fun _ => by simp only [jpW, List.count_append]; omega)
    have hKx : ∀ q, InBlk (jobsW g ++ claimsW g ++ L) q → st2.data.dmem.get? q = st1.data.dmem.get? q :=
      fun q hq => hK q (InBlk.mono (fun _ hy => jcl_mem hy) hq)
        (hB''.not_left hq)
    obtain ⟨hJm', h141', h147', hal'⟩ := hq'
    refine ⟨JmF.frame (fun x hx => hB''.right.nw x hx) hKx hJm', .inr ⟨h141', h147', hal', ?_, ?_⟩⟩
    · have hκ' := JmF.kappa hJm'
      rw [List.length_take, Nat.min_eq_left hκ']
      exact hnb.2.1
    · have hz' := hDS'.1
      have hκ' := JmF.kappa hJm'
      rw [← take_flatMap_toBytes]
      intro i hi
      have hi' : i < 24 * (g 141).toNat := by
        rw [List.length_take, length_flatMap_toBytes] at hi; omega
      have hin : G (g 147 + BitVec.ofNat 64 i) := inRange_off hi'
      rw [hsc _ fun hs => (hscr _ hs).2 hin]
      exact bytesAt_copy hz'.2 (by rw [length_flatMap_toBytes]; omega) hby i hi

end

end

end ProverAsm.Bus.X64.Balance.Decompose
