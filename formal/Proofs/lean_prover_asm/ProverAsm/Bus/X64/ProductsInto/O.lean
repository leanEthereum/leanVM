module

public import ProverAsm.Heavy
public import ProverAsm.Bus.X64.ProductsInto.Facts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.ProductsInto.Facts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProductsInto

/-!
# `gkr::products_into`: the vertical loop's head

`o_step`: the block's transpose into the local area at 448 (`trBytes`, the eight groups of the
block as `F192x8`s), then `memcpy` of its 1536 bytes to 1984 (`MemcpySpec`), to `mc`.
-/

namespace ProverAsm.Bus.X64.ProductsInto

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Coarsen
open ProverX64V3Clmul.Bus.GkrProductsInto

set_option Elab.async false

@[expose] public section

sym_walk wO := run code (jumpTable code) cuts o.i o.S

/-- The transpose: byte `q` at local `448` is byte `q % 8` of the block's input word `tOff (q / 8)`
(region 5). -/
theorem wO_tr : (List.range 1536).all (fun q => decide
    (findWrite 3 (448 + q) wO.S0.mem = some (.load 5 (tOff (q / 8)) 8, q % 8))) = true := by
  heavy_decide

section
variable [Host] {k S Sm : Nat} {cur : List E} {m0 : MachineData}

/-- The transpose's bytes at the call. -/
theorem tr_at (hpre : PIPre S cur m0) (hS : 3704 ≤ S) {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hout cur m0) o (Po S cur m0) g st)
    (hm : Match (o.envAt k g st.data) wO.S0 st1.data) :
    BytesAt st1.data.dmem (g 20 + BitVec.ofNat 64 448) (trBytes cur (g 22).toNat) := by
  have hP := hA.p
  obtain ⟨-, -, -, h3, -⟩ := regions_base (k := k) (c := o) rfl g st.data
  have hB := hP.blk
  obtain ⟨-, -, -, hnot⟩ := input_part hpre (by omega) (o := 1536 * (g 22).toNat) (n := 1536)
    (by decide) (by omega)
  have hes := (pre_parts hpre).2.2.2.2.1.2
  refine bytesAt_of_get? fun q hq => ?_
  rw [trBytes_length] at hq
  rw [addr_add, hm.mem 3 (g 20) 3584 h3 (448 + q) (by omega), trBytes_getElem? cur hB hq]
  have hw := of_decide_eq_true (List.all_eq_true.mp wO_tr q (List.mem_range.mpr hq))
  have hy : tOff (q / 8) + q % 8 < 1536 := by unfold tOff; omega
  unfold memByte
  rw [hw]
  show some (byteOf ((o.envAt k g st.data).load 5 (tOff (q / 8)) 8) (q % 8)) = _
  rw [byteOf_load (by omega) le_rfl, show (o.envAt k g st.data).base 5 = g 24 from rfl, hP.inb,
    show (o.envAt k g st.data).mem0 = st.data.dmem from rfl,
    hP.mem _ (hnot _ hy).1, addr_add, BytesAt.get? hes (by
      rw [flatMap_length_uniform _ E.toBytes_length]; omega), ← Nat.add_assoc]
  have hl : 1536 * (g 22).toNat + tOff (q / 8) + q % 8 < (cur.flatMap E.toBytes).length := by
    rw [flatMap_length_uniform _ E.toBytes_length]; omega
  rw [List.getElem?_eq_getElem hl]
  rfl

/-- `memcpy`'s footprint below the local area: the stack below the frame. -/
theorem below_loc (hpre : PIPre S cur m0) (hS : 3704 ≤ S) (hSm : Sm + 3704 ≤ S) {l : BitVec 64}
    (hl : LocOk m0 l) {d : MachineData} (hrsp : rspOf d = l - BitVec.ofNat 64 8) {a : BitVec 64}
    (h : scratch d Sm a) : (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < l.toNat - 8 := by
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hl
  obtain ⟨-, -, hl3⟩ := id hl
  have hsf := stack_facts hpre
  have l8 : (l - BitVec.ofNat 64 8).toNat = l.toNat - 8 := rsp_sub (by omega)
  unfold scratch at h
  rw [hrsp] at h
  have e : (l - BitVec.ofNat 64 8 - BitVec.ofNat 64 Sm).toNat = l.toNat - 8 - Sm := by
    rw [rsp_sub (by rw [l8]; omega), l8]
  rw [inRange_iff (by rw [e]; omega), e] at h
  omega

/-- **The vertical loop's head**: the transpose, then `memcpy`, to `mc`. -/
theorem o_step (hp : Placed code k) (hpre : PIPre S cur m0) (hS : 3704 ≤ S) (hcpy : MemcpySpec Sm)
    (hSm : Sm + 3704 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hout cur m0) o (Po S cur m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 48 (Out S m0) (Hout cur m0) mc (Pmc S cur m0) g' st') st := by
  have hP := hA.p
  have hB := hP.toBase
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wO ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨h0, h1, h2, h3, h4⟩ := regions_base (k := k) (c := o) rfl g st.data
  have h5 : (o.envAt k g st.data).regions[5]? = some (g 24, 1536) := rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hsf := stack_facts hpre
  have h48 := rsp_sub_toNat hpre (n := 48) (by omega)
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hA.fixed.base_eq
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hB.loc
  obtain ⟨-, -, hl3⟩ := id hB.loc
  have l8 : (g 20 - BitVec.ofNat 64 8).toNat = (g 20).toNat - 8 := rsp_sub (by omega)
  have h19 := g19_of hA rfl rfl
  have htal := (tbl_parts hpre).2.2.2
  -- the call's registers
  have hrdi : reg st1.data .rdi = g 20 + BitVec.ofNat 64 1984 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 3 1984) rfl]
    show (o.envAt k g st.data).base 3 + BitVec.ofInt 64 1984 = _
    rw [Env.base_eq h3]; rfl
  have hrsi : reg st1.data .rsi = g 20 + BitVec.ofNat 64 448 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.ptr 3 448) rfl]
    show (o.envAt k g st.data).base 3 + BitVec.ofInt 64 448 = _
    rw [Env.base_eq h3]; rfl
  have hrdx : (reg st1.data .rdx).toNat = 1536 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.lit 1536) rfl]; rfl
  have hrsp : rspOf st1.data = g 20 - BitVec.ofNat 64 8 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 3 (-8)) rfl,
      alias_ret (k := k) (c := o) (g := g) rfl hB.ret st.data, Env.base_eq h4, hB.ret,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have e1984 : (g 20 + BitVec.ofNat 64 1984).toNat = (g 20).toNat + 1984 :=
    toNat_add_ofNat _ _ (by omega)
  have e448 : (g 20 + BitVec.ofNat 64 448).toNat = (g 20).toNat + 448 :=
    toNat_add_ofNat _ _ (by omega)
  have hloc : ∀ o' < 3584, (st1.data.dmem.get? (g 20 + BitVec.ofNat 64 o')).isSome := fun o' ho =>
    hk1 _ (hA.wf.mapped 3 (g 20) 3584 h3 o' ho)
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sm ∧ st1.data.df = false := by
    refine ⟨⟨stackOk_below hpre hk0 (n := 0) (by rw [hrsp, l8]; omega) (by rw [hrsp, l8]; omega), ?_, ?_, ?_, ?_,
      ?_, ?_⟩, stackOk_below hpre hk0 (n := Sm) (by rw [hrsp, l8]; omega) (by rw [hrsp, l8]; omega),
      (hm.df).trans hB.df⟩
    · show Mapped _ (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hrdi, hrdx]
      intro i hi; rw [addr_add]; exact hloc _ (by omega)
    · show Mapped _ (reg st1.data .rsi) (reg st1.data .rdx).toNat
      rw [hrsi, hrdx]
      intro i hi; rw [addr_add]; exact hloc _ (by omega)
    · show NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hrdi, hrdx]; unfold NoWrap; rw [e1984]; omega
    · show NoWrap (reg st1.data .rsi) (reg st1.data .rdx).toNat
      rw [hrsi, hrdx]; unfold NoWrap; rw [e448]; omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (reg st1.data .rsi) (reg st1.data .rdx).toNat
      rw [hrdi, hrsi, hrdx]; unfold Apart; rw [e1984, e448]; omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
      rw [hrdi, hrsp, hrdx]; unfold Apart; rw [e1984, l8]; omega
  have hsc : ∀ {a : BitVec 64}, scratch st1.data Sm a →
      (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (g 20).toNat - 8 :=
    fun h => below_loc hpre hS hSm hB.loc hrsp h
  have hdst : ∀ {a : BitVec 64}, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat a →
      (g 20).toNat + 1984 ≤ a.toNat ∧ a.toNat < (g 20).toNat + 3520 := fun h => by
    rw [hrdi, hrdx, inRange_iff (by omega), e1984] at h; omega
  have hM1 : Mem S cur m0 st1.data := mem_dirty hpre hS rfl hA hB hm (by decide +kernel)
  have hs1 := same_dirty hpre hS rfl hA hB hm (by decide +kernel)
  have htr := tr_at hpre hS hA hm
  refine Eventually.mono (At2.call hA hm hpc hcpy hPc rfl (B := mc) (H' := Hout cur m0)
    (P' := Pmc S cur m0) (σ := []) (res := []) (resM := []) (p := 5) (lim := dirtyB)
    (clim := [(3, 1984, 3520)]) (cp := []) (Rc := scratch st1.data Sm) (by decide +kernel)
    fun st2 hq => ?_) fun st2 h => ⟨_, h⟩
  obtain ⟨⟨⟨dm, ⟨-, hbytes, hso, hsaved⟩, hscr⟩, hkept⟩, hdf2⟩ := hq
  -- what changed: the destination and `memcpy`'s scratch
  have hch : ∀ a, ¬InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat a → ¬scratch st1.data Sm a →
      st2.data.dmem.get? a = st1.data.dmem.get? a := fun a h1 h2 => by
    rw [hscr a h2, hso a h1]
  have hscr0 : ∀ a, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat a ∨ scratch st1.data Sm a →
      scratch m0 S a := fun a h => (scratch_iff hpre).mpr (by
    rcases h with h | h
    · have := hdst h; omega
    · have := hsc h; omega)
  have hs2 : SameOutside st.data.dmem st2.data.dmem (scratch m0 S) := fun a ha => by
    rw [hch a (fun h => ha (hscr0 a (.inl h))) (fun h => ha (hscr0 a (.inr h))), hs1 a ha]
  have hg : ∀ j, gC [] [] [] (o.envAt k g st.data) st2.data j = g j := fun _ => rfl
  refine ⟨⟨fun a ha => hch a (fun h => ha (.inl ⟨_, List.mem_singleton_self _, g 20, 3584, h3,
      (hdst h).1, (hdst h).2⟩)) (fun h => ha (.inr (.inl h))),
    fun a h => .inl ((Out_iff hpre (by omega)).mpr (by have := hsc h; omega)), fun r b n hr i hi h => ?_,
    hkept, hsaved.1⟩, (fun c hc => by cases hc), fresh2_none (by decide), ?_, ?_, ?_, ?_⟩
  · -- `memcpy`'s scratch misses `o`'s regions
    have hs := hsc h
    match r, hr with
    | 0, hr =>
      rw [h0] at hr; cases hr
      rw [toNat_add_ofNat _ _ (by rw [h17, h48]; omega), h17, h48] at hs; omega
    | 1, hr =>
      rw [h1] at hr; cases hr
      obtain ⟨hgn, hga, -, -⟩ := got_facts hpre
      have h18 : g 18 = gotAddr "memcpy" := by rw [← Env.base_eq h1]; exact hA.m.labels _ 1 rfl
      rw [h18] at hs
      unfold NoWrap at hgn; unfold Apart at hga; rw [rsp_sub_toNat hpre le_rfl] at hga
      rw [toNat_add_ofNat _ _ (by omega)] at hs; omega
    | 2, hr =>
      rw [h2] at hr; cases hr
      obtain ⟨htn, hta, -, -⟩ := tbl_parts hpre
      rw [h19] at hs
      unfold NoWrap at htn; unfold Apart at hta; rw [rsp_sub_toNat hpre le_rfl] at hta
      rw [toNat_add_ofNat _ _ (by omega)] at hs; omega
    | 3, hr =>
      rw [h3] at hr; cases hr
      rw [toNat_add_ofNat _ _ (by omega)] at hs; omega
    | 4, hr =>
      rw [h4] at hr; cases hr
      rw [hB.ret, toNat_add_ofNat _ _ (by rw [l8]; omega), l8] at hs; omega
    | 5, hr =>
      rw [h5] at hr; cases hr
      obtain ⟨-, hnw, hap, -⟩ := input_part hpre (by omega) (o := 1536 * (g 22).toNat) (n := 1536)
        (by decide) (by have := hP.blk; omega)
      rw [hP.inb] at hs
      unfold NoWrap at hnw; unfold Apart at hap; rw [rsp_sub_toNat hpre le_rfl] at hap
      rw [toNat_add_ofNat _ _ (by omega)] at hs; omega
  · -- the return slot's alias
    intro q hq
    simp only [mc, List.mem_singleton] at hq
    subst hq
    exact alias_ret (k := k) (c := mc) (g := gC [] [] [] (o.envAt k g st.data) st2.data) rfl hB.ret st2.data
  · exact alignB_ok (c := mc) (g := gC [] [] [] (o.envAt k g st.data) st2.data) rfl hB.loc h19 htal _
  · intro a h
    rcases h with h | h
    · exact .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel) h)
    · exact .inr (.inl h)
  · refine ⟨⟨fun a ha => ?_, hdf2, hB.loc, hB.ret⟩, hP.blk, hP.nbw, by rw [hg, hg, hP.r14, hP.inb],
      hP.rows.frame hs2 (fun a h ho => out_not_scratch0 hpre ho h) hpre, fun j hj => ?_⟩
    · have hW : ¬scratch m0 S a := fun h => ha (.inl h)
      rw [hch a (fun h => hW (hscr0 a (.inl h))) (fun h => hW (hscr0 a (.inr h)))]
      exact hM1 a ha
    · -- the groups, copied
      show X8At st2.data.dmem (g 20 + BitVec.ofNat 64 (1984 + 192 * j)) (grp cur (g 22).toNat j)
      refine bytesAt_of_get? fun q hq => ?_
      rw [x8Bytes_length] at hq
      have hq' : 192 * j + q < 1536 := by omega
      have ea : g 20 + BitVec.ofNat 64 (1984 + 192 * j) + BitVec.ofNat 64 q =
          reg st1.data .rdi + BitVec.ofNat 64 (192 * j + q) := by
        rw [hrdi, addr_add, addr_add, Nat.add_assoc]
      rw [ea, hscr _ (fun h => by
        have := hsc h
        rw [hrdi, toNat_add_ofNat _ _ (by rw [e1984]; omega), e1984] at this; omega),
        hbytes _ (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; rw [hrdx]; exact hq')]
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
      rw [hrsi, htr _ (by rw [trBytes_length]; exact hq'), Option.getD_some,
        ← List.getElem?_eq_getElem, trBytes,
        flatMap_getElem?_uniform _ (fun _ => x8Bytes_length _) _ (by omega),
        List.getElem?_range (by omega), Option.bind_some]

end

end

end ProverAsm.Bus.X64.ProductsInto
