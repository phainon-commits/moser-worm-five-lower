import Cloud.Middle.SnapshotCoverage
import Cloud.Entry.LandingKeys
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View
import Cloud.Middle.Native3P0031B000
import Cloud.Middle.Native3P0031B001
import Cloud.Middle.Native3P0031B002
open MoserWorm WormCoverage WormCoverage.Historical.Upstream FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNative0031
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((31,43,0,0),FifthStrict.CloudMiddle.Native3P0031B000.boxR00),((31,53,0,0),FifthStrict.CloudMiddle.Native3P0031B000.boxR01),((31,62,0,0),FifthStrict.CloudMiddle.Native3P0031B000.boxR02),((31,62,1,0),FifthStrict.CloudMiddle.Native3P0031B000.boxR03),((31,77,0,0),FifthStrict.CloudMiddle.Native3P0031B000.boxR04),((31,77,1,0),FifthStrict.CloudMiddle.Native3P0031B000.boxR05),((31,77,2,0),FifthStrict.CloudMiddle.Native3P0031B000.boxR06),((31,77,3,0),FifthStrict.CloudMiddle.Native3P0031B000.boxR07),((31,89,0,0),FifthStrict.CloudMiddle.Native3P0031B000.boxR08),((31,89,1,0),FifthStrict.CloudMiddle.Native3P0031B000.boxR09),((31,89,2,0),FifthStrict.CloudMiddle.Native3P0031B000.boxR10),((31,89,3,0),FifthStrict.CloudMiddle.Native3P0031B000.boxR11),((31,101,0,0),FifthStrict.CloudMiddle.Native3P0031B000.boxR12),((31,101,1,0),FifthStrict.CloudMiddle.Native3P0031B000.boxR13),((31,101,2,0),FifthStrict.CloudMiddle.Native3P0031B000.boxR14),((31,106,0,0),FifthStrict.CloudMiddle.Native3P0031B000.boxR15)]
theorem okrows000 : ∀ x ∈ rows000, hybridView.lookup x.1 = some x.2 ∧
    (∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w ∨ native3View.has (nativeCoord p)) :=
  (List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B000.source_R00,FifthStrict.CloudMiddle.Native3P0031B000.areaR00⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B000.source_R01,FifthStrict.CloudMiddle.Native3P0031B000.areaR01⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B000.source_R02,FifthStrict.CloudMiddle.Native3P0031B000.areaR02⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B000.source_R03,FifthStrict.CloudMiddle.Native3P0031B000.areaR03⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B000.source_R04,FifthStrict.CloudMiddle.Native3P0031B000.areaR04⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B000.source_R05,FifthStrict.CloudMiddle.Native3P0031B000.areaR05⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B000.source_R06,FifthStrict.CloudMiddle.Native3P0031B000.areaR06⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B000.source_R07,FifthStrict.CloudMiddle.Native3P0031B000.areaR07⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B000.source_R08,FifthStrict.CloudMiddle.Native3P0031B000.areaR08⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B000.source_R09,FifthStrict.CloudMiddle.Native3P0031B000.areaR09⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B000.source_R10,FifthStrict.CloudMiddle.Native3P0031B000.areaR10⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B000.source_R11,FifthStrict.CloudMiddle.Native3P0031B000.areaR11⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B000.source_R12,FifthStrict.CloudMiddle.Native3P0031B000.areaR12⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B000.source_R13,FifthStrict.CloudMiddle.Native3P0031B000.areaR13⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B000.source_R14,FifthStrict.CloudMiddle.Native3P0031B000.areaR14⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B000.source_R15,FifthStrict.CloudMiddle.Native3P0031B000.areaR15⟩,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
def rows001 : List (WormCoverage.Historical.Later.SourceId × Box) := [((31,106,1,0),FifthStrict.CloudMiddle.Native3P0031B001.boxR00),((31,106,2,0),FifthStrict.CloudMiddle.Native3P0031B001.boxR01),((31,106,3,0),FifthStrict.CloudMiddle.Native3P0031B001.boxR02),((31,106,4,0),FifthStrict.CloudMiddle.Native3P0031B001.boxR03),((31,106,5,0),FifthStrict.CloudMiddle.Native3P0031B001.boxR04),((31,106,6,0),FifthStrict.CloudMiddle.Native3P0031B001.boxR05),((31,106,7,0),FifthStrict.CloudMiddle.Native3P0031B001.boxR06),((31,109,0,0),FifthStrict.CloudMiddle.Native3P0031B001.boxR07),((31,109,1,0),FifthStrict.CloudMiddle.Native3P0031B001.boxR08),((31,109,2,0),FifthStrict.CloudMiddle.Native3P0031B001.boxR09),((31,109,3,0),FifthStrict.CloudMiddle.Native3P0031B001.boxR10),((31,248,0,0),FifthStrict.CloudMiddle.Native3P0031B001.boxR11),((31,525,0,0),FifthStrict.CloudMiddle.Native3P0031B001.boxR12),((31,538,0,0),FifthStrict.CloudMiddle.Native3P0031B001.boxR13),((31,538,1,0),FifthStrict.CloudMiddle.Native3P0031B001.boxR14),((31,924,0,0),FifthStrict.CloudMiddle.Native3P0031B001.boxR15)]
theorem okrows001 : ∀ x ∈ rows001, hybridView.lookup x.1 = some x.2 ∧
    (∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w ∨ native3View.has (nativeCoord p)) :=
  (List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B001.source_R00,FifthStrict.CloudMiddle.Native3P0031B001.areaR00⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B001.source_R01,FifthStrict.CloudMiddle.Native3P0031B001.areaR01⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B001.source_R02,FifthStrict.CloudMiddle.Native3P0031B001.areaR02⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B001.source_R03,FifthStrict.CloudMiddle.Native3P0031B001.areaR03⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B001.source_R04,FifthStrict.CloudMiddle.Native3P0031B001.areaR04⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B001.source_R05,FifthStrict.CloudMiddle.Native3P0031B001.areaR05⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B001.source_R06,FifthStrict.CloudMiddle.Native3P0031B001.areaR06⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B001.source_R07,FifthStrict.CloudMiddle.Native3P0031B001.areaR07⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B001.source_R08,FifthStrict.CloudMiddle.Native3P0031B001.areaR08⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B001.source_R09,FifthStrict.CloudMiddle.Native3P0031B001.areaR09⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B001.source_R10,FifthStrict.CloudMiddle.Native3P0031B001.areaR10⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B001.source_R11,FifthStrict.CloudMiddle.Native3P0031B001.areaR11⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B001.source_R12,FifthStrict.CloudMiddle.Native3P0031B001.areaR12⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B001.source_R13,FifthStrict.CloudMiddle.Native3P0031B001.areaR13⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B001.source_R14,FifthStrict.CloudMiddle.Native3P0031B001.areaR14⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B001.source_R15,FifthStrict.CloudMiddle.Native3P0031B001.areaR15⟩,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
def rows002 : List (WormCoverage.Historical.Later.SourceId × Box) := [((31,924,1,0),FifthStrict.CloudMiddle.Native3P0031B002.boxR00)]
theorem okrows002 : ∀ x ∈ rows002, hybridView.lookup x.1 = some x.2 ∧
    (∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w ∨ native3View.has (nativeCoord p)) :=
  (List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0031B002.source_R00,FifthStrict.CloudMiddle.Native3P0031B002.areaR00⟩,(by simp)⟩)
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := rows000 ++ (rows001 ++ (rows002))
theorem rows_sound : ∀ x ∈ rows, hybridView.lookup x.1 = some x.2 ∧
    (∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w ∨ native3View.has (nativeCoord p)) := by
  simp only [rows, List.forall_mem_append]
  exact ⟨okrows000,okrows001,okrows002⟩
theorem keys_exact : CloudMiddle.fastKeysIn (landKeys 31) rows = true := by native_decide
theorem row_parts : rows.all (fun x => decide (x.1.1 = 31)) = true := by native_decide

theorem coverage (id : WormCoverage.Historical.Later.SourceId) (b : Box) (belong : id.1 = 31)
    (lookup : reachableHybrid id = some b) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  obtain ⟨inMask,source⟩ := reachableHybrid_lookup lookup
  rw [belong] at inMask
  obtain ⟨row,mem,suffix⟩ := List.mem_map.mp (CloudMiddle.keysIn_of_fast keys_exact inMask)
  obtain ⟨registered,area⟩ := rows_sound row mem
  have rowPart : row.1.1 = 31 := by
    exact of_decide_eq_true (List.all_eq_true.mp row_parts row mem)
  have same : row.1 = id := Prod.ext (rowPart.trans belong.symm) suffix
  rw [same,source] at registered
  have hb := Option.some.inj registered
  exact area p w (hb ▸ inside)
#print axioms coverage
end FifthStrict.CloudMiddle.HybridToNative0031
