import Cloud.Middle.SnapshotCoverage
import Cloud.Entry.LandingKeys
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View
import Cloud.Middle.Native3P0798B000
import Cloud.Middle.Native3P0798B001
open MoserWorm WormCoverage WormCoverage.Historical.Upstream FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNative0798
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((798,7,0,0),FifthStrict.CloudMiddle.Native3P0798B000.boxR00),((798,7,2,0),FifthStrict.CloudMiddle.Native3P0798B000.boxR01),((798,7,3,0),FifthStrict.CloudMiddle.Native3P0798B000.boxR02),((798,39,0,0),FifthStrict.CloudMiddle.Native3P0798B000.boxR03),((798,123,0,0),FifthStrict.CloudMiddle.Native3P0798B000.boxR04),((798,453,0,0),FifthStrict.CloudMiddle.Native3P0798B000.boxR05),((798,453,1,0),FifthStrict.CloudMiddle.Native3P0798B000.boxR06),((798,453,2,0),FifthStrict.CloudMiddle.Native3P0798B000.boxR07),((798,802,0,0),FifthStrict.CloudMiddle.Native3P0798B000.boxR08),((798,802,1,0),FifthStrict.CloudMiddle.Native3P0798B000.boxR09),((798,802,2,0),FifthStrict.CloudMiddle.Native3P0798B000.boxR10),((798,802,3,0),FifthStrict.CloudMiddle.Native3P0798B000.boxR11),((798,802,4,0),FifthStrict.CloudMiddle.Native3P0798B000.boxR12),((798,802,5,0),FifthStrict.CloudMiddle.Native3P0798B000.boxR13),((798,828,0,0),FifthStrict.CloudMiddle.Native3P0798B000.boxR14),((798,828,1,0),FifthStrict.CloudMiddle.Native3P0798B000.boxR15)]
theorem okrows000 : ∀ x ∈ rows000, hybridView.lookup x.1 = some x.2 ∧
    (∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w ∨ native3View.has (nativeCoord p)) :=
  (List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B000.source_R00,FifthStrict.CloudMiddle.Native3P0798B000.areaR00⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B000.source_R01,FifthStrict.CloudMiddle.Native3P0798B000.areaR01⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B000.source_R02,FifthStrict.CloudMiddle.Native3P0798B000.areaR02⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B000.source_R03,FifthStrict.CloudMiddle.Native3P0798B000.areaR03⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B000.source_R04,FifthStrict.CloudMiddle.Native3P0798B000.areaR04⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B000.source_R05,FifthStrict.CloudMiddle.Native3P0798B000.areaR05⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B000.source_R06,FifthStrict.CloudMiddle.Native3P0798B000.areaR06⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B000.source_R07,FifthStrict.CloudMiddle.Native3P0798B000.areaR07⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B000.source_R08,FifthStrict.CloudMiddle.Native3P0798B000.areaR08⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B000.source_R09,FifthStrict.CloudMiddle.Native3P0798B000.areaR09⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B000.source_R10,FifthStrict.CloudMiddle.Native3P0798B000.areaR10⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B000.source_R11,FifthStrict.CloudMiddle.Native3P0798B000.areaR11⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B000.source_R12,FifthStrict.CloudMiddle.Native3P0798B000.areaR12⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B000.source_R13,FifthStrict.CloudMiddle.Native3P0798B000.areaR13⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B000.source_R14,FifthStrict.CloudMiddle.Native3P0798B000.areaR14⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B000.source_R15,FifthStrict.CloudMiddle.Native3P0798B000.areaR15⟩,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
def rows001 : List (WormCoverage.Historical.Later.SourceId × Box) := [((798,828,2,0),FifthStrict.CloudMiddle.Native3P0798B001.boxR00),((798,828,3,0),FifthStrict.CloudMiddle.Native3P0798B001.boxR01),((798,828,4,0),FifthStrict.CloudMiddle.Native3P0798B001.boxR02),((798,828,5,0),FifthStrict.CloudMiddle.Native3P0798B001.boxR03),((798,828,6,0),FifthStrict.CloudMiddle.Native3P0798B001.boxR04)]
theorem okrows001 : ∀ x ∈ rows001, hybridView.lookup x.1 = some x.2 ∧
    (∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w ∨ native3View.has (nativeCoord p)) :=
  (List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B001.source_R00,FifthStrict.CloudMiddle.Native3P0798B001.areaR00⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B001.source_R01,FifthStrict.CloudMiddle.Native3P0798B001.areaR01⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B001.source_R02,FifthStrict.CloudMiddle.Native3P0798B001.areaR02⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B001.source_R03,FifthStrict.CloudMiddle.Native3P0798B001.areaR03⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0798B001.source_R04,FifthStrict.CloudMiddle.Native3P0798B001.areaR04⟩,(by simp)⟩)⟩)⟩)⟩)⟩)
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := rows000 ++ rows001
theorem rows_sound : ∀ x ∈ rows, hybridView.lookup x.1 = some x.2 ∧
    (∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w ∨ native3View.has (nativeCoord p)) := by
  simp only [rows, List.forall_mem_append]
  exact ⟨okrows000,okrows001⟩
theorem keys_exact : CloudMiddle.fastKeysIn (landKeys 798) rows = true := by native_decide
theorem row_parts : rows.all (fun x => decide (x.1.1 = 798)) = true := by native_decide

theorem coverage (id : WormCoverage.Historical.Later.SourceId) (b : Box) (belong : id.1 = 798)
    (lookup : reachableHybrid id = some b) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  obtain ⟨inMask,source⟩ := reachableHybrid_lookup lookup
  rw [belong] at inMask
  obtain ⟨row,mem,suffix⟩ := List.mem_map.mp (CloudMiddle.keysIn_of_fast keys_exact inMask)
  obtain ⟨registered,area⟩ := rows_sound row mem
  have rowPart : row.1.1 = 798 := by
    exact of_decide_eq_true (List.all_eq_true.mp row_parts row mem)
  have same : row.1 = id := Prod.ext (rowPart.trans belong.symm) suffix
  rw [same,source] at registered
  have hb := Option.some.inj registered
  exact area p w (hb ▸ inside)
#print axioms coverage
end FifthStrict.CloudMiddle.HybridToNative0798
