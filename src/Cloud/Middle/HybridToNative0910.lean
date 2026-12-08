import Cloud.Middle.SnapshotCoverage
import Cloud.Entry.LandingKeys
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View
import Cloud.Middle.Native3P0910B000
import Cloud.Middle.Native3P0910B001
open MoserWorm WormCoverage WormCoverage.Historical.Upstream FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNative0910
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((910,174,0,0),FifthStrict.CloudMiddle.Native3P0910B000.boxR00),((910,178,0,0),FifthStrict.CloudMiddle.Native3P0910B000.boxR01),((910,247,0,0),FifthStrict.CloudMiddle.Native3P0910B000.boxR02),((910,279,0,0),FifthStrict.CloudMiddle.Native3P0910B000.boxR03),((910,279,1,0),FifthStrict.CloudMiddle.Native3P0910B000.boxR04),((910,375,0,0),FifthStrict.CloudMiddle.Native3P0910B000.boxR05),((910,489,0,0),FifthStrict.CloudMiddle.Native3P0910B000.boxR06),((910,743,0,0),FifthStrict.CloudMiddle.Native3P0910B000.boxR07),((910,743,1,0),FifthStrict.CloudMiddle.Native3P0910B000.boxR08),((910,743,2,0),FifthStrict.CloudMiddle.Native3P0910B000.boxR09),((910,743,3,0),FifthStrict.CloudMiddle.Native3P0910B000.boxR10),((910,1006,0,0),FifthStrict.CloudMiddle.Native3P0910B000.boxR11),((910,1151,0,0),FifthStrict.CloudMiddle.Native3P0910B000.boxR12),((910,1151,1,0),FifthStrict.CloudMiddle.Native3P0910B000.boxR13),((910,1202,0,0),FifthStrict.CloudMiddle.Native3P0910B000.boxR14),((910,1202,1,0),FifthStrict.CloudMiddle.Native3P0910B000.boxR15)]
theorem okrows000 : ∀ x ∈ rows000, hybridView.lookup x.1 = some x.2 ∧
    (∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w ∨ native3View.has (nativeCoord p)) :=
  (List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B000.source_R00,FifthStrict.CloudMiddle.Native3P0910B000.areaR00⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B000.source_R01,FifthStrict.CloudMiddle.Native3P0910B000.areaR01⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B000.source_R02,FifthStrict.CloudMiddle.Native3P0910B000.areaR02⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B000.source_R03,FifthStrict.CloudMiddle.Native3P0910B000.areaR03⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B000.source_R04,FifthStrict.CloudMiddle.Native3P0910B000.areaR04⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B000.source_R05,FifthStrict.CloudMiddle.Native3P0910B000.areaR05⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B000.source_R06,FifthStrict.CloudMiddle.Native3P0910B000.areaR06⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B000.source_R07,FifthStrict.CloudMiddle.Native3P0910B000.areaR07⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B000.source_R08,FifthStrict.CloudMiddle.Native3P0910B000.areaR08⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B000.source_R09,FifthStrict.CloudMiddle.Native3P0910B000.areaR09⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B000.source_R10,FifthStrict.CloudMiddle.Native3P0910B000.areaR10⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B000.source_R11,FifthStrict.CloudMiddle.Native3P0910B000.areaR11⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B000.source_R12,FifthStrict.CloudMiddle.Native3P0910B000.areaR12⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B000.source_R13,FifthStrict.CloudMiddle.Native3P0910B000.areaR13⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B000.source_R14,FifthStrict.CloudMiddle.Native3P0910B000.areaR14⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B000.source_R15,FifthStrict.CloudMiddle.Native3P0910B000.areaR15⟩,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
def rows001 : List (WormCoverage.Historical.Later.SourceId × Box) := [((910,1202,2,0),FifthStrict.CloudMiddle.Native3P0910B001.boxR00),((910,1202,3,0),FifthStrict.CloudMiddle.Native3P0910B001.boxR01),((910,1280,0,0),FifthStrict.CloudMiddle.Native3P0910B001.boxR02),((910,1280,1,0),FifthStrict.CloudMiddle.Native3P0910B001.boxR03),((910,1280,2,0),FifthStrict.CloudMiddle.Native3P0910B001.boxR04),((910,1280,3,0),FifthStrict.CloudMiddle.Native3P0910B001.boxR05),((910,1322,0,0),FifthStrict.CloudMiddle.Native3P0910B001.boxR06),((910,1322,1,0),FifthStrict.CloudMiddle.Native3P0910B001.boxR07),((910,1362,0,0),FifthStrict.CloudMiddle.Native3P0910B001.boxR08),((910,1362,1,0),FifthStrict.CloudMiddle.Native3P0910B001.boxR09),((910,1362,2,0),FifthStrict.CloudMiddle.Native3P0910B001.boxR10),((910,1362,3,0),FifthStrict.CloudMiddle.Native3P0910B001.boxR11)]
theorem okrows001 : ∀ x ∈ rows001, hybridView.lookup x.1 = some x.2 ∧
    (∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w ∨ native3View.has (nativeCoord p)) :=
  (List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B001.source_R00,FifthStrict.CloudMiddle.Native3P0910B001.areaR00⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B001.source_R01,FifthStrict.CloudMiddle.Native3P0910B001.areaR01⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B001.source_R02,FifthStrict.CloudMiddle.Native3P0910B001.areaR02⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B001.source_R03,FifthStrict.CloudMiddle.Native3P0910B001.areaR03⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B001.source_R04,FifthStrict.CloudMiddle.Native3P0910B001.areaR04⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B001.source_R05,FifthStrict.CloudMiddle.Native3P0910B001.areaR05⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B001.source_R06,FifthStrict.CloudMiddle.Native3P0910B001.areaR06⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B001.source_R07,FifthStrict.CloudMiddle.Native3P0910B001.areaR07⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B001.source_R08,FifthStrict.CloudMiddle.Native3P0910B001.areaR08⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B001.source_R09,FifthStrict.CloudMiddle.Native3P0910B001.areaR09⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B001.source_R10,FifthStrict.CloudMiddle.Native3P0910B001.areaR10⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0910B001.source_R11,FifthStrict.CloudMiddle.Native3P0910B001.areaR11⟩,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := rows000 ++ rows001
theorem rows_sound : ∀ x ∈ rows, hybridView.lookup x.1 = some x.2 ∧
    (∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w ∨ native3View.has (nativeCoord p)) := by
  simp only [rows, List.forall_mem_append]
  exact ⟨okrows000,okrows001⟩
theorem keys_exact : CloudMiddle.fastKeysIn (landKeys 910) rows = true := by native_decide
theorem row_parts : rows.all (fun x => decide (x.1.1 = 910)) = true := by native_decide

theorem coverage (id : WormCoverage.Historical.Later.SourceId) (b : Box) (belong : id.1 = 910)
    (lookup : reachableHybrid id = some b) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  obtain ⟨inMask,source⟩ := reachableHybrid_lookup lookup
  rw [belong] at inMask
  obtain ⟨row,mem,suffix⟩ := List.mem_map.mp (CloudMiddle.keysIn_of_fast keys_exact inMask)
  obtain ⟨registered,area⟩ := rows_sound row mem
  have rowPart : row.1.1 = 910 := by
    exact of_decide_eq_true (List.all_eq_true.mp row_parts row mem)
  have same : row.1 = id := Prod.ext (rowPart.trans belong.symm) suffix
  rw [same,source] at registered
  have hb := Option.some.inj registered
  exact area p w (hb ▸ inside)
#print axioms coverage
end FifthStrict.CloudMiddle.HybridToNative0910
