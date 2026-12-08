import Cloud.Middle.SnapshotCoverage
import Cloud.Entry.LandingKeys
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View
import Cloud.Middle.Native3P0510B000
import Cloud.Middle.Native3P0510B001
open MoserWorm WormCoverage WormCoverage.Historical.Upstream FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNative0510
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((510,2,0,0),FifthStrict.CloudMiddle.Native3P0510B000.boxR00),((510,2,1,0),FifthStrict.CloudMiddle.Native3P0510B000.boxR01),((510,2,2,0),FifthStrict.CloudMiddle.Native3P0510B000.boxR02),((510,2,3,0),FifthStrict.CloudMiddle.Native3P0510B000.boxR03),((510,35,0,0),FifthStrict.CloudMiddle.Native3P0510B000.boxR04),((510,35,1,0),FifthStrict.CloudMiddle.Native3P0510B000.boxR05),((510,59,1,0),FifthStrict.CloudMiddle.Native3P0510B000.boxR06),((510,59,3,0),FifthStrict.CloudMiddle.Native3P0510B000.boxR07),((510,72,0,0),FifthStrict.CloudMiddle.Native3P0510B000.boxR08),((510,92,0,0),FifthStrict.CloudMiddle.Native3P0510B000.boxR09),((510,99,0,0),FifthStrict.CloudMiddle.Native3P0510B000.boxR10),((510,104,0,0),FifthStrict.CloudMiddle.Native3P0510B000.boxR11),((510,124,0,0),FifthStrict.CloudMiddle.Native3P0510B000.boxR12),((510,124,1,0),FifthStrict.CloudMiddle.Native3P0510B000.boxR13),((510,124,2,0),FifthStrict.CloudMiddle.Native3P0510B000.boxR14),((510,128,0,0),FifthStrict.CloudMiddle.Native3P0510B000.boxR15)]
theorem okrows000 : ∀ x ∈ rows000, hybridView.lookup x.1 = some x.2 ∧
    (∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w ∨ native3View.has (nativeCoord p)) :=
  (List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B000.source_R00,FifthStrict.CloudMiddle.Native3P0510B000.areaR00⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B000.source_R01,FifthStrict.CloudMiddle.Native3P0510B000.areaR01⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B000.source_R02,FifthStrict.CloudMiddle.Native3P0510B000.areaR02⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B000.source_R03,FifthStrict.CloudMiddle.Native3P0510B000.areaR03⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B000.source_R04,FifthStrict.CloudMiddle.Native3P0510B000.areaR04⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B000.source_R05,FifthStrict.CloudMiddle.Native3P0510B000.areaR05⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B000.source_R06,FifthStrict.CloudMiddle.Native3P0510B000.areaR06⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B000.source_R07,FifthStrict.CloudMiddle.Native3P0510B000.areaR07⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B000.source_R08,FifthStrict.CloudMiddle.Native3P0510B000.areaR08⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B000.source_R09,FifthStrict.CloudMiddle.Native3P0510B000.areaR09⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B000.source_R10,FifthStrict.CloudMiddle.Native3P0510B000.areaR10⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B000.source_R11,FifthStrict.CloudMiddle.Native3P0510B000.areaR11⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B000.source_R12,FifthStrict.CloudMiddle.Native3P0510B000.areaR12⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B000.source_R13,FifthStrict.CloudMiddle.Native3P0510B000.areaR13⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B000.source_R14,FifthStrict.CloudMiddle.Native3P0510B000.areaR14⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B000.source_R15,FifthStrict.CloudMiddle.Native3P0510B000.areaR15⟩,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
def rows001 : List (WormCoverage.Historical.Later.SourceId × Box) := [((510,128,1,0),FifthStrict.CloudMiddle.Native3P0510B001.boxR00),((510,131,0,0),FifthStrict.CloudMiddle.Native3P0510B001.boxR01),((510,131,1,0),FifthStrict.CloudMiddle.Native3P0510B001.boxR02),((510,131,2,0),FifthStrict.CloudMiddle.Native3P0510B001.boxR03),((510,131,3,0),FifthStrict.CloudMiddle.Native3P0510B001.boxR04),((510,143,1,0),FifthStrict.CloudMiddle.Native3P0510B001.boxR05),((510,143,2,0),FifthStrict.CloudMiddle.Native3P0510B001.boxR06),((510,225,0,0),FifthStrict.CloudMiddle.Native3P0510B001.boxR07),((510,225,1,0),FifthStrict.CloudMiddle.Native3P0510B001.boxR08),((510,282,1,0),FifthStrict.CloudMiddle.Native3P0510B001.boxR09),((510,282,3,0),FifthStrict.CloudMiddle.Native3P0510B001.boxR10),((510,284,0,0),FifthStrict.CloudMiddle.Native3P0510B001.boxR11),((510,284,1,0),FifthStrict.CloudMiddle.Native3P0510B001.boxR12),((510,289,1,0),FifthStrict.CloudMiddle.Native3P0510B001.boxR13)]
theorem okrows001 : ∀ x ∈ rows001, hybridView.lookup x.1 = some x.2 ∧
    (∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w ∨ native3View.has (nativeCoord p)) :=
  (List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B001.source_R00,FifthStrict.CloudMiddle.Native3P0510B001.areaR00⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B001.source_R01,FifthStrict.CloudMiddle.Native3P0510B001.areaR01⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B001.source_R02,FifthStrict.CloudMiddle.Native3P0510B001.areaR02⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B001.source_R03,FifthStrict.CloudMiddle.Native3P0510B001.areaR03⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B001.source_R04,FifthStrict.CloudMiddle.Native3P0510B001.areaR04⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B001.source_R05,FifthStrict.CloudMiddle.Native3P0510B001.areaR05⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B001.source_R06,FifthStrict.CloudMiddle.Native3P0510B001.areaR06⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B001.source_R07,FifthStrict.CloudMiddle.Native3P0510B001.areaR07⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B001.source_R08,FifthStrict.CloudMiddle.Native3P0510B001.areaR08⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B001.source_R09,FifthStrict.CloudMiddle.Native3P0510B001.areaR09⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B001.source_R10,FifthStrict.CloudMiddle.Native3P0510B001.areaR10⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B001.source_R11,FifthStrict.CloudMiddle.Native3P0510B001.areaR11⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B001.source_R12,FifthStrict.CloudMiddle.Native3P0510B001.areaR12⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0510B001.source_R13,FifthStrict.CloudMiddle.Native3P0510B001.areaR13⟩,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := rows000 ++ rows001
theorem rows_sound : ∀ x ∈ rows, hybridView.lookup x.1 = some x.2 ∧
    (∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w ∨ native3View.has (nativeCoord p)) := by
  simp only [rows, List.forall_mem_append]
  exact ⟨okrows000,okrows001⟩
theorem keys_exact : CloudMiddle.fastKeysIn (landKeys 510) rows = true := by native_decide
theorem row_parts : rows.all (fun x => decide (x.1.1 = 510)) = true := by native_decide

theorem coverage (id : WormCoverage.Historical.Later.SourceId) (b : Box) (belong : id.1 = 510)
    (lookup : reachableHybrid id = some b) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  obtain ⟨inMask,source⟩ := reachableHybrid_lookup lookup
  rw [belong] at inMask
  obtain ⟨row,mem,suffix⟩ := List.mem_map.mp (CloudMiddle.keysIn_of_fast keys_exact inMask)
  obtain ⟨registered,area⟩ := rows_sound row mem
  have rowPart : row.1.1 = 510 := by
    exact of_decide_eq_true (List.all_eq_true.mp row_parts row mem)
  have same : row.1 = id := Prod.ext (rowPart.trans belong.symm) suffix
  rw [same,source] at registered
  have hb := Option.some.inj registered
  exact area p w (hb ▸ inside)
#print axioms coverage
end FifthStrict.CloudMiddle.HybridToNative0510
