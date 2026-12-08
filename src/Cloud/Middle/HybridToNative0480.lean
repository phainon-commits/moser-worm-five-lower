import Cloud.Middle.SnapshotCoverage
import Cloud.Entry.LandingKeys
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View
import Cloud.Middle.Native3P0480B000
import Cloud.Middle.Native3P0480B001
open MoserWorm WormCoverage WormCoverage.Historical.Upstream FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNative0480
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((480,34,0,0),FifthStrict.CloudMiddle.Native3P0480B000.boxR00),((480,34,1,0),FifthStrict.CloudMiddle.Native3P0480B000.boxR01),((480,34,2,0),FifthStrict.CloudMiddle.Native3P0480B000.boxR02),((480,34,3,0),FifthStrict.CloudMiddle.Native3P0480B000.boxR03),((480,34,4,0),FifthStrict.CloudMiddle.Native3P0480B000.boxR04),((480,34,5,0),FifthStrict.CloudMiddle.Native3P0480B000.boxR05),((480,36,0,0),FifthStrict.CloudMiddle.Native3P0480B000.boxR06),((480,36,1,0),FifthStrict.CloudMiddle.Native3P0480B000.boxR07),((480,36,2,0),FifthStrict.CloudMiddle.Native3P0480B000.boxR08),((480,36,3,0),FifthStrict.CloudMiddle.Native3P0480B000.boxR09),((480,36,4,0),FifthStrict.CloudMiddle.Native3P0480B000.boxR10),((480,36,5,0),FifthStrict.CloudMiddle.Native3P0480B000.boxR11),((480,36,6,0),FifthStrict.CloudMiddle.Native3P0480B000.boxR12),((480,36,7,0),FifthStrict.CloudMiddle.Native3P0480B000.boxR13),((480,52,0,0),FifthStrict.CloudMiddle.Native3P0480B000.boxR14),((480,52,1,0),FifthStrict.CloudMiddle.Native3P0480B000.boxR15)]
theorem okrows000 : ∀ x ∈ rows000, hybridView.lookup x.1 = some x.2 ∧
    (∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w ∨ native3View.has (nativeCoord p)) :=
  (List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B000.source_R00,FifthStrict.CloudMiddle.Native3P0480B000.areaR00⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B000.source_R01,FifthStrict.CloudMiddle.Native3P0480B000.areaR01⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B000.source_R02,FifthStrict.CloudMiddle.Native3P0480B000.areaR02⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B000.source_R03,FifthStrict.CloudMiddle.Native3P0480B000.areaR03⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B000.source_R04,FifthStrict.CloudMiddle.Native3P0480B000.areaR04⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B000.source_R05,FifthStrict.CloudMiddle.Native3P0480B000.areaR05⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B000.source_R06,FifthStrict.CloudMiddle.Native3P0480B000.areaR06⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B000.source_R07,FifthStrict.CloudMiddle.Native3P0480B000.areaR07⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B000.source_R08,FifthStrict.CloudMiddle.Native3P0480B000.areaR08⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B000.source_R09,FifthStrict.CloudMiddle.Native3P0480B000.areaR09⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B000.source_R10,FifthStrict.CloudMiddle.Native3P0480B000.areaR10⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B000.source_R11,FifthStrict.CloudMiddle.Native3P0480B000.areaR11⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B000.source_R12,FifthStrict.CloudMiddle.Native3P0480B000.areaR12⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B000.source_R13,FifthStrict.CloudMiddle.Native3P0480B000.areaR13⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B000.source_R14,FifthStrict.CloudMiddle.Native3P0480B000.areaR14⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B000.source_R15,FifthStrict.CloudMiddle.Native3P0480B000.areaR15⟩,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
def rows001 : List (WormCoverage.Historical.Later.SourceId × Box) := [((480,52,2,0),FifthStrict.CloudMiddle.Native3P0480B001.boxR00),((480,52,3,0),FifthStrict.CloudMiddle.Native3P0480B001.boxR01),((480,52,4,0),FifthStrict.CloudMiddle.Native3P0480B001.boxR02),((480,52,5,0),FifthStrict.CloudMiddle.Native3P0480B001.boxR03),((480,52,6,0),FifthStrict.CloudMiddle.Native3P0480B001.boxR04),((480,292,0,0),FifthStrict.CloudMiddle.Native3P0480B001.boxR05),((480,292,1,0),FifthStrict.CloudMiddle.Native3P0480B001.boxR06),((480,292,2,0),FifthStrict.CloudMiddle.Native3P0480B001.boxR07),((480,301,0,0),FifthStrict.CloudMiddle.Native3P0480B001.boxR08),((480,405,0,0),FifthStrict.CloudMiddle.Native3P0480B001.boxR09),((480,405,1,0),FifthStrict.CloudMiddle.Native3P0480B001.boxR10),((480,405,2,0),FifthStrict.CloudMiddle.Native3P0480B001.boxR11)]
theorem okrows001 : ∀ x ∈ rows001, hybridView.lookup x.1 = some x.2 ∧
    (∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w ∨ native3View.has (nativeCoord p)) :=
  (List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B001.source_R00,FifthStrict.CloudMiddle.Native3P0480B001.areaR00⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B001.source_R01,FifthStrict.CloudMiddle.Native3P0480B001.areaR01⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B001.source_R02,FifthStrict.CloudMiddle.Native3P0480B001.areaR02⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B001.source_R03,FifthStrict.CloudMiddle.Native3P0480B001.areaR03⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B001.source_R04,FifthStrict.CloudMiddle.Native3P0480B001.areaR04⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B001.source_R05,FifthStrict.CloudMiddle.Native3P0480B001.areaR05⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B001.source_R06,FifthStrict.CloudMiddle.Native3P0480B001.areaR06⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B001.source_R07,FifthStrict.CloudMiddle.Native3P0480B001.areaR07⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B001.source_R08,FifthStrict.CloudMiddle.Native3P0480B001.areaR08⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B001.source_R09,FifthStrict.CloudMiddle.Native3P0480B001.areaR09⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B001.source_R10,FifthStrict.CloudMiddle.Native3P0480B001.areaR10⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0480B001.source_R11,FifthStrict.CloudMiddle.Native3P0480B001.areaR11⟩,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := rows000 ++ rows001
theorem rows_sound : ∀ x ∈ rows, hybridView.lookup x.1 = some x.2 ∧
    (∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w ∨ native3View.has (nativeCoord p)) := by
  simp only [rows, List.forall_mem_append]
  exact ⟨okrows000,okrows001⟩
theorem keys_exact : CloudMiddle.fastKeysIn (landKeys 480) rows = true := by native_decide
theorem row_parts : rows.all (fun x => decide (x.1.1 = 480)) = true := by native_decide

theorem coverage (id : WormCoverage.Historical.Later.SourceId) (b : Box) (belong : id.1 = 480)
    (lookup : reachableHybrid id = some b) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  obtain ⟨inMask,source⟩ := reachableHybrid_lookup lookup
  rw [belong] at inMask
  obtain ⟨row,mem,suffix⟩ := List.mem_map.mp (CloudMiddle.keysIn_of_fast keys_exact inMask)
  obtain ⟨registered,area⟩ := rows_sound row mem
  have rowPart : row.1.1 = 480 := by
    exact of_decide_eq_true (List.all_eq_true.mp row_parts row mem)
  have same : row.1 = id := Prod.ext (rowPart.trans belong.symm) suffix
  rw [same,source] at registered
  have hb := Option.some.inj registered
  exact area p w (hb ▸ inside)
#print axioms coverage
end FifthStrict.CloudMiddle.HybridToNative0480
