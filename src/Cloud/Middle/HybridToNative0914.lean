import Cloud.Middle.SnapshotCoverage
import Cloud.Entry.LandingKeys
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View
import Cloud.Middle.Native3P0914B000
open MoserWorm WormCoverage WormCoverage.Historical.Upstream FifthStrict
open FifthStrict.CloudEntry
namespace FifthStrict.CloudMiddle.HybridToNative0914
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def rows000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((914,372,0,0),FifthStrict.CloudMiddle.Native3P0914B000.boxR00),((914,459,0,0),FifthStrict.CloudMiddle.Native3P0914B000.boxR01),((914,459,1,0),FifthStrict.CloudMiddle.Native3P0914B000.boxR02),((914,497,0,0),FifthStrict.CloudMiddle.Native3P0914B000.boxR03),((914,497,1,0),FifthStrict.CloudMiddle.Native3P0914B000.boxR04),((914,540,0,0),FifthStrict.CloudMiddle.Native3P0914B000.boxR05),((914,540,1,0),FifthStrict.CloudMiddle.Native3P0914B000.boxR06),((914,670,0,0),FifthStrict.CloudMiddle.Native3P0914B000.boxR07),((914,920,0,0),FifthStrict.CloudMiddle.Native3P0914B000.boxR08),((914,920,1,0),FifthStrict.CloudMiddle.Native3P0914B000.boxR09),((914,974,0,0),FifthStrict.CloudMiddle.Native3P0914B000.boxR10)]
theorem okrows000 : ∀ x ∈ rows000, hybridView.lookup x.1 = some x.2 ∧
    (∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w ∨ native3View.has (nativeCoord p)) :=
  (List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0914B000.source_R00,FifthStrict.CloudMiddle.Native3P0914B000.areaR00⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0914B000.source_R01,FifthStrict.CloudMiddle.Native3P0914B000.areaR01⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0914B000.source_R02,FifthStrict.CloudMiddle.Native3P0914B000.areaR02⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0914B000.source_R03,FifthStrict.CloudMiddle.Native3P0914B000.areaR03⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0914B000.source_R04,FifthStrict.CloudMiddle.Native3P0914B000.areaR04⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0914B000.source_R05,FifthStrict.CloudMiddle.Native3P0914B000.areaR05⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0914B000.source_R06,FifthStrict.CloudMiddle.Native3P0914B000.areaR06⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0914B000.source_R07,FifthStrict.CloudMiddle.Native3P0914B000.areaR07⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0914B000.source_R08,FifthStrict.CloudMiddle.Native3P0914B000.areaR08⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0914B000.source_R09,FifthStrict.CloudMiddle.Native3P0914B000.areaR09⟩,(List.forall_mem_cons.mpr ⟨⟨FifthStrict.CloudMiddle.Native3P0914B000.source_R10,FifthStrict.CloudMiddle.Native3P0914B000.areaR10⟩,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := rows000
theorem rows_sound : ∀ x ∈ rows, hybridView.lookup x.1 = some x.2 ∧
    (∀ p w, Endpoint.NativeInside p x.2 → U4 < normArea5 p w ∨ native3View.has (nativeCoord p)) := by
  simp only [rows, List.forall_mem_append]
  exact okrows000
theorem keys_exact : CloudMiddle.fastKeysIn (landKeys 914) rows = true := by native_decide
theorem row_parts : rows.all (fun x => decide (x.1.1 = 914)) = true := by native_decide

theorem coverage (id : WormCoverage.Historical.Later.SourceId) (b : Box) (belong : id.1 = 914)
    (lookup : reachableHybrid id = some b) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  obtain ⟨inMask,source⟩ := reachableHybrid_lookup lookup
  rw [belong] at inMask
  obtain ⟨row,mem,suffix⟩ := List.mem_map.mp (CloudMiddle.keysIn_of_fast keys_exact inMask)
  obtain ⟨registered,area⟩ := rows_sound row mem
  have rowPart : row.1.1 = 914 := by
    exact of_decide_eq_true (List.all_eq_true.mp row_parts row mem)
  have same : row.1 = id := Prod.ext (rowPart.trans belong.symm) suffix
  rw [same,source] at registered
  have hb := Option.some.inj registered
  exact area p w (hb ▸ inside)
#print axioms coverage
end FifthStrict.CloudMiddle.HybridToNative0914
