import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0778Block0002
import Cloud.Route.Crop.Target0778
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0778Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((778,485,1,0),[(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-7881140821191485,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((778,485,2,0),[(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-7891409028341890,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0778.rows batchQueries = true := by native_decide
theorem linksP778L485S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L485S1O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L485S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP778L485S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L485S2O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L485S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0778Block0002
