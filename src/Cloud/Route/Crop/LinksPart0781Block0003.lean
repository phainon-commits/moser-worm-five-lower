import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0781Block0003
import Cloud.Route.Crop.Target0781
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0781Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((781,822,1,0),[(56593902016227524,66026219018932111),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(1824060170868584,8610882487532388),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]),((781,822,7,0),[(56593902016227524,66026219018932111),(438602740625763297,452751216129820178),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(8610882487532388,17080135773983230),(-21757574346970227,-10878787173485114),(507998111632047,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0781.rows batchQueries = true := by native_decide
theorem linksP781L822S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L822S1O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L822S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP781L822S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L822S4O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L822S4O0.localLedger at h
  simp at h
theorem linksP781L822S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L822S5O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L822S5O0.localLedger at h
  simp at h
theorem linksP781L822S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L822S6O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L822S6O0.localLedger at h
  simp at h
theorem linksP781L822S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L822S7O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L822S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0781Block0003
