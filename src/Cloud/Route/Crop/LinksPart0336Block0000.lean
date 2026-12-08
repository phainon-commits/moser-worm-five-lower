import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0336Block0000
import Cloud.Route.Crop.Target0336
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0336Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((336,247,0,0),[(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-7907939760990131,0),(0,10878787173485113),(-8468054248086050,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0336.rows batchQueries = true := by native_decide
theorem linksP336L247S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P336L247S0O0.localLedger k = some b → Target0336.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P336L247S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP336L247S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P336L247S1O0.localLedger k = some b → Target0336.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P336L247S1O0.localLedger at h
  simp at h
theorem linksP336L247S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P336L247S2O0.localLedger k = some b → Target0336.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P336L247S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0336Block0000
