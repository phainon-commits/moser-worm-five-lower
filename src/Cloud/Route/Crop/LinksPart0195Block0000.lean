import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0195Block0000
import Cloud.Route.Crop.Target0195
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0195Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((195,228,0,0),[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(0,3946972727826013)]),((195,243,0,0),[(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-4305441243766195,-1668893509595131),(-5439393586742557,0),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0195.rows batchQueries = true := by native_decide
theorem linksP195L228S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P195L228S0O0.localLedger k = some b → Target0195.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P195L228S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP195L243S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P195L243S0O0.localLedger k = some b → Target0195.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P195L243S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0195Block0000
