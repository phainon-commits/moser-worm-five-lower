import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0353Block0000
import Cloud.Route.Crop.Target0353
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0353Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((353,117,1,0),[(56593902016227524,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-8484049592810590,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]),((353,117,4,0),[(56593902016227524,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(-4123823680873299,-2152720621883098),(0,2719696793371278),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]),((353,117,5,0),[(56593902016227524,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(-4123823680873299,-2152720621883098),(2719696793371278,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0353.rows batchQueries = true := by native_decide
theorem linksP353L117S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P353L117S1O0.localLedger k = some b → Target0353.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P353L117S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP353L117S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P353L117S4O0.localLedger k = some b → Target0353.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P353L117S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP353L117S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P353L117S5O0.localLedger k = some b → Target0353.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P353L117S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0353Block0000
