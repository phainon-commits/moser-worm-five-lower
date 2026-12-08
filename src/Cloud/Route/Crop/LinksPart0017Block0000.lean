import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0017Block0000
import Cloud.Route.Crop.Target0017
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0017Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((17,154,0,0),[(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-5439393586742557),(-4305441243766195,-230548992700290),(0,2719696793371278),(-3142554173903902,0)]),((17,154,1,0),[(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-3767261088295421,-3229080932824647),(-10878787173485114,-5439393586742557),(-4305441243766195,-748866472374510),(0,2719696793371278),(-3236025843738022,0)]),((17,154,2,0),[(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(-10878787173485114,-5439393586742557),(-4305441243766195,-1267183231472789),(0,2719696793371278),(-3329497513572141,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0017.rows batchQueries = true := by native_decide
theorem linksP17L154S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P17L154S0O0.localLedger k = some b → Target0017.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P17L154S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP17L154S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P17L154S1O0.localLedger k = some b → Target0017.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P17L154S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP17L154S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P17L154S2O0.localLedger k = some b → Target0017.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P17L154S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0017Block0000
