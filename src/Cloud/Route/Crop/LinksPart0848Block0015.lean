import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0848Block0015
import Cloud.Route.Crop.Target0848
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0848Block0015
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((848,4271,1,0),[(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-3767261088295421),(-679924198342820,0),(-8322340101998493,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]),((848,4325,0,0),[(61310060517579817,63668139768255964),(339563412097365133,353711887601422013),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-7956103056845082,0),(0,10878787173485113),(-8610882487532389,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0848.rows batchQueries = true := by native_decide
theorem linksP848L4271S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4271S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4271S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP848L4325S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L4325S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L4325S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0848Block0015
