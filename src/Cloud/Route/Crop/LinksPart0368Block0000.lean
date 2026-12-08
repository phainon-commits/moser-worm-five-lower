import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0368Block0000
import Cloud.Route.Crop.Target0368
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0368Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((368,330,0,0),[(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(0,3537118876014220),(16318180760227669,21757574346970226),(-12401447722315615,-8610882487532389),(5439393586742556,10878787173485113),(-13985403342938539,-8610882487532389),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292)]),((368,330,1,0),[(66026219018932111,70742377520284405),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(-13637367325463169,-8610882487532389),(5439393586742556,10878787173485113),(-14522580456700306,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0368.rows batchQueries = true := by native_decide
theorem linksP368L330S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P368L330S0O0.localLedger k = some b → Target0368.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P368L330S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP368L330S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P368L330S1O0.localLedger k = some b → Target0368.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P368L330S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0368Block0000
