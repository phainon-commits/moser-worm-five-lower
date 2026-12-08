import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0892Block0000
import Cloud.Route.Crop.Target0892
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0892Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((892,336,0,0),[(0,1179039625338073),(374934600857507334,382008838609535774),(0,7074237752028440),(16318180760227669,19037877553598947),(1317451329649588,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,11098225605760696),(0,5439393586742556),(-1614540466412324,-1076360310941549)]),((892,336,1,0),[(0,4716158501352293),(382008838609535774,389083076361564214),(0,7074237752028440),(16318180760227669,21757574346970226),(1456665880754924,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,10561076594460605),(0,5439393586742556),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0892.rows batchQueries = true := by native_decide
theorem linksP892L336S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P892L336S0O0.localLedger k = some b → Target0892.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P892L336S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP892L336S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P892L336S1O0.localLedger k = some b → Target0892.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P892L336S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0892Block0000
