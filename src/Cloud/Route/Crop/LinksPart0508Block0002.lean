import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0508Block0002
import Cloud.Route.Crop.Target0508
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0508Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((508,89,0,0),[(0,1179039625338073),(141484755040568805,148558992792597245),(224607048626902978,226375608064910089),(19037877553598947,21757574346970226),(4305441243766194,7066794892538769),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]),((508,89,1,0),[(0,4716158501352293),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,7208958040392138),(16318180760227669,21757574346970226),(8677822551241742,12686013969810498),(5439393586742556,6799241983428195),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0508.rows batchQueries = true := by native_decide
theorem linksP508L89S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L89S0O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L89S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP508L89S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L89S1O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L89S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0508Block0002
