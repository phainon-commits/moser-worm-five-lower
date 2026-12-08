import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0667Block0000
import Cloud.Route.Crop.Target0667
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0667Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((667,288,0,0),[(56593902016227524,66026219018932111),(316572139403272702,318340698841279812),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(1198769589965359,3995113685826812),(-17678029156913310,-16318180760227671),(-1614540466412324,-1076360310941549),(0,5439393586742556),(4305441243766194,7768894545230784)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0667.rows batchQueries = true := by native_decide
theorem linksP667L288S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P667L288S0O0.localLedger k = some b → Target0667.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P667L288S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0667Block0000
