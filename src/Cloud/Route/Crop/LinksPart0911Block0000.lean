import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0911Block0000
import Cloud.Route.Crop.Target0911
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0911Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((911,260,0,0),[(4716158501352293,5895198126690366),(438602740625763297,445676978377791737),(224607048626902978,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10249548557004549,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388)]),((911,260,1,0),[(4716158501352293,5895198126690366),(438602740625763297,445676978377791737),(224607048626902978,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(10795574343314173,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388)]),((911,260,2,0),[(4716158501352293,9432317002704587),(445676978377791737,452751216129820178),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8730756059822004,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388)]),((911,260,3,0),[(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,15404927857422554),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388)]),((911,260,4,0),[(4716158501352293,9432317002704587),(445676978377791737,452751216129820178),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,16387202567828780),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388)]),((911,260,5,0),[(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(9404409536115665,10763603109415485),(-16318180760227671,-12861423050401085),(12916323731298582,14655621833724413),(-6799241983428197,-5439393586742557),(5022549052144428,8610882487532388)]),((911,599,0,0),[(0,4716158501352293),(431528502873734856,438602740625763297),(221069929750888758,222838489188895868),(-23117422743655867,-21757574346970227),(10763603109415485,11301783264886259),(-19037877553598949,-16318180760227671),(12916323731298582,15205606464250480),(-5439393586742557,-2719696793371279),(4449075807689817,8610882487532388)]),((911,599,1,0),[(0,4716158501352293),(431528502873734856,438602740625763297),(221069929750888758,222838489188895868),(-23117422743655867,-21757574346970227),(10763603109415485,11301783264886259),(-21757574346970227,-19037877553598949),(12916323731298582,15191091903083421),(-5439393586742557,-2719696793371279),(5123854823602350,8610882487532388)]),((911,599,2,0),[(0,4716158501352293),(431528502873734856,438602740625763297),(219301370312881648,222838489188895868),(-23117422743655867,-21757574346970227),(10763603109415485,12668387241156940),(-16318180760227671,-10878787173485114),(12916323731298582,15223959533451941),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((911,1464,0,0),[(4716158501352293,5895198126690366),(438602740625763297,445676978377791737),(224607048626902978,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,6807796120560424),(-13598483966856393,-10878787173485114),(5884423449248620,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((911,1464,1,0),[(4716158501352293,5895198126690366),(438602740625763297,445676978377791737),(224607048626902978,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,6940376328982688),(-16318180760227671,-13598483966856393),(5655321373036611,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((911,1464,2,0),[(4716158501352293,9432317002704587),(445676978377791737,452751216129820178),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8430618166255526),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((911,1704,0,0),[(0,1179039625338073),(431528502873734856,438602740625763297),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(8610882487532388,12111692607474061),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((911,1704,4,0),[(0,4716158501352293),(431528502873734856,438602740625763297),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,12712155023775578),(-1359848396685640,0),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0911.rows batchQueries = true := by native_decide
theorem linksP911L260S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L260S0O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L260S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP911L260S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L260S1O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L260S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP911L260S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L260S2O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L260S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP911L260S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L260S3O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L260S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP911L260S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L260S4O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L260S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP911L260S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L260S5O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L260S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP911L599S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L599S0O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L599S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP911L599S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L599S1O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L599S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP911L599S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L599S2O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L599S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP911L1464S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L1464S0O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L1464S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP911L1464S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L1464S1O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L1464S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP911L1464S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L1464S2O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L1464S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP911L1704S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L1704S0O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L1704S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP911L1704S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L1704S1O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L1704S1O0.localLedger at h
  simp at h
theorem linksP911L1704S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L1704S3O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L1704S3O0.localLedger at h
  simp at h
theorem linksP911L1704S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L1704S4O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L1704S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0911Block0000
