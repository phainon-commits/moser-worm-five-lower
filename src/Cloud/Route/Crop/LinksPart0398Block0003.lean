import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0398Block0003
import Cloud.Route.Crop.Target0398
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0398Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((398,1794,9,0),[(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(12916323731298582,14726535153169018),(-21757574346970227,-16318180760227671),(8610882487532388,17177654198298519),(-5439393586742557,0),(5137113420905329,8610882487532388)]),((398,1794,11,0),[(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(3874175102297314,8610882487532388)]),((398,1794,13,0),[(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(1084324116234620,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]),((398,1794,14,0),[(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17064462526704040),(-5439393586742557,0),(673683740483157,8610882487532388)]),((398,1794,15,0),[(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,14578413562864654),(-5439393586742557,0),(3874175102297314,8610882487532388)]),((398,1794,16,0),[(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,14211606542142403),(-5439393586742557,0),(3376510770226246,8610882487532388)]),((398,2382,3,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(0,3080084563328661),(-16318180760227671,-10878787173485114),(610891311886626,4305441243766194),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]),((398,2382,4,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(4305441243766194,8581467857070166),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]),((398,2384,0,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-21757574346970227,-19037877553598949),(5381801554707742,6458161865649291),(-19037877553598949,-16318180760227671),(8610882487532388,12734048282572121),(-3399620991714099,-2719696793371279),(4305441243766194,6458161865649291)]),((398,2408,13,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(8610882487532388,12547115030967048),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((398,2408,14,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(8610882487532388,11419759560724858),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((398,2408,15,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(8610882487532388,12609318028444349),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((398,2408,16,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(8610882487532388,12609318028444349),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((398,2588,0,0),[(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(224607048626902978,226375608064910089),(-16318180760227671,-14772178594960462),(12916323731298582,13402195117529404),(-17278306407378518,-16318180760227671),(8610882487532388,11702945184717974),(-4791080604544214,-1732585937541196),(4305441243766194,7218835695382857)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0398.rows batchQueries = true := by native_decide
theorem linksP398L1794S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1794S9O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1794S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP398L1794S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1794S11O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1794S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP398L1794S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1794S13O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1794S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP398L1794S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1794S14O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1794S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP398L1794S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1794S15O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1794S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP398L1794S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1794S16O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1794S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP398L2382S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L2382S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L2382S0O0.localLedger at h
  simp at h
theorem linksP398L2382S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L2382S1O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L2382S1O0.localLedger at h
  simp at h
theorem linksP398L2382S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L2382S3O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L2382S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP398L2382S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L2382S4O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L2382S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP398L2384S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L2384S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L2384S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP398L2408S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L2408S13O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L2408S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP398L2408S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L2408S14O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L2408S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP398L2408S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L2408S15O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L2408S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP398L2408S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L2408S16O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L2408S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP398L2588S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L2588S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L2588S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0398Block0003
