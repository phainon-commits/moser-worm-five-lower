import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0398Block0004
import Cloud.Route.Crop.Target0398
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0398Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((398,2588,2,0),[(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17034939089274820),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((398,2588,3,0),[(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,16266708579654498),(-5439393586742557,0),(8610882487532388,13694242384437305),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((398,2833,0,0),[(0,2358079250676146),(120262041784483484,127336279536511924),(225491328345906533,226375608064910089),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4812496842068225,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((398,3853,1,0),[(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-10878787173485114,0),(8610882487532388,12598460390174714),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]),((398,3853,2,0),[(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-10878787173485114,0),(8610882487532388,12598460390174714),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]),((398,3853,3,0),[(0,9432317002704587),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(-10878787173485114,0),(8610882487532388,12598542535831917),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]),((398,3860,0,0),[(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(8610882487532388,12713880803152786),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,9687242798473936)]),((398,3860,2,0),[(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,12177109373645453),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]),((398,3860,4,0),[(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,14417181813901028),(-2719696793371279,0),(8610882487532388,12916323731298582)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0398.rows batchQueries = true := by native_decide
theorem linksP398L2588S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L2588S2O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L2588S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP398L2588S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L2588S3O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L2588S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP398L2833S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L2833S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L2833S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP398L3853S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L3853S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L3853S0O0.localLedger at h
  simp at h
theorem linksP398L3853S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L3853S1O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L3853S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP398L3853S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L3853S2O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L3853S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP398L3853S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L3853S3O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L3853S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP398L3860S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L3860S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L3860S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP398L3860S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L3860S2O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L3860S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP398L3860S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L3860S4O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L3860S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0398Block0004
