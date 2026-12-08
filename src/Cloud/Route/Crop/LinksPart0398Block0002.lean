import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0398Block0002
import Cloud.Route.Crop.Target0398
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0398Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((398,1137,3,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(8610882487532388,11465205564708638),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]),((398,1281,0,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-23797346941998687,-23117422743655867),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(4409336765153840,8610882487532388),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]),((398,1299,0,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-23797346941998687,-23117422743655867),(6458161865649291,8408562777872397),(-19037877553598949,-16318180760227671),(5351617349141195,8610882487532388),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]),((398,1416,3,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(4305441243766194,7794841764267901),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((398,1416,9,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(4379481862792045,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((398,1428,1,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(4687866027420225,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,7534522176590839)]),((398,1428,5,0),[(0,9432317002704587),(134410517288540364,141484755040568805),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(4305441243766194,8426847392359521),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((398,1428,15,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(5456783966487670,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12744621293345306),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((398,1507,0,0),[(0,2358079250676146),(113187804032455044,120262041784483484),(219301370312881648,222838489188895868),(-23797346941998687,-23117422743655867),(10763603109415485,11729983355728826),(-19037877553598949,-16318180760227671),(10386947977316070,12916323731298582),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388)]),((398,1507,1,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-24477271140341506,-23117422743655867),(10763603109415485,12076442753046647),(-21757574346970227,-16318180760227671),(8948661106496460,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((398,1794,3,0),[(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(4404965030923559,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4681336888824449,8610882487532388)]),((398,1794,5,0),[(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(4391491701990347,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4688044009677499,8610882487532388)]),((398,1794,6,0),[(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(2485497723244996,8610882487532388),(-5439393586742557,0),(1369869626432478,8610882487532388)]),((398,1794,7,0),[(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(1846872884565052,8610882487532388),(-5439393586742557,0),(669363167144643,8610882487532388)]),((398,1794,8,0),[(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(977894329264660,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0398.rows batchQueries = true := by native_decide
theorem linksP398L1137S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1137S3O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1137S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP398L1137S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1137S4O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1137S4O0.localLedger at h
  simp at h
theorem linksP398L1281S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1281S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1281S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP398L1299S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1299S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1299S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP398L1416S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1416S3O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1416S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP398L1416S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1416S9O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1416S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP398L1428S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1428S1O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1428S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP398L1428S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1428S5O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1428S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP398L1428S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1428S15O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1428S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP398L1507S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1507S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1507S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP398L1507S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1507S1O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1507S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP398L1794S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1794S3O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1794S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP398L1794S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1794S5O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1794S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP398L1794S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1794S6O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1794S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP398L1794S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1794S7O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1794S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP398L1794S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1794S8O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1794S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0398Block0002
