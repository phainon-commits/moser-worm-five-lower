import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0671Block0003
import Cloud.Route.Crop.Target0671
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0671Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((671,459,1,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(198078657056796327,205152894808824767),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(13992684042240130,14530864197710904),(1566342582912233,5439393586742556),(10719516111655259,12916323731298582)]),((671,459,3,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(198078657056796327,205152894808824767),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(13992684042240130,14530864197710904),(1580099098190014,5439393586742556),(10736706171288948,12916323731298582)]),((671,459,8,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-13598483966856393,-10878787173485114),(8610882487532388,12223751533690264),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777)]),((671,507,4,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(205152894808824767,212227132560853208),(-16318180760227671,-13598483966856393),(4559589819089846,8610882487532388),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(0,5439393586742556),(4901435368661419,8610882487532388)]),((671,761,0,0),[(0,1179039625338073),(311266461089251372,318340698841279812),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12124639915970796),(-10878787173485114,-8159090380113836),(10002357862961199,12916323731298582),(0,679924198342819),(2152720621883097,4305441243766194)]),((671,761,1,0),[(0,4716158501352293),(311266461089251372,318340698841279812),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,17022943661595326),(0,1359848396685639),(2152720621883097,4305441243766194)]),((671,761,2,0),[(0,4716158501352293),(311266461089251372,318340698841279812),(222838489188895868,226375608064910089),(-20681676645782402,-16318180760227671),(8610882487532388,11596957110799467),(-8159090380113836,-5439393586742557),(12916323731298582,15457702839295933),(0,1359848396685639),(2226130736961116,4305441243766194)]),((671,761,3,0),[(0,4716158501352293),(318340698841279812,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,11789175786927222),(-10878787173485114,-8159090380113836),(12916323731298582,15579777771083408),(0,1359848396685639),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0671.rows batchQueries = true := by native_decide
theorem linksP671L459S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L459S1O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L459S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP671L459S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L459S2O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L459S2O0.localLedger at h
  simp at h
theorem linksP671L459S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L459S3O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L459S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP671L459S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L459S8O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L459S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP671L507S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L507S0O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L507S0O0.localLedger at h
  simp at h
theorem linksP671L507S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L507S1O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L507S1O0.localLedger at h
  simp at h
theorem linksP671L507S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L507S2O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L507S2O0.localLedger at h
  simp at h
theorem linksP671L507S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L507S3O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L507S3O0.localLedger at h
  simp at h
theorem linksP671L507S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L507S4O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L507S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP671L761S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L761S0O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L761S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP671L761S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L761S1O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L761S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP671L761S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L761S2O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L761S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP671L761S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L761S3O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L761S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP671L761S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L761S4O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L761S4O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0671Block0003
