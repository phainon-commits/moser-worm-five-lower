import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0671Block0002
import Cloud.Route.Crop.Target0671
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0671Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((671,441,1,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-19037877553598949,-16318180760227671),(699757780885781,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,5439393586742556),(9131966978817664,12916323731298582)]),((671,441,2,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-19037877553598949,-16318180760227671),(4305441243766194,8304069899030176),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582)]),((671,454,2,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-21757574346970227,-19037877553598949),(4700451606794890,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777)]),((671,454,3,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-19037877553598949,-16318180760227671),(4531321624948767,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777)]),((671,454,5,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-16318180760227671,-13598483966856393),(4375396917786035,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0671.rows batchQueries = true := by native_decide
theorem linksP671L430S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L430S19O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L430S19O0.localLedger at h
  simp at h
theorem linksP671L430S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L430S20O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L430S20O0.localLedger at h
  simp at h
theorem linksP671L430S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L430S21O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L430S21O0.localLedger at h
  simp at h
theorem linksP671L430S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L430S22O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L430S22O0.localLedger at h
  simp at h
theorem linksP671L430S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L430S24O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L430S24O0.localLedger at h
  simp at h
theorem linksP671L430S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L430S25O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L430S25O0.localLedger at h
  simp at h
theorem linksP671L441S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L441S0O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L441S0O0.localLedger at h
  simp at h
theorem linksP671L441S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L441S1O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L441S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP671L441S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L441S2O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L441S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP671L454S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L454S0O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L454S0O0.localLedger at h
  simp at h
theorem linksP671L454S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L454S1O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L454S1O0.localLedger at h
  simp at h
theorem linksP671L454S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L454S2O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L454S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP671L454S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L454S3O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L454S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP671L454S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L454S4O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L454S4O0.localLedger at h
  simp at h
theorem linksP671L454S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L454S5O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L454S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP671L459S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L459S0O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L459S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0671Block0002
