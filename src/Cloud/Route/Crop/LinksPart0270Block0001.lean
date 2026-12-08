import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0001
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,497,0,0),[(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,11142554717036889),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-11558711371827934,-10878787173485114),(4305441243766194,5381801554707742)]),((270,497,1,0),[(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10905465777101716),(-21757574346970227,-19037877553598949),(9413500322179490,12916323731298582),(-11558711371827934,-10878787173485114),(4305441243766194,5381801554707742)]),((270,497,2,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,11269400582125615),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-12238635570170754,-10878787173485114),(4305441243766194,6458161865649291)]),((270,497,3,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,11269400582125615),(-21757574346970227,-16318180760227671),(12916323731298582,15329760257625949),(-12238635570170754,-10878787173485114),(4305441243766194,6458161865649291)]),((270,497,4,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,11269400582125615),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-12238635570170754,-10878787173485114),(4305441243766194,6458161865649291)]),((270,600,0,0),[(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(0,1887289268484986),(-21757574346970227,-16318180760227671),(1801622156661114,4305441243766194),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((270,600,1,0),[(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-27196967933712784,-24477271140341506),(0,1509030134342287),(-21757574346970227,-16318180760227671),(2174930934093407,4305441243766194),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((270,600,9,0),[(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(-27196967933712784,-21757574346970227),(383035832051473,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((270,600,10,0),[(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(-27196967933712784,-21757574346970227),(1204573829165114,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((270,624,0,0),[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(1614540466412322,2152720621883097),(-19037877553598949,-16318180760227671),(1889032341684763,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((270,624,3,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-13598483966856393),(1642869909508334,4305441243766194),(-5439393586742557,0),(0,2152720621883097)]),((270,624,4,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-13598483966856393),(215865816763182,4305441243766194),(-5439393586742557,0),(0,2152720621883097)]),((270,624,5,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-13598483966856393),(4305441243766194,8393172716937776),(-5439393586742557,0),(0,2152720621883097)]),((270,865,0,0),[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-24477271140341506,-21757574346970227),(1614540466412322,2152720621883097),(-19037877553598949,-16318180760227671),(1889032341684763,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,865,4,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-13598483966856393),(1642869909508334,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L497S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L497S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L497S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L497S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L497S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L497S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L497S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L497S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L497S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L497S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L497S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L497S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L497S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L497S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L497S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L497S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L497S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L497S5O0.localLedger at h
  simp at h
theorem linksP270L600S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L600S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L600S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L600S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L600S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L600S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L600S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L600S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L600S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L600S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L600S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L600S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L624S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L624S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L624S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L624S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L624S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L624S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L624S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L624S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L624S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L624S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L624S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L624S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L865S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L865S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L865S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L865S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L865S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L865S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0001
