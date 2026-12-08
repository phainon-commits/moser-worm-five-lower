import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0000
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,28,0,0),[(4716158501352293,7074237752028440),(127336279536511924,141484755040568805),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,1123359156076847),(-27196967933712784,-21757574346970227),(26392534968271,4305441243766194),(-12238635570170754,-10878787173485114),(0,2152720621883097)]),((270,28,1,0),[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(-27196967933712784,-21757574346970227),(4305441243766194,7773967399851054),(-27196967933712784,-21757574346970227),(4129380762525503,8610882487532388),(-13598483966856393,-10878787173485114),(0,4305441243766194)]),((270,80,0,0),[(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,8160841019360987),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-11558711371827934,-10878787173485114),(2152720621883097,4305441243766194)]),((270,80,1,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,7775363876023509),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(2152720621883097,4305441243766194)]),((270,80,3,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4367998764606161,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-12238635570170754,-10878787173485114),(2152720621883097,4305441243766194)]),((270,80,4,0),[(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-27196967933712784,-21757574346970227),(5609409876995345,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12672436877941872),(-12238635570170754,-10878787173485114),(2152720621883097,4305441243766194)]),((270,197,0,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(10763603109415485,11301783264886259),(-19037877553598949,-16318180760227671),(9543828010212129,12916323731298582),(-11558711371827934,-10878787173485114),(2152720621883097,4305441243766194)]),((270,197,1,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(10763603109415485,11822707067736832),(-21757574346970227,-16318180760227671),(8866297835359227,12916323731298582),(-12238635570170754,-10878787173485114),(2152720621883097,4305441243766194)]),((270,325,0,0),[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(5381801554707742,6458161865649291),(-19037877553598949,-16318180760227671),(5397108028833279,8610882487532388),(-11558711371827934,-10878787173485114),(0,2152720621883097)]),((270,344,0,0),[(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,7943181689082201),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-11558711371827934,-10878787173485114),(0,2152720621883097)]),((270,344,1,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,7752762291077572),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(0,4305441243766194)]),((270,344,2,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6258979543633711),(-21757574346970227,-16318180760227671),(5778150747833663,8610882487532388),(-12238635570170754,-10878787173485114),(0,4305441243766194)]),((270,344,4,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4529722666937066,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-12238635570170754,-10878787173485114),(0,4305441243766194)]),((270,344,5,0),[(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4981089994838765,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-12238635570170754,-10878787173485114),(0,4305441243766194)]),((270,344,6,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(5985581502638765,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12269853261779790),(-12238635570170754,-10878787173485114),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L28S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L28S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L28S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L28S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L28S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L28S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L28S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L28S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L28S2O0.localLedger at h
  simp at h
theorem linksP270L80S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L80S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L80S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L80S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L80S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L80S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L80S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L80S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L80S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L80S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L80S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L80S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L197S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L197S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L197S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L197S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L197S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L197S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L325S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L325S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L325S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L344S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L344S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L344S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L344S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L344S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L344S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L344S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L344S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L344S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L344S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L344S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L344S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L344S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L344S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L344S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L344S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L344S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L344S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0000
