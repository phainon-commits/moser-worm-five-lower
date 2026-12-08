import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0015Block0000
import Cloud.Route.Crop.Target0015
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0015Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((15,654,1,0),[(4716158501352293,5895198126690366),(84890853024341283,91965090776369723),(1768559438007110,3537118876014220),(-21757574346970227,-16318180760227671),(4305441243766194,6597484503145685),(-21757574346970227,-16318180760227671),(8987249389255651,11654095179991842),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((15,654,2,0),[(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(0,3537118876014220),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15641456189276112),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((15,654,3,0),[(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(0,3537118876014220),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15465746628518387),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((15,654,5,0),[(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(0,3537118876014220),(-21757574346970227,-16318180760227671),(4675396460771962,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((15,654,6,0),[(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(0,3537118876014220),(-21757574346970227,-16318180760227671),(364796613848592,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((15,761,1,0),[(9432317002704587,18864634005409174),(70742377520284402,84890853024341283),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,2102085750552646),(-21757574346970227,-10878787173485114),(2884598795887225,5826229015727650),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((15,761,3,0),[(9432317002704587,18864634005409174),(56593902016227522,70742377520284402),(0,7074237752028440),(-21757574346970227,-16318180760227671),(429526671148803,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,11740476382572629),(-10878787173485114,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0015.rows batchQueries = true := by native_decide
theorem linksP15L654S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L654S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L654S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP15L654S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L654S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L654S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP15L654S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L654S3O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L654S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP15L654S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L654S5O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L654S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP15L654S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L654S6O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L654S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP15L761S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S0O0.localLedger at h
  simp at h
theorem linksP15L761S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP15L761S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S2O0.localLedger at h
  simp at h
theorem linksP15L761S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S3O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP15L761S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S4O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S4O0.localLedger at h
  simp at h
theorem linksP15L761S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S5O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S5O0.localLedger at h
  simp at h
theorem linksP15L761S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S6O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S6O0.localLedger at h
  simp at h
theorem linksP15L761S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S7O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S7O0.localLedger at h
  simp at h
theorem linksP15L761S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S8O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S8O0.localLedger at h
  simp at h
theorem linksP15L761S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S9O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S9O0.localLedger at h
  simp at h
theorem linksP15L761S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S10O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S10O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0015Block0000
