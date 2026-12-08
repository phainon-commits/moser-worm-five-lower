import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0015Block0004
import Cloud.Route.Crop.Target0015
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0015Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((15,1106,17,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900211919436131,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12915206838590995),(-2719696793371279,0),(0,2152720621883097)]),((15,1106,18,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900214081163952,4305441243766194),(-2719696793371279,0),(8610882487532388,12916233659306036),(-2719696793371279,0),(0,2152720621883097)]),((15,1106,20,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4614267121445826,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17117363609366985),(-2719696793371279,0),(0,2152720621883097)]),((15,1106,21,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(5189257898830876,8610882487532388),(-2719696793371279,0),(12916323731298582,16153789285765482),(-2719696793371279,0),(0,2152720621883097)]),((15,1106,22,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(4538735630799330,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17217881070746133),(-2719696793371279,0),(0,2152720621883097)]),((15,1106,23,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(5113727128760320,8610882487532388),(-2719696793371279,0),(12916323731298582,16395091433224053),(-2719696793371279,0),(0,2152720621883097)]),((15,2006,0,0),[(0,9432317002704587),(81353734148327062,84890853024341283),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9149062643003162),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(320288799739185,4305441243766194)]),((15,2053,3,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(10763603109415485,12633574055749396),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((15,2053,4,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(10763603109415485,12668579634933021),(-10601892177451508,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((15,2053,5,0),[(4716158501352293,9432317002704587),(81353734148327062,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(10763603109415485,12817514034898134),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((15,2393,2,0),[(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(0,7074237752028440),(-16318180760227671,-11575623739508597),(12916323731298582,14657089646914965),(-19488450446526380,-16318180760227671),(8610882487532388,16295780936545040),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((15,2393,4,0),[(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(0,7074237752028440),(-16318180760227671,-11576051041041242),(12916323731298582,14656933281935903),(-19485916180944066,-16318180760227671),(8610882487532388,16292239305798076),(-5439393586742557,0),(0,4305441243766194)]),((15,2393,9,0),[(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(8610882487532388,15170675104388714),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((15,2393,10,0),[(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(8610882487532388,15170510813074308),(-5439393586742557,0),(0,4305441243766194)]),((15,2401,0,0),[(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(1768559438007110,3537118876014220),(-10878787173485114,-8159090380113836),(12916323731298582,13454503886769356),(-10878787173485114,-5439393586742557),(12916323731298582,16088425121637737),(-5439393586742557,0),(3229080932824645,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0015.rows batchQueries = true := by native_decide
theorem linksP15L1106S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S16O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S16O0.localLedger at h
  simp at h
theorem linksP15L1106S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S17O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP15L1106S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S18O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP15L1106S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S20O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP15L1106S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S21O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP15L1106S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S22O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP15L1106S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S23O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP15L2006S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L2006S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L2006S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP15L2053S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L2053S3O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L2053S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP15L2053S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L2053S4O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L2053S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP15L2053S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L2053S5O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L2053S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP15L2393S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L2393S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L2393S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP15L2393S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L2393S4O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L2393S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP15L2393S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L2393S9O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L2393S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP15L2393S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L2393S10O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L2393S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP15L2401S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L2401S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L2401S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0015Block0004
