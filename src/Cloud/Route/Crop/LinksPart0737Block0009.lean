import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0737Block0009
import Cloud.Route.Crop.Target0737
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0737Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((737,1237,9,0),[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8217607991944067,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]),((737,1284,1,0),[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(198078657056796327,205152894808824767),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-16021661599033776,-12916323731298583)]),((737,1316,0,0),[(70742377520284405,75458536021636699),(328952055469322472,332489174345336692),(219301370312881648,226375608064910089),(16318180760227669,19399599109621973),(-8610882487532389,-8072702332061615),(7474415334524102,10878787173485113),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,-2824425660833972)]),((737,1523,0,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8400480798125103,-4305441243766195),(0,5439393586742556),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-4305441243766195,0)]),((737,1570,2,0),[(57772941641565597,58951981266903670),(311266461089251372,314803579965265592),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-8610882487532389,-6937634537529544),(-5439393586742557,-2719696793371279),(-4305441243766195,-71597866587965)]),((737,1578,1,0),[(57772941641565597,58951981266903670),(314803579965265592,318340698841279812),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-8610882487532389,-6493001712366629),(-5439393586742557,-2719696793371279),(-4305441243766195,-71597866587965)]),((737,1578,2,0),[(57772941641565597,58951981266903670),(314803579965265592,318340698841279812),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-5919981710178518,-5381801554707744),(0,5439393586742556),(-8610882487532389,-7060546057983799),(-5439393586742557,-2719696793371279),(-4305441243766195,-181109556854928)]),((737,1663,0,0),[(57772941641565597,58951981266903670),(318340698841279812,321877817717294032),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(0,3522670952820899),(-8610882487532389,-7205502878758018),(-5439393586742557,-2719696793371279),(-4305441243766195,-1051427662828485)]),((737,1780,0,0),[(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6666674204940902),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((737,1780,1,0),[(57772941641565597,58951981266903670),(325414936593308252,328952055469322472),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-8610882487532389,-6827271126501054),(-5439393586742557,0),(-4305441243766195,-68407876899906)]),((737,1780,3,0),[(57772941641565597,58951981266903670),(325414936593308252,328952055469322472),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,4960765429864428),(-8610882487532389,-6827270405925113),(-5439393586742557,0),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0737.rows batchQueries = true := by native_decide
theorem linksP737L1237S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1237S9O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1237S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP737L1284S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1284S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1284S0O0.localLedger at h
  simp at h
theorem linksP737L1284S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1284S1O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1284S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP737L1284S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1284S10O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1284S10O0.localLedger at h
  simp at h
theorem linksP737L1284S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1284S18O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1284S18O0.localLedger at h
  simp at h
theorem linksP737L1284S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1284S19O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1284S19O0.localLedger at h
  simp at h
theorem linksP737L1316S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1316S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1316S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP737L1523S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1523S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1523S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP737L1570S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1570S2O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1570S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP737L1578S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1578S1O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1578S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP737L1578S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1578S2O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1578S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP737L1663S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1663S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1663S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP737L1780S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1780S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1780S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP737L1780S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1780S1O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1780S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP737L1780S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1780S3O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1780S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP737L1784S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1784S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1784S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0737Block0009
