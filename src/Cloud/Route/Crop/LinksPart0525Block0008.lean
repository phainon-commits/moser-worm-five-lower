import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0525Block0008
import Cloud.Route.Crop.Target0525
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0525Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((525,2105,0,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-13598483966856393,-12238635570170754),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(0,1386749117835864),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]),((525,2105,1,0),[(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(0,2144120548034671),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]),((525,2120,0,0),[(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(-10538825074313705,-10198862975142295),(1530821071355296,3370823264328833),(-13598483966856393,-10878787173485114),(0,538180155470774),(-2719696793371279,0),(-2453393182797338,0)]),((525,2120,1,0),[(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(-10878787173485114,-10538825074313705),(2209034352199678,2901968999506009),(-13598483966856393,-10878787173485114),(0,538180155470774),(-2719696793371279,0),(-1297572080606405,0)]),((525,2120,2,0),[(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(-10538825074313705,-10198862975142295),(827618937474502,4119043380084823),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((525,2120,3,0),[(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(-10878787173485114,-10538825074313705),(828027504032697,4116049387052547),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((525,2120,4,0),[(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(-10878787173485114,-10198862975142295),(521570159469091,4305441243766194),(-16318180760227671,-13598483966856393),(0,538180155470774),(-5439393586742557,0),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0525.rows batchQueries = true := by native_decide
theorem linksP525L2105S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L2105S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L2105S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP525L2105S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L2105S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L2105S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP525L2120S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L2120S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L2120S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP525L2120S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L2120S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L2120S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP525L2120S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L2120S2O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L2120S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP525L2120S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L2120S3O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L2120S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP525L2120S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L2120S4O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L2120S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0525Block0008
