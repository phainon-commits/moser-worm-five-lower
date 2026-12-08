import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0002Block0006
import Cloud.Route.Crop.Target0002
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0002Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((2,971,1,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-21757574346970227,-16318180760227671),(-8588531663013704,-4305441243766195),(-8159090380113836,-5439393586742557),(0,3430816255396991)]),((2,971,2,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-21757574346970227,-16318180760227671),(-8610882487532389,-4496050153243142),(-8159090380113836,-5439393586742557),(0,3375239674267418)]),((2,971,3,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-21623332490429448,-16318180760227671),(-8610882487532389,-4916047207580430),(-8159090380113836,-5439393586742557),(0,3279158078377245)]),((2,979,0,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5919981710178518,-5381801554707744),(-20690987207508043,-16318180760227671),(-10960374384334558,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3135510544086695)]),((2,979,1,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-5919981710178518),(-20866451772446039,-16318180760227671),(-11576827101329031,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3131739770190690)]),((2,979,2,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-21757574346970227,-16318180760227671),(-11174348689254244,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3435619614615559)]),((2,979,3,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-11977396707737753,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,979,4,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-11622201047718774,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3947104593223102)]),((2,979,6,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-11512841398975232,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,998,0,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5944744302369650),(-8159090380113836,-5439393586742557),(0,3658160126314474)]),((2,998,1,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5381801554707744,-4843621399236970),(-21757574346970227,-16318180760227671),(-8610882487532389,-6304948685750206),(-8159090380113836,-5439393586742557),(0,3589489959772270)]),((2,998,3,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4747193206319472),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,998,4,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4747784078590583),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,1007,0,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-3767261088295421,-3229080932824647),(-21475496248197474,-16318180760227671),(-7286007063969073,-4305441243766195),(-8159090380113836,-5439393586742557),(0,3497186343537505)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0002.rows batchQueries = true := by native_decide
theorem linksP2L971S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L971S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L971S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP2L971S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L971S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L971S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP2L971S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L971S3O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L971S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP2L979S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L979S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L979S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP2L979S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L979S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L979S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP2L979S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L979S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L979S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP2L979S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L979S3O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L979S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP2L979S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L979S4O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L979S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP2L979S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L979S5O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L979S5O0.localLedger at h
  simp at h
theorem linksP2L979S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L979S6O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L979S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP2L998S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L998S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L998S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP2L998S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L998S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L998S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP2L998S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L998S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L998S2O0.localLedger at h
  simp at h
theorem linksP2L998S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L998S3O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L998S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP2L998S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L998S4O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L998S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP2L1007S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1007S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1007S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0002Block0006
