import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0002Block0005
import Cloud.Route.Crop.Target0002
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0002Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((2,950,6,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-21757574346970227,-16318180760227671),(-12587215802625095,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3152292037162188)]),((2,950,7,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-8072702332061615),(-21757574346970227,-16318180760227671),(-12916323731298583,-8697982824901674),(-8159090380113836,-5439393586742557),(0,3059129494406491)]),((2,950,10,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-21703737956736670,-16318180760227671),(-8610882487532389,-6534339712914307),(-16318180760227671,-11587030456644801),(-12147237177461090,-9580882907370193),(-8159090380113836,-5439393586742557),(0,3227712559113866)]),((2,950,11,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3741954461269300)]),((2,950,12,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12695557277564881,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,950,15,0),[(56593902016227524,58951981266903670),(42445426512170641,49519664264199081),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12486797060149779,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,950,18,0),[(56593902016227524,58951981266903670),(42445426512170641,49519664264199081),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12299509285182039,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,950,19,0),[(56593902016227524,58951981266903670),(49519664264199081,56593902016227522),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12090852830702352,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,950,20,0),[(56593902016227524,58951981266903670),(42445426512170641,49519664264199081),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12498895530188747,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,959,0,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5919981710178518,-5381801554707744),(-19300015514661557,-16318180760227671),(-10136488750807161,-8610882487532389),(-7505060708692493,-5439393586742557),(0,2563577170416674)]),((2,959,1,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-21757574346970227,-16318180760227671),(-9655365239447498,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3490165772150390)]),((2,959,2,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-21757574346970227,-16318180760227671),(-11754959958974252,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3435619614615559)]),((2,959,3,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-11638898233409243,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4143536476874255)]),((2,971,0,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-21690043410989762,-16318180760227671),(-8155300510955411,-4305441243766195),(-8159090380113836,-5439393586742557),(0,3451887337045562)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0002.rows batchQueries = true := by native_decide
theorem linksP2L950S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L950S6O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L950S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP2L950S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L950S7O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L950S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP2L950S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L950S10O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L950S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP2L950S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L950S11O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L950S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP2L950S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L950S12O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L950S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP2L950S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L950S15O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L950S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP2L950S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L950S16O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L950S16O0.localLedger at h
  simp at h
theorem linksP2L950S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L950S17O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L950S17O0.localLedger at h
  simp at h
theorem linksP2L950S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L950S18O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L950S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP2L950S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L950S19O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L950S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP2L950S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L950S20O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L950S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP2L959S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L959S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L959S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP2L959S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L959S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L959S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP2L959S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L959S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L959S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP2L959S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L959S3O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L959S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP2L971S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L971S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L971S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0002Block0005
