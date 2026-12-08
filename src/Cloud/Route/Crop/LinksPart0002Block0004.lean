import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0002Block0004
import Cloud.Route.Crop.Target0002
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0002Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((2,935,3,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-7534522176590841,-6996342021120067),(-21267018496551000,-16318180760227671),(-8610882487532389,-6050565923245930),(-8159090380113836,-5439393586742557),(0,3028261462272524)]),((2,935,4,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-21098710691852850,-16318180760227671),(-8610882487532389,-6612141017772999),(-8159090380113836,-5439393586742557),(0,2902853866760795)]),((2,935,6,0),[(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4435720653210827),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,935,7,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4338946583841949),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,935,8,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-5005941217870566),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,935,9,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4401807467152817),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,935,10,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-5371652963163440),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,935,12,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4988814568919631),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,950,0,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6996342021120067,-6458161865649292),(-21046613771939369,-16318180760227671),(-12195981257523987,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3131476039396511)]),((2,950,1,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-7534522176590841,-6996342021120067),(-21232054710771917,-16318180760227671),(-12817910351665343,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3134678278875557)]),((2,950,2,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8072702332061615,-7534522176590841),(-21427902927911363,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3141827112780060)]),((2,950,3,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-21559096027648397,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3129495176136409)]),((2,950,4,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6996342021120067,-6458161865649292),(-21757574346970227,-16318180760227671),(-11647352030341772,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3340536736978752)]),((2,950,5,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-7534522176590841,-6996342021120067),(-21757574346970227,-16318180760227671),(-12119369623542862,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3247374914798995)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0002.rows batchQueries = true := by native_decide
theorem linksP2L935S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L935S3O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L935S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP2L935S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L935S4O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L935S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP2L935S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L935S6O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L935S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP2L935S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L935S7O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L935S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP2L935S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L935S8O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L935S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP2L935S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L935S9O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L935S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP2L935S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L935S10O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L935S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP2L935S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L935S12O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L935S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP2L938S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L938S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L938S0O0.localLedger at h
  simp at h
theorem linksP2L938S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L938S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L938S1O0.localLedger at h
  simp at h
theorem linksP2L950S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L950S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L950S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP2L950S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L950S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L950S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP2L950S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L950S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L950S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP2L950S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L950S3O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L950S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP2L950S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L950S4O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L950S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP2L950S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L950S5O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L950S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0002Block0004
