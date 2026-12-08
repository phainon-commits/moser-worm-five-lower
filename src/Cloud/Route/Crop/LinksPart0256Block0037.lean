import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0037
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0037
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,12720,1,0),[(66026219018932111,67205258644270184),(154748950825622130,155633230544625685),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-8610882487532389,-7700195555650962),(-18357953355256130,-17678029156913310),(-13454503886769358,-12916323731298583),(-5439393586742557,-4079545190056918),(-1076360310941549,-72228370535797)]),((256,12720,2,0),[(66026219018932111,67205258644270184),(154748950825622130,155633230544625685),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-8610882487532389,-7700195555650962),(-18357953355256130,-17678029156913310),(-13454503886769358,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((256,12720,3,0),[(66026219018932111,67205258644270184),(154748950825622130,155633230544625685),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-8610882487532389,-7700133586120090),(-18357953355256130,-17678029156913310),(-13454503886769358,-12916323731298583),(-4079545190056918,-2719696793371279),(-1076360310941549,-141126959651103)]),((256,12720,4,0),[(66026219018932111,67205258644270184),(154748950825622130,155633230544625685),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(-8610882487532389,-7774611594741752),(-18357953355256130,-17678029156913310),(-13454503886769358,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3266910449118617)]),((256,12732,0,0),[(68384298269608258,70742377520284405),(153864671106618575,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-6663174367598480),(-18017991256084720,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-7518236439762328,-4305441243766195)]),((256,12732,1,0),[(68384298269608258,70742377520284405),(153864671106618575,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6790671633337309),(-18017991256084720,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-7518314261963889,-4305441243766195)]),((256,12732,2,0),[(68384298269608258,70742377520284405),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-6151386747095978),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-7111768198705661,-4305441243766195)]),((256,12732,3,0),[(68384298269608258,70742377520284405),(152096111668611465,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-5755067818159553),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((256,12732,4,0),[(68384298269608258,70742377520284405),(152096111668611465,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-5755067818159553),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]),((256,12732,5,0),[(68384298269608258,70742377520284405),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-5755067818159553),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((256,12732,6,0),[(68384298269608258,70742377520284405),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-5755067818159553),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]),((256,12732,7,0),[(68384298269608258,70742377520284405),(152096111668611465,155633230544625685),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-6203387830409389),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-6175185208678884)]),((256,12732,8,0),[(68384298269608258,70742377520284405),(152096111668611465,155633230544625685),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-5798754175696928),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-5874534265042855)]),((256,12733,0,0),[(70742377520284405,75458536021636699),(153864671106618575,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-5515835164801752),(-18017991256084720,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-8033976419297811,-4305441243766195)]),((256,12733,1,0),[(70742377520284405,75458536021636699),(153864671106618575,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-5653140910241023),(-18017991256084720,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-7958806657773385,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L12720S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12720S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12720S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L12720S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12720S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12720S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L12720S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12720S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12720S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L12720S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12720S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12720S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L12721S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12721S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12721S0O0.localLedger at h
  simp at h
theorem linksP256L12732S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12732S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12732S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L12732S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12732S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12732S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L12732S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12732S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12732S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L12732S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12732S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12732S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L12732S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12732S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12732S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L12732S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12732S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12732S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L12732S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12732S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12732S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L12732S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12732S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12732S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L12732S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12732S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12732S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L12733S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12733S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12733S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP256L12733S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12733S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12733S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0037
