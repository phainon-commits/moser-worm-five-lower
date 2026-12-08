import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0018
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0018
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,8524,11,0),[(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530307350472609,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((0,8524,13,0),[(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14064527625223767,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((0,8524,17,0),[(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530272762827470,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((0,8552,1,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-10878787173485114,-9564450173049844),(-13992684042240132,-13454503886769358),(-12202532733973915,-10878787173485114),(-14188868768343735,-12916323731298583),(-2719696793371279,-1086725075267964),(-4064054068346659,-2870412096773038)]),((0,8569,1,0),[(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10792738876988781),(-20728503993843890,-16318180760227671),(-12916323731298583,-10918210603759203),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,8569,2,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-16287281743328266,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,8569,4,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8792490682938058),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,8569,5,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-9493534691877417),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,8569,6,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-9364076018428876),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,8569,7,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16204645373909630,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,8569,12,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8748235790983725),(-2719696793371279,0),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L8524S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8524S11O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8524S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L8524S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8524S12O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8524S12O0.localLedger at h
  simp at h
theorem linksP0L8524S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8524S13O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8524S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L8524S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8524S14O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8524S14O0.localLedger at h
  simp at h
theorem linksP0L8524S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8524S16O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8524S16O0.localLedger at h
  simp at h
theorem linksP0L8524S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8524S17O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8524S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L8552S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8552S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8552S0O0.localLedger at h
  simp at h
theorem linksP0L8552S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8552S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8552S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L8569S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8569S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8569S0O0.localLedger at h
  simp at h
theorem linksP0L8569S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8569S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8569S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L8569S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8569S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8569S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L8569S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8569S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8569S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L8569S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8569S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8569S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L8569S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8569S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8569S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L8569S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8569S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8569S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L8569S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8569S12O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8569S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0018
