import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0032
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0032
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,11102,7,0),[(61310060517579817,66026219018932111),(42445426512170641,49519664264199081),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-11906273700694497,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]),((0,11102,11,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-12782618703833387,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]),((0,11122,0,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-19037877553598949,-16318180760227671),(-8610882487532389,-6788201499013689),(-2719696793371279,0),(-2152720621883098,-95093686275913)]),((0,11122,1,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5067606665696344),(-2719696793371279,0),(-2152720621883098,0)]),((0,11122,2,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5285305627651851),(-2719696793371279,0),(-2152720621883098,0)]),((0,11235,0,0),[(66026219018932111,70742377520284405),(22991272694092430,24759832132099540),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12429382289796299,-9625504572478180),(-18017991256084720,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]),((0,11235,1,0),[(66026219018932111,70742377520284405),(22991272694092430,24759832132099540),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-9602193220230970),(-18017991256084720,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]),((0,11235,9,0),[(66026219018932111,70742377520284405),(21222713256085320,24759832132099540),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-12916323731298583,-9219952904017676),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-6301073428342846)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L11102S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11102S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11102S6O0.localLedger at h
  simp at h
theorem linksP0L11102S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11102S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11102S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L11102S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11102S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11102S8O0.localLedger at h
  simp at h
theorem linksP0L11102S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11102S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11102S9O0.localLedger at h
  simp at h
theorem linksP0L11102S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11102S10O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11102S10O0.localLedger at h
  simp at h
theorem linksP0L11102S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11102S11O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11102S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L11102S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11102S12O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11102S12O0.localLedger at h
  simp at h
theorem linksP0L11102S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11102S13O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11102S13O0.localLedger at h
  simp at h
theorem linksP0L11122S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11122S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11122S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L11122S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11122S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11122S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L11122S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11122S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11122S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L11235S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11235S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11235S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L11235S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11235S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11235S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L11235S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11235S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11235S7O0.localLedger at h
  simp at h
theorem linksP0L11235S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11235S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11235S8O0.localLedger at h
  simp at h
theorem linksP0L11235S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L11235S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L11235S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0032
