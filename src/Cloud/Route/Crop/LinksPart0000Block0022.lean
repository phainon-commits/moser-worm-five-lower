import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0022
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0022
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,8897,12,0),[(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10389583123530038,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-1359848396685640,-679924198342820),(-4305441243766195,-2152720621883098)]),((0,8937,0,0),[(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-10878787173485114,-8701803318537565),(-12916323731298583,-11839963420357035),(-13247596990672911,-10878787173485114),(-12916323731298583,-10694288027406641),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]),((0,8978,0,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12378143575827809,-11839963420357035),(-10878787173485114,-8159090380113836),(-15411387820728055,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,8978,1,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-12378143575827809),(-10878787173485114,-8159090380113836),(-16094862747089086,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,9360,2,0),[(56593902016227524,61310060517579817),(7074237752028440,14148475504056880),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-11509317782626777,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-5061367198628600),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((0,9360,4,0),[(56593902016227524,61310060517579817),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-12916323731298583,-9272520360020225),(-10878787173485114,-5439393586742557),(-16507507044530743,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((0,9363,1,0),[(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-16318180760227671,-14408269010094476),(-15069044353181680,-13992684042240132),(-18228980259919411,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,9363,2,0),[(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-14583513078794718,-12916323731298583),(-18668237588567097,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,9363,4,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-13598483966856393,-10878787173485114),(-16867436167902074,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,9364,0,0),[(60131020892241743,61310060517579817),(28296951008113761,35371188760142201),(7074237752028440,7958517471031995),(-16318180760227671,-14923446940396463),(-13790774340290215,-12916323731298583),(-17868614467528210,-16318180760227671),(-16491291203568448,-15069044353181680),(-2719696793371279,-1248057704863242),(-3651770779451131,-2152720621883098)]),((0,9364,3,0),[(58951981266903670,61310060517579817),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-13598483966856393,-11554872593577554),(-14051344688394528,-12916323731298583),(-17474575440867145,-16318180760227671),(-16496727949038610,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,9364,5,0),[(58951981266903670,61310060517579817),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-13598483966856393,-10878787173485114),(-17040249733955416,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,9364,6,0),[(58951981266903670,61310060517579817),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-14814335890352353,-12916323731298583),(-16318180760227671,-13598483966856393),(-17014855196664569,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L8897S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8897S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8897S9O0.localLedger at h
  simp at h
theorem linksP0L8897S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8897S10O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8897S10O0.localLedger at h
  simp at h
theorem linksP0L8897S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8897S12O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8897S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L8937S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8937S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8937S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L8978S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8978S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8978S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L8978S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8978S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8978S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L9360S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9360S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9360S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L9360S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9360S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9360S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L9363S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9363S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9363S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L9363S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9363S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9363S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L9363S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9363S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9363S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L9364S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9364S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9364S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L9364S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9364S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9364S1O0.localLedger at h
  simp at h
theorem linksP0L9364S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9364S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9364S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L9364S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9364S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9364S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L9364S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9364S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9364S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0022
