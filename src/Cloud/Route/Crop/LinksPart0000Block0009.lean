import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0009
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,6123,3,0),[(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16146135328126773,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((0,6124,6,0),[(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-11839963420357035),(-16318180760227671,-13650554585748049),(-16575392503873875,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((0,6211,0,0),[(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-14713379598225514,-12916323731298583),(-4419507289228328,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,6211,1,0),[(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-14973165239130754,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,6217,0,0),[(63078619955586927,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-12378143575827809,-11839963420357035),(-16318180760227671,-14958332363542032),(-15069044353181680,-13426554187193925),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((0,6217,1,0),[(61310060517579817,63668139768255964),(38908307636156421,42445426512170641),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-12916323731298583,-11839963420357035),(-16318180760227671,-13598483966856393),(-14757483889808308,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((0,6531,0,0),[(58951981266903670,61310060517579817),(35371188760142201,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12513031068411168,-8610882487532389),(-5439393586742557,-2719696793371279),(-2690900777353873,-2152720621883098)]),((0,6641,0,0),[(58951981266903670,61310060517579817),(24759832132099540,28296951008113761),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-11032693187150874,-10763603109415486),(-21757574346970227,-19037877553598949),(-12916323731298583,-11256603153424478),(-5439393586742557,-2719696793371279),(-1614540466412324,-1345450388676937)]),((0,6653,0,0),[(58362461454234633,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-7534522176590841,-6458161865649292),(-19037877553598949,-16318180760227671),(-10647991743813213,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,6660,1,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-11466083946779961,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,6660,3,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-11367603553584265,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,6731,0,0),[(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-8610882487532389,-5795622552660039),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((0,6731,1,0),[(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-16318180760227671,-13598483966856393),(-8610882487532389,-6111781011108971),(-5439393586742557,-4079545190056918),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L6123S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6123S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6123S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L6124S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6124S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6124S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L6211S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6211S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6211S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L6211S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6211S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6211S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L6217S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6217S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6217S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L6217S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6217S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6217S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L6531S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6531S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6531S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L6641S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6641S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6641S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L6653S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6653S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6653S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L6660S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6660S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6660S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L6660S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6660S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6660S2O0.localLedger at h
  simp at h
theorem linksP0L6660S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6660S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6660S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L6718S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6718S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6718S0O0.localLedger at h
  simp at h
theorem linksP0L6731S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6731S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6731S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L6731S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6731S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6731S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L6748S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6748S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6748S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0009
