import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0030
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0030
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,10172,7,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12085564523875908,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((0,10172,8,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12671770345197021,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((0,10172,9,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12812996744327896,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((0,10181,0,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-10878787173485114,-8159090380113836),(-11211662993750845,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((0,10181,1,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12626228504613170,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((0,10418,0,0),[(64847179393594037,66026219018932111),(28296951008113761,35371188760142201),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12849932746455798,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,0)]),((0,10473,0,0),[(62489100142917890,63668139768255964),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-17678029156913310,-16318180760227671),(-14684236624892814,-12916323731298583),(-2719696793371279,-2379734694199870),(-2152720621883098,-1076360310941549)]),((0,10473,2,0),[(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-14911021328880564,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((0,10473,3,0),[(61310060517579817,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-14243583540648614,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((0,10473,4,0),[(61310060517579817,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-14604301694674660,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((0,10473,5,0),[(61310060517579817,63668139768255964),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10950022590375068),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((0,10473,6,0),[(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11708751585645550,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-11373676567609781),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((0,10473,7,0),[(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-16318180760227671,-13811541338891945),(-14231263853795949,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-1081836688088431)]),((0,10536,2,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17111475062782205,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]),((0,10536,3,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15542730800260688,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L10172S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10172S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10172S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L10172S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10172S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10172S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L10172S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10172S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10172S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L10181S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10181S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10181S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L10181S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10181S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10181S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L10418S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10418S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10418S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L10473S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10473S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10473S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L10473S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10473S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10473S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L10473S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10473S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10473S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L10473S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10473S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10473S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L10473S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10473S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10473S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L10473S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10473S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10473S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L10473S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10473S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10473S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L10473S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10473S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10473S8O0.localLedger at h
  simp at h
theorem linksP0L10536S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10536S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10536S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP0L10536S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L10536S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L10536S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0030
