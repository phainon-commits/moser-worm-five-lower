import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0016
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0016
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,12694,0,0),[(63078619955586927,63668139768255964),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12378143575827809,-11839963420357035),(-18846080054108345,-16318180760227671),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((768,12694,1,0),[(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-10763603109415486,-8711904352069801),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((768,12704,0,0),[(63668139768255964,66026219018932111),(346637649849393573,350174768725407793),(6189958033024885,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-11839963420357035),(-13598483966856393,-12238635570170754),(-12621394881205106,-10763603109415486),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]),((768,12844,0,0),[(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-9719782566789585,-8610882487532389),(-16318180760227671,-13598483966856393),(-8610882487532389,-6844733563840205),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098)]),((768,12909,0,0),[(64847179393594037,66026219018932111),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-12731127788285764,-11839963420357035),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-4419507289228328,-4079545190056918),(-3229080932824647,-2152720621883098)]),((768,12909,1,0),[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-12809786578513507,-11839963420357035),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((768,13045,0,0),[(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-9720767594100083,-8610882487532389),(-16318180760227671,-13598483966856393),(-8610882487532389,-6806967458228987),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098)]),((768,13045,1,0),[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-9677894766799397,-8610882487532389),(-13598483966856393,-10878787173485114),(-8610882487532389,-6728026922808556),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((768,13150,4,0),[(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12804656077818006,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,14003,0,0),[(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-8610882487532389,-7059473120408574),(-4079545190056918,-2719696793371279),(-2421810699618486,-2152720621883098)]),((768,14469,2,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-4368245201577771),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,14826,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11301783264886261,-10763603109415486),(-19037877553598949,-16318180760227671),(-12057810820956260,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14826,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11839963420357035,-11301783264886261),(-19037877553598949,-16318180760227671),(-12506610736782388,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14826,2,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-12904050881882043,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-10444748255797)]),((768,14826,3,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-12378143575827809),(-19037877553598949,-16318180760227671),(-12616935957286039,-9068354534800981),(-5439393586742557,-2719696793371279),(-2152720621883098,-521736612511319)]),((768,14826,8,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-12279205616909972,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L12694S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12694S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12694S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L12694S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12694S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12694S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L12704S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12704S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12704S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L12844S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12844S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12844S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L12909S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12909S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12909S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L12909S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12909S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12909S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L13045S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L13045S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L13045S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L13045S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L13045S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L13045S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L13150S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L13150S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L13150S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L14003S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14003S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14003S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L14469S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14469S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14469S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L14826S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L14826S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L14826S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L14826S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L14826S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0016
