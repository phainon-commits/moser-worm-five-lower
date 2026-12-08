import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0003
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,1985,3,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4438169890832176),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((768,1994,0,0),[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12234643759605037,-8610882487532389),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]),((768,1994,5,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4961875116812611),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((768,1999,0,0),[(63668139768255964,66026219018932111),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-12773182761894120,-8610882487532389),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]),((768,1999,5,0),[(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4784570200922886),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((768,2005,0,0),[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4503897945809813),(-6799241983428197,-5439393586742557),(-2690900777353873,-2152720621883098)]),((768,2005,1,0),[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4404364070589282),(-6799241983428197,-5439393586742557),(-2690900777353873,-2152720621883098)]),((768,2054,1,0),[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10626982631695515,-8794005333564736),(-13598483966856393,-10878787173485114),(-10322027687967600,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,-810112545002987)]),((768,2055,1,0),[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10549012712066775,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,-529456142560602)]),((768,2055,2,0),[(63668139768255964,66026219018932111),(360786125353450453,367860363105478894),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10379412194131585,-9687242798473938),(-18608591915102202,-16318180760227671),(-12916323731298583,-11436874680460745),(-6799241983428197,-5439393586742557),(-2152720621883098,-1295100505130903)]),((768,2061,0,0),[(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-8610882487532389,-6688327511949300),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]),((768,2061,1,0),[(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-9272614755468416,-8610882487532389),(-16318180760227671,-13598483966856393),(-8610882487532389,-7127713103114373),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]),((768,2076,0,0),[(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-8610882487532389,-6614978645826212),(-5779355685913967,-5439393586742557),(-2152720621883098,0)]),((768,2076,1,0),[(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-9342283640263986,-8610882487532389),(-16318180760227671,-13598483966856393),(-8610882487532389,-7024599406622038),(-6799241983428197,-5439393586742557),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L1985S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1985S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1985S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L1994S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1994S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1994S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L1994S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1994S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1994S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L1999S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1999S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1999S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L1999S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1999S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1999S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L2005S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2005S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2005S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L2005S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2005S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2005S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L2054S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2054S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2054S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L2054S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2054S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2054S3O0.localLedger at h
  simp at h
theorem linksP768L2054S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2054S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2054S4O0.localLedger at h
  simp at h
theorem linksP768L2055S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2055S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2055S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L2055S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2055S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2055S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L2061S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2061S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2061S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L2061S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2061S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2061S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L2076S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2076S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2076S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L2076S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2076S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2076S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0003
