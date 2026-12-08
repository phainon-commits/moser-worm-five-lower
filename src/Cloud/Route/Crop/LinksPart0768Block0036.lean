import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0036
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0036
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,19246,1,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12842253568659176,-10763603109415486),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]),((768,19248,1,0),[(61310060517579817,63668139768255964),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-10763603109415486,-9054504344650951),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((768,19248,4,0),[(61310060517579817,63668139768255964),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-16318180760227671,-13598483966856393),(-10763603109415486,-8691507008925485),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((768,19248,5,0),[(61310060517579817,63668139768255964),(350174768725407793,353711887601422013),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12475143906041965,-11839963420357035),(-16318180760227671,-13598483966856393),(-10763603109415486,-9514889680446497),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((768,19304,1,0),[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12877587730471614,-10763603109415486),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]),((768,19304,3,0),[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12877587730471614,-10763603109415486),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]),((768,19305,3,0),[(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-11839963420357035),(-13598483966856393,-10878787173485114),(-12792051763468892,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((768,19411,1,0),[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12834358938656380,-10763603109415486),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]),((768,19417,1,0),[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-11807598031418959,-10763603109415486),(-13598483966856393,-10878787173485114),(-10763603109415486,-9115139368881986),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]),((768,20483,0,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8072702332061615,-7534522176590841),(-13598483966856393,-10878787173485114),(-12916323731298583,-9625428912004440),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,20483,1,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-8072702332061615),(-13598483966856393,-10878787173485114),(-12916323731298583,-9857664772981159),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,20483,2,0),[(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8821823167743078),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,20554,1,0),[(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12323286129486734,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,20599,2,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-5415656374114582),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,20599,3,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4984792314020434),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L19246S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L19246S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L19246S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L19248S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L19248S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L19248S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L19248S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L19248S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L19248S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L19248S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L19248S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L19248S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L19304S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L19304S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L19304S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L19304S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L19304S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L19304S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L19305S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L19305S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L19305S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L19411S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L19411S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L19411S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L19417S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L19417S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L19417S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L20483S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L20483S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L20483S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L20483S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L20483S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L20483S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L20483S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L20483S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L20483S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L20554S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L20554S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L20554S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L20599S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L20599S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L20599S1O0.localLedger at h
  simp at h
theorem linksP768L20599S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L20599S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L20599S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L20599S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L20599S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L20599S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0036
