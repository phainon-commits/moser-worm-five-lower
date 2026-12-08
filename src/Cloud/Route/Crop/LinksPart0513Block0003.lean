import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0003
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,2972,1,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-12238635570170754,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-12238635570170754),(-2152720621883098,-321905772149396),(-5439393586742557,-4079545190056918),(-269090077735388,0)]),((513,2973,1,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-14958332363542032),(-2152720621883098,-7359242079093),(-5439393586742557,-4079545190056918),(-269090077735388,0)]),((513,2973,3,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,-126327770987593),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]),((513,2974,0,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-14958332363542032),(-2152720621883098,-943479622352146),(-5439393586742557,-4079545190056918),(-269090077735388,0)]),((513,2974,1,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-323475186547544,0),(-13598483966856393,-11400539638667120),(-2152720621883098,-1188574881560873),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]),((513,2974,2,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-1073010353394726,0),(-13598483966856393,-10878787173485114),(-2152720621883098,-327869258631975),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]),((513,2979,0,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-12238635570170754,-10878787173485114),(-1076360310941549,0),(-12238635570170754,-10878787173485114),(-2152720621883098,-104497922873803),(-4079545190056918,-2719696793371279),(-269090077735388,0)]),((513,2980,0,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-12238635570170754),(-4095648441028529,-2152720621883098),(-4079545190056918,-2719696793371279),(-269090077735388,0)]),((513,2980,1,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,-291270486044171),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((513,2981,0,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-12238635570170754),(-2152720621883098,-581465872785297),(-4079545190056918,-2719696793371279),(-269090077735388,0)]),((513,2982,0,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-1076360310941549,-538180155470775),(-14958332363542032,-13598483966856393),(-2152720621883098,-902205032487220),(-4079545190056918,-2719696793371279),(-269090077735388,0)]),((513,2982,3,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,-906516238338510),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((513,2982,4,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,-180422847983746),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((513,2984,0,0),[(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-3754602730750778,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,2984,1,0),[(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4134744009249747,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,2984,2,0),[(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-3912868589143802,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L2972S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2972S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2972S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L2973S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2973S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2973S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L2973S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2973S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2973S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L2974S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2974S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2974S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L2974S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2974S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2974S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L2974S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2974S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2974S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L2979S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2979S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2979S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L2980S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2980S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2980S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L2980S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2980S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2980S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L2981S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2981S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2981S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L2982S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2982S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2982S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L2982S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2982S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2982S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L2982S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2982S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2982S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L2984S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2984S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2984S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L2984S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2984S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2984S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L2984S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2984S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2984S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0003
