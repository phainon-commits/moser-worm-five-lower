import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0002
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,2834,1,0),[(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-1076360310941549,-538180155470775),(-16318180760227671,-13598483966856393),(-2152720621883098,-387032866792757),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,2834,2,0),[(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-16318180760227671,-13598483966856393),(-2152720621883098,-602889316068714),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,2834,3,0),[(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-1076360310941549,-538180155470775),(-16318180760227671,-13598483966856393),(-2152720621883098,-1111300317714599),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,2846,0,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-1076360310941549,0),(-16318180760227671,-14958332363542032),(-2152720621883098,-272855447311839),(-4759469388399738,-4079545190056918),(-538180155470775,0)]),((513,2846,1,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,-85677920462977),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]),((513,2847,0,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-1076360310941549,0),(-14958332363542032,-13598483966856393),(-2152720621883098,-92236602672309),(-5439393586742557,-4079545190056918),(-269090077735388,0)]),((513,2847,2,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-3842048944571445,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]),((513,2847,3,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4087730032019701,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]),((513,2847,4,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,-125876690448915),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]),((513,2887,3,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6109732413710474,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,2913,1,0),[(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-3229080932824647,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2508102190494694),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,2919,0,0),[(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-2690900777353873,-2152720621883098),(-10878787173485114,-9518938776799475),(-3894394463184358,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,2919,1,0),[(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2722316447202527),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,2927,0,0),[(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-1614540466412324,-1076360310941549),(-16318180760227671,-13598483966856393),(-2152720621883098,-322615539450670),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,2927,2,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-2152720621883098,-357702543715558),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,2972,0,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-12238635570170754,-10878787173485114),(-869153655253905,0),(-12238635570170754,-10878787173485114),(-2152720621883098,-636739091443971),(-5439393586742557,-4079545190056918),(-269090077735388,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L2834S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2834S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2834S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L2834S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2834S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2834S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L2834S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2834S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2834S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L2846S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2846S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2846S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L2846S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2846S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2846S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L2847S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2847S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2847S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L2847S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2847S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2847S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L2847S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2847S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2847S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L2847S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2847S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2847S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L2887S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2887S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2887S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L2913S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2913S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2913S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L2919S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2919S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2919S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L2919S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2919S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2919S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L2927S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2927S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2927S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L2927S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2927S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2927S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L2972S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2972S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2972S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0002
