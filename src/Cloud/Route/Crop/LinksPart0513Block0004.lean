import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0004
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,3064,0,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,-538180155470775),(-14958332363542032,-13598483966856393),(-2152720621883098,-155031192996661),(-4079545190056918,-2719696793371279),(-269090077735388,0)]),((513,3112,0,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-1076360310941549,-538180155470775),(-13598483966856393,-12238635570170754),(-2152720621883098,-589960742546429),(-5439393586742557,-4079545190056918),(-538180155470775,0)]),((513,3118,0,0),[(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(-2152720621883098,-951036302238903),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((513,3208,0,0),[(58362461454234633,58951981266903670),(321877817717294032,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-3229080932824647,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-2547083907717332),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,3217,1,0),[(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2679707350696019),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,3245,0,0),[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-2767567175106466,-2152720621883098),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-672725194338469,-538180155470775)]),((513,3251,0,0),[(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(-4179063753038715,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-672725194338469,-538180155470775)]),((513,3287,0,0),[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-9518938776799475,-8839014578456656),(-2690900777353873,-2152720621883098),(-10878787173485114,-10198862975142295),(-3229080932824647,-2230002391488774),(-3569602041299804,-3399620991714099),(-538180155470775,0)]),((513,3288,0,0),[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(4421398595017775,4863538454519552),(-9518938776799475,-8839014578456656),(-2630032286518153,-2152720621883098),(-10878787173485114,-10198862975142295),(-3229080932824647,-2385757763305517),(-3739583090885509,-3399620991714099),(-538180155470775,0)]),((513,3291,0,0),[(59541501079572706,60131020892241743),(330720614907329582,332489174345336692),(3537118876014220,3979258735515997),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-3229080932824647,-2229537620007230),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]),((513,3358,1,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(5305678314021330,7074237752028440),(-10878787173485114,-8159090380113836),(-1893628895608443,-1076360310941549),(-13598483966856393,-10878787173485114),(-2152720621883098,-320182875075950),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((513,3360,1,0),[(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,-61408922791002),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,3365,2,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,-10952033717824),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]),((513,3371,2,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,-10967165812572),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((513,3373,0,0),[(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-4297497614599454,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,3373,2,0),[(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-4171977609241025,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L3064S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3064S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3064S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L3112S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3112S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3112S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L3118S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3118S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3118S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L3208S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3208S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3208S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L3217S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3217S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3217S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L3245S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3245S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3245S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L3251S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3251S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3251S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L3287S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3287S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3287S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L3288S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3288S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3288S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L3291S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3291S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3291S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L3358S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3358S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3358S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L3360S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3360S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3360S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L3365S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3365S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3365S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L3371S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3371S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3371S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L3373S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3373S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3373S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L3373S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L3373S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L3373S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0004
