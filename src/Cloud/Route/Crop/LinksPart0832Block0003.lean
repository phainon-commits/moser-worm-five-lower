import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0832Block0003
import Cloud.Route.Crop.Target0832
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0832Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((832,2861,0,0),[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-339962099171410,0),(-2152720621883098,-55309247455692)]),((832,2997,0,0),[(67794778456939221,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8368866249316902,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-3059658892542689,-2719696793371279),(-3498171010560034,-3229080932824647)]),((832,3031,0,0),[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(0,1359848396685639),(-8542154674914954,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647)]),((832,3031,1,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,5305678314021330),(0,1359848396685639),(-8065859022355833,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647)]),((832,3123,1,0),[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,7958517471031995),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6591565692371409),(-4079545190056918,-2719696793371279),(-2152720621883098,-1614540466412324)]),((832,3125,0,0),[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(2719696793371278,4079545190056917),(-8366891150664323,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]),((832,3125,1,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-7727886568463799,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-5630261903558041),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((832,3470,5,0),[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4759469388399738,-4079545190056918),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-48297322979861)]),((832,3470,6,0),[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4759469388399738,-4079545190056918),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-3549557082308)]),((832,3470,11,0),[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4759469388399738,-4079545190056918),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-515960475773238)]),((832,3505,2,0),[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(0,3537118876014220),(679924198342819,1359848396685639),(-8608203386186059,-8072702332061615),(-4079545190056918,-3399620991714099),(-9658072443255503,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-511093705871917)]),((832,3505,3,0),[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(0,3537118876014220),(679924198342819,1359848396685639),(-8608201945034178,-8072702332061615),(-4079545190056918,-3399620991714099),(-9658071002103623,-8610882487532389),(-1359848396685640,0),(-1076360310941549,-499124218926276)]),((832,3507,1,0),[(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8950796893583744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((832,3508,2,0),[(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(1768559438007110,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-9009143368628135),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((832,3513,1,0),[(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8706789704044989),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0832.rows batchQueries = true := by native_decide
theorem linksP832L2861S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L2861S0O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L2861S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP832L2997S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L2997S0O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L2997S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP832L3031S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3031S0O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3031S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP832L3031S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3031S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3031S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP832L3123S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3123S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3123S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP832L3125S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3125S0O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3125S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP832L3125S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3125S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3125S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP832L3470S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3470S5O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3470S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP832L3470S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3470S6O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3470S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP832L3470S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3470S11O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3470S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP832L3505S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3505S2O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3505S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP832L3505S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3505S3O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3505S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP832L3507S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3507S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3507S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP832L3508S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3508S2O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3508S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP832L3513S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3513S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3513S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP832L3513S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L3513S2O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L3513S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0832Block0003
