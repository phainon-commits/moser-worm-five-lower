import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0848Block0012
import Cloud.Route.Crop.Target0848
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0848Block0012
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((848,3850,2,0),[(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-7997375484982186,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((848,3863,2,0),[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(10611356628042660,14148475504056880),(0,679924198342819),(-5818423737141462,-4366974826194882),(-4079545190056918,-3399620991714099),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,-507691866857386)]),((848,3864,1,0),[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,679924198342819),(-7717209074179259,-6458161865649292),(-4079545190056918,-3399620991714099),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,-672331940019005)]),((848,3866,5,0),[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-8354734313974184,-6458161865649292),(-3399620991714099,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]),((848,3876,0,0),[(68384298269608258,70742377520284405),(343542670832881130,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7453168432346079,-6458161865649292),(-4079545190056918,-3399620991714099),(-8072702332061615,-7938157293193922),(0,1359848396685639),(-3229080932824647,-2152720621883098)]),((848,3876,1,0),[(68384298269608258,70742377520284405),(343100530973379353,343542670832881130),(3537118876014220,7074237752028440),(0,679924198342819),(-7315823775806027,-6458161865649292),(-4079545190056918,-3399620991714099),(-7938157293193922,-7803612254326228),(0,1359848396685639),(-3229080932824647,-2152720621883098)]),((848,3876,2,0),[(68384298269608258,70742377520284405),(343100530973379353,343542670832881130),(3537118876014220,7074237752028440),(0,679924198342819),(-7489762160902301,-6458161865649292),(-4079545190056918,-3399620991714099),(-8072702332061615,-7938157293193922),(0,1359848396685639),(-3229080932824647,-2152720621883098)]),((848,3876,3,0),[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(0,679924198342819),(-7321462282539495,-6458161865649292),(-4079545190056918,-3399620991714099),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]),((848,3876,4,0),[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7877308077764608,-6458161865649292),(-4079545190056918,-3399620991714099),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((848,3876,5,0),[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7781124880666841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]),((848,3876,6,0),[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(0,679924198342819),(-7680693167824598,-6458161865649292),(-4079545190056918,-3399620991714099),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((848,3884,4,0),[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-8520837156294773,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]),((848,3884,5,0),[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-8412711133561160,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-50223422468495)]),((848,3892,5,0),[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-6458161865649292,-5242378036579696),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-466787653025816)]),((848,3896,1,0),[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,1359848396685639),(-8535410084113004,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]),((848,3896,6,0),[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(0,1359848396685639),(-8383937095109935,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0848.rows batchQueries = true := by native_decide
theorem linksP848L3850S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3850S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3850S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP848L3863S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3863S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3863S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP848L3864S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3864S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3864S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP848L3866S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3866S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3866S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP848L3876S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3876S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3876S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP848L3876S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3876S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3876S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP848L3876S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3876S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3876S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP848L3876S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3876S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3876S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP848L3876S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3876S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3876S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP848L3876S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3876S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3876S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP848L3876S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3876S6O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3876S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP848L3884S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3884S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3884S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP848L3884S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3884S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3884S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP848L3892S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3892S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3892S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP848L3896S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3896S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3896S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP848L3896S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3896S6O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3896S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0848Block0012
