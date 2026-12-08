import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0848Block0011
import Cloud.Route.Crop.Target0848
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0848Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((848,3639,1,0),[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-2152720621883098,-103539556873098)]),((848,3647,0,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-339962099171410,0),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-162377464708828)]),((848,3647,1,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-339962099171410,0),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-2152720621883098,-218536271198227)]),((848,3647,5,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-526214271404835)]),((848,3647,7,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-631059511881901)]),((848,3810,10,0),[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6561123520618205),(0,2719696793371278),(-2152720621883098,0)]),((848,3847,0,0),[(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(679924198342819,1019886297514229),(-8275455828437715,-6458161865649292),(-3739583090885509,-3399620991714099),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((848,3847,1,0),[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(679924198342819,1359848396685639),(-8215198385999438,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]),((848,3847,2,0),[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8306029865588008,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]),((848,3847,4,0),[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-7791400293576650,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-602735112817473)]),((848,3847,5,0),[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-6458161865649292,-4306350610602952),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]),((848,3849,1,0),[(68384298269608258,69563337894946331),(341331971535372243,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8438507031650798,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((848,3849,2,0),[(68384298269608258,69563337894946331),(341331971535372243,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8051948303826811,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]),((848,3849,4,0),[(68384298269608258,69563337894946331),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8432908156594051,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]),((848,3849,7,0),[(68384298269608258,69563337894946331),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-8145115890614090,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((848,3850,1,0),[(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8552120960746339,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0848.rows batchQueries = true := by native_decide
theorem linksP848L3639S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3639S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3639S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP848L3647S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3647S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3647S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP848L3647S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3647S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3647S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP848L3647S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3647S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3647S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP848L3647S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3647S7O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3647S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP848L3810S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3810S10O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3810S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP848L3847S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3847S0O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3847S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP848L3847S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3847S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3847S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP848L3847S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3847S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3847S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP848L3847S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3847S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3847S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP848L3847S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3847S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3847S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP848L3849S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3849S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3849S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP848L3849S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3849S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3849S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP848L3849S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3849S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3849S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP848L3849S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3849S7O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3849S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP848L3850S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L3850S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L3850S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0848Block0011
