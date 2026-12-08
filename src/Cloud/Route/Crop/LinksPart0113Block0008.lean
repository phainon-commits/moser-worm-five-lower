import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0008
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,780,3,0),[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12643283816546007,-11839963420357035),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((113,781,0,0),[(68384298269608258,70742377520284405),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8341792409797002),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(20078848578668,2719696793371278),(-5803260657628061,-4305441243766195)]),((113,811,9,0),[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-530296334107084)]),((113,850,4,0),[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9936792658146088),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((113,850,5,0),[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8305923940924772,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]),((113,850,6,0),[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8544077171523885,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((113,858,0,0),[(63668139768255964,64847179393594037),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(16998104958570488,17338067057741898),(-8139974851495462,-8072702332061615),(6119317785085375,6799241983428195),(-10763603109415486,-10629058070547793),(3399620991714097,4079545190056917),(-3144638800099420,-2152720621883098)]),((113,858,1,0),[(63668139768255964,64847179393594037),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(16998104958570488,17338067057741898),(-8139974851495462,-8072702332061615),(6119317785085375,6799241983428195),(-10763603109415486,-10629058070547793),(2719696793371278,3399620991714097),(-2803234243003359,-2152720621883098)]),((113,878,1,0),[(63668139768255964,64847179393594037),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-7803612254326228,-7534522176590841),(6799241983428195,7479166181771014),(-10225422953944712,-10090877915077019),(2719696793371278,3399620991714097),(-3166888023410511,-2152720621883098)]),((113,894,2,0),[(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(13598483966856391,16292800634455631),(-8072702332061615,-7534522176590841),(26258507843361,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]),((113,897,0,0),[(60131020892241743,60720540704910780),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7803612254326228,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9418152720738551),(0,2719696793371278),(-2152720621883098,-199395612493933)]),((113,897,1,0),[(60131020892241743,60720540704910780),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7803612254326228,-7534522176590841),(2719696793371278,4931607324436981),(-9687242798473938,-9418152720738551),(0,2719696793371278),(-2152720621883098,-250348978390032)]),((113,934,0,0),[(58951981266903670,60131020892241743),(83564433445835949,84006573305337727),(6189958033024885,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-347108636240102)]),((113,936,2,0),[(58951981266903670,60131020892241743),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5919981710178518),(2719696793371278,4639755333608923),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((113,936,4,0),[(58951981266903670,60131020892241743),(84006573305337727,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(539549970333435,2719696793371278),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,-532103538565555)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L780S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L780S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L780S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L781S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L781S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L781S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L811S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L811S9O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L811S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L850S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L850S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L850S3O0.localLedger at h
  simp at h
theorem linksP113L850S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L850S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L850S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L850S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L850S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L850S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L850S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L850S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L850S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L858S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L858S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L858S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L858S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L858S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L858S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L878S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L878S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L878S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L894S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L894S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L894S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L897S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L897S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L897S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L897S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L897S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L897S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L934S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L934S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L934S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L936S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L936S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L936S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L936S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L936S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L936S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0008
