import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0024
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0024
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,4418,0,0),[(66026219018932111,66615738831601147),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-10561804376160388,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,4418,1,0),[(66026219018932111,66615738831601147),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-10564919425950648,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((625,4442,0,0),[(68384298269608258,70742377520284405),(314803579965265592,318340698841279812),(1768559438007110,3537118876014220),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12700652470039303,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,4519,2,0),[(58951981266903670,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8592658401424256,-7534522176590841),(6799241983428195,8159090380113834),(-11301783264886261,-10763603109415486),(2039772595028458,2379734694199868),(-2152720621883098,-1076360310941549)]),((625,4543,0,0),[(66026219018932111,67205258644270184),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8603196824552303,-7534522176590841),(8159090380113834,9518938776799473),(-11301783264886261,-10763603109415486),(2549715743785573,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4618,0,0),[(58951981266903670,61310060517579817),(311929670878504038,312150740808254927),(4421398595017775,5305678314021330),(12918559768513571,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9938608509515844),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4618,5,0),[(58951981266903670,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9923543428330335),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4619,0,0),[(61310060517579817,63668139768255964),(312150740808254927,313035020527258482),(4200328665266886,4421398595017775),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9731860140126281),(2039772595028458,2379734694199868),(-2152720621883098,-1076360310941549)]),((625,4620,2,0),[(63668139768255964,66026219018932111),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(12918559768513571,13598483966856391),(-7277941657468408,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-10233989160723940),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4627,0,0),[(58951981266903670,61310060517579817),(311929670878504038,312150740808254927),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-10142601396509397),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4627,1,0),[(58951981266903670,61310060517579817),(311708600948753149,311929670878504038),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-10157009312437281),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4627,3,0),[(61310060517579817,63668139768255964),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9744522821126566),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4637,0,0),[(63668139768255964,66026219018932111),(313035020527258482,313919300246262037),(3537118876014220,5305678314021330),(15978218661056259,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9783309262269362),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4673,2,0),[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-7503828523834445,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-11032693187150874),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]),((625,4674,0,0),[(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(5084608384270441,5305678314021330),(15638256561884849,16318180760227669),(-7375228056330895,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2018175583015405,-1883630544147711)]),((625,4674,1,0),[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7394692974208360,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L4418S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4418S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4418S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L4418S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4418S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4418S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L4442S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4442S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4442S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L4519S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4519S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4519S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L4543S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4543S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4543S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L4618S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4618S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4618S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L4618S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4618S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4618S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L4619S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4619S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4619S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L4620S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4620S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4620S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L4627S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4627S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4627S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L4627S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4627S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4627S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L4627S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4627S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4627S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L4637S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4637S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4637S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L4673S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4673S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4673S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L4674S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4674S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4674S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L4674S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4674S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4674S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0024
