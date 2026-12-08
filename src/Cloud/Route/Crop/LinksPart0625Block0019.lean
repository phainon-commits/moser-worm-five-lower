import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0019
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0019
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,3782,1,0),[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-12820457587614583,-11839963420357035),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]),((625,3782,4,0),[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7256142073544113,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]),((625,3782,6,0),[(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6744386158382988,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]),((625,3783,0,0),[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12669307416632805,-11839963420357035),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]),((625,3788,0,0),[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,6189958033024885),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-12848075822257440,-11839963420357035),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]),((625,3789,1,0),[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-12592777207732942,-11839963420357035),(4079545190056917,4419507289228326),(-3229080932824647,-2152720621883098)]),((625,3789,2,0),[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7199929944435126,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3789,3,0),[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7199929944435126,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3789,4,0),[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12767163791064132,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3789,5,0),[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-12887133199953818,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3789,6,0),[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7199929944435126,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3881,0,0),[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-12763362752978631,-11839963420357035),(2549715743785573,2719696793371278),(-2690900777353873,-2152720621883098)]),((625,3881,1,0),[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-12763323841877851,-11839963420357035),(2549715743785573,2719696793371278),(-2690900777353873,-2152720621883098)]),((625,3881,5,0),[(61310060517579817,63668139768255964),(314803579965265592,316572139403272702),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-12876921197726763,-11839963420357035),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,3881,6,0),[(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-12537735293951131,-11839963420357035),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,3881,9,0),[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7162241661025468,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L3782S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3782S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3782S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L3782S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3782S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3782S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L3782S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3782S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3782S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L3783S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3783S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3783S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L3788S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3788S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3788S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L3789S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3789S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3789S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L3789S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3789S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3789S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L3789S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3789S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3789S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L3789S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3789S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3789S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L3789S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3789S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3789S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L3789S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3789S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3789S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L3881S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3881S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3881S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L3881S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3881S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3881S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L3881S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3881S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3881S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L3881S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3881S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3881S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L3881S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3881S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3881S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0019
