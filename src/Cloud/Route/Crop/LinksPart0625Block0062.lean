import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0062
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0062
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,9699,9,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8411692959757404,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6034442316004004),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((625,9699,10,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8411692959757404,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6049219166813361),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((625,9702,2,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8411692959757404,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6478479945440165),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((625,9750,1,0),[(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-12796172016695980,-10763603109415486),(5439393586742556,5779355685913965),(-3229080932824647,-2152720621883098)]),((625,9756,1,0),[(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-12697161279608166,-10763603109415486),(5439393586742556,5779355685913965),(-4305441243766195,-2152720621883098)]),((625,9767,3,0),[(63668139768255964,66026219018932111),(318340698841279812,325414936593308252),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-10763603109415486,-8689810052585892),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((625,9806,1,0),[(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15278984153411183,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((625,9844,0,0),[(63668139768255964,66026219018932111),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-13296817371432398,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-10602955026963567),(5439393586742556,6799241983428195),(-2152720621883098,0)]),((625,9844,1,0),[(63668139768255964,66026219018932111),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-13227813578229798,-8610882487532389),(0,5439393586742556),(-17221764975064777,-10720643092426013),(5439393586742556,6799241983428195),(-2152720621883098,0)]),((625,9844,2,0),[(56593902016227524,66026219018932111),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-13878646414491647,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((625,9844,3,0),[(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-13878646414491647,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((625,9844,4,0),[(56593902016227524,66026219018932111),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-13868010713611649,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-9976555479688098),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((625,9844,5,0),[(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-13856677495221364,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((625,9865,0,0),[(63668139768255964,66026219018932111),(304192223337222931,311266461089251372),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-14394951325564387,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((625,9865,1,0),[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15797679935454102,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]),((625,9865,4,0),[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7480599317244438,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L9699S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9699S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9699S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L9699S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9699S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9699S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L9702S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9702S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9702S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L9750S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9750S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9750S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L9756S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9756S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9756S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L9767S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9767S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9767S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L9806S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9806S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9806S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L9844S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9844S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9844S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L9844S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9844S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9844S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L9844S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9844S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9844S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L9844S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9844S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9844S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L9844S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9844S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9844S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L9844S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9844S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9844S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L9865S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9865S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9865S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L9865S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9865S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9865S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L9865S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9865S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9865S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0062
