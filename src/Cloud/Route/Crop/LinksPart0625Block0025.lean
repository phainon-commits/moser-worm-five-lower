import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0025
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0025
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,4674,2,0),[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7337626242034083,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]),((625,4674,3,0),[(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7523854770369465,-6458161865649292),(7479166181771014,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]),((625,4679,1,0),[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7485994989885998,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]),((625,4680,0,0),[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7117540011988099,-6458161865649292),(7819128280942424,8159090380113834),(-11032693187150874,-10763603109415486),(3059658892542687,3399620991714097),(-1883630544147711,-1749085505280018)]),((625,4680,1,0),[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7053807952365314,-6458161865649292),(7819128280942424,8159090380113834),(-11032693187150874,-10763603109415486),(3059658892542687,3399620991714097),(-1883630544147711,-1749085505280018)]),((625,4680,2,0),[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7375755517919253,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(3059658892542687,3399620991714097),(-1883630544147711,-1614540466412324)]),((625,4683,0,0),[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(15978218661056259,16318180760227669),(-8438755630350229,-7534522176590841),(7479166181771014,8159090380113834),(-11839963420357035,-10763603109415486),(3399620991714097,3569602041299802),(-2152720621883098,-1614540466412324)]),((625,4683,1,0),[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8422941150186725,-7534522176590841),(7479166181771014,8159090380113834),(-11839963420357035,-10763603109415486),(3399620991714097,3739583090885507),(-2152720621883098,-1614540466412324)]),((625,4739,0,0),[(63668139768255964,66026219018932111),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(13598483966856391,16318180760227669),(-7948069355685793,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1614540466412324)]),((625,4876,1,0),[(56593902016227524,61310060517579817),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-12035434776279662,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,4876,3,0),[(56593902016227524,61310060517579817),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-12236321980970180,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,4876,4,0),[(56593902016227524,61310060517579817),(318340698841279812,325414936593308252),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-12674220303394310,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4876,9,0),[(56593902016227524,61310060517579817),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12474550151467093,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4876,12,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-12336469066315973,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4876,13,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-11941140208721629,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4876,14,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-11941172634638947,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L4674S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4674S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4674S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L4674S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4674S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4674S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L4679S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4679S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4679S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L4680S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4680S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4680S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L4680S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4680S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4680S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L4680S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4680S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4680S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L4683S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4683S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4683S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L4683S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4683S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4683S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L4739S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4739S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4739S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L4876S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4876S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4876S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L4876S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4876S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4876S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L4876S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4876S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4876S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L4876S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4876S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4876S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L4876S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4876S12O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4876S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L4876S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4876S13O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4876S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L4876S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4876S14O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4876S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0025
