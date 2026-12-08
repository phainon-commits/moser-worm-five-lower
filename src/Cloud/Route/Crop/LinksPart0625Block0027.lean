import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0027
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0027
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,4943,0,0),[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-5112711476972357),(6799241983428195,8159090380113834),(-10763603109415486,-8822731093427956),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4965,0,0),[(58362461454234633,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12529990543743934,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,4965,5,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12268474800005844,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,4966,3,0),[(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12752059078201901,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((625,4966,4,0),[(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12752059078201901,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,4979,2,0),[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9124299330236088),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,4979,3,0),[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9176053976577889),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,4979,4,0),[(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8728546053412861),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,4979,8,0),[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9227808622919691),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,4979,9,0),[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8155776811652001,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9535238024426868),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,4979,10,0),[(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8780300699754662),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,4984,0,0),[(61310060517579817,63668139768255964),(312150740808254927,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-6888123764666084),(7479166181771014,8159090380113834),(-12469447032657327,-11839963420357035),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]),((625,4984,1,0),[(61310060517579817,63668139768255964),(311266461089251372,312150740808254927),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-6747228109891842),(7479166181771014,8159090380113834),(-12655857146129685,-11839963420357035),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]),((625,4984,2,0),[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6626234042014937),(6799241983428195,8159090380113834),(-12572848959525813,-11839963420357035),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]),((625,4984,9,0),[(61310060517579817,63668139768255964),(314803579965265592,316572139403272702),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7501459270142477,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]),((625,4984,12,0),[(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8827945901508480),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L4943S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4943S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4943S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L4965S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4965S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4965S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L4965S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4965S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4965S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L4966S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4966S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4966S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L4966S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4966S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4966S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L4979S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4979S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4979S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L4979S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4979S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4979S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L4979S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4979S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4979S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L4979S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4979S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4979S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L4979S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4979S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4979S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L4979S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4979S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4979S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L4984S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4984S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4984S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L4984S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4984S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4984S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L4984S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4984S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4984S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L4984S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4984S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4984S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L4984S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4984S12O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4984S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0027
