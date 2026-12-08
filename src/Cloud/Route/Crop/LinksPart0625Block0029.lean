import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0029
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0029
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,4997,2,0),[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6476646800247840),(6799241983428195,8159090380113834),(-12741656123350646,-11839963420357035),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5000,4,0),[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7444009912143859,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5000,5,0),[(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7821650792129712,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5008,1,0),[(62489100142917890,63668139768255964),(311266461089251372,312150740808254927),(5305678314021330,5526748243772218),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-11839963420357035,-10765509032777788),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,5008,13,0),[(62489100142917890,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7530470378078088,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,5009,5,0),[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9762583336496232),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,5009,9,0),[(62489100142917890,63668139768255964),(316572139403272702,318340698841279812),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7445133290034910,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-9165845577230536),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,5009,16,0),[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9751833064041714),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,5028,0,0),[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12842485594111978,-11839963420357035),(4079545190056917,4419507289228326),(-2152720621883098,-1076360310941549)]),((625,5029,0,0),[(62489100142917890,63668139768255964),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-11557150334125094,-10763603109415486),(4079545190056917,4419507289228326),(-2152720621883098,-1076360310941549)]),((625,5029,3,0),[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4956921157222504),(8159090380113834,9518938776799473),(-11845387195460269,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5029,4,0),[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4863824907453322),(9518938776799473,10878787173485113),(-11925687457680196,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5029,5,0),[(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5062729807731857),(8159090380113834,9518938776799473),(-12178554848981854,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5029,6,0),[(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4773159880906980),(9518938776799473,10878787173485113),(-12203292941591015,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5029,14,0),[(61310060517579817,63668139768255964),(318340698841279812,321877817717294032),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5612589778620239),(9518938776799473,10878787173485113),(-12173317703047177,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5065,0,0),[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5919981710178518),(6799241983428195,8159090380113834),(-12471711802837939,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L4997S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4997S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4997S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L5000S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5000S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5000S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L5000S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5000S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5000S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L5008S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5008S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5008S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L5008S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5008S13O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5008S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L5009S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5009S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5009S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L5009S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5009S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5009S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L5009S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5009S16O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5009S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L5028S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5028S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5028S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L5029S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5029S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5029S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L5029S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5029S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5029S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L5029S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5029S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5029S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L5029S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5029S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5029S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L5029S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5029S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5029S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L5029S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5029S14O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5029S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L5065S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5065S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5065S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0029
