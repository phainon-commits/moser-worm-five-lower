import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0030
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0030
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,5065,2,0),[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-12459909489510467,-10763603109415486),(0,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,5065,3,0),[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-12443432800057754,-10763603109415486),(0,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,5065,4,0),[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-12726875669661586,-10763603109415486),(0,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,5065,5,0),[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-12710399700784814,-10763603109415486),(0,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,5112,1,0),[(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8872889664061817),(0,2719696793371278),(-1076360310941549,0)]),((625,5112,4,0),[(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8389126683032546,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8887654265080188),(2719696793371278,5439393586742556),(-1076360310941549,0)]),((625,5112,7,0),[(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8995930888185340),(0,2719696793371278),(-1076360310941549,0)]),((625,5112,11,0),[(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8300315698380800,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8869475575256300),(2719696793371278,5439393586742556),(-1076360310941549,0)]),((625,5115,2,0),[(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-11911918692611429,-10763603109415486),(0,2719696793371278),(-1076360310941549,0)]),((625,5115,3,0),[(61310060517579817,66026219018932111),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12185996236718151,-10763603109415486),(0,2719696793371278),(-1076360310941549,0)]),((625,5115,6,0),[(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12820577923796627,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,0)]),((625,5127,1,0),[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-12420903993281796,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5127,2,0),[(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12701384575194729,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5127,3,0),[(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-12691921971945668,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5127,4,0),[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-7300367421884892,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9225643292218851),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5127,5,0),[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-7254700201087414,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9233237442054508),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L5065S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5065S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5065S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L5065S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5065S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5065S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L5065S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5065S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5065S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L5065S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5065S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5065S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L5112S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5112S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5112S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L5112S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5112S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5112S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L5112S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5112S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5112S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L5112S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5112S11O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5112S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L5115S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5115S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5115S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L5115S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5115S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5115S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L5115S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5115S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5115S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L5127S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5127S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5127S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L5127S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5127S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5127S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L5127S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5127S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5127S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L5127S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5127S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5127S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L5127S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5127S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5127S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0030
