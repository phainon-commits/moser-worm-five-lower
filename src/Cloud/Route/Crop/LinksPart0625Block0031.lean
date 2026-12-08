import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0031
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0031
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,5127,6,0),[(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8788693247732260),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5127,7,0),[(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8791972588836926),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5129,2,0),[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-12691184822758660,-11839963420357035),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5129,7,0),[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7195723222095191,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5129,8,0),[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7380960958512552,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5129,9,0),[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7195723222095191,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5135,0,0),[(63078619955586927,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6567191490612139),(8159090380113834,9518938776799473),(-12449270906326707,-11839963420357035),(4079545190056917,4419507289228326),(-2152720621883098,-1614540466412324)]),((625,5135,3,0),[(62489100142917890,63668139768255964),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-12690703478030486,-11839963420357035),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((625,5135,10,0),[(62489100142917890,63668139768255964),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7270244465273276,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((625,5135,11,0),[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7007327921907089,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9835479680928762),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((625,5135,12,0),[(62489100142917890,63668139768255964),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7272314679949986,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((625,5135,13,0),[(62489100142917890,63668139768255964),(314803579965265592,316572139403272702),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7464640721892858,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((625,5135,15,0),[(62489100142917890,63668139768255964),(314803579965265592,316572139403272702),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7468835915017746,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((625,5149,0,0),[(63078619955586927,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,17848010206499012),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-11298721537715589,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5149,1,0),[(62489100142917890,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-11426954511489545,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5149,2,0),[(62489100142917890,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-11415095272662783,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L5127S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5127S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5127S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L5127S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5127S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5127S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L5129S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5129S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5129S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L5129S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5129S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5129S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L5129S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5129S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5129S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L5129S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5129S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5129S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L5135S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5135S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5135S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L5135S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5135S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5135S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L5135S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5135S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5135S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L5135S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5135S11O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5135S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L5135S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5135S12O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5135S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L5135S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5135S13O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5135S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L5135S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5135S15O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5135S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L5149S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5149S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5149S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L5149S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5149S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5149S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L5149S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5149S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5149S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0031
