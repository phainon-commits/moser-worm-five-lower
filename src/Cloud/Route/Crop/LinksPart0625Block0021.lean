import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0021
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0021
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,3904,3,0),[(62489100142917890,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-12890752652902344,-10841121227929607),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3906,0,0),[(63078619955586927,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(18357953355256127,18697915454427537),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-12592195702949056,-11365890744573983),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,3906,1,0),[(62489100142917890,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-12916323731298583,-10970161967332728),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3906,3,0),[(62489100142917890,63668139768255964),(321877817717294032,325414936593308252),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-7857303448507798,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-9774115433846062),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3908,0,0),[(61899580330248853,62489100142917890),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,17848010206499012),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-12182054686324276,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3908,1,0),[(61899580330248853,62489100142917890),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,17848010206499012),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-12235695079902050,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((625,3908,2,0),[(61310060517579817,62489100142917890),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-12569388753860112,-10763603109415486),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3908,3,0),[(61310060517579817,62489100142917890),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12295393355410593,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,3908,4,0),[(61310060517579817,62489100142917890),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-12296379103297032,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,3908,5,0),[(61310060517579817,62489100142917890),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12575530943175905,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,3908,6,0),[(61310060517579817,62489100142917890),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7279297781388201,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9699379459037745),(0,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,3908,7,0),[(61310060517579817,62489100142917890),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7279297781388201,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9704194347471359),(0,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,3908,8,0),[(61310060517579817,62489100142917890),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9239324147022892),(0,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,3908,9,0),[(61310060517579817,62489100142917890),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9245466336338685),(0,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,3908,10,0),[(61310060517579817,62489100142917890),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12295393355410593,-10763603109415486),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3908,11,0),[(61310060517579817,62489100142917890),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-12296379103297032,-10763603109415486),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L3904S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3904S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3904S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L3906S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3906S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3906S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L3906S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3906S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3906S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L3906S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3906S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3906S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L3908S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3908S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3908S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L3908S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3908S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3908S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L3908S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3908S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3908S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L3908S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3908S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3908S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L3908S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3908S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3908S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L3908S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3908S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3908S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L3908S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3908S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3908S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L3908S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3908S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3908S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L3908S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3908S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3908S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L3908S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3908S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3908S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L3908S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3908S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3908S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L3908S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3908S11O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3908S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0021
