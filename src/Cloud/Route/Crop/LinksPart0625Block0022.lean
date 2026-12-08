import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0022
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0022
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,3908,12,0),[(61310060517579817,62489100142917890),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12575530943175905,-10763603109415486),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3908,13,0),[(61310060517579817,62489100142917890),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-12570801082703255,-10763603109415486),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3908,14,0),[(61310060517579817,62489100142917890),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7279297781388201,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9699379459037745),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3908,15,0),[(61310060517579817,62489100142917890),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7279297781388201,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9704194347471359),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3908,16,0),[(61310060517579817,62489100142917890),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9239324147022892),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3908,17,0),[(61310060517579817,62489100142917890),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9245466336338685),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3908,18,0),[(61310060517579817,62489100142917890),(318340698841279812,321877817717294032),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8779231365059139),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3908,19,0),[(61310060517579817,62489100142917890),(318340698841279812,321877817717294032),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8785373554374932),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3910,0,0),[(62489100142917890,63668139768255964),(311266461089251372,312150740808254927),(3537118876014220,7074237752028440),(17678029156913308,17848010206499012),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-12287625546773304,-11839963420357035),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3910,2,0),[(62489100142917890,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6996342021120067),(9518938776799473,10878787173485113),(-12516410569571546,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((625,3910,4,0),[(62489100142917890,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6996342021120067),(9518938776799473,10878787173485113),(-12516442274912923,-11839963420357035),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3910,10,0),[(62489100142917890,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-10763603109415486,-9899915022669358),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((625,3910,11,0),[(62489100142917890,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-10763603109415486,-9932874166182306),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3910,12,0),[(62489100142917890,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6996342021120067),(9518938776799473,10878787173485113),(-10763603109415486,-9938228765995264),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,3958,3,0),[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-8009227518049544,-7534522176590841),(9518938776799473,10198862975142293),(-11839963420357035,-10857656284033490),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]),((625,3958,4,0),[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-8009227518049544,-7534522176590841),(10198862975142293,10878787173485113),(-11839963420357035,-10860063728250298),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L3908S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3908S12O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3908S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L3908S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3908S13O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3908S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L3908S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3908S14O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3908S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L3908S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3908S15O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3908S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L3908S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3908S16O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3908S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L3908S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3908S17O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3908S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L3908S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3908S18O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3908S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L3908S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3908S19O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3908S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L3910S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3910S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3910S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L3910S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3910S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3910S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L3910S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3910S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3910S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L3910S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3910S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3910S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L3910S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3910S11O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3910S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L3910S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3910S12O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3910S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L3958S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3958S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3958S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L3958S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3958S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3958S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0022
