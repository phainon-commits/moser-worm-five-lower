import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0036
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0036
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,5215,3,0),[(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-10763603109415486,-9330332167716854),(0,2719696793371278),(-2152720621883098,0)]),((625,5215,4,0),[(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-11384008906018880,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,5215,5,0),[(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-11649675887749496,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,5215,6,0),[(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-10763603109415486,-9734040602921869),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,5215,7,0),[(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(0,3537118876014220),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-10763603109415486,-9396310983121743),(2719696793371278,5439393586742556),(-2152720621883098,-339774614318922)]),((625,5215,8,0),[(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-10763603109415486,-9330332167716854),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,5215,9,0),[(63668139768255964,64847179393594037),(318340698841279812,321877817717294032),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-10763603109415486,-8885182689604687),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,5218,0,0),[(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17848010206499012,18017991256084717),(-5919981710178518,-5650891632443131),(8159090380113834,9518938776799473),(-10763603109415486,-9766248906304942),(1359848396685639,2719696793371278),(-2152720621883098,-383986992292773)]),((625,5218,1,0),[(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,17848010206499012),(-5919981710178518,-5650891632443131),(8159090380113834,9518938776799473),(-10763603109415486,-9749887509002690),(1359848396685639,2719696793371278),(-2152720621883098,-343825692255734)]),((625,5218,2,0),[(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-9277065032476197),(0,2719696793371278),(-2152720621883098,0)]),((625,5218,3,0),[(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(0,3537118876014220),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10667587806511828,-9268265359092285),(0,2719696793371278),(-2152720621883098,-766336115473065)]),((625,5218,4,0),[(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8879375568101171),(0,2719696793371278),(-2152720621883098,0)]),((625,5218,5,0),[(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(0,3537118876014220),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10669231440231833,-9344641364740906),(2719696793371278,5439393586742556),(-2152720621883098,-263673868679526)]),((625,5218,6,0),[(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-9304414492293292),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,5218,7,0),[(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-9277065032476197),(2719696793371278,5439393586742556),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L5215S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5215S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5215S2O0.localLedger at h
  simp at h
theorem linksP625L5215S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5215S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5215S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L5215S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5215S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5215S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L5215S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5215S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5215S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L5215S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5215S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5215S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L5215S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5215S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5215S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L5215S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5215S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5215S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L5215S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5215S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5215S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L5218S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5218S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5218S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L5218S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5218S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5218S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L5218S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5218S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5218S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L5218S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5218S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5218S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L5218S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5218S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5218S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L5218S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5218S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5218S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L5218S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5218S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5218S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L5218S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5218S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5218S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0036
