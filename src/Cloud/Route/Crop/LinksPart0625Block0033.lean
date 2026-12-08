import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0033
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0033
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,5149,19,0),[(62489100142917890,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10763603109415486,-8979049955630075),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((625,5149,20,0),[(62489100142917890,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-10763603109415486,-8966806649827091),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5149,21,0),[(62489100142917890,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-10763603109415486,-9023786192312582),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((625,5149,22,0),[(62489100142917890,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-10763603109415486,-8982208960552698),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5149,23,0),[(62489100142917890,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-10763603109415486,-8966806649827091),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((625,5151,1,0),[(62489100142917890,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8734578715185716),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,5151,3,0),[(62489100142917890,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(8159090380113834,10878787173485113),(-10746730103195565,-9092230098009508),(0,2719696793371278),(-2152720621883098,0)]),((625,5151,4,0),[(62489100142917890,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8690991076552173),(0,2719696793371278),(-2152720621883098,0)]),((625,5151,5,0),[(62489100142917890,63668139768255964),(311266461089251372,314803579965265592),(0,3537118876014220),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(8159090380113834,10878787173485113),(-10508264142638327,-9111175480633960),(2719696793371278,5439393586742556),(-2152720621883098,-313831718737447)]),((625,5151,6,0),[(62489100142917890,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(8159090380113834,10878787173485113),(-10746730103195565,-9092230098009508),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,5151,7,0),[(62489100142917890,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8690991076552173),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,5170,2,0),[(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-8197859167146092,-7534522176590841),(9518938776799473,10198862975142293),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5170,3,0),[(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-8197859167146092,-7534522176590841),(9518938776799473,10198862975142293),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5178,0,0),[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-8072702332061615,-7534522176590841),(10198862975142293,10878787173485113),(-11839963420357035,-10777538327526480),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L5149S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5149S19O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5149S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L5149S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5149S20O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5149S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L5149S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5149S21O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5149S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L5149S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5149S22O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5149S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L5149S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5149S23O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5149S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L5151S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5151S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5151S0O0.localLedger at h
  simp at h
theorem linksP625L5151S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5151S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5151S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L5151S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5151S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5151S2O0.localLedger at h
  simp at h
theorem linksP625L5151S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5151S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5151S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L5151S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5151S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5151S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L5151S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5151S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5151S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L5151S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5151S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5151S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L5151S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5151S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5151S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L5170S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5170S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5170S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L5170S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5170S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5170S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L5178S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5178S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5178S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0033
