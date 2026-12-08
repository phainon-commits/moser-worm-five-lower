import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0026
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0026
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,4929,0,0),[(58362461454234633,58951981266903670),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-9885651221929551,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4929,2,0),[(56593902016227524,58951981266903670),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-10371124850241283,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4929,3,0),[(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-9849156932853102,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,4929,5,0),[(56593902016227524,58951981266903670),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-10743202883967408,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4930,0,0),[(60131020892241743,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(-5381801554707744,-5112711476972357),(1359848396685639,2719696793371278),(-10675809577991555,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4930,2,0),[(58951981266903670,60131020892241743),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-5381801554707744,-5112711476972357),(1359848396685639,2719696793371278),(-10686701803906328,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4930,3,0),[(60131020892241743,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(-5381801554707744,-5112711476972357),(1359848396685639,2719696793371278),(-10675809577991555,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,4930,5,0),[(58951981266903670,60131020892241743),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-5381801554707744,-5112711476972357),(1359848396685639,2719696793371278),(-10686701803906328,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,4930,7,0),[(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-10379184492134425,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,4930,12,0),[(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,4079545190056917),(-10479627734191714,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,4930,13,0),[(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(4079545190056917,5439393586742556),(-10580071696824943,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,4931,0,0),[(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(11218749272656522,11558711371827932),(-4843621399236970,-4574531321501583),(1359848396685639,2719696793371278),(-10252732782085086,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4931,3,0),[(58951981266903670,61310060517579817),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-9655316960859493,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4931,4,0),[(58951981266903670,61310060517579817),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-10117396370690871,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,4931,5,0),[(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-9806067932770302,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,4931,8,0),[(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,4079545190056917),(-9906511174827591,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L4929S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4929S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4929S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L4929S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4929S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4929S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L4929S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4929S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4929S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L4929S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4929S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4929S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L4930S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4930S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4930S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L4930S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4930S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4930S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L4930S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4930S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4930S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L4930S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4930S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4930S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L4930S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4930S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4930S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L4930S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4930S12O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4930S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L4930S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4930S13O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4930S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L4931S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4931S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4931S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L4931S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4931S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4931S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L4931S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4931S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4931S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L4931S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4931S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4931S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L4931S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4931S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4931S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0026
