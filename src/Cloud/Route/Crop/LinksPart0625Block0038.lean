import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0038
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0038
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,5415,0,0),[(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(10878787173485113,11558711371827932),(-11651535694251614,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5415,1,0),[(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4980084070825996),(10878787173485113,12238635570170752),(-11675697326108472,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,0)]),((625,5416,0,0),[(65436699206263074,66026219018932111),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5435447712893039),(10878787173485113,11218749272656522),(-11781624151072047,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5416,1,0),[(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(10878787173485113,12238635570170752),(-11362596271374569,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((625,5416,3,0),[(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(10878787173485113,12238635570170752),(-11565111257114404,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((625,5420,0,0),[(64257659580925000,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(18357953355256127,18697915454427537),(-6458161865649292,-5381801554707744),(10878787173485113,12238635570170752),(-11381460228917759,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5420,1,0),[(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5030017821766459),(10878787173485113,12238635570170752),(-11535163400456301,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,0)]),((625,5420,2,0),[(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5681802538845549),(12238635570170752,13598483966856391),(-11394582637368006,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-219325301852943)]),((625,5420,3,0),[(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5681802538845549),(12238635570170752,13598483966856391),(-11394582637368006,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,0)]),((625,5420,4,0),[(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-4771809521594709),(10878787173485113,12238635570170752),(-11824213792028165,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((625,5420,5,0),[(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-4771809521594709),(10878787173485113,12238635570170752),(-11824213792028165,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,0)]),((625,5507,4,0),[(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(0,7074237752028440),(8159090380113834,10878787173485113),(-5423511372440657,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5602,0,0),[(56593902016227524,61310060517579817),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6031323663334043,-4305441243766195),(1359848396685639,2719696793371278),(-7534522176590841,-7265432098855454),(0,2719696793371278),(-2152720621883098,0)]),((625,5602,1,0),[(56593902016227524,61310060517579817),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5326539865264116,-4305441243766195),(0,1359848396685639),(-7534522176590841,-7265432098855454),(0,2719696793371278),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L5415S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5415S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5415S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L5415S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5415S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5415S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L5416S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5416S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5416S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L5416S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5416S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5416S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L5416S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5416S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5416S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L5420S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5420S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5420S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L5420S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5420S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5420S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L5420S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5420S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5420S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L5420S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5420S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5420S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L5420S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5420S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5420S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L5420S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5420S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5420S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L5420S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5420S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5420S6O0.localLedger at h
  simp at h
theorem linksP625L5420S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5420S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5420S7O0.localLedger at h
  simp at h
theorem linksP625L5507S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5507S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5507S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L5602S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5602S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5602S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L5602S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5602S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5602S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0038
