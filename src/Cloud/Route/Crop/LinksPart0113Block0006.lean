import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0006
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,378,14,0),[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,-466693978153567)]),((113,378,15,0),[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,-466693978153567)]),((113,378,19,0),[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,-438666456376574)]),((113,378,21,0),[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-3961664550674406,-2152720621883098)]),((113,378,22,0),[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-3961664550674406,-2152720621883098)]),((113,380,0,0),[(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4419507289228326,4759469388399736),(-10898148148283180,-10763603109415486),(1359848396685639,2719696793371278),(-3920107495040852,-2152720621883098)]),((113,380,1,0),[(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4419507289228326,4759469388399736),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-3107569491422548,-2152720621883098)]),((113,382,0,0),[(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12331864586056949,13598483966856391),(-8282580162760245,-7534522176590841),(5099431487571146,5439393586742556),(-10898148148283180,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((113,382,1,0),[(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-126546826073468)]),((113,389,2,0),[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11787465139644762,-11301783264886261),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((113,394,0,0),[(62489100142917890,63668139768255964),(84448713164839505,84890853024341283),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11032693187150874,-10763603109415486),(2039772595028458,2719696793371278),(-3195177834829801,-2152720621883098)]),((113,394,3,0),[(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11123337677282914,-10763603109415486),(4079545190056917,5257319899279402),(-3229080932824647,-2152720621883098)]),((113,486,8,0),[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(0,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-12599237891614383,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]),((113,486,9,0),[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(0,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12834747329088245,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L378S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L378S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L378S6O0.localLedger at h
  simp at h
theorem linksP113L378S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L378S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L378S7O0.localLedger at h
  simp at h
theorem linksP113L378S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L378S14O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L378S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L378S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L378S15O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L378S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L378S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L378S19O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L378S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L378S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L378S21O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L378S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L378S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L378S22O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L378S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L380S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L380S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L380S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L380S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L380S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L380S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L382S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L382S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L382S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L382S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L382S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L382S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L389S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L389S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L389S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L394S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L394S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L394S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L394S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L394S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L394S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L486S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L486S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L486S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L486S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L486S9O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L486S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0006
