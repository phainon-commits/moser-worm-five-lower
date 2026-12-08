import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0031
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0031
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,5100,0,0),[(61310060517579817,66026219018932111),(212227132560853208,213995691998860318),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8567518227440364,-6458161865649292),(4079545190056917,5439393586742556),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((369,5358,1,0),[(60720540704910780,61310060517579817),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8292086721141669,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((369,5358,3,0),[(58951981266903670,61310060517579817),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8382010995621301,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((369,5394,0,0),[(60720540704910780,61310060517579817),(213995691998860318,214437831858362095),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-6398446296318180,-5381801554707744),(6799241983428195,7479166181771014),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,5416,0,0),[(66026219018932111,70742377520284405),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8034505322038049,-7534522176590841),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((369,5448,0,0),[(60720540704910780,61310060517579817),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,16998104958570488),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-7995284373603205,-6458161865649292),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((369,5448,3,0),[(60131020892241743,61310060517579817),(215764251436867428,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-8472883548038472,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7126330317884785),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,5463,0,0),[(61899580330248853,62489100142917890),(212227132560853208,215764251436867428),(7074237752028440,7516377611530217),(16318180760227669,16998104958570488),(-7969808411231096,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((369,5463,1,0),[(61899580330248853,62489100142917890),(212227132560853208,215764251436867428),(7074237752028440,7516377611530217),(16318180760227669,16998104958570488),(-7969808411231096,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((369,5463,2,0),[(61310060517579817,62489100142917890),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-8351273387732542,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((369,5463,3,0),[(61310060517579817,62489100142917890),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8024084352788284,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((369,5463,4,0),[(61310060517579817,62489100142917890),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8102011037860601,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((369,5464,0,0),[(63078619955586927,63668139768255964),(212227132560853208,213995691998860318),(7074237752028440,7516377611530217),(16318180760227669,17678029156913308),(-8530749398930630,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,5464,1,0),[(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-7548891181417944,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((369,5464,4,0),[(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-7932682177054934,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((369,5464,5,0),[(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-7649010884878002,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L5100S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5100S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5100S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L5358S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5358S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5358S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L5358S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5358S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5358S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L5394S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5394S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5394S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L5416S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5416S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5416S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L5448S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5448S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5448S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L5448S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5448S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5448S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L5463S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5463S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5463S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L5463S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5463S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5463S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L5463S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5463S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5463S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L5463S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5463S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5463S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L5463S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5463S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5463S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L5464S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5464S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5464S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L5464S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5464S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5464S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L5464S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5464S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5464S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L5464S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5464S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5464S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0031
