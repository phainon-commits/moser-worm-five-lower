import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0037
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0037
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,4201,7,0),[(56593902016227524,58951981266903670),(84890853024341283,86659412462348393),(0,3537118876014220),(13598483966856391,14958332363542030),(-7534025699767919,-6458161865649292),(2719696793371278,4549152997169394),(-8610882487532389,-7947428043098855),(0,2719696793371278),(-2152720621883098,-721526380044639)]),((113,4201,8,0),[(56593902016227524,58951981266903670),(84890853024341283,86659412462348393),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-7637167498721927),(0,2719696793371278),(-2152720621883098,-100727148977798)]),((113,4206,4,0),[(56593902016227524,58951981266903670),(86659412462348393,88427971900355503),(0,3537118876014220),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(2719696793371278,4732889773902945),(-8610882487532389,-7872608481481453),(0,2719696793371278),(-2152720621883098,-564286621790715)]),((113,4218,1,0),[(58951981266903670,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7537774856385711),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((113,4244,1,0),[(56593902016227524,58951981266903670),(88427971900355503,90196531338362613),(0,3537118876014220),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(2719696793371278,4991362525444813),(-8610882487532389,-7768122087822696),(0,2719696793371278),(-2152720621883098,-347697346783392)]),((113,4248,0,0),[(58951981266903670,61310060517579817),(88427971900355503,90196531338362613),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6119317785085375),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-534804257190097)]),((113,4334,4,0),[(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-5914136398150161,-5381801554707744),(5439393586742556,5779355685913965),(-8574761456793056,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((113,4334,5,0),[(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6085102407492370,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((113,4334,6,0),[(60720540704910780,61310060517579817),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6191746205516622,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((113,4388,0,0),[(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-5579086600272305,-5381801554707744),(1359848396685639,2039772595028458),(-7534522176590841,-7399977137723148),(1359848396685639,2039772595028458),(-2152720621883098,-1614540466412324)]),((113,4396,10,0),[(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,-197266310590112)]),((113,4398,3,0),[(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(0,3537118876014220),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,-148355777484987)]),((113,4407,3,0),[(56593902016227524,61310060517579817),(90196531338362613,91080811057366168),(0,3537118876014220),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,5406216829295614),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,-223047076585002)]),((113,4567,0,0),[(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(7074237752028440,7958517471031995),(16318180760227669,16998104958570488),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-12073439392527146,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((113,4567,1,0),[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8520026508361846,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((113,4567,3,0),[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12045702262854126,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L4201S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4201S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4201S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L4201S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4201S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4201S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L4206S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4206S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4206S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L4218S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4218S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4218S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L4244S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4244S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4244S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L4248S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4248S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4248S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L4334S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4334S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4334S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L4334S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4334S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4334S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L4334S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4334S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4334S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L4388S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4388S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4388S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L4396S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4396S10O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4396S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L4398S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4398S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4398S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L4407S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4407S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4407S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L4567S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4567S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4567S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L4567S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4567S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4567S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L4567S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4567S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4567S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0037
