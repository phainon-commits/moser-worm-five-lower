import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0027
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0027
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,3677,5,0),[(70742377520284405,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8680436080177498),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,3677,19,0),[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4473885237317075),(8159090380113834,9518938776799473),(-10513613698419703,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,3677,20,0),[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4463608383255386),(8159090380113834,9518938776799473),(-10044157752686662,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,3678,1,0),[(70742377520284405,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8338474517879525,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,3678,9,0),[(66026219018932111,70742377520284405),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-4504013958536214),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,3678,10,0),[(66026219018932111,70742377520284405),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4593650002639694),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,3678,20,0),[(66026219018932111,70742377520284405),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4683688128117906),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,3678,21,0),[(66026219018932111,70742377520284405),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4774745147975815),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,3745,0,0),[(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4824724295200521),(9518938776799473,10878787173485113),(-10003056101047428,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]),((369,3745,1,0),[(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4824724295200521),(8159090380113834,9518938776799473),(-10019532790500140,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]),((369,3766,1,0),[(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6302151409949655,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4674365316601279),(2719696793371278,5439393586742556),(-1076360310941549,0)]),((369,3880,0,0),[(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(6189958033024885,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-9029571696537887),(13598483966856391,14958332363542030),(-15842965251003178,-15069044353181680),(5439393586742556,5779355685913965),(-4305441243766195,-2377766576126711)]),((369,3880,1,0),[(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(6189958033024885,7074237752028440),(13598483966856391,14958332363542030),(-10763603109415486,-9021019901277466),(13598483966856391,14958332363542030),(-15842965251003178,-15069044353181680),(5439393586742556,5779355685913965),(-4305441243766195,-2377766576126711)]),((369,3880,2,0),[(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(13598483966856391,14958332363542030),(-15858440339898763,-15069044353181680),(5439393586742556,6799241983428195),(-4305441243766195,-2330215769821082)]),((369,3880,3,0),[(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(13598483966856391,14958332363542030),(-15858440339898763,-15069044353181680),(5439393586742556,6799241983428195),(-4305441243766195,-2330216490397023)]),((369,3880,4,0),[(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8993199184795362),(13598483966856391,14958332363542030),(-15858440339898763,-15069044353181680),(5439393586742556,6799241983428195),(-4305441243766195,-2330216490397023)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L3677S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3677S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3677S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L3677S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3677S19O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3677S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L3677S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3677S20O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3677S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L3678S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3678S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3678S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L3678S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3678S9O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3678S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L3678S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3678S10O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3678S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L3678S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3678S20O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3678S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L3678S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3678S21O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3678S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L3745S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3745S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3745S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L3745S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3745S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3745S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L3766S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3766S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3766S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L3880S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3880S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3880S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L3880S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3880S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3880S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L3880S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3880S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3880S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L3880S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3880S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3880S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L3880S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3880S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3880S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0027
